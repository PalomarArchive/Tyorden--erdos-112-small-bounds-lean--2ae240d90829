module

public import Erdos112.Main

@[expose] public section

/-!
# The Erdős-Rado numbers k(n,m) for every m, and agreement with `k3` at m = 3

Provenance: written 2026-11-17 by claude-opus-5-5, X03 session (deliverables/X03_extra, item 2).
Tyler Orden did not write this file. Tyler's definitions (`OGraph`, `IsIndep`, `HasTT`, `Free`,
`k3`) are used unchanged; the new definitions extend them to transitive tournaments of any size.

* `HasTTm D m`: the oriented graph `D` contains a transitive tournament on `m` vertices, that is
  `m` vertices `f 0, ..., f (m-1)` with an arc `f i → f j` whenever `i < j`.
* `FreeM D n m`: no transitive tournament on `m` vertices and no independent set of `n` vertices.
* `km n m`: the least `k` such that no oriented graph on `k` vertices is `FreeM n m`
  (Erdős problem #112's `k(n,m)`, for oriented graphs).

Proved here: `km n 3 = k3 n`; the recursion `k(n+1,m+1) ≤ 2 k(n+1,m) + k(n,m+1)` in the form of
explicit bounds `kmBound n m` (so `km n m` is a true minimum for every `n`, `m`).
-/

namespace Erdos112

namespace OGraph

variable {V : Type} (D : OGraph V)

/-- A transitive tournament on `m` vertices: `f i → f j` for all `i < j`. -/
def HasTTm (m : ℕ) : Prop := ∃ f : Fin m → V, ∀ i j : Fin m, i < j → D.arc (f i) (f j)

/-- No transitive tournament on `m` vertices and no independent set of `n` vertices. -/
def FreeM (n m : ℕ) : Prop := ¬ D.HasTTm m ∧ ∀ T : Finset V, D.IsIndep T → T.card ≠ n

/-- At `m = 3` a transitive tournament is a transitive triangle. -/
theorem hasTTm_three_iff : D.HasTTm 3 ↔ D.HasTT := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f 0, f 1, f 2, hf 0 1 (by decide), hf 1 2 (by decide), hf 0 2 (by decide)⟩
  · rintro ⟨x, y, z, hxy, hyz, hxz⟩
    refine ⟨![x, y, z], ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def]

theorem freeM_three_iff (n : ℕ) : D.FreeM n 3 ↔ D.Free n := by
  unfold FreeM Free
  rw [hasTTm_three_iff]

/-- Transitive tournaments inside a vertex set, by recursion on the size: a source `v ∈ S`
and a transitive tournament on `m` vertices among the out-neighbours of `v` in `S`. -/
noncomputable def TTin : ℕ → Finset V → Prop
  | 0, _ => True
  | m + 1, S => ∃ v ∈ S, TTin m (D.outN S v)

variable {D}

theorem TTin_mono : ∀ (m : ℕ) {S T : Finset V}, S ⊆ T → D.TTin m S → D.TTin m T
  | 0, _, _, _, _ => trivial
  | m + 1, S, T, hST, ⟨v, hv, h⟩ => by
      refine ⟨v, hST hv, TTin_mono m ?_ h⟩
      intro y hy
      rw [mem_outN] at hy ⊢
      exact ⟨hST hy.1, hy.2⟩

/-- A transitive tournament inside `S` gives one in the graph. -/
theorem hasTTm_of_TTin : ∀ (m : ℕ) {S : Finset V}, D.TTin m S → D.HasTTm m
  | 0, _, _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | m + 1, S, ⟨v, hv, h⟩ => by
      -- strengthen: the tournament lies inside the set and every vertex is an out-neighbour
      suffices H : ∀ (k : ℕ) (T : Finset V), D.TTin k T →
          ∃ g : Fin k → V, (∀ i, g i ∈ T) ∧ ∀ i j : Fin k, i < j → D.arc (g i) (g j) by
        obtain ⟨g, hgT, hg⟩ := H m _ h
        refine ⟨Fin.cons v g, ?_⟩
        intro i j hij
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j =>
          induction i using Fin.cases with
          | zero => simpa using (mem_outN.1 (hgT j)).2
          | succ i =>
            simp only [Fin.cons_succ]
            exact hg i j (Fin.succ_lt_succ_iff.1 hij)
      intro k
      induction k with
      | zero => intro T _; exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      | succ k ih =>
        rintro T ⟨u, hu, hk⟩
        obtain ⟨g, hgT, hg⟩ := ih _ hk
        refine ⟨Fin.cons u g, ?_, ?_⟩
        · intro i
          induction i using Fin.cases with
          | zero => simpa using hu
          | succ i => simpa using (mem_outN.1 (hgT i)).1
        · intro i j hij
          induction j using Fin.cases with
          | zero => exact absurd hij (Fin.not_lt_zero _)
          | succ j =>
            induction i using Fin.cases with
            | zero => simpa using (mem_outN.1 (hgT j)).2
            | succ i =>
              simp only [Fin.cons_succ]
              exact hg i j (Fin.succ_lt_succ_iff.1 hij)

/-- A transitive tournament among the in-neighbours of `v` extends by `v` as a sink. -/
theorem TTin_sink : ∀ (m : ℕ) {S T : Finset V} {v : V}, v ∈ S → T ⊆ S → (∀ t ∈ T, D.arc t v) →
    D.TTin m T → D.TTin (m + 1) S
  | 0, _, _, _, hv, _, _, _ => ⟨_, hv, trivial⟩
  | m + 1, S, T, v, hv, hTS, hTv, ⟨u, hu, h⟩ => by
      refine ⟨u, hTS hu, ?_⟩
      apply TTin_sink m (v := v)
      · exact mem_outN.2 ⟨hv, hTv u hu⟩
      · intro y hy
        rw [mem_outN] at hy ⊢
        exact ⟨hTS hy.1, hy.2⟩
      · intro t ht
        exact hTv t (mem_outN.1 ht).1
      · exact h

/-- `BoundM n m N`: every vertex set with no transitive tournament on `m` vertices and no
independent set of `n` vertices has fewer than `N` vertices. -/
def BoundM (n m N : ℕ) : Prop :=
  ∀ (V : Type) (D : OGraph V) (S : Finset V), ¬ D.TTin m S → D.NoIndep S n → S.card < N

end OGraph

open OGraph

/-- The explicit bound: `kmBound 0 m = kmBound n 0 = 1`, and
`kmBound (n+1) (m+1) = 2 kmBound (n+1) m + kmBound n (m+1)`. -/
def kmBound : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | n + 1, m + 1 => 2 * kmBound (n + 1) m + kmBound n (m + 1)

theorem kmBound_pos : ∀ n m, 1 ≤ kmBound n m
  | 0, _ => by simp [kmBound]
  | _ + 1, 0 => by simp [kmBound]
  | n + 1, m + 1 => by
      have := kmBound_pos (n + 1) m
      simp only [kmBound]; omega

theorem boundM_kmBound : ∀ n m, BoundM n m (kmBound n m)
  | 0, _ => by
      intro V D S _ hS
      exact absurd (hS ∅ (Finset.empty_subset _) (fun x hx => absurd hx (Finset.notMem_empty x)))
        (by simp)
  | n + 1, 0 => by
      intro V D S hT _
      exact absurd trivial hT
  | n + 1, m + 1 => by
      intro V D S hT hS
      have hA := boundM_kmBound (n + 1) m
      have hB := boundM_kmBound n (m + 1)
      have hA1 := kmBound_pos (n + 1) m
      have hB1 := kmBound_pos n (m + 1)
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp only [kmBound, Finset.card_empty]; omega
      · have h1 := D.card_split hv
        have hout : (D.outN S v).card < kmBound (n + 1) m := by
          apply hA V D _ _ (D.noIndep_mono (D.outN_subset S v) hS)
          intro h
          exact hT ⟨v, hv, h⟩
        have hin : (D.inN S v).card < kmBound (n + 1) m := by
          apply hA V D _ _ (D.noIndep_mono (D.inN_subset S v) hS)
          intro h
          exact hT (TTin_sink m hv (D.inN_subset S v) (fun t ht => (mem_inN.1 ht).2) h)
        have hnon : (D.nonN S v).card < kmBound n (m + 1) := by
          apply hB V D _ _ (D.noIndep_nonN hv hS)
          intro h
          exact hT (TTin_mono (m + 1) (D.nonN_subset S v) h)
        simp only [kmBound]
        omega

/-- The Erdős-Rado number `k(n,m)` for oriented graphs. -/
noncomputable def km (n m : ℕ) : ℕ := sInf {k | ∀ D : OGraph (Fin k), ¬ D.FreeM n m}

/-- Every oriented graph on `kmBound n m` vertices fails to be `FreeM n m`. -/
theorem not_freeM_of_boundM {n m N : ℕ} (h : BoundM n m N) {V : Type} [Fintype V]
    (hV : N ≤ Fintype.card V) (D : OGraph V) : ¬ D.FreeM n m := by
  rintro ⟨hTT, hI⟩
  have hS : D.NoIndep Finset.univ n := by
    intro T _ hT
    by_contra hc
    obtain ⟨T', hT', hc'⟩ := Finset.exists_subset_card_eq (show n ≤ T.card by omega)
    exact hI T' (D.isIndep_mono hT hT') hc'
  have hT : ¬ D.TTin m Finset.univ := fun h => hTT (hasTTm_of_TTin m h)
  have := h V D Finset.univ hT hS
  rw [Finset.card_univ] at this
  omega

theorem km_le (n m : ℕ) : km n m ≤ kmBound n m :=
  Nat.sInf_le (fun D => not_freeM_of_boundM (boundM_kmBound n m) (by simp) D)

/-- At `m = 3` the new definition is Tyler's `k3`. -/
theorem km_three (n : ℕ) : km n 3 = k3 n := by
  unfold km k3
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  exact forall_congr' fun D => not_congr (D.freeM_three_iff n)

end Erdos112
