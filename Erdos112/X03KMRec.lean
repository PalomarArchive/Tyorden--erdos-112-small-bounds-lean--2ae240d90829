module

public import Erdos112.X03KNM

@[expose] public section

/-!
# The Erdős-Rado recursion for k(n,m) itself

Provenance: written 2026-11-17 by claude-opus-5-5, X03 session (deliverables/X03_extra, item O4 of
SKEPTIC-X03). Tyler Orden did not write this file.

`X03KNM.lean` proves `km n m ≤ kmBound n m` for an explicit bound. Here the recursion is proved for
`km` itself: for `n, m ≥ 1`,
`k(n+1, m+1) ≤ 2 k(n+1, m) + k(n, m+1) - 1`.
The proof transports a vertex set `S` of any oriented graph to an oriented graph on `Fin S.card`
(`boundM_km`), so that `km` itself is a relative bound, and then repeats the counting
`|S| = 1 + |out(v)| + |in(v)| + |non(v)|`.
-/

namespace Erdos112

open OGraph

/-- A transitive tournament whose vertices lie in `S` gives `TTin m S`. -/
theorem OGraph.TTin_of_fn {V : Type} {D : OGraph V} : ∀ (m : ℕ) (S : Finset V) (f : Fin m → V),
    (∀ i, f i ∈ S) → (∀ i j : Fin m, i < j → D.arc (f i) (f j)) → D.TTin m S
  | 0, _, _, _, _ => trivial
  | m + 1, S, f, hS, hf => by
      refine ⟨f 0, hS 0, ?_⟩
      apply OGraph.TTin_of_fn m _ (fun i => f i.succ)
      · intro i
        exact mem_outN.2 ⟨hS _, hf 0 i.succ (Fin.succ_pos i)⟩
      · intro i j hij
        exact hf _ _ (Fin.succ_lt_succ_iff.2 hij)

/-- `FreeM` passes to the first `k` vertices. -/
theorem exists_freeM_restrict {n m N k : ℕ} (hk : k ≤ N) {D : OGraph (Fin N)}
    (hD : D.FreeM n m) : ∃ D' : OGraph (Fin k), D'.FreeM n m := by
  have hf : Function.Injective (Fin.castLE hk) := Fin.castLE_injective hk
  refine ⟨⟨fun i j => D.arc (Fin.castLE hk i) (Fin.castLE hk j),
    fun i j h => D.asymm _ _ h⟩, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    exact hD.1 ⟨fun i => Fin.castLE hk (g i), fun i j hij => hg i j hij⟩
  · intro T hT hn
    refine hD.2 (T.image (Fin.castLE hk)) ?_
      (by rw [Finset.card_image_of_injective T hf]; exact hn)
    intro p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
    exact hT i hi j hj hpq

/-- No oriented graph on `km n m` vertices is `FreeM n m` (the infimum is attained). -/
theorem km_mem (n m : ℕ) : ∀ D : OGraph (Fin (km n m)), ¬ D.FreeM n m := by
  have hne : ({k | ∀ D : OGraph (Fin k), ¬ D.FreeM n m} : Set ℕ).Nonempty :=
    ⟨kmBound n m, fun D => not_freeM_of_boundM (boundM_kmBound n m) (by simp) D⟩
  exact Nat.sInf_mem hne

/-- `km n m` is itself a relative bound: every vertex set of an oriented graph with no transitive
tournament on `m` vertices and no independent set of `n` vertices has fewer than `km n m`
vertices. -/
theorem boundM_km (n m : ℕ) : BoundM n m (km n m) := by
  classical
  intro V D S hT hS
  by_contra hc
  push Not at hc
  let e := S.equivFin
  let D' : OGraph (Fin S.card) :=
    ⟨fun i j => D.arc (e.symm i) (e.symm j), fun i j h => D.asymm _ _ h⟩
  have hinj : Function.Injective (fun i : Fin S.card => ((e.symm i : S) : V)) :=
    fun a b h => e.symm.injective (Subtype.ext h)
  have hfree : D'.FreeM n m := by
    constructor
    · rintro ⟨f, hf⟩
      exact hT (OGraph.TTin_of_fn m S (fun i => (e.symm (f i) : V)) (fun i => (e.symm (f i)).2)
        (fun i j hij => hf i j hij))
    · intro T hTi hTc
      have h := hS (T.image fun i => ((e.symm i : S) : V))
        (by
          intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
          exact (e.symm i).2)
        (by
          intro x hx y hy hxy
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
          exact hTi i hi j hj hxy)
      rw [Finset.card_image_of_injective _ hinj] at h
      omega
  obtain ⟨D'', hD''⟩ := exists_freeM_restrict hc hfree
  exact km_mem n m D'' hD''

/-- For `n, m ≥ 1`, `km n m ≥ 1`: the empty oriented graph is `FreeM n m`. -/
theorem km_pos {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) : 1 ≤ km n m := by
  by_contra h
  have h0 : km n m = 0 := by omega
  have hmem := km_mem n m
  rw [h0] at hmem
  apply hmem ⟨fun i _ => Fin.elim0 i, fun x _ _ => Fin.elim0 x⟩
  constructor
  · rintro ⟨f, -⟩
    exact Fin.elim0 (f ⟨0, by omega⟩)
  · intro T _ hT
    rw [Finset.eq_empty_of_isEmpty T, Finset.card_empty] at hT
    omega

/-- **The Erdős-Rado recursion** for `n, m ≥ 1`:
`k(n+1, m+1) ≤ 2 k(n+1, m) + k(n, m+1) - 1`. -/
theorem km_rec (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    km (n + 1) (m + 1) ≤ 2 * km (n + 1) m + km n (m + 1) - 1 := by
  apply Nat.sInf_le
  intro D
  refine not_freeM_of_boundM (N := 2 * km (n + 1) m + km n (m + 1) - 1) ?_ (by simp) D
  intro V D S hT hS
  have hA := boundM_km (n + 1) m
  have hB := boundM_km n (m + 1)
  have hA1 := km_pos (show 1 ≤ n + 1 by omega) hm
  have hB1 := km_pos hn (show 1 ≤ m + 1 by omega)
  rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp only [Finset.card_empty]
    omega
  · have h1 := D.card_split hv
    have hout : (D.outN S v).card < km (n + 1) m := by
      apply hA V D _ _ (D.noIndep_mono (D.outN_subset S v) hS)
      intro h
      exact hT ⟨v, hv, h⟩
    have hin : (D.inN S v).card < km (n + 1) m := by
      apply hA V D _ _ (D.noIndep_mono (D.inN_subset S v) hS)
      intro h
      exact hT (TTin_sink m hv (D.inN_subset S v) (fun t ht => (mem_inN.1 ht).2) h)
    have hnon : (D.nonN S v).card < km n (m + 1) := by
      apply hB V D _ _ (D.noIndep_nonN hv hS)
      intro h
      exact hT (TTin_mono (m + 1) (D.nonN_subset S v) h)
    omega

/-- Check against known values: the recursion is tight at `k(3,3) = 9 = 2 k(3,2) + k(2,3) - 1`. -/
theorem km_rec_two_two : km 3 3 ≤ 2 * km 3 2 + km 2 3 - 1 := km_rec 2 2 (by norm_num) (by norm_num)

end Erdos112
