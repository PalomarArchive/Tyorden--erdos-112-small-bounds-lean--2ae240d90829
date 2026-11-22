module

public import Erdos112.Main
public import Erdos112.SmallLower

@[expose] public section

/-!
# Exact values `k(2,3) = 4`, `k(3,3) = 9`, `k(4,3) = 15` and `k(5,3) = 23`

Provenance: added 2026-11-16 by claude-opus-5-5 (effort xhigh), T10 Lean author [T10-LEAN].
This file is not part of the original project; the files of the original project are unchanged.

The upper bounds are the original project's `bound_2_4`, `bound_3_9` (`Basic.lean`),
`bound_4_15` and `bound_5_23` (`Upper.lean`), turned into statements about `k3` by its
`not_free_of_bound` (`Main.lean`). The lower bounds are the graphs of `SmallLower.lean`.
`k3` is the original definition in `Defs.lean`, unchanged.

These values are known: `k(2,3) = 4` (the paper, Section 2), `k(3,3) = 9` (Bermond 1974),
`k(4,3) = 15` and `k(5,3) = 23` (Ihringer, Rajendraprasad and Weinert, Discrete Math. 2021).
What this file adds is a proof checked by the Lean kernel.
-/

namespace Erdos112

namespace SmallK

/-- A `{I_n, L_3}`-free oriented graph on `N` vertices gives one on every `k ≤ N` vertices:
take the first `k` vertices (the same argument as `exists_free_of_le` in `Main.lean`). -/
theorem exists_free_of_le_of_free {n N k : ℕ} (hk : k ≤ N) {D : OGraph (Fin N)}
    (hD : D.Free n) : ∃ D' : OGraph (Fin k), D'.Free n := by
  have hf : Function.Injective (Fin.castLE hk) := Fin.castLE_injective hk
  refine ⟨⟨fun i j => D.arc (Fin.castLE hk i) (Fin.castLE hk j),
    fun i j h => D.asymm _ _ h⟩, ?_, ?_⟩
  · rintro ⟨x, y, z, h1, h2, h3⟩
    exact hD.1 ⟨Fin.castLE hk x, Fin.castLE hk y, Fin.castLE hk z, h1, h2, h3⟩
  · intro T hT hn
    refine hD.2 (T.image (Fin.castLE hk)) ?_
      (by rw [Finset.card_image_of_injective T hf]; exact hn)
    intro p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
    exact hT i hi j hj hpq

/-- If `k(n,3) ≤ N + 1` holds in the relative form `Bound n (N + 1)`, and some oriented graph
on `N` vertices is `{I_n, L_3}`-free, then `k(n,3) = N + 1`. -/
theorem k3_eq_of {n N : ℕ} (hB : Bound n (N + 1)) {D : OGraph (Fin N)} (hD : D.Free n) :
    k3 n = N + 1 := by
  have hmem : ∀ D' : OGraph (Fin (N + 1)), ¬ D'.Free n :=
    fun D' => not_free_of_bound hB (by simp) D'
  unfold k3
  apply le_antisymm
  · exact Nat.sInf_le hmem
  · apply le_csInf
    · exact ⟨N + 1, hmem⟩
    intro k hk
    by_contra hlt
    obtain ⟨D', hD'⟩ := exists_free_of_le_of_free (show k ≤ N by omega) hD
    exact hk D' hD'

end SmallK

open SmallK in
/-- `k(2,3) = 4`: every oriented graph on 4 vertices has 2 non-adjacent vertices or a transitive
triangle, and the cyclic triangle on 3 vertices has neither. Kernel-checked. -/
theorem k23_eq : k3 2 = 4 := k3_eq_of (N := 3) bound_2_4 C3_free

open SmallK in
/-- `k(3,3) = 9` (Bermond): every oriented graph on 9 vertices has 3 pairwise non-adjacent
vertices or a transitive triangle, and Bermond's graph `B_8` on 8 vertices has neither.
Kernel-checked. -/
theorem k33_eq : k3 3 = 9 := k3_eq_of (N := 8) bound_3_9 B8_free

open SmallK in
/-- `k(4,3) = 15` (Ihringer, Rajendraprasad and Weinert, Observation 4.1): every oriented graph
on 15 vertices has 4 pairwise non-adjacent vertices or a transitive triangle, and `Z_14` on 14
vertices has neither. Kernel-checked. -/
theorem k43_eq : k3 4 = 15 := k3_eq_of (N := 14) bound_4_15 Z14_free

open SmallK in
/-- `k(5,3) = 23` (Ihringer, Rajendraprasad and Weinert, Observation 4.2): every oriented graph
on 23 vertices has 5 pairwise non-adjacent vertices or a transitive triangle, and `Z_22` on 22
vertices has neither. Kernel-checked. -/
theorem k53_eq : k3 5 = 23 := k3_eq_of (N := 22) bound_5_23 Z22_free

/-- The values of `k(n,3)` for `n = 2, 3, 4, 5` (the values in Theorem 4 of the paper). -/
theorem k3_small_values : k3 2 = 4 ∧ k3 3 = 9 ∧ k3 4 = 15 ∧ k3 5 = 23 :=
  ⟨k23_eq, k33_eq, k43_eq, k53_eq⟩

end Erdos112
