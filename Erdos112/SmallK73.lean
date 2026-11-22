module

public import Erdos112.SmallExact

@[expose] public section

/-!
# Stretch: `37 ≤ k(7,3) ≤ 45`

Provenance: added 2026-11-16 by claude-opus-5-5 (effort xhigh), T10 Lean author [T10-LEAN].
This file is not part of the original project; the files of the original project are unchanged.

* Upper bound: the original project's step lemma `bound_succ` applied to its `bound_6_32`
  gives `k(7,3) ≤ 32 + 2·6 + 1 = 45` (the paper's remark "Seven independent vertices", label
  `rem:seven`; it is also the bound `n² - n + 3` of Ihringer, Rajendraprasad and Weinert for
  `n = 7`).
* Lower bound: the circulant oriented graph `C36` on `ℤ/36` with arcs `x → x + s` for
  `s ∈ {6, 8, 10, 11, 13, 15}` has no transitive triangle and no independent set of 7 vertices.
  The graph is taken from the public GitHub repository `rsvaultpudgy-create/erdos-112-lower-bounds`
  (file `witnesses.txt`, line `36 7 3 : 6 8 10 11 13 15`), where it is reported, with Python
  checks, as giving `k(7,3) ≥ 37`. Here it is checked by the Lean kernel.

The independent-set check has seven nested levels; it is split by the first (smallest) vertex
into eight `decide +kernel` computations (first vertices 0-1, 2-3, ..., 10-11, 12-17, 18-35),
each under about 10 seconds.
-/

namespace Erdos112
namespace SmallK

/-- The levels 2 to 7 of the independent-set check, for a fixed smallest vertex `x`: no
`x < y < z < w < v < u < t` are pairwise non-adjacent. -/
def row7 (a : Nat → Nat → Bool) (N : Nat) (x : Nat) : Bool :=
  allLt N fun y => !(decide (x < y) && nadj a x y) ||
  allLt N fun z => !(decide (y < z) && (nadj a x z && nadj a y z)) ||
  allLt N fun w => !(decide (z < w) && (nadj a x w && nadj a y w && nadj a z w)) ||
  allLt N fun v => !(decide (w < v) &&
    (nadj a x v && nadj a y v && nadj a z v && nadj a w v)) ||
  allLt N fun u => !(decide (v < u) &&
    (nadj a x u && nadj a y u && nadj a z u && nadj a w u && nadj a v u)) ||
  allLt N fun t => !(decide (u < t) &&
    (nadj a x t && nadj a y t && nadj a z t && nadj a w t && nadj a v t && nadj a u t))

theorem no_indep7 {a : Nat → Nat → Bool} {N : Nat} (h : asymmCheck a N = true)
    (hc : ∀ x, x < N → row7 a N x = true) :
    ∀ T : Finset (Fin N), (ofBool a N h).IsIndep T → T.card ≠ 7 := by
  intro T hT hm
  obtain ⟨f, hlt, hn⟩ := sorted_of_indep hT hm
  have s1 := allLt_spec (hc _ (f 0).isLt) _ (f 1).isLt
  have s2 := allLt_spec (or_step s1 (by rw [decide_eq_true (hlt 0 1 (by decide)), hn]; rfl))
    _ (f 2).isLt
  have s3 := allLt_spec (or_step s2 (by rw [decide_eq_true (hlt 1 2 (by decide)), hn, hn]; rfl))
    _ (f 3).isLt
  have s4 := allLt_spec
    (or_step s3 (by rw [decide_eq_true (hlt 2 3 (by decide)), hn, hn, hn]; rfl)) _ (f 4).isLt
  have s5 := allLt_spec
    (or_step s4 (by rw [decide_eq_true (hlt 3 4 (by decide)), hn, hn, hn, hn]; rfl)) _ (f 5).isLt
  have s6 := allLt_spec
    (or_step s5 (by rw [decide_eq_true (hlt 4 5 (by decide)), hn, hn, hn, hn, hn]; rfl))
    _ (f 6).isLt
  rw [decide_eq_true (hlt 5 6 (by decide))] at s6
  simp [hn] at s6

/-- The circulant `C36` on `ℤ/36`: `x → x + s` for `s ∈ {6, 8, 10, 11, 13, 15}`. -/
def arcC36 (x y : Nat) : Bool :=
  diffMod 36 x y == 6 || diffMod 36 x y == 8 || diffMod 36 x y == 10 ||
  diffMod 36 x y == 11 || diffMod 36 x y == 13 || diffMod 36 x y == 15

theorem arcC36_rule : ∀ x y : Fin 36, arcC36 x.val y.val = true ↔
    (y = x + 6 ∨ y = x + 8 ∨ y = x + 10 ∨ y = x + 11 ∨ y = x + 13 ∨ y = x + 15) := by
  decide +kernel

theorem C36_asymm : asymmCheck arcC36 36 = true := by decide +kernel

/-- `C36` as an oriented graph on `Fin 36`. -/
def C36 : OGraph (Fin 36) := ofBool arcC36 36 C36_asymm

theorem C36_tt : ttCheck arcC36 36 = true := by decide +kernel

/-- A check over `x < len` of `p (x + lo)` covers the range `lo ≤ x < lo + len`. -/
theorem chunk_spec {p : Nat → Prop} {lo len : Nat} (h : ∀ x, x < len → p (x + lo)) :
    ∀ x, lo ≤ x → x < lo + len → p x := by
  intro x h1 h2
  have := h (x - lo) (by omega)
  rwa [Nat.sub_add_cancel h1] at this

theorem C36_rows_0 : ∀ x, x < 2 → row7 arcC36 36 (x + 0) = true := by decide +kernel
theorem C36_rows_1 : ∀ x, x < 2 → row7 arcC36 36 (x + 2) = true := by decide +kernel
theorem C36_rows_2 : ∀ x, x < 2 → row7 arcC36 36 (x + 4) = true := by decide +kernel
theorem C36_rows_3 : ∀ x, x < 2 → row7 arcC36 36 (x + 6) = true := by decide +kernel
theorem C36_rows_4 : ∀ x, x < 2 → row7 arcC36 36 (x + 8) = true := by decide +kernel
theorem C36_rows_5 : ∀ x, x < 2 → row7 arcC36 36 (x + 10) = true := by decide +kernel
theorem C36_rows_6 : ∀ x, x < 6 → row7 arcC36 36 (x + 12) = true := by decide +kernel
theorem C36_rows_7 : ∀ x, x < 18 → row7 arcC36 36 (x + 18) = true := by decide +kernel

theorem C36_chunk {lo len : Nat} (h : ∀ x, x < len → row7 arcC36 36 (x + lo) = true) :
    ∀ x, lo ≤ x → x < lo + len → row7 arcC36 36 x = true := chunk_spec h

theorem C36_rows : ∀ x, x < 36 → row7 arcC36 36 x = true := by
  intro x hx
  rcases (by omega : x < 2 ∨ (2 ≤ x ∧ x < 4) ∨ (4 ≤ x ∧ x < 6) ∨ (6 ≤ x ∧ x < 8) ∨
      (8 ≤ x ∧ x < 10) ∨ (10 ≤ x ∧ x < 12) ∨ (12 ≤ x ∧ x < 18) ∨ 18 ≤ x)
    with h | h | h | h | h | h | h | h
  · exact C36_chunk C36_rows_0 x (by omega) (by omega)
  · exact C36_chunk C36_rows_1 x (by omega) (by omega)
  · exact C36_chunk C36_rows_2 x (by omega) (by omega)
  · exact C36_chunk C36_rows_3 x (by omega) (by omega)
  · exact C36_chunk C36_rows_4 x (by omega) (by omega)
  · exact C36_chunk C36_rows_5 x (by omega) (by omega)
  · exact C36_chunk C36_rows_6 x (by omega) (by omega)
  · exact C36_chunk C36_rows_7 x (by omega) (by omega)

/-- `C36` is `{I_7, L_3}`-free. -/
theorem C36_free : C36.Free 7 := ⟨noTT_of_check C36_asymm C36_tt, no_indep7 C36_asymm C36_rows⟩

theorem C36_arc_iff (x y : Fin 36) : C36.arc x y ↔
    (y = x + 6 ∨ y = x + 8 ∨ y = x + 10 ∨ y = x + 11 ∨ y = x + 13 ∨ y = x + 15) :=
  arcC36_rule x y

end SmallK

/-- `k(7,3) ≤ 45` in the relative form: the step lemma `bound_succ` applied to `bound_6_32`. -/
theorem bound_7_45 : Bound 7 45 := bound_succ bound_6_32

open SmallK in
/-- `k(7,3) ≥ 37`: the circulant `C36` on 36 vertices is `{I_7, L_3}`-free. Kernel-checked. -/
theorem k73_ge : 37 ≤ k3 7 := by
  unfold k3
  apply le_csInf
  · exact ⟨45, fun D => not_free_of_bound bound_7_45 (by simp) D⟩
  · intro k hk
    by_contra hlt
    obtain ⟨D, hD⟩ := exists_free_of_le_of_free (show k ≤ 36 by omega) C36_free
    exact hk D hD

/-- `k(7,3) ≤ 45`. Kernel-checked. -/
theorem k73_le : k3 7 ≤ 45 := Nat.sInf_le (fun D => not_free_of_bound bound_7_45 (by simp) D)

/-- `37 ≤ k(7,3) ≤ 45`. Kernel-checked. -/
theorem k73_bounds : 37 ≤ k3 7 ∧ k3 7 ≤ 45 := ⟨k73_ge, k73_le⟩

end Erdos112
