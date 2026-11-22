module

public import Erdos112.Lower

@[expose] public section

/-!
# Lower-bound graphs for `k(2,3)`, `k(3,3)`, `k(4,3)` and `k(5,3)`

Provenance: added 2026-11-16 by claude-opus-5-5 (effort xhigh), T10 Lean author [T10-LEAN].
This file is not part of the original project; the files of the original project are unchanged.

Four oriented graphs, each defined by its rule from the literature:

* `C3` on `ℤ/3`: `x → x+1` (the cyclic triangle; the paper, Section 2, for `k(2,3) = 4`).
* `B8` on `ℤ/8`: `x → x+1` and `x → x-2` (Bermond's graph `B_8`; the paper, Theorem 4).
* `Z14` on `ℤ/14`: `x → x+1` and `x → x-2` for all `x`, `x → x+4` for even `x`,
  `x → x-6` for odd `x` (Ihringer, Rajendraprasad and Weinert, arXiv 1707.09556v3,
  Observation 4.1).
* `Z22` on `ℤ/22`: `x → x+1`, `x → x+4`, `x → x-5` and `x → x+10` (same paper,
  Observation 4.2).

The arcs are Boolean functions on natural numbers; `arcB8_rule` and its siblings check, for all
vertices, that the function is exactly the rule above written with the arithmetic of `Fin n`
(which is arithmetic modulo `n`). The checks that the graphs are oriented, have no transitive
triangle and have no large independent set are `decide +kernel` computations in the style of
`Lower.lean` (no `native_decide`), and the lemmas below turn them into the statements of
`Defs.lean`.
-/

namespace Erdos112
namespace SmallK

/-! ## Oriented graphs given by a Boolean arc function on `{0, ..., N-1}` -/

/-- `nadj a i j = true` when there is no arc between `i` and `j` in either direction. -/
def nadj (a : Nat → Nat → Bool) (i j : Nat) : Bool := !(a i j) && !(a j i)

/-- No two opposite arcs (and, taking `x = y`, no loop) among the vertices `0, ..., N-1`. -/
def asymmCheck (a : Nat → Nat → Bool) (N : Nat) : Bool :=
  allLt N fun x => allLt N fun y => !(a x y && a y x)

theorem asymm_of_check {a : Nat → Nat → Bool} {N : Nat} (h : asymmCheck a N = true) :
    ∀ x y : Fin N, a x.val y.val = true → ¬ a y.val x.val = true := by
  intro x y hxy hyx
  have h1 := allLt_spec (allLt_spec h x.val x.isLt) y.val y.isLt
  simp [hxy, hyx] at h1

/-- The oriented graph on `Fin N` with an arc `i → j` exactly when `a i j = true`. -/
def ofBool (a : Nat → Nat → Bool) (N : Nat) (h : asymmCheck a N = true) : OGraph (Fin N) where
  arc i j := a i.val j.val = true
  asymm := asymm_of_check h

/-- No transitive triangle: whenever `x → y` and `y → z`, there is no arc `x → z`. -/
def ttCheck (a : Nat → Nat → Bool) (N : Nat) : Bool :=
  allLt N fun x => allLt N fun y => !(a x y) || allLt N fun z => !(a y z) || !(a x z)

theorem noTT_of_check {a : Nat → Nat → Bool} {N : Nat} (h : asymmCheck a N = true)
    (ht : ttCheck a N = true) : ¬ (ofBool a N h).HasTT := by
  rintro ⟨x, y, z, h1, h2, h3⟩
  have h1' : a x.val y.val = true := h1
  have h2' : a y.val z.val = true := h2
  have h3' : a x.val z.val = true := h3
  have s1 := allLt_spec (allLt_spec ht x.val x.isLt) y.val y.isLt
  have s2 := allLt_spec (or_step s1 h1') z.val z.isLt
  have s3 := or_step s2 h2'
  simp [h3'] at s3

/-- An independent set of `m` vertices, listed in increasing order, gives `m` vertices
`f 0 < f 1 < ... < f (m-1)` that are pairwise non-adjacent. -/
theorem sorted_of_indep {a : Nat → Nat → Bool} {N : Nat} {h : asymmCheck a N = true}
    {T : Finset (Fin N)} (hT : (ofBool a N h).IsIndep T) {m : Nat} (hm : T.card = m) :
    ∃ f : Fin m → Fin N, (∀ i j, i < j → (f i).val < (f j).val) ∧
      ∀ i j, nadj a (f i).val (f j).val = true := by
  refine ⟨fun i => T.orderEmbOfFin hm i, fun i j hij => (T.orderEmbOfFin hm).strictMono hij,
    fun i j => ?_⟩
  have hi := Finset.orderEmbOfFin_mem T hm i
  have hj := Finset.orderEmbOfFin_mem T hm j
  have h1 : a (T.orderEmbOfFin hm i).val (T.orderEmbOfFin hm j).val = false := by
    simpa [ofBool] using hT _ hi _ hj
  have h2 : a (T.orderEmbOfFin hm j).val (T.orderEmbOfFin hm i).val = false := by
    simpa [ofBool] using hT _ hj _ hi
  simp [nadj, h1, h2]

/-! ## The independent-set checks, one for each size

Each check runs over increasing tuples and stops as soon as a prefix contains an adjacent pair,
as `check6` does in `Lower.lean`. -/

/-- No two vertices `x < y` are non-adjacent (the graph is a tournament). -/
def check2 (a : Nat → Nat → Bool) (N : Nat) : Bool :=
  allLt N fun x => allLt N fun y => !(decide (x < y) && nadj a x y)

/-- No three vertices `x < y < z` are pairwise non-adjacent. -/
def check3 (a : Nat → Nat → Bool) (N : Nat) : Bool :=
  allLt N fun x => allLt N fun y => !(decide (x < y) && nadj a x y) ||
  allLt N fun z => !(decide (y < z) && (nadj a x z && nadj a y z))

/-- No four vertices `x < y < z < w` are pairwise non-adjacent. -/
def check4 (a : Nat → Nat → Bool) (N : Nat) : Bool :=
  allLt N fun x => allLt N fun y => !(decide (x < y) && nadj a x y) ||
  allLt N fun z => !(decide (y < z) && (nadj a x z && nadj a y z)) ||
  allLt N fun w => !(decide (z < w) && (nadj a x w && nadj a y w && nadj a z w))

/-- No five vertices `x < y < z < w < v` are pairwise non-adjacent. -/
def check5 (a : Nat → Nat → Bool) (N : Nat) : Bool :=
  allLt N fun x => allLt N fun y => !(decide (x < y) && nadj a x y) ||
  allLt N fun z => !(decide (y < z) && (nadj a x z && nadj a y z)) ||
  allLt N fun w => !(decide (z < w) && (nadj a x w && nadj a y w && nadj a z w)) ||
  allLt N fun v => !(decide (w < v) &&
    (nadj a x v && nadj a y v && nadj a z v && nadj a w v))

theorem no_indep2 {a : Nat → Nat → Bool} {N : Nat} (h : asymmCheck a N = true)
    (hc : check2 a N = true) : ∀ T : Finset (Fin N), (ofBool a N h).IsIndep T → T.card ≠ 2 := by
  intro T hT hm
  obtain ⟨f, hlt, hn⟩ := sorted_of_indep hT hm
  have s1 := allLt_spec (allLt_spec hc _ (f 0).isLt) _ (f 1).isLt
  rw [decide_eq_true (hlt 0 1 (by decide))] at s1
  simp [hn] at s1

theorem no_indep3 {a : Nat → Nat → Bool} {N : Nat} (h : asymmCheck a N = true)
    (hc : check3 a N = true) : ∀ T : Finset (Fin N), (ofBool a N h).IsIndep T → T.card ≠ 3 := by
  intro T hT hm
  obtain ⟨f, hlt, hn⟩ := sorted_of_indep hT hm
  have s1 := allLt_spec (allLt_spec hc _ (f 0).isLt) _ (f 1).isLt
  have s2 := allLt_spec (or_step s1 (by rw [decide_eq_true (hlt 0 1 (by decide)), hn]; rfl))
    _ (f 2).isLt
  rw [decide_eq_true (hlt 1 2 (by decide))] at s2
  simp [hn] at s2

theorem no_indep4 {a : Nat → Nat → Bool} {N : Nat} (h : asymmCheck a N = true)
    (hc : check4 a N = true) : ∀ T : Finset (Fin N), (ofBool a N h).IsIndep T → T.card ≠ 4 := by
  intro T hT hm
  obtain ⟨f, hlt, hn⟩ := sorted_of_indep hT hm
  have s1 := allLt_spec (allLt_spec hc _ (f 0).isLt) _ (f 1).isLt
  have s2 := allLt_spec (or_step s1 (by rw [decide_eq_true (hlt 0 1 (by decide)), hn]; rfl))
    _ (f 2).isLt
  have s3 := allLt_spec (or_step s2 (by rw [decide_eq_true (hlt 1 2 (by decide)), hn, hn]; rfl))
    _ (f 3).isLt
  rw [decide_eq_true (hlt 2 3 (by decide))] at s3
  simp [hn] at s3

theorem no_indep5 {a : Nat → Nat → Bool} {N : Nat} (h : asymmCheck a N = true)
    (hc : check5 a N = true) : ∀ T : Finset (Fin N), (ofBool a N h).IsIndep T → T.card ≠ 5 := by
  intro T hT hm
  obtain ⟨f, hlt, hn⟩ := sorted_of_indep hT hm
  have s1 := allLt_spec (allLt_spec hc _ (f 0).isLt) _ (f 1).isLt
  have s2 := allLt_spec (or_step s1 (by rw [decide_eq_true (hlt 0 1 (by decide)), hn]; rfl))
    _ (f 2).isLt
  have s3 := allLt_spec (or_step s2 (by rw [decide_eq_true (hlt 1 2 (by decide)), hn, hn]; rfl))
    _ (f 3).isLt
  have s4 := allLt_spec
    (or_step s3 (by rw [decide_eq_true (hlt 2 3 (by decide)), hn, hn, hn]; rfl)) _ (f 4).isLt
  rw [decide_eq_true (hlt 3 4 (by decide))] at s4
  simp [hn] at s4

/-! ## The four graphs -/

/-- `diffMod n x y` is `(y - x) mod n` for vertices `x, y < n`. -/
def diffMod (n x y : Nat) : Nat := (y + n - x) % n

/-- The cyclic triangle on `ℤ/3`: `x → x+1`. -/
def arcC3 (x y : Nat) : Bool := diffMod 3 x y == 1

/-- Bermond's graph `B_8` on `ℤ/8`: `x → x+1` and `x → x-2` (`-2 = 6` in `ℤ/8`). -/
def arcB8 (x y : Nat) : Bool := diffMod 8 x y == 1 || diffMod 8 x y == 6

/-- The graph `Z_14` of Ihringer, Rajendraprasad and Weinert on `ℤ/14`: `x → x+1` and
`x → x-2` (`-2 = 12`) for all `x`, `x → x+4` for even `x`, `x → x-6` (`-6 = 8`) for odd `x`. -/
def arcZ14 (x y : Nat) : Bool :=
  diffMod 14 x y == 1 || diffMod 14 x y == 12 ||
  (x % 2 == 0 && diffMod 14 x y == 4) || (x % 2 == 1 && diffMod 14 x y == 8)

/-- The graph `Z_22` of Ihringer, Rajendraprasad and Weinert on `ℤ/22`: `x → x+1`, `x → x+4`,
`x → x-5` (`-5 = 17`) and `x → x+10`. -/
def arcZ22 (x y : Nat) : Bool :=
  diffMod 22 x y == 1 || diffMod 22 x y == 4 || diffMod 22 x y == 17 || diffMod 22 x y == 10

/-! The Boolean functions are the published rules, written in `Fin n` (arithmetic mod `n`). -/

theorem arcC3_rule : ∀ x y : Fin 3, arcC3 x.val y.val = true ↔ y = x + 1 := by
  decide +kernel

theorem arcB8_rule : ∀ x y : Fin 8, arcB8 x.val y.val = true ↔ (y = x + 1 ∨ y = x - 2) := by
  decide +kernel

theorem arcZ14_rule : ∀ x y : Fin 14, arcZ14 x.val y.val = true ↔
    (y = x + 1 ∨ y = x - 2 ∨ (x.val % 2 = 0 ∧ y = x + 4) ∨ (x.val % 2 = 1 ∧ y = x - 6)) := by
  decide +kernel

theorem arcZ22_rule : ∀ x y : Fin 22, arcZ22 x.val y.val = true ↔
    (y = x + 1 ∨ y = x + 4 ∨ y = x - 5 ∨ y = x + 10) := by
  decide +kernel

theorem C3_asymm : asymmCheck arcC3 3 = true := by decide +kernel
theorem B8_asymm : asymmCheck arcB8 8 = true := by decide +kernel
theorem Z14_asymm : asymmCheck arcZ14 14 = true := by decide +kernel
theorem Z22_asymm : asymmCheck arcZ22 22 = true := by decide +kernel

/-- The cyclic triangle as an oriented graph on `Fin 3`. -/
def C3 : OGraph (Fin 3) := ofBool arcC3 3 C3_asymm
/-- Bermond's graph `B_8` as an oriented graph on `Fin 8`. -/
def B8 : OGraph (Fin 8) := ofBool arcB8 8 B8_asymm
/-- The graph `Z_14` as an oriented graph on `Fin 14`. -/
def Z14 : OGraph (Fin 14) := ofBool arcZ14 14 Z14_asymm
/-- The graph `Z_22` as an oriented graph on `Fin 22`. -/
def Z22 : OGraph (Fin 22) := ofBool arcZ22 22 Z22_asymm

theorem C3_tt : ttCheck arcC3 3 = true := by decide +kernel
theorem B8_tt : ttCheck arcB8 8 = true := by decide +kernel
theorem Z14_tt : ttCheck arcZ14 14 = true := by decide +kernel
theorem Z22_tt : ttCheck arcZ22 22 = true := by decide +kernel

theorem C3_indep : check2 arcC3 3 = true := by decide +kernel
theorem B8_indep : check3 arcB8 8 = true := by decide +kernel
theorem Z14_indep : check4 arcZ14 14 = true := by decide +kernel
theorem Z22_indep : check5 arcZ22 22 = true := by decide +kernel

/-- The cyclic triangle is `{I_2, L_3}`-free. -/
theorem C3_free : C3.Free 2 := ⟨noTT_of_check C3_asymm C3_tt, no_indep2 C3_asymm C3_indep⟩

/-- Bermond's graph `B_8` is `{I_3, L_3}`-free. -/
theorem B8_free : B8.Free 3 := ⟨noTT_of_check B8_asymm B8_tt, no_indep3 B8_asymm B8_indep⟩

/-- `Z_14` is `{I_4, L_3}`-free (Observation 4.1 of Ihringer, Rajendraprasad and Weinert). -/
theorem Z14_free : Z14.Free 4 :=
  ⟨noTT_of_check Z14_asymm Z14_tt, no_indep4 Z14_asymm Z14_indep⟩

/-- `Z_22` is `{I_5, L_3}`-free (Observation 4.2 of Ihringer, Rajendraprasad and Weinert). -/
theorem Z22_free : Z22.Free 5 :=
  ⟨noTT_of_check Z22_asymm Z22_tt, no_indep5 Z22_asymm Z22_indep⟩

/-- The arc of each graph is the published rule (restating the `_rule` theorems for the graphs). -/
theorem B8_arc_iff (x y : Fin 8) : B8.arc x y ↔ (y = x + 1 ∨ y = x - 2) := arcB8_rule x y

theorem Z14_arc_iff (x y : Fin 14) : Z14.arc x y ↔
    (y = x + 1 ∨ y = x - 2 ∨ (x.val % 2 = 0 ∧ y = x + 4) ∨ (x.val % 2 = 1 ∧ y = x - 6)) :=
  arcZ14_rule x y

theorem Z22_arc_iff (x y : Fin 22) : Z22.arc x y ↔
    (y = x + 1 ∨ y = x + 4 ∨ y = x - 5 ∨ y = x + 10) := arcZ22_rule x y

theorem C3_arc_iff (x y : Fin 3) : C3.arc x y ↔ y = x + 1 := arcC3_rule x y

end SmallK
end Erdos112
