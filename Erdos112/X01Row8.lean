module

public import Erdos112.SmallK73

@[expose] public section

/-!
# An 8-level independent-set check and `k(8,3) ≤ 60`

Provenance: added 2026-11-16 by claude-opus-5-5, X01 session (deliverables/X01_new_result).
Not part of the original project; the files of the original project and the T10 files are
unchanged. `row8` and `no_indep8` extend T10's `row7` and `no_indep7` (Erdos112/SmallK73.lean)
by one level, with the same proof pattern.
-/

namespace Erdos112
namespace SmallK

/-- The levels 2 to 8 of the independent-set check, for a fixed smallest vertex `x`: no
`x < y < z < w < v < u < t < s` are pairwise non-adjacent. -/
def row8 (a : Nat → Nat → Bool) (N : Nat) (x : Nat) : Bool :=
  allLt N fun y => !(decide (x < y) && nadj a x y) ||
  allLt N fun z => !(decide (y < z) && (nadj a x z && nadj a y z)) ||
  allLt N fun w => !(decide (z < w) && (nadj a x w && nadj a y w && nadj a z w)) ||
  allLt N fun v => !(decide (w < v) &&
    (nadj a x v && nadj a y v && nadj a z v && nadj a w v)) ||
  allLt N fun u => !(decide (v < u) &&
    (nadj a x u && nadj a y u && nadj a z u && nadj a w u && nadj a v u)) ||
  allLt N fun t => !(decide (u < t) &&
    (nadj a x t && nadj a y t && nadj a z t && nadj a w t && nadj a v t && nadj a u t)) ||
  allLt N fun s => !(decide (t < s) &&
    (nadj a x s && nadj a y s && nadj a z s && nadj a w s && nadj a v s && nadj a u s &&
      nadj a t s))

theorem no_indep8 {a : Nat → Nat → Bool} {N : Nat} (h : asymmCheck a N = true)
    (hc : ∀ x, x < N → row8 a N x = true) :
    ∀ T : Finset (Fin N), (ofBool a N h).IsIndep T → T.card ≠ 8 := by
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
  have s7 := allLt_spec
    (or_step s6 (by rw [decide_eq_true (hlt 5 6 (by decide)), hn, hn, hn, hn, hn, hn]; rfl))
    _ (f 7).isLt
  rw [decide_eq_true (hlt 6 7 (by decide))] at s7
  simp [hn] at s7

/-- The body of `row8` for a fixed second vertex `y`, so that heavy rows can be checked in
pieces by their second vertex. -/
def row8y (a : Nat → Nat → Bool) (N : Nat) (x y : Nat) : Bool :=
  !(decide (x < y) && nadj a x y) ||
  allLt N fun z => !(decide (y < z) && (nadj a x z && nadj a y z)) ||
  allLt N fun w => !(decide (z < w) && (nadj a x w && nadj a y w && nadj a z w)) ||
  allLt N fun v => !(decide (w < v) &&
    (nadj a x v && nadj a y v && nadj a z v && nadj a w v)) ||
  allLt N fun u => !(decide (v < u) &&
    (nadj a x u && nadj a y u && nadj a z u && nadj a w u && nadj a v u)) ||
  allLt N fun t => !(decide (u < t) &&
    (nadj a x t && nadj a y t && nadj a z t && nadj a w t && nadj a v t && nadj a u t)) ||
  allLt N fun s => !(decide (t < s) &&
    (nadj a x s && nadj a y s && nadj a z s && nadj a w s && nadj a v s && nadj a u s &&
      nadj a t s))

theorem row8_eq (a : Nat → Nat → Bool) (N x : Nat) : row8 a N x = allLt N (row8y a N x) := rfl

/-- The converse of `allLt_spec`. -/
theorem allLt_of_forall {n : Nat} {p : Nat → Bool} (h : ∀ k, k < n → p k = true) :
    allLt n p = true := by
  unfold allLt
  rw [List.all_eq_true]
  intro k hk
  exact h k (List.mem_range.1 hk)

end SmallK

/-- `k(8,3) ≤ 60` in the relative form: the step lemma `bound_succ` applied to `bound_7_45`. -/
theorem bound_8_60 : Bound 8 60 := bound_succ bound_7_45

/-- `k(8,3) ≤ 60`. -/
theorem k83_le : k3 8 ≤ 60 := Nat.sInf_le (fun D => not_free_of_bound bound_8_60 (by simp) D)

end Erdos112
