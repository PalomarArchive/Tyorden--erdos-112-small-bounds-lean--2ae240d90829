module

public import Erdos112.SmallK73

@[expose] public section

/-!
# `39 ≤ k(7,3)`: an oriented graph `G38` on 38 vertices with no transitive triangle
and no independent set of 7 vertices.

Provenance: generated 2026-11-16 by gen_lean.py (claude-opus-5-5, X01 session). The graph was
found by the tabu search code/tabu.c. The generator is not trusted: every property below is
checked by the Lean kernel (`decide +kernel`). Uses the checks and soundness lemmas of T10
(Erdos112/SmallLower.lean and Erdos112/SmallK73.lean); Tyler Orden's definitions are unchanged.
-/

namespace Erdos112
namespace X01

open SmallK

/-- The arcs of `G38`: bit `38 * x + y` is `1` iff `x → y`. -/
def G38bits : Nat :=
  92693310679778874478323911072700542654760303857479567631245378979122185270950572570790668084827096796702473751103345114322771150138809763934217256084604912871323199778266453051999347881239888969986459391382067327273116603910439592588684300618644577750694526690637285551281935735831055258402011966414882627643692395355678302340642591500987648653336825740039181659428035916701553893218650309181843509981394904279312763262116178526666848

/-- The arc function of `G38`. -/
def arcG38 (x y : Nat) : Bool := Nat.testBit G38bits (38 * x + y)

theorem G38_asymm : asymmCheck arcG38 38 = true := by decide +kernel

/-- `G38` as an oriented graph on `Fin 38`. -/
def G38 : OGraph (Fin 38) := ofBool arcG38 38 G38_asymm

theorem G38_tt : ttCheck arcG38 38 = true := by decide +kernel

theorem G38_rows_0 : ∀ x, x < 1 → row7 arcG38 38 (x + 0) = true := by
  decide +kernel
theorem G38_rows_1 : ∀ x, x < 1 → row7 arcG38 38 (x + 1) = true := by
  decide +kernel
theorem G38_rows_2 : ∀ x, x < 1 → row7 arcG38 38 (x + 2) = true := by
  decide +kernel
theorem G38_rows_3 : ∀ x, x < 2 → row7 arcG38 38 (x + 3) = true := by
  decide +kernel
theorem G38_rows_4 : ∀ x, x < 1 → row7 arcG38 38 (x + 5) = true := by
  decide +kernel
theorem G38_rows_5 : ∀ x, x < 1 → row7 arcG38 38 (x + 6) = true := by
  decide +kernel
theorem G38_rows_6 : ∀ x, x < 2 → row7 arcG38 38 (x + 7) = true := by
  decide +kernel
theorem G38_rows_7 : ∀ x, x < 2 → row7 arcG38 38 (x + 9) = true := by
  decide +kernel
theorem G38_rows_8 : ∀ x, x < 4 → row7 arcG38 38 (x + 11) = true := by
  decide +kernel
theorem G38_rows_9 : ∀ x, x < 23 → row7 arcG38 38 (x + 15) = true := by
  decide +kernel

theorem G38_chunk {lo len : Nat} (h : ∀ x, x < len → row7 arcG38 38 (x + lo) = true) :
    ∀ x, lo ≤ x → x < lo + len → row7 arcG38 38 x = true := chunk_spec h

theorem G38_rows : ∀ x, x < 38 → row7 arcG38 38 x = true := by
  intro x hx
  rcases (by omega : (0 ≤ x ∧ x < 1) ∨ (1 ≤ x ∧ x < 2) ∨ (2 ≤ x ∧ x < 3) ∨ (3 ≤ x ∧ x < 5) ∨ (5 ≤ x ∧ x < 6) ∨ (6 ≤ x ∧ x < 7) ∨ (7 ≤ x ∧ x < 9) ∨ (9 ≤ x ∧ x < 11) ∨ (11 ≤ x ∧ x < 15) ∨ (15 ≤ x ∧ x < 38))
    with h | h | h | h | h | h | h | h | h | h
  · exact G38_chunk G38_rows_0 x h.1 h.2
  · exact G38_chunk G38_rows_1 x h.1 h.2
  · exact G38_chunk G38_rows_2 x h.1 h.2
  · exact G38_chunk G38_rows_3 x h.1 h.2
  · exact G38_chunk G38_rows_4 x h.1 h.2
  · exact G38_chunk G38_rows_5 x h.1 h.2
  · exact G38_chunk G38_rows_6 x h.1 h.2
  · exact G38_chunk G38_rows_7 x h.1 h.2
  · exact G38_chunk G38_rows_8 x h.1 h.2
  · exact G38_chunk G38_rows_9 x h.1 h.2

/-- `G38` is `{I_7, L_3}`-free. -/
theorem G38_free : G38.Free 7 :=
  ⟨noTT_of_check G38_asymm G38_tt, no_indep7 G38_asymm G38_rows⟩

end X01

open SmallK X01 in
/-- `k(7,3) ≥ 39`: the oriented graph `G38` on 38 vertices is `{I_7, L_3}`-free. -/
theorem k73_ge_39 : 39 ≤ k3 7 := by
  unfold k3
  apply le_csInf
  · exact ⟨45, fun D => not_free_of_bound bound_7_45 (by simp) D⟩
  · intro k hk
    by_contra hlt
    obtain ⟨D, hD⟩ := exists_free_of_le_of_free (show k ≤ 38 by omega) G38_free
    exact hk D hD

/-- `39 ≤ k(7,3) ≤ 45`. -/
theorem k73_bounds_39 : 39 ≤ k3 7 ∧ k3 7 ≤ 45 := ⟨k73_ge_39, k73_le⟩

end Erdos112
