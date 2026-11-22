module

public import Erdos112.X01Row8

@[expose] public section

/-!
# `47 ≤ k(8,3)`: an oriented graph `G46` on 46 vertices with no transitive triangle
and no independent set of 8 vertices.

Provenance: generated 2026-11-16 by code/gen_lean8.py (claude-opus-5-5, X01 session). The graph was
found by the tabu search code/tabu.c. The generator is not trusted: every property below is
checked by the Lean kernel (`decide +kernel`). Uses the checks and soundness lemmas of T10
(Erdos112/SmallLower.lean, Erdos112/SmallK73.lean) and row8/no_indep8 (Erdos112/X01Row8.lean); Tyler Orden's definitions are unchanged.
-/

namespace Erdos112
namespace X01

open SmallK

/-- The arcs of `G46`: bit `46 * x + y` is `1` iff `x → y`. -/
def G46bits : Nat :=
  895382504725495210494047436578099156983395240272504648027880717200347634727070907478872410332119077790181245479889673797207480987552399251501398503301742092689656676102782082334088576849798388118026706376429352966212689668194089030239252004801820893596151747964113789489029895366467637885862366501130640352351890425499440953708125795920069454606707214569973263874472953328844857143293297758132606652316737940034466931750246599090013081753828210103050993976954169510075132560490675356655614635752322652548600357238992661853722443200775262905799791902469330990073204379325579458444126965529953338734572508780465573503527590877060210886692

/-- The arc function of `G46`. -/
def arcG46 (x y : Nat) : Bool := Nat.testBit G46bits (46 * x + y)

theorem G46_asymm : asymmCheck arcG46 46 = true := by decide +kernel

/-- `G46` as an oriented graph on `Fin 46`. -/
def G46 : OGraph (Fin 46) := ofBool arcG46 46 G46_asymm

theorem G46_tt : ttCheck arcG46 46 = true := by decide +kernel

theorem G46_r0_0 : ∀ y, y < 6 → row8y arcG46 46 0 (y + 0) = true := by
  decide +kernel
theorem G46_r0_1 : ∀ y, y < 2 → row8y arcG46 46 0 (y + 6) = true := by
  decide +kernel
theorem G46_r0_2 : ∀ y, y < 6 → row8y arcG46 46 0 (y + 8) = true := by
  decide +kernel
theorem G46_r0_3 : ∀ y, y < 32 → row8y arcG46 46 0 (y + 14) = true := by
  decide +kernel
theorem G46_row_0 : row8 arcG46 46 0 = true := by
  rw [row8_eq]
  apply allLt_of_forall
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 6) ∨ (6 ≤ y ∧ y < 8) ∨ (8 ≤ y ∧ y < 14) ∨ (14 ≤ y ∧ y < 46))
    with h | h | h | h
  · exact chunk_spec (p := fun y => row8y arcG46 46 0 y = true) G46_r0_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 0 y = true) G46_r0_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 0 y = true) G46_r0_2 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 0 y = true) G46_r0_3 y h.1 h.2
theorem G46_r1_0 : ∀ y, y < 7 → row8y arcG46 46 1 (y + 0) = true := by
  decide +kernel
theorem G46_r1_1 : ∀ y, y < 3 → row8y arcG46 46 1 (y + 7) = true := by
  decide +kernel
theorem G46_r1_2 : ∀ y, y < 13 → row8y arcG46 46 1 (y + 10) = true := by
  decide +kernel
theorem G46_r1_3 : ∀ y, y < 23 → row8y arcG46 46 1 (y + 23) = true := by
  decide +kernel
theorem G46_row_1 : row8 arcG46 46 1 = true := by
  rw [row8_eq]
  apply allLt_of_forall
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 7) ∨ (7 ≤ y ∧ y < 10) ∨ (10 ≤ y ∧ y < 23) ∨ (23 ≤ y ∧ y < 46))
    with h | h | h | h
  · exact chunk_spec (p := fun y => row8y arcG46 46 1 y = true) G46_r1_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 1 y = true) G46_r1_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 1 y = true) G46_r1_2 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 1 y = true) G46_r1_3 y h.1 h.2
theorem G46_r2_0 : ∀ y, y < 8 → row8y arcG46 46 2 (y + 0) = true := by
  decide +kernel
theorem G46_r2_1 : ∀ y, y < 3 → row8y arcG46 46 2 (y + 8) = true := by
  decide +kernel
theorem G46_r2_2 : ∀ y, y < 12 → row8y arcG46 46 2 (y + 11) = true := by
  decide +kernel
theorem G46_r2_3 : ∀ y, y < 23 → row8y arcG46 46 2 (y + 23) = true := by
  decide +kernel
theorem G46_row_2 : row8 arcG46 46 2 = true := by
  rw [row8_eq]
  apply allLt_of_forall
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 8) ∨ (8 ≤ y ∧ y < 11) ∨ (11 ≤ y ∧ y < 23) ∨ (23 ≤ y ∧ y < 46))
    with h | h | h | h
  · exact chunk_spec (p := fun y => row8y arcG46 46 2 y = true) G46_r2_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 2 y = true) G46_r2_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 2 y = true) G46_r2_2 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 2 y = true) G46_r2_3 y h.1 h.2
theorem G46_r3_0 : ∀ y, y < 10 → row8y arcG46 46 3 (y + 0) = true := by
  decide +kernel
theorem G46_r3_1 : ∀ y, y < 7 → row8y arcG46 46 3 (y + 10) = true := by
  decide +kernel
theorem G46_r3_2 : ∀ y, y < 29 → row8y arcG46 46 3 (y + 17) = true := by
  decide +kernel
theorem G46_row_3 : row8 arcG46 46 3 = true := by
  rw [row8_eq]
  apply allLt_of_forall
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 10) ∨ (10 ≤ y ∧ y < 17) ∨ (17 ≤ y ∧ y < 46))
    with h | h | h
  · exact chunk_spec (p := fun y => row8y arcG46 46 3 y = true) G46_r3_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 3 y = true) G46_r3_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 3 y = true) G46_r3_2 y h.1 h.2
theorem G46_r4_0 : ∀ y, y < 11 → row8y arcG46 46 4 (y + 0) = true := by
  decide +kernel
theorem G46_r4_1 : ∀ y, y < 7 → row8y arcG46 46 4 (y + 11) = true := by
  decide +kernel
theorem G46_r4_2 : ∀ y, y < 28 → row8y arcG46 46 4 (y + 18) = true := by
  decide +kernel
theorem G46_row_4 : row8 arcG46 46 4 = true := by
  rw [row8_eq]
  apply allLt_of_forall
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 11) ∨ (11 ≤ y ∧ y < 18) ∨ (18 ≤ y ∧ y < 46))
    with h | h | h
  · exact chunk_spec (p := fun y => row8y arcG46 46 4 y = true) G46_r4_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 4 y = true) G46_r4_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 4 y = true) G46_r4_2 y h.1 h.2
theorem G46_r5_0 : ∀ y, y < 12 → row8y arcG46 46 5 (y + 0) = true := by
  decide +kernel
theorem G46_r5_1 : ∀ y, y < 7 → row8y arcG46 46 5 (y + 12) = true := by
  decide +kernel
theorem G46_r5_2 : ∀ y, y < 27 → row8y arcG46 46 5 (y + 19) = true := by
  decide +kernel
theorem G46_row_5 : row8 arcG46 46 5 = true := by
  rw [row8_eq]
  apply allLt_of_forall
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 12) ∨ (12 ≤ y ∧ y < 19) ∨ (19 ≤ y ∧ y < 46))
    with h | h | h
  · exact chunk_spec (p := fun y => row8y arcG46 46 5 y = true) G46_r5_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 5 y = true) G46_r5_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 5 y = true) G46_r5_2 y h.1 h.2
theorem G46_r6_0 : ∀ y, y < 13 → row8y arcG46 46 6 (y + 0) = true := by
  decide +kernel
theorem G46_r6_1 : ∀ y, y < 9 → row8y arcG46 46 6 (y + 13) = true := by
  decide +kernel
theorem G46_r6_2 : ∀ y, y < 24 → row8y arcG46 46 6 (y + 22) = true := by
  decide +kernel
theorem G46_row_6 : row8 arcG46 46 6 = true := by
  rw [row8_eq]
  apply allLt_of_forall
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 13) ∨ (13 ≤ y ∧ y < 22) ∨ (22 ≤ y ∧ y < 46))
    with h | h | h
  · exact chunk_spec (p := fun y => row8y arcG46 46 6 y = true) G46_r6_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 6 y = true) G46_r6_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 6 y = true) G46_r6_2 y h.1 h.2
theorem G46_r7_0 : ∀ y, y < 15 → row8y arcG46 46 7 (y + 0) = true := by
  decide +kernel
theorem G46_r7_1 : ∀ y, y < 31 → row8y arcG46 46 7 (y + 15) = true := by
  decide +kernel
theorem G46_row_7 : row8 arcG46 46 7 = true := by
  rw [row8_eq]
  apply allLt_of_forall
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 15) ∨ (15 ≤ y ∧ y < 46))
    with h | h
  · exact chunk_spec (p := fun y => row8y arcG46 46 7 y = true) G46_r7_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 7 y = true) G46_r7_1 y h.1 h.2
theorem G46_r8_0 : ∀ y, y < 19 → row8y arcG46 46 8 (y + 0) = true := by
  decide +kernel
theorem G46_r8_1 : ∀ y, y < 27 → row8y arcG46 46 8 (y + 19) = true := by
  decide +kernel
theorem G46_row_8 : row8 arcG46 46 8 = true := by
  rw [row8_eq]
  apply allLt_of_forall
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 19) ∨ (19 ≤ y ∧ y < 46))
    with h | h
  · exact chunk_spec (p := fun y => row8y arcG46 46 8 y = true) G46_r8_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 8 y = true) G46_r8_1 y h.1 h.2
theorem G46_r9_0 : ∀ y, y < 25 → row8y arcG46 46 9 (y + 0) = true := by
  decide +kernel
theorem G46_r9_1 : ∀ y, y < 21 → row8y arcG46 46 9 (y + 25) = true := by
  decide +kernel
theorem G46_row_9 : row8 arcG46 46 9 = true := by
  rw [row8_eq]
  apply allLt_of_forall
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 25) ∨ (25 ≤ y ∧ y < 46))
    with h | h
  · exact chunk_spec (p := fun y => row8y arcG46 46 9 y = true) G46_r9_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row8y arcG46 46 9 y = true) G46_r9_1 y h.1 h.2
theorem G46_rows_0 : ∀ x, x < 1 → row8 arcG46 46 (x + 10) = true := by
  decide +kernel
theorem G46_rows_1 : ∀ x, x < 1 → row8 arcG46 46 (x + 11) = true := by
  decide +kernel
theorem G46_rows_2 : ∀ x, x < 1 → row8 arcG46 46 (x + 12) = true := by
  decide +kernel
theorem G46_rows_3 : ∀ x, x < 1 → row8 arcG46 46 (x + 13) = true := by
  decide +kernel
theorem G46_rows_4 : ∀ x, x < 1 → row8 arcG46 46 (x + 14) = true := by
  decide +kernel
theorem G46_rows_5 : ∀ x, x < 2 → row8 arcG46 46 (x + 15) = true := by
  decide +kernel
theorem G46_rows_6 : ∀ x, x < 3 → row8 arcG46 46 (x + 17) = true := by
  decide +kernel
theorem G46_rows_7 : ∀ x, x < 5 → row8 arcG46 46 (x + 20) = true := by
  decide +kernel
theorem G46_rows_8 : ∀ x, x < 21 → row8 arcG46 46 (x + 25) = true := by
  decide +kernel

theorem G46_chunk {lo len : Nat} (h : ∀ x, x < len → row8 arcG46 46 (x + lo) = true) :
    ∀ x, lo ≤ x → x < lo + len → row8 arcG46 46 x = true := chunk_spec h

theorem G46_rows : ∀ x, x < 46 → row8 arcG46 46 x = true := by
  intro x hx
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ (10 ≤ x ∧ x < 11) ∨ (11 ≤ x ∧ x < 12) ∨ (12 ≤ x ∧ x < 13) ∨ (13 ≤ x ∧ x < 14) ∨ (14 ≤ x ∧ x < 15) ∨ (15 ≤ x ∧ x < 17) ∨ (17 ≤ x ∧ x < 20) ∨ (20 ≤ x ∧ x < 25) ∨ (25 ≤ x ∧ x < 46))
    with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact G46_row_0
  · subst h; exact G46_row_1
  · subst h; exact G46_row_2
  · subst h; exact G46_row_3
  · subst h; exact G46_row_4
  · subst h; exact G46_row_5
  · subst h; exact G46_row_6
  · subst h; exact G46_row_7
  · subst h; exact G46_row_8
  · subst h; exact G46_row_9
  · exact G46_chunk G46_rows_0 x h.1 h.2
  · exact G46_chunk G46_rows_1 x h.1 h.2
  · exact G46_chunk G46_rows_2 x h.1 h.2
  · exact G46_chunk G46_rows_3 x h.1 h.2
  · exact G46_chunk G46_rows_4 x h.1 h.2
  · exact G46_chunk G46_rows_5 x h.1 h.2
  · exact G46_chunk G46_rows_6 x h.1 h.2
  · exact G46_chunk G46_rows_7 x h.1 h.2
  · exact G46_chunk G46_rows_8 x h.1 h.2

/-- `G46` is `{I_8, L_3}`-free. -/
theorem G46_free : G46.Free 8 :=
  ⟨noTT_of_check G46_asymm G46_tt, no_indep8 G46_asymm G46_rows⟩

end X01

open SmallK X01 in
/-- `k(8,3) ≥ 47`: the oriented graph `G46` on 46 vertices is `{I_8, L_3}`-free. -/
theorem k83_ge_47 : 47 ≤ k3 8 := by
  unfold k3
  apply le_csInf
  · exact ⟨60, fun D => not_free_of_bound bound_8_60 (by simp) D⟩
  · intro k hk
    by_contra hlt
    obtain ⟨D, hD⟩ := exists_free_of_le_of_free (show k ≤ 46 by omega) G46_free
    exact hk D hD

/-- `47 ≤ k(8,3) ≤ 60`. -/
theorem k83_bounds_47 : 47 ≤ k3 8 ∧ k3 8 ≤ 60 := ⟨k83_ge_47, k83_le⟩

end Erdos112
