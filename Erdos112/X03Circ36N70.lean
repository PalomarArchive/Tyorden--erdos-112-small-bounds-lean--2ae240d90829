module

public import Erdos112.X03KMRec
public import Erdos112.SmallK73

@[expose] public section

/-!
# `71 ≤ k(3,6)`: a circulant on 70 vertices with no transitive tournament on 6 vertices and no
independent set of 3 vertices

Provenance: generated 2026-11-17 by gen_circ.py (claude-opus-5-5, X03 item I14). The generator is not trusted:
the kernel checks every property (`decide +kernel`). The checks reuse T10's Boolean framework.
-/

namespace Erdos112
namespace X03Circ36N70

open SmallK OGraph

/-- The independent-set check for fixed smallest vertices `v1 < v2`. -/
def rowy (a : Nat → Nat → Bool) (N : Nat) (v1 v2 : Nat) : Bool :=
  !(decide (v1 < v2) && nadj a v1 v2) ||
  allLt N fun v3 => !(decide (v2 < v3) && (nadj a v1 v3 && nadj a v2 v3))

def row (a : Nat → Nat → Bool) (N : Nat) (v1 : Nat) : Bool := allLt N (rowy a N v1)

theorem no_indep {a : Nat → Nat → Bool} {N : Nat} (h : asymmCheck a N = true)
    (hc : ∀ x, x < N → row a N x = true) :
    ∀ T : Finset (Fin N), (ofBool a N h).IsIndep T → T.card ≠ 3 := by
  intro T hT hm
  obtain ⟨f, hlt, hn⟩ := sorted_of_indep hT hm
  have s1 := allLt_spec (hc _ (f 0).isLt) _ (f 1).isLt
  unfold rowy at s1
  have s2 := allLt_spec
    (or_step s1 (by rw [decide_eq_true (hlt 0 1 (by decide)), hn]; rfl)) _ (f 2).isLt
  rw [decide_eq_true (hlt 1 2 (by decide))] at s2
  simp [hn] at s2

/-- The transitive-tournament check for a fixed first vertex `v1`. -/
def ttx (a : Nat → Nat → Bool) (N : Nat) (v1 : Nat) : Bool :=
  allLt N fun v2 => !(a v1 v2) ||
  allLt N fun v3 => !(a v1 v3) || !(a v2 v3) ||
  allLt N fun v4 => !(a v1 v4) || !(a v2 v4) || !(a v3 v4) ||
  allLt N fun v5 => !(a v1 v5) || !(a v2 v5) || !(a v3 v5) || !(a v4 v5) ||
  allLt N fun v6 => !(a v1 v6) || !(a v2 v6) || !(a v3 v6) || !(a v4 v6) || !(a v5 v6)

/-- The same check with the first two vertices fixed. -/
def ttxy (a : Nat → Nat → Bool) (N : Nat) (v1 v2 : Nat) : Bool :=
  !(a v1 v2) ||
  allLt N fun v3 => !(a v1 v3) || !(a v2 v3) ||
  allLt N fun v4 => !(a v1 v4) || !(a v2 v4) || !(a v3 v4) ||
  allLt N fun v5 => !(a v1 v5) || !(a v2 v5) || !(a v3 v5) || !(a v4 v5) ||
  allLt N fun v6 => !(a v1 v6) || !(a v2 v6) || !(a v3 v6) || !(a v4 v6) || !(a v5 v6)

theorem ttx_eq (a : Nat → Nat → Bool) (N v1 : Nat) : ttx a N v1 = allLt N (ttxy a N v1) := rfl

theorem noTT_of_check {a : Nat → Nat → Bool} {N : Nat} (h : asymmCheck a N = true)
    (ht : ∀ x, x < N → ttx a N x = true) : ¬ (ofBool a N h).HasTTm 6 := by
  rintro ⟨f, hf⟩
  have h0_1 : a (f 0).val (f 1).val = true := hf 0 1 (by decide)
  have h0_2 : a (f 0).val (f 2).val = true := hf 0 2 (by decide)
  have h1_2 : a (f 1).val (f 2).val = true := hf 1 2 (by decide)
  have h0_3 : a (f 0).val (f 3).val = true := hf 0 3 (by decide)
  have h1_3 : a (f 1).val (f 3).val = true := hf 1 3 (by decide)
  have h2_3 : a (f 2).val (f 3).val = true := hf 2 3 (by decide)
  have h0_4 : a (f 0).val (f 4).val = true := hf 0 4 (by decide)
  have h1_4 : a (f 1).val (f 4).val = true := hf 1 4 (by decide)
  have h2_4 : a (f 2).val (f 4).val = true := hf 2 4 (by decide)
  have h3_4 : a (f 3).val (f 4).val = true := hf 3 4 (by decide)
  have h0_5 : a (f 0).val (f 5).val = true := hf 0 5 (by decide)
  have h1_5 : a (f 1).val (f 5).val = true := hf 1 5 (by decide)
  have h2_5 : a (f 2).val (f 5).val = true := hf 2 5 (by decide)
  have h3_5 : a (f 3).val (f 5).val = true := hf 3 5 (by decide)
  have h4_5 : a (f 4).val (f 5).val = true := hf 4 5 (by decide)
  have s0 := ht _ (f 0).isLt
  unfold ttx at s0
  have s1 := allLt_spec s0 _ (f 1).isLt
  simp only [h0_1, Bool.not_true, Bool.false_or] at s1
  have s2 := allLt_spec s1 _ (f 2).isLt
  simp only [h0_2, h1_2, Bool.not_true, Bool.false_or] at s2
  have s3 := allLt_spec s2 _ (f 3).isLt
  simp only [h0_3, h1_3, h2_3, Bool.not_true, Bool.false_or] at s3
  have s4 := allLt_spec s3 _ (f 4).isLt
  simp only [h0_4, h1_4, h2_4, h3_4, Bool.not_true, Bool.false_or] at s4
  have s5 := allLt_spec s4 _ (f 5).isLt
  simp [h0_5, h1_5, h2_5, h3_5, h4_5] at s5

theorem row_eq (a : Nat → Nat → Bool) (N x : Nat) : row a N x = allLt N (rowy a N x) := rfl

theorem allLt_of_forall_ {n : Nat} {p : Nat → Bool} (h : ∀ k, k < n → p k = true) :
    allLt n p = true := by
  unfold allLt
  rw [List.all_eq_true]
  intro k hk
  exact h k (List.mem_range.1 hk)

/-- The circulant on `ℤ/70` with arcs `x → x + s`, `s ∈ {1, 2, 7, 8, 14, 15, 16, 17, 21, 24, 26, 29, 30, 32, 37, 39, 45, 47, 48, 52, 60, 61, 64}`. -/
def arcC (x y : Nat) : Bool :=
  diffMod 70 x y == 1 || diffMod 70 x y == 2 || diffMod 70 x y == 7 || diffMod 70 x y == 8 || diffMod 70 x y == 14 || diffMod 70 x y == 15 ||
  diffMod 70 x y == 16 || diffMod 70 x y == 17 || diffMod 70 x y == 21 || diffMod 70 x y == 24 || diffMod 70 x y == 26 || diffMod 70 x y == 29 ||
  diffMod 70 x y == 30 || diffMod 70 x y == 32 || diffMod 70 x y == 37 || diffMod 70 x y == 39 || diffMod 70 x y == 45 || diffMod 70 x y == 47 ||
  diffMod 70 x y == 48 || diffMod 70 x y == 52 || diffMod 70 x y == 60 || diffMod 70 x y == 61 || diffMod 70 x y == 64

theorem C_asymm : asymmCheck arcC 70 = true := by decide +kernel

def C : OGraph (Fin 70) := ofBool arcC 70 C_asymm

theorem I_g0 : ∀ x, x < 70 → row arcC 70 (x + 0) = true := by
  decide +kernel
theorem I_all : ∀ x, x < 70 → row arcC 70 x = true := by
  intro x hx
  rcases (by omega : (0 ≤ x ∧ x < 70))
    with h
  · exact chunk_spec (p := fun x => row arcC 70 x = true) I_g0 x h.1 h.2

theorem T_g0 : ∀ x, x < 1 → ttx arcC 70 (x + 0) = true := by
  decide +kernel
theorem T_g1 : ∀ x, x < 1 → ttx arcC 70 (x + 1) = true := by
  decide +kernel
theorem T_g2 : ∀ x, x < 1 → ttx arcC 70 (x + 2) = true := by
  decide +kernel
theorem T_g3 : ∀ x, x < 1 → ttx arcC 70 (x + 3) = true := by
  decide +kernel
theorem T_g4 : ∀ x, x < 1 → ttx arcC 70 (x + 4) = true := by
  decide +kernel
theorem T_g5 : ∀ x, x < 1 → ttx arcC 70 (x + 5) = true := by
  decide +kernel
theorem T_g6 : ∀ x, x < 1 → ttx arcC 70 (x + 6) = true := by
  decide +kernel
theorem T_g7 : ∀ x, x < 1 → ttx arcC 70 (x + 7) = true := by
  decide +kernel
theorem T_g8 : ∀ x, x < 1 → ttx arcC 70 (x + 8) = true := by
  decide +kernel
theorem T_g9 : ∀ x, x < 1 → ttx arcC 70 (x + 9) = true := by
  decide +kernel
theorem T_g10 : ∀ x, x < 1 → ttx arcC 70 (x + 10) = true := by
  decide +kernel
theorem T_g11 : ∀ x, x < 1 → ttx arcC 70 (x + 11) = true := by
  decide +kernel
theorem T_g12 : ∀ x, x < 1 → ttx arcC 70 (x + 12) = true := by
  decide +kernel
theorem T_g13 : ∀ x, x < 1 → ttx arcC 70 (x + 13) = true := by
  decide +kernel
theorem T_g14 : ∀ x, x < 1 → ttx arcC 70 (x + 14) = true := by
  decide +kernel
theorem T_g15 : ∀ x, x < 1 → ttx arcC 70 (x + 15) = true := by
  decide +kernel
theorem T_g16 : ∀ x, x < 1 → ttx arcC 70 (x + 16) = true := by
  decide +kernel
theorem T_g17 : ∀ x, x < 1 → ttx arcC 70 (x + 17) = true := by
  decide +kernel
theorem T_g18 : ∀ x, x < 1 → ttx arcC 70 (x + 18) = true := by
  decide +kernel
theorem T_g19 : ∀ x, x < 1 → ttx arcC 70 (x + 19) = true := by
  decide +kernel
theorem T_g20 : ∀ x, x < 1 → ttx arcC 70 (x + 20) = true := by
  decide +kernel
theorem T_g21 : ∀ x, x < 1 → ttx arcC 70 (x + 21) = true := by
  decide +kernel
theorem T_g22 : ∀ x, x < 1 → ttx arcC 70 (x + 22) = true := by
  decide +kernel
theorem T_g23 : ∀ x, x < 1 → ttx arcC 70 (x + 23) = true := by
  decide +kernel
theorem T_g24 : ∀ x, x < 1 → ttx arcC 70 (x + 24) = true := by
  decide +kernel
theorem T_g25 : ∀ x, x < 1 → ttx arcC 70 (x + 25) = true := by
  decide +kernel
theorem T_g26 : ∀ x, x < 1 → ttx arcC 70 (x + 26) = true := by
  decide +kernel
theorem T_g27 : ∀ x, x < 1 → ttx arcC 70 (x + 27) = true := by
  decide +kernel
theorem T_g28 : ∀ x, x < 1 → ttx arcC 70 (x + 28) = true := by
  decide +kernel
theorem T_g29 : ∀ x, x < 1 → ttx arcC 70 (x + 29) = true := by
  decide +kernel
theorem T_g30 : ∀ x, x < 1 → ttx arcC 70 (x + 30) = true := by
  decide +kernel
theorem T_g31 : ∀ x, x < 1 → ttx arcC 70 (x + 31) = true := by
  decide +kernel
theorem T_g32 : ∀ x, x < 1 → ttx arcC 70 (x + 32) = true := by
  decide +kernel
theorem T_g33 : ∀ x, x < 1 → ttx arcC 70 (x + 33) = true := by
  decide +kernel
theorem T_g34 : ∀ x, x < 1 → ttx arcC 70 (x + 34) = true := by
  decide +kernel
theorem T_g35 : ∀ x, x < 1 → ttx arcC 70 (x + 35) = true := by
  decide +kernel
theorem T_g36 : ∀ x, x < 1 → ttx arcC 70 (x + 36) = true := by
  decide +kernel
theorem T_g37 : ∀ x, x < 1 → ttx arcC 70 (x + 37) = true := by
  decide +kernel
theorem T_g38 : ∀ x, x < 1 → ttx arcC 70 (x + 38) = true := by
  decide +kernel
theorem T_g39 : ∀ x, x < 1 → ttx arcC 70 (x + 39) = true := by
  decide +kernel
theorem T_g40 : ∀ x, x < 1 → ttx arcC 70 (x + 40) = true := by
  decide +kernel
theorem T_g41 : ∀ x, x < 1 → ttx arcC 70 (x + 41) = true := by
  decide +kernel
theorem T_g42 : ∀ x, x < 1 → ttx arcC 70 (x + 42) = true := by
  decide +kernel
theorem T_g43 : ∀ x, x < 1 → ttx arcC 70 (x + 43) = true := by
  decide +kernel
theorem T_g44 : ∀ x, x < 1 → ttx arcC 70 (x + 44) = true := by
  decide +kernel
theorem T_g45 : ∀ x, x < 1 → ttx arcC 70 (x + 45) = true := by
  decide +kernel
theorem T_g46 : ∀ x, x < 1 → ttx arcC 70 (x + 46) = true := by
  decide +kernel
theorem T_g47 : ∀ x, x < 1 → ttx arcC 70 (x + 47) = true := by
  decide +kernel
theorem T_g48 : ∀ x, x < 1 → ttx arcC 70 (x + 48) = true := by
  decide +kernel
theorem T_g49 : ∀ x, x < 1 → ttx arcC 70 (x + 49) = true := by
  decide +kernel
theorem T_g50 : ∀ x, x < 1 → ttx arcC 70 (x + 50) = true := by
  decide +kernel
theorem T_g51 : ∀ x, x < 1 → ttx arcC 70 (x + 51) = true := by
  decide +kernel
theorem T_g52 : ∀ x, x < 1 → ttx arcC 70 (x + 52) = true := by
  decide +kernel
theorem T_g53 : ∀ x, x < 1 → ttx arcC 70 (x + 53) = true := by
  decide +kernel
theorem T_g54 : ∀ x, x < 1 → ttx arcC 70 (x + 54) = true := by
  decide +kernel
theorem T_g55 : ∀ x, x < 1 → ttx arcC 70 (x + 55) = true := by
  decide +kernel
theorem T_g56 : ∀ x, x < 1 → ttx arcC 70 (x + 56) = true := by
  decide +kernel
theorem T_g57 : ∀ x, x < 1 → ttx arcC 70 (x + 57) = true := by
  decide +kernel
theorem T_g58 : ∀ x, x < 1 → ttx arcC 70 (x + 58) = true := by
  decide +kernel
theorem T_g59 : ∀ x, x < 1 → ttx arcC 70 (x + 59) = true := by
  decide +kernel
theorem T_g60 : ∀ x, x < 1 → ttx arcC 70 (x + 60) = true := by
  decide +kernel
theorem T_g61 : ∀ x, x < 1 → ttx arcC 70 (x + 61) = true := by
  decide +kernel
theorem T_g62 : ∀ x, x < 1 → ttx arcC 70 (x + 62) = true := by
  decide +kernel
theorem T_g63 : ∀ x, x < 1 → ttx arcC 70 (x + 63) = true := by
  decide +kernel
theorem T_g64 : ∀ x, x < 1 → ttx arcC 70 (x + 64) = true := by
  decide +kernel
theorem T_g65 : ∀ x, x < 1 → ttx arcC 70 (x + 65) = true := by
  decide +kernel
theorem T_g66 : ∀ x, x < 1 → ttx arcC 70 (x + 66) = true := by
  decide +kernel
theorem T_g67 : ∀ x, x < 1 → ttx arcC 70 (x + 67) = true := by
  decide +kernel
theorem T_g68 : ∀ x, x < 1 → ttx arcC 70 (x + 68) = true := by
  decide +kernel
theorem T_g69 : ∀ x, x < 1 → ttx arcC 70 (x + 69) = true := by
  decide +kernel
theorem T_all : ∀ x, x < 70 → ttx arcC 70 x = true := by
  intro x hx
  rcases (by omega : (0 ≤ x ∧ x < 1) ∨ (1 ≤ x ∧ x < 2) ∨ (2 ≤ x ∧ x < 3) ∨ (3 ≤ x ∧ x < 4) ∨ (4 ≤ x ∧ x < 5) ∨ (5 ≤ x ∧ x < 6) ∨ (6 ≤ x ∧ x < 7) ∨ (7 ≤ x ∧ x < 8) ∨ (8 ≤ x ∧ x < 9) ∨ (9 ≤ x ∧ x < 10) ∨ (10 ≤ x ∧ x < 11) ∨ (11 ≤ x ∧ x < 12) ∨ (12 ≤ x ∧ x < 13) ∨ (13 ≤ x ∧ x < 14) ∨ (14 ≤ x ∧ x < 15) ∨ (15 ≤ x ∧ x < 16) ∨ (16 ≤ x ∧ x < 17) ∨ (17 ≤ x ∧ x < 18) ∨ (18 ≤ x ∧ x < 19) ∨ (19 ≤ x ∧ x < 20) ∨ (20 ≤ x ∧ x < 21) ∨ (21 ≤ x ∧ x < 22) ∨ (22 ≤ x ∧ x < 23) ∨ (23 ≤ x ∧ x < 24) ∨ (24 ≤ x ∧ x < 25) ∨ (25 ≤ x ∧ x < 26) ∨ (26 ≤ x ∧ x < 27) ∨ (27 ≤ x ∧ x < 28) ∨ (28 ≤ x ∧ x < 29) ∨ (29 ≤ x ∧ x < 30) ∨ (30 ≤ x ∧ x < 31) ∨ (31 ≤ x ∧ x < 32) ∨ (32 ≤ x ∧ x < 33) ∨ (33 ≤ x ∧ x < 34) ∨ (34 ≤ x ∧ x < 35) ∨ (35 ≤ x ∧ x < 36) ∨ (36 ≤ x ∧ x < 37) ∨ (37 ≤ x ∧ x < 38) ∨ (38 ≤ x ∧ x < 39) ∨ (39 ≤ x ∧ x < 40) ∨ (40 ≤ x ∧ x < 41) ∨ (41 ≤ x ∧ x < 42) ∨ (42 ≤ x ∧ x < 43) ∨ (43 ≤ x ∧ x < 44) ∨ (44 ≤ x ∧ x < 45) ∨ (45 ≤ x ∧ x < 46) ∨ (46 ≤ x ∧ x < 47) ∨ (47 ≤ x ∧ x < 48) ∨ (48 ≤ x ∧ x < 49) ∨ (49 ≤ x ∧ x < 50) ∨ (50 ≤ x ∧ x < 51) ∨ (51 ≤ x ∧ x < 52) ∨ (52 ≤ x ∧ x < 53) ∨ (53 ≤ x ∧ x < 54) ∨ (54 ≤ x ∧ x < 55) ∨ (55 ≤ x ∧ x < 56) ∨ (56 ≤ x ∧ x < 57) ∨ (57 ≤ x ∧ x < 58) ∨ (58 ≤ x ∧ x < 59) ∨ (59 ≤ x ∧ x < 60) ∨ (60 ≤ x ∧ x < 61) ∨ (61 ≤ x ∧ x < 62) ∨ (62 ≤ x ∧ x < 63) ∨ (63 ≤ x ∧ x < 64) ∨ (64 ≤ x ∧ x < 65) ∨ (65 ≤ x ∧ x < 66) ∨ (66 ≤ x ∧ x < 67) ∨ (67 ≤ x ∧ x < 68) ∨ (68 ≤ x ∧ x < 69) ∨ (69 ≤ x ∧ x < 70))
    with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g0 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g1 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g2 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g3 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g4 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g5 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g6 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g7 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g8 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g9 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g10 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g11 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g12 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g13 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g14 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g15 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g16 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g17 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g18 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g19 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g20 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g21 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g22 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g23 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g24 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g25 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g26 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g27 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g28 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g29 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g30 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g31 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g32 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g33 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g34 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g35 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g36 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g37 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g38 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g39 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g40 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g41 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g42 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g43 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g44 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g45 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g46 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g47 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g48 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g49 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g50 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g51 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g52 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g53 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g54 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g55 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g56 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g57 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g58 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g59 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g60 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g61 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g62 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g63 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g64 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g65 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g66 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g67 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g68 x h.1 h.2
  · exact chunk_spec (p := fun x => ttx arcC 70 x = true) T_g69 x h.1 h.2

/-- The circulant has no transitive tournament on 6 vertices and no independent set of 3. -/
theorem C_freeM : C.FreeM 3 6 := ⟨noTT_of_check C_asymm T_all, no_indep C_asymm I_all⟩

end X03Circ36N70

open X03Circ36N70 in
/-- `71 ≤ k(3,6)`. -/
theorem km36_ge_71 : 71 ≤ km 3 6 := by
  unfold km
  apply le_csInf
  · exact ⟨kmBound 3 6, fun D => not_freeM_of_boundM (boundM_kmBound 3 6) (by simp) D⟩
  · intro k hk
    by_contra hlt
    obtain ⟨D, hD⟩ := exists_freeM_restrict (show k ≤ 70 by omega) C_freeM
    exact hk D hD

end Erdos112
