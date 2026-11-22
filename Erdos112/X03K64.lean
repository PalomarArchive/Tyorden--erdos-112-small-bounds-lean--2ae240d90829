module

public import Erdos112.X03KNM
public import Erdos112.SmallK73

@[expose] public section

/-!
# `78 ≤ k(6,4)`: a circulant on 77 vertices with no transitive tournament on 4 vertices and no
independent set of 6 vertices

Provenance: generated 2026-11-17 by gen_c77.py (claude-opus-5-5, X03 item 2) from the circulant of
X01_new_result/data/k64_77 (found by X01's circ.c). The generator is not trusted: the kernel checks
every property (`decide +kernel`). The checks reuse T10's Boolean framework (Erdos112/SmallLower.lean).
-/

namespace Erdos112
namespace X03

open SmallK OGraph

/-- The body of `row6` for a fixed second vertex `y`. -/
def row6y (a : Nat → Nat → Bool) (N : Nat) (x y : Nat) : Bool :=
  !(decide (x < y) && nadj a x y) ||
  allLt N fun z => !(decide (y < z) && (nadj a x z && nadj a y z)) ||
  allLt N fun w => !(decide (z < w) && (nadj a x w && nadj a y w && nadj a z w)) ||
  allLt N fun v => !(decide (w < v) &&
    (nadj a x v && nadj a y v && nadj a z v && nadj a w v)) ||
  allLt N fun u => !(decide (v < u) &&
    (nadj a x u && nadj a y u && nadj a z u && nadj a w u && nadj a v u))

/-- The levels 2 to 6 of the independent-set check for a fixed smallest vertex `x`. -/
def row6 (a : Nat → Nat → Bool) (N : Nat) (x : Nat) : Bool := allLt N (row6y a N x)

theorem no_indep6 {a : Nat → Nat → Bool} {N : Nat} (h : asymmCheck a N = true)
    (hc : ∀ x, x < N → row6 a N x = true) :
    ∀ T : Finset (Fin N), (ofBool a N h).IsIndep T → T.card ≠ 6 := by
  intro T hT hm
  obtain ⟨f, hlt, hn⟩ := sorted_of_indep hT hm
  have s1 := allLt_spec (hc _ (f 0).isLt) _ (f 1).isLt
  unfold row6y at s1
  have s2 := allLt_spec (or_step s1 (by rw [decide_eq_true (hlt 0 1 (by decide)), hn]; rfl))
    _ (f 2).isLt
  have s3 := allLt_spec (or_step s2 (by rw [decide_eq_true (hlt 1 2 (by decide)), hn, hn]; rfl))
    _ (f 3).isLt
  have s4 := allLt_spec
    (or_step s3 (by rw [decide_eq_true (hlt 2 3 (by decide)), hn, hn, hn]; rfl)) _ (f 4).isLt
  have s5 := allLt_spec
    (or_step s4 (by rw [decide_eq_true (hlt 3 4 (by decide)), hn, hn, hn, hn]; rfl)) _ (f 5).isLt
  rw [decide_eq_true (hlt 4 5 (by decide))] at s5
  simp [hn] at s5

/-- No transitive tournament on 4 vertices: whenever `x → y`, `x → z`, `y → z`, there is no `w`
with `x → w`, `y → w`, `z → w`. -/
def tt4Check (a : Nat → Nat → Bool) (N : Nat) : Bool :=
  allLt N fun x => allLt N fun y => !(a x y) || allLt N fun z => !(a x z) || !(a y z) ||
    allLt N fun w => !(a x w) || !(a y w) || !(a z w)

theorem noTT4_of_check {a : Nat → Nat → Bool} {N : Nat} (h : asymmCheck a N = true)
    (ht : tt4Check a N = true) : ¬ (ofBool a N h).HasTTm 4 := by
  rintro ⟨f, hf⟩
  have h01 : a (f 0).val (f 1).val = true := hf 0 1 (by decide)
  have h02 : a (f 0).val (f 2).val = true := hf 0 2 (by decide)
  have h12 : a (f 1).val (f 2).val = true := hf 1 2 (by decide)
  have h03 : a (f 0).val (f 3).val = true := hf 0 3 (by decide)
  have h13 : a (f 1).val (f 3).val = true := hf 1 3 (by decide)
  have h23 : a (f 2).val (f 3).val = true := hf 2 3 (by decide)
  have s1 := allLt_spec (allLt_spec ht _ (f 0).isLt) _ (f 1).isLt
  have s2 := allLt_spec (or_step s1 h01) _ (f 2).isLt
  simp only [h02, h12, Bool.not_true, Bool.false_or] at s2
  have s3 := allLt_spec s2 _ (f 3).isLt
  simp [h03, h13, h23] at s3

/-- `FreeM` passes to the first `k` vertices. -/
theorem exists_freeM_of_le {n m N k : ℕ} (hk : k ≤ N) {D : OGraph (Fin N)}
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

theorem row6_eq (a : Nat → Nat → Bool) (N x : Nat) : row6 a N x = allLt N (row6y a N x) := rfl

theorem allLt_of_forall' {n : Nat} {p : Nat → Bool} (h : ∀ k, k < n → p k = true) :
    allLt n p = true := by
  unfold allLt
  rw [List.all_eq_true]
  intro k hk
  exact h k (List.mem_range.1 hk)

/-- The circulant on `ℤ/77` with arcs `x → x + s`, `s ∈ {3, 11, 14, 19, 20, 22, 30, 35, 36, 40, 44, 46, 52, 64, 68, 75}`. -/
def arcC77 (x y : Nat) : Bool :=
  diffMod 77 x y == 3 || diffMod 77 x y == 11 || diffMod 77 x y == 14 || diffMod 77 x y == 19 || diffMod 77 x y == 20 || diffMod 77 x y == 22 || diffMod 77 x y == 30 || diffMod 77 x y == 35 || diffMod 77 x y == 36 || diffMod 77 x y == 40 || diffMod 77 x y == 44 || diffMod 77 x y == 46 || diffMod 77 x y == 52 || diffMod 77 x y == 64 || diffMod 77 x y == 68 || diffMod 77 x y == 75

theorem C77_asymm : asymmCheck arcC77 77 = true := by decide +kernel

/-- The circulant as an oriented graph on `Fin 77`. -/
def C77 : OGraph (Fin 77) := ofBool arcC77 77 C77_asymm

theorem C77_tt4 : tt4Check arcC77 77 = true := by decide +kernel

theorem C77_r0_0 : ∀ y, y < 7 → row6y arcC77 77 0 (y + 0) = true := by
  decide +kernel
theorem C77_r0_1 : ∀ y, y < 10 → row6y arcC77 77 0 (y + 7) = true := by
  decide +kernel
theorem C77_r0_2 : ∀ y, y < 17 → row6y arcC77 77 0 (y + 17) = true := by
  decide +kernel
theorem C77_r0_3 : ∀ y, y < 43 → row6y arcC77 77 0 (y + 34) = true := by
  decide +kernel
theorem C77_row_0 : row6 arcC77 77 0 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 7) ∨ (7 ≤ y ∧ y < 17) ∨ (17 ≤ y ∧ y < 34) ∨ (34 ≤ y ∧ y < 77))
    with h | h | h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 0 y = true) C77_r0_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 0 y = true) C77_r0_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 0 y = true) C77_r0_2 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 0 y = true) C77_r0_3 y h.1 h.2
theorem C77_r1_0 : ∀ y, y < 8 → row6y arcC77 77 1 (y + 0) = true := by
  decide +kernel
theorem C77_r1_1 : ∀ y, y < 10 → row6y arcC77 77 1 (y + 8) = true := by
  decide +kernel
theorem C77_r1_2 : ∀ y, y < 21 → row6y arcC77 77 1 (y + 18) = true := by
  decide +kernel
theorem C77_r1_3 : ∀ y, y < 38 → row6y arcC77 77 1 (y + 39) = true := by
  decide +kernel
theorem C77_row_1 : row6 arcC77 77 1 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 8) ∨ (8 ≤ y ∧ y < 18) ∨ (18 ≤ y ∧ y < 39) ∨ (39 ≤ y ∧ y < 77))
    with h | h | h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 1 y = true) C77_r1_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 1 y = true) C77_r1_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 1 y = true) C77_r1_2 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 1 y = true) C77_r1_3 y h.1 h.2
theorem C77_r2_0 : ∀ y, y < 9 → row6y arcC77 77 2 (y + 0) = true := by
  decide +kernel
theorem C77_r2_1 : ∀ y, y < 10 → row6y arcC77 77 2 (y + 9) = true := by
  decide +kernel
theorem C77_r2_2 : ∀ y, y < 21 → row6y arcC77 77 2 (y + 19) = true := by
  decide +kernel
theorem C77_r2_3 : ∀ y, y < 37 → row6y arcC77 77 2 (y + 40) = true := by
  decide +kernel
theorem C77_row_2 : row6 arcC77 77 2 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 9) ∨ (9 ≤ y ∧ y < 19) ∨ (19 ≤ y ∧ y < 40) ∨ (40 ≤ y ∧ y < 77))
    with h | h | h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 2 y = true) C77_r2_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 2 y = true) C77_r2_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 2 y = true) C77_r2_2 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 2 y = true) C77_r2_3 y h.1 h.2
theorem C77_r3_0 : ∀ y, y < 10 → row6y arcC77 77 3 (y + 0) = true := by
  decide +kernel
theorem C77_r3_1 : ∀ y, y < 10 → row6y arcC77 77 3 (y + 10) = true := by
  decide +kernel
theorem C77_r3_2 : ∀ y, y < 21 → row6y arcC77 77 3 (y + 20) = true := by
  decide +kernel
theorem C77_r3_3 : ∀ y, y < 36 → row6y arcC77 77 3 (y + 41) = true := by
  decide +kernel
theorem C77_row_3 : row6 arcC77 77 3 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 10) ∨ (10 ≤ y ∧ y < 20) ∨ (20 ≤ y ∧ y < 41) ∨ (41 ≤ y ∧ y < 77))
    with h | h | h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 3 y = true) C77_r3_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 3 y = true) C77_r3_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 3 y = true) C77_r3_2 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 3 y = true) C77_r3_3 y h.1 h.2
theorem C77_r4_0 : ∀ y, y < 12 → row6y arcC77 77 4 (y + 0) = true := by
  decide +kernel
theorem C77_r4_1 : ∀ y, y < 13 → row6y arcC77 77 4 (y + 12) = true := by
  decide +kernel
theorem C77_r4_2 : ∀ y, y < 32 → row6y arcC77 77 4 (y + 25) = true := by
  decide +kernel
theorem C77_r4_3 : ∀ y, y < 20 → row6y arcC77 77 4 (y + 57) = true := by
  decide +kernel
theorem C77_row_4 : row6 arcC77 77 4 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 12) ∨ (12 ≤ y ∧ y < 25) ∨ (25 ≤ y ∧ y < 57) ∨ (57 ≤ y ∧ y < 77))
    with h | h | h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 4 y = true) C77_r4_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 4 y = true) C77_r4_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 4 y = true) C77_r4_2 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 4 y = true) C77_r4_3 y h.1 h.2
theorem C77_r5_0 : ∀ y, y < 13 → row6y arcC77 77 5 (y + 0) = true := by
  decide +kernel
theorem C77_r5_1 : ∀ y, y < 15 → row6y arcC77 77 5 (y + 13) = true := by
  decide +kernel
theorem C77_r5_2 : ∀ y, y < 49 → row6y arcC77 77 5 (y + 28) = true := by
  decide +kernel
theorem C77_row_5 : row6 arcC77 77 5 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 13) ∨ (13 ≤ y ∧ y < 28) ∨ (28 ≤ y ∧ y < 77))
    with h | h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 5 y = true) C77_r5_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 5 y = true) C77_r5_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 5 y = true) C77_r5_2 y h.1 h.2
theorem C77_r6_0 : ∀ y, y < 16 → row6y arcC77 77 6 (y + 0) = true := by
  decide +kernel
theorem C77_r6_1 : ∀ y, y < 17 → row6y arcC77 77 6 (y + 16) = true := by
  decide +kernel
theorem C77_r6_2 : ∀ y, y < 44 → row6y arcC77 77 6 (y + 33) = true := by
  decide +kernel
theorem C77_row_6 : row6 arcC77 77 6 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 16) ∨ (16 ≤ y ∧ y < 33) ∨ (33 ≤ y ∧ y < 77))
    with h | h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 6 y = true) C77_r6_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 6 y = true) C77_r6_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 6 y = true) C77_r6_2 y h.1 h.2
theorem C77_r7_0 : ∀ y, y < 17 → row6y arcC77 77 7 (y + 0) = true := by
  decide +kernel
theorem C77_r7_1 : ∀ y, y < 18 → row6y arcC77 77 7 (y + 17) = true := by
  decide +kernel
theorem C77_r7_2 : ∀ y, y < 42 → row6y arcC77 77 7 (y + 35) = true := by
  decide +kernel
theorem C77_row_7 : row6 arcC77 77 7 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 17) ∨ (17 ≤ y ∧ y < 35) ∨ (35 ≤ y ∧ y < 77))
    with h | h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 7 y = true) C77_r7_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 7 y = true) C77_r7_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 7 y = true) C77_r7_2 y h.1 h.2
theorem C77_r8_0 : ∀ y, y < 18 → row6y arcC77 77 8 (y + 0) = true := by
  decide +kernel
theorem C77_r8_1 : ∀ y, y < 22 → row6y arcC77 77 8 (y + 18) = true := by
  decide +kernel
theorem C77_r8_2 : ∀ y, y < 37 → row6y arcC77 77 8 (y + 40) = true := by
  decide +kernel
theorem C77_row_8 : row6 arcC77 77 8 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 18) ∨ (18 ≤ y ∧ y < 40) ∨ (40 ≤ y ∧ y < 77))
    with h | h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 8 y = true) C77_r8_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 8 y = true) C77_r8_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 8 y = true) C77_r8_2 y h.1 h.2
theorem C77_r9_0 : ∀ y, y < 19 → row6y arcC77 77 9 (y + 0) = true := by
  decide +kernel
theorem C77_r9_1 : ∀ y, y < 22 → row6y arcC77 77 9 (y + 19) = true := by
  decide +kernel
theorem C77_r9_2 : ∀ y, y < 36 → row6y arcC77 77 9 (y + 41) = true := by
  decide +kernel
theorem C77_row_9 : row6 arcC77 77 9 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 19) ∨ (19 ≤ y ∧ y < 41) ∨ (41 ≤ y ∧ y < 77))
    with h | h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 9 y = true) C77_r9_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 9 y = true) C77_r9_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 9 y = true) C77_r9_2 y h.1 h.2
theorem C77_r10_0 : ∀ y, y < 22 → row6y arcC77 77 10 (y + 0) = true := by
  decide +kernel
theorem C77_r10_1 : ∀ y, y < 37 → row6y arcC77 77 10 (y + 22) = true := by
  decide +kernel
theorem C77_r10_2 : ∀ y, y < 18 → row6y arcC77 77 10 (y + 59) = true := by
  decide +kernel
theorem C77_row_10 : row6 arcC77 77 10 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 22) ∨ (22 ≤ y ∧ y < 59) ∨ (59 ≤ y ∧ y < 77))
    with h | h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 10 y = true) C77_r10_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 10 y = true) C77_r10_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 10 y = true) C77_r10_2 y h.1 h.2
theorem C77_r11_0 : ∀ y, y < 23 → row6y arcC77 77 11 (y + 0) = true := by
  decide +kernel
theorem C77_r11_1 : ∀ y, y < 37 → row6y arcC77 77 11 (y + 23) = true := by
  decide +kernel
theorem C77_r11_2 : ∀ y, y < 17 → row6y arcC77 77 11 (y + 60) = true := by
  decide +kernel
theorem C77_row_11 : row6 arcC77 77 11 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 23) ∨ (23 ≤ y ∧ y < 60) ∨ (60 ≤ y ∧ y < 77))
    with h | h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 11 y = true) C77_r11_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 11 y = true) C77_r11_1 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 11 y = true) C77_r11_2 y h.1 h.2
theorem C77_r12_0 : ∀ y, y < 27 → row6y arcC77 77 12 (y + 0) = true := by
  decide +kernel
theorem C77_r12_1 : ∀ y, y < 50 → row6y arcC77 77 12 (y + 27) = true := by
  decide +kernel
theorem C77_row_12 : row6 arcC77 77 12 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 27) ∨ (27 ≤ y ∧ y < 77))
    with h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 12 y = true) C77_r12_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 12 y = true) C77_r12_1 y h.1 h.2
theorem C77_r13_0 : ∀ y, y < 28 → row6y arcC77 77 13 (y + 0) = true := by
  decide +kernel
theorem C77_r13_1 : ∀ y, y < 49 → row6y arcC77 77 13 (y + 28) = true := by
  decide +kernel
theorem C77_row_13 : row6 arcC77 77 13 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 28) ∨ (28 ≤ y ∧ y < 77))
    with h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 13 y = true) C77_r13_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 13 y = true) C77_r13_1 y h.1 h.2
theorem C77_r14_0 : ∀ y, y < 29 → row6y arcC77 77 14 (y + 0) = true := by
  decide +kernel
theorem C77_r14_1 : ∀ y, y < 48 → row6y arcC77 77 14 (y + 29) = true := by
  decide +kernel
theorem C77_row_14 : row6 arcC77 77 14 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 29) ∨ (29 ≤ y ∧ y < 77))
    with h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 14 y = true) C77_r14_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 14 y = true) C77_r14_1 y h.1 h.2
theorem C77_r15_0 : ∀ y, y < 31 → row6y arcC77 77 15 (y + 0) = true := by
  decide +kernel
theorem C77_r15_1 : ∀ y, y < 46 → row6y arcC77 77 15 (y + 31) = true := by
  decide +kernel
theorem C77_row_15 : row6 arcC77 77 15 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 31) ∨ (31 ≤ y ∧ y < 77))
    with h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 15 y = true) C77_r15_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 15 y = true) C77_r15_1 y h.1 h.2
theorem C77_r16_0 : ∀ y, y < 33 → row6y arcC77 77 16 (y + 0) = true := by
  decide +kernel
theorem C77_r16_1 : ∀ y, y < 44 → row6y arcC77 77 16 (y + 33) = true := by
  decide +kernel
theorem C77_row_16 : row6 arcC77 77 16 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 33) ∨ (33 ≤ y ∧ y < 77))
    with h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 16 y = true) C77_r16_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 16 y = true) C77_r16_1 y h.1 h.2
theorem C77_r17_0 : ∀ y, y < 38 → row6y arcC77 77 17 (y + 0) = true := by
  decide +kernel
theorem C77_r17_1 : ∀ y, y < 39 → row6y arcC77 77 17 (y + 38) = true := by
  decide +kernel
theorem C77_row_17 : row6 arcC77 77 17 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 38) ∨ (38 ≤ y ∧ y < 77))
    with h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 17 y = true) C77_r17_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 17 y = true) C77_r17_1 y h.1 h.2
theorem C77_r18_0 : ∀ y, y < 41 → row6y arcC77 77 18 (y + 0) = true := by
  decide +kernel
theorem C77_r18_1 : ∀ y, y < 36 → row6y arcC77 77 18 (y + 41) = true := by
  decide +kernel
theorem C77_row_18 : row6 arcC77 77 18 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 41) ∨ (41 ≤ y ∧ y < 77))
    with h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 18 y = true) C77_r18_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 18 y = true) C77_r18_1 y h.1 h.2
theorem C77_r19_0 : ∀ y, y < 42 → row6y arcC77 77 19 (y + 0) = true := by
  decide +kernel
theorem C77_r19_1 : ∀ y, y < 35 → row6y arcC77 77 19 (y + 42) = true := by
  decide +kernel
theorem C77_row_19 : row6 arcC77 77 19 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 42) ∨ (42 ≤ y ∧ y < 77))
    with h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 19 y = true) C77_r19_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 19 y = true) C77_r19_1 y h.1 h.2
theorem C77_r20_0 : ∀ y, y < 43 → row6y arcC77 77 20 (y + 0) = true := by
  decide +kernel
theorem C77_r20_1 : ∀ y, y < 34 → row6y arcC77 77 20 (y + 43) = true := by
  decide +kernel
theorem C77_row_20 : row6 arcC77 77 20 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 43) ∨ (43 ≤ y ∧ y < 77))
    with h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 20 y = true) C77_r20_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 20 y = true) C77_r20_1 y h.1 h.2
theorem C77_r21_0 : ∀ y, y < 47 → row6y arcC77 77 21 (y + 0) = true := by
  decide +kernel
theorem C77_r21_1 : ∀ y, y < 30 → row6y arcC77 77 21 (y + 47) = true := by
  decide +kernel
theorem C77_row_21 : row6 arcC77 77 21 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 47) ∨ (47 ≤ y ∧ y < 77))
    with h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 21 y = true) C77_r21_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 21 y = true) C77_r21_1 y h.1 h.2
theorem C77_r22_0 : ∀ y, y < 48 → row6y arcC77 77 22 (y + 0) = true := by
  decide +kernel
theorem C77_r22_1 : ∀ y, y < 29 → row6y arcC77 77 22 (y + 48) = true := by
  decide +kernel
theorem C77_row_22 : row6 arcC77 77 22 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 48) ∨ (48 ≤ y ∧ y < 77))
    with h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 22 y = true) C77_r22_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 22 y = true) C77_r22_1 y h.1 h.2
theorem C77_r23_0 : ∀ y, y < 50 → row6y arcC77 77 23 (y + 0) = true := by
  decide +kernel
theorem C77_r23_1 : ∀ y, y < 27 → row6y arcC77 77 23 (y + 50) = true := by
  decide +kernel
theorem C77_row_23 : row6 arcC77 77 23 = true := by
  rw [row6_eq]
  apply allLt_of_forall'
  intro y hy
  rcases (by omega : (0 ≤ y ∧ y < 50) ∨ (50 ≤ y ∧ y < 77))
    with h | h
  · exact chunk_spec (p := fun y => row6y arcC77 77 23 y = true) C77_r23_0 y h.1 h.2
  · exact chunk_spec (p := fun y => row6y arcC77 77 23 y = true) C77_r23_1 y h.1 h.2
theorem C77_rows_0 : ∀ x, x < 1 → row6 arcC77 77 (x + 24) = true := by
  decide +kernel
theorem C77_rows_1 : ∀ x, x < 1 → row6 arcC77 77 (x + 25) = true := by
  decide +kernel
theorem C77_rows_2 : ∀ x, x < 1 → row6 arcC77 77 (x + 26) = true := by
  decide +kernel
theorem C77_rows_3 : ∀ x, x < 1 → row6 arcC77 77 (x + 27) = true := by
  decide +kernel
theorem C77_rows_4 : ∀ x, x < 1 → row6 arcC77 77 (x + 28) = true := by
  decide +kernel
theorem C77_rows_5 : ∀ x, x < 1 → row6 arcC77 77 (x + 29) = true := by
  decide +kernel
theorem C77_rows_6 : ∀ x, x < 1 → row6 arcC77 77 (x + 30) = true := by
  decide +kernel
theorem C77_rows_7 : ∀ x, x < 1 → row6 arcC77 77 (x + 31) = true := by
  decide +kernel
theorem C77_rows_8 : ∀ x, x < 1 → row6 arcC77 77 (x + 32) = true := by
  decide +kernel
theorem C77_rows_9 : ∀ x, x < 1 → row6 arcC77 77 (x + 33) = true := by
  decide +kernel
theorem C77_rows_10 : ∀ x, x < 1 → row6 arcC77 77 (x + 34) = true := by
  decide +kernel
theorem C77_rows_11 : ∀ x, x < 1 → row6 arcC77 77 (x + 35) = true := by
  decide +kernel
theorem C77_rows_12 : ∀ x, x < 1 → row6 arcC77 77 (x + 36) = true := by
  decide +kernel
theorem C77_rows_13 : ∀ x, x < 2 → row6 arcC77 77 (x + 37) = true := by
  decide +kernel
theorem C77_rows_14 : ∀ x, x < 2 → row6 arcC77 77 (x + 39) = true := by
  decide +kernel
theorem C77_rows_15 : ∀ x, x < 2 → row6 arcC77 77 (x + 41) = true := by
  decide +kernel
theorem C77_rows_16 : ∀ x, x < 3 → row6 arcC77 77 (x + 43) = true := by
  decide +kernel
theorem C77_rows_17 : ∀ x, x < 4 → row6 arcC77 77 (x + 46) = true := by
  decide +kernel
theorem C77_rows_18 : ∀ x, x < 9 → row6 arcC77 77 (x + 50) = true := by
  decide +kernel
theorem C77_rows_19 : ∀ x, x < 18 → row6 arcC77 77 (x + 59) = true := by
  decide +kernel

theorem C77_chunk {lo len : Nat} (h : ∀ x, x < len → row6 arcC77 77 (x + lo) = true) :
    ∀ x, lo ≤ x → x < lo + len → row6 arcC77 77 x = true := chunk_spec h

theorem C77_rows : ∀ x, x < 77 → row6 arcC77 77 x = true := by
  intro x hx
  rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 ∨ x = 19 ∨ x = 20 ∨ x = 21 ∨ x = 22 ∨ x = 23 ∨ (24 ≤ x ∧ x < 25) ∨ (25 ≤ x ∧ x < 26) ∨ (26 ≤ x ∧ x < 27) ∨ (27 ≤ x ∧ x < 28) ∨ (28 ≤ x ∧ x < 29) ∨ (29 ≤ x ∧ x < 30) ∨ (30 ≤ x ∧ x < 31) ∨ (31 ≤ x ∧ x < 32) ∨ (32 ≤ x ∧ x < 33) ∨ (33 ≤ x ∧ x < 34) ∨ (34 ≤ x ∧ x < 35) ∨ (35 ≤ x ∧ x < 36) ∨ (36 ≤ x ∧ x < 37) ∨ (37 ≤ x ∧ x < 39) ∨ (39 ≤ x ∧ x < 41) ∨ (41 ≤ x ∧ x < 43) ∨ (43 ≤ x ∧ x < 46) ∨ (46 ≤ x ∧ x < 50) ∨ (50 ≤ x ∧ x < 59) ∨ (59 ≤ x ∧ x < 77))
    with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; exact C77_row_0
  · subst h; exact C77_row_1
  · subst h; exact C77_row_2
  · subst h; exact C77_row_3
  · subst h; exact C77_row_4
  · subst h; exact C77_row_5
  · subst h; exact C77_row_6
  · subst h; exact C77_row_7
  · subst h; exact C77_row_8
  · subst h; exact C77_row_9
  · subst h; exact C77_row_10
  · subst h; exact C77_row_11
  · subst h; exact C77_row_12
  · subst h; exact C77_row_13
  · subst h; exact C77_row_14
  · subst h; exact C77_row_15
  · subst h; exact C77_row_16
  · subst h; exact C77_row_17
  · subst h; exact C77_row_18
  · subst h; exact C77_row_19
  · subst h; exact C77_row_20
  · subst h; exact C77_row_21
  · subst h; exact C77_row_22
  · subst h; exact C77_row_23
  · exact C77_chunk C77_rows_0 x h.1 h.2
  · exact C77_chunk C77_rows_1 x h.1 h.2
  · exact C77_chunk C77_rows_2 x h.1 h.2
  · exact C77_chunk C77_rows_3 x h.1 h.2
  · exact C77_chunk C77_rows_4 x h.1 h.2
  · exact C77_chunk C77_rows_5 x h.1 h.2
  · exact C77_chunk C77_rows_6 x h.1 h.2
  · exact C77_chunk C77_rows_7 x h.1 h.2
  · exact C77_chunk C77_rows_8 x h.1 h.2
  · exact C77_chunk C77_rows_9 x h.1 h.2
  · exact C77_chunk C77_rows_10 x h.1 h.2
  · exact C77_chunk C77_rows_11 x h.1 h.2
  · exact C77_chunk C77_rows_12 x h.1 h.2
  · exact C77_chunk C77_rows_13 x h.1 h.2
  · exact C77_chunk C77_rows_14 x h.1 h.2
  · exact C77_chunk C77_rows_15 x h.1 h.2
  · exact C77_chunk C77_rows_16 x h.1 h.2
  · exact C77_chunk C77_rows_17 x h.1 h.2
  · exact C77_chunk C77_rows_18 x h.1 h.2
  · exact C77_chunk C77_rows_19 x h.1 h.2

/-- The circulant has no transitive tournament on 4 vertices and no independent set of 6. -/
theorem C77_freeM : C77.FreeM 6 4 := ⟨noTT4_of_check C77_asymm C77_tt4, no_indep6 C77_asymm C77_rows⟩

end X03

open X03 in
/-- `78 ≤ k(6,4)`. -/
theorem km64_ge_78 : 78 ≤ km 6 4 := by
  unfold km
  apply le_csInf
  · exact ⟨kmBound 6 4, fun D => not_freeM_of_boundM (boundM_kmBound 6 4) (by simp) D⟩
  · intro k hk
    by_contra hlt
    obtain ⟨D, hD⟩ := exists_freeM_of_le (show k ≤ 77 by omega) C77_freeM
    exact hk D hD

end Erdos112
