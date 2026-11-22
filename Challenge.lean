module

public import Mathlib

@[expose] public section

/-!
# Challenge: four lower bounds for Erdős-Rado numbers (Erdős Problem #112)

This file is the whole statement. It imports only Mathlib. The proofs are in `Solution.lean`
and the folder `Erdos112/`; `comparator.json` names the four compared theorems.

## What is stated

Erdős and Rado asked for `k(n,m)`: the least `k` such that every directed graph on `k`
vertices has `n` vertices with no arc between any two of them, or a transitive tournament on
`m` vertices. As in the problem's literature, directed graphs are oriented graphs (no loops,
at most one arc between two vertices). A transitive tournament on `m` vertices is a list of
`m` vertices `f 0, ..., f (m-1)` with an arc `f i → f j` whenever `i < j`.

`km n m` below is `k(n,m)`. `k3 n` is `k(n,3)`, stated with transitive triangles; it is the
definition of the earlier registered proof of `30 ≤ k(6,3) ≤ 32`, and the proof shows
`km n 3 = k3 n` for every `n`.

The four theorems are lower bounds. Each says that one explicit oriented graph avoids both
structures:

* `k73_ge_39 : 39 ≤ k3 7`: a graph on 38 vertices with no transitive triangle and no 7
  pairwise non-adjacent vertices;
* `k83_ge_47 : 47 ≤ k3 8`: a graph on 46 vertices with no transitive triangle and no 8
  pairwise non-adjacent vertices;
* `km64_ge_78 : 78 ≤ km 6 4`: a graph on 77 vertices with no transitive tournament on 4
  vertices and no 6 pairwise non-adjacent vertices;
* `km36_ge_71 : 71 ≤ km 3 6`: a graph on 70 vertices with no transitive tournament on 6
  vertices and no 3 pairwise non-adjacent vertices.

They do not give the values of these numbers, and they do not solve Erdős Problem #112.

## Source

T. S. Orden, "New lower bounds for small Erdős-Rado numbers k(7,3), k(8,3), k(6,4) and k(3,6)
(Erdős problem #112)", Zenodo, 2026, https://doi.org/10.5281/zenodo.24390891. The record gives
the four graphs as arc lists and connection sets; the graphs in the proof are the same graphs.

## Notes for the reader

* `k3` and `km` are defined with `sInf` on the natural numbers, which returns `0` for an empty
  set. Each lower bound rules that case out: the proofs show the set is not empty.
* `IsIndep` asks that no arc joins two members of the set. Loops cannot occur (`asymm` with
  `y = x`), so this is the usual meaning of an independent set.
* `Free n` and `FreeM n m` ask for no independent set of exactly `n` vertices. A larger
  independent set contains one with exactly `n` vertices, so this is the same as "no `n`
  independent vertices".
* In `HasTTm` the map `f` is injective, because `f i = f j` with `i < j` would give a loop.
* The only axioms the proofs use are `propext`, `Quot.sound` and `Classical.choice`.
-/

namespace Erdos112

/-- An oriented graph on the vertex type `V` (paper, Section 1, first sentence): a directed
graph with no loops and at most one arc between any two vertices. `arc x y` is the paper's
`x → y`. The single axiom `asymm` gives both conditions (take `y = x` for "no loops"). -/
structure OGraph (V : Type) where
  arc : V → V → Prop
  asymm : ∀ x y, arc x y → ¬ arc y x

namespace OGraph

variable {V : Type} (D : OGraph V)

/-- A set of vertices is independent if no two of its members are adjacent
(paper, Section 2, first paragraph). Stated with arcs: no arc from a member to a member. -/
def IsIndep (T : Finset V) : Prop := ∀ x ∈ T, ∀ y ∈ T, ¬ D.arc x y

/-- The graph contains a transitive triangle: vertices `x, y, z` with
`x → y`, `y → z` and `x → z` (paper, Section 2, first paragraph). -/
def HasTT : Prop := ∃ x y z, D.arc x y ∧ D.arc y z ∧ D.arc x z

/-- `D.Free n` is the paper's "`{I_n, L_3}`-free" (Section 2, second paragraph):
no transitive triangle and no independent set of `n` vertices. -/
def Free (n : ℕ) : Prop := ¬ D.HasTT ∧ ∀ T : Finset V, D.IsIndep T → T.card ≠ n

/-- A transitive tournament on `m` vertices: `f i → f j` for all `i < j`. -/
def HasTTm (m : ℕ) : Prop := ∃ f : Fin m → V, ∀ i j : Fin m, i < j → D.arc (f i) (f j)

/-- No transitive tournament on `m` vertices and no independent set of `n` vertices. -/
def FreeM (n m : ℕ) : Prop := ¬ D.HasTTm m ∧ ∀ T : Finset V, D.IsIndep T → T.card ≠ n

end OGraph

/-- The Erdős-Rado number `k(n,3)` (paper, Section 1 and Section 2, second paragraph):
the least `k` such that no `{I_n, L_3}`-free oriented graph on `k` vertices exists, that is,
every oriented graph on `k` vertices has an independent set of `n` vertices or a transitive
triangle. Vertices are `Fin k = {0, ..., k-1}`. (If no such `k` existed, `sInf` would return
`0`; the theorems in `Main.lean` show the set is not empty for `n = 6`.) -/
noncomputable def k3 (n : ℕ) : ℕ := sInf {k | ∀ D : OGraph (Fin k), ¬ D.Free n}

/-- The Erdős-Rado number `k(n,m)` for oriented graphs. -/
noncomputable def km (n m : ℕ) : ℕ := sInf {k | ∀ D : OGraph (Fin k), ¬ D.FreeM n m}

/-- `k(7,3) ≥ 39`: some oriented graph on 38 vertices has no transitive triangle and no
independent set of 7 vertices. -/
theorem k73_ge_39 : 39 ≤ k3 7 := by
  sorry

/-- `k(8,3) ≥ 47`: some oriented graph on 46 vertices has no transitive triangle and no
independent set of 8 vertices. -/
theorem k83_ge_47 : 47 ≤ k3 8 := by
  sorry

/-- `k(6,4) ≥ 78`: some oriented graph on 77 vertices has no transitive tournament on 4
vertices and no independent set of 6 vertices. -/
theorem km64_ge_78 : 78 ≤ km 6 4 := by
  sorry

/-- `k(3,6) ≥ 71`: some oriented graph on 70 vertices has no transitive tournament on 6
vertices and no independent set of 3 vertices. -/
theorem km36_ge_71 : 71 ≤ km 3 6 := by
  sorry

end Erdos112
