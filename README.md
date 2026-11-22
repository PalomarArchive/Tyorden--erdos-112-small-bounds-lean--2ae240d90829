# Lower bounds for four small Erdős-Rado numbers in Lean 4 (Erdős Problem #112)

Lean 4 proofs that

- k(7,3) ≥ 39 (`Erdos112.k73_ge_39`)
- k(8,3) ≥ 47 (`Erdos112.k83_ge_47`)
- k(6,4) ≥ 78 (`Erdos112.km64_ge_78`)
- k(3,6) ≥ 71 (`Erdos112.km36_ge_71`)

Here k(n,m) is the least k such that every oriented graph on k vertices (no loops, at most one arc between two vertices) has n vertices with no arc between any two of them, or a transitive tournament on m vertices. Erdős Problem #112 asks for these numbers. Each bound comes from one explicit graph that avoids both structures. Every property of each graph is checked inside Lean's kernel (`decide +kernel`, no `native_decide`). The proofs use only the axioms `propext`, `Quot.sound` and `Classical.choice`.

These are lower bounds only. No value is determined, and Erdős Problem #112 remains open.

## The graphs

The graphs are those of the Zenodo record https://doi.org/10.5281/zenodo.24390891 (20 November 2026), arc for arc.

| Bound | Graph | Lean file |
|---|---|---|
| k(7,3) ≥ 39 | bicirculant on Z_19 x {0,1}: S_00 = {5,6,16,17}, S_01 = {16,17}, S_10 = {5,6}, S_11 = {10,11,16,17} | `Erdos112/X01K73b.lean` |
| k(8,3) ≥ 47 | bicirculant on Z_23 x {0,1}: S_00 = {2,5,11,19}, S_01 = {4,10,18}, S_10 = {0,8,17}, S_11 = {2,11,19,20} | `Erdos112/X01K83.lean` |
| k(6,4) ≥ 78 | circulant on Z_77, S = {3,11,14,19,20,22,30,35,36,40,44,46,52,64,68,75} | `Erdos112/X03K64.lean` |
| k(3,6) ≥ 71 | circulant on Z_70, S = {1,2,7,8,14,15,16,17,21,24,26,29,30,32,37,39,45,47,48,52,60,61,64} | `Erdos112/X03Circ36N70.lean` |

In a bicirculant, vertex (x,i) is numbered 19i + x (or 23i + x), with an arc (x,i) -> (x+s, j) for every s in S_ij. In a circulant there is an arc x -> x+s for every s in S.

## Previous bounds

The previous best public lower bounds were k(7,3) ≥ 37, k(8,3) ≥ 46, k(6,4) ≥ 65 and k(3,6) ≥ 68, from circulants in the unrefereed, AI-generated repository https://github.com/rsvaultpudgy-create/erdos-112-lower-bounds (11 November 2026). The upper bounds k(7,3) ≤ 45 and k(8,3) ≤ 59 follow from k(n,3) ≤ n² - n + 3 (Ihringer, Rajendraprasad and Weinert, Discrete Math. 344 (2021) 112268); they are not improved here. Earlier computational work on the problem: D. Kirtchakov, https://doi.org/10.5281/zenodo.21890619 (k(3,4) = 21; k(6,3) ≥ 29).

## Contents

This repository contains the Lean development of 30 ≤ k(6,3) ≤ 32 (https://github.com/Tyorden/erdos-112-lean, registered in Palomar as PALOMAR-2026-11-15-000004) unchanged, plus:

- `Erdos112/SmallLower.lean`, `SmallExact.lean`, `SmallK73.lean`, `X01Row8.lean`: Boolean checks of graph properties and their soundness lemmas;
- `Erdos112/X01K73b.lean`, `X01K83.lean`: k(7,3) and k(8,3);
- `Erdos112/X03KNM.lean`, `X03KMRec.lean`: k(n,m) for every m (`km`), with `km n 3 = k3 n`;
- `Erdos112/X03K64.lean`, `X03Circ36N70.lean`: k(6,4) and k(3,6);
- `Challenge.lean` (the statements, importing only Mathlib), `Solution.lean`, `comparator.json` and `formalization.yaml`, for the Palomar registry.

## Build

Lean 4.35.0 and Mathlib v4.35.0.

```
lake exe cache get
lake build
lake env lean Axioms.lean
```

`Axioms.lean` prints the axioms of the four theorems.

## Use of AI

Claude (Anthropic), a large language model, assisted this work under my direction: Claude agents ran the searches that found the graphs, wrote and checked the Lean code, ran the builds and reviewed the formal statements; I take full responsibility for this repository. The code was produced in an AI-agent run on 16 to 19 November 2026 and rebuilt from source on my machine on 21 November 2026.

## License

MIT (see `LICENSE`).
