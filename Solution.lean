module

public import Erdos112.X01K73b
public import Erdos112.X01K83
public import Erdos112.X03K64
public import Erdos112.X03Circ36N70

/-!
# Solution: four lower bounds for Erdős-Rado numbers (Erdős Problem #112)

This module imports the proofs. It adds no declaration of its own: every declaration of
`Challenge.lean` is already in the imported modules under the same name.

* `Erdos112.OGraph`, `OGraph.IsIndep`, `OGraph.HasTT`, `OGraph.Free` and `Erdos112.k3` are in
  `Erdos112/Defs.lean`; `OGraph.HasTTm`, `OGraph.FreeM` and `Erdos112.km` are in
  `Erdos112/X03KNM.lean`. All are word for word as in `Challenge.lean`.
* `Erdos112.k73_ge_39 : 39 ≤ k3 7` is proved in `Erdos112/X01K73b.lean` (the 38-vertex graph G38).
* `Erdos112.k83_ge_47 : 47 ≤ k3 8` is proved in `Erdos112/X01K83.lean` (the 46-vertex graph G46).
* `Erdos112.km64_ge_78 : 78 ≤ km 6 4` is proved in `Erdos112/X03K64.lean` (the circulant C77).
* `Erdos112.km36_ge_71 : 71 ≤ km 3 6` is proved in `Erdos112/X03Circ36N70.lean` (the circulant
  on Z_70).

Comparator checks that each theorem here has the same statement as in `Challenge.lean`, built
on the same definitions, and that its proof uses only `propext`, `Quot.sound` and
`Classical.choice`.
-/
