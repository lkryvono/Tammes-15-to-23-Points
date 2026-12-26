# LeanCode

The part of the proof that belongs to 18 points. The folder is the source directory of the Lake library `N18`;
the module `N18.Main` is the file [N18/Main.lean](N18/Main.lean). The library common to all cases is in
[LeanCode](../../LeanCode).

The folder holds 19 modules with 944 lines, which are described below. The 266 data modules of the
certificates belong to the same library. They are stored in [Certificates](../Certificates), and
[unpack.py](../../unpack.py) writes them into the folder `N18`. The proof ends in
[Showcase18_WithProofs.lean](../Showcase18_WithProofs.lean), which derives the theorem
`Tammes18.tammes_18_points` from `N18.tammes18`.

| Modules | Contents and main theorems |
| --- | --- |
| `Statement` | The theorem for 18 points in terms of inner products (`N18.Tammes18`), with the coordinates of the points to twelve decimal places. (Section 1) |
| `Angles` | The same theorem in terms of angular distances. |
| `RefData`, `Ref` | The best configuration exists: an exact solution of the equations of the contacts near the decimal table (`N18.exists_X`). (Section 11) |
| `More` | There are no nineteen points at this distance (`N18.none19`), all degrees are between 4 and 7 (`N18.four_le`, `N18.le_seven`), and every cycle of three edges is a triangle of the hull (`N18.clique`). (Section 5) |
| `Price` | The prices of the triangles of the hull by the degrees of their vertices (`N18.prices_sum`). (Section 6) |
| `GenMaps` | The list of the 2,321 triangulations that the search leaves; the first one is the hull of the best configuration. (Section 6) |
| `GenPrices`, `GenAll`, `GenSearch` | The search over all triangulations: the 49 classes of degrees (`N18.classes_all`), and the result that the hull of a configuration at this distance is one of the triangulations of the list, up to reflection (`N18.search`). (Section 6) |
| `C16` | 2,308 of the 2,320 other triangulations are excluded by one certificate each on a coarse grid (`N18.easy`). (Section 7) |
| `COut` | No triangulation of the list except the first one belongs to a configuration at this distance (`N18.out`). (Sections 7 and 8) |
| `Leaf` | A configuration with the first triangulation lies in the neighbourhood of the best configuration (`N18.near` in `Leaf`). (Section 9) |
| `LocK`, `Loc` | Local uniqueness: in this neighbourhood there is no other configuration (`N18.local_unique`). (Section 10) |
| `Main`, `Final`, `End`, `Proof` | The cutoff `N18.c0` for the inner products, the triangulation of the best configuration, and the assembly of the proof (`N18.tammes18`). |

The points have the numbers 0 to 17, as in the statement. *At this distance* means: with pairwise inner
products at most `N18.c0`, a rational number slightly above the largest inner product of the best
configuration; every configuration at least as good as the best one has this property. The sections are those
of [analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).
