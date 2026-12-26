# LeanCode

The part of the proof that belongs to 16 points. The folder is the source directory of the Lake library `N16`;
the module `N16.Main` is the file [N16/Main.lean](N16/Main.lean). The library common to all cases is in
[LeanCode](../../LeanCode).

The folder holds 17 modules with 688 lines, which are described below. The 129 data modules of the
certificates belong to the same library. They are stored in [Certificates](../Certificates), and
[unpack.py](../../unpack.py) writes them into the folder `N16`. The proof ends in
[Showcase16_WithProofs.lean](../Showcase16_WithProofs.lean), which derives the theorem
`Tammes16.tammes_16_points` from `N16.tammes16`.

| Modules | Contents and main theorems |
| --- | --- |
| `Statement` | The theorem for 16 points in terms of inner products (`N16.Tammes16`), with the coordinates of the points to twelve decimal places. (Section 1) |
| `Angles` | The same theorem in terms of angular distances. |
| `RefData`, `Ref` | The best configuration exists: an exact solution of the equations of the contacts near the decimal table (`N16.exists_X`). (Section 11) |
| `More` | There are no seventeen points at this distance (`N16.none17`), all degrees are between 4 and 7 (`N16.four_le`, `N16.le_seven`), and every cycle of three edges is a triangle of the hull (`N16.clique`). (Section 5) |
| `Price` | The prices of the triangles of the hull by the degrees of their vertices (`N16.prices_sum`). (Section 6) |
| `GenMaps` | The list of the 742 triangulations that the search leaves; the first one is the hull of the best configuration. (Section 6) |
| `GenPrices`, `GenAll`, `GenSearch` | The search over all triangulations: the 38 classes of degrees (`N16.classes_all`), and the result that the hull of a configuration at this distance is one of the triangulations of the list, up to reflection (`N16.search`). (Section 6) |
| `C16` | 728 of the 741 other triangulations are excluded by one certificate each on a coarse grid (`N16.easy`). (Section 7) |
| `LocK`, `Loc` | Local uniqueness: in this neighbourhood there is no other configuration (`N16.local_unique`). (Section 10) |
| `Main`, `Final`, `End`, `Proof` | The cutoff `N16.c0` for the inner products, the triangulation of the best configuration, and the assembly of the proof (`N16.tammes16`). |

The points have the numbers 0 to 15, as in the statement. *At this distance* means: with pairwise inner
products at most `N16.c0`, a rational number slightly above the largest inner product of the best
configuration; every configuration at least as good as the best one has this property. The sections are those
of [analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).
