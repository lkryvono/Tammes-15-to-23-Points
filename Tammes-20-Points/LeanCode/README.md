# LeanCode

The part of the proof that belongs to 20 points. The folder is the source directory of the Lake library `N20`;
the module `N20.Main` is the file [N20/Main.lean](N20/Main.lean). The library common to all cases is in
[LeanCode](../../LeanCode).

The folder holds 16 modules with 913 lines, which are described below. The 171 data modules of the
certificates belong to the same library. They are stored in [Certificates](../Certificates), and
[unpack.py](../../unpack.py) writes them into the folder `N20`. The proof ends in
[Showcase20_WithProofs.lean](../Showcase20_WithProofs.lean), which derives the theorem
`Tammes20.tammes_20_points` from `N20.tammes20`.

| Modules | Contents and main theorems |
| --- | --- |
| `Statement` | The theorem for 20 points in terms of inner products (`N20.Tammes20`), with the coordinates of the points to twelve decimal places. (Section 1) |
| `RefData`, `Ref` | The best configuration exists: an exact solution of the equations of the contacts near the decimal table (`N20.exists_X`). (Section 12) |
| `More` | There are no twenty-one points at this distance (`N20.none21`), all degrees are between 4 and 7 (`N20.four_le`, `N20.le_seven`), and every cycle of three edges is a triangle of the hull (`N20.clique`). (Section 5) |
| `Price` | The prices of the triangles of the hull by the degrees of their vertices (`N20.prices_sum`). (Section 6) |
| `GenMaps` | The list of the 1,132 triangulations that the search leaves; the first one is the hull of the best configuration. (Section 6) |
| `GenPrices`, `GenAll`, `GenSearch` | The search over all triangulations: the 60 classes of degrees (`N20.classes_all`), and the result that the hull of a configuration at this distance is one of the triangulations of the list, up to reflection (`N20.search`). (Section 6) |
| `C16` | 1,126 of the 1,131 other triangulations are excluded by one certificate each on a coarse grid (`N20.easy`). (Section 7) |
| `COut` | No triangulation of the list except the first one belongs to a configuration at this distance (`N20.out`); and with the first one a configuration lies in the neighbourhood of the best configuration (`N20.near`). (Sections 7 and 8) |
| `LocK`, `Loc` | Local uniqueness: in this neighbourhood there is no other configuration (`N20.local_unique`). (Section 11) |
| `Main`, `Final`, `Proof` | The cutoff `N20.c0` for the inner products, the triangulation of the best configuration, and the assembly of the proof (`N20.tammes20`). |

The points have the numbers 0 to 19, as in the statement. *At this distance* means: with pairwise inner
products at most `N20.c0`, a rational number slightly above the largest inner product of the best
configuration; every configuration at least as good as the best one has this property. The sections are those
of [analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).
