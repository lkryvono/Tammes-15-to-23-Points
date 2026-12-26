# LeanCode

The part of the proof that belongs to 15 points. The folder is the source directory of the Lake library `N15`;
the module `N15.Main` is the file [N15/Main.lean](N15/Main.lean). The library common to all cases is in
[LeanCode](../../LeanCode).

The folder holds 19 modules with 823 lines, which are described below. The 378 data modules of the
certificates belong to the same library. They are stored in [Certificates](../Certificates), and
[unpack.py](../../unpack.py) writes them into the folder `N15`. The proof ends in
[Showcase15_WithProofs.lean](../Showcase15_WithProofs.lean), which derives the theorem
`Tammes15.tammes_15_points` from `N15.tammes15`. The theorem for 15 points uses the theorem for 16 points,
`N16.tammes16`.

| Modules | Contents and main theorems |
| --- | --- |
| `Statement` | The theorem for 15 points in terms of inner products (`N15.Tammes15`), with the coordinates of the points to twelve decimal places. (Section 1) |
| `Angles` | The same theorem in terms of angular distances. |
| `RefData`, `Ref` | The best configurations exist: an exact solution of the equations of the contacts near the decimal table (`N15.exists_X`). (Section 12) |
| `None` | There are no sixteen points at this distance; this follows from the theorem for 16 points (`N15.none16`). |
| `More` | All degrees are between 4 and 7 (`N15.four_le`, `N15.le_seven`), and every cycle of three edges is a triangle of the hull (`N15.clique`). (Section 5) |
| `Price` | The prices of the triangles of the hull by the degrees of their vertices (`N15.prices_sum`). (Section 6) |
| `GenMaps` | The list of the 479 triangulations that the search leaves; the first one is the hull of the best configurations. (Section 6) |
| `GenPrices`, `GenAll`, `GenSearch` | The search over all triangulations: the 33 classes of degrees (`N15.classes_all`), and the result that the hull of a configuration at this distance is one of the triangulations of the list, up to reflection (`N15.search`). (Section 6) |
| `C16` | 459 of the 478 other triangulations are excluded by one certificate each on a coarse grid (`N15.easy`). (Section 7) |
| `Near` | A configuration with the first triangulation lies in the neighbourhood of one of the two best configurations (`N15.near`). (Sections 9 and 10) |
| `LocK`, `Loc` | Local uniqueness: in this neighbourhood there is no other configuration (`N15.local_unique1`, `N15.local_unique2`). (Section 11) |
| `Main`, `Final`, `End`, `Proof` | The cutoff `N15.c0` for the inner products, the triangulation of the best configurations, and the assembly of the proof (`N15.tammes15`). |

The points have the numbers 0 to 14, as in the statement. *At this distance* means: with pairwise inner
products at most `N15.c0`, a rational number slightly above the largest inner product of the best
configurations; every configuration at least as good as the best one has this property. The sections are those
of [analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).
