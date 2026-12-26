# LeanCode

The part of the proof that belongs to 17 points. The folder is the source directory of the Lake library `N17`;
the module `N17.Main` is the file [N17/Main.lean](N17/Main.lean). The library common to all cases is in
[LeanCode](../../LeanCode).

The folder holds 17 modules with 952 lines, which are described below. The 105 data modules of the
certificates belong to the same library. They are stored in [Certificates](../Certificates), and
[unpack.py](../../unpack.py) writes them into the folder `N17`. The proof ends in
[Showcase17_WithProofs.lean](../Showcase17_WithProofs.lean), which derives the theorem
`Tammes17.tammes_17_points` from `N17.tammes17`.

| Modules | Contents and main theorems |
| --- | --- |
| `Statement` | The theorem for 17 points in terms of inner products (`N17.Tammes17`), with the coordinates of the points to twelve decimal places. (Section 1) |
| `Angles` | The same theorem in terms of angular distances. |
| `RefData`, `Ref` | The best configuration exists: an exact solution of the equations of the contacts near the decimal table (`N17.exists_X`). (Section 11) |
| `Rows`, `Price` | The thirty bounds for one triangle that this case uses, checked in one evaluation (`N17.tiles17`, `N17.prices17`), and the prices of the triangles by the degrees of their vertices. (Sections 4 and 5) |
| `More` | There are no eighteen points at this distance (`N17.none18` in `End`), all degrees are between 4 and 7 (`N17.degrees`), and every cycle of three edges is a triangle of the hull (`N17.clique`). (Section 5) |
| `GenMaps` | The list of the 480 triangulations that the search leaves; the first one is the hull of the best configuration. (Section 6) |
| `GenPrices`, `GenAll`, `GenSearch` | The search over all triangulations: the 43 classes of degrees (`N17.classes_all`), and the result that the hull of a configuration at this distance is one of the triangulations of the list, up to reflection (`N17.search17`). (Section 6) |
| `C16` | 473 of the 479 other triangulations are excluded by one certificate each on a coarse grid (`N17.easy`). (Section 7) |
| `COut` | No triangulation of the list except the first one belongs to a configuration at this distance (`N17.out`); and with the first one a configuration lies in the neighbourhood of the best configuration (`N17.near`). (Sections 7 and 8) |
| `LocK`, `Loc` | Local uniqueness: in this neighbourhood there is no other configuration (`N17.local_unique`). (Section 10) |
| `Main`, `End` | The cutoff `N17.c0` for the inner products, the triangulation of the best configuration, and the assembly of the proof (`N17.tammes17`). |

The points have the numbers 0 to 16, as in the statement. *At this distance* means: with pairwise inner
products at most `N17.c0`, a rational number slightly above the largest inner product of the best
configuration; every configuration at least as good as the best one has this property. The sections are those
of [analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).
