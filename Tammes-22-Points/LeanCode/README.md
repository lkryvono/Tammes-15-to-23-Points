# LeanCode

The part of the proof that belongs to 22 points. The folder is the source directory of the Lake library `N22`;
the module `N22.Main` is the file [N22/Main.lean](N22/Main.lean). The library common to all cases is in
[LeanCode](../../LeanCode).

The folder holds 33 modules with 809 lines, which are described below. The 1,881 data modules of the
certificates belong to the same library. They are stored in [Certificates](../Certificates), and
[unpack.py](../../unpack.py) writes them into the folder `N22`. The proof ends in
[Showcase22_WithProofs.lean](../Showcase22_WithProofs.lean), which derives the theorem
`Tammes22.tammes_22_points` from `N22.tammes22`.

| Modules | Contents and main theorems |
| --- | --- |
| `Statement` | The theorem for 22 points in terms of inner products (`N22.Tammes22`), with the coordinates of the points to twelve decimal places. (Section 1) |
| `RefData`, `RefA`, `RefB`, `RefC`, `Ref` | The best configuration exists: an exact solution of the equations of the contacts near the decimal table (`N22.exists_X`). (Section 12) |
| `More`, `Pair`, `Degrees` | The degrees of the vertices of the hull: all are between 4 and 7, or exactly one vertex has degree 8 (`N22.degrees`). Every cycle of three edges is a triangle of the hull (`N22.clique`). (Section 5) |
| `GenRef`, `GenMaps`, `GenMaps8` | The list of the 1,435 triangulations that the search leaves; the first one is the hull of the best configuration. `GenMaps8` lists those with a vertex of degree 8. (Section 6) |
| `GenPrices`, `GenPrices8`, `GenAll`, `GenAll8`, `GenCls8`, `GenJ`, `GenJ8`, `GenSearch`, `GenSearch8`, `Search` | The search over all triangulations: the 72 classes of degrees (`N22.classes_all`), and the result that the hull of a configuration at this distance is one of the triangulations of the list, up to reflection (`N22.search`, `N22.search8` for a vertex of degree 8). (Sections 6 and 8) |
| `CEasy` | 1,355 of the 1,434 other triangulations are excluded by one certificate each on a coarse grid (`N22.easy`). (Section 7) |
| `COne`, `COut` | No triangulation of the list except the first one belongs to a configuration at this distance (`N22.out`). (Sections 7 and 9) |
| `Ends`, `Near` | A configuration with the first triangulation lies in the neighbourhood of the best configuration (`N22.near`). (Section 10) |
| `LocK`, `Loc` | Local uniqueness: in this neighbourhood there is no other configuration (`N22.local_unique`). (Section 11) |
| `Main`, `Final`, `Last`, `Proof` | The cutoff `N22.c0` for the inner products, the triangulation of the best configuration, and the assembly of the proof (`N22.tammes22`). |

The points have the numbers 0 to 21, as in the statement. *At this distance* means: with pairwise inner
products at most `N22.c0`, a rational number slightly above the largest inner product of the best
configuration; every configuration at least as good as the best one has this property. The sections are those
of [analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).
