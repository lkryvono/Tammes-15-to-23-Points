# LeanCode

The part of the proof that belongs to 21 points. The folder is the source directory of the Lake library `N21`;
the module `N21.Main` is the file [N21/Main.lean](N21/Main.lean). The library common to all cases is in
[LeanCode](../../LeanCode).

The folder holds 34 modules with 855 lines, which are described below. The 1,447 data modules of the
certificates belong to the same library. They are stored in [Certificates](../Certificates), and
[unpack.py](../../unpack.py) writes them into the folder `N21`. The proof ends in
[Showcase21_WithProofs.lean](../Showcase21_WithProofs.lean), which derives the theorem
`Tammes21.tammes_21_points` from `N21.tammes21`. The theorem for 21 points uses the theorem for 22 points,
`N22.tammes22`.

| Modules | Contents and main theorems |
| --- | --- |
| `Statement` | The theorem for 21 points in terms of inner products (`N21.Tammes21`), with the coordinates of the points to twelve decimal places. (Section 1) |
| `RefData`, `RefA`, `RefB`, `RefC`, `Ref` | The best configuration exists: an exact solution of the equations of the contacts near the decimal table (`N21.exists_X`). (Section 12) |
| `None` | There are no twenty-two points at this distance; this follows from the theorem for 22 points (`N21.none22`). |
| `More`, `Pair`, `Degrees` | The degrees of the vertices of the hull: all are between 4 and 7, or exactly one vertex has degree 8 (`N21.degrees`). Every cycle of three edges is a triangle of the hull (`N21.clique`). (Section 5) |
| `GenRef`, `GenMaps`, `GenMaps8` | The list of the 1,934 triangulations that the search leaves; the first one is the hull of the best configuration. `GenMaps8` lists those with a vertex of degree 8. (Section 6) |
| `GenPrices`, `GenPrices8`, `GenAll`, `GenAll8`, `GenCls8`, `GenJ`, `GenJ8`, `GenSearch`, `GenSearch8`, `Search` | The search over all triangulations: the 66 classes of degrees (`N21.classes_all`), and the result that the hull of a configuration at this distance is one of the triangulations of the list, up to reflection (`N21.search`, `N21.search8` for a vertex of degree 8). (Sections 6 and 8) |
| `CEasy` | 1,767 of the 1,933 other triangulations are excluded by one certificate each on a coarse grid (`N21.easy`). (Section 7) |
| `COne`, `COut` | No triangulation of the list except the first one belongs to a configuration at this distance (`N21.out`). (Sections 7 and 9) |
| `Ends`, `Near` | A configuration with the first triangulation lies in the neighbourhood of the best configuration (`N21.near`). (Section 10) |
| `LocK`, `Loc` | Local uniqueness: in this neighbourhood there is no other configuration (`N21.local_unique`). (Section 11) |
| `Main`, `Final`, `Last`, `Proof` | The cutoff `N21.c0` for the inner products, the triangulation of the best configuration, and the assembly of the proof (`N21.tammes21`). |

The points have the numbers 0 to 20, as in the statement. *At this distance* means: with pairwise inner
products at most `N21.c0`, a rational number slightly above the largest inner product of the best
configuration; every configuration at least as good as the best one has this property. The sections are those
of [analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).
