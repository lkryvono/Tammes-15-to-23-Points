# LeanCode

The part of the proof that belongs to 19 points. The folder is the source directory of the Lake library `N19`;
the module `N19.Main` is the file [N19/Main.lean](N19/Main.lean). The library common to all cases is in
[LeanCode](../../LeanCode).

The folder holds 31 modules with 1,258 lines, which are described below. The 1,000 data modules of the
certificates belong to the same library. They are stored in [Certificates](../Certificates), and
[unpack.py](../../unpack.py) writes them into the folder `N19`. The proof ends in
[Showcase19_WithProofs.lean](../Showcase19_WithProofs.lean), which derives the theorem
`Tammes19.tammes_19_points` from `N19.tammes19`. The theorem for 19 points uses the theorem for 20 points,
`N20.tammes20`.

| Modules | Contents and main theorems |
| --- | --- |
| `Statement` | The theorem for 19 points in terms of inner products (`N19.Tammes19`), with the coordinates of the points to twelve decimal places. (Section 1) |
| `RefData`, `Ref` | The best configuration exists: an exact solution of the equations of the contacts near the decimal table (`N19.exists_X`). (Section 14) |
| `None` | There are no twenty points at this distance; this follows from the theorem for 20 points (`N19.none20`). |
| `More`, `Pair`, `Three` | The degrees of the vertices of the hull: all are between 4 and 7, or exactly one vertex has degree 8, or exactly one has degree 3 (`N19.degrees`). Every cycle of three edges is a triangle of the hull, if there is no vertex of degree 3 (`N19.clique`). (Section 5) |
| `GenRef`, `GenMaps`, `GenMaps8` | The list of the 1,554 triangulations that the search leaves; the first one is the hull of the best configuration. `GenMaps8` lists those with a vertex of degree 8. (Section 6) |
| `GenPrices`, `GenPrices8`, `GenAll`, `GenAll8`, `GenCls8`, `GenJ`, `GenJ8`, `GenSearch`, `GenSearch8`, `Search` | The search over all triangulations: the 54 classes of degrees (`N19.classes_all`), and the result that the hull of a configuration at this distance is one of the triangulations of the list, up to reflection (`N19.search`, `N19.search8` for a vertex of degree 8). (Sections 6 and 8) |
| `Del3` | The triangulations with a vertex of degree 3, from those with eighteen vertices (`N19.found3`). (Section 9) |
| `CEasy` | 1,372 of the 1,553 other triangulations are excluded by one certificate each on a coarse grid (`N19.easy`). (Section 7) |
| `COne`, `COut` | No triangulation of the list except the first one belongs to a configuration at this distance (`N19.out`). (Sections 7 and 10) |
| `Near` | A configuration with the first triangulation lies in the neighbourhood of the best configuration (`N19.near`). (Section 11) |
| `LocK`, `Loc` | Local uniqueness: in this neighbourhood there is no other configuration (`N19.local_unique`). (Section 13) |
| `Main`, `Final`, `Last`, `Proof` | The cutoff `N19.c0` for the inner products, the triangulation of the best configuration, and the assembly of the proof (`N19.tammes19`). |

The points have the numbers 0 to 18, as in the statement. *At this distance* means: with pairwise inner
products at most `N19.c0`, a rational number slightly above the largest inner product of the best
configuration; every configuration at least as good as the best one has this property. The sections are those
of [analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).
