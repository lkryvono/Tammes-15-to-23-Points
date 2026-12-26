# LeanCode

The part of the proof that belongs to 23 points. The folder is the source directory of the Lake library `N23`;
the module `N23.Main` is the file [N23/Main.lean](N23/Main.lean). The library common to all cases is in
[LeanCode](../../LeanCode).

The folder holds 33 modules with 1,135 lines, which are described below. The 2,350 data modules of the
certificates belong to the same library. They are stored in [Certificates](../Certificates), and
[unpack.py](../../unpack.py) writes them into the folder `N23`. The proof ends in
[Showcase23_WithProofs.lean](../Showcase23_WithProofs.lean), which derives the theorem
`Tammes23.tammes_23_points` from `N23.tammes23`.

| Modules | Contents and main theorems |
| --- | --- |
| `Statement` | The theorem for 23 points in terms of inner products (`N23.Tammes23`), with the coordinates of the points to twelve decimal places. (Section 1) |
| `RefData`, `RefA`, `RefB`, `RefC`, `Ref` | The best configuration exists: an exact solution of the equations of the contacts near the decimal table (`N23.exists_X`). (Section 13) |
| `More`, `Pair`, `Degrees`, `Clique` | The degrees of the vertices of the hull: all are between 4 and 7, or exactly one vertex has degree 8 (`N23.degrees`). Every cycle of three edges is a triangle of the hull (`N23.clique`). (Section 5) |
| `GenRef`, `GenMaps`, `GenMaps8` | The list of the 5,302 triangulations that the search leaves; the first one is the hull of the best configuration. `GenMaps8` lists those with a vertex of degree 8. (Section 6) |
| `GenPrices`, `GenPrices8`, `GenAll`, `GenAll8`, `GenCls8`, `GenJ`, `GenJ8`, `GenSearch`, `GenSearch8`, `Search` | The search over all triangulations: the 78 classes of degrees (`N23.classes_all`), and the result that the hull of a configuration at this distance is one of the triangulations of the list, up to reflection (`N23.search`, `N23.search8` for a vertex of degree 8). (Sections 6 and 8) |
| `CEasy` | 5,072 of the 5,301 other triangulations are excluded by one certificate each on a coarse grid (`N23.easy`). (Section 7) |
| `COne`, `COut` | No triangulation of the list except 12 belongs to a configuration at this distance (`N23.out`). (Sections 7 and 9) |
| `Ends` | The 12 triangulations that are left: the best configurations have several of them, because one point is free and some faces are almost in one plane. A configuration with such a triangulation lies in a neighbourhood of the rigid 22 points and is a best configuration (`N23.ends`). (Section 10) |
| `LocK`, `LocKB`, `Loc` | Local uniqueness of the rigid 22 points, from two local certificates (`N23.locA_unique`, `N23.locB_unique`). (Section 12) |
| `Main`, `Final`, `Proof` | The cutoff `N23.c0` for the inner products, one triangulation of the best configuration, and the assembly of the proof (`N23.tammes23`). |

The points have the numbers 0 to 22, as in the statement. *At this distance* means: with pairwise inner
products at most `N23.c0`, a rational number slightly above the largest inner product of the best
configuration; every configuration at least as good as the best one has this property. The sections are those
of [analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf).
