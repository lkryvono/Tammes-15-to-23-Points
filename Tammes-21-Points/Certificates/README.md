# Certificates

The computational part of the proof for 21 points: exact data on which the Lean kernel evaluates the checkers
of [LeanCode](../../LeanCode). This folder holds the data, 1,447 Lean modules in 7 compressed archives.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with up to 64 levels (files `T…`), and the same numbers in the packed form that the certificates use (files `CT…`, `PT…`, `BT…`) (Section 4) | 26 | 0.3 | `N21.T64.cov`, `N21.PT64.tabs` |
| [Degrees](Degrees.tar.xz) | Prices of the triangles for the degrees of their vertices and of the opposite vertices (`Opp`), and the possible neighbourhoods of a vertex of degree 8 (files `Hub…`, `Gate…`) (Sections 5 and 8) | 8 | 0.03 | `N21.Opp.prices`, `N21.words8` |
| [Triangulations](Triangulations.tar.xz) | The stored search in the 66 classes of degrees. It leaves 1,934 triangulations with degrees 4 to 7, and 43 with a vertex of degree 8 (Section 6) | 499 | 26.7 | `N21.classes_found`, `N21.search`, `N21.search8` |
| [Exclusion-1](Exclusion-1.tar.xz), [Exclusion-2](Exclusion-2.tar.xz), [Exclusion-3](Exclusion-3.tar.xz) | The certificates for the triangulations of the list. 1,767 of them are excluded by one certificate each on a coarse grid, the other 166 by a certificate on a finer grid or by chains or trees of boxes. For the first triangulation, that of the best configuration, the boxes lead to the neighbourhood of the configuration (Sections 7 and 9) | 330 | 108.3 | `N21.easy`, `N21.out`, `N21.into0` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificates (files `LocData…`), and the last boxes: they are empty or lie in the neighbourhood (files `L…`, `Hole…`) (Sections 10 and 11) | 584 | 23.0 | `N21.local_unique`, `N21.near` |

The third column gives the number of modules, the fourth the size of the archives. The modules have 254.6 MB
in unpacked form. The theorems are in the modules of the archives or in the modules of [LeanCode](../LeanCode)
that import them.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an alphabet of 64
characters (`packed "…"`), definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on the data.
Almost all of these modules were written by programs. Their headers often name the program; the programs are
not part of this repository, and nothing in the verification depends on them: Lean checks the modules as they
are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/N21](../LeanCode/N21). From the root of the
repository:

```sh
python3 unpack.py 21
```

This writes the modules, also those for 22 points, whose theorem is used, and then compares every Lean module
of these cases with the manifests. [MANIFEST.sha256](MANIFEST.sha256) lists the SHA-256 of the 1,481 modules
of the library `N21`, of a data module in its unpacked form. `python3 unpack.py 21 --check` only compares the
modules, and `python3 unpack.py 21 --clean` removes the unpacked modules again.
