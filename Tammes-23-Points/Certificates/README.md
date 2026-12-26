# Certificates

The computational part of the proof for 23 points: exact data on which the Lean kernel evaluates the checkers
of [LeanCode](../../LeanCode). This folder holds the data, 2,350 Lean modules in 8 compressed archives.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with up to 96 levels (files `T…`), and the same numbers in the packed form that the certificates use (files `CT…`, `PT…`, `BT…`) (Section 4) | 36 | 0.6 | `N23.T96.cov`, `N23.PT96.tabs` |
| [Degrees](Degrees.tar.xz) | Prices of the triangles for the degrees of their vertices and of the opposite vertices (`Opp`), and the possible neighbourhoods of a vertex of degree 8 (files `Hub…`, `Gate…`) (Sections 5 and 8) | 9 | 0.04 | `N23.Opp.prices`, `N23.words8` |
| [Triangulations-1](Triangulations-1.tar.xz), [Triangulations-2](Triangulations-2.tar.xz), [Triangulations-3](Triangulations-3.tar.xz), [Triangulations-4](Triangulations-4.tar.xz) | The stored search in the 78 classes of degrees. It leaves 5,302 triangulations with degrees 4 to 7, and 114 with a vertex of degree 8 (Section 6) | 1,989 | 138.7 | `N23.classes_found`, `N23.search`, `N23.search8` |
| [Exclusion](Exclusion.tar.xz) | The certificates for the triangulations of the list. 5,072 of them are excluded by one certificate each on a coarse grid, the other 229 by a certificate on a finer grid or by chains or trees of boxes. For the 12 triangulations of the best configurations, the boxes lead to the neighbourhood of the configuration (Sections 7 and 9) | 190 | 13.9 | `N23.easy`, `N23.out` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificates (files `LocData…`), and the last boxes: they are empty or lie in the neighbourhood (files `L…`, `Hole…`) (Sections 10 and 12) | 126 | 1.3 | `N23.locA_unique`, `N23.locB_unique`, `N23.ends` |

The third column gives the number of modules, the fourth the size of the archives. The modules have 243.5 MB
in unpacked form. The theorems are in the modules of the archives or in the modules of [LeanCode](../LeanCode)
that import them.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an alphabet of 64
characters (`packed "…"`), definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on the data.
Almost all of these modules were written by programs. Their headers often name the program; the programs are
not part of this repository, and nothing in the verification depends on them: Lean checks the modules as they
are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/N23](../LeanCode/N23). From the root of the
repository:

```sh
python3 unpack.py 23
```

This writes the modules and then compares every Lean module of the case and of the common library with the
manifests. [MANIFEST.sha256](MANIFEST.sha256) lists the SHA-256 of the 2,383 modules of the library `N23`, of
a data module in its unpacked form. `python3 unpack.py 23 --check` only compares the modules, and
`python3 unpack.py 23 --clean` removes the unpacked modules again.
