# Certificates

The computational part of the proof for 19 points: exact data on which the Lean kernel evaluates the checkers
of [LeanCode](../../LeanCode). This folder holds the data, 1,000 Lean modules in 5 compressed archives.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with up to 64 levels (files `T…`), and the same numbers in the packed form that the certificates use (files `CT…`, `PT…`, `BT…`) (Section 4) | 22 | 0.3 | `N19.T64.cov`, `N19.PT64.tabs` |
| [Degrees](Degrees.tar.xz) | Prices of the triangles for the degrees of their vertices and of the opposite vertices (`Opp`), and the possible neighbourhoods of a vertex of degree 3 or 8 (files `Hub…`, `Gate…`) (Sections 5, 8 and 9) | 12 | 0.04 | `N19.Opp.prices`, `N19.words3`, `N19.words8` |
| [Triangulations](Triangulations.tar.xz) | The stored search in the 54 classes of degrees. It leaves 1,554 triangulations with degrees 4 to 7, 42 with a vertex of degree 8 and 43 with a vertex of degree 3 (Sections 6 and 9) | 218 | 6.3 | `N19.classes_found`, `N19.search`, `N19.search8`, `N19.found3` |
| [Exclusion](Exclusion.tar.xz) | The certificates for the triangulations of the list. 1,372 of them are excluded by one certificate each on a coarse grid, the other 181 by a certificate on a finer grid or by chains or trees of boxes. For the first triangulation, that of the best configuration, the boxes lead to the neighbourhood of the configuration (Sections 7 and 10) | 665 | 35.0 | `N19.easy`, `N19.out`, `N19.into0` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificate of the 18 rigid points (`LocData`), and the last boxes: 32 of 34 are empty, two lie in the neighbourhood (`Ends`, files `Lf…`) (Sections 11 and 13) | 83 | 0.4 | `N19.local_unique`, `N19.near` |

The third column gives the number of modules, the fourth the size of the archive. The modules have 75.3 MB in
unpacked form. The theorems are in the modules of the archives or in the modules of [LeanCode](../LeanCode)
that import them.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an alphabet of 64
characters (`packed "…"`), definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on the data.
Almost all of these modules were written by programs. Their headers often name the program; the programs are
not part of this repository, and nothing in the verification depends on them: Lean checks the modules as they
are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/N19](../LeanCode/N19). From the root of the
repository:

```sh
python3 unpack.py 19
```

This writes the modules, also those for 20 points, whose theorem is used, and then compares every Lean module
of these cases with the manifests. [MANIFEST.sha256](MANIFEST.sha256) lists the SHA-256 of the 1,031 modules
of the library `N19`, of a data module in its unpacked form. `python3 unpack.py 19 --check` only compares the
modules, and `python3 unpack.py 19 --clean` removes the unpacked modules again.
