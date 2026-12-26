# Certificates

The computational part of the proof for 15 points: exact data on which the Lean kernel evaluates the checkers
of [LeanCode](../../LeanCode). This folder holds the data, 378 Lean modules in 4 compressed archives.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with up to 128 levels (files `T…`), and the same numbers in the packed form that the certificates use (files `CT…`, `PT…`, `BT…`) (Section 4) | 54 | 1.2 | `N15.T128.cov`, `N15.PT128.tabs` |
| [Triangulations](Triangulations.tar.xz) | The stored search in the 33 classes of degrees. It leaves 479 triangulations (Section 6) | 46 | 0.3 | `N15.classes_found`, `N15.search` |
| [Exclusion](Exclusion.tar.xz) | The certificates for the triangulations of the list. 459 of them are excluded by one certificate each on a coarse grid, the other 19 by a certificate on a finer grid or by chains or trees of boxes. For the first triangulation, that of the best configurations, the boxes lead to the neighbourhood of the configuration (Sections 7 and 8) | 258 | 4.9 | `N15.easy`, `N15.out`, `N15.into0` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificates of the two configurations (`LocData1`, `LocData2`), and the last boxes, which lie in one of the two neighbourhoods (`Ends`, files `Leaf…`) (Sections 9 and 11) | 20 | 0.05 | `N15.local_unique1`, `N15.local_unique2`, `N15.near` |

The third column gives the number of modules, the fourth the size of the archive. The modules have 15.9 MB in
unpacked form. The theorems are in the modules of the archives or in the modules of [LeanCode](../LeanCode)
that import them.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an alphabet of 64
characters (`packed "…"`), definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on the data.
Almost all of these modules were written by programs. Their headers often name the program; the programs are
not part of this repository, and nothing in the verification depends on them: Lean checks the modules as they
are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/N15](../LeanCode/N15). From the root of the
repository:

```sh
python3 unpack.py 15
```

This writes the modules, also those for 16 points, whose theorem is used, and then compares every Lean module
of these cases with the manifests. [MANIFEST.sha256](MANIFEST.sha256) lists the SHA-256 of the 397 modules of
the library `N15`, of a data module in its unpacked form. `python3 unpack.py 15 --check` only compares the
modules, and `python3 unpack.py 15 --clean` removes the unpacked modules again.
