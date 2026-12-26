# Certificates

The computational part of the proof for 20 points: exact data on which the Lean kernel evaluates the checkers
of [LeanCode](../../LeanCode). This folder holds the data, 171 Lean modules in 4 compressed archives.

| Archive | What it establishes | Modules | MB | Main theorems |
| --- | --- | ---: | ---: | --- |
| [AngleTables](AngleTables.tar.xz) | Tables of bounds for the angles of a spherical triangle, at the nodes of grids with up to 96 levels (files `T…`), and the same numbers in the packed form that the certificates use (files `CT…`, `PT…`) (Section 4) | 23 | 0.6 | `N20.T96.cov`, `N20.PT96.tabs` |
| [Triangulations](Triangulations.tar.xz) | The stored search in the 60 classes of degrees. It leaves 1,132 triangulations (Section 6) | 128 | 1.4 | `N20.classes_found`, `N20.search` |
| [Exclusion](Exclusion.tar.xz) | The certificates for the triangulations of the list. 1,126 of them are excluded by one certificate each on a coarse grid, the other 5 by a certificate on a finer grid or by chains or trees of boxes. For the first triangulation, that of the best configuration, the boxes lead to the neighbourhood of the configuration (Sections 7 and 8) | 19 | 0.4 | `N20.easy`, `N20.out`, `N20.near` |
| [Neighbourhood](Neighbourhood.tar.xz) | The local certificate: weights of the angle sums in the neighbourhood of the best configuration (`LocData`) (Sections 9 and 11) | 1 | 0.00 | `N20.local_unique` |

The third column gives the number of modules, the fourth the size of the archive. The modules have 5.9 MB in
unpacked form. The theorems are in the modules of the archives or in the modules of [LeanCode](../LeanCode)
that import them.

A data module contains natural numbers, in decimal or hexadecimal notation or as text over an alphabet of 64
characters (`packed "…"`), definitions that arrange them, and theorems of the form
`check data = true := by decide +kernel`, which the Lean kernel proves by evaluating a checker on the data.
Almost all of these modules were written by programs. Their headers often name the program; the programs are
not part of this repository, and nothing in the verification depends on them: Lean checks the modules as they
are.

## Unpacking

Lean needs the data modules as `.lean` files in [LeanCode/N20](../LeanCode/N20). From the root of the
repository:

```sh
python3 unpack.py 20
```

This writes the modules and then compares every Lean module of the case and of the common library with the
manifests. [MANIFEST.sha256](MANIFEST.sha256) lists the SHA-256 of the 187 modules of the library `N20`, of a
data module in its unpacked form. `python3 unpack.py 20 --check` only compares the modules, and
`python3 unpack.py 20 --clean` removes the unpacked modules again.
