# LeanCode

The library `Tammes`: the parts of the proof that are the same for every number of points. It consists of 202
modules with 41,462 lines, which are stored in the folder [Tammes](Tammes) as they are; the module
`Tammes.Model` is the file `Tammes/Model.lean`. The modules that belong to one number $N$ of points are in the
folders `Tammes-N-Points/LeanCode`, and the exact data on which the checkers of this library are evaluated are
in `Tammes-N-Points/Certificates`.

| Topic | Modules | Number | Contents |
| --- | --- | ---: | --- |
| Definitions | `Model`, `Angles`, `LeastDistance`, `Lib` | 4 | Configurations with inner products at most $c$ (`Tammes.Sep`) and congruent configurations; the translation between inner products and angular distances. `Lib` lists the modules of Mathlib that the library imports. |
| Convex hull | `Geo…` | 11 | The convex hull of a configuration that admits no further point: its faces, cut into triangles, form a triangulation of the sphere (`Tammes.IsHull`, `Tammes.exists_hull`). The half angles of a spherical triangle and the sums of the angles at a vertex. |
| One triangle | `Face…` (without `FaceCol…`, `FaceStar…`) | 12 | The angle functions of one side of a spherical triangle, bounds of their second derivatives, and tables of bounds on a grid. A table that passes the checks bounds the functions for all triangles that occur (`Tammes.FaceK.Tab.cov`). |
| Basic inequality | `MainHull`, `MainGrid`, `MainRow`, `MainCol`, `FaceCol…` | 6 | The sum over all triangles of a hull with weights at the vertices and multipliers at the edges (`Tammes.Metric.basic`), and bounds for one triangle from the tables (`Tammes.Grid.Cov.grid`, `Tammes.sum_colours`). |
| Degrees | `Deg…`, `GeoClique…` | 19 | Conditions on weights which show that there is no configuration with one more point, that the degrees of the vertices are bounded (`Tammes.mark_hub`, `Tammes.no_pair`, `Tammes.one_three`), and that every cycle of three edges is a triangle of the hull (`Tammes.IsHull.cliqueW`). |
| Search over triangulations | `Gen…`, `Wide…`, `FaceStar…`, `DelIns` | 82 | A checker that replays a stored search over all triangulations with given numbers of vertices of each degree, with its soundness theorem (`Tammes.Gen.runs_sound`). The files `Wide…` contain the same checker for more than twenty vertices, with stronger tests (`Tammes.Wide.runs_sound`, `Tammes.WideW.runs_sound`); it is used in the cases of 19, 21, 22 and 23 points. `GenGate…` and `DelIns` treat a vertex of degree 3 or 8 (`Tammes.Gate.gate_ok`, `Tammes.Hull27.Del.found_del`). |
| Certificates for one triangulation | `Cert…`, `MainRun`, `MainTree`, `MainEnds`, `MainBlk…` | 26 | A certificate consists of integer weights and shows that a triangulation, or a box of edge lengths of a triangulation, does not occur (`Tammes.SOut.of_cert`, `Tammes.CertK.oneB_sound`, `Tammes.CertK.Blk.one_sound`). Chains and trees of boxes lead to a contradiction or to a neighbourhood of the best configuration (`Tammes.CertK.run_sound`, `Tammes.CertK.split_sound`, `Tammes.CertK.near_of_into`). |
| Local uniqueness | `Loc…` | 34 | Weighted angle sums at the vertices along a path between two configurations: in a neighbourhood of the best configuration there is no other one (`Tammes.Loc.K.Inst.unique`), and in a larger box the edge lengths are improved step by step (`Tammes.Loc.K.Frame.goes_fast`). |
| Existence | `Ref…` | 4 | The best configuration as an exact zero of a system of equations near its decimal approximation (`Tammes.RefK.Data.exists_ref`). |
| Assembly | `Main`, `MainCase`, `MainCases`, `MainDeg` | 4 | Optimality and uniqueness from the parts of the proof (`Tammes.Open.congruent`, `Tammes.OpenCase.end`). |

## Building

The modules are built together with a case. In the main folder of the repository, after `python3 unpack.py`
and `lake exe cache get`, the commands

```sh
lake build --log-level=warning
lake build --log-level=warning Showcase17 Showcase17_WithProofs
```

build all cases or, for example, the case of 17 points. With the option Lake shows warnings and errors only.
Without it Lake also prints many lines that begin with `PANIC at` and name a file of the compiler: the
commands of this library that store large numbers do not mark them as noncomputable, and the part of Lean that
translates definitions into executable code cannot treat them. The proofs do not use this code, the kernel
checks the numbers themselves, and the build ends without an error.

## Checkers and soundness theorems

A checker is a function with values in `Bool` that computes with natural numbers and integers. A certificate
is accepted by a theorem `check data = true := by decide +kernel`, which the Lean kernel proves by evaluating
the checker; the soundness theorem of the checker turns this into a mathematical statement. The files that
define checkers import only the core of Lean, and most of them have names that end with `K` or `Kernel`. The
commands `packed`, `pack_table`, `star_table` and similar ones write number literals and definitions, which
the kernel checks like every other term. No file uses `native_decide`, `sorry` or an additional axiom.

[MANIFEST.sha256](MANIFEST.sha256) contains the SHA-256 of every module of the library, and
[unpack.py](../unpack.py) compares the files with it.

## Names in the comments

Triangles of the hull are called tiles, triangulations are also called maps, and the best configuration is
called the reference. Some comments name programs and files in `work/…` and `cert/…`, or a worker with a
letter. They tell how a module was written. These programs and files are not part of the repository, and
nothing in the verification depends on them: the kernel checks everything that the modules state.
