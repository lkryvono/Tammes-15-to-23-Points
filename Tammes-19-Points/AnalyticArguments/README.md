# AnalyticArguments

The arguments of the proof.

| File | Contents |
| --- | --- |
| [analytic_arguments.pdf](analytic_arguments.pdf), [analytic_arguments.tex](analytic_arguments.tex) | The proof in the form that Lean verifies: the theorem, the plan of the proof, all arguments, the exact statements that the finite computations establish, and the names of the Lean theorems. |

The text is written for readers who know neither Lean nor this repository. It covers the case of 19
points from the beginning to the end; the chapters on the methods are the same as in the folders for
other numbers of points, with the numbers of this case.

* Section 1 states the theorem, which is the statement of [Showcase19.lean](../Showcase19.lean), and
  describes the shape of the configuration. Section 2 explains the plan of the proof in six steps
  and gives the size of the computations.
* Section 3 shows that the convex hull of a configuration to which no point can be added defines a
  triangulation of the sphere into small triangles, and writes every angle of a triangle as a sum of
  two simple terms. The Lean files are those of the library with names `Geo…`.
* Section 4 reduces an inequality for all triangles that can occur to finitely many sums of integers
  from a table. Lean files: `Face…`, `MainGrid`.
* Section 5 proves the basic inequality and derives its first consequences: bounds for the degrees
  of the vertices, and that every closed path of three edges is a triangle, except around a vertex
  of degree 3. Lean files: `MainHull`, `Deg…`, `GeoClique…`.
* Section 6 gives every triangle a price and describes the complete search for the triangulations
  that stay within their budget. It leaves 1,554 triangulations. Lean files: `Gen…`, `Wide…`,
  `FaceCol…`.
* Section 7 defines the certificates for a single triangulation and the subdivision into boxes of
  edge lengths. Lean files: `Cert…`, `MainRun`, `MainTree`, `MainEnds`.
* Sections 8 and 9 exclude the exceptional cases of a vertex of degree 8 and of a vertex of degree
  3.
* Sections 10 and 11 report on the triangulations for which one certificate is not enough, and show
  that a best configuration with the triangulation of $X^\ast$ is close to $X^\ast$ up to the place
  of the free point.
* Section 12 describes how the 18 points of the core are treated without the free point, and proves
  the statements of the theorem about the free point.
* Section 13 proves the uniqueness of the core of $X^\ast$ in its neighbourhood from the sums of the
  angles at the vertices. Lean files: `Loc…`.
* Section 14 shows that the configuration $X^\ast$ of the theorem exists, as an exact solution of a
  system of equations near the decimal numbers, and completes the proof of the theorem. Lean files:
  `Ref…`, `Main`.
* Section 15 explains which parts are general theorems and which are computations, lists the
  statements with their Lean theorems, and compares the proof with the computer-assisted proof of
  Lukas Liehr, on which it is based.

The library is in the folder [LeanCode](../../LeanCode/README.md) of the repository, the files for
19 points are in [LeanCode](../LeanCode/README.md) and [Certificates](../Certificates/README.md) of
this folder. To compile the note:

```sh
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
pdflatex analytic_arguments.tex
```
