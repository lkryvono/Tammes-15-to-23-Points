# The Tammes problem for 15 to 23 points

> This repository is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**, led by Henry Cohn, Javier Gómez-Serrano, Liudmyla Kryvonos, Lukas Liehr, and Mitchell A. Taylor. The project homepage [lean-geometry.com](https://lean-geometry.com) provides links to various other repositories associated with the project.

This repository contains a Lean 4 formalization of the solution of the Tammes problem for 15 to 23
points on the sphere. The Tammes problem asks how $N$ points have to be placed on the unit sphere
$S^2$ of three-dimensional space so that the least distance between two of the points is as large
as possible. For every $N$ from 15 to 23 the repository proves which least distance is the
greatest possible one and describes all configurations that have it.

The problem is named after the botanist Pieter Tammes, who met it in 1930 in his study of the
places of exit on pollen grains. It has a second form. Around each point draw the spherical cap
whose angular radius is half the least distance. These caps have the same size, and no two of them
overlap. So the problem also asks how large $N$ equal caps can be that do not overlap, and the
greatest least distance is their angular diameter.

<p align="center">
<a href="Tammes-15-Points"><img src="Tammes-15-Points/Visualization/tammes-15-points.svg" width="32%" alt="The first best configuration of 15 points on the unit sphere, rotating"></a>
<a href="Tammes-16-Points"><img src="Tammes-16-Points/Visualization/tammes-16-points.svg" width="32%" alt="The best configuration of 16 points on the unit sphere, rotating"></a>
<a href="Tammes-17-Points"><img src="Tammes-17-Points/Visualization/tammes-17-points.svg" width="32%" alt="The best configuration of 17 points on the unit sphere, rotating"></a>
<a href="Tammes-18-Points"><img src="Tammes-18-Points/Visualization/tammes-18-points.svg" width="32%" alt="The best configuration of 18 points on the unit sphere, rotating"></a>
<a href="Tammes-19-Points"><img src="Tammes-19-Points/Visualization/tammes-19-points.svg" width="32%" alt="A best configuration of 19 points on the unit sphere, rotating"></a>
<a href="Tammes-20-Points"><img src="Tammes-20-Points/Visualization/tammes-20-points.svg" width="32%" alt="A best configuration of 20 points on the unit sphere, rotating"></a>
<a href="Tammes-21-Points"><img src="Tammes-21-Points/Visualization/tammes-21-points.svg" width="32%" alt="The best configuration of 21 points on the unit sphere, rotating"></a>
<a href="Tammes-22-Points"><img src="Tammes-22-Points/Visualization/tammes-22-points.svg" width="32%" alt="The best configuration of 22 points on the unit sphere, rotating"></a>
<a href="Tammes-23-Points"><img src="Tammes-23-Points/Visualization/tammes-23-points.svg" width="32%" alt="A best configuration of 23 points on the unit sphere, rotating"></a>
</p>

The figures show one best configuration for each number of points, with the caps and with arcs
between the centres of caps that touch each other. Every case has its own folder; the numbers in
the first column of the following table lead to these folders. In the last column configurations
that differ only by an orthogonal transformation and a relabelling of the points count as one.

| Number of points | Greatest least distance | Pairs of points at this distance | Best configurations |
| ---: | ---: | ---: | --- |
| [15](Tammes-15-Points) | 53.6578501299…° | 30 | two |
| [16](Tammes-16-Points) | 52.2443957527…° | 32 | one |
| [17](Tammes-17-Points) | 51.0903285516…° | 34 | one |
| [18](Tammes-18-Points) | 49.5566547684…° | 34 | one |
| [19](Tammes-19-Points) | 47.6919141087…° | 34 | 18 points in fixed places, one free point |
| [20](Tammes-20-Points) | 47.4310362267…° | 39 | 18 points in fixed places, two free points |
| [21](Tammes-21-Points) | 45.6132231057…° | 40 | one |
| [22](Tammes-22-Points) | 44.7401611671…° | 42 | one |
| [23](Tammes-23-Points) | 43.7099642052…° | 43 | 22 points in fixed places, one free point |

## The theorem

A *configuration* of $N$ points is a family $Y=(y_0,\ldots,y_{N-1})$ of points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle $\angle(x,y)=\arccos\langle x,y\rangle$ between them. The
*least distance* of $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le N-1}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation of $\mathbb{R}^3$ and a relabelling of the points.

**Theorem.** For every $N\in\lbrace15,16,17,18,19,20,21,22,23\rbrace$ there exists a configuration
$X$ of $N$ points with $d(Y)\le d(X)$ for all configurations $Y$ of $N$ points. Its least distance
$d(X)$ has the digits in the table above, and the number of the pairs of points of $X$ that touch
each other is the one in the table. The configurations $Y$ with $d(Y)=d(X)$ are the following:

* For $N=15$ there are exactly two best configurations up to orthogonal transformations and
  relabelling. They have 14 points in common, and the last point has two places.
* For $N=16$, $N=17$, $N=18$, $N=21$ and $N=22$ the best configuration is unique up to orthogonal
  transformations and relabelling.
* For $N=19$, $N=20$ and $N=23$ some points are free: 18 of the 19 points, 18 of the 20 points and
  22 of the 23 points have the same places in all best configurations, up to orthogonal
  transformations and relabelling, and the other points can be moved a little without changing the
  least distance.

The README of each case states the theorem in full, in mathematical language and in Lean. There
the configuration $X$ is given by a table of coordinates, which are correct up to $10^{-11}$, and
the pairs of points that touch each other are listed. For 19, 20 and 23 points it also says
exactly which places are allowed for the free points.

<table><tr><td>

**Dependencies:** The proofs of the nine theorems `tammes_15_points`, …, `tammes_23_points` in the files
`Showcase15_WithProofs.lean`, …, `Showcase23_WithProofs.lean` compile and depend only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. They use neither
`native_decide` nor `sorry`.

</td></tr></table>

## The strategy of the proof

All cases are proved with the same strategy. Let $X$ be the configuration of the theorem, and let
$Y$ be a configuration of $N$ points with $d(Y)\ge d(X)$. The convex hull of $Y$, with its faces
cut into triangles where necessary, is a triangulation of the sphere with the points of $Y$ as
vertices. The angles at every vertex add up to $2\pi$, and the hull is convex at every edge.
Weights for the vertices and for the edges combine these conditions into one inequality for a sum
over the triangles, in which the term of a triangle depends only on its three sides. If upper
bounds for the terms are too small together, then no configuration has this triangulation.

With weights that depend only on the numbers of neighbours of the vertices, this inequality leaves
finitely many triangulations, which a search finds. For most of them one inequality with other
weights shows that no configuration has them. For the others, several inequalities restrict the
lengths of the edges step by step. In the end only the triangulation of $X$ remains, with lengths
of the edges close to those of $X$. There the condition that the angles at the vertices add up to
$2\pi$ shows that $Y$ and $X$ have the same lengths of the edges.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check. The
programs that found the data are not trusted and are not part of the proof. The README of each
case describes the ideas in more detail, and its folder `AnalyticArguments` contains the complete
proof.

## Repository layout

| Path | Contents |
| --- | --- |
| [Tammes-15-Points](Tammes-15-Points), [Tammes-16-Points](Tammes-16-Points), [Tammes-17-Points](Tammes-17-Points), [Tammes-18-Points](Tammes-18-Points), [Tammes-19-Points](Tammes-19-Points), [Tammes-20-Points](Tammes-20-Points), [Tammes-21-Points](Tammes-21-Points), [Tammes-22-Points](Tammes-22-Points), [Tammes-23-Points](Tammes-23-Points) | One folder for each number of points. |
| [LeanCode](LeanCode) | The library `Tammes` with the definitions, the checkers and the theorems that are common to all cases: 202 modules. |
| [unpack.py](unpack.py) | Writes the data of the certificates into the folders `LeanCode` of the cases and compares all modules with their SHA-256 values. |
| [lakefile.toml](lakefile.toml), [lake-manifest.json](lake-manifest.json), [lean-toolchain](lean-toolchain) | The Lean project, the revision of Mathlib and the version of Lean. |

The folder of each case has the same structure:

| Path | Contents |
| --- | --- |
| `README.md` | The theorem in mathematical language and in Lean, the ideas of the proof, and the places of its parts in the Lean code. |
| `Showcase<N>.lean` | The statement of the theorem, with all definitions that it uses. It imports only Mathlib and has `sorry` in place of the proof. |
| `Showcase<N>_WithProofs.lean` | The same statement with its proof. |
| `comparator.json` | Comparator configuration for the theorem and its definitions. |
| `AnalyticArguments` | The complete proof in mathematical language, as TeX and PDF. |
| `LeanCode` | The readable Lean modules of the case. |
| `Certificates` | The data of the certificates as compressed archives, with a list of SHA-256 values. |
| `Visualization` | The figure, and the program that writes it. |

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](lake-manifest.json). The following commands unpack the data of all cases and
compile the showcase files with everything that they import:

```sh
python3 unpack.py
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning
```

One case can be built alone. For example, the commands for 17 points are

```sh
python3 unpack.py 17
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase17 Showcase17_WithProofs
```

Each file `Showcase<N>.lean` produces one expected `sorry` warning; the other warnings concern a
deprecated tactic name and large exponents in the common library. `unpack.py` needs Python 3 only.
`LEAN_NUM_THREADS` is the number of modules that are compiled at a time. With the option
`--log-level=warning` Lake shows warnings and errors only. Without it Lake also prints many lines
that begin with `PANIC at` and name a file of the compiler: they come from the part of Lean that
translates definitions into executable code, which cannot treat the long stored numbers. The
proofs do not use this code, the kernel checks the numbers themselves, and the build ends without
an error.

The size of the cases is very different:

| Number of points | Modules of the proof | Archives | Unpacked | Compiled | CPU time of the build | Largest memory | Uses the theorem for |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 15 | 663 | 6.5 MB | 15.9 MB | 2.0 GB | 3.6 h | 7.2 GB | 16 |
| 16 | 244 | 1.6 MB | 3.5 MB | 0.7 GB | 28 min | 7.4 GB |  |
| 17 | 213 | 1.1 MB | 2.7 MB | 0.6 GB | 38 min | 7.4 GB |  |
| 18 | 394 | 4.7 MB | 8.0 MB | 1.1 GB | 51 min | 7.5 GB |  |
| 19 | 1,413 | 42.0 MB | 75.3 MB | 4.0 GB | 7.5 h | 8.4 GB | 20 |
| 20 | 286 | 2.4 MB | 5.9 MB | 0.8 GB | 61 min | 7.6 GB |  |
| 21 | 3,583 | 158.3 MB | 254.6 MB | 15.2 GB | 43.3 h | 13.5 GB | 22 |
| 22 | 2,102 | 229.6 MB | 342.7 MB | 7.3 GB | 25.8 h | 10.6 GB |  |
| 23 | 2,571 | 154.5 MB | 243.5 MB | 4.2 GB | 23.4 h | 9.9 GB |  |

The second column counts the modules of this repository that the showcase file with the proof
imports, those of the library among them. The proof for 15 points uses the theorem for 16 points,
the proof for 19 points uses the theorem for 20 points and the proof for 21 points uses the
theorem for 22 points; so the numbers for 15, 19 and 21 points contain those for 16, 20 and 22
points, except for the sizes of the archives. The column "Compiled" gives the disk space of the
compiled files, without Mathlib. The largest memory is that of the process that compiles
`Showcase<N>_WithProofs.lean`, which loads all modules of the proof; it includes the compiled
files that the process maps into its memory. Together, the build of all cases took about 79 h of
CPU time, and the compiled files take 25 GB. The CPU times and the memory were measured on a
computer cluster that ran other jobs. The program `leanchecker` of Lean has sent the compiled
modules of all cases through the kernel once more and accepted all of them.

## The reference proof

The Lean proofs follow computer-assisted proofs of Lukas Liehr, which are in his repository
[Tammes](https://github.com/lukasliehr/Tammes) together with the programs that verify their
certificates (revision `ecb97b2`). The plan of the proofs is taken from there: the inequality for
a triangulation, with weights that take the convexity at the edges into account, the reduction to
finitely many triangulations, and the comparison near the best configuration. So are the
coordinates of the best configurations.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proofs is used. The lists of triangulations, which come from a program for the generation of
graphs there, are replaced by a search in the kernel; the patterns of the numbers of neighbours by
a few inequalities; and the separate search for the largest term of every triangle by tables that
are common to all triangles. All weights are new, and so is most of the way from the triangulation
of the best configuration to the configuration itself. The README of each case says more about the
differences.
