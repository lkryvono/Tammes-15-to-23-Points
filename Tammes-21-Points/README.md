# The Tammes problem for 21 points

> This folder belongs to a [repository](../README.md) with solutions of the Tammes problem for several numbers of points, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**.

This folder contains a Lean 4 formalization of the solution of the Tammes problem for $N=21$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 21 points have a best configuration, that this configuration is unique up to orthogonal
transformations and relabelling of the points, and where it lies: its coordinates are given up to
$10^{-11}$, its least distance is the angle $45.6132231057\ldots^\circ$, and the 40 pairs of
points at this distance are listed.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 21 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 21 equal caps that do not overlap: their angular
diameter is then $45.6132231057\ldots^\circ$. Two of the caps touch each other exactly when their
centres are one of the 40 pairs. In the best configuration three caps touch five others, eleven
touch four, and seven touch three.

![The best configuration of 21 points on the unit sphere, rotating: 21 equal caps around the points, and 40 arcs that join the centres of caps that touch.](Visualization/tammes-21-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{20})$ of 21 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 20}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,20$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

Let $X^0=(x^0_0,\ldots,x^0_{20})$ be the following 21 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,20$.

```math
X^0=\left(\begin{array}{rrr}
0.471478933425 & -0.675066033067 & -0.567444681300\\
-0.098681607703 & -0.263553644449 & 0.959583981108\\
-0.585988088580 & 0.774164974199 & 0.239346094110\\
0.586968669625 & -0.786765092072 & 0.190967198167\\
0.989103537452 & -0.140427457760 & 0.044207706421\\
-0.128854230850 & -0.869456206528 & 0.476909312262\\
0.755265024877 & 0.479261042858 & 0.447083431806\\
0.743290865575 & 0.044035384098 & -0.667517471008\\
-0.798515219173 & -0.517570164058 & 0.307399691000\\
-0.016287164181 & 0.501476766375 & 0.865017792342\\
0.564137684800 & 0.737598389542 & -0.371075852532\\
-0.986744292834 & 0.161518900937 & -0.015727212090\\
0.168616147094 & 0.950565727880 & 0.260755425484\\
-0.772628682886 & -0.434433667522 & -0.462938772307\\
-0.148334551673 & -0.368320127479 & -0.917789270189\\
-0.205204688824 & -0.934193595940 & -0.291844754945\\
-0.195159971421 & 0.885921210986 & -0.420780457578\\
0.641439117557 & -0.233127811254 & 0.730894850227\\
0.088581164561 & 0.369801695317 & -0.924878415483\\
-0.649769302519 & 0.292911585325 & -0.701429010439\\
-0.693651507190 & 0.161479001743 & 0.701977292061
\end{array}\right)
```

Let $K$ be the set of the following 40 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,3),\ (0,7),\ (0,14),\ (0,15),\ (1,5),\ (1,9),\ (1,17),\ (1,20),\ (2,11),\\
(2,12),\ (2,16),\ (2,20),\ (3,4),\ (3,5),\ (3,17),\ (4,6),\ (4,7),\ (4,17),\\
(5,8),\ (5,15),\ (6,12),\ (6,17),\ (7,10),\ (7,18),\ (8,11),\ (8,13),\ (9,12),\\
(9,20),\ (10,12),\ (10,16),\ (11,13),\ (11,19),\ (11,20),\ (12,16),\ (13,14),\ (13,15),\\
(13,19),\ (14,18),\ (16,18),\ (18,19).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{20})$ of 21 points of $S^2$ with the
following properties:

1. Every configuration $Y$ of 21 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to $X$.
2. If $x_{i,k}$ denotes the coordinate number $k$ of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for all $i=0,\ldots,20$ and $k=0,1,2$.
3. The least distance satisfies $45.6132231057^\circ\lt d(X)\lt45.6132231058^\circ$ and
   $|\cos d(X)-0.699498431066377|\le10^{-13}$.
4. For $0\le i\lt j\le20$ the points $x_i$ and $x_j$ touch each other if and only if $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X$. So
the theorem describes all of them: after a relabelling every best configuration is the image of
$X$ under an orthogonal transformation, and the same 40 pairs of its points touch each other.

`tammes_21_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase21.lean](Showcase21.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is the table $X^0$, `contacts` is the list of the 40 pairs of
$K$, `leastDistance X` is $d(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees.

```lean
theorem tammes_21_points :
    ∃ X : Fin 21 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      45.6132231057 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 45.6132231058 ∧
      |Real.cos (leastDistance X) - 0.699498431066377| ≤ 1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 21 → Point` has the members `Y 0`, …, `Y 20`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 21)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 21 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 21 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 21 → Point) (i j : Fin 21) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 21 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 21)),
    ∀ i, Y i = U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 21 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)
```

<table><tr><td>

**Dependencies:** The proof of `tammes_21_points` in
[Showcase21_WithProofs.lean](Showcase21_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`. The proof uses the theorem for
22 points, which is proved in the folder [Tammes-22-Points](../Tammes-22-Points).

</td></tr></table>

## The ideas of the proof

Let $c_0=0.699499$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Y$ be a configuration of 21 points with
$d(Y)\ge d(X)$. Then any two points of $Y$ have a distance of more than $d_0$. The proof shows
that $Y$ is congruent to $X$.

* **Existence.** The pairs of $K$ give equations for the coordinates of the points. An interval
  form of Newton's method shows that they have a solution near the table $X^0$. This solution is
  the configuration $X$; it has the properties 2 to 4.
* **No further point.** There are no 22 points on the sphere with distances of at least $d_0$: by
  the theorem for 22 points, which is also proved in this repository, the least distance of 22
  points is less than $44.7401611672^\circ$, and $d_0$ is larger than this. So every point of the
  sphere has a distance of less than $d_0$ from a point of $Y$, and the circle through the corners
  of a face of the convex hull of $Y$ has an angular radius of less than $d_0$. The convex hull,
  with its faces cut into triangles where necessary, is a triangulation of the sphere with 21
  vertices, 57 edges and 38 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality leaves two kinds of triangulations: every vertex has between four and
  seven neighbours; or one vertex has eight and all others have between four and seven. In the
  second kind further inequalities, whose weights also distinguish this vertex, its neighbours and
  the other vertices, leave few possibilities for the numbers of neighbours around this vertex. It
  follows that three vertices which are joined to each other by edges are always the corners of
  one of the triangles.
* **The search.** A search builds the triangulations of both kinds triangle by triangle. Every
  triangle has a price, which depends on the numbers of neighbours of its corners and of the three
  vertices opposite to its sides, and a partial triangulation whose prices exceed a budget is not
  continued. The inequality remains true if the numbers of neighbours are replaced by any other
  numbers between four and seven, and most of the finished triangulations are excluded by such a
  replacement. Lean does not trust the program that found the steps of the search: the kernel
  repeats all 30,587,693 steps for the first kind and all 1,007,065 for the second. The results
  are lists of 1,934 and 43 triangulations. The first list contains that of $X$.
* **The other triangulations.** For 1,768 triangulations of the first list and for all 43 of the
  second one inequality with weights made for the triangulation shows that no configuration has
  it. For 165 others of the first list several inequalities and case distinctions shorten the
  possible intervals for the lengths of the edges step by step until nothing is left. Together
  these are 90,610 inequalities; two triangulations need 26,661 and 21,418 of them.
* **The triangulation of $X$.** If $Y$ has the triangulation of $X$, then 154,181 inequalities and
  1,768 case distinctions on the length of an edge show that the inner products of $Y$ at the 57
  edges lie in one of 747 boxes, that is, in one of 747 lists of intervals. In a box the angles at
  the vertices, which add up to $2\pi$, and bounds for their derivatives restrict the inner
  products at the edges further. It turns out that 746 of the boxes are impossible. In the last
  one, after a relabelling of the points, the inner products of $Y$ at the edges differ from those
  of $X$ by at most $1913/1000000$. This is the longest part of the proof, because by a numerical
  computation another configuration with the same triangulation has a least distance which is only
  $0.00029^\circ$ smaller than that of $X$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$ and in $Y$. Eighteen
  combinations of these equations are linear relations between the differences of the inner
  products at the edges. Since no inner product of $Y$ exceeds $\cos d(X)$, the relations force
  all differences to be zero. So $X$ and $Y$ have the same lengths of the edges, and $Y$ is
  congruent to $X$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase21.lean](Showcase21.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase21_WithProofs.lean](Showcase21_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N21/Statement.lean](LeanCode/N21/Statement.lean): the theorem in the form of the
  library, `N21.Tammes21`, with inner products in place of distances.
  [Tammes/LeastDistance.lean](../LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N21/Proof.lean](LeanCode/N21/Proof.lean): the end of the proof, `N21.tammes21`.
- [LeanCode/N21/Ref.lean](LeanCode/N21/Ref.lean): the existence of the configuration $X$,
  `N21.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [Tammes/Ref.lean](../LeanCode/Tammes/Ref.lean).
- [Tammes/GeoMain.lean](../LeanCode/Tammes/GeoMain.lean): the convex hull as a triangulation,
  `Tammes.exists_hull`. [Tammes/GeoClique.lean](../LeanCode/Tammes/GeoClique.lean): three vertices
  that are joined to each other are the corners of a triangle.
- [Tammes/MainHull.lean](../LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Shows.basic`. [Tammes/FaceCov.lean](../LeanCode/Tammes/FaceCov.lean): the tables bound
  the functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N21/None.lean](LeanCode/N21/None.lean): no 22 points, from the theorem for 22 points
  (`N21.none22`). [LeanCode/N21/Degrees.lean](LeanCode/N21/Degrees.lean): the two kinds of
  triangulations (`N21.degrees`).
- [Tammes/WideRun.lean](../LeanCode/Tammes/WideRun.lean): the search is sound.
  [LeanCode/N21/GenSearch.lean](LeanCode/N21/GenSearch.lean) and
  [LeanCode/N21/GenSearch8.lean](LeanCode/N21/GenSearch8.lean): its results for the two kinds,
  `N21.search` and `N21.search8`. The data of the searches are in the modules `GenC…` and `GenE…`.
- [Tammes/Cert.lean](../LeanCode/Tammes/Cert.lean): a triangulation is excluded by one inequality
  (`Tammes.SOut.of_cert`). [Tammes/MainRun.lean](../LeanCode/Tammes/MainRun.lean): the steps that
  shorten the intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
  [Tammes/CertSplit.lean](../LeanCode/Tammes/CertSplit.lean): the case distinctions
  (`Tammes.CertK.split_sound`). [Tammes/LocQuick.lean](../LeanCode/Tammes/LocQuick.lean): the
  restrictions from the angle sums in a box (`Tammes.Loc.K.Frame.goes_quick7`).
- [LeanCode/N21/COut.lean](LeanCode/N21/COut.lean): the other triangulations are excluded
  (`N21.out`). [LeanCode/N21/Near.lean](LeanCode/N21/Near.lean): the triangulation of $X$ leads to
  the neighbourhood of $X$ (`N21.near`).
- [LeanCode/N21/Loc.lean](LeanCode/N21/Loc.lean): uniqueness in this neighbourhood,
  `N21.local_unique`, from the general theorem `Tammes.Loc.K.Inst.unique` in
  [Tammes/LocUnique.lean](../LeanCode/Tammes/LocUnique.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Contents of this folder

| Path | Contents |
| --- | --- |
| [Showcase21.lean](Showcase21.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase21_WithProofs.lean](Showcase21_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The 34 readable Lean modules of the case: the statement, the parts of the proof for 21 points, and their assembly. |
| [Certificates](Certificates) | The data of the certificates: 1,447 further Lean modules in 7 compressed archives, for the tables of the functions of a side, the numbers of neighbours, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. `unpack.py` writes them into `LeanCode/N21`. |
| [Visualization](Visualization) | The animation above, an SVG file of 320 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |

The definitions, the checkers and the theorems that are common to all cases are in the folder
[LeanCode](../LeanCode) of the repository.

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](../lake-manifest.json). In the main folder of the repository, the commands

```sh
python3 unpack.py 21
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase21 Showcase21_WithProofs
```

unpack the data modules of this case and those of the case of 22 points, whose theorem it uses,
and compile the two showcase files with everything that they import. `Showcase21.lean` produces
one expected `sorry` warning; the other warnings concern a deprecated tactic name and large
exponents in the common library. `unpack.py` compares all modules with the SHA-256 values of the
manifests; it needs Python 3 only. `LEAN_NUM_THREADS` is the number of modules that are compiled
at a time. With the option `--log-level=warning` Lake shows warnings and errors only. Without it
Lake also prints many lines that begin with `PANIC at` and name a file of the compiler: they come
from the part of Lean that translates definitions into executable code, which cannot treat the
long stored numbers. The proofs do not use this code, the kernel checks the numbers themselves,
and the build ends without an error.

The proof consists of 3,583 modules on top of Mathlib. Their build from the beginning took 43.3
hours of CPU time, and no process needed more than 13.5 GB of memory (the largest one is that of
`Showcase21_WithProofs.lean`, which loads all modules; the compiled files that it maps into its
memory are included). The compiled files take 15.2 GB of disk space. The program `leanchecker` of
Lean has sent the compiled modules through the kernel once more, in 43.4 hours of CPU time, and
accepted all of them. These figures were measured on a computer cluster that ran other jobs.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `21` of
his repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. Its list of 7,130,855 triangulations, which comes from a program for the generation
of graphs, is replaced by the search in the kernel; the 23,847 patterns of the numbers of
neighbours by a few inequalities; the separate search for the largest term of every triangle by
tables that are common to all triangles; and the steps in the neighbourhood of the best
configuration, with a Taylor expansion at the end, by comparisons of the angle sums. All weights
are new.
