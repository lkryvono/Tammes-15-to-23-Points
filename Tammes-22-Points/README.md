# The Tammes problem for 22 points

> This folder belongs to a [repository](../README.md) with solutions of the Tammes problem for several numbers of points, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**.

This folder contains a Lean 4 formalization of the solution of the Tammes problem for $N=22$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 22 points have a best configuration, that this configuration is unique up to orthogonal
transformations and relabelling of the points, and where it lies: its coordinates are given up to
$10^{-11}$, its least distance is the angle $44.7401611671\ldots^\circ$, and the 42 pairs of
points at this distance are listed.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 22 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 22 equal caps that do not overlap: their angular
diameter is then $44.7401611671\ldots^\circ$. Two of the caps touch each other exactly when their
centres are one of the 42 pairs. In the best configuration six caps touch five others, six touch
four, and ten touch three.

![The best configuration of 22 points on the unit sphere, rotating: 22 equal caps around the points, and 42 arcs that join the centres of caps that touch.](Visualization/tammes-22-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{21})$ of 22 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 21}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,21$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

Let $X^0=(x^0_0,\ldots,x^0_{21})$ be the following 22 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,21$.

```math
X^0=\left(\begin{array}{rrr}
0.458385577772 & -0.567887803644 & 0.683656422893\\
0.914355488883 & 0.394746960641 & -0.090160285128\\
-0.187114058121 & 0.834131451936 & -0.518857446843\\
0.137073838857 & 0.721446182223 & 0.678768125988\\
-0.005823315941 & -0.971826354367 & 0.235626029863\\
0.133667984692 & -0.361689487782 & -0.922666561818\\
0.375304057164 & 0.926790052737 & -0.014389677668\\
-0.433384732389 & 0.878737594553 & 0.199994784061\\
-0.534394075990 & 0.372034758221 & 0.758955275509\\
-0.374138096952 & 0.205044635506 & -0.904421020244\\
0.495300146587 & -0.809994259625 & -0.313985770644\\
-0.822581616836 & 0.454225581985 & -0.342109053248\\
-0.806903824004 & -0.286529220780 & -0.516533856050\\
-0.247912859135 & -0.844508330685 & -0.474705059673\\
0.789809162458 & -0.164972213415 & -0.590750078881\\
-0.706058181623 & -0.698687460969 & 0.115402235891\\
-0.967357619628 & 0.002787238689 & 0.253399816592\\
0.744988409807 & 0.217785885852 & 0.630524842632\\
0.933420637113 & -0.331163433523 & 0.138045986934\\
-0.343389289881 & -0.543051835367 & 0.766275733467\\
0.103363077285 & 0.029528222448 & 0.994205289834\\
0.482090545666 & 0.522018656323 & -0.703622930433
\end{array}\right)
```

Let $K$ be the set of the following 42 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,4),\ (0,18),\ (0,20),\ (1,6),\ (1,14),\ (1,17),\ (1,18),\ (1,21),\ (2,6),\\
(2,7),\ (2,9),\ (2,11),\ (2,21),\ (3,6),\ (3,7),\ (3,8),\ (3,20),\ (4,10),\\
(4,13),\ (4,15),\ (4,19),\ (5,9),\ (5,13),\ (5,14),\ (7,8),\ (8,16),\ (8,20),\\
(9,11),\ (9,12),\ (10,13),\ (10,14),\ (11,12),\ (11,16),\ (12,15),\ (13,15),\ (14,18),\\
(14,21),\ (15,16),\ (15,19),\ (17,18),\ (17,20),\ (19,20).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{21})$ of 22 points of $S^2$ with the
following properties:

1. Every configuration $Y$ of 22 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to $X$.
2. If $x_{i,k}$ denotes the coordinate number $k$ of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for all $i=0,\ldots,21$ and $k=0,1,2$.
3. The least distance satisfies $44.7401611671^\circ\lt d(X)\lt44.7401611672^\circ$ and
   $|\cos d(X)-0.710306258579690|\le1.1\cdot10^{-13}$.
4. For $0\le i\lt j\le21$ the points $x_i$ and $x_j$ touch each other if and only if $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X$. So
the theorem describes all of them: after a relabelling every best configuration is the image of
$X$ under an orthogonal transformation, and the same 42 pairs of its points touch each other.

`tammes_22_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase22.lean](Showcase22.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is the table $X^0$, `contacts` is the list of the 42 pairs of
$K$, `leastDistance X` is $d(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees.

```lean
theorem tammes_22_points :
    ∃ X : Fin 22 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      44.7401611671 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 44.7401611672 ∧
      |Real.cos (leastDistance X) - 0.710306258579690| ≤ 1.1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 22 → Point` has the members `Y 0`, …, `Y 21`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 22)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 22 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 22 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 22 → Point) (i j : Fin 22) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 22 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 22)),
    ∀ i, Y i = U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 22 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)
```

<table><tr><td>

**Dependencies:** The proof of `tammes_22_points` in
[Showcase22_WithProofs.lean](Showcase22_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c_0=0.710308$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Y$ be a configuration of 22 points with
$d(Y)\ge d(X)$. Then any two points of $Y$ have a distance of more than $d_0$. The proof shows
that $Y$ is congruent to $X$.

* **Existence.** The pairs of $K$ give equations for the coordinates of the points. An interval
  form of Newton's method shows that they have a solution near the table $X^0$. This solution is
  the configuration $X$; it has the properties 2 to 4.
* **No further point.** There are no 23 points on the sphere with distances of at least $d_0$. So
  every point of the sphere has a distance of less than $d_0$ from a point of $Y$, and the circle
  through the corners of a face of the convex hull of $Y$ has an angular radius of less than
  $d_0$. The convex hull, with its faces cut into triangles where necessary, is a triangulation of
  the sphere with 22 vertices, 60 edges and 40 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that there are no 23 points with distances of at least $d_0$, and
  it leaves two kinds of triangulations: every vertex has between four and seven neighbours; or
  one vertex has eight and all others have between four and seven. In the second kind further
  inequalities, whose weights also distinguish this vertex, its neighbours and the other vertices,
  leave few possibilities for the numbers of neighbours around this vertex. It follows that three
  vertices which are joined to each other by edges are always the corners of one of the triangles.
* **The search.** A search builds the triangulations of both kinds triangle by triangle. Every
  triangle has a price, which depends on the numbers of neighbours of its corners and of the three
  vertices opposite to its sides, and a partial triangulation whose prices exceed a budget is not
  continued. The inequality remains true if the numbers of neighbours are replaced by any other
  numbers between four and seven, and most of the finished triangulations are excluded by such a
  replacement. Lean does not trust the program that found the steps of the search: the kernel
  repeats all 91,635,916 steps for the first kind and all 3,533,135 for the second. The results
  are lists of 1,435 and 24 triangulations. The first list contains that of $X$.
* **The other triangulations.** For 1,356 triangulations of the first list and for all 24 of the
  second one inequality with weights made for the triangulation shows that no configuration has
  it. For 78 others of the first list several inequalities and case distinctions shorten the
  possible intervals for the lengths of the edges step by step until nothing is left. Together
  these are 42,753 inequalities; three triangulations need 21,093, 10,869 and 6,769 of them.
* **The triangulation of $X$.** If $Y$ has the triangulation of $X$, then 244,191 inequalities and
  2,030 case distinctions on the length of an edge show that the inner products of $Y$ at the 60
  edges lie in one of 581 boxes, that is, in one of 581 lists of intervals. In a box the angles at
  the vertices, which add up to $2\pi$, and bounds for their derivatives restrict the inner
  products at the edges further. It turns out that 559 of the boxes are impossible. In the other
  22, after a relabelling of the points, the inner products of $Y$ at the edges differ from those
  of $X$ by at most $2617/250000$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$ and in $Y$. Nineteen
  combinations of these equations are linear relations between the differences of the inner
  products at the edges. Since no inner product of $Y$ exceeds $\cos d(X)$, the relations force
  all differences to be zero. So $X$ and $Y$ have the same lengths of the edges, and $Y$ is
  congruent to $X$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase22.lean](Showcase22.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase22_WithProofs.lean](Showcase22_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N22/Statement.lean](LeanCode/N22/Statement.lean): the theorem in the form of the
  library, `N22.Tammes22`, with inner products in place of distances.
  [Tammes/LeastDistance.lean](../LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N22/Proof.lean](LeanCode/N22/Proof.lean): the end of the proof, `N22.tammes22`.
- [LeanCode/N22/Ref.lean](LeanCode/N22/Ref.lean): the existence of the configuration $X$,
  `N22.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [Tammes/Ref.lean](../LeanCode/Tammes/Ref.lean).
- [Tammes/GeoMain.lean](../LeanCode/Tammes/GeoMain.lean): the convex hull as a triangulation,
  `Tammes.exists_hull`. [Tammes/GeoClique.lean](../LeanCode/Tammes/GeoClique.lean): three vertices
  that are joined to each other are the corners of a triangle.
- [Tammes/MainHull.lean](../LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Shows.basic`. [Tammes/FaceCov.lean](../LeanCode/Tammes/FaceCov.lean): the tables bound
  the functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N22/More.lean](LeanCode/N22/More.lean): no 23 points (`N22.none23`).
  [LeanCode/N22/Degrees.lean](LeanCode/N22/Degrees.lean): the two kinds of triangulations
  (`N22.degrees`).
- [Tammes/WideRun.lean](../LeanCode/Tammes/WideRun.lean): the search is sound.
  [LeanCode/N22/GenSearch.lean](LeanCode/N22/GenSearch.lean) and
  [LeanCode/N22/GenSearch8.lean](LeanCode/N22/GenSearch8.lean): its results for the two kinds,
  `N22.search` and `N22.search8`. The data of the searches are in the modules `GenC…` and `GenE…`.
- [Tammes/Cert.lean](../LeanCode/Tammes/Cert.lean): a triangulation is excluded by one inequality
  (`Tammes.SOut.of_cert`). [Tammes/MainRun.lean](../LeanCode/Tammes/MainRun.lean): the steps that
  shorten the intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
  [Tammes/CertSplit.lean](../LeanCode/Tammes/CertSplit.lean): the case distinctions
  (`Tammes.CertK.split_sound`). [Tammes/LocQuick.lean](../LeanCode/Tammes/LocQuick.lean): the
  restrictions from the angle sums in a box (`Tammes.Loc.K.Frame.goes_quick7`).
- [LeanCode/N22/COut.lean](LeanCode/N22/COut.lean): the other triangulations are excluded
  (`N22.out`). [LeanCode/N22/Near.lean](LeanCode/N22/Near.lean): the triangulation of $X$ leads to
  the neighbourhood of $X$ (`N22.near`).
- [LeanCode/N22/Loc.lean](LeanCode/N22/Loc.lean): uniqueness in this neighbourhood,
  `N22.local_unique`, from the general theorem `Tammes.Loc.K.Inst.unique` in
  [Tammes/LocUnique.lean](../LeanCode/Tammes/LocUnique.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Contents of this folder

| Path | Contents |
| --- | --- |
| [Showcase22.lean](Showcase22.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase22_WithProofs.lean](Showcase22_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The 33 readable Lean modules of the case: the statement, the parts of the proof for 22 points, and their assembly. |
| [Certificates](Certificates) | The data of the certificates: 1,881 further Lean modules in 10 compressed archives, for the tables of the functions of a side, the numbers of neighbours, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. `unpack.py` writes them into `LeanCode/N22`. |
| [Visualization](Visualization) | The animation above, an SVG file of 334 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |

The definitions, the checkers and the theorems that are common to all cases are in the folder
[LeanCode](../LeanCode) of the repository.

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](../lake-manifest.json). In the main folder of the repository, the commands

```sh
python3 unpack.py 22
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase22 Showcase22_WithProofs
```

unpack the data modules of this case, and compile the two showcase files with everything that they
import. `Showcase22.lean` produces one expected `sorry` warning; the other warnings concern a
deprecated tactic name and large exponents in the common library. `unpack.py` compares all modules
with the SHA-256 values of the manifests; it needs Python 3 only. `LEAN_NUM_THREADS` is the number
of modules that are compiled at a time. With the option `--log-level=warning` Lake shows warnings
and errors only. Without it Lake also prints many lines that begin with `PANIC at` and name a file
of the compiler: they come from the part of Lean that translates definitions into executable code,
which cannot treat the long stored numbers. The proofs do not use this code, the kernel checks the
numbers themselves, and the build ends without an error.

The proof consists of 2,102 modules on top of Mathlib. Their build from the beginning took 25.8
hours of CPU time, and no process needed more than 10.6 GB of memory (the largest one is that of
`Showcase22_WithProofs.lean`, which loads all modules; the compiled files that it maps into its
memory are included). The compiled files take 7.3 GB of disk space. The program `leanchecker` of
Lean has sent the compiled modules through the kernel once more, in 26.4 hours of CPU time, and
accepted all of them. These figures were measured on a computer cluster that ran other jobs.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `22` of
his repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. Its list of 6,746,047 triangulations, which comes from a program for the generation
of graphs, is replaced by the search in the kernel; the 32,046 patterns of the numbers of
neighbours by a few inequalities; the separate search for the largest term of every triangle by
tables that are common to all triangles; and the steps in the neighbourhood of the best
configuration, with a Taylor expansion at the end, by comparisons of the angle sums. All weights
are new.
