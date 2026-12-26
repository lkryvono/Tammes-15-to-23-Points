# The Tammes problem for 23 points

> This folder belongs to a [repository](../README.md) with solutions of the Tammes problem for several numbers of points, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**.

This folder contains a Lean 4 formalization of the solution of the Tammes problem for $N=23$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 22 of the 23 points have the same places in all best configurations, up to orthogonal
transformations and relabelling of the points, and that the last point can be moved in a small
region without changing the least distance. It also says where the points lie: the coordinates of
one best configuration are given up to $10^{-11}$, the least distance is the angle
$43.7099642052\ldots^\circ$, and the 43 pairs of points at this distance are listed.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 23 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 23 equal caps that do not overlap: their angular
diameter is then $43.7099642052\ldots^\circ$. Of the 22 caps in the fixed places five touch five
others, ten touch four, and seven touch three. The last cap lies in a hole between them, which is
larger than the cap.

![A best configuration of 23 points on the unit sphere, rotating: 23 equal caps around the points, 43 arcs that join the centres of caps that touch, and the free point in a separate colour.](Visualization/tammes-23-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{22})$ of 23 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 22}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,22$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

The point with the label 20 plays a special role. The points $z_i$ with $i\ne20$ of a
configuration $Z=(z_0,\ldots,z_{22})$ are called the *core* of $Z$, and $z_{20}$ is called its
*free point*. Let

```math
R(Z)=\lbrace y\in S^2:\ \angle(y,z_i)\ge d(Z)\ \text{for all}\ i\ne20\rbrace
```

be the set of the places that are allowed for the free point. For $y\in R(Z)$ let $Z^y$ be the
configuration $Z$ with the free point at the place $y$; the points of the core remain where they
are.

Let $X^0=(x^0_0,\ldots,x^0_{22})$ be the following 23 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,22$.

```math
X^0=\left(\begin{array}{rrr}
-0.016583313254 & -0.997467996460 & 0.069156270570\\
0.764616638283 & 0.441156883648 & -0.469831885328\\
0.925537100363 & -0.259400770012 & -0.275848357559\\
-0.748862847891 & -0.076140895172 & -0.658336539417\\
-0.590706859957 & 0.633802145809 & -0.499359835758\\
-0.707197163278 & -0.003940822383 & 0.707005404626\\
-0.162267263826 & -0.489448457121 & -0.856801927468\\
0.421557773932 & -0.765403573326 & -0.486257558477\\
-0.239839475885 & 0.968597826969 & 0.065538350586\\
0.930240296254 & 0.278954016602 & 0.238406476100\\
-0.981145531427 & -0.189098305564 & 0.039940918783\\
-0.587156085765 & -0.685019231817 & 0.431272979665\\
-0.304464984034 & 0.622084519111 & 0.721326503450\\
0.792332248669 & -0.425016381520 & 0.437687883267\\
0.488038007780 & -0.127007033686 & -0.863532348182\\
0.128284333758 & 0.816168001723 & -0.563394109550\\
0.432578574647 & 0.518158653889 & 0.737826121899\\
-0.148193508743 & 0.248116783786 & -0.957327919560\\
-0.608813028351 & -0.729558126585 & -0.311595308764\\
0.151266801044 & -0.677277171215 & 0.720009713999\\
-0.826277104677 & 0.527009337678 & 0.198814748666\\
0.497097504232 & 0.863849832918 & 0.081593734151\\
-0.022649437876 & -0.009569286522 & 0.999697670158
\end{array}\right)
```

Let $K$ be the set of the following 43 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,7),\ (0,11),\ (0,19),\ (1,2),\ (1,14),\ (1,15),\ (1,21),\ (2,7),\ (2,9),\\
(2,13),\ (2,14),\ (3,4),\ (3,6),\ (3,10),\ (4,8),\ (4,15),\ (4,17),\ (5,10),\\
(5,11),\ (5,12),\ (5,22),\ (6,7),\ (6,14),\ (6,17),\ (6,18),\ (7,14),\ (8,12),\\
(8,15),\ (8,21),\ (9,13),\ (9,16),\ (9,21),\ (10,11),\ (10,18),\ (11,18),\ (12,16),\\
(13,19),\ (14,17),\ (15,17),\ (15,21),\ (16,21),\ (16,22),\ (19,22).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{22})$ of 23 points of $S^2$ with the
following properties:

1. Every configuration $Y$ of 23 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to one of the configurations $X^{y}$ with $y\in R(X)$.
2. Every point $y\in S^2$ with $\lVert y-x_{20}\rVert\le1/100000$ belongs to $R(X)$.
3. If $x_{i,k}$ denotes the coordinate number $k$ of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for all $i=0,\ldots,22$ and $k=0,1,2$.
4. The least distance satisfies $43.7099642052^\circ\lt d(X)\lt43.7099642053^\circ$ and
   $|\cos d(X)-0.722846984868400|\le10^{-13}$.
5. For $0\le i\lt j\le22$ the points $x_i$ and $x_j$ touch each other if and only if $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X^{y}$
with $y\in R(X)$. So the core is the same in all best configurations, up to orthogonal
transformations and relabelling, and the free point may be placed wherever its distances are large
enough. The second property says that the free point can really be moved. The label 20 does not
occur in $K$: the 43 pairs consist of points of the core, and they touch each other in every
configuration $X^{y}$.

`tammes_23_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase23.lean](Showcase23.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is the table $X^0$, `contacts` is the list of the 43 pairs of
$K$, `leastDistance X` is $d(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees. In the definitions below `freeRegion X` is the set $R(X)$, and `moveFreePoint X y` is the
configuration $X^y$.

```lean
theorem tammes_23_points :
    ∃ X : Fin 23 → Point,
      IsMaximizerWithFreePoint X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      43.7099642052 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 43.7099642053 ∧
      |Real.cos (leastDistance X) - 0.722846984868400| ≤ 1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 23 → Point` has the members `Y 0`, …, `Y 22`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 23)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 23 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 23 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 23 → Point) (i j : Fin 23) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 23 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 23)),
    ∀ i, Y i = U (Z (σ i))

def core : Set (Fin 23) :=
  {i | i ≠ 20}

def freeRegion (Z : Fin 23 → Point) : Set Point :=
  {y | ‖y‖ = 1 ∧ ∀ i ∈ core, leastDistance Z ≤ angularDistance y (Z i)}

def moveFreePoint (Z : Fin 23 → Point) (y : Point) : Fin 23 → Point :=
  fun i => if i = 20 then y else Z i

def IsMaximizerWithFreePoint (Z : Fin 23 → Point) : Prop :=
  IsConfiguration Z ∧
  (∀ y, ‖y‖ = 1 → ‖y - Z 20‖ ≤ 1 / 100000 → y ∈ freeRegion Z) ∧
  ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧
    (leastDistance Y = leastDistance Z ↔ ∃ y ∈ freeRegion Z, Congruent Y (moveFreePoint Z y))
```

<table><tr><td>

**Dependencies:** The proof of `tammes_23_points` in
[Showcase23_WithProofs.lean](Showcase23_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c_0=0.722848$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Y$ be a configuration of 23 points with
$d(Y)\ge d(X)$. Then any two points of $Y$ have a distance of more than $d_0$. The proof shows
that $Y$ is congruent to one of the configurations $X^y$ with $y\in R(X)$.

* **Existence.** The pairs of $K$ give equations for the coordinates of the 22 points of the core.
  An interval form of Newton's method shows that they have a solution near the table $X^0$. For
  the free point the proof takes a point of the sphere with explicit rational coordinates, whose
  distances from the other points are larger than those of the pairs of $K$. This gives the
  configuration $X$ with the properties 2 to 5.
* **No further point.** There are no 24 points on the sphere with distances of at least $d_0$. So
  every point of the sphere has a distance of less than $d_0$ from a point of $Y$, and the circle
  through the corners of a face of the convex hull of $Y$ has an angular radius of less than
  $d_0$. The convex hull, with its faces cut into triangles where necessary, is a triangulation of
  the sphere with 23 vertices, 63 edges and 42 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that there are no 24 points with distances of at least $d_0$, and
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
  repeats all 153,611,480 steps for the first kind and all 7,079,000 for the second. The results
  are lists of 5,302 and 114 triangulations.
* **The other triangulations.** For 5,100 triangulations of the first list and for all 114 of the
  second one inequality with weights made for the triangulation shows that no configuration has
  it. For 190 others of the first list several inequalities and case distinctions shorten the
  possible intervals for the lengths of the edges step by step until nothing is left. Together
  these are 21,436 inequalities, at most 1,198 for one triangulation.
* **The triangulations of $X$.** The free point can be moved, and some faces of the hull are
  almost in a common plane with a neighbour. So the proof does not compare $Y$ with $X$ in one
  triangulation only. For twelve triangulations of the first list, that of $X$ among them, 15,912
  inequalities and 113 case distinctions on the length of an edge show that the inner products of
  $Y$ at the edges lie in one of 51 boxes, that is, in one of 51 lists of intervals. In a box the
  angles at the vertices, which add up to $2\pi$, and bounds for their derivatives restrict the
  inner products at the edges further. It turns out that 42 of the boxes are impossible, among
  them all boxes of three of the twelve triangulations. In each of the other nine, one for each of
  the other nine triangulations, after a relabelling of the points, the inner products of $Y$ at
  the edges between points of the core differ from those of $X$ by at most $21/100000$, in one of
  the boxes by at most $113/1000000$.
* **Uniqueness of the core.** The core is compared in one fixed triangulation. Where a
  triangulation of $Y$ has other edges, or a hole around the free point, the angle sums at the
  vertices determine the lengths of the missing edges. The angles at the vertices of the core add
  up to $2\pi$ in $X$ and in $Y$. Eighteen combinations of these equations are linear relations
  between the differences of the inner products at the edges. Since no inner product of $Y$
  exceeds $\cos d(X)$, the relations force all differences to be zero. So $X$ and $Y$ have the
  same core, up to an orthogonal transformation and the relabelling, and the free point of $Y$
  lies in $R(X)$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase23.lean](Showcase23.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase23_WithProofs.lean](Showcase23_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N23/Statement.lean](LeanCode/N23/Statement.lean): the theorem in the form of the
  library, `N23.Tammes23`, with inner products in place of distances.
  [Tammes/LeastDistance.lean](../LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N23/Proof.lean](LeanCode/N23/Proof.lean): the end of the proof, `N23.tammes23`.
- [LeanCode/N23/Ref.lean](LeanCode/N23/Ref.lean): the existence of the configuration $X$,
  `N23.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [Tammes/Ref.lean](../LeanCode/Tammes/Ref.lean).
- [Tammes/GeoMain.lean](../LeanCode/Tammes/GeoMain.lean): the convex hull as a triangulation,
  `Tammes.exists_hull`. [Tammes/GeoClique.lean](../LeanCode/Tammes/GeoClique.lean): three vertices
  that are joined to each other are the corners of a triangle.
- [Tammes/MainHull.lean](../LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Shows.basic`. [Tammes/FaceCov.lean](../LeanCode/Tammes/FaceCov.lean): the tables bound
  the functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N23/More.lean](LeanCode/N23/More.lean): no 24 points (`N23.none24`).
  [LeanCode/N23/Degrees.lean](LeanCode/N23/Degrees.lean): the two kinds of triangulations
  (`N23.degrees`).
- [Tammes/WideRun.lean](../LeanCode/Tammes/WideRun.lean): the search is sound.
  [LeanCode/N23/GenSearch.lean](LeanCode/N23/GenSearch.lean) and
  [LeanCode/N23/GenSearch8.lean](LeanCode/N23/GenSearch8.lean): its results for the two kinds,
  `N23.search` and `N23.search8`. The data of the searches are in the modules `GenC…` and `GenE…`.
- [Tammes/Cert.lean](../LeanCode/Tammes/Cert.lean): a triangulation is excluded by one inequality
  (`Tammes.SOut.of_cert`). [Tammes/MainRun.lean](../LeanCode/Tammes/MainRun.lean): the steps that
  shorten the intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
  [Tammes/CertSplit.lean](../LeanCode/Tammes/CertSplit.lean): the case distinctions
  (`Tammes.CertK.split_sound`). [Tammes/LocFastP.lean](../LeanCode/Tammes/LocFastP.lean): the
  restrictions from the angle sums in a box (`Tammes.Loc.K.Frame.goes_fast7`).
- [LeanCode/N23/COut.lean](LeanCode/N23/COut.lean): the other triangulations are excluded
  (`N23.out`). [LeanCode/N23/Ends.lean](LeanCode/N23/Ends.lean): the triangulations of $X$, and
  three others, lead to $X$ (`N23.ends`).
- [LeanCode/N23/Loc.lean](LeanCode/N23/Loc.lean): uniqueness of the core in the neighbourhoods,
  `N23.locA_unique` and `N23.locB_unique`, from the general theorem
  `Tammes.Loc.K.Inst.unique_part7` in [Tammes/LocSeven.lean](../LeanCode/Tammes/LocSeven.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Contents of this folder

| Path | Contents |
| --- | --- |
| [Showcase23.lean](Showcase23.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase23_WithProofs.lean](Showcase23_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The 33 readable Lean modules of the case: the statement, the parts of the proof for 23 points, and their assembly. |
| [Certificates](Certificates) | The data of the certificates: 2,350 further Lean modules in 8 compressed archives, for the tables of the functions of a side, the numbers of neighbours, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. `unpack.py` writes them into `LeanCode/N23`. |
| [Visualization](Visualization) | The animation above, an SVG file of 345 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |

The definitions, the checkers and the theorems that are common to all cases are in the folder
[LeanCode](../LeanCode) of the repository.

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](../lake-manifest.json). In the main folder of the repository, the commands

```sh
python3 unpack.py 23
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase23 Showcase23_WithProofs
```

unpack the data modules of this case, and compile the two showcase files with everything that they
import. `Showcase23.lean` produces one expected `sorry` warning; the other warnings concern a
deprecated tactic name and large exponents in the common library. `unpack.py` compares all modules
with the SHA-256 values of the manifests; it needs Python 3 only. `LEAN_NUM_THREADS` is the number
of modules that are compiled at a time. With the option `--log-level=warning` Lake shows warnings
and errors only. Without it Lake also prints many lines that begin with `PANIC at` and name a file
of the compiler: they come from the part of Lean that translates definitions into executable code,
which cannot treat the long stored numbers. The proofs do not use this code, the kernel checks the
numbers themselves, and the build ends without an error.

The proof consists of 2,571 modules on top of Mathlib. Their build from the beginning took 23.4
hours of CPU time, and no process needed more than 9.9 GB of memory (the largest one is that of
`Showcase23_WithProofs.lean`, which loads all modules; the compiled files that it maps into its
memory are included). The compiled files take 4.2 GB of disk space. The program `leanchecker` of
Lean has sent the compiled modules through the kernel once more, in 25.2 hours of CPU time, and
accepted all of them. These figures were measured on a computer cluster that ran other jobs.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `23` of
his repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. Its list of 38,119,109 triangulations, which comes from a program for the
generation of graphs, is replaced by the search in the kernel; the 42,491 patterns of the numbers
of neighbours by a few inequalities; the separate search for the largest term of every triangle by
tables that are common to all triangles; and the steps in the neighbourhood of the best
configuration, with a Taylor expansion at the end, by comparisons of the angle sums. All weights
are new.
