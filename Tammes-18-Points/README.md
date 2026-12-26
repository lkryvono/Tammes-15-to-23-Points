# The Tammes problem for 18 points

> This folder belongs to a [repository](../README.md) with solutions of the Tammes problem for several numbers of points, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**.

This folder contains a Lean 4 formalization of the solution of the Tammes problem for $N=18$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 18 points have a best configuration, that this configuration is unique up to orthogonal
transformations and relabelling of the points, and where it lies: its coordinates are given up to
$10^{-11}$, its least distance is the angle $49.5566547684\ldots^\circ$, and the 34 pairs of
points at this distance are listed.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 18 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 18 equal caps that do not overlap: their angular
diameter is then $49.5566547684\ldots^\circ$. Two of the caps touch each other exactly when their
centres are one of the 34 pairs. In the best configuration two caps touch five others, ten touch
four, and six touch three.

![The best configuration of 18 points on the unit sphere, rotating: 18 equal caps around the points, and 34 arcs that join the centres of caps that touch.](Visualization/tammes-18-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{17})$ of 18 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 17}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,17$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

Let $X^0=(x^0_0,\ldots,x^0_{17})$ be the following 18 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,17$.

```math
X^0=\left(\begin{array}{rrr}
-0.588102305073 & 0.167575111703 & 0.791235907113\\
0.651444848015 & 0.341099581126 & -0.677695127436\\
0.163866757319 & -0.937841646122 & 0.305942368176\\
0.766579367751 & -0.391768279416 & 0.508796313058\\
0.179806189189 & -0.831658928453 & -0.525369547132\\
0.041518370434 & -0.368409858384 & 0.928735915728\\
-0.630009672893 & -0.684529746179 & -0.366751739816\\
-0.709571872000 & 0.080458841308 & -0.700024380520\\
-0.603748592073 & -0.643837112446 & 0.470065325467\\
0.939541648789 & 0.324528580749 & 0.109282617411\\
0.386387108898 & 0.916155667345 & -0.106601103506\\
0.862451287186 & -0.388917210631 & -0.323915390969\\
0.044200312936 & -0.146139465754 & -0.988276069166\\
-0.669247858731 & 0.735734604493 & -0.103932166991\\
0.480129401219 & 0.336004949396 & 0.810294040498\\
-0.996549144540 & -0.013219142640 & 0.081945450051\\
-0.140511840811 & 0.830110304341 & 0.539604767602\\
-0.116741164565 & 0.672232234281 & -0.731078192596
\end{array}\right)
```

Let $K$ be the set of the following 34 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,5),\ (0,15),\ (0,16),\ (1,9),\ (1,11),\ (1,12),\ (1,17),\ (2,3),\ (2,4),\\
(2,8),\ (3,5),\ (3,9),\ (3,11),\ (3,14),\ (4,6),\ (4,11),\ (4,12),\ (5,8),\\
(5,14),\ (6,7),\ (6,8),\ (7,12),\ (7,15),\ (7,17),\ (8,15),\ (9,10),\ (9,11),\\
(9,14),\ (10,16),\ (10,17),\ (13,15),\ (13,16),\ (13,17),\ (14,16).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{17})$ of 18 points of $S^2$ with the
following properties:

1. Every configuration $Y$ of 18 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to $X$.
2. If $x_{i,k}$ denotes the coordinate number $k$ of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for all $i=0,\ldots,17$ and $k=0,1,2$.
3. The least distance satisfies $49.5566547684^\circ\lt d(X)\lt49.5566547685^\circ$ and
   $|\cos d(X)-0.648695832223116|\le1.1\cdot10^{-13}$.
4. For $0\le i\lt j\le17$ the points $x_i$ and $x_j$ touch each other if and only if $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X$. So
the theorem describes all of them: after a relabelling every best configuration is the image of
$X$ under an orthogonal transformation, and the same 34 pairs of its points touch each other.

`tammes_18_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase18.lean](Showcase18.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is the table $X^0$, `contacts` is the list of the 34 pairs of
$K$, `leastDistance X` is $d(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees.

```lean
theorem tammes_18_points :
    ∃ X : Fin 18 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      49.5566547684 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 49.5566547685 ∧
      |Real.cos (leastDistance X) - 0.648695832223116| ≤ 1.1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 18 → Point` has the members `Y 0`, …, `Y 17`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 18)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 18 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 18 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 18 → Point) (i j : Fin 18) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 18 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 18)),
    ∀ i, Y i = U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 18 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)
```

<table><tr><td>

**Dependencies:** The proof of `tammes_18_points` in
[Showcase18_WithProofs.lean](Showcase18_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c_0=0.648697$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Y$ be a configuration of 18 points with
$d(Y)\ge d(X)$. Then any two points of $Y$ have a distance of more than $d_0$. The proof shows
that $Y$ is congruent to $X$.

* **Existence.** The pairs of $K$ give equations for the coordinates of the points. An interval
  form of Newton's method shows that they have a solution near the table $X^0$. This solution is
  the configuration $X$; it has the properties 2 to 4.
* **No further point.** There are no 19 points on the sphere with distances of at least $d_0$. So
  every point of the sphere has a distance of less than $d_0$ from a point of $Y$, and the circle
  through the corners of a face of the convex hull of $Y$ has an angular radius of less than
  $d_0$. The convex hull, with its faces cut into triangles where necessary, is a triangulation of
  the sphere with 18 vertices, 48 edges and 32 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that there are no 19 points with distances of at least $d_0$, and
  that every vertex of the triangulation has between four and seven neighbours. It follows that
  three vertices which are joined to each other by edges are always the corners of one of the
  triangles.
* **The search.** A search builds the triangulations with these properties triangle by triangle.
  Every triangle has a price, which depends on the numbers of neighbours of its corners, and a
  partial triangulation whose prices exceed a budget is not continued. Lean does not trust the
  program that found the steps of the search: the kernel repeats all 4,174,890 steps. The result
  is a list of 2,321 triangulations, one of which is that of $X$.
* **The other triangulations.** For 2,311 of these triangulations one inequality with weights made
  for the triangulation shows that no configuration has it. For the nine others besides that of
  $X$, several inequalities (together 142) shorten the possible intervals for the lengths of the
  edges step by step until nothing is left.
* **The triangulation of $X$.** If $Y$ has the triangulation of $X$, then 358 inequalities and ten
  case distinctions on the length of an edge show that the inner products of $Y$ at the 48 edges
  lie in one of five boxes, that is, in one of five lists of intervals. In a box the angles at the
  vertices, which add up to $2\pi$, and bounds for their derivatives restrict the inner products
  at the edges further. Three of the boxes turn out to be impossible. In the other two, after a
  relabelling of the points, the inner products of $Y$ at the edges differ from those of $X$ by at
  most $363/64000$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$ and in $Y$. Fifteen
  combinations of these equations are linear relations between the differences of the inner
  products at the edges. Since no inner product of $Y$ exceeds $\cos d(X)$, the relations force
  all differences to be zero. So $X$ and $Y$ have the same lengths of the edges, and $Y$ is
  congruent to $X$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase18.lean](Showcase18.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase18_WithProofs.lean](Showcase18_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N18/Statement.lean](LeanCode/N18/Statement.lean): the theorem in the form of the
  library, `N18.Tammes18`, with inner products in place of distances.
  [Tammes/LeastDistance.lean](../LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N18/Proof.lean](LeanCode/N18/Proof.lean): the end of the proof, `N18.tammes18`.
- [LeanCode/N18/Ref.lean](LeanCode/N18/Ref.lean): the existence of the configuration $X$,
  `N18.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [Tammes/Ref.lean](../LeanCode/Tammes/Ref.lean).
- [Tammes/GeoMain.lean](../LeanCode/Tammes/GeoMain.lean): the convex hull as a triangulation,
  `Tammes.exists_hull`. [Tammes/GeoClique.lean](../LeanCode/Tammes/GeoClique.lean): three vertices
  that are joined to each other are the corners of a triangle.
- [Tammes/MainHull.lean](../LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Shows.basic`. [Tammes/FaceCov.lean](../LeanCode/Tammes/FaceCov.lean): the tables bound
  the functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N18/More.lean](LeanCode/N18/More.lean): no 19 points (`N18.none19`).
  [LeanCode/N18/Main.lean](LeanCode/N18/Main.lean): every vertex has between four and seven
  neighbours (`N18.degrees`).
- [Tammes/GenRun.lean](../LeanCode/Tammes/GenRun.lean): the search is sound.
  [LeanCode/N18/GenSearch.lean](LeanCode/N18/GenSearch.lean): its result for 18 points,
  `N18.search`. The data of the search are in the modules `GenC…`.
- [Tammes/Cert.lean](../LeanCode/Tammes/Cert.lean): a triangulation is excluded by one inequality
  (`Tammes.SOut.of_cert`). [Tammes/MainRun.lean](../LeanCode/Tammes/MainRun.lean): the steps that
  shorten the intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
  [Tammes/CertSplit.lean](../LeanCode/Tammes/CertSplit.lean): the case distinctions
  (`Tammes.CertK.split_sound`). [Tammes/LocPass.lean](../LeanCode/Tammes/LocPass.lean): the
  restrictions from the angle sums in a box (`Tammes.Loc.K.Frame.goes_pass`).
- [LeanCode/N18/COut.lean](LeanCode/N18/COut.lean): the other triangulations are excluded
  (`N18.out`). [LeanCode/N18/Leaf.lean](LeanCode/N18/Leaf.lean): the triangulation of $X$ leads to
  the neighbourhood of $X$ (`N18.near`).
- [LeanCode/N18/Loc.lean](LeanCode/N18/Loc.lean): uniqueness in this neighbourhood,
  `N18.local_unique`, from the general theorem `Tammes.Loc.K.Inst.unique` in
  [Tammes/LocUnique.lean](../LeanCode/Tammes/LocUnique.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Contents of this folder

| Path | Contents |
| --- | --- |
| [Showcase18.lean](Showcase18.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase18_WithProofs.lean](Showcase18_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The 19 readable Lean modules of the case: the statement, the parts of the proof for 18 points, and their assembly. |
| [Certificates](Certificates) | The data of the certificates: 266 further Lean modules in 4 compressed archives, for the tables of the functions of a side, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. `unpack.py` writes them into `LeanCode/N18`. |
| [Visualization](Visualization) | The animation above, an SVG file of 272 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |

The definitions, the checkers and the theorems that are common to all cases are in the folder
[LeanCode](../LeanCode) of the repository.

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](../lake-manifest.json). In the main folder of the repository, the commands

```sh
python3 unpack.py 18
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase18 Showcase18_WithProofs
```

unpack the data modules of this case, and compile the two showcase files with everything that they
import. `Showcase18.lean` produces one expected `sorry` warning; the other warnings concern a
deprecated tactic name and large exponents in the common library. `unpack.py` compares all modules
with the SHA-256 values of the manifests; it needs Python 3 only. `LEAN_NUM_THREADS` is the number
of modules that are compiled at a time. With the option `--log-level=warning` Lake shows warnings
and errors only. Without it Lake also prints many lines that begin with `PANIC at` and name a file
of the compiler: they come from the part of Lean that translates definitions into executable code,
which cannot treat the long stored numbers. The proofs do not use this code, the kernel checks the
numbers themselves, and the build ends without an error.

The proof consists of 394 modules on top of Mathlib. Their build from the beginning took 51
minutes of CPU time, and no process needed more than 7.5 GB of memory (the largest one is that of
`Showcase18_WithProofs.lean`, which loads all modules; the compiled files that it maps into its
memory are included). The compiled files take 1.1 GB of disk space. The program `leanchecker` of
Lean has sent the compiled modules through the kernel once more, in 88 minutes of CPU time, and
accepted all of them. These figures were measured on a computer cluster that ran other jobs.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `18` of
his repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. Its list of 23,686 triangulations, which comes from a program for the generation of
graphs, is replaced by the search in the kernel; the 9,042 patterns of the numbers of neighbours
by a few inequalities; the separate search for the largest term of every triangle by tables that
are common to all triangles; and the steps in the neighbourhood of the best configuration, with a
Taylor expansion at the end, by comparisons of the angle sums. All weights are new.
