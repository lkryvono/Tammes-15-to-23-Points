# The Tammes problem for 17 points

> This folder belongs to a [repository](../README.md) with solutions of the Tammes problem for several numbers of points, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**.

This folder contains a Lean 4 formalization of the solution of the Tammes problem for $N=17$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 17 points have a best configuration, that this configuration is unique up to orthogonal
transformations and relabelling of the points, and where it lies: its coordinates are given up to
$10^{-11}$, its least distance is the angle $51.0903285516\ldots^\circ$, and the 34 pairs of
points at this distance are listed.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 17 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 17 equal caps that do not overlap: their angular
diameter is then $51.0903285516\ldots^\circ$. Two of the caps touch each other exactly when their
centres are one of the 34 pairs. In the best configuration four caps touch five others, nine touch
four, and four touch three.

![The best configuration of 17 points on the unit sphere, rotating: 17 equal caps around the points, and 34 arcs that join the centres of caps that touch.](Visualization/tammes-17-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{16})$ of 17 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 16}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,16$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

Let $X^0=(x^0_0,\ldots,x^0_{16})$ be the following 17 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,16$.

```math
X^0=\left(\begin{array}{rrr}
0.076335599920 & 0.750924354135 & 0.655961500815\\
-0.606921978626 & -0.320051460711 & -0.727470119220\\
-0.361834198730 & 0.929974932052 & -0.064981831187\\
0.409504691956 & -0.002134257462 & 0.912305514732\\
0.901766173956 & -0.326753403629 & 0.282931052952\\
-0.363499568326 & -0.379607224004 & 0.850744626378\\
-0.866128789449 & -0.474724097172 & 0.156390382225\\
0.397192279616 & 0.798293379996 & -0.452731678225\\
-0.326937199078 & 0.491794961929 & -0.807000485304\\
0.875384414228 & 0.080955442740 & -0.476600822090\\
0.208089897924 & -0.166189500993 & -0.963887775699\\
-0.928627636458 & 0.298701636581 & -0.220063729656\\
0.242566800523 & -0.853571119523 & 0.461061483101\\
0.563054161888 & -0.719838364407 & -0.405959037230\\
0.808141941784 & 0.530188028356 & 0.256529250803\\
-0.699190898015 & 0.376712764889 & 0.607634413856\\
-0.254633195823 & -0.937122802014 & -0.238668786250
\end{array}\right)
```

Let $K$ be the set of the following 34 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,2),\ (0,3),\ (0,14),\ (0,15),\ (1,8),\ (1,10),\ (1,11),\ (1,16),\ (2,7),\\
(2,8),\ (2,11),\ (3,4),\ (3,5),\ (4,9),\ (4,12),\ (4,13),\ (4,14),\ (5,6),\\
(5,12),\ (5,15),\ (6,11),\ (6,16),\ (7,8),\ (7,9),\ (7,14),\ (8,10),\ (8,11),\\
(9,10),\ (9,13),\ (9,14),\ (10,13),\ (11,15),\ (12,16),\ (13,16).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{16})$ of 17 points of $S^2$ with the
following properties:

1. Every configuration $Y$ of 17 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to $X$.
2. If $x_{i,k}$ denotes the coordinate number $k$ of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for all $i=0,\ldots,16$ and $k=0,1,2$.
3. The least distance satisfies $51.0903285516^\circ\lt d(X)\lt51.0903285517^\circ$ and
   $|\cos d(X)-0.628094415070022|\le3\cdot10^{-14}$.
4. For $0\le i\lt j\le16$ the points $x_i$ and $x_j$ touch each other if and only if $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X$. So
the theorem describes all of them: after a relabelling every best configuration is the image of
$X$ under an orthogonal transformation, and the same 34 pairs of its points touch each other.

`tammes_17_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase17.lean](Showcase17.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is the table $X^0$, `contacts` is the list of the 34 pairs of
$K$, `leastDistance X` is $d(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees.

```lean
theorem tammes_17_points :
    ∃ X : Fin 17 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      51.0903285516 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 51.0903285517 ∧
      |Real.cos (leastDistance X) - 0.628094415070022| ≤ 3 / 10 ^ 14 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 17 → Point` has the members `Y 0`, …, `Y 16`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 17)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 17 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 17 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 17 → Point) (i j : Fin 17) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 17 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 17)),
    ∀ i, Y i = U (Z (σ i))

def IsUniqueMaximizer (Z : Fin 17 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)
```

<table><tr><td>

**Dependencies:** The proof of `tammes_17_points` in
[Showcase17_WithProofs.lean](Showcase17_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c_0=0.6281$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Y$ be a configuration of 17 points with
$d(Y)\ge d(X)$. Then any two points of $Y$ have a distance of more than $d_0$. The proof shows
that $Y$ is congruent to $X$.

* **Existence.** The pairs of $K$ give equations for the coordinates of the points. An interval
  form of Newton's method shows that they have a solution near the table $X^0$. This solution is
  the configuration $X$; it has the properties 2 to 4.
* **No further point.** There are no 18 points on the sphere with distances of at least $d_0$. So
  every point of the sphere has a distance of less than $d_0$ from a point of $Y$, and the circle
  through the corners of a face of the convex hull of $Y$ has an angular radius of less than
  $d_0$. The convex hull, with its faces cut into triangles where necessary, is a triangulation of
  the sphere with 17 vertices, 45 edges and 30 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that there are no 18 points with distances of at least $d_0$, and
  that every vertex of the triangulation has between four and seven neighbours. It follows that
  three vertices which are joined to each other by edges are always the corners of one of the
  triangles.
* **The search.** A search builds the triangulations with these properties triangle by triangle.
  Every triangle has a price, which depends on the numbers of neighbours of its corners, and a
  partial triangulation whose prices exceed a budget is not continued. Lean does not trust the
  program that found the steps of the search: the kernel repeats all 776,631 steps. The result is
  a list of 480 triangulations, one of which is that of $X$.
* **The other triangulations.** For 474 of these triangulations one inequality with weights made
  for the triangulation shows that no configuration has it. For the five others besides that of
  $X$, several inequalities (together 246) shorten the possible intervals for the lengths of the
  edges step by step until nothing is left.
* **The triangulation of $X$.** In the same way 77 inequalities show: if $Y$ has the triangulation
  of $X$, then after a relabelling of the points the inner products of $Y$ at the 45 edges differ
  from those of $X$ by at most $1/50$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$ and in $Y$. Twelve
  combinations of these equations are linear relations between the differences of the inner
  products at the edges. Since no inner product of $Y$ exceeds $\cos d(X)$, the relations force
  all differences to be zero. So $X$ and $Y$ have the same lengths of the edges, and $Y$ is
  congruent to $X$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase17.lean](Showcase17.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase17_WithProofs.lean](Showcase17_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N17/Statement.lean](LeanCode/N17/Statement.lean): the theorem in the form of the
  library, `N17.Tammes17`, with inner products in place of distances.
  [Tammes/LeastDistance.lean](../LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N17/End.lean](LeanCode/N17/End.lean): the end of the proof, `N17.tammes17`.
- [LeanCode/N17/Ref.lean](LeanCode/N17/Ref.lean): the existence of the configuration $X$,
  `N17.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [Tammes/Ref.lean](../LeanCode/Tammes/Ref.lean).
- [Tammes/GeoMain.lean](../LeanCode/Tammes/GeoMain.lean): the convex hull as a triangulation,
  `Tammes.exists_hull`. [Tammes/GeoClique.lean](../LeanCode/Tammes/GeoClique.lean): three vertices
  that are joined to each other are the corners of a triangle.
- [Tammes/MainHull.lean](../LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Shows.basic`. [Tammes/FaceCov.lean](../LeanCode/Tammes/FaceCov.lean): the tables bound
  the functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N17/End.lean](LeanCode/N17/End.lean): no 18 points (`N17.none18`), and every vertex
  has between four and seven neighbours (`N17.degrees`).
- [Tammes/GenRun.lean](../LeanCode/Tammes/GenRun.lean): the search is sound.
  [LeanCode/N17/GenSearch.lean](LeanCode/N17/GenSearch.lean): its result for 17 points,
  `N17.search17`. The data of the search are in the modules `GenC…`.
- [Tammes/Cert.lean](../LeanCode/Tammes/Cert.lean): a triangulation is excluded by one inequality
  (`Tammes.SOut.of_cert`). [Tammes/MainRun.lean](../LeanCode/Tammes/MainRun.lean): the steps that
  shorten the intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
- [LeanCode/N17/COut.lean](LeanCode/N17/COut.lean): the other triangulations are excluded
  (`N17.out`), and the triangulation of $X$ leads to the neighbourhood of $X$ (`N17.near`).
- [LeanCode/N17/Loc.lean](LeanCode/N17/Loc.lean): uniqueness in this neighbourhood,
  `N17.local_unique`, from the general theorem `Tammes.Loc.K.Inst.unique` in
  [Tammes/LocUnique.lean](../LeanCode/Tammes/LocUnique.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Contents of this folder

| Path | Contents |
| --- | --- |
| [Showcase17.lean](Showcase17.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase17_WithProofs.lean](Showcase17_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The 17 readable Lean modules of the case: the statement, the parts of the proof for 17 points, and their assembly. |
| [Certificates](Certificates) | The data of the certificates: 105 further Lean modules in 4 compressed archives, for the tables of the functions of a side, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. `unpack.py` writes them into `LeanCode/N17`. |
| [Visualization](Visualization) | The animation above, an SVG file of 267 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |

The definitions, the checkers and the theorems that are common to all cases are in the folder
[LeanCode](../LeanCode) of the repository.

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](../lake-manifest.json). In the main folder of the repository, the commands

```sh
python3 unpack.py 17
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase17 Showcase17_WithProofs
```

unpack the data modules of this case, and compile the two showcase files with everything that they
import. `Showcase17.lean` produces one expected `sorry` warning; the other warnings concern a
deprecated tactic name and large exponents in the common library. `unpack.py` compares all modules
with the SHA-256 values of the manifests; it needs Python 3 only. `LEAN_NUM_THREADS` is the number
of modules that are compiled at a time. With the option `--log-level=warning` Lake shows warnings
and errors only. Without it Lake also prints many lines that begin with `PANIC at` and name a file
of the compiler: they come from the part of Lean that translates definitions into executable code,
which cannot treat the long stored numbers. The proofs do not use this code, the kernel checks the
numbers themselves, and the build ends without an error.

The proof consists of 213 modules on top of Mathlib. Their build from the beginning took 38
minutes of CPU time, and no process needed more than 7.4 GB of memory (the largest one is that of
`Showcase17_WithProofs.lean`, which loads all modules; the compiled files that it maps into its
memory are included). The compiled files take 0.6 GB of disk space. The program `leanchecker` of
Lean has sent the compiled modules through the kernel once more, in 31 minutes of CPU time, and
accepted all of them. These figures were measured on a computer cluster that ran other jobs.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `17` of
his repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. Its list of 13,548 triangulations, which comes from a program for the generation of
graphs, is replaced by the search in the kernel; the 6,316 patterns of the numbers of neighbours
by a few inequalities; the separate search for the largest term of every triangle by tables that
are common to all triangles; and the 202 steps in the neighbourhood of the best configuration,
with a Taylor expansion at the end, by one comparison of the angle sums. All weights are new.
