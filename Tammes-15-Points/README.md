# The Tammes problem for 15 points

> This folder belongs to a [repository](../README.md) with solutions of the Tammes problem for several numbers of points, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**.

This folder contains a Lean 4 formalization of the solution of the Tammes problem for $N=15$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 15 points have exactly two best configurations, up to orthogonal transformations and
relabelling of the points, and where they lie. The two configurations have 14 points in common;
the remaining point has two places, which are equally good. The coordinates of the points are
given up to $10^{-11}$, the least distance is the angle $53.6578501299\ldots^\circ$ in both
configurations, and the 30 pairs of points at this distance are listed for each of them.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 15 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 15 equal caps that do not overlap: their angular
diameter is then $53.6578501299\ldots^\circ$. Two of the caps touch each other exactly when their
centres are one of the 30 pairs. In each of the two best configurations three caps touch five
others, nine touch four, and three touch three.

![The first best configuration of 15 points on the unit sphere, rotating: 15 equal caps around the points, 30 arcs that join the centres of caps that touch, and with a dashed boundary the cap of the point 3 in the second best configuration.](Visualization/tammes-15-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{14})$ of 15 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 14}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,14$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

Let $X^0=(x^0_0,\ldots,x^0_{14})$ be the following 15 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,14$.

```math
X^0=\left(\begin{array}{rrr}
0.482650813282 & 0.873354589561 & 0.065574029388\\
-0.391267143188 & 0.872880987155 & 0.291528394714\\
0.087603500396 & -0.974384317419 & 0.207125152232\\
-0.149193199444 & 0.804188620237 & -0.575345159293\\
0.217200610730 & 0.495353857610 & 0.841099548478\\
-0.968644091695 & 0.192085824199 & 0.157580645280\\
0.912094152906 & 0.145707106343 & 0.383214946727\\
0.357766444803 & -0.396279236927 & 0.845556584360\\
-0.484205658369 & -0.071976116223 & 0.871988715005\\
-0.741534461658 & -0.670618935608 & 0.019921982271\\
0.093777519495 & 0.042668410345 & -0.994678432256\\
-0.132416403252 & -0.756284404062 & -0.640702580236\\
0.806936060998 & -0.569175089241 & -0.157778044257\\
-0.737994712008 & -0.087512213844 & -0.669107926627\\
0.820763770188 & 0.263028332646 & -0.507112344330
\end{array}\right)
```

Let $Y^0=(y^0_0,\ldots,y^0_{14})$ be the points with $y^0_i=x^0_i$ for $i\ne3$ and

```math
y^0_3=(-0.347007803764,\ 0.722911800565,\ -0.597481474802).
```

Let $K_X$ be the set of the following 30 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,1),\ (0,3),\ (0,4),\ (0,6),\ (0,14),\ (1,3),\ (1,4),\ (1,5),\ (2,7),\\
(2,9),\ (2,11),\ (2,12),\ (3,10),\ (4,6),\ (4,7),\ (4,8),\ (5,8),\ (5,9),\\
(5,13),\ (6,7),\ (6,12),\ (6,14),\ (7,8),\ (9,11),\ (9,13),\ (10,11),\ (10,13),\\
(10,14),\ (11,13),\ (12,14).
\end{gathered}
```

Let $K_Y$ be the set of the 30 pairs that arises from $K_X$ if the pair $(0,3)$ is replaced by
$(3,13)$.

## Formalized theorem

**Theorem.** There exist configurations $X=(x_0,\ldots,x_{14})$ and $Y=(y_0,\ldots,y_{14})$ of 15
points of $S^2$ with the following properties:

1. Every configuration $Z$ of 15 points of $S^2$ satisfies $d(Z)\le d(X)$, with equality if and
   only if $Z$ is congruent to $X$ or to $Y$. In particular $d(Y)=d(X)$.
2. $x_i=y_i$ for all $i\ne3$, and $X$ is not congruent to $Y$.
3. If $x_{i,k}$ and $y_{i,k}$ denote the coordinates number $k$ of the points $x_i$ and $y_i$,
   then $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ and $|y_{i,k}-y^0_{i,k}|\lt10^{-11}$ for all
   $i=0,\ldots,14$ and $k=0,1,2$.
4. The least distance satisfies $53.6578501299^\circ\lt d(X)\lt53.6578501300^\circ$ and
   $|\cos d(X)-0.592605902925074|\le3\cdot10^{-14}$.
5. For $0\le i\lt j\le14$ the points $x_i$ and $x_j$ touch each other if and only if
   $(i,j)\in K_X$, and the points $y_i$ and $y_j$ touch each other if and only if $(i,j)\in K_Y$.

By the first property the best configurations are exactly the configurations congruent to $X$ and
those congruent to $Y$. So the theorem describes all of them, and by the second property $X$ and
$Y$ are really different: a best configuration is congruent to only one of them.

`tammes_15_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase15.lean](Showcase15.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` and `Y₀` are the tables $X^0$ and $Y^0$, `contactsX` and
`contactsY` are the lists of the pairs of $K_X$ and $K_Y$, `leastDistance X` is $d(X)$ in radians,
and `inDegrees` converts an angle from radians into degrees.

```lean
theorem tammes_15_points :
    ∃ X Y : Fin 15 → Point,
      AreTheTwoMaximizers X Y ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11 ∧ |Y i k - Y₀ i k| < 1 / 10 ^ 11) ∧
      53.6578501299 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 53.6578501300 ∧
      |Real.cos (leastDistance X) - 0.592605902925074| ≤ 3 / 10 ^ 14 ∧
      ∀ i j, i < j →
        (IsContact X i j ↔ (i, j) ∈ contactsX) ∧ (IsContact Y i j ↔ (i, j) ∈ contactsY)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 15 → Point` has the members `Y 0`, …, `Y 14`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 15)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 15 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 15 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 15 → Point) (i j : Fin 15) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 15 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 15)),
    ∀ i, Y i = U (Z (σ i))

def AreTheTwoMaximizers (X Y : Fin 15 → Point) : Prop :=
  IsConfiguration X ∧ IsConfiguration Y ∧
  leastDistance X = leastDistance Y ∧ (∀ i, i ≠ 3 → X i = Y i) ∧ ¬ Congruent X Y ∧
  ∀ Z, IsConfiguration Z →
    leastDistance Z ≤ leastDistance X ∧
    (leastDistance Z = leastDistance X ↔ Congruent Z X ∨ Congruent Z Y)
```

<table><tr><td>

**Dependencies:** The proof of `tammes_15_points` in
[Showcase15_WithProofs.lean](Showcase15_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`. The proof uses the theorem for
16 points, which is proved in the folder [Tammes-16-Points](../Tammes-16-Points).

</td></tr></table>

## The ideas of the proof

Let $c_0=0.592608$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Z$ be a configuration of 15 points with
$d(Z)\ge d(X)$. Then any two points of $Z$ have a distance of more than $d_0$. The proof shows
that $Z$ is congruent to $X$ or to $Y$.

* **Existence.** The pairs of $K_X$ and $K_Y$ give equations for the coordinates of the points. An
  interval form of Newton's method shows that they have a solution near the tables $X^0$ and
  $Y^0$. This gives the configurations $X$ and $Y$ with the properties 3 to 5, which differ only
  in the point with the label 3. They are not congruent, because 84 pairs of points of $X$ and 83
  pairs of points of $Y$ have an inner product larger than $-0.54$.
* **No further point.** There are no 16 points on the sphere with distances of at least $d_0$: by
  the theorem for 16 points, which is also proved in this repository, the least distance of 16
  points is less than $52.2443957528^\circ$, and $d_0$ is larger than this. So every point of the
  sphere has a distance of less than $d_0$ from a point of $Z$, and the circle through the corners
  of a face of the convex hull of $Z$ has an angular radius of less than $d_0$. The convex hull,
  with its faces cut into triangles where necessary, is a triangulation of the sphere with 15
  vertices, 39 edges and 26 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that every vertex of the triangulation has between four and seven
  neighbours. To exclude a vertex with three neighbours, three sets of weights are necessary,
  according to the number of vertices that have at least six neighbours and are not neighbours of
  this vertex: none, one, or more. It follows that three vertices which are joined to each other
  by edges are always the corners of one of the triangles.
* **The search.** A search builds the triangulations with these properties triangle by triangle.
  Every triangle has a price, which depends on the numbers of neighbours of its corners, and a
  partial triangulation whose prices exceed a budget is not continued. Lean does not trust the
  program that found the steps of the search: the kernel repeats all 315,442 steps. The result is
  a list of 479 triangulations, one of which is that of $X$ and $Y$.
* **The other triangulations.** For 468 of these triangulations one inequality with weights made
  for the triangulation shows that no configuration has it. For the ten others besides that of $X$
  and $Y$, several inequalities shorten the possible intervals for the lengths of the edges step
  by step until nothing is left. For two of the ten the proof has to distinguish many cases for
  these lengths.
* **The triangulation of $X$ and $Y$.** Both best configurations have the same triangulation. If
  $Z$ has it too, then 8,558 inequalities and 277 case distinctions on the length of an edge show
  that the inner products of $Z$ at the 39 edges lie in one of 16 boxes, that is, in one of 16
  lists of intervals. In a box the angles at the vertices, which add up to $2\pi$, and bounds for
  their derivatives restrict the inner products at the edges further. Eight of the boxes turn out
  to be impossible. In each of the other eight, after a relabelling of the points, the inner
  products of $Z$ at the edges differ from those of $X$, or from those of $Y$, by at most
  $89/6400$.
* **Uniqueness.** The angles at the vertices add up to $2\pi$ in $X$, in $Y$ and in $Z$. If $Z$ is
  close to $X$, then ten combinations of these equations are linear relations between the
  differences of the inner products at the edges. Since no inner product of $Z$ exceeds
  $\cos d(X)$, the relations force all differences to be zero. So $X$ and $Z$ have the same
  lengths of the edges, and $Z$ is congruent to $X$. In the same way $Z$ is congruent to $Y$ if it
  is close to $Y$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase15.lean](Showcase15.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase15_WithProofs.lean](Showcase15_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N15/Statement.lean](LeanCode/N15/Statement.lean): the theorem in the form of the
  library, `N15.Tammes15`, with inner products in place of distances.
  [Tammes/LeastDistance.lean](../LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N15/Proof.lean](LeanCode/N15/Proof.lean): the end of the proof, `N15.tammes15`.
- [LeanCode/N15/Ref.lean](LeanCode/N15/Ref.lean): the existence of the configurations $X$ and $Y$,
  `N15.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [Tammes/Ref.lean](../LeanCode/Tammes/Ref.lean).
- [Tammes/GeoMain.lean](../LeanCode/Tammes/GeoMain.lean): the convex hull as a triangulation,
  `Tammes.exists_hull`. [Tammes/GeoClique.lean](../LeanCode/Tammes/GeoClique.lean): three vertices
  that are joined to each other are the corners of a triangle.
- [Tammes/MainHull.lean](../LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Shows.basic`. [Tammes/FaceCov.lean](../LeanCode/Tammes/FaceCov.lean): the tables bound
  the functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N15/None.lean](LeanCode/N15/None.lean): no 16 points, from the theorem for 16 points
  (`N15.none16`). [LeanCode/N15/Main.lean](LeanCode/N15/Main.lean): every vertex has between four
  and seven neighbours (`N15.degrees`).
- [Tammes/GenRun.lean](../LeanCode/Tammes/GenRun.lean): the search is sound.
  [LeanCode/N15/GenSearch.lean](LeanCode/N15/GenSearch.lean): its result for 15 points,
  `N15.search`. The data of the search are in the modules `GenC…`.
- [Tammes/Cert.lean](../LeanCode/Tammes/Cert.lean): a triangulation is excluded by one inequality
  (`Tammes.SOut.of_cert`). [Tammes/MainRun.lean](../LeanCode/Tammes/MainRun.lean): the steps that
  shorten the intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
  [Tammes/CertSplit.lean](../LeanCode/Tammes/CertSplit.lean): the case distinctions
  (`Tammes.CertK.split_sound`). [Tammes/LocPass.lean](../LeanCode/Tammes/LocPass.lean): the
  restrictions from the angle sums in a box (`Tammes.Loc.K.Frame.goes_pass`).
- `LeanCode/N15/COut.lean` (written by `unpack.py`): the other triangulations are excluded
  (`N15.out`). [LeanCode/N15/Near.lean](LeanCode/N15/Near.lean): the triangulation of $X$ and $Y$
  leads to the neighbourhoods of $X$ and $Y$ (`N15.near`).
- [LeanCode/N15/Loc.lean](LeanCode/N15/Loc.lean): uniqueness in these neighbourhoods,
  `N15.local_unique1` and `N15.local_unique2`, from the general theorem `Tammes.Loc.K.Inst.unique`
  in [Tammes/LocUnique.lean](../LeanCode/Tammes/LocUnique.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Contents of this folder

| Path | Contents |
| --- | --- |
| [Showcase15.lean](Showcase15.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase15_WithProofs.lean](Showcase15_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The 19 readable Lean modules of the case: the statement, the parts of the proof for 15 points, and their assembly. |
| [Certificates](Certificates) | The data of the certificates: 378 further Lean modules in 4 compressed archives, for the tables of the functions of a side, the search, the inequalities for single triangulations and the neighbourhoods of the best configurations. `unpack.py` writes them into `LeanCode/N15`. |
| [Visualization](Visualization) | The animation above, an SVG file of 254 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |

The definitions, the checkers and the theorems that are common to all cases are in the folder
[LeanCode](../LeanCode) of the repository.

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](../lake-manifest.json). In the main folder of the repository, the commands

```sh
python3 unpack.py 15
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase15 Showcase15_WithProofs
```

unpack the data modules of this case and those of the case of 16 points, whose theorem it uses,
and compile the two showcase files with everything that they import. `Showcase15.lean` produces
one expected `sorry` warning; the other warnings concern a deprecated tactic name and large
exponents in the common library. `unpack.py` compares all modules with the SHA-256 values of the
manifests; it needs Python 3 only. `LEAN_NUM_THREADS` is the number of modules that are compiled
at a time. With the option `--log-level=warning` Lake shows warnings and errors only. Without it
Lake also prints many lines that begin with `PANIC at` and name a file of the compiler: they come
from the part of Lean that translates definitions into executable code, which cannot treat the
long stored numbers. The proofs do not use this code, the kernel checks the numbers themselves,
and the build ends without an error.

The proof consists of 663 modules on top of Mathlib. Their build from the beginning took 3.6 hours
of CPU time, and no process needed more than 7.2 GB of memory (the largest one is that of
`Showcase15_WithProofs.lean`, which loads all modules; the compiled files that it maps into its
memory are included). The compiled files take 2.0 GB of disk space. The program `leanchecker` of
Lean has sent the compiled modules through the kernel once more, in 3.8 hours of CPU time, and
accepted all of them. These figures were measured on a computer cluster that ran other jobs.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `15` of
his repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. Its list of 54,375 triangulations, which comes from a program for the generation of
graphs, is replaced by the search in the kernel; the 2,900 patterns of the numbers of neighbours
by a few inequalities; the separate search for the largest term of every triangle by tables that
are common to all triangles; and the steps in the neighbourhood of the best configurations, with a
Taylor expansion at the end, by comparisons of the angle sums. All weights are new.
