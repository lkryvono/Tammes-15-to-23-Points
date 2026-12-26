# The Tammes problem for 20 points

> This folder belongs to a [repository](../README.md) with solutions of the Tammes problem for several numbers of points, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**.

This folder contains a Lean 4 formalization of the solution of the Tammes problem for $N=20$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 18 of the 20 points have the same places in all best configurations, up to orthogonal
transformations and relabelling of the points, and that the other two points can be moved in small
regions without changing the least distance. It also says where the points lie: the coordinates of
one best configuration are given up to $10^{-11}$, the least distance is the angle
$47.4310362267\ldots^\circ$, and the 39 pairs of points at this distance are listed.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 20 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 20 equal caps that do not overlap: their angular
diameter is then $47.4310362267\ldots^\circ$. Of the 18 caps in the fixed places six touch five
others and twelve touch four. The other two caps lie in holes between them, which are larger than
the caps.

![A best configuration of 20 points on the unit sphere, rotating: 20 equal caps around the points, 39 arcs that join the centres of caps that touch, and the two free points in a separate colour.](Visualization/tammes-20-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{19})$ of 20 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 19}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,19$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

The points with the labels 5 and 12 play a special role. The points $z_i$ with
$i\notin\lbrace5,12\rbrace$ of a configuration $Z=(z_0,\ldots,z_{19})$ are called the *core* of
$Z$, and $z_{5}$ and $z_{12}$ are called its *free points*. Let $R(Z)$ be the set of the pairs of
places that are allowed for the free points, that is, the set of all pairs $(y,y')$ of points of
$S^2$ with

```math
\angle(y,y')\ge d(Z),\qquad \angle(y,z_i)\ge d(Z)\quad\text{and}\quad\angle(y',z_i)\ge d(Z)\quad\text{for all}\ i\notin\lbrace5,12\rbrace.
```

For $(y,y')\in R(Z)$ let $Z^{y,y'}$ be the configuration $Z$ with the free points at the places
$y$ and $y'$; the points of the core remain where they are.

Let $X^0=(x^0_0,\ldots,x^0_{19})$ be the following 20 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,19$.

```math
X^0=\left(\begin{array}{rrr}
-0.237198406126 & 0.340427275197 & 0.909860531309\\
0.536714042585 & -0.723738838762 & -0.433751230269\\
0.765180124221 & -0.558841963569 & 0.319679585290\\
0.854584155436 & 0.226846190816 & 0.467147436031\\
-0.316407743643 & 0.367444107691 & -0.874569018137\\
0.049648620797 & -0.931117615260 & 0.361323955760\\
-0.249496731609 & -0.887414958115 & -0.387615883355\\
0.958809859944 & -0.056869283295 & -0.278297569326\\
-0.482227886594 & 0.818827388782 & 0.311412865456\\
0.020386045262 & -0.360749992874 & -0.932439730921\\
0.482715370130 & 0.288960291200 & -0.826733222720\\
0.348375880232 & -0.211058677207 & 0.913284446845\\
-0.049648620804 & 0.931117615236 & -0.361323955820\\
-0.858090586590 & 0.428447950988 & -0.283042220350\\
0.698269112187 & 0.696017102237 & -0.167273549492\\
-0.804091914135 & -0.584251178974 & 0.109939772101\\
-0.874970200698 & 0.133903802058 & 0.465292294890\\
0.294377207777 & 0.801640452755 & 0.520302454393\\
-0.721611453817 & -0.283557991902 & -0.631562961983\\
-0.415316874561 & -0.436031677025 & 0.798366000238
\end{array}\right)
```

Let $K$ be the set of the following 39 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,8),\ (0,11),\ (0,16),\ (0,17),\ (0,19),\ (1,2),\ (1,6),\ (1,7),\ (1,9),\\
(2,3),\ (2,7),\ (2,11),\ (3,7),\ (3,11),\ (3,14),\ (3,17),\ (4,9),\ (4,10),\\
(4,13),\ (4,18),\ (6,9),\ (6,15),\ (6,18),\ (7,10),\ (7,14),\ (8,13),\ (8,16),\\
(8,17),\ (9,10),\ (9,18),\ (10,14),\ (11,19),\ (13,16),\ (13,18),\ (14,17),\ (15,16),\\
(15,18),\ (15,19),\ (16,19).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{19})$ of 20 points of $S^2$ with the
following properties:

1. Every configuration $Y$ of 20 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to one of the configurations $X^{y,y'}$ with $(y,y')\in R(X)$.
2. All pairs $(y,y')$ of points of $S^2$ with $\lVert y-x_{5}\rVert\le1/1000$ and
   $\lVert y'-x_{12}\rVert\le1/1000$ belong to $R(X)$.
3. If $x_{i,k}$ denotes the coordinate number $k$ of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for all $i=0,\ldots,19$ and $k=0,1,2$.
4. The least distance satisfies $47.4310362267^\circ\lt d(X)\lt47.4310362268^\circ$ and
   $|\cos d(X)-0.676477138129651|\le10^{-13}$.
5. For $0\le i\lt j\le19$ the points $x_i$ and $x_j$ touch each other if and only if $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to
$X^{y,y'}$ with $(y,y')\in R(X)$. So the core is the same in all best configurations, up to
orthogonal transformations and relabelling, and the two free points may be placed wherever their
distances are large enough. The second property says that both free points can really be moved,
independently of each other. The labels 5 and 12 do not occur in $K$: the 39 pairs consist of
points of the core, and they touch each other in every configuration $X^{y,y'}$.

`tammes_20_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase20.lean](Showcase20.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is the table $X^0$, `contacts` is the list of the 39 pairs of
$K$, `leastDistance X` is $d(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees. In the definitions below `freeRegion X` is the set $R(X)$, and `moveFreePoints X y z` is
the configuration $X^{y,z}$.

```lean
theorem tammes_20_points :
    ∃ X : Fin 20 → Point,
      IsMaximizerWithFreePoints X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      47.4310362267 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 47.4310362268 ∧
      |Real.cos (leastDistance X) - 0.676477138129651| ≤ 1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 20 → Point` has the members `Y 0`, …, `Y 19`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 20)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 20 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 20 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 20 → Point) (i j : Fin 20) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 20 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 20)),
    ∀ i, Y i = U (Z (σ i))

def core : Set (Fin 20) :=
  {i | i ≠ 5 ∧ i ≠ 12}

def freeRegion (Z : Fin 20 → Point) : Set (Point × Point) :=
  {(y, z) | ‖y‖ = 1 ∧ ‖z‖ = 1 ∧ leastDistance Z ≤ angularDistance y z ∧
    ∀ i ∈ core,
      leastDistance Z ≤ angularDistance y (Z i) ∧ leastDistance Z ≤ angularDistance z (Z i)}

def moveFreePoints (Z : Fin 20 → Point) (y z : Point) : Fin 20 → Point :=
  fun i => if i = 5 then y else if i = 12 then z else Z i

def IsMaximizerWithFreePoints (Z : Fin 20 → Point) : Prop :=
  IsConfiguration Z ∧
  (∀ y z, ‖y‖ = 1 → ‖z‖ = 1 → ‖y - Z 5‖ ≤ 1 / 1000 → ‖z - Z 12‖ ≤ 1 / 1000 →
    (y, z) ∈ freeRegion Z) ∧
  ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧
    (leastDistance Y = leastDistance Z ↔
      ∃ y z, (y, z) ∈ freeRegion Z ∧ Congruent Y (moveFreePoints Z y z))
```

<table><tr><td>

**Dependencies:** The proof of `tammes_20_points` in
[Showcase20_WithProofs.lean](Showcase20_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`.

</td></tr></table>

## The ideas of the proof

Let $c_0=0.676478$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Y$ be a configuration of 20 points with
$d(Y)\ge d(X)$. Then any two points of $Y$ have a distance of more than $d_0$. The proof shows
that $Y$ is congruent to one of the configurations $X^{y,y'}$ with $(y,y')\in R(X)$.

* **Existence.** The pairs of $K$ give equations for the coordinates of the 18 points of the core.
  An interval form of Newton's method shows that they have a solution near the table $X^0$. For
  the two free points the proof takes points of the sphere with explicit rational coordinates,
  whose distances from the other points are larger than those of the pairs of $K$. This gives the
  configuration $X$ with the properties 2 to 5.
* **No further point.** There are no 21 points on the sphere with distances of at least $d_0$. So
  every point of the sphere has a distance of less than $d_0$ from a point of $Y$, and the circle
  through the corners of a face of the convex hull of $Y$ has an angular radius of less than
  $d_0$. The convex hull, with its faces cut into triangles where necessary, is a triangulation of
  the sphere with 20 vertices, 54 edges and 36 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality shows that there are no 21 points with distances of at least $d_0$, and
  that every vertex of the triangulation has between four and seven neighbours. It follows that
  three vertices which are joined to each other by edges are always the corners of one of the
  triangles.
* **The search.** A search builds the triangulations with these properties triangle by triangle.
  Every triangle has a price, which depends on the numbers of neighbours of its corners, and a
  partial triangulation whose prices exceed a budget is not continued. Lean does not trust the
  program that found the steps of the search: the kernel repeats all 1,655,683 steps. The result
  is a list of 1,132 triangulations, one of which is that of $X$.
* **The other triangulations.** For 1,127 of these triangulations one inequality with weights made
  for the triangulation shows that no configuration has it. For the four others besides that of
  $X$, several inequalities (together 56) shorten the possible intervals for the lengths of the
  edges step by step until nothing is left.
* **The triangulation of $X$.** In the same way 29 inequalities show: if $Y$ has the triangulation
  of $X$, then after a relabelling of the points the inner products of $Y$ at the 42 edges between
  points of the core differ from those of $X$ by at most $111/10000$.
* **Uniqueness of the core.** The core has a hexagonal hole around each of the free points, which
  is cut into triangles by three diagonals; the angle sums at the corners of the hole determine
  the lengths of these diagonals. The angles at the vertices of the core add up to $2\pi$ in $X$
  and in $Y$. Ten combinations of these equations are linear relations between the differences of
  the inner products at the edges. Since no inner product of $Y$ exceeds $\cos d(X)$, the
  relations force all differences to be zero. So $X$ and $Y$ have the same core, up to an
  orthogonal transformation and the relabelling, and the free points of $Y$ lie at places that
  form a pair in $R(X)$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase20.lean](Showcase20.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase20_WithProofs.lean](Showcase20_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N20/Statement.lean](LeanCode/N20/Statement.lean): the theorem in the form of the
  library, `N20.Tammes20`, with inner products in place of distances.
  [Tammes/LeastDistance.lean](../LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N20/Proof.lean](LeanCode/N20/Proof.lean): the end of the proof, `N20.tammes20`.
- [LeanCode/N20/Ref.lean](LeanCode/N20/Ref.lean): the existence of the configuration $X$,
  `N20.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [Tammes/Ref.lean](../LeanCode/Tammes/Ref.lean).
- [Tammes/GeoMain.lean](../LeanCode/Tammes/GeoMain.lean): the convex hull as a triangulation,
  `Tammes.exists_hull`. [Tammes/GeoClique.lean](../LeanCode/Tammes/GeoClique.lean): three vertices
  that are joined to each other are the corners of a triangle.
- [Tammes/MainHull.lean](../LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Shows.basic`. [Tammes/FaceCov.lean](../LeanCode/Tammes/FaceCov.lean): the tables bound
  the functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N20/More.lean](LeanCode/N20/More.lean): no 21 points (`N20.none21`).
  [LeanCode/N20/Main.lean](LeanCode/N20/Main.lean): every vertex has between four and seven
  neighbours (`N20.degrees`).
- [Tammes/GenRun.lean](../LeanCode/Tammes/GenRun.lean): the search is sound.
  [LeanCode/N20/GenSearch.lean](LeanCode/N20/GenSearch.lean): its result for 20 points,
  `N20.search`. The data of the search are in the modules `GenC…`.
- [Tammes/Cert.lean](../LeanCode/Tammes/Cert.lean): a triangulation is excluded by one inequality
  (`Tammes.SOut.of_cert`). [Tammes/MainRun.lean](../LeanCode/Tammes/MainRun.lean): the steps that
  shorten the intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
- [LeanCode/N20/COut.lean](LeanCode/N20/COut.lean): the other triangulations are excluded
  (`N20.out`), and the triangulation of $X$ leads to the neighbourhood of $X$ (`N20.near`).
- [LeanCode/N20/Loc.lean](LeanCode/N20/Loc.lean): uniqueness of the core in this neighbourhood,
  `N20.local_unique`, from the general theorem `Tammes.Loc.K.Inst.unique_part` in
  [Tammes/LocHoles.lean](../LeanCode/Tammes/LocHoles.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Contents of this folder

| Path | Contents |
| --- | --- |
| [Showcase20.lean](Showcase20.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase20_WithProofs.lean](Showcase20_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The 16 readable Lean modules of the case: the statement, the parts of the proof for 20 points, and their assembly. |
| [Certificates](Certificates) | The data of the certificates: 171 further Lean modules in 4 compressed archives, for the tables of the functions of a side, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. `unpack.py` writes them into `LeanCode/N20`. |
| [Visualization](Visualization) | The animation above, an SVG file of 309 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |

The definitions, the checkers and the theorems that are common to all cases are in the folder
[LeanCode](../LeanCode) of the repository.

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](../lake-manifest.json). In the main folder of the repository, the commands

```sh
python3 unpack.py 20
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase20 Showcase20_WithProofs
```

unpack the data modules of this case, and compile the two showcase files with everything that they
import. `Showcase20.lean` produces one expected `sorry` warning; the other warnings concern a
deprecated tactic name and large exponents in the common library. `unpack.py` compares all modules
with the SHA-256 values of the manifests; it needs Python 3 only. `LEAN_NUM_THREADS` is the number
of modules that are compiled at a time. With the option `--log-level=warning` Lake shows warnings
and errors only. Without it Lake also prints many lines that begin with `PANIC at` and name a file
of the compiler: they come from the part of Lean that translates definitions into executable code,
which cannot treat the long stored numbers. The proofs do not use this code, the kernel checks the
numbers themselves, and the build ends without an error.

The proof consists of 286 modules on top of Mathlib. Their build from the beginning took 61
minutes of CPU time, and no process needed more than 7.6 GB of memory (the largest one is that of
`Showcase20_WithProofs.lean`, which loads all modules; the compiled files that it maps into its
memory are included). The compiled files take 0.8 GB of disk space. The program `leanchecker` of
Lean has sent the compiled modules through the kernel once more, in 83 minutes of CPU time, and
accepted all of them. These figures were measured on a computer cluster that ran other jobs.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `20` of
his repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. Its list of 7,143 triangulations, which comes from a program for the generation of
graphs, is replaced by the search in the kernel; the 17,533 patterns of the numbers of neighbours
by a few inequalities; the separate search for the largest term of every triangle by tables that
are common to all triangles; and the steps in the neighbourhood of the best configuration, with a
Taylor expansion at the end, by one comparison of the angle sums. All weights are new.
