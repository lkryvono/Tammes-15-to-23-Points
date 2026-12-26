# The Tammes problem for 19 points

> This folder belongs to a [repository](../README.md) with solutions of the Tammes problem for several numbers of points, which is part of the ongoing project **Lean Verification and Computer-Assisted Proofs in Geometry**.

This folder contains a Lean 4 formalization of the solution of the Tammes problem for $N=19$
points on the sphere $S^2$. The Tammes problem asks how $N$ points have to be placed on the sphere
so that the least distance between two of the points is as large as possible. The main theorem
says that 18 of the 19 points have the same places in all best configurations, up to orthogonal
transformations and relabelling of the points, and that the last point can be moved in a small
region without changing the least distance. It also says where the points lie: the coordinates of
one best configuration are given up to $10^{-11}$, the least distance is the angle
$47.6919141087\ldots^\circ$, and the 34 pairs of points at this distance are listed.

The problem has a second form. Around each point draw the spherical cap whose angular radius is
half the least distance. These 19 caps have the same size, and no two of them overlap. So the
theorem also determines the largest size of 19 equal caps that do not overlap: their angular
diameter is then $47.6919141087\ldots^\circ$. Of the 18 caps in the fixed places three touch five
others, eight touch four, and seven touch three. The last cap lies in a hole between them, which
is larger than the cap.

![A best configuration of 19 points on the unit sphere, rotating: 19 equal caps around the points, 34 arcs that join the centres of caps that touch, and the free point in a separate colour.](Visualization/tammes-19-points.svg)

## Preliminaries

A *configuration* is a family $Y=(y_0,\ldots,y_{18})$ of 19 points of the unit sphere
$S^2=\lbrace x\in\mathbb{R}^3:\lVert x\rVert=1\rbrace$. The distance of two points $x,y\in S^2$ is
measured on the sphere: it is the angle

```math
\angle(x,y)=\arccos\,\langle x,y\rangle\in[0,\pi].
```

The *least distance* of the configuration $Y$ is

```math
d(Y)=\min_{0\le i\lt j\le 18}\angle(y_i,y_j),
```

and two points $y_i,y_j$ with $i\ne j$ *touch* each other if $\angle(y_i,y_j)=d(Y)$. A
configuration $Y$ is *congruent* to a configuration $Z$ if it arises from $Z$ by an orthogonal
transformation and a relabelling of the points, that is, if there are an orthogonal transformation
$U$ of $\mathbb{R}^3$ and a permutation $\sigma$ of the labels $0,\ldots,18$ with
$y_i=U z_{\sigma(i)}$ for all $i$.

The point with the label 12 plays a special role. The points $z_i$ with $i\ne12$ of a
configuration $Z=(z_0,\ldots,z_{18})$ are called the *core* of $Z$, and $z_{12}$ is called its
*free point*. Let

```math
R(Z)=\lbrace y\in S^2:\ \angle(y,z_i)\ge d(Z)\ \text{for all}\ i\ne12\rbrace
```

be the set of the places that are allowed for the free point. For $y\in R(Z)$ let $Z^y$ be the
configuration $Z$ with the free point at the place $y$; the points of the core remain where they
are.

Let $X^0=(x^0_0,\ldots,x^0_{18})$ be the following 19 points of $\mathbb{R}^3$: the rows of the
table contain the three coordinates $x^0_{i,0},x^0_{i,1},x^0_{i,2}$ of the points $x^0_i$ for
$i=0,\ldots,18$.

```math
X^0=\left(\begin{array}{rrr}
0.585307065339 & 0.503481035163 & 0.635548964672\\
-0.679266527880 & -0.054097179762 & 0.731895128583\\
0.023804588002 & 0.832907655238 & -0.552899791495\\
0.705589564396 & 0.694478569296 & -0.140864769915\\
0.165917313865 & -0.621143325953 & -0.765932381862\\
-0.634580749950 & 0.379280904591 & -0.673389387506\\
-0.990802819719 & 0.134935610947 & 0.010107093365\\
0.703788566052 & -0.690683882422 & -0.166245086717\\
-0.200643456704 & 0.680156737334 & 0.705073766312\\
-0.567217259895 & 0.823567325109 & -0.001200454518\\
0.075770724171 & 0.151791415928 & -0.985504014913\\
-0.612780879142 & -0.428925423782 & -0.663718746903\\
-0.050126934596 & -0.996246799773 & -0.070566311866\\
0.777576705368 & -0.031073670912 & -0.628019819946\\
0.084003713012 & -0.018364346950 & 0.996296204430\\
-0.764910562086 & -0.635853847546 & 0.102964637478\\
0.583965997196 & -0.527945363540 & 0.616650149789\\
0.988354456129 & -0.004072261938 & 0.152114712412\\
-0.202444455049 & -0.705005714384 & 0.679693449509
\end{array}\right)
```

Let $K$ be the set of the following 34 pairs $(i,j)$ of labels:

```math
\begin{gathered}
(0,3),\ (0,8),\ (0,14),\ (0,17),\ (1,6),\ (1,14),\ (1,18),\ (2,3),\ (2,5),\\
(2,9),\ (2,10),\ (3,17),\ (4,7),\ (4,10),\ (4,11),\ (5,6),\ (5,9),\ (5,10),\\
(5,11),\ (6,9),\ (6,15),\ (7,13),\ (7,16),\ (7,17),\ (8,9),\ (8,14),\ (10,13),\\
(11,15),\ (13,17),\ (14,16),\ (14,18),\ (15,18),\ (16,17),\ (16,18).
\end{gathered}
```

## Formalized theorem

**Theorem.** There exists a configuration $X=(x_0,\ldots,x_{18})$ of 19 points of $S^2$ with the
following properties:

1. Every configuration $Y$ of 19 points of $S^2$ satisfies $d(Y)\le d(X)$, with equality if and
   only if $Y$ is congruent to one of the configurations $X^{y}$ with $y\in R(X)$.
2. Every point $y\in S^2$ with $\lVert y-x_{12}\rVert\le1/1000$ belongs to $R(X)$.
3. If $x_{i,k}$ denotes the coordinate number $k$ of the point $x_i$, then
   $|x_{i,k}-x^0_{i,k}|\lt10^{-11}$ for all $i=0,\ldots,18$ and $k=0,1,2$.
4. The least distance satisfies $47.6919141087^\circ\lt d(X)\lt47.6919141088^\circ$ and
   $|\cos d(X)-0.673116887560051|\le10^{-13}$.
5. For $0\le i\lt j\le18$ the points $x_i$ and $x_j$ touch each other if and only if $(i,j)\in K$.

By the first property the best configurations are exactly the configurations congruent to $X^{y}$
with $y\in R(X)$. So the core is the same in all best configurations, up to orthogonal
transformations and relabelling, and the free point may be placed wherever its distances are large
enough. The second property says that the free point can really be moved. The label 12 does not
occur in $K$: the 34 pairs consist of points of the core, and they touch each other in every
configuration $X^{y}$.

`tammes_19_points` is the Lean formulation of this theorem. The following declaration is from
[Showcase19.lean](Showcase19.lean), which contains all definitions that the statement uses and
imports only Mathlib. In it `X₀` is the table $X^0$, `contacts` is the list of the 34 pairs of
$K$, `leastDistance X` is $d(X)$ in radians, and `inDegrees` converts an angle from radians into
degrees. In the definitions below `freeRegion X` is the set $R(X)$, and `moveFreePoint X y` is the
configuration $X^y$.

```lean
theorem tammes_19_points :
    ∃ X : Fin 19 → Point,
      IsMaximizerWithFreePoint X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      47.6919141087 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 47.6919141088 ∧
      |Real.cos (leastDistance X) - 0.673116887560051| ≤ 1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts)
```

The other definitions of the statement are the following. `Point` is the Euclidean space
$\mathbb{R}^3$, a family `Y : Fin 19 → Point` has the members `Y 0`, …, `Y 18`, `‖x‖` is the
length and `inner ℝ x y` the inner product. `sInf S` is the greatest lower bound of a set `S` of
real numbers, here the smallest element of a finite set. `Point ≃ₗᵢ[ℝ] Point` is the type of the
orthogonal transformations of $\mathbb{R}^3$, and `Equiv.Perm (Fin 19)` that of the permutations
of the labels.

```lean
def IsConfiguration (Y : Fin 19 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

def leastDistance (Y : Fin 19 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

def IsContact (Y : Fin 19 → Point) (i j : Fin 19) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

def Congruent (Y Z : Fin 19 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 19)),
    ∀ i, Y i = U (Z (σ i))

def core : Set (Fin 19) :=
  {i | i ≠ 12}

def freeRegion (Z : Fin 19 → Point) : Set Point :=
  {y | ‖y‖ = 1 ∧ ∀ i ∈ core, leastDistance Z ≤ angularDistance y (Z i)}

def moveFreePoint (Z : Fin 19 → Point) (y : Point) : Fin 19 → Point :=
  fun i => if i = 12 then y else Z i

def IsMaximizerWithFreePoint (Z : Fin 19 → Point) : Prop :=
  IsConfiguration Z ∧
  (∀ y, ‖y‖ = 1 → ‖y - Z 12‖ ≤ 1 / 1000 → y ∈ freeRegion Z) ∧
  ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧
    (leastDistance Y = leastDistance Z ↔ ∃ y ∈ freeRegion Z, Congruent Y (moveFreePoint Z y))
```

<table><tr><td>

**Dependencies:** The proof of `tammes_19_points` in
[Showcase19_WithProofs.lean](Showcase19_WithProofs.lean) compiles and depends only on `propext`,
`Classical.choice` and `Quot.sound`, Lean's three standard axioms. It uses neither
`native_decide` nor `sorry`. The proof uses the theorem for
20 points, which is proved in the folder [Tammes-20-Points](../Tammes-20-Points).

</td></tr></table>

## The ideas of the proof

Let $c_0=0.673118$ and $d_0=\arccos c_0$. The number $c_0$ is slightly larger than $\cos d(X)$, so
that $d_0$ is slightly smaller than $d(X)$. Let $Y$ be a configuration of 19 points with
$d(Y)\ge d(X)$. Then any two points of $Y$ have a distance of more than $d_0$. The proof shows
that $Y$ is congruent to one of the configurations $X^y$ with $y\in R(X)$.

* **Existence.** The pairs of $K$ give equations for the coordinates of the 18 points of the core.
  An interval form of Newton's method shows that they have a solution near the table $X^0$. For
  the free point the proof takes a point of the sphere with explicit rational coordinates, whose
  distances from the other points are larger than those of the pairs of $K$. This gives the
  configuration $X$ with the properties 2 to 5.
* **No further point.** There are no 20 points on the sphere with distances of at least $d_0$: by
  the theorem for 20 points, which is also proved in this repository, the least distance of 20
  points is less than $47.4310362268^\circ$, and $d_0$ is larger than this. So every point of the
  sphere has a distance of less than $d_0$ from a point of $Y$, and the circle through the corners
  of a face of the convex hull of $Y$ has an angular radius of less than $d_0$. The convex hull,
  with its faces cut into triangles where necessary, is a triangulation of the sphere with 19
  vertices, 51 edges and 34 triangles.
* **One inequality for a triangulation.** The angles at every vertex add up to $2\pi$, and the
  hull is convex at every edge. Weights for the vertices and for the edges combine these
  conditions into one inequality for a sum over the triangles, in which the term of a triangle
  depends only on its three sides. If the upper bounds of the terms are too small together, then
  no configuration has this triangulation. The terms consist of a few functions of one side.
  Tables of integers bound these functions on a grid, and so the upper bound for a triangle is a
  finite computation.
* **The numbers of neighbours.** With weights that depend only on the numbers of neighbours of the
  vertices, the inequality leaves three kinds of triangulations: every vertex has between four and
  seven neighbours; or one vertex has eight and all others have between four and seven; or one
  vertex has three neighbours. In the third kind further inequalities, whose weights also
  distinguish this vertex, its neighbours and the other vertices, show that its neighbours have
  six or seven neighbours themselves and that all other vertices have five or six. In the first
  two kinds three vertices which are joined to each other by edges are always the corners of one
  of the triangles.
* **The search.** For the first two kinds a search builds the triangulations triangle by triangle.
  Every triangle has a price, which depends on the numbers of neighbours of its corners and of the
  three vertices opposite to its sides, and a partial triangulation whose prices exceed a budget
  is not continued. The inequality remains true if the numbers of neighbours are replaced by any
  other numbers between four and seven, and most of the finished triangulations are excluded by
  such a replacement. Lean does not trust the program that found the steps of the search: the
  kernel repeats all 6,851,360 steps for the first kind and all 375,756 for the second. The
  results are lists of 1,554 and 42 triangulations. The first list contains that of $X$.
* **A vertex with three neighbours.** Without this vertex a triangulation of the third kind is a
  triangulation with 18 vertices, twelve of which have five neighbours and six have six. A third
  search finds six such triangulations. The vertex can be put back into the triangles of these
  six; up to symmetry this gives 43 triangulations with the numbers of neighbours stated above.
* **The other triangulations.** For 1,372 triangulations of the first list, for all 42 of the
  second kind and for all 43 of the third kind one inequality with weights made for the
  triangulation shows that no configuration has it. For the 181 others of the first list besides
  that of $X$, several inequalities and case distinctions shorten the possible intervals for the
  lengths of the edges step by step until nothing is left. Together these are 75,753 inequalities;
  two triangulations need 16,271 and 6,768 of them.
* **The triangulation of $X$.** The hull of $X$ has a square face. It can be cut into two
  triangles in two ways, and the two triangulations that arise in this way are mirror images of
  each other. If $Y$ has the triangulation of $X$, then 20,284 inequalities and 694 case
  distinctions on the length of an edge show that the inner products of $Y$ at the 45 edges
  between points of the core lie in one of 34 boxes, that is, in one of 34 lists of intervals. In
  a box the angles at the vertices, which add up to $2\pi$, and bounds for their derivatives
  restrict the inner products at the edges further. It turns out that 32 of the boxes are
  impossible. In the other two, after a relabelling of the points, the inner products differ from
  those of $X$ by at most $67/10000$.
* **Uniqueness of the core.** The core has a hexagonal hole around the free point, which is cut
  into triangles by three diagonals; the angle sums at the corners of the hole determine the
  lengths of these diagonals. The angles at the vertices of the core add up to $2\pi$ in $X$ and
  in $Y$. Fifteen combinations of these equations are linear relations between the differences of
  the inner products at the edges. Since no inner product of $Y$ exceeds $\cos d(X)$, the
  relations force all differences to be zero. So $X$ and $Y$ have the same core, up to an
  orthogonal transformation and the relabelling, and the free point of $Y$ lies in $R(X)$.

The finite parts of the proof are certificates: exact data on which the Lean kernel evaluates a
checker, with a theorem that derives the mathematical statement from an accepted check.
[AnalyticArguments](AnalyticArguments) contains the complete proof.

## Lean entry points

- [Showcase19.lean](Showcase19.lean): the definitions and the statement of the theorem, with
  `sorry` in place of the proof. Mathlib is its only import.
- [Showcase19_WithProofs.lean](Showcase19_WithProofs.lean): the same definitions and the same
  statement with the complete proof, followed by a test of its axioms.
- [LeanCode/N19/Statement.lean](LeanCode/N19/Statement.lean): the theorem in the form of the
  library, `N19.Tammes19`, with inner products in place of distances.
  [Tammes/LeastDistance.lean](../LeanCode/Tammes/LeastDistance.lean) translates it into the
  statement of the showcase file.
- [LeanCode/N19/Proof.lean](LeanCode/N19/Proof.lean): the end of the proof, `N19.tammes19`.
- [LeanCode/N19/Ref.lean](LeanCode/N19/Ref.lean): the existence of the configuration $X$,
  `N19.exists_X`, from the general theorem `Tammes.RefK.Data.exists_ref` in
  [Tammes/Ref.lean](../LeanCode/Tammes/Ref.lean).
- [Tammes/GeoMain.lean](../LeanCode/Tammes/GeoMain.lean): the convex hull as a triangulation,
  `Tammes.exists_hull`. [Tammes/GeoClique.lean](../LeanCode/Tammes/GeoClique.lean): three vertices
  that are joined to each other are the corners of a triangle.
- [Tammes/MainHull.lean](../LeanCode/Tammes/MainHull.lean): the inequality for a triangulation,
  `Tammes.Shows.basic`. [Tammes/FaceCov.lean](../LeanCode/Tammes/FaceCov.lean): the tables bound
  the functions of a side on the grid, `Tammes.FaceK.Tab.cov`.
- [LeanCode/N19/None.lean](LeanCode/N19/None.lean): no 20 points, from the theorem for 20 points
  (`N19.none20`). [LeanCode/N19/Three.lean](LeanCode/N19/Three.lean): the three kinds of
  triangulations (`N19.degrees`).
- [Tammes/WideRun.lean](../LeanCode/Tammes/WideRun.lean): the search is sound.
  [LeanCode/N19/GenSearch.lean](LeanCode/N19/GenSearch.lean) and
  [LeanCode/N19/GenSearch8.lean](LeanCode/N19/GenSearch8.lean): its results for the first two
  kinds, `N19.search` and `N19.search8`. [LeanCode/N19/Del3.lean](LeanCode/N19/Del3.lean): the
  triangulations with a vertex that has three neighbours, `N19.found3`. The data of the searches
  are in the modules `GenC…` and `GenE…`.
- [Tammes/Cert.lean](../LeanCode/Tammes/Cert.lean): a triangulation is excluded by one inequality
  (`Tammes.SOut.of_cert`). [Tammes/MainRun.lean](../LeanCode/Tammes/MainRun.lean): the steps that
  shorten the intervals for the lengths of the edges (`Tammes.CertK.run_sound`).
  [Tammes/CertSplit.lean](../LeanCode/Tammes/CertSplit.lean): the case distinctions
  (`Tammes.CertK.split_sound`). [Tammes/LocFastP.lean](../LeanCode/Tammes/LocFastP.lean): the
  restrictions from the angle sums in a box (`Tammes.Loc.K.Frame.goes_fast7`).
- [LeanCode/N19/COut.lean](LeanCode/N19/COut.lean): the other triangulations are excluded
  (`N19.out`). [LeanCode/N19/Near.lean](LeanCode/N19/Near.lean): the triangulation of $X$ leads to
  the neighbourhood of $X$ (`N19.near`).
- [LeanCode/N19/Loc.lean](LeanCode/N19/Loc.lean): uniqueness of the core in this neighbourhood,
  `N19.local_unique`, from the general theorem `Tammes.Loc.K.Inst.unique_part` in
  [Tammes/LocHoles.lean](../LeanCode/Tammes/LocHoles.lean).
- [comparator.json](comparator.json): Comparator configuration for the theorem and its definitions
  in the two showcase files.

## Contents of this folder

| Path | Contents |
| --- | --- |
| [Showcase19.lean](Showcase19.lean) | The statement of the theorem, self-contained on the basis of Mathlib. |
| [Showcase19_WithProofs.lean](Showcase19_WithProofs.lean) | The same statement with its proof. |
| [AnalyticArguments](AnalyticArguments) | The proof in the form that Lean verifies (TeX and PDF): the theorem, the plan of the proof, the complete arguments, and the names of their Lean theorems. |
| [LeanCode](LeanCode) | The 31 readable Lean modules of the case: the statement, the parts of the proof for 19 points, and their assembly. |
| [Certificates](Certificates) | The data of the certificates: 1,000 further Lean modules in 5 compressed archives, for the tables of the functions of a side, the numbers of neighbours, the search, the inequalities for single triangulations and the neighbourhood of the best configuration. `unpack.py` writes them into `LeanCode/N19`. |
| [Visualization](Visualization) | The animation above, an SVG file of 275 kB, and the program that writes it. |
| [comparator.json](comparator.json) | Comparator configuration for the theorem and its definitions. |

The definitions, the checkers and the theorems that are common to all cases are in the folder
[LeanCode](../LeanCode) of the repository.

## Building

The project uses Lean 4.33.0 and the revision of Mathlib in
[lake-manifest.json](../lake-manifest.json). In the main folder of the repository, the commands

```sh
python3 unpack.py 19
lake exe cache get
LEAN_NUM_THREADS=4 lake build --log-level=warning Showcase19 Showcase19_WithProofs
```

unpack the data modules of this case and those of the case of 20 points, whose theorem it uses,
and compile the two showcase files with everything that they import. `Showcase19.lean` produces
one expected `sorry` warning; the other warnings concern a deprecated tactic name and large
exponents in the common library. `unpack.py` compares all modules with the SHA-256 values of the
manifests; it needs Python 3 only. `LEAN_NUM_THREADS` is the number of modules that are compiled
at a time. With the option `--log-level=warning` Lake shows warnings and errors only. Without it
Lake also prints many lines that begin with `PANIC at` and name a file of the compiler: they come
from the part of Lean that translates definitions into executable code, which cannot treat the
long stored numbers. The proofs do not use this code, the kernel checks the numbers themselves,
and the build ends without an error.

The proof consists of 1,413 modules on top of Mathlib. Their build from the beginning took 7.5
hours of CPU time, and no process needed more than 8.4 GB of memory (the largest one is that of
`Showcase19_WithProofs.lean`, which loads all modules; the compiled files that it maps into its
memory are included). The compiled files take 4.0 GB of disk space. The program `leanchecker` of
Lean has sent the compiled modules through the kernel once more, in 7.8 hours of CPU time, and
accepted all of them. These figures were measured on a computer cluster that ran other jobs.

## The reference proof

The Lean proof follows a computer-assisted proof of Lukas Liehr, which is in the folder `19` of
his repository [Tammes](https://github.com/lukasliehr/Tammes), together with the programs that
verify its certificates (revision `ecb97b2`). The plan of the proof is taken from there: the
inequality for a triangulation, with weights that take the convexity at the edges into account,
the reduction to finitely many triangulations, and the comparison near the best configuration. So
are the coordinates of the best configuration.

The computations were made anew for the kernel of Lean, and none of the programs of the reference
proof is used. Its list of 1,573,058 triangulations, which comes from a program for the generation
of graphs, is replaced by the search in the kernel; the 12,681 patterns of the numbers of
neighbours by a few inequalities; the separate search for the largest term of every triangle by
tables that are common to all triangles; and the steps in the neighbourhood of the best
configuration, with a Taylor expansion at the end, by comparisons of the angle sums. All weights
are new. That 20 points with these distances do not exist is taken from the theorem for 20 points;
the reference proof shows it with its own programs.
