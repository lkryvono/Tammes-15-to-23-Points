import Mathlib

/-!
# The Tammes problem for 15 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 15`: there are exactly two best configurations up to orthogonal transformations
and relabelling of the points. They have fourteen points in common, and their least distance is
the angle `53.6578501299…°` (`tammes_15_points`).

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase15_WithProofs.lean`.
-/

noncomputable section

namespace Tammes15

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Fifteen points on the unit sphere. The points have the labels `0, …, 14`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 15 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 15 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 15 → Point) (i j : Fin 15) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 15)` is the type of the permutations of the
labels `0, …, 14`. -/
def Congruent (Y Z : Fin 15 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 15)),
    ∀ i, Y i = U (Z (σ i))

/-- `X` and `Y` are the two configurations with the greatest possible least distance:

* They have the same least distance, they are equal except for the place of the point with the
  label 3, and they are not congruent.
* No configuration `Z` has a greater least distance, and the configurations with the same least
  distance are exactly the congruent copies of `X` and of `Y`. -/
def AreTheTwoMaximizers (X Y : Fin 15 → Point) : Prop :=
  IsConfiguration X ∧ IsConfiguration Y ∧
  leastDistance X = leastDistance Y ∧ (∀ i, i ≠ 3 → X i = Y i) ∧ ¬ Congruent X Y ∧
  ∀ Z, IsConfiguration Z →
    leastDistance Z ≤ leastDistance X ∧
    (leastDistance Z = leastDistance X ↔ Congruent Z X ∨ Congruent Z Y)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The two maximizers in decimals -/

/-- Fifteen points with explicit decimal coordinates, which approximate the first maximizer. The
coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₁₄]` is the family with the entries
`x₀, …, x₁₄`. -/
def X₀ : Fin 15 → Point :=
  ![!₂[ 0.482650813282,  0.873354589561,  0.065574029388],
    !₂[-0.391267143188,  0.872880987155,  0.291528394714],
    !₂[ 0.087603500396, -0.974384317419,  0.207125152232],
    !₂[-0.149193199444,  0.804188620237, -0.575345159293],
    !₂[ 0.217200610730,  0.495353857610,  0.841099548478],
    !₂[-0.968644091695,  0.192085824199,  0.157580645280],
    !₂[ 0.912094152906,  0.145707106343,  0.383214946727],
    !₂[ 0.357766444803, -0.396279236927,  0.845556584360],
    !₂[-0.484205658369, -0.071976116223,  0.871988715005],
    !₂[-0.741534461658, -0.670618935608,  0.019921982271],
    !₂[ 0.093777519495,  0.042668410345, -0.994678432256],
    !₂[-0.132416403252, -0.756284404062, -0.640702580236],
    !₂[ 0.806936060998, -0.569175089241, -0.157778044257],
    !₂[-0.737994712008, -0.087512213844, -0.669107926627],
    !₂[ 0.820763770188,  0.263028332646, -0.507112344330]]

/-- The approximation of the second maximizer: the point number 3 has another place, and all other
points are the same as in `X₀`. -/
def Y₀ : Fin 15 → Point :=
  fun i => if i = 3 then !₂[-0.347007803764, 0.722911800565, -0.597481474802] else X₀ i

/-- The 30 pairs of labels of points that touch each other in the first maximizer, each with the
smaller label first. -/
def contactsX : List (Fin 15 × Fin 15) :=
  [(0, 1), (0, 3), (0, 4), (0, 6), (0, 14), (1, 3), (1, 4), (1, 5), (2, 7), (2, 9), (2, 11),
   (2, 12), (3, 10), (4, 6), (4, 7), (4, 8), (5, 8), (5, 9), (5, 13), (6, 7), (6, 12), (6, 14),
   (7, 8), (9, 11), (9, 13), (10, 11), (10, 13), (10, 14), (11, 13), (12, 14)]

/-- The 30 pairs of labels of points that touch each other in the second maximizer, each with the
smaller label first. -/
def contactsY : List (Fin 15 × Fin 15) :=
  [(0, 1), (0, 4), (0, 6), (0, 14), (1, 3), (1, 4), (1, 5), (2, 7), (2, 9), (2, 11), (2, 12),
   (3, 10), (3, 13), (4, 6), (4, 7), (4, 8), (5, 8), (5, 9), (5, 13), (6, 7), (6, 12), (6, 14),
   (7, 8), (9, 11), (9, 13), (10, 11), (10, 13), (10, 14), (11, 13), (12, 14)]

/-! ## The main theorem -/

/-- **The Tammes problem for 15 points.** There are two configurations `X` and `Y` with the
following properties.

* `X` and `Y` are configurations of 15 points on the unit sphere, which differ only in the point
  with the label 3. They have the same least distance, and no such configuration has a greater
  one. `X` and `Y` do not arise from each other by an orthogonal transformation and a relabelling
  of the points, and every configuration with the same least distance arises in this way from one
  of them.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`, and
  `Y i k` agrees with `Y₀ i k` in the same way. Here `i` runs through the labels `0, …, 14` of the
  points and `k` through the coordinates `0, 1, 2`.
* The least distance is `53.6578501299…` degrees, and its cosine is equal to `0.592605902925074`
  up to `3 · 10⁻¹⁴`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contactsX`, and two points of `Y` exactly when it is in the list `contactsY`. Each list has 30
  pairs. -/
theorem tammes_15_points :
    ∃ X Y : Fin 15 → Point,
      AreTheTwoMaximizers X Y ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11 ∧ |Y i k - Y₀ i k| < 1 / 10 ^ 11) ∧
      53.6578501299 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 53.6578501300 ∧
      |Real.cos (leastDistance X) - 0.592605902925074| ≤ 3 / 10 ^ 14 ∧
      ∀ i j, i < j →
        (IsContact X i j ↔ (i, j) ∈ contactsX) ∧ (IsContact Y i j ↔ (i, j) ∈ contactsY) := by
  sorry

end Tammes15
