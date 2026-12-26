import Mathlib

/-!
# The Tammes problem for 18 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 18`: there is a best configuration, it is unique up to orthogonal
transformations and relabelling of the points, and its least distance is the angle
`49.5566547684…°` (`tammes_18_points`).

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase18_WithProofs.lean`.
-/

noncomputable section

namespace Tammes18

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Eighteen points on the unit sphere. The points have the labels `0, …, 17`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 18 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 18 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 18 → Point) (i j : Fin 18) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 18)` is the type of the permutations of the
labels `0, …, 17`. -/
def Congruent (Y Z : Fin 18 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 18)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least distance, and the configurations with
the same least distance are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 18 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Eighteen points with explicit decimal coordinates, which approximate the maximizer. The
coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₁₇]` is the family with the entries
`x₀, …, x₁₇`. -/
def X₀ : Fin 18 → Point :=
  ![!₂[-0.588102305073,  0.167575111703,  0.791235907113],
    !₂[ 0.651444848015,  0.341099581126, -0.677695127436],
    !₂[ 0.163866757319, -0.937841646122,  0.305942368176],
    !₂[ 0.766579367751, -0.391768279416,  0.508796313058],
    !₂[ 0.179806189189, -0.831658928453, -0.525369547132],
    !₂[ 0.041518370434, -0.368409858384,  0.928735915728],
    !₂[-0.630009672893, -0.684529746179, -0.366751739816],
    !₂[-0.709571872000,  0.080458841308, -0.700024380520],
    !₂[-0.603748592073, -0.643837112446,  0.470065325467],
    !₂[ 0.939541648789,  0.324528580749,  0.109282617411],
    !₂[ 0.386387108898,  0.916155667345, -0.106601103506],
    !₂[ 0.862451287186, -0.388917210631, -0.323915390969],
    !₂[ 0.044200312936, -0.146139465754, -0.988276069166],
    !₂[-0.669247858731,  0.735734604493, -0.103932166991],
    !₂[ 0.480129401219,  0.336004949396,  0.810294040498],
    !₂[-0.996549144540, -0.013219142640,  0.081945450051],
    !₂[-0.140511840811,  0.830110304341,  0.539604767602],
    !₂[-0.116741164565,  0.672232234281, -0.731078192596]]

/-- The 34 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. -/
def contacts : List (Fin 18 × Fin 18) :=
  [(0, 5), (0, 15), (0, 16), (1, 9), (1, 11), (1, 12), (1, 17), (2, 3), (2, 4), (2, 8), (3, 5),
   (3, 9), (3, 11), (3, 14), (4, 6), (4, 11), (4, 12), (5, 8), (5, 14), (6, 7), (6, 8), (7, 12),
   (7, 15), (7, 17), (8, 15), (9, 10), (9, 11), (9, 14), (10, 16), (10, 17), (13, 15), (13, 16),
   (13, 17), (14, 16)]

/-! ## The main theorem -/

/-- **The Tammes problem for 18 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 18 points on the unit sphere. No such configuration has a greater
  least distance, and a configuration `Y` has the same least distance exactly when it arises from
  `X` by an orthogonal transformation and a relabelling of the points.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 17` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `49.5566547684…` degrees, and its cosine is equal to `0.648695832223116`
  up to `1.1 · 10⁻¹³`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 34 pairs. -/
theorem tammes_18_points :
    ∃ X : Fin 18 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      49.5566547684 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 49.5566547685 ∧
      |Real.cos (leastDistance X) - 0.648695832223116| ≤ 1.1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  sorry

end Tammes18
