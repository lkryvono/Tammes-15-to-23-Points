import Mathlib

/-!
# The Tammes problem for 22 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 22`: there is a best configuration, it is unique up to orthogonal
transformations and relabelling of the points, and its least distance is the angle
`44.7401611671…°` (`tammes_22_points`).

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase22_WithProofs.lean`.
-/

noncomputable section

namespace Tammes22

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-two points on the unit sphere. The points have the labels `0, …, 21`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 22 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 22 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 22 → Point) (i j : Fin 22) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 22)` is the type of the permutations of the
labels `0, …, 21`. -/
def Congruent (Y Z : Fin 22 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 22)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least distance, and the configurations with
the same least distance are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 22 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Twenty-two points with explicit decimal coordinates, which approximate the maximizer. The
coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₂₁]` is the family with the entries
`x₀, …, x₂₁`. -/
def X₀ : Fin 22 → Point :=
  ![!₂[ 0.458385577772, -0.567887803644,  0.683656422893],
    !₂[ 0.914355488883,  0.394746960641, -0.090160285128],
    !₂[-0.187114058121,  0.834131451936, -0.518857446843],
    !₂[ 0.137073838857,  0.721446182223,  0.678768125988],
    !₂[-0.005823315941, -0.971826354367,  0.235626029863],
    !₂[ 0.133667984692, -0.361689487782, -0.922666561818],
    !₂[ 0.375304057164,  0.926790052737, -0.014389677668],
    !₂[-0.433384732389,  0.878737594553,  0.199994784061],
    !₂[-0.534394075990,  0.372034758221,  0.758955275509],
    !₂[-0.374138096952,  0.205044635506, -0.904421020244],
    !₂[ 0.495300146587, -0.809994259625, -0.313985770644],
    !₂[-0.822581616836,  0.454225581985, -0.342109053248],
    !₂[-0.806903824004, -0.286529220780, -0.516533856050],
    !₂[-0.247912859135, -0.844508330685, -0.474705059673],
    !₂[ 0.789809162458, -0.164972213415, -0.590750078881],
    !₂[-0.706058181623, -0.698687460969,  0.115402235891],
    !₂[-0.967357619628,  0.002787238689,  0.253399816592],
    !₂[ 0.744988409807,  0.217785885852,  0.630524842632],
    !₂[ 0.933420637113, -0.331163433523,  0.138045986934],
    !₂[-0.343389289881, -0.543051835367,  0.766275733467],
    !₂[ 0.103363077285,  0.029528222448,  0.994205289834],
    !₂[ 0.482090545666,  0.522018656323, -0.703622930433]]

/-- The 42 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. -/
def contacts : List (Fin 22 × Fin 22) :=
  [(0, 4), (0, 18), (0, 20), (1, 6), (1, 14), (1, 17), (1, 18), (1, 21), (2, 6), (2, 7), (2, 9),
   (2, 11), (2, 21), (3, 6), (3, 7), (3, 8), (3, 20), (4, 10), (4, 13), (4, 15), (4, 19), (5, 9),
   (5, 13), (5, 14), (7, 8), (8, 16), (8, 20), (9, 11), (9, 12), (10, 13), (10, 14), (11, 12),
   (11, 16), (12, 15), (13, 15), (14, 18), (14, 21), (15, 16), (15, 19), (17, 18), (17, 20),
   (19, 20)]

/-! ## The main theorem -/

/-- **The Tammes problem for 22 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 22 points on the unit sphere. No such configuration has a greater
  least distance, and a configuration `Y` has the same least distance exactly when it arises from
  `X` by an orthogonal transformation and a relabelling of the points.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 21` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `44.7401611671…` degrees, and its cosine is equal to `0.710306258579690`
  up to `1.1 · 10⁻¹³`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 42 pairs. -/
theorem tammes_22_points :
    ∃ X : Fin 22 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      44.7401611671 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 44.7401611672 ∧
      |Real.cos (leastDistance X) - 0.710306258579690| ≤ 1.1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  sorry

end Tammes22
