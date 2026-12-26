import Mathlib

/-!
# The Tammes problem for 23 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 23`: the greatest possible least distance is the angle `43.7099642052…°`.
Twenty-two of the points have the same places in all best configurations, up to orthogonal
transformations and relabelling; the last point can be moved in a small region
(`tammes_23_points`).

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase23_WithProofs.lean`.
-/

noncomputable section

namespace Tammes23

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-three points on the unit sphere. The points have the labels `0, …, 22`, and `Y i` is
the point with the label `i`. -/
def IsConfiguration (Y : Fin 23 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 23 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 23 → Point) (i j : Fin 23) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 23)` is the type of the permutations of the
labels `0, …, 22`. -/
def Congruent (Y Z : Fin 23 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 23)),
    ∀ i, Y i = U (Z (σ i))

/-! ## The free point -/

/-- The labels of the 22 points of the rigid core: all labels except 20. The point with the label
20 is called the free point. -/
def core : Set (Fin 23) :=
  {i | i ≠ 20}

/-- The places that are allowed for the free point: the points `y` of the unit sphere whose
distance from every point of the core of `Z` is at least the least distance of `Z`. -/
def freeRegion (Z : Fin 23 → Point) : Set Point :=
  {y | ‖y‖ = 1 ∧ ∀ i ∈ core, leastDistance Z ≤ angularDistance y (Z i)}

/-- The configuration `Z` with the free point at the place `y`; the points of the core remain
where they are. -/
def moveFreePoint (Z : Fin 23 → Point) (y : Point) : Fin 23 → Point :=
  fun i => if i = 20 then y else Z i

/-- `Z` is a configuration with the greatest possible least distance, and it is unique except for
the place of the free point:

* The free point can really be moved: all points `y` of the sphere at a (Euclidean) distance of at
  most `0.00001` from `Z 20` belong to `freeRegion Z`.
* No configuration has a greater least distance than `Z`, and the configurations `Y` with the same
  least distance are exactly the congruent copies of the configurations that consist of the core
  of `Z` and of a point `y` of `freeRegion Z`. -/
def IsMaximizerWithFreePoint (Z : Fin 23 → Point) : Prop :=
  IsConfiguration Z ∧
  (∀ y, ‖y‖ = 1 → ‖y - Z 20‖ ≤ 1 / 100000 → y ∈ freeRegion Z) ∧
  ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧
    (leastDistance Y = leastDistance Z ↔ ∃ y ∈ freeRegion Z, Congruent Y (moveFreePoint Z y))

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Twenty-three points with explicit decimal coordinates, which approximate one of the
maximizers. The coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y,
z]` is the Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₂₂]` is the family with
the entries `x₀, …, x₂₂`. -/
def X₀ : Fin 23 → Point :=
  ![!₂[-0.016583313254, -0.997467996460,  0.069156270570],
    !₂[ 0.764616638283,  0.441156883648, -0.469831885328],
    !₂[ 0.925537100363, -0.259400770012, -0.275848357559],
    !₂[-0.748862847891, -0.076140895172, -0.658336539417],
    !₂[-0.590706859957,  0.633802145809, -0.499359835758],
    !₂[-0.707197163278, -0.003940822383,  0.707005404626],
    !₂[-0.162267263826, -0.489448457121, -0.856801927468],
    !₂[ 0.421557773932, -0.765403573326, -0.486257558477],
    !₂[-0.239839475885,  0.968597826969,  0.065538350586],
    !₂[ 0.930240296254,  0.278954016602,  0.238406476100],
    !₂[-0.981145531427, -0.189098305564,  0.039940918783],
    !₂[-0.587156085765, -0.685019231817,  0.431272979665],
    !₂[-0.304464984034,  0.622084519111,  0.721326503450],
    !₂[ 0.792332248669, -0.425016381520,  0.437687883267],
    !₂[ 0.488038007780, -0.127007033686, -0.863532348182],
    !₂[ 0.128284333758,  0.816168001723, -0.563394109550],
    !₂[ 0.432578574647,  0.518158653889,  0.737826121899],
    !₂[-0.148193508743,  0.248116783786, -0.957327919560],
    !₂[-0.608813028351, -0.729558126585, -0.311595308764],
    !₂[ 0.151266801044, -0.677277171215,  0.720009713999],
    !₂[-0.826277104677,  0.527009337678,  0.198814748666],
    !₂[ 0.497097504232,  0.863849832918,  0.081593734151],
    !₂[-0.022649437876, -0.009569286522,  0.999697670158]]

/-- The 43 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. The label 20 of the free point does not occur: this point touches no other point. -/
def contacts : List (Fin 23 × Fin 23) :=
  [(0, 7), (0, 11), (0, 19), (1, 2), (1, 14), (1, 15), (1, 21), (2, 7), (2, 9), (2, 13), (2, 14),
   (3, 4), (3, 6), (3, 10), (4, 8), (4, 15), (4, 17), (5, 10), (5, 11), (5, 12), (5, 22), (6, 7),
   (6, 14), (6, 17), (6, 18), (7, 14), (8, 12), (8, 15), (8, 21), (9, 13), (9, 16), (9, 21),
   (10, 11), (10, 18), (11, 18), (12, 16), (13, 19), (14, 17), (15, 17), (15, 21), (16, 21),
   (16, 22), (19, 22)]

/-! ## The main theorem -/

/-- **The Tammes problem for 23 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 23 points on the unit sphere, and no such configuration has a greater
  least distance. A configuration `Y` has the same least distance exactly when it consists, up to
  an orthogonal transformation and a relabelling of the points, of the 22 points of the core of
  `X` and of a further point in the region `freeRegion X`.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 22` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `43.7099642052…` degrees, and its cosine is equal to `0.722846984868400`
  up to `10⁻¹³`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 43 pairs. -/
theorem tammes_23_points :
    ∃ X : Fin 23 → Point,
      IsMaximizerWithFreePoint X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      43.7099642052 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 43.7099642053 ∧
      |Real.cos (leastDistance X) - 0.722846984868400| ≤ 1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  sorry

end Tammes23
