import Mathlib

/-!
# The Tammes problem for 20 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 20`: the greatest possible least distance is the angle `47.4310362267…°`.
Eighteen of the points have the same places in all best configurations, up to orthogonal
transformations and relabelling; the other two points can be moved in small regions
(`tammes_20_points`).

All definitions needed to read the statement are included here, and Mathlib is the only import.
The same statement, with its proof, appears in `Showcase20_WithProofs.lean`.
-/

noncomputable section

namespace Tammes20

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty points on the unit sphere. The points have the labels `0, …, 19`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 20 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 20 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 20 → Point) (i j : Fin 20) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 20)` is the type of the permutations of the
labels `0, …, 19`. -/
def Congruent (Y Z : Fin 20 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 20)),
    ∀ i, Y i = U (Z (σ i))

/-! ## The two free points -/

/-- The labels of the 18 points of the rigid core: all labels except 5 and 12. The points with the
labels 5 and 12 are called the free points. -/
def core : Set (Fin 20) :=
  {i | i ≠ 5 ∧ i ≠ 12}

/-- The pairs of places that are allowed for the two free points: the pairs of points `y`, `z` of
the unit sphere whose distance from each other and from every point of the core of `Z` is at least
the least distance of `Z`. -/
def freeRegion (Z : Fin 20 → Point) : Set (Point × Point) :=
  {(y, z) | ‖y‖ = 1 ∧ ‖z‖ = 1 ∧ leastDistance Z ≤ angularDistance y z ∧
    ∀ i ∈ core,
      leastDistance Z ≤ angularDistance y (Z i) ∧ leastDistance Z ≤ angularDistance z (Z i)}

/-- The configuration `Z` with the free points at the places `y` and `z`; the points of the core
remain where they are. -/
def moveFreePoints (Z : Fin 20 → Point) (y z : Point) : Fin 20 → Point :=
  fun i => if i = 5 then y else if i = 12 then z else Z i

/-- `Z` is a configuration with the greatest possible least distance, and it is unique except for
the places of the two free points:

* The free points can really be moved, independently of each other: all pairs of points `y`, `z`
  of the sphere at a (Euclidean) distance of at most `0.001` from `Z 5` and from `Z 12` belong to
  `freeRegion Z`.
* No configuration has a greater least distance than `Z`, and the configurations `Y` with the same
  least distance are exactly the congruent copies of the configurations that consist of the core
  of `Z` and of a pair of points `y`, `z` of `freeRegion Z`. -/
def IsMaximizerWithFreePoints (Z : Fin 20 → Point) : Prop :=
  IsConfiguration Z ∧
  (∀ y z, ‖y‖ = 1 → ‖z‖ = 1 → ‖y - Z 5‖ ≤ 1 / 1000 → ‖z - Z 12‖ ≤ 1 / 1000 →
    (y, z) ∈ freeRegion Z) ∧
  ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧
    (leastDistance Y = leastDistance Z ↔
      ∃ y z, (y, z) ∈ freeRegion Z ∧ Congruent Y (moveFreePoints Z y z))

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Twenty points with explicit decimal coordinates, which approximate one of the maximizers. The
coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₁₉]` is the family with the entries
`x₀, …, x₁₉`. -/
def X₀ : Fin 20 → Point :=
  ![!₂[-0.237198406126,  0.340427275197,  0.909860531309],
    !₂[ 0.536714042585, -0.723738838762, -0.433751230269],
    !₂[ 0.765180124221, -0.558841963569,  0.319679585290],
    !₂[ 0.854584155436,  0.226846190816,  0.467147436031],
    !₂[-0.316407743643,  0.367444107691, -0.874569018137],
    !₂[ 0.049648620797, -0.931117615260,  0.361323955760],
    !₂[-0.249496731609, -0.887414958115, -0.387615883355],
    !₂[ 0.958809859944, -0.056869283295, -0.278297569326],
    !₂[-0.482227886594,  0.818827388782,  0.311412865456],
    !₂[ 0.020386045262, -0.360749992874, -0.932439730921],
    !₂[ 0.482715370130,  0.288960291200, -0.826733222720],
    !₂[ 0.348375880232, -0.211058677207,  0.913284446845],
    !₂[-0.049648620804,  0.931117615236, -0.361323955820],
    !₂[-0.858090586590,  0.428447950988, -0.283042220350],
    !₂[ 0.698269112187,  0.696017102237, -0.167273549492],
    !₂[-0.804091914135, -0.584251178974,  0.109939772101],
    !₂[-0.874970200698,  0.133903802058,  0.465292294890],
    !₂[ 0.294377207777,  0.801640452755,  0.520302454393],
    !₂[-0.721611453817, -0.283557991902, -0.631562961983],
    !₂[-0.415316874561, -0.436031677025,  0.798366000238]]

/-- The 39 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. The labels 5 and 12 of the free points do not occur: these points touch no other
point. -/
def contacts : List (Fin 20 × Fin 20) :=
  [(0, 8), (0, 11), (0, 16), (0, 17), (0, 19), (1, 2), (1, 6), (1, 7), (1, 9), (2, 3), (2, 7),
   (2, 11), (3, 7), (3, 11), (3, 14), (3, 17), (4, 9), (4, 10), (4, 13), (4, 18), (6, 9), (6, 15),
   (6, 18), (7, 10), (7, 14), (8, 13), (8, 16), (8, 17), (9, 10), (9, 18), (10, 14), (11, 19),
   (13, 16), (13, 18), (14, 17), (15, 16), (15, 18), (15, 19), (16, 19)]

/-! ## The main theorem -/

/-- **The Tammes problem for 20 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 20 points on the unit sphere, and no such configuration has a greater
  least distance. A configuration `Y` has the same least distance exactly when it consists, up to
  an orthogonal transformation and a relabelling of the points, of the 18 points of the core of
  `X` and of two further points, which form a pair in the region `freeRegion X`.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 19` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `47.4310362267…` degrees, and its cosine is equal to `0.676477138129651`
  up to `10⁻¹³`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 39 pairs. -/
theorem tammes_20_points :
    ∃ X : Fin 20 → Point,
      IsMaximizerWithFreePoints X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      47.4310362267 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 47.4310362268 ∧
      |Real.cos (leastDistance X) - 0.676477138129651| ≤ 1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  sorry

end Tammes20
