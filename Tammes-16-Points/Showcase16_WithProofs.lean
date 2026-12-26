import Mathlib
import Tammes.LeastDistance
import N16.Proof

/-!
# The Tammes problem for 16 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 16`: there is a best configuration, it is unique up to orthogonal
transformations and relabelling of the points, and its least distance is the angle
`52.2443957527…°` (`tammes_16_points`).

The definitions and the statement are the same as in `Showcase16.lean`. The proof uses the theorem
`N16.tammes16` of the library, which says the same in terms of inner products;
`Tammes.LeastDistance` translates it into angular distances.
-/

noncomputable section

namespace Tammes16

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Sixteen points on the unit sphere. The points have the labels `0, …, 15`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 16 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 16 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 16 → Point) (i j : Fin 16) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 16)` is the type of the permutations of the
labels `0, …, 15`. -/
def Congruent (Y Z : Fin 16 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 16)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least distance, and the configurations with
the same least distance are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 16 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Sixteen points with explicit decimal coordinates, which approximate the maximizer. The
coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₁₅]` is the family with the entries
`x₀, …, x₁₅`. -/
def X₀ : Fin 16 → Point :=
  ![!₂[-0.340664899565,  0.837953449079,  0.426358350898],
    !₂[-0.688913109338,  0.492566639996, -0.531767649397],
    !₂[ 0.991198375250,  0.050043913678,  0.122561770570],
    !₂[-0.102028006009, -0.951243493386, -0.291077485012],
    !₂[ 0.534414214597,  0.763805759766,  0.361942272449],
    !₂[ 0.676890515287,  0.376838609030, -0.632306802951],
    !₂[ 0.534341002007, -0.490299398319, -0.688539173600],
    !₂[-0.727749256304, -0.640590587325,  0.244999427305],
    !₂[ 0.638054368322, -0.756318618291,  0.144460273751],
    !₂[-0.703207749390, -0.385438730474, -0.597441081822],
    !₂[ 0.052890673383,  0.933139148736, -0.355603579516],
    !₂[-0.066838741374,  0.075505364592, -0.994902770410],
    !₂[-0.940339634234,  0.213708064617,  0.264745605076],
    !₂[-0.002031932366, -0.669387170441,  0.742910955162],
    !₂[ 0.509531646948,  0.037784679714,  0.859621904524],
    !₂[-0.365547467213,  0.111932369028,  0.924037982974]]

/-- The 32 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. -/
def contacts : List (Fin 16 × Fin 16) :=
  [(0, 4), (0, 10), (0, 12), (0, 15), (1, 9), (1, 10), (1, 11), (1, 12), (2, 4), (2, 5), (2, 8),
   (2, 14), (3, 6), (3, 7), (3, 8), (3, 9), (4, 10), (4, 14), (5, 6), (5, 10), (5, 11), (6, 8),
   (6, 11), (7, 9), (7, 12), (7, 13), (8, 13), (9, 11), (12, 15), (13, 14), (13, 15), (14, 15)]

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (degrees_between dist_eq_iff greatest least_congruent least_eq
  mem_list_of_card tableInner)

/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 16) (k : Fin 3) : X₀ i k = (N16.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N16.table]

/-- All pairs that are not in the list `contacts` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 16, i < j → (i, j) ∉ contacts →
    tableInner N16.table i j + 10 ^ 14 < 612294616482666 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The Tammes problem for 16 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 16 points on the unit sphere. No such configuration has a greater
  least distance, and a configuration `Y` has the same least distance exactly when it arises from
  `X` by an orthogonal transformation and a relabelling of the points.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 15` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `52.2443957527…` degrees, and its cosine is equal to `0.612294616482696`
  up to `4 · 10⁻¹⁴`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 32 pairs. -/
theorem tammes_16_points :
    ∃ X : Fin 16 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      52.2443957527 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 52.2443957528 ∧
      |Real.cos (leastDistance X) - 0.612294616482696| ≤ 4 / 10 ^ 14 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, unique⟩ := N16.tammes16
  -- the pairs with inner product `c` are those of the list
  have mem : ∀ i j, i < j → (inner ℝ (X i) (X j) = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 612294616482666) (by push_cast; exact lo) card far h
  -- the least distance of `X` is `arccos c`
  have least : leastDistance X = Real.arccos c :=
    least_eq sep (a := 0) (b := 4) (by decide) ((mem 0 4 (by decide)).mpr (by decide))
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance X) = c := by rw [least, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 52.2443957527) (d₂ := 52.2443957528)
    (r₁ := 0.9118367215997172) (r₂ := 0.9118367216006284) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  refine ⟨X, ⟨sep.1, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique
      (fun Y _ h => least_congruent h) (a := 0) (b := 4) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [IsContact, least, ← mem i j h]
    exact dist_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Tammes16

end

#print axioms Tammes16.tammes_16_points
