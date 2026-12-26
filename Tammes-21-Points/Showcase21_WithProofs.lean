import Mathlib
import Tammes.LeastDistance
import N21.Proof

/-!
# The Tammes problem for 21 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 21`: there is a best configuration, it is unique up to orthogonal
transformations and relabelling of the points, and its least distance is the angle
`45.6132231057…°` (`tammes_21_points`).

The definitions and the statement are the same as in `Showcase21.lean`. The proof uses the theorem
`N21.tammes21` of the library, which says the same in terms of inner products;
`Tammes.LeastDistance` translates it into angular distances.
-/

noncomputable section

namespace Tammes21

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-one points on the unit sphere. The points have the labels `0, …, 20`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 21 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 21 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 21 → Point) (i j : Fin 21) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 21)` is the type of the permutations of the
labels `0, …, 20`. -/
def Congruent (Y Z : Fin 21 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 21)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least distance, and the configurations with
the same least distance are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 21 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Twenty-one points with explicit decimal coordinates, which approximate the maximizer. The
coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₂₀]` is the family with the entries
`x₀, …, x₂₀`. -/
def X₀ : Fin 21 → Point :=
  ![!₂[ 0.471478933425, -0.675066033067, -0.567444681300],
    !₂[-0.098681607703, -0.263553644449,  0.959583981108],
    !₂[-0.585988088580,  0.774164974199,  0.239346094110],
    !₂[ 0.586968669625, -0.786765092072,  0.190967198167],
    !₂[ 0.989103537452, -0.140427457760,  0.044207706421],
    !₂[-0.128854230850, -0.869456206528,  0.476909312262],
    !₂[ 0.755265024877,  0.479261042858,  0.447083431806],
    !₂[ 0.743290865575,  0.044035384098, -0.667517471008],
    !₂[-0.798515219173, -0.517570164058,  0.307399691000],
    !₂[-0.016287164181,  0.501476766375,  0.865017792342],
    !₂[ 0.564137684800,  0.737598389542, -0.371075852532],
    !₂[-0.986744292834,  0.161518900937, -0.015727212090],
    !₂[ 0.168616147094,  0.950565727880,  0.260755425484],
    !₂[-0.772628682886, -0.434433667522, -0.462938772307],
    !₂[-0.148334551673, -0.368320127479, -0.917789270189],
    !₂[-0.205204688824, -0.934193595940, -0.291844754945],
    !₂[-0.195159971421,  0.885921210986, -0.420780457578],
    !₂[ 0.641439117557, -0.233127811254,  0.730894850227],
    !₂[ 0.088581164561,  0.369801695317, -0.924878415483],
    !₂[-0.649769302519,  0.292911585325, -0.701429010439],
    !₂[-0.693651507190,  0.161479001743,  0.701977292061]]

/-- The 40 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. -/
def contacts : List (Fin 21 × Fin 21) :=
  [(0, 3), (0, 7), (0, 14), (0, 15), (1, 5), (1, 9), (1, 17), (1, 20), (2, 11), (2, 12), (2, 16),
   (2, 20), (3, 4), (3, 5), (3, 17), (4, 6), (4, 7), (4, 17), (5, 8), (5, 15), (6, 12), (6, 17),
   (7, 10), (7, 18), (8, 11), (8, 13), (9, 12), (9, 20), (10, 12), (10, 16), (11, 13), (11, 19),
   (11, 20), (12, 16), (13, 14), (13, 15), (13, 19), (14, 18), (16, 18), (18, 19)]

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (degrees_between dist_eq_iff greatest least_congruent least_eq
  mem_list_of_card tableInner)

set_option maxHeartbeats 1000000 in
/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 21) (k : Fin 3) : X₀ i k = (N21.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N21.table]

/-- All pairs that are not in the list `contacts` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 21, i < j → (i, j) ∉ contacts →
    tableInner N21.table i j + 10 ^ 14 < 699498431066277 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The Tammes problem for 21 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 21 points on the unit sphere. No such configuration has a greater
  least distance, and a configuration `Y` has the same least distance exactly when it arises from
  `X` by an orthogonal transformation and a relabelling of the points.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 20` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `45.6132231057…` degrees, and its cosine is equal to `0.699498431066377`
  up to `10⁻¹³`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 40 pairs. -/
theorem tammes_21_points :
    ∃ X : Fin 21 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      45.6132231057 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 45.6132231058 ∧
      |Real.cos (leastDistance X) - 0.699498431066377| ≤ 1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, unique⟩ := N21.tammes21
  -- the pairs with inner product `c` are those of the list
  have mem : ∀ i j, i < j → (inner ℝ (X i) (X j) = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 699498431066277) (by push_cast; exact lo) card far h
  -- the least distance of `X` is `arccos c`
  have least : leastDistance X = Real.arccos c :=
    least_eq sep (a := 0) (b := 3) (by decide) ((mem 0 3 (by decide)).mpr (by decide))
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance X) = c := by rw [least, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 45.6132231057) (d₂ := 45.6132231058)
    (r₁ := 0.7961009256417373) (r₂ := 0.7961009256427499) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  refine ⟨X, ⟨sep.1, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique
      (fun Y _ h => least_congruent h) (a := 0) (b := 3) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [IsContact, least, ← mem i j h]
    exact dist_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Tammes21

end

#print axioms Tammes21.tammes_21_points
