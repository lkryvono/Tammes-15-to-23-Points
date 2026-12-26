import Mathlib
import Tammes.LeastDistance
import N17.End

/-!
# The Tammes problem for 17 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 17`: there is a best configuration, it is unique up to orthogonal
transformations and relabelling of the points, and its least distance is the angle
`51.0903285516…°` (`tammes_17_points`).

The definitions and the statement are the same as in `Showcase17.lean`. The proof uses the theorem
`N17.tammes17` of the library, which says the same in terms of inner products;
`Tammes.LeastDistance` translates it into angular distances.
-/

noncomputable section

namespace Tammes17

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Seventeen points on the unit sphere. The points have the labels `0, …, 16`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 17 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 17 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 17 → Point) (i j : Fin 17) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 17)` is the type of the permutations of the
labels `0, …, 16`. -/
def Congruent (Y Z : Fin 17 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 17)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least distance, and the configurations with
the same least distance are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 17 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Seventeen points with explicit decimal coordinates, which approximate the maximizer. The
coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₁₆]` is the family with the entries
`x₀, …, x₁₆`. -/
def X₀ : Fin 17 → Point :=
  ![!₂[ 0.076335599920,  0.750924354135,  0.655961500815],
    !₂[-0.606921978626, -0.320051460711, -0.727470119220],
    !₂[-0.361834198730,  0.929974932052, -0.064981831187],
    !₂[ 0.409504691956, -0.002134257462,  0.912305514732],
    !₂[ 0.901766173956, -0.326753403629,  0.282931052952],
    !₂[-0.363499568326, -0.379607224004,  0.850744626378],
    !₂[-0.866128789449, -0.474724097172,  0.156390382225],
    !₂[ 0.397192279616,  0.798293379996, -0.452731678225],
    !₂[-0.326937199078,  0.491794961929, -0.807000485304],
    !₂[ 0.875384414228,  0.080955442740, -0.476600822090],
    !₂[ 0.208089897924, -0.166189500993, -0.963887775699],
    !₂[-0.928627636458,  0.298701636581, -0.220063729656],
    !₂[ 0.242566800523, -0.853571119523,  0.461061483101],
    !₂[ 0.563054161888, -0.719838364407, -0.405959037230],
    !₂[ 0.808141941784,  0.530188028356,  0.256529250803],
    !₂[-0.699190898015,  0.376712764889,  0.607634413856],
    !₂[-0.254633195823, -0.937122802014, -0.238668786250]]

/-- The 34 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. -/
def contacts : List (Fin 17 × Fin 17) :=
  [(0, 2), (0, 3), (0, 14), (0, 15), (1, 8), (1, 10), (1, 11), (1, 16), (2, 7), (2, 8), (2, 11),
   (3, 4), (3, 5), (4, 9), (4, 12), (4, 13), (4, 14), (5, 6), (5, 12), (5, 15), (6, 11), (6, 16),
   (7, 8), (7, 9), (7, 14), (8, 10), (8, 11), (9, 10), (9, 13), (9, 14), (10, 13), (11, 15),
   (12, 16), (13, 16)]

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (degrees_between dist_eq_iff greatest least_congruent least_eq
  mem_list_of_card tableInner)

/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 17) (k : Fin 3) : X₀ i k = (N17.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N17.table]

/-- All pairs that are not in the list `contacts` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 17, i < j → (i, j) ∉ contacts →
    tableInner N17.table i j + 10 ^ 14 < 628094415069992 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The Tammes problem for 17 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 17 points on the unit sphere. No such configuration has a greater
  least distance, and a configuration `Y` has the same least distance exactly when it arises from
  `X` by an orthogonal transformation and a relabelling of the points.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 16` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `51.0903285516…` degrees, and its cosine is equal to `0.628094415070022`
  up to `3 · 10⁻¹⁴`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 34 pairs. -/
theorem tammes_17_points :
    ∃ X : Fin 17 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      51.0903285516 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 51.0903285517 ∧
      |Real.cos (leastDistance X) - 0.628094415070022| ≤ 3 / 10 ^ 14 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, unique⟩ := N17.tammes17
  -- the pairs with inner product `c` are those of the list
  have mem : ∀ i j, i < j → (inner ℝ (X i) (X j) = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 628094415069992) (by push_cast; exact lo) card far h
  -- the least distance of `X` is `arccos c`
  have least : leastDistance X = Real.arccos c :=
    least_eq sep (a := 0) (b := 2) (by decide) ((mem 0 2 (by decide)).mpr (by decide))
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance X) = c := by rw [least, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 51.0903285516) (d₂ := 51.0903285517)
    (r₁ := 0.8916944491513085) (r₂ := 0.8916944491522198) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  refine ⟨X, ⟨sep.1, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique
      (fun Y _ h => least_congruent h) (a := 0) (b := 2) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [IsContact, least, ← mem i j h]
    exact dist_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Tammes17

end

#print axioms Tammes17.tammes_17_points
