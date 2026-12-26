import Mathlib
import Tammes.LeastDistance
import N19.Proof

/-!
# The Tammes problem for 19 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 19`: the greatest possible least distance is the angle `47.6919141087…°`.
Eighteen of the points have the same places in all best configurations, up to orthogonal
transformations and relabelling; the last point can be moved in a small region
(`tammes_19_points`).

The definitions and the statement are the same as in `Showcase19.lean`. The proof uses the theorem
`N19.tammes19` of the library, which says the same in terms of inner products;
`Tammes.LeastDistance` translates it into angular distances.
-/

noncomputable section

namespace Tammes19

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Nineteen points on the unit sphere. The points have the labels `0, …, 18`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 19 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 19 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 19 → Point) (i j : Fin 19) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 19)` is the type of the permutations of the
labels `0, …, 18`. -/
def Congruent (Y Z : Fin 19 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 19)),
    ∀ i, Y i = U (Z (σ i))

/-! ## The free point -/

/-- The labels of the 18 points of the rigid core: all labels except 12. The point with the label
12 is called the free point. -/
def core : Set (Fin 19) :=
  {i | i ≠ 12}

/-- The places that are allowed for the free point: the points `y` of the unit sphere whose
distance from every point of the core of `Z` is at least the least distance of `Z`. -/
def freeRegion (Z : Fin 19 → Point) : Set Point :=
  {y | ‖y‖ = 1 ∧ ∀ i ∈ core, leastDistance Z ≤ angularDistance y (Z i)}

/-- The configuration `Z` with the free point at the place `y`; the points of the core remain
where they are. -/
def moveFreePoint (Z : Fin 19 → Point) (y : Point) : Fin 19 → Point :=
  fun i => if i = 12 then y else Z i

/-- `Z` is a configuration with the greatest possible least distance, and it is unique except for
the place of the free point:

* The free point can really be moved: all points `y` of the sphere at a (Euclidean) distance of at
  most `0.001` from `Z 12` belong to `freeRegion Z`.
* No configuration has a greater least distance than `Z`, and the configurations `Y` with the same
  least distance are exactly the congruent copies of the configurations that consist of the core
  of `Z` and of a point `y` of `freeRegion Z`. -/
def IsMaximizerWithFreePoint (Z : Fin 19 → Point) : Prop :=
  IsConfiguration Z ∧
  (∀ y, ‖y‖ = 1 → ‖y - Z 12‖ ≤ 1 / 1000 → y ∈ freeRegion Z) ∧
  ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧
    (leastDistance Y = leastDistance Z ↔ ∃ y ∈ freeRegion Z, Congruent Y (moveFreePoint Z y))

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Nineteen points with explicit decimal coordinates, which approximate one of the maximizers.
The coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₁₈]` is the family with the entries
`x₀, …, x₁₈`. -/
def X₀ : Fin 19 → Point :=
  ![!₂[ 0.585307065339,  0.503481035163,  0.635548964672],
    !₂[-0.679266527880, -0.054097179762,  0.731895128583],
    !₂[ 0.023804588002,  0.832907655238, -0.552899791495],
    !₂[ 0.705589564396,  0.694478569296, -0.140864769915],
    !₂[ 0.165917313865, -0.621143325953, -0.765932381862],
    !₂[-0.634580749950,  0.379280904591, -0.673389387506],
    !₂[-0.990802819719,  0.134935610947,  0.010107093365],
    !₂[ 0.703788566052, -0.690683882422, -0.166245086717],
    !₂[-0.200643456704,  0.680156737334,  0.705073766312],
    !₂[-0.567217259895,  0.823567325109, -0.001200454518],
    !₂[ 0.075770724171,  0.151791415928, -0.985504014913],
    !₂[-0.612780879142, -0.428925423782, -0.663718746903],
    !₂[-0.050126934596, -0.996246799773, -0.070566311866],
    !₂[ 0.777576705368, -0.031073670912, -0.628019819946],
    !₂[ 0.084003713012, -0.018364346950,  0.996296204430],
    !₂[-0.764910562086, -0.635853847546,  0.102964637478],
    !₂[ 0.583965997196, -0.527945363540,  0.616650149789],
    !₂[ 0.988354456129, -0.004072261938,  0.152114712412],
    !₂[-0.202444455049, -0.705005714384,  0.679693449509]]

/-- The 34 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. The label 12 of the free point does not occur: this point touches no other point. -/
def contacts : List (Fin 19 × Fin 19) :=
  [(0, 3), (0, 8), (0, 14), (0, 17), (1, 6), (1, 14), (1, 18), (2, 3), (2, 5), (2, 9), (2, 10),
   (3, 17), (4, 7), (4, 10), (4, 11), (5, 6), (5, 9), (5, 10), (5, 11), (6, 9), (6, 15), (7, 13),
   (7, 16), (7, 17), (8, 9), (8, 14), (10, 13), (11, 15), (13, 17), (14, 16), (14, 18), (15, 18),
   (16, 17), (16, 18)]

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (congruent_refl degrees_between dist_eq_iff greatest inner_moved
  least_congruent least_eq le_dist_iff mem_list_of_card room_of_table tableInner)

/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 19) (k : Fin 3) : X₀ i k = (N19.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N19.table]

/-- All pairs that are not in the list `contacts` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 19, i < j → (i, j) ∉ contacts →
    tableInner N19.table i j + 10 ^ 14 < 673116887559951 * 10 ^ 9 := by
  decide +kernel

/-- The inner products of the free point with the other points are smaller than the cosine of the
least distance by more than `10⁻³` (integers with the unit `10⁻²⁴`). -/
theorem room : ∀ i : Fin 19, i ≠ 12 →
    tableInner N19.table 12 i + 10 ^ 14 + 10 ^ 21 ≤ 673116887559951 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The Tammes problem for 19 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 19 points on the unit sphere, and no such configuration has a greater
  least distance. A configuration `Y` has the same least distance exactly when it consists, up to
  an orthogonal transformation and a relabelling of the points, of the 18 points of the core of
  `X` and of a further point in the region `freeRegion X`.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 18` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `47.6919141087…` degrees, and its cosine is equal to `0.673116887560051`
  up to `10⁻¹³`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 34 pairs. -/
theorem tammes_19_points :
    ∃ X : Fin 19 → Point,
      IsMaximizerWithFreePoint X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      47.6919141087 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 47.6919141088 ∧
      |Real.cos (leastDistance X) - 0.673116887560051| ≤ 1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, -, all⟩ := N19.tammes19
  -- the pairs with inner product `c` are those of the list
  have mem : ∀ i j, i < j → (inner ℝ (X i) (X j) = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 673116887559951) (by push_cast; exact lo) card far h
  have first : inner ℝ (X 0) (X 3) = c := (mem 0 3 (by decide)).mpr (by decide)
  -- the least distance of `X` is `arccos c`
  have least : leastDistance X = Real.arccos c :=
    least_eq sep (a := 0) (b := 3) (by decide) first
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance X) = c := by rw [least, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 47.6919141087) (d₂ := 47.6919141088)
    (r₁ := 0.8323809277756623) (r₂ := 0.8323809277766702) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  -- the region of the free point in terms of inner products
  have region : ∀ y, y ∈ freeRegion X ↔ ‖y‖ = 1 ∧ ∀ i, i ≠ 12 → inner ℝ y (X i) ≤ c := fun y =>
    and_congr_right fun hy => forall₂_congr fun i _ => by
      rw [least]; exact le_dist_iff h0 h1 hy (sep.1 i)
  have good : ∀ Y, Tammes.Sep c Y → ∃ y ∈ freeRegion X, Congruent Y (moveFreePoint X y) :=
    fun Y h => by
      obtain ⟨y, h1, h2, h3⟩ := (all Y).mp h
      exact ⟨y, (region y).mpr ⟨h1, h2⟩, h3⟩
  have same : ∀ Y, Tammes.OnSphere Y → (∃ y ∈ freeRegion X, Congruent Y (moveFreePoint X y)) →
      Tammes.LeastDistance.least Y = Tammes.LeastDistance.least X := by
    rintro Y - ⟨y, hy, k⟩
    obtain ⟨h1, h2⟩ := (region y).mp hy
    have s : Tammes.Sep c (moveFreePoint X y) :=
      (all _).mpr ⟨y, h1, h2, congruent_refl _⟩
    refine (least_congruent k).trans (Eq.trans ?_ least.symm)
    exact least_eq s (a := 0) (b := 3) (by decide) first
  refine ⟨X, ⟨sep.1, fun y hy d => ?_, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_,
    fun i j h => ?_⟩
  · refine (region y).mpr ⟨hy, fun i hi => (inner_moved (sep.1 i) d).trans ?_⟩
    have := room_of_table sep.1 coord (by push_cast; exact lo) (room i hi)
    norm_num at this ⊢
    linarith
  · exact greatest h0 h1 least good same (a := 0) (b := 3) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [IsContact, least, ← mem i j h]
    exact dist_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Tammes19

end

#print axioms Tammes19.tammes_19_points
