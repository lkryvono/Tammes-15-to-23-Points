import Mathlib
import Tammes.LeastDistance
import N20.Proof

/-!
# The Tammes problem for 20 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 20`: the greatest possible least distance is the angle `47.4310362267…°`.
Eighteen of the points have the same places in all best configurations, up to orthogonal
transformations and relabelling; the other two points can be moved in small regions
(`tammes_20_points`).

The definitions and the statement are the same as in `Showcase20.lean`. The proof uses the theorem
`N20.tammes20` of the library, which says the same in terms of inner products;
`Tammes.LeastDistance` translates it into angular distances.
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

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (congruent_refl degrees_between dist_eq_iff greatest inner_moved
  least_congruent least_eq le_dist_iff mem_list_of_card room_of_table tableInner)

/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 20) (k : Fin 3) : X₀ i k = (N20.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N20.table]

/-- All pairs that are not in the list `contacts` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 20, i < j → (i, j) ∉ contacts →
    tableInner N20.table i j + 10 ^ 14 < 676477138129561 * 10 ^ 9 := by
  decide +kernel

/-- The inner products of the free points with the other points are smaller than the cosine of the
least distance by more than `10⁻³` (integers with the unit `10⁻²⁴`). -/
theorem room₁ : ∀ i : Fin 20, i ≠ 5 →
    tableInner N20.table 5 i + 10 ^ 14 + 10 ^ 21 ≤ 676477138129561 * 10 ^ 9 := by
  decide +kernel

theorem room₂ : ∀ i : Fin 20, i ≠ 12 →
    tableInner N20.table 12 i + 10 ^ 14 + 10 ^ 21 ≤ 676477138129561 * 10 ^ 9 := by
  decide +kernel

theorem room₃ : tableInner N20.table 5 12 + 10 ^ 14 + 2 * 10 ^ 21 ≤
    676477138129561 * 10 ^ 9 := by
  decide +kernel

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
  obtain ⟨c, X, lo, hi, sep, coord, card, -, -, all⟩ := N20.tammes20
  -- the pairs with inner product `c` are those of the list
  have mem : ∀ i j, i < j → (inner ℝ (X i) (X j) = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 676477138129561) (by push_cast; exact lo) card far h
  have first : inner ℝ (X 0) (X 8) = c := (mem 0 8 (by decide)).mpr (by decide)
  -- the least distance of `X` is `arccos c`
  have least : leastDistance X = Real.arccos c :=
    least_eq sep (a := 0) (b := 8) (by decide) first
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance X) = c := by rw [least, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 47.4310362267) (d₂ := 47.4310362268)
    (r₁ := 0.8278277497886535) (r₂ := 0.8278277497896490) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  -- the region of the free points in terms of inner products
  have region : ∀ y z, (y, z) ∈ freeRegion X ↔ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧ inner ℝ y z ≤ c ∧
      ∀ i, i ≠ 5 → i ≠ 12 → inner ℝ y (X i) ≤ c ∧ inner ℝ z (X i) ≤ c := fun y z => by
    refine and_congr_right fun hy => and_congr_right fun hz => and_congr ?_ ?_
    · rw [least]; exact le_dist_iff h0 h1 hy hz
    · refine forall_congr' fun i => and_imp.trans (forall₂_congr fun _ _ => ?_)
      rw [least]
      exact and_congr (le_dist_iff h0 h1 hy (sep.1 i))
        (le_dist_iff h0 h1 hz (sep.1 i))
  have good : ∀ Y, Tammes.Sep c Y →
      ∃ y z, (y, z) ∈ freeRegion X ∧ Congruent Y (moveFreePoints X y z) := fun Y h => by
    obtain ⟨y, z, h1, h2, h3, h4, h5⟩ := (all Y).mp h
    exact ⟨y, z, (region y z).mpr ⟨h1, h2, h3, h4⟩, h5⟩
  have same : ∀ Y, Tammes.OnSphere Y →
      (∃ y z, (y, z) ∈ freeRegion X ∧ Congruent Y (moveFreePoints X y z)) →
      Tammes.LeastDistance.least Y = Tammes.LeastDistance.least X := by
    rintro Y - ⟨y, z, hy, k⟩
    obtain ⟨h1, h2, h3, h4⟩ := (region y z).mp hy
    have s : Tammes.Sep c (moveFreePoints X y z) :=
      (all _).mpr ⟨y, z, h1, h2, h3, h4, congruent_refl _⟩
    refine (least_congruent k).trans (Eq.trans ?_ least.symm)
    exact least_eq s (a := 0) (b := 8) (by decide) first
  refine ⟨X, ⟨sep.1, fun y z hy hz dy dz => ?_, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_,
    fun i j h => ?_⟩
  · refine (region y z).mpr ⟨hy, hz, ?_, fun i h₁ h₂ => ⟨?_, ?_⟩⟩
    · have p := inner_moved hz dy
      have q := inner_moved (sep.1 5) dz
      have := room_of_table sep.1 coord (by push_cast; exact lo) room₃
      rw [real_inner_comm z (X 5)] at p
      rw [real_inner_comm (X 5) (X 12)] at q
      norm_num at this p q ⊢
      linarith
    · refine (inner_moved (sep.1 i) dy).trans ?_
      have := room_of_table sep.1 coord (by push_cast; exact lo) (room₁ i h₁)
      norm_num at this ⊢
      linarith
    · refine (inner_moved (sep.1 i) dz).trans ?_
      have := room_of_table sep.1 coord (by push_cast; exact lo) (room₂ i h₂)
      norm_num at this ⊢
      linarith
  · exact greatest h0 h1 least good same (a := 0) (b := 8) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [IsContact, least, ← mem i j h]
    exact dist_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Tammes20

end

#print axioms Tammes20.tammes_20_points
