import Mathlib
import Tammes.LeastDistance
import N15.Proof

/-!
# The Tammes problem for 15 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 15`: there are exactly two best configurations up to orthogonal transformations
and relabelling of the points. They have fourteen points in common, and their least distance is
the angle `53.6578501299…°` (`tammes_15_points`).

The definitions and the statement are the same as in `Showcase15.lean`. The proof uses the theorem
`N15.tammes15` of the library, which says the same in terms of inner products;
`Tammes.LeastDistance` translates it into angular distances.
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

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (degrees_between dist_eq_iff greatest least_congruent least_eq
  mem_list_of_card tableInner)

/-- The numbers of the two tables as integers with the unit `10⁻¹²`. The library keeps the points
of both configurations in one table with 18 rows. -/
def tableX : Fin 15 → Fin 3 → ℤ := fun i => N15.table (Fin.castLE (by decide) i)

/-- The same for the second configuration. -/
def tableY : Fin 15 → Fin 3 → ℤ := fun i => if i = 3 then N15.table 15 else tableX i

theorem X₀_eq (i : Fin 15) (k : Fin 3) : X₀ i k = (tableX i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, tableX, N15.table, Fin.castLE]

theorem Y₀_eq (i : Fin 15) (k : Fin 3) : Y₀ i k = (tableY i k : ℝ) / 10 ^ 12 := by
  by_cases h : i = 3
  · have t : N15.table 15 =
        ![-347007803764, 722911800565, -597481474802] := by decide
    subst h; fin_cases k <;> norm_num [Y₀, tableY, t]
  · simp only [Y₀, tableY, if_neg h]; exact X₀_eq i k

/-- All pairs that are not in the list `contactsX` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem farX : ∀ i j : Fin 15, i < j → (i, j) ∉ contactsX →
    tableInner tableX i j + 10 ^ 14 < 592605902925044 * 10 ^ 9 := by
  decide +kernel

/-- All pairs that are not in the list `contactsY` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem farY : ∀ i j : Fin 15, i < j → (i, j) ∉ contactsY →
    tableInner tableY i j + 10 ^ 14 < 592605902925044 * 10 ^ 9 := by
  decide +kernel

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
  obtain ⟨c, x, lo, hi, unit, coord, sepX, cardX, sepY, cardY, different, all⟩ := N15.tammes15
  have coordX : ∀ i m, |N15.first x i m - (tableX i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 :=
    fun i m => coord _ m
  have coordY : ∀ i m, |N15.second x i m - (tableY i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
    intro i m
    by_cases h : i = 3
    · simp only [N15.second, tableY, if_pos h]; exact coord _ m
    · simp only [N15.second, tableY, if_neg h]; exact coord _ m
  -- the pairs with inner product `c` are those of the lists
  have memX : ∀ i j, i < j →
      (inner ℝ (N15.first x i) (N15.first x j) = c ↔ (i, j) ∈ contactsX) := fun i j h =>
    mem_list_of_card sepX.1 coordX (a := 592605902925044) (by push_cast; exact lo)
      cardX farX h
  have memY : ∀ i j, i < j →
      (inner ℝ (N15.second x i) (N15.second x j) = c ↔ (i, j) ∈ contactsY) := fun i j h =>
    mem_list_of_card sepY.1 coordY (a := 592605902925044) (by push_cast; exact lo)
      cardY farY h
  -- the least distance of both configurations is `arccos c`
  have leastX : leastDistance (N15.first x) = Real.arccos c :=
    least_eq sepX (a := 0) (b := 1) (by decide)
      ((memX 0 1 (by decide)).mpr (by decide))
  have leastY : leastDistance (N15.second x) = Real.arccos c :=
    least_eq sepY (a := 0) (b := 1) (by decide)
      ((memY 0 1 (by decide)).mpr (by decide))
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance (N15.first x)) = c := by
    rw [leastX, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 53.6578501299) (d₂ := 53.6578501300)
    (r₁ := 0.9365061543086884) (r₂ := 0.9365061543095983) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  refine ⟨N15.first x, N15.second x, ⟨sepX.1, sepY.1, leastX.trans leastY.symm, fun i h => ?_,
    different, fun Z hZ => ?_⟩, fun i k => ⟨?_, ?_⟩, ?_, ?_, ?_, fun i j h => ⟨?_, ?_⟩⟩
  · simp only [N15.first, N15.second, if_neg h]
  · refine greatest h0 h1 leastX all (fun Z _ h => ?_)
      (a := 0) (b := 1) (by decide) hZ
    rcases h with h | h
    · exact least_congruent h
    · exact (least_congruent h).trans (leastY.trans leastX.symm)
  · rw [X₀_eq]; exact coordX i k
  · rw [Y₀_eq]; exact coordY i k
  · rw [leastX]; exact degrees.1
  · rw [leastX]; exact degrees.2
  · rw [cosine]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [IsContact, leastX, ← memX i j h]
    exact dist_eq_iff h0 h1 (sepX.1 i) (sepX.1 j)
  · rw [IsContact, leastY, ← memY i j h]
    exact dist_eq_iff h0 h1 (sepY.1 i) (sepY.1 j)

end Tammes15

end

#print axioms Tammes15.tammes_15_points
