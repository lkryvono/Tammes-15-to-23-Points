import Tammes.RefCase
import N15.RefData
import N15.Statement

/-! # 15 points: the two reference configurations exist and are not congruent

Everything in `Tammes15` except the uniqueness. -/

noncomputable section
namespace N15
open Finset Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- `c`, `x` is the reference (18 points): near the table, inner product `c` exactly on the 39 contacts `refData.K`, less on all other pairs except the
three pairs 3-15, 8-16, 12-17, which are closer. -/
abbrev IsX (c : ℝ) (x : Fin 18 → V) : Prop := IsRef table refData.K [(3, 15), (8, 16), (12, 17)] 592605902925044 592605902925104 c x

theorem table_eq : ∀ (i : Fin 18) (m : Fin 3), table i m = at2 refData.T i m := by decide +kernel
theorem exists_X : ∃ (c : ℝ) (x : Fin 18 → V), IsX c x := refData.exists_ref refData_ok (N := 18) rfl table_eq

/-- the numbers of the points of the two configurations -/
def s1 : Fin 15 → Fin 18 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
def s2 : Fin 15 → Fin 18 := ![0, 1, 2, 15, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
theorem first_eq (x : Fin 18 → V) : first x = x ∘ s1 := by funext i; fin_cases i <;> rfl
theorem second_eq (x : Fin 18 → V) : second x = x ∘ s2 := by funext i; fin_cases i <;> rfl

variable {c : ℝ} {x : Fin 18 → V}

theorem ok1 : ∀ i j : Fin 15, i < j → s1 i ≠ s1 j ∧ ¬ IsRef.In [(3, 15), (8, 16), (12, 17)] (s1 i) (s1 j) := by decide +kernel
theorem ok2 : ∀ i j : Fin 15, i < j → s2 i ≠ s2 j ∧ ¬ IsRef.In [(3, 15), (8, 16), (12, 17)] (s2 i) (s2 j) := by decide +kernel

theorem IsX.sep1 (H : IsX c x) : Sep c (first x) := by rw [first_eq]; exact IsRef.sepc H s1 ok1
theorem IsX.sep2 (H : IsX c x) : Sep c (second x) := by rw [second_eq]; exact IsRef.sepc H s2 ok2
theorem IsX.card1 (H : IsX c x) : {p : Fin 15 × Fin 15 | p.1 < p.2 ∧ ⟪first x p.1, first x p.2⟫ = c}.ncard = 30 := by
  rw [first_eq]; exact IsRef.card H s1 ok1 (by decide +kernel)
theorem IsX.card2 (H : IsX c x) : {p : Fin 15 × Fin 15 | p.1 < p.2 ∧ ⟪second x p.1, second x p.2⟫ = c}.ncard = 30 := by
  rw [second_eq]; exact IsRef.card H s2 ok2 (by decide +kernel)

/-! ## The two configurations are not congruent: the numbers of ordered pairs with inner product greater than -54/100 are 183 and 181 -/

theorem _root_.Tammes.Congruent.ncard {N : ℕ} {X Y : Fin N → V} (h : Congruent Y X) (t : ℝ) :
    {p : Fin N × Fin N | t < ⟪Y p.1, Y p.2⟫}.ncard = {p : Fin N × Fin N | t < ⟪X p.1, X p.2⟫}.ncard := by
  obtain ⟨R, σ, e⟩ := h
  have : {p : Fin N × Fin N | t < ⟪Y p.1, Y p.2⟫} = (σ.prodCongr σ) ⁻¹' {p : Fin N × Fin N | t < ⟪X p.1, X p.2⟫} := by
    ext p; simp [e, LinearIsometryEquiv.inner_map_map]
  rw [this, Set.ncard_preimage_of_injective_subset_range (Equiv.injective _) (by rw [Equiv.range_eq_univ]; exact Set.subset_univ _)]

theorem count (H : IsX c x) (s : Fin 15 → Fin 18) {k : ℕ}
    (gap : ∀ i j, tp table (s i) (s j) + 10 ^ 18 ≤ -54 * 10 ^ 22 ∨ -54 * 10 ^ 22 + 10 ^ 18 ≤ tp table (s i) (s j))
    (hk : (univ.filter fun p : Fin 15 × Fin 15 => -54 * 10 ^ 22 < tp table (s p.1) (s p.2)).card = k) :
    {p : Fin 15 × Fin 15 | (-54 / 100 : ℝ) < ⟪(x ∘ s) p.1, (x ∘ s) p.2⟫}.ncard = k := by
  rw [← hk, ← Set.ncard_coe_finset]
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, coe_filter, mem_univ, true_and, Function.comp]
  have n := abs_le.mp (prod_near H.sph H.tab (s p.1) (s p.2))
  rcases gap p.1 p.2 with g | g
  · have g' : (tp table (s p.1) (s p.2) : ℝ) + 10 ^ 18 ≤ -54 * 10 ^ 22 := by exact_mod_cast g
    refine ⟨fun h => absurd h (not_lt.mpr ?_), fun h => ?_⟩
    · norm_num at n g' ⊢; linarith
    · have : (0 : ℤ) < 10 ^ 18 := by norm_num
      omega
  · have g' : (-54 * 10 ^ 22 : ℝ) + 10 ^ 18 ≤ tp table (s p.1) (s p.2) := by exact_mod_cast g
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have : (0 : ℤ) < 10 ^ 18 := by norm_num
      omega
    · norm_num at n g' ⊢; linarith

theorem IsX.not_congruent (H : IsX c x) : ¬ Congruent (first x) (second x) := by
  intro h
  have := h.ncard (-54 / 100)
  rw [first_eq, second_eq, count H s1 (k := 183) (by decide +kernel) (by decide +kernel), count H s2 (k := 181) (by decide +kernel) (by decide +kernel)] at this
  exact absurd this (by norm_num)

/-- the theorem follows from the uniqueness -/
theorem tammes15_of_unique (u : ∀ (c : ℝ) (x : Fin 18 → V), IsX c x → ∀ Y : Fin 15 → V, Sep c Y → Congruent Y (first x) ∨ Congruent Y (second x)) :
    Tammes15 := by
  obtain ⟨c, x, H⟩ := exists_X
  exact ⟨c, x, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sph, H.tab, H.sep1, H.card1, H.sep2, H.card2, H.not_congruent, u c x H⟩

end N15
#print axioms N15.tammes15_of_unique
