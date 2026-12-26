import Tammes.RefCase
import N20.RefData
import N20.Statement

/-! # 20 points: the reference configuration exists

`refData` describes the 18 points of the core. The two free points, number 5 and 12, are rational unit vectors near the table.
Everything in `Tammes20` except the uniqueness. -/

noncomputable section
namespace N20
open Finset Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- the 39 contacts -/
def contacts : List (ℕ × ℕ) := [(0, 8), (0, 11), (0, 16), (0, 17), (0, 19), (1, 2), (1, 6), (1, 7), (1, 9), (2, 3), (2, 7), (2, 11), (3, 7), (3, 11),
  (3, 14), (3, 17), (4, 9), (4, 10), (4, 13), (4, 18), (6, 9), (6, 15), (6, 18), (7, 10), (7, 14), (8, 13), (8, 16), (8, 17),
  (9, 10), (9, 18), (10, 14), (11, 19), (13, 16), (13, 18), (14, 17), (15, 16), (15, 18), (15, 19), (16, 19)]

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 39 contacts, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 20 → V) : Prop := IsRef table contacts [] 676477138129561 676477138129742 c X

/-- the numbers of the points of the core -/
def lab : Fin 18 → Fin 20 := ![0, 1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19]
/-- the inverse of `lab` -/
def pos : Fin 20 → Fin 18 := ![0, 1, 2, 3, 4, 0, 5, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 16, 17]

def z5 : V := WithLp.toLp 2 ![1554735651814800000000000000 / 31314780287098670214448185512, -29157743543301200000000000000 / 31314780287098670214448185512, 11314780287098670214448185512 / 31314780287098670214448185512]
def z12 : V := WithLp.toLp 2 ![-729416691622000000000000000 / 14691580144824805875414857181, 13679589068498200000000000000 / 14691580144824805875414857181, -5308419855175194124585142819 / 14691580144824805875414857181]

theorem z5_norm : ‖z5‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]; simp only [z5, Real.norm_eq_abs, sq_abs]
  simp; norm_num
theorem z12_norm : ‖z12‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]; simp only [z12, Real.norm_eq_abs, sq_abs]
  simp; norm_num
theorem z5_tab : ∀ m, |z5 m - (table 5 m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
  have e : table 5 = ![49648620797, -931117615260, 361323955760] := rfl
  intro m; rw [e, abs_lt]; fin_cases m <;> constructor <;> norm_num [z5]
theorem z12_tab : ∀ m, |z12 m - (table 12 m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
  have e : table 12 = ![-49648620804, 931117615236, -361323955820] := rfl
  intro m; rw [e, abs_lt]; fin_cases m <;> constructor <;> norm_num [z12]

theorem table_eq : ∀ (i : Fin 18) (m : Fin 3), table (lab i) m = at2 refData.T i m := by decide +kernel
theorem core : ∃ (c : ℝ) (Y : Fin 18 → V), IsRef (fun i => table (lab i)) refData.K [] 676477138129561 676477138129742 c Y :=
  refData.exists_ref refData_ok (N := 18) rfl table_eq

theorem lab_pos : ∀ i : Fin 20, i ≠ 5 → i ≠ 12 → lab (pos i) = i := by decide
theorem con_core : ∀ i j : Fin 20, ((i : ℕ), (j : ℕ)) ∈ contacts → i ≠ 5 ∧ i ≠ 12 ∧ j ≠ 5 ∧ j ≠ 12 ∧ ((pos i : ℕ), (pos j : ℕ)) ∈ refData.K := by decide +kernel
theorem sep_core : ∀ i j : Fin 20, (i < j ∧ ((i : ℕ), (j : ℕ)) ∉ contacts ∧ (i ≠ 5 ∧ i ≠ 12 ∧ j ≠ 5 ∧ j ≠ 12)) →
    pos i < pos j ∧ ((pos i : ℕ), (pos j : ℕ)) ∉ refData.K := by decide +kernel
theorem sep_free : ∀ i j : Fin 20, i < j → (i = 5 ∨ i = 12 ∨ j = 5 ∨ j = 12) → tp table i j ≤ 674 * 10 ^ 21 := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 20 → V), IsX c X := by
  obtain ⟨c, Y, H⟩ := core
  let X (i : Fin 20) : V := if i = 5 then z5 else if i = 12 then z12 else Y (pos i)
  have x5 : X 5 = z5 := rfl
  have x12 : X 12 = z12 := rfl
  have xc {i : Fin 20} (a : i ≠ 5) (b : i ≠ 12) : X i = Y (pos i) := by simp only [X, if_neg a, if_neg b]
  have sph : OnSphere X := by
    intro i
    by_cases a : i = 5
    · rw [a, x5, z5_norm]
    by_cases b : i = 12
    · rw [b, x12, z12_norm]
    rw [xc a b]; exact H.sph _
  have tab : ∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
    intro i m
    by_cases a : i = 5
    · rw [a, x5]; exact z5_tab m
    by_cases b : i = 12
    · rw [b, x12]; exact z12_tab m
    have := H.tab (pos i) m
    rw [lab_pos i a b] at this
    rw [xc a b]; exact this
  refine ⟨c, X, H.lo, H.hi, sph, tab, fun i j h => ?_, fun i j ij h _ => ?_⟩
  · obtain ⟨a, b, a', b', k⟩ := con_core i j h
    rw [xc a b, xc a' b']; exact H.con _ _ k
  · by_cases f : i = 5 ∨ i = 12 ∨ j = 5 ∨ j = 12
    · have p := (abs_le.mp (prod_near sph tab i j)).2
      have t : (tp table i j : ℝ) ≤ 674 * 10 ^ 21 := by exact_mod_cast sep_free i j ij f
      have l := H.lo
      norm_num at p l t ⊢
      linarith
    · push Not at f
      obtain ⟨lt, k⟩ := sep_core i j ⟨ij, h, f⟩
      rw [xc f.1 f.2.1, xc f.2.2.1 f.2.2.2]; exact H.sep _ _ lt k (by simp)

variable {c : ℝ} {X : Fin 20 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.ncard (H : IsX c X) : {p : Fin 20 × Fin 20 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 39 := IsRef.card H id (by decide) (by decide +kernel)
theorem no_contact : ∀ i : Fin 20, ¬ IsRef.In contacts 5 i ∧ ¬ IsRef.In contacts 12 i := by decide
theorem IsX.free (H : IsX c X) : (∀ i, i ≠ 5 → ⟪X 5, X i⟫ < c) ∧ (∀ i, i ≠ 12 → ⟪X 12, X i⟫ < c) :=
  ⟨fun i h => lt_of_le_of_ne (H.pair h.symm (by simp [IsRef.In])).1 fun e => (no_contact i).1 ((H.pair h.symm (by simp [IsRef.In])).2.mp e),
    fun i h => lt_of_le_of_ne (H.pair h.symm (by simp [IsRef.In])).1 fun e => (no_contact i).2 ((H.pair h.symm (by simp [IsRef.In])).2.mp e)⟩

/-- the configurations of the theorem have inner products at most `c` -/
theorem IsX.fill (H : IsX c X) {y₁ y₂ : V} (h1 : ‖y₁‖ = 1) (h2 : ‖y₂‖ = 1) (h : ⟪y₁, y₂⟫ ≤ c) (a : ∀ i, i ≠ 5 → i ≠ 12 → ⟪y₁, X i⟫ ≤ c ∧ ⟪y₂, X i⟫ ≤ c) :
    Sep c (fill X y₁ y₂) := by
  have h' : ⟪y₂, y₁⟫ ≤ c := by rwa [real_inner_comm]
  refine ⟨fun i => ?_, fun i j ij => ?_⟩
  · unfold N20.fill; split_ifs
    · exact h1
    · exact h2
    · exact H.sph i
  · unfold N20.fill
    split_ifs with a1 a2 a3 a4 a5 a6 a7 a8
    · exact absurd (a1.trans a2.symm) ij
    · exact h
    · exact (a j a2 a3).1
    · exact h'
    · exact absurd (a4.trans a6.symm) ij
    · exact (a j a5 a6).2
    · rw [real_inner_comm]; exact (a i a1 a4).1
    · rw [real_inner_comm]; exact (a i a1 a4).2
    · exact H.sepc.2 i j ij

theorem _root_.Tammes.Congruent.sep {N : ℕ} {c : ℝ} {X Y : Fin N → V} (h : Congruent Y X) (s : Sep c X) : Sep c Y := by
  obtain ⟨R, σ, e⟩ := h
  refine ⟨fun i => by rw [e, LinearIsometryEquiv.norm_map]; exact s.1 _, fun i j ij => ?_⟩
  rw [e, e, LinearIsometryEquiv.inner_map_map]; exact s.2 _ _ (σ.injective.ne ij)

/-- The theorem follows from the uniqueness of the core: a configuration `Y` with inner products at most `c` agrees with `X` on the core, after an
isometry and a numbering. -/
theorem tammes20_of_unique (u : ∀ (c : ℝ) (X : Fin 20 → V), IsX c X → ∀ Y : Fin 20 → V, Sep c Y →
    ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 20)), ∀ i, i ≠ 5 → i ≠ 12 → R (Y (σ i)) = X i) : Tammes20 := by
  obtain ⟨c, X, H⟩ := exists_X
  refine ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.ncard, H.free.1, H.free.2, fun Y => ⟨fun s => ?_, ?_⟩⟩
  · obtain ⟨R, σ, e⟩ := u c X H Y s
    have p {i j : Fin 20} (ij : i ≠ j) : ⟪R (Y (σ i)), R (Y (σ j))⟫ ≤ c := by
      rw [LinearIsometryEquiv.inner_map_map]; exact s.2 _ _ (σ.injective.ne ij)
    refine ⟨R (Y (σ 5)), R (Y (σ 12)), by rw [LinearIsometryEquiv.norm_map]; exact s.1 _, by rw [LinearIsometryEquiv.norm_map]; exact s.1 _, p (by decide),
      fun i a b => ?_, R.symm, σ.symm, fun i => ?_⟩
    · rw [← e i a b]; exact ⟨p (Ne.symm a), p (Ne.symm b)⟩
    · have : N20.fill X (R (Y (σ 5))) (R (Y (σ 12))) (σ.symm i) = R (Y i) := by
        unfold N20.fill
        split_ifs with a b
        · rw [← a, Equiv.apply_symm_apply]
        · rw [← b, Equiv.apply_symm_apply]
        · rw [← e _ a b, Equiv.apply_symm_apply]
      rw [this, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨y₁, y₂, h1, h2, h, a, cg⟩
    exact cg.sep (H.fill h1 h2 h a)

end N20
#print axioms N20.tammes20_of_unique
