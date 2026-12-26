import Tammes.RefCase
import Tammes.Angles
import N23.RefData
import N23.Statement

/-! # 23 points: the reference configuration exists

`refData` describes the 22 points of the core. The free point, number 20, is a rational unit vector near the table.
Everything in `Tammes23` except the uniqueness. -/

noncomputable section
namespace N23
open Finset Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- the 43 contacts -/
def contacts : List (ℕ × ℕ) := [(0, 7), (0, 11), (0, 19), (1, 2), (1, 14), (1, 15), (1, 21), (2, 7), (2, 9), (2, 13), (2, 14), (3, 4), (3, 6), (3, 10),
  (4, 8), (4, 15), (4, 17), (5, 10), (5, 11), (5, 12), (5, 22), (6, 7), (6, 14), (6, 17), (6, 18), (7, 14), (8, 12), (8, 15),
  (8, 21), (9, 13), (9, 16), (9, 21), (10, 11), (10, 18), (11, 18), (12, 16), (13, 19), (14, 17), (15, 17), (15, 21), (16, 21), (16, 22),
  (19, 22)]

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 43 contacts, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 23 → V) : Prop := IsRef table contacts [] 722846984868300 722846984868500 c X

/-- the numbers of the points of the core -/
def lab : Fin 22 → Fin 23 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22]
/-- the inverse of `lab` -/
def pos : Fin 23 → Fin 22 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0, 20, 21]

def z20 : V := WithLp.toLp 2 ![-20626368328703600000000000000 / 24963015690445544695737108008, 13155742365464400000000000000 / 24963015690445544695737108008, 4963015690445544695737108008 / 24963015690445544695737108008]

theorem z20_norm : ‖z20‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]; simp only [z20, Real.norm_eq_abs, sq_abs]
  simp; norm_num
theorem z20_tab : ∀ m, |z20 m - (table 20 m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
  have e : table 20 = ![-826277104677, 527009337678, 198814748666] := rfl
  intro m; rw [e, abs_lt]; fin_cases m <;> constructor <;> norm_num [z20]

theorem table_eq : ∀ (i : Fin 22) (m : Fin 3), table (lab i) m = at2 refData.T i m := by decide +kernel
theorem core : ∃ (c : ℝ) (Y : Fin 22 → V), IsRef (fun i => table (lab i)) refData.K [] 722846984868300 722846984868500 c Y :=
  refData.exists_ref refData_ok (N := 22) rfl table_eq

theorem lab_pos : ∀ i : Fin 23, i ≠ 20 → lab (pos i) = i := by decide
theorem con_core : ∀ i j : Fin 23, ((i : ℕ), (j : ℕ)) ∈ contacts → i ≠ 20 ∧ j ≠ 20 ∧ ((pos i : ℕ), (pos j : ℕ)) ∈ refData.K := by decide +kernel
theorem sep_core : ∀ i j : Fin 23, (i < j ∧ ((i : ℕ), (j : ℕ)) ∉ contacts ∧ (i ≠ 20 ∧ j ≠ 20)) →
    pos i < pos j ∧ ((pos i : ℕ), (pos j : ℕ)) ∉ refData.K := by decide +kernel
theorem sep_free : ∀ i j : Fin 23, i < j → (i = 20 ∨ j = 20) → tp table i j ≤ 722828 * 10 ^ 18 := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 23 → V), IsX c X := by
  obtain ⟨c, Y, H⟩ := core
  let X (i : Fin 23) : V := if i = 20 then z20 else Y (pos i)
  have xz : X 20 = z20 := rfl
  have xc {i : Fin 23} (a : i ≠ 20) : X i = Y (pos i) := by simp only [X, if_neg a]
  have sph : OnSphere X := by
    intro i
    by_cases a : i = 20
    · rw [a, xz, z20_norm]
    rw [xc a]; exact H.sph _
  have tab : ∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
    intro i m
    by_cases a : i = 20
    · rw [a, xz]; exact z20_tab m
    have := H.tab (pos i) m
    rw [lab_pos i a] at this
    rw [xc a]; exact this
  refine ⟨c, X, H.lo, H.hi, sph, tab, fun i j h => ?_, fun i j ij h _ => ?_⟩
  · obtain ⟨a, b, k⟩ := con_core i j h
    rw [xc a, xc b]; exact H.con _ _ k
  · by_cases f : i = 20 ∨ j = 20
    · have p := (abs_le.mp (prod_near sph tab i j)).2
      have t : (tp table i j : ℝ) ≤ 722828 * 10 ^ 18 := by exact_mod_cast sep_free i j ij f
      have l := H.lo
      norm_num at p l t ⊢
      linarith
    · push Not at f
      obtain ⟨lt, k⟩ := sep_core i j ⟨ij, h, f⟩
      rw [xc f.1, xc f.2]; exact H.sep _ _ lt k (by simp)

variable {c : ℝ} {X : Fin 23 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.ncard (H : IsX c X) : {p : Fin 23 × Fin 23 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 43 := IsRef.card H id (by decide) (by decide +kernel)
theorem no_contact : ∀ i : Fin 23, ¬ IsRef.In contacts 20 i := by decide
theorem IsX.free (H : IsX c X) : ∀ i, i ≠ 20 → ⟪X 20, X i⟫ < c :=
  fun i h => lt_of_le_of_ne (H.pair h.symm (by simp [IsRef.In])).1 fun e => no_contact i ((H.pair h.symm (by simp [IsRef.In])).2.mp e)

/-- the configurations of the theorem have inner products at most `c` -/
theorem IsX.fill (H : IsX c X) {y : V} (h1 : ‖y‖ = 1) (a : ∀ i, i ≠ 20 → ⟪y, X i⟫ ≤ c) : Sep c (fill X y) := by
  refine ⟨fun i => ?_, fun i j ij => ?_⟩
  · unfold N23.fill; split_ifs
    · exact h1
    · exact H.sph i
  · unfold N23.fill
    split_ifs with a1 a2 a3
    · exact absurd (a1.trans a2.symm) ij
    · exact a j a2
    · rw [real_inner_comm]; exact a i a1
    · exact H.sepc.2 i j ij

/-- The theorem follows from the uniqueness of the core: a configuration `Y` with inner products at most `c` agrees with `X` on the core, after an
isometry and a numbering. -/
theorem tammes23_of_unique (u : ∀ (c : ℝ) (X : Fin 23 → V), IsX c X → ∀ Y : Fin 23 → V, Sep c Y →
    ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 23)), ∀ i, i ≠ 20 → R (Y (σ i)) = X i) : Tammes23 := by
  obtain ⟨c, X, H⟩ := exists_X
  refine ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.ncard, H.free, fun Y => ⟨fun s => ?_, ?_⟩⟩
  · obtain ⟨R, σ, e⟩ := u c X H Y s
    have p {i j : Fin 23} (ij : i ≠ j) : ⟪R (Y (σ i)), R (Y (σ j))⟫ ≤ c := by
      rw [LinearIsometryEquiv.inner_map_map]; exact s.2 _ _ (σ.injective.ne ij)
    refine ⟨R (Y (σ 20)), by rw [LinearIsometryEquiv.norm_map]; exact s.1 _, fun i a => ?_, R.symm, σ.symm, fun i => ?_⟩
    · rw [← e i a]; exact p (Ne.symm a)
    · have : N23.fill X (R (Y (σ 20))) (σ.symm i) = R (Y i) := by
        unfold N23.fill
        split_ifs with a
        · rw [← a, Equiv.apply_symm_apply]
        · rw [← e _ a, Equiv.apply_symm_apply]
      rw [this, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨y, h1, a, cg⟩
    exact Angles.Sep.congruent (H.fill h1 a) cg

end N23
#print axioms N23.tammes23_of_unique
