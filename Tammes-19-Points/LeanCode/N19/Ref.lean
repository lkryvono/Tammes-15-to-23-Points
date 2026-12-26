import Tammes.RefCase
import Tammes.Angles
import N19.RefData
import N19.Statement

/-! # 19 points: the reference configuration exists

`refData` describes the 18 points of the core. The free point, number 12, is a rational unit vector near the table.
Everything in `Tammes19` except the uniqueness. -/

noncomputable section
namespace N19
open Finset Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- the 34 contacts -/
def contacts : List (ℕ × ℕ) := [(0, 3), (0, 8), (0, 14), (0, 17), (1, 6), (1, 14), (1, 18), (2, 3), (2, 5), (2, 9), (2, 10), (3, 17), (4, 7), (4, 10),
  (4, 11), (5, 6), (5, 9), (5, 10), (5, 11), (6, 9), (6, 15), (7, 13), (7, 16), (7, 17), (8, 9), (8, 14), (10, 13), (11, 15),
  (13, 17), (14, 16), (14, 18), (15, 18), (16, 17), (16, 18)]

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 34 contacts, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 19 → V) : Prop := IsRef table contacts [] 673116887559951 673116887560151 c X

/-- the numbers of the points of the core -/
def lab : Fin 18 → Fin 19 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18]
/-- the inverse of `lab` -/
def pos : Fin 19 → Fin 18 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 0, 12, 13, 14, 15, 16, 17]

def z12 : V := WithLp.toLp 2 ![-936456416392000000000000000 / 18681701243842392506226798809, -18611585078490600000000000000 / 18681701243842392506226798809, -1318298756157607493773201191 / 18681701243842392506226798809]

theorem z12_norm : ‖z12‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]; simp only [z12, Real.norm_eq_abs, sq_abs]
  simp; norm_num
theorem z12_tab : ∀ m, |z12 m - (table 12 m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
  have e : table 12 = ![-50126934596, -996246799773, -70566311866] := rfl
  intro m; rw [e, abs_lt]; fin_cases m <;> constructor <;> norm_num [z12]

theorem table_eq : ∀ (i : Fin 18) (m : Fin 3), table (lab i) m = at2 refData.T i m := by decide +kernel
theorem core : ∃ (c : ℝ) (Y : Fin 18 → V), IsRef (fun i => table (lab i)) refData.K [] 673116887559951 673116887560151 c Y :=
  refData.exists_ref refData_ok (N := 18) rfl table_eq

theorem lab_pos : ∀ i : Fin 19, i ≠ 12 → lab (pos i) = i := by decide
theorem con_core : ∀ i j : Fin 19, ((i : ℕ), (j : ℕ)) ∈ contacts → i ≠ 12 ∧ j ≠ 12 ∧ ((pos i : ℕ), (pos j : ℕ)) ∈ refData.K := by decide +kernel
theorem sep_core : ∀ i j : Fin 19, (i < j ∧ ((i : ℕ), (j : ℕ)) ∉ contacts ∧ (i ≠ 12 ∧ j ≠ 12)) →
    pos i < pos j ∧ ((pos i : ℕ), (pos j : ℕ)) ∉ refData.K := by decide +kernel
theorem sep_free : ∀ i j : Fin 19, i < j → (i = 12 ∨ j = 12) → tp table i j ≤ 664545 * 10 ^ 18 := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 19 → V), IsX c X := by
  obtain ⟨c, Y, H⟩ := core
  let X (i : Fin 19) : V := if i = 12 then z12 else Y (pos i)
  have xz : X 12 = z12 := rfl
  have xc {i : Fin 19} (a : i ≠ 12) : X i = Y (pos i) := by simp only [X, if_neg a]
  have sph : OnSphere X := by
    intro i
    by_cases a : i = 12
    · rw [a, xz, z12_norm]
    rw [xc a]; exact H.sph _
  have tab : ∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11 := by
    intro i m
    by_cases a : i = 12
    · rw [a, xz]; exact z12_tab m
    have := H.tab (pos i) m
    rw [lab_pos i a] at this
    rw [xc a]; exact this
  refine ⟨c, X, H.lo, H.hi, sph, tab, fun i j h => ?_, fun i j ij h _ => ?_⟩
  · obtain ⟨a, b, k⟩ := con_core i j h
    rw [xc a, xc b]; exact H.con _ _ k
  · by_cases f : i = 12 ∨ j = 12
    · have p := (abs_le.mp (prod_near sph tab i j)).2
      have t : (tp table i j : ℝ) ≤ 664545 * 10 ^ 18 := by exact_mod_cast sep_free i j ij f
      have l := H.lo
      norm_num at p l t ⊢
      linarith
    · push Not at f
      obtain ⟨lt, k⟩ := sep_core i j ⟨ij, h, f⟩
      rw [xc f.1, xc f.2]; exact H.sep _ _ lt k (by simp)

variable {c : ℝ} {X : Fin 19 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.ncard (H : IsX c X) : {p : Fin 19 × Fin 19 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 34 := IsRef.card H id (by decide) (by decide +kernel)
theorem no_contact : ∀ i : Fin 19, ¬ IsRef.In contacts 12 i := by decide
theorem IsX.free (H : IsX c X) : ∀ i, i ≠ 12 → ⟪X 12, X i⟫ < c :=
  fun i h => lt_of_le_of_ne (H.pair h.symm (by simp [IsRef.In])).1 fun e => no_contact i ((H.pair h.symm (by simp [IsRef.In])).2.mp e)

/-- the configurations of the theorem have inner products at most `c` -/
theorem IsX.fill (H : IsX c X) {y : V} (h1 : ‖y‖ = 1) (a : ∀ i, i ≠ 12 → ⟪y, X i⟫ ≤ c) : Sep c (fill X y) := by
  refine ⟨fun i => ?_, fun i j ij => ?_⟩
  · unfold N19.fill; split_ifs
    · exact h1
    · exact H.sph i
  · unfold N19.fill
    split_ifs with a1 a2 a3
    · exact absurd (a1.trans a2.symm) ij
    · exact a j a2
    · rw [real_inner_comm]; exact a i a1
    · exact H.sepc.2 i j ij

/-- The theorem follows from the uniqueness of the core: a configuration `Y` with inner products at most `c` agrees with `X` on the core, after an
isometry and a numbering. -/
theorem tammes19_of_unique (u : ∀ (c : ℝ) (X : Fin 19 → V), IsX c X → ∀ Y : Fin 19 → V, Sep c Y →
    ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 19)), ∀ i, i ≠ 12 → R (Y (σ i)) = X i) : Tammes19 := by
  obtain ⟨c, X, H⟩ := exists_X
  refine ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.ncard, H.free, fun Y => ⟨fun s => ?_, ?_⟩⟩
  · obtain ⟨R, σ, e⟩ := u c X H Y s
    have p {i j : Fin 19} (ij : i ≠ j) : ⟪R (Y (σ i)), R (Y (σ j))⟫ ≤ c := by
      rw [LinearIsometryEquiv.inner_map_map]; exact s.2 _ _ (σ.injective.ne ij)
    refine ⟨R (Y (σ 12)), by rw [LinearIsometryEquiv.norm_map]; exact s.1 _, fun i a => ?_, R.symm, σ.symm, fun i => ?_⟩
    · rw [← e i a]; exact p (Ne.symm a)
    · have : N19.fill X (R (Y (σ 12))) (σ.symm i) = R (Y i) := by
        unfold N19.fill
        split_ifs with a
        · rw [← a, Equiv.apply_symm_apply]
        · rw [← e _ a, Equiv.apply_symm_apply]
      rw [this, LinearIsometryEquiv.symm_apply_apply]
  · rintro ⟨y, h1, a, cg⟩
    exact Angles.Sep.congruent (H.fill h1 a) cg

end N19
#print axioms N19.tammes19_of_unique
