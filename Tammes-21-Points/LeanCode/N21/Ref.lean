import Tammes.RefCase
import N21.RefData
import N21.Statement

/-! # 21 points: the reference configuration exists

Everything in `Tammes21` except the uniqueness. -/

namespace N21
open Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 40 contacts `refData.K`, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 21 → V) : Prop := IsRef table refData.K [] 699498431066277 699498431066477 c X

theorem table_eq : ∀ (i : Fin 21) (m : Fin 3), table i m = at2 refData.T i m := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 21 → V), IsX c X := refData.exists_ref refData_ok (N := 21) rfl table_eq

variable {c : ℝ} {X : Fin 21 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.contacts (H : IsX c X) : {p : Fin 21 × Fin 21 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 40 :=
  IsRef.card H id (by decide) (by decide +kernel)

/-- the theorem follows from the uniqueness -/
theorem tammes21_of_unique (u : ∀ (c : ℝ) (X : Fin 21 → V), IsX c X → ∀ Y : Fin 21 → V, Sep c Y → Congruent Y X) : Tammes21 := by
  obtain ⟨c, X, H⟩ := exists_X
  exact ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.contacts, u c X H⟩

end N21
#print axioms N21.tammes21_of_unique
