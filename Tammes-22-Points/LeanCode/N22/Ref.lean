import Tammes.RefCase
import N22.RefData
import N22.Statement

/-! # 22 points: the reference configuration exists

Everything in `Tammes22` except the uniqueness. -/

namespace N22
open Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 42 contacts `refData.K`, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 22 → V) : Prop := IsRef table refData.K [] 710306258579590 710306258579791 c X

theorem table_eq : ∀ (i : Fin 22) (m : Fin 3), table i m = at2 refData.T i m := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 22 → V), IsX c X := refData.exists_ref refData_ok (N := 22) rfl table_eq

variable {c : ℝ} {X : Fin 22 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.contacts (H : IsX c X) : {p : Fin 22 × Fin 22 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 42 :=
  IsRef.card H id (by decide) (by decide +kernel)

/-- the theorem follows from the uniqueness -/
theorem tammes22_of_unique (u : ∀ (c : ℝ) (X : Fin 22 → V), IsX c X → ∀ Y : Fin 22 → V, Sep c Y → Congruent Y X) : Tammes22 := by
  obtain ⟨c, X, H⟩ := exists_X
  exact ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.contacts, u c X H⟩

end N22
#print axioms N22.tammes22_of_unique
