import Tammes.RefCase
import N18.RefData
import N18.Statement

/-! # 18 points: the reference configuration exists

Everything in `Tammes18` except the uniqueness. -/

namespace N18
open Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 34 contacts `refData.K`, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 18 → V) : Prop := IsRef table refData.K [] 648695832223016 648695832223217 c X

theorem table_eq : ∀ (i : Fin 18) (m : Fin 3), table i m = at2 refData.T i m := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 18 → V), IsX c X := refData.exists_ref refData_ok (N := 18) rfl table_eq

variable {c : ℝ} {X : Fin 18 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.contacts (H : IsX c X) : {p : Fin 18 × Fin 18 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 34 :=
  IsRef.card H id (by decide) (by decide +kernel)

/-- the theorem follows from the uniqueness -/
theorem tammes18_of_unique (u : ∀ (c : ℝ) (X : Fin 18 → V), IsX c X → ∀ Y : Fin 18 → V, Sep c Y → Congruent Y X) : Tammes18 := by
  obtain ⟨c, X, H⟩ := exists_X
  exact ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.contacts, u c X H⟩

end N18
#print axioms N18.tammes18_of_unique
