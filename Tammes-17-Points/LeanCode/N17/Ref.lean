import Tammes.RefCase
import N17.RefData
import N17.Statement

/-! # 17 points: the reference configuration exists

Everything in `Tammes17` except the uniqueness. -/

namespace N17
open Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 34 contacts `refData.K`, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 17 → V) : Prop := IsRef table refData.K [] 628094415069992 628094415070052 c X

theorem table_eq : ∀ (i : Fin 17) (m : Fin 3), table i m = at2 refData.T i m := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 17 → V), IsX c X := refData.exists_ref refData_ok (N := 17) rfl table_eq

variable {c : ℝ} {X : Fin 17 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.contacts (H : IsX c X) : {p : Fin 17 × Fin 17 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 34 :=
  IsRef.card H id (by decide) (by decide +kernel)

/-- the theorem follows from the uniqueness -/
theorem tammes17_of_unique (u : ∀ (c : ℝ) (X : Fin 17 → V), IsX c X → ∀ Y : Fin 17 → V, Sep c Y → Congruent Y X) : Tammes17 := by
  obtain ⟨c, X, H⟩ := exists_X
  exact ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.contacts, u c X H⟩

end N17
#print axioms N17.tammes17_of_unique
