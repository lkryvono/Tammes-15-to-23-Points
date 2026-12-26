import Tammes.RefCase
import N16.RefData
import N16.Statement

/-! # 16 points: the reference configuration exists

Everything in `Tammes16` except the uniqueness. -/

namespace N16
open Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 32 contacts `refData.K`, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 16 → V) : Prop := IsRef table refData.K [] 612294616482666 612294616482727 c X

theorem table_eq : ∀ (i : Fin 16) (m : Fin 3), table i m = at2 refData.T i m := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 16 → V), IsX c X := refData.exists_ref refData_ok (N := 16) rfl table_eq

variable {c : ℝ} {X : Fin 16 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.contacts (H : IsX c X) : {p : Fin 16 × Fin 16 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 32 :=
  IsRef.card H id (by decide) (by decide +kernel)

/-- the theorem follows from the uniqueness -/
theorem tammes16_of_unique (u : ∀ (c : ℝ) (X : Fin 16 → V), IsX c X → ∀ Y : Fin 16 → V, Sep c Y → Congruent Y X) : Tammes16 := by
  obtain ⟨c, X, H⟩ := exists_X
  exact ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.contacts, u c X H⟩

end N16
#print axioms N16.tammes16_of_unique
