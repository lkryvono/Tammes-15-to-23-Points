import Tammes.LocUnique
import N17.LocK
import N17.Main
import N17.Ref

/-! # 17 points: existence and local uniqueness

`local_unique`: a configuration with inner products at most `c` whose inner products on the 45 edges of the hull differ by at most `1/50` from those of the reference
(and with the same orientation of the 30 faces) is congruent to the reference. `ends`: the field of `Rest17`. -/

namespace N17
open Tammes Tammes.Loc.K Tammes.RefK
open scoped RealInnerProductSpace

variable {c : ℝ} {X : Fin 17 → V}

theorem loc_table : ∀ (i : Fin 17) (m : Fin 3), table i m = co LocData.inst.T i m := by decide +kernel
theorem loc_con : ∀ i j : Fin 17, ((i : ℕ), (j : ℕ)) ∈ LocData.inst.C → ((i : ℕ), (j : ℕ)) ∈ refData.K ∧ i ≠ j := by decide +kernel

theorem prod_gr (i j : Fin 17) : prod i j = (gr LocData.inst.T i j : ℝ) / 10 ^ 24 := by
  unfold prod gr
  rw [loc_table, loc_table, loc_table, loc_table, loc_table, loc_table]; rfl

theorem IsX.near (H : IsX c X) : NearT LocData.inst.T X := fun i m => by
  have h := H.tab i m
  rw [loc_table] at h
  exact h.le

theorem local_unique (H : IsX c X) : SUnique c X edges faces prod (1 / 50) :=
  LocData.inst.unique loc1 loc2 loc3 rfl (by decide +kernel) (by decide +kernel) prod_gr (by norm_num [LocData.inst]) H.sph
    H.near fun i j h => ⟨H.con i j (loc_con i j h).1, (loc_con i j h).2⟩

theorem IsX.ref (H : IsX c X) : Ref c X := ⟨by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.contacts⟩

theorem ends : ∃ (c : ℝ) (X : Fin 17 → V), Ref c X ∧ SUnique c X edges faces prod (1 / 50) := by
  obtain ⟨c, X, H⟩ := exists_X
  exact ⟨c, X, H.ref, local_unique H⟩

end N17

#print axioms N17.ends
