import Tammes.LocHoles
import N20.LocK
import N20.Main

/-! # 20 points: local uniqueness of the core

A configuration with inner products at most `c` whose inner products on the 42 `edges` of the core differ by at most `111/10000` from those of the reference (and with
the same orientation of the 36 faces) agrees with the reference, up to an orthogonal map, on all points except the two free ones, 5 and 12. This is the field `unique`
of `Rest20`. The hull of the core has 6 further edges, the diagonals of the two hexagons around the free points; their products are determined first. -/

namespace N20
open Tammes
open scoped RealInnerProductSpace

/-- edges and faces of the core that belong to the hull of all points -/
def E0 : List (Fin 18 × Fin 18) := (LocData.holes.E0).filterMap fun e => if h : e.1 < 18 ∧ e.2 < 18 then some (⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none
def fin3 (L : List (ℕ × ℕ × ℕ)) : List (Triple 18) :=
  L.filterMap fun e => if h : e.1 < 18 ∧ e.2.1 < 18 ∧ e.2.2 < 18 then some (⟨e.1, h.1⟩, ⟨e.2.1, h.2.1⟩, ⟨e.2.2, h.2.2⟩) else none

theorem lab_surj : ∀ i : Fin 20, i ≠ 5 → i ≠ 12 → ∃ j, lab j = i := by decide

theorem lab_inj : ∀ i j : Fin 18, i ≠ j → lab i ≠ lab j := by decide +kernel
theorem lab_table : ∀ (i : Fin 18) (m : Fin 3), table (lab i) m = Loc.K.co LocData.inst.T i m := by decide +kernel
theorem lab_con : ∀ i j : Fin 18, ((i : ℕ), (j : ℕ)) ∈ LocData.inst.C →
    (((lab i : ℕ), (lab j : ℕ)) ∈ contacts ∨ ((lab j : ℕ), (lab i : ℕ)) ∈ contacts) ∧ i ≠ j := by decide +kernel
theorem lab_size : ∀ e ∈ E0, LocData.inst.size e.1 e.2 = LocData.inst.p := by
  have h : ∀ e ∈ E0, Loc.K.has e.1 e.2 LocData.inst.Dg = false := by decide +kernel
  intro e he; unfold Loc.K.Inst.size; rw [h e he]
theorem lab_edges : ∀ e ∈ E0, (lab e.1, lab e.2) ∈ edges := by decide +kernel
def core3 (f : Triple 20) : Bool := f.1 != 5 && f.1 != 12 && f.2.1 != 5 && f.2.1 != 12 && f.2.2 != 5 && f.2.2 != 12
theorem lab_filter : (fin3 LocData.holes.M0).map (fun f => (lab f.1, lab f.2.1, lab f.2.2)) = faces.filter core3 := by decide +kernel
theorem lab_faces : ∀ f ∈ fin3 LocData.holes.M0, (lab f.1, lab f.2.1, lab f.2.2) ∈ faces := fun f hf =>
  (List.mem_filter.mp (lab_filter ▸ List.mem_map.mpr ⟨f, hf, rfl⟩ : (lab f.1, lab f.2.1, lab f.2.2) ∈ faces.filter core3)).1

theorem local_unique (c : ℝ) (X : Fin 20 → V) (H : IsX c X) (Y : Fin 20 → V) (hY : Sep c Y) (near : Near edges faces prod (111 / 10000) Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 5 → i ≠ 12 → R (Y i) = X i := by
  obtain ⟨R, h⟩ := LocData.inst.unique_part LocData.holes loc1 loc2 loc3 loc4 H lab lab_inj lab_table lab_con
    (M := fin3 LocData.inst.M) (by decide +kernel) (E0 := E0) (by decide +kernel) lab_size (M0 := fin3 LocData.holes.M0) (by decide +kernel)
    (E' := edges) lab_edges (M' := faces) lab_faces (by norm_num [LocData.inst]) hY near
  refine ⟨R.symm, fun i h5 h12 => ?_⟩
  obtain ⟨j, rfl⟩ := lab_surj i h5 h12
  rw [h j, R.symm_apply_apply]

end N20
#print axioms N20.local_unique
