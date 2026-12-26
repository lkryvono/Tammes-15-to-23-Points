import Tammes.LocHoles
import N19.LocK
import N19.Main

/-! # 19 points: local uniqueness of the core

A configuration with inner products at most `c` whose inner products on `edges` differ by at most `67 / 10000` from those of the reference (and with the same orientation of
the `faces2`) agrees with the reference, up to an orthogonal map, on all points except the free one, 12. This is the field `unique` of `Rest19`. The triangulation of
the core has edges that are not in the hull of all points; their products are determined first (`Tammes/LocHoles.lean`). -/

namespace N19
open Tammes
open scoped RealInnerProductSpace

/-- the points of the core -/
def clab : Fin 18 → Fin 19 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18]
/-- edges and faces of the triangulation of the core that belong to the hull of all points -/
def E0 : List (Fin 18 × Fin 18) := (LocData.holes.E0).filterMap fun e => if h : e.1 < 18 ∧ e.2 < 18 then some (⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none
def fin3 (L : List (ℕ × ℕ × ℕ)) : List (Triple 18) :=
  L.filterMap fun e => if h : e.1 < 18 ∧ e.2.1 < 18 ∧ e.2.2 < 18 then some (⟨e.1, h.1⟩, ⟨e.2.1, h.2.1⟩, ⟨e.2.2, h.2.2⟩) else none

theorem clab_surj : ∀ i : Fin 19, i ≠ 12 → ∃ j, clab j = i := by decide +kernel
theorem clab_inj : ∀ i j : Fin 18, i ≠ j → clab i ≠ clab j := by decide +kernel
theorem clab_table : ∀ (i : Fin 18) (m : Fin 3), table (clab i) m = Loc.K.co LocData.inst.T i m := by decide +kernel
theorem clab_con : ∀ i j : Fin 18, ((i : ℕ), (j : ℕ)) ∈ LocData.inst.C →
    (((clab i : ℕ), (clab j : ℕ)) ∈ contacts ∨ ((clab j : ℕ), (clab i : ℕ)) ∈ contacts) ∧ i ≠ j := by decide +kernel
theorem clab_size : ∀ e ∈ E0, LocData.inst.size e.1 e.2 = LocData.inst.p := by
  have h : ∀ e ∈ E0, Loc.K.has e.1 e.2 LocData.inst.Dg = false := by decide +kernel
  intro e he; unfold Loc.K.Inst.size; rw [h e he]
theorem clab_edges : ∀ e ∈ E0, (clab e.1, clab e.2) ∈ edges := by decide +kernel
theorem clab_faces : ∀ f ∈ fin3 LocData.holes.M0, (clab f.1, clab f.2.1, clab f.2.2) ∈ faces2 := fun f hf => by
  have h : ((fin3 LocData.holes.M0).all fun f => faces2.elem (clab f.1, clab f.2.1, clab f.2.2)) = true := by decide +kernel
  exact List.elem_iff.mp (List.all_eq_true.mp h f hf)

theorem local_unique (c : ℝ) (X : Fin 19 → V) (H : IsX c X) (Y : Fin 19 → V) (hY : Sep c Y) (near : Near edges faces2 prod (67 / 10000) Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 12 → R (Y i) = X i := by
  obtain ⟨R, h⟩ := LocData.inst.unique_part LocData.holes loc1 loc2 loc3 loc4 H clab clab_inj clab_table clab_con
    (M := fin3 LocData.inst.M) (by decide +kernel) (E0 := E0) (by decide +kernel) clab_size (M0 := fin3 LocData.holes.M0) (by decide +kernel)
    (E' := edges) clab_edges (M' := faces2) clab_faces (by norm_num [LocData.inst]) hY near
  refine ⟨R.symm, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := clab_surj i hi
  rw [h j, R.symm_apply_apply]

end N19
#print axioms N19.local_unique
