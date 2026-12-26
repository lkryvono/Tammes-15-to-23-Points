import Tammes.LocSeven
import N23.LocK
import N23.LocKB
import N23.Hole0
import N23.Holem1
import N23.Holem2
import N23.Holem3
import N23.Holef16
import N23.Holef79
import N23.Holef160
import N23.Holef188
import N23.Holef123
import N23.Main

/-! # 23 points: local uniqueness of the core, for all nine triangulations of the reference

The reference has 23 points; the point 20 is free, and several quadrilaterals of the other 22 points are nearly plane, so that configurations near the reference have one of
several triangulations. All of them are compared with ONE triangulation of the core. `edgesOf`, `facesOf`: edges and faces that a triangulation shares with it; the products on the
other edges are determined first (`Tammes/LocHoles.lean`). Certificates: `LocData` (neighbourhood `21/100000`), `LocDataB` (`113/1000000`, one more edge of the larger size).
(worker D, written by work/d/mk23.py) -/

namespace N23
open Tammes Tammes.Loc.K
open scoped RealInnerProductSpace

/-- the points of the core -/
def clab : Fin 22 → Fin 23 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22]
def fin2 (L : List (ℕ × ℕ)) : List (Fin 22 × Fin 22) := L.filterMap fun e => if h : e.1 < 22 ∧ e.2 < 22 then some (⟨e.1, h.1⟩, ⟨e.2, h.2⟩) else none
def fin3 (L : List (ℕ × ℕ × ℕ)) : List (Triple 22) :=
  L.filterMap fun e => if h : e.1 < 22 ∧ e.2.1 < 22 ∧ e.2.2 < 22 then some (⟨e.1, h.1⟩, ⟨e.2.1, h.2.1⟩, ⟨e.2.2, h.2.2⟩) else none
/-- edges and faces of a triangulation of the 23 points that belong to the triangulation of the core -/
def edgesOf (H : Holes) : List (Fin 23 × Fin 23) := (fin2 H.E0).map fun e => (clab e.1, clab e.2)
def facesOf (H : Holes) : List (Triple 23) := (fin3 H.M0).map fun f => (clab f.1, clab f.2.1, clab f.2.2)

theorem clab_surj : ∀ i : Fin 23, i ≠ 20 → ∃ j, clab j = i := by decide +kernel
theorem clab_inj : ∀ i j : Fin 22, i ≠ j → clab i ≠ clab j := by decide +kernel

section
theorem locA_con : ∀ i j : Fin 22, ((i : ℕ), (j : ℕ)) ∈ LocData.inst.C →
    (((clab i : ℕ), (clab j : ℕ)) ∈ contacts ∨ ((clab j : ℕ), (clab i : ℕ)) ∈ contacts) ∧ i ≠ j := by decide +kernel
/-- **local uniqueness for the triangulation of `H`**, neighbourhood `21 / 100000` -/
theorem locA_unique (H : Holes) (h : LocData.inst.holesOk H = true) (e1 : ((fin2 H.E0).map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = H.E0)
    (e2 : ((fin3 H.M0).map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = H.M0) (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) (Y : Fin 23 → V) (hY : Sep c Y)
    (near : Near (edgesOf H) (facesOf H) prod (21 / 100000) Y) : ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 20 → R (Y i) = X i := by
  have sz : ∀ x y, LocData.inst.p ≤ LocData.inst.size x y := fun x y => by
    unfold Inst.size
    split
    · decide
    · exact le_rfl
  obtain ⟨R, h⟩ := LocData.inst.unique_part7 H LocData.loc1 LocData.loc2 LocData.loc3 h hX clab clab_inj (by decide +kernel) locA_con
    (M := fin3 LocData.inst.M) (by decide +kernel) (E0 := fin2 H.E0) e1 (fun e _ => sz _ _) (M0 := fin3 H.M0) e2
    (E' := edgesOf H) (fun e he => List.mem_map.mpr ⟨e, he, rfl⟩) (M' := facesOf H) (fun f hf => List.mem_map.mpr ⟨f, hf, rfl⟩) (by norm_num [LocData.inst]) hY near
  refine ⟨R.symm, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := clab_surj i hi
  rw [h j, R.symm_apply_apply]
end

section
theorem locB_con : ∀ i j : Fin 22, ((i : ℕ), (j : ℕ)) ∈ LocDataB.inst.C →
    (((clab i : ℕ), (clab j : ℕ)) ∈ contacts ∨ ((clab j : ℕ), (clab i : ℕ)) ∈ contacts) ∧ i ≠ j := by decide +kernel
/-- **local uniqueness for the triangulation of `H`**, neighbourhood `113 / 1000000` -/
theorem locB_unique (H : Holes) (h : LocDataB.inst.holesOk H = true) (e1 : ((fin2 H.E0).map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = H.E0)
    (e2 : ((fin3 H.M0).map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = H.M0) (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) (Y : Fin 23 → V) (hY : Sep c Y)
    (near : Near (edgesOf H) (facesOf H) prod (113 / 1000000) Y) : ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 20 → R (Y i) = X i := by
  have sz : ∀ x y, LocDataB.inst.p ≤ LocDataB.inst.size x y := fun x y => by
    unfold Inst.size
    split
    · decide
    · exact le_rfl
  obtain ⟨R, h⟩ := LocDataB.inst.unique_part7 H LocDataB.loc1 LocDataB.loc2 LocDataB.loc3 h hX clab clab_inj (by decide +kernel) locB_con
    (M := fin3 LocDataB.inst.M) (by decide +kernel) (E0 := fin2 H.E0) e1 (fun e _ => sz _ _) (M0 := fin3 H.M0) e2
    (E' := edgesOf H) (fun e he => List.mem_map.mpr ⟨e, he, rfl⟩) (M' := facesOf H) (fun f hf => List.mem_map.mpr ⟨f, hf, rfl⟩) (by norm_num [LocDataB.inst]) hY near
  refine ⟨R.symm, fun i hi => ?_⟩
  obtain ⟨j, rfl⟩ := clab_surj i hi
  rw [h j, R.symm_apply_apply]
end

/-- 23, the hull of the reference (N23.faces) -/
theorem Hole0.unique (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) (Y : Fin 23 → V) (hY : Sep c Y) (near : Near (edgesOf Hole0.holes) (facesOf Hole0.holes) prod (21 / 100000) Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 20 → R (Y i) = X i := locA_unique Hole0.holes Hole0.ok (by decide +kernel) (by decide +kernel) c X hX Y hY near

/-- M1 -/
theorem Holem1.unique (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) (Y : Fin 23 → V) (hY : Sep c Y) (near : Near (edgesOf Holem1.holes) (facesOf Holem1.holes) prod (21 / 100000) Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 20 → R (Y i) = X i := locA_unique Holem1.holes Holem1.ok (by decide +kernel) (by decide +kernel) c X hX Y hY near

/-- M2 -/
theorem Holem2.unique (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) (Y : Fin 23 → V) (hY : Sep c Y) (near : Near (edgesOf Holem2.holes) (facesOf Holem2.holes) prod (21 / 100000) Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 20 → R (Y i) = X i := locA_unique Holem2.holes Holem2.ok (by decide +kernel) (by decide +kernel) c X hX Y hY near

/-- M3 -/
theorem Holem3.unique (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) (Y : Fin 23 → V) (hY : Sep c Y) (near : Near (edgesOf Holem3.holes) (facesOf Holem3.holes) prod (21 / 100000) Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 20 → R (Y i) = X i := locA_unique Holem3.holes Holem3.ok (by decide +kernel) (by decide +kernel) c X hX Y hY near

/-- map 16 -/
theorem Holef16.unique (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) (Y : Fin 23 → V) (hY : Sep c Y) (near : Near (edgesOf Holef16.holes) (facesOf Holef16.holes) prod (21 / 100000) Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 20 → R (Y i) = X i := locA_unique Holef16.holes Holef16.ok (by decide +kernel) (by decide +kernel) c X hX Y hY near

/-- map 79 -/
theorem Holef79.unique (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) (Y : Fin 23 → V) (hY : Sep c Y) (near : Near (edgesOf Holef79.holes) (facesOf Holef79.holes) prod (21 / 100000) Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 20 → R (Y i) = X i := locA_unique Holef79.holes Holef79.ok (by decide +kernel) (by decide +kernel) c X hX Y hY near

/-- map 160 -/
theorem Holef160.unique (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) (Y : Fin 23 → V) (hY : Sep c Y) (near : Near (edgesOf Holef160.holes) (facesOf Holef160.holes) prod (21 / 100000) Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 20 → R (Y i) = X i := locA_unique Holef160.holes Holef160.ok (by decide +kernel) (by decide +kernel) c X hX Y hY near

/-- map 188 -/
theorem Holef188.unique (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) (Y : Fin 23 → V) (hY : Sep c Y) (near : Near (edgesOf Holef188.holes) (facesOf Holef188.holes) prod (21 / 100000) Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 20 → R (Y i) = X i := locA_unique Holef188.holes Holef188.ok (by decide +kernel) (by decide +kernel) c X hX Y hY near

/-- map 123 -/
theorem Holef123.unique (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) (Y : Fin 23 → V) (hY : Sep c Y) (near : Near (edgesOf Holef123.holes) (facesOf Holef123.holes) prod (113 / 1000000) Y) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ i, i ≠ 20 → R (Y i) = X i := locB_unique Holef123.holes Holef123.ok (by decide +kernel) (by decide +kernel) c X hX Y hY near

end N23
#print axioms N23.Hole0.unique
#print axioms N23.Holef123.unique
