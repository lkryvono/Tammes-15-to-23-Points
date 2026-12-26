import N23.Final
import N23.COut
import N23.CE
import N23.KB0
import N23.KB1670
import N23.KB2843
import N23.KB2856
import N23.KB2882
import N23.KB3901
import N23.KB3912
import N23.KB405
import N23.KB435
import N23.KB480
import N23.KG1
import N23.KG2
import N23.Lf0E
import N23.Lff10E
import N23.Lff16E
import N23.Lfm3E
import N23.Lff79E
import N23.Lff123E
import N23.Lfm1E
import N23.Lff135E
import N23.Lff160E
import N23.Lff175E
import N23.Lfm2E
import N23.Lff188E

/-! # 23 points: all triangulations of the search end at the reference (worker E, written by a script in work/notes/e.md)

Map 0 and the maps `refs`: the tree of boxes ends in boxes of worker D (N23/Lf*E.lean), all others are impossible (N23/COut.lean). -/

noncomputable section
namespace N23
open Tammes Tammes.CertK Tammes.Gen

theorem same_hull {k F : ℕ} (hF : F = hcode 23 HH k) : Same (mapOf 23 (hullAt (24 * fc 23) HH k)) (triples 23 F) := by
  have e : F = conv (fc 23) (hullAt (24 * fc 23) HH k) := hF
  rw [e, triples_conv]; exact Same.refl _
theorem le_chi {c : ℝ} {X : Fin 23 → V} (hX : IsX c X) : c ≤ 722846984868500 / 1000000000000000 := by
  have h := hX.hi
  norm_num at h ⊢; linarith
theorem end0 (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) : SEnd c0 c (mapOf 23 (hullAt (24 * fc 23) HH 0)) (Core X) :=
  Lf0.end_of (F := K0.F) (by decide +kernel) (same_hull K0.code) K0.root into0 (by decide +kernel) (le_chi hX) hX
theorem end405 (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) : SEnd c0 c (mapOf 23 (hullAt (24 * fc 23) HH 405)) (Core X) :=
  Lff10.end_of (F := K405.F) (by decide +kernel) (same_hull K405.code) K405.root into405 (by decide +kernel) (le_chi hX)
theorem end435 (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) : SEnd c0 c (mapOf 23 (hullAt (24 * fc 23) HH 435)) (Core X) :=
  Lff16.end_of (F := K435.F) (by decide +kernel) (same_hull K435.code) K435.root into435 (by decide +kernel) (le_chi hX) hX
theorem end480 (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) : SEnd c0 c (mapOf 23 (hullAt (24 * fc 23) HH 480)) (Core X) :=
  Lfm3.end_of (F := K480.F) (by decide +kernel) (same_hull K480.code) K480.root into480 (by decide +kernel) (le_chi hX) hX
theorem end1670 (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) : SEnd c0 c (mapOf 23 (hullAt (24 * fc 23) HH 1670)) (Core X) :=
  Lff79.end_of (F := K1670.F) (by decide +kernel) (same_hull K1670.code) K1670.root into1670 (by decide +kernel) (le_chi hX) hX
theorem end2843 (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) : SEnd c0 c (mapOf 23 (hullAt (24 * fc 23) HH 2843)) (Core X) :=
  Lff123.end_of (F := K2843.F) (by decide +kernel) (same_hull K2843.code) K2843.root into2843 (by decide +kernel) (le_chi hX) hX
theorem end2856 (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) : SEnd c0 c (mapOf 23 (hullAt (24 * fc 23) HH 2856)) (Core X) :=
  Lfm1.end_of (F := K2856.F) (by decide +kernel) (same_hull K2856.code) K2856.root into2856 (by decide +kernel) (le_chi hX) hX
theorem end2882 (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) : SEnd c0 c (mapOf 23 (hullAt (24 * fc 23) HH 2882)) (Core X) :=
  Lff135.end_of (F := K2882.F) (by decide +kernel) (same_hull K2882.code) K2882.root into2882 (by decide +kernel) (le_chi hX)
theorem end3434 (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) : SEnd c0 c (mapOf 23 (hullAt (24 * fc 23) HH 3434)) (Core X) :=
  Lff160.end_of (F := K3434.F) (by decide +kernel) (same_hull K3434.code) K3434.root into3434 (by decide +kernel) (le_chi hX) hX
theorem end3901 (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) : SEnd c0 c (mapOf 23 (hullAt (24 * fc 23) HH 3901)) (Core X) :=
  Lff175.end_of (F := K3901.F) (by decide +kernel) (same_hull K3901.code) K3901.root into3901 (by decide +kernel) (le_chi hX)
theorem end3912 (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) : SEnd c0 c (mapOf 23 (hullAt (24 * fc 23) HH 3912)) (Core X) :=
  Lfm2.end_of (F := K3912.F) (by decide +kernel) (same_hull K3912.code) K3912.root into3912 (by decide +kernel) (le_chi hX) hX
theorem end4109 (c : ℝ) (X : Fin 23 → V) (hX : IsX c X) : SEnd c0 c (mapOf 23 (hullAt (24 * fc 23) HH 4109)) (Core X) :=
  Lff188.end_of (F := K4109.F) (by decide +kernel) (same_hull K4109.code) K4109.root into4109 (by decide +kernel) (le_chi hX) hX

theorem ends : Ends (faces :: left) := fun c X hX M hM => by
  rw [← all_maps] at hM
  obtain ⟨k, hk, rfl⟩ := mem_mapsFrom.mp hM
  rw [Nat.zero_add]
  by_cases h0 : k = 0
  · subst h0; exact end0 c X hX
  by_cases hr : k ∈ refs
  · simp only [refs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [end405 c X hX, end435 c X hX, end480 c X hX, end1670 c X hX, end2843 c X hX, end2856 c X hX, end2882 c X hX, end3434 c X hX, end3901 c X hX, end3912 c X hX, end4109 c X hX]
  · exact (out (Nat.pos_of_ne_zero h0) hk hr).toEnd hX.le
theorem ends8 : Ends left8 := .of_out outE

end N23
end
#print axioms N23.ends
#print axioms N23.ends8
