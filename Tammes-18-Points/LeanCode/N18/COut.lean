import Tammes.CertSplit
import N18.Main
import N18.C16
import N18.PT32
import N18.PT64
import N18.CS32
import N18.CB27p0
import N18.CB28p0
import N18.CB276p0
import N18.CB1074p0
import N18.CB1626p0
import N18.CB1072p0
import N18.CB1073p0
import N18.CB1609p0
import N18.CB1625p0

/-! # The end of the certificates for 18 points (worker F, written by work/F/lp/case.py)

`out`: all triangulations of `N18.left` are excluded. `near`: the triangulation `N18.faces` leads to the neighbourhood of the reference. Chains by worker E's `run_sound`, case distinctions by `split_sound`, ends by worker A. -/

noncomputable section
namespace N18
open Tammes Tammes.CertK Tammes.Gen

theorem one32 {F : ℕ} : ∀ C Z, oneB PT32.T PT32.D 18 F C Z = true → ∀ Y s, Sep c0 Y → ¬ Rz c0 (triples 18 F) Z Y s := fun _ _ h Y s sep => oneB_sound PT32.tabs c0_lt h Y s sep
theorem one64 {F : ℕ} : ∀ C Z, oneB PT64.T PT64.D 18 F C Z = true → ∀ Y s, Sep c0 Y → ¬ Rz c0 (triples 18 F) Z Y s := fun _ _ h Y s sep => oneB_sound PT64.tabs c0_lt h Y s sep

theorem sing32 {k : ℕ} (h : k ∈ CS32.L.map Prod.fst) : SOut c0 (mapOf 18 (hullAt (24 * fc 18) HH k)) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact allH_sound c0_lt (T32.cov.grid (by norm_num)) PT32.tabs.sl PT32.tabs.t CS32.acc p hp

theorem d27_0 : Dead c0 (triples 18 M27.F) M27.X0 := Dead.of_chain (one32 _ _ M27.fin0 : Dead c0 (triples 18 M27.F) M27.X1)
    (chain_of_run one32 M27.auts M27.s0 : Chain c0 (triples 18 M27.F) M27.X0 M27.X1)
theorem out27 : SOut c0 (mapOf 18 (hullAt (24 * fc 18) HH 27)) := out_of_dead_hull c0_lt M27.root M27.code d27_0

theorem d28_0 : Dead c0 (triples 18 M28.F) M28.X0 := Dead.of_chain (one32 _ _ M28.fin0 : Dead c0 (triples 18 M28.F) M28.X1)
    (chain_of_run one32 M28.auts M28.s0 : Chain c0 (triples 18 M28.F) M28.X0 M28.X1)
theorem out28 : SOut c0 (mapOf 18 (hullAt (24 * fc 18) HH 28)) := out_of_dead_hull c0_lt M28.root M28.code d28_0

theorem d276_0 : Dead c0 (triples 18 M276.F) M276.X0 := Dead.of_chain (one32 _ _ M276.fin0 : Dead c0 (triples 18 M276.F) M276.X1)
    (chain_of_run one32 M276.auts M276.s0 : Chain c0 (triples 18 M276.F) M276.X0 M276.X1)
theorem out276 : SOut c0 (mapOf 18 (hullAt (24 * fc 18) HH 276)) := out_of_dead_hull c0_lt M276.root M276.code d276_0

theorem d1074_0 : Dead c0 (triples 18 M1074.F) M1074.X0 := Dead.of_chain (one32 _ _ M1074.fin0 : Dead c0 (triples 18 M1074.F) M1074.X1)
    (chain_of_run one32 M1074.auts M1074.s0 : Chain c0 (triples 18 M1074.F) M1074.X0 M1074.X1)
theorem out1074 : SOut c0 (mapOf 18 (hullAt (24 * fc 18) HH 1074)) := out_of_dead_hull c0_lt M1074.root M1074.code d1074_0

theorem d1626_0 : Dead c0 (triples 18 M1626.F) M1626.X0 := Dead.of_chain (one32 _ _ M1626.fin0 : Dead c0 (triples 18 M1626.F) M1626.X1)
    (chain_of_run one32 M1626.auts M1626.s0 : Chain c0 (triples 18 M1626.F) M1626.X0 M1626.X1)
theorem out1626 : SOut c0 (mapOf 18 (hullAt (24 * fc 18) HH 1626)) := out_of_dead_hull c0_lt M1626.root M1626.code d1626_0

theorem d1072_0 : Dead c0 (triples 18 M1072.F) M1072.X0 := Dead.of_chain (one64 _ _ M1072.fin0 : Dead c0 (triples 18 M1072.F) M1072.X3)
    (((chain_of_run one64 M1072.auts M1072.s0 : Chain c0 (triples 18 M1072.F) M1072.X0 M1072.X1).trans
    (chain_of_run one64 M1072.auts M1072.s1 : Chain c0 (triples 18 M1072.F) M1072.X1 M1072.X2)).trans
    (chain_of_run one64 M1072.auts M1072.s2 : Chain c0 (triples 18 M1072.F) M1072.X2 M1072.X3))
theorem out1072 : SOut c0 (mapOf 18 (hullAt (24 * fc 18) HH 1072)) := out_of_dead_hull c0_lt M1072.root M1072.code d1072_0

theorem d1073_0 : Dead c0 (triples 18 M1073.F) M1073.X0 := Dead.of_chain (one64 _ _ M1073.fin0 : Dead c0 (triples 18 M1073.F) M1073.X3)
    (((chain_of_run one64 M1073.auts M1073.s0 : Chain c0 (triples 18 M1073.F) M1073.X0 M1073.X1).trans
    (chain_of_run one64 M1073.auts M1073.s1 : Chain c0 (triples 18 M1073.F) M1073.X1 M1073.X2)).trans
    (chain_of_run one64 M1073.auts M1073.s2 : Chain c0 (triples 18 M1073.F) M1073.X2 M1073.X3))
theorem out1073 : SOut c0 (mapOf 18 (hullAt (24 * fc 18) HH 1073)) := out_of_dead_hull c0_lt M1073.root M1073.code d1073_0

theorem d1609_0 : Dead c0 (triples 18 M1609.F) M1609.X0 := Dead.of_chain (one64 _ _ M1609.fin0 : Dead c0 (triples 18 M1609.F) M1609.X11)
    (((((((((((chain_of_run one64 M1609.auts M1609.s0 : Chain c0 (triples 18 M1609.F) M1609.X0 M1609.X1).trans
    (chain_of_run one64 M1609.auts M1609.s1 : Chain c0 (triples 18 M1609.F) M1609.X1 M1609.X2)).trans
    (chain_of_run one64 M1609.auts M1609.s2 : Chain c0 (triples 18 M1609.F) M1609.X2 M1609.X3)).trans
    (chain_of_run one64 M1609.auts M1609.s3 : Chain c0 (triples 18 M1609.F) M1609.X3 M1609.X4)).trans
    (chain_of_run one64 M1609.auts M1609.s4 : Chain c0 (triples 18 M1609.F) M1609.X4 M1609.X5)).trans
    (chain_of_run one64 M1609.auts M1609.s5 : Chain c0 (triples 18 M1609.F) M1609.X5 M1609.X6)).trans
    (chain_of_run one64 M1609.auts M1609.s6 : Chain c0 (triples 18 M1609.F) M1609.X6 M1609.X7)).trans
    (chain_of_run one64 M1609.auts M1609.s7 : Chain c0 (triples 18 M1609.F) M1609.X7 M1609.X8)).trans
    (chain_of_run one64 M1609.auts M1609.s8 : Chain c0 (triples 18 M1609.F) M1609.X8 M1609.X9)).trans
    (chain_of_run one64 M1609.auts M1609.s9 : Chain c0 (triples 18 M1609.F) M1609.X9 M1609.X10)).trans
    (chain_of_run one64 M1609.auts M1609.s10 : Chain c0 (triples 18 M1609.F) M1609.X10 M1609.X11))
theorem out1609 : SOut c0 (mapOf 18 (hullAt (24 * fc 18) HH 1609)) := out_of_dead_hull c0_lt M1609.root M1609.code d1609_0

theorem d1625_0 : Dead c0 (triples 18 M1625.F) M1625.X0 := Dead.of_chain (one64 _ _ M1625.fin0 : Dead c0 (triples 18 M1625.F) M1625.X11)
    (((((((((((chain_of_run one64 M1625.auts M1625.s0 : Chain c0 (triples 18 M1625.F) M1625.X0 M1625.X1).trans
    (chain_of_run one64 M1625.auts M1625.s1 : Chain c0 (triples 18 M1625.F) M1625.X1 M1625.X2)).trans
    (chain_of_run one64 M1625.auts M1625.s2 : Chain c0 (triples 18 M1625.F) M1625.X2 M1625.X3)).trans
    (chain_of_run one64 M1625.auts M1625.s3 : Chain c0 (triples 18 M1625.F) M1625.X3 M1625.X4)).trans
    (chain_of_run one64 M1625.auts M1625.s4 : Chain c0 (triples 18 M1625.F) M1625.X4 M1625.X5)).trans
    (chain_of_run one64 M1625.auts M1625.s5 : Chain c0 (triples 18 M1625.F) M1625.X5 M1625.X6)).trans
    (chain_of_run one64 M1625.auts M1625.s6 : Chain c0 (triples 18 M1625.F) M1625.X6 M1625.X7)).trans
    (chain_of_run one64 M1625.auts M1625.s7 : Chain c0 (triples 18 M1625.F) M1625.X7 M1625.X8)).trans
    (chain_of_run one64 M1625.auts M1625.s8 : Chain c0 (triples 18 M1625.F) M1625.X8 M1625.X9)).trans
    (chain_of_run one64 M1625.auts M1625.s9 : Chain c0 (triples 18 M1625.F) M1625.X9 M1625.X10)).trans
    (chain_of_run one64 M1625.auts M1625.s10 : Chain c0 (triples 18 M1625.F) M1625.X10 M1625.X11))
theorem out1625 : SOut c0 (mapOf 18 (hullAt (24 * fc 18) HH 1625)) := out_of_dead_hull c0_lt M1625.root M1625.code d1625_0

/-- **All triangulations that the search leaves, except the one of the reference, are excluded.** -/
theorem out : ∀ l ∈ left, SOut c0 l := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := mem_mapsFrom.mp hl
  by_cases h : 1 + i ∈ hard
  · simp only [hard, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
    exacts [out27, out28, sing32 (by decide), sing32 (by decide), out276, sing32 (by decide), out1072, out1073, out1074, out1609, out1625, out1626]
  · exact easy (by omega) (by omega) h

end N18
end
