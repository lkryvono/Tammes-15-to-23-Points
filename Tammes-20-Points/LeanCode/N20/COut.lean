import Tammes.CertSplit
import N20.Main
import N20.C16
import N20.PT32
import N20.PT64
import N20.PT96
import N20.CS64
import N20.CB553p0
import N20.CB887p0
import N20.CB1060p0
import N20.CB1049p0
import N20.CB0p0

/-! # The end of the certificates for 20 points (worker F, written by work/F/lp/case.py)

`out`: all triangulations of `N20.left` are excluded. `near`: the triangulation `N20.faces` leads to the neighbourhood of the reference. Chains by worker E's `run_sound`, case distinctions by `split_sound`, ends by worker A. -/

noncomputable section
namespace N20
open Tammes Tammes.CertK Tammes.Gen

theorem one32 {F : ℕ} : ∀ C Z, oneB PT32.T PT32.D 20 F C Z = true → ∀ Y s, Sep c0 Y → ¬ Rz c0 (triples 20 F) Z Y s := fun _ _ h Y s sep => oneB_sound PT32.tabs c0_lt h Y s sep
theorem one64 {F : ℕ} : ∀ C Z, oneB PT64.T PT64.D 20 F C Z = true → ∀ Y s, Sep c0 Y → ¬ Rz c0 (triples 20 F) Z Y s := fun _ _ h Y s sep => oneB_sound PT64.tabs c0_lt h Y s sep
theorem one96 {F : ℕ} : ∀ C Z, oneB PT96.T PT96.D 20 F C Z = true → ∀ Y s, Sep c0 Y → ¬ Rz c0 (triples 20 F) Z Y s := fun _ _ h Y s sep => oneB_sound PT96.tabs c0_lt h Y s sep

theorem sing64 {k : ℕ} (h : k ∈ CS64.L.map Prod.fst) : SOut c0 (mapOf 20 (hullAt (24 * fc 20) HH k)) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
  exact allH_sound c0_lt (T64.cov.grid (by norm_num)) PT64.tabs.sl PT64.tabs.t CS64.acc p hp

theorem d553_0 : Dead c0 (triples 20 M553.F) M553.X0 := Dead.of_chain (one32 _ _ M553.fin0 : Dead c0 (triples 20 M553.F) M553.X3)
    (((chain_of_run one32 M553.auts M553.s0 : Chain c0 (triples 20 M553.F) M553.X0 M553.X1).trans
    (chain_of_run one32 M553.auts M553.s1 : Chain c0 (triples 20 M553.F) M553.X1 M553.X2)).trans
    (chain_of_run one32 M553.auts M553.s2 : Chain c0 (triples 20 M553.F) M553.X2 M553.X3))
theorem out553 : SOut c0 (mapOf 20 (hullAt (24 * fc 20) HH 553)) := out_of_dead_hull c0_lt M553.root M553.code d553_0

theorem d887_0 : Dead c0 (triples 20 M887.F) M887.X0 := Dead.of_chain (one32 _ _ M887.fin0 : Dead c0 (triples 20 M887.F) M887.X2)
    ((chain_of_run one32 M887.auts M887.s0 : Chain c0 (triples 20 M887.F) M887.X0 M887.X1).trans
    (chain_of_run one32 M887.auts M887.s1 : Chain c0 (triples 20 M887.F) M887.X1 M887.X2))
theorem out887 : SOut c0 (mapOf 20 (hullAt (24 * fc 20) HH 887)) := out_of_dead_hull c0_lt M887.root M887.code d887_0

theorem d1060_0 : Dead c0 (triples 20 M1060.F) M1060.X0 := Dead.of_chain (one32 _ _ M1060.fin0 : Dead c0 (triples 20 M1060.F) M1060.X1)
    (chain_of_run one32 M1060.auts M1060.s0 : Chain c0 (triples 20 M1060.F) M1060.X0 M1060.X1)
theorem out1060 : SOut c0 (mapOf 20 (hullAt (24 * fc 20) HH 1060)) := out_of_dead_hull c0_lt M1060.root M1060.code d1060_0

theorem d1049_0 : Dead c0 (triples 20 M1049.F) M1049.X0 := Dead.of_chain (one64 _ _ M1049.fin0 : Dead c0 (triples 20 M1049.F) M1049.X1)
    (chain_of_run one64 M1049.auts M1049.s0 : Chain c0 (triples 20 M1049.F) M1049.X0 M1049.X1)
theorem out1049 : SOut c0 (mapOf 20 (hullAt (24 * fc 20) HH 1049)) := out_of_dead_hull c0_lt M1049.root M1049.code d1049_0

theorem ch0_0 : Chain c0 (triples 20 M0.F) M0.X0 M0.X15 :=
    (((((((((((((((chain_of_run one96 M0.auts M0.s0 : Chain c0 (triples 20 M0.F) M0.X0 M0.X1).trans
    (chain_of_run one96 M0.auts M0.s1 : Chain c0 (triples 20 M0.F) M0.X1 M0.X2)).trans
    (chain_of_run one96 M0.auts M0.s2 : Chain c0 (triples 20 M0.F) M0.X2 M0.X3)).trans
    (chain_of_run one96 M0.auts M0.s3 : Chain c0 (triples 20 M0.F) M0.X3 M0.X4)).trans
    (chain_of_run one96 M0.auts M0.s4 : Chain c0 (triples 20 M0.F) M0.X4 M0.X5)).trans
    (chain_of_run one96 M0.auts M0.s5 : Chain c0 (triples 20 M0.F) M0.X5 M0.X6)).trans
    (chain_of_run one96 M0.auts M0.s6 : Chain c0 (triples 20 M0.F) M0.X6 M0.X7)).trans
    (chain_of_run one96 M0.auts M0.s7 : Chain c0 (triples 20 M0.F) M0.X7 M0.X8)).trans
    (chain_of_run one96 M0.auts M0.s8 : Chain c0 (triples 20 M0.F) M0.X8 M0.X9)).trans
    (chain_of_run one96 M0.auts M0.s9 : Chain c0 (triples 20 M0.F) M0.X9 M0.X10)).trans
    (chain_of_run one96 M0.auts M0.s10 : Chain c0 (triples 20 M0.F) M0.X10 M0.X11)).trans
    (chain_of_run one96 M0.auts M0.s11 : Chain c0 (triples 20 M0.F) M0.X11 M0.X12)).trans
    (chain_of_run one96 M0.auts M0.s12 : Chain c0 (triples 20 M0.F) M0.X12 M0.X13)).trans
    (chain_of_run one96 M0.auts M0.s13 : Chain c0 (triples 20 M0.F) M0.X13 M0.X14)).trans
    (chain_of_run one96 M0.auts M0.s14 : Chain c0 (triples 20 M0.F) M0.X14 M0.X15))
/-- **All triangulations that the search leaves, except the one of the reference, are excluded.** -/
theorem out : ∀ l ∈ left, SOut c0 l := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := mem_mapsFrom.mp hl
  by_cases h : 1 + i ∈ hard
  · simp only [hard, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h <;> rw [h]
    exacts [out553, out887, out1049, sing64 (by decide), out1060]
  · exact easy (by omega) (by omega) h

theorem ref_code : triples 20 M0.F = faces := by
  rw [show M0.F = conv (fc 20) (hullAt (24 * fc 20) HH 0) from M0.code, triples_conv, map0]
theorem last0 : endOK (triples 20 M0.F) edges faces 676478 1000000 (RefK.tp table) 111 10000 id M0.X15 = true := by rw [ref_code]; decide +kernel

/-- **The triangulation of the reference leads to its neighbourhood.** -/
theorem near : ∀ c : ℝ, c ≤ 676477138129742 / 10 ^ 15 → SNear c0 c edges faces prod (111 / 10000) := fun c hc =>
  near_of_chain (t := triples 20 M0.F) (tp := RefK.tp table) (ρ := id) (by unfold c0; norm_num) (by norm_num) (fun _ _ => rfl) c0_lt (ref_code ▸ Same.refl _) M0.root ch0_0 last0 (c_le_c0 hc)

end N20
end
