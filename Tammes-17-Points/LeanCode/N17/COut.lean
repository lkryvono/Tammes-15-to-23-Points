import Tammes.MainEnds
import N17.C16
import N17.PT32
import N17.PT64
import N17.CB8
import N17.CB32
import N17.CB67
import N17.CB346
import N17.CB0

/-! # All triangulations of the list are excluded, the one of the reference leads to its neighbourhood (worker F)

`out`: the 479 triangulations of `N17.left`. `near`: the triangulation `N17.faces`, neighbourhood of size 1/50. The chains use worker E's `run_sound` and worker A's two ends.
Written by work/F/lp/outmod.py. -/

noncomputable section
namespace N17
open Tammes Tammes.CertK Tammes.Gen

theorem one32 {F : ℕ} : ∀ C Z, oneB PT32.T PT32.D 17 F C Z = true → ∀ Y s, Sep c0 Y → ¬ Rz c0 (triples 17 F) Z Y s := fun _ _ h Y s sep => oneB_sound PT32.tabs c0_lt h Y s sep
theorem one64 {F : ℕ} : ∀ C Z, oneB PT64.T PT64.D 17 F C Z = true → ∀ Y s, Sep c0 Y → ¬ Rz c0 (triples 17 F) Z Y s := fun _ _ h Y s sep => oneB_sound PT64.tabs c0_lt h Y s sep

theorem out8 : SOut c0 (mapOf 17 (hullAt (24 * fc 17) HH 8)) :=
  allH_sound c0_lt (T32.cov.grid (by norm_num)) PT32.tabs.sl PT32.tabs.t M8.acc (8, M8.c8) (List.mem_singleton.mpr rfl)

theorem chain10 : Chain c0 (triples 17 M10.F) M10.X0 M10.X7 :=
    (chain_of_run one32 M10.auts M10.s0 : Chain c0 (triples 17 M10.F) M10.X0 M10.X7)
theorem out10 : SOut c0 (mapOf 17 (hullAt (24 * fc 17) HH 10)) := out_of_chain_hull c0_lt M10.root M10.code chain10 (one32 _ _ M10.fin)

theorem chain47 : Chain c0 (triples 17 M47.F) M47.X0 M47.X1 :=
    (chain_of_run one32 M47.auts M47.s0 : Chain c0 (triples 17 M47.F) M47.X0 M47.X1)
theorem out47 : SOut c0 (mapOf 17 (hullAt (24 * fc 17) HH 47)) := out_of_chain_hull c0_lt M47.root M47.code chain47 (one32 _ _ M47.fin)

theorem chain345 : Chain c0 (triples 17 M345.F) M345.X0 M345.X12 :=
    (chain_of_run one32 M345.auts M345.s0 : Chain c0 (triples 17 M345.F) M345.X0 M345.X12)
theorem out345 : SOut c0 (mapOf 17 (hullAt (24 * fc 17) HH 345)) := out_of_chain_hull c0_lt M345.root M345.code chain345 (one32 _ _ M345.fin)

theorem chain67 : Chain c0 (triples 17 M67.F) M67.X0 M67.X111 :=
    ((((((((((((((((((((((((((((chain_of_run one64 M67.auts M67.s0 : Chain c0 (triples 17 M67.F) M67.X0 M67.X4).trans
    (chain_of_run one64 M67.auts M67.s4 : Chain c0 (triples 17 M67.F) M67.X4 M67.X8)).trans
    (chain_of_run one64 M67.auts M67.s8 : Chain c0 (triples 17 M67.F) M67.X8 M67.X12)).trans
    (chain_of_run one64 M67.auts M67.s12 : Chain c0 (triples 17 M67.F) M67.X12 M67.X16)).trans
    (chain_of_run one64 M67.auts M67.s16 : Chain c0 (triples 17 M67.F) M67.X16 M67.X20)).trans
    (chain_of_run one64 M67.auts M67.s20 : Chain c0 (triples 17 M67.F) M67.X20 M67.X24)).trans
    (chain_of_run one64 M67.auts M67.s24 : Chain c0 (triples 17 M67.F) M67.X24 M67.X28)).trans
    (chain_of_run one64 M67.auts M67.s28 : Chain c0 (triples 17 M67.F) M67.X28 M67.X32)).trans
    (chain_of_run one64 M67.auts M67.s32 : Chain c0 (triples 17 M67.F) M67.X32 M67.X36)).trans
    (chain_of_run one64 M67.auts M67.s36 : Chain c0 (triples 17 M67.F) M67.X36 M67.X40)).trans
    (chain_of_run one64 M67.auts M67.s40 : Chain c0 (triples 17 M67.F) M67.X40 M67.X44)).trans
    (chain_of_run one64 M67.auts M67.s44 : Chain c0 (triples 17 M67.F) M67.X44 M67.X48)).trans
    (chain_of_run one64 M67.auts M67.s48 : Chain c0 (triples 17 M67.F) M67.X48 M67.X52)).trans
    (chain_of_run one64 M67.auts M67.s52 : Chain c0 (triples 17 M67.F) M67.X52 M67.X56)).trans
    (chain_of_run one64 M67.auts M67.s56 : Chain c0 (triples 17 M67.F) M67.X56 M67.X60)).trans
    (chain_of_run one64 M67.auts M67.s60 : Chain c0 (triples 17 M67.F) M67.X60 M67.X64)).trans
    (chain_of_run one64 M67.auts M67.s64 : Chain c0 (triples 17 M67.F) M67.X64 M67.X68)).trans
    (chain_of_run one64 M67.auts M67.s68 : Chain c0 (triples 17 M67.F) M67.X68 M67.X72)).trans
    (chain_of_run one64 M67.auts M67.s72 : Chain c0 (triples 17 M67.F) M67.X72 M67.X76)).trans
    (chain_of_run one64 M67.auts M67.s76 : Chain c0 (triples 17 M67.F) M67.X76 M67.X80)).trans
    (chain_of_run one64 M67.auts M67.s80 : Chain c0 (triples 17 M67.F) M67.X80 M67.X84)).trans
    (chain_of_run one64 M67.auts M67.s84 : Chain c0 (triples 17 M67.F) M67.X84 M67.X88)).trans
    (chain_of_run one64 M67.auts M67.s88 : Chain c0 (triples 17 M67.F) M67.X88 M67.X92)).trans
    (chain_of_run one64 M67.auts M67.s92 : Chain c0 (triples 17 M67.F) M67.X92 M67.X96)).trans
    (chain_of_run one64 M67.auts M67.s96 : Chain c0 (triples 17 M67.F) M67.X96 M67.X100)).trans
    (chain_of_run one64 M67.auts M67.s100 : Chain c0 (triples 17 M67.F) M67.X100 M67.X104)).trans
    (chain_of_run one64 M67.auts M67.s104 : Chain c0 (triples 17 M67.F) M67.X104 M67.X108)).trans
    (chain_of_run one64 M67.auts M67.s108 : Chain c0 (triples 17 M67.F) M67.X108 M67.X111))
theorem out67 : SOut c0 (mapOf 17 (hullAt (24 * fc 17) HH 67)) := out_of_chain_hull c0_lt M67.root M67.code chain67 (one64 _ _ M67.fin)

theorem chain346 : Chain c0 (triples 17 M346.F) M346.X0 M346.X110 :=
    ((((((((((((((((((((((((((((chain_of_run one64 M346.auts M346.s0 : Chain c0 (triples 17 M346.F) M346.X0 M346.X4).trans
    (chain_of_run one64 M346.auts M346.s4 : Chain c0 (triples 17 M346.F) M346.X4 M346.X8)).trans
    (chain_of_run one64 M346.auts M346.s8 : Chain c0 (triples 17 M346.F) M346.X8 M346.X12)).trans
    (chain_of_run one64 M346.auts M346.s12 : Chain c0 (triples 17 M346.F) M346.X12 M346.X16)).trans
    (chain_of_run one64 M346.auts M346.s16 : Chain c0 (triples 17 M346.F) M346.X16 M346.X20)).trans
    (chain_of_run one64 M346.auts M346.s20 : Chain c0 (triples 17 M346.F) M346.X20 M346.X24)).trans
    (chain_of_run one64 M346.auts M346.s24 : Chain c0 (triples 17 M346.F) M346.X24 M346.X28)).trans
    (chain_of_run one64 M346.auts M346.s28 : Chain c0 (triples 17 M346.F) M346.X28 M346.X32)).trans
    (chain_of_run one64 M346.auts M346.s32 : Chain c0 (triples 17 M346.F) M346.X32 M346.X36)).trans
    (chain_of_run one64 M346.auts M346.s36 : Chain c0 (triples 17 M346.F) M346.X36 M346.X40)).trans
    (chain_of_run one64 M346.auts M346.s40 : Chain c0 (triples 17 M346.F) M346.X40 M346.X44)).trans
    (chain_of_run one64 M346.auts M346.s44 : Chain c0 (triples 17 M346.F) M346.X44 M346.X48)).trans
    (chain_of_run one64 M346.auts M346.s48 : Chain c0 (triples 17 M346.F) M346.X48 M346.X52)).trans
    (chain_of_run one64 M346.auts M346.s52 : Chain c0 (triples 17 M346.F) M346.X52 M346.X56)).trans
    (chain_of_run one64 M346.auts M346.s56 : Chain c0 (triples 17 M346.F) M346.X56 M346.X60)).trans
    (chain_of_run one64 M346.auts M346.s60 : Chain c0 (triples 17 M346.F) M346.X60 M346.X64)).trans
    (chain_of_run one64 M346.auts M346.s64 : Chain c0 (triples 17 M346.F) M346.X64 M346.X68)).trans
    (chain_of_run one64 M346.auts M346.s68 : Chain c0 (triples 17 M346.F) M346.X68 M346.X72)).trans
    (chain_of_run one64 M346.auts M346.s72 : Chain c0 (triples 17 M346.F) M346.X72 M346.X76)).trans
    (chain_of_run one64 M346.auts M346.s76 : Chain c0 (triples 17 M346.F) M346.X76 M346.X80)).trans
    (chain_of_run one64 M346.auts M346.s80 : Chain c0 (triples 17 M346.F) M346.X80 M346.X84)).trans
    (chain_of_run one64 M346.auts M346.s84 : Chain c0 (triples 17 M346.F) M346.X84 M346.X88)).trans
    (chain_of_run one64 M346.auts M346.s88 : Chain c0 (triples 17 M346.F) M346.X88 M346.X92)).trans
    (chain_of_run one64 M346.auts M346.s92 : Chain c0 (triples 17 M346.F) M346.X92 M346.X96)).trans
    (chain_of_run one64 M346.auts M346.s96 : Chain c0 (triples 17 M346.F) M346.X96 M346.X100)).trans
    (chain_of_run one64 M346.auts M346.s100 : Chain c0 (triples 17 M346.F) M346.X100 M346.X104)).trans
    (chain_of_run one64 M346.auts M346.s104 : Chain c0 (triples 17 M346.F) M346.X104 M346.X108)).trans
    (chain_of_run one64 M346.auts M346.s108 : Chain c0 (triples 17 M346.F) M346.X108 M346.X110))
theorem out346 : SOut c0 (mapOf 17 (hullAt (24 * fc 17) HH 346)) := out_of_chain_hull c0_lt M346.root M346.code chain346 (one64 _ _ M346.fin)

theorem chain0 : Chain c0 (triples 17 M0.F) M0.X0 M0.X77 :=
    ((((((((((((((((((((chain_of_run one64 M0.auts M0.s0 : Chain c0 (triples 17 M0.F) M0.X0 M0.X4).trans
    (chain_of_run one64 M0.auts M0.s4 : Chain c0 (triples 17 M0.F) M0.X4 M0.X8)).trans
    (chain_of_run one64 M0.auts M0.s8 : Chain c0 (triples 17 M0.F) M0.X8 M0.X12)).trans
    (chain_of_run one64 M0.auts M0.s12 : Chain c0 (triples 17 M0.F) M0.X12 M0.X16)).trans
    (chain_of_run one64 M0.auts M0.s16 : Chain c0 (triples 17 M0.F) M0.X16 M0.X20)).trans
    (chain_of_run one64 M0.auts M0.s20 : Chain c0 (triples 17 M0.F) M0.X20 M0.X24)).trans
    (chain_of_run one64 M0.auts M0.s24 : Chain c0 (triples 17 M0.F) M0.X24 M0.X28)).trans
    (chain_of_run one64 M0.auts M0.s28 : Chain c0 (triples 17 M0.F) M0.X28 M0.X32)).trans
    (chain_of_run one64 M0.auts M0.s32 : Chain c0 (triples 17 M0.F) M0.X32 M0.X36)).trans
    (chain_of_run one64 M0.auts M0.s36 : Chain c0 (triples 17 M0.F) M0.X36 M0.X40)).trans
    (chain_of_run one64 M0.auts M0.s40 : Chain c0 (triples 17 M0.F) M0.X40 M0.X44)).trans
    (chain_of_run one64 M0.auts M0.s44 : Chain c0 (triples 17 M0.F) M0.X44 M0.X48)).trans
    (chain_of_run one64 M0.auts M0.s48 : Chain c0 (triples 17 M0.F) M0.X48 M0.X52)).trans
    (chain_of_run one64 M0.auts M0.s52 : Chain c0 (triples 17 M0.F) M0.X52 M0.X56)).trans
    (chain_of_run one64 M0.auts M0.s56 : Chain c0 (triples 17 M0.F) M0.X56 M0.X60)).trans
    (chain_of_run one64 M0.auts M0.s60 : Chain c0 (triples 17 M0.F) M0.X60 M0.X64)).trans
    (chain_of_run one64 M0.auts M0.s64 : Chain c0 (triples 17 M0.F) M0.X64 M0.X68)).trans
    (chain_of_run one64 M0.auts M0.s68 : Chain c0 (triples 17 M0.F) M0.X68 M0.X72)).trans
    (chain_of_run one64 M0.auts M0.s72 : Chain c0 (triples 17 M0.F) M0.X72 M0.X76)).trans
    (chain_of_run one64 M0.auts M0.s76 : Chain c0 (triples 17 M0.F) M0.X76 M0.X77))

/-- **All triangulations that the search leaves, except the one of the reference, are excluded.** -/
theorem out : ∀ l ∈ left, SOut c0 l := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := mem_mapsFrom.mp hl
  by_cases h : 1 + i ∈ hard
  · simp only [hard, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h <;> rw [h]
    exacts [out8, out10, out47, out67, out345, out346]
  · exact easy (by omega) (by omega) h

/-- the inner products of the table, unit `10 ^ -24` -/
def tp (i j : Fin 17) : ℤ := table i 0 * table j 0 + table i 1 * table j 1 + table i 2 * table j 2
theorem ref_code : triples 17 M0.F = faces := by
  rw [show M0.F = conv (fc 17) (hullAt (24 * fc 17) HH 0) from M0.code, triples_conv, map0]
theorem last0 : endOK (triples 17 M0.F) edges faces 6281 10000 tp 1 50 id M0.X77 = true := by rw [ref_code]; decide +kernel

/-- **The triangulation of the reference leads to its neighbourhood.** -/
theorem near : ∀ c : ℝ, c ≤ 628094415070052 / 10 ^ 15 → SNear c0 c edges faces prod (1 / 50) := fun c hc =>
  near_of_chain (t := triples 17 M0.F) (tp := tp) (ρ := id) (by unfold c0; norm_num) (by norm_num) (fun _ _ => rfl) c0_lt (ref_code ▸ Same.refl _) M0.root chain0 last0 (c_le_c0 hc)

end N17
end
