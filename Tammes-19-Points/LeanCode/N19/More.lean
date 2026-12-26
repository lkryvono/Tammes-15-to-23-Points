import Tammes.DegSat
import N19.T32

/-! # 19 points: all degrees at most 8

Written by work/E/mkcase2.py from the integers of worker X4 (cert/work/x4/n19/pre.json). -/

namespace N19
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- a rational number slightly above the interval of `c` -/
noncomputable def c0 : ℝ := 673118 / 1000000

/-- a vertex of degree at least 9 -/
def high : TagData := .of [-60, -35, -33, -36] [-4142564, -2653192, -2497096, -2728999] [[0, 8], [0, 4, 4, 4], [0, 0, 4, 4], [0, 0, 0, 4]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (0) (0)
/-- sum of the angles, two bounds for one angle -/
def geo : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -113672), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -37875),
  ((-1000, 0, 0, 327), (-1000, 0, 0, 0), (0, 0, 0, 0), 3051223)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 33 T32.rows) (high.rows1 ++ geo) = true := by decide +kernel
theorem holds : ∀ r ∈ high.rows1 ++ geo, Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) rows_ok

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num

variable {T : Atlas 19} {Y : Fin 19 → V} {R g : Fin 19 → Fin 19 → ℝ}

theorem le_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 19) : (T.nbr v).card ≤ 8 :=
  Nat.lt_succ_iff.mp (lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_left _ h))
    (lam := 2653192) (mU := 1507031) (m := 1550098) (k0 := 9) (by decide +kernel) H s v)

theorem geo_ok : ∀ r ∈ geo, Holds c0 r := fun r h => holds r (List.mem_append_right _ h)

end N19
