import Tammes.DegSat
import N23.T32

/-! # 23 points: no 24 points, all degrees between 4 and 8

Written by work/E/mkcase2.py from the integers of worker X4 (cert/work/x4/n23/pre.json). -/

namespace N23
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- a rational number slightly above the interval of `c` -/
noncomputable def c0 : ℝ := 722848 / 1000000

/-- weights for "no 24 points" -/
def sat : SatQ := ⟨-117, -128, 0, 11, -8724208, -9544434, 9116040, 4559419⟩
/-- a vertex of degree 3 -/
def low : TagData := .of [-115, -245, -235, -256] [-4447172, -18269096, -17518463, -19084781] [[0, 0], [0, 52, 6, 17], [0, 0, 0, 12], [0, 0, 0, 23]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (-30) (1560434)
/-- a vertex of degree at least 9 -/
def high : TagData := .of [-60, -41, -39, -42] [-4221918, -3057191, -2899606, -3131758] [[0, 7], [0, 4, 4, 4], [0, 0, 4, 4], [0, 0, 0, 4]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (0) (0)
/-- sum of the angles, two bounds for one angle -/
def geo : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -111820), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -37261),
  ((-1000, 0, 0, 278), (-1000, 0, 0, 0), (0, 0, 0, 0), -844458)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 33 T32.rows) (sat.rows ++ (low.rows ++ (high.rows1 ++ geo))) = true := by decide +kernel
theorem holds : ∀ r ∈ sat.rows ++ (low.rows ++ (high.rows1 ++ geo)), Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) rows_ok

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num

/-- **`T(24) < d₀`** -/
theorem none24 : ∀ X : Fin 24 → V, ¬ Sep c0 X :=
  sat.none c0_nonneg c0_lt_one (fun r h => holds r (List.mem_append_left _ h)) (by decide +kernel)

variable {T : Atlas 23} {Y : Fin 23 → V} {R g : Fin 23 → Fin 23 → ℝ}

theorem four_le (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 23) : 4 ≤ (T.nbr v).card :=
  four_le_of_data low (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))) (lam := 18269096) (mU := 8729730) (m := 9094314)
    (by norm_num) (by decide +kernel) H s v

theorem le_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 23) : (T.nbr v).card ≤ 8 :=
  Nat.lt_succ_iff.mp (lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))
    (lam := 3057191) (mU := 1460376) (m := 1496000) (k0 := 9) (by decide +kernel) H s v)

theorem geo_ok : ∀ r ∈ geo, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))

end N23
