import Tammes.DegSat
import N21.T32

/-! # 21 points: all degrees between 4 and 8, every 3-cycle of edges is a tile

Written by work/E/mkcase2.py from the integers of worker X4 (cert/work/x4/n21/pre.json). -/

namespace N21
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- a rational number slightly above the interval of `c` -/
noncomputable def c0 : ℝ := 699499 / 1000000

/-- a vertex of degree 3 -/
def low : TagData := .of [-99, -245, -233, -256] [-2661315, -18415099, -17502801, -19233321] [[0, 0], [0, 58, 7, 20], [0, 0, 0, 13], [0, 0, 0, 26]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (-35) (1899175)
/-- a vertex of degree at least 9 -/
def high : TagData := .of [-120, -78, -74, -82] [-8454947, -5860995, -5539082, -6141768] [[0, 15], [0, 8, 8, 8], [0, 0, 8, 8], [0, 0, 0, 8]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (0) (0)
/-- sum of the angles, two bounds for one angle -/
def geo : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -112679), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -37546),
  ((-1000, 0, 0, 301), (-1000, 0, 0, 0), (0, 0, 0, 0), 1030554)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 33 T32.rows) (low.rows ++ (high.rows1 ++ geo)) = true := by decide +kernel
theorem holds : ∀ r ∈ low.rows ++ (high.rows1 ++ geo), Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) rows_ok

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num

variable {T : Atlas 21} {Y : Fin 21 → V} {R g : Fin 21 → Fin 21 → ℝ}

theorem four_le (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 21) : 4 ≤ (T.nbr v).card :=
  four_le_of_data low (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_left _ h)) (lam := 18415099) (mU := 9605748) (m := 9985557)
    (by norm_num) (by decide +kernel) H s v

theorem le_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 21) : (T.nbr v).card ≤ 8 :=
  Nat.lt_succ_iff.mp (lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h)))
    (lam := 5860995) (mU := 3047529) (m := 3085064) (k0 := 9) (by decide +kernel) H s v)

theorem geo_ok : ∀ r ∈ geo, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ h))

theorem cliqueNum : CliqueNum c0 (((37546 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) (((301 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) (((1030554 : ℤ) : ℝ) / (65536 * ((1000 : ℤ) : ℝ))) := by
  constructor <;> norm_num [c0]
/-- no separating triangles -/
theorem clique (H : IsHull T c0 Y R g) (s : Sep c0 Y) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x := by
  have h := geo_ok
  simp only [geo, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact H.clique s (four_le H s) (CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2) cliqueNum

end N21
