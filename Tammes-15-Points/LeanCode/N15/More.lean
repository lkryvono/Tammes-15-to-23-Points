import Tammes.DegSplit
import N15.T32

/-! # 15 points: all degrees between 4 and 7, every 3-cycle of edges is a tile

Written by work/E/mkcase.py from the integers of worker X4 (cert/work/x4/lean15.json, degree 3: worker X1, cert/work/x1/lean15.json). -/

namespace N15
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- a rational number slightly above the interval of `c` -/
noncomputable def c0 : ℝ := 592608 / 1000000

/-- a vertex of degree 3, weights for `h` other vertices of degree at least 6: `h = 0`, `h = 1`, `h ≥ 2` (worker X1) -/
def d0 : TagData := .of [-64, -500, -377, -500] [13518538, -38976578, -29388656, -38976578] [[0, 0], [0, 226, 51, 0], [0, 0, 0, 0], [0, 0, 0, 0]] [[0, 0], [0, 0, 12, 0], [0, 0, 1, 0], [0, 0, 0, 0]] (-66) (6600149)
def d1 : TagData := .of [-34, -377, -377, -500] [7778478, -29388656, -29388656, -38962962] [[0, 0], [0, 132, 0, 52], [0, 0, 0, 0], [0, 0, 0, 0]] [[0, 0], [0, 0, 1, 11], [0, 0, 1, 59], [0, 0, 0, 0]] (-112) (5310027)
def d2 : TagData := .of [-21, -430, -430, -500] [11162154, -33520218, -33520218, -38976767] [[0, 0], [0, 152, 0, 41], [0, 0, 0, 0], [0, 0, 0, 57]] [[0, 0], [0, 0, 1, 0], [0, 0, 1, 24], [0, 0, 0, 14]] (-138) (6874373)
/-- a vertex of degree at least 8 -/
def high : TagData := .of [-64, -36, -33, -38] [-4637493, -2806313, -2572448, -2954571] [[0, 11], [0, 6, 6, 6], [0, 0, 6, 6], [0, 0, 0, 6]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (0) (0)
/-- sum of the angles, two bounds for one angle -/
def geo : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -116878), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -38938),
  ((-1000, 0, 0, 408), (-1000, 0, 0, 0), (0, 0, 0, 0), 8770512)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 33 T32.rows) ((d0.rows0 ++ d1.rowsOne) ++ (d2.rows ++ (high.rows1 ++ geo))) = true := by decide +kernel
theorem holds : ∀ r ∈ (d0.rows0 ++ d1.rowsOne) ++ (d2.rows ++ (high.rows1 ++ geo)), Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) rows_ok

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num

variable {T : Atlas 15} {Y : Fin 15 → V} {R g : Fin 15 → Fin 15 → ℝ}

theorem four_le (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 15) : 4 ≤ (T.nbr v).card :=
  four_le_of_split d0 d1 d2 (TagData.of_sym ..) (TagData.of_sym ..) (TagData.of_sym ..) c0_lt_one
    (fun r h => holds r (List.mem_append_left _ (List.mem_append_left _ h))) (fun r h => holds r (List.mem_append_left _ (List.mem_append_right _ h)))
    (fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))) (by norm_num) (l0 := 38976578) (u0 := 27972029) (a0 := 30680729) (b0 := 27972029) (l1 := 29388656) (u1 := 21092807) (a1 := 21092807) (b1 := 27890333)
    (l2 := 33520218) (u2 := 24058110) (a2 := 24058110) (b2 := 27973163) (by decide +kernel) (by decide +kernel) (by decide +kernel) H s v

theorem le_seven (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 15) : (T.nbr v).card ≤ 7 :=
  Nat.lt_succ_iff.mp (lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))
    (lam := 2806313) (mU := 2013982) (m := 2079980) (k0 := 8) (by decide +kernel) H s v)

theorem geo_ok : ∀ r ∈ geo, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))
theorem cliqueNum : CliqueNum c0 (((38938 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) (((408 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) (((8770512 : ℤ) : ℝ) / (65536 * ((1000 : ℤ) : ℝ))) := by
  constructor <;> norm_num [c0]
/-- no separating triangles -/
theorem clique (H : IsHull T c0 Y R g) (s : Sep c0 Y) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x := by
  have h := geo_ok
  simp only [geo, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact H.clique s (four_le H s) (CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2) cliqueNum

end N15
