import Tammes.DegSat
import N22.T32

/-! # 22 points: no 23 points, all degrees between 4 and 8, every 3-cycle of edges is a tile

Written by work/E/mkcase2.py from the integers of worker X4 (cert/work/x4/n22/pre.json). -/

namespace N22
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- a rational number slightly above the interval of `c` -/
noncomputable def c0 : ℝ := 710308 / 1000000

/-- weights for "no 23 points" -/
def sat : SatQ := ⟨-234, -256, 25, 0, -17520271, -19165493, 18332560, 9578589⟩
/-- a vertex of degree 3 -/
def low : TagData := .of [-53, -122, -117, -128] [-1747504, -9139533, -8757759, -9576308] [[0, 0], [0, 27, 3, 9], [0, 0, 0, 6], [0, 0, 0, 12]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (-17) (910126)
/-- a vertex of degree at least 9 -/
def high : TagData := .of [-60, -40, -38, -42] [-4218512, -2994918, -2834248, -3135543] [[0, 7], [0, 4, 4, 4], [0, 0, 4, 4], [0, 0, 0, 4]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (0) (0)
/-- sum of the angles, two bounds for one angle -/
def geo : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -112279), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -37413),
  ((-1000, 0, 0, 290), (-1000, 0, 0, 0), (0, 0, 0, 0), 129020)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 33 T32.rows) (sat.rows ++ (low.rows ++ (high.rows1 ++ geo))) = true := by decide +kernel
theorem holds : ∀ r ∈ sat.rows ++ (low.rows ++ (high.rows1 ++ geo)), Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) rows_ok

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num

/-- **`T(23) < d₀`** -/
theorem none23 : ∀ X : Fin 23 → V, ¬ Sep c0 X :=
  sat.none c0_nonneg c0_lt_one (fun r h => holds r (List.mem_append_left _ h)) (by decide +kernel)

variable {T : Atlas 22} {Y : Fin 22 → V} {R g : Fin 22 → Fin 22 → ℝ}

theorem four_le (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 22) : 4 ≤ (T.nbr v).card :=
  four_le_of_data low (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))) (lam := 9139533) (mU := 4600662) (m := 4750663)
    (by norm_num) (by decide +kernel) H s v

theorem le_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 22) : (T.nbr v).card ≤ 8 :=
  Nat.lt_succ_iff.mp (lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))
    (lam := 2994918) (mU := 1498512) (m := 1518712) (k0 := 9) (by decide +kernel) H s v)

theorem geo_ok : ∀ r ∈ geo, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))

theorem cliqueNum : CliqueNum c0 (((37413 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) (((290 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) (((129020 : ℤ) : ℝ) / (65536 * ((1000 : ℤ) : ℝ))) := by
  constructor <;> norm_num [c0]
/-- no separating triangles -/
theorem clique (H : IsHull T c0 Y R g) (s : Sep c0 Y) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x := by
  have h := geo_ok
  simp only [geo, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact H.clique s (four_le H s) (CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2) cliqueNum

end N22
