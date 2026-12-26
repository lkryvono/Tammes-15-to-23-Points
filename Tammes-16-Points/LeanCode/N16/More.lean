import Tammes.DegCase
import N16.T32

/-! # 16 points: no 17 points, all degrees between 4 and 7, every 3-cycle of edges is a tile

Written by work/E/mkcase.py from the integers of worker X4 (cert/work/x4/lean16.json). -/

namespace N16
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- a rational number slightly above the interval of `c` -/
noncomputable def c0 : ℝ := 612297 / 1000000

/-- weights for "no 17 points" -/
def sat : SatData := ⟨-28, -32, 5, -2167506, -2474282, 2361063, 1668895⟩
/-- a vertex of degree 3 -/
def low : TagData := .of [-119, -414, -378, -433] [3, -32039302, -29258217, -33496334] [[0, 0], [0, 156, 21, 52], [0, 0, 1, 32], [0, 0, 0, 63]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (-82) (4623921)
/-- a vertex of degree at least 8 -/
def high : TagData := .of [-128, -78, -71, -81] [-9380971, -6038077, -5491644, -6269008] [[0, 21], [0, 12, 12, 12], [0, 0, 12, 12], [0, 0, 0, 12]] [[0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] (0) (0)
/-- sum of the angles, two bounds for one angle -/
def geo : List Row := [((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -116068), ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -38669),
  ((-1000, 0, 0, 388), (-1000, 0, 0, 0), (0, 0, 0, 0), 7447072)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel
theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_ok : rowsOK (tbOf 33 T32.rows) (sat.rows ++ (low.rows ++ (high.rows1 ++ geo))) = true := by decide +kernel
theorem holds : ∀ r ∈ sat.rows ++ (low.rows ++ (high.rows1 ++ geo)), Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) rows_ok

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num

/-- **`T(17) < d₀`** -/
theorem none17 : ∀ X : Fin 17 → V, ¬ Sep c0 X :=
  sat.none c0_nonneg c0_lt_one (fun r h => holds r (List.mem_append_left _ h)) (by decide +kernel)

variable {T : Atlas 16} {Y : Fin 16 → V} {R g : Fin 16 → Fin 16 → ℝ}

theorem four_le (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 16) : 4 ≤ (T.nbr v).card :=
  four_le_of_data low (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_left _ h))) (lam := 32039302) (mU := 21761012) (m := 22679481)
    (by norm_num) (by decide +kernel) H s v

theorem le_seven (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 16) : (T.nbr v).card ≤ 7 :=
  Nat.lt_succ_iff.mp (lt_of_data high (TagData.of_sym ..) c0_lt_one (fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))))
    (lam := 6038077) (mU := 4110021) (m := 4260280) (k0 := 8) (by decide +kernel) H s v)

theorem geo_ok : ∀ r ∈ geo, Holds c0 r := fun r h => holds r (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h)))
theorem cliqueNum : CliqueNum c0 (((38669 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) (((388 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) (((7447072 : ℤ) : ℝ) / (65536 * ((1000 : ℤ) : ℝ))) := by
  constructor <;> norm_num [c0]
/-- no separating triangles -/
theorem clique (H : IsHull T c0 Y R g) (s : Sep c0 Y) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x := by
  have h := geo_ok
  simp only [geo, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact H.clique s (four_le H s) (CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2) cliqueNum

end N16
