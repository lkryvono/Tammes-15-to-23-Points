import Tammes.DegPrice
import N16.More

/-! # 16 points: the price table of the search (worker X1, `cert/work/x1/n16/trip.json`)

Weights by the degrees 4 to 7, convexity `n x + q x²` by the degrees of the ends of the edge, 20 kinds of tiles, each the sum of two rows. Written by `work/E/mkprice2.py`. -/

namespace N16
open Tammes Tammes.CertK Hull27 Finset
set_option maxRecDepth 100000

def pw : ℕ → ℤ | 4 => -662 | 5 => -709 | 6 => -815 | 7 => -1024 | _ => 0
/-- the sum of `4 ^ (degree - 4)`: the same for every order of the degrees -/
def pn' : ℕ → ℤ | 2 => 0 | 5 => 0 | 17 => 0 | 65 => 127 | 8 => 0 | 20 => 0 | 68 => 128 | 32 => 0 | 80 => 162 | 128 => 249 | _ => 0
def pq' : ℕ → ℤ | 2 => 0 | 5 => 16 | 17 => 50 | 65 => 43 | 8 => 31 | 20 => 99 | 68 => 52 | 32 => 135 | 80 => 56 | 128 => 95 | _ => 0
def pM' : ℕ → ℤ
  | 3 => -153674032  -- 4 4 4
  | 6 => -157378564  -- 4 4 5
  | 18 => -165556439  -- 4 4 6
  | 66 => -178846203  -- 4 4 7
  | 9 => -161007860  -- 4 5 5
  | 21 => -169222467  -- 4 5 6
  | 69 => -181590715  -- 4 5 7
  | 33 => -175511728  -- 4 6 6
  | 81 => -187832506  -- 4 6 7
  | 129 => -200345139  -- 4 7 7
  | 12 => -164655231  -- 5 5 5
  | 24 => -172860767  -- 5 5 6
  | 72 => -187191415  -- 5 5 7
  | 36 => -181059556  -- 5 6 6
  | 84 => -193529915  -- 5 6 7
  | 132 => -205923340  -- 5 7 7
  | 48 => -189271935  -- 6 6 6
  | 96 => -205059409  -- 6 6 7
  | 144 => -217877820  -- 6 7 7
  | 192 => -223152019  -- 7 7 7
  | _ => 0
/-- `pV d ≤ 2 π (pw d) 2¹⁶` -/
def pV : ℕ → ℤ | 4 => -272594939 | 5 => -291948357 | 6 => -335596489 | 7 => -421657429 | _ => 0
def pn (i j : ℕ) : ℤ := pn' (4 ^ (i - 4) + 4 ^ (j - 4))
def pq (i j : ℕ) : ℤ := pq' (4 ^ (i - 4) + 4 ^ (j - 4))
def pM (i j k : ℕ) : ℤ := pM' (4 ^ (i - 4) + 4 ^ (j - 4) + 4 ^ (k - 4))

def prw : List Row := [
  ((-662, 0, 0, 0), (-662, 0, 0, 0), (-662, 0, 0, 0), -76837016),
  ((-662, 0, 0, 0), (-662, 0, 0, 0), (-662, 0, 0, 0), -76837016),
  ((-23, 0, 0, 0), (-26, 0, 1, 0), (-26, 0, 1, 0), -2902948),
  ((-1301, 0, 0, 0), (-1345, 0, 15, 0), (-1345, 0, 15, 0), -154475616),
  ((-92, 0, 0, 0), (-95, 0, 1, 0), (-95, 0, 1, 0), -10913584),
  ((-1232, 0, 0, 0), (-1382, 0, 49, 0), (-1382, 0, 49, 0), -154642855),
  ((-248, 0, 0, 0), (-316, 25, 7, 0), (-316, 25, 7, 0), -33511271),
  ((-1076, 0, 0, 0), (-1370, 102, 36, 0), (-1370, 102, 36, 0), -145334932),
  ((-41, 0, 0, 0), (-41, 0, 0, 0), (-41, 0, 5, 0), -4758743),
  ((-1330, 0, 16, 0), (-1377, 0, 31, 0), (-1330, 0, 11, 0), -156249117),
  ((-686, 0, 8, 0), (-762, 0, 49, 0), (-738, 0, 25, 0), -84611234),
  ((-685, 0, 8, 0), (-762, 0, 50, 0), (-739, 0, 25, 0), -84611233),
  ((-685, 0, 8, 0), (-866, 64, 26, 0), (-843, 63, 21, 0), -90766671),
  ((-686, 0, 8, 0), (-867, 64, 26, 0), (-843, 64, 22, 0), -90824044),
  ((-738, 0, 25, 0), (-815, 0, 68, 0), (-738, 0, 25, 0), -87696446),
  ((-739, 0, 25, 0), (-815, 0, 67, 0), (-739, 0, 25, 0), -87815282),
  ((-738, 0, 25, 0), (-919, 81, 28, 0), (-843, 63, 21, 0), -93888204),
  ((-739, 0, 25, 0), (-920, 81, 28, 0), (-843, 64, 22, 0), -93944302),
  ((-843, 63, 21, 0), (-1024, 124, 47, 0), (-843, 63, 21, 0), -100171024),
  ((-843, 64, 22, 0), (-1024, 125, 48, 0), (-843, 64, 22, 0), -100174115),
  ((-709, 0, 15, 0), (-709, 0, 15, 0), (-709, 0, 15, 0), -82327617),
  ((-709, 0, 16, 0), (-709, 0, 16, 0), (-709, 0, 16, 0), -82327614),
  ((-709, 0, 15, 0), (-762, 0, 49, 0), (-762, 0, 49, 0), -86430385),
  ((-709, 0, 16, 0), (-762, 0, 50, 0), (-762, 0, 50, 0), -86430382),
  ((-348, 0, 0, 0), (-425, 31, 13, 0), (-425, 31, 13, 0), -45921701),
  ((-1070, 0, 31, 0), (-1308, 97, 39, 0), (-1308, 97, 39, 0), -141269714),
  ((-267, 0, 27, 0), (-299, 0, 25, 0), (-292, 0, 6, 0), -33205449),
  ((-1257, 0, 72, 0), (-1331, 0, 110, 0), (-1232, 0, 93, 0), -147854107),
  ((-762, 0, 49, 0), (-919, 81, 28, 0), (-866, 64, 26, 0), -96735038),
  ((-762, 0, 50, 0), (-920, 81, 28, 0), (-867, 64, 26, 0), -96794877),
  ((-867, 64, 26, 0), (-1024, 124, 48, 0), (-866, 64, 26, 0), -102961654),
  ((-866, 64, 26, 0), (-1024, 125, 47, 0), (-867, 64, 26, 0), -102961686),
  ((-815, 0, 67, 0), (-815, 0, 67, 0), (-815, 0, 67, 0), -94635969),
  ((-815, 0, 68, 0), (-815, 0, 68, 0), (-815, 0, 68, 0), -94635966),
  ((-815, 0, 67, 0), (-919, 81, 28, 0), (-919, 81, 28, 0), -102496386),
  ((-815, 0, 68, 0), (-920, 81, 28, 0), (-920, 81, 28, 0), -102563023),
  ((-702, 81, 5, 0), (-751, 3, 82, 0), (-709, 70, 8, 0), -83677567),
  ((-1137, 81, 51, 0), (-1297, 246, 13, 0), (-1130, 92, 48, 0), -134200253),
  ((-1024, 124, 47, 0), (-1024, 124, 47, 0), (-1024, 124, 47, 0), -111831322),
  ((-1024, 125, 48, 0), (-1024, 125, 48, 0), (-1024, 125, 48, 0), -111320697)]
theorem prw_ok : rowsOK (tbOf 33 T32.rows) prw = true := by decide +kernel
theorem prow (i : ℕ) (hi : i < prw.length) : TileBound c0 prw[i].1 prw[i].2.1 prw[i].2.2.1 prw[i].2.2.2 :=
  rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) prw_ok _ (List.getElem_mem hi)

/-- the 20 tile bounds -/
structure Prices : Prop where
  t444 : TileBound c0 (-1324, 0, 0, 0) (-1324, 0, 0, 0) (-1324, 0, 0, 0) (-153674032)
  t445 : TileBound c0 (-1324, 0, 0, 0) (-1371, 0, 16, 0) (-1371, 0, 16, 0) (-157378564)
  t446 : TileBound c0 (-1324, 0, 0, 0) (-1477, 0, 50, 0) (-1477, 0, 50, 0) (-165556439)
  t447 : TileBound c0 (-1324, 0, 0, 0) (-1686, 127, 43, 0) (-1686, 127, 43, 0) (-178846203)
  t455 : TileBound c0 (-1371, 0, 16, 0) (-1418, 0, 31, 0) (-1371, 0, 16, 0) (-161007860)
  t456 : TileBound c0 (-1371, 0, 16, 0) (-1524, 0, 99, 0) (-1477, 0, 50, 0) (-169222467)
  t457 : TileBound c0 (-1371, 0, 16, 0) (-1733, 128, 52, 0) (-1686, 127, 43, 0) (-181590715)
  t466 : TileBound c0 (-1477, 0, 50, 0) (-1630, 0, 135, 0) (-1477, 0, 50, 0) (-175511728)
  t467 : TileBound c0 (-1477, 0, 50, 0) (-1839, 162, 56, 0) (-1686, 127, 43, 0) (-187832506)
  t477 : TileBound c0 (-1686, 127, 43, 0) (-2048, 249, 95, 0) (-1686, 127, 43, 0) (-200345139)
  t555 : TileBound c0 (-1418, 0, 31, 0) (-1418, 0, 31, 0) (-1418, 0, 31, 0) (-164655231)
  t556 : TileBound c0 (-1418, 0, 31, 0) (-1524, 0, 99, 0) (-1524, 0, 99, 0) (-172860767)
  t557 : TileBound c0 (-1418, 0, 31, 0) (-1733, 128, 52, 0) (-1733, 128, 52, 0) (-187191415)
  t566 : TileBound c0 (-1524, 0, 99, 0) (-1630, 0, 135, 0) (-1524, 0, 99, 0) (-181059556)
  t567 : TileBound c0 (-1524, 0, 99, 0) (-1839, 162, 56, 0) (-1733, 128, 52, 0) (-193529915)
  t577 : TileBound c0 (-1733, 128, 52, 0) (-2048, 249, 95, 0) (-1733, 128, 52, 0) (-205923340)
  t666 : TileBound c0 (-1630, 0, 135, 0) (-1630, 0, 135, 0) (-1630, 0, 135, 0) (-189271935)
  t667 : TileBound c0 (-1630, 0, 135, 0) (-1839, 162, 56, 0) (-1839, 162, 56, 0) (-205059409)
  t677 : TileBound c0 (-1839, 162, 56, 0) (-2048, 249, 95, 0) (-1839, 162, 56, 0) (-217877820)
  t777 : TileBound c0 (-2048, 249, 95, 0) (-2048, 249, 95, 0) (-2048, 249, 95, 0) (-223152019)

theorem prices : Prices where
  t444 := ((prow 0 (by decide)).add (prow 1 (by decide))).cast (by decide +kernel)
  t445 := ((prow 2 (by decide)).add (prow 3 (by decide))).cast (by decide +kernel)
  t446 := ((prow 4 (by decide)).add (prow 5 (by decide))).cast (by decide +kernel)
  t447 := ((prow 6 (by decide)).add (prow 7 (by decide))).cast (by decide +kernel)
  t455 := ((prow 8 (by decide)).add (prow 9 (by decide))).cast (by decide +kernel)
  t456 := ((prow 10 (by decide)).add (prow 11 (by decide))).cast (by decide +kernel)
  t457 := ((prow 12 (by decide)).add (prow 13 (by decide))).cast (by decide +kernel)
  t466 := ((prow 14 (by decide)).add (prow 15 (by decide))).cast (by decide +kernel)
  t467 := ((prow 16 (by decide)).add (prow 17 (by decide))).cast (by decide +kernel)
  t477 := ((prow 18 (by decide)).add (prow 19 (by decide))).cast (by decide +kernel)
  t555 := ((prow 20 (by decide)).add (prow 21 (by decide))).cast (by decide +kernel)
  t556 := ((prow 22 (by decide)).add (prow 23 (by decide))).cast (by decide +kernel)
  t557 := ((prow 24 (by decide)).add (prow 25 (by decide))).cast (by decide +kernel)
  t566 := ((prow 26 (by decide)).add (prow 27 (by decide))).cast (by decide +kernel)
  t567 := ((prow 28 (by decide)).add (prow 29 (by decide))).cast (by decide +kernel)
  t577 := ((prow 30 (by decide)).add (prow 31 (by decide))).cast (by decide +kernel)
  t666 := ((prow 32 (by decide)).add (prow 33 (by decide))).cast (by decide +kernel)
  t667 := ((prow 34 (by decide)).add (prow 35 (by decide))).cast (by decide +kernel)
  t677 := ((prow 36 (by decide)).add (prow 37 (by decide))).cast (by decide +kernel)
  t777 := ((prow 38 (by decide)).add (prow 39 (by decide))).cast (by decide +kernel)

theorem Prices.tile (h : Prices) (i j k : ℕ) (h4 : 4 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (h7 : k ≤ 7) : DegTile c0 pw pn pq pM i j k := by
  have hj7 : j ≤ 7 := hjk.trans h7
  have hi7 : i ≤ 7 := hij.trans hj7
  interval_cases i <;> interval_cases j <;> interval_cases k
  · exact h.t444
  · exact h.t445
  · exact h.t446
  · exact h.t447
  · exact h.t455
  · exact h.t456
  · exact h.t457
  · exact h.t466
  · exact h.t467
  · exact h.t477
  · exact h.t555
  · exact h.t556
  · exact h.t557
  · exact h.t566
  · exact h.t567
  · exact h.t577
  · exact h.t666
  · exact h.t667
  · exact h.t677
  · exact h.t777

/-- with `π < 3.14159265358979323847` -/
theorem pi_floor {w v : ℤ} (hw : w ≤ 0) (h : v * 10 ^ 20 ≤ w * (2 * 314159265358979323847 * 2 ^ 16)) : (v : ℝ) ≤ 2 * Real.pi * w * 2 ^ 16 := by
  have p := Real.pi_lt_d20
  have w0 : (w : ℝ) ≤ 0 := by exact_mod_cast hw
  have h' : (v : ℝ) * 10 ^ 20 ≤ w * (2 * 314159265358979323847 * 2 ^ 16) := by exact_mod_cast h
  nlinarith

/-- **The inequality for the search.** Every tile is counted three times on the right (once for each dart). -/
theorem prices_sum {T : Atlas 16} {Y : Fin 16 → V} {R g : Fin 16 → Fin 16 → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) :
    3 * ∑ v, pV (T.nbr v).card ≤ ∑ x, ∑ u ∈ T.nbr x, pM (T.nbr x).card (T.nbr u).card (T.nbr (T.turn x u)).card := by
  have ns : ∀ i j, pn i j = pn j i := fun i j => by unfold pn; rw [add_comm]
  have qs : ∀ i j, pq i j = pq j i := fun i j => by unfold pq; rw [add_comm]
  refine sum_prices H.sphere.toRegular H.toMetric s c0_lt_one (fun v => ⟨four_le H s v, le_seven H s v⟩) ns qs (fun i j => ?_) (fun i j => ?_)
    (DegTile.of_sorted ns qs (fun i j k => ?_) (fun i j k => ?_) fun i j k h4 hij hjk h7 => prices.tile i j k h4 hij hjk h7) (fun d h4 h7 => ?_)
  · unfold pn pn'; split <;> norm_num
  · unfold pq pq'; split <;> norm_num
  · unfold pM; congr 1; ring
  · unfold pM; congr 1; ring
  · interval_cases d <;> exact pi_floor (by decide) (by decide +kernel)

end N16
