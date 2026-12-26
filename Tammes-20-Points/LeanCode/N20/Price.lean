import Tammes.DegPrice
import N20.More

/-! # 20 points: the price table of the search (worker X1, `cert/work/x1/n20/trip.json`)

Weights by the degrees 4 to 7, convexity `n x + q x²` by the degrees of the ends of the edge, 20 kinds of tiles, each the sum of two rows. Written by `work/E/mkprice2.py`. -/

namespace N20
open Tammes Tammes.CertK Hull27 Finset
set_option maxRecDepth 100000

def pw : ℕ → ℤ | 4 => -788 | 5 => -832 | 6 => -928 | 7 => -1024 | _ => 0
/-- the sum of `4 ^ (degree - 4)`: the same for every order of the degrees -/
def pn' : ℕ → ℤ | 2 => 0 | 5 => 0 | 17 => 0 | 65 => 0 | 8 => 0 | 20 => 0 | 68 => 23 | 32 => 0 | 80 => 55 | 128 => 105 | _ => 0
def pq' : ℕ → ℤ | 2 => 0 | 5 => 14 | 17 => 43 | 65 => 92 | 8 => 27 | 20 => 94 | 68 => 87 | 32 => 114 | 80 => 93 | 128 => 94 | _ => 0
def pM' : ℕ → ℤ
  | 3 => -178946920  -- 4 4 4
  | 6 => -182335308  -- 4 4 5
  | 18 => -189539377  -- 4 4 6
  | 66 => -195849120  -- 4 4 7
  | 9 => -185601507  -- 4 5 5
  | 21 => -192922666  -- 4 5 6
  | 69 => -198379755  -- 4 5 7
  | 33 => -198420448  -- 4 6 6
  | 81 => -203905013  -- 4 6 7
  | 129 => -209501231  -- 4 7 7
  | 12 => -188998703  -- 5 5 5
  | 24 => -196267689  -- 5 5 6
  | 72 => -203479684  -- 5 5 7
  | 36 => -203535074  -- 5 6 6
  | 84 => -209113384  -- 5 6 7
  | 132 => -214662080  -- 5 7 7
  | 48 => -210805994  -- 6 6 6
  | 96 => -218074427  -- 6 6 7
  | 144 => -225070359  -- 6 7 7
  | 192 => -232014578  -- 7 7 7
  | _ => 0
/-- `pV d ≤ 2 π (pw d) 2¹⁶` -/
def pV : ℕ → ℤ | 4 => -324478568 | 5 => -342596661 | 6 => -382127045 | 7 => -421657429 | _ => 0
def pn (i j : ℕ) : ℤ := pn' (4 ^ (i - 4) + 4 ^ (j - 4))
def pq (i j : ℕ) : ℤ := pq' (4 ^ (i - 4) + 4 ^ (j - 4))
def pM (i j k : ℕ) : ℤ := pM' (4 ^ (i - 4) + 4 ^ (j - 4) + 4 ^ (k - 4))

def prw : List Row := [
  ((-788, 0, 0, 0), (-788, 0, 0, 0), (-788, 0, 0, 0), -89473460),
  ((-788, 0, 0, 0), (-788, 0, 0, 0), (-788, 0, 0, 0), -89473460),
  ((-788, 0, 0, 0), (-810, 0, 7, 0), (-810, 0, 7, 0), -91167654),
  ((-788, 0, 0, 0), (-810, 0, 7, 0), (-810, 0, 7, 0), -91167654),
  ((-313, 0, 0, 0), (-336, 0, 7, 0), (-336, 0, 7, 0), -37271857),
  ((-1263, 0, 0, 0), (-1380, 0, 36, 0), (-1380, 0, 36, 0), -152267520),
  ((-788, 0, 0, 0), (-906, 0, 46, 0), (-906, 0, 46, 0), -97924560),
  ((-788, 0, 0, 0), (-906, 0, 46, 0), (-906, 0, 46, 0), -97924560),
  ((-289, 0, 14, 0), (-279, 0, 0, 0), (-268, 0, 14, 0), -31603063),
  ((-1331, 0, 0, 0), (-1385, 0, 27, 0), (-1352, 0, 0, 0), -153998444),
  ((-810, 0, 7, 0), (-880, 0, 47, 0), (-858, 0, 21, 0), -96461334),
  ((-810, 0, 7, 0), (-880, 0, 47, 0), (-858, 0, 22, 0), -96461332),
  ((-810, 0, 7, 0), (-928, 11, 43, 0), (-906, 0, 46, 0), -99183833),
  ((-810, 0, 7, 0), (-928, 12, 44, 0), (-906, 0, 46, 0), -99195922),
  ((-858, 0, 21, 0), (-928, 0, 57, 0), (-858, 0, 21, 0), -99210226),
  ((-858, 0, 22, 0), (-928, 0, 57, 0), (-858, 0, 22, 0), -99210222),
  ((-858, 0, 21, 0), (-976, 27, 46, 0), (-906, 0, 46, 0), -101946463),
  ((-858, 0, 22, 0), (-976, 28, 47, 0), (-906, 0, 46, 0), -101958550),
  ((-638, 0, 17, 0), (-657, 54, 16, 0), (-516, 0, 62, 0), -66715884),
  ((-1174, 0, 75, 0), (-1391, 51, 78, 0), (-1296, 0, 30, 0), -142785347),
  ((-832, 0, 13, 0), (-832, 0, 13, 0), (-832, 0, 13, 0), -94499353),
  ((-832, 0, 14, 0), (-832, 0, 14, 0), (-832, 0, 14, 0), -94499350),
  ((-832, 0, 13, 0), (-880, 0, 47, 0), (-880, 0, 47, 0), -98133845),
  ((-832, 0, 14, 0), (-880, 0, 47, 0), (-880, 0, 47, 0), -98133844),
  ((-832, 0, 13, 0), (-928, 11, 43, 0), (-928, 12, 44, 0), -101739847),
  ((-832, 0, 14, 0), (-928, 12, 44, 0), (-928, 11, 43, 0), -101739837),
  ((-880, 0, 47, 0), (-928, 0, 57, 0), (-880, 0, 47, 0), -101767537),
  ((-880, 0, 47, 0), (-928, 0, 57, 0), (-880, 0, 47, 0), -101767537),
  ((-880, 0, 47, 0), (-976, 27, 47, 0), (-928, 11, 43, 0), -104556682),
  ((-880, 0, 47, 0), (-976, 28, 46, 0), (-928, 12, 44, 0), -104556702),
  ((-662, 23, 9, 0), (-684, 84, 0, 0), (-542, 23, 57, 0), -69625672),
  ((-1194, 0, 78, 0), (-1364, 21, 94, 0), (-1314, 0, 30, 0), -145036408),
  ((-928, 0, 57, 0), (-928, 0, 57, 0), (-928, 0, 57, 0), -105402997),
  ((-928, 0, 57, 0), (-928, 0, 57, 0), (-928, 0, 57, 0), -105402997),
  ((-642, 0, 33, 0), (-669, 3, 39, 0), (-643, 1, 45, 0), -73978949),
  ((-1214, 0, 81, 0), (-1283, 52, 54, 0), (-1309, 54, 48, 0), -144095478),
  ((-976, 27, 47, 0), (-1024, 52, 47, 0), (-976, 27, 47, 0), -112539816),
  ((-976, 28, 46, 0), (-1024, 53, 47, 0), (-976, 28, 46, 0), -112530543),
  ((-1024, 52, 47, 0), (-1024, 52, 47, 0), (-1024, 52, 47, 0), -116063960),
  ((-1024, 53, 47, 0), (-1024, 53, 47, 0), (-1024, 53, 47, 0), -115950618)]
theorem prw_ok : rowsOK (tbOf 33 T32.rows) prw = true := by decide +kernel
theorem prow (i : ℕ) (hi : i < prw.length) : TileBound c0 prw[i].1 prw[i].2.1 prw[i].2.2.1 prw[i].2.2.2 :=
  rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) prw_ok _ (List.getElem_mem hi)

/-- the 20 tile bounds -/
structure Prices : Prop where
  t444 : TileBound c0 (-1576, 0, 0, 0) (-1576, 0, 0, 0) (-1576, 0, 0, 0) (-178946920)
  t445 : TileBound c0 (-1576, 0, 0, 0) (-1620, 0, 14, 0) (-1620, 0, 14, 0) (-182335308)
  t446 : TileBound c0 (-1576, 0, 0, 0) (-1716, 0, 43, 0) (-1716, 0, 43, 0) (-189539377)
  t447 : TileBound c0 (-1576, 0, 0, 0) (-1812, 0, 92, 0) (-1812, 0, 92, 0) (-195849120)
  t455 : TileBound c0 (-1620, 0, 14, 0) (-1664, 0, 27, 0) (-1620, 0, 14, 0) (-185601507)
  t456 : TileBound c0 (-1620, 0, 14, 0) (-1760, 0, 94, 0) (-1716, 0, 43, 0) (-192922666)
  t457 : TileBound c0 (-1620, 0, 14, 0) (-1856, 23, 87, 0) (-1812, 0, 92, 0) (-198379755)
  t466 : TileBound c0 (-1716, 0, 43, 0) (-1856, 0, 114, 0) (-1716, 0, 43, 0) (-198420448)
  t467 : TileBound c0 (-1716, 0, 43, 0) (-1952, 55, 93, 0) (-1812, 0, 92, 0) (-203905013)
  t477 : TileBound c0 (-1812, 0, 92, 0) (-2048, 105, 94, 0) (-1812, 0, 92, 0) (-209501231)
  t555 : TileBound c0 (-1664, 0, 27, 0) (-1664, 0, 27, 0) (-1664, 0, 27, 0) (-188998703)
  t556 : TileBound c0 (-1664, 0, 27, 0) (-1760, 0, 94, 0) (-1760, 0, 94, 0) (-196267689)
  t557 : TileBound c0 (-1664, 0, 27, 0) (-1856, 23, 87, 0) (-1856, 23, 87, 0) (-203479684)
  t566 : TileBound c0 (-1760, 0, 94, 0) (-1856, 0, 114, 0) (-1760, 0, 94, 0) (-203535074)
  t567 : TileBound c0 (-1760, 0, 94, 0) (-1952, 55, 93, 0) (-1856, 23, 87, 0) (-209113384)
  t577 : TileBound c0 (-1856, 23, 87, 0) (-2048, 105, 94, 0) (-1856, 23, 87, 0) (-214662080)
  t666 : TileBound c0 (-1856, 0, 114, 0) (-1856, 0, 114, 0) (-1856, 0, 114, 0) (-210805994)
  t667 : TileBound c0 (-1856, 0, 114, 0) (-1952, 55, 93, 0) (-1952, 55, 93, 0) (-218074427)
  t677 : TileBound c0 (-1952, 55, 93, 0) (-2048, 105, 94, 0) (-1952, 55, 93, 0) (-225070359)
  t777 : TileBound c0 (-2048, 105, 94, 0) (-2048, 105, 94, 0) (-2048, 105, 94, 0) (-232014578)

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
theorem prices_sum {T : Atlas 20} {Y : Fin 20 → V} {R g : Fin 20 → Fin 20 → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) :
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

end N20
