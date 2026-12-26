import Tammes.DegPrice
import N18.More

/-! # 18 points: the price table of the search (worker X1, `cert/work/x1/n18/trip.json`)

Weights by the degrees 4 to 7, convexity `n x + q x²` by the degrees of the ends of the edge, 20 kinds of tiles, each the sum of two rows. Written by `work/E/mkprice2.py`. -/

namespace N18
open Tammes Tammes.CertK Hull27 Finset
set_option maxRecDepth 100000

def pw : ℕ → ℤ | 4 => -718 | 5 => -762 | 6 => -861 | 7 => -1024 | _ => 0
/-- the sum of `4 ^ (degree - 4)`: the same for every order of the degrees -/
def pn' : ℕ → ℤ | 2 => 0 | 5 => 0 | 17 => 0 | 65 => 103 | 8 => 0 | 20 => 0 | 68 => 88 | 32 => 0 | 80 => 129 | 128 => 186 | _ => 0
def pq' : ℕ → ℤ | 2 => 0 | 5 => 15 | 17 => 46 | 65 => 46 | 8 => 29 | 20 => 90 | 68 => 60 | 32 => 121 | 80 => 59 | 128 => 90 | _ => 0
def pM' : ℕ → ℤ
  | 3 => -164588576  -- 4 4 4
  | 6 => -168012130  -- 4 4 5
  | 18 => -175579430  -- 4 4 6
  | 66 => -185916711  -- 4 4 7
  | 9 => -171375417  -- 4 5 5
  | 21 => -178942687  -- 4 5 6
  | 69 => -188415208  -- 4 5 7
  | 33 => -184712506  -- 4 6 6
  | 81 => -194179414  -- 4 6 7
  | 129 => -203768802  -- 4 7 7
  | 12 => -174738705  -- 5 5 5
  | 24 => -182305945  -- 5 5 6
  | 72 => -193609998  -- 5 5 7
  | 36 => -189858778  -- 5 6 6
  | 84 => -199427820  -- 5 6 7
  | 132 => -208955200  -- 5 7 7
  | 48 => -197440713  -- 6 6 6
  | 96 => -209899362  -- 6 6 7
  | 144 => -219979054  -- 6 7 7
  | 192 => -225437622  -- 7 7 7
  | _ => 0
/-- `pV d ≤ 2 π (pw d) 2¹⁶` -/
def pV : ℕ → ℤ | 4 => -295654330 | 5 => -313772423 | 6 => -354538131 | 7 => -421657429 | _ => 0
def pn (i j : ℕ) : ℤ := pn' (4 ^ (i - 4) + 4 ^ (j - 4))
def pq (i j : ℕ) : ℤ := pq' (4 ^ (i - 4) + 4 ^ (j - 4))
def pM (i j k : ℕ) : ℤ := pM' (4 ^ (i - 4) + 4 ^ (j - 4) + 4 ^ (k - 4))

def prw : List Row := [
  ((-718, 0, 0, 0), (-718, 0, 0, 0), (-718, 0, 0, 0), -82294288),
  ((-718, 0, 0, 0), (-718, 0, 0, 0), (-718, 0, 0, 0), -82294288),
  ((-103, 0, 0, 0), (-112, 0, 4, 0), (-110, 0, 2, 0), -12421272),
  ((-1333, 0, 0, 0), (-1368, 0, 11, 0), (-1370, 0, 13, 0), -155590858),
  ((-718, 0, 0, 0), (-789, 0, 23, 0), (-789, 0, 23, 0), -87751496),
  ((-718, 0, 0, 0), (-790, 0, 23, 0), (-790, 0, 23, 0), -87827934),
  ((-316, 0, 0, 0), (-376, 15, 14, 0), (-376, 15, 14, 0), -40482761),
  ((-1120, 0, 0, 0), (-1366, 88, 32, 0), (-1366, 88, 32, 0), -145433950),
  ((-138, 0, 7, 0), (-145, 0, 5, 0), (-138, 0, 15, 0), -16090310),
  ((-1342, 0, 8, 0), (-1379, 0, 24, 0), (-1342, 0, 0, 0), -155285107),
  ((-218, 0, 13, 0), (-244, 0, 13, 0), (-242, 0, 8, 0), -26906360),
  ((-1262, 0, 2, 0), (-1379, 0, 77, 0), (-1337, 0, 38, 0), -152036327),
  ((-740, 0, 7, 0), (-893, 44, 30, 0), (-871, 51, 23, 0), -94207621),
  ((-740, 0, 8, 0), (-893, 44, 30, 0), (-871, 52, 23, 0), -94207587),
  ((-789, 0, 23, 0), (-861, 0, 61, 0), (-789, 0, 23, 0), -92297825),
  ((-790, 0, 23, 0), (-861, 0, 60, 0), (-790, 0, 23, 0), -92414681),
  ((-789, 0, 23, 0), (-942, 64, 30, 0), (-871, 51, 23, 0), -97061904),
  ((-790, 0, 23, 0), (-943, 65, 29, 0), (-871, 52, 23, 0), -97117510),
  ((-871, 51, 23, 0), (-1024, 93, 45, 0), (-871, 51, 23, 0), -101884430),
  ((-871, 52, 23, 0), (-1024, 93, 45, 0), (-871, 52, 23, 0), -101884372),
  ((-762, 0, 14, 0), (-762, 0, 14, 0), (-762, 0, 14, 0), -87369354),
  ((-762, 0, 15, 0), (-762, 0, 15, 0), (-762, 0, 15, 0), -87369351),
  ((-762, 0, 14, 0), (-811, 0, 45, 0), (-811, 0, 45, 0), -91114754),
  ((-762, 0, 15, 0), (-812, 0, 45, 0), (-812, 0, 45, 0), -91191191),
  ((-762, 0, 14, 0), (-893, 44, 30, 0), (-893, 44, 30, 0), -96805000),
  ((-762, 0, 15, 0), (-893, 44, 30, 0), (-893, 44, 30, 0), -96804998),
  ((-378, 0, 19, 0), (-379, 0, 27, 0), (-336, 0, 35, 0), -41761563),
  ((-1245, 0, 71, 0), (-1343, 0, 94, 0), (-1287, 0, 55, 0), -148097215),
  ((-812, 0, 45, 0), (-942, 64, 29, 0), (-893, 44, 30, 0), -99743269),
  ((-811, 0, 45, 0), (-943, 65, 30, 0), (-893, 44, 30, 0), -99684551),
  ((-893, 44, 30, 0), (-1024, 93, 45, 0), (-893, 44, 30, 0), -104477600),
  ((-893, 44, 30, 0), (-1024, 93, 45, 0), (-893, 44, 30, 0), -104477600),
  ((-861, 0, 60, 0), (-861, 0, 60, 0), (-861, 0, 60, 0), -98720358),
  ((-861, 0, 61, 0), (-861, 0, 61, 0), (-861, 0, 61, 0), -98720355),
  ((-541, 0, 53, 0), (-590, 42, 18, 0), (-590, 42, 18, 0), -65775064),
  ((-1181, 0, 68, 0), (-1295, 87, 41, 0), (-1295, 87, 41, 0), -144124298),
  ((-943, 65, 29, 0), (-1024, 93, 45, 0), (-942, 64, 30, 0), -109989527),
  ((-942, 64, 30, 0), (-1024, 93, 45, 0), (-943, 65, 29, 0), -109989527),
  ((-1024, 93, 45, 0), (-1024, 93, 45, 0), (-1024, 93, 45, 0), -112718811),
  ((-1024, 93, 45, 0), (-1024, 93, 45, 0), (-1024, 93, 45, 0), -112718811)]
theorem prw_ok : rowsOK (tbOf 33 T32.rows) prw = true := by decide +kernel
theorem prow (i : ℕ) (hi : i < prw.length) : TileBound c0 prw[i].1 prw[i].2.1 prw[i].2.2.1 prw[i].2.2.2 :=
  rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) prw_ok _ (List.getElem_mem hi)

/-- the 20 tile bounds -/
structure Prices : Prop where
  t444 : TileBound c0 (-1436, 0, 0, 0) (-1436, 0, 0, 0) (-1436, 0, 0, 0) (-164588576)
  t445 : TileBound c0 (-1436, 0, 0, 0) (-1480, 0, 15, 0) (-1480, 0, 15, 0) (-168012130)
  t446 : TileBound c0 (-1436, 0, 0, 0) (-1579, 0, 46, 0) (-1579, 0, 46, 0) (-175579430)
  t447 : TileBound c0 (-1436, 0, 0, 0) (-1742, 103, 46, 0) (-1742, 103, 46, 0) (-185916711)
  t455 : TileBound c0 (-1480, 0, 15, 0) (-1524, 0, 29, 0) (-1480, 0, 15, 0) (-171375417)
  t456 : TileBound c0 (-1480, 0, 15, 0) (-1623, 0, 90, 0) (-1579, 0, 46, 0) (-178942687)
  t457 : TileBound c0 (-1480, 0, 15, 0) (-1786, 88, 60, 0) (-1742, 103, 46, 0) (-188415208)
  t466 : TileBound c0 (-1579, 0, 46, 0) (-1722, 0, 121, 0) (-1579, 0, 46, 0) (-184712506)
  t467 : TileBound c0 (-1579, 0, 46, 0) (-1885, 129, 59, 0) (-1742, 103, 46, 0) (-194179414)
  t477 : TileBound c0 (-1742, 103, 46, 0) (-2048, 186, 90, 0) (-1742, 103, 46, 0) (-203768802)
  t555 : TileBound c0 (-1524, 0, 29, 0) (-1524, 0, 29, 0) (-1524, 0, 29, 0) (-174738705)
  t556 : TileBound c0 (-1524, 0, 29, 0) (-1623, 0, 90, 0) (-1623, 0, 90, 0) (-182305945)
  t557 : TileBound c0 (-1524, 0, 29, 0) (-1786, 88, 60, 0) (-1786, 88, 60, 0) (-193609998)
  t566 : TileBound c0 (-1623, 0, 90, 0) (-1722, 0, 121, 0) (-1623, 0, 90, 0) (-189858778)
  t567 : TileBound c0 (-1623, 0, 90, 0) (-1885, 129, 59, 0) (-1786, 88, 60, 0) (-199427820)
  t577 : TileBound c0 (-1786, 88, 60, 0) (-2048, 186, 90, 0) (-1786, 88, 60, 0) (-208955200)
  t666 : TileBound c0 (-1722, 0, 121, 0) (-1722, 0, 121, 0) (-1722, 0, 121, 0) (-197440713)
  t667 : TileBound c0 (-1722, 0, 121, 0) (-1885, 129, 59, 0) (-1885, 129, 59, 0) (-209899362)
  t677 : TileBound c0 (-1885, 129, 59, 0) (-2048, 186, 90, 0) (-1885, 129, 59, 0) (-219979054)
  t777 : TileBound c0 (-2048, 186, 90, 0) (-2048, 186, 90, 0) (-2048, 186, 90, 0) (-225437622)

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
theorem prices_sum {T : Atlas 18} {Y : Fin 18 → V} {R g : Fin 18 → Fin 18 → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) :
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

end N18
