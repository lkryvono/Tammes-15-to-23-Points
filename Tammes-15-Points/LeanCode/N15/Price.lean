import Tammes.DegPrice
import N15.More

/-! # 15 points: the price table of the search (worker X1, `cert/work/x1/n15/trip.json`)

Weights by the degrees 4 to 7, convexity `n x + q x²` by the degrees of the ends of the edge, 20 kinds of tiles, each the sum of two rows. Written by `work/E/mkprice2.py`. -/

namespace N15
open Tammes Tammes.CertK Hull27 Finset
set_option maxRecDepth 100000

def pw : ℕ → ℤ | 4 => -504 | 5 => -542 | 6 => -630 | 7 => -815 | _ => 0
/-- the sum of `4 ^ (degree - 4)`: the same for every order of the degrees -/
def pn' : ℕ → ℤ | 2 => 0 | 5 => 0 | 17 => 0 | 65 => 106 | 8 => 0 | 20 => 0 | 68 => 108 | 32 => 0 | 80 => 132 | 128 => 185 | _ => 0
def pq' : ℕ → ℤ | 2 => 0 | 5 => 13 | 17 => 42 | 65 => 37 | 8 => 26 | 20 => 84 | 68 => 43 | 32 => 112 | 80 => 49 | 128 => 98 | _ => 0
def pM' : ℕ → ℤ
  | 3 => -117813024  -- 4 4 4
  | 6 => -120827305  -- 4 4 5
  | 18 => -127677270  -- 4 4 6
  | 66 => -139397598  -- 4 4 7
  | 9 => -123790900  -- 4 5 5
  | 21 => -130650765  -- 4 5 6
  | 69 => -141688889  -- 4 5 7
  | 33 => -135929360  -- 4 6 6
  | 81 => -146904179  -- 4 6 7
  | 129 => -158083186  -- 4 7 7
  | 12 => -126753126  -- 5 5 5
  | 24 => -133612962  -- 5 5 6
  | 72 => -146275394  -- 5 5 7
  | 36 => -140451236  -- 5 6 6
  | 84 => -151588564  -- 5 6 7
  | 132 => -162663512  -- 5 7 7
  | 48 => -147332724  -- 6 6 6
  | 96 => -161351942  -- 6 6 7
  | 144 => -172810964  -- 6 7 7
  | 192 => -179482854  -- 7 7 7
  | _ => 0
/-- `pV d ≤ 2 π (pw d) 2¹⁶` -/
def pV : ℕ → ℤ | 4 => -207534516 | 5 => -223181960 | 6 => -259418145 | 7 => -335596489 | _ => 0
def pn (i j : ℕ) : ℤ := pn' (4 ^ (i - 4) + 4 ^ (j - 4))
def pq (i j : ℕ) : ℤ := pq' (4 ^ (i - 4) + 4 ^ (j - 4))
def pM (i j k : ℕ) : ℤ := pM' (4 ^ (i - 4) + 4 ^ (j - 4) + 4 ^ (k - 4))

def prw : List Row := [
  ((-504, 0, 0, 0), (-504, 0, 0, 0), (-504, 0, 0, 0), -58906512),
  ((-504, 0, 0, 0), (-504, 0, 0, 0), (-504, 0, 0, 0), -58906512),
  ((0, 0, 0, 0), (0, 0, 0, 0), (0, 0, 0, 0), 0),
  ((-1008, 0, 0, 0), (-1046, 0, 13, 0), (-1046, 0, 13, 0), -120827305),
  ((-504, 0, 0, 0), (-567, 0, 21, 0), (-567, 0, 21, 0), -63838635),
  ((-504, 0, 0, 0), (-567, 0, 21, 0), (-567, 0, 21, 0), -63838635),
  ((-504, 0, 0, 0), (-659, 53, 18, 0), (-659, 53, 19, 0), -69668005),
  ((-504, 0, 0, 0), (-660, 53, 19, 0), (-660, 53, 18, 0), -69729593),
  ((-523, 0, 6, 0), (-542, 0, 13, 0), (-523, 0, 6, 0), -61895451),
  ((-523, 0, 7, 0), (-542, 0, 13, 0), (-523, 0, 7, 0), -61895449),
  ((-523, 0, 6, 0), (-586, 0, 42, 0), (-567, 0, 21, 0), -65325383),
  ((-523, 0, 7, 0), (-586, 0, 42, 0), (-567, 0, 21, 0), -65325382),
  ((-523, 0, 6, 0), (-678, 54, 21, 0), (-659, 53, 18, 0), -70812106),
  ((-523, 0, 7, 0), (-679, 54, 22, 0), (-660, 53, 19, 0), -70876783),
  ((-567, 0, 21, 0), (-630, 0, 56, 0), (-567, 0, 21, 0), -67964680),
  ((-567, 0, 21, 0), (-630, 0, 56, 0), (-567, 0, 21, 0), -67964680),
  ((-567, 0, 21, 0), (-722, 66, 24, 0), (-659, 53, 18, 0), -73419750),
  ((-567, 0, 21, 0), (-723, 66, 25, 0), (-660, 53, 19, 0), -73484429),
  ((-659, 53, 18, 0), (-815, 93, 49, 0), (-659, 53, 18, 0), -78981642),
  ((-660, 53, 19, 0), (-815, 92, 49, 0), (-660, 53, 19, 0), -79101544),
  ((-542, 0, 13, 0), (-542, 0, 13, 0), (-542, 0, 13, 0), -63376563),
  ((-542, 0, 13, 0), (-542, 0, 13, 0), (-542, 0, 13, 0), -63376563),
  ((-542, 0, 13, 0), (-586, 0, 42, 0), (-586, 0, 42, 0), -66806481),
  ((-542, 0, 13, 0), (-586, 0, 42, 0), (-586, 0, 42, 0), -66806481),
  ((-542, 0, 13, 0), (-678, 54, 21, 0), (-678, 54, 22, 0), -73106903),
  ((-542, 0, 13, 0), (-679, 54, 22, 0), (-679, 54, 21, 0), -73168491),
  ((-586, 0, 42, 0), (-630, 0, 56, 0), (-586, 0, 42, 0), -70225618),
  ((-586, 0, 42, 0), (-630, 0, 56, 0), (-586, 0, 42, 0), -70225618),
  ((-586, 0, 42, 0), (-722, 66, 24, 0), (-678, 54, 21, 0), -75764040),
  ((-586, 0, 42, 0), (-723, 66, 25, 0), (-679, 54, 22, 0), -75824524),
  ((-678, 54, 21, 0), (-815, 92, 49, 0), (-678, 54, 21, 0), -81273059),
  ((-679, 54, 22, 0), (-815, 93, 49, 0), (-679, 54, 22, 0), -81390453),
  ((-630, 0, 56, 0), (-630, 0, 56, 0), (-630, 0, 56, 0), -73666362),
  ((-630, 0, 56, 0), (-630, 0, 56, 0), (-630, 0, 56, 0), -73666362),
  ((-148, 0, 1, 0), (-169, 15, 6, 0), (-169, 15, 6, 0), -18905768),
  ((-1112, 0, 111, 0), (-1276, 117, 43, 0), (-1276, 117, 43, 0), -142446174),
  ((-284, 32, 7, 0), (-342, 80, 2, 0), (-284, 32, 7, 0), -33944352),
  ((-1161, 100, 42, 0), (-1288, 105, 96, 0), (-1161, 100, 42, 0), -138866612),
  ((-815, 92, 49, 0), (-815, 92, 49, 0), (-815, 92, 49, 0), -89846958),
  ((-815, 93, 49, 0), (-815, 93, 49, 0), (-815, 93, 49, 0), -89635896)]
theorem prw_ok : rowsOK (tbOf 33 T32.rows) prw = true := by decide +kernel
theorem prow (i : ℕ) (hi : i < prw.length) : TileBound c0 prw[i].1 prw[i].2.1 prw[i].2.2.1 prw[i].2.2.2 :=
  rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) prw_ok _ (List.getElem_mem hi)

/-- the 20 tile bounds -/
structure Prices : Prop where
  t444 : TileBound c0 (-1008, 0, 0, 0) (-1008, 0, 0, 0) (-1008, 0, 0, 0) (-117813024)
  t445 : TileBound c0 (-1008, 0, 0, 0) (-1046, 0, 13, 0) (-1046, 0, 13, 0) (-120827305)
  t446 : TileBound c0 (-1008, 0, 0, 0) (-1134, 0, 42, 0) (-1134, 0, 42, 0) (-127677270)
  t447 : TileBound c0 (-1008, 0, 0, 0) (-1319, 106, 37, 0) (-1319, 106, 37, 0) (-139397598)
  t455 : TileBound c0 (-1046, 0, 13, 0) (-1084, 0, 26, 0) (-1046, 0, 13, 0) (-123790900)
  t456 : TileBound c0 (-1046, 0, 13, 0) (-1172, 0, 84, 0) (-1134, 0, 42, 0) (-130650765)
  t457 : TileBound c0 (-1046, 0, 13, 0) (-1357, 108, 43, 0) (-1319, 106, 37, 0) (-141688889)
  t466 : TileBound c0 (-1134, 0, 42, 0) (-1260, 0, 112, 0) (-1134, 0, 42, 0) (-135929360)
  t467 : TileBound c0 (-1134, 0, 42, 0) (-1445, 132, 49, 0) (-1319, 106, 37, 0) (-146904179)
  t477 : TileBound c0 (-1319, 106, 37, 0) (-1630, 185, 98, 0) (-1319, 106, 37, 0) (-158083186)
  t555 : TileBound c0 (-1084, 0, 26, 0) (-1084, 0, 26, 0) (-1084, 0, 26, 0) (-126753126)
  t556 : TileBound c0 (-1084, 0, 26, 0) (-1172, 0, 84, 0) (-1172, 0, 84, 0) (-133612962)
  t557 : TileBound c0 (-1084, 0, 26, 0) (-1357, 108, 43, 0) (-1357, 108, 43, 0) (-146275394)
  t566 : TileBound c0 (-1172, 0, 84, 0) (-1260, 0, 112, 0) (-1172, 0, 84, 0) (-140451236)
  t567 : TileBound c0 (-1172, 0, 84, 0) (-1445, 132, 49, 0) (-1357, 108, 43, 0) (-151588564)
  t577 : TileBound c0 (-1357, 108, 43, 0) (-1630, 185, 98, 0) (-1357, 108, 43, 0) (-162663512)
  t666 : TileBound c0 (-1260, 0, 112, 0) (-1260, 0, 112, 0) (-1260, 0, 112, 0) (-147332724)
  t667 : TileBound c0 (-1260, 0, 112, 0) (-1445, 132, 49, 0) (-1445, 132, 49, 0) (-161351942)
  t677 : TileBound c0 (-1445, 132, 49, 0) (-1630, 185, 98, 0) (-1445, 132, 49, 0) (-172810964)
  t777 : TileBound c0 (-1630, 185, 98, 0) (-1630, 185, 98, 0) (-1630, 185, 98, 0) (-179482854)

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
theorem prices_sum {T : Atlas 15} {Y : Fin 15 → V} {R g : Fin 15 → Fin 15 → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y) :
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

end N15
