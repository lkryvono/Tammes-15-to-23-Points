import Tammes.DegPrice
import N17.More

/-! # The price table of the search (worker X1, `cert/work/x1/trip.16.json`)

Weights by the degrees 4 to 7, convexity `n x + q x²` by the degrees of the ends of the edge, 20 kinds of tiles. Written by `work/E/mkprice.py`. -/

namespace N17
open Tammes Hull27 Finset

def pw : ℕ → ℤ | 4 => -699 | 5 => -746 | 6 => -851 | 7 => -1024 | _ => 0
/-- the sum of `4 ^ (degree - 4)`: the same for every order of the degrees -/
def pn' : ℕ → ℤ | 2 => 0 | 5 => 0 | 17 => 0 | 65 => 110 | 8 => 0 | 20 => 0 | 68 => 92 | 32 => 0 | 80 => 138 | 128 => 201 | _ => 0
def pq' : ℕ → ℤ | 2 => 0 | 5 => 16 | 17 => 49 | 65 => 51 | 8 => 31 | 20 => 98 | 68 => 67 | 32 => 130 | 80 => 65 | 128 => 99 | _ => 0
def pM' : ℕ → ℤ
  | 3 => -161372538  -- 4 4 4
  | 6 => -165055062  -- 4 4 5
  | 18 => -173113295  -- 4 4 6
  | 66 => -184148732  -- 4 4 7
  | 9 => -168673326  -- 4 5 5
  | 21 => -176756546  -- 4 5 6
  | 69 => -186889745  -- 4 5 7
  | 33 => -182917712  -- 4 6 6
  | 81 => -193064573  -- 4 6 7
  | 129 => -203332437  -- 4 7 7
  | 12 => -172291591  -- 5 5 5
  | 24 => -180374777  -- 5 5 6
  | 72 => -192476045  -- 5 5 7
  | 36 => -188455402  -- 5 6 6
  | 84 => -198701901  -- 5 6 7
  | 132 => -208899127  -- 5 7 7
  | 48 => -196541464  -- 6 6 6
  | 96 => -209857929  -- 6 6 7
  | 144 => -220639735  -- 6 7 7
  | 192 => -226517112  -- 7 7 7
  | _ => 0
/-- `pV d ≤ 2 π (pw d) 2¹⁶` -/
def pV : ℕ → ℤ | 4 => -287830608 | 5 => -307184025 | 6 => -350420383 | 7 => -421657429 | _ => 0
def pn (i j : ℕ) : ℤ := pn' (4 ^ (i - 4) + 4 ^ (j - 4))
def pq (i j : ℕ) : ℤ := pq' (4 ^ (i - 4) + 4 ^ (j - 4))
def pM (i j k : ℕ) : ℤ := pM' (4 ^ (i - 4) + 4 ^ (j - 4) + 4 ^ (k - 4))

/-- the 20 tile bounds (part B), tables `32 x 32` -/
structure Prices17 : Prop where
  t444 : TileBound c0 (-1398, 0, 0, 0) (-1398, 0, 0, 0) (-1398, 0, 0, 0) (-161372538)
  t445 : TileBound c0 (-1398, 0, 0, 0) (-1445, 0, 16, 0) (-1445, 0, 16, 0) (-165055062)
  t446 : TileBound c0 (-1398, 0, 0, 0) (-1550, 0, 49, 0) (-1550, 0, 49, 0) (-173113295)
  t447 : TileBound c0 (-1398, 0, 0, 0) (-1723, 110, 51, 0) (-1723, 110, 51, 0) (-184148732)
  t455 : TileBound c0 (-1445, 0, 16, 0) (-1492, 0, 31, 0) (-1445, 0, 16, 0) (-168673326)
  t456 : TileBound c0 (-1445, 0, 16, 0) (-1597, 0, 98, 0) (-1550, 0, 49, 0) (-176756546)
  t457 : TileBound c0 (-1445, 0, 16, 0) (-1770, 92, 67, 0) (-1723, 110, 51, 0) (-186889745)
  t466 : TileBound c0 (-1550, 0, 49, 0) (-1702, 0, 130, 0) (-1550, 0, 49, 0) (-182917712)
  t467 : TileBound c0 (-1550, 0, 49, 0) (-1875, 138, 65, 0) (-1723, 110, 51, 0) (-193064573)
  t477 : TileBound c0 (-1723, 110, 51, 0) (-2048, 201, 99, 0) (-1723, 110, 51, 0) (-203332437)
  t555 : TileBound c0 (-1492, 0, 31, 0) (-1492, 0, 31, 0) (-1492, 0, 31, 0) (-172291591)
  t556 : TileBound c0 (-1492, 0, 31, 0) (-1597, 0, 98, 0) (-1597, 0, 98, 0) (-180374777)
  t557 : TileBound c0 (-1492, 0, 31, 0) (-1770, 92, 67, 0) (-1770, 92, 67, 0) (-192476045)
  t566 : TileBound c0 (-1597, 0, 98, 0) (-1702, 0, 130, 0) (-1597, 0, 98, 0) (-188455402)
  t567 : TileBound c0 (-1597, 0, 98, 0) (-1875, 138, 65, 0) (-1770, 92, 67, 0) (-198701901)
  t577 : TileBound c0 (-1770, 92, 67, 0) (-2048, 201, 99, 0) (-1770, 92, 67, 0) (-208899127)
  t666 : TileBound c0 (-1702, 0, 130, 0) (-1702, 0, 130, 0) (-1702, 0, 130, 0) (-196541464)
  t667 : TileBound c0 (-1702, 0, 130, 0) (-1875, 138, 65, 0) (-1875, 138, 65, 0) (-209857929)
  t677 : TileBound c0 (-1875, 138, 65, 0) (-2048, 201, 99, 0) (-1875, 138, 65, 0) (-220639735)
  t777 : TileBound c0 (-2048, 201, 99, 0) (-2048, 201, 99, 0) (-2048, 201, 99, 0) (-226517112)

theorem Prices17.tile (h : Prices17) (i j k : ℕ) (h4 : 4 ≤ i) (hij : i ≤ j) (hjk : j ≤ k) (h7 : k ≤ 7) : DegTile c0 pw pn pq pM i j k := by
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
theorem Prices17.sum (h : Prices17) {T : Atlas 17} {Y : Fin 17 → V} {R g : Fin 17 → Fin 17 → ℝ} (H : IsHull T c0 Y R g) (s : Sep c0 Y)
    (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    3 * ∑ v, pV (T.nbr v).card ≤ ∑ x, ∑ u ∈ T.nbr x, pM (T.nbr x).card (T.nbr u).card (T.nbr (T.turn x u)).card := by
  have ns : ∀ i j, pn i j = pn j i := fun i j => by unfold pn; rw [add_comm]
  have qs : ∀ i j, pq i j = pq j i := fun i j => by unfold pq; rw [add_comm]
  refine sum_prices H.sphere.toRegular H.toMetric s c0_lt_one deg ns qs (fun i j => ?_) (fun i j => ?_)
    (DegTile.of_sorted ns qs (fun i j k => ?_) (fun i j k => ?_) fun i j k h4 hij hjk h7 => h.tile i j k h4 hij hjk h7) (fun d h4 h7 => ?_)
  · unfold pn pn'; split <;> norm_num
  · unfold pq pq'; split <;> norm_num
  · unfold pM; congr 1; ring
  · unfold pM; congr 1; ring
  · interval_cases d <;> exact pi_floor (by decide) (by decide +kernel)

end N17
