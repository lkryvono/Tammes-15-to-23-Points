import Tammes.DegRows
import N17.Main
import Tammes.GeoClique

/-! # `T(18) < d0`: no 18 points with inner products at most `c0`

The weights were found by worker X4 (`cert/work/x4/sat18.json`): -7 for degrees at most 5, -8 for degrees at least 6, convexity `3/2 (c0 - t)`. -/

namespace N17
open Tammes Hull27

/-- **The tile bounds that part E needs** (part B proves them), in the integer format, all with the tables `32 x 32` (`work/face/tab/r17_32_32`). Rows by worker X4;
the room is behind each line, in units of `M`. -/
structure Tiles17 : Prop where
  /-- no 18 points: weights -56 (degree at most 5) and -64 -/
  t0 : TileBound c0 (-112, 9, 0, 0) (-112, 9, 0, 0) (-112, 9, 0, 0) (-12930000)  -- 3280
  t1 : TileBound c0 (-112, 9, 0, 0) (-120, 9, 0, 0) (-120, 9, 0, 0) (-13546000)  -- 3152
  t2 : TileBound c0 (-128, 9, 0, 0) (-120, 9, 0, 0) (-120, 9, 0, 0) (-14148000)  -- 3449
  t3 : TileBound c0 (-128, 9, 0, 0) (-128, 9, 0, 0) (-128, 9, 0, 0) (-14778000)  -- 2912
  /-- the sum of the three angles -/
  area : TileBound c0 (-1, 0, 0, 0) (-1, 0, 0, 0) (-1, 0, 0, 0) (-115431)  -- 0
  /-- the star of a vertex of degree 3: weight -21 there, else -125; convexity and transfer at the rim -/
  r0 : TileBound c0 (-146, 0, 0, 0) (-250, 38, 0, -34) (-146, 0, 0, 0) (-19359090)  -- 8
  r1 : TileBound c0 (-250, 38, 0, 34) (-250, 0, 0, 0) (-250, 0, 0, 0) (-27178200)  -- 20
  /-- the star of a vertex of degree at least 8: weight -22 there, else -13; convexity at the spokes -/
  h8 : TileBound c0 (-35, 2, 1, 0) (-26, 0, 0, 0) (-35, 2, 1, 0) (-3586700)  -- 79
  /-- two bounds for one angle, for the theorem that every 3-cycle is a tile -/
  c1 : TileBound c0 (-1, 0, 0, 0) (-1, 0, 0, 0) (0, 0, 0, 0) (-38339)  -- 119
  c2 : TileBound c0 (-250, 0, 0, 93) (-250, 0, 0, 0) (0, 0, 0, 0) 1605632  -- 24821

theorem c0_nonneg : (0 : ℝ) ≤ c0 := by unfold c0; norm_num
theorem c0_lt_one : c0 < 1 := by unfold c0; norm_num

/-- no 18 points -/
theorem Tiles17.none (h : Tiles17) : SNone 18 c0 :=
  none_of_rows (n0 := 18) (K := 6) (wl := -56) (wh := -64) (n := 9) (pl := -4309000) (ph := -4919000) (lam := 4674900) (mu := 3160400) c0_nonneg c0_lt_one
    (h.t0.mono (by decide +kernel)) (h.t1.mono (by decide +kernel)) (h.t2.mono (by decide +kernel)) (h.t3.mono (by decide +kernel)) (by decide +kernel)

variable {T : Atlas 17} {Y : Fin 17 → V} {R g : Fin 17 → Fin 17 → ℝ}

theorem Tiles17.four_le (h : Tiles17) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 17) : 4 ≤ (T.nbr v).card :=
  four_le_of_rows (w0 := -125) (w1 := -21) (n := 38) (q := 0) (b := -34) c0_lt_one h.area h.r0 h.r1 (by decide +kernel) H s v

theorem Tiles17.le_seven (h : Tiles17) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 17) : (T.nbr v).card ≤ 7 := by
  have : (T.nbr v).card < 8 :=
    lt_of_rows (k0 := 8) (A := 115431) (w0 := -13) (w1 := -22) (n := 2) (q := 1) (mc := -3586700) c0_lt_one h.area h.h8 (by decide +kernel) H s v
  omega

/-- the numbers for the theorem on 3-cycles (theorem `Tammes.IsHull.clique` of part A) -/
theorem cliqueNum : CliqueNum c0 (((38339 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) (((93 : ℤ) : ℝ) / ((250 : ℤ) : ℝ)) (((1605632 : ℤ) : ℝ) / (65536 * ((250 : ℤ) : ℝ))) := by
  constructor <;> norm_num [c0]

/-- no separating triangles -/
theorem Tiles17.clique (h : Tiles17) (H : IsHull T c0 Y R g) (s : Sep c0 Y) : Clique T :=
  H.clique s (fun v => h.four_le H s v) (CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.area h.c1 h.c2) cliqueNum

end N17
