import Tammes.MainRow
import Tammes.MainGrid
import N17.T32
import N17.More
import N17.Price

/-! # The thirty tile bounds of case 17 (written by work/E/mkrows.py)

`Tiles17` (ten rows) and `Prices17` (twenty rows, each the sum of two rows with coefficients of sum at most 4095) from the table `32 x 32` in one evaluation. -/

namespace N17
open Tammes Tammes.CertK
set_option maxRecDepth 100000

def rws : List Row := [
  ((-112, 9, 0, 0), (-112, 9, 0, 0), (-112, 9, 0, 0), -12930000),
  ((-112, 9, 0, 0), (-120, 9, 0, 0), (-120, 9, 0, 0), -13546000),
  ((-128, 9, 0, 0), (-120, 9, 0, 0), (-120, 9, 0, 0), -14148000),
  ((-128, 9, 0, 0), (-128, 9, 0, 0), (-128, 9, 0, 0), -14778000),
  ((-1, 0, 0, 0), (-1, 0, 0, 0), (-1, 0, 0, 0), -115431),
  ((-146, 0, 0, 0), (-250, 38, 0, -34), (-146, 0, 0, 0), -19359090),
  ((-250, 38, 0, 34), (-250, 0, 0, 0), (-250, 0, 0, 0), -27178200),
  ((-35, 2, 1, 0), (-26, 0, 0, 0), (-35, 2, 1, 0), -3586700),
  ((-1, 0, 0, 0), (-1, 0, 0, 0), (0, 0, 0, 0), -38339),
  ((-250, 0, 0, 93), (-250, 0, 0, 0), (0, 0, 0, 0), 1605632),
  ((-699, 0, 0, 0), (-699, 0, 0, 0), (-699, 0, 0, 0), -80686269),
  ((-699, 0, 0, 0), (-699, 0, 0, 0), (-699, 0, 0, 0), -80686269),
  ((-699, 0, 0, 0), (-722, 0, 8, 0), (-722, 0, 8, 0), -82489039),
  ((-699, 0, 0, 0), (-723, 0, 8, 0), (-723, 0, 8, 0), -82566023),
  ((-153, 0, 0, 0), (-169, 0, 5, 0), (-169, 0, 5, 0), -18877816),
  ((-1245, 0, 0, 0), (-1381, 0, 44, 0), (-1381, 0, 44, 0), -154235479),
  ((-699, 0, 0, 0), (-861, 55, 25, 0), (-861, 55, 26, 0), -92044978),
  ((-699, 0, 0, 0), (-862, 55, 26, 0), (-862, 55, 25, 0), -92103754),
  ((-722, 0, 8, 0), (-746, 0, 16, 0), (-722, 0, 8, 0), -84298170),
  ((-723, 0, 8, 0), (-746, 0, 15, 0), (-723, 0, 8, 0), -84375156),
  ((-190, 0, 8, 0), (-217, 0, 14, 0), (-217, 0, 14, 0), -24019162),
  ((-1255, 0, 8, 0), (-1380, 0, 84, 0), (-1333, 0, 35, 0), -152737384),
  ((-722, 0, 8, 0), (-885, 46, 33, 0), (-861, 55, 25, 0), -93381167),
  ((-723, 0, 8, 0), (-885, 46, 34, 0), (-862, 55, 26, 0), -93508578),
  ((-775, 0, 24, 0), (-851, 0, 65, 0), (-775, 0, 24, 0), -91458858),
  ((-775, 0, 25, 0), (-851, 0, 65, 0), (-775, 0, 25, 0), -91458854),
  ((-775, 0, 24, 0), (-937, 69, 32, 0), (-861, 55, 25, 0), -96501309),
  ((-775, 0, 25, 0), (-938, 69, 33, 0), (-862, 55, 26, 0), -96563264),
  ((-861, 55, 25, 0), (-1024, 100, 49, 0), (-861, 55, 25, 0), -101604350),
  ((-862, 55, 26, 0), (-1024, 101, 50, 0), (-862, 55, 26, 0), -101728087),
  ((-746, 0, 15, 0), (-746, 0, 15, 0), (-746, 0, 15, 0), -86145797),
  ((-746, 0, 16, 0), (-746, 0, 16, 0), (-746, 0, 16, 0), -86145794),
  ((-746, 0, 15, 0), (-798, 0, 49, 0), (-798, 0, 49, 0), -90148897),
  ((-746, 0, 16, 0), (-799, 0, 49, 0), (-799, 0, 49, 0), -90225880),
  ((-375, 0, 5, 0), (-433, 11, 23, 0), (-433, 11, 23, 0), -47676632),
  ((-1117, 0, 26, 0), (-1337, 81, 44, 0), (-1337, 81, 44, 0), -144799413),
  ((-798, 0, 49, 0), (-851, 0, 65, 0), (-799, 0, 49, 0), -94227701),
  ((-799, 0, 49, 0), (-851, 0, 65, 0), (-798, 0, 49, 0), -94227701),
  ((-798, 0, 49, 0), (-937, 69, 32, 0), (-885, 46, 33, 0), -99321614),
  ((-799, 0, 49, 0), (-938, 69, 33, 0), (-885, 46, 34, 0), -99380287),
  ((-885, 46, 33, 0), (-1024, 100, 50, 0), (-885, 46, 33, 0), -104449544),
  ((-885, 46, 34, 0), (-1024, 101, 49, 0), (-885, 46, 34, 0), -104449583),
  ((-851, 0, 65, 0), (-851, 0, 65, 0), (-851, 0, 65, 0), -98270732),
  ((-851, 0, 65, 0), (-851, 0, 65, 0), (-851, 0, 65, 0), -98270732),
  ((-531, 0, 60, 0), (-590, 39, 22, 0), (-590, 39, 22, 0), -65859713),
  ((-1171, 0, 70, 0), (-1285, 99, 43, 0), (-1285, 99, 43, 0), -143998216),
  ((-937, 69, 33, 0), (-1024, 100, 49, 0), (-937, 69, 33, 0), -110274080),
  ((-938, 69, 32, 0), (-1024, 101, 50, 0), (-938, 69, 32, 0), -110365655),
  ((-1024, 100, 49, 0), (-1024, 100, 49, 0), (-1024, 100, 49, 0), -113516277),
  ((-1024, 101, 50, 0), (-1024, 101, 50, 0), (-1024, 101, 50, 0), -113000835)]

theorem small32 : small 33 T32.rows = true := by decide +kernel
theorem rws_ok : rowsOK (tbOf 33 T32.rows) rws = true := by decide +kernel
theorem idx33 : (idx 33).length = lanes 33 := by decide +kernel

theorem grid32 : Grid c0 33 T32.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T32.cov (by norm_num) f0 f1 f2 M a b c d e f h

theorem rw_ok (i : ℕ) (hi : i < rws.length) : TileBound c0 rws[i].1 rws[i].2.1 rws[i].2.2.1 rws[i].2.2.2 :=
  rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) rws_ok _ (List.getElem_mem hi)

/-- **No 18 points, degrees 4 to 7, no separating triangles**: the tile bounds -/
theorem tiles17 : Tiles17 where
  t0 := (rw_ok 0 (by decide)).cast (by decide +kernel)
  t1 := (rw_ok 1 (by decide)).cast (by decide +kernel)
  t2 := (rw_ok 2 (by decide)).cast (by decide +kernel)
  t3 := (rw_ok 3 (by decide)).cast (by decide +kernel)
  area := (rw_ok 4 (by decide)).cast (by decide +kernel)
  r0 := (rw_ok 5 (by decide)).cast (by decide +kernel)
  r1 := (rw_ok 6 (by decide)).cast (by decide +kernel)
  h8 := (rw_ok 7 (by decide)).cast (by decide +kernel)
  c1 := (rw_ok 8 (by decide)).cast (by decide +kernel)
  c2 := (rw_ok 9 (by decide)).cast (by decide +kernel)

/-- **The prices of the search**: the tile bounds -/
theorem prices17 : Prices17 where
  t444 := ((rw_ok 10 (by decide)).add (rw_ok 11 (by decide))).cast (by decide +kernel)
  t445 := ((rw_ok 12 (by decide)).add (rw_ok 13 (by decide))).cast (by decide +kernel)
  t446 := ((rw_ok 14 (by decide)).add (rw_ok 15 (by decide))).cast (by decide +kernel)
  t447 := ((rw_ok 16 (by decide)).add (rw_ok 17 (by decide))).cast (by decide +kernel)
  t455 := ((rw_ok 18 (by decide)).add (rw_ok 19 (by decide))).cast (by decide +kernel)
  t456 := ((rw_ok 20 (by decide)).add (rw_ok 21 (by decide))).cast (by decide +kernel)
  t457 := ((rw_ok 22 (by decide)).add (rw_ok 23 (by decide))).cast (by decide +kernel)
  t466 := ((rw_ok 24 (by decide)).add (rw_ok 25 (by decide))).cast (by decide +kernel)
  t467 := ((rw_ok 26 (by decide)).add (rw_ok 27 (by decide))).cast (by decide +kernel)
  t477 := ((rw_ok 28 (by decide)).add (rw_ok 29 (by decide))).cast (by decide +kernel)
  t555 := ((rw_ok 30 (by decide)).add (rw_ok 31 (by decide))).cast (by decide +kernel)
  t556 := ((rw_ok 32 (by decide)).add (rw_ok 33 (by decide))).cast (by decide +kernel)
  t557 := ((rw_ok 34 (by decide)).add (rw_ok 35 (by decide))).cast (by decide +kernel)
  t566 := ((rw_ok 36 (by decide)).add (rw_ok 37 (by decide))).cast (by decide +kernel)
  t567 := ((rw_ok 38 (by decide)).add (rw_ok 39 (by decide))).cast (by decide +kernel)
  t577 := ((rw_ok 40 (by decide)).add (rw_ok 41 (by decide))).cast (by decide +kernel)
  t666 := ((rw_ok 42 (by decide)).add (rw_ok 43 (by decide))).cast (by decide +kernel)
  t667 := ((rw_ok 44 (by decide)).add (rw_ok 45 (by decide))).cast (by decide +kernel)
  t677 := ((rw_ok 46 (by decide)).add (rw_ok 47 (by decide))).cast (by decide +kernel)
  t777 := ((rw_ok 48 (by decide)).add (rw_ok 49 (by decide))).cast (by decide +kernel)

end N17
