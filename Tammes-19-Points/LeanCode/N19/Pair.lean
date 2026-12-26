import Tammes.DegPair
import N19.More

/-! # 19 points: at most one vertex of degree 8

Written by work/E/mkpair.py from the integers of worker X4 (cert/work/x4/n19/marks88.json). -/

namespace N19
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000

/-- two vertices of degree 8 (label 0), other vertices of degree at most 5 (label 1) or at least 6 (label 2) -/
def pair : TagData := .of [-192, -112, -120] [-13347266, -8487443, -9036477] [[82, 20, 29], [0, 0, 0], [0, 0, 0]] [[0, 4, 1], [0, 0, 2], [0, 0, 4]] 0 0

theorem pair_ok : rowsOK (tbOf 33 T32.rows) pair.rows2 = true := by decide +kernel
theorem pair_holds : ∀ r ∈ pair.rows2, Holds c0 r := rows_sound grid32 (small_sound small32) (tbOf_ok idx33 (small_sound small32)) pair_ok

variable {T : Atlas 19} {Y : Fin 19 → V} {R g : Fin 19 → Fin 19 → ℝ}

theorem one_eight (H : IsHull T c0 Y R g) (s : Sep c0 Y) {a b : Fin 19} (ha : (T.nbr a).card = 8) (hb : (T.nbr b).card = 8) : a = b :=
  no_pair pair (TagData.of_sym ..) c0_lt_one pair_holds (lam := 8487446) (m := 4805874) (by decide +kernel) H s (le_eight H s) ha hb

end N19
