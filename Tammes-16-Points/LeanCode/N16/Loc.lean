import Tammes.LocCase
import N16.LocK
import N16.Main

/-! # 16 points: local uniqueness

A configuration with inner products at most `c` whose inner products on `edges` differ by at most `3 / 50` from those of the reference (and with the same orientation of
the faces) is congruent to the reference. This is the field `unique` of `Rest16`. -/

namespace N16
open Tammes

theorem local_unique (c : ℝ) (X : Fin 16 → V) (H : IsX c X) : SUnique c X edges faces prod (3 / 50) :=
  LocData.inst.unique_ref loc1 loc2 loc3 rfl H id (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end N16
#print axioms N16.local_unique
