import Tammes.LocCase
import N18.LocK
import N18.Main

/-! # 18 points: local uniqueness

A configuration with inner products at most `c` whose inner products on `edges` differ by at most `363 / 64000` from those of the reference (and with the same orientation of
the faces) is congruent to the reference. This is the field `unique` of `Rest18`. -/

namespace N18
open Tammes

theorem local_unique (c : ℝ) (X : Fin 18 → V) (H : IsX c X) : SUnique c X edges faces prod (363 / 64000) :=
  LocData.inst.unique_ref loc1 loc2 loc3 rfl H id (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end N18
#print axioms N18.local_unique
