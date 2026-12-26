import Tammes.LocCase
import N22.LocK
import N22.Main

/-! # 22 points: local uniqueness

A configuration with inner products at most `c` whose inner products on `edges` differ by at most `2617 / 250000` from those of the reference (and with the same orientation of
the faces) is congruent to the reference. This is the field `unique` of `Rest22`. -/

namespace N22
open Tammes

theorem local_unique (c : ℝ) (X : Fin 22 → V) (H : IsX c X) : SUnique c X edges faces prod (2617 / 250000) :=
  LocData.inst.unique_ref loc1 loc2 loc3 rfl H id (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end N22
#print axioms N22.local_unique
