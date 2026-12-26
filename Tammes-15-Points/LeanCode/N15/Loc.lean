import Tammes.LocCase
import N15.LocK
import N15.Main

/-! # 15 points: local uniqueness of the two optimal configurations

A configuration with inner products at most `c` whose inner products on `edges` differ by at most `89/6400` from those of one of the two references (and with the same
orientation of the faces) is congruent to it. These are the fields `unique1` and `unique2` of `Rest15`. -/

namespace N15
open Tammes

theorem local_unique1 (c : ℝ) (x : Fin 18 → V) (H : IsX c x) : SUnique c (first x) edges faces prod1 (89 / 6400) :=
  SUnique.mono (d := 357 / 25600) (LocData1.inst.unique_ref loc11 loc12 loc13 rfl H t1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [LocData1.inst])) (by norm_num)

theorem second_t2 (x : Fin 18 → V) : second x = fun i => x (t2 i) := by
  funext i; unfold second t2; split <;> rfl

theorem local_unique2 (c : ℝ) (x : Fin 18 → V) (H : IsX c x) : SUnique c (second x) edges faces prod2 (89 / 6400) := by
  rw [second_t2]
  exact LocData2.inst.unique_ref loc21 loc22 loc23 rfl H t2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData2.inst])

end N15
#print axioms N15.local_unique1
#print axioms N15.local_unique2
