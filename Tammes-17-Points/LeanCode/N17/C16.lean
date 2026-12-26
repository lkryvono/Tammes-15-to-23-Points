import Tammes.CertHull
import Tammes.MainGrid
import N17.C16a
import N17.C16b
import N17.C16c

/-! # 473 of the 479 triangulations of `N17.left` are excluded by one certificate each (worker F)

The table has 17 levels and 17 nodes in every direction. The six other maps are in `N17/CBox*.lean`. -/

noncomputable section
namespace N17
open Tammes Tammes.CertK Tammes.Gen

theorem grid16 : Grid c0 17 T16.rows := T16.cov.grid (by norm_num)
theorem c0_lt : c0 < 1 := by unfold c0; norm_num

/-- the maps with more than one certificate -/
def hard : List ℕ := [8, 10, 47, 67, 345, 346]

theorem easy_cover : ∀ k < 480, k = 0 ∨ k ∈ hard ∨ k ∈ C16a.L.map Prod.fst ∨ k ∈ C16b.L.map Prod.fst ∨ k ∈ C16c.L.map Prod.fst := by decide +kernel

theorem easy {k : ℕ} (h0 : 0 < k) (h1 : k < 480) (h : k ∉ hard) : SOut c0 (mapOf 17 (hullAt (24 * fc 17) HH k)) := by
  have use : ∀ {L}, allH CT16.T 17 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 17 (hullAt (24 * fc 17) HH k)) := fun {L} a m => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
    exact allH_sound c0_lt grid16 CT16.small CT16.ok a p hp
  rcases easy_cover k h1 with rfl | c | c | c | c
  · omega
  · exact absurd c h
  · exact use C16a.acc c
  · exact use C16b.acc c
  · exact use C16c.acc c

end N17
