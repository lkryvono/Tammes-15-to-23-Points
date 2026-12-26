import Tammes.CertHull
import Tammes.CertCover
import Tammes.MainGrid
import N20.C16_0
import N20.C16_1
import N20.C16_2
import N20.C16_3
import N20.C16_4
import N20.C16_5
import N20.C16_6
import N20.C16_7

/-! # 1126 of the 1131 triangulations of `N20.left` are excluded by one certificate each (worker F, written by work/F/lp/case.py) -/

noncomputable section
namespace N20
open Tammes Tammes.CertK Tammes.Gen

theorem grid16 : Grid c0 17 T16.rows := T16.cov.grid (by norm_num)
theorem c0_lt : c0 < 1 := by unfold c0; norm_num

/-- the maps that need finer tables or several certificates -/
def hard : List ℕ := [553, 887, 1049, 1050, 1060]

theorem all_in : Nat.beq (bits (hard ++ (C16_0.L.map Prod.fst ++ (C16_1.L.map Prod.fst ++ (C16_2.L.map Prod.fst ++ (C16_3.L.map Prod.fst ++ (C16_4.L.map Prod.fst ++ (C16_5.L.map Prod.fst ++ (C16_6.L.map Prod.fst ++ (C16_7.L.map Prod.fst)))))))))) (Nat.shiftLeft (Nat.sub (Nat.pow 2 1131) 1) 1) = true := by decide +kernel

theorem easy {k : ℕ} (h0 : 0 < k) (h1 : k < 1132) (h : k ∉ hard) : SOut c0 (mapOf 20 (hullAt (24 * fc 20) HH k)) := by
  have use : ∀ {L}, allH CT16.T 20 HH L = true → k ∈ L.map Prod.fst → SOut c0 (mapOf 20 (hullAt (24 * fc 20) HH k)) := fun {L} a m => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp m
    exact allH_sound c0_lt grid16 CT16.small CT16.ok a p hp
  have c := cover all_in h0 h1
  rw [List.mem_append] at c
  replace c := c.resolve_left h
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_0.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_1.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_2.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_3.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_4.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_5.acc c
  rw [List.mem_append] at c
  rcases c with c | c
  · exact use C16_6.acc c
  exact use C16_7.acc c

end N20
end
