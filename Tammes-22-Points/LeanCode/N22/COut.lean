import N22.CEasy
import N22.CO16_0
import N22.CO32_1
import N22.CO32_2
import N22.CO32_3
import N22.CO32_4
import N22.CO32_5
import N22.CO32_6
import N22.CO32_7
import N22.CO32m25
import N22.CO32m673
import N22.CO32m681
import N22.CO64_11
import N22.CO64m1413
import N22.CO64m213
import N22.CO64m27
import N22.CO64m813
import N22.KE680
import N22.KE1009
import N22.KE1011

/-! # All triangulations of `N22.left` are excluded (generator of worker F, work/F/lp/case2.py, and work/E/blk/join.py) -/

noncomputable section
namespace N22
open Tammes Tammes.CertK Tammes.Gen

theorem hard_out : ∀ k ∈ hard, SOut c0 (mapOf 22 (hullAt (24 * fc 22) HH k)) := by
  unfold hard
  simp only [List.forall_mem_cons]
  exact ⟨out24, out25, out26, out27, out106, out112, out151, out152, out154, out158, out171, out210, out212, out213, out215, out216, out217, out235, out270, out277, out307, out317, out346, out350, out369, out373, out375, out445, out496, out543, out547, out559, out633, out638, out645, out659, out665, out670, out673, out676, out680, out681, out773, out781, out810, out812, out813, out852, out854, out882, out899, out926, out963, out997, out1002, out1004, out1006, out1009, out1010, out1011, out1019, out1044, out1051, out1052, out1117, out1121, out1122, out1132, out1145, out1159, out1251, out1260, out1262, out1301, out1303, out1304, out1343, out1354, out1413, fun _ h => absurd h List.not_mem_nil⟩

theorem out : ∀ l ∈ left, SOut c0 l := by
  intro l hl
  obtain ⟨i, hi, rfl⟩ := mem_mapsFrom.mp hl
  by_cases h : 1 + i ∈ hard
  · exact hard_out _ h
  · exact easy (by omega) (by omega) h

end N22
end
#print axioms N22.out
