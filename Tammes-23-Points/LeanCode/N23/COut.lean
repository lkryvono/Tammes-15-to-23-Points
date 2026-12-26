import N23.CEasy
import N23.KG0
import N23.KG1
import N23.KG2
import N23.KG3
import N23.KG4
import N23.KG5
import N23.KG6
import N23.KG7
import N23.KG8
import N23.KG9
import N23.KG10
import N23.KE410
import N23.KE543
import N23.KE544
import N23.KE545
import N23.KE587
import N23.KE588
import N23.KE917
import N23.KE1659
import N23.KE2037
import N23.KE2850
import N23.KE2892
import N23.KE3416
import N23.KE3417
import N23.KE3908
import N23.KE5120

/-! # The triangulations of `N23.left` are excluded (generator of worker F, work/F/lp/case2.py, and work/E/blk/many.py, join2.py), except the maps `refs`, whose trees end in boxes around a centre -/

noncomputable section
namespace N23
open Tammes Tammes.CertK Tammes.Gen

/-- the maps besides the reference that are left for the neighbourhoods of a centre (worker D) -/
def refs : List ℕ := [405, 435, 480, 1670, 2843, 2856, 2882, 3434, 3901, 3912, 4109]
set_option maxRecDepth 100000 in
theorem hard_out : ∀ k ∈ hard, k ∉ refs → SOut c0 (mapOf 23 (hullAt (24 * fc 23) HH k)) := by
  unfold hard
  simp only [List.forall_mem_cons]
  exact ⟨fun _ => out104, fun _ => out128, fun _ => out129, fun _ => out158, fun _ => out292, fun _ => out340, fun _ => out341, fun _ => out401, fun _ => out403, fun _ => out404, fun h => absurd (by decide) h, fun _ => out409, fun _ => out410, fun _ => out429, fun _ => out431, fun _ => out433, fun h => absurd (by decide) h, fun _ => out449, fun _ => out477, fun h => absurd (by decide) h, fun _ => out487, fun _ => out489, fun _ => out501, fun _ => out506, fun _ => out512, fun _ => out513, fun _ => out515, fun _ => out516, fun _ => out517, fun _ => out519, fun _ => out537, fun _ => out538, fun _ => out539, fun _ => out543, fun _ => out544, fun _ => out545, fun _ => out546, fun _ => out547, fun _ => out566, fun _ => out572, fun _ => out578, fun _ => out581, fun _ => out587, fun _ => out588, fun _ => out589, fun _ => out810, fun _ => out814, fun _ => out815, fun _ => out853, fun _ => out858, fun _ => out861, fun _ => out917, fun _ => out918, fun _ => out926, fun _ => out933, fun _ => out935, fun _ => out936, fun _ => out1034, fun _ => out1039, fun _ => out1070, fun _ => out1071, fun _ => out1072, fun _ => out1145, fun _ => out1190, fun _ => out1349, fun _ => out1528, fun _ => out1561, fun _ => out1568, fun _ => out1576, fun _ => out1577, fun _ => out1579, fun _ => out1585, fun _ => out1599, fun _ => out1600, fun _ => out1602, fun _ => out1650, fun _ => out1659, fun _ => out1660, fun _ => out1668, fun h => absurd (by decide) h, fun _ => out1677, fun _ => out1679, fun _ => out1689, fun _ => out1833, fun _ => out1835, fun _ => out1837, fun _ => out1850, fun _ => out1908, fun _ => out1958, fun _ => out2014, fun _ => out2020, fun _ => out2028, fun _ => out2036, fun _ => out2037, fun _ => out2175, fun _ => out2399, fun _ => out2400, fun _ => out2406, fun _ => out2460, fun _ => out2461, fun _ => out2470, fun _ => out2471, fun _ => out2472, fun _ => out2473, fun _ => out2482, fun _ => out2557, fun _ => out2560, fun _ => out2574, fun _ => out2575, fun _ => out2576, fun _ => out2579, fun _ => out2589, fun _ => out2592, fun _ => out2617, fun _ => out2618, fun _ => out2619, fun _ => out2621, fun _ => out2641, fun _ => out2818, fun _ => out2820, fun _ => out2837, fun _ => out2838, fun _ => out2839, fun h => absurd (by decide) h, fun _ => out2844, fun _ => out2850, fun _ => out2852, fun _ => out2853, fun h => absurd (by decide) h, fun _ => out2857, fun _ => out2863, fun _ => out2878, fun _ => out2879, fun _ => out2880, fun h => absurd (by decide) h, fun _ => out2885, fun _ => out2888, fun _ => out2892, fun _ => out2902, fun _ => out3083, fun _ => out3106, fun _ => out3173, fun _ => out3174, fun _ => out3190, fun _ => out3191, fun _ => out3196, fun _ => out3238, fun _ => out3239, fun _ => out3257, fun _ => out3275, fun _ => out3294, fun _ => out3295, fun _ => out3305, fun _ => out3377, fun _ => out3416, fun _ => out3417, fun _ => out3418, fun _ => out3420, fun _ => out3430, fun h => absurd (by decide) h, fun _ => out3436, fun _ => out3437, fun _ => out3460, fun _ => out3479, fun _ => out3519, fun _ => out3618, fun _ => out3749, fun _ => out3780, fun _ => out3825, fun _ => out3849, fun _ => out3862, fun _ => out3863, fun _ => out3880, fun _ => out3899, fun h => absurd (by decide) h, fun _ => out3902, fun _ => out3903, fun _ => out3905, fun _ => out3908, fun h => absurd (by decide) h, fun _ => out3915, fun _ => out3916, fun _ => out4002, fun _ => out4101, fun _ => out4102, fun _ => out4104, fun _ => out4107, fun h => absurd (by decide) h, fun _ => out4110, fun _ => out4114, fun _ => out4118, fun _ => out4119, fun _ => out4120, fun _ => out4122, fun _ => out4123, fun _ => out4148, fun _ => out4308, fun _ => out4424, fun _ => out4431, fun _ => out4434, fun _ => out4615, fun _ => out4673, fun _ => out4674, fun _ => out4675, fun _ => out4694, fun _ => out4696, fun _ => out4698, fun _ => out4710, fun _ => out4717, fun _ => out4719, fun _ => out4721, fun _ => out4778, fun _ => out4810, fun _ => out4996, fun _ => out5005, fun _ => out5118, fun _ => out5119, fun _ => out5120, fun _ => out5121, fun _ => out5122, fun _ => out5123, fun _ => out5124, fun _ => out5125, fun _ => out5126, fun _ => out5135, fun _ => out5161, fun _ => out5187, fun _ => out5188, fun _ => out5239, fun _ h => absurd h List.not_mem_nil⟩

/-- **every map of the list that is not in `refs`** -/
theorem out {k : ℕ} (h0 : 0 < k) (h1 : k < 5302) (hr : k ∉ refs) : SOut c0 (mapOf 23 (hullAt (24 * fc 23) HH k)) := by
  by_cases h : k ∈ hard
  · exact hard_out _ h hr
  · exact easy h0 h1 h

end N23
end
#print axioms N23.out
