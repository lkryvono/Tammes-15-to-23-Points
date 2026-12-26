import N23.GenAll
import N23.GenMaps
import N23.More
import N23.Opp
import Tammes.WideBridge

/-! # The search for 23 points: every hull whose degrees are 4 to 7 is one of the triangulations of the list, or its mirror image is -/

noncomputable section
namespace N23
open Tammes Tammes.Wide Tammes.CertK

theorem gV_eq : Opp.V = gV := rfl
theorem Q_eq : Opp.Q = Q := by decide +kernel

/-- **The search** -/
theorem search : SSearchD c0 4 7 (faces :: left) := by
  intro Y T R g s H deg cl
  have pr : Prices4 T gV (gM4 Q) := by have := Opp.prices H s; rwa [gV_eq, Q_eq] at this
  rw [← all_maps, maps_eq]
  exact found4_all classes_found classes_all T H.sphere H.linked cl H.degsum deg pr

end N23
