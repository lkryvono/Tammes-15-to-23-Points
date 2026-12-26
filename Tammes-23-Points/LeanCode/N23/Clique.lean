import Tammes.GeoCliqueW
import N23.More

/-! # 23 points: every 3-cycle of edges is a tile (with the version of the criterion for tile angles of at least .568) -/

namespace N23
open Tammes Tammes.CertK Hull27

theorem cliqueNum : CliqueNumW c0 (((37261 : ℤ) : ℝ) / (65536 * ((1 : ℤ) : ℝ))) (((278 : ℤ) : ℝ) / ((1000 : ℤ) : ℝ)) (((-844458 : ℤ) : ℝ) / (65536 * ((1000 : ℤ) : ℝ))) := by
  constructor <;> norm_num [c0]

variable {T : Atlas 23} {Y : Fin 23 → V} {R g : Fin 23 → Fin 23 → ℝ}

/-- no separating triangles -/
theorem clique (H : IsHull T c0 Y R g) (s : Sep c0 Y) : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x := by
  have h := geo_ok
  simp only [geo, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Holds] at h
  exact H.cliqueW s (four_le H s) (CliqueTiles.of (by norm_num) (by norm_num) (by norm_num) (by norm_num) h.1 h.2.1 h.2.2) cliqueNum

end N23
