import Tammes.Main
import N21.More
import N22.Statement

/-! # No 22 points for the case of 21 points

The largest inner product of the best 22 points is at least .710306, more than the cutoff .699499 of the case 21; so this case uses the theorem on 22 points. -/

namespace N21
open Tammes
open scoped RealInnerProductSpace

theorem none22 (h : N22.Tammes22) : SNone 22 c0 := by
  intro Y hY
  obtain ⟨c, X, lo, -, -, -, con, uniq⟩ := h
  have hc : c0 < c := lt_of_lt_of_le (by unfold c0; norm_num) lo
  obtain ⟨Q, σ, e⟩ := uniq Y (hY.mono hc.le)
  have ne : {p : Fin 22 × Fin 22 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [con]; norm_num)
  obtain ⟨⟨i, j⟩, hij, hp⟩ := ne
  have := hY.2 (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij.ne)
  rw [e, e, σ.apply_symm_apply, σ.apply_symm_apply, Q.inner_map_map] at this
  simp only at hp
  linarith
end N21
