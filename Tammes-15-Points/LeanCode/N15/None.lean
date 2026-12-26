import Tammes.Main
import N15.More
import N16.Statement

/-! # No 16 points for the case of 15 points

The largest inner product of the best 16 points is at least .61229, more than the cutoff .592608 of the case 15; so this case uses the theorem on 16 points. -/

namespace N15
open Tammes
open scoped RealInnerProductSpace

theorem none16 (h : N16.Tammes16) : SNone 16 c0 := by
  intro Y hY
  obtain ⟨c, X, lo, -, -, -, con, uniq⟩ := h
  have hc : c0 < c := lt_of_lt_of_le (by unfold c0; norm_num) lo
  obtain ⟨Q, σ, e⟩ := uniq Y (hY.mono hc.le)
  have ne : {p : Fin 16 × Fin 16 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [con]; norm_num)
  obtain ⟨⟨i, j⟩, hij, hp⟩ := ne
  have := hY.2 (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij.ne)
  rw [e, e, σ.apply_symm_apply, σ.apply_symm_apply, Q.inner_map_map] at this
  simp only at hp
  linarith
end N15
