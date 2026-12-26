import Tammes.Main
import N19.More
import N20.Statement

/-! # No 20 points for the case of 19 points

The largest inner product of the best 20 points is at least .676477, more than the cutoff .673118 of the case 19; so this case uses the theorem on 20 points. The best
configurations of 20 points have two loose points, 5 and 12; the pairs with the largest inner product avoid them. -/

namespace N19
open Tammes
open scoped RealInnerProductSpace

theorem none20 (h : N20.Tammes20) : SNone 20 c0 := by
  intro Y hY
  obtain ⟨c, X, lo, -, sX, -, con, l5, l12, uniq⟩ := h
  have hc : c0 < c := lt_of_lt_of_le (by unfold c0; norm_num) lo
  obtain ⟨y₁, y₂, -, -, -, -, Q, σ, e⟩ := (uniq Y).mp (hY.mono hc.le)
  have ne : {p : Fin 20 × Fin 20 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [con]; norm_num)
  obtain ⟨⟨i, j⟩, hij, hp⟩ := ne
  simp only at hij hp
  have i5 : i ≠ 5 := by rintro rfl; exact (l5 j hij.ne').ne hp
  have i12 : i ≠ 12 := by rintro rfl; exact (l12 j hij.ne').ne hp
  have j5 : j ≠ 5 := by rintro rfl; exact (l5 i hij.ne).ne (by rw [real_inner_comm]; exact hp)
  have j12 : j ≠ 12 := by rintro rfl; exact (l12 i hij.ne).ne (by rw [real_inner_comm]; exact hp)
  have := hY.2 (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij.ne)
  rw [e, e, σ.apply_symm_apply, σ.apply_symm_apply, Q.inner_map_map] at this
  simp only [N20.fill, i5, i12, j5, j12, if_false] at this
  linarith
end N19
