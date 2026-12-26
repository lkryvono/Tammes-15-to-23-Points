import Tammes.DelIns
import N19.Del3Search
import N19.Del3Tab

/-! # 19 points: the triangulations with a vertex of degree 3

`found3`: if `h` has degree 3, its neighbours have degree 6 or 7, not all the same, and all other vertices have degree 5 or 6, then the triangulation is one of the 43 maps `left3`, or its
mirror image is. Proof: without `h` it is a triangulation with 18 vertices of degree 5 or 6, one of the 6 maps of `D3.found`; `D3.chk` is the test of all insertions. -/

noncomputable section
open Finset
namespace N19
open Tammes Tammes.Gen Tammes.Hull27 Tammes.Hull27.Atlas Tammes.Hull27.Del

theorem D3.chk : rows 18 D3.HH D3.HG D3.nG D3.ins 0 = true := by decide +kernel

variable {T : Atlas 19} {h : Fin 19}

theorem found3 (s : T.Sphere) (conn : Linked (relation T) (support (relation T))) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * 19) (h3 : (T.nbr h).card = 3)
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x ∨ (T.edge h x ∧ T.edge h u ∧ T.edge h y))
    (rim : ∀ v, T.edge h v → (T.nbr v).card = 6 ∨ (T.nbr v).card = 7) (ext : ∀ v, v ≠ h → ¬T.edge h v → (T.nbr v).card = 5 ∨ (T.nbr v).card = 6)
    (six : ∃ v, T.edge h v ∧ (T.nbr v).card = 6) (sev : ∃ v, T.edge h v ∧ (T.nbr v).card = 7) : ∃ l ∈ left3, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  classical
  have D : Hyp T h := ⟨s.toRegular, h3, fun v hv => by rcases rim v hv with e | e <;> omega⟩
  have five : ∀ i, ((del T h).nbr i).card = 5 ∨ ((del T h).nbr i).card = 6 := fun i => by
    have c := card_nbr (h := h) D.r i
    by_cases e : T.edge h (h.succAbove i)
    · rw [if_pos e] at c; rcases rim _ e with q | q <;> omega
    · rw [if_neg e] at c; rcases ext _ (h.succAbove_ne i) e with q | q <;> omega
  have reg : ∀ i, 4 ≤ ((del T h).nbr i).card ∧ ((del T h).nbr i).card ≤ 7 := fun i => by rcases five i with q | q <;> omega
  have dg := D.degsum deg
  have no : ∀ k, k ≠ 5 → k ≠ 6 → (univ.filter fun v => ((del T h).nbr v).card = k).card = 0 := fun k h5 h6 =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i _ => by rcases five i with q | q <;> omega)
  have num : Counts (del T h) [0, 12, 6, 0] := by
    obtain ⟨a, b, c, d, e, h1, h2⟩ := cnts_eq dg reg
    have a0 : a = 0 := (congrArg (fun l => l.getD 0 0) e).symm.trans (no 4 (by norm_num) (by norm_num))
    have d0 : d = 0 := (congrArg (fun l => l.getD 3 0) e).symm.trans (no 7 (by norm_num) (by norm_num))
    have : cnts (del T h) = [0, 12, 6, 0] := by rw [e]; subst a0 d0; obtain rfl : b = 12 := by omega
                                                obtain rfl : c = 6 := by omega
                                                rfl
    exact this ▸ cnts_ok (del T h)
  have F := D3.found (del T h) (D.sphere s) (D.linked conn) (D.clique cl) dg reg num (by simp [Prices, D3.gV, D3.gM])
  obtain ⟨u, hu, du⟩ := six
  obtain ⟨v, hv, dv⟩ := sev
  exact found_del (n := 18) (by norm_num) (by norm_num) D3.good D3.goodG rfl D3.chk D deg ⟨u, v, hu, hv, by omega⟩ F

end N19
#print axioms N19.found3
