import N21.LrB0
import N21.LrB1
import N21.LrB2
import N21.LrB3
import N21.LrB4
import N21.LrB5
import N21.LrB6
import N21.LrB7
import N21.LrB8
import N21.LrB9
import N21.LrB10
import N21.LrB11
import N21.LrB12
import N21.LrB13
import N21.LrB14
import N21.LrB15
import N21.LrB16
import N21.LrB17
import N21.LrB18
import N21.LrB19
import N21.LrB20
import N21.LrB21
import N21.LrB22
import N21.LrB23
import N21.LrB24
import N21.LrB25
import N21.LrB26
import N21.LrB27
import N21.LrB28
import N21.LrB29
import N21.LrB30
import N21.LrB31
import N21.LrB32
import N21.LrB33
import N21.LrB34
import N21.LrB35
import N21.LrB36
import N21.LrB37

/-! # 21 points: the 747 boxes at the ends of the tree of the reference lie in its neighbourhood (worker D, written by work/d/ends3.py)

The boxes are those of cert/work/x4/third/n21/settled/116.json, in the labels of `faces`. -/

noncomputable section
namespace N21
open Tammes Tammes.Loc.K N21.Lr

/-- the boxes -/
def ends : List ℕ := ends0 ++ (ends1 ++ (ends2 ++ (ends3 ++ (ends4 ++ (ends5 ++ (ends6 ++ (ends7 ++ (ends8 ++ (ends9 ++ (ends10 ++ (ends11 ++ (ends12 ++ (ends13 ++ (ends14 ++ (ends15 ++ (ends16 ++ (ends17 ++ (ends18 ++ (ends19 ++ (ends20 ++ (ends21 ++ (ends22 ++ (ends23 ++ (ends24 ++ (ends25 ++ (ends26 ++ (ends27 ++ (ends28 ++ (ends29 ++ (ends30 ++ (ends31 ++ (ends32 ++ (ends33 ++ (ends34 ++ (ends35 ++ (ends36 ++ (ends37)))))))))))))))))))))))))))))))))))))

theorem ends_near : ∀ B ∈ ends, Good B :=
  List.forall_mem_append.mpr ⟨all0, List.forall_mem_append.mpr ⟨all1, List.forall_mem_append.mpr ⟨all2, List.forall_mem_append.mpr ⟨all3, List.forall_mem_append.mpr ⟨all4, List.forall_mem_append.mpr ⟨all5, List.forall_mem_append.mpr ⟨all6, List.forall_mem_append.mpr ⟨all7, List.forall_mem_append.mpr ⟨all8, List.forall_mem_append.mpr ⟨all9, List.forall_mem_append.mpr ⟨all10, List.forall_mem_append.mpr ⟨all11, List.forall_mem_append.mpr ⟨all12, List.forall_mem_append.mpr ⟨all13, List.forall_mem_append.mpr ⟨all14, List.forall_mem_append.mpr ⟨all15, List.forall_mem_append.mpr ⟨all16, List.forall_mem_append.mpr ⟨all17, List.forall_mem_append.mpr ⟨all18, List.forall_mem_append.mpr ⟨all19, List.forall_mem_append.mpr ⟨all20, List.forall_mem_append.mpr ⟨all21, List.forall_mem_append.mpr ⟨all22, List.forall_mem_append.mpr ⟨all23, List.forall_mem_append.mpr ⟨all24, List.forall_mem_append.mpr ⟨all25, List.forall_mem_append.mpr ⟨all26, List.forall_mem_append.mpr ⟨all27, List.forall_mem_append.mpr ⟨all28, List.forall_mem_append.mpr ⟨all29, List.forall_mem_append.mpr ⟨all30, List.forall_mem_append.mpr ⟨all31, List.forall_mem_append.mpr ⟨all32, List.forall_mem_append.mpr ⟨all33, List.forall_mem_append.mpr ⟨all34, List.forall_mem_append.mpr ⟨all35, List.forall_mem_append.mpr ⟨all36, all37⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- **`near` from the tree of boxes**: `into0` is the theorem about the tree, its boxes at the end have to be among `ends`. -/
theorem near_of {B : ℕ} {Xs : List ℕ} (root : CertK.rootOK 21 B = true) (into0 : CertK.Into c0 faces B Xs) (h : ∀ X ∈ Xs, X ∈ ends) :
    ∀ c : ℝ, c ≤ 699498431066477 / 10 ^ 15 → SNear c0 c edges faces prod (1913 / 1000000) := fun c hc =>
  have cc : c ≤ chi := hc.trans (by unfold chi; norm_num)
  near_of_into' (by unfold c0; norm_num) (CertK.Same.refl _) root into0 (c_le_c0 hc) fun B hB Y σ s r => ends_near B (h B hB) Y σ (s.mono cc) r

end N21
end
#print axioms N21.near_of
