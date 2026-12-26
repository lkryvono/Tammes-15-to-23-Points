import Tammes.CertBox
import Tammes.MainRun
import N22.More
import N22.PT16
import N22.PT32
import N22.PT64

/-! One step for the tables of 22 points (worker F, written by work/F/lp/case2.py). -/

namespace N22
open Tammes Tammes.CertK

theorem c0_lt : c0 < 1 := c0_lt_one
theorem one16 {F : ℕ} : ∀ C Z, oneB PT16.T PT16.D 22 F C Z = true → ∀ Y s, Sep c0 Y → ¬ Rz c0 (triples 22 F) Z Y s := fun _ _ h Y s sep => oneB_sound PT16.tabs c0_lt h Y s sep
theorem one32 {F : ℕ} : ∀ C Z, oneB PT32.T PT32.D 22 F C Z = true → ∀ Y s, Sep c0 Y → ¬ Rz c0 (triples 22 F) Z Y s := fun _ _ h Y s sep => oneB_sound PT32.tabs c0_lt h Y s sep
theorem one64 {F : ℕ} : ∀ C Z, oneB PT64.T PT64.D 22 F C Z = true → ∀ Y s, Sep c0 Y → ¬ Rz c0 (triples 22 F) Z Y s := fun _ _ h Y s sep => oneB_sound PT64.tabs c0_lt h Y s sep
end N22
