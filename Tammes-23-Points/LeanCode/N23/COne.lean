import Tammes.CertBox
import Tammes.MainRun
import N23.More
import N23.PT32

/-! One step for the tables of 23 points (worker F, written by work/F/lp/case2.py). -/

namespace N23
open Tammes Tammes.CertK

theorem c0_lt : c0 < 1 := c0_lt_one
theorem one32 {F : ℕ} : ∀ C Z, oneB PT32.T PT32.D 23 F C Z = true → ∀ Y s, Sep c0 Y → ¬ Rz c0 (triples 23 F) Z Y s := fun _ _ h Y s sep => oneB_sound PT32.tabs c0_lt h Y s sep
end N23
