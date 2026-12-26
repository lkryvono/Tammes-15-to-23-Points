import Tammes.WideWEight
import N21.GenCls8

/-! # One vertex of degree 8: the class with zero tables (written by work/C/genw/mkw8.py) -/

namespace N21
theorem C8_eq : C8 = Tammes.WideW.cls8 21 := by
  unfold C8 Tammes.WideW.cls8; rw [Tammes.WideW.pk_full]
end N21
