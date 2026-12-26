import Tammes.Model

/-! # The theorem for 21 points

The rational point table is `upstream/21/data/best.txt`, rounded to 12 decimals (Table 1 of the paper). -/

namespace N21
open Tammes
open scoped RealInnerProductSpace

/-- Rounded coordinates, unit `10⁻¹²`. -/
def table : Fin 21 → Fin 3 → ℤ := ![
  ![471478933425, -675066033067, -567444681300], ![-98681607703, -263553644449, 959583981108], ![-585988088580, 774164974199, 239346094110],
  ![586968669625, -786765092072, 190967198167], ![989103537452, -140427457760, 44207706421], ![-128854230850, -869456206528, 476909312262],
  ![755265024877, 479261042858, 447083431806], ![743290865575, 44035384098, -667517471008], ![-798515219173, -517570164058, 307399691000],
  ![-16287164181, 501476766375, 865017792342], ![564137684800, 737598389542, -371075852532], ![-986744292834, 161518900937, -15727212090],
  ![168616147094, 950565727880, 260755425484], ![-772628682886, -434433667522, -462938772307], ![-148334551673, -368320127479, -917789270189],
  ![-205204688824, -934193595940, -291844754945], ![-195159971421, 885921210986, -420780457578], ![641439117557, -233127811254, 730894850227],
  ![88581164561, 369801695317, -924878415483], ![-649769302519, 292911585325, -701429010439], ![-693651507190, 161479001743, 701977292061]]

/-- There is a configuration `X` of 21 unit vectors with largest inner product `c`; `c` lies in an interval of length `2·10⁻¹³`, the
coordinates of `X` are known up to `10⁻¹¹`, exactly 40 pairs have the inner product `c`, and every configuration of 21 unit vectors whose
inner products are at most `c` is congruent to `X`. In particular no 21 points have a larger least angle. -/
def Tammes21 : Prop := ∃ (c : ℝ) (X : Fin 21 → V),
  (699498431066277 / 10 ^ 15 : ℝ) ≤ c ∧ c ≤ (699498431066477 / 10 ^ 15 : ℝ) ∧
  Sep c X ∧ (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
  {p : Fin 21 × Fin 21 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 40 ∧
  ∀ Y : Fin 21 → V, Sep c Y → Congruent Y X

end N21
