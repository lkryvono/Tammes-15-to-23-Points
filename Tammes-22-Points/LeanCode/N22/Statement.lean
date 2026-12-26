import Tammes.Model

/-! # The theorem for 22 points

The rational point table is `upstream/22/data/best.txt`, rounded to 12 decimals (Table 1 of the paper). -/

namespace N22
open Tammes
open scoped RealInnerProductSpace

/-- Rounded coordinates, unit `10⁻¹²`. -/
def table : Fin 22 → Fin 3 → ℤ := ![
  ![458385577772, -567887803644, 683656422893], ![914355488883, 394746960641, -90160285128], ![-187114058121, 834131451936, -518857446843],
  ![137073838857, 721446182223, 678768125988], ![-5823315941, -971826354367, 235626029863], ![133667984692, -361689487782, -922666561818],
  ![375304057164, 926790052737, -14389677668], ![-433384732389, 878737594553, 199994784061], ![-534394075990, 372034758221, 758955275509],
  ![-374138096952, 205044635506, -904421020244], ![495300146587, -809994259625, -313985770644], ![-822581616836, 454225581985, -342109053248],
  ![-806903824004, -286529220780, -516533856050], ![-247912859135, -844508330685, -474705059673], ![789809162458, -164972213415, -590750078881],
  ![-706058181623, -698687460969, 115402235891], ![-967357619628, 2787238689, 253399816592], ![744988409807, 217785885852, 630524842632],
  ![933420637113, -331163433523, 138045986934], ![-343389289881, -543051835367, 766275733467], ![103363077285, 29528222448, 994205289834],
  ![482090545666, 522018656323, -703622930433]]

/-- There is a configuration `X` of 22 unit vectors with largest inner product `c`; `c` lies in an interval of length `2.01·10⁻¹³`, the
coordinates of `X` are known up to `10⁻¹¹`, exactly 42 pairs have the inner product `c`, and every configuration of 22 unit vectors whose
inner products are at most `c` is congruent to `X`. In particular no 22 points have a larger least angle. -/
def Tammes22 : Prop := ∃ (c : ℝ) (X : Fin 22 → V),
  (710306258579590 / 10 ^ 15 : ℝ) ≤ c ∧ c ≤ (710306258579791 / 10 ^ 15 : ℝ) ∧
  Sep c X ∧ (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
  {p : Fin 22 × Fin 22 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 42 ∧
  ∀ Y : Fin 22 → V, Sep c Y → Congruent Y X

end N22
