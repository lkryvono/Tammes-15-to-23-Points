import Tammes.Model

/-! # The theorem for 17 points

The rational point table is `upstream/17/data/best.txt`, rounded to 12 decimals (Table 1 of the paper). -/

namespace N17
open Tammes
open scoped RealInnerProductSpace

/-- Rounded coordinates, unit `10⁻¹²`. -/
def table : Fin 17 → Fin 3 → ℤ := ![
  ![76335599920, 750924354135, 655961500815], ![-606921978626, -320051460711, -727470119220],
  ![-361834198730, 929974932052, -64981831187], ![409504691956, -2134257462, 912305514732],
  ![901766173956, -326753403629, 282931052952], ![-363499568326, -379607224004, 850744626378],
  ![-866128789449, -474724097172, 156390382225], ![397192279616, 798293379996, -452731678225],
  ![-326937199078, 491794961929, -807000485304], ![875384414228, 80955442740, -476600822090],
  ![208089897924, -166189500993, -963887775699], ![-928627636458, 298701636581, -220063729656],
  ![242566800523, -853571119523, 461061483101], ![563054161888, -719838364407, -405959037230],
  ![808141941784, 530188028356, 256529250803], ![-699190898015, 376712764889, 607634413856],
  ![-254633195823, -937122802014, -238668786250]]

/-- There is a configuration `X` of 17 unit vectors with largest inner product `c`; `c` lies in an interval of length `6·10⁻¹⁴`, the
coordinates of `X` are known up to `10⁻¹¹`, exactly 34 pairs have the inner product `c`, and every configuration of 17 unit vectors whose
inner products are at most `c` is congruent to `X`. In particular no 17 points have a larger least angle. -/
def Tammes17 : Prop := ∃ (c : ℝ) (X : Fin 17 → V),
  (628094415069992 / 10 ^ 15 : ℝ) ≤ c ∧ c ≤ (628094415070052 / 10 ^ 15 : ℝ) ∧
  Sep c X ∧ (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
  {p : Fin 17 × Fin 17 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 34 ∧
  ∀ Y : Fin 17 → V, Sep c Y → Congruent Y X

end N17
