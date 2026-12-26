import Tammes.Model

/-! # The theorem for 16 points

The rational point table is `upstream/16/data/best.txt`, rounded to 12 decimals (Table 1 of the paper). -/

namespace N16
open Tammes
open scoped RealInnerProductSpace

/-- Rounded coordinates, unit `10⁻¹²`. -/
def table : Fin 16 → Fin 3 → ℤ := ![
  ![-340664899565, 837953449079, 426358350898], ![-688913109338, 492566639996, -531767649397], ![991198375250, 50043913678, 122561770570],
  ![-102028006009, -951243493386, -291077485012], ![534414214597, 763805759766, 361942272449], ![676890515287, 376838609030, -632306802951],
  ![534341002007, -490299398319, -688539173600], ![-727749256304, -640590587325, 244999427305], ![638054368322, -756318618291, 144460273751],
  ![-703207749390, -385438730474, -597441081822], ![52890673383, 933139148736, -355603579516], ![-66838741374, 75505364592, -994902770410],
  ![-940339634234, 213708064617, 264745605076], ![-2031932366, -669387170441, 742910955162], ![509531646948, 37784679714, 859621904524],
  ![-365547467213, 111932369028, 924037982974]]

/-- There is a configuration `X` of 16 unit vectors with largest inner product `c`; `c` lies in an interval of length `6.1·10⁻¹⁴`, the
coordinates of `X` are known up to `10⁻¹¹`, exactly 32 pairs have the inner product `c`, and every configuration of 16 unit vectors whose
inner products are at most `c` is congruent to `X`. In particular no 16 points have a larger least angle. -/
def Tammes16 : Prop := ∃ (c : ℝ) (X : Fin 16 → V),
  (612294616482666 / 10 ^ 15 : ℝ) ≤ c ∧ c ≤ (612294616482727 / 10 ^ 15 : ℝ) ∧
  Sep c X ∧ (∀ i m, |X i m - (table i m : ℝ) / 10 ^ 12| < 1 / 10 ^ 11) ∧
  {p : Fin 16 × Fin 16 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 32 ∧
  ∀ Y : Fin 16 → V, Sep c Y → Congruent Y X

end N16
