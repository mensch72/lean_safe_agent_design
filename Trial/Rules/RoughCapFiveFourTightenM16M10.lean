import Trial.Rules.RoughCapFiveFourTightenM15

/-!
# Five-action exponent-four cap `74878836926120 / 50000000000000`

This sharpens `RoughCapFiveFourTightenM15.lean` by exactly
`167 / 50000000000000`.  The three ordered scalar caps are
`8954407358820 / 100000000000000`, `8254860277733 / 100000000000000`, and
`7669569289567 / 100000000000000`.  Their sum is `24878836926120 / 100000000000000`.
Each scalar certificate is an exact quotient-plus-remainder identity with
nonnegative quotient coefficients and nonnegative linear remainder.
-/

namespace SafeAgents.Rough.Cap4.FiveFourTightenM16M10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFourMaxRatioM9
open SafeAgents.Rough.Cap4.FiveFourThreeHalvesM7
open SafeAgents.Rough.Cap4.FiveFourSharperCap
open SafeAgents.Rough.Cap4.FiveFourTighterM2
open SafeAgents.Rough.Cap4.FiveFourTighterM9
open SafeAgents.Rough.Cap4.FiveFourM4
open SafeAgents.Rough.Cap4.FiveFourTightenM12M2

variable {A : Type} [DecidableEq A]

set_option maxHeartbeats 8000000

/-- ## k = 1: scalar bound `8954407358820 / 100000000000000` -/
lemma boundary_poly_nonneg_k1_m16m10 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (8954407358820 / 100000000000000 : ℝ) * u ^ 7 +
      (-13656838896177 / 5000000000000 : ℝ) * u ^ 4 +
      (20447720367941 / 5000000000000 : ℝ) * u ^ 3 +
      (-7052279632059 / 2500000000000 : ℝ) * u +
      (12947720367941 / 2500000000000 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (8954407358820 / 100000000000000 : ℝ) * u ^ 7 +
      (-13656838896177 / 5000000000000 : ℝ) * u ^ 4 +
      (20447720367941 / 5000000000000 : ℝ) * u ^ 3 +
      (-7052279632059 / 2500000000000 : ℝ) * u +
      (12947720367941 / 2500000000000 : ℝ) =
        (((447720367941 / 5000000000000 : ℝ) * u ^ 5 +
      (18135642181467683478539241 / 50000000000000000000000000 : ℝ) * u ^ 4 +
      (2203841108548173928536833618773217401623 / 2000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (2443045846886898483341061235060495375911599839151841 / 10000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (89455616256830978377385602963661861406031222623169326213215593141 / 160000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (10100691525282513639631315094698889589002167567673240861278582107782416216373323 / 8000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) *
          (u - (40506627529301 / 20000000000000 : ℝ)) ^ 2 +
        (7833007111626493561713709845009878393641433963435837005477822361070926320220187 / 320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (u - 1) +
        (3101904883281498514159101643299799792814726415771052355357247193615605183258697279329379628877 / 3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ (((447720367941 / 5000000000000 : ℝ) * u ^ 5 +
      (18135642181467683478539241 / 50000000000000000000000000 : ℝ) * u ^ 4 +
      (2203841108548173928536833618773217401623 / 2000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (2443045846886898483341061235060495375911599839151841 / 10000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (89455616256830978377385602963661861406031222623169326213215593141 / 160000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (10100691525282513639631315094698889589002167567673240861278582107782416216373323 / 8000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) : ℝ) := by
    positivity
  have hsq : 0 ≤ (u - (40506627529301 / 20000000000000 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (7833007111626493561713709845009878393641433963435837005477822361070926320220187 / 320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (u - 1) + (3101904883281498514159101643299799792814726415771052355357247193615605183258697279329379628877 / 3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    have hs : 0 ≤ (7833007111626493561713709845009878393641433963435837005477822361070926320220187 / 320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    have hst : 0 ≤ (3101904883281498514159101643299799792814726415771052355357247193615605183258697279329379628877 / 3200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    linarith [mul_nonneg hs hu1, hst]
  have hprod := mul_nonneg hQ hsq
  linarith

lemma deriv_poly_nonneg_k1_m16m10 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (447720367941 / 2500000000000 : ℝ) * u ^ 4 +
      (-13656838896177 / 5000000000000 : ℝ) * u +
      (20447720367941 / 5000000000000 : ℝ) := by
  have hcert :
      (447720367941 / 2500000000000 : ℝ) * u ^ 4 +
      (-13656838896177 / 5000000000000 : ℝ) * u +
      (20447720367941 / 5000000000000 : ℝ) =
        (((447720367941 / 2500000000000 : ℝ) * u ^ 2 +
      (447720367941 / 781250000000 : ℝ) * u +
      (1343161103823 / 976562500000 : ℝ)) *
          (u - (8 / 5 : ℝ)) ^ 2 +
        (126757765064211 / 625000000000000 : ℝ) * u + (1776649467445109 / 3125000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma cleared_poly_nonneg_k1_m16m10 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 1 ≤ X) :
    0 ≤ (8954407358820 / 100000000000000 : ℝ) * u * X ^ 2 +
      ((((-14552279632059 / 5000000000000 : ℝ) * u + (20447720367941 / 5000000000000 : ℝ)) * X) +
      (5447720367941 / 5000000000000 : ℝ)) := by
  let v : ℝ := X - (u ^ 3 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := boundary_poly_nonneg_k1_m16m10 hu
  have hD := deriv_poly_nonneg_k1_m16m10 hu0
  have hprod : 0 ≤ ((447720367941 / 2500000000000 : ℝ) * u ^ 4 +
      (-13656838896177 / 5000000000000 : ℝ) * u +
      (20447720367941 / 5000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (447720367941 / 5000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid :
      (8954407358820 / 100000000000000 : ℝ) * u * X ^ 2 +
      ((((-14552279632059 / 5000000000000 : ℝ) * u + (20447720367941 / 5000000000000 : ℝ)) * X) +
      (5447720367941 / 5000000000000 : ℝ)) =
      ((8954407358820 / 100000000000000 : ℝ) * u ^ 7 +
      (-13656838896177 / 5000000000000 : ℝ) * u ^ 4 +
      (20447720367941 / 5000000000000 : ℝ) * u ^ 3 +
      (-7052279632059 / 2500000000000 : ℝ) * u +
      (12947720367941 / 2500000000000 : ℝ)) +
      (((447720367941 / 2500000000000 : ℝ) * u ^ 4 +
      (-13656838896177 / 5000000000000 : ℝ) * u +
      (20447720367941 / 5000000000000 : ℝ)) * v) + (447720367941 / 5000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_two_max_le_8954407358820_100000000000000_m16m10 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 1 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (8954407358820 / 100000000000000 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have huX : 0 ≤ u * X := mul_nonneg hu0 (by nlinarith [pow_nonneg hu0 3])
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu0 3]
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 4 / (1 + u * X) ≤ 4 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 3 / (1 + X) - 4 / (1 + Y) ≤
      3 / (1 + X) - 4 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 3 / (1 + X) - 4 / (1 + u * X) =
      ((3 * u - 4) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := cleared_poly_nonneg_k1_m16m10 hu hX
  nlinarith [hpoly]


/-- ## k = 2: scalar bound `8254860277733 / 100000000000000` -/
lemma boundary_poly_nonneg_k2_m16m10 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (8254860277733 / 100000000000000 : ℝ) * u ^ 7 +
      (-51745139722267 / 20000000000000 : ℝ) * u ^ 4 +
      (408254860277733 / 100000000000000 : ℝ) * u ^ 3 +
      (-275235419166801 / 50000000000000 : ℝ) * u +
      (924764580833199 / 100000000000000 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (8254860277733 / 100000000000000 : ℝ) * u ^ 7 +
      (-51745139722267 / 20000000000000 : ℝ) * u ^ 4 +
      (408254860277733 / 100000000000000 : ℝ) * u ^ 3 +
      (-275235419166801 / 50000000000000 : ℝ) * u +
      (924764580833199 / 100000000000000 : ℝ) =
        (((8254860277733 / 100000000000000 : ℝ) * u ^ 5 +
      (1697719817005734846954756829 / 5000000000000000000000000000 : ℝ) * u ^ 4 +
      (1047474753084080390053194884082963305012031 / 1000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (7127529357001408955720748420679146575381909940756623501 / 25000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (1649418900910224257094047576341669208848965307847468824751541561036613 / 2000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (1093172276768165472671074912214381251659385166202459800762906073571490493658589370807 / 500000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) *
          (u - (205663059081113 / 100000000000000 : ℝ)) ^ 2 +
        (1673668449299470706256950262558399852570268923143492571244408649766753424849243625779 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (u - 1) +
        (2556799287913666614636913065514812311838802498625479110086646732850435729244568154804482673066223417 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ (((8254860277733 / 100000000000000 : ℝ) * u ^ 5 +
      (1697719817005734846954756829 / 5000000000000000000000000000 : ℝ) * u ^ 4 +
      (1047474753084080390053194884082963305012031 / 1000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (7127529357001408955720748420679146575381909940756623501 / 25000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (1649418900910224257094047576341669208848965307847468824751541561036613 / 2000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (1093172276768165472671074912214381251659385166202459800762906073571490493658589370807 / 500000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) : ℝ) := by
    positivity
  have hsq : 0 ≤ (u - (205663059081113 / 100000000000000 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (1673668449299470706256950262558399852570268923143492571244408649766753424849243625779 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (u - 1) + (2556799287913666614636913065514812311838802498625479110086646732850435729244568154804482673066223417 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    have hs : 0 ≤ (1673668449299470706256950262558399852570268923143492571244408649766753424849243625779 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    have hst : 0 ≤ (2556799287913666614636913065514812311838802498625479110086646732850435729244568154804482673066223417 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    linarith [mul_nonneg hs hu1, hst]
  have hprod := mul_nonneg hQ hsq
  linarith

lemma deriv_poly_nonneg_k2_m16m10 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (8254860277733 / 50000000000000 : ℝ) * u ^ 4 +
      (-51745139722267 / 20000000000000 : ℝ) * u +
      (408254860277733 / 100000000000000 : ℝ) := by
  have hcert :
      (8254860277733 / 50000000000000 : ℝ) * u ^ 4 +
      (-51745139722267 / 20000000000000 : ℝ) * u +
      (408254860277733 / 100000000000000 : ℝ) =
        (((8254860277733 / 50000000000000 : ℝ) * u ^ 2 +
      (8254860277733 / 15000000000000 : ℝ) * u +
      (8254860277733 / 6000000000000 : ℝ)) *
          (u - (5 / 3 : ℝ)) ^ 2 +
        (253853283045391 / 540000000000000 : ℝ) * u + (704305880332541 / 2700000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma cleared_poly_nonneg_k2_m16m10 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 2 ≤ X) :
    0 ≤ (8254860277733 / 100000000000000 : ℝ) * u * X ^ 2 +
      ((((-291745139722267 / 100000000000000 : ℝ) * u + (408254860277733 / 100000000000000 : ℝ)) * X) +
      (108254860277733 / 100000000000000 : ℝ)) := by
  let v : ℝ := X - (u ^ 3 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := boundary_poly_nonneg_k2_m16m10 hu
  have hD := deriv_poly_nonneg_k2_m16m10 hu0
  have hprod : 0 ≤ ((8254860277733 / 50000000000000 : ℝ) * u ^ 4 +
      (-51745139722267 / 20000000000000 : ℝ) * u +
      (408254860277733 / 100000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (8254860277733 / 100000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid :
      (8254860277733 / 100000000000000 : ℝ) * u * X ^ 2 +
      ((((-291745139722267 / 100000000000000 : ℝ) * u + (408254860277733 / 100000000000000 : ℝ)) * X) +
      (108254860277733 / 100000000000000 : ℝ)) =
      ((8254860277733 / 100000000000000 : ℝ) * u ^ 7 +
      (-51745139722267 / 20000000000000 : ℝ) * u ^ 4 +
      (408254860277733 / 100000000000000 : ℝ) * u ^ 3 +
      (-275235419166801 / 50000000000000 : ℝ) * u +
      (924764580833199 / 100000000000000 : ℝ)) +
      (((8254860277733 / 50000000000000 : ℝ) * u ^ 4 +
      (-51745139722267 / 20000000000000 : ℝ) * u +
      (408254860277733 / 100000000000000 : ℝ)) * v) + (8254860277733 / 100000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_three_max_le_8254860277733_100000000000000_m16m10 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 2 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (8254860277733 / 100000000000000 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have huX : 0 ≤ u * X := mul_nonneg hu0 (by nlinarith [pow_nonneg hu0 3])
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu0 3]
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 4 / (1 + u * X) ≤ 4 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 3 / (1 + X) - 4 / (1 + Y) ≤
      3 / (1 + X) - 4 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 3 / (1 + X) - 4 / (1 + u * X) =
      ((3 * u - 4) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := cleared_poly_nonneg_k2_m16m10 hu hX
  nlinarith [hpoly]


/-- ## k = 3: scalar bound `7669569289567 / 100000000000000` -/
lemma boundary_poly_nonneg_k3_m16m10 {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (7669569289567 / 100000000000000 : ℝ) * u ^ 7 +
      (-246313014973031 / 100000000000000 : ℝ) * u ^ 4 +
      (407669569289567 / 100000000000000 : ℝ) * u ^ 3 +
      (-201991292131299 / 25000000000000 : ℝ) * u +
      (332669569289567 / 25000000000000 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have hcert :
      (7669569289567 / 100000000000000 : ℝ) * u ^ 7 +
      (-246313014973031 / 100000000000000 : ℝ) * u ^ 4 +
      (407669569289567 / 100000000000000 : ℝ) * u ^ 3 +
      (-201991292131299 / 25000000000000 : ℝ) * u +
      (332669569289567 / 25000000000000 : ℝ) =
        (((7669569289567 / 100000000000000 : ℝ) * u ^ 5 +
      (40019648735861435624913313 / 125000000000000000000000000 : ℝ) * u ^ 4 +
      (626465016928801585898244529349861781021 / 625000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (127466811075609730194223127011136704858165689837473 / 390625000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (837718738031070280128167987138476946230009153557167061382865247 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (14914837920208613244700471433805913543943496676720260782991168419203924918499 / 4882812500000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) *
          (u - (5217978640639 / 2500000000000 : ℝ)) ^ 2 +
        (14232425499010883592326454848951317760272281204290440886672847113272063322009 / 24414062500000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (u - 1) +
        (9239638878516742037897736674835010150907207970463712845533986620894406483217856135489821 / 30517578125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ (((7669569289567 / 100000000000000 : ℝ) * u ^ 5 +
      (40019648735861435624913313 / 125000000000000000000000000 : ℝ) * u ^ 4 +
      (626465016928801585898244529349861781021 / 625000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (127466811075609730194223127011136704858165689837473 / 390625000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (837718738031070280128167987138476946230009153557167061382865247 / 781250000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (14914837920208613244700471433805913543943496676720260782991168419203924918499 / 4882812500000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) : ℝ) := by
    positivity
  have hsq : 0 ≤ (u - (5217978640639 / 2500000000000 : ℝ)) ^ 2 := sq_nonneg _
  have hlin : 0 ≤ (14232425499010883592326454848951317760272281204290440886672847113272063322009 / 24414062500000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * (u - 1) + (9239638878516742037897736674835010150907207970463712845533986620894406483217856135489821 / 30517578125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    have hs : 0 ≤ (14232425499010883592326454848951317760272281204290440886672847113272063322009 / 24414062500000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    have hst : 0 ≤ (9239638878516742037897736674835010150907207970463712845533986620894406483217856135489821 / 30517578125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    have hu1 : 0 ≤ u - 1 := by linarith
    linarith [mul_nonneg hs hu1, hst]
  have hprod := mul_nonneg hQ hsq
  linarith

lemma deriv_poly_nonneg_k3_m16m10 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (7669569289567 / 50000000000000 : ℝ) * u ^ 4 +
      (-246313014973031 / 100000000000000 : ℝ) * u +
      (407669569289567 / 100000000000000 : ℝ) := by
  have hcert :
      (7669569289567 / 50000000000000 : ℝ) * u ^ 4 +
      (-246313014973031 / 100000000000000 : ℝ) * u +
      (407669569289567 / 100000000000000 : ℝ) =
        (((7669569289567 / 50000000000000 : ℝ) * u ^ 2 +
      (7669569289567 / 15000000000000 : ℝ) * u +
      (7669569289567 / 6000000000000 : ℝ)) *
          (u - (5 / 3 : ℝ)) ^ 2 +
        (1019117885295163 / 2700000000000000 : ℝ) * u + (1420116758859559 / 2700000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma cleared_poly_nonneg_k3_m16m10 {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 3 ≤ X) :
    0 ≤ (7669569289567 / 100000000000000 : ℝ) * u * X ^ 2 +
      ((((-292330430710433 / 100000000000000 : ℝ) * u + (407669569289567 / 100000000000000 : ℝ)) * X) +
      (107669569289567 / 100000000000000 : ℝ)) := by
  let v : ℝ := X - (u ^ 3 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := boundary_poly_nonneg_k3_m16m10 hu
  have hD := deriv_poly_nonneg_k3_m16m10 hu0
  have hprod : 0 ≤ ((7669569289567 / 50000000000000 : ℝ) * u ^ 4 +
      (-246313014973031 / 100000000000000 : ℝ) * u +
      (407669569289567 / 100000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (7669569289567 / 100000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid :
      (7669569289567 / 100000000000000 : ℝ) * u * X ^ 2 +
      ((((-292330430710433 / 100000000000000 : ℝ) * u + (407669569289567 / 100000000000000 : ℝ)) * X) +
      (107669569289567 / 100000000000000 : ℝ)) =
      ((7669569289567 / 100000000000000 : ℝ) * u ^ 7 +
      (-246313014973031 / 100000000000000 : ℝ) * u ^ 4 +
      (407669569289567 / 100000000000000 : ℝ) * u ^ 3 +
      (-201991292131299 / 25000000000000 : ℝ) * u +
      (332669569289567 / 25000000000000 : ℝ)) +
      (((7669569289567 / 50000000000000 : ℝ) * u ^ 4 +
      (-246313014973031 / 100000000000000 : ℝ) * u +
      (407669569289567 / 100000000000000 : ℝ)) * v) + (7669569289567 / 100000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_four_max_le_7669569289567_100000000000000_m16m10 {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 3 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (7669569289567 / 100000000000000 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have huX : 0 ≤ u * X := mul_nonneg hu0 (by nlinarith [pow_nonneg hu0 3])
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu0 3]
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 4 / (1 + u * X) ≤ 4 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 3 / (1 + X) - 4 / (1 + Y) ≤
      3 / (1 + X) - 4 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 3 / (1 + X) - 4 / (1 + u * X) =
      ((3 * u - 4) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := cleared_poly_nonneg_k3_m16m10 hu hX
  nlinarith [hpoly]

/-- Ordered negative-mass bound `24878836926120 / 100000000000000`. -/
lemma sum_neg_menuCoeff_four_le_24878836926120_100000000000000_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ 24878836926120 / 100000000000000 := by
  classical
  have hx' := hn_mem x hx
  have hy' := hn_mem y hy
  have hz' := hn_mem z hz
  have hb' := hp_mem b hb
  have hc' := hp_mem c hc
  have hx_t : x ∈ t := hx'.1
  have hy_t : y ∈ t := hy'.1
  have hz_t : z ∈ t := hz'.1
  have hb_t : b ∈ t := hb'.1
  have hc_t : c ∈ t := hc'.1
  have hx_neg : f x < 0 := hx'.2
  have hy_neg : f y < 0 := hy'.2
  have hz_neg : f z < 0 := hz'.2
  have hb0 : 0 ≤ f b := hb'.2
  have hc0 : 0 ≤ f c := hc'.2
  have hne_of_neg_nonneg {u v : A} (hu : f u < 0) (hv : 0 ≤ f v) : v ≠ u := by
    intro h
    subst v
    exact (not_lt_of_ge hv) hu
  have hbx : b ≠ x := hne_of_neg_nonneg hx_neg hb0
  have hcx : c ≠ x := hne_of_neg_nonneg hx_neg hc0
  have hby : b ≠ y := hne_of_neg_nonneg hy_neg hb0
  have hcy : c ≠ y := hne_of_neg_nonneg hy_neg hc0
  have hbz : b ≠ z := hne_of_neg_nonneg hz_neg hb0
  have hcz : c ≠ z := hne_of_neg_nonneg hz_neg hc0
  have hbq : ∀ u ∈ n, q b ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    apply SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
      ht hq hu'.1 hb_t
    · rw [← hf u hu'.1]
      exact hu'.2
    · rw [← hf b hb_t]
      exact hb0
  have hcq : ∀ u ∈ n, q c ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    apply SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
      ht hq hu'.1 hc_t
    · rw [← hf u hu'.1]
      exact hu'.2
    · rw [← hf c hc_t]
      exact hc0
  have hx_bound_menu : -menuCoeff t 4 q x ≤ 8954407358820 / 100000000000000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := 8954407358820 / 100000000000000) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Finset.mem_erase.2 ⟨hbx, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcx, hc_t⟩
    · rw [Finset.card_pair hbc]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact hbq x hx
      · exact hcq x hx
    · intro u X Y hu hY0 hX hY
      exact normalized_neg_four_two_max_le_8954407358820_100000000000000_m16m10 hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 4 q y ≤ 8254860277733 / 100000000000000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := 8254860277733 / 100000000000000) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact Finset.mem_erase.2 ⟨hby, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcy, hc_t⟩
      · exact Finset.mem_erase.2 ⟨hxy, hx_t⟩
    · rw [hcard_bcx]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact hbq y hy
      · exact hcq y hy
      · exact hxyq
    · intro u X Y hu hY0 hX hY
      exact normalized_neg_four_three_max_le_8254860277733_100000000000000_m16m10 hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 4 q z ≤ 7669569289567 / 100000000000000 := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := 7669569289567 / 100000000000000) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact Finset.mem_erase.2 ⟨hbz, hb_t⟩
      · exact Finset.mem_erase.2 ⟨hcz, hc_t⟩
      · exact Finset.mem_erase.2 ⟨hxz, hx_t⟩
      · exact Finset.mem_erase.2 ⟨hyz, hy_t⟩
    · rw [hcard_bcxy]
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact hbq z hz
      · exact hcq z hz
      · exact hxzq
      · exact hyzq
    · intro u X Y hu hY0 hX hY
      exact normalized_neg_four_four_max_le_7669569289567_100000000000000_m16m10 hu hY0 hX hY
  have hx_bound : -f x ≤ 8954407358820 / 100000000000000 := by rwa [hf x hx_t]
  have hy_bound : -f y ≤ 8254860277733 / 100000000000000 := by rwa [hf y hy_t]
  have hz_bound : -f z ≤ 7669569289567 / 100000000000000 := by rwa [hf z hz_t]
  have hsub : ({x, y, z} : Finset A) ⊆ n := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  have hcard_xyz : ({x, y, z} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hxy, hxz, hyz⟩
  have hn_eq : n = {x, y, z} :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hsum : (∑ a ∈ ({x, y, z} : Finset A), -f a) = -f x + -f y + -f z := by
    rw [Finset.sum_insert (by simp [hxy, hxz]),
      Finset.sum_insert (by simp [hyz]), Finset.sum_singleton]
    ring
  rw [hn_eq, hsum]
  have hconst : (8954407358820 / 100000000000000 : ℝ) + 8254860277733 / 100000000000000 + 7669569289567 / 100000000000000 = 24878836926120 / 100000000000000 := by
    norm_num
  linarith

/-- The five-action exponent-four absolute-coefficient cap `74878836926120 / 50000000000000`. -/
lemma sum_abs_menuCoeff_four_le_74878836926120_50000000000000 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ 74878836926120 / 50000000000000 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 74878836926120 / 50000000000000
  have hf : ∀ a ∈ t, f a = menuCoeff t 4 q a := by
    intro a _
    rfl
  have hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0 := by
    intro a ha
    exact Finset.mem_filter.1 ha
  have hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a := by
    intro a ha
    have ha' := Finset.mem_filter.1 ha
    exact ⟨ha'.1, le_of_not_gt ha'.2⟩
  have hsum : (∑ a ∈ t, f a) = 1 := by
    dsimp [f]
    exact sum_menuCoeff ht hq
  have hpoint (b : A) : |f b| = f b + 2 * (if f b < 0 then -f b else 0) := by
    split_ifs with h
    · rw [abs_of_neg h]
      ring
    · rw [abs_of_nonneg (le_of_not_gt h)]
      ring
  have habs : (∑ b ∈ t, |f b|) = 1 + 2 * ∑ b ∈ n, -f b := by
    calc
      (∑ b ∈ t, |f b|) = ∑ b ∈ t, (f b + 2 * (if f b < 0 then -f b else 0)) := by
        apply sum_congr rfl
        intro b hb
        exact hpoint b
      _ = (∑ b ∈ t, f b) + 2 * ∑ b ∈ t, (if f b < 0 then -f b else 0) := by
        rw [sum_add_distrib, Finset.mul_sum]
      _ = 1 + 2 * ∑ b ∈ n, -f b := by
        rw [hsum, Finset.sum_filter]
  have hcards : n.card + p.card = t.card := by
    dsimp [n, p]
    exact Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
  have hex : ∃ a ∈ t, 0 ≤ f a := by
    by_contra! h
    have hlt : (∑ a ∈ t, f a) < ∑ _a ∈ t, (0 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ht (fun a ha => by simpa using h a ha)
    simp only [sum_const_zero] at hlt
    linarith
  obtain ⟨a₀, ha₀, ha₀0⟩ := hex
  have hpnonempty : p.Nonempty :=
    ⟨a₀, Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩⟩
  have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
  by_cases hn2 : n.card ≤ 2
  · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (3 / 28) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (3 / 28 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := hn_mem b hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.neg_menuCoeff_four_le_three_twentyEighth_any
            ht hq hb'.1
        _ = (n.card : ℝ) * (3 / 28) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hmul : (n.card : ℝ) * (3 / 28 : ℝ) ≤ 2 * (3 / 28 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ 74878836926120 / 50000000000000 := by norm_num
    linarith
  · have hn3 : 3 ≤ n.card := by omega
    have hp_cases : p.card = 1 ∨ 2 ≤ p.card := by omega
    rcases hp_cases with hp1 | hp2
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp1
      have hap : a ∈ p := by rw [ha_eq]; simp
      have hat : a ∈ t := (hp_mem a hap).1
      have hsum_p : (∑ b ∈ p, f b) = f a := by rw [ha_eq]; simp
      have hsum_split : (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = 1 := by
        calc
          (∑ b ∈ n, f b) + (∑ b ∈ p, f b) = ∑ b ∈ t, f b := by
            simpa only [n, p] using
              (Finset.sum_filter_add_sum_filter_not t (fun a => f a < 0) f)
          _ = 1 := hsum
      rw [hsum_p] at hsum_split
      have hneg_sum : (∑ b ∈ n, -f b) = f a - 1 := by
        rw [Finset.sum_neg_distrib]
        linarith
      rw [habs, hneg_sum]
      have hfa : f a ≤ 311 / 250 := by
        dsimp [f]
        exact menuCoeff_four_le_311_250 ht hcard hq hat
      linarith
    · have hn3card : n.card = 3 := by omega
      have hp2card : p.card = 2 := by omega
      obtain ⟨x, y, z, hxy, hxz, hyz, hnxyz⟩ := Finset.card_eq_three.1 hn3card
      obtain ⟨b, c, hbc, hpbc⟩ := Finset.card_eq_two.1 hp2card
      have hx : x ∈ n := by rw [hnxyz]; simp
      have hy : y ∈ n := by rw [hnxyz]; simp
      have hz : z ∈ n := by rw [hnxyz]; simp
      have hb : b ∈ p := by rw [hpbc]; simp
      have hc : c ∈ p := by rw [hpbc]; simp
      have hordered (u v w : A) (hu : u ∈ n) (hv : v ∈ n) (hw : w ∈ n)
          (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
          (huvq : q u ≤ q v) (hvwq : q v ≤ q w) :
          (∑ a ∈ n, -f a) ≤ 24878836926120 / 100000000000000 := by
        exact sum_neg_menuCoeff_four_le_24878836926120_100000000000000_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 24878836926120 / 100000000000000 := by
        rcases le_total (q x) (q y) with hxyq | hyxq
        · rcases le_total (q y) (q z) with hyzq | hzyq
          · exact hordered x y z hx hy hz hxy hxz hyz hxyq hyzq
          · rcases le_total (q x) (q z) with hxzq | hzxq
            · exact hordered x z y hx hz hy hxz hxy (Ne.symm hyz) hxzq hzyq
            · exact hordered z x y hz hx hy (Ne.symm hxz) (Ne.symm hyz) hxy hzxq hxyq
        · rcases le_total (q x) (q z) with hxzq | hzxq
          · exact hordered y x z hy hx hz (Ne.symm hxy) hyz hxz hyxq hxzq
          · rcases le_total (q y) (q z) with hyzq | hzyq
            · exact hordered y z x hy hz hx hyz (Ne.symm hxy) (Ne.symm hxz) hyzq hzxq
            · exact hordered z y x hz hy hx (Ne.symm hyz) (Ne.symm hxz) (Ne.symm hxy) hzyq hyxq
      rw [habs]
      have hcap : 1 + 2 * (24878836926120 / 100000000000000 : ℝ) = 74878836926120 / 50000000000000 := by norm_num
      linarith


/-! ## Packaged cap and bracket -/

/-- The finite five-action menu bound with the tightened cap. -/
lemma menuMeanBound_fin_five_four_74878836926120_50000000000000 :
    MenuMeanBound (Fin 5) 5 4 (74878836926120 / 50000000000000) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_74878836926120_50000000000000 ht hcard hq

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_five_four_74878836926120_50000000000000 :
    UniversalMenuBound 5 4 (74878836926120 / 50000000000000) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_74878836926120_50000000000000 ht hcard hq

/-- Upper bound for the five-action exponent-four sharp constant. -/
lemma sharpMenuConstant_five_four_le_74878836926120_50000000000000 :
    sharpMenuConstant 5 4 ≤ 74878836926120 / 50000000000000 :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_five_four_74878836926120_50000000000000

/-- The new cap is strictly below the audited M15 cap. -/
lemma sharpMenuConstant_five_four_lt_74878836926287_50000000000000_m16m10 :
    sharpMenuConstant 5 4 < 74878836926287 / 50000000000000 := by
  apply lt_of_le_of_lt sharpMenuConstant_five_four_le_74878836926120_50000000000000
  norm_num

/-- Exact improvement over the audited M15 cap. -/
lemma cap_74878836926287_50000000000000_improvement_m16m10 :
    (74878836926287 / 50000000000000 : ℝ) - 74878836926120 / 50000000000000 =
      167 / 50000000000000 := by
  norm_num

/-- Exact bracket using the audited high-precision symmetric witness. -/
theorem sharpMenuConstant_five_four_bracket_m16m10 :
    SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue ≤
      sharpMenuConstant 5 4 ∧
        sharpMenuConstant 5 4 ≤ (74878836926120 / 50000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue_le_sharpMenuConstant
      (by norm_num),
    sharpMenuConstant_five_four_le_74878836926120_50000000000000⟩

/-- A decimal-endpoint bracket for the tightened cap. -/
theorem sharpMenuConstant_five_four_bracket_explicit_m16m10 :
    (1486166 / 1000000 : ℝ) ≤ sharpMenuConstant 5 4 ∧
      sharpMenuConstant 5 4 ≤ 74878836926120 / 50000000000000 := by
  constructor
  · apply le_trans ?_ (SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue_le_sharpMenuConstant
      (K := 5) (by norm_num))
    norm_num [SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue]
  · exact sharpMenuConstant_five_four_le_74878836926120_50000000000000

lemma sharpMenuConstant_five_four_bracket_explicit_width_m16m10 :
    (74878836926120 / 50000000000000 : ℝ) - 1486166 / 1000000 =
      570536926120 / 50000000000000 := by
  norm_num

end SafeAgents.Rough.Cap4.FiveFourTightenM16M10
