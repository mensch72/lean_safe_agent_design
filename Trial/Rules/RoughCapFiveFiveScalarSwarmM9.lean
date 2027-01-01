import Trial.Rules.RoughCapFiveFiveScalarTightenM9

/-!
# A further five-action exponent-five cap: `1882955971 / 1250000000`

The three ordered negative scalar bounds are lowered to
`90721649/1000000000 = 0.090721649`,
`210115099/2500000000 = 0.0840460396`, and
`392073499/5000000000 = 0.0784146998`.
Their sum is `632955971/2500000000 = 0.2531823884`, giving cap
`1882955971/1250000000 = 1.5063647768`.  This is exactly
`1/312500000` below the preceding cap `75318239/50000000`.
Each boundary and derivative polynomial retains an exact rational
square-plus-linear certificate with strictly positive coefficients.
-/
namespace SafeAgents.Rough.Cap4.FiveFiveScalarSwarmM9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1

set_option maxHeartbeats 1000000 in
lemma refine_negative_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (90721649/1000000000 : ℝ) * u ^9 +
        (-3727835053/1000000000 : ℝ) * u ^5 +
        (5090721649/1000000000 : ℝ) * u ^4 +
        (-1909278351/500000000 : ℝ) * u +
        (3090721649/500000000 : ℝ) := by
  have hcert :
      (90721649/1000000000 : ℝ) * u ^ 9 +
        (-3727835053/1000000000 : ℝ) * u ^ 5 +
        (5090721649/1000000000 : ℝ) * u ^ 4 +
        (-1909278351/500000000 : ℝ) * u +
        (3090721649/500000000 : ℝ) =
        ((90721649/1000000000 : ℝ) * u ^ 7 +
        (3135903480158641/10000000000000000 : ℝ) * u ^ 6 +
        (325188885296972813885907/400000000000000000000000 : ℝ) * u ^ 5 +
        (3746848991217396450699454505521/2000000000000000000000000000000 : ℝ) * u ^ 4 +
        (10223643625859690150735540623830539889/32000000000000000000000000000000000000 : ℝ) * u ^ 3 +
        (958476409529410635276698602793950467158032403/1600000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
        (71446370820430382034690065713095243494675096165363863/64000000000000000000000000000000000000000000000000000 : ℝ) * u +
        (331105178565815995701067020426803460506118537306723692786481/160000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (34566209/20000000 : ℝ)) ^ 2 +
        ((8116991330891439052676962748133359652253866574430983651584761/25600000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (352989918183166765942881275696030952553362836325567173669304218895439/64000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_negative_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (90721649/500000000 : ℝ) * u ^5 +
        (-3727835053/1000000000 : ℝ) * u +
        (5090721649/1000000000 : ℝ) := by
  have hcert :
      (90721649/500000000 : ℝ) * u ^ 5 +
        (-3727835053/1000000000 : ℝ) * u +
        (5090721649/1000000000 : ℝ) =
        ((90721649/500000000 : ℝ) * u ^ 3 +
        (2630927821/5000000000 : ℝ) * u ^ 2 +
        (228890720427/200000000000 : ℝ) * u +
        (2212610297461/1000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 +
        ((4520337778369/16000000000000 : ℝ) * u + (175483399435299/400000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (90721649/1000000000 : ℝ) * u * X ^ 2 +
      (((90721649/1000000000 : ℝ) - 4) * u + ((90721649/1000000000 : ℝ) + 5)) * X +
      ((90721649/1000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k1 hu
  have hD := refine_negative_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((90721649/500000000 : ℝ) * u ^ 5 +
        (-3727835053/1000000000 : ℝ) * u +
        (5090721649/1000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (90721649/1000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (90721649/1000000000 : ℝ) * u * X ^ 2 +
      (((90721649/1000000000 : ℝ) - 4) * u + ((90721649/1000000000 : ℝ) + 5)) * X +
      ((90721649/1000000000 : ℝ) + 1) =
      ((90721649/1000000000 : ℝ) * u ^ 9 +
        (-3727835053/1000000000 : ℝ) * u ^ 5 +
        (5090721649/1000000000 : ℝ) * u ^ 4 +
        (-1909278351/500000000 : ℝ) * u +
        (3090721649/500000000 : ℝ)) +
        ((90721649/500000000 : ℝ) * u ^ 5 +
        (-3727835053/1000000000 : ℝ) * u +
        (5090721649/1000000000 : ℝ)) * v +
        (90721649/1000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (90721649/1000000000 : ℝ) := by
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu 4]
  have huX : 0 ≤ u * X := mul_nonneg hu hX0
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 5 / (1 + u * X) ≤ 5 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 4 / (1 + X) - 5 / (1 + Y) ≤
      4 / (1 + X) - 5 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 4 / (1 + X) - 5 / (1 + u * X) =
      ((4 * u - 5) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := refine_negative_cleared_poly_nonneg_k1 hu hX
  have hdiff : (90721649/1000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (90721649/1000000000 : ℝ) * u * X ^ 2 +
        (((90721649/1000000000 : ℝ) - 4) * u + ((90721649/1000000000 : ℝ) + 5)) * X +
        ((90721649/1000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (90721649/1000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 1000000 in
lemma refine_negative_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (210115099/2500000000 : ℝ) * u ^9 +
        (-1789884901/500000000 : ℝ) * u ^5 +
        (12710115099/2500000000 : ℝ) * u ^4 +
        (-9369654703/1250000000 : ℝ) * u +
        (28130345297/2500000000 : ℝ) := by
  have hcert :
      (210115099/2500000000 : ℝ) * u ^ 9 +
        (-1789884901/500000000 : ℝ) * u ^ 5 +
        (12710115099/2500000000 : ℝ) * u ^ 4 +
        (-9369654703/1250000000 : ℝ) * u +
        (28130345297/2500000000 : ℝ) =
        ((210115099/2500000000 : ℝ) * u ^ 7 +
        (7347766824934701/25000000000000000 : ℝ) * u ^ 6 +
        (770858604220693967926497/1000000000000000000000000 : ℝ) * u ^ 5 +
        (8985692930153302658829739154301/5000000000000000000000000000000 : ℝ) * u ^ 4 +
        (27849885760354094486505085343997675899/80000000000000000000000000000000000000 : ℝ) * u ^ 3 +
        (3228290323879651303973656946974746545176601703/4000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
        (281285630329792954871592106451358447538572587294514093/160000000000000000000000000000000000000000000000000000 : ℝ) * u +
        (1472172598568327371951612724450512675822134793376289920073501/400000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (34970199/20000000 : ℝ)) ^ 2 +
        ((13506114011257765663190100415689302880962734663479979821370291/64000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (413418597008375371245698364562072285515762206359323008125632941226899/160000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_negative_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (210115099/1250000000 : ℝ) * u ^5 +
        (-1789884901/500000000 : ℝ) * u +
        (12710115099/2500000000 : ℝ) := by
  have hcert :
      (210115099/1250000000 : ℝ) * u ^ 5 +
        (-1789884901/500000000 : ℝ) * u +
        (12710115099/2500000000 : ℝ) =
        ((210115099/1250000000 : ℝ) * u ^ 3 +
        (6093337871/12500000000 : ℝ) * u ^ 2 +
        (530120394777/500000000000 : ℝ) * u +
        (5124497149511/2500000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 +
        ((5419625255819/40000000000000 : ℝ) * u + (774343936861249/1000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (210115099/2500000000 : ℝ) * u * X ^ 2 +
      (((210115099/2500000000 : ℝ) - 4) * u + ((210115099/2500000000 : ℝ) + 5)) * X +
      ((210115099/2500000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k2 hu
  have hD := refine_negative_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((210115099/1250000000 : ℝ) * u ^ 5 +
        (-1789884901/500000000 : ℝ) * u +
        (12710115099/2500000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (210115099/2500000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (210115099/2500000000 : ℝ) * u * X ^ 2 +
      (((210115099/2500000000 : ℝ) - 4) * u + ((210115099/2500000000 : ℝ) + 5)) * X +
      ((210115099/2500000000 : ℝ) + 1) =
      ((210115099/2500000000 : ℝ) * u ^ 9 +
        (-1789884901/500000000 : ℝ) * u ^ 5 +
        (12710115099/2500000000 : ℝ) * u ^ 4 +
        (-9369654703/1250000000 : ℝ) * u +
        (28130345297/2500000000 : ℝ)) +
        ((210115099/1250000000 : ℝ) * u ^ 5 +
        (-1789884901/500000000 : ℝ) * u +
        (12710115099/2500000000 : ℝ)) * v +
        (210115099/2500000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (210115099/2500000000 : ℝ) := by
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu 4]
  have huX : 0 ≤ u * X := mul_nonneg hu hX0
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 5 / (1 + u * X) ≤ 5 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 4 / (1 + X) - 5 / (1 + Y) ≤
      4 / (1 + X) - 5 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 4 / (1 + X) - 5 / (1 + u * X) =
      ((4 * u - 5) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := refine_negative_cleared_poly_nonneg_k2 hu hX
  have hdiff : (210115099/2500000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (210115099/2500000000 : ℝ) * u * X ^ 2 +
        (((210115099/2500000000 : ℝ) - 4) * u + ((210115099/2500000000 : ℝ) + 5)) * X +
        ((210115099/2500000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (210115099/2500000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 1000000 in
lemma refine_negative_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (392073499/5000000000 : ℝ) * u ^9 +
        (-17255485507/5000000000 : ℝ) * u ^5 +
        (25392073499/5000000000 : ℝ) * u ^4 +
        (-13823779503/1250000000 : ℝ) * u +
        (20392073499/1250000000 : ℝ) := by
  have hcert :
      (392073499/5000000000 : ℝ) * u ^ 9 +
        (-17255485507/5000000000 : ℝ) * u ^ 5 +
        (25392073499/5000000000 : ℝ) * u ^ 4 +
        (-13823779503/1250000000 : ℝ) * u +
        (20392073499/1250000000 : ℝ) =
        ((392073499/5000000000 : ℝ) * u ^ 7 +
        (6932583622072653/25000000000000000 : ℝ) * u ^ 6 +
        (367742648760583419690273/500000000000000000000000 : ℝ) * u ^ 5 +
        (2167456416919791885900064858077/1250000000000000000000000000000 : ℝ) * u ^ 4 +
        (3813661729143971398326404110594228219/10000000000000000000000000000000000000 : ℝ) * u ^ 3 +
        (251466005981471713712750600631094667354321479/250000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
        (11823870678680021079696448828873278484908350087813997/5000000000000000000000000000000000000000000000000000 : ℝ) * u +
        (32611900134379186361292910309737356079791607896451951344637/6250000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (17681847/10000000 : ℝ)) ^ 2 +
        ((125270351804488334829934097351151555024381497218745841340851/500000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (745094077497706508095736771878146760833533899616356722391644196467/625000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_negative_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (392073499/2500000000 : ℝ) * u ^5 +
        (-17255485507/5000000000 : ℝ) * u +
        (25392073499/5000000000 : ℝ) := by
  have hcert :
      (392073499/2500000000 : ℝ) * u ^ 5 +
        (-17255485507/5000000000 : ℝ) * u +
        (25392073499/5000000000 : ℝ) =
        ((392073499/2500000000 : ℝ) * u ^ 3 +
        (1176220497/2500000000 : ℝ) * u ^ 2 +
        (10585984473/10000000000 : ℝ) * u +
        (10585984473/5000000000 : ℝ)) * (u - (3/2 : ℝ)) ^ 2 +
        ((20745883039/40000000000 : ℝ) * u + (6294433739/20000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (392073499/5000000000 : ℝ) * u * X ^ 2 +
      (((392073499/5000000000 : ℝ) - 4) * u + ((392073499/5000000000 : ℝ) + 5)) * X +
      ((392073499/5000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k3 hu
  have hD := refine_negative_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((392073499/2500000000 : ℝ) * u ^ 5 +
        (-17255485507/5000000000 : ℝ) * u +
        (25392073499/5000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (392073499/5000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (392073499/5000000000 : ℝ) * u * X ^ 2 +
      (((392073499/5000000000 : ℝ) - 4) * u + ((392073499/5000000000 : ℝ) + 5)) * X +
      ((392073499/5000000000 : ℝ) + 1) =
      ((392073499/5000000000 : ℝ) * u ^ 9 +
        (-17255485507/5000000000 : ℝ) * u ^ 5 +
        (25392073499/5000000000 : ℝ) * u ^ 4 +
        (-13823779503/1250000000 : ℝ) * u +
        (20392073499/1250000000 : ℝ)) +
        ((392073499/2500000000 : ℝ) * u ^ 5 +
        (-17255485507/5000000000 : ℝ) * u +
        (25392073499/5000000000 : ℝ)) * v +
        (392073499/5000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (392073499/5000000000 : ℝ) := by
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu 4]
  have huX : 0 ≤ u * X := mul_nonneg hu hX0
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 5 / (1 + u * X) ≤ 5 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 4 / (1 + X) - 5 / (1 + Y) ≤
      4 / (1 + X) - 5 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 4 / (1 + X) - 5 / (1 + u * X) =
      ((4 * u - 5) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := refine_negative_cleared_poly_nonneg_k3 hu hX
  have hdiff : (392073499/5000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (392073499/5000000000 : ℝ) * u * X ^ 2 +
        (((392073499/5000000000 : ℝ) - 4) * u + ((392073499/5000000000 : ℝ) + 5)) * X +
        ((392073499/5000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (392073499/5000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith
variable {A : Type} [DecidableEq A]

/-- Ordered sum of three negative exponent-five coefficients with two
positive entries, refined bounds sum `632955971/2500000000`. -/
lemma sum_neg_menuCoeff_five_le_tighter_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (632955971/2500000000 : ℝ) := by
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
    exact le_of_menuCoeff_five_neg_of_nonneg ht hq hu'.1 hb_t
      (by rw [← hf u hu'.1]; exact hu'.2)
      (by rw [← hf b hb_t]; exact hb0)
  have hcq : ∀ u ∈ n, q c ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    exact le_of_menuCoeff_five_neg_of_nonneg ht hq hu'.1 hc_t
      (by rw [← hf u hu'.1]; exact hu'.2)
      (by rw [← hf c hc_t]; exact hc0)
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (90721649/1000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (90721649/1000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact refine_negative_five_k1_le hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (210115099/2500000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (210115099/2500000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact refine_negative_five_k2_le hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (392073499/5000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (392073499/5000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact refine_negative_five_k3_le hu hY0 hX hY
  have hx_bound : -f x ≤ (90721649/1000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (210115099/2500000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (392073499/5000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (90721649/1000000000 : ℝ) + 210115099/2500000000 + 392073499/5000000000 = 632955971/2500000000 := by norm_num
  linarith

/-- The five-action exponent-five absolute-coefficient cap `1882955971/1250000000`. -/
lemma sum_abs_menuCoeff_five_le_tighter {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (1882955971/1250000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (1882955971/1250000000 : ℝ)
  have hf : ∀ a ∈ t, f a = menuCoeff t 5 q a := by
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
  by_cases hp1 : p.card = 1
  · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp1
    have hap : a ∈ p := by rw [ha_eq]; simp
    have hat : a ∈ t := (Finset.mem_filter.1 hap).1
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
    have hfa : f a ≤ 5 / 4 := by
      dsimp [f]
      exact menuCoeff_five_le_five_quarters ht hcard hq hat
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ 1882955971/1250000000 := by norm_num
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    by_cases hn2 : n.card ≤ 2
    · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1 / 10) := by
        calc
          (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1 / 10 : ℝ) := by
            apply sum_le_sum
            intro b hb
            have hb' := Finset.mem_filter.1 hb
            dsimp [f]
            exact SafeAgents.Rough.Cap4.FourFourFiveScalar.M10.neg_menuCoeff_five_le_one_tenth_any
              ht hq hb'.1
          _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
      have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
      have hmul : (n.card : ℝ) * (1 / 10 : ℝ) ≤ 2 * (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hncardR (by norm_num)
      rw [habs]
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ 1882955971/1250000000 := by norm_num
      linarith
    · have hn3 : 3 ≤ n.card := by omega
      have hn3card : n.card = 3 := by
        have hle : n.card + p.card ≤ 5 := by omega
        omega
      have hp2card : p.card = 2 := by
        have hle : n.card + p.card ≤ 5 := by omega
        omega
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
          (∑ a ∈ n, -f a) ≤ 632955971/2500000000 := by
        exact sum_neg_menuCoeff_five_le_tighter_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 632955971/2500000000 := by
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
      have hcap : 1 + 2 * (632955971/2500000000 : ℝ) = 1882955971/1250000000 := by norm_num
      linarith

/-! ## Packaging the improved cap `1882955971/1250000000` -/

/-- The canonical finite five-action menu bound with the further tightened cap. -/
lemma menuMeanBound_fin_five_five_next :
    MenuMeanBound (Fin 5) 5 5 (1882955971/1250000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighter ht hcard hq

/-- The further tightened cap uniformly over all action types. -/
lemma universalMenuBound_five_five_next :
    UniversalMenuBound 5 5 (1882955971/1250000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighter ht hcard hq

/-- Upper bound for the five-action exponent-five sharp constant. -/
lemma sharpMenuConstant_five_five_le_next :
    sharpMenuConstant 5 5 ≤ (1882955971/1250000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_next

/-- The improved cap is strictly below the preceding audited cap. -/
lemma cap_next_lt_9414783_6250000 :
    (1882955971/1250000000 : ℝ) < 9414783/6250000 := by
  norm_num

/-- The sharp constant strictly improves the preceding audited bound. -/
lemma sharpMenuConstant_five_five_lt_9414783_6250000 :
    sharpMenuConstant 5 5 < (9414783/6250000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_next
  norm_num

/-- Exact rational bracket using the audited exponent-five lower witness. -/
theorem sharpMenuConstant_five_five_bracket_next :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (1882955971/1250000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_next⟩

/-- The exact bracket has width below `1 / 5`. -/
lemma sharpMenuConstant_five_five_bracket_next_width :
    0 < (1882955971/1250000000 : ℝ) - 646771187982277 / 488804488366149 ∧
      (1882955971/1250000000 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num


/-- The exact improvement over the preceding audited cap. -/
lemma cap_swarmM9_improvement :
    (75318239/50000000 : ℝ) - 1882955971/1250000000 = 1/312500000 := by
  norm_num

/-- The new cap is strictly below the preceding audited cap. -/
lemma cap_swarmM9_lt_scalarNextM6 :
    (1882955971/1250000000 : ℝ) < 75318239/50000000 := by
  norm_num

/-- The sharp constant strictly improves the preceding audited bound. -/
lemma sharpMenuConstant_five_five_lt_scalarNextM6 :
    sharpMenuConstant 5 5 < (75318239/50000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_next
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveScalarSwarmM9
