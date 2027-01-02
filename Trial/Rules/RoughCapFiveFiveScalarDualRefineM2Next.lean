import Trial.Rules.RoughCapFiveFiveScalarDualRefineM2
/-!
# Strict tightening of the five-action exponent-five cap (final scalar dual next step)

The three ordered negative scalar bounds are lowered from
`90721618413/1000000000000`, `26894729/320000000`, and
`4900918423/62500000000` to `907216184129/10000000000000`,
`26264383789/312500000000`, and `392073473839/5000000000000`.
Their sum is `506364682611/2000000000000`, giving the cap
`1506364682611/1000000000000 = 1.506364682611`, strictly below the
immediately preceding cap `376591170653/250000000000` by
`1/1000000000000`.
Every boundary and derivative polynomial has an exact rational
square-plus-linear certificate with strictly positive coefficients.
-/
namespace SafeAgents.Rough.Cap4.FiveFiveScalarDualRefineM2Next

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1


set_option maxHeartbeats 4000000 in
lemma tighten_negative_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (907216184129/10000000000000 : ℝ) * u ^ 9 - (37278351447613/10000000000000 : ℝ) * u ^ 5 + (50907216184129/10000000000000 : ℝ) * u ^ 4 - (19092783815871/5000000000000 : ℝ) * u + (30907216184129/5000000000000 : ℝ) := by
  have hcert :
      (907216184129/10000000000000 : ℝ) * u ^ 9 - (37278351447613/10000000000000 : ℝ) * u ^ 5 + (50907216184129/10000000000000 : ℝ) * u ^ 4 - (19092783815871/5000000000000 : ℝ) * u + (30907216184129/5000000000000 : ℝ) =
        ((907216184129/10000000000000 : ℝ) * u ^ 7 + (8347376852411316481/26618735000000000000 : ℝ) * u ^ 6 + (230414872006729162646543427/283422821200090000000000000 : ℝ) * u ^ 5 + (706689248085841208135440538064001/377217848523878884307500000000000 : ℝ) * u ^ 4 + (320801805140427441263003376852713143599/1004106194712727319347700101250000000000 : ℝ) * u ^ 3 + (5123649924812926771576052509537786963568229939/8552971746853276685112576593487014000000000000 : ℝ) * u ^ 2 + (127079421752107005833415611271293065255547353036139139/113834644195987227981345060754616775803645000000000000 : ℝ) * u + (2508234271637972013128374120229846698396205603884823117845389/1212053691068908834008003646314417592668655315630000000000000 : ℝ)) * (u - (9201089/5323747 : ℝ)) ^ 2 + ((46375523310341796524867693931289757628537107293773916971/3226333600833515099161803694027720857858487865309632805000000000000 : ℝ) * u + (485467020717345656882355105092065460102471924581337845195457017/34352367656873247017234709861337993667723102394957123433440670000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


set_option maxHeartbeats 4000000 in
lemma tighten_negative_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (907216184129/5000000000000 : ℝ) * u ^ 5 - (37278351447613/10000000000000 : ℝ) * u + (50907216184129/10000000000000 : ℝ) := by
  have hcert :
      (907216184129/5000000000000 : ℝ) * u ^ 5 - (37278351447613/10000000000000 : ℝ) * u + (50907216184129/10000000000000 : ℝ) =
        ((907216184129/5000000000000 : ℝ) * u ^ 3 + (26309269339741/50000000000000 : ℝ) * u ^ 2 + (2288906432557467/2000000000000000 : ℝ) * u + (22126095514722181/10000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((45203146765135249/160000000000000000 : ℝ) * u + (1754840145770245779/4000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


set_option maxHeartbeats 4000000 in
lemma tighten_negative_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (26264383789/312500000000 : ℝ) * u ^ 9 - (223735616211/62500000000 : ℝ) * u ^ 5 + (1588764383789/312500000000 : ℝ) * u ^ 4 - (1171206848633/156250000000 : ℝ) * u + (3516293151367/312500000000 : ℝ) := by
  have hcert :
      (26264383789/312500000000 : ℝ) * u ^ 9 - (223735616211/62500000000 : ℝ) * u ^ 5 + (1588764383789/312500000000 : ℝ) * u ^ 4 - (1171206848633/156250000000 : ℝ) * u + (3516293151367/312500000000 : ℝ) =
        ((26264383789/312500000000 : ℝ) * u ^ 7 + (101829616123948111/346464531250000000 : ℝ) * u ^ 6 + (1184410508533629291629967/1536482194102812500000000 : ℝ) * u ^ 5 + (1530692266075075197649751141911/851738533046083915390625000000 : ℝ) * u ^ 4 + (262989844944407488338516187523215469/755448810494397691888582531250000000 : ℝ) * u ^ 3 + (13519376169181020381583261691440220706080153/16751117952723940932560619130654062500000000 : ℝ) * u ^ 2 + (16324889486254126343425132697678777105882698093901/9285869167046335769363684430898947631953125000000 : ℝ) * u + (303123836192103181260815656107103423928494016349165368039/82360942290164138735685044150382768830027186562500000000 : ℝ)) * (u - (3877099/2217373 : ℝ)) ^ 2 + ((1370708383514067177070758172735117880332979365559893/45656232422192031700190538350716672817235968187412578125000000 : ℝ) * u + (5592529744166559394480843364177195418794984350347902699183/101236897054693211907146594594343680954772970487627590594765625000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


set_option maxHeartbeats 4000000 in
lemma tighten_negative_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (26264383789/156250000000 : ℝ) * u ^ 5 - (223735616211/62500000000 : ℝ) * u + (1588764383789/312500000000 : ℝ) := by
  have hcert :
      (26264383789/156250000000 : ℝ) * u ^ 5 - (223735616211/62500000000 : ℝ) * u + (1588764383789/312500000000 : ℝ) =
        ((26264383789/156250000000 : ℝ) * u ^ 3 + (761667129881/1562500000000 : ℝ) * u ^ 2 + (66265040299647/62500000000000 : ℝ) * u + (640562056229921/312500000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((677450333787709/5000000000000000 : ℝ) * u + (96793064226236439/125000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


set_option maxHeartbeats 4000000 in
lemma tighten_negative_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (392073473839/5000000000000 : ℝ) * u ^ 9 - (17255485683127/5000000000000 : ℝ) * u ^ 5 + (25392073473839/5000000000000 : ℝ) * u ^ 4 - (13823779578483/1250000000000 : ℝ) * u + (20392073473839/1250000000000 : ℝ) := by
  have hcert :
      (392073473839/5000000000000 : ℝ) * u ^ 9 - (17255485683127/5000000000000 : ℝ) * u ^ 5 + (25392073473839/5000000000000 : ℝ) * u ^ 4 - (13823779578483/1250000000000 : ℝ) * u + (20392073473839/1250000000000 : ℝ) =
        ((392073473839/5000000000000 : ℝ) * u ^ 7 + (866954041573218317/3126374375000000000 : ℝ) * u ^ 6 + (5751034132766475186616053/7819373386125312500000000 : ℝ) * u ^ 5 + (4238901309158542744023658747253/2444628858293915753886718750000 : ℝ) * u ^ 4 + (1193867774909910544986367989287698213993/3130501127764215575085156005000000000000 : ℝ) * u ^ 3 + (15751219635943930904830434851529539300801855601/15659389610801031385475392283054995000000000000 : ℝ) * u ^ 2 + (23154505247501127401935604013583875566092980922946929/9791422881469913549424202725363176616750625000000000 : ℝ) * u + (127782937917818951385063207221471967709084024193342357254739/24489322873132960043508098724304478354566679812187500000000 : ℝ)) * (u - (8844812/5002199 : ℝ)) ^ 2 + ((10713075278243143007962418393814689363885113888935317709/490001865546651278386704671722468549282940364759378001250000000000 : ℝ) * u + (56475813504522254449036905944197490590108531606901227006517497/2451086841835593478094695722185460454754575009658995878474748750000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


set_option maxHeartbeats 4000000 in
lemma tighten_negative_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (392073473839/2500000000000 : ℝ) * u ^ 5 - (17255485683127/5000000000000 : ℝ) * u + (25392073473839/5000000000000 : ℝ) := by
  have hcert :
      (392073473839/2500000000000 : ℝ) * u ^ 5 - (17255485683127/5000000000000 : ℝ) * u + (25392073473839/5000000000000 : ℝ) =
        ((392073473839/2500000000000 : ℝ) * u ^ 3 + (1176220421517/2500000000000 : ℝ) * u ^ 2 + (10585983793653/10000000000000 : ℝ) * u + (10585983793653/5000000000000 : ℝ)) * (u - (3/2 : ℝ)) ^ 2 + ((20745871439779/40000000000000 : ℝ) * u + (6294439752479/20000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


lemma tighten_negative_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (907216184129/10000000000000 : ℝ) * u * X ^ 2 +
      (((907216184129/10000000000000 : ℝ) - 4) * u + ((907216184129/10000000000000 : ℝ) + 5)) * X +
      ((907216184129/10000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tighten_negative_boundary_poly_nonneg_k1 hu
  have hD := tighten_negative_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((907216184129/5000000000000 : ℝ) * u ^ 5 - (37278351447613/10000000000000 : ℝ) * u + (50907216184129/10000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (907216184129/10000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (907216184129/10000000000000 : ℝ) * u * X ^ 2 +
      (((907216184129/10000000000000 : ℝ) - 4) * u + ((907216184129/10000000000000 : ℝ) + 5)) * X +
      ((907216184129/10000000000000 : ℝ) + 1) =
      ((907216184129/10000000000000 : ℝ) * u ^ 9 - (37278351447613/10000000000000 : ℝ) * u ^ 5 + (50907216184129/10000000000000 : ℝ) * u ^ 4 - (19092783815871/5000000000000 : ℝ) * u + (30907216184129/5000000000000 : ℝ)) +
        ((907216184129/5000000000000 : ℝ) * u ^ 5 - (37278351447613/10000000000000 : ℝ) * u + (50907216184129/10000000000000 : ℝ)) * v +
        (907216184129/10000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tighten_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (907216184129/10000000000000 : ℝ) := by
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
  have hpoly := tighten_negative_cleared_poly_nonneg_k1 hu hX
  have hdiff : (907216184129/10000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (907216184129/10000000000000 : ℝ) * u * X ^ 2 +
      (((907216184129/10000000000000 : ℝ) - 4) * u + ((907216184129/10000000000000 : ℝ) + 5)) * X +
      ((907216184129/10000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (907216184129/10000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith


lemma tighten_negative_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (26264383789/312500000000 : ℝ) * u * X ^ 2 +
      (((26264383789/312500000000 : ℝ) - 4) * u + ((26264383789/312500000000 : ℝ) + 5)) * X +
      ((26264383789/312500000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tighten_negative_boundary_poly_nonneg_k2 hu
  have hD := tighten_negative_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((26264383789/156250000000 : ℝ) * u ^ 5 - (223735616211/62500000000 : ℝ) * u + (1588764383789/312500000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (26264383789/312500000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (26264383789/312500000000 : ℝ) * u * X ^ 2 +
      (((26264383789/312500000000 : ℝ) - 4) * u + ((26264383789/312500000000 : ℝ) + 5)) * X +
      ((26264383789/312500000000 : ℝ) + 1) =
      ((26264383789/312500000000 : ℝ) * u ^ 9 - (223735616211/62500000000 : ℝ) * u ^ 5 + (1588764383789/312500000000 : ℝ) * u ^ 4 - (1171206848633/156250000000 : ℝ) * u + (3516293151367/312500000000 : ℝ)) +
        ((26264383789/156250000000 : ℝ) * u ^ 5 - (223735616211/62500000000 : ℝ) * u + (1588764383789/312500000000 : ℝ)) * v +
        (26264383789/312500000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tighten_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (26264383789/312500000000 : ℝ) := by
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
  have hpoly := tighten_negative_cleared_poly_nonneg_k2 hu hX
  have hdiff : (26264383789/312500000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (26264383789/312500000000 : ℝ) * u * X ^ 2 +
      (((26264383789/312500000000 : ℝ) - 4) * u + ((26264383789/312500000000 : ℝ) + 5)) * X +
      ((26264383789/312500000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (26264383789/312500000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith


lemma tighten_negative_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (392073473839/5000000000000 : ℝ) * u * X ^ 2 +
      (((392073473839/5000000000000 : ℝ) - 4) * u + ((392073473839/5000000000000 : ℝ) + 5)) * X +
      ((392073473839/5000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tighten_negative_boundary_poly_nonneg_k3 hu
  have hD := tighten_negative_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((392073473839/2500000000000 : ℝ) * u ^ 5 - (17255485683127/5000000000000 : ℝ) * u + (25392073473839/5000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (392073473839/5000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (392073473839/5000000000000 : ℝ) * u * X ^ 2 +
      (((392073473839/5000000000000 : ℝ) - 4) * u + ((392073473839/5000000000000 : ℝ) + 5)) * X +
      ((392073473839/5000000000000 : ℝ) + 1) =
      ((392073473839/5000000000000 : ℝ) * u ^ 9 - (17255485683127/5000000000000 : ℝ) * u ^ 5 + (25392073473839/5000000000000 : ℝ) * u ^ 4 - (13823779578483/1250000000000 : ℝ) * u + (20392073473839/1250000000000 : ℝ)) +
        ((392073473839/2500000000000 : ℝ) * u ^ 5 - (17255485683127/5000000000000 : ℝ) * u + (25392073473839/5000000000000 : ℝ)) * v +
        (392073473839/5000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tighten_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (392073473839/5000000000000 : ℝ) := by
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
  have hpoly := tighten_negative_cleared_poly_nonneg_k3 hu hX
  have hdiff : (392073473839/5000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (392073473839/5000000000000 : ℝ) * u * X ^ 2 +
      (((392073473839/5000000000000 : ℝ) - 4) * u + ((392073473839/5000000000000 : ℝ) + 5)) * X +
      ((392073473839/5000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (392073473839/5000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith


variable {A : Type} [DecidableEq A]

/-- Ordered sum of three negative exponent-five coefficients with two
positive entries, tightened bounds sum `506364682611/2000000000000`. -/
lemma sum_neg_menuCoeff_five_le_tighten_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (506364682611/2000000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (907216184129/10000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (907216184129/10000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k1_le hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (26264383789/312500000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (26264383789/312500000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k2_le hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (392073473839/5000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (392073473839/5000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k3_le hu hY0 hX hY
  have hx_bound : -f x ≤ (907216184129/10000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (26264383789/312500000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (392073473839/5000000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (907216184129/10000000000000 : ℝ) + (26264383789/312500000000 : ℝ) + (392073473839/5000000000000 : ℝ) = (506364682611/2000000000000 : ℝ) := by norm_num
  linarith


/-- The five-action exponent-five absolute-coefficient cap `1506364682611/1000000000000`. -/
lemma sum_abs_menuCoeff_five_le_tighten {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (1506364682611/1000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (1506364682611/1000000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (1506364682611/1000000000000 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (1506364682611/1000000000000 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (506364682611/2000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_tighten_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (506364682611/2000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((506364682611/2000000000000 : ℝ) : ℝ) = (1506364682611/1000000000000 : ℝ) := by norm_num
      linarith


/-! ## Packaging the tightened cap `1506364682611/1000000000000` -/

lemma menuMeanBound_fin_five_five_dual_next :
    MenuMeanBound (Fin 5) 5 5 ((1506364682611/1000000000000 : ℝ) : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighten ht hcard hq

lemma universalMenuBound_five_five_dual_next :
    UniversalMenuBound 5 5 ((1506364682611/1000000000000 : ℝ) : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighten ht hcard hq

lemma sharpMenuConstant_five_five_le_dual_next :
    sharpMenuConstant 5 5 ≤ ((1506364682611/1000000000000 : ℝ) : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_dual_next

theorem sharpMenuConstant_five_five_bracket_dual_next :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ ((1506364682611/1000000000000 : ℝ) : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_dual_next⟩

lemma sharpMenuConstant_five_five_bracket_dual_next_width :
    0 < ((1506364682611/1000000000000 : ℝ) : ℝ) - 646771187982277 / 488804488366149 ∧
      ((1506364682611/1000000000000 : ℝ) : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_dual_next_lt_previous :
    ((1506364682611/1000000000000 : ℝ) : ℝ) < (376591170653/250000000000 : ℝ) := by
  norm_num

lemma cap_dual_next_improvement :
    (376591170653/250000000000 : ℝ) - ((1506364682611/1000000000000 : ℝ) : ℝ) = 1/1000000000000 := by
  norm_num

lemma sharpMenuConstant_five_five_lt_dual_next :
    sharpMenuConstant 5 5 < (376591170653/250000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_dual_next
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveScalarDualRefineM2Next
