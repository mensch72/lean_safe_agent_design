import Trial.Rules.RoughCapFiveFiveScalarDualM2Tighten
/-!
# Further strict scalar-dual tightening of the five-action exponent-five cap (refine)

The three ordered negative scalar bounds are lowered from
`9072161845/100000000000`, `8404602820/100000000000`, and
`7841469479/100000000000` to `90721618413/1000000000000`,
`84046028125/1000000000000`, and `78414694768/1000000000000`.
Their sum is `126591170653/500000000000`, giving the cap
`376591170653/250000000000 = 1.506364682612`, strictly below the
immediately preceding cap `2353694817/1562500000` by
`67/250000000000`.
Every boundary and derivative polynomial has an exact rational
square-plus-linear certificate with strictly positive coefficients.
-/
namespace SafeAgents.Rough.Cap4.FiveFiveScalarDualRefineM2

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1


set_option maxHeartbeats 4000000 in
lemma refine_negative_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (90721618413/1000000000000 : ℝ) * u ^ 9 - (3727835144761/1000000000000 : ℝ) * u ^ 5 + (5090721618413/1000000000000 : ℝ) * u ^ 4 - (1909278381587/500000000000 : ℝ) * u ^ 1 + (3090721618413/500000000000 : ℝ) := by
  have hcert :
      (90721618413/1000000000000 : ℝ) * u ^ 9 - (3727835144761/1000000000000 : ℝ) * u ^ 5 + (5090721618413/1000000000000 : ℝ) * u ^ 4 - (1909278381587/500000000000 : ℝ) * u ^ 1 + (3090721618413/500000000000 : ℝ) =
        ((90721618413/1000000000000 : ℝ) * u ^ 7 + (511133672362880757/1629941000000000000 : ℝ) * u ^ 6 + (8639317802967931443976119/10626830653924000000000000 : ℝ) * u ^ 5 + (16224895133735263300419989440197/8660553491443769242000000000000 : ℝ) * u ^ 4 + (36079846122790981039714878604139726129/112929529747178789456597776000000000000 : ℝ) * u ^ 3 + (22053209894547612495015385833139288712408563/36813694129129268653135287122243200000000000 : ℝ) * u ^ 2 + (1339713874483202959009565872905953963253317951506331/1200082988450541785555199660546324073024000000000000 : ℝ) * u ^ 1 + (1011974132828514121332278887102132001259443992255540849961/489016116569516132122406922477634001477202896000000000000 : ℝ)) * (u - (5634089/3259882 : ℝ)) ^ 2 + ((211423104100256740637736050419153387379239520915345989/12753078688918939102523648986081875872028057048146176000000000000 : ℝ) * u + (156659593886611038631427707547864117717136802646030697815623/5196691457823806129926624738005819710182320833278106563904000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma refine_negative_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (90721618413/500000000000 : ℝ) * u ^ 5 - (3727835144761/1000000000000 : ℝ) * u ^ 1 + (5090721618413/1000000000000 : ℝ) := by
  have hcert :
      (90721618413/500000000000 : ℝ) * u ^ 5 - (3727835144761/1000000000000 : ℝ) * u ^ 1 + (5090721618413/1000000000000 : ℝ) =
        ((90721618413/500000000000 : ℝ) * u ^ 3 + (2630926933977/5000000000000 : ℝ) * u ^ 2 + (228890643255999/200000000000000 : ℝ) * u ^ 1 + (2212609551474657/1000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((4520314676589053/16000000000000000 : ℝ) * u + (175484014575013463/400000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (90721618413/1000000000000 : ℝ) * u * X ^ 2 +
      (((90721618413/1000000000000 : ℝ) - 4) * u + ((90721618413/1000000000000 : ℝ) + 5)) * X +
      ((90721618413/1000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k1 hu
  have hD := refine_negative_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((90721618413/500000000000 : ℝ) * u ^ 5 - (3727835144761/1000000000000 : ℝ) * u ^ 1 + (5090721618413/1000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (90721618413/1000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (90721618413/1000000000000 : ℝ) * u * X ^ 2 +
      (((90721618413/1000000000000 : ℝ) - 4) * u + ((90721618413/1000000000000 : ℝ) + 5)) * X +
      ((90721618413/1000000000000 : ℝ) + 1) =
      ((90721618413/1000000000000 : ℝ) * u ^ 9 - (3727835144761/1000000000000 : ℝ) * u ^ 5 + (5090721618413/1000000000000 : ℝ) * u ^ 4 - (1909278381587/500000000000 : ℝ) * u ^ 1 + (3090721618413/500000000000 : ℝ)) +
        ((90721618413/500000000000 : ℝ) * u ^ 5 - (3727835144761/1000000000000 : ℝ) * u ^ 1 + (5090721618413/1000000000000 : ℝ)) * v +
        (90721618413/1000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (90721618413/1000000000000 : ℝ) := by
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
  have hdiff : (90721618413/1000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (90721618413/1000000000000 : ℝ) * u * X ^ 2 +
      (((90721618413/1000000000000 : ℝ) - 4) * u + ((90721618413/1000000000000 : ℝ) + 5)) * X +
      ((90721618413/1000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (90721618413/1000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith


set_option maxHeartbeats 4000000 in
lemma refine_negative_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (26894729/320000000 : ℝ) * u ^ 9 - (229105271/64000000 : ℝ) * u ^ 5 + (1626894729/320000000 : ℝ) * u ^ 4 - (1199315813/160000000 : ℝ) * u ^ 1 + (3600684187/320000000 : ℝ) := by
  have hcert :
      (26894729/320000000 : ℝ) * u ^ 9 - (229105271/64000000 : ℝ) * u ^ 5 + (1626894729/320000000 : ℝ) * u ^ 4 - (1199315813/160000000 : ℝ) * u ^ 1 + (3600684187/320000000 : ℝ) =
        ((26894729/320000000 : ℝ) * u ^ 7 + (43111954744981/146683880000000 : ℝ) * u ^ 6 + (207323967674107044627/268952008148180000000 : ℝ) * u ^ 5 + (110779346539316392453196701/61642068889010402091250000 : ℝ) * u ^ 4 + (4029057845192347881424340503273833/11573629229910188978053969984000000 : ℝ) * u ^ 3 + (171267446603667203736785516442669816267017/212208105140579821354273895832082240000000 : ℝ) * u ^ 2 + (24430031548737396331308288375078224462294822269/13896209031012586449085602510431094393880000000 : ℝ) * u ^ 1 + (656425679281058169978056728179330978468610554416750091/178355612571497069553888629982180172354799582260000000 : ℝ)) * (u - (6411956/3667097 : ℝ)) ^ 2 + ((228486264690215914396804519932238103858917895273691/5232378654352793514158850666734103708014147869655193760000000 : ℝ) * u + (3179242614827806726016407429977449157258592259005556161763/38375280132482332074782757606857263010695115220737904143429440000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma refine_negative_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (26894729/160000000 : ℝ) * u ^ 5 - (229105271/64000000 : ℝ) * u ^ 1 + (1626894729/320000000 : ℝ) := by
  have hcert :
      (26894729/160000000 : ℝ) * u ^ 5 - (229105271/64000000 : ℝ) * u ^ 1 + (1626894729/320000000 : ℝ) =
        ((26894729/160000000 : ℝ) * u ^ 3 + (779947141/1600000000 : ℝ) * u ^ 2 + (67855401267/64000000000 : ℝ) * u ^ 1 + (655935545581/320000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((693709141849/5120000000000 : ℝ) * u + (99116097766379/128000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (26894729/320000000 : ℝ) * u * X ^ 2 +
      (((26894729/320000000 : ℝ) - 4) * u + ((26894729/320000000 : ℝ) + 5)) * X +
      ((26894729/320000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k2 hu
  have hD := refine_negative_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((26894729/160000000 : ℝ) * u ^ 5 - (229105271/64000000 : ℝ) * u ^ 1 + (1626894729/320000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (26894729/320000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (26894729/320000000 : ℝ) * u * X ^ 2 +
      (((26894729/320000000 : ℝ) - 4) * u + ((26894729/320000000 : ℝ) + 5)) * X +
      ((26894729/320000000 : ℝ) + 1) =
      ((26894729/320000000 : ℝ) * u ^ 9 - (229105271/64000000 : ℝ) * u ^ 5 + (1626894729/320000000 : ℝ) * u ^ 4 - (1199315813/160000000 : ℝ) * u ^ 1 + (3600684187/320000000 : ℝ)) +
        ((26894729/160000000 : ℝ) * u ^ 5 - (229105271/64000000 : ℝ) * u ^ 1 + (1626894729/320000000 : ℝ)) * v +
        (26894729/320000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (26894729/320000000 : ℝ) := by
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
  have hdiff : (26894729/320000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (26894729/320000000 : ℝ) * u * X ^ 2 +
      (((26894729/320000000 : ℝ) - 4) * u + ((26894729/320000000 : ℝ) + 5)) * X +
      ((26894729/320000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (26894729/320000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith


set_option maxHeartbeats 4000000 in
lemma refine_negative_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (4900918423/62500000000 : ℝ) * u ^ 9 - (215693571039/62500000000 : ℝ) * u ^ 5 + (317400918423/62500000000 : ℝ) * u ^ 4 - (172797244731/15625000000 : ℝ) * u ^ 1 + (254900918423/15625000000 : ℝ) := by
  have hcert :
      (4900918423/62500000000 : ℝ) * u ^ 9 - (215693571039/62500000000 : ℝ) * u ^ 5 + (317400918423/62500000000 : ℝ) * u ^ 4 - (172797244731/15625000000 : ℝ) * u ^ 1 + (254900918423/15625000000 : ℝ) =
        ((4900918423/62500000000 : ℝ) * u ^ 7 + (2248605084411899/8108828125000000 : ℝ) * u ^ 6 + (3095067733782829847661/4208197987890625000000 : ℝ) * u ^ 5 + (473352437380033836964962131/272988433598207275390625000 : ℝ) * u ^ 4 + (345783809760782466040206551588173/906697231630679287507812500000000 : ℝ) * u ^ 3 + (2366517503385125086813933480844429838663/2352720644066077382207459570312500000000 : ℝ) * u ^ 2 + (360917668659222048803671747680223086299234417/152622458630968981082161781988403320312500000 : ℝ) * u ^ 1 + (826575640192653163615739884777946984558142515887721/158411428486841634534608178379223458251953125000000 : ℝ)) * (u - (917626/518965 : ℝ)) ^ 2 + ((451538424621429872857108192340496684185845233/82209986984673768866252933292573702011724853515625000000 : ℝ) * u + (4990545758460712933286746956261195866854206814053279/42664105895501222459674953526180511264514788604736328125000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma refine_negative_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (4900918423/31250000000 : ℝ) * u ^ 5 - (215693571039/62500000000 : ℝ) * u ^ 1 + (317400918423/62500000000 : ℝ) := by
  have hcert :
      (4900918423/31250000000 : ℝ) * u ^ 5 - (215693571039/62500000000 : ℝ) * u ^ 1 + (317400918423/62500000000 : ℝ) =
        ((4900918423/31250000000 : ℝ) * u ^ 3 + (14702755269/31250000000 : ℝ) * u ^ 2 + (132324797421/125000000000 : ℝ) * u ^ 1 + (132324797421/62500000000 : ℝ)) * (u - (3/2 : ℝ)) ^ 2 + ((259323393003/500000000000 : ℝ) * u + (78680496903/250000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (4900918423/62500000000 : ℝ) * u * X ^ 2 +
      (((4900918423/62500000000 : ℝ) - 4) * u + ((4900918423/62500000000 : ℝ) + 5)) * X +
      ((4900918423/62500000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k3 hu
  have hD := refine_negative_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((4900918423/31250000000 : ℝ) * u ^ 5 - (215693571039/62500000000 : ℝ) * u ^ 1 + (317400918423/62500000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (4900918423/62500000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (4900918423/62500000000 : ℝ) * u * X ^ 2 +
      (((4900918423/62500000000 : ℝ) - 4) * u + ((4900918423/62500000000 : ℝ) + 5)) * X +
      ((4900918423/62500000000 : ℝ) + 1) =
      ((4900918423/62500000000 : ℝ) * u ^ 9 - (215693571039/62500000000 : ℝ) * u ^ 5 + (317400918423/62500000000 : ℝ) * u ^ 4 - (172797244731/15625000000 : ℝ) * u ^ 1 + (254900918423/15625000000 : ℝ)) +
        ((4900918423/31250000000 : ℝ) * u ^ 5 - (215693571039/62500000000 : ℝ) * u ^ 1 + (317400918423/62500000000 : ℝ)) * v +
        (4900918423/62500000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (4900918423/62500000000 : ℝ) := by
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
  have hdiff : (4900918423/62500000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (4900918423/62500000000 : ℝ) * u * X ^ 2 +
      (((4900918423/62500000000 : ℝ) - 4) * u + ((4900918423/62500000000 : ℝ) + 5)) * X +
      ((4900918423/62500000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (4900918423/62500000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith


variable {A : Type} [DecidableEq A]

/-- Ordered sum of three negative exponent-five coefficients with two
positive entries, refined bounds sum `126591170653/500000000000`. -/
lemma sum_neg_menuCoeff_five_le_refine_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (126591170653/500000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (90721618413/1000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (90721618413/1000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (26894729/320000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (26894729/320000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (4900918423/62500000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (4900918423/62500000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hx_bound : -f x ≤ (90721618413/1000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (26894729/320000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (4900918423/62500000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (90721618413/1000000000000 : ℝ) + (26894729/320000000 : ℝ) + (4900918423/62500000000 : ℝ) = (126591170653/500000000000 : ℝ) := by norm_num
  linarith

/-- The five-action exponent-five absolute-coefficient cap `376591170653/250000000000`. -/
lemma sum_abs_menuCoeff_five_le_refine {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (376591170653/250000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (376591170653/250000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ 376591170653/250000000000 := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ 376591170653/250000000000 := by norm_num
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
          (∑ a ∈ n, -f a) ≤ 126591170653/500000000000 := by
        exact sum_neg_menuCoeff_five_le_refine_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 126591170653/500000000000 := by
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
      have hcap : 1 + 2 * (126591170653/500000000000 : ℝ) = 376591170653/250000000000 := by norm_num
      linarith



/-! ## Packaging the improved cap `376591170653/250000000000` -/

/-- The canonical finite five-action menu bound with the refined scalar-dual cap. -/
lemma menuMeanBound_fin_five_five_dual_refine_m2 :
    MenuMeanBound (Fin 5) 5 5 ((376591170653/250000000000 : ℝ)) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_refine ht hcard hq

/-- The scalar-dual cap uniformly over all action types. -/
lemma universalMenuBound_five_five_dual_refine_m2 :
    UniversalMenuBound 5 5 ((376591170653/250000000000 : ℝ)) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_refine ht hcard hq

/-- Upper bound for the five-action exponent-five sharp constant. -/
lemma sharpMenuConstant_five_five_le_dual_refine_m2 :
    sharpMenuConstant 5 5 ≤ ((376591170653/250000000000 : ℝ)) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_dual_refine_m2

/-- Exact rational bracket using the audited exponent-five lower witness. -/
theorem sharpMenuConstant_five_five_bracket_dual_refine_m2 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ ((376591170653/250000000000 : ℝ)) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_dual_refine_m2⟩

/-- The exact bracket has positive width below `1 / 5`. -/
lemma sharpMenuConstant_five_five_bracket_dual_refine_m2_width :
    0 < ((376591170653/250000000000 : ℝ)) - 646771187982277 / 488804488366149 ∧
      ((376591170653/250000000000 : ℝ)) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

/-- The refined cap is strictly below the immediately preceding cap. -/
lemma cap_dual_refine_m2_lt_previous :
    ((376591170653/250000000000 : ℝ)) < (2353694817/1562500000 : ℝ) := by
  norm_num

/-- Exact improvement over the immediately preceding cap. -/
lemma cap_dual_refine_m2_improvement :
    (2353694817/1562500000 : ℝ) - ((376591170653/250000000000 : ℝ)) = 67/250000000000 := by
  norm_num

/-- The sharp constant strictly improves the immediately preceding bound. -/
lemma sharpMenuConstant_five_five_lt_dual_refine_m2 :
    sharpMenuConstant 5 5 < (2353694817/1562500000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_dual_refine_m2
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveScalarDualRefineM2
