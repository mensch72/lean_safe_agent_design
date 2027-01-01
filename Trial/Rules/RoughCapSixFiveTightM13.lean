import Trial.Rules.RoughCapSixFiveTightM10

/-!
# Tightened six-action exponent-five cap: `82678035799 / 50000000000`

Building on `RoughCapSixFiveTightM10`, this file sharpens all four ordered
negative scalar bounds:
`k = 1` to `9072161899 / 100000000000`,
`k = 2` to `84046029 / 1000000000`,
`k = 3` to `15682939 / 200000000`, and
`k = 4` to `14719603 / 200000000`.
The four-negative sum becomes `32678035799 / 100000000000`, so the
absolute-coefficient cap is `1 + 2 * (32678035799 / 100000000000) =
82678035799 / 50000000000 = 1.65356071598`, strictly below
`2066951 / 1250000 = 1.6535608` by `4201 / 50000000000`.
-/

namespace SafeAgents.Rough.Cap4.SixFiveTightM13

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- New six-action exponent-five absolute-coefficient cap. -/
noncomputable def sixFiveTightM13AbsCap : ℝ := 82678035799 / 50000000000

set_option maxHeartbeats 1000000 in
lemma refine_m13_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((9072161899/100000000000 : ℝ)) * u ^ 9 + ((-372783514303/100000000000 : ℝ)) * u ^ 5 + ((509072161899/100000000000 : ℝ)) * u ^ 4 + ((-190927838101/50000000000 : ℝ)) * u + ((309072161899/50000000000 : ℝ)) := by
  have hcert :
      ((9072161899/100000000000 : ℝ)) * u ^ 9 + ((-372783514303/100000000000 : ℝ)) * u ^ 5 + ((509072161899/100000000000 : ℝ)) * u ^ 4 + ((-190927838101/50000000000 : ℝ)) * u + ((309072161899/50000000000 : ℝ)) =
        (((9072161899/100000000000 : ℝ)) * u ^ 7 + ((15679514600112123987/50000000000000000000 : ℝ)) * u ^ 6 + ((81297219174041084663749118193/100000000000000000000000000000 : ℝ)) * u ^ 5 + ((46835618278534739375499201239088367203/25000000000000000000000000000000000000 : ℝ)) * u ^ 4 + ((6389797960170208005338199224459299390622745739/20000000000000000000000000000000000000000000000 : ℝ)) * u ^ 3 + ((29952453195037702181593112723283896307862989606566405721/50000000000000000000000000000000000000000000000000000000 : ℝ)) * u ^ 2 + ((111635099908403652643484724424225712568275085837551539691520507837/100000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * u + ((25867606639691877726347790612821372366615510683433557676928515564841079683/12500000000000000000000000000000000000000000000000000000000000000000000000 : ℝ))) * (u - ((1728310713/1000000000 : ℝ))) ^ 2 +
        (((1192543080642147232843135263537062874603797524210650517473118757427539895811/100000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * u + ((1172867791483529486265965799849038857061982145698261760216912795779637164092771652973/12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_m13_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((9072161899/50000000000 : ℝ)) * u ^ 5 + ((-372783514303/100000000000 : ℝ)) * u + ((509072161899/100000000000 : ℝ)) := by
  have hcert :
      ((9072161899/50000000000 : ℝ)) * u ^ 5 + ((-372783514303/100000000000 : ℝ)) * u + ((509072161899/100000000000 : ℝ)) =
        (((9072161899/50000000000 : ℝ)) * u ^ 3 + ((807422409011/1562500000000 : ℝ)) * u ^ 2 + ((215581783205937/195312500000000 : ℝ)) * u + ((6395592901776131/3051757812500000 : ℝ))) * (u - ((178/125 : ℝ))) ^ 2 +
        (((12328549932249213/4882812500000000000 : ℝ)) * u + ((2566819680023385044719/3051757812500000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma refine_m13_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ ((9072161899 / 100000000000 : ℝ)) * u * X ^ 2 +
      ((((9072161899 / 100000000000 : ℝ)) - 4) * u + (((9072161899 / 100000000000 : ℝ)) + 5)) * X +
      (((9072161899 / 100000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_m13_boundary_poly_nonneg_k1 hu
  have hD := refine_m13_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ (((9072161899/50000000000 : ℝ)) * u ^ 5 + ((-372783514303/100000000000 : ℝ)) * u + ((509072161899/100000000000 : ℝ))) * v := mul_nonneg hD hv
  have hsq : 0 ≤ ((9072161899 / 100000000000 : ℝ)) * u * v ^ 2 := by positivity
  have hid : ((9072161899 / 100000000000 : ℝ)) * u * X ^ 2 +
      ((((9072161899 / 100000000000 : ℝ)) - 4) * u + (((9072161899 / 100000000000 : ℝ)) + 5)) * X +
      (((9072161899 / 100000000000 : ℝ)) + 1) =
      (((9072161899/100000000000 : ℝ)) * u ^ 9 + ((-372783514303/100000000000 : ℝ)) * u ^ 5 + ((509072161899/100000000000 : ℝ)) * u ^ 4 + ((-190927838101/50000000000 : ℝ)) * u + ((309072161899/50000000000 : ℝ))) +
        (((9072161899/50000000000 : ℝ)) * u ^ 5 + ((-372783514303/100000000000 : ℝ)) * u + ((509072161899/100000000000 : ℝ))) * v +
        (((9072161899 / 100000000000 : ℝ))) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_m13_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((9072161899 / 100000000000 : ℝ)) := by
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
  have hpoly := refine_m13_cleared_poly_nonneg_k1 hu hX
  have hdiff : ((9072161899 / 100000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      ((9072161899 / 100000000000 : ℝ)) * u * X ^ 2 +
        ((((9072161899 / 100000000000 : ℝ)) - 4) * u + (((9072161899 / 100000000000 : ℝ)) + 5)) * X +
        (((9072161899 / 100000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ ((9072161899 / 100000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 1000000 in
lemma refine_m13_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((84046029/1000000000 : ℝ)) * u ^ 9 + ((-715953971/200000000 : ℝ)) * u ^ 5 + ((5084046029/1000000000 : ℝ)) * u ^ 4 + ((-3747861913/500000000 : ℝ)) * u + ((11252138087/1000000000 : ℝ)) := by
  have hcert :
      ((84046029/1000000000 : ℝ)) * u ^ 9 + ((-715953971/200000000 : ℝ)) * u ^ 5 + ((5084046029/1000000000 : ℝ)) * u ^ 4 + ((-3747861913/500000000 : ℝ)) * u + ((11252138087/1000000000 : ℝ)) =
        (((84046029/1000000000 : ℝ)) * u ^ 7 + ((146955326621229537/500000000000000000 : ℝ)) * u ^ 6 + ((770858597817355105995106383/1000000000000000000000000000 : ℝ)) * u ^ 5 + ((449284669241709753567774693159989433/250000000000000000000000000000000000 : ℝ)) * u ^ 4 + ((69624789827909391021406667829231860974269949/200000000000000000000000000000000000000000000 : ℝ)) * u ^ 3 + ((403536517798794204522112490701930788544228140486891891/500000000000000000000000000000000000000000000000000000 : ℝ)) * u ^ 2 + ((1758035667258130247448572288508121690652866990455929167654587187/1000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * u + ((460053981057800837845636055568377247250556295154863886157138304004927273/125000000000000000000000000000000000000000000000000000000000000000000000 : ℝ))) * (u - ((1748510053/1000000000 : ℝ))) ^ 2 +
        (((43009566749954308257286300297487253499786432271131634760375869485369379221/1000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * u + ((18763504166298045323356324742576066422088303673713634992795394016246189334856910143/125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_m13_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((84046029/500000000 : ℝ)) * u ^ 5 + ((-715953971/200000000 : ℝ)) * u + ((5084046029/1000000000 : ℝ)) := by
  have hcert :
      ((84046029/500000000 : ℝ)) * u ^ 5 + ((-715953971/200000000 : ℝ)) * u + ((5084046029/1000000000 : ℝ)) =
        (((84046029/500000000 : ℝ)) * u ^ 3 + ((120774143673/250000000000 : ℝ)) * u ^ 2 + ((520657333374303/500000000000000 : ℝ)) * u + ((249394862686291137/125000000000000000 : ℝ))) * (u - ((1437/1000 : ℝ))) ^ 2 +
        (((403432180200363869/100000000000000000000 : ℝ)) * u + ((120513093418552077120247/125000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma refine_m13_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ ((84046029 / 1000000000 : ℝ)) * u * X ^ 2 +
      ((((84046029 / 1000000000 : ℝ)) - 4) * u + (((84046029 / 1000000000 : ℝ)) + 5)) * X +
      (((84046029 / 1000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_m13_boundary_poly_nonneg_k2 hu
  have hD := refine_m13_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ (((84046029/500000000 : ℝ)) * u ^ 5 + ((-715953971/200000000 : ℝ)) * u + ((5084046029/1000000000 : ℝ))) * v := mul_nonneg hD hv
  have hsq : 0 ≤ ((84046029 / 1000000000 : ℝ)) * u * v ^ 2 := by positivity
  have hid : ((84046029 / 1000000000 : ℝ)) * u * X ^ 2 +
      ((((84046029 / 1000000000 : ℝ)) - 4) * u + (((84046029 / 1000000000 : ℝ)) + 5)) * X +
      (((84046029 / 1000000000 : ℝ)) + 1) =
      (((84046029/1000000000 : ℝ)) * u ^ 9 + ((-715953971/200000000 : ℝ)) * u ^ 5 + ((5084046029/1000000000 : ℝ)) * u ^ 4 + ((-3747861913/500000000 : ℝ)) * u + ((11252138087/1000000000 : ℝ))) +
        (((84046029/500000000 : ℝ)) * u ^ 5 + ((-715953971/200000000 : ℝ)) * u + ((5084046029/1000000000 : ℝ))) * v +
        (((84046029 / 1000000000 : ℝ))) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_m13_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((84046029 / 1000000000 : ℝ)) := by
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
  have hpoly := refine_m13_cleared_poly_nonneg_k2 hu hX
  have hdiff : ((84046029 / 1000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      ((84046029 / 1000000000 : ℝ)) * u * X ^ 2 +
        ((((84046029 / 1000000000 : ℝ)) - 4) * u + (((84046029 / 1000000000 : ℝ)) + 5)) * X +
        (((84046029 / 1000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ ((84046029 / 1000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 1000000 in
lemma refine_m13_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((15682939/200000000 : ℝ)) * u ^ 9 + ((-690219427/200000000 : ℝ)) * u ^ 5 + ((1015682939/200000000 : ℝ)) * u ^ 4 + ((-552951183/50000000 : ℝ)) * u + ((815682939/50000000 : ℝ)) := by
  have hcert :
      ((15682939/200000000 : ℝ)) * u ^ 9 + ((-690219427/200000000 : ℝ)) * u ^ 5 + ((1015682939/200000000 : ℝ)) * u ^ 4 + ((-552951183/50000000 : ℝ)) * u + ((815682939/50000000 : ℝ)) =
        (((15682939/200000000 : ℝ)) * u ^ 7 + ((110921334299921/400000000000000 : ℝ)) * u ^ 6 + ((2353552941105266860857/3200000000000000000000 : ℝ)) * u ^ 5 + ((5548688558373308010730292441/3200000000000000000000000000 : ℝ)) * u ^ 4 + ((3905191303260672126504557828865899/10240000000000000000000000000000000 : ℝ)) * u ^ 3 + ((103000494813281121546025159501925508882083/102400000000000000000000000000000000000000 : ℝ)) * u ^ 2 + ((1937223106631044238008894361377807950785361282453/819200000000000000000000000000000000000000000000 : ℝ)) * u + ((2137253514628035833187955931961845146861386481642192681/409600000000000000000000000000000000000000000000000000 : ℝ))) * (u - ((7072739/4000000 : ℝ))) ^ 2 +
        (((255652896655553994390914843643505301865051681983809331/13107200000000000000000000000000000000000000000000000000000000 : ℝ)) * u + ((268837971338208509012870543269977045643586247979723819563599/6553600000000000000000000000000000000000000000000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_m13_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((15682939/100000000 : ℝ)) * u ^ 5 + ((-690219427/200000000 : ℝ)) * u + ((1015682939/200000000 : ℝ)) := by
  have hcert :
      ((15682939/100000000 : ℝ)) * u ^ 5 + ((-690219427/200000000 : ℝ)) * u + ((1015682939/200000000 : ℝ)) =
        (((15682939/100000000 : ℝ)) * u ^ 3 + ((22724578611/50000000000 : ℝ)) * u ^ 2 + ((98783743222017/100000000000000 : ℝ)) * u + ((47712547976234211/25000000000000000 : ℝ))) * (u - ((1449/1000 : ℝ))) ^ 2 +
        (((113539317563371739/20000000000000000000 : ℝ)) * u + ((26783053931550674350189/25000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma refine_m13_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ ((15682939 / 200000000 : ℝ)) * u * X ^ 2 +
      ((((15682939 / 200000000 : ℝ)) - 4) * u + (((15682939 / 200000000 : ℝ)) + 5)) * X +
      (((15682939 / 200000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_m13_boundary_poly_nonneg_k3 hu
  have hD := refine_m13_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ (((15682939/100000000 : ℝ)) * u ^ 5 + ((-690219427/200000000 : ℝ)) * u + ((1015682939/200000000 : ℝ))) * v := mul_nonneg hD hv
  have hsq : 0 ≤ ((15682939 / 200000000 : ℝ)) * u * v ^ 2 := by positivity
  have hid : ((15682939 / 200000000 : ℝ)) * u * X ^ 2 +
      ((((15682939 / 200000000 : ℝ)) - 4) * u + (((15682939 / 200000000 : ℝ)) + 5)) * X +
      (((15682939 / 200000000 : ℝ)) + 1) =
      (((15682939/200000000 : ℝ)) * u ^ 9 + ((-690219427/200000000 : ℝ)) * u ^ 5 + ((1015682939/200000000 : ℝ)) * u ^ 4 + ((-552951183/50000000 : ℝ)) * u + ((815682939/50000000 : ℝ))) +
        (((15682939/100000000 : ℝ)) * u ^ 5 + ((-690219427/200000000 : ℝ)) * u + ((1015682939/200000000 : ℝ))) * v +
        (((15682939 / 200000000 : ℝ))) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_m13_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((15682939 / 200000000 : ℝ)) := by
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
  have hpoly := refine_m13_cleared_poly_nonneg_k3 hu hX
  have hdiff : ((15682939 / 200000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      ((15682939 / 200000000 : ℝ)) * u * X ^ 2 +
        ((((15682939 / 200000000 : ℝ)) - 4) * u + (((15682939 / 200000000 : ℝ)) + 5)) * X +
        (((15682939 / 200000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ ((15682939 / 200000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 1000000 in
lemma refine_m13_boundary_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((14719603/200000000 : ℝ)) * u ^ 9 + ((-667523573/200000000 : ℝ)) * u ^ 5 + ((1014719603/200000000 : ℝ)) * u ^ 4 + ((-145280397/10000000 : ℝ)) * u + ((854719603/40000000 : ℝ)) := by
  have hcert :
      ((14719603/200000000 : ℝ)) * u ^ 9 + ((-667523573/200000000 : ℝ)) * u ^ 5 + ((1014719603/200000000 : ℝ)) * u ^ 4 + ((-145280397/10000000 : ℝ)) * u + ((854719603/40000000 : ℝ)) =
        (((14719603/200000000 : ℝ)) * u ^ 7 + ((13152794479895799/50000000000000000 : ℝ)) * u ^ 6 + ((35258288412474997129635201/50000000000000000000000000 : ℝ)) * u ^ 5 + ((10501755633902516629780785277759311/6250000000000000000000000000000000 : ℝ)) * u ^ 4 + ((1039865591792023239178437086654996393766563/2500000000000000000000000000000000000000000 : ℝ)) * u ^ 3 + ((3730781349895220327753198527467925441226822276880437/3125000000000000000000000000000000000000000000000000 : ℝ)) * u ^ 2 + ((9183286610088145130849214603858891542220108114934652585367549/3125000000000000000000000000000000000000000000000000000000000 : ℝ)) * u + ((1306741988098663423522924307366822142094416355149221528401428077376831/195312500000000000000000000000000000000000000000000000000000000000000 : ℝ))) * (u - ((893556333/500000000 : ℝ))) ^ 2 +
        (((70976002727963894413213108566093420406491276510507318823056732307686507/781250000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * u + ((1397380558988290276685729667599474508133286281503560469200838936464557454611241/48828125000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_m13_deriv_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((14719603/100000000 : ℝ)) * u ^ 5 + ((-667523573/200000000 : ℝ)) * u + ((1014719603/200000000 : ℝ)) := by
  have hcert :
      ((14719603/100000000 : ℝ)) * u ^ 5 + ((-667523573/200000000 : ℝ)) * u + ((1014719603/200000000 : ℝ)) =
        (((14719603/100000000 : ℝ)) * u ^ 3 + ((1074531019/2500000000 : ℝ)) * u ^ 2 + ((235322293161/250000000000 : ℝ)) * u + ((5726175800251/3125000000000 : ℝ))) * (u - ((73/50 : ℝ))) ^ 2 +
        (((808600293323/125000000000000 : ℝ)) * u + ((9122693652649921/7812500000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma refine_m13_cleared_poly_nonneg_k4 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 4 ≤ X) :
    0 ≤ ((14719603 / 200000000 : ℝ)) * u * X ^ 2 +
      ((((14719603 / 200000000 : ℝ)) - 4) * u + (((14719603 / 200000000 : ℝ)) + 5)) * X +
      (((14719603 / 200000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_m13_boundary_poly_nonneg_k4 hu
  have hD := refine_m13_deriv_poly_nonneg_k4 hu
  have hprod : 0 ≤ (((14719603/100000000 : ℝ)) * u ^ 5 + ((-667523573/200000000 : ℝ)) * u + ((1014719603/200000000 : ℝ))) * v := mul_nonneg hD hv
  have hsq : 0 ≤ ((14719603 / 200000000 : ℝ)) * u * v ^ 2 := by positivity
  have hid : ((14719603 / 200000000 : ℝ)) * u * X ^ 2 +
      ((((14719603 / 200000000 : ℝ)) - 4) * u + (((14719603 / 200000000 : ℝ)) + 5)) * X +
      (((14719603 / 200000000 : ℝ)) + 1) =
      (((14719603/200000000 : ℝ)) * u ^ 9 + ((-667523573/200000000 : ℝ)) * u ^ 5 + ((1014719603/200000000 : ℝ)) * u ^ 4 + ((-145280397/10000000 : ℝ)) * u + ((854719603/40000000 : ℝ))) +
        (((14719603/100000000 : ℝ)) * u ^ 5 + ((-667523573/200000000 : ℝ)) * u + ((1014719603/200000000 : ℝ))) * v +
        (((14719603 / 200000000 : ℝ))) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_m13_negative_five_k4_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 4 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((14719603 / 200000000 : ℝ)) := by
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
  have hpoly := refine_m13_cleared_poly_nonneg_k4 hu hX
  have hdiff : ((14719603 / 200000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      ((14719603 / 200000000 : ℝ)) * u * X ^ 2 +
        ((((14719603 / 200000000 : ℝ)) - 4) * u + (((14719603 / 200000000 : ℝ)) + 5)) * X +
        (((14719603 / 200000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ ((14719603 / 200000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

variable {A : Type} [DecidableEq A]

/-- In the four-negative/two-nonnegative case, order the negative entries by
`q`.  The largest uses the new `k = 4` scalar bound, the next the new `k = 3`
bound, the next the new `k = 2` bound, and the smallest the new `k = 1`
bound; their sum is `32678035799 / 100000000000`. -/
lemma sum_neg_menuCoeff_five_le_m13_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 32678035799 / 100000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 32678035799 / 100000000000
  have hn4' : n.card = 4 := hn4
  have hp2' : p.card = 2 := hp2
  have hcards : n.card + p.card = t.card := by
    dsimp [n, p]
    exact Finset.card_filter_add_card_filter_not (s := t) (fun a => f a < 0)
  have htcard : t.card = 6 := by
    have hle : t.card ≤ 6 := hcard
    omega
  have hqle_of_pos : ∀ {x b : A}, x ∈ n → b ∈ p → q b ≤ q x := by
    intro x b hxn hbp
    have hx' := Finset.mem_filter.1 hxn
    have hb' := Finset.mem_filter.1 hbp
    have hxneg : menuCoeff t 5 q x < 0 := by
      rw [← hf x hx'.1]
      exact hx'.2
    have hbnonneg : 0 ≤ menuCoeff t 5 q b := by
      rw [← hf b hb'.1]
      exact le_of_not_gt hb'.2
    exact SafeAgents.Rough.Cap4.FiveFiveRefined.M1.le_of_menuCoeff_five_neg_of_nonneg
      ht hq hx'.1 hb'.1 hxneg hbnonneg
  -- Largest-`q` negative entry a3.
  have hnne : n.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨a3, ha3n, hmax3⟩ := Finset.exists_max_image n q hnne
  have ha3' := Finset.mem_filter.1 ha3n
  have ha3t : a3 ∈ t := ha3'.1
  have hn3card : (n.erase a3).card = 3 := by
    rw [Finset.card_erase_of_mem ha3n, hn4']
  have hn3ne : (n.erase a3).Nonempty := Finset.card_pos.1 (by omega)
  -- Second largest negative entry a2.
  obtain ⟨a2, ha2n3, hmax2⟩ := Finset.exists_max_image (n.erase a3) q hn3ne
  have ha2n : a2 ∈ n := (Finset.mem_erase.1 ha2n3).2
  have ha2neo3 : a2 ≠ a3 := (Finset.mem_erase.1 ha2n3).1
  have ha2' := Finset.mem_filter.1 ha2n
  have ha2t : a2 ∈ t := ha2'.1
  have hn2card : ((n.erase a3).erase a2).card = 2 := by
    rw [Finset.card_erase_of_mem ha2n3, hn3card]
  have hn2ne : ((n.erase a3).erase a2).Nonempty := Finset.card_pos.1 (by omega)
  -- Third largest negative entry a1.
  obtain ⟨a1, ha1n2, hmax1⟩ :=
    Finset.exists_max_image ((n.erase a3).erase a2) q hn2ne
  have ha1n3 : a1 ∈ n.erase a3 := (Finset.mem_erase.1 ha1n2).2
  have ha1n : a1 ∈ n := (Finset.mem_erase.1 ha1n3).2
  have ha1' := Finset.mem_filter.1 ha1n
  have ha1t : a1 ∈ t := ha1'.1
  have hn1card : (((n.erase a3).erase a2).erase a1).card = 1 := by
    rw [Finset.card_erase_of_mem ha1n2, hn2card]
  -- Smallest negative entry a0.
  obtain ⟨a0, ha0eq⟩ := Finset.card_eq_one.1 hn1card
  have ha0n1 : a0 ∈ (((n.erase a3).erase a2).erase a1) := by
    rw [ha0eq]
    simp
  have ha0n2 : a0 ∈ (n.erase a3).erase a2 := (Finset.mem_erase.1 ha0n1).2
  have ha0n3 : a0 ∈ n.erase a3 := (Finset.mem_erase.1 ha0n2).2
  have ha0n : a0 ∈ n := (Finset.mem_erase.1 ha0n3).2
  have ha0' := Finset.mem_filter.1 ha0n
  have ha0t : a0 ∈ t := ha0'.1
  -- Bound for a3 (five smaller entries).
  have hsmall3 : ∀ d ∈ t.erase a3, q d ≤ q a3 := by
    intro d hd
    have hdt : d ∈ t := (Finset.mem_erase.1 hd).2
    by_cases hdn : d ∈ n
    · exact hmax3 d hdn
    · have hdp : d ∈ p := Finset.mem_filter.2 ⟨hdt, by
        intro hfd
        exact hdn (Finset.mem_filter.2 ⟨hdt, hfd⟩)⟩
      exact hqle_of_pos ha3n hdp
  have ha3card : (t.erase a3).card = 5 := by
    rw [Finset.card_erase_of_mem ha3t, htcard]
  have hbound3 : -f a3 ≤ 14719603 / 200000000 := by
    rw [hf a3 ha3t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha3t (r := t.erase a3) (k := 4) (C := 14719603 / 200000000)
      (by intro d hd; exact hd) (by rw [ha3card]) hsmall3 ?_
    intro u X Y hu hY0 hX hY
    exact refine_m13_negative_five_k4_le
      hu hY0 (by simpa using hX) hY
  -- Bound for a2 (four smaller entries).
  have hr2 : ((t.erase a3).erase a2) ⊆ t.erase a2 := by
    intro d hd
    have hd1 := Finset.mem_erase.1 hd
    have hd2 := Finset.mem_erase.1 hd1.2
    exact Finset.mem_erase.2 ⟨hd1.1, hd2.2⟩
  have hr2card : ((t.erase a3).erase a2).card = 4 := by
    have hmem : a2 ∈ t.erase a3 := Finset.mem_erase.2 ⟨ha2neo3, ha2t⟩
    rw [Finset.card_erase_of_mem hmem]
    have h3card : (t.erase a3).card = 5 := by
      rw [Finset.card_erase_of_mem ha3t, htcard]
    rw [h3card]
  have hr2q : ∀ d ∈ (t.erase a3).erase a2, q d ≤ q a2 := by
    intro d hd
    have hd1 := Finset.mem_erase.1 hd
    have hdt : d ∈ t := (Finset.mem_erase.1 hd1.2).2
    by_cases hdn : d ∈ n
    · have hdn3 : d ∈ n.erase a3 := by
        apply Finset.mem_erase.2
        refine ⟨?_, hdn⟩
        intro h
        exact (Finset.mem_erase.1 hd1.2).1 h
      exact hmax2 d hdn3
    · have hdp : d ∈ p := Finset.mem_filter.2 ⟨hdt, by
        intro hfd
        exact hdn (Finset.mem_filter.2 ⟨hdt, hfd⟩)⟩
      exact hqle_of_pos ha2n hdp
  have hbound2 : -f a2 ≤ 15682939 / 200000000 := by
    rw [hf a2 ha2t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha2t (r := (t.erase a3).erase a2) (k := 3)
      (C := 15682939 / 200000000) hr2 (by rw [hr2card]) hr2q ?_
    intro u X Y hu hY0 hX hY
    exact refine_m13_negative_five_k3_le
      hu hY0 (by simpa using hX) hY
  -- Bound for a1 (three smaller entries).
  have hr1 : (((t.erase a3).erase a2).erase a1) ⊆ t.erase a1 := by
    intro d hd
    have hd1 := Finset.mem_erase.1 hd
    have hd2 := Finset.mem_erase.1 hd1.2
    have hd3 := Finset.mem_erase.1 hd2.2
    exact Finset.mem_erase.2 ⟨hd1.1, hd3.2⟩
  have hr1card : (((t.erase a3).erase a2).erase a1).card = 3 := by
    have hmem2 : a1 ∈ (t.erase a3).erase a2 := by
      apply Finset.mem_erase.2
      refine ⟨?_, ?_⟩
      · exact (Finset.mem_erase.1 ha1n2).1
      · exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 ha1n3).1, ha1t⟩
    rw [Finset.card_erase_of_mem hmem2]
    have h2card : ((t.erase a3).erase a2).card = 4 := by
      have hmem : a2 ∈ t.erase a3 := Finset.mem_erase.2 ⟨ha2neo3, ha2t⟩
      rw [Finset.card_erase_of_mem hmem]
      have h3card : (t.erase a3).card = 5 := by
        rw [Finset.card_erase_of_mem ha3t, htcard]
      rw [h3card]
    rw [h2card]
  have hr1q : ∀ d ∈ ((t.erase a3).erase a2).erase a1, q d ≤ q a1 := by
    intro d hd
    have hd1 := Finset.mem_erase.1 hd
    have hd2 := Finset.mem_erase.1 hd1.2
    have hd3 := Finset.mem_erase.1 hd2.2
    have hdt : d ∈ t := hd3.2
    by_cases hdn : d ∈ n
    · have hdn2 : d ∈ (n.erase a3).erase a2 := by
        apply Finset.mem_erase.2
        refine ⟨hd2.1, ?_⟩
        exact Finset.mem_erase.2 ⟨hd3.1, hdn⟩
      exact hmax1 d hdn2
    · have hdp : d ∈ p := Finset.mem_filter.2 ⟨hdt, by
        intro hfd
        exact hdn (Finset.mem_filter.2 ⟨hdt, hfd⟩)⟩
      exact hqle_of_pos ha1n hdp
  have hbound1 : -f a1 ≤ 84046029 / 1000000000 := by
    rw [hf a1 ha1t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha1t (r := ((t.erase a3).erase a2).erase a1) (k := 2)
      (C := 84046029 / 1000000000) hr1 (by rw [hr1card]) hr1q ?_
    intro u X Y hu hY0 hX hY
    exact refine_m13_negative_five_k2_le
      hu hY0 (by simpa using hX) hY
  -- Bound for a0 (two smaller entries: the two nonnegative entries).
  have hr0 : p ⊆ t.erase a0 := by
    intro d hd
    have hd' := Finset.mem_filter.1 hd
    apply Finset.mem_erase.2
    refine ⟨?_, hd'.1⟩
    intro hda
    exact hd'.2 (hda ▸ ha0'.2)
  have hr0q : ∀ d ∈ p, q d ≤ q a0 := fun d hd => hqle_of_pos ha0n hd
  have hbound0 : -f a0 ≤ 9072161899 / 100000000000 := by
    rw [hf a0 ha0t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha0t (r := p) (k := 1) (C := 9072161899 / 100000000000)
      hr0 (by rw [hp2']) hr0q ?_
    intro u X Y hu hY0 hX hY
    exact refine_m13_negative_five_k1_le
      hu hY0 (by simpa using hX) hY
  -- Split the negative sum along a3, a2, a1, a0.
  have hsplit3 : (∑ x ∈ n, -f x) = -f a3 + ∑ x ∈ n.erase a3, -f x :=
    (Finset.add_sum_erase n (fun x => -f x) ha3n).symm
  have hsplit2 : (∑ x ∈ n.erase a3, -f x) =
      -f a2 + ∑ x ∈ (n.erase a3).erase a2, -f x :=
    (Finset.add_sum_erase (n.erase a3) (fun x => -f x) ha2n3).symm
  have hsplit1 : (∑ x ∈ (n.erase a3).erase a2, -f x) =
      -f a1 + ∑ x ∈ ((n.erase a3).erase a2).erase a1, -f x :=
    (Finset.add_sum_erase ((n.erase a3).erase a2) (fun x => -f x) ha1n2).symm
  have hsplit0 : (∑ x ∈ ((n.erase a3).erase a2).erase a1, -f x) = -f a0 := by
    have hlast : (((n.erase a3).erase a2).erase a1) = {a0} := ha0eq
    rw [hlast]
    simp
  have htotal : (∑ x ∈ n, -f x) = -f a3 + -f a2 + -f a1 + -f a0 := by
    rw [hsplit3, hsplit2, hsplit1, hsplit0]
    ring
  rw [htotal]
  have hconst : (9072161899 / 100000000000 : ℝ) + 84046029 / 1000000000 +
      15682939 / 200000000 + 14719603 / 200000000 = 32678035799 / 100000000000 := by
    norm_num
  linarith [hbound0, hbound1, hbound2, hbound3]

/-- The sharpened six-action exponent-five absolute-coefficient cap
`82678035799 / 50000000000`. -/
lemma sum_abs_menuCoeff_five_le_tightM13 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ sixFiveTightM13AbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixFiveTightM13AbsCap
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
    have hfa : f a ≤ SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap := by
      dsimp [f]
      exact SafeAgents.Rough.Cap4.SixFiveFirstM8.menuCoeff_five_le_sixFivePositiveCap
        ht hcard hq hat
    have hcap : 2 * SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap - 1 ≤
        sixFiveTightM13AbsCap := by
      norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap,
        sixFiveTightM13AbsCap]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le4 : n.card ≤ 4 := by omega
    have hp_two : ∃ b c, b ∈ p ∧ c ∈ p ∧ b ≠ c := by
      obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < p.card)
      have hpe : (p.erase b).Nonempty := Finset.card_pos.1 (by
        rw [Finset.card_erase_of_mem hb]
        omega)
      obtain ⟨c, hc⟩ := hpe
      have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
      exact ⟨b, c, hb, (Finset.mem_erase.1 hc).2, Ne.symm hcb⟩
    by_cases hn0 : n.card = 0
    · have nempty : n = ∅ := Finset.card_eq_zero.1 hn0
      rw [habs, nempty, Finset.sum_empty]
      have hcap : (1 : ℝ) ≤ sixFiveTightM13AbsCap := by
        norm_num [sixFiveTightM13AbsCap]
      linarith
    · by_cases hn1 : n.card = 1
      · obtain ⟨x, hnx⟩ := Finset.card_eq_one.1 hn1
        have hx : x ∈ n := by rw [hnx]; simp
        obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
        have hneg_sum := SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_one
          ht hq hf hn1 hn_mem hp_mem hx hb hc hbc
        rw [habs]
        have hcap : 1 + 2 * (453609/5000000 : ℝ) ≤ sixFiveTightM13AbsCap := by
          norm_num [sixFiveTightM13AbsCap]
        linarith
      · by_cases hn2 : n.card = 2
        · obtain ⟨x, y, hxy, hnxy⟩ := Finset.card_eq_two.1 hn2
          have hx : x ∈ n := by rw [hnxy]; simp
          have hy : y ∈ n := by rw [hnxy]; simp
          obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
          have hneg_sum : (∑ a ∈ n, -f a) ≤ (873843/5000000 : ℝ) := by
            rcases le_total (q x) (q y) with hxyq | hyxq
            · exact SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_two
                ht hq hf hn2 hn_mem hp_mem hx hy hb hc hxy hbc hxyq
            · exact SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_two
                ht hq hf hn2 hn_mem hp_mem hy hx hb hc (Ne.symm hxy) hbc hyxq
          rw [habs]
          have hcap : 1 + 2 * (873843/5000000 : ℝ) ≤ sixFiveTightM13AbsCap := by
            norm_num [sixFiveTightM13AbsCap]
          linarith
        · by_cases hn3 : n.card = 3
          · obtain ⟨x, y, z, hxy, hxz, hyz, hnxyz⟩ := Finset.card_eq_three.1 hn3
            have hx : x ∈ n := by rw [hnxyz]; simp
            have hy : y ∈ n := by rw [hnxyz]; simp
            have hz : z ∈ n := by rw [hnxyz]; simp
            obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
            have hordered (u v w : A) (hu : u ∈ n) (hv : v ∈ n) (hw : w ∈ n)
                (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
                (huvq : q u ≤ q v) (hvwq : q v ≤ q w) :
                (∑ a ∈ n, -f a) ≤ (506367/2000000 : ℝ) :=
              SafeAgents.Rough.Cap4.FiveFiveFurtherM10.sum_neg_menuCoeff_five_le_refined_of_ordered_three
                ht hq hf hn3 hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
            have hneg_sum : (∑ a ∈ n, -f a) ≤ (506367/2000000 : ℝ) := by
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
            have hcap : 1 + 2 * (506367/2000000 : ℝ) ≤ sixFiveTightM13AbsCap := by
              norm_num [sixFiveTightM13AbsCap]
            linarith
          · have hn4 : n.card = 4 := by omega
            have hp2eq : p.card = 2 := by omega
            have hneg_sum := sum_neg_menuCoeff_five_le_m13_of_four_neg_two_pos
              ht hcard hq hf (by simpa [n] using hn4) (by simpa [p] using hp2eq)
            rw [habs]
            have hcap : 1 + 2 * (32678035799/100000000000 : ℝ) = sixFiveTightM13AbsCap := by
              norm_num [sixFiveTightM13AbsCap]
            linarith

/-- The canonical finite six-action menu bound with the sharpened cap
`82678035799 / 50000000000`. -/
lemma menuMeanBound_fin_six_five_tightM13 :
    MenuMeanBound (Fin 6) 6 5 (82678035799 / 50000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tightM13 ht hcard hq

/-- The same sharpened cap uniformly over all action types. -/
lemma universalMenuBound_six_five_tightM13 :
    UniversalMenuBound 6 5 (82678035799 / 50000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tightM13 ht hcard hq

/-- Upper bound for the six-action exponent-five sharp constant. -/
lemma sharpMenuConstant_six_five_le_tightM13 :
    sharpMenuConstant 6 5 ≤ (82678035799 / 50000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_five_tightM13

/-- The new cap strictly improves the immediately previous cap
`2066951 / 1250000`. -/
lemma sharpMenuConstant_six_five_lt_previous :
    sharpMenuConstant 6 5 < (2066951 / 1250000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_six_five_le_tightM13
  norm_num

/-- The new cap strictly improves the committed M12 cap
`413390179 / 250000000`. -/
lemma sharpMenuConstant_six_five_lt_tightM12 :
    sharpMenuConstant 6 5 < (413390179 / 250000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_six_five_le_tightM13
  norm_num

/-- Exact rational bracket using the audited symmetric six-action witness. -/
theorem sharpMenuConstant_six_five_bracket_tightM13 :
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (82678035799 / 50000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_five_le_tightM13⟩

/-- The sharpened bracket still has width below `1/8`. -/
lemma sharpMenuConstant_six_five_bracket_tightM13_width :
    0 < (82678035799 / 50000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ∧
      (82678035799 / 50000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue < 1 / 8 := by
  constructor <;>
    norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

/-- The sharpened cap is strictly smaller than `2066951 / 1250000`. -/
lemma sixFiveTightM13AbsCap_lt_previous :
    (82678035799 / 50000000000 : ℝ) < 2066951 / 1250000 := by
  norm_num

/-- The sharpened cap is strictly smaller than the committed M12 cap. -/
lemma sixFiveTightM13AbsCap_lt_tightM12 :
    (82678035799 / 50000000000 : ℝ) < 413390179 / 250000000 := by
  norm_num

/-- The improvement over the committed M12 cap. -/
lemma sixFiveTightM13_gap_m12 :
    (413390179 / 250000000 : ℝ) - 82678035799 / 50000000000 = 1 / 50000000000 := by
  norm_num

/-- The sharpened cap is strictly below `9 / 5`. -/
lemma sixFiveTightM13AbsCap_lt_nine_fifths :
    (82678035799 / 50000000000 : ℝ) < 9 / 5 := by
  norm_num

/-- The sharpened gap to the previous cap. -/
lemma sixFiveTightM13_gap :
    (2066951 / 1250000 : ℝ) - 82678035799 / 50000000000 = 4201 / 50000000000 := by
  norm_num

end SafeAgents.Rough.Cap4.SixFiveTightM13
