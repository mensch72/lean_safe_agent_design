import Trial.Rules.RoughCapSixFiveTightM13

/-!
# Tightened six-action exponent-five cap: `4133901781 / 2500000000`

Building on `RoughCapSixFiveTightM13`, this file sharpens all four ordered
negative scalar bounds:
`k = 1` to `181443237 / 2000000000`,
`k = 2` to `840460283 / 10000000000`,
`k = 3` to `196036737 / 2500000000`, and
`k = 4` to `367990073 / 5000000000`.
The four-negative sum becomes `1633901781 / 5000000000`, so the
absolute-coefficient cap is `1 + 2 * (1633901781 / 5000000000) =
4133901781 / 2500000000 = 1.6535607124`, strictly below
`82678035799 / 50000000000 = 1.65356071598` by `179 / 50000000000`.
-/

namespace SafeAgents.Rough.Cap4.SixFiveTightM14

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- New six-action exponent-five absolute-coefficient cap. -/
noncomputable def sixFiveTightM14AbsCap : ℝ := 4133901781 / 2500000000

set_option maxHeartbeats 1000000 in
lemma refine_m14_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (181443237/2000000000 : ℝ) * u ^ 9 + (-7455670289/2000000000 : ℝ) * u ^ 5 + (10181443237/2000000000 : ℝ) * u ^ 4 + (-3818556763/1000000000 : ℝ) * u + (6181443237/1000000000 : ℝ) := by
  have hcert :
      (181443237/2000000000 : ℝ) * u ^ 9 + (-7455670289/2000000000 : ℝ) * u ^ 5 + (10181443237/2000000000 : ℝ) * u ^ 4 + (-3818556763/1000000000 : ℝ) * u + (6181443237/1000000000 : ℝ) =
        ((181443237/2000000000 : ℝ) * u ^ 7 + (43284554289009/138029000000000 : ℝ) * u ^ 6 + (30977500252569360039/38104009682000000000 : ℝ) * u ^ 5 + (2463299842584062940941241/1314864588099194500000000 : ℝ) * u ^ 4 + (28992023562509340379904509997/90744722115371858820250000000 : ℝ) * u ^ 3 + (60026650901312892056444982615184541/100203225990901298408802298000000000 : ℝ) * u ^ 2 + (308803927864616375952652319619796795773/276619021605962306361371447812840000000 : ℝ) * u + (3950650639090779051048261354769332794404883391/1909072346662468559237686978507924618000000000 : ℝ)) * (u - (238557/138029 : ℝ)) ^ 2 +
        ((1158546192147978326595229578206579888596619/131753673468736936381509347978235163548961000000000 : ℝ) * u + (76661088587809085382935289896925220686217097547/36371655590432581183606707584175642778999075738000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_m14_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (181443237/1000000000 : ℝ) * u ^ 5 + (-7455670289/2000000000 : ℝ) * u + (10181443237/2000000000 : ℝ) := by
  have hcert :
      (181443237/1000000000 : ℝ) * u ^ 5 + (-7455670289/2000000000 : ℝ) * u + (10181443237/2000000000 : ℝ) =
        ((181443237/1000000000 : ℝ) * u ^ 3 + (16148448093/31250000000 : ℝ) * u ^ 2 + (4311635640831/3906250000000 : ℝ) * u + (127911857344653/61035156250000 : ℝ)) * (u - (178/125 : ℝ)) ^ 2 +
        ((246568887493619/97656250000000000 : ℝ) * u + (51336394971489308897/61035156250000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_m14_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (181443237/2000000000 : ℝ) * u * X ^ 2 +
      (((181443237/2000000000 : ℝ) - 4) * u + ((181443237/2000000000 : ℝ) + 5)) * X +
      ((181443237/2000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_m14_boundary_poly_nonneg_k1 hu
  have hD := refine_m14_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((181443237/1000000000 : ℝ) * u ^ 5 + (-7455670289/2000000000 : ℝ) * u + (10181443237/2000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (181443237/2000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (181443237/2000000000 : ℝ) * u * X ^ 2 +
      (((181443237/2000000000 : ℝ) - 4) * u + ((181443237/2000000000 : ℝ) + 5)) * X +
      ((181443237/2000000000 : ℝ) + 1) =
      ((181443237/2000000000 : ℝ) * u ^ 9 + (-7455670289/2000000000 : ℝ) * u ^ 5 + (10181443237/2000000000 : ℝ) * u ^ 4 + (-3818556763/1000000000 : ℝ) * u + (6181443237/1000000000 : ℝ)) +
        ((181443237/1000000000 : ℝ) * u ^ 5 + (-7455670289/2000000000 : ℝ) * u + (10181443237/2000000000 : ℝ)) * v +
        (181443237/2000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_m14_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((181443237/2000000000 : ℝ)) := by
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
  have hpoly := refine_m14_cleared_poly_nonneg_k1 hu hX
  have hdiff : ((181443237/2000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (181443237/2000000000 : ℝ) * u * X ^ 2 +
        ((((181443237/2000000000 : ℝ)) - 4) * u + (((181443237/2000000000 : ℝ)) + 5)) * X +
        (((181443237/2000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ ((181443237/2000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 1000000 in
lemma refine_m14_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (840460283/10000000000 : ℝ) * u ^ 9 + (-7159539717/2000000000 : ℝ) * u ^ 5 + (50840460283/10000000000 : ℝ) * u ^ 4 + (-37478619151/5000000000 : ℝ) * u + (112521380849/10000000000 : ℝ) := by
  have hcert :
      (840460283/10000000000 : ℝ) * u ^ 9 + (-7159539717/2000000000 : ℝ) * u ^ 5 + (50840460283/10000000000 : ℝ) * u ^ 4 + (-37478619151/5000000000 : ℝ) * u + (112521380849/10000000000 : ℝ) =
        ((840460283/10000000000 : ℝ) * u ^ 7 + (73480602082407/250010000000000 : ℝ) * u ^ 6 + (19273006678388284809/25002000040000000000 : ℝ) * u ^ 5 + (561673233628269784188687/312537501500020000000000 : ℝ) * u ^ 4 + (4352245942335160563732880251/12502000120003200032000000000 : ℝ) * u ^ 3 + (1261303890304172363374898944795589/1562812525001000020000160000000000 : ℝ) * u ^ 2 + (274759009902404672191916733567887101269/156287503750200006000096000640000000000 : ℝ) * u + (3595178227305034186565016849884769393589563/976835970314687587502100028000160000000000 : ℝ)) * (u - (87429/50002 : ℝ)) ^ 2 +
        ((3997100464336016414088486092667763629091/390750017501400070002240044800512002560000000000 : ℝ) * u + (66682836842667331763561986045660391110512253/2442285296888125787531500840014400144000640000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_m14_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (840460283/5000000000 : ℝ) * u ^ 5 + (-7159539717/2000000000 : ℝ) * u + (50840460283/10000000000 : ℝ) := by
  have hcert :
      (840460283/5000000000 : ℝ) * u ^ 5 + (-7159539717/2000000000 : ℝ) * u + (50840460283/10000000000 : ℝ) =
        ((840460283/5000000000 : ℝ) * u ^ 3 + (1207741426671/2500000000000 : ℝ) * u ^ 2 + (5206573290378681/5000000000000000 : ℝ) * u + (2493948606091388199/1250000000000000000 : ℝ)) * (u - (1437/1000 : ℝ)) ^ 2 +
        ((4034288453324841963/1000000000000000000000 : ℝ) * u + (1205130976203072202099169/1250000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_m14_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (840460283/10000000000 : ℝ) * u * X ^ 2 +
      (((840460283/10000000000 : ℝ) - 4) * u + ((840460283/10000000000 : ℝ) + 5)) * X +
      ((840460283/10000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_m14_boundary_poly_nonneg_k2 hu
  have hD := refine_m14_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((840460283/5000000000 : ℝ) * u ^ 5 + (-7159539717/2000000000 : ℝ) * u + (50840460283/10000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (840460283/10000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (840460283/10000000000 : ℝ) * u * X ^ 2 +
      (((840460283/10000000000 : ℝ) - 4) * u + ((840460283/10000000000 : ℝ) + 5)) * X +
      ((840460283/10000000000 : ℝ) + 1) =
      ((840460283/10000000000 : ℝ) * u ^ 9 + (-7159539717/2000000000 : ℝ) * u ^ 5 + (50840460283/10000000000 : ℝ) * u ^ 4 + (-37478619151/5000000000 : ℝ) * u + (112521380849/10000000000 : ℝ)) +
        ((840460283/5000000000 : ℝ) * u ^ 5 + (-7159539717/2000000000 : ℝ) * u + (50840460283/10000000000 : ℝ)) * v +
        (840460283/10000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_m14_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((840460283/10000000000 : ℝ)) := by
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
  have hpoly := refine_m14_cleared_poly_nonneg_k2 hu hX
  have hdiff : ((840460283/10000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (840460283/10000000000 : ℝ) * u * X ^ 2 +
        ((((840460283/10000000000 : ℝ)) - 4) * u + (((840460283/10000000000 : ℝ)) + 5)) * X +
        (((840460283/10000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ ((840460283/10000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 1000000 in
lemma refine_m14_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (196036737/2500000000 : ℝ) * u ^ 9 + (-8627742841/2500000000 : ℝ) * u ^ 5 + (12696036737/2500000000 : ℝ) * u ^ 4 + (-6911889789/625000000 : ℝ) * u + (10196036737/625000000 : ℝ) := by
  have hcert :
      (196036737/2500000000 : ℝ) * u ^ 9 + (-8627742841/2500000000 : ℝ) * u ^ 5 + (12696036737/2500000000 : ℝ) * u ^ 4 + (-6911889789/625000000 : ℝ) * u + (10196036737/625000000 : ℝ) =
        ((196036737/2500000000 : ℝ) * u ^ 7 + (416908233261/1503437500000 : ℝ) * u ^ 6 + (50538032944131681/68713859218750000 : ℝ) * u ^ 5 + (680696765724509611389/392566572332919921875 : ℝ) * u ^ 4 + (3503358680450321189765704061/9186334159457248547500000000 : ℝ) * u ^ 3 + (844637879740713899166334215714787/839713619181827632478427500000000 : ℝ) * u ^ 2 + (22689235656246957969976744012511077131/9594672776973960257152572418437500000 : ℝ) * u + (457630770055648454006345517990061754211501/87703944387041273314605949219695343750000 : ℝ)) * (u - (161628/91409 : ℝ)) ^ 2 +
        ((946610106145418927574437829022105860561/160338597049501115048296304244462633536875000000 : ℝ) * u + (1249671166455607687671059009251459250614667/14656390817697847425449716874682084868972206875000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_m14_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (196036737/1250000000 : ℝ) * u ^ 5 + (-8627742841/2500000000 : ℝ) * u + (12696036737/2500000000 : ℝ) := by
  have hcert :
      (196036737/1250000000 : ℝ) * u ^ 5 + (-8627742841/2500000000 : ℝ) * u + (12696036737/2500000000 : ℝ) =
        ((196036737/1250000000 : ℝ) * u ^ 3 + (284057231913/625000000000 : ℝ) * u ^ 2 + (1234796787125811/1250000000000000 : ℝ) * u + (596406848181766713/312500000000000000 : ℝ)) * (u - (1449/1000 : ℝ)) ^ 2 +
        ((1419238915379967137/250000000000000000000 : ℝ) * u + (334788177275714427618487/312500000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_m14_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (196036737/2500000000 : ℝ) * u * X ^ 2 +
      (((196036737/2500000000 : ℝ) - 4) * u + ((196036737/2500000000 : ℝ) + 5)) * X +
      ((196036737/2500000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_m14_boundary_poly_nonneg_k3 hu
  have hD := refine_m14_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((196036737/1250000000 : ℝ) * u ^ 5 + (-8627742841/2500000000 : ℝ) * u + (12696036737/2500000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (196036737/2500000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (196036737/2500000000 : ℝ) * u * X ^ 2 +
      (((196036737/2500000000 : ℝ) - 4) * u + ((196036737/2500000000 : ℝ) + 5)) * X +
      ((196036737/2500000000 : ℝ) + 1) =
      ((196036737/2500000000 : ℝ) * u ^ 9 + (-8627742841/2500000000 : ℝ) * u ^ 5 + (12696036737/2500000000 : ℝ) * u ^ 4 + (-6911889789/625000000 : ℝ) * u + (10196036737/625000000 : ℝ)) +
        ((196036737/1250000000 : ℝ) * u ^ 5 + (-8627742841/2500000000 : ℝ) * u + (12696036737/2500000000 : ℝ)) * v +
        (196036737/2500000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_m14_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((196036737/2500000000 : ℝ)) := by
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
  have hpoly := refine_m14_cleared_poly_nonneg_k3 hu hX
  have hdiff : ((196036737/2500000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (196036737/2500000000 : ℝ) * u * X ^ 2 +
        ((((196036737/2500000000 : ℝ)) - 4) * u + (((196036737/2500000000 : ℝ)) + 5)) * X +
        (((196036737/2500000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ ((196036737/2500000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 1000000 in
lemma refine_m14_boundary_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (367990073/5000000000 : ℝ) * u ^ 9 + (-16688089343/5000000000 : ℝ) * u ^ 5 + (25367990073/5000000000 : ℝ) * u ^ 4 + (-3632009927/250000000 : ℝ) * u + (21367990073/1000000000 : ℝ) := by
  have hcert :
      (367990073/5000000000 : ℝ) * u ^ 9 + (-16688089343/5000000000 : ℝ) * u ^ 5 + (25367990073/5000000000 : ℝ) * u ^ 4 + (-3632009927/250000000 : ℝ) * u + (21367990073/1000000000 : ℝ) =
        ((367990073/5000000000 : ℝ) * u ^ 7 + (27091797164333/102988750000000 : ℝ) * u ^ 6 + (5983575597106079379/8485346101250000000 : ℝ) * u ^ 5 + (146838939678182223320453/87389518828511093750000 : ℝ) * u ^ 4 + (95835477372615632716544056817/230403515065595440805000000000 : ℝ) * u ^ 3 + (22663065428990854149266205937601107/18983176009769473963364755000000000 : ℝ) * u ^ 2 + (4596177214193087779022277777329412047/1564042854620916729315585529205000000 : ℝ) * u + (215540177717617067373677153806829820713420413/32215763708767987561260101834182288750000000 : ℝ)) * (u - (147242/82391 : ℝ)) ^ 2 +
        ((32645153606505528272894617447332903826057/2654288987729103263159781050220112952401250000000 : ℝ) * u + (7540906240235422900758129979080000792624771787/874758095951954187819990082034741305045165555000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_m14_deriv_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (367990073/2500000000 : ℝ) * u ^ 5 + (-16688089343/5000000000 : ℝ) * u + (25367990073/5000000000 : ℝ) := by
  have hcert :
      (367990073/2500000000 : ℝ) * u ^ 5 + (-16688089343/5000000000 : ℝ) * u + (25367990073/5000000000 : ℝ) =
        ((367990073/2500000000 : ℝ) * u ^ 3 + (26863275329/62500000000 : ℝ) * u ^ 2 + (5883057297051/6250000000000 : ℝ) * u + (143154394228241/78125000000000 : ℝ)) * (u - (73/50 : ℝ)) ^ 2 +
        ((20214939286593/3125000000000000 : ℝ) * u + (228067345384266211/195312500000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_m14_cleared_poly_nonneg_k4 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 4 ≤ X) :
    0 ≤ (367990073/5000000000 : ℝ) * u * X ^ 2 +
      (((367990073/5000000000 : ℝ) - 4) * u + ((367990073/5000000000 : ℝ) + 5)) * X +
      ((367990073/5000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_m14_boundary_poly_nonneg_k4 hu
  have hD := refine_m14_deriv_poly_nonneg_k4 hu
  have hprod : 0 ≤ ((367990073/2500000000 : ℝ) * u ^ 5 + (-16688089343/5000000000 : ℝ) * u + (25367990073/5000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (367990073/5000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (367990073/5000000000 : ℝ) * u * X ^ 2 +
      (((367990073/5000000000 : ℝ) - 4) * u + ((367990073/5000000000 : ℝ) + 5)) * X +
      ((367990073/5000000000 : ℝ) + 1) =
      ((367990073/5000000000 : ℝ) * u ^ 9 + (-16688089343/5000000000 : ℝ) * u ^ 5 + (25367990073/5000000000 : ℝ) * u ^ 4 + (-3632009927/250000000 : ℝ) * u + (21367990073/1000000000 : ℝ)) +
        ((367990073/2500000000 : ℝ) * u ^ 5 + (-16688089343/5000000000 : ℝ) * u + (25367990073/5000000000 : ℝ)) * v +
        (367990073/5000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_m14_negative_five_k4_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 4 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((367990073/5000000000 : ℝ)) := by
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
  have hpoly := refine_m14_cleared_poly_nonneg_k4 hu hX
  have hdiff : ((367990073/5000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (367990073/5000000000 : ℝ) * u * X ^ 2 +
        ((((367990073/5000000000 : ℝ)) - 4) * u + (((367990073/5000000000 : ℝ)) + 5)) * X +
        (((367990073/5000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ ((367990073/5000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

variable {A : Type} [DecidableEq A]

/-- In the four-negative/two-nonnegative case, order the negative entries by
`q`.  The largest uses the new `k = 4` scalar bound, the next the new `k = 3`
bound, the next the new `k = 2` bound, and the smallest the new `k = 1`
bound; their sum is `1633901781 / 5000000000`. -/
lemma sum_neg_menuCoeff_five_le_m14_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 1633901781 / 5000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 1633901781 / 5000000000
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
  have hbound3 : -f a3 ≤ 367990073 / 5000000000 := by
    rw [hf a3 ha3t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha3t (r := t.erase a3) (k := 4) (C := 367990073 / 5000000000)
      (by intro d hd; exact hd) (by rw [ha3card]) hsmall3 ?_
    intro u X Y hu hY0 hX hY
    exact refine_m14_negative_five_k4_le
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
  have hbound2 : -f a2 ≤ 196036737 / 2500000000 := by
    rw [hf a2 ha2t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha2t (r := (t.erase a3).erase a2) (k := 3)
      (C := 196036737 / 2500000000) hr2 (by rw [hr2card]) hr2q ?_
    intro u X Y hu hY0 hX hY
    exact refine_m14_negative_five_k3_le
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
  have hbound1 : -f a1 ≤ 840460283 / 10000000000 := by
    rw [hf a1 ha1t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha1t (r := ((t.erase a3).erase a2).erase a1) (k := 2)
      (C := 840460283 / 10000000000) hr1 (by rw [hr1card]) hr1q ?_
    intro u X Y hu hY0 hX hY
    exact refine_m14_negative_five_k2_le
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
  have hbound0 : -f a0 ≤ 181443237 / 2000000000 := by
    rw [hf a0 ha0t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha0t (r := p) (k := 1) (C := 181443237 / 2000000000)
      hr0 (by rw [hp2']) hr0q ?_
    intro u X Y hu hY0 hX hY
    exact refine_m14_negative_five_k1_le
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
  have hconst : (181443237 / 2000000000 : ℝ) + 840460283 / 10000000000 +
      196036737 / 2500000000 + 367990073 / 5000000000 = 1633901781 / 5000000000 := by
    norm_num
  linarith [hbound0, hbound1, hbound2, hbound3]

/-- The sharpened six-action exponent-five absolute-coefficient cap
`4133901781 / 2500000000`. -/
lemma sum_abs_menuCoeff_five_le_tightM14 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ sixFiveTightM14AbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixFiveTightM14AbsCap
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
        sixFiveTightM14AbsCap := by
      norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap,
        sixFiveTightM14AbsCap]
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
      have hcap : (1 : ℝ) ≤ sixFiveTightM14AbsCap := by
        norm_num [sixFiveTightM14AbsCap]
      linarith
    · by_cases hn1 : n.card = 1
      · obtain ⟨x, hnx⟩ := Finset.card_eq_one.1 hn1
        have hx : x ∈ n := by rw [hnx]; simp
        obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
        have hneg_sum := SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_one
          ht hq hf hn1 hn_mem hp_mem hx hb hc hbc
        rw [habs]
        have hcap : 1 + 2 * (453609/5000000 : ℝ) ≤ sixFiveTightM14AbsCap := by
          norm_num [sixFiveTightM14AbsCap]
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
          have hcap : 1 + 2 * (873843/5000000 : ℝ) ≤ sixFiveTightM14AbsCap := by
            norm_num [sixFiveTightM14AbsCap]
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
            have hcap : 1 + 2 * (506367/2000000 : ℝ) ≤ sixFiveTightM14AbsCap := by
              norm_num [sixFiveTightM14AbsCap]
            linarith
          · have hn4 : n.card = 4 := by omega
            have hp2eq : p.card = 2 := by omega
            have hneg_sum := sum_neg_menuCoeff_five_le_m14_of_four_neg_two_pos
              ht hcard hq hf (by simpa [n] using hn4) (by simpa [p] using hp2eq)
            rw [habs]
            have hcap : 1 + 2 * (1633901781/5000000000 : ℝ) = sixFiveTightM14AbsCap := by
              norm_num [sixFiveTightM14AbsCap]
            linarith

/-- The canonical finite six-action menu bound with the sharpened cap
`4133901781 / 2500000000`. -/
lemma menuMeanBound_fin_six_five_tightM14 :
    MenuMeanBound (Fin 6) 6 5 (4133901781 / 2500000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tightM14 ht hcard hq

/-- The same sharpened cap uniformly over all action types. -/
lemma universalMenuBound_six_five_tightM14 :
    UniversalMenuBound 6 5 (4133901781 / 2500000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tightM14 ht hcard hq

/-- Upper bound for the six-action exponent-five sharp constant. -/
lemma sharpMenuConstant_six_five_le_tightM14 :
    sharpMenuConstant 6 5 ≤ (4133901781 / 2500000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_five_tightM14

/-- The new cap strictly improves the immediately previous M13 cap
`82678035799 / 50000000000`. -/
lemma sharpMenuConstant_six_five_lt_tightM13 :
    sharpMenuConstant 6 5 < (82678035799 / 50000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_six_five_le_tightM14
  norm_num

/-- Exact rational bracket using the audited symmetric six-action witness. -/
theorem sharpMenuConstant_six_five_bracket_tightM14 :
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (4133901781 / 2500000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_five_le_tightM14⟩

/-- The sharpened bracket still has width below `1/8`. -/
lemma sharpMenuConstant_six_five_bracket_tightM14_width :
    0 < (4133901781 / 2500000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ∧
      (4133901781 / 2500000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue < 1 / 8 := by
  constructor <;>
    norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

/-- The sharpened cap is strictly smaller than the committed M13 cap. -/
lemma sixFiveTightM14AbsCap_lt_tightM13 :
    (4133901781 / 2500000000 : ℝ) < 82678035799 / 50000000000 := by
  norm_num

/-- The improvement over the committed M13 cap. -/
lemma sixFiveTightM14_gap_m13 :
    (82678035799 / 50000000000 : ℝ) - 4133901781 / 2500000000 = 179 / 50000000000 := by
  norm_num

/-- The sharpened cap is strictly below `9 / 5`. -/
lemma sixFiveTightM14AbsCap_lt_nine_fifths :
    (4133901781 / 2500000000 : ℝ) < 9 / 5 := by
  norm_num

end SafeAgents.Rough.Cap4.SixFiveTightM14
