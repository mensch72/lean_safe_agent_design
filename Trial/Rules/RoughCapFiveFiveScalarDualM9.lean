import Trial.Rules.RoughCapFiveFiveScalarSwarmM9

/-!
# Five-action exponent-five scalar-dual tightening

The ordered negative bounds are improved to
`4536081/50000000 = 0.09072162`,
`8404603/100000000 = 0.08404603`, and
`9801837/125000000 = 0.078414696`.
Their sum is `126591173/500000000 = 0.253182346`, giving the cap
`376591173/250000000 = 1.506364692`, exactly `53/625000000` below
the preceding audited cap.  Every boundary and derivative polynomial
has an exact rational square-plus-linear certificate whose coefficients
are strictly positive.
-/
namespace SafeAgents.Rough.Cap4.FiveFiveScalarDualM9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1

set_option maxHeartbeats 1000000 in
lemma refine_negative_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (4536081/50000000 : ℝ) * u ^9 +
        (-186391757/50000000 : ℝ) * u ^5 +
        (254536081/50000000 : ℝ) * u ^4 +
        (-95463919/25000000 : ℝ) * u +
        (154536081/25000000 : ℝ) := by
  have hcert :
      (4536081/50000000 : ℝ) * u ^9 +
        (-186391757/50000000 : ℝ) * u ^5 +
        (254536081/50000000 : ℝ) * u ^4 +
        (-95463919/25000000 : ℝ) * u +
        (154536081/25000000 : ℝ) =
        ((4536081/50000000 : ℝ) * u ^7 +
        (1567951470209421/5000000000000000 : ℝ) * u ^6 +
        (1625944386530058543691083/2000000000000000000000000 : ℝ) * u ^5 +
        (187342472598303865689200597462901/100000000000000000000000000000000 : ℝ) * u ^4 +
        (5111837938563547182705519097505527731041/16000000000000000000000000000000000000000 : ℝ) * u ^3 +
        (4792392273668794871185523711280445424539512656343/8000000000000000000000000000000000000000000000000 : ℝ) * u ^2 +
        (3572323122870245073419372313244084106053291062405610090847/3200000000000000000000000000000000000000000000000000000000 : ℝ) * u ^1 +
        (165552683073794527973988671226147881097493092675326827773339789061/80000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^0) * (u - (345662141/200000000 : ℝ)) ^ 2 +
        ((13570162975709056008824626052419454429321784002465838047865822756409/128000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (420567252762088848070709260231408978003752595974234349001715469477015954259/3200000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_negative_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (4536081/25000000 : ℝ) * u ^5 +
        (-186391757/50000000 : ℝ) * u +
        (254536081/50000000 : ℝ) := by
  have hcert :
      (4536081/25000000 : ℝ) * u ^5 +
        (-186391757/50000000 : ℝ) * u +
        (254536081/50000000 : ℝ) =
        ((4536081/25000000 : ℝ) * u ^3 +
        (131546349/250000000 : ℝ) * u ^2 +
        (11444532363/10000000000 : ℝ) * u ^1 +
        (110630479509/50000000000 : ℝ) * u ^0) * (u - (29/20 : ℝ)) ^ 2 +
        ((226015793761/800000000000 : ℝ) * u + (8774199132931/20000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (4536081/50000000 : ℝ) * u * X ^ 2 +
      (((4536081/50000000 : ℝ) - 4) * u + ((4536081/50000000 : ℝ) + 5)) * X +
      ((4536081/50000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k1 hu
  have hD := refine_negative_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((4536081/25000000 : ℝ) * u ^5 +
        (-186391757/50000000 : ℝ) * u +
        (254536081/50000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (4536081/50000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (4536081/50000000 : ℝ) * u * X ^ 2 +
      (((4536081/50000000 : ℝ) - 4) * u + ((4536081/50000000 : ℝ) + 5)) * X +
      ((4536081/50000000 : ℝ) + 1) =
      ((4536081/50000000 : ℝ) * u ^9 +
        (-186391757/50000000 : ℝ) * u ^5 +
        (254536081/50000000 : ℝ) * u ^4 +
        (-95463919/25000000 : ℝ) * u +
        (154536081/25000000 : ℝ)) +
        ((4536081/25000000 : ℝ) * u ^5 +
        (-186391757/50000000 : ℝ) * u +
        (254536081/50000000 : ℝ)) * v +
        (4536081/50000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (4536081/50000000 : ℝ) := by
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
  have hdiff : (4536081/50000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (4536081/50000000 : ℝ) * u * X ^ 2 +
      (((4536081/50000000 : ℝ) - 4) * u + ((4536081/50000000 : ℝ) + 5)) * X +
      ((4536081/50000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (4536081/50000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith


set_option maxHeartbeats 1000000 in
lemma refine_negative_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (8404603/100000000 : ℝ) * u ^9 +
        (-71595397/20000000 : ℝ) * u ^5 +
        (508404603/100000000 : ℝ) * u ^4 +
        (-374786191/50000000 : ℝ) * u +
        (1125213809/100000000 : ℝ) := by
  have hcert :
      (8404603/100000000 : ℝ) * u ^9 +
        (-71595397/20000000 : ℝ) * u ^5 +
        (508404603/100000000 : ℝ) * u ^4 +
        (-374786191/50000000 : ℝ) * u +
        (1125213809/100000000 : ℝ) =
        ((8404603/100000000 : ℝ) * u ^7 +
        (3673883190333133/12500000000000000 : ℝ) * u ^6 +
        (4817866244085185067365889/6250000000000000000000000 : ℝ) * u ^5 +
        (702007293202625140157339461624093/390625000000000000000000000000000 : ℝ) * u ^4 +
        (27197181250260746183003947241819790722523/78125000000000000000000000000000000000000 : ℝ) * u ^3 +
        (39407861546498395802437797882976000687232111890759/48828125000000000000000000000000000000000000000000 : ℝ) * u ^2 +
        (42920792087874633750965101977948193057336145950188966331981/24414062500000000000000000000000000000000000000000000000000 : ℝ) * u ^1 +
        (2807946667298667935393670315253091603032261395648404690337379175613/762939453125000000000000000000000000000000000000000000000000000000 : ℝ) * u ^0) * (u - (437127511/250000000 : ℝ)) ^ 2 +
        ((205950854287265134428805936720116383461105560360671138783690483303187/1525878906250000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (11760085233090866917599153220353062062569845893822729201549979071032312035827/47683715820312500000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_negative_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (8404603/50000000 : ℝ) * u ^5 +
        (-71595397/20000000 : ℝ) * u +
        (508404603/100000000 : ℝ) := by
  have hcert :
      (8404603/50000000 : ℝ) * u ^5 +
        (-71595397/20000000 : ℝ) * u +
        (508404603/100000000 : ℝ) =
        ((8404603/50000000 : ℝ) * u ^3 +
        (243733487/500000000 : ℝ) * u ^2 +
        (21204813369/20000000000 : ℝ) * u ^1 +
        (204979862567/100000000000 : ℝ) * u ^0) * (u - (29/20 : ℝ)) ^ 2 +
        ((216784254443/1600000000000 : ℝ) * u + (30973776781153/40000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (8404603/100000000 : ℝ) * u * X ^ 2 +
      (((8404603/100000000 : ℝ) - 4) * u + ((8404603/100000000 : ℝ) + 5)) * X +
      ((8404603/100000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k2 hu
  have hD := refine_negative_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((8404603/50000000 : ℝ) * u ^5 +
        (-71595397/20000000 : ℝ) * u +
        (508404603/100000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (8404603/100000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (8404603/100000000 : ℝ) * u * X ^ 2 +
      (((8404603/100000000 : ℝ) - 4) * u + ((8404603/100000000 : ℝ) + 5)) * X +
      ((8404603/100000000 : ℝ) + 1) =
      ((8404603/100000000 : ℝ) * u ^9 +
        (-71595397/20000000 : ℝ) * u ^5 +
        (508404603/100000000 : ℝ) * u ^4 +
        (-374786191/50000000 : ℝ) * u +
        (1125213809/100000000 : ℝ)) +
        ((8404603/50000000 : ℝ) * u ^5 +
        (-71595397/20000000 : ℝ) * u +
        (508404603/100000000 : ℝ)) * v +
        (8404603/100000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (8404603/100000000 : ℝ) := by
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
  have hdiff : (8404603/100000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (8404603/100000000 : ℝ) * u * X ^ 2 +
      (((8404603/100000000 : ℝ) - 4) * u + ((8404603/100000000 : ℝ) + 5)) * X +
      ((8404603/100000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (8404603/100000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith


set_option maxHeartbeats 1000000 in
lemma refine_negative_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (9801837/125000000 : ℝ) * u ^9 +
        (-431387141/125000000 : ℝ) * u ^5 +
        (634801837/125000000 : ℝ) * u ^4 +
        (-345594489/31250000 : ℝ) * u +
        (509801837/31250000 : ℝ) := by
  have hcert :
      (9801837/125000000 : ℝ) * u ^9 +
        (-431387141/125000000 : ℝ) * u ^5 +
        (634801837/125000000 : ℝ) * u ^4 +
        (-345594489/31250000 : ℝ) * u +
        (509801837/31250000 : ℝ) =
        ((9801837/125000000 : ℝ) * u ^7 +
        (866572930368369/3125000000000000 : ℝ) * u ^6 +
        (229839154736164896673359/312500000000000000000000 : ℝ) * u ^5 +
        (6773301434316424940358502472361/3906250000000000000000000000000 : ℝ) * u ^4 +
        (59588485528920745544865710044049598557/156250000000000000000000000000000000000 : ℝ) * u ^3 +
        (19645784681488731141278180077372984195742013027/19531250000000000000000000000000000000000000000 : ℝ) * u ^2 +
        (4618699762776024020326479745908008493370090047975970931/1953125000000000000000000000000000000000000000000000000 : ℝ) * u ^1 +
        (63695118394979287808637067268153968298338459966121283477698521/12207031250000000000000000000000000000000000000000000000000000 : ℝ) * u ^0) * (u - (88409237/50000000 : ℝ)) ^ 2 +
        ((562297538322052522253389030902938999520238456695516294818746293/4882812500000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (6006274470383818428012428282502060637299358553943540339334176326587951/30517578125000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_negative_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (9801837/62500000 : ℝ) * u ^5 +
        (-431387141/125000000 : ℝ) * u +
        (634801837/125000000 : ℝ) := by
  have hcert :
      (9801837/62500000 : ℝ) * u ^5 +
        (-431387141/125000000 : ℝ) * u +
        (634801837/125000000 : ℝ) =
        ((9801837/62500000 : ℝ) * u ^3 +
        (29405511/62500000 : ℝ) * u ^2 +
        (264649599/250000000 : ℝ) * u ^1 +
        (264649599/125000000 : ℝ) * u ^0) * (u - (3/2 : ℝ)) ^ 2 +
        ((518646857/1000000000 : ℝ) * u + (157360957/500000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (9801837/125000000 : ℝ) * u * X ^ 2 +
      (((9801837/125000000 : ℝ) - 4) * u + ((9801837/125000000 : ℝ) + 5)) * X +
      ((9801837/125000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k3 hu
  have hD := refine_negative_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((9801837/62500000 : ℝ) * u ^5 +
        (-431387141/125000000 : ℝ) * u +
        (634801837/125000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (9801837/125000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (9801837/125000000 : ℝ) * u * X ^ 2 +
      (((9801837/125000000 : ℝ) - 4) * u + ((9801837/125000000 : ℝ) + 5)) * X +
      ((9801837/125000000 : ℝ) + 1) =
      ((9801837/125000000 : ℝ) * u ^9 +
        (-431387141/125000000 : ℝ) * u ^5 +
        (634801837/125000000 : ℝ) * u ^4 +
        (-345594489/31250000 : ℝ) * u +
        (509801837/31250000 : ℝ)) +
        ((9801837/62500000 : ℝ) * u ^5 +
        (-431387141/125000000 : ℝ) * u +
        (634801837/125000000 : ℝ)) * v +
        (9801837/125000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (9801837/125000000 : ℝ) := by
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
  have hdiff : (9801837/125000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (9801837/125000000 : ℝ) * u * X ^ 2 +
      (((9801837/125000000 : ℝ) - 4) * u + ((9801837/125000000 : ℝ) + 5)) * X +
      ((9801837/125000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (9801837/125000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

variable {A : Type} [DecidableEq A]

/-- Ordered sum of three negative exponent-five coefficients with two
positive entries, refined bounds sum `126591173/500000000`. -/
lemma sum_neg_menuCoeff_five_le_tighter_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (126591173/500000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (4536081/50000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (4536081/50000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (8404603/100000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (8404603/100000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (9801837/125000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (9801837/125000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hx_bound : -f x ≤ (4536081/50000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (8404603/100000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (9801837/125000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (4536081/50000000 : ℝ) + 8404603/100000000 + 9801837/125000000 = 126591173/500000000 := by norm_num
  linarith

/-- The five-action exponent-five absolute-coefficient cap `376591173/250000000`. -/
lemma sum_abs_menuCoeff_five_le_tighter {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (376591173/250000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (376591173/250000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ 376591173/250000000 := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ 376591173/250000000 := by norm_num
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
          (∑ a ∈ n, -f a) ≤ 126591173/500000000 := by
        exact sum_neg_menuCoeff_five_le_tighter_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 126591173/500000000 := by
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
      have hcap : 1 + 2 * (126591173/500000000 : ℝ) = 376591173/250000000 := by norm_num
      linarith

/-! ## Packaging the improved cap `376591173/250000000` -/

/-- The canonical finite five-action menu bound with the scalar-dual cap. -/
lemma menuMeanBound_fin_five_five_dual_m9 :
    MenuMeanBound (Fin 5) 5 5 (376591173/250000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighter ht hcard hq

/-- The scalar-dual cap uniformly over all action types. -/
lemma universalMenuBound_five_five_dual_m9 :
    UniversalMenuBound 5 5 (376591173/250000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighter ht hcard hq

/-- Upper bound for the five-action exponent-five sharp constant. -/
lemma sharpMenuConstant_five_five_le_dual_m9 :
    sharpMenuConstant 5 5 ≤ (376591173/250000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_dual_m9

/-- Exact rational bracket using the audited exponent-five lower witness. -/
theorem sharpMenuConstant_five_five_bracket_dual_m9 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (376591173/250000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_dual_m9⟩

/-- The exact bracket has positive width below `1 / 5`. -/
lemma sharpMenuConstant_five_five_bracket_dual_m9_width :
    0 < (376591173/250000000 : ℝ) - 646771187982277 / 488804488366149 ∧
      (376591173/250000000 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

/-- The exact improvement over the preceding audited cap. -/
lemma cap_dual_m9_improvement :
    (1882955971/1250000000 : ℝ) - 376591173/250000000 = 53/625000000 := by
  norm_num

/-- The new cap is strictly below the preceding audited cap. -/
lemma cap_dual_m9_lt_scalarSwarmM9 :
    (376591173/250000000 : ℝ) < 1882955971/1250000000 := by
  norm_num

/-- The sharp constant strictly improves the preceding audited bound. -/
lemma sharpMenuConstant_five_five_lt_scalarSwarmM9 :
    sharpMenuConstant 5 5 < (1882955971/1250000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_dual_m9
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveScalarDualM9
