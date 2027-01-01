import Trial.Rules.RoughCapFiveFiveShrinkFloor

/-!
# Sharper five-action exponent-five cap: `23537 / 15625`

We refine the three ordered negative scalar bounds in
`RoughCapFiveFiveShrinkFloor.lean` from

* one smaller entry: `22681 / 250000`, to `90722 / 1000000`;
* two smaller entries: `84049 / 1000000`, to `84047 / 1000000`;
* three smaller entries: `78427 / 1000000`, to `78415 / 1000000`.

Their sum drops from `633 / 2500` to `253184 / 1000000`, so
`1 + 2 * (253184 / 1000000) = 23537 / 15625 < 1883 / 1250`.
The one-positive and at-most-two-negative branches are unchanged and stay
below the new cap.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveShrinkRefinedM6

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1

set_option maxHeartbeats 1000000 in
lemma refine_negative_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((45361/500000 : ℝ)) * u ^ 9 +
        ((-1863917/500000 : ℝ)) * u ^ 5 +
        ((2545361/500000 : ℝ)) * u ^ 4 +
        ((-954639/250000 : ℝ)) * u +
        (1545361/250000 : ℝ) := by
  have hcert :
      ((45361/500000 : ℝ)) * u ^ 9 +
        ((-1863917/500000 : ℝ)) * u ^ 5 +
        ((2545361/500000 : ℝ)) * u ^ 4 +
        ((-954639/250000 : ℝ)) * u +
        (1545361/250000 : ℝ) =
        (((45361/500000 : ℝ)) * u ^ 7 + ((391988759857/1250000000000 : ℝ)) * u ^ 6 + ((10162156115665140627/12500000000000000000 : ℝ)) * u ^ 5 + ((29272216024432197446141233/15625000000000000000000000 : ℝ)) * u ^ 4 + ((19967312847123738222134972195121/62500000000000000000000000000000 : ℝ)) * u ^ 3 + ((467994450669735382274680743654328022931/781250000000000000000000000000000000000 : ℝ)) * u ^ 2 + ((8721354028364029962233528222111578580688531543/7812500000000000000000000000000000000000000000 : ℝ)) * u + (10104468560705603454440738244203060633346775829214513/4882812500000000000000000000000000000000000000000000 : ℝ)) *
          (u - (8641537 / 5000000 : ℝ)) ^ 2 +
        (((1260312640837558168428612412993286786374429766055238329/195312500000000000000000000000000000000000000000000000000000 : ℝ)) * u +
          (7872423405233105681204136133282724713492696591414701548458703/122070312500000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_negative_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((45361/250000 : ℝ)) * u ^ 5 +
        ((-1863917/500000 : ℝ)) * u +
        (2545361/500000 : ℝ) := by
  have hcert :
      ((45361/250000 : ℝ)) * u ^ 5 +
        ((-1863917/500000 : ℝ)) * u +
        (2545361/500000 : ℝ) =
        (((45361/250000 : ℝ)) * u ^ 3 + ((322924959/625000000 : ℝ)) * u ^ 2 + ((6896708349363/6250000000000 : ℝ)) * u + (16365888913038399/7812500000000000 : ℝ)) *
          (u - (7119 / 5000 : ℝ)) ^ 2 +
        (((13950671920362481/31250000000000000000 : ℝ)) * u +
          (164855755604098939497761/195312500000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_negative_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((84047/1000000 : ℝ)) * u ^ 9 +
        ((-715953/200000 : ℝ)) * u ^ 5 +
        ((5084047/1000000 : ℝ)) * u ^ 4 +
        ((-3747859/500000 : ℝ)) * u +
        (11252141/1000000 : ℝ) := by
  have hcert :
      ((84047/1000000 : ℝ)) * u ^ 9 +
        ((-715953/200000 : ℝ)) * u ^ 5 +
        ((5084047/1000000 : ℝ)) * u ^ 4 +
        ((-3747859/500000 : ℝ)) * u +
        (11252141/1000000 : ℝ) =
        (((84047/1000000 : ℝ)) * u ^ 7 + ((146956263547/500000000000 : ℝ)) * u ^ 6 + ((770859521304579141/1000000000000000000 : ℝ)) * u ^ 5 + ((449282881286859310872547/250000000000000000000000 : ℝ)) * u ^ 4 + ((69618567212954791919959302047/200000000000000000000000000000 : ℝ)) * u ^ 3 + ((403518830265255999880522278765444641/500000000000000000000000000000000000 : ℝ)) * u ^ 2 + ((1758003489401614379109883864868537013877329/1000000000000000000000000000000000000000000 : ℝ)) * u + (460052649092659296149196935372357405328789090547/125000000000000000000000000000000000000000000000 : ℝ)) *
          (u - (1748501 / 1000000 : ℝ)) ^ 2 +
        (((56000637724796517741046377020660173137482494680423/1000000000000000000000000000000000000000000000000000000 : ℝ)) * u +
          (19019638432978685800040601923540685178770968952087300453/125000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_negative_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((84047/500000 : ℝ)) * u ^ 5 +
        ((-715953/200000 : ℝ)) * u +
        (5084047/1000000 : ℝ) := by
  have hcert :
      ((84047/500000 : ℝ)) * u ^ 5 +
        ((-715953/200000 : ℝ)) * u +
        (5084047/1000000 : ℝ) =
        (((84047/500000 : ℝ)) * u ^ 3 + ((603709601/1250000000 : ℝ)) * u ^ 2 + ((13009338191949/12500000000000 : ℝ)) * u + (31148692077589889/15625000000000000 : ℝ)) *
          (u - (7183 / 5000 : ℝ)) ^ 2 +
        (((5742693328172687/62500000000000000000 : ℝ)) * u +
          (378823859921323735589279/390625000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_negative_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((15683/200000 : ℝ)) * u ^ 9 +
        ((-690219/200000 : ℝ)) * u ^ 5 +
        ((1015683/200000 : ℝ)) * u ^ 4 +
        ((-552951/50000 : ℝ)) * u +
        (815683/50000 : ℝ) := by
  have hcert :
      ((15683/200000 : ℝ)) * u ^ 9 +
        ((-690219/200000 : ℝ)) * u ^ 5 +
        ((1015683/200000 : ℝ)) * u ^ 4 +
        ((-552951/50000 : ℝ)) * u +
        (815683/50000 : ℝ) =
        (((15683/200000 : ℝ)) * u ^ 7 + ((55460780929/200000000000 : ℝ)) * u ^ 6 + ((588388360885263681/800000000000000000 : ℝ)) * u ^ 5 + ((693584943021764575577401/400000000000000000000000 : ℝ)) * u ^ 4 + ((244067329859276439782624532563/640000000000000000000000000000 : ℝ)) * u ^ 3 + ((3218724450088621225257004319544265107/3200000000000000000000000000000000000 : ℝ)) * u ^ 2 + ((30268948933207060867364916321778537302033629/12800000000000000000000000000000000000000000 : ℝ)) * u + (16697265796712414803090236225490530501290221478761/3200000000000000000000000000000000000000000000000 : ℝ)) *
          (u - (3536363 / 2000000 : ℝ)) ^ 2 +
        (((326816779044868961256865287320236207723493661176187/51200000000000000000000000000000000000000000000000000000 : ℝ)) * u +
          (1125000718524953494929717708853890169305146976209110645791/12800000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 1000000 in
lemma refine_negative_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ((15683/100000 : ℝ)) * u ^ 5 +
        ((-690219/200000 : ℝ)) * u +
        (1015683/200000 : ℝ) := by
  have hcert :
      ((15683/100000 : ℝ)) * u ^ 5 +
        ((-690219/200000 : ℝ)) * u +
        (1015683/200000 : ℝ) =
        (((15683/100000 : ℝ)) * u ^ 3 + ((45433651/100000000 : ℝ)) * u ^ 2 + ((394863860841/400000000000 : ℝ)) * u + (381306868285459/200000000000000 : ℝ)) *
          (u - (2897 / 2000 : ℝ)) ^ 2 +
        (((295597422974723/320000000000000000 : ℝ)) * u +
          (862572545465642227469/800000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (45361 / 500000 : ℝ) * u * X ^ 2 +
      (((45361 / 500000 : ℝ) - 4) * u + ((45361 / 500000 : ℝ) + 5)) * X +
      ((45361 / 500000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k1 hu
  have hD := refine_negative_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ (((45361/250000 : ℝ)) * u ^ 5 +
        ((-1863917/500000 : ℝ)) * u +
        (2545361/500000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (45361 / 500000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (45361 / 500000 : ℝ) * u * X ^ 2 +
      (((45361 / 500000 : ℝ) - 4) * u + ((45361 / 500000 : ℝ) + 5)) * X +
      ((45361 / 500000 : ℝ) + 1) =
      (((45361/500000 : ℝ)) * u ^ 9 +
        ((-1863917/500000 : ℝ)) * u ^ 5 +
        ((2545361/500000 : ℝ)) * u ^ 4 +
        ((-954639/250000 : ℝ)) * u +
        (1545361/250000 : ℝ)) +
        (((45361/250000 : ℝ)) * u ^ 5 +
        ((-1863917/500000 : ℝ)) * u +
        (2545361/500000 : ℝ)) * v +
        (45361 / 500000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (45361 / 500000 : ℝ) := by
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
  have hdiff : (45361 / 500000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (45361 / 500000 : ℝ) * u * X ^ 2 +
        (((45361 / 500000 : ℝ) - 4) * u + ((45361 / 500000 : ℝ) + 5)) * X +
        ((45361 / 500000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (45361 / 500000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

lemma refine_negative_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (84047 / 1000000 : ℝ) * u * X ^ 2 +
      (((84047 / 1000000 : ℝ) - 4) * u + ((84047 / 1000000 : ℝ) + 5)) * X +
      ((84047 / 1000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k2 hu
  have hD := refine_negative_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ (((84047/500000 : ℝ)) * u ^ 5 +
        ((-715953/200000 : ℝ)) * u +
        (5084047/1000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (84047 / 1000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (84047 / 1000000 : ℝ) * u * X ^ 2 +
      (((84047 / 1000000 : ℝ) - 4) * u + ((84047 / 1000000 : ℝ) + 5)) * X +
      ((84047 / 1000000 : ℝ) + 1) =
      (((84047/1000000 : ℝ)) * u ^ 9 +
        ((-715953/200000 : ℝ)) * u ^ 5 +
        ((5084047/1000000 : ℝ)) * u ^ 4 +
        ((-3747859/500000 : ℝ)) * u +
        (11252141/1000000 : ℝ)) +
        (((84047/500000 : ℝ)) * u ^ 5 +
        ((-715953/200000 : ℝ)) * u +
        (5084047/1000000 : ℝ)) * v +
        (84047 / 1000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (84047 / 1000000 : ℝ) := by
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
  have hdiff : (84047 / 1000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (84047 / 1000000 : ℝ) * u * X ^ 2 +
        (((84047 / 1000000 : ℝ) - 4) * u + ((84047 / 1000000 : ℝ) + 5)) * X +
        ((84047 / 1000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (84047 / 1000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

lemma refine_negative_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (15683 / 200000 : ℝ) * u * X ^ 2 +
      (((15683 / 200000 : ℝ) - 4) * u + ((15683 / 200000 : ℝ) + 5)) * X +
      ((15683 / 200000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k3 hu
  have hD := refine_negative_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ (((15683/100000 : ℝ)) * u ^ 5 +
        ((-690219/200000 : ℝ)) * u +
        (1015683/200000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (15683 / 200000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (15683 / 200000 : ℝ) * u * X ^ 2 +
      (((15683 / 200000 : ℝ) - 4) * u + ((15683 / 200000 : ℝ) + 5)) * X +
      ((15683 / 200000 : ℝ) + 1) =
      (((15683/200000 : ℝ)) * u ^ 9 +
        ((-690219/200000 : ℝ)) * u ^ 5 +
        ((1015683/200000 : ℝ)) * u ^ 4 +
        ((-552951/50000 : ℝ)) * u +
        (815683/50000 : ℝ)) +
        (((15683/100000 : ℝ)) * u ^ 5 +
        ((-690219/200000 : ℝ)) * u +
        (1015683/200000 : ℝ)) * v +
        (15683 / 200000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (15683 / 200000 : ℝ) := by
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
  have hdiff : (15683 / 200000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (15683 / 200000 : ℝ) * u * X ^ 2 +
        (((15683 / 200000 : ℝ) - 4) * u + ((15683 / 200000 : ℝ) + 5)) * X +
        ((15683 / 200000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (15683 / 200000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

variable {A : Type} [DecidableEq A]

/-- Ordered sum of three negative exponent-five coefficients with two
positive entries, refined bounds sum `253184 / 1000000`. -/
lemma sum_neg_menuCoeff_five_le_refined_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (253184 / 1000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (45361/500000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (45361/500000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (84047/1000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (84047/1000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (15683/200000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (15683/200000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hx_bound : -f x ≤ (45361/500000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (84047/1000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (15683/200000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (45361/500000 : ℝ) + 84047/1000000 + 15683/200000 = 253184 / 1000000 := by norm_num
  linarith

/-- The five-action exponent-five absolute-coefficient cap `23537 / 15625`. -/
lemma sum_abs_menuCoeff_five_le_m6 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (23537 / 15625 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (23537 / 15625 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ 23537 / 15625 := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ 23537 / 15625 := by norm_num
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
          (∑ a ∈ n, -f a) ≤ 253184 / 1000000 := by
        exact sum_neg_menuCoeff_five_le_refined_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 253184 / 1000000 := by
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
      have hcap : 1 + 2 * (253184 / 1000000 : ℝ) = 23537 / 15625 := by norm_num
      linarith

/-! ## Packaging the improved cap `23537 / 15625` -/

/-- The canonical finite five-action menu bound with cap `23537 / 15625`. -/
lemma menuMeanBound_fin_five_five_m6 :
    MenuMeanBound (Fin 5) 5 5 (23537 / 15625 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_m6 ht hcard hq

/-- The same cap uniformly over all action types. -/
lemma universalMenuBound_five_five_m6 :
    UniversalMenuBound 5 5 (23537 / 15625 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_m6 ht hcard hq

/-- Upper bound for the five-action exponent-five sharp constant. -/
lemma sharpMenuConstant_five_five_le_m6 :
    sharpMenuConstant 5 5 ≤ (23537 / 15625 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_m6

/-- The new cap strictly improves the audited `1883 / 1250` cap. -/
lemma sharpMenuConstant_five_five_lt_1883_1250 :
    sharpMenuConstant 5 5 < 1883 / 1250 := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_m6
  norm_num

/-- Exact rational bracket using the audited exponent-five lower witness. -/
theorem sharpMenuConstant_five_five_bracket_m6 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (23537 / 15625 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_m6⟩

/-- The cap `23537 / 15625` is strictly below `1883 / 1250`. -/
lemma cap_m6_lt_1883_1250 : (23537 / 15625 : ℝ) < 1883 / 1250 := by
  norm_num

/-- The exact bracket has width below `1 / 5`. -/
lemma sharpMenuConstant_five_five_bracket_m6_width :
    0 < (23537 / 15625 : ℝ) - 646771187982277 / 488804488366149 ∧
      (23537 / 15625 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

end SafeAgents.Rough.Cap4.FiveFiveShrinkRefinedM6
