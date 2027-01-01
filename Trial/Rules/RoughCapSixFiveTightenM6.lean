import Trial.Rules.RoughCapSixFiveK2TightenM20M9

/-!
# Six-action exponent-five tightening M6

The ordered scalar bounds `k = 1`, `k = 3`, and `k = 4` are tightened to
`4536080921 / 50000000000`, `3920734739 / 50000000000`, and
`7359801453 / 100000000000` using exact square-plus-linear certificates.
Keeping the audited `k = 2` bound `84046028124399 / 1000000000000000`,
the four-negative sum drops to `326780355854399 / 1000000000000000` and
the absolute-coefficient cap becomes `826780355854399 / 500000000000000`,
strictly below M20M9 by `3 / 50000000000`.
-/

namespace SafeAgents.Rough.Cap4.SixFiveTightenM6

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

noncomputable def sixFiveTightenM6NegativeSum : ℝ := 326780355854399 / 1000000000000000

noncomputable def sixFiveTightenM6AbsCap : ℝ := 826780355854399 / 500000000000000

lemma sixFiveTightenM6AbsCap_eq :
    sixFiveTightenM6AbsCap = 1 + 2 * sixFiveTightenM6NegativeSum := by
  norm_num [sixFiveTightenM6AbsCap, sixFiveTightenM6NegativeSum]

variable {A : Type} [DecidableEq A]

set_option maxHeartbeats 8000000 in
lemma tightenM6_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (154536080921 / 25000000000 : ℝ) + (-95463919079 / 25000000000 : ℝ) * u + (254536080921 / 50000000000 : ℝ) * u ^ 4 + (-186391757237 / 50000000000 : ℝ) * u ^ 5 + (4536080921 / 50000000000 : ℝ) * u ^ 9 := by
  have hcert :
      (154536080921 / 25000000000 : ℝ) + (-95463919079 / 25000000000 : ℝ) * u + (254536080921 / 50000000000 : ℝ) * u ^ 4 + (-186391757237 / 50000000000 : ℝ) * u ^ 5 + (4536080921 / 50000000000 : ℝ) * u ^ 9 =
        ((17027194039223948317949073540616794504085060369141 / 8228048558901837014061605560190515073024000000000 : ℝ) + (598361688398539938798913188109220452886117803 / 535997795497452072130077426091663360000000000 : ℝ) * u + (1307288947420590177681641768638520738383 / 2182273496576145666256039654400000000000 : ℝ) * u ^ 2 + (2270923459115905980849437311765133 / 7107965971298574240780800000000000 : ℝ) * u ^ 3 + (43372829180125186808303329 / 23151626195527865600000000 : ℝ) * u ^ 4 + (613046410302878036763 / 754080418592000000000 : ℝ) * u ^ 5 + (962778639401329 / 3070180000000000 : ℝ) * u ^ 6 + (4536080921 / 50000000000 : ℝ) * u ^ 7) * (u - (1061245 / 614036 : ℝ)) ^ 2 +
        ((42429013734563474926624709408014118158197813027103659 / 77557628768649995292516686386300728219175292090777600000000000 : ℝ) + (525824574285624447494121604945031141813192520577 / 1010463604982769678553266406351428622675872972800000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma tightenM6_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (254536080921 / 50000000000 : ℝ) + (-186391757237 / 50000000000 : ℝ) * u + (4536080921 / 25000000000 : ℝ) * u ^ 5 := by
  have hcert :
      (254536080921 / 50000000000 : ℝ) + (-186391757237 / 50000000000 : ℝ) * u + (4536080921 / 25000000000 : ℝ) * u ^ 5 =
        ((4536080921 / 2143750000 : ℝ) + (13608242763 / 12250000000 : ℝ) * u + (4536080921 / 8750000000 : ℝ) * u ^ 2 + (4536080921 / 25000000000 : ℝ) * u ^ 3) * (u - (10 / 7 : ℝ)) ^ 2 +
        ((649123175239247 / 840350000000000 : ℝ) + (6081482973963 / 120050000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

lemma tightenM6_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (4536080921 / 50000000000 : ℝ) * u * X ^ 2 +
      (((4536080921 / 50000000000 : ℝ) - 4) * u + ((4536080921 / 50000000000 : ℝ) + 5)) * X +
      ((4536080921 / 50000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tightenM6_boundary_poly_nonneg_k1 hu
  have hD := tightenM6_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((254536080921 / 50000000000 : ℝ) + (-186391757237 / 50000000000 : ℝ) * u + (4536080921 / 25000000000 : ℝ) * u ^ 5) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (4536080921 / 50000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (4536080921 / 50000000000 : ℝ) * u * X ^ 2 +
      (((4536080921 / 50000000000 : ℝ) - 4) * u + ((4536080921 / 50000000000 : ℝ) + 5)) * X +
      ((4536080921 / 50000000000 : ℝ) + 1) =
      ((154536080921 / 25000000000 : ℝ) + (-95463919079 / 25000000000 : ℝ) * u + (254536080921 / 50000000000 : ℝ) * u ^ 4 + (-186391757237 / 50000000000 : ℝ) * u ^ 5 + (4536080921 / 50000000000 : ℝ) * u ^ 9) +
        ((254536080921 / 50000000000 : ℝ) + (-186391757237 / 50000000000 : ℝ) * u + (4536080921 / 25000000000 : ℝ) * u ^ 5) * v +
        (4536080921 / 50000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tightenM6_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((4536080921 / 50000000000 : ℝ)) := by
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
  have hpoly := tightenM6_cleared_poly_nonneg_k1 hu hX
  have hdiff : ((4536080921 / 50000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (4536080921 / 50000000000 : ℝ) * u * X ^ 2 +
        (((4536080921 / 50000000000 : ℝ) - 4) * u + ((4536080921 / 50000000000 : ℝ) + 5)) * X +
        ((4536080921 / 50000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ ((4536080921 / 50000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 8000000 in
lemma tightenM6_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (203920734739 / 12500000000 : ℝ) + (-138237795783 / 12500000000 : ℝ) * u + (253920734739 / 50000000000 : ℝ) * u ^ 4 + (-172554856827 / 50000000000 : ℝ) * u ^ 5 + (3920734739 / 50000000000 : ℝ) * u ^ 9 := by
  have hcert :
      (203920734739 / 12500000000 : ℝ) + (-138237795783 / 12500000000 : ℝ) * u + (253920734739 / 50000000000 : ℝ) * u ^ 4 + (-172554856827 / 50000000000 : ℝ) * u ^ 5 + (3920734739 / 50000000000 : ℝ) * u ^ 9 =
        ((414645636254594283064973259570659875932398786174367 / 79465936755309706974574182473782746013600000000000 : ℝ) + (2804625229758565334602217495200478323757183637 / 1186001227631640360349299212706588800000000000 : ℝ) * u + (1112778291863071531102509075152930784777 / 1106290765402835273241689034400000000000 : ℝ) * u ^ 2 + (1574185080599658929787171291666543 / 4127750390476712970048800000000000 : ℝ) * u ^ 3 + (3338166167828990074050781923 / 1925163327187819700000000000 : ℝ) * u ^ 4 + (10566124146820002070233 / 14366193633800000000000 : ℝ) * u ^ 5 + (3716044940481027 / 13400650000000000 : ℝ) * u ^ 6 + (3920734739 / 50000000000 : ℝ) * u ^ 7) * (u - (947793 / 536026 : ℝ)) ^ 2 +
        ((5938012095866208664995880356267857650610614418914049 / 22832460694361674813709421574413944423697252964393600000000000 : ℝ) + (725734477919314201388507479815464433720695406651 / 340766465721613127926024805877534961717487628800000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma tightenM6_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (253920734739 / 50000000000 : ℝ) + (-172554856827 / 50000000000 : ℝ) * u + (3920734739 / 25000000000 : ℝ) * u ^ 5 := by
  have hcert :
      (253920734739 / 50000000000 : ℝ) + (-172554856827 / 50000000000 : ℝ) * u + (3920734739 / 25000000000 : ℝ) * u ^ 5 =
        ((105859837953 / 50000000000 : ℝ) + (105859837953 / 100000000000 : ℝ) * u + (11762204217 / 25000000000 : ℝ) * u ^ 2 + (3920734739 / 25000000000 : ℝ) * u ^ 3) * (u - (3 / 2 : ℝ)) ^ 2 +
        ((62944397379 / 200000000000 : ℝ) + (207458714679 / 400000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

lemma tightenM6_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (3920734739 / 50000000000 : ℝ) * u * X ^ 2 +
      (((3920734739 / 50000000000 : ℝ) - 4) * u + ((3920734739 / 50000000000 : ℝ) + 5)) * X +
      ((3920734739 / 50000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tightenM6_boundary_poly_nonneg_k3 hu
  have hD := tightenM6_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((253920734739 / 50000000000 : ℝ) + (-172554856827 / 50000000000 : ℝ) * u + (3920734739 / 25000000000 : ℝ) * u ^ 5) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (3920734739 / 50000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (3920734739 / 50000000000 : ℝ) * u * X ^ 2 +
      (((3920734739 / 50000000000 : ℝ) - 4) * u + ((3920734739 / 50000000000 : ℝ) + 5)) * X +
      ((3920734739 / 50000000000 : ℝ) + 1) =
      ((203920734739 / 12500000000 : ℝ) + (-138237795783 / 12500000000 : ℝ) * u + (253920734739 / 50000000000 : ℝ) * u ^ 4 + (-172554856827 / 50000000000 : ℝ) * u ^ 5 + (3920734739 / 50000000000 : ℝ) * u ^ 9) +
        ((253920734739 / 50000000000 : ℝ) + (-172554856827 / 50000000000 : ℝ) * u + (3920734739 / 25000000000 : ℝ) * u ^ 5) * v +
        (3920734739 / 50000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tightenM6_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((3920734739 / 50000000000 : ℝ)) := by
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
  have hpoly := tightenM6_cleared_poly_nonneg_k3 hu hX
  have hdiff : ((3920734739 / 50000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (3920734739 / 50000000000 : ℝ) * u * X ^ 2 +
        (((3920734739 / 50000000000 : ℝ) - 4) * u + ((3920734739 / 50000000000 : ℝ) + 5)) * X +
        ((3920734739 / 50000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ ((3920734739 / 50000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 8000000 in
lemma tightenM6_boundary_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (427359801453 / 20000000000 : ℝ) + (-72640198547 / 5000000000 : ℝ) * u + (507359801453 / 100000000000 : ℝ) * u ^ 4 + (-333761786923 / 100000000000 : ℝ) * u ^ 5 + (7359801453 / 100000000000 : ℝ) * u ^ 9 := by
  have hcert :
      (427359801453 / 20000000000 : ℝ) + (-72640198547 / 5000000000 : ℝ) * u + (507359801453 / 100000000000 : ℝ) * u ^ 4 + (-333761786923 / 100000000000 : ℝ) * u ^ 5 + (7359801453 / 100000000000 : ℝ) * u ^ 9 =
        ((1010031517743266368387009657795801730235962819 / 150964600085912207768576821595703125000000000 : ℝ) + (1656209888267969767567567738555515373781 / 563595161972344537327621972656250000000 : ℝ) * u + (160764126270321766918315598593525157 / 134660234324759390685312500000000000 : ℝ) * u ^ 2 + (167285654696214229437816014353 / 402180943253220012500000000000 : ℝ) * u ^ 3 + (1576796085158365593084609 / 938412191194140625000000 : ℝ) * u ^ 4 + (79054569170832374271 / 112107780625000000000 : ℝ) * u ^ 5 + (440388439543161 / 1674125000000000 : ℝ) * u ^ 6 + (7359801453 / 100000000000 : ℝ) * u ^ 7) * (u - (119674 / 66965 : ℝ)) ^ 2 +
        ((6677049102108480576156871193275189188166734949 / 2707889002971568310644644973425735740820312500000000000 : ℝ) + (388770691514219154816039041121137654413 / 10109344444753110993222746858156259765625000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma tightenM6_deriv_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (507359801453 / 100000000000 : ℝ) + (-333761786923 / 100000000000 : ℝ) * u + (7359801453 / 50000000000 : ℝ) * u ^ 5 := by
  have hcert :
      (507359801453 / 100000000000 : ℝ) + (-333761786923 / 100000000000 : ℝ) * u + (7359801453 / 50000000000 : ℝ) * u ^ 5 =
        ((198714639231 / 100000000000 : ℝ) + (198714639231 / 200000000000 : ℝ) * u + (22079404359 / 50000000000 : ℝ) * u ^ 2 + (7359801453 / 50000000000 : ℝ) * u ^ 3) * (u - (3 / 2 : ℝ)) ^ 2 +
        ((241007452733 / 400000000000 : ℝ) + (310625293081 / 800000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

lemma tightenM6_cleared_poly_nonneg_k4 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 4 ≤ X) :
    0 ≤ (7359801453 / 100000000000 : ℝ) * u * X ^ 2 +
      (((7359801453 / 100000000000 : ℝ) - 4) * u + ((7359801453 / 100000000000 : ℝ) + 5)) * X +
      ((7359801453 / 100000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tightenM6_boundary_poly_nonneg_k4 hu
  have hD := tightenM6_deriv_poly_nonneg_k4 hu
  have hprod : 0 ≤ ((507359801453 / 100000000000 : ℝ) + (-333761786923 / 100000000000 : ℝ) * u + (7359801453 / 50000000000 : ℝ) * u ^ 5) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (7359801453 / 100000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (7359801453 / 100000000000 : ℝ) * u * X ^ 2 +
      (((7359801453 / 100000000000 : ℝ) - 4) * u + ((7359801453 / 100000000000 : ℝ) + 5)) * X +
      ((7359801453 / 100000000000 : ℝ) + 1) =
      ((427359801453 / 20000000000 : ℝ) + (-72640198547 / 5000000000 : ℝ) * u + (507359801453 / 100000000000 : ℝ) * u ^ 4 + (-333761786923 / 100000000000 : ℝ) * u ^ 5 + (7359801453 / 100000000000 : ℝ) * u ^ 9) +
        ((507359801453 / 100000000000 : ℝ) + (-333761786923 / 100000000000 : ℝ) * u + (7359801453 / 50000000000 : ℝ) * u ^ 5) * v +
        (7359801453 / 100000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tightenM6_negative_five_k4_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 4 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((7359801453 / 100000000000 : ℝ)) := by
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
  have hpoly := tightenM6_cleared_poly_nonneg_k4 hu hX
  have hdiff : ((7359801453 / 100000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (7359801453 / 100000000000 : ℝ) * u * X ^ 2 +
        (((7359801453 / 100000000000 : ℝ) - 4) * u + ((7359801453 / 100000000000 : ℝ) + 5)) * X +
        ((7359801453 / 100000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ ((7359801453 / 100000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith


lemma tightenM6_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (84046028124399 / 1000000000000000 : ℝ) := by
  refine SafeAgents.Rough.Cap4.SixFiveK2TightenM20M9.k2TightenM20M9_negative_five_k2_le
    hu hY0 ?_ hY
  simpa using hX


set_option maxHeartbeats 4000000 in
lemma sum_neg_menuCoeff_five_le_tightenM6_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 326780355854399 / 1000000000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 326780355854399 / 1000000000000000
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
  have hbound3 : -f a3 ≤ 7359801453 / 100000000000 := by
    rw [hf a3 ha3t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha3t (r := t.erase a3) (k := 4) (C := 7359801453 / 100000000000)
      (by intro d hd; exact hd) (by rw [ha3card]) hsmall3 ?_
    intro u X Y hu hY0 hX hY
    exact tightenM6_negative_five_k4_le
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
  have hbound2 : -f a2 ≤ 3920734739 / 50000000000 := by
    rw [hf a2 ha2t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha2t (r := (t.erase a3).erase a2) (k := 3)
      (C := 3920734739 / 50000000000) hr2 (by rw [hr2card]) hr2q ?_
    intro u X Y hu hY0 hX hY
    exact tightenM6_negative_five_k3_le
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
  have hbound1 : -f a1 ≤ 84046028124399 / 1000000000000000 := by
    rw [hf a1 ha1t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha1t (r := ((t.erase a3).erase a2).erase a1) (k := 2)
      (C := 84046028124399 / 1000000000000000) hr1 (by rw [hr1card]) hr1q ?_
    intro u X Y hu hY0 hX hY
    exact tightenM6_negative_five_k2_le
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
  have hbound0 : -f a0 ≤ 4536080921 / 50000000000 := by
    rw [hf a0 ha0t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha0t (r := p) (k := 1) (C := 4536080921 / 50000000000)
      hr0 (by rw [hp2']) hr0q ?_
    intro u X Y hu hY0 hX hY
    exact tightenM6_negative_five_k1_le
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
  have hconst : (4536080921 / 50000000000 : ℝ) + 84046028124399 / 1000000000000000 +
      3920734739 / 50000000000 + 7359801453 / 100000000000 = 326780355854399 / 1000000000000000 := by
    norm_num
  linarith [hbound0, hbound1, hbound2, hbound3]



lemma sum_abs_menuCoeff_five_le_tightenM6 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ sixFiveTightenM6AbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixFiveTightenM6AbsCap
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
        sixFiveTightenM6AbsCap := by
      norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap,
        sixFiveTightenM6AbsCap]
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
      have hcap : (1 : ℝ) ≤ sixFiveTightenM6AbsCap := by
        norm_num [sixFiveTightenM6AbsCap]
      linarith
    · by_cases hn1 : n.card = 1
      · obtain ⟨x, hnx⟩ := Finset.card_eq_one.1 hn1
        have hx : x ∈ n := by rw [hnx]; simp
        obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
        have hneg_sum := SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_one
          ht hq hf hn1 hn_mem hp_mem hx hb hc hbc
        rw [habs]
        have hcap : 1 + 2 * (453609/5000000 : ℝ) ≤ sixFiveTightenM6AbsCap := by
          norm_num [sixFiveTightenM6AbsCap]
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
          have hcap : 1 + 2 * (873843/5000000 : ℝ) ≤ sixFiveTightenM6AbsCap := by
            norm_num [sixFiveTightenM6AbsCap]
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
            have hcap : 1 + 2 * (506367/2000000 : ℝ) ≤ sixFiveTightenM6AbsCap := by
              norm_num [sixFiveTightenM6AbsCap]
            linarith
          · have hn4 : n.card = 4 := by omega
            have hp2eq : p.card = 2 := by omega
            have hneg_sum := sum_neg_menuCoeff_five_le_tightenM6_of_four_neg_two_pos
              ht hcard hq hf (by simpa [n] using hn4) (by simpa [p] using hp2eq)
            rw [habs]
            have hcap : 1 + 2 * (326780355854399 / 1000000000000000 : ℝ) = sixFiveTightenM6AbsCap := by
              norm_num [sixFiveTightenM6AbsCap]
            linarith







/-- The canonical finite six-action menu bound with the tightened cap. -/
lemma menuMeanBound_fin_six_five_tightenM6 :
    MenuMeanBound (Fin 6) 6 5 (826780355854399 / 500000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tightenM6 ht hcard hq

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_six_five_tightenM6 :
    UniversalMenuBound 6 5 (826780355854399 / 500000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tightenM6 ht hcard hq

lemma sharpMenuConstant_six_five_le_tightenM6 :
    sharpMenuConstant 6 5 ≤ (826780355854399 / 500000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_five_tightenM6

lemma sixFiveTightenM6AbsCap_lt_M20M9 :
    (826780355854399 / 500000000000000 : ℝ) < 826780355884399 / 500000000000000 := by
  norm_num

lemma sixFiveTightenM6_gap_M20M9 :
    (826780355884399 / 500000000000000 : ℝ) - 826780355854399 / 500000000000000 =
      3 / 50000000000 := by
  norm_num

lemma sharpMenuConstant_six_five_lt_M20M9_cap :
    sharpMenuConstant 6 5 < (826780355884399 / 500000000000000 : ℝ) :=
  sharpMenuConstant_six_five_le_tightenM6.trans_lt (by norm_num)

/-- Exact rational bracket using the audited symmetric six-action witness. -/
theorem sharpMenuConstant_six_five_bracket_tightenM6 :
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (826780355854399 / 500000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_five_le_tightenM6⟩

lemma sharpMenuConstant_six_five_bracket_tightenM6_width :
    0 < (826780355854399 / 500000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ∧
      (826780355854399 / 500000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue < 1 / 8 := by
  constructor <;> norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

lemma sharpMenuConstant_six_five_bracket_tightenM6_width_eq :
    (826780355854399 / 500000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue =
      38908336498868023 / 388500000000000000 := by
  norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

end SafeAgents.Rough.Cap4.SixFiveTightenM6
