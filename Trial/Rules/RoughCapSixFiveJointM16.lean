import Trial.Rules.RoughCapSixFiveRefinedM4

/-!
# Joint six-action exponent-five certificate

This file combines the audited refined `k = 1`, `k = 3`, and `k = 4`
scalar bounds with a new exact `k = 2` square-plus-linear certificate.
The new scalar constant is `84046028127 / 1000000000000`, with boundary
root parameter `238523 / 136415` and derivative parameter `36 / 25`.
The resulting four-negative sum is `326780355887 / 1000000000000` and
the absolute-coefficient cap is `826780355887 / 500000000000`, strictly
below the audited cap `82678035589 / 50000000000`.
-/

namespace SafeAgents.Rough.Cap4.SixFiveJointM16

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

/-- Refined ordered four-negative sum. -/
noncomputable def sixFiveJointM16NegativeSum : ℝ := 326780355887 / 1000000000000

/-- Refined six-action exponent-five absolute-coefficient cap. -/
noncomputable def sixFiveJointM16AbsCap : ℝ := 826780355887 / 500000000000

lemma sixFiveJointM16AbsCap_eq :
    sixFiveJointM16AbsCap = 1 + 2 * sixFiveJointM16NegativeSum := by
  norm_num [sixFiveJointM16AbsCap, sixFiveJointM16NegativeSum]

variable {A : Type} [DecidableEq A]

set_option maxHeartbeats 4000000 in
lemma joint_m16_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (9072161843/100000000000 : ℝ) * u ^ 9 + (-372783514471/100000000000 : ℝ) * u ^ 5 + (509072161843/100000000000 : ℝ) * u ^ 4 + (-190927838157/50000000000 : ℝ) * u + (309072161843/50000000000 : ℝ) := by
  have hcert :
      (9072161843/100000000000 : ℝ) * u ^ 9 + (-372783514471/100000000000 : ℝ) * u ^ 5 + (509072161843/100000000000 : ℝ) * u ^ 4 + (-190927838157/50000000000 : ℝ) * u + (309072161843/50000000000 : ℝ) =
        ((40761699574502698307725801602394093859330055897/19697270303887111436484196809029427200000000000 : ℝ) + (1186385814759356338571689713844132708463149/1062735455711624885294137786777600000000000 : ℝ) * u + (429355192231505139873632793408588551/716727896430727080103413760000000000 : ℝ) * u ^ 2 + (15443317595904047450590685018319/48337417817497577497600000000000 : ℝ) * u ^ 3 + (152682352812108357011578409/81499058879214400000000000 : ℝ) * u ^ 4 + (1787382138302337292881/2198577217600000000000 : ℝ) * u ^ 5 + (2324895699020081/7413800000000000 : ℝ) * u ^ 6 + (9072161843/100000000000 : ℝ) * u ^ 7) * (u - (256267/148276 : ℝ)) ^ 2 +
        ((1036188915447454667225990265239449738750670574959/433059697390352319265265645467667166098977587200000000000 : ℝ) + (14006696446795911816061025719472271099822059/23365059612633322682849046128445178780057600000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma joint_m16_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (9072161843/50000000000 : ℝ) * u ^ 5 + (-372783514471/100000000000 : ℝ) * u + (509072161843/100000000000 : ℝ) := by
  have hcert :
      (9072161843/50000000000 : ℝ) * u ^ 5 + (-372783514471/100000000000 : ℝ) * u + (509072161843/100000000000 : ℝ) =
        ((6395592862297867/3051757812500000 : ℝ) + (215581781875209/195312500000000 : ℝ) * u + (807422404027/1562500000000 : ℝ) * u ^ 2 + (9072161843/50000000000 : ℝ) * u ^ 3) * (u - (178/125 : ℝ)) ^ 2 +
        ((2566819758367476930583/3051757812500000000000 : ℝ) + (12328429295028341/4882812500000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

lemma joint_m16_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (9072161843/100000000000 : ℝ) * u * X ^ 2 +
      (((9072161843/100000000000 : ℝ) - 4) * u + ((9072161843/100000000000 : ℝ) + 5)) * X +
      ((9072161843/100000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := joint_m16_boundary_poly_nonneg_k1 hu
  have hD := joint_m16_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((9072161843/50000000000 : ℝ) * u ^ 5 + (-372783514471/100000000000 : ℝ) * u + (509072161843/100000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (9072161843/100000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (9072161843/100000000000 : ℝ) * u * X ^ 2 +
      (((9072161843/100000000000 : ℝ) - 4) * u + ((9072161843/100000000000 : ℝ) + 5)) * X +
      ((9072161843/100000000000 : ℝ) + 1) =
      ((9072161843/100000000000 : ℝ) * u ^ 9 + (-372783514471/100000000000 : ℝ) * u ^ 5 + (509072161843/100000000000 : ℝ) * u ^ 4 + (-190927838157/50000000000 : ℝ) * u + (309072161843/50000000000 : ℝ)) +
        ((9072161843/50000000000 : ℝ) * u ^ 5 + (-372783514471/100000000000 : ℝ) * u + (509072161843/100000000000 : ℝ)) * v +
        (9072161843/100000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma joint_m16_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((9072161843/100000000000 : ℝ)) := by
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
  have hpoly := joint_m16_cleared_poly_nonneg_k1 hu hX
  have hdiff : ((9072161843/100000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (9072161843/100000000000 : ℝ) * u * X ^ 2 +
        (((9072161843/100000000000 : ℝ) - 4) * u + ((9072161843/100000000000 : ℝ) + 5)) * X +
        ((9072161843/100000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ ((9072161843/100000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 4000000 in
lemma joint_m16_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (7841469479/100000000000 : ℝ) * u ^ 9 + (-345109713647/100000000000 : ℝ) * u ^ 5 + (507841469479/100000000000 : ℝ) * u ^ 4 + (-276475591563/25000000000 : ℝ) * u + (407841469479/25000000000 : ℝ) := by
  have hcert :
      (7841469479/100000000000 : ℝ) * u ^ 9 + (-345109713647/100000000000 : ℝ) * u ^ 5 + (507841469479/100000000000 : ℝ) * u ^ 4 + (-276475591563/25000000000 : ℝ) * u + (407841469479/25000000000 : ℝ) =
        ((183877144000709749497219883768179356676019017223/35239655794261805622498400470704332800000000000 : ℝ) + (4137624812849934641067975427031553212923217/1749691208970075500732275786137600000000000 : ℝ) * u + (1820494125343589085801727237381915591/1809880598141881926065510400000000000 : ℝ) * u ^ 2 + (25702969698422951519587603654723/67397058097187827737600000000000 : ℝ) * u ^ 3 + (181326418954309866923525767/104573276012865600000000000 : ℝ) * u ^ 4 + (636463068948812612711/865364779200000000000 : ℝ) * u ^ 5 + (2234011130158663/8056200000000000 : ℝ) * u ^ 6 + (7841469479/100000000000 : ℝ) * u ^ 7) * (u - (284897/161124 : ℝ)) ^ 2 +
        ((4575491916944300563608315883704859075217377587641/914854708664561041485199406270526930658659532800000000000 : ℝ) + (6490056761518352475062517725867559292367399/5047070489061901483661717579948235482726400000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma joint_m16_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (7841469479/50000000000 : ℝ) * u ^ 5 + (-345109713647/100000000000 : ℝ) * u + (507841469479/100000000000 : ℝ) := by
  have hcert :
      (7841469479/50000000000 : ℝ) * u ^ 5 + (-345109713647/100000000000 : ℝ) * u + (507841469479/100000000000 : ℝ) =
        ((191245599123331/100000000000000 : ℝ) + (19784027495517/20000000000000 : ℝ) * u + (227402614891/500000000000 : ℝ) * u ^ 2 + (7841469479/50000000000 : ℝ) * u ^ 3) * (u - (29/20 : ℝ)) ^ 2 +
        ((42299038928878629/40000000000000000 : ℝ) + (24366956224599/1600000000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

lemma joint_m16_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (7841469479/100000000000 : ℝ) * u * X ^ 2 +
      (((7841469479/100000000000 : ℝ) - 4) * u + ((7841469479/100000000000 : ℝ) + 5)) * X +
      ((7841469479/100000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := joint_m16_boundary_poly_nonneg_k3 hu
  have hD := joint_m16_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((7841469479/50000000000 : ℝ) * u ^ 5 + (-345109713647/100000000000 : ℝ) * u + (507841469479/100000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (7841469479/100000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (7841469479/100000000000 : ℝ) * u * X ^ 2 +
      (((7841469479/100000000000 : ℝ) - 4) * u + ((7841469479/100000000000 : ℝ) + 5)) * X +
      ((7841469479/100000000000 : ℝ) + 1) =
      ((7841469479/100000000000 : ℝ) * u ^ 9 + (-345109713647/100000000000 : ℝ) * u ^ 5 + (507841469479/100000000000 : ℝ) * u ^ 4 + (-276475591563/25000000000 : ℝ) * u + (407841469479/25000000000 : ℝ)) +
        ((7841469479/50000000000 : ℝ) * u ^ 5 + (-345109713647/100000000000 : ℝ) * u + (507841469479/100000000000 : ℝ)) * v +
        (7841469479/100000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma joint_m16_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((7841469479/100000000000 : ℝ)) := by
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
  have hpoly := joint_m16_cleared_poly_nonneg_k3 hu hX
  have hdiff : ((7841469479/100000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (7841469479/100000000000 : ℝ) * u * X ^ 2 +
        (((7841469479/100000000000 : ℝ) - 4) * u + ((7841469479/100000000000 : ℝ) + 5)) * X +
        ((7841469479/100000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ ((7841469479/100000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 4000000 in
lemma joint_m16_boundary_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (3679900727/50000000000 : ℝ) * u ^ 9 + (-166880893457/50000000000 : ℝ) * u ^ 5 + (253679900727/50000000000 : ℝ) * u ^ 4 + (-36320099273/2500000000 : ℝ) * u + (213679900727/10000000000 : ℝ) := by
  have hcert :
      (3679900727/50000000000 : ℝ) * u ^ 9 + (-166880893457/50000000000 : ℝ) * u ^ 5 + (253679900727/50000000000 : ℝ) * u ^ 4 + (-36320099273/2500000000 : ℝ) * u + (213679900727/10000000000 : ℝ) =
        ((1577053742266248804809930180588999409798516612/235714711199509446426735163495088096869140625 : ℝ) + (100544456801222818532476718087364698349369/34214485628056369299856686031663203125000 : ℝ) * u + (94864364935656246950499544398621431091/79460871718042320372127454650000000000 : ℝ) * u ^ 2 + (119937190853364149833224195452863/288347812441865931612050000000000 : ℝ) * u ^ 3 + (13735735489090484646912/8174666185374030078125 : ℝ) * u ^ 4 + (104591065797777204/148321246736328125 : ℝ) * u ^ 5 + (5663367218853/21529140625000 : ℝ) * u ^ 6 + (3679900727/50000000000 : ℝ) * u ^ 7) * (u - (492480/275573 : ℝ)) ^ 2 +
        ((402628360957097668243223419222366912611418308413251/91649474138484944444417373028459568733372551074130000000000 : ℝ) + (100063353666865575556288095040147065780515287/83144460940009493350598002188584847511705202500000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma joint_m16_deriv_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (3679900727/25000000000 : ℝ) * u ^ 5 + (-166880893457/50000000000 : ℝ) * u + (253679900727/50000000000 : ℝ) := by
  have hcert :
      (3679900727/25000000000 : ℝ) * u ^ 5 + (-166880893457/50000000000 : ℝ) * u + (253679900727/50000000000 : ℝ) =
        ((1431543941115359/781250000000000 : ℝ) + (58830572922549/62500000000000 : ℝ) * u + (268632753071/625000000000 : ℝ) * u ^ 2 + (3679900727/25000000000 : ℝ) * u ^ 3) * (u - (73/50 : ℝ)) ^ 2 +
        ((2280673459944689389/1953125000000000000 : ℝ) + (202149290796207/31250000000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

lemma joint_m16_cleared_poly_nonneg_k4 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 4 ≤ X) :
    0 ≤ (3679900727/50000000000 : ℝ) * u * X ^ 2 +
      (((3679900727/50000000000 : ℝ) - 4) * u + ((3679900727/50000000000 : ℝ) + 5)) * X +
      ((3679900727/50000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := joint_m16_boundary_poly_nonneg_k4 hu
  have hD := joint_m16_deriv_poly_nonneg_k4 hu
  have hprod : 0 ≤ ((3679900727/25000000000 : ℝ) * u ^ 5 + (-166880893457/50000000000 : ℝ) * u + (253679900727/50000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (3679900727/50000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (3679900727/50000000000 : ℝ) * u * X ^ 2 +
      (((3679900727/50000000000 : ℝ) - 4) * u + ((3679900727/50000000000 : ℝ) + 5)) * X +
      ((3679900727/50000000000 : ℝ) + 1) =
      ((3679900727/50000000000 : ℝ) * u ^ 9 + (-166880893457/50000000000 : ℝ) * u ^ 5 + (253679900727/50000000000 : ℝ) * u ^ 4 + (-36320099273/2500000000 : ℝ) * u + (213679900727/10000000000 : ℝ)) +
        ((3679900727/25000000000 : ℝ) * u ^ 5 + (-166880893457/50000000000 : ℝ) * u + (253679900727/50000000000 : ℝ)) * v +
        (3679900727/50000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma joint_m16_negative_five_k4_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 4 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ ((3679900727/50000000000 : ℝ)) := by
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
  have hpoly := joint_m16_cleared_poly_nonneg_k4 hu hX
  have hdiff : ((3679900727/50000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (3679900727/50000000000 : ℝ) * u * X ^ 2 +
        (((3679900727/50000000000 : ℝ) - 4) * u + ((3679900727/50000000000 : ℝ) + 5)) * X +
        ((3679900727/50000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ ((3679900727/50000000000 : ℝ)) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

set_option maxHeartbeats 4000000 in
lemma joint_m16_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (84046028127 / 1000000000000 : ℝ) * u ^ 9 + ((84046028127 / 1000000000000 : ℝ) + 5) * u ^ 4 + (5 * (84046028127 / 1000000000000 : ℝ) - 4) * u ^ 5 + (6 * (84046028127 / 1000000000000 : ℝ) - 8) * u + (3 * (84046028127 / 1000000000000 : ℝ) + 11) := by
  have hcert :
      (84046028127 / 1000000000000 : ℝ) * u ^ 9 + ((84046028127 / 1000000000000 : ℝ) + 5) * u ^ 4 + (5 * (84046028127 / 1000000000000 : ℝ) - 4) * u ^ 5 + (6 * (84046028127 / 1000000000000 : ℝ) - 8) * u + (3 * (84046028127 / 1000000000000 : ℝ) + 11) =
        ((3235442405216518904709169369553685617800148009527/879093140828736658348131247439609375000000000000 : ℝ) + (44254810795107629495945094526485143476741/25172873814186508607355405822753906250000 : ℝ) * u + (38126197408981796027917845676712024241/47240081343193535927009375000000000000 : ℝ) * u ^ 2 + (12055422810117201927189452351591/34629682471277745062500000000000 : ℝ) * u ^ 3 + (1140533335235409088611407709/634638464818343750000000000 : ℝ) * u ^ 4 + (14344947890585927838549/18609052225000000000000 : ℝ) * u ^ 5 + (20046910766936421/68207500000000000 : ℝ) * u ^ 6 + (84046028127/1000000000000 : ℝ) * u ^ 7) * (u - (238523/136415 : ℝ)) ^ 2 +
        ((1121553982158910148518791752981436379044062541273/4089772542080310063993089153689522098243652343750000000000 : ℝ) + (6851599590912387974446077405338754769871077/29980372701538027812140081029868578222656250000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma joint_m16_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (2 * (84046028127 / 1000000000000 : ℝ)) * u ^ 5 + (5 * (84046028127 / 1000000000000 : ℝ) - 4) * u + ((84046028127 / 1000000000000 : ℝ) + 5) := by
  have hcert :
      (2 * (84046028127 / 1000000000000 : ℝ)) * u ^ 5 + (5 * (84046028127 / 1000000000000 : ℝ) - 4) * u + ((84046028127 / 1000000000000 : ℝ) + 5) =
        ((61269554504583/30517578125000 : ℝ) + (20423184834861/19531250000000 : ℝ) * u + (756414253143/1562500000000 : ℝ) * u ^ 2 + (84046028127/500000000000 : ℝ) * u ^ 3) * (u - (36/25 : ℝ)) ^ 2 +
        ((8993351562802675559/9765625000000000000 : ℝ) + (2660586894227839/78125000000000000 : ℝ) * u) := by
    ring
  rw [hcert]
  positivity

lemma joint_m16_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (84046028127 / 1000000000000 : ℝ) * u * X ^ 2 +
      ((((84046028127 / 1000000000000 : ℝ)) - 4) * u + (((84046028127 / 1000000000000 : ℝ)) + 5)) * X +
      (((84046028127 / 1000000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := joint_m16_boundary_poly_nonneg_k2 hu
  have hD := joint_m16_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((2 * (84046028127 / 1000000000000 : ℝ)) * u ^ 5 + (5 * (84046028127 / 1000000000000 : ℝ) - 4) * u + ((84046028127 / 1000000000000 : ℝ) + 5)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (84046028127 / 1000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (84046028127 / 1000000000000 : ℝ) * u * X ^ 2 +
      ((((84046028127 / 1000000000000 : ℝ)) - 4) * u + (((84046028127 / 1000000000000 : ℝ)) + 5)) * X +
      (((84046028127 / 1000000000000 : ℝ)) + 1) =
      ((84046028127 / 1000000000000 : ℝ) * u ^ 9 + ((84046028127 / 1000000000000 : ℝ) + 5) * u ^ 4 + (5 * (84046028127 / 1000000000000 : ℝ) - 4) * u ^ 5 + (6 * (84046028127 / 1000000000000 : ℝ) - 8) * u + (3 * (84046028127 / 1000000000000 : ℝ) + 11)) +
        ((2 * (84046028127 / 1000000000000 : ℝ)) * u ^ 5 + (5 * (84046028127 / 1000000000000 : ℝ) - 4) * u + ((84046028127 / 1000000000000 : ℝ) + 5)) * v +
        (84046028127 / 1000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma joint_m16_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (84046028127 / 1000000000000 : ℝ) := by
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
  have hpoly := joint_m16_cleared_poly_nonneg_k2 hu hX
  have hdiff : (84046028127 / 1000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (84046028127 / 1000000000000 : ℝ) * u * X ^ 2 +
        (((84046028127 / 1000000000000 : ℝ) - 4) * u + ((84046028127 / 1000000000000 : ℝ) + 5)) * X +
        ((84046028127 / 1000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (84046028127 / 1000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

/-- In the four-negative/two-nonnegative case, order the negative entries by
`q`.  The largest uses the M14 `k = 4` scalar bound, the next the M14 `k = 3`
bound, the next the new M8 `k = 2` bound, and the smallest the M14 `k = 1`
bound; their sum is `326780355887 / 1000000000000`. -/
lemma sum_neg_menuCoeff_five_le_jointM16_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤ 326780355887 / 1000000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 326780355887 / 1000000000000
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
  have hbound3 : -f a3 ≤ 3679900727 / 50000000000 := by
    rw [hf a3 ha3t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha3t (r := t.erase a3) (k := 4) (C := 3679900727 / 50000000000)
      (by intro d hd; exact hd) (by rw [ha3card]) hsmall3 ?_
    intro u X Y hu hY0 hX hY
    exact joint_m16_negative_five_k4_le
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
  have hbound2 : -f a2 ≤ 7841469479 / 100000000000 := by
    rw [hf a2 ha2t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha2t (r := (t.erase a3).erase a2) (k := 3)
      (C := 7841469479 / 100000000000) hr2 (by rw [hr2card]) hr2q ?_
    intro u X Y hu hY0 hX hY
    exact joint_m16_negative_five_k3_le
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
  have hbound1 : -f a1 ≤ 84046028127 / 1000000000000 := by
    rw [hf a1 ha1t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha1t (r := ((t.erase a3).erase a2).erase a1) (k := 2)
      (C := 84046028127 / 1000000000000) hr1 (by rw [hr1card]) hr1q ?_
    intro u X Y hu hY0 hX hY
    exact joint_m16_negative_five_k2_le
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
  have hbound0 : -f a0 ≤ 9072161843 / 100000000000 := by
    rw [hf a0 ha0t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha0t (r := p) (k := 1) (C := 9072161843 / 100000000000)
      hr0 (by rw [hp2']) hr0q ?_
    intro u X Y hu hY0 hX hY
    exact joint_m16_negative_five_k1_le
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
  have hconst : (9072161843 / 100000000000 : ℝ) + 84046028127 / 1000000000000 +
      7841469479 / 100000000000 + 3679900727 / 50000000000 = 326780355887 / 1000000000000 := by
    norm_num
  linarith [hbound0, hbound1, hbound2, hbound3]


/-- The sharpened six-action exponent-five absolute-coefficient cap
`826780355887 / 500000000000`. -/
lemma sum_abs_menuCoeff_five_le_jointM16 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ sixFiveJointM16AbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixFiveJointM16AbsCap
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
        sixFiveJointM16AbsCap := by
      norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap,
        sixFiveJointM16AbsCap]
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
      have hcap : (1 : ℝ) ≤ sixFiveJointM16AbsCap := by
        norm_num [sixFiveJointM16AbsCap]
      linarith
    · by_cases hn1 : n.card = 1
      · obtain ⟨x, hnx⟩ := Finset.card_eq_one.1 hn1
        have hx : x ∈ n := by rw [hnx]; simp
        obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
        have hneg_sum := SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_one
          ht hq hf hn1 hn_mem hp_mem hx hb hc hbc
        rw [habs]
        have hcap : 1 + 2 * (453609/5000000 : ℝ) ≤ sixFiveJointM16AbsCap := by
          norm_num [sixFiveJointM16AbsCap]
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
          have hcap : 1 + 2 * (873843/5000000 : ℝ) ≤ sixFiveJointM16AbsCap := by
            norm_num [sixFiveJointM16AbsCap]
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
            have hcap : 1 + 2 * (506367/2000000 : ℝ) ≤ sixFiveJointM16AbsCap := by
              norm_num [sixFiveJointM16AbsCap]
            linarith
          · have hn4 : n.card = 4 := by omega
            have hp2eq : p.card = 2 := by omega
            have hneg_sum := sum_neg_menuCoeff_five_le_jointM16_of_four_neg_two_pos
              ht hcard hq hf (by simpa [n] using hn4) (by simpa [p] using hp2eq)
            rw [habs]
            have hcap : 1 + 2 * (326780355887 / 1000000000000 : ℝ) = sixFiveJointM16AbsCap := by
              norm_num [sixFiveJointM16AbsCap]
            linarith






/-- The canonical finite six-action menu bound with the refined cap. -/
lemma menuMeanBound_fin_six_five_jointM16 :
    MenuMeanBound (Fin 6) 6 5 (826780355887 / 500000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_jointM16 ht hcard hq

/-- The same refined cap uniformly over all action types. -/
lemma universalMenuBound_six_five_jointM16 :
    UniversalMenuBound 6 5 (826780355887 / 500000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_jointM16 ht hcard hq

/-- Upper bound for the six-action exponent-five sharp constant. -/
lemma sharpMenuConstant_six_five_le_jointM16 :
    sharpMenuConstant 6 5 ≤ (826780355887 / 500000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_five_jointM16

/-- The refined cap is strictly below the audited M9 cap. -/
lemma sixFiveJointM16AbsCap_lt_m9 :
    (826780355887 / 500000000000 : ℝ) < 82678035603 / 50000000000 := by
  norm_num

/-- Exact cap improvement over M9: `143 / 500000000000`. -/
lemma sixFiveJointM16_gap_m9 :
    (82678035603 / 50000000000 : ℝ) - 826780355887 / 500000000000 =
      143 / 500000000000 := by
  norm_num

/-- The sharp constant itself is strictly below the audited M9 cap. -/
lemma sharpMenuConstant_six_five_lt_m9_cap :
    sharpMenuConstant 6 5 < (82678035603 / 50000000000 : ℝ) :=
  sharpMenuConstant_six_five_le_jointM16.trans_lt (by norm_num)

/-- Exact rational bracket using the audited symmetric six-action witness. -/
theorem sharpMenuConstant_six_five_bracket_jointM16 :
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (826780355887 / 500000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_five_le_jointM16⟩

/-- The refined bracket still has width below `1/8`. -/
lemma sharpMenuConstant_six_five_bracket_jointM16_width :
    0 < (826780355887 / 500000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ∧
      (826780355887 / 500000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue < 1 / 8 := by
  constructor <;>
    norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

/-- Exact width of the new rational bracket. -/
lemma sharpMenuConstant_six_five_bracket_jointM16_width_eq :
    (826780355887 / 500000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue =
      38908336524199 / 388500000000000 := by
  norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]


/-- The new cap is strictly below the audited refined-M4 cap. -/
lemma sixFiveJointM16AbsCap_lt_refinedM4 :
    (826780355887 / 500000000000 : ℝ) < 82678035589 / 50000000000 := by
  norm_num

/-- Exact improvement over the audited refined-M4 cap. -/
lemma sixFiveJointM16_gap_refinedM4 :
    (82678035589 / 50000000000 : ℝ) - 826780355887 / 500000000000 =
      3 / 500000000000 := by
  norm_num

/-- The sharp constant is strictly below the audited refined-M4 cap. -/
lemma sharpMenuConstant_six_five_lt_refinedM4 :
    sharpMenuConstant 6 5 < (82678035589 / 50000000000 : ℝ) :=
  sharpMenuConstant_six_five_le_jointM16.trans_lt (by norm_num)

end SafeAgents.Rough.Cap4.SixFiveJointM16
