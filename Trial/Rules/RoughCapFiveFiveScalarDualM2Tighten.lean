import Trial.Rules.RoughCapFiveFiveScalarDualM9K3Tighten
/-!
# A strict scalar-dual tightening of the five-action exponent-five cap (M2)

The three ordered negative scalar bounds are lowered from
`907216185/10000000000`, `336184113/4000000000`, and
`784146948/10000000000` to `9072161845/100000000000`,
`8404602820/100000000000`, and `7841469479/100000000000`.
Their sum is `791194817/3125000000`, giving the cap
`2353694817/1562500000 = 1.50636468288`, strictly below the immediately
preceding cap `15063646831/10000000000` by `11/50000000000`.
The new boundary and derivative polynomials have exact rational
square-plus-linear certificates whose coefficients are strictly positive.
-/
namespace SafeAgents.Rough.Cap4.FiveFiveScalarDualM2Tighten

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1


set_option maxHeartbeats 4000000 in
lemma refine_negative_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (9072161845/100000000000 : ℝ) * u ^ 9
        - (74556702893/20000000000 : ℝ) * u ^ 5
        + (101814432369/20000000000 : ℝ) * u ^ 4
        - (38185567631/10000000000 : ℝ) * u
        + (61814432369/10000000000 : ℝ) := by
  have hcert :
      (9072161845/100000000000 : ℝ) * u ^ 9
        - (74556702893/20000000000 : ℝ) * u ^ 5
        + (101814432369/20000000000 : ℝ) * u ^ 4
        - (38185567631/10000000000 : ℝ) * u
        + (61814432369/10000000000 : ℝ) =
        ((1814432369/20000000000 : ℝ) * u ^ 7
        + (1196641734976297/3815940000000000 : ℝ) * u ^ 6
        + (789200780559422563361/970759872240000000000 : ℝ) * u ^ 5
        + (520488174389086453029903193/277827107015662920000000000 : ℝ) * u ^ 4
        + (135485650466025903874741895438917/424068628298139505177920000000000 : ℝ) * u ^ 3
        + (3231311590446671405230047220383426101/5394068138226674877962106816000000000 : ℝ) * u ^ 2
        + (68935034176563796895960721305615178740702807/61750321114154093201432165650341120000000000 : ℝ) * u
        + (6095327003136882643616382075174027072663214682989/2945444004404314630138413227397033668160000000000 : ℝ)) * (u - (659513/381594 : ℝ)) ^ 2 +
        ((658275765434643005904284699288420429008367393/999078897259253366198255695195861036060308480000000000 : ℝ) * u + (2682640837635057076223594031004213596118182617760803/428897826810840970148689331721640570718697023381760000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma refine_negative_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1814432369/10000000000 : ℝ) * u ^ 5
        - (74556702893/20000000000 : ℝ) * u
        + (101814432369/20000000000 : ℝ) := by
  have hcert :
      (1814432369/10000000000 : ℝ) * u ^ 5
        - (74556702893/20000000000 : ℝ) * u
        + (101814432369/20000000000 : ℝ) =
        ((1814432369/10000000000 : ℝ) * u ^ 3
        + (52618538701/100000000000 : ℝ) * u ^ 2
        + (4577812866987/4000000000000 : ℝ) * u
        + (44252191047541/20000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 +
        ((90406294090689/320000000000000 : ℝ) * u + (3509680276618019/8000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (9072161845/100000000000 : ℝ) * u * X ^ 2 +
      (((9072161845/100000000000 : ℝ) - 4) * u + ((9072161845/100000000000 : ℝ) + 5)) * X +
      ((9072161845/100000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k1 hu
  have hD := refine_negative_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((1814432369/10000000000 : ℝ) * u ^ 5
        - (74556702893/20000000000 : ℝ) * u
        + (101814432369/20000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (9072161845/100000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (9072161845/100000000000 : ℝ) * u * X ^ 2 +
      (((9072161845/100000000000 : ℝ) - 4) * u + ((9072161845/100000000000 : ℝ) + 5)) * X +
      ((9072161845/100000000000 : ℝ) + 1) =
      ((9072161845/100000000000 : ℝ) * u ^ 9
        - (74556702893/20000000000 : ℝ) * u ^ 5
        + (101814432369/20000000000 : ℝ) * u ^ 4
        - (38185567631/10000000000 : ℝ) * u
        + (61814432369/10000000000 : ℝ)) +
        ((1814432369/10000000000 : ℝ) * u ^ 5
        - (74556702893/20000000000 : ℝ) * u
        + (101814432369/20000000000 : ℝ)) * v +
        (9072161845/100000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (9072161845/100000000000 : ℝ) := by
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
  have hdiff : (9072161845/100000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (9072161845/100000000000 : ℝ) * u * X ^ 2 +
      (((9072161845/100000000000 : ℝ) - 4) * u + ((9072161845/100000000000 : ℝ) + 5)) * X +
      ((9072161845/100000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (9072161845/100000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith


set_option maxHeartbeats 4000000 in
lemma refine_negative_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (8404602820/100000000000 : ℝ) * u ^ 9
        - (3579769859/1000000000 : ℝ) * u ^ 5
        + (25420230141/5000000000 : ℝ) * u ^ 4
        - (18739309577/2500000000 : ℝ) * u
        + (56260690423/5000000000 : ℝ) := by
  have hcert :
      (8404602820/100000000000 : ℝ) * u ^ 9
        - (3579769859/1000000000 : ℝ) * u ^ 5
        + (25420230141/5000000000 : ℝ) * u ^ 4
        - (18739309577/2500000000 : ℝ) * u
        + (56260690423/5000000000 : ℝ) =
        ((420230141/5000000000 : ℝ) * u ^ 7
        + (161262896378609/548680000000000 : ℝ) * u ^ 6
        + (185653425667184475423/240839793920000000000 : ℝ) * u ^ 5
        + (23748105482118791753033609/13214397812802560000000000 : ℝ) * u ^ 4
        + (807700625584058410495214270637/2320152253417122758656000000000 : ℝ) * u ^ 3
        + (1027421072702143719652064231158042403/1273021138404906915219374080000000000 : ℝ) * u ^ 2
        + (982363959424112592953180518393062540507203/558784990576003460994052936171520000000000 : ℝ) * u
        + (56419943636366031160242173700298075652610679161/15329707431462078948910848250929479680000000000 : ℝ)) * (u - (383749/219472 : ℝ)) ^ 2 +
        ((59924921914224852276257314515598658782641477/26915532395182763128602893498623958114631680000000000 : ℝ) * u + (11493210724741993598201499876548629887850938457391/738400715729443923670091780241249666916805509120000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma refine_negative_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (420230141/2500000000 : ℝ) * u ^ 5
        - (3579769859/1000000000 : ℝ) * u
        + (25420230141/5000000000 : ℝ) := by
  have hcert :
      (420230141/2500000000 : ℝ) * u ^ 5
        - (3579769859/1000000000 : ℝ) * u
        + (25420230141/5000000000 : ℝ) =
        ((420230141/2500000000 : ℝ) * u ^ 3
        + (12186674089/25000000000 : ℝ) * u ^ 2
        + (1060240645743/1000000000000 : ℝ) * u
        + (10248992908849/5000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 +
        ((10839205636621/80000000000000 : ℝ) * u + (1548689020057991/2000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (8404602820/100000000000 : ℝ) * u * X ^ 2 +
      (((8404602820/100000000000 : ℝ) - 4) * u + ((8404602820/100000000000 : ℝ) + 5)) * X +
      ((8404602820/100000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k2 hu
  have hD := refine_negative_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((420230141/2500000000 : ℝ) * u ^ 5
        - (3579769859/1000000000 : ℝ) * u
        + (25420230141/5000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (8404602820/100000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (8404602820/100000000000 : ℝ) * u * X ^ 2 +
      (((8404602820/100000000000 : ℝ) - 4) * u + ((8404602820/100000000000 : ℝ) + 5)) * X +
      ((8404602820/100000000000 : ℝ) + 1) =
      ((8404602820/100000000000 : ℝ) * u ^ 9
        - (3579769859/1000000000 : ℝ) * u ^ 5
        + (25420230141/5000000000 : ℝ) * u ^ 4
        - (18739309577/2500000000 : ℝ) * u
        + (56260690423/5000000000 : ℝ)) +
        ((420230141/2500000000 : ℝ) * u ^ 5
        - (3579769859/1000000000 : ℝ) * u
        + (25420230141/5000000000 : ℝ)) * v +
        (8404602820/100000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (8404602820/100000000000 : ℝ) := by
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
  have hdiff : (8404602820/100000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (8404602820/100000000000 : ℝ) * u * X ^ 2 +
      (((8404602820/100000000000 : ℝ) - 4) * u + ((8404602820/100000000000 : ℝ) + 5)) * X +
      ((8404602820/100000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (8404602820/100000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith


set_option maxHeartbeats 4000000 in
lemma refine_negative_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (7841469479/100000000000 : ℝ) * u ^ 9
        - (345109713647/100000000000 : ℝ) * u ^ 5
        + (507841469479/100000000000 : ℝ) * u ^ 4
        - (276475591563/25000000000 : ℝ) * u
        + (407841469479/25000000000 : ℝ) := by
  have hcert :
      (7841469479/100000000000 : ℝ) * u ^ 9
        - (345109713647/100000000000 : ℝ) * u ^ 5
        + (507841469479/100000000000 : ℝ) * u ^ 4
        - (276475591563/25000000000 : ℝ) * u
        + (407841469479/25000000000 : ℝ) =
        ((7841469479/100000000000 : ℝ) * u ^ 7
        + (2234011130158663/8056200000000000 : ℝ) * u ^ 6
        + (636463068948812612711/865364779200000000000 : ℝ) * u ^ 5
        + (181326418954309866923525767/104573276012865600000000000 : ℝ) * u ^ 4
        + (25702969698422951519587603654723/67397058097187827737600000000000 : ℝ) * u ^ 3
        + (1820494125343589085801727237381915591/1809880598141881926065510400000000000 : ℝ) * u ^ 2
        + (4137624812849934641067975427031553212923217/1749691208970075500732275786137600000000000 : ℝ) * u
        + (183877144000709749497219883768179356676019017223/35239655794261805622498400470704332800000000000 : ℝ)) * (u - (284897/161124 : ℝ)) ^ 2 +
        ((6490056761518352475062517725867559292367399/5047070489061901483661717579948235482726400000000000 : ℝ) * u + (4575491916944300563608315883704859075217377587641/914854708664561041485199406270526930658659532800000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma refine_negative_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (7841469479/50000000000 : ℝ) * u ^ 5
        - (345109713647/100000000000 : ℝ) * u
        + (507841469479/100000000000 : ℝ) := by
  have hcert :
      (7841469479/50000000000 : ℝ) * u ^ 5
        - (345109713647/100000000000 : ℝ) * u
        + (507841469479/100000000000 : ℝ) =
        ((7841469479/50000000000 : ℝ) * u ^ 3
        + (23524408437/50000000000 : ℝ) * u ^ 2
        + (211719675933/200000000000 : ℝ) * u
        + (211719675933/100000000000 : ℝ)) * (u - (3/2 : ℝ)) ^ 2 +
        ((414917429819/800000000000 : ℝ) * u + (125888794519/400000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma refine_negative_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (7841469479/100000000000 : ℝ) * u * X ^ 2 +
      (((7841469479/100000000000 : ℝ) - 4) * u + ((7841469479/100000000000 : ℝ) + 5)) * X +
      ((7841469479/100000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := refine_negative_boundary_poly_nonneg_k3 hu
  have hD := refine_negative_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((7841469479/50000000000 : ℝ) * u ^ 5
        - (345109713647/100000000000 : ℝ) * u
        + (507841469479/100000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (7841469479/100000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (7841469479/100000000000 : ℝ) * u * X ^ 2 +
      (((7841469479/100000000000 : ℝ) - 4) * u + ((7841469479/100000000000 : ℝ) + 5)) * X +
      ((7841469479/100000000000 : ℝ) + 1) =
      ((7841469479/100000000000 : ℝ) * u ^ 9
        - (345109713647/100000000000 : ℝ) * u ^ 5
        + (507841469479/100000000000 : ℝ) * u ^ 4
        - (276475591563/25000000000 : ℝ) * u
        + (407841469479/25000000000 : ℝ)) +
        ((7841469479/50000000000 : ℝ) * u ^ 5
        - (345109713647/100000000000 : ℝ) * u
        + (507841469479/100000000000 : ℝ)) * v +
        (7841469479/100000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma refine_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (7841469479/100000000000 : ℝ) := by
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
  have hdiff : (7841469479/100000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (7841469479/100000000000 : ℝ) * u * X ^ 2 +
      (((7841469479/100000000000 : ℝ) - 4) * u + ((7841469479/100000000000 : ℝ) + 5)) * X +
      ((7841469479/100000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (7841469479/100000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by rw [hdiff]; exact hpoly
  linarith

variable {A : Type} [DecidableEq A]

/-- Ordered sum of three negative exponent-five coefficients with two
positive entries, refined bounds sum `791194817/3125000000`. -/
lemma sum_neg_menuCoeff_five_le_tighter_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (791194817/3125000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (9072161845/100000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (9072161845/100000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (8404602820/100000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (8404602820/100000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (7841469479/100000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (7841469479/100000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hx_bound : -f x ≤ (9072161845/100000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (8404602820/100000000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (7841469479/100000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (9072161845/100000000000 : ℝ) + 8404602820/100000000000 + 7841469479/100000000000 = 791194817/3125000000 := by norm_num
  linarith

/-- The five-action exponent-five absolute-coefficient cap `2353694817/1562500000`. -/
lemma sum_abs_menuCoeff_five_le_tighter {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (2353694817/1562500000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (2353694817/1562500000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ 2353694817/1562500000 := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ 2353694817/1562500000 := by norm_num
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
          (∑ a ∈ n, -f a) ≤ 791194817/3125000000 := by
        exact sum_neg_menuCoeff_five_le_tighter_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ 791194817/3125000000 := by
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
      have hcap : 1 + 2 * (791194817/3125000000 : ℝ) = 2353694817/1562500000 := by norm_num
      linarith

/-! ## Packaging the improved cap `2353694817/1562500000` -/

/-- The canonical finite five-action menu bound with the scalar-dual cap. -/
lemma menuMeanBound_fin_five_five_dual_m2tighten :
    MenuMeanBound (Fin 5) 5 5 (2353694817/1562500000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighter ht hcard hq

/-- The scalar-dual cap uniformly over all action types. -/
lemma universalMenuBound_five_five_dual_m2tighten :
    UniversalMenuBound 5 5 (2353694817/1562500000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighter ht hcard hq

/-- Upper bound for the five-action exponent-five sharp constant. -/
lemma sharpMenuConstant_five_five_le_dual_m2tighten :
    sharpMenuConstant 5 5 ≤ (2353694817/1562500000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_dual_m2tighten

/-- Exact rational bracket using the audited exponent-five lower witness. -/
theorem sharpMenuConstant_five_five_bracket_dual_m2tighten :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (2353694817/1562500000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_dual_m2tighten⟩

/-- The exact bracket has positive width below `1 / 5`. -/
lemma sharpMenuConstant_five_five_bracket_dual_m2tighten_width :
    0 < (2353694817/1562500000 : ℝ) - 646771187982277 / 488804488366149 ∧
      (2353694817/1562500000 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

/-- The exact improvement over the audited scalar-dual M3 cap. -/
lemma cap_dual_m2tighten_improvement :
    (1506364687/1000000000 : ℝ) - 2353694817/1562500000 = 103/25000000000 := by
  norm_num

/-- The new cap is strictly below the audited scalar-dual M3 cap. -/
lemma cap_dual_m2tighten_lt_scalarDualM3 :
    (2353694817/1562500000 : ℝ) < 1506364687/1000000000 := by
  norm_num

/-- The sharp constant strictly improves the audited scalar-dual M3 bound. -/
lemma sharpMenuConstant_five_five_lt_scalarDualM3 :
    sharpMenuConstant 5 5 < (1506364687/1000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_dual_m2tighten
  norm_num


/-- The new cap is strictly below the immediately preceding cap. -/
lemma cap_dual_m2tighten_lt_m10k2 :
    (2353694817/1562500000 : ℝ) < 15063646851/10000000000 := by
  norm_num

/-- Exact improvement over the immediately preceding cap. -/
lemma cap_dual_m2tighten_improvement_m10k2 :
    (15063646851/10000000000 : ℝ) - 2353694817/1562500000 = 111/50000000000 := by
  norm_num

/-- The sharp constant strictly improves the immediately preceding bound. -/
lemma sharpMenuConstant_five_five_lt_dual_m10k2 :
    sharpMenuConstant 5 5 < (15063646851/10000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_dual_m2tighten
  norm_num

/-- The new cap is strictly below the immediately preceding cap. -/
lemma cap_dual_m2tighten_lt_m9k3tighten :
    (2353694817/1562500000 : ℝ) < 15063646831/10000000000 := by
  norm_num

/-- Exact improvement over the immediately preceding cap `15063646831/10000000000`. -/
lemma cap_dual_m2tighten_improvement_m9k3tighten :
    (15063646831/10000000000 : ℝ) - 2353694817/1562500000 = 11/50000000000 := by
  norm_num

/-- The sharp constant strictly improves the immediately preceding bound. -/
lemma sharpMenuConstant_five_five_lt_dual_m9k3tighten :
    sharpMenuConstant 5 5 < (15063646831/10000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_dual_m2tighten
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveScalarDualM2Tighten
