import Trial.Rules.RoughCapFiveFiveScalarDualTightenM2
/-!
# Further strict tightening of the five-action exponent-five cap (m2)

The three ordered negative scalar bounds are lowered from
`90721618412814/1000000000000000`, `84046028124582/1000000000000000`, and
`78414694767693/1000000000000000` to `90721618412754/1000000000000000`,
`84046028124482/1000000000000000`, and `78414694767653/1000000000000000`.
Their sum is `253182341304889/1000000000000000`, giving the cap
`753182341304889/500000000000000`, strictly below the preceding cap
`753182341305089/500000000000000` by `1/2500000000000`.
Every boundary and derivative polynomial has a rational
square-plus-linear certificate with strictly positive coefficients.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveScalarDualTightenM2Next

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1

-- boundary k1 c=45360809206377/500000000000000 a=62230489/36006540
set_option maxHeartbeats 4000000 in
lemma tighten_negative_boundary_poly_nonneg_next_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (45360809206377/500000000000000 : ℝ) * u ^ 9 + (-1863917572380869/500000000000000 : ℝ) * u ^ 5 + (2545360809206377/500000000000000 : ℝ) * u ^ 4 + (-954639190793623/250000000000000 : ℝ) * u + (1545360809206377/250000000000000 : ℝ) := by
  have hcert :
      (45360809206377/500000000000000 : ℝ) * u ^ 9 + (-1863917572380869/500000000000000 : ℝ) * u ^ 5 + (2545360809206377/500000000000000 : ℝ) * u ^ 4 + (-954639190793623/250000000000000 : ℝ) * u + (1545360809206377/250000000000000 : ℝ) =
        ((45360809206377/500000000000000 : ℝ) * u ^ 7 + (940941779449514209451/3000545000000000000000 : ℝ) * u ^ 6 + (58555267055673420066584151539/72026162376200000000000000000 : ℝ) * u ^ 5 + (3643922902400147155045944309922072571/1945059672483855261000000000000000000 : ℝ) * u ^ 4 + (17900347580263525303862635263770621057441219/56027895119741467047525552000000000000000000 : ℝ) * u ^ 3 + (1007086705116320871427988173882333915942944484150091/1681142205620646602421175574258400000000000000000000 : ℝ) * u ^ 2 + (405450525616601828880734948438673884814640764248032009951493/363192684434208220295652930969348299616000000000000000000000 : ℝ) * u + (3382787637605960070004533785209727515348721910302696349157794330011/1634663989973461956550529885633134790506936080000000000000000000000 : ℝ)) * (u - (62230489/36006540 : ℝ)) ^ 2 + ((75983648351685026041892264177121867937046633612780191477345379/52318750525812495001791036753995460586470768215078400000000000000000000000 : ℝ) * u + (15942362376870906192044700822014367857022077129520237761911244443099669/2119294331502399713004512666089733675353331071387817639328000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


-- derivative k1 c=45360809206377/500000000000000 b=29/20
set_option maxHeartbeats 4000000 in
lemma tighten_negative_deriv_poly_nonneg_next_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (45360809206377/250000000000000 : ℝ) * u ^ 5 + (-1863917572380869/500000000000000 : ℝ) * u + (2545360809206377/500000000000000 : ℝ) := by
  have hcert :
      (45360809206377/250000000000000 : ℝ) * u ^ 5 + (-1863917572380869/500000000000000 : ℝ) * u + (2545360809206377/500000000000000 : ℝ) =
        ((45360809206377/250000000000000 : ℝ) * u ^ 3 + (1315463466984933/2500000000000000 : ℝ) * u ^ 2 + (114445321627689171/100000000000000000 : ℝ) * u + (1106304775734328653/500000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((2260157338201626937/8000000000000000000 : ℝ) * u + (87742007289980402827/200000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


-- boundary k2 c=42023014062241/500000000000000 a=17447679/9978598
set_option maxHeartbeats 4000000 in
lemma tighten_negative_boundary_poly_nonneg_next_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (42023014062241/500000000000000 : ℝ) * u ^ 9 + (-357976985937759/100000000000000 : ℝ) * u ^ 5 + (2542023014062241/500000000000000 : ℝ) * u ^ 4 + (-1873930957813277/250000000000000 : ℝ) * u + (5626069042186723/500000000000000 : ℝ) := by
  have hcert :
      (42023014062241/500000000000000 : ℝ) * u ^ 9 + (-357976985937759/100000000000000 : ℝ) * u ^ 5 + (2542023014062241/500000000000000 : ℝ) * u ^ 4 + (-1873930957813277/250000000000000 : ℝ) * u + (5626069042186723/500000000000000 : ℝ) =
        ((42023014062241/500000000000000 : ℝ) * u ^ 7 + (733204059970466988639/2494649500000000000000 : ℝ) * u ^ 6 + (38378127239584372493609756643/49786209022802000000000000000 : ℝ) * u ^ 5 + (223203081565808074894977528391727199/124199141445628497899000000000000000 : ℝ) * u ^ 4 + (345153311830908845458505782404457503993777/991466643544852510302372481600000000000000 : ℝ) * u ^ 3 + (19961836708318433827203433143103119583376268319741/24733617665858445423995583600371992000000000000000 : ℝ) * u ^ 2 + (123970061095558482609162636704895139916060223209200800753/70516236506657071940283280721001359607776000000000000000 : ℝ) * u + (2266029124523145669955317275382344255875358934124916339218034907/615696529501248339155521006381519884357005080792000000000000000 : ℝ)) * (u - (17447679/9978598 : ℝ)) ^ 2 + ((433139767967300633471914591461045967373188455751409611888313/49150305263104781396804828825892972440040337481447116928000000000000000 : ℝ) * u + (643784652908562130369258194631090404170721241548860584812325635941/61306392224725855679574233914049745375530203938961654760438368000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


-- derivative k2 c=42023014062241/500000000000000 b=29/20
set_option maxHeartbeats 4000000 in
lemma tighten_negative_deriv_poly_nonneg_next_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (42023014062241/250000000000000 : ℝ) * u ^ 5 + (-357976985937759/100000000000000 : ℝ) * u + (2542023014062241/500000000000000 : ℝ) := by
  have hcert :
      (42023014062241/250000000000000 : ℝ) * u ^ 5 + (-357976985937759/100000000000000 : ℝ) * u + (2542023014062241/500000000000000 : ℝ) =
        ((42023014062241/250000000000000 : ℝ) * u ^ 3 + (1218667407804989/2500000000000000 : ℝ) * u ^ 2 + (106024064479034043/100000000000000000 : ℝ) * u + (1024899289963995749/500000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((1083920533935156721/8000000000000000000 : ℝ) * u + (154868902765175975091/200000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


-- boundary k3 c=78414694767653/1000000000000000 a=8220275/4648991
set_option maxHeartbeats 4000000 in
lemma tighten_negative_boundary_poly_nonneg_next_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (78414694767653/1000000000000000 : ℝ) * u ^ 9 + (-3451097136626429/1000000000000000 : ℝ) * u ^ 5 + (5078414694767653/1000000000000000 : ℝ) * u ^ 4 + (-2764755915697041/250000000000000 : ℝ) * u + (4078414694767653/250000000000000 : ℝ) := by
  have hcert :
      (78414694767653/1000000000000000 : ℝ) * u ^ 9 + (-3451097136626429/1000000000000000 : ℝ) * u ^ 5 + (5078414694767653/1000000000000000 : ℝ) * u ^ 4 + (-2764755915697041/250000000000000 : ℝ) * u + (4078414694767653/250000000000000 : ℝ) =
        ((78414694767653/1000000000000000 : ℝ) * u ^ 7 + (25783614201246750583/92979820000000000000 : ℝ) * u ^ 6 + (25433807907378435917840439/34580987708929600000000000 : ℝ) * u ^ 5 + (2787638603944336964193677529343/1607667006299243300336000000000 : ℝ) * u ^ 4 + (44536613992587530314096080236125826662739/116781710051283209532380640250000000000000 : ℝ) * u ^ 3 + (2184403606512721009427204220625428382552531671303/2171668475972100718268607220385951000000000000000 : ℝ) * u ^ 2 + (477498406077318851455652319291355099975642752813719783/201921343995560249806485811002186054508820000000000000 : ℝ) * u + (391856461602445627451795175211445508120079440932942792343589/75098440875461091304648342158149115818961088049600000000000 : ℝ)) * (u - (8220275/4648991 : ℝ)) ^ 2 + ((108561120713116367923791970716512233147597715758049577939/54551871210007927238357562634086846265673082451999680250000000000000 : ℝ) * u + (10567150092455773953817918439926687494845240596337193031378534607/1014444633153943854639116653871224166029991077046417781940511000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


-- derivative k3 c=78414694767653/1000000000000000 b=3/2
set_option maxHeartbeats 4000000 in
lemma tighten_negative_deriv_poly_nonneg_next_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (78414694767653/500000000000000 : ℝ) * u ^ 5 + (-3451097136626429/1000000000000000 : ℝ) * u + (5078414694767653/1000000000000000 : ℝ) := by
  have hcert :
      (78414694767653/500000000000000 : ℝ) * u ^ 5 + (-3451097136626429/1000000000000000 : ℝ) * u + (5078414694767653/1000000000000000 : ℝ) =
        ((78414694767653/500000000000000 : ℝ) * u ^ 3 + (235244084302959/500000000000000 : ℝ) * u ^ 2 + (2117196758726631/2000000000000000 : ℝ) * u + (2117196758726631/1000000000000000 : ℝ)) * (u - (3/2 : ℝ)) ^ 2 + ((4149174287888033/8000000000000000 : ℝ) * u + (1258887950530933/4000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


lemma tighten_negative_cleared_poly_nonneg_next_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (45360809206377/500000000000000 : ℝ) * u * X ^ 2 +
      (((45360809206377/500000000000000 : ℝ) - 4) * u + ((45360809206377/500000000000000 : ℝ) + 5)) * X +
      ((45360809206377/500000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tighten_negative_boundary_poly_nonneg_next_k1 hu
  have hD := tighten_negative_deriv_poly_nonneg_next_k1 hu
  have hprod : 0 ≤ ((45360809206377/250000000000000 : ℝ) * u ^ 5 + (-1863917572380869/500000000000000 : ℝ) * u + (2545360809206377/500000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (45360809206377/500000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (45360809206377/500000000000000 : ℝ) * u * X ^ 2 +
      (((45360809206377/500000000000000 : ℝ) - 4) * u + ((45360809206377/500000000000000 : ℝ) + 5)) * X +
      ((45360809206377/500000000000000 : ℝ) + 1) =
      ((45360809206377/500000000000000 : ℝ) * u ^ 9 + (-1863917572380869/500000000000000 : ℝ) * u ^ 5 + (2545360809206377/500000000000000 : ℝ) * u ^ 4 + (-954639190793623/250000000000000 : ℝ) * u + (1545360809206377/250000000000000 : ℝ)) +
        ((45360809206377/250000000000000 : ℝ) * u ^ 5 + (-1863917572380869/500000000000000 : ℝ) * u + (2545360809206377/500000000000000 : ℝ)) * v +
        (45360809206377/500000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tighten_negative_five_k1_le_next {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (45360809206377/500000000000000 : ℝ) := by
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
  have hpoly := tighten_negative_cleared_poly_nonneg_next_k1 hu hX
  have hdiff : (45360809206377/500000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (45360809206377/500000000000000 : ℝ) * u * X ^ 2 +
      (((45360809206377/500000000000000 : ℝ) - 4) * u + ((45360809206377/500000000000000 : ℝ) + 5)) * X +
      ((45360809206377/500000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (45360809206377/500000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


lemma tighten_negative_cleared_poly_nonneg_next_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (42023014062241/500000000000000 : ℝ) * u * X ^ 2 +
      (((42023014062241/500000000000000 : ℝ) - 4) * u + ((42023014062241/500000000000000 : ℝ) + 5)) * X +
      ((42023014062241/500000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tighten_negative_boundary_poly_nonneg_next_k2 hu
  have hD := tighten_negative_deriv_poly_nonneg_next_k2 hu
  have hprod : 0 ≤ ((42023014062241/250000000000000 : ℝ) * u ^ 5 + (-357976985937759/100000000000000 : ℝ) * u + (2542023014062241/500000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (42023014062241/500000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (42023014062241/500000000000000 : ℝ) * u * X ^ 2 +
      (((42023014062241/500000000000000 : ℝ) - 4) * u + ((42023014062241/500000000000000 : ℝ) + 5)) * X +
      ((42023014062241/500000000000000 : ℝ) + 1) =
      ((42023014062241/500000000000000 : ℝ) * u ^ 9 + (-357976985937759/100000000000000 : ℝ) * u ^ 5 + (2542023014062241/500000000000000 : ℝ) * u ^ 4 + (-1873930957813277/250000000000000 : ℝ) * u + (5626069042186723/500000000000000 : ℝ)) +
        ((42023014062241/250000000000000 : ℝ) * u ^ 5 + (-357976985937759/100000000000000 : ℝ) * u + (2542023014062241/500000000000000 : ℝ)) * v +
        (42023014062241/500000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tighten_negative_five_k2_le_next {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (42023014062241/500000000000000 : ℝ) := by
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
  have hpoly := tighten_negative_cleared_poly_nonneg_next_k2 hu hX
  have hdiff : (42023014062241/500000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (42023014062241/500000000000000 : ℝ) * u * X ^ 2 +
      (((42023014062241/500000000000000 : ℝ) - 4) * u + ((42023014062241/500000000000000 : ℝ) + 5)) * X +
      ((42023014062241/500000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (42023014062241/500000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


lemma tighten_negative_cleared_poly_nonneg_next_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (78414694767653/1000000000000000 : ℝ) * u * X ^ 2 +
      (((78414694767653/1000000000000000 : ℝ) - 4) * u + ((78414694767653/1000000000000000 : ℝ) + 5)) * X +
      ((78414694767653/1000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tighten_negative_boundary_poly_nonneg_next_k3 hu
  have hD := tighten_negative_deriv_poly_nonneg_next_k3 hu
  have hprod : 0 ≤ ((78414694767653/500000000000000 : ℝ) * u ^ 5 + (-3451097136626429/1000000000000000 : ℝ) * u + (5078414694767653/1000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (78414694767653/1000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (78414694767653/1000000000000000 : ℝ) * u * X ^ 2 +
      (((78414694767653/1000000000000000 : ℝ) - 4) * u + ((78414694767653/1000000000000000 : ℝ) + 5)) * X +
      ((78414694767653/1000000000000000 : ℝ) + 1) =
      ((78414694767653/1000000000000000 : ℝ) * u ^ 9 + (-3451097136626429/1000000000000000 : ℝ) * u ^ 5 + (5078414694767653/1000000000000000 : ℝ) * u ^ 4 + (-2764755915697041/250000000000000 : ℝ) * u + (4078414694767653/250000000000000 : ℝ)) +
        ((78414694767653/500000000000000 : ℝ) * u ^ 5 + (-3451097136626429/1000000000000000 : ℝ) * u + (5078414694767653/1000000000000000 : ℝ)) * v +
        (78414694767653/1000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tighten_negative_five_k3_le_next {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (78414694767653/1000000000000000 : ℝ) := by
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
  have hpoly := tighten_negative_cleared_poly_nonneg_next_k3 hu hX
  have hdiff : (78414694767653/1000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (78414694767653/1000000000000000 : ℝ) * u * X ^ 2 +
      (((78414694767653/1000000000000000 : ℝ) - 4) * u + ((78414694767653/1000000000000000 : ℝ) + 5)) * X +
      ((78414694767653/1000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (78414694767653/1000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


variable {A : Type} [DecidableEq A]

/-- Ordered sum of three negative exponent-five coefficients with two
positive entries, tightened bounds sum `253182341304889/1000000000000000`. -/
lemma sum_neg_menuCoeff_five_le_tighten_next_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (253182341304889/1000000000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (45360809206377/500000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (45360809206377/500000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k1_le_next hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (42023014062241/500000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (42023014062241/500000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k2_le_next hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (78414694767653/1000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (78414694767653/1000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k3_le_next hu hY0 hX hY
  have hx_bound : -f x ≤ (45360809206377/500000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (42023014062241/500000000000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (78414694767653/1000000000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (45360809206377/500000000000000 : ℝ) + (42023014062241/500000000000000 : ℝ) + (78414694767653/1000000000000000 : ℝ) = (253182341304889/1000000000000000 : ℝ) := by norm_num
  linarith


/-- The five-action exponent-five absolute-coefficient cap `753182341304889/500000000000000`. -/
lemma sum_abs_menuCoeff_five_le_tighten_next {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (753182341304889/500000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (753182341304889/500000000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (753182341304889/500000000000000 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (753182341304889/500000000000000 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (253182341304889/1000000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_tighten_next_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (253182341304889/1000000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((253182341304889/1000000000000000 : ℝ) : ℝ) = (753182341304889/500000000000000 : ℝ) := by norm_num
      linarith


/-! ## Packaging the tightened cap `753182341304889/500000000000000` -/

lemma menuMeanBound_fin_five_five_dual_next :
    MenuMeanBound (Fin 5) 5 5 (753182341304889/500000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighten_next ht hcard hq

lemma universalMenuBound_five_five_dual_next :
    UniversalMenuBound 5 5 (753182341304889/500000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighten_next ht hcard hq

lemma sharpMenuConstant_five_five_le_dual_next :
    sharpMenuConstant 5 5 ≤ (753182341304889/500000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_dual_next

theorem sharpMenuConstant_five_five_bracket_dual_next :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (753182341304889/500000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_dual_next⟩

lemma sharpMenuConstant_five_five_bracket_dual_next_width :
    0 < (753182341304889/500000000000000 : ℝ) - 646771187982277 / 488804488366149 ∧
      (753182341304889/500000000000000 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_dual_next_lt_parent :
    (753182341304889/500000000000000 : ℝ) < (753182341305089/500000000000000 : ℝ) := by
  norm_num

lemma cap_dual_next_improvement :
    (753182341305089/500000000000000 : ℝ) - (753182341304889/500000000000000 : ℝ) = 1/2500000000000 := by
  norm_num

lemma sharpMenuConstant_five_five_lt_dual_next :
    sharpMenuConstant 5 5 < (753182341305089/500000000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_dual_next
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveScalarDualTightenM2Next
