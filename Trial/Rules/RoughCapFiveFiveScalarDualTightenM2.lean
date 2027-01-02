import Trial.Rules.RoughCapFiveFiveScalarDualRefineM7
/-!
# Strict tightening of the five-action exponent-five cap (m2 step)

The three ordered negative scalar bounds are lowered from
`90721618412884/1000000000000000`, `84046028124672/1000000000000000`, and
`78414694767783/1000000000000000` to `90721618412814/1000000000000000`,
`84046028124582/1000000000000000`, and `78414694767693/1000000000000000`.
Their sum is `253182341305089/1000000000000000`, giving the cap
`753182341305089/500000000000000`, strictly below the preceding cap
`753182341305339/500000000000000` by `1/2000000000000`.
Every boundary and derivative polynomial has a rational
square-plus-linear certificate with strictly positive coefficients.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveScalarDualTightenM2

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1

-- boundary k1 c=45360809206407/500000000000000 a=16810689/9726659
set_option maxHeartbeats 4000000 in
lemma tighten_negative_boundary_poly_nonneg_m2_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (45360809206407/500000000000000 : ℝ) * u ^ 9 + (-1863917572380779/500000000000000 : ℝ) * u ^ 5 + (2545360809206407/500000000000000 : ℝ) * u ^ 4 + (-954639190793593/250000000000000 : ℝ) * u + (1545360809206407/250000000000000 : ℝ) := by
  have hcert :
      (45360809206407/500000000000000 : ℝ) * u ^ 9 + (-1863917572380779/500000000000000 : ℝ) * u ^ 5 + (2545360809206407/500000000000000 : ℝ) * u ^ 4 + (-954639190793593/250000000000000 : ℝ) * u + (1545360809206407/250000000000000 : ℝ) =
        ((45360809206407/500000000000000 : ℝ) * u ^ 7 + (762546456357244884423/2431664750000000000000 : ℝ) * u ^ 6 + (38456793977621149946627992341/47303947651140500000000000000 : ℝ) * u ^ 5 + (215495067831620703858376592646310983/115027342039123651147375000000000000 : ℝ) * u ^ 4 + (178727728733626551955212742291889180349977/559415865845460206772737685062500000000000 : ℝ) * u ^ 3 + (26076594179697097448379602929906233004351175038169/43529978930148305034783279672418649500000000000000 : ℝ) * u ^ 2 + (236332216079972767736964692167028892667464295691841022773/211700630665368691250660050137623954463510250000000000000 : ℝ) * u + (8522403200922908007807571856898348028675201131754780105334236539/4118279689133968738142907665223142550596184289509500000000000000 : ℝ)) * (u - (16810689/9726659 : ℝ)) ^ 2 + ((554702202623162941678304188461355714434057711864867702217/4005710220283211923257635612811166649803933128521618376050000000000000 : ℝ) * u + (8449845830463705326029255726836218194796508935531076301842474681327/389621773655096858022611907520702493948152743999329560719721169500000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


-- derivative k1 c=45360809206407/500000000000000 b=29/20
set_option maxHeartbeats 4000000 in
lemma tighten_negative_deriv_poly_nonneg_m2_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (45360809206407/250000000000000 : ℝ) * u ^ 5 + (-1863917572380779/500000000000000 : ℝ) * u + (2545360809206407/500000000000000 : ℝ) := by
  have hcert :
      (45360809206407/250000000000000 : ℝ) * u ^ 5 + (-1863917572380779/500000000000000 : ℝ) * u + (2545360809206407/500000000000000 : ℝ) =
        ((45360809206407/250000000000000 : ℝ) * u ^ 3 + (1315463466985803/2500000000000000 : ℝ) * u ^ 2 + (114445321627764861/100000000000000000 : ℝ) * u + (1106304775735060323/500000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((2260157338224285367/8000000000000000000 : ℝ) * u + (87742007289377068357/200000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


-- boundary k2 c=42023014062291/500000000000000 a=2952639/1688660
set_option maxHeartbeats 4000000 in
lemma tighten_negative_boundary_poly_nonneg_m2_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (42023014062291/500000000000000 : ℝ) * u ^ 9 + (-357976985937709/100000000000000 : ℝ) * u ^ 5 + (2542023014062291/500000000000000 : ℝ) * u ^ 4 + (-1873930957813127/250000000000000 : ℝ) * u + (5626069042186873/500000000000000 : ℝ) := by
  have hcert :
      (42023014062291/500000000000000 : ℝ) * u ^ 9 + (-357976985937709/100000000000000 : ℝ) * u ^ 5 + (2542023014062291/500000000000000 : ℝ) * u ^ 4 + (-1873930957813127/250000000000000 : ℝ) * u + (5626069042186873/500000000000000 : ℝ) =
        ((42023014062291/500000000000000 : ℝ) * u ^ 7 + (124078790217868835949/422165000000000000000 : ℝ) * u ^ 6 + (1099079625210294065722858233/1425786297800000000000000000 : ℝ) * u ^ 5 + (1081728455167099153307291470075629/601917072410737000000000000000000 : ℝ) * u ^ 4 + (283075838271599095192859404644508894931/813146626797692113936000000000000000000 : ℝ) * u ^ 3 + (2770536940340499905566697450223335282546598727/3432820457020476912797914400000000000000000000 : ℝ) * u ^ 2 + (20382196818464789110244174262095434164628305285477957/11593733185904397087130652261408000000000000000000000 : ℝ) * u + (9006878669109616379704439254088237437635200547760148439789/2447234185213664898144255905968654160000000000000000000000 : ℝ)) * (u - (2952639/1688660 : ℝ)) ^ 2 + ((5005304278664899360413914544924965767918831445778539/33060371833623258935202233425384220270604800000000000000000000000 : ℝ) * u + (358531387323200069952573980996571535243366536138342451331731/6978465937570781554189825437013664675269937696000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


-- derivative k2 c=42023014062291/500000000000000 b=29/20
set_option maxHeartbeats 4000000 in
lemma tighten_negative_deriv_poly_nonneg_m2_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (42023014062291/250000000000000 : ℝ) * u ^ 5 + (-357976985937709/100000000000000 : ℝ) * u + (2542023014062291/500000000000000 : ℝ) := by
  have hcert :
      (42023014062291/250000000000000 : ℝ) * u ^ 5 + (-357976985937709/100000000000000 : ℝ) * u + (2542023014062291/500000000000000 : ℝ) =
        ((42023014062291/250000000000000 : ℝ) * u ^ 3 + (1218667407806439/2500000000000000 : ℝ) * u ^ 2 + (106024064479160193/100000000000000000 : ℝ) * u + (1024899289965215199/500000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((1083920533974520771/8000000000000000000 : ℝ) * u + (154868902764170417641/200000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


-- boundary k3 c=78414694767693/1000000000000000 a=3045967/1722652
set_option maxHeartbeats 4000000 in
lemma tighten_negative_boundary_poly_nonneg_m2_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (78414694767693/1000000000000000 : ℝ) * u ^ 9 + (-3451097136626149/1000000000000000 : ℝ) * u ^ 5 + (5078414694767693/1000000000000000 : ℝ) * u ^ 4 + (-2764755915696921/250000000000000 : ℝ) * u + (4078414694767693/250000000000000 : ℝ) := by
  have hcert :
      (78414694767693/1000000000000000 : ℝ) * u ^ 9 + (-3451097136626149/1000000000000000 : ℝ) * u ^ 5 + (5078414694767693/1000000000000000 : ℝ) * u ^ 4 + (-2764755915696921/250000000000000 : ℝ) * u + (4078414694767693/250000000000000 : ℝ) =
        ((78414694767693/1000000000000000 : ℝ) * u ^ 7 + (238848572577465544131/861326000000000000000 : ℝ) * u ^ 6 + (2182574610204194973180209031/2967529913104000000000000000 : ℝ) * u ^ 5 + (2216016745906613716624267253842659/1278005334967107952000000000000000 : ℝ) * u ^ 4 + (3358401196944248237134449913212315407681/8806233785167033790914816000000000000000 : ℝ) * u ^ 3 + (7629518414475553143143570355813348778438850313/7585038121242780546993494806016000000000000000 : ℝ) * u ^ 2 + (2471923381665503121061349864160096630758427054716083/1045310487170809471587155025165845954560000000000000 : ℝ) * u + (29362225775738338589108518441170651303156044454162721989667/5627206879205528993276736807537483954108416000000000000000 : ℝ)) * (u - (3045967/1722652 : ℝ)) ^ 2 + ((135143989198210244203504966452847727166375734120271729/15509950695803460690121851543964898893620433662771200000000000000 : ℝ) * u + (38493118783225022743994226036785713918904421765951585004889/3339780948253402895594973475739277626111628411255016652800000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


-- derivative k3 c=78414694767693/1000000000000000 b=3/2
set_option maxHeartbeats 4000000 in
lemma tighten_negative_deriv_poly_nonneg_m2_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (78414694767693/500000000000000 : ℝ) * u ^ 5 + (-3451097136626149/1000000000000000 : ℝ) * u + (5078414694767693/1000000000000000 : ℝ) := by
  have hcert :
      (78414694767693/500000000000000 : ℝ) * u ^ 5 + (-3451097136626149/1000000000000000 : ℝ) * u + (5078414694767693/1000000000000000 : ℝ) =
        ((78414694767693/500000000000000 : ℝ) * u ^ 3 + (235244084303079/500000000000000 : ℝ) * u ^ 2 + (2117196758727711/2000000000000000 : ℝ) * u + (2117196758727711/1000000000000000 : ℝ)) * (u - (3/2 : ℝ)) ^ 2 + ((4149174287906473/8000000000000000 : ℝ) * u + (1258887950521373/4000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


lemma tighten_negative_cleared_poly_nonneg_m2_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (45360809206407/500000000000000 : ℝ) * u * X ^ 2 +
      (((45360809206407/500000000000000 : ℝ) - 4) * u + ((45360809206407/500000000000000 : ℝ) + 5)) * X +
      ((45360809206407/500000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tighten_negative_boundary_poly_nonneg_m2_k1 hu
  have hD := tighten_negative_deriv_poly_nonneg_m2_k1 hu
  have hprod : 0 ≤ ((45360809206407/250000000000000 : ℝ) * u ^ 5 + (-1863917572380779/500000000000000 : ℝ) * u + (2545360809206407/500000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (45360809206407/500000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (45360809206407/500000000000000 : ℝ) * u * X ^ 2 +
      (((45360809206407/500000000000000 : ℝ) - 4) * u + ((45360809206407/500000000000000 : ℝ) + 5)) * X +
      ((45360809206407/500000000000000 : ℝ) + 1) =
      ((45360809206407/500000000000000 : ℝ) * u ^ 9 + (-1863917572380779/500000000000000 : ℝ) * u ^ 5 + (2545360809206407/500000000000000 : ℝ) * u ^ 4 + (-954639190793593/250000000000000 : ℝ) * u + (1545360809206407/250000000000000 : ℝ)) +
        ((45360809206407/250000000000000 : ℝ) * u ^ 5 + (-1863917572380779/500000000000000 : ℝ) * u + (2545360809206407/500000000000000 : ℝ)) * v +
        (45360809206407/500000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tighten_negative_five_k1_le_m2 {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (45360809206407/500000000000000 : ℝ) := by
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
  have hpoly := tighten_negative_cleared_poly_nonneg_m2_k1 hu hX
  have hdiff : (45360809206407/500000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (45360809206407/500000000000000 : ℝ) * u * X ^ 2 +
      (((45360809206407/500000000000000 : ℝ) - 4) * u + ((45360809206407/500000000000000 : ℝ) + 5)) * X +
      ((45360809206407/500000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (45360809206407/500000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


lemma tighten_negative_cleared_poly_nonneg_m2_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (42023014062291/500000000000000 : ℝ) * u * X ^ 2 +
      (((42023014062291/500000000000000 : ℝ) - 4) * u + ((42023014062291/500000000000000 : ℝ) + 5)) * X +
      ((42023014062291/500000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tighten_negative_boundary_poly_nonneg_m2_k2 hu
  have hD := tighten_negative_deriv_poly_nonneg_m2_k2 hu
  have hprod : 0 ≤ ((42023014062291/250000000000000 : ℝ) * u ^ 5 + (-357976985937709/100000000000000 : ℝ) * u + (2542023014062291/500000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (42023014062291/500000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (42023014062291/500000000000000 : ℝ) * u * X ^ 2 +
      (((42023014062291/500000000000000 : ℝ) - 4) * u + ((42023014062291/500000000000000 : ℝ) + 5)) * X +
      ((42023014062291/500000000000000 : ℝ) + 1) =
      ((42023014062291/500000000000000 : ℝ) * u ^ 9 + (-357976985937709/100000000000000 : ℝ) * u ^ 5 + (2542023014062291/500000000000000 : ℝ) * u ^ 4 + (-1873930957813127/250000000000000 : ℝ) * u + (5626069042186873/500000000000000 : ℝ)) +
        ((42023014062291/250000000000000 : ℝ) * u ^ 5 + (-357976985937709/100000000000000 : ℝ) * u + (2542023014062291/500000000000000 : ℝ)) * v +
        (42023014062291/500000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tighten_negative_five_k2_le_m2 {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (42023014062291/500000000000000 : ℝ) := by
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
  have hpoly := tighten_negative_cleared_poly_nonneg_m2_k2 hu hX
  have hdiff : (42023014062291/500000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (42023014062291/500000000000000 : ℝ) * u * X ^ 2 +
      (((42023014062291/500000000000000 : ℝ) - 4) * u + ((42023014062291/500000000000000 : ℝ) + 5)) * X +
      ((42023014062291/500000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (42023014062291/500000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


lemma tighten_negative_cleared_poly_nonneg_m2_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (78414694767693/1000000000000000 : ℝ) * u * X ^ 2 +
      (((78414694767693/1000000000000000 : ℝ) - 4) * u + ((78414694767693/1000000000000000 : ℝ) + 5)) * X +
      ((78414694767693/1000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tighten_negative_boundary_poly_nonneg_m2_k3 hu
  have hD := tighten_negative_deriv_poly_nonneg_m2_k3 hu
  have hprod : 0 ≤ ((78414694767693/500000000000000 : ℝ) * u ^ 5 + (-3451097136626149/1000000000000000 : ℝ) * u + (5078414694767693/1000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (78414694767693/1000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (78414694767693/1000000000000000 : ℝ) * u * X ^ 2 +
      (((78414694767693/1000000000000000 : ℝ) - 4) * u + ((78414694767693/1000000000000000 : ℝ) + 5)) * X +
      ((78414694767693/1000000000000000 : ℝ) + 1) =
      ((78414694767693/1000000000000000 : ℝ) * u ^ 9 + (-3451097136626149/1000000000000000 : ℝ) * u ^ 5 + (5078414694767693/1000000000000000 : ℝ) * u ^ 4 + (-2764755915696921/250000000000000 : ℝ) * u + (4078414694767693/250000000000000 : ℝ)) +
        ((78414694767693/500000000000000 : ℝ) * u ^ 5 + (-3451097136626149/1000000000000000 : ℝ) * u + (5078414694767693/1000000000000000 : ℝ)) * v +
        (78414694767693/1000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tighten_negative_five_k3_le_m2 {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (78414694767693/1000000000000000 : ℝ) := by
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
  have hpoly := tighten_negative_cleared_poly_nonneg_m2_k3 hu hX
  have hdiff : (78414694767693/1000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (78414694767693/1000000000000000 : ℝ) * u * X ^ 2 +
      (((78414694767693/1000000000000000 : ℝ) - 4) * u + ((78414694767693/1000000000000000 : ℝ) + 5)) * X +
      ((78414694767693/1000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (78414694767693/1000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


variable {A : Type} [DecidableEq A]

/-- Ordered sum of three negative exponent-five coefficients with two
positive entries, tightened bounds sum `253182341305089/1000000000000000`. -/
lemma sum_neg_menuCoeff_five_le_tighten_m2_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (253182341305089/1000000000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (45360809206407/500000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (45360809206407/500000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k1_le_m2 hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (42023014062291/500000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (42023014062291/500000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k2_le_m2 hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (78414694767693/1000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (78414694767693/1000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k3_le_m2 hu hY0 hX hY
  have hx_bound : -f x ≤ (45360809206407/500000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (42023014062291/500000000000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (78414694767693/1000000000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (45360809206407/500000000000000 : ℝ) + (42023014062291/500000000000000 : ℝ) + (78414694767693/1000000000000000 : ℝ) = (253182341305089/1000000000000000 : ℝ) := by norm_num
  linarith


/-- The five-action exponent-five absolute-coefficient cap `753182341305089/500000000000000`. -/
lemma sum_abs_menuCoeff_five_le_tighten_m2 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (753182341305089/500000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (753182341305089/500000000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (753182341305089/500000000000000 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (753182341305089/500000000000000 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (253182341305089/1000000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_tighten_m2_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (253182341305089/1000000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((253182341305089/1000000000000000 : ℝ) : ℝ) = (753182341305089/500000000000000 : ℝ) := by norm_num
      linarith


/-! ## Packaging the tightened cap `753182341305089/500000000000000` -/

lemma menuMeanBound_fin_five_five_dual_m2 :
    MenuMeanBound (Fin 5) 5 5 (753182341305089/500000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighten_m2 ht hcard hq

lemma universalMenuBound_five_five_dual_m2 :
    UniversalMenuBound 5 5 (753182341305089/500000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighten_m2 ht hcard hq

lemma sharpMenuConstant_five_five_le_dual_m2 :
    sharpMenuConstant 5 5 ≤ (753182341305089/500000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_dual_m2

theorem sharpMenuConstant_five_five_bracket_dual_m2 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (753182341305089/500000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_dual_m2⟩

lemma sharpMenuConstant_five_five_bracket_dual_m2_width :
    0 < (753182341305089/500000000000000 : ℝ) - 646771187982277 / 488804488366149 ∧
      (753182341305089/500000000000000 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_dual_m2_lt_m7 :
    (753182341305089/500000000000000 : ℝ) < (753182341305339/500000000000000 : ℝ) := by
  norm_num

lemma cap_dual_m2_improvement :
    (753182341305339/500000000000000 : ℝ) - (753182341305089/500000000000000 : ℝ) = 1/2000000000000 := by
  norm_num

lemma sharpMenuConstant_five_five_lt_dual_m2 :
    sharpMenuConstant 5 5 < (753182341305339/500000000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_dual_m2
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveScalarDualTightenM2
