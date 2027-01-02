import Trial.Rules.RoughCapSixFiveOrderedSlackM1Tighten

/-!
# Six-action exponent-five cap: 20-digit ordered-slack refinement

All four ordered scalar bounds are sharpened to 20-decimal rational ceilings
of their scalar maxima, with exact square-plus-linear certificates whose
quotient and remainder coefficients are all strictly positive.  The resulting
cap is `41339017791418670321/25000000000000000000`, strictly below the prior
cap `8267803558283739/5000000000000000` by `24679/25000000000000000000`.
-/

namespace SafeAgents.Rough.Cap4.SixFiveOrderedSlackM1Refine

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

noncomputable def sixFiveOrderedSlackM1RefineNegativeSum : ℝ :=
  (16339017791418670321 / 50000000000000000000 : ℝ)

noncomputable def sixFiveOrderedSlackM1RefineAbsCap : ℝ :=
  (41339017791418670321 / 25000000000000000000 : ℝ)

lemma sixFiveOrderedSlackM1RefineAbsCap_eq :
    sixFiveOrderedSlackM1RefineAbsCap = 1 + 2 * sixFiveOrderedSlackM1RefineNegativeSum := by
  norm_num [sixFiveOrderedSlackM1RefineAbsCap, sixFiveOrderedSlackM1RefineNegativeSum]

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Refine_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (4536080920635169529 / 50000000000000000000 : ℝ) * u ^ 9 +
      (-186391757238094491413 / 50000000000000000000 : ℝ) * u ^ 5 +
      (254536080920635169529 / 50000000000000000000 : ℝ) * u ^ 4 +
      (-95463919079364830471 / 25000000000000000000 : ℝ) * u +
      (154536080920635169529 / 25000000000000000000 : ℝ) := by
  have hcert :
      (4536080920635169529 / 50000000000000000000 : ℝ) * u ^ 9 +
      (-186391757238094491413 / 50000000000000000000 : ℝ) * u ^ 5 +
      (254536080920635169529 / 50000000000000000000 : ℝ) * u ^ 4 +
      (-95463919079364830471 / 25000000000000000000 : ℝ) * u +
      (154536080920635169529 / 25000000000000000000 : ℝ) =
        ((4536080920635169529 / 50000000000000000000 : ℝ) * u ^ 7 +
      (82711686095045885774628515303 / 263757164975000000000000000000 : ℝ) * u ^ 6 +
      (4524537681127252094509472607125565441963 / 5565427366051949340050000000000000000000 : ℝ) * u ^ 5 +
      (27500401554726661974896558707481314697226645492647 / 14679213439441437165039102247487500000000000000000 : ℝ) * u ^ 4 +
      (24739687185659509693875733558998913795962100055877871360429 / 77434954416999846283806295876329076335006250000000000000000 : ℝ) * u ^ 3 +
      (3915197753338434356504631710808477069959984242822890045015542230805507 / 6535687695038794688264812112766908922970115791649950000000000000000000 : ℝ) * u ^ 2 +
      (7697617456169824404058876318839313258925309549927406347509018190267967136637333 / 6895337830421699438471262979657759602066513591412274358402005000000000000000000 : ℝ) * u ^ 1 +
      (1505448992736421172320596614758054624204151809305620565098580696224006577781933289696887577 / 727477903078757901045091908608880707360459110501282796475599964062309950000000000000000000 : ℝ)) * (u - (18234173407 / 10550286599 : ℝ)) ^ 2 +
        ((1766452921334034369416163422658698160179932083009059480757084998327640089468362583 / 3837550185960220162480700629059803429627346208004572029982883365665735133234680025000000000000000000 : ℝ) * u + (28248658060424174140733441699065549786222169797837745273855090784394244535470315804483049669 / 80974508599852137454619476885801028186343260524488205637317281144326444179298648379620969950000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Refine_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (4536080920635169529 / 25000000000000000000 : ℝ) * u ^ 5 +
      (-186391757238094491413 / 50000000000000000000 : ℝ) * u +
      (254536080920635169529 / 50000000000000000000 : ℝ) := by
  have hcert :
      (4536080920635169529 / 25000000000000000000 : ℝ) * u ^ 5 +
      (-186391757238094491413 / 50000000000000000000 : ℝ) * u +
      (254536080920635169529 / 50000000000000000000 : ℝ) =
        ((4536080920635169529 / 25000000000000000000 : ℝ) * u ^ 3 +
      (32292360074001771876951 / 62500000000000000000000 : ℝ) * u ^ 2 +
      (689667934100455841976042507 / 625000000000000000000000000 : ℝ) * u ^ 1 +
      (1636582007620381713009148869111 / 781250000000000000000000000000 : ℝ)) * (u - (7119 / 5000 : ℝ)) ^ 2 +
        ((1342484868591701599630799201209 / 3125000000000000000000000000000000 : ℝ) * u + (16485916973718941000506165840486593129 / 19531250000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Refine_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (2101150703109532673 / 25000000000000000000 : ℝ) * u ^ 9 +
      (-17898849296890467327 / 5000000000000000000 : ℝ) * u ^ 5 +
      (127101150703109532673 / 25000000000000000000 : ℝ) * u ^ 4 +
      (-93696547890671401981 / 12500000000000000000 : ℝ) * u +
      (281303452109328598019 / 25000000000000000000 : ℝ) := by
  have hcert :
      (2101150703109532673 / 25000000000000000000 : ℝ) * u ^ 9 +
      (-17898849296890467327 / 5000000000000000000 : ℝ) * u ^ 5 +
      (127101150703109532673 / 25000000000000000000 : ℝ) * u ^ 4 +
      (-93696547890671401981 / 12500000000000000000 : ℝ) * u +
      (281303452109328598019 / 25000000000000000000 : ℝ) =
        ((2101150703109532673 / 25000000000000000000 : ℝ) * u ^ 7 +
      (38988201489335744823882071781 / 132653244385000000000000000000 : ℝ) * u ^ 6 +
      (2170353397007811563666245302132405765771 / 2815501319338645444516000000000000000000 : ℝ) * u ^ 5 +
      (13424100648020600197504852939766401120476257382429 / 7469707691610385214524958120853200000000000000000 : ℝ) * u ^ 4 +
      (13797976852542345542027158501397729486430645727389551839436913 / 39635238395988265762654796851497196172371280000000000000000000 : ℝ) * u ^ 3 +
      (4243382749096988022736664805085237834746038685452423243498006863449303851 / 5257742965200766821805775173134186116995853990795262800000000000000000000 : ℝ) * u ^ 2 +
      (196184593715575239721424626056015087776030034164168113345955114543405798747970728763 / 111593065996206699488384198567381580380148035435638645873391900480000000000000000000 : ℝ) * u ^ 1 +
      (544821036318428430844792475392784334921672838245559594736310569456919335574514270543702334613 / 148031822552662407902068835613312356717152985471214132295935275432530388048000000000000000000 : ℝ)) * (u - (92778212985 / 53061297754 : ℝ)) ^ 2 +
        ((3865370050379306957791242181026411482849922861342519140322957786903086342221354603993 / 1570952122706822474226855391816409233195263304251625813929473858727499211573618168838400000000000000000000 : ℝ) * u + (24685750981165498861172849753455585247223971570860185490483354096544347832310325394210105782166467 / 10419594792528131469021270611033853153211085876165676431438051646812395901638499568479823338619200000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Refine_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (2101150703109532673 / 12500000000000000000 : ℝ) * u ^ 5 +
      (-17898849296890467327 / 5000000000000000000 : ℝ) * u +
      (127101150703109532673 / 25000000000000000000 : ℝ) := by
  have hcert :
      (2101150703109532673 / 12500000000000000000 : ℝ) * u ^ 5 +
      (-17898849296890467327 / 5000000000000000000 : ℝ) * u +
      (127101150703109532673 / 25000000000000000000 : ℝ) =
        ((2101150703109532673 / 12500000000000000000 : ℝ) * u ^ 3 +
      (15092565500435773190159 / 31250000000000000000000 : ℝ) * u ^ 2 +
      (325229693968890476474736291 / 312500000000000000000000000 : ℝ) * u ^ 1 +
      (778708297259513430839343592751 / 390625000000000000000000000000 : ℝ)) * (u - (7183 / 5000 : ℝ)) ^ 2 +
        ((71293936813934031505026730433 / 1562500000000000000000000000000000 : ℝ) * u + (9471051607940205834167011892995299761 / 9765625000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Refine_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1568293895352202237 / 20000000000000000000 : ℝ) * u ^ 9 +
      (-69021942732534584341 / 20000000000000000000 : ℝ) * u ^ 5 +
      (101568293895352202237 / 20000000000000000000 : ℝ) * u ^ 4 +
      (-55295118313943393289 / 5000000000000000000 : ℝ) * u +
      (81568293895352202237 / 5000000000000000000 : ℝ) := by
  have hcert :
      (1568293895352202237 / 20000000000000000000 : ℝ) * u ^ 9 +
      (-69021942732534584341 / 20000000000000000000 : ℝ) * u ^ 5 +
      (101568293895352202237 / 20000000000000000000 : ℝ) * u ^ 4 +
      (-55295118313943393289 / 5000000000000000000 : ℝ) * u +
      (81568293895352202237 / 5000000000000000000 : ℝ) =
        ((1568293895352202237 / 20000000000000000000 : ℝ) * u ^ 7 +
      (63504679835792786576040321531 / 229007991440000000000000000000 : ℝ) * u ^ 6 +
      (7714455255481685356935849349641300342759 / 10488932028676622654720000000000000000000 : ℝ) * u ^ 5 +
      (104126744049439886671498923940771756611876189879339 / 60051231405947945886005695889920000000000000000000 : ℝ) * u ^ 4 +
      (2097852316509215779076948364823728757370159624403816994386449 / 5500884755109914542619190248060017016913920000000000000000000 : ℝ) * u ^ 3 +
      (63356699672889736337535887863512885330642889809925222065718888732357649 / 62987328445531890291763351775372992680783866328842240000000000000000000 : ℝ) * u ^ 2 +
      (6822185434536547487694096298903240428459938595521198053637593184130424990261715067 / 2884920314696567127636632153176065422129626862545121584606085120000000000000000000 : ℝ) * u ^ 1 +
      (8618279212459466719279741868109073043389020438217963210265392488394049864301424801090500687 / 1651674516832783877407988108912432897509853937770318151153073942332178432000000000000000000 : ℝ)) * (u - (40492843863 / 22900799144 : ℝ)) ^ 2 +
        ((130958259533986421094691436363476986321123234730867868084552396597796423533519393061 / 1512986654450033224435274200933760882810044111586221247381359134061178287968034488320000000000000000000 : ℝ) * u + (13330649578861948669675263767303936102042875174397375827958297225895711193267823946453160631109 / 4331075435139093082114860913018644403219617813151997003028205187358101622591218713685141749760000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Refine_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1568293895352202237 / 10000000000000000000 : ℝ) * u ^ 5 +
      (-69021942732534584341 / 20000000000000000000 : ℝ) * u +
      (101568293895352202237 / 20000000000000000000 : ℝ) := by
  have hcert :
      (1568293895352202237 / 10000000000000000000 : ℝ) * u ^ 5 +
      (-69021942732534584341 / 20000000000000000000 : ℝ) * u +
      (101568293895352202237 / 20000000000000000000 : ℝ) =
        ((1568293895352202237 / 10000000000000000000 : ℝ) * u ^ 3 +
      (4543347414835329880589 / 10000000000000000000000 : ℝ) * u ^ 2 +
      (39486232382333851992198999 / 40000000000000000000000000 : ℝ) * u ^ 1 +
      (38130538403873723073800166701 / 20000000000000000000000000000 : ℝ)) * (u - (2897 / 2000 : ℝ)) ^ 2 +
        ((29061383966840799199082932797 / 32000000000000000000000000000000 : ℝ) * u + (86258475798212565815317056743687091 / 80000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Refine_boundary_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (7359801452367859707 / 100000000000000000000 : ℝ) * u ^ 9 +
      (-333761786928689262637 / 100000000000000000000 : ℝ) * u ^ 5 +
      (507359801452367859707 / 100000000000000000000 : ℝ) * u ^ 4 +
      (-72640198547632140293 / 5000000000000000000 : ℝ) * u +
      (427359801452367859707 / 20000000000000000000 : ℝ) := by
  have hcert :
      (7359801452367859707 / 100000000000000000000 : ℝ) * u ^ 9 +
      (-333761786928689262637 / 100000000000000000000 : ℝ) * u ^ 5 +
      (507359801452367859707 / 100000000000000000000 : ℝ) * u ^ 4 +
      (-72640198547632140293 / 5000000000000000000 : ℝ) * u +
      (427359801452367859707 / 20000000000000000000 : ℝ) =
        ((7359801452367859707 / 100000000000000000000 : ℝ) * u ^ 7 +
      (126712496754401077790209946151 / 481694203550000000000000000000 : ℝ) * u ^ 6 +
      (6544764938693451550730408522946337374729 / 9281172229346753304100000000000000000000 : ℝ) * u ^ 5 +
      (37560048841883778886684142705526341534885529413199 / 22353434325127811347983902247775000000000000000000 : ℝ) * u ^ 4 +
      (179148377970609439588852113603251069979715902395749123970869 / 430700789753986913568870307658521335384050000000000000000000 : ℝ) * u ^ 3 +
      (9907335235058694130193259133931627807343009098578413091252635658494821 / 8298642955556109070747186836832596000740095924935100000000000000000000 : ℝ) * u ^ 2 +
      (4195353743853392945188013579152778964499885492730462475312820563696320362949349 / 1427645788936577859346605988132543262591219898968647707121287500000000000000000 : ℝ) * u ^ 1 +
      (1030622720508612371942429243151188870498963807512848458621679969251596551747182750307380151 / 154042269080742845246198114046213224030994343974281586109320183006127820000000000000000000 : ℝ)) * (u - (17216836293 / 9633884071 : ℝ)) ^ 2 +
        ((1302251362725515652261771237183416441222045978581067943853682484592616497910005057 / 3710063405894160774161415210550137342154377051762315515217986439253849251219888050000000000000000000 : ℝ) * u + (22439019674532616430982242811148146043262042348328455554465592672652685597995503187985513359 / 7148464149688752598821337275947215857488665980380182784026943529964333485352511360659650310000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Refine_deriv_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (7359801452367859707 / 50000000000000000000 : ℝ) * u ^ 5 +
      (-333761786928689262637 / 100000000000000000000 : ℝ) * u +
      (507359801452367859707 / 100000000000000000000 : ℝ) := by
  have hcert :
      (7359801452367859707 / 50000000000000000000 : ℝ) * u ^ 5 +
      (-333761786928689262637 / 100000000000000000000 : ℝ) * u +
      (507359801452367859707 / 100000000000000000000 : ℝ) =
        ((7359801452367859707 / 50000000000000000000 : ℝ) * u ^ 3 +
      (107401582594404176704251 / 250000000000000000000000 : ℝ) * u ^ 2 +
      (4701933884400420451935404529 / 5000000000000000000000000000 : ℝ) * u ^ 1 +
      (22871773725018445218364452763899 / 12500000000000000000000000000000 : ℝ)) * (u - (14593 / 10000 : ℝ)) ^ 2 +
        ((6007040504908434592459183578107 / 100000000000000000000000000000000000 : ℝ) * u + (1471324100762147707889751243134044684549 / 1250000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma orderedSlackM1Refine_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (4536080920635169529 / 50000000000000000000 : ℝ) * u * X ^ 2 +
      ((((4536080920635169529 / 50000000000000000000 : ℝ)) - 4) * u + (((4536080920635169529 / 50000000000000000000 : ℝ)) + 5)) * X +
      (((4536080920635169529 / 50000000000000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := orderedSlackM1Refine_boundary_poly_nonneg_k1 hu
  have hD := orderedSlackM1Refine_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((4536080920635169529 / 25000000000000000000 : ℝ) * u ^ 5 +
      (-186391757238094491413 / 50000000000000000000 : ℝ) * u +
      (254536080920635169529 / 50000000000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (4536080920635169529 / 50000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (4536080920635169529 / 50000000000000000000 : ℝ) * u * X ^ 2 +
      ((((4536080920635169529 / 50000000000000000000 : ℝ)) - 4) * u + (((4536080920635169529 / 50000000000000000000 : ℝ)) + 5)) * X +
      (((4536080920635169529 / 50000000000000000000 : ℝ)) + 1) =
      ((4536080920635169529 / 50000000000000000000 : ℝ) * u ^ 9 +
      (-186391757238094491413 / 50000000000000000000 : ℝ) * u ^ 5 +
      (254536080920635169529 / 50000000000000000000 : ℝ) * u ^ 4 +
      (-95463919079364830471 / 25000000000000000000 : ℝ) * u +
      (154536080920635169529 / 25000000000000000000 : ℝ)) +
        (((4536080920635169529 / 25000000000000000000 : ℝ) * u ^ 5 +
      (-186391757238094491413 / 50000000000000000000 : ℝ) * u +
      (254536080920635169529 / 50000000000000000000 : ℝ)) * v) +
        (4536080920635169529 / 50000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma orderedSlackM1Refine_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (2101150703109532673 / 25000000000000000000 : ℝ) * u * X ^ 2 +
      ((((2101150703109532673 / 25000000000000000000 : ℝ)) - 4) * u + (((2101150703109532673 / 25000000000000000000 : ℝ)) + 5)) * X +
      (((2101150703109532673 / 25000000000000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := orderedSlackM1Refine_boundary_poly_nonneg_k2 hu
  have hD := orderedSlackM1Refine_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((2101150703109532673 / 12500000000000000000 : ℝ) * u ^ 5 +
      (-17898849296890467327 / 5000000000000000000 : ℝ) * u +
      (127101150703109532673 / 25000000000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (2101150703109532673 / 25000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (2101150703109532673 / 25000000000000000000 : ℝ) * u * X ^ 2 +
      ((((2101150703109532673 / 25000000000000000000 : ℝ)) - 4) * u + (((2101150703109532673 / 25000000000000000000 : ℝ)) + 5)) * X +
      (((2101150703109532673 / 25000000000000000000 : ℝ)) + 1) =
      ((2101150703109532673 / 25000000000000000000 : ℝ) * u ^ 9 +
      (-17898849296890467327 / 5000000000000000000 : ℝ) * u ^ 5 +
      (127101150703109532673 / 25000000000000000000 : ℝ) * u ^ 4 +
      (-93696547890671401981 / 12500000000000000000 : ℝ) * u +
      (281303452109328598019 / 25000000000000000000 : ℝ)) +
        (((2101150703109532673 / 12500000000000000000 : ℝ) * u ^ 5 +
      (-17898849296890467327 / 5000000000000000000 : ℝ) * u +
      (127101150703109532673 / 25000000000000000000 : ℝ)) * v) +
        (2101150703109532673 / 25000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma orderedSlackM1Refine_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (1568293895352202237 / 20000000000000000000 : ℝ) * u * X ^ 2 +
      ((((1568293895352202237 / 20000000000000000000 : ℝ)) - 4) * u + (((1568293895352202237 / 20000000000000000000 : ℝ)) + 5)) * X +
      (((1568293895352202237 / 20000000000000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := orderedSlackM1Refine_boundary_poly_nonneg_k3 hu
  have hD := orderedSlackM1Refine_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((1568293895352202237 / 10000000000000000000 : ℝ) * u ^ 5 +
      (-69021942732534584341 / 20000000000000000000 : ℝ) * u +
      (101568293895352202237 / 20000000000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (1568293895352202237 / 20000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (1568293895352202237 / 20000000000000000000 : ℝ) * u * X ^ 2 +
      ((((1568293895352202237 / 20000000000000000000 : ℝ)) - 4) * u + (((1568293895352202237 / 20000000000000000000 : ℝ)) + 5)) * X +
      (((1568293895352202237 / 20000000000000000000 : ℝ)) + 1) =
      ((1568293895352202237 / 20000000000000000000 : ℝ) * u ^ 9 +
      (-69021942732534584341 / 20000000000000000000 : ℝ) * u ^ 5 +
      (101568293895352202237 / 20000000000000000000 : ℝ) * u ^ 4 +
      (-55295118313943393289 / 5000000000000000000 : ℝ) * u +
      (81568293895352202237 / 5000000000000000000 : ℝ)) +
        (((1568293895352202237 / 10000000000000000000 : ℝ) * u ^ 5 +
      (-69021942732534584341 / 20000000000000000000 : ℝ) * u +
      (101568293895352202237 / 20000000000000000000 : ℝ)) * v) +
        (1568293895352202237 / 20000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma orderedSlackM1Refine_cleared_poly_nonneg_k4 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 4 ≤ X) :
    0 ≤ (7359801452367859707 / 100000000000000000000 : ℝ) * u * X ^ 2 +
      ((((7359801452367859707 / 100000000000000000000 : ℝ)) - 4) * u + (((7359801452367859707 / 100000000000000000000 : ℝ)) + 5)) * X +
      (((7359801452367859707 / 100000000000000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := orderedSlackM1Refine_boundary_poly_nonneg_k4 hu
  have hD := orderedSlackM1Refine_deriv_poly_nonneg_k4 hu
  have hprod : 0 ≤ ((7359801452367859707 / 50000000000000000000 : ℝ) * u ^ 5 +
      (-333761786928689262637 / 100000000000000000000 : ℝ) * u +
      (507359801452367859707 / 100000000000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (7359801452367859707 / 100000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (7359801452367859707 / 100000000000000000000 : ℝ) * u * X ^ 2 +
      ((((7359801452367859707 / 100000000000000000000 : ℝ)) - 4) * u + (((7359801452367859707 / 100000000000000000000 : ℝ)) + 5)) * X +
      (((7359801452367859707 / 100000000000000000000 : ℝ)) + 1) =
      ((7359801452367859707 / 100000000000000000000 : ℝ) * u ^ 9 +
      (-333761786928689262637 / 100000000000000000000 : ℝ) * u ^ 5 +
      (507359801452367859707 / 100000000000000000000 : ℝ) * u ^ 4 +
      (-72640198547632140293 / 5000000000000000000 : ℝ) * u +
      (427359801452367859707 / 20000000000000000000 : ℝ)) +
        (((7359801452367859707 / 50000000000000000000 : ℝ) * u ^ 5 +
      (-333761786928689262637 / 100000000000000000000 : ℝ) * u +
      (507359801452367859707 / 100000000000000000000 : ℝ)) * v) +
        (7359801452367859707 / 100000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma orderedSlackM1Refine_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (4536080920635169529 / 50000000000000000000 : ℝ) := by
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
  have hpoly := orderedSlackM1Refine_cleared_poly_nonneg_k1 hu hX
  have hdiff : (4536080920635169529 / 50000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (4536080920635169529 / 50000000000000000000 : ℝ) * u * X ^ 2 +
      ((((4536080920635169529 / 50000000000000000000 : ℝ)) - 4) * u + (((4536080920635169529 / 50000000000000000000 : ℝ)) + 5)) * X +
      (((4536080920635169529 / 50000000000000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ (4536080920635169529 / 50000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

lemma orderedSlackM1Refine_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (2101150703109532673 / 25000000000000000000 : ℝ) := by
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
  have hpoly := orderedSlackM1Refine_cleared_poly_nonneg_k2 hu hX
  have hdiff : (2101150703109532673 / 25000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (2101150703109532673 / 25000000000000000000 : ℝ) * u * X ^ 2 +
      ((((2101150703109532673 / 25000000000000000000 : ℝ)) - 4) * u + (((2101150703109532673 / 25000000000000000000 : ℝ)) + 5)) * X +
      (((2101150703109532673 / 25000000000000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ (2101150703109532673 / 25000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

lemma orderedSlackM1Refine_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (1568293895352202237 / 20000000000000000000 : ℝ) := by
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
  have hpoly := orderedSlackM1Refine_cleared_poly_nonneg_k3 hu hX
  have hdiff : (1568293895352202237 / 20000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (1568293895352202237 / 20000000000000000000 : ℝ) * u * X ^ 2 +
      ((((1568293895352202237 / 20000000000000000000 : ℝ)) - 4) * u + (((1568293895352202237 / 20000000000000000000 : ℝ)) + 5)) * X +
      (((1568293895352202237 / 20000000000000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ (1568293895352202237 / 20000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

lemma orderedSlackM1Refine_negative_five_k4_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 4 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (7359801452367859707 / 100000000000000000000 : ℝ) := by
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
  have hpoly := orderedSlackM1Refine_cleared_poly_nonneg_k4 hu hX
  have hdiff : (7359801452367859707 / 100000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (7359801452367859707 / 100000000000000000000 : ℝ) * u * X ^ 2 +
      ((((7359801452367859707 / 100000000000000000000 : ℝ)) - 4) * u + (((7359801452367859707 / 100000000000000000000 : ℝ)) + 5)) * X +
      (((7359801452367859707 / 100000000000000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ (7359801452367859707 / 100000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

variable {A : Type} [DecidableEq A]


lemma sum_neg_menuCoeff_five_le_orderedSlackM1Refine_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤
      16339017791418670321 / 50000000000000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 16339017791418670321 / 50000000000000000000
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
  have hbound3 : -f a3 ≤ (7359801452367859707 / 100000000000000000000 : ℝ) := by
    rw [hf a3 ha3t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha3t (r := t.erase a3) (k := 4) (C := (7359801452367859707 / 100000000000000000000 : ℝ))
      (by intro d hd; exact hd) (by rw [ha3card]) hsmall3 ?_
    intro u X Y hu hY0 hX hY
    exact orderedSlackM1Refine_negative_five_k4_le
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
  have hbound2 : -f a2 ≤ (1568293895352202237 / 20000000000000000000 : ℝ) := by
    rw [hf a2 ha2t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha2t (r := (t.erase a3).erase a2) (k := 3)
      (C := (1568293895352202237 / 20000000000000000000 : ℝ)) hr2 (by rw [hr2card]) hr2q ?_
    intro u X Y hu hY0 hX hY
    exact orderedSlackM1Refine_negative_five_k3_le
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
  have hbound1 : -f a1 ≤ (2101150703109532673 / 25000000000000000000 : ℝ) := by
    rw [hf a1 ha1t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha1t (r := ((t.erase a3).erase a2).erase a1) (k := 2)
      (C := (2101150703109532673 / 25000000000000000000 : ℝ)) hr1 (by rw [hr1card]) hr1q ?_
    intro u X Y hu hY0 hX hY
    exact orderedSlackM1Refine_negative_five_k2_le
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
  have hbound0 : -f a0 ≤ (4536080920635169529 / 50000000000000000000 : ℝ) := by
    rw [hf a0 ha0t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha0t (r := p) (k := 1) (C := (4536080920635169529 / 50000000000000000000 : ℝ))
      hr0 (by rw [hp2']) hr0q ?_
    intro u X Y hu hY0 hX hY
    exact orderedSlackM1Refine_negative_five_k1_le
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
  have hconst : ((4536080920635169529 / 50000000000000000000 : ℝ) : ℝ) + (2101150703109532673 / 25000000000000000000 : ℝ) + (1568293895352202237 / 20000000000000000000 : ℝ) + (7359801452367859707 / 100000000000000000000 : ℝ) =
      16339017791418670321 / 50000000000000000000 := by
    norm_num
  linarith [hbound0, hbound1, hbound2, hbound3]

lemma sum_abs_menuCoeff_five_le_orderedSlackM1Refine {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ sixFiveOrderedSlackM1RefineAbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixFiveOrderedSlackM1RefineAbsCap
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
        sixFiveOrderedSlackM1RefineAbsCap := by
      norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap,
        sixFiveOrderedSlackM1RefineAbsCap]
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
      have hcap : (1 : ℝ) ≤ sixFiveOrderedSlackM1RefineAbsCap := by
        norm_num [sixFiveOrderedSlackM1RefineAbsCap]
      linarith
    · by_cases hn1 : n.card = 1
      · obtain ⟨x, hnx⟩ := Finset.card_eq_one.1 hn1
        have hx : x ∈ n := by rw [hnx]; simp
        obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
        have hneg_sum := SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_one
          ht hq hf hn1 hn_mem hp_mem hx hb hc hbc
        rw [habs]
        have hcap : 1 + 2 * (453609/5000000 : ℝ) ≤ sixFiveOrderedSlackM1RefineAbsCap := by
          norm_num [sixFiveOrderedSlackM1RefineAbsCap]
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
          have hcap : 1 + 2 * (873843/5000000 : ℝ) ≤ sixFiveOrderedSlackM1RefineAbsCap := by
            norm_num [sixFiveOrderedSlackM1RefineAbsCap]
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
            have hcap : 1 + 2 * (506367/2000000 : ℝ) ≤ sixFiveOrderedSlackM1RefineAbsCap := by
              norm_num [sixFiveOrderedSlackM1RefineAbsCap]
            linarith
          · have hn4 : n.card = 4 := by omega
            have hp2eq : p.card = 2 := by omega
            have hneg_sum := sum_neg_menuCoeff_five_le_orderedSlackM1Refine_of_four_neg_two_pos
              ht hcard hq hf (by simpa [n] using hn4) (by simpa [p] using hp2eq)
            rw [habs]
            have hcap : 1 + 2 * (16339017791418670321 / 50000000000000000000 : ℝ) =
                sixFiveOrderedSlackM1RefineAbsCap := by
              norm_num [sixFiveOrderedSlackM1RefineAbsCap]
            linarith

/-- The canonical finite six-action menu bound with the further tightened cap. -/
lemma menuMeanBound_fin_six_five_orderedSlackM1Refine :
    MenuMeanBound (Fin 6) 6 5 (41339017791418670321 / 25000000000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_orderedSlackM1Refine ht hcard hq

/-- The further tightened cap uniformly over all action types. -/
lemma universalMenuBound_six_five_orderedSlackM1Refine :
    UniversalMenuBound 6 5 (41339017791418670321 / 25000000000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_orderedSlackM1Refine ht hcard hq

lemma sharpMenuConstant_six_five_le_orderedSlackM1Refine :
    sharpMenuConstant 6 5 ≤ (41339017791418670321 / 25000000000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_five_orderedSlackM1Refine

theorem sharpMenuConstant_six_five_bracket_orderedSlackM1Refine :
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (41339017791418670321 / 25000000000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_five_le_orderedSlackM1Refine⟩

lemma sharpMenuConstant_six_five_bracket_orderedSlackM1Refine_width :
    0 < (41339017791418670321 / 25000000000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ∧
      (41339017791418670321 / 25000000000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue < 1 / 8 := by
  constructor <;>
    norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

lemma sharpMenuConstant_six_five_bracket_orderedSlackM1Refine_width_eq :
    sixFiveOrderedSlackM1RefineAbsCap -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue =
      1945416823932306839417 / 19425000000000000000000 := by
  norm_num [sixFiveOrderedSlackM1RefineAbsCap,
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

lemma sixFiveOrderedSlackM1RefineAbsCap_lt_orderedSlackM1Tighten :
    sixFiveOrderedSlackM1RefineAbsCap < (8267803558283739 / 5000000000000000 : ℝ) := by
  norm_num [sixFiveOrderedSlackM1RefineAbsCap]

lemma sixFiveOrderedSlackM1Refine_gap_orderedSlackM1Tighten :
    (8267803558283739 / 5000000000000000 : ℝ) - sixFiveOrderedSlackM1RefineAbsCap =
      24679 / 25000000000000000000 := by
  norm_num [sixFiveOrderedSlackM1RefineAbsCap]

theorem sharpMenuConstant_six_five_lt_orderedSlackM1Tighten_cap :
    sharpMenuConstant 6 5 < (8267803558283739 / 5000000000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_six_five_le_orderedSlackM1Refine
  norm_num

end SafeAgents.Rough.Cap4.SixFiveOrderedSlackM1Refine
