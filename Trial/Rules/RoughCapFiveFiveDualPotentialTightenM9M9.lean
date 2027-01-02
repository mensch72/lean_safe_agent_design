import Trial.Rules.RoughCapFiveFiveDualPotentialTightenM4M3

/-!
# Five-action exponent-five: a further exact scalar-envelope tightening (m9)

Each ordered negative scalar envelope is lowered by exactly `1/10^19` from
the audited cap proof `RoughCapFiveFiveDualPotentialTightenM4M3.lean`:
the first to `907216184127033959/10000000000000000000`, the middle to `840460281243813089/10000000000000000000`, and the third to
`784146947676101159/10000000000000000000`. Every boundary and derivative certificate below is an
exact quotient-plus-remainder identity. All quotient coefficients and both
linear-remainder coefficients are strictly positive, so `positivity` proves
nonnegativity on `u ≥ 0`.

Their sum is `2531823413046948207/10000000000000000000`, giving the explicit cap
`7531823413046948207/5000000000000000000`. This is strictly below the preceding cap
`753182341304694821/500000000000000000` by exactly `3/5000000000000000000`.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveDualPotentialTightenM9M9

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1
open SafeAgents.Rough.Cap4.FiveFiveScalarDualTightenM2Next

variable {A : Type} [DecidableEq A]

set_option maxHeartbeats 8000000 in
lemma variational_boundary_poly_nonneg_first {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (907216184127033959/10000000000000000000 : ℝ) * u ^ 9 + (-37278351447618898123/10000000000000000000 : ℝ) * u ^ 5 + (50907216184127033959/10000000000000000000 : ℝ) * u ^ 4 + (-19092783815872966041/5000000000000000000 : ℝ) * u + (30907216184127033959/5000000000000000000 : ℝ) := by
  have hcert :
      (907216184127033959/10000000000000000000 : ℝ) * u ^ 9 + (-37278351447618898123/10000000000000000000 : ℝ) * u ^ 5 + (50907216184127033959/10000000000000000000 : ℝ) * u ^ 4 + (-19092783815872966041/5000000000000000000 : ℝ) * u + (30907216184127033959/5000000000000000000 : ℝ) =
        ((907216184127033959/10000000000000000000 : ℝ) * u ^ 7 + (638254294637280182154709737/2035312677500000000000000000 : ℝ) * u ^ 6 + (1347094171434743143783325553836991573/1656999078076887602500000000000000000 : ℝ) * u ^ 5 + (315907297967206644337136700412238138279704713/168625561510785082855541534687500000000000000 : ℝ) * u ^ 4 + (1403529913477299898922425745197844536420846650306257957/4393033511596248731056276309469116810000000000000000000 : ℝ) * u ^ 3 + (2142486315282518160714169016420704622573220149488043949215721077/3576478719533675321504850855442162695248543510000000000000000000 : ℝ) * u ^ 2 + (406310048367100161806338747272286283604920887690193994941985426044965659/363962623933792813501385566191407680082846480965667401250000000000000000 : ℝ) * u + (1226377435534090437678633312510218846574248231339457339542177761900756822731490323/592622194102890747182210565347909954274785354396548243210083477500000000000000000 : ℝ)) * (u - (1407061086/814125071 : ℝ)) ^ 2 + (((49146866895837354185641584252629507003911115289113448116997645259358662611/192987434340076684341984090580326932490226552063140000263333791614245761000000000000000000 : ℝ)) * u + ((483615146194425792901592745258794498988233908077631161849689091014582638729752828913/785579543421113843926811930122895475584089492522445245986633208973235173927870155000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma variational_deriv_poly_nonneg_first {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (907216184127033959/5000000000000000000 : ℝ) * u ^ 5 + (-37278351447618898123/10000000000000000000 : ℝ) * u + (50907216184127033959/10000000000000000000 : ℝ) := by
  have hcert :
      (907216184127033959/5000000000000000000 : ℝ) * u ^ 5 + (-37278351447618898123/10000000000000000000 : ℝ) * u + (50907216184127033959/10000000000000000000 : ℝ) =
        ((907216184127033959/5000000000000000000 : ℝ) * u ^ 3 + (26309269339683984811/50000000000000000000 : ℝ) * u ^ 2 + (2288906432552506678557/2000000000000000000000 : ℝ) * u + (22126095514674231226051/10000000000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + (((45203146763650335587479/160000000000000000000000 : ℝ)) * u + ((1754840145809785122491109/4000000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_first {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (907216184127033959/10000000000000000000 : ℝ) * u * X ^ 2 +
      (((907216184127033959/10000000000000000000 : ℝ) - 4) * u + ((907216184127033959/10000000000000000000 : ℝ) + 5)) * X +
      ((907216184127033959/10000000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_first hu
  have hD := variational_deriv_poly_nonneg_first hu
  have hprod : 0 ≤ ((907216184127033959/5000000000000000000 : ℝ) * u ^ 5 + (-37278351447618898123/10000000000000000000 : ℝ) * u + (50907216184127033959/10000000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (907216184127033959/10000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (907216184127033959/10000000000000000000 : ℝ) * u * X ^ 2 +
      (((907216184127033959/10000000000000000000 : ℝ) - 4) * u + ((907216184127033959/10000000000000000000 : ℝ) + 5)) * X +
      ((907216184127033959/10000000000000000000 : ℝ) + 1) =
      (907216184127033959/10000000000000000000 : ℝ) * u ^ 9 + (-37278351447618898123/10000000000000000000 : ℝ) * u ^ 5 + (50907216184127033959/10000000000000000000 : ℝ) * u ^ 4 + (-19092783815872966041/5000000000000000000 : ℝ) * u + (30907216184127033959/5000000000000000000 : ℝ) +
        ((907216184127033959/5000000000000000000 : ℝ) * u ^ 5 + (-37278351447618898123/10000000000000000000 : ℝ) * u + (50907216184127033959/10000000000000000000 : ℝ)) * v +
        (907216184127033959/10000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_first_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (907216184127033959/10000000000000000000 : ℝ) := by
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
  have hpoly := variational_cleared_poly_nonneg_first hu hX
  have hdiff : (907216184127033959/10000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (907216184127033959/10000000000000000000 : ℝ) * u * X ^ 2 +
      (((907216184127033959/10000000000000000000 : ℝ) - 4) * u + ((907216184127033959/10000000000000000000 : ℝ) + 5)) * X +
      ((907216184127033959/10000000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (907216184127033959/10000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

set_option maxHeartbeats 8000000 in
lemma variational_boundary_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (840460281243813089/10000000000000000000 : ℝ) * u ^ 9 + (-7159539718756186911/2000000000000000000 : ℝ) * u ^ 5 + (50840460281243813089/10000000000000000000 : ℝ) * u ^ 4 + (-37478619156268560733/5000000000000000000 : ℝ) * u + (112521380843731439267/10000000000000000000 : ℝ) := by
  have hcert :
      (840460281243813089/10000000000000000000 : ℝ) * u ^ 9 + (-7159539718756186911/2000000000000000000 : ℝ) * u ^ 5 + (50840460281243813089/10000000000000000000 : ℝ) * u ^ 4 + (-37478619156268560733/5000000000000000000 : ℝ) * u + (112521380843731439267/10000000000000000000 : ℝ) =
        ((840460281243813089/10000000000000000000 : ℝ) * u ^ 7 + (2222401795807890871147737343/7561487765000000000000000000 : ℝ) * u ^ 6 + (17629874435115656185860204689132001123/22870438888097878090000000000000000000 : ℝ) * u ^ 5 + (15539367922889606912313522795545564273598795967/8646727191626615464999828442500000000000000000 : ℝ) * u ^ 4 + (1820886747443829010648064761917961853590230381132850369/5230569749342197062956479079605020481000000000000000000 : ℝ) * u ^ 3 + (12768182994049162421991790351675074767451695313284746646366703149/15820355665452055955905740515164729359862365986000000000000000000 : ℝ) * u ^ 2 + (10515288449852088619842118305210991074889339949791855308444098334462824601/5981271290113207715233831819934144900706778124354558064500000000000000000 : ℝ) * u + (26632965052497174657267611237494831644804773181090614707168582502613135082903518863/7236369548693885696583075747279955163589030822380262292271812934800000000000000000 : ℝ)) * (u - (2644267487/1512297553 : ℝ)) ^ 2 + (((5483235042405914418651195971902646950753999008119204156039486822475371744361/68397149756834235531276786961407016249033787564545301875630209451073678402500000000000000000 : ℝ)) * u + ((38445953230794367339017728195114660701254583508072395677032761603261609502122375231959/103436842209434959420575539887438136110445035548183689584161876085736197070809699082500000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma variational_deriv_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (840460281243813089/5000000000000000000 : ℝ) * u ^ 5 + (-7159539718756186911/2000000000000000000 : ℝ) * u + (50840460281243813089/10000000000000000000 : ℝ) := by
  have hcert :
      (840460281243813089/5000000000000000000 : ℝ) * u ^ 5 + (-7159539718756186911/2000000000000000000 : ℝ) * u + (50840460281243813089/10000000000000000000 : ℝ) =
        ((840460281243813089/5000000000000000000 : ℝ) * u ^ 3 + (24373348156070579581/50000000000000000000 : ℝ) * u ^ 2 + (2120481289578140423547/2000000000000000000000 : ℝ) * u + (20497985799255357427621/10000000000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + (((21678410677910412521009/160000000000000000000000 : ℝ)) * u + ((3097378055323769638970739/4000000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_middle {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (840460281243813089/10000000000000000000 : ℝ) * u * X ^ 2 +
      (((840460281243813089/10000000000000000000 : ℝ) - 4) * u + ((840460281243813089/10000000000000000000 : ℝ) + 5)) * X +
      ((840460281243813089/10000000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_middle hu
  have hD := variational_deriv_poly_nonneg_middle hu
  have hprod : 0 ≤ ((840460281243813089/5000000000000000000 : ℝ) * u ^ 5 + (-7159539718756186911/2000000000000000000 : ℝ) * u + (50840460281243813089/10000000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (840460281243813089/10000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (840460281243813089/10000000000000000000 : ℝ) * u * X ^ 2 +
      (((840460281243813089/10000000000000000000 : ℝ) - 4) * u + ((840460281243813089/10000000000000000000 : ℝ) + 5)) * X +
      ((840460281243813089/10000000000000000000 : ℝ) + 1) =
      (840460281243813089/10000000000000000000 : ℝ) * u ^ 9 + (-7159539718756186911/2000000000000000000 : ℝ) * u ^ 5 + (50840460281243813089/10000000000000000000 : ℝ) * u ^ 4 + (-37478619156268560733/5000000000000000000 : ℝ) * u + (112521380843731439267/10000000000000000000 : ℝ) +
        ((840460281243813089/5000000000000000000 : ℝ) * u ^ 5 + (-7159539718756186911/2000000000000000000 : ℝ) * u + (50840460281243813089/10000000000000000000 : ℝ)) * v +
        (840460281243813089/10000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_middle_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (840460281243813089/10000000000000000000 : ℝ) := by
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
  have hpoly := variational_cleared_poly_nonneg_middle hu hX
  have hdiff : (840460281243813089/10000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (840460281243813089/10000000000000000000 : ℝ) * u * X ^ 2 +
      (((840460281243813089/10000000000000000000 : ℝ) - 4) * u + ((840460281243813089/10000000000000000000 : ℝ) + 5)) * X +
      ((840460281243813089/10000000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (840460281243813089/10000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

set_option maxHeartbeats 8000000 in
lemma variational_boundary_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (784146947676101159/10000000000000000000 : ℝ) * u ^ 9 + (-34510971366267291887/10000000000000000000 : ℝ) * u ^ 5 + (50784146947676101159/10000000000000000000 : ℝ) * u ^ 4 + (-27647559156971696523/2500000000000000000 : ℝ) * u + (40784146947676101159/2500000000000000000 : ℝ) := by
  have hcert :
      (784146947676101159/10000000000000000000 : ℝ) * u ^ 9 + (-34510971366267291887/10000000000000000000 : ℝ) * u ^ 5 + (50784146947676101159/10000000000000000000 : ℝ) * u ^ 4 + (-27647559156971696523/2500000000000000000 : ℝ) * u + (40784146947676101159/2500000000000000000 : ℝ) =
        ((784146947676101159/10000000000000000000 : ℝ) * u ^ 7 + (1271999315692359142059269017/4587032155000000000000000000 : ℝ) * u ^ 6 + (6190098414271269350265650490139188213/8416345596401577610000000000000000000 : ℝ) * u ^ 5 + (3347077130698618016002430805137441401119176473/1930302393914334439489902477500000000000000000 : ℝ) * u ^ 4 + (675350918278030272704843845790417272013361363024264917/1770871829951705677872816892421332802500000000000000000 : ℝ) * u ^ 3 + (6536545050860039875830529035044569547647187401412284544274302829/6498436821097732833198946468771063498419011510000000000000000000 : ℝ) * u ^ 2 + (7049046630687268966153448866076025837948728719237893904399051469531447081/2980853865561128290348281896437657160079479745968510405000000000000000000 : ℝ) * u + (28538329850475075822295930785007651477825538371794164249633244763201854947202016111/5469309012273977034363098083185565338460222380171515538074829110000000000000000000 : ℝ)) * (u - (1622144063/917406431 : ℝ)) ^ 2 + (((280941846182274141068564748445391390738977423327329344143297842107335464009/1254394815246601116317753542649552651968524912314868809411568396185001602500000000000000000 : ℝ)) * u + ((4249483980682976660868103620631925203097267409362885850735430610484572686995241719797/4603159482081154860006744557998929528756118256565486970701944689825905343515222710000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma variational_deriv_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (784146947676101159/5000000000000000000 : ℝ) * u ^ 5 + (-34510971366267291887/10000000000000000000 : ℝ) * u + (50784146947676101159/10000000000000000000 : ℝ) := by
  have hcert :
      (784146947676101159/5000000000000000000 : ℝ) * u ^ 5 + (-34510971366267291887/10000000000000000000 : ℝ) * u + (50784146947676101159/10000000000000000000 : ℝ) =
        ((784146947676101159/5000000000000000000 : ℝ) * u ^ 3 + (2352440843028303477/5000000000000000000 : ℝ) * u ^ 2 + (21171967587254731293/20000000000000000000 : ℝ) * u + (21171967587254731293/10000000000000000000 : ℝ)) * (u - (3/2 : ℝ)) ^ 2 + (((41491742878682634299/80000000000000000000 : ℝ)) * u + ((12588879505411822999/40000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_third {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (784146947676101159/10000000000000000000 : ℝ) * u * X ^ 2 +
      (((784146947676101159/10000000000000000000 : ℝ) - 4) * u + ((784146947676101159/10000000000000000000 : ℝ) + 5)) * X +
      ((784146947676101159/10000000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_third hu
  have hD := variational_deriv_poly_nonneg_third hu
  have hprod : 0 ≤ ((784146947676101159/5000000000000000000 : ℝ) * u ^ 5 + (-34510971366267291887/10000000000000000000 : ℝ) * u + (50784146947676101159/10000000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (784146947676101159/10000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (784146947676101159/10000000000000000000 : ℝ) * u * X ^ 2 +
      (((784146947676101159/10000000000000000000 : ℝ) - 4) * u + ((784146947676101159/10000000000000000000 : ℝ) + 5)) * X +
      ((784146947676101159/10000000000000000000 : ℝ) + 1) =
      (784146947676101159/10000000000000000000 : ℝ) * u ^ 9 + (-34510971366267291887/10000000000000000000 : ℝ) * u ^ 5 + (50784146947676101159/10000000000000000000 : ℝ) * u ^ 4 + (-27647559156971696523/2500000000000000000 : ℝ) * u + (40784146947676101159/2500000000000000000 : ℝ) +
        ((784146947676101159/5000000000000000000 : ℝ) * u ^ 5 + (-34510971366267291887/10000000000000000000 : ℝ) * u + (50784146947676101159/10000000000000000000 : ℝ)) * v +
        (784146947676101159/10000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_third_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (784146947676101159/10000000000000000000 : ℝ) := by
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
  have hpoly := variational_cleared_poly_nonneg_third hu hX
  have hdiff : (784146947676101159/10000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (784146947676101159/10000000000000000000 : ℝ) * u * X ^ 2 +
      (((784146947676101159/10000000000000000000 : ℝ) - 4) * u + ((784146947676101159/10000000000000000000 : ℝ) + 5)) * X +
      ((784146947676101159/10000000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (784146947676101159/10000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

lemma sum_neg_menuCoeff_five_le_variational_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (2531823413046948207/10000000000000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (907216184127033959/10000000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (907216184127033959/10000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact variational_negative_five_first_le hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (840460281243813089/10000000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (840460281243813089/10000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact variational_negative_five_middle_le hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (784146947676101159/10000000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (784146947676101159/10000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact variational_negative_five_third_le hu hY0 hX hY
  have hx_bound : -f x ≤ (907216184127033959/10000000000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (840460281243813089/10000000000000000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (784146947676101159/10000000000000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (907216184127033959/10000000000000000000 : ℝ) + (840460281243813089/10000000000000000000 : ℝ) + (784146947676101159/10000000000000000000 : ℝ) = (2531823413046948207/10000000000000000000 : ℝ) := by norm_num
  linarith

lemma sum_abs_menuCoeff_five_le_variational_tighten_m9_m9 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (7531823413046948207/5000000000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (7531823413046948207/5000000000000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (7531823413046948207/5000000000000000000 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (7531823413046948207/5000000000000000000 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (2531823413046948207/10000000000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_variational_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (2531823413046948207/10000000000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((2531823413046948207/10000000000000000000 : ℝ) : ℝ) = (7531823413046948207/5000000000000000000 : ℝ) := by norm_num
      linarith


/-! ## Packaging the tightened cap -/

lemma menuMeanBound_fin_five_five_tighten_m9_m9 :
    MenuMeanBound (Fin 5) 5 5 ((7531823413046948207/5000000000000000000 : ℝ) : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_tighten_m9_m9 ht hcard hq

lemma universalMenuBound_five_five_tighten_m9_m9 :
    UniversalMenuBound 5 5 ((7531823413046948207/5000000000000000000 : ℝ) : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_tighten_m9_m9 ht hcard hq

lemma sharpMenuConstant_five_five_le_tighten_m9_m9 :
    sharpMenuConstant 5 5 ≤ ((7531823413046948207/5000000000000000000 : ℝ) : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_tighten_m9_m9

theorem sharpMenuConstant_five_five_bracket_tighten_m9_m9 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ ((7531823413046948207/5000000000000000000 : ℝ) : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_tighten_m9_m9⟩

lemma sharpMenuConstant_five_five_bracket_tighten_m9_m9_width :
    0 < ((7531823413046948207/5000000000000000000 : ℝ) : ℝ) - 646771187982277 / 488804488366149 ∧
      ((7531823413046948207/5000000000000000000 : ℝ) : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_tighten_m9_m9_lt_previous :
    (7531823413046948207/5000000000000000000 : ℝ) < (753182341304694821/500000000000000000 : ℝ) := by
  norm_num

lemma cap_tighten_m9_m9_improvement_over_previous :
    (753182341304694821/500000000000000000 : ℝ) - (7531823413046948207/5000000000000000000 : ℝ) =
      (3/5000000000000000000 : ℝ) := by
  norm_num

lemma sharpMenuConstant_five_five_lt_previous_tighten_m9_m9 :
    sharpMenuConstant 5 5 < (753182341304694821/500000000000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_tighten_m9_m9
  norm_num

lemma first_envelope_lt_previous_tighten_m9_m9 :
    (907216184127033959/10000000000000000000 : ℝ) < (22680404603175849/250000000000000000 : ℝ) := by
  norm_num

lemma first_envelope_improvement_tighten_m9_m9 :
    (22680404603175849/250000000000000000 : ℝ) - (907216184127033959/10000000000000000000 : ℝ) =
      (1/10000000000000000000 : ℝ) := by
  norm_num

lemma middle_envelope_lt_previous_tighten_m9_m9 :
    (840460281243813089/10000000000000000000 : ℝ) < (84046028124381309/1000000000000000000 : ℝ) := by
  norm_num

lemma middle_envelope_improvement_tighten_m9_m9 :
    (84046028124381309/1000000000000000000 : ℝ) - (840460281243813089/10000000000000000000 : ℝ) =
      (1/10000000000000000000 : ℝ) := by
  norm_num

lemma third_envelope_lt_previous_tighten_m9_m9 :
    (784146947676101159/10000000000000000000 : ℝ) < (19603673691902529/250000000000000000 : ℝ) := by
  norm_num

lemma third_envelope_improvement_tighten_m9_m9 :
    (19603673691902529/250000000000000000 : ℝ) - (784146947676101159/10000000000000000000 : ℝ) =
      (1/10000000000000000000 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveDualPotentialTightenM9M9
