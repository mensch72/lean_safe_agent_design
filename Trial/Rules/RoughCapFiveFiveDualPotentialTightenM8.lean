import Trial.Rules.RoughCapFiveFiveDualPotentialM8RefineM5
/-!
# A joint variational tightening of the five-action exponent-five cap (m8)

All three ordered negative scalar envelopes are lowered strictly:
the first by `8 / 10^18`, the middle by `4 / 10^17`, and the third by
`1 / 10^16`.  Their new values are respectively `1593063374999999859520727/17559909125000000000000000`,
`61524089999999970718859/732028525000000000000000`, and `255436649999999674249003/3257509970000000000000000`.  Every recomputed boundary and
derivative square-plus-linear certificate has strictly positive coefficients.
Their sum is `7710219388085722802622259607237925295793/30453227299951095099352750000000000000000`, giving the explicit cap `22936833038061270352298634607237925295793/15226613649975547549676375000000000000000`.
This is strictly below the preceding cap `917473321522450994375051/609064545999021901987055` by exactly
`37/125000000000000000`.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveDualPotentialTightenM8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1
open SafeAgents.Rough.Cap4.FiveFiveScalarDualTightenM2Next

variable {A : Type} [DecidableEq A]


set_option maxHeartbeats 4000000 in
lemma variational_boundary_poly_nonneg_first {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1593063374999999859520727/17559909125000000000000000 : ℝ) * u ^ 9 + (-65460446375000000421437819/17559909125000000000000000 : ℝ) * u ^ 5 + (89392608999999999859520727/17559909125000000000000000 : ℝ) * u ^ 4 + (-33526754875000000140479273/8779954562500000000000000 : ℝ) * u + (54272790749999999859520727/8779954562500000000000000 : ℝ) := by
  have hcert :
      (1593063374999999859520727/17559909125000000000000000 : ℝ) * u ^ 9 + (-65460446375000000421437819/17559909125000000000000000 : ℝ) * u ^ 5 + (89392608999999999859520727/17559909125000000000000000 : ℝ) * u ^ 4 + (-33526754875000000140479273/8779954562500000000000000 : ℝ) * u + (54272790749999999859520727/8779954562500000000000000 : ℝ) =
        ((1593063374999999859520727/17559909125000000000000000 : ℝ) * u ^ 7 + (86489817747509617373168004648497/275805151669540625000000000000000 : ℝ) * u ^ 6 + (14086988674880740842663425487665778026901/17327762039305726260312500000000000000000 : ℝ) * u ^ 5 + (254934633533054388382536878053762317357017979137/136079463832203186075377394531250000000000000000 : ℝ) * u ^ 4 + (1092571427886317052361495201674573042747462366540456007/3419736801067352235476107090623906250000000000000000000 : ℝ) * u ^ 3 + (160881166895290441229915618222610608754283352329167087543419731/268560907796921972851556814607808245566406250000000000000000000 : ℝ) * u ^ 2 + (18835782765537088011139765109735014995230374682496343870209406763724929/16872634449340199558569193590231621616779595703125000000000000000000000 : ℝ) * u + (137103725263148098624649406043648841812328134912976942317866957371370750584317/66252613698605769467914000838703180178622284850256347656250000000000000000000 : ℝ)) * (u - (54291511/31413050 : ℝ)) ^ 2 + ((13057966982050985962313942188961382890809300856493806902020123992684383/16649573333959903732672447232369799472880566120922761293945312500000000000000000000000 : ℝ) * u + (1074136403066983663885333168480042012729730419602284584287825542970792905126643/65376734952293644243703277316599266166446358448106593333096099853515625000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma variational_deriv_poly_nonneg_first {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1593063374999999859520727/8779954562500000000000000 : ℝ) * u ^ 5 + (-65460446375000000421437819/17559909125000000000000000 : ℝ) * u + (89392608999999999859520727/17559909125000000000000000 : ℝ) := by
  have hcert :
      (1593063374999999859520727/8779954562500000000000000 : ℝ) * u ^ 5 + (-65460446375000000421437819/17559909125000000000000000 : ℝ) * u + (89392608999999999859520727/17559909125000000000000000 : ℝ) =
        ((1593063374999999859520727/8779954562500000000000000 : ℝ) * u ^ 3 + (46198837874999995926101083/87799545625000000000000000 : ℝ) * u ^ 2 + (4019298895124999645570794221/3511981825000000000000000000 : ℝ) * u + (38853222652874996573851010803/17559909125000000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((79376314933374893898674209287/280958546000000000000000000000 : ℝ) * u + (3081483348932127825199590714677/7023963650000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_first {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (1593063374999999859520727/17559909125000000000000000 : ℝ) * u * X ^ 2 +
      (((1593063374999999859520727/17559909125000000000000000 : ℝ) - 4) * u + ((1593063374999999859520727/17559909125000000000000000 : ℝ) + 5)) * X +
      ((1593063374999999859520727/17559909125000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_first hu
  have hD := variational_deriv_poly_nonneg_first hu
  have hprod : 0 ≤ ((1593063374999999859520727/8779954562500000000000000 : ℝ) * u ^ 5 + (-65460446375000000421437819/17559909125000000000000000 : ℝ) * u + (89392608999999999859520727/17559909125000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (1593063374999999859520727/17559909125000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (1593063374999999859520727/17559909125000000000000000 : ℝ) * u * X ^ 2 +
      (((1593063374999999859520727/17559909125000000000000000 : ℝ) - 4) * u + ((1593063374999999859520727/17559909125000000000000000 : ℝ) + 5)) * X +
      ((1593063374999999859520727/17559909125000000000000000 : ℝ) + 1) =
      (1593063374999999859520727/17559909125000000000000000 : ℝ) * u ^ 9 + (-65460446375000000421437819/17559909125000000000000000 : ℝ) * u ^ 5 + (89392608999999999859520727/17559909125000000000000000 : ℝ) * u ^ 4 + (-33526754875000000140479273/8779954562500000000000000 : ℝ) * u + (54272790749999999859520727/8779954562500000000000000 : ℝ) +
        ((1593063374999999859520727/8779954562500000000000000 : ℝ) * u ^ 5 + (-65460446375000000421437819/17559909125000000000000000 : ℝ) * u + (89392608999999999859520727/17559909125000000000000000 : ℝ)) * v +
        (1593063374999999859520727/17559909125000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_first_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (1593063374999999859520727/17559909125000000000000000 : ℝ) := by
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
  have hdiff : (1593063374999999859520727/17559909125000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (1593063374999999859520727/17559909125000000000000000 : ℝ) * u * X ^ 2 +
      (((1593063374999999859520727/17559909125000000000000000 : ℝ) - 4) * u + ((1593063374999999859520727/17559909125000000000000000 : ℝ) + 5)) * X +
      ((1593063374999999859520727/17559909125000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (1593063374999999859520727/17559909125000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith



set_option maxHeartbeats 4000000 in
lemma variational_boundary_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (61524089999999970718859/732028525000000000000000 : ℝ) * u ^ 9 + (-524098730000000029281141/146405705000000000000000 : ℝ) * u ^ 5 + (3721666714999999970718859/732028525000000000000000 : ℝ) * u ^ 4 + (-2743541830000000087843423/366014262500000000000000 : ℝ) * u + (8236886044999999912156577/732028525000000000000000 : ℝ) := by
  have hcert :
      (61524089999999970718859/732028525000000000000000 : ℝ) * u ^ 9 + (-524098730000000029281141/146405705000000000000000 : ℝ) * u ^ 5 + (3721666714999999970718859/732028525000000000000000 : ℝ) * u ^ 4 + (-2743541830000000087843423/366014262500000000000000 : ℝ) * u + (8236886044999999912156577/732028525000000000000000 : ℝ) =
        ((61524089999999970718859/732028525000000000000000 : ℝ) * u ^ 7 + (1099156230455489476878917428999/3739763171578675000000000000000 : ℝ) * u ^ 6 + (58910798304328678455272103150005710617/76422314715105890974900000000000000000 : ℝ) * u ^ 5 + (350822856528283378708068001071468057601766479/195211899740073688659083474150000000000000000 : ℝ) * u ^ 4 + (555490075001686371250455476372365295094143607162443/1595667378239035261103679844772596880000000000000000 : ℝ) * u ^ 3 + (6579173173657730171195561958916663378177867722050675585921/8151892844924101453762863169539365444846960000000000000000 : ℝ) * u ^ 2 + (292861470752770129876536109600492680697751158930805966339502759521/166584484614737468046542964744232461542297877193280000000000000000 : ℝ) * u + (156609979080875995887765388596331859171505617262068514731497628393257867/42552065885588924520986658118374911992803024958754074288000000000000000 : ℝ)) * (u - (17865461/10217534 : ℝ)) ^ 2 + ((557048716442906055299846471430864055095809935511024564508285254579/86955435991248989263322978574174337606694532563783670335233158400000000000000000 : ℝ) * u + (22416513322836832922287333410851409742290845092324468362088536365675241541/111058765465676281282954685820362227052985001760570852536879524234923200000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma variational_deriv_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (61524089999999970718859/366014262500000000000000 : ℝ) * u ^ 5 + (-524098730000000029281141/146405705000000000000000 : ℝ) * u + (3721666714999999970718859/732028525000000000000000 : ℝ) := by
  have hcert :
      (61524089999999970718859/366014262500000000000000 : ℝ) * u ^ 5 + (-524098730000000029281141/146405705000000000000000 : ℝ) * u + (3721666714999999970718859/732028525000000000000000 : ℝ) =
        ((61524089999999970718859/366014262500000000000000 : ℝ) * u ^ 3 + (1784198609999999150846911/3660142625000000000000000 : ℝ) * u ^ 2 + (155225279069999926123681257/146405705000000000000000000 : ℝ) * u + (1500511031009999285862252151/732028525000000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((1586921499289976947514032379/11712456400000000000000000000 : ℝ) * u + (226736908920590588877389541009/292811410000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_middle {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (61524089999999970718859/732028525000000000000000 : ℝ) * u * X ^ 2 +
      (((61524089999999970718859/732028525000000000000000 : ℝ) - 4) * u + ((61524089999999970718859/732028525000000000000000 : ℝ) + 5)) * X +
      ((61524089999999970718859/732028525000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_middle hu
  have hD := variational_deriv_poly_nonneg_middle hu
  have hprod : 0 ≤ ((61524089999999970718859/366014262500000000000000 : ℝ) * u ^ 5 + (-524098730000000029281141/146405705000000000000000 : ℝ) * u + (3721666714999999970718859/732028525000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (61524089999999970718859/732028525000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (61524089999999970718859/732028525000000000000000 : ℝ) * u * X ^ 2 +
      (((61524089999999970718859/732028525000000000000000 : ℝ) - 4) * u + ((61524089999999970718859/732028525000000000000000 : ℝ) + 5)) * X +
      ((61524089999999970718859/732028525000000000000000 : ℝ) + 1) =
      (61524089999999970718859/732028525000000000000000 : ℝ) * u ^ 9 + (-524098730000000029281141/146405705000000000000000 : ℝ) * u ^ 5 + (3721666714999999970718859/732028525000000000000000 : ℝ) * u ^ 4 + (-2743541830000000087843423/366014262500000000000000 : ℝ) * u + (8236886044999999912156577/732028525000000000000000 : ℝ) +
        ((61524089999999970718859/366014262500000000000000 : ℝ) * u ^ 5 + (-524098730000000029281141/146405705000000000000000 : ℝ) * u + (3721666714999999970718859/732028525000000000000000 : ℝ)) * v +
        (61524089999999970718859/732028525000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_middle_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (61524089999999970718859/732028525000000000000000 : ℝ) := by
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
  have hdiff : (61524089999999970718859/732028525000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (61524089999999970718859/732028525000000000000000 : ℝ) * u * X ^ 2 +
      (((61524089999999970718859/732028525000000000000000 : ℝ) - 4) * u + ((61524089999999970718859/732028525000000000000000 : ℝ) + 5)) * X +
      ((61524089999999970718859/732028525000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (61524089999999970718859/732028525000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith



set_option maxHeartbeats 4000000 in
lemma variational_boundary_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (255436649999999674249003/3257509970000000000000000 : ℝ) * u ^ 9 + (-11241983330000002280256979/3257509970000000000000000 : ℝ) * u ^ 5 + (16542986499999999674249003/3257509970000000000000000 : ℝ) * u ^ 4 + (-9006219960000000977252991/814377492500000000000000 : ℝ) * u + (13285476529999999674249003/814377492500000000000000 : ℝ) := by
  have hcert :
      (255436649999999674249003/3257509970000000000000000 : ℝ) * u ^ 9 + (-11241983330000002280256979/3257509970000000000000000 : ℝ) * u ^ 5 + (16542986499999999674249003/3257509970000000000000000 : ℝ) * u ^ 4 + (-9006219960000000977252991/814377492500000000000000 : ℝ) * u + (13285476529999999674249003/814377492500000000000000 : ℝ) =
        ((255436649999999674249003/3257509970000000000000000 : ℝ) * u ^ 7 + (3549509628339145473412682586553/12800097137482655000000000000000 : ℝ) * u ^ 6 + (147970370755398428897601296199105274809/201187395572565702430130000000000000000 : ℝ) * u ^ 5 + (685391408143924671198387289796544410686639153/395274032908944377817265384247500000000000000 : ℝ) * u ^ 4 + (753129111025512857551844242915596755893154813353/1974817966387520014056589319026122500000000000000 : ℝ) * u ^ 3 + (98222876584857304586587803857175781820845855257950439734369/97650234628034180202802532904540688721219710000000000000000 : ℝ) * u ^ 2 + (4469865580030135129237751202139728158897304294011379409483729827/1890186970074363202374209876966653125512714396555000000000000000 : ℝ) * u + (6293821094414080078177425981632890410841723014095990198546748291931684151/1206197160579322240307974129260135549843057983396697446918000000000000000 : ℝ)) * (u - (13895851/7858823 : ℝ)) ^ 2 + ((245412932006789461076357883016750240285823833269596357291296974941/11849112485119338683179792713043157802780338087814480024850571892500000000000000 : ℝ) * u + (94173745073841302433680921794873602245501734082549882768767093417618766201/372480310910572066352652272433983874132478339649169821409344983807730110000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma variational_deriv_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (255436649999999674249003/1628754985000000000000000 : ℝ) * u ^ 5 + (-11241983330000002280256979/3257509970000000000000000 : ℝ) * u + (16542986499999999674249003/3257509970000000000000000 : ℝ) := by
  have hcert :
      (255436649999999674249003/1628754985000000000000000 : ℝ) * u ^ 5 + (-11241983330000002280256979/3257509970000000000000000 : ℝ) * u + (16542986499999999674249003/3257509970000000000000000 : ℝ) =
        ((255436649999999674249003/1628754985000000000000000 : ℝ) * u ^ 3 + (766309949999999022747009/1628754985000000000000000 : ℝ) * u ^ 2 + (6896789549999991204723081/6515019940000000000000000 : ℝ) * u + (6896789549999991204723081/3257509970000000000000000 : ℝ)) * (u - (3/2 : ℝ)) ^ 2 + ((13515976609999849828790383/26060079760000000000000000 : ℝ) * u + (4100840050000077854488283/13030039880000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_third {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (255436649999999674249003/3257509970000000000000000 : ℝ) * u * X ^ 2 +
      (((255436649999999674249003/3257509970000000000000000 : ℝ) - 4) * u + ((255436649999999674249003/3257509970000000000000000 : ℝ) + 5)) * X +
      ((255436649999999674249003/3257509970000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_third hu
  have hD := variational_deriv_poly_nonneg_third hu
  have hprod : 0 ≤ ((255436649999999674249003/1628754985000000000000000 : ℝ) * u ^ 5 + (-11241983330000002280256979/3257509970000000000000000 : ℝ) * u + (16542986499999999674249003/3257509970000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (255436649999999674249003/3257509970000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (255436649999999674249003/3257509970000000000000000 : ℝ) * u * X ^ 2 +
      (((255436649999999674249003/3257509970000000000000000 : ℝ) - 4) * u + ((255436649999999674249003/3257509970000000000000000 : ℝ) + 5)) * X +
      ((255436649999999674249003/3257509970000000000000000 : ℝ) + 1) =
      (255436649999999674249003/3257509970000000000000000 : ℝ) * u ^ 9 + (-11241983330000002280256979/3257509970000000000000000 : ℝ) * u ^ 5 + (16542986499999999674249003/3257509970000000000000000 : ℝ) * u ^ 4 + (-9006219960000000977252991/814377492500000000000000 : ℝ) * u + (13285476529999999674249003/814377492500000000000000 : ℝ) +
        ((255436649999999674249003/1628754985000000000000000 : ℝ) * u ^ 5 + (-11241983330000002280256979/3257509970000000000000000 : ℝ) * u + (16542986499999999674249003/3257509970000000000000000 : ℝ)) * v +
        (255436649999999674249003/3257509970000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_third_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (255436649999999674249003/3257509970000000000000000 : ℝ) := by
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
  have hdiff : (255436649999999674249003/3257509970000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (255436649999999674249003/3257509970000000000000000 : ℝ) * u * X ^ 2 +
      (((255436649999999674249003/3257509970000000000000000 : ℝ) - 4) * u + ((255436649999999674249003/3257509970000000000000000 : ℝ) + 5)) * X +
      ((255436649999999674249003/3257509970000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (255436649999999674249003/3257509970000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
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
    (∑ a ∈ n, -f a) ≤ (7710219388085722802622259607237925295793/30453227299951095099352750000000000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (1593063374999999859520727/17559909125000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (1593063374999999859520727/17559909125000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (61524089999999970718859/732028525000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (61524089999999970718859/732028525000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (255436649999999674249003/3257509970000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (255436649999999674249003/3257509970000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hx_bound : -f x ≤ (1593063374999999859520727/17559909125000000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (61524089999999970718859/732028525000000000000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (255436649999999674249003/3257509970000000000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (1593063374999999859520727/17559909125000000000000000 : ℝ) + (61524089999999970718859/732028525000000000000000 : ℝ) + (255436649999999674249003/3257509970000000000000000 : ℝ) = (7710219388085722802622259607237925295793/30453227299951095099352750000000000000000 : ℝ) := by norm_num
  linarith

lemma sum_abs_menuCoeff_five_le_variational_tighten_m8 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (7710219388085722802622259607237925295793/30453227299951095099352750000000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_variational_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (7710219388085722802622259607237925295793/30453227299951095099352750000000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((7710219388085722802622259607237925295793/30453227299951095099352750000000000000000 : ℝ) : ℝ) = (22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ) := by norm_num
      linarith


/-! ## Packaging the tightened cap `22936833038061270352298634607237925295793/15226613649975547549676375000000000000000` -/

lemma menuMeanBound_fin_five_five_tighten_m8 :
    MenuMeanBound (Fin 5) 5 5 (22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_tighten_m8 ht hcard hq

lemma universalMenuBound_five_five_tighten_m8 :
    UniversalMenuBound 5 5 (22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_tighten_m8 ht hcard hq

lemma sharpMenuConstant_five_five_le_tighten_m8 :
    sharpMenuConstant 5 5 ≤ (22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_tighten_m8

theorem sharpMenuConstant_five_five_bracket_tighten_m8 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_tighten_m8⟩

lemma sharpMenuConstant_five_five_bracket_tighten_m8_width :
    0 < (22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ) - 646771187982277 / 488804488366149 ∧
      (22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_tighten_m8_lt_previous :
    (22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ) < (917473321522450994375051/609064545999021901987055 : ℝ) := by
  norm_num

lemma cap_tighten_m8_improvement_over_previous :
    (917473321522450994375051/609064545999021901987055 : ℝ) - (22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ) = (37/125000000000000000 : ℝ) := by
  norm_num

lemma sharpMenuConstant_five_five_lt_previous_tighten_m8 :
    sharpMenuConstant 5 5 < (917473321522450994375051/609064545999021901987055 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_tighten_m8
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveDualPotentialTightenM8
