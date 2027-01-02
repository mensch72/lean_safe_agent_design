import Trial.Rules.RoughCapFiveFiveDualPotentialCertificateM9

/-!
# Five-action exponent-five: a finer exact dual-certificate tightening (m9)

The three ordered negative scalar envelopes are lowered from the audited
`RoughCapFiveFiveDualPotentialCertificateM9.lean` values by exactly
`7/10^20`, `6/10^20`, and `15/10^20`.  Their new values are
`9072161841270339183/100000000000000000000`,
`262643837888691587/3125000000000000000`, and
`313658779070440451/4000000000000000000`.  Their sum is
`12659117065234740621/50000000000000000000`, giving the strictly smaller cap
`37659117065234740621/25000000000000000000`.

The square centers are unchanged, but every boundary and derivative
quotient-plus-remainder certificate is recomputed exactly.  All quotient
coefficients and both linear-remainder coefficients are strictly positive,
so `positivity` proves nonnegativity on `u ≥ 0`.  The cap improvement over
the preceding audited cap is exactly `28/50000000000000000000`.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveDualPotentialCertificateM9Tighten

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
    0 ≤ (9072161841270339183/100000000000000000000 : ℝ) * u ^ 9 + ((-372783514476188982451/100000000000000000000 : ℝ)) * u ^ 5 + ((509072161841270339183/100000000000000000000 : ℝ)) * u ^ 4 + ((-190927838158729660817/50000000000000000000 : ℝ)) * u + ((309072161841270339183/50000000000000000000 : ℝ)) := by
  have hcert :
      (9072161841270339183/100000000000000000000 : ℝ) * u ^ 9 + ((-372783514476188982451/100000000000000000000 : ℝ)) * u ^ 5 + ((509072161841270339183/100000000000000000000 : ℝ)) * u ^ 4 + ((-190927838158729660817/50000000000000000000 : ℝ)) * u + ((309072161841270339183/50000000000000000000 : ℝ)) =
        ((46445158935023814046577866803170602679054060838495989634613501330658141834573212039/22443687559812557843824875157564558962300282943969673534406393856000000000000000000 : ℝ) + (582019099737080135858240754603627897184183493450157307366218390743850350773/521358503367607421761589332221997572780357816359667630080000000000000000000 : ℝ) * u + (453441366152186178213279080926541574009390950535093808130552757517/756935241561028553739725507009964021180950118400000000000000000000 : ℝ) * u ^ 2 + (280884732696604372952524391137988203493068861036767083819/879166187897493834624227168885938585600000000000000000000 : ℝ) * u ^ 3 + (1913019859433751303100663968473169049780525083/1021135155958903827771790950400000000000000000 : ℝ) * u ^ 4 + (9642089760823825019607675497252699349/11860294687047156736000000000000000000 : ℝ) * u ^ 5 + (5399833293669023283078504483/17219389280000000000000000000 : ℝ) * u ^ 6 + (9072161841270339183/100000000000000000000 : ℝ) * u ^ 7) * (u - (2976045505/1721938928 : ℝ)) ^ 2 + (((18573895006969006864409826162985034205397934083063690380217291495994394315751/7729331859422114346906759389710109550067228325327164742069143390549285273600000000000000000000 : ℝ)) * u + ((407243339467920032234761412886395836274744296362736458139566329490204756612151968124241/1663679677021195284750755672433920033675665683805636663154742158975090201898621337600000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma variational_deriv_poly_nonneg_first {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (9072161841270339183/50000000000000000000 : ℝ) * u ^ 5 + ((-372783514476188982451/100000000000000000000 : ℝ)) * u + ((509072161841270339183/100000000000000000000 : ℝ)) := by
  have hcert :
      (9072161841270339183/50000000000000000000 : ℝ) * u ^ 5 + ((-372783514476188982451/100000000000000000000 : ℝ)) * u + ((509072161841270339183/100000000000000000000 : ℝ)) =
        ((221260955146742302334187/100000000000000000000000 : ℝ) + (22889064325525065758709/20000000000000000000000 : ℝ) * u + (263092693396839836307/500000000000000000000 : ℝ) * u ^ 2 + (9072161841270339183/50000000000000000000 : ℝ) * u ^ 3) * (u - (29/20 : ℝ)) ^ 2 + (((452031467636503048475423/1600000000000000000000000 : ℝ)) * u + ((17548401458097859410148733/40000000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_first {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (9072161841270339183/100000000000000000000 : ℝ) * u * X ^ 2 +
      ((((9072161841270339183/100000000000000000000 : ℝ)) - 4) * u + (((9072161841270339183/100000000000000000000 : ℝ)) + 5)) * X +
      (((9072161841270339183/100000000000000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_first hu
  have hD := variational_deriv_poly_nonneg_first hu
  have hprod : 0 ≤ ((9072161841270339183/50000000000000000000 : ℝ) * u ^ 5 + ((-372783514476188982451/100000000000000000000 : ℝ)) * u + ((509072161841270339183/100000000000000000000 : ℝ))) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (9072161841270339183/100000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (9072161841270339183/100000000000000000000 : ℝ) * u * X ^ 2 +
      ((((9072161841270339183/100000000000000000000 : ℝ)) - 4) * u + (((9072161841270339183/100000000000000000000 : ℝ)) + 5)) * X +
      (((9072161841270339183/100000000000000000000 : ℝ)) + 1) =
      (9072161841270339183/100000000000000000000 : ℝ) * u ^ 9 + ((-372783514476188982451/100000000000000000000 : ℝ)) * u ^ 5 + ((509072161841270339183/100000000000000000000 : ℝ)) * u ^ 4 + ((-190927838158729660817/50000000000000000000 : ℝ)) * u + ((309072161841270339183/50000000000000000000 : ℝ)) +
        ((9072161841270339183/50000000000000000000 : ℝ) * u ^ 5 + ((-372783514476188982451/100000000000000000000 : ℝ)) * u + ((509072161841270339183/100000000000000000000 : ℝ))) * v +
        (9072161841270339183/100000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_first_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (9072161841270339183/100000000000000000000 : ℝ) := by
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
  have hdiff : (9072161841270339183/100000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (9072161841270339183/100000000000000000000 : ℝ) * u * X ^ 2 +
      ((((9072161841270339183/100000000000000000000 : ℝ)) - 4) * u + (((9072161841270339183/100000000000000000000 : ℝ)) + 5)) * X +
      (((9072161841270339183/100000000000000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ (9072161841270339183/100000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

set_option maxHeartbeats 8000000 in
lemma variational_boundary_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (262643837888691587/3125000000000000000 : ℝ) * u ^ 9 + ((-2237356162111308413/625000000000000000 : ℝ)) * u ^ 5 + ((15887643837888691587/3125000000000000000 : ℝ)) * u ^ 4 + ((-11712068486333925239/1562500000000000000 : ℝ)) * u + ((35162931513666074761/3125000000000000000 : ℝ)) := by
  have hcert :
      (262643837888691587/3125000000000000000 : ℝ) * u ^ 9 + ((-2237356162111308413/625000000000000000 : ℝ)) * u ^ 5 + ((15887643837888691587/3125000000000000000 : ℝ)) * u ^ 4 + ((-11712068486333925239/1562500000000000000 : ℝ)) * u + ((35162931513666074761/3125000000000000000 : ℝ)) =
        ((1763998236897029082189617135689478057314971269485959766846929159321072071418035598141/479291100343875936600733665010618597292690782084356758360803903200125000000000000000 : ℝ) + (324027183442896171615116998964755664544053407993045946728419414717730930579/184312061317776063427089122473461684942518424215111382000156250000000000000 : ℝ) * u + (915252630400225989647301860025106886930267041597115697399873179987/1134039365148556788886706378391720947006309700003125000000000000000 : ℝ) * u ^ 2 + (12145249636206371814806738521741063648438051078302980931/34887713601369952128366050877074376000312500000000000000 : ℝ) * u ^ 3 + (385770021266780010696423873311014891952431073/214657903021165321027859640006250000000000000 : ℝ) * u ^ 4 + (1018112985487967657398994821939841841/1320751937370715200125000000000000000 : ℝ) * u ^ 5 + (298552676487122669422395833/1015794000312500000000000000 : ℝ) * u ^ 6 + (262643837888691587/3125000000000000000 : ℝ) * u ^ 7) * (u - (5683603295/3250540801 : ℝ)) ^ 2 + (((63440984972019909293007642938381904262962161160250505421373156789292882687643/9737220482649711640017337654070511554682997039011259168074318540700379880000781250000000000000 : ℝ)) * u + ((7207368775505775538176263359317918390409330438494567701462789046201645594584119837122709/31651232467185800276760980391949821539439024496268286624210889016817363916142023365000781250000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma variational_deriv_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (262643837888691587/1562500000000000000 : ℝ) * u ^ 5 + ((-2237356162111308413/625000000000000000 : ℝ)) * u + ((15887643837888691587/3125000000000000000 : ℝ)) := by
  have hcert :
      (262643837888691587/1562500000000000000 : ℝ) * u ^ 5 + ((-2237356162111308413/625000000000000000 : ℝ)) * u + ((15887643837888691587/3125000000000000000 : ℝ)) =
        ((6405620562267299115343/3125000000000000000000 : ℝ) + (662650402993168874001/625000000000000000000 : ℝ) * u + (7616671298772056023/15625000000000000000 : ℝ) * u ^ 2 + (262643837888691587/1562500000000000000 : ℝ) * u ^ 3) * (u - (29/20 : ℝ)) ^ 2 + (((6774503336847001304947/50000000000000000000000 : ℝ)) * u + ((967930642288678078796537/1250000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_middle {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (262643837888691587/3125000000000000000 : ℝ) * u * X ^ 2 +
      ((((262643837888691587/3125000000000000000 : ℝ)) - 4) * u + (((262643837888691587/3125000000000000000 : ℝ)) + 5)) * X +
      (((262643837888691587/3125000000000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_middle hu
  have hD := variational_deriv_poly_nonneg_middle hu
  have hprod : 0 ≤ ((262643837888691587/1562500000000000000 : ℝ) * u ^ 5 + ((-2237356162111308413/625000000000000000 : ℝ)) * u + ((15887643837888691587/3125000000000000000 : ℝ))) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (262643837888691587/3125000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (262643837888691587/3125000000000000000 : ℝ) * u * X ^ 2 +
      ((((262643837888691587/3125000000000000000 : ℝ)) - 4) * u + (((262643837888691587/3125000000000000000 : ℝ)) + 5)) * X +
      (((262643837888691587/3125000000000000000 : ℝ)) + 1) =
      (262643837888691587/3125000000000000000 : ℝ) * u ^ 9 + ((-2237356162111308413/625000000000000000 : ℝ)) * u ^ 5 + ((15887643837888691587/3125000000000000000 : ℝ)) * u ^ 4 + ((-11712068486333925239/1562500000000000000 : ℝ)) * u + ((35162931513666074761/3125000000000000000 : ℝ)) +
        ((262643837888691587/1562500000000000000 : ℝ) * u ^ 5 + ((-2237356162111308413/625000000000000000 : ℝ)) * u + ((15887643837888691587/3125000000000000000 : ℝ))) * v +
        (262643837888691587/3125000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_middle_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (262643837888691587/3125000000000000000 : ℝ) := by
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
  have hdiff : (262643837888691587/3125000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (262643837888691587/3125000000000000000 : ℝ) * u * X ^ 2 +
      ((((262643837888691587/3125000000000000000 : ℝ)) - 4) * u + (((262643837888691587/3125000000000000000 : ℝ)) + 5)) * X +
      (((262643837888691587/3125000000000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ (262643837888691587/3125000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

set_option maxHeartbeats 8000000 in
lemma variational_boundary_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (313658779070440451/4000000000000000000 : ℝ) * u ^ 9 + ((-13804388546506916843/4000000000000000000 : ℝ)) * u ^ 5 + ((20313658779070440451/4000000000000000000 : ℝ)) * u ^ 4 + ((-11059023662788678647/1000000000000000000 : ℝ)) * u + ((16313658779070440451/1000000000000000000 : ℝ)) := by
  have hcert :
      (313658779070440451/4000000000000000000 : ℝ) * u ^ 9 + ((-13804388546506916843/4000000000000000000 : ℝ)) * u ^ 5 + ((20313658779070440451/4000000000000000000 : ℝ)) * u ^ 4 + ((-11059023662788678647/1000000000000000000 : ℝ)) * u + ((16313658779070440451/1000000000000000000 : ℝ)) =
        ((8100844211617306526756896510019451766961898571230202833356461386434912647630011704411/1552509221309194983301120617688001049095614448149585684572952324218750000000000000000 : ℝ) + (301220999265041434568397043141586684502619374999079323709865014063845284083/127378328884716334641701861007889263602784381112113304687500000000000000000 : ℝ) * u + (686801254662149208347187911778985110539884068389408014075966674011/682797185263092168824565907581282700442464162500000000000000000000 : ℝ) * u ^ 2 + (44865730226245330202884207088841209902621642625514516641/117644702387391752452017777152901040500000000000000000000 : ℝ) * u ^ 3 + (1144121609789145808773781896918366168432825853/659829635250784097744402419921875000000000000 : ℝ) * u ^ 4 + (743248329087961746344801981690095619/1010554983605817168750000000000000000 : ℝ) * u ^ 5 + (482831609826733498696522237/1741167697500000000000000000 : ℝ) * u ^ 6 + (313658779070440451/4000000000000000000 : ℝ) * u ^ 7) * (u - (6157412348/3482335395 : ℝ)) ^ 2 + (((17150134131891127528397837470085978353918645209987051490653741663460677577889/2402825694412843524135967231172972942250129303139864215099421039233097265625000000000000000000 : ℝ)) * u + ((21315174266086126117547925095137252942008030302260130424553758391468650558204647505768649/75307004673023688720256939335064119397574245940855704125611465960361884372072888671875000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma variational_deriv_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (313658779070440451/2000000000000000000 : ℝ) * u ^ 5 + ((-13804388546506916843/4000000000000000000 : ℝ)) * u + ((20313658779070440451/4000000000000000000 : ℝ)) := by
  have hcert :
      (313658779070440451/2000000000000000000 : ℝ) * u ^ 5 + ((-13804388546506916843/4000000000000000000 : ℝ)) * u + ((20313658779070440451/4000000000000000000 : ℝ)) =
        ((8468787034901892177/4000000000000000000 : ℝ) + (8468787034901892177/8000000000000000000 : ℝ) * u + (940976337211321353/2000000000000000000 : ℝ) * u ^ 2 + (313658779070440451/2000000000000000000 : ℝ) * u ^ 3) * (u - (3/2 : ℝ)) ^ 2 + (((16596697151473047911/32000000000000000000 : ℝ)) * u + ((5035551802164732211/16000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_third {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (313658779070440451/4000000000000000000 : ℝ) * u * X ^ 2 +
      ((((313658779070440451/4000000000000000000 : ℝ)) - 4) * u + (((313658779070440451/4000000000000000000 : ℝ)) + 5)) * X +
      (((313658779070440451/4000000000000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_third hu
  have hD := variational_deriv_poly_nonneg_third hu
  have hprod : 0 ≤ ((313658779070440451/2000000000000000000 : ℝ) * u ^ 5 + ((-13804388546506916843/4000000000000000000 : ℝ)) * u + ((20313658779070440451/4000000000000000000 : ℝ))) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (313658779070440451/4000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (313658779070440451/4000000000000000000 : ℝ) * u * X ^ 2 +
      ((((313658779070440451/4000000000000000000 : ℝ)) - 4) * u + (((313658779070440451/4000000000000000000 : ℝ)) + 5)) * X +
      (((313658779070440451/4000000000000000000 : ℝ)) + 1) =
      (313658779070440451/4000000000000000000 : ℝ) * u ^ 9 + ((-13804388546506916843/4000000000000000000 : ℝ)) * u ^ 5 + ((20313658779070440451/4000000000000000000 : ℝ)) * u ^ 4 + ((-11059023662788678647/1000000000000000000 : ℝ)) * u + ((16313658779070440451/1000000000000000000 : ℝ)) +
        ((313658779070440451/2000000000000000000 : ℝ) * u ^ 5 + ((-13804388546506916843/4000000000000000000 : ℝ)) * u + ((20313658779070440451/4000000000000000000 : ℝ))) * v +
        (313658779070440451/4000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_third_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (313658779070440451/4000000000000000000 : ℝ) := by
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
  have hdiff : (313658779070440451/4000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (313658779070440451/4000000000000000000 : ℝ) * u * X ^ 2 +
      ((((313658779070440451/4000000000000000000 : ℝ)) - 4) * u + (((313658779070440451/4000000000000000000 : ℝ)) + 5)) * X +
      (((313658779070440451/4000000000000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ (313658779070440451/4000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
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
    (∑ a ∈ n, -f a) ≤ (12659117065234740621/50000000000000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (9072161841270339183/100000000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (9072161841270339183/100000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (262643837888691587/3125000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (262643837888691587/3125000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (313658779070440451/4000000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (313658779070440451/4000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hx_bound : -f x ≤ (9072161841270339183/100000000000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (262643837888691587/3125000000000000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (313658779070440451/4000000000000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (9072161841270339183/100000000000000000000 : ℝ) + (262643837888691587/3125000000000000000 : ℝ) + (313658779070440451/4000000000000000000 : ℝ) = (12659117065234740621/50000000000000000000 : ℝ) := by norm_num
  linarith

lemma sum_abs_menuCoeff_five_le_variational_certified_m9_tighten {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (37659117065234740621/25000000000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (37659117065234740621/25000000000000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (37659117065234740621/25000000000000000000 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (37659117065234740621/25000000000000000000 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (12659117065234740621/50000000000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_variational_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (12659117065234740621/50000000000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((12659117065234740621/50000000000000000000 : ℝ) : ℝ) = (37659117065234740621/25000000000000000000 : ℝ) := by norm_num
      linarith



/-! ## Packaging the tightened cap -/

lemma menuMeanBound_fin_five_five_certified_m9_tighten :
    MenuMeanBound (Fin 5) 5 5 (37659117065234740621/25000000000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_certified_m9_tighten ht hcard hq

lemma universalMenuBound_five_five_certified_m9_tighten :
    UniversalMenuBound 5 5 (37659117065234740621/25000000000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_certified_m9_tighten ht hcard hq

lemma sharpMenuConstant_five_five_le_certified_m9_tighten :
    sharpMenuConstant 5 5 ≤ (37659117065234740621/25000000000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_certified_m9_tighten

theorem sharpMenuConstant_five_five_bracket_certified_m9_tighten :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (37659117065234740621/25000000000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_certified_m9_tighten⟩

lemma sharpMenuConstant_five_five_bracket_certified_m9_tighten_width :
    0 < (37659117065234740621/25000000000000000000 : ℝ) - 646771187982277 / 488804488366149 ∧
      (37659117065234740621/25000000000000000000 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_certified_m9_tighten_lt_previous :
    (37659117065234740621/25000000000000000000 : ℝ) < (7531823413046948127/5000000000000000000 : ℝ) := by
  norm_num

lemma cap_certified_m9_tighten_improvement_over_previous :
    (7531823413046948127/5000000000000000000 : ℝ) - (37659117065234740621/25000000000000000000 : ℝ) = (28/50000000000000000000 : ℝ) := by
  norm_num

lemma sharpMenuConstant_five_five_lt_previous_certified_m9_tighten :
    sharpMenuConstant 5 5 < (7531823413046948127/5000000000000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_certified_m9_tighten
  norm_num

lemma first_envelope_lt_previous_certified_m9_tighten :
    (9072161841270339183/100000000000000000000 : ℝ) < (907216184127033919/10000000000000000000 : ℝ) := by
  norm_num

lemma first_envelope_improvement_certified_m9_tighten :
    (907216184127033919/10000000000000000000 : ℝ) - (9072161841270339183/100000000000000000000 : ℝ) =
      (7/100000000000000000000 : ℝ) := by
  norm_num

lemma middle_envelope_lt_previous_certified_m9_tighten :
    (262643837888691587/3125000000000000000 : ℝ) < (840460281243813079/10000000000000000000 : ℝ) := by
  norm_num

lemma middle_envelope_improvement_certified_m9_tighten :
    (840460281243813079/10000000000000000000 : ℝ) - (262643837888691587/3125000000000000000 : ℝ) =
      (6/100000000000000000000 : ℝ) := by
  norm_num

lemma third_envelope_lt_previous_certified_m9_tighten :
    (313658779070440451/4000000000000000000 : ℝ) < (784146947676101129/10000000000000000000 : ℝ) := by
  norm_num

lemma third_envelope_improvement_certified_m9_tighten :
    (784146947676101129/10000000000000000000 : ℝ) - (313658779070440451/4000000000000000000 : ℝ) =
      (15/100000000000000000000 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveDualPotentialCertificateM9Tighten
