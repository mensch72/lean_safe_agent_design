import Trial.Rules.RoughCapFiveFiveDualPotentialTightenM9M9

/-!
# Five-action exponent-five: strict dual square-factor certificates (m9)

New exact dual certificates lower the three ordered negative scalar
envelopes from the audited M9M9 proof by `40/10^19`, `10/10^19`, and
`30/10^19`, respectively.  The new envelopes are
`907216184127033919/10^19`, `840460281243813079/10^19`, and
`784146947676101129/10^19`.  Their sum is
`2531823413046948127/10^19`, giving the strictly smaller explicit cap
`7531823413046948127/5000000000000000000`.

Each boundary and derivative certificate is an exact quotient-plus-remainder
identity with a new rational square center.  Every quotient coefficient and
both linear-remainder coefficients are strictly positive, so `positivity`
proves nonnegativity on `u ≥ 0`.  The immediate cap improvement is exactly
`80/5000000000000000000`.  This file is a new certificate under `.ultramath`;
it does not modify the repository sources.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveDualPotentialCertificateM9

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
    0 ≤ (907216184127033919/10000000000000000000 : ℝ) * u ^ 9 + ((-37278351447618898243/10000000000000000000 : ℝ)) * u ^ 5 + ((50907216184127033919/10000000000000000000 : ℝ)) * u ^ 4 + ((-19092783815872966081/5000000000000000000 : ℝ)) * u + ((30907216184127033919/5000000000000000000 : ℝ)) := by
  have hcert :
      (907216184127033919/10000000000000000000 : ℝ) * u ^ 9 + ((-37278351447618898243/10000000000000000000 : ℝ)) * u ^ 5 + ((50907216184127033919/10000000000000000000 : ℝ)) * u ^ 4 + ((-19092783815872966081/5000000000000000000 : ℝ)) * u + ((30907216184127033919/5000000000000000000 : ℝ)) =
        ((4644515893502381473692658289897151113192142308001445114753397684220747675790586327/2244368755981255784382487515756455896230028294396967353440639385600000000000000000 : ℝ) + (58201909973708014377419589389433494285835029487335440549760214629558138789/52135850336760742176158933222199757278035781635966763008000000000000000000 : ℝ) * u + (45344136615218618371821134163290334240003816270053452772151469181/75693524156102855373972550700996402118095011840000000000000000000 : ℝ) * u ^ 2 + (28088473269660437588268005360396626080539047810242295867/87916618789749383462422716888593858560000000000000000000 : ℝ) * u ^ 3 + (191301985943375130457673320647092841645592619/102113515595890382777179095040000000000000000 : ℝ) * u ^ 4 + (964208976082382502704742684943049157/1186029468704715673600000000000000000 : ℝ) * u ^ 5 + (539983329366902328724496819/1721938928000000000000000000 : ℝ) * u ^ 6 + (907216184127033919/10000000000000000000 : ℝ) * u ^ 7) * (u - (2976045505/1721938928 : ℝ)) ^ 2 + (((49090766722007903893458926706566778021704972433561045107072675389656863385143/772933185942211434690675938971010955006722832532716474206914339054928527360000000000000000000 : ℝ)) * u + ((25461843337127628523878666514480254678407075923583778275907051197136993319588867171713/166367967702119528475075567243392003367566568380563666315474215897509020189862133760000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma variational_deriv_poly_nonneg_first {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (907216184127033919/5000000000000000000 : ℝ) * u ^ 5 + ((-37278351447618898243/10000000000000000000 : ℝ)) * u + ((50907216184127033919/10000000000000000000 : ℝ)) := by
  have hcert :
      (907216184127033919/5000000000000000000 : ℝ) * u ^ 5 + ((-37278351447618898243/10000000000000000000 : ℝ)) * u + ((50907216184127033919/10000000000000000000 : ℝ)) =
        ((22126095514674230250491/10000000000000000000000 : ℝ) + (2288906432552506577637/2000000000000000000000 : ℝ) * u + (26309269339683983651/50000000000000000000 : ℝ) * u ^ 2 + (907216184127033919/5000000000000000000 : ℝ) * u ^ 3) * (u - (29/20 : ℝ)) ^ 2 + (((45203146763650305376239/160000000000000000000000 : ℝ)) * u + ((1754840145809785926937069/4000000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_first {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (907216184127033919/10000000000000000000 : ℝ) * u * X ^ 2 +
      ((((907216184127033919/10000000000000000000 : ℝ)) - 4) * u + (((907216184127033919/10000000000000000000 : ℝ)) + 5)) * X +
      (((907216184127033919/10000000000000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_first hu
  have hD := variational_deriv_poly_nonneg_first hu
  have hprod : 0 ≤ ((907216184127033919/5000000000000000000 : ℝ) * u ^ 5 + ((-37278351447618898243/10000000000000000000 : ℝ)) * u + ((50907216184127033919/10000000000000000000 : ℝ))) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (907216184127033919/10000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (907216184127033919/10000000000000000000 : ℝ) * u * X ^ 2 +
      ((((907216184127033919/10000000000000000000 : ℝ)) - 4) * u + (((907216184127033919/10000000000000000000 : ℝ)) + 5)) * X +
      (((907216184127033919/10000000000000000000 : ℝ)) + 1) =
      (907216184127033919/10000000000000000000 : ℝ) * u ^ 9 + ((-37278351447618898243/10000000000000000000 : ℝ)) * u ^ 5 + ((50907216184127033919/10000000000000000000 : ℝ)) * u ^ 4 + ((-19092783815872966081/5000000000000000000 : ℝ)) * u + ((30907216184127033919/5000000000000000000 : ℝ)) +
        ((907216184127033919/5000000000000000000 : ℝ) * u ^ 5 + ((-37278351447618898243/10000000000000000000 : ℝ)) * u + ((50907216184127033919/10000000000000000000 : ℝ))) * v +
        (907216184127033919/10000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_first_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (907216184127033919/10000000000000000000 : ℝ) := by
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
  have hdiff : (907216184127033919/10000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (907216184127033919/10000000000000000000 : ℝ) * u * X ^ 2 +
      ((((907216184127033919/10000000000000000000 : ℝ)) - 4) * u + (((907216184127033919/10000000000000000000 : ℝ)) + 5)) * X +
      (((907216184127033919/10000000000000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ (907216184127033919/10000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

set_option maxHeartbeats 8000000 in
lemma variational_boundary_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (840460281243813079/10000000000000000000 : ℝ) * u ^ 9 + ((-7159539718756186921/2000000000000000000 : ℝ)) * u ^ 5 + ((50840460281243813079/10000000000000000000 : ℝ)) * u ^ 4 + ((-37478619156268560763/5000000000000000000 : ℝ)) * u + ((112521380843731439237/10000000000000000000 : ℝ)) := by
  have hcert :
      (840460281243813079/10000000000000000000 : ℝ) * u ^ 9 + ((-7159539718756186921/2000000000000000000 : ℝ)) * u ^ 5 + ((50840460281243813079/10000000000000000000 : ℝ)) * u ^ 4 + ((-37478619156268560763/5000000000000000000 : ℝ)) * u + ((112521380843731439237/10000000000000000000 : ℝ)) =
        ((5644794358070493110474170032601425081352096983063354718950439047936591663357679550697/1533731521100402997122347728033979511336610502669941626754572490240400000000000000000 : ℝ) + (1036886987017267757993827908552927316441972215916025671069655631197914853543/589798596216883402966685191915077391816058957488356422400500000000000000000 : ℝ) * u + (2928808417280723192247380433895951190375221285926421663671182635879/3628925968475381724437460410853507030420191040010000000000000000000 : ℝ) * u ^ 2 + (38864798835860390153925625207871961732977234599718495127/111640683524383846810771362806638003201000000000000000000 : ℝ) * u ^ 3 + (1234464068053696035109833543987808569116470141/686905289667729027289150848020000000000000000 : ℝ) * u ^ 4 + (3257961553561496506002624372082803597/4226406199586288640400000000000000000 : ℝ) * u ^ 5 + (955368564758792542833699061/3250540801000000000000000000 : ℝ) * u ^ 6 + (840460281243813079/10000000000000000000 : ℝ) * u ^ 7) * (u - (5683603295/3250540801 : ℝ)) ^ 2 + (((2161093066526288453769687242397755770340752937865002936270211884371998031602831/31159105544479077248055480493025636974985590524836029337837819330241215616002500000000000000000 : ℝ)) * u + ((13498338000842254192450303322593551621010603847731593024102481510578933673635893011958753/101283943894994560885635137254239428926204878388058517197474844853815564531654474768002500000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma variational_deriv_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (840460281243813079/5000000000000000000 : ℝ) * u ^ 5 + ((-7159539718756186921/2000000000000000000 : ℝ)) * u + ((50840460281243813079/10000000000000000000 : ℝ)) := by
  have hcert :
      (840460281243813079/5000000000000000000 : ℝ) * u ^ 5 + ((-7159539718756186921/2000000000000000000 : ℝ)) * u + ((50840460281243813079/10000000000000000000 : ℝ)) =
        ((20497985799255357183731/10000000000000000000000 : ℝ) + (2120481289578140398317/2000000000000000000000 : ℝ) * u + (24373348156070579291/50000000000000000000 : ℝ) * u ^ 2 + (840460281243813079/5000000000000000000 : ℝ) * u ^ 3) * (u - (29/20 : ℝ)) ^ 2 + (((21678410677910404648199/160000000000000000000000 : ℝ)) * u + ((3097378055323769840082229/4000000000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_middle {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (840460281243813079/10000000000000000000 : ℝ) * u * X ^ 2 +
      ((((840460281243813079/10000000000000000000 : ℝ)) - 4) * u + (((840460281243813079/10000000000000000000 : ℝ)) + 5)) * X +
      (((840460281243813079/10000000000000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_middle hu
  have hD := variational_deriv_poly_nonneg_middle hu
  have hprod : 0 ≤ ((840460281243813079/5000000000000000000 : ℝ) * u ^ 5 + ((-7159539718756186921/2000000000000000000 : ℝ)) * u + ((50840460281243813079/10000000000000000000 : ℝ))) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (840460281243813079/10000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (840460281243813079/10000000000000000000 : ℝ) * u * X ^ 2 +
      ((((840460281243813079/10000000000000000000 : ℝ)) - 4) * u + (((840460281243813079/10000000000000000000 : ℝ)) + 5)) * X +
      (((840460281243813079/10000000000000000000 : ℝ)) + 1) =
      (840460281243813079/10000000000000000000 : ℝ) * u ^ 9 + ((-7159539718756186921/2000000000000000000 : ℝ)) * u ^ 5 + ((50840460281243813079/10000000000000000000 : ℝ)) * u ^ 4 + ((-37478619156268560763/5000000000000000000 : ℝ)) * u + ((112521380843731439237/10000000000000000000 : ℝ)) +
        ((840460281243813079/5000000000000000000 : ℝ) * u ^ 5 + ((-7159539718756186921/2000000000000000000 : ℝ)) * u + ((50840460281243813079/10000000000000000000 : ℝ))) * v +
        (840460281243813079/10000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_middle_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (840460281243813079/10000000000000000000 : ℝ) := by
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
  have hdiff : (840460281243813079/10000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (840460281243813079/10000000000000000000 : ℝ) * u * X ^ 2 +
      ((((840460281243813079/10000000000000000000 : ℝ)) - 4) * u + (((840460281243813079/10000000000000000000 : ℝ)) + 5)) * X +
      (((840460281243813079/10000000000000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ (840460281243813079/10000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

set_option maxHeartbeats 8000000 in
lemma variational_boundary_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (784146947676101129/10000000000000000000 : ℝ) * u ^ 9 + ((-34510971366267292097/10000000000000000000 : ℝ)) * u ^ 5 + ((50784146947676101129/10000000000000000000 : ℝ)) * u ^ 4 + ((-27647559156971696613/2500000000000000000 : ℝ)) * u + ((40784146947676101129/2500000000000000000 : ℝ)) := by
  have hcert :
      (784146947676101129/10000000000000000000 : ℝ) * u ^ 9 + ((-34510971366267292097/10000000000000000000 : ℝ)) * u ^ 5 + ((50784146947676101129/10000000000000000000 : ℝ)) * u ^ 4 + ((-27647559156971696613/2500000000000000000 : ℝ)) * u + ((40784146947676101129/2500000000000000000 : ℝ)) =
        ((20252110529043266664149927509613263163220028176002130287286228930946242320927584733969/3881273053272987458252801544220002622739036120373964211432380810546875000000000000000 : ℝ) + (753052498162603599944680476226673362230373266855667585013894367226761124057/318445822211790836604254652519723159006960952780283261718750000000000000000 : ℝ) * u + (1717003136655373054015334206710435600225453915515768193021080132369/1706992963157730422061414768953206751106160406250000000000000000000 : ℝ) * u ^ 2 + (112164325565613327972203883937060029318008575541841415139/294111755968479381130044442882252601250000000000000000000 : ℝ) * u ^ 3 + (2860304024472864527405949657151476163139408887/1649574088126960244361006049804687500000000000 : ℝ) * u ^ 4 + (1858120822719904369416416843909883401/2526387459014542921875000000000000000 : ℝ) * u ^ 5 + (1207079024566833749050335223/4352919243750000000000000000 : ℝ) * u ^ 6 + (784146947676101129/10000000000000000000 : ℝ) * u ^ 7) * (u - (6157412348/3482335395 : ℝ)) ^ 2 + (((1156732763896538059361343364098863986485779356806670707861312466625455593717731/6007064236032108810339918077932432355625323257849660537748552598082743164062500000000000000000 : ℝ)) * u + ((737563959466826676975764249562183893336597113907071622892468319310002416924622176967771/188267511682559221800642348337660298493935614852139260314028664900904710930182221679687500000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma variational_deriv_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (784146947676101129/5000000000000000000 : ℝ) * u ^ 5 + ((-34510971366267292097/10000000000000000000 : ℝ)) * u + ((50784146947676101129/10000000000000000000 : ℝ)) := by
  have hcert :
      (784146947676101129/5000000000000000000 : ℝ) * u ^ 5 + ((-34510971366267292097/10000000000000000000 : ℝ)) * u + ((50784146947676101129/10000000000000000000 : ℝ)) =
        ((21171967587254730483/10000000000000000000 : ℝ) + (21171967587254730483/20000000000000000000 : ℝ) * u + (2352440843028303387/5000000000000000000 : ℝ) * u ^ 2 + (784146947676101129/5000000000000000000 : ℝ) * u ^ 3) * (u - (3/2 : ℝ)) ^ 2 + (((41491742878682620469/80000000000000000000 : ℝ)) * u + ((12588879505411830169/40000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_third {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (784146947676101129/10000000000000000000 : ℝ) * u * X ^ 2 +
      ((((784146947676101129/10000000000000000000 : ℝ)) - 4) * u + (((784146947676101129/10000000000000000000 : ℝ)) + 5)) * X +
      (((784146947676101129/10000000000000000000 : ℝ)) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_third hu
  have hD := variational_deriv_poly_nonneg_third hu
  have hprod : 0 ≤ ((784146947676101129/5000000000000000000 : ℝ) * u ^ 5 + ((-34510971366267292097/10000000000000000000 : ℝ)) * u + ((50784146947676101129/10000000000000000000 : ℝ))) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (784146947676101129/10000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (784146947676101129/10000000000000000000 : ℝ) * u * X ^ 2 +
      ((((784146947676101129/10000000000000000000 : ℝ)) - 4) * u + (((784146947676101129/10000000000000000000 : ℝ)) + 5)) * X +
      (((784146947676101129/10000000000000000000 : ℝ)) + 1) =
      (784146947676101129/10000000000000000000 : ℝ) * u ^ 9 + ((-34510971366267292097/10000000000000000000 : ℝ)) * u ^ 5 + ((50784146947676101129/10000000000000000000 : ℝ)) * u ^ 4 + ((-27647559156971696613/2500000000000000000 : ℝ)) * u + ((40784146947676101129/2500000000000000000 : ℝ)) +
        ((784146947676101129/5000000000000000000 : ℝ) * u ^ 5 + ((-34510971366267292097/10000000000000000000 : ℝ)) * u + ((50784146947676101129/10000000000000000000 : ℝ))) * v +
        (784146947676101129/10000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_third_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (784146947676101129/10000000000000000000 : ℝ) := by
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
  have hdiff : (784146947676101129/10000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (784146947676101129/10000000000000000000 : ℝ) * u * X ^ 2 +
      ((((784146947676101129/10000000000000000000 : ℝ)) - 4) * u + (((784146947676101129/10000000000000000000 : ℝ)) + 5)) * X +
      (((784146947676101129/10000000000000000000 : ℝ)) + 1) := by ring
  have hnonneg : 0 ≤ (784146947676101129/10000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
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
    (∑ a ∈ n, -f a) ≤ (2531823413046948127/10000000000000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (907216184127033919/10000000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (907216184127033919/10000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (840460281243813079/10000000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (840460281243813079/10000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (784146947676101129/10000000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (784146947676101129/10000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hx_bound : -f x ≤ (907216184127033919/10000000000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (840460281243813079/10000000000000000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (784146947676101129/10000000000000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (907216184127033919/10000000000000000000 : ℝ) + (840460281243813079/10000000000000000000 : ℝ) + (784146947676101129/10000000000000000000 : ℝ) = (2531823413046948127/10000000000000000000 : ℝ) := by norm_num
  linarith

lemma sum_abs_menuCoeff_five_le_variational_certified_m9 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (7531823413046948127/5000000000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (7531823413046948127/5000000000000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (7531823413046948127/5000000000000000000 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (7531823413046948127/5000000000000000000 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (2531823413046948127/10000000000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_variational_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (2531823413046948127/10000000000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((2531823413046948127/10000000000000000000 : ℝ) : ℝ) = (7531823413046948127/5000000000000000000 : ℝ) := by norm_num
      linarith


/-! ## Packaging the tightened cap -/

lemma menuMeanBound_fin_five_five_certified_m9 :
    MenuMeanBound (Fin 5) 5 5 ((7531823413046948127/5000000000000000000 : ℝ) : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_certified_m9 ht hcard hq

lemma universalMenuBound_five_five_certified_m9 :
    UniversalMenuBound 5 5 ((7531823413046948127/5000000000000000000 : ℝ) : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_certified_m9 ht hcard hq

lemma sharpMenuConstant_five_five_le_certified_m9 :
    sharpMenuConstant 5 5 ≤ ((7531823413046948127/5000000000000000000 : ℝ) : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_certified_m9

theorem sharpMenuConstant_five_five_bracket_certified_m9 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ ((7531823413046948127/5000000000000000000 : ℝ) : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_certified_m9⟩

lemma sharpMenuConstant_five_five_bracket_certified_m9_width :
    0 < ((7531823413046948127/5000000000000000000 : ℝ) : ℝ) - 646771187982277 / 488804488366149 ∧
      ((7531823413046948127/5000000000000000000 : ℝ) : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_certified_m9_lt_previous :
    (7531823413046948127/5000000000000000000 : ℝ) <
      (7531823413046948207/5000000000000000000 : ℝ) := by
  norm_num

lemma cap_certified_m9_improvement_over_previous :
    (7531823413046948207/5000000000000000000 : ℝ) -
      (7531823413046948127/5000000000000000000 : ℝ) =
        (80/5000000000000000000 : ℝ) := by
  norm_num

lemma sharpMenuConstant_five_five_lt_previous_certified_m9 :
    sharpMenuConstant 5 5 < (7531823413046948207/5000000000000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_certified_m9
  norm_num

lemma first_envelope_lt_previous_certified_m9 :
    (907216184127033919/10000000000000000000 : ℝ) <
      (907216184127033959/10000000000000000000 : ℝ) := by
  norm_num

lemma first_envelope_improvement_certified_m9 :
    (907216184127033959/10000000000000000000 : ℝ) -
      (907216184127033919/10000000000000000000 : ℝ) =
        (40/10000000000000000000 : ℝ) := by
  norm_num

lemma middle_envelope_lt_previous_certified_m9 :
    (840460281243813079/10000000000000000000 : ℝ) <
      (840460281243813089/10000000000000000000 : ℝ) := by
  norm_num

lemma middle_envelope_improvement_certified_m9 :
    (840460281243813089/10000000000000000000 : ℝ) -
      (840460281243813079/10000000000000000000 : ℝ) =
        (10/10000000000000000000 : ℝ) := by
  norm_num

lemma third_envelope_lt_previous_certified_m9 :
    (784146947676101129/10000000000000000000 : ℝ) <
      (784146947676101159/10000000000000000000 : ℝ) := by
  norm_num

lemma third_envelope_improvement_certified_m9 :
    (784146947676101159/10000000000000000000 : ℝ) -
      (784146947676101129/10000000000000000000 : ℝ) =
        (30/10000000000000000000 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveDualPotentialCertificateM9
