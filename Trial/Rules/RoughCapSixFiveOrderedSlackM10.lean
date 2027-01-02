import Trial.Rules.RoughCapSixFiveScalarTightenM1

/-!
# Six-action exponent-five cap: ordered-slack tightening (M10)

This file lowers the `k = 1` ordered scalar bound from
`90721618412705/1000000000000000` to `90721618412704/1000000000000000`.
The new boundary and derivative polynomials are certified by exact rational
square-plus-linear decompositions with positive coefficients.  The other three
ordered scalar bounds are unchanged.  Consequently the negative sum is
`326780355828378/1000000000000000` and the cap is
`826780355828378/500000000000000`, strictly below the preceding cap by
`1/500000000000000`.  No repository file is changed.
-/

namespace SafeAgents.Rough.Cap4.SixFiveOrderedSlackM10

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

noncomputable def sixFiveOrderedSlackM10NegativeSum : ℝ :=
  326780355828378 / 1000000000000000

noncomputable def sixFiveOrderedSlackM10AbsCap : ℝ :=
  826780355828378 / 500000000000000

lemma sixFiveOrderedSlackM10AbsCap_eq :
    sixFiveOrderedSlackM10AbsCap = 1 + 2 * sixFiveOrderedSlackM10NegativeSum := by
  norm_num [sixFiveOrderedSlackM10AbsCap, sixFiveOrderedSlackM10NegativeSum]


set_option maxHeartbeats 20000000 in
lemma orderedSlackM10_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (2835050575397 / 31250000000000 : ℝ) * u ^ 9 +
      (-116494848273809 / 31250000000000 : ℝ) * u ^ 5 +
      (159085050575397 / 31250000000000 : ℝ) * u ^ 4 +
      (-59664949424603 / 15625000000000 : ℝ) * u ^ 1 +
      (96585050575397 / 15625000000000 : ℝ) := by
  have hcert :
      (2835050575397 / 31250000000000 : ℝ) * u ^ 9 +
      (-116494848273809 / 31250000000000 : ℝ) * u ^ 5 +
      (159085050575397 / 31250000000000 : ℝ) * u ^ 4 +
      (-59664949424603 / 15625000000000 : ℝ) * u ^ 1 +
      (96585050575397 / 15625000000000 : ℝ) =
        ((2835050575397 / 31250000000000 : ℝ) * u ^ 7 +
      (2449924147762190296131338158509 / 7812500000000000000000000000000 : ℝ) * u ^ 6 +
      (6351345244288419522592740984807048247272191521119 / 7812500000000000000000000000000000000000000000000 : ℝ) * u ^ 5 +
      (1829516343234640246073948601576317036383212367379105672859176621181 / 976562500000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (124800748959645529822260064228461630955807704312916199210530262469086344386515439557 / 390625000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (292504437512883124905499350831896674511859045893269270766189137005267355542327937970419730219674746087 / 488281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (545093274028960906203946657526018371526917375460740336745821948708771239888575062464810365708491336465649856465647852691 / 488281250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 1 +
      (63153337104263722110534088527676652187732433975143174538287308612652517160957921131580019206125059391529135537981546983978157268727320861 / 30517578125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (864155358998885097 / 500000000000000000 : ℝ)) ^ 2 +
        ((816330970943677551388495441504736258747187253099379532098209551368593978386372803653071937094239770753646785518345953090450413825110976653 / 122070312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 1 +
      (921614339267314621334770996667713889247332099304001436075726130839937878761896538900499871862327268114992687426744925589431448824847489007021479002697355928851 / 7629394531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM10_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (2835050575397 / 15625000000000 : ℝ) * u ^ 5 +
      (-116494848273809 / 31250000000000 : ℝ) * u ^ 1 +
      (159085050575397 / 31250000000000 : ℝ) := by
  have hcert :
      (2835050575397 / 15625000000000 : ℝ) * u ^ 5 +
      (-116494848273809 / 31250000000000 : ℝ) * u ^ 1 +
      (159085050575397 / 31250000000000 : ℝ) =
        ((2835050575397 / 15625000000000 : ℝ) * u ^ 3 +
      (4036428772176657323 / 7812500000000000000 : ℝ) * u ^ 2 +
      (17240705376736396360611471 / 15625000000000000000000000 : ℝ) * u ^ 1 +
      (8182203148825611648662609113163 / 3906250000000000000000000000000 : ℝ)) * (u - (1423759 / 1000000 : ℝ)) ^ 2 +
        ((545587904015288227688347839717 / 3125000000000000000000000000000000000 : ℝ) * u ^ 1 +
      (3299571676791933563997248234665568072363797 / 3906250000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


set_option maxHeartbeats 20000000 in
lemma orderedSlackM10_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (42023014062191 / 500000000000000 : ℝ) * u ^ 9 +
      (-357976985937809 / 100000000000000 : ℝ) * u ^ 5 +
      (2542023014062191 / 500000000000000 : ℝ) * u ^ 4 +
      (-1873930957813427 / 250000000000000 : ℝ) * u +
      (5626069042186573 / 500000000000000 : ℝ) := by
  have hcert :
      (42023014062191 / 500000000000000 : ℝ) * u ^ 9 +
      (-357976985937809 / 100000000000000 : ℝ) * u ^ 5 +
      (2542023014062191 / 500000000000000 : ℝ) * u ^ 4 +
      (-1873930957813427 / 250000000000000 : ℝ) * u +
      (5626069042186573 / 500000000000000 : ℝ) =
        ((42023014062191 / 500000000000000 : ℝ) * u ^ 7 +
      (73477662891116920271158143968881 / 250000000000000000000000000000000 : ℝ) * u ^ 6 +
      (385429298523224157572345998400679936240899013248013 / 500000000000000000000000000000000000000000000000000 : ℝ) * u ^ 5 +
      (224642335454067611856304708454278846241456057651422874958511820992561 / 125000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (34812397782721328417432856432166839990453001765280667042813935871886689705200822797551 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (201768267162466232688773585499230394851300589483918648237609403243634193572608724725960776193226560019923 / 250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (879017849201491448540228147368817616764680104419059875219414446699274134310874934058104905476879208355030693118569087071817 / 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (230026991377396134478334351432241480873742497189515960064861248682185815339521443428983971124213314583774766004103786181379771331709619123121 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (1748510061233954591 / 1000000000000000000 : ℝ)) ^ 2 +
        ((48445884315391459499873521472888568113918963094316860916761485072565098201564202393928284077336678382386514959876908142263548439437868969786599 / 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (11135845533063182289590198059897306433209992281250426014916589591128792929833692789122907880438555333686603428715742048453369553642812688736952339080087716208185999 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM10_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (42023014062191 / 250000000000000 : ℝ) * u ^ 5 +
      (-357976985937809 / 100000000000000 : ℝ) * u +
      (2542023014062191 / 500000000000000 : ℝ) := by
  have hcert :
      (42023014062191 / 250000000000000 : ℝ) * u ^ 5 +
      (-357976985937809 / 100000000000000 : ℝ) * u +
      (2542023014062191 / 500000000000000 : ℝ) =
        ((42023014062191 / 250000000000000 : ℝ) * u ^ 3 +
      (15092523477421835459 / 31250000000000000000 : ℝ) * u ^ 2 +
      (16261394143177724349793173 / 15625000000000000000000000 : ℝ) * u +
      (1946754481709378840834622763259 / 976562500000000000000000000000 : ℝ)) * (u - (359149 / 250000 : ℝ)) ^ 2 +
        ((1124691658498181913930801706591 / 195312500000000000000000000000000000 : ℝ) * u + (59197568443718614222010668666497879548941 / 61035156250000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM10_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (19603673691903 / 250000000000000 : ℝ) * u ^ 9 +
      (-862774284156679 / 250000000000000 : ℝ) * u ^ 5 +
      (1269603673691903 / 250000000000000 : ℝ) * u ^ 4 +
      (-691188978924291 / 62500000000000 : ℝ) * u +
      (1019603673691903 / 62500000000000 : ℝ) := by
  have hcert :
      (19603673691903 / 250000000000000 : ℝ) * u ^ 9 +
      (-862774284156679 / 250000000000000 : ℝ) * u ^ 5 +
      (1269603673691903 / 250000000000000 : ℝ) * u ^ 4 +
      (-691188978924291 / 62500000000000 : ℝ) * u +
      (1019603673691903 / 62500000000000 : ℝ) =
        ((19603673691903 / 250000000000000 : ℝ) * u ^ 7 +
      (138651667648095549367061511471 / 500000000000000000000000000000 : ℝ) * u ^ 6 +
      (2941941175475428145289487539396832937190944541 / 4000000000000000000000000000000000000000000000 : ℝ) * u ^ 5 +
      (6935860705039613818141124207241291924873449211535126356123279 / 4000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (4881489223414271621592837308550499281720299523070017381012433303737012115903 / 12800000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (128750619501857515776115877316515547086858426984779307618763534184954270599136786321407038413 / 128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (2421528889160993741219786567571274385867066702765802392976128710644237771182651829259999548731646391521235929 / 1024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (2671566892755974316288553839700618264034505605640312784951108215424062852930451620993968669718805649947811949979967759955279 / 512000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (7072739009391057 / 4000000000000000 : ℝ)) ^ 2 +
        ((15778432630146678681315338380959162049770451949939941295939142194017827742652355649686147438364841846179092295179750082859127 / 16384000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (5011938568676883640047531751747543247741417100447174352528746649877983798191437806378573871573605804904623212929536620180712795854140246152529 / 8192000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM10_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (19603673691903 / 125000000000000 : ℝ) * u ^ 5 +
      (-862774284156679 / 250000000000000 : ℝ) * u +
      (1269603673691903 / 250000000000000 : ℝ) := by
  have hcert :
      (19603673691903 / 125000000000000 : ℝ) * u ^ 5 +
      (-862774284156679 / 250000000000000 : ℝ) * u +
      (1269603673691903 / 250000000000000 : ℝ) =
        ((19603673691903 / 125000000000000 : ℝ) * u ^ 3 +
      (5678811798744152943 / 12500000000000000000 : ℝ) * u ^ 2 +
      (4935131642016014906043549 / 5000000000000000000000000 : ℝ) * u +
      (476537956396947071332533772623 / 250000000000000000000000000000 : ℝ)) * (u - (289681 / 200000 : ℝ)) ^ 2 +
        ((106281955384570679715787203263 / 40000000000000000000000000000000000 : ℝ) * u + (10795425374406453538340929251047171570897 / 10000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM10_boundary_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (459987590773 / 6250000000000 : ℝ) * u ^ 9 +
      (-20860111683043 / 6250000000000 : ℝ) * u ^ 5 +
      (31709987590773 / 6250000000000 : ℝ) * u ^ 4 +
      (-4540012409227 / 312500000000 : ℝ) * u +
      (26709987590773 / 1250000000000 : ℝ) := by
  have hcert :
      (459987590773 / 6250000000000 : ℝ) * u ^ 9 +
      (-20860111683043 / 6250000000000 : ℝ) * u ^ 5 +
      (31709987590773 / 6250000000000 : ℝ) * u ^ 4 +
      (-4540012409227 / 312500000000 : ℝ) * u +
      (26709987590773 / 1250000000000 : ℝ) =
        ((459987590773 / 6250000000000 : ℝ) * u ^ 7 +
      (82204965191449468675111893843 / 312500000000000000000000000000 : ℝ) * u ^ 6 +
      (44072860470679078964632038779508307737296214639 / 62500000000000000000000000000000000000000000000 : ℝ) * u ^ 5 +
      (2625438912958057624608183393403421947126184540181164941318190883 / 1562500000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (51993281134019412914684380128734432800034076719300360874882438232916734492848853 / 125000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (37307813789998253719418116523438810426219300276319985453685562904592810433726118840015432081617369 / 31250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (18366573209041279662511096995839710468180321044937171637278138325584738184908080409564563887783465687265235410130851 / 6250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (522696793031078468870440806306888835414160059213591582070948271892778888236234389089232205459107716612256489759614580528107099674563 / 78125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (178711267087239591 / 100000000000000000 : ℝ)) ^ 2 +
        ((19040347405499427203781019754773127591717292888758344451928467005266443166811728431501804464924993679844184118957005619030134983013597 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (439023406146519735328813311982734215821732296277901053864661796262520149245676820768777665538768856486914002577690302582336722305468413978812189205586797 / 781250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM10_deriv_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (459987590773 / 3125000000000 : ℝ) * u ^ 5 +
      (-20860111683043 / 6250000000000 : ℝ) * u +
      (31709987590773 / 6250000000000 : ℝ) := by
  have hcert :
      (459987590773 / 3125000000000 : ℝ) * u ^ 5 +
      (-20860111683043 / 6250000000000 : ℝ) * u +
      (31709987590773 / 6250000000000 : ℝ) =
        ((459987590773 / 3125000000000 : ℝ) * u ^ 3 +
      (335628565644747131 / 781250000000000000 : ℝ) * u ^ 2 +
      (734671128110978429678271 / 781250000000000000000000 : ℝ) * u +
      (178683528204263692759820466779 / 97656250000000000000000000000 : ℝ)) * (u - (729647 / 500000 : ℝ)) ^ 2 +
        ((202284637640631124724123897013 / 39062500000000000000000000000000000 : ℝ) * u + (28738754497595056795171738417170916155589 / 24414062500000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity


lemma orderedSlackM10_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (90721618412704 / 1000000000000000 : ℝ) * u * X ^ 2 +
      (((90721618412704 / 1000000000000000 : ℝ) - 4) * u + ((90721618412704 / 1000000000000000 : ℝ) + 5)) * X +
      ((90721618412704 / 1000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := orderedSlackM10_boundary_poly_nonneg_k1 hu
  have hD := orderedSlackM10_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((2835050575397 / 15625000000000 : ℝ) * u ^ 5 +
      (-116494848273809 / 31250000000000 : ℝ) * u ^ 1 +
      (159085050575397 / 31250000000000 : ℝ)) * v :=
    mul_nonneg hD hv
  have hsq : 0 ≤ (90721618412704 / 1000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (90721618412704 / 1000000000000000 : ℝ) * u * X ^ 2 +
      (((90721618412704 / 1000000000000000 : ℝ) - 4) * u + ((90721618412704 / 1000000000000000 : ℝ) + 5)) * X +
      ((90721618412704 / 1000000000000000 : ℝ) + 1) =
      ((2835050575397 / 31250000000000 : ℝ) * u ^ 9 +
      (-116494848273809 / 31250000000000 : ℝ) * u ^ 5 +
      (159085050575397 / 31250000000000 : ℝ) * u ^ 4 +
      (-59664949424603 / 15625000000000 : ℝ) * u ^ 1 +
      (96585050575397 / 15625000000000 : ℝ)) +
        ((2835050575397 / 15625000000000 : ℝ) * u ^ 5 +
      (-116494848273809 / 31250000000000 : ℝ) * u ^ 1 +
      (159085050575397 / 31250000000000 : ℝ)) * v +
        (90721618412704 / 1000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith


lemma orderedSlackM10_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (42023014062191 / 500000000000000 : ℝ) * u * X ^ 2 +
      (((42023014062191 / 500000000000000 : ℝ) - 4) * u + ((42023014062191 / 500000000000000 : ℝ) + 5)) * X +
      ((42023014062191 / 500000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := orderedSlackM10_boundary_poly_nonneg_k2 hu
  have hD := orderedSlackM10_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((42023014062191 / 250000000000000 : ℝ) * u ^ 5 +
      (-357976985937809 / 100000000000000 : ℝ) * u +
      (2542023014062191 / 500000000000000 : ℝ)) * v :=
    mul_nonneg hD hv
  have hsq : 0 ≤ (42023014062191 / 500000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (42023014062191 / 500000000000000 : ℝ) * u * X ^ 2 +
      (((42023014062191 / 500000000000000 : ℝ) - 4) * u + ((42023014062191 / 500000000000000 : ℝ) + 5)) * X +
      ((42023014062191 / 500000000000000 : ℝ) + 1) =
      ((42023014062191 / 500000000000000 : ℝ) * u ^ 9 +
      (-357976985937809 / 100000000000000 : ℝ) * u ^ 5 +
      (2542023014062191 / 500000000000000 : ℝ) * u ^ 4 +
      (-1873930957813427 / 250000000000000 : ℝ) * u +
      (5626069042186573 / 500000000000000 : ℝ)) +
        ((42023014062191 / 250000000000000 : ℝ) * u ^ 5 +
      (-357976985937809 / 100000000000000 : ℝ) * u +
      (2542023014062191 / 500000000000000 : ℝ)) * v +
        (42023014062191 / 500000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma orderedSlackM10_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (19603673691903 / 250000000000000 : ℝ) * u * X ^ 2 +
      (((19603673691903 / 250000000000000 : ℝ) - 4) * u + ((19603673691903 / 250000000000000 : ℝ) + 5)) * X +
      ((19603673691903 / 250000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := orderedSlackM10_boundary_poly_nonneg_k3 hu
  have hD := orderedSlackM10_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((19603673691903 / 125000000000000 : ℝ) * u ^ 5 +
      (-862774284156679 / 250000000000000 : ℝ) * u +
      (1269603673691903 / 250000000000000 : ℝ)) * v :=
    mul_nonneg hD hv
  have hsq : 0 ≤ (19603673691903 / 250000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (19603673691903 / 250000000000000 : ℝ) * u * X ^ 2 +
      (((19603673691903 / 250000000000000 : ℝ) - 4) * u + ((19603673691903 / 250000000000000 : ℝ) + 5)) * X +
      ((19603673691903 / 250000000000000 : ℝ) + 1) =
      ((19603673691903 / 250000000000000 : ℝ) * u ^ 9 +
      (-862774284156679 / 250000000000000 : ℝ) * u ^ 5 +
      (1269603673691903 / 250000000000000 : ℝ) * u ^ 4 +
      (-691188978924291 / 62500000000000 : ℝ) * u +
      (1019603673691903 / 62500000000000 : ℝ)) +
        ((19603673691903 / 125000000000000 : ℝ) * u ^ 5 +
      (-862774284156679 / 250000000000000 : ℝ) * u +
      (1269603673691903 / 250000000000000 : ℝ)) * v +
        (19603673691903 / 250000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma orderedSlackM10_cleared_poly_nonneg_k4 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 4 ≤ X) :
    0 ≤ (459987590773 / 6250000000000 : ℝ) * u * X ^ 2 +
      (((459987590773 / 6250000000000 : ℝ) - 4) * u + ((459987590773 / 6250000000000 : ℝ) + 5)) * X +
      ((459987590773 / 6250000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := orderedSlackM10_boundary_poly_nonneg_k4 hu
  have hD := orderedSlackM10_deriv_poly_nonneg_k4 hu
  have hprod : 0 ≤ ((459987590773 / 3125000000000 : ℝ) * u ^ 5 +
      (-20860111683043 / 6250000000000 : ℝ) * u +
      (31709987590773 / 6250000000000 : ℝ)) * v :=
    mul_nonneg hD hv
  have hsq : 0 ≤ (459987590773 / 6250000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (459987590773 / 6250000000000 : ℝ) * u * X ^ 2 +
      (((459987590773 / 6250000000000 : ℝ) - 4) * u + ((459987590773 / 6250000000000 : ℝ) + 5)) * X +
      ((459987590773 / 6250000000000 : ℝ) + 1) =
      ((459987590773 / 6250000000000 : ℝ) * u ^ 9 +
      (-20860111683043 / 6250000000000 : ℝ) * u ^ 5 +
      (31709987590773 / 6250000000000 : ℝ) * u ^ 4 +
      (-4540012409227 / 312500000000 : ℝ) * u +
      (26709987590773 / 1250000000000 : ℝ)) +
        ((459987590773 / 3125000000000 : ℝ) * u ^ 5 +
      (-20860111683043 / 6250000000000 : ℝ) * u +
      (31709987590773 / 6250000000000 : ℝ)) * v +
        (459987590773 / 6250000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith


lemma orderedSlackM10_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (90721618412704 / 1000000000000000 : ℝ) := by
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
  have hpoly := orderedSlackM10_cleared_poly_nonneg_k1 hu hX
  have hdiff : (90721618412704 / 1000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (90721618412704 / 1000000000000000 : ℝ) * u * X ^ 2 +
      (((90721618412704 / 1000000000000000 : ℝ) - 4) * u + ((90721618412704 / 1000000000000000 : ℝ) + 5)) * X +
      ((90721618412704 / 1000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (90721618412704 / 1000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

lemma orderedSlackM10_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (42023014062191 / 500000000000000 : ℝ) := by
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
  have hpoly := orderedSlackM10_cleared_poly_nonneg_k2 hu hX
  have hdiff : (42023014062191 / 500000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (42023014062191 / 500000000000000 : ℝ) * u * X ^ 2 +
      (((42023014062191 / 500000000000000 : ℝ) - 4) * u + ((42023014062191 / 500000000000000 : ℝ) + 5)) * X +
      ((42023014062191 / 500000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (42023014062191 / 500000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

lemma orderedSlackM10_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (19603673691903 / 250000000000000 : ℝ) := by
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
  have hpoly := orderedSlackM10_cleared_poly_nonneg_k3 hu hX
  have hdiff : (19603673691903 / 250000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (19603673691903 / 250000000000000 : ℝ) * u * X ^ 2 +
      (((19603673691903 / 250000000000000 : ℝ) - 4) * u + ((19603673691903 / 250000000000000 : ℝ) + 5)) * X +
      ((19603673691903 / 250000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (19603673691903 / 250000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

lemma orderedSlackM10_negative_five_k4_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 4 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (459987590773 / 6250000000000 : ℝ) := by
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
  have hpoly := orderedSlackM10_cleared_poly_nonneg_k4 hu hX
  have hdiff : (459987590773 / 6250000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (459987590773 / 6250000000000 : ℝ) * u * X ^ 2 +
      (((459987590773 / 6250000000000 : ℝ) - 4) * u + ((459987590773 / 6250000000000 : ℝ) + 5)) * X +
      ((459987590773 / 6250000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (459987590773 / 6250000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


variable {A : Type} [DecidableEq A]


lemma sum_neg_menuCoeff_five_le_orderedSlackM10_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤
      326780355828378 / 1000000000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 326780355828378 / 1000000000000000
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
  have hbound3 : -f a3 ≤ (459987590773 / 6250000000000 : ℝ) := by
    rw [hf a3 ha3t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha3t (r := t.erase a3) (k := 4) (C := (459987590773 / 6250000000000 : ℝ))
      (by intro d hd; exact hd) (by rw [ha3card]) hsmall3 ?_
    intro u X Y hu hY0 hX hY
    exact orderedSlackM10_negative_five_k4_le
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
  have hbound2 : -f a2 ≤ (19603673691903 / 250000000000000 : ℝ) := by
    rw [hf a2 ha2t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha2t (r := (t.erase a3).erase a2) (k := 3)
      (C := (19603673691903 / 250000000000000 : ℝ)) hr2 (by rw [hr2card]) hr2q ?_
    intro u X Y hu hY0 hX hY
    exact orderedSlackM10_negative_five_k3_le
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
  have hbound1 : -f a1 ≤ (42023014062191 / 500000000000000 : ℝ) := by
    rw [hf a1 ha1t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha1t (r := ((t.erase a3).erase a2).erase a1) (k := 2)
      (C := (42023014062191 / 500000000000000 : ℝ)) hr1 (by rw [hr1card]) hr1q ?_
    intro u X Y hu hY0 hX hY
    exact orderedSlackM10_negative_five_k2_le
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
  have hbound0 : -f a0 ≤ (90721618412704 / 1000000000000000 : ℝ) := by
    rw [hf a0 ha0t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha0t (r := p) (k := 1) (C := (90721618412704 / 1000000000000000 : ℝ))
      hr0 (by rw [hp2']) hr0q ?_
    intro u X Y hu hY0 hX hY
    exact orderedSlackM10_negative_five_k1_le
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
  have hconst : ((90721618412704 / 1000000000000000 : ℝ) : ℝ) + (42023014062191 / 500000000000000 : ℝ) + (19603673691903 / 250000000000000 : ℝ) + (459987590773 / 6250000000000 : ℝ) =
      326780355828378 / 1000000000000000 := by
    norm_num
  linarith [hbound0, hbound1, hbound2, hbound3]

lemma sum_abs_menuCoeff_five_le_orderedSlackM10 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ sixFiveOrderedSlackM10AbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixFiveOrderedSlackM10AbsCap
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
        sixFiveOrderedSlackM10AbsCap := by
      norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap,
        sixFiveOrderedSlackM10AbsCap]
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
      have hcap : (1 : ℝ) ≤ sixFiveOrderedSlackM10AbsCap := by
        norm_num [sixFiveOrderedSlackM10AbsCap]
      linarith
    · by_cases hn1 : n.card = 1
      · obtain ⟨x, hnx⟩ := Finset.card_eq_one.1 hn1
        have hx : x ∈ n := by rw [hnx]; simp
        obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
        have hneg_sum := SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_one
          ht hq hf hn1 hn_mem hp_mem hx hb hc hbc
        rw [habs]
        have hcap : 1 + 2 * (453609/5000000 : ℝ) ≤ sixFiveOrderedSlackM10AbsCap := by
          norm_num [sixFiveOrderedSlackM10AbsCap]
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
          have hcap : 1 + 2 * (873843/5000000 : ℝ) ≤ sixFiveOrderedSlackM10AbsCap := by
            norm_num [sixFiveOrderedSlackM10AbsCap]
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
            have hcap : 1 + 2 * (506367/2000000 : ℝ) ≤ sixFiveOrderedSlackM10AbsCap := by
              norm_num [sixFiveOrderedSlackM10AbsCap]
            linarith
          · have hn4 : n.card = 4 := by omega
            have hp2eq : p.card = 2 := by omega
            have hneg_sum := sum_neg_menuCoeff_five_le_orderedSlackM10_of_four_neg_two_pos
              ht hcard hq hf (by simpa [n] using hn4) (by simpa [p] using hp2eq)
            rw [habs]
            have hcap : 1 + 2 * (326780355828378 / 1000000000000000 : ℝ) =
                sixFiveOrderedSlackM10AbsCap := by
              norm_num [sixFiveOrderedSlackM10AbsCap]
            linarith

/-- The canonical finite six-action menu bound with the tightened cap. -/
lemma menuMeanBound_fin_six_five_orderedSlackM10 :
    MenuMeanBound (Fin 6) 6 5 (826780355828378 / 500000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_orderedSlackM10 ht hcard hq

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_six_five_orderedSlackM10 :
    UniversalMenuBound 6 5 (826780355828378 / 500000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_orderedSlackM10 ht hcard hq

lemma sharpMenuConstant_six_five_le_orderedSlackM10 :
    sharpMenuConstant 6 5 ≤ (826780355828378 / 500000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_five_orderedSlackM10

theorem sharpMenuConstant_six_five_bracket_orderedSlackM10 :
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (826780355828378 / 500000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_five_le_orderedSlackM10⟩

lemma sharpMenuConstant_six_five_bracket_orderedSlackM10_width :
    0 < (826780355828378 / 500000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ∧
      (826780355828378 / 500000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue < 1 / 8 := by
  constructor <;> norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

lemma sixFiveOrderedSlackM10AbsCap_lt_crossReuseM8 :
    sixFiveOrderedSlackM10AbsCap <
      (4133901779142207 / 2500000000000000 : ℝ) := by
  norm_num [sixFiveOrderedSlackM10AbsCap]

lemma sixFiveOrderedSlackM10_gap_crossReuseM8 :
    (4133901779142207 / 2500000000000000 : ℝ) -
      sixFiveOrderedSlackM10AbsCap = 317 / 2500000000000000 := by
  norm_num [sixFiveOrderedSlackM10AbsCap]

theorem sharpMenuConstant_six_five_lt_crossReuseM8_cap :
    sharpMenuConstant 6 5 < (4133901779142207 / 2500000000000000 : ℝ) :=
  sharpMenuConstant_six_five_le_orderedSlackM10.trans_lt
    sixFiveOrderedSlackM10AbsCap_lt_crossReuseM8

lemma sharpMenuConstant_six_five_bracket_orderedSlackM10_width_eq :
    sixFiveOrderedSlackM10AbsCap -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue =
      19454168239324853 / 194250000000000000 := by
  norm_num [sixFiveOrderedSlackM10AbsCap,
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]



lemma sixFiveOrderedSlackM10AbsCap_lt_scalarTightenM1 :
    sixFiveOrderedSlackM10AbsCap <
      SafeAgents.Rough.Cap4.SixFiveScalarTightenM1.sixFiveScalarTightenM1AbsCap := by
  norm_num [sixFiveOrderedSlackM10AbsCap,
    SafeAgents.Rough.Cap4.SixFiveScalarTightenM1.sixFiveScalarTightenM1AbsCap]

lemma sixFiveOrderedSlackM10_gap_scalarTightenM1 :
    SafeAgents.Rough.Cap4.SixFiveScalarTightenM1.sixFiveScalarTightenM1AbsCap -
      sixFiveOrderedSlackM10AbsCap = 1 / 500000000000000 := by
  norm_num [sixFiveOrderedSlackM10AbsCap,
    SafeAgents.Rough.Cap4.SixFiveScalarTightenM1.sixFiveScalarTightenM1AbsCap]

theorem sharpMenuConstant_six_five_lt_scalarTightenM1_cap :
    sharpMenuConstant 6 5 <
      SafeAgents.Rough.Cap4.SixFiveScalarTightenM1.sixFiveScalarTightenM1AbsCap :=
  sharpMenuConstant_six_five_le_orderedSlackM10.trans_lt
    sixFiveOrderedSlackM10AbsCap_lt_scalarTightenM1

end SafeAgents.Rough.Cap4.SixFiveOrderedSlackM10
