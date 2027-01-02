import Trial.Rules.RoughCapSixFiveOrderedSlackM10

/-!
# Six-action exponent-five cap: further ordered-slack tightening

All four ordered scalar bounds are strictly lowered to 16-decimal rationals,
with fresh rational tangency points and exact square-plus-linear certificates
whose quotient and remainder coefficients are all strictly positive.  The
resulting cap is `8267803558283739/5000000000000000`, strictly below the
preceding cap by `41/5000000000000000`.
-/


namespace SafeAgents.Rough.Cap4.SixFiveOrderedSlackM1Tighten

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

noncomputable def sixFiveOrderedSlackM1TightenNegativeSum : ℝ :=
  3267803558283739 / 10000000000000000

noncomputable def sixFiveOrderedSlackM1TightenAbsCap : ℝ :=
  8267803558283739 / 5000000000000000

lemma sixFiveOrderedSlackM1TightenAbsCap_eq :
    sixFiveOrderedSlackM1TightenAbsCap = 1 + 2 * sixFiveOrderedSlackM1TightenNegativeSum := by
  norm_num [sixFiveOrderedSlackM1TightenAbsCap, sixFiveOrderedSlackM1TightenNegativeSum]


set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Tighten_boundary_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (226804046031759 / 2500000000000000 : ℝ) * u ^ 9 +
      (-9319587861904723 / 2500000000000000 : ℝ) * u ^ 5 +
      (12726804046031759 / 2500000000000000 : ℝ) * u ^ 4 +
      (-4773195953968241 / 1250000000000000 : ℝ) * u +
      (7726804046031759 / 1250000000000000 : ℝ) := by
  have hcert :
      (226804046031759 / 2500000000000000 : ℝ) * u ^ 9 +
      (-9319587861904723 / 2500000000000000 : ℝ) * u ^ 5 +
      (12726804046031759 / 2500000000000000 : ℝ) * u ^ 4 +
      (-4773195953968241 / 1250000000000000 : ℝ) * u +
      (7726804046031759 / 1250000000000000 : ℝ) =
        ((226804046031759 / 2500000000000000 : ℝ) * u ^ 7 +
      (313590290913559620468387037221 / 1000000000000000000000000000000 : ℝ) * u ^ 6 +
      (1300755506030267935685710042791003571287328197 / 1600000000000000000000000000000000000000000000 : ℝ) * u ^ 5 +
      (599495915351127972989879323307762611799840775668836541760381 / 320000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (65431535070557556901177993079619692583859341413891534550150658169971161439 / 204800000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (245370506455614637308421508944910626918693704550644471344808036002695562791634651769231423 / 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (731611807882499102448957140118946639919452621782342747309450162707093513124189914339751514786275530083153 / 655360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (135620758748039212697167148314912809287339045117733601828253491011693251421266791667120195276006469272463064598286443501 / 65536000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (1382648574398219 / 800000000000000 : ℝ)) ^ 2 +
        ((382308779321472020782485709809563675571116906740178193196650132898938418350762747363772657045295314427643088221366722471 / 419430400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (1675210391014562327130759037437048848300964731470583413778170206025608647675116721947548342887075244042424133674856611321777073198924539 / 41943040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Tighten_deriv_poly_nonneg_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (226804046031759 / 1250000000000000 : ℝ) * u ^ 5 +
      (-9319587861904723 / 2500000000000000 : ℝ) * u +
      (12726804046031759 / 2500000000000000 : ℝ) := by
  have hcert :
      (226804046031759 / 1250000000000000 : ℝ) * u ^ 5 +
      (-9319587861904723 / 2500000000000000 : ℝ) * u +
      (12726804046031759 / 2500000000000000 : ℝ) =
        ((226804046031759 / 1250000000000000 : ℝ) * u ^ 3 +
      (322914301774131162081 / 625000000000000000000 : ℝ) * u ^ 2 +
      (1379256430138905627579847437 / 1250000000000000000000000000 : ℝ) * u +
      (654576251906046045805818669018561 / 312500000000000000000000000000000 : ℝ)) * (u - (1423759 / 1000000 : ℝ)) ^ 2 +
        ((43647027912130446582383197390799 / 250000000000000000000000000000000000000 : ℝ) * u + (263965734143360410477367504312681266073406559 / 312500000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Tighten_boundary_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (420230140621907 / 5000000000000000 : ℝ) * u ^ 9 +
      (-3579769859378093 / 1000000000000000 : ℝ) * u ^ 5 +
      (25420230140621907 / 5000000000000000 : ℝ) * u ^ 4 +
      (-18739309578134279 / 2500000000000000 : ℝ) * u +
      (56260690421865721 / 5000000000000000 : ℝ) := by
  have hcert :
      (420230140621907 / 5000000000000000 : ℝ) * u ^ 9 +
      (-3579769859378093 / 1000000000000000 : ℝ) * u ^ 5 +
      (25420230140621907 / 5000000000000000 : ℝ) * u ^ 4 +
      (-18739309578134279 / 2500000000000000 : ℝ) * u +
      (56260690421865721 / 5000000000000000 : ℝ) =
        ((420230140621907 / 5000000000000000 : ℝ) * u ^ 7 +
      (73477662891116644452360007889257 / 250000000000000000000000000000000 : ℝ) * u ^ 6 +
      (38542929852322401549937510078190416939215477372321 / 50000000000000000000000000000000000000000000000000 : ℝ) * u ^ 5 +
      (2246423354540682895029710134801767033934221915221086783583422701457 / 1250000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (34812397782723542947430405048398334770250559513119714618804645295480106165545746307 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (20176826716247303039886959564276620310817722765670290871971062664785982157851348592066496588394900971 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (8790178492015063139049289377123957262729883002473988451204296133382039439581800802501259753544274593079470080167419549 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (230026991377397693533133205445881546754386061309829122516946024415175159348066718682799984953116407750397531415687499090289897886685857 / 62500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (174851006123396051 / 100000000000000000 : ℝ)) ^ 2 +
        ((692815127758592819069617562211995983543247229839497600982204158059633658522404358467034711148889712089649952834389457521491800082156363 / 50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (14955699123179772750601262012773486679177810951910173495772919744708061365609399046314350796673186302335819520005851632200496997342299971280125472360141943 / 625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Tighten_deriv_poly_nonneg_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (420230140621907 / 2500000000000000 : ℝ) * u ^ 5 +
      (-3579769859378093 / 1000000000000000 : ℝ) * u +
      (25420230140621907 / 5000000000000000 : ℝ) := by
  have hcert :
      (420230140621907 / 2500000000000000 : ℝ) * u ^ 5 +
      (-3579769859378093 / 1000000000000000 : ℝ) * u +
      (25420230140621907 / 5000000000000000 : ℝ) =
        ((420230140621907 / 2500000000000000 : ℝ) * u ^ 3 +
      (150925234774217277143 / 312500000000000000000 : ℝ) * u ^ 2 +
      (162613941431776082605893921 / 156250000000000000000000000 : ℝ) * u +
      (19467544817093649430608065277743 / 9765625000000000000000000000000 : ℝ)) * (u - (359149 / 250000 : ℝ)) ^ 2 +
        ((11246916529208728456036436120707 / 1953125000000000000000000000000000000 : ℝ) * u + (591975684437203702470243117970003684201657 / 610351562500000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Tighten_boundary_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (392073473838051 / 5000000000000000 : ℝ) * u ^ 9 +
      (-17255485683133643 / 5000000000000000 : ℝ) * u ^ 5 +
      (25392073473838051 / 5000000000000000 : ℝ) * u ^ 4 +
      (-13823779578485847 / 1250000000000000 : ℝ) * u +
      (20392073473838051 / 1250000000000000 : ℝ) := by
  have hcert :
      (392073473838051 / 5000000000000000 : ℝ) * u ^ 9 +
      (-17255485683133643 / 5000000000000000 : ℝ) * u ^ 5 +
      (25392073473838051 / 5000000000000000 : ℝ) * u ^ 4 +
      (-13823779578485847 / 1250000000000000 : ℝ) * u +
      (20392073473838051 / 1250000000000000 : ℝ) =
        ((392073473838051 / 5000000000000000 : ℝ) * u ^ 7 +
      (8665729228005868531575137598147 / 31250000000000000000000000000000 : ℝ) * u ^ 6 +
      (574597885835044049928958766374586584910434975977 / 781250000000000000000000000000000000000000000000 : ℝ) * u ^ 5 +
      (4233313418603322873151974722459147218321248754815533507853294723 / 2441406250000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (9310701796369837524318368253256160934508071898063971264704154149223400789413731 / 24414062500000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (767413494002031544121719461138015765473898871651677873970314967675691847564848909255962033605321 / 762939453125000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (45104490391185145118382662828189649134143675318162831141208608227492226317924305029765483803472675821288659390453 / 19073486328125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (155505659801187574187092070892267774310207478828148590920417977716135598192162575506155187135432324841486629962695476751476879363 / 29802322387695312500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (22102309404347297 / 12500000000000000 : ℝ)) ^ 2 +
        ((2989976841981317743349469803270426197855160275908612389073335415913439732296431661856785322917967035684067265473604894858817186299 / 2980232238769531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (125130020705854210161356472103184039409546505318173978491226408114332150069403445340098858675465907166038288367529134278831594121308556634650435133 / 4656612873077392578125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Tighten_deriv_poly_nonneg_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (392073473838051 / 2500000000000000 : ℝ) * u ^ 5 +
      (-17255485683133643 / 5000000000000000 : ℝ) * u +
      (25392073473838051 / 5000000000000000 : ℝ) := by
  have hcert :
      (392073473838051 / 2500000000000000 : ℝ) * u ^ 5 +
      (-17255485683133643 / 5000000000000000 : ℝ) * u +
      (25392073473838051 / 5000000000000000 : ℝ) =
        ((392073473838051 / 2500000000000000 : ℝ) * u ^ 3 +
      (113576235974880451731 / 250000000000000000000 : ℝ) * u ^ 2 +
      (98702632840318032413663433 / 100000000000000000000000000 : ℝ) * u +
      (9530759127938722649207478978291 / 5000000000000000000000000000000 : ℝ)) * (u - (289681 / 200000 : ℝ)) ^ 2 +
        ((2125639034235745071717910315171 / 800000000000000000000000000000000000 : ℝ) * u + (215908507488147069493851879684021990949549 / 200000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Tighten_boundary_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (735980145236787 / 10000000000000000 : ℝ) * u ^ 9 +
      (-33376178692868917 / 10000000000000000 : ℝ) * u ^ 5 +
      (50735980145236787 / 10000000000000000 : ℝ) * u ^ 4 +
      (-7264019854763213 / 500000000000000 : ℝ) * u +
      (42735980145236787 / 2000000000000000 : ℝ) := by
  have hcert :
      (735980145236787 / 10000000000000000 : ℝ) * u ^ 9 +
      (-33376178692868917 / 10000000000000000 : ℝ) * u ^ 5 +
      (50735980145236787 / 10000000000000000 : ℝ) * u ^ 4 +
      (-7264019854763213 / 500000000000000 : ℝ) * u +
      (42735980145236787 / 2000000000000000 : ℝ) =
        ((735980145236787 / 10000000000000000 : ℝ) * u ^ 7 +
      (32881986076579488722817386007147 / 125000000000000000000000000000000 : ℝ) * u ^ 6 +
      (4407286047067905660405038650866918470440782234921 / 6250000000000000000000000000000000000000000000000 : ℝ) * u ^ 5 +
      (65635972823951970345264765385007959616937315287619847710061674267 / 39062500000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (324958007087661012260929421837020369503022355139308305461627313832868215343739027 / 781250000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (58293459046875084808985007683569950088318815446956555324113152715914658051991459962234286058609761 / 48828125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (7174442659781890328461603674669547709103900563328303765090197172673825621103529331411193977097193599814568915756629 / 2441406250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (51044608694441609970584298146044006005160664616356322041000180524217916686077153484043835459610339968255071531682593429464736586107 / 7629394531250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (44677816771810281 / 25000000000000000 : ℝ)) ^ 2 +
        ((246427048057025173656664583450322822894951995603109031375120097929315431813188730768788899115274478263687295855578398537836019294603 / 1525878906250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u + (195426442365841559107139138412781269409964516402999314982624888496160147876531090289433434969088099757199814783711335758458643788751785576584781865173 / 4768371582031250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 20000000 in
lemma orderedSlackM1Tighten_deriv_poly_nonneg_k4 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (735980145236787 / 5000000000000000 : ℝ) * u ^ 5 +
      (-33376178692868917 / 10000000000000000 : ℝ) * u +
      (50735980145236787 / 10000000000000000 : ℝ) := by
  have hcert :
      (735980145236787 / 5000000000000000 : ℝ) * u ^ 5 +
      (-33376178692868917 / 10000000000000000 : ℝ) * u +
      (50735980145236787 / 10000000000000000 : ℝ) =
        ((735980145236787 / 5000000000000000 : ℝ) * u ^ 3 +
      (537005705031585924189 / 1250000000000000000000 : ℝ) * u ^ 2 +
      (1175473804977544724480193849 / 1250000000000000000000000000 : ℝ) * u +
      (285893645126816858527600000447101 / 156250000000000000000000000000000 : ℝ)) * (u - (729647 / 500000 : ℝ)) ^ 2 +
        ((323655415809124087757526225903347 / 62500000000000000000000000000000000000 : ℝ) * u + (45982007196154728574417989984261848300571491 / 39062500000000000000000000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma orderedSlackM1Tighten_cleared_poly_nonneg_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (226804046031759 / 2500000000000000 : ℝ) * u * X ^ 2 +
      (((226804046031759 / 2500000000000000 : ℝ) - 4) * u + ((226804046031759 / 2500000000000000 : ℝ) + 5)) * X +
      ((226804046031759 / 2500000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := orderedSlackM1Tighten_boundary_poly_nonneg_k1 hu
  have hD := orderedSlackM1Tighten_deriv_poly_nonneg_k1 hu
  have hprod : 0 ≤ ((226804046031759 / 1250000000000000 : ℝ) * u ^ 5 +
      (-9319587861904723 / 2500000000000000 : ℝ) * u +
      (12726804046031759 / 2500000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (226804046031759 / 2500000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (226804046031759 / 2500000000000000 : ℝ) * u * X ^ 2 +
      (((226804046031759 / 2500000000000000 : ℝ) - 4) * u + ((226804046031759 / 2500000000000000 : ℝ) + 5)) * X +
      ((226804046031759 / 2500000000000000 : ℝ) + 1) =
      ((226804046031759 / 2500000000000000 : ℝ) * u ^ 9 +
      (-9319587861904723 / 2500000000000000 : ℝ) * u ^ 5 +
      (12726804046031759 / 2500000000000000 : ℝ) * u ^ 4 +
      (-4773195953968241 / 1250000000000000 : ℝ) * u +
      (7726804046031759 / 1250000000000000 : ℝ)) +
        (((226804046031759 / 1250000000000000 : ℝ) * u ^ 5 +
      (-9319587861904723 / 2500000000000000 : ℝ) * u +
      (12726804046031759 / 2500000000000000 : ℝ)) * v) +
        (226804046031759 / 2500000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma orderedSlackM1Tighten_cleared_poly_nonneg_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (420230140621907 / 5000000000000000 : ℝ) * u * X ^ 2 +
      (((420230140621907 / 5000000000000000 : ℝ) - 4) * u + ((420230140621907 / 5000000000000000 : ℝ) + 5)) * X +
      ((420230140621907 / 5000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := orderedSlackM1Tighten_boundary_poly_nonneg_k2 hu
  have hD := orderedSlackM1Tighten_deriv_poly_nonneg_k2 hu
  have hprod : 0 ≤ ((420230140621907 / 2500000000000000 : ℝ) * u ^ 5 +
      (-3579769859378093 / 1000000000000000 : ℝ) * u +
      (25420230140621907 / 5000000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (420230140621907 / 5000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (420230140621907 / 5000000000000000 : ℝ) * u * X ^ 2 +
      (((420230140621907 / 5000000000000000 : ℝ) - 4) * u + ((420230140621907 / 5000000000000000 : ℝ) + 5)) * X +
      ((420230140621907 / 5000000000000000 : ℝ) + 1) =
      ((420230140621907 / 5000000000000000 : ℝ) * u ^ 9 +
      (-3579769859378093 / 1000000000000000 : ℝ) * u ^ 5 +
      (25420230140621907 / 5000000000000000 : ℝ) * u ^ 4 +
      (-18739309578134279 / 2500000000000000 : ℝ) * u +
      (56260690421865721 / 5000000000000000 : ℝ)) +
        (((420230140621907 / 2500000000000000 : ℝ) * u ^ 5 +
      (-3579769859378093 / 1000000000000000 : ℝ) * u +
      (25420230140621907 / 5000000000000000 : ℝ)) * v) +
        (420230140621907 / 5000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma orderedSlackM1Tighten_cleared_poly_nonneg_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (392073473838051 / 5000000000000000 : ℝ) * u * X ^ 2 +
      (((392073473838051 / 5000000000000000 : ℝ) - 4) * u + ((392073473838051 / 5000000000000000 : ℝ) + 5)) * X +
      ((392073473838051 / 5000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := orderedSlackM1Tighten_boundary_poly_nonneg_k3 hu
  have hD := orderedSlackM1Tighten_deriv_poly_nonneg_k3 hu
  have hprod : 0 ≤ ((392073473838051 / 2500000000000000 : ℝ) * u ^ 5 +
      (-17255485683133643 / 5000000000000000 : ℝ) * u +
      (25392073473838051 / 5000000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (392073473838051 / 5000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (392073473838051 / 5000000000000000 : ℝ) * u * X ^ 2 +
      (((392073473838051 / 5000000000000000 : ℝ) - 4) * u + ((392073473838051 / 5000000000000000 : ℝ) + 5)) * X +
      ((392073473838051 / 5000000000000000 : ℝ) + 1) =
      ((392073473838051 / 5000000000000000 : ℝ) * u ^ 9 +
      (-17255485683133643 / 5000000000000000 : ℝ) * u ^ 5 +
      (25392073473838051 / 5000000000000000 : ℝ) * u ^ 4 +
      (-13823779578485847 / 1250000000000000 : ℝ) * u +
      (20392073473838051 / 1250000000000000 : ℝ)) +
        (((392073473838051 / 2500000000000000 : ℝ) * u ^ 5 +
      (-17255485683133643 / 5000000000000000 : ℝ) * u +
      (25392073473838051 / 5000000000000000 : ℝ)) * v) +
        (392073473838051 / 5000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma orderedSlackM1Tighten_cleared_poly_nonneg_k4 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 4 ≤ X) :
    0 ≤ (735980145236787 / 10000000000000000 : ℝ) * u * X ^ 2 +
      (((735980145236787 / 10000000000000000 : ℝ) - 4) * u + ((735980145236787 / 10000000000000000 : ℝ) + 5)) * X +
      ((735980145236787 / 10000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 4)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := orderedSlackM1Tighten_boundary_poly_nonneg_k4 hu
  have hD := orderedSlackM1Tighten_deriv_poly_nonneg_k4 hu
  have hprod : 0 ≤ ((735980145236787 / 5000000000000000 : ℝ) * u ^ 5 +
      (-33376178692868917 / 10000000000000000 : ℝ) * u +
      (50735980145236787 / 10000000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (735980145236787 / 10000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (735980145236787 / 10000000000000000 : ℝ) * u * X ^ 2 +
      (((735980145236787 / 10000000000000000 : ℝ) - 4) * u + ((735980145236787 / 10000000000000000 : ℝ) + 5)) * X +
      ((735980145236787 / 10000000000000000 : ℝ) + 1) =
      ((735980145236787 / 10000000000000000 : ℝ) * u ^ 9 +
      (-33376178692868917 / 10000000000000000 : ℝ) * u ^ 5 +
      (50735980145236787 / 10000000000000000 : ℝ) * u ^ 4 +
      (-7264019854763213 / 500000000000000 : ℝ) * u +
      (42735980145236787 / 2000000000000000 : ℝ)) +
        (((735980145236787 / 5000000000000000 : ℝ) * u ^ 5 +
      (-33376178692868917 / 10000000000000000 : ℝ) * u +
      (50735980145236787 / 10000000000000000 : ℝ)) * v) +
        (735980145236787 / 10000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith


lemma orderedSlackM1Tighten_negative_five_k1_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (226804046031759 / 2500000000000000 : ℝ) := by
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
  have hpoly := orderedSlackM1Tighten_cleared_poly_nonneg_k1 hu hX
  have hdiff : (226804046031759 / 2500000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (226804046031759 / 2500000000000000 : ℝ) * u * X ^ 2 +
      (((226804046031759 / 2500000000000000 : ℝ) - 4) * u + ((226804046031759 / 2500000000000000 : ℝ) + 5)) * X +
      ((226804046031759 / 2500000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (226804046031759 / 2500000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

lemma orderedSlackM1Tighten_negative_five_k2_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (420230140621907 / 5000000000000000 : ℝ) := by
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
  have hpoly := orderedSlackM1Tighten_cleared_poly_nonneg_k2 hu hX
  have hdiff : (420230140621907 / 5000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (420230140621907 / 5000000000000000 : ℝ) * u * X ^ 2 +
      (((420230140621907 / 5000000000000000 : ℝ) - 4) * u + ((420230140621907 / 5000000000000000 : ℝ) + 5)) * X +
      ((420230140621907 / 5000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (420230140621907 / 5000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

lemma orderedSlackM1Tighten_negative_five_k3_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (392073473838051 / 5000000000000000 : ℝ) := by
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
  have hpoly := orderedSlackM1Tighten_cleared_poly_nonneg_k3 hu hX
  have hdiff : (392073473838051 / 5000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (392073473838051 / 5000000000000000 : ℝ) * u * X ^ 2 +
      (((392073473838051 / 5000000000000000 : ℝ) - 4) * u + ((392073473838051 / 5000000000000000 : ℝ) + 5)) * X +
      ((392073473838051 / 5000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (392073473838051 / 5000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

lemma orderedSlackM1Tighten_negative_five_k4_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 4 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (735980145236787 / 10000000000000000 : ℝ) := by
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
  have hpoly := orderedSlackM1Tighten_cleared_poly_nonneg_k4 hu hX
  have hdiff : (735980145236787 / 10000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (735980145236787 / 10000000000000000 : ℝ) * u * X ^ 2 +
      (((735980145236787 / 10000000000000000 : ℝ) - 4) * u + ((735980145236787 / 10000000000000000 : ℝ) + 5)) * X +
      ((735980145236787 / 10000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (735980145236787 / 10000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


variable {A : Type} [DecidableEq A]


lemma sum_neg_menuCoeff_five_le_orderedSlackM1Tighten_of_four_neg_two_pos
    {t : Finset A} (ht : t.Nonempty) (hcard : t.card ≤ 6) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a)
    (hn4 : (t.filter fun a => f a < 0).card = 4)
    (hp2 : (t.filter fun a => ¬ f a < 0).card = 2) :
    (∑ x ∈ (t.filter fun a => f a < 0), -f x) ≤
      3267803558283739 / 10000000000000000 := by
  classical
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ x ∈ n, -f x) ≤ 3267803558283739 / 10000000000000000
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
  have hbound3 : -f a3 ≤ (735980145236787 / 10000000000000000 : ℝ) := by
    rw [hf a3 ha3t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha3t (r := t.erase a3) (k := 4) (C := (735980145236787 / 10000000000000000 : ℝ))
      (by intro d hd; exact hd) (by rw [ha3card]) hsmall3 ?_
    intro u X Y hu hY0 hX hY
    exact orderedSlackM1Tighten_negative_five_k4_le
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
  have hbound2 : -f a2 ≤ (392073473838051 / 5000000000000000 : ℝ) := by
    rw [hf a2 ha2t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha2t (r := (t.erase a3).erase a2) (k := 3)
      (C := (392073473838051 / 5000000000000000 : ℝ)) hr2 (by rw [hr2card]) hr2q ?_
    intro u X Y hu hY0 hX hY
    exact orderedSlackM1Tighten_negative_five_k3_le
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
  have hbound1 : -f a1 ≤ (420230140621907 / 5000000000000000 : ℝ) := by
    rw [hf a1 ha1t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha1t (r := ((t.erase a3).erase a2).erase a1) (k := 2)
      (C := (420230140621907 / 5000000000000000 : ℝ)) hr1 (by rw [hr1card]) hr1q ?_
    intro u X Y hu hY0 hX hY
    exact orderedSlackM1Tighten_negative_five_k2_le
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
  have hbound0 : -f a0 ≤ (226804046031759 / 2500000000000000 : ℝ) := by
    rw [hf a0 ha0t]
    refine SafeAgents.Rough.Cap4.FiveFiveRefined.M1.neg_menuCoeff_five_le_of_smaller_card
      ht hq ha0t (r := p) (k := 1) (C := (226804046031759 / 2500000000000000 : ℝ))
      hr0 (by rw [hp2']) hr0q ?_
    intro u X Y hu hY0 hX hY
    exact orderedSlackM1Tighten_negative_five_k1_le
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
  have hconst : ((226804046031759 / 2500000000000000 : ℝ) : ℝ) + (420230140621907 / 5000000000000000 : ℝ) + (392073473838051 / 5000000000000000 : ℝ) + (735980145236787 / 10000000000000000 : ℝ) =
      3267803558283739 / 10000000000000000 := by
    norm_num
  linarith [hbound0, hbound1, hbound2, hbound3]

lemma sum_abs_menuCoeff_five_le_orderedSlackM1Tighten {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ sixFiveOrderedSlackM1TightenAbsCap := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ sixFiveOrderedSlackM1TightenAbsCap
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
        sixFiveOrderedSlackM1TightenAbsCap := by
      norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFivePositiveCap,
        sixFiveOrderedSlackM1TightenAbsCap]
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
      have hcap : (1 : ℝ) ≤ sixFiveOrderedSlackM1TightenAbsCap := by
        norm_num [sixFiveOrderedSlackM1TightenAbsCap]
      linarith
    · by_cases hn1 : n.card = 1
      · obtain ⟨x, hnx⟩ := Finset.card_eq_one.1 hn1
        have hx : x ∈ n := by rw [hnx]; simp
        obtain ⟨b, c, hb, hc, hbc⟩ := hp_two
        have hneg_sum := SafeAgents.Rough.Cap4.SixFiveOrderedM4.sum_neg_menuCoeff_five_le_refined_of_ordered_one
          ht hq hf hn1 hn_mem hp_mem hx hb hc hbc
        rw [habs]
        have hcap : 1 + 2 * (453609/5000000 : ℝ) ≤ sixFiveOrderedSlackM1TightenAbsCap := by
          norm_num [sixFiveOrderedSlackM1TightenAbsCap]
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
          have hcap : 1 + 2 * (873843/5000000 : ℝ) ≤ sixFiveOrderedSlackM1TightenAbsCap := by
            norm_num [sixFiveOrderedSlackM1TightenAbsCap]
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
            have hcap : 1 + 2 * (506367/2000000 : ℝ) ≤ sixFiveOrderedSlackM1TightenAbsCap := by
              norm_num [sixFiveOrderedSlackM1TightenAbsCap]
            linarith
          · have hn4 : n.card = 4 := by omega
            have hp2eq : p.card = 2 := by omega
            have hneg_sum := sum_neg_menuCoeff_five_le_orderedSlackM1Tighten_of_four_neg_two_pos
              ht hcard hq hf (by simpa [n] using hn4) (by simpa [p] using hp2eq)
            rw [habs]
            have hcap : 1 + 2 * (3267803558283739 / 10000000000000000 : ℝ) =
                sixFiveOrderedSlackM1TightenAbsCap := by
              norm_num [sixFiveOrderedSlackM1TightenAbsCap]
            linarith

/-- The canonical finite six-action menu bound with the further tightened cap. -/
lemma menuMeanBound_fin_six_five_orderedSlackM1Tighten :
    MenuMeanBound (Fin 6) 6 5 (8267803558283739 / 5000000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_orderedSlackM1Tighten ht hcard hq

/-- The further tightened cap uniformly over all action types. -/
lemma universalMenuBound_six_five_orderedSlackM1Tighten :
    UniversalMenuBound 6 5 (8267803558283739 / 5000000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_orderedSlackM1Tighten ht hcard hq

lemma sharpMenuConstant_six_five_le_orderedSlackM1Tighten :
    sharpMenuConstant 6 5 ≤ (8267803558283739 / 5000000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_six_five_orderedSlackM1Tighten

theorem sharpMenuConstant_six_five_bracket_orderedSlackM1Tighten :
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ≤ sharpMenuConstant 6 5 ∧
      sharpMenuConstant 6 5 ≤ (8267803558283739 / 5000000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_five_le_orderedSlackM1Tighten⟩

lemma sharpMenuConstant_six_five_bracket_orderedSlackM1Tighten_width :
    0 < (8267803558283739 / 5000000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue ∧
      (8267803558283739 / 5000000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue < 1 / 8 := by
  constructor <;>
    norm_num [SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

lemma sharpMenuConstant_six_five_bracket_orderedSlackM1Tighten_width_eq :
    sixFiveOrderedSlackM1TightenAbsCap -
        SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue =
      389083364786465203 / 3885000000000000000 := by
  norm_num [sixFiveOrderedSlackM1TightenAbsCap,
    SafeAgents.Rough.Cap4.SixFiveFirstM8.sixFiveWitnessValue]

lemma sixFiveOrderedSlackM1TightenAbsCap_lt_orderedSlackM10 :
    sixFiveOrderedSlackM1TightenAbsCap < (826780355828378 / 500000000000000 : ℝ) := by
  norm_num [sixFiveOrderedSlackM1TightenAbsCap]

lemma sixFiveOrderedSlackM1Tighten_gap_orderedSlackM10 :
    (826780355828378 / 500000000000000 : ℝ) - sixFiveOrderedSlackM1TightenAbsCap =
      41 / 5000000000000000 := by
  norm_num [sixFiveOrderedSlackM1TightenAbsCap]

theorem sharpMenuConstant_six_five_lt_orderedSlackM10_cap :
    sharpMenuConstant 6 5 < (826780355828378 / 500000000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_six_five_le_orderedSlackM1Tighten
  norm_num

end SafeAgents.Rough.Cap4.SixFiveOrderedSlackM1Tighten
