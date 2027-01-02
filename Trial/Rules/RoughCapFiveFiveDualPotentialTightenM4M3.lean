import Trial.Rules.RoughCapFiveFiveDualPotentialTightenM4

/-!
# A further variational tightening of the five-action exponent-five cap (m3)

All three ordered negative scalar envelopes are lowered strictly below the
previously certified values in `RoughCapFiveFiveDualPotentialTightenM4.lean`:
the first to `22680404603175849/250000000000000000` (from
`453608092063517/5000000000000000`, lowering by `1/250000000000000000`),
the middle to `84046028124381309/1000000000000000000` (from
`8404602812438131/100000000000000000`, lowering by `1/1000000000000000000`), and
the third to `19603673691902529/250000000000000000` (from
`1960367369190253/25000000000000000`, lowering by `1/250000000000000000`).
Each scalar certificate below is an exact quotient-plus-remainder identity:
the quotient has strictly positive rational coefficients and the remainder is
a strictly positive linear polynomial on `u ≥ 0`.
Their sum is `253182341304694821/1000000000000000000`, giving the explicit cap
`753182341304694821/500000000000000000`.
This is strictly below the preceding cap
`75318234130469483/50000000000000000` by exactly `9/500000000000000000`.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveDualPotentialTightenM4M3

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
    0 ≤ (22680404603175849/250000000000000000 : ℝ) * u ^ 9 + (-931958786190472453/250000000000000000 : ℝ) * u ^ 5 + (1272680404603175849/250000000000000000 : ℝ) * u ^ 4 + (-477319595396824151/125000000000000000 : ℝ) * u + (772680404603175849/125000000000000000 : ℝ) := by
  have hcert :
      (22680404603175849/250000000000000000 : ℝ) * u ^ 9 + (-931958786190472453/250000000000000000 : ℝ) * u ^ 5 + (1272680404603175849/250000000000000000 : ℝ) * u ^ 4 + (-477319595396824151/125000000000000000 : ℝ) * u + (772680404603175849/125000000000000000 : ℝ) =
        ((22680404603175849/250000000000000000 : ℝ) * u ^ 7 + (15956357365932004571456007/50882816937500000000000000 : ℝ) * u ^ 6 + (33677354285868578631704780715965403/41424976951922190062500000000000000 : ℝ) * u ^ 5 + (7897682449180166117133820464266356247267943/4215639037769627071388538367187500000000000 : ℝ) * u ^ 4 + (35088247836932497995969744345603272936732409768220427/109825837789906218276406907736727920250000000000000000 : ℝ) * u ^ 3 + (53562157882062954946801077790024999970320872613774155116578747/89411967988341883037621271386054067381213587750000000000000000 : ℝ) * u ^ 2 + (10157751209177504242521414635810839615921219680808132687834624957914549/9099065598344820337534639154785192002071162024141685031250000000000000 : ℝ) * u + (30659435888352261592985618822440269542092725608155396324633191262121915693326653/14815554852572268679555264133697748856869633859913706080252086937500000000000000 : ℝ)) * (u - (1407061086/814125071 : ℝ)) ^ 2 + ((1649861667069370548457615331154632757101931405421751746239664175168215421/4824685858501917108549602264508173312255663801578500006583344790356144025000000000000000 : ℝ) * u + (9516501395611137512509419735877248114968350023381208445829509846279258230076374143/19639488585527846098170298253072386889602237313061131149665830224330879348196753875000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma variational_deriv_poly_nonneg_first {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (22680404603175849/125000000000000000 : ℝ) * u ^ 5 + (-931958786190472453/250000000000000000 : ℝ) * u + (1272680404603175849/250000000000000000 : ℝ) := by
  have hcert :
      (22680404603175849/125000000000000000 : ℝ) * u ^ 5 + (-931958786190472453/250000000000000000 : ℝ) * u + (1272680404603175849/250000000000000000 : ℝ) =
        ((22680404603175849/125000000000000000 : ℝ) * u ^ 3 + (657731733492099621/1250000000000000000 : ℝ) * u ^ 2 + (57222660813812667027/50000000000000000000 : ℝ) * u + (553152387866855781261/250000000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((1130078669091258408569/4000000000000000000000 : ℝ) * u + (43871003645244627559499/100000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_first {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (22680404603175849/250000000000000000 : ℝ) * u * X ^ 2 +
      (((22680404603175849/250000000000000000 : ℝ) - 4) * u + ((22680404603175849/250000000000000000 : ℝ) + 5)) * X +
      ((22680404603175849/250000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_first hu
  have hD := variational_deriv_poly_nonneg_first hu
  have hprod : 0 ≤ ((22680404603175849/125000000000000000 : ℝ) * u ^ 5 + (-931958786190472453/250000000000000000 : ℝ) * u + (1272680404603175849/250000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (22680404603175849/250000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (22680404603175849/250000000000000000 : ℝ) * u * X ^ 2 +
      (((22680404603175849/250000000000000000 : ℝ) - 4) * u + ((22680404603175849/250000000000000000 : ℝ) + 5)) * X +
      ((22680404603175849/250000000000000000 : ℝ) + 1) =
      (22680404603175849/250000000000000000 : ℝ) * u ^ 9 + (-931958786190472453/250000000000000000 : ℝ) * u ^ 5 + (1272680404603175849/250000000000000000 : ℝ) * u ^ 4 + (-477319595396824151/125000000000000000 : ℝ) * u + (772680404603175849/125000000000000000 : ℝ) +
        ((22680404603175849/125000000000000000 : ℝ) * u ^ 5 + (-931958786190472453/250000000000000000 : ℝ) * u + (1272680404603175849/250000000000000000 : ℝ)) * v +
        (22680404603175849/250000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_first_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (22680404603175849/250000000000000000 : ℝ) := by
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
  have hdiff : (22680404603175849/250000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (22680404603175849/250000000000000000 : ℝ) * u * X ^ 2 +
      (((22680404603175849/250000000000000000 : ℝ) - 4) * u + ((22680404603175849/250000000000000000 : ℝ) + 5)) * X +
      ((22680404603175849/250000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (22680404603175849/250000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

set_option maxHeartbeats 8000000 in
lemma variational_boundary_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (84046028124381309/1000000000000000000 : ℝ) * u ^ 9 + (-715953971875618691/200000000000000000 : ℝ) * u ^ 5 + (5084046028124381309/1000000000000000000 : ℝ) * u ^ 4 + (-3747861915626856073/500000000000000000 : ℝ) * u + (11252138084373143927/1000000000000000000 : ℝ) := by
  have hcert :
      (84046028124381309/1000000000000000000 : ℝ) * u ^ 9 + (-715953971875618691/200000000000000000 : ℝ) * u ^ 5 + (5084046028124381309/1000000000000000000 : ℝ) * u ^ 4 + (-3747861915626856073/500000000000000000 : ℝ) * u + (11252138084373143927/1000000000000000000 : ℝ) =
        ((84046028124381309/1000000000000000000 : ℝ) * u ^ 7 + (222240179580789087379200483/756148776500000000000000000 : ℝ) * u ^ 6 + (1762987443511565620683665631754788663/2287043888809787809000000000000000000 : ℝ) * u ^ 5 + (1553936792288960693080263914009500806042366627/864672719162661546499982844250000000000000000 : ℝ) * u ^ 4 + (182088674744382903770843424321525231978605167354272989/523056974934219706295647907960502048100000000000000000 : ℝ) * u ^ 3 + (1276818299404916260637029883300088085391647591083364625817670169/1582035566545205595590574051516472935986236598600000000000000000 : ℝ) * u ^ 2 + (1051528844985208876901007736599043231364896080559728273967221715213802581/598127129011320771523383181993414490070677812435455806450000000000000000 : ℝ) * u + (2663296505249717503053112840013405418719152202591136455520930481458961457733751603/723636954869388569658307574727995516358903082238026229227181293480000000000000000 : ℝ)) * (u - (2644267487/1512297553 : ℝ)) ^ 2 + ((1264685648413549721196091805706078551764382211377238657444153896723431527141/6839714975683423553127678696140701624903378756454530187563020945107367840250000000000000000 : ℝ) * u + (2216501738259368876943621287512944697635537430201596008402448685950632551860646322779/10343684220943495942057553988743813611044503554818368958416187608573619707080969908250000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma variational_deriv_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (84046028124381309/500000000000000000 : ℝ) * u ^ 5 + (-715953971875618691/200000000000000000 : ℝ) * u + (5084046028124381309/1000000000000000000 : ℝ) := by
  have hcert :
      (84046028124381309/500000000000000000 : ℝ) * u ^ 5 + (-715953971875618691/200000000000000000 : ℝ) * u + (5084046028124381309/1000000000000000000 : ℝ) =
        ((84046028124381309/500000000000000000 : ℝ) * u ^ 3 + (2437334815607057961/5000000000000000000 : ℝ) * u ^ 2 + (212048128957814042607/200000000000000000000 : ℝ) * u + (2049798579925535745201/1000000000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((2167841067791041330829/16000000000000000000000 : ℝ) * u + (309737805532376961885959/400000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_middle {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (84046028124381309/1000000000000000000 : ℝ) * u * X ^ 2 +
      (((84046028124381309/1000000000000000000 : ℝ) - 4) * u + ((84046028124381309/1000000000000000000 : ℝ) + 5)) * X +
      ((84046028124381309/1000000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_middle hu
  have hD := variational_deriv_poly_nonneg_middle hu
  have hprod : 0 ≤ ((84046028124381309/500000000000000000 : ℝ) * u ^ 5 + (-715953971875618691/200000000000000000 : ℝ) * u + (5084046028124381309/1000000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (84046028124381309/1000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (84046028124381309/1000000000000000000 : ℝ) * u * X ^ 2 +
      (((84046028124381309/1000000000000000000 : ℝ) - 4) * u + ((84046028124381309/1000000000000000000 : ℝ) + 5)) * X +
      ((84046028124381309/1000000000000000000 : ℝ) + 1) =
      (84046028124381309/1000000000000000000 : ℝ) * u ^ 9 + (-715953971875618691/200000000000000000 : ℝ) * u ^ 5 + (5084046028124381309/1000000000000000000 : ℝ) * u ^ 4 + (-3747861915626856073/500000000000000000 : ℝ) * u + (11252138084373143927/1000000000000000000 : ℝ) +
        ((84046028124381309/500000000000000000 : ℝ) * u ^ 5 + (-715953971875618691/200000000000000000 : ℝ) * u + (5084046028124381309/1000000000000000000 : ℝ)) * v +
        (84046028124381309/1000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_middle_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (84046028124381309/1000000000000000000 : ℝ) := by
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
  have hdiff : (84046028124381309/1000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (84046028124381309/1000000000000000000 : ℝ) * u * X ^ 2 +
      (((84046028124381309/1000000000000000000 : ℝ) - 4) * u + ((84046028124381309/1000000000000000000 : ℝ) + 5)) * X +
      ((84046028124381309/1000000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (84046028124381309/1000000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

set_option maxHeartbeats 8000000 in
lemma variational_boundary_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (19603673691902529/250000000000000000 : ℝ) * u ^ 9 + (-862774284156682297/250000000000000000 : ℝ) * u ^ 5 + (1269603673691902529/250000000000000000 : ℝ) * u ^ 4 + (-691188978924292413/62500000000000000 : ℝ) * u + (1019603673691902529/62500000000000000 : ℝ) := by
  have hcert :
      (19603673691902529/250000000000000000 : ℝ) * u ^ 9 + (-862774284156682297/250000000000000000 : ℝ) * u ^ 5 + (1269603673691902529/250000000000000000 : ℝ) * u ^ 4 + (-691188978924292413/62500000000000000 : ℝ) * u + (1019603673691902529/62500000000000000 : ℝ) =
        ((19603673691902529/250000000000000000 : ℝ) * u ^ 7 + (31799982892308978592035327/114675803875000000000000000 : ℝ) * u ^ 6 + (154752460356781733953992614337940803/210408639910039440250000000000000000 : ℝ) * u ^ 5 + (83676928267465450506771544831379783077300863/48257559847858360987247561937500000000000000 : ℝ) * u ^ 4 + (16883772956950757064986665222053768064576608695568227/44271795748792641946820422310533320062500000000000000 : ℝ) * u ^ 3 + (163413626271500998998935863037973760477342472846072702783212299/162460920527443320829973661719276587460475287750000000000000000 : ℝ) * u ^ 2 + (176226165767181726263673774713504241824611114285012970052830170617468911/74521346639028207258707047410941429001986993649212760125000000000000000 : ℝ) * u + (713458246261876903713053930519373085606591139938864943556257138449585134448230841/136732725306849425859077452079639133461505559504287888451870727750000000000000000 : ℝ)) * (u - (1622144063/917406431 : ℝ)) ^ 2 + ((10900140245608314667629326295188192140973629319978934678465064746535740879/31359870381165027907943838566238816299213122807871720235289209904625040062500000000000000 : ℝ) * u + (84822735487725148919929578389791056999182202995133622553289957732257963211983581507/115078987052028871500168613949973238218902956414137174267548617245647633587880567750000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 8000000 in
lemma variational_deriv_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (19603673691902529/125000000000000000 : ℝ) * u ^ 5 + (-862774284156682297/250000000000000000 : ℝ) * u + (1269603673691902529/250000000000000000 : ℝ) := by
  have hcert :
      (19603673691902529/125000000000000000 : ℝ) * u ^ 5 + (-862774284156682297/250000000000000000 : ℝ) * u + (1269603673691902529/250000000000000000 : ℝ) =
        ((19603673691902529/125000000000000000 : ℝ) * u ^ 3 + (58811021075707587/125000000000000000 : ℝ) * u ^ 2 + (529299189681368283/500000000000000000 : ℝ) * u + (529299189681368283/250000000000000000 : ℝ)) * (u - (3/2 : ℝ)) ^ 2 + ((1037293571967065869/2000000000000000000 : ℝ) * u + (314721987635295569/1000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_third {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (19603673691902529/250000000000000000 : ℝ) * u * X ^ 2 +
      (((19603673691902529/250000000000000000 : ℝ) - 4) * u + ((19603673691902529/250000000000000000 : ℝ) + 5)) * X +
      ((19603673691902529/250000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_third hu
  have hD := variational_deriv_poly_nonneg_third hu
  have hprod : 0 ≤ ((19603673691902529/125000000000000000 : ℝ) * u ^ 5 + (-862774284156682297/250000000000000000 : ℝ) * u + (1269603673691902529/250000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (19603673691902529/250000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (19603673691902529/250000000000000000 : ℝ) * u * X ^ 2 +
      (((19603673691902529/250000000000000000 : ℝ) - 4) * u + ((19603673691902529/250000000000000000 : ℝ) + 5)) * X +
      ((19603673691902529/250000000000000000 : ℝ) + 1) =
      (19603673691902529/250000000000000000 : ℝ) * u ^ 9 + (-862774284156682297/250000000000000000 : ℝ) * u ^ 5 + (1269603673691902529/250000000000000000 : ℝ) * u ^ 4 + (-691188978924292413/62500000000000000 : ℝ) * u + (1019603673691902529/62500000000000000 : ℝ) +
        ((19603673691902529/125000000000000000 : ℝ) * u ^ 5 + (-862774284156682297/250000000000000000 : ℝ) * u + (1269603673691902529/250000000000000000 : ℝ)) * v +
        (19603673691902529/250000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_third_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (19603673691902529/250000000000000000 : ℝ) := by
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
  have hdiff : (19603673691902529/250000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (19603673691902529/250000000000000000 : ℝ) * u * X ^ 2 +
      (((19603673691902529/250000000000000000 : ℝ) - 4) * u + ((19603673691902529/250000000000000000 : ℝ) + 5)) * X +
      ((19603673691902529/250000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (19603673691902529/250000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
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
    (∑ a ∈ n, -f a) ≤ (253182341304694821/1000000000000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (22680404603175849/250000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (22680404603175849/250000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (84046028124381309/1000000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (84046028124381309/1000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (19603673691902529/250000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (19603673691902529/250000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hx_bound : -f x ≤ (22680404603175849/250000000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (84046028124381309/1000000000000000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (19603673691902529/250000000000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (22680404603175849/250000000000000000 : ℝ) + (84046028124381309/1000000000000000000 : ℝ) + (19603673691902529/250000000000000000 : ℝ) = (253182341304694821/1000000000000000000 : ℝ) := by norm_num
  linarith

lemma sum_abs_menuCoeff_five_le_variational_tighten_m4 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (753182341304694821/500000000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (753182341304694821/500000000000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (753182341304694821/500000000000000000 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (753182341304694821/500000000000000000 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (253182341304694821/1000000000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_variational_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (253182341304694821/1000000000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((253182341304694821/1000000000000000000 : ℝ) : ℝ) = (753182341304694821/500000000000000000 : ℝ) := by norm_num
      linarith


/-! ## Packaging the tightened cap -/

lemma menuMeanBound_fin_five_five_tighten_m4_m3 :
    MenuMeanBound (Fin 5) 5 5 ((753182341304694821/500000000000000000 : ℝ) : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_tighten_m4 ht hcard hq

lemma universalMenuBound_five_five_tighten_m4_m3 :
    UniversalMenuBound 5 5 ((753182341304694821/500000000000000000 : ℝ) : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_tighten_m4 ht hcard hq

lemma sharpMenuConstant_five_five_le_tighten_m4_m3 :
    sharpMenuConstant 5 5 ≤ ((753182341304694821/500000000000000000 : ℝ) : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_tighten_m4_m3

theorem sharpMenuConstant_five_five_bracket_tighten_m4_m3 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ ((753182341304694821/500000000000000000 : ℝ) : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_tighten_m4_m3⟩

lemma sharpMenuConstant_five_five_bracket_tighten_m4_m3_width :
    0 < ((753182341304694821/500000000000000000 : ℝ) : ℝ) - 646771187982277 / 488804488366149 ∧
      ((753182341304694821/500000000000000000 : ℝ) : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_tighten_m4_m3_lt_previous :
    ((753182341304694821/500000000000000000 : ℝ) : ℝ) <
      ((75318234130469483/50000000000000000 : ℝ)) := by
  norm_num

lemma cap_tighten_m4_m3_improvement_over_previous :
    ((75318234130469483/50000000000000000 : ℝ)) -
      ((753182341304694821/500000000000000000 : ℝ) : ℝ) =
      ((9/500000000000000000 : ℝ)) := by
  norm_num

lemma sharpMenuConstant_five_five_lt_previous_tighten_m4_m3 :
    sharpMenuConstant 5 5 <
      ((75318234130469483/50000000000000000 : ℝ)) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_tighten_m4_m3
  norm_num

lemma first_envelope_lt_previous_tighten_m4_m3 :
    ((22680404603175849/250000000000000000 : ℝ)) <
      ((453608092063517/5000000000000000 : ℝ)) := by
  norm_num

lemma first_envelope_improvement_tighten_m4_m3 :
    ((453608092063517/5000000000000000 : ℝ)) -
      ((22680404603175849/250000000000000000 : ℝ)) =
      ((1/250000000000000000 : ℝ)) := by
  norm_num

lemma middle_envelope_lt_previous_tighten_m4_m3 :
    ((84046028124381309/1000000000000000000 : ℝ)) <
      ((8404602812438131/100000000000000000 : ℝ)) := by
  norm_num

lemma middle_envelope_improvement_tighten_m4_m3 :
    ((8404602812438131/100000000000000000 : ℝ)) -
      ((84046028124381309/1000000000000000000 : ℝ)) =
      ((1/1000000000000000000 : ℝ)) := by
  norm_num

lemma third_envelope_lt_previous_tighten_m4_m3 :
    ((19603673691902529/250000000000000000 : ℝ)) <
      ((1960367369190253/25000000000000000 : ℝ)) := by
  norm_num

lemma third_envelope_improvement_tighten_m4_m3 :
    ((1960367369190253/25000000000000000 : ℝ)) -
      ((19603673691902529/250000000000000000 : ℝ)) =
      ((1/250000000000000000 : ℝ)) := by
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveDualPotentialTightenM4M3
