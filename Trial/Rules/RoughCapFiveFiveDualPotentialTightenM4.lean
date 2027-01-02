import Trial.Rules.RoughCapFiveFiveDualPotentialTightenM8

/-!
# A further variational tightening of the five-action exponent-five cap (m4)

All three ordered negative scalar envelopes are lowered strictly below the
previously certified values in `RoughCapFiveFiveDualPotentialTightenM8.lean`:
the first to `453608092063517/5000000000000000`, the middle to `8404602812438131/100000000000000000`, and the third to
`1960367369190253/25000000000000000`.  The exact rational certificate below checks the new
boundary and derivative square-plus-linear polynomials directly; every
coefficient on the right-hand side is strictly positive.
Their sum is `25318234130469483/100000000000000000`, giving the explicit cap
`75318234130469483/50000000000000000`.
This is strictly below the preceding cap
`22936833038061270352298634607237925295793/15226613649975547549676375000000000000000` by exactly `108889489089695678112049021/30453227299951095099352750000000000000000`.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveDualPotentialTightenM4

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
    0 ≤ (453608092063517/5000000000000000 : ℝ) * u ^ 9 + (-18639175723809449/5000000000000000 : ℝ) * u ^ 5 + (25453608092063517/5000000000000000 : ℝ) * u ^ 4 + (-9546391907936483/2500000000000000 : ℝ) * u + (15453608092063517/2500000000000000 : ℝ) := by
  have hcert :
      (453608092063517/5000000000000000 : ℝ) * u ^ 9 + (-18639175723809449/5000000000000000 : ℝ) * u ^ 5 + (25453608092063517/5000000000000000 : ℝ) * u ^ 4 + (-9546391907936483/2500000000000000 : ℝ) * u + (15453608092063517/2500000000000000 : ℝ) =
        ((453608092063517/5000000000000000 : ℝ) * u ^ 7 + (24551561116950552864367/78291840750000000000000 : ℝ) * u ^ 6 + (1328854497584565638262059957717/1634563287472896150000000000000 : ℝ) * u ^ 5 + (71924317453343991983781546576490468567/38391890579587336595126433750000000000 : ℝ) * u ^ 4 + (15365020457520512115464308997056690201657773653911/48092348533575631318756575636326805000000000000000 : ℝ) * u ^ 3 + (3007416913659215493626483813978668585541538585761219113817/5020317990245599140385069743646170842688405000000000000000 : ℝ) * u ^ 2 + (131634509907032342131705992977650247344388897671155716141774713223/117914980982000550386209432214156799588916171839451125000000000000 : ℝ) * u + (30566922168648957944242575781059067345895293645376570532658009389413630933/14770849460931305131599135780893894478312144625206307273453350000000000000 : ℝ)) * (u - (541250510/313167363 : ℝ)) ^ 2 + ((19136912285489279614023144966487246242839421011985351912960972971773/25698599860832379734507051808786037314295972350836014332195030683422500000000000000 : ℝ) * u + (42118965170149114794287203548994176376690823571483897546169671396577799005391/72431664760881390118231921678757131832439046763690029084593513847483609258807500000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma variational_deriv_poly_nonneg_first {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (453608092063517/2500000000000000 : ℝ) * u ^ 5 + (-18639175723809449/5000000000000000 : ℝ) * u + (25453608092063517/5000000000000000 : ℝ) := by
  have hcert :
      (453608092063517/2500000000000000 : ℝ) * u ^ 5 + (-18639175723809449/5000000000000000 : ℝ) * u + (25453608092063517/5000000000000000 : ℝ) =
        ((453608092063517/2500000000000000 : ℝ) * u ^ 3 + (13154634669841993/25000000000000000 : ℝ) * u ^ 2 + (1144453216276253391/1000000000000000000 : ℝ) * u + (11063047757337116113/5000000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((22601573381825183277/80000000000000000000 : ℝ) * u + (877420072904892148967/2000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_first {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (453608092063517/5000000000000000 : ℝ) * u * X ^ 2 +
      (((453608092063517/5000000000000000 : ℝ) - 4) * u + ((453608092063517/5000000000000000 : ℝ) + 5)) * X +
      ((453608092063517/5000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_first hu
  have hD := variational_deriv_poly_nonneg_first hu
  have hprod : 0 ≤ ((453608092063517/2500000000000000 : ℝ) * u ^ 5 + (-18639175723809449/5000000000000000 : ℝ) * u + (25453608092063517/5000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (453608092063517/5000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (453608092063517/5000000000000000 : ℝ) * u * X ^ 2 +
      (((453608092063517/5000000000000000 : ℝ) - 4) * u + ((453608092063517/5000000000000000 : ℝ) + 5)) * X +
      ((453608092063517/5000000000000000 : ℝ) + 1) =
      (453608092063517/5000000000000000 : ℝ) * u ^ 9 + (-18639175723809449/5000000000000000 : ℝ) * u ^ 5 + (25453608092063517/5000000000000000 : ℝ) * u ^ 4 + (-9546391907936483/2500000000000000 : ℝ) * u + (15453608092063517/2500000000000000 : ℝ) +
        ((453608092063517/2500000000000000 : ℝ) * u ^ 5 + (-18639175723809449/5000000000000000 : ℝ) * u + (25453608092063517/5000000000000000 : ℝ)) * v +
        (453608092063517/5000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_first_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (453608092063517/5000000000000000 : ℝ) := by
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
  have hdiff : (453608092063517/5000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (453608092063517/5000000000000000 : ℝ) * u * X ^ 2 +
      (((453608092063517/5000000000000000 : ℝ) - 4) * u + ((453608092063517/5000000000000000 : ℝ) + 5)) * X +
      ((453608092063517/5000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (453608092063517/5000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

set_option maxHeartbeats 4000000 in
lemma variational_boundary_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (8404602812438131/100000000000000000 : ℝ) * u ^ 9 + (-71595397187561869/20000000000000000 : ℝ) * u ^ 5 + (508404602812438131/100000000000000000 : ℝ) * u ^ 4 + (-374786191562685607/50000000000000000 : ℝ) * u + (1125213808437314393/100000000000000000 : ℝ) := by
  have hcert :
      (8404602812438131/100000000000000000 : ℝ) * u ^ 9 + (-71595397187561869/20000000000000000 : ℝ) * u ^ 5 + (508404602812438131/100000000000000000 : ℝ) * u ^ 4 + (-374786191562685607/50000000000000000 : ℝ) * u + (1125213808437314393/100000000000000000 : ℝ) =
        ((8404602812438131/100000000000000000 : ℝ) * u ^ 7 + (14241389745622434210817157/48454826900000000000000000 : ℝ) * u ^ 6 + (72395038675676676760886430047944137/93914809996358544400000000000000000 : ℝ) * u ^ 5 + (40890528854178018203735613772384117932149813/22753129308599714496189821800000000000000000 : ℝ) * u ^ 4 + (6140901076283837064756716064082914723315449628489027/17639983073304253556836776397773542720000000000000000 : ℝ) * u ^ 3 + (6898395122208558267873056562083547871768271066965009513165603/8547423263358876171302353119081225578973551680000000000000000 : ℝ) * u ^ 2 + (29124597879003227502896860374576180523283148162569315593728144414022721/16566556586683498298359610717910234898760629053304167680000000000000000 : ℝ) * u + (1477195856623228599032340742579384940800787627764403135491850191443102134288793/401364815868401877566729745643862580878892652656482158991487296000000000000000 : ℝ)) * (u - (1694475047/969096538 : ℝ)) ^ 2 + ((11339507093567964242751920263451669922705724690502300114907495863043314811/77792250706615144628523532097017561615495973392606672707483182004916249600000000000000000 : ℝ) * u + (5089009639639160791244298754517382864959650332553389212490011542595534175799973983/9423525105376098794733931375843949885847354370964405164565129796773529558412985600000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma variational_deriv_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (8404602812438131/50000000000000000 : ℝ) * u ^ 5 + (-71595397187561869/20000000000000000 : ℝ) * u + (508404602812438131/100000000000000000 : ℝ) := by
  have hcert :
      (8404602812438131/50000000000000000 : ℝ) * u ^ 5 + (-71595397187561869/20000000000000000 : ℝ) * u + (508404602812438131/100000000000000000 : ℝ) =
        ((8404602812438131/50000000000000000 : ℝ) * u ^ 3 + (243733481560705799/500000000000000000 : ℝ) * u ^ 2 + (21204812895781404513/20000000000000000000 : ℝ) * u + (204979857992553576959/100000000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((216784106779104211811/1600000000000000000000 : ℝ) * u + (30973780553237694177481/40000000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_middle {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (8404602812438131/100000000000000000 : ℝ) * u * X ^ 2 +
      (((8404602812438131/100000000000000000 : ℝ) - 4) * u + ((8404602812438131/100000000000000000 : ℝ) + 5)) * X +
      ((8404602812438131/100000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_middle hu
  have hD := variational_deriv_poly_nonneg_middle hu
  have hprod : 0 ≤ ((8404602812438131/50000000000000000 : ℝ) * u ^ 5 + (-71595397187561869/20000000000000000 : ℝ) * u + (508404602812438131/100000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (8404602812438131/100000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (8404602812438131/100000000000000000 : ℝ) * u * X ^ 2 +
      (((8404602812438131/100000000000000000 : ℝ) - 4) * u + ((8404602812438131/100000000000000000 : ℝ) + 5)) * X +
      ((8404602812438131/100000000000000000 : ℝ) + 1) =
      (8404602812438131/100000000000000000 : ℝ) * u ^ 9 + (-71595397187561869/20000000000000000 : ℝ) * u ^ 5 + (508404602812438131/100000000000000000 : ℝ) * u ^ 4 + (-374786191562685607/50000000000000000 : ℝ) * u + (1125213808437314393/100000000000000000 : ℝ) +
        ((8404602812438131/50000000000000000 : ℝ) * u ^ 5 + (-71595397187561869/20000000000000000 : ℝ) * u + (508404602812438131/100000000000000000 : ℝ)) * v +
        (8404602812438131/100000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_middle_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (8404602812438131/100000000000000000 : ℝ) := by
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
  have hdiff : (8404602812438131/100000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (8404602812438131/100000000000000000 : ℝ) * u * X ^ 2 +
      (((8404602812438131/100000000000000000 : ℝ) - 4) * u + ((8404602812438131/100000000000000000 : ℝ) + 5)) * X +
      ((8404602812438131/100000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (8404602812438131/100000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith

set_option maxHeartbeats 4000000 in
lemma variational_boundary_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1960367369190253/25000000000000000 : ℝ) * u ^ 9 + (-86277428415668229/25000000000000000 : ℝ) * u ^ 5 + (126960367369190253/25000000000000000 : ℝ) * u ^ 4 + (-69118897892429241/6250000000000000 : ℝ) * u + (101960367369190253/6250000000000000 : ℝ) := by
  have hcert :
      (1960367369190253/25000000000000000 : ℝ) * u ^ 9 + (-86277428415668229/25000000000000000 : ℝ) * u ^ 5 + (126960367369190253/25000000000000000 : ℝ) * u ^ 4 + (-69118897892429241/6250000000000000 : ℝ) * u + (101960367369190253/6250000000000000 : ℝ) =
        ((1960367369190253/25000000000000000 : ℝ) * u ^ 7 + (950490056904655444326337/3427618553125000000000000 : ℝ) * u ^ 6 + (1382543949373813669148896076774319/1879771031316274951562500000000000 : ℝ) * u ^ 5 + (223443540526505403589482038276748372187417/128862761251331588274786714160156250000000 : ℝ) * u ^ 4 + (13799146547575440701009755324536255365699406811398971/36183440693000723913280114860655224025000000000000000 : ℝ) * u ^ 3 + (39920105710714903370828281550274361061331997453460815796064981/39687370443272764356548728086884118387853836425000000000000000 : ℝ) * u ^ 2 + (12867509546669669718232550456004628729306303049811382317331813661100227/5441326690244259298140504919348991646324670975241556903125000000000000 : ℝ) * u + (15570887274381389897159152130237719983006655230577557655427283630962963712507311/2984126770735275697332749675938549690192492872343863675145866926562500000000000 : ℝ)) * (u - (1939412116/1096837937 : ℝ)) ^ 2 + ((17350476122728172619455545124508935095272911391809550518618223317972302023/13092413803839007075954758228375429523850892059955391152224923415229372006250000000000000 : ℝ) * u + (4424709324940464369359439625208917039808838103120730570786531044590595083706255517/14360256146953099201318619320545080980429504742651151543434437958743178773140801106250000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma variational_deriv_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (1960367369190253/12500000000000000 : ℝ) * u ^ 5 + (-86277428415668229/25000000000000000 : ℝ) * u + (126960367369190253/25000000000000000 : ℝ) := by
  have hcert :
      (1960367369190253/12500000000000000 : ℝ) * u ^ 5 + (-86277428415668229/25000000000000000 : ℝ) * u + (126960367369190253/25000000000000000 : ℝ) =
        ((1960367369190253/12500000000000000 : ℝ) * u ^ 3 + (5881102107570759/12500000000000000 : ℝ) * u ^ 2 + (52929918968136831/50000000000000000 : ℝ) * u + (52929918968136831/25000000000000000 : ℝ)) * (u - (3/2 : ℝ)) ^ 2 + ((103729357196706633/200000000000000000 : ℝ) * u + (31472198763529533/100000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_third {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (1960367369190253/25000000000000000 : ℝ) * u * X ^ 2 +
      (((1960367369190253/25000000000000000 : ℝ) - 4) * u + ((1960367369190253/25000000000000000 : ℝ) + 5)) * X +
      ((1960367369190253/25000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_third hu
  have hD := variational_deriv_poly_nonneg_third hu
  have hprod : 0 ≤ ((1960367369190253/12500000000000000 : ℝ) * u ^ 5 + (-86277428415668229/25000000000000000 : ℝ) * u + (126960367369190253/25000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (1960367369190253/25000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (1960367369190253/25000000000000000 : ℝ) * u * X ^ 2 +
      (((1960367369190253/25000000000000000 : ℝ) - 4) * u + ((1960367369190253/25000000000000000 : ℝ) + 5)) * X +
      ((1960367369190253/25000000000000000 : ℝ) + 1) =
      (1960367369190253/25000000000000000 : ℝ) * u ^ 9 + (-86277428415668229/25000000000000000 : ℝ) * u ^ 5 + (126960367369190253/25000000000000000 : ℝ) * u ^ 4 + (-69118897892429241/6250000000000000 : ℝ) * u + (101960367369190253/6250000000000000 : ℝ) +
        ((1960367369190253/12500000000000000 : ℝ) * u ^ 5 + (-86277428415668229/25000000000000000 : ℝ) * u + (126960367369190253/25000000000000000 : ℝ)) * v +
        (1960367369190253/25000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_third_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (1960367369190253/25000000000000000 : ℝ) := by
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
  have hdiff : (1960367369190253/25000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (1960367369190253/25000000000000000 : ℝ) * u * X ^ 2 +
      (((1960367369190253/25000000000000000 : ℝ) - 4) * u + ((1960367369190253/25000000000000000 : ℝ) + 5)) * X +
      ((1960367369190253/25000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (1960367369190253/25000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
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
    (∑ a ∈ n, -f a) ≤ (25318234130469483/100000000000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (453608092063517/5000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (453608092063517/5000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (8404602812438131/100000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (8404602812438131/100000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (1960367369190253/25000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (1960367369190253/25000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hx_bound : -f x ≤ (453608092063517/5000000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (8404602812438131/100000000000000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (1960367369190253/25000000000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (453608092063517/5000000000000000 : ℝ) + (8404602812438131/100000000000000000 : ℝ) + (1960367369190253/25000000000000000 : ℝ) = (25318234130469483/100000000000000000 : ℝ) := by norm_num
  linarith

lemma sum_abs_menuCoeff_five_le_variational_tighten_m4 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (75318234130469483/50000000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (75318234130469483/50000000000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (75318234130469483/50000000000000000 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (75318234130469483/50000000000000000 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (25318234130469483/100000000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_variational_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (25318234130469483/100000000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((25318234130469483/100000000000000000 : ℝ) : ℝ) = (75318234130469483/50000000000000000 : ℝ) := by norm_num
      linarith

/-! ## Packaging the tightened cap -/

lemma menuMeanBound_fin_five_five_tighten_m4 :
    MenuMeanBound (Fin 5) 5 5 ((75318234130469483/50000000000000000 : ℝ) : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_tighten_m4 ht hcard hq

lemma universalMenuBound_five_five_tighten_m4 :
    UniversalMenuBound 5 5 ((75318234130469483/50000000000000000 : ℝ) : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_tighten_m4 ht hcard hq

lemma sharpMenuConstant_five_five_le_tighten_m4 :
    sharpMenuConstant 5 5 ≤ ((75318234130469483/50000000000000000 : ℝ) : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_tighten_m4

theorem sharpMenuConstant_five_five_bracket_tighten_m4 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ ((75318234130469483/50000000000000000 : ℝ) : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_tighten_m4⟩

lemma sharpMenuConstant_five_five_bracket_tighten_m4_width :
    0 < ((75318234130469483/50000000000000000 : ℝ) : ℝ) - 646771187982277 / 488804488366149 ∧
      ((75318234130469483/50000000000000000 : ℝ) : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_tighten_m4_lt_previous :
    ((75318234130469483/50000000000000000 : ℝ) : ℝ) < ((22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ)) := by
  norm_num

lemma cap_tighten_m4_improvement_over_previous :
    ((22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ)) - ((75318234130469483/50000000000000000 : ℝ) : ℝ) = ((108889489089695678112049021/30453227299951095099352750000000000000000 : ℝ)) := by
  norm_num

lemma sharpMenuConstant_five_five_lt_previous_tighten_m4 :
    sharpMenuConstant 5 5 < ((22936833038061270352298634607237925295793/15226613649975547549676375000000000000000 : ℝ)) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_tighten_m4
  norm_num

lemma first_envelope_lt_previous_tighten_m4 :
    ((453608092063517/5000000000000000 : ℝ)) < ((1593063374999999859520727/17559909125000000000000000 : ℝ)) := by
  norm_num

lemma middle_envelope_lt_previous_tighten_m4 :
    ((8404602812438131/100000000000000000 : ℝ)) < ((61524089999999970718859/732028525000000000000000 : ℝ)) := by
  norm_num

lemma third_envelope_lt_previous_tighten_m4 :
    ((1960367369190253/25000000000000000 : ℝ)) < ((255436649999999674249003/3257509970000000000000000 : ℝ)) := by
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveDualPotentialTightenM4

