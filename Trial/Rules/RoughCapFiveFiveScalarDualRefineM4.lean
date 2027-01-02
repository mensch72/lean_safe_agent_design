import Trial.Rules.RoughCapFiveFiveScalarDualRefineM2Next
/-!
# Strict tightening of the five-action exponent-five cap (m4 step)

The three ordered negative scalar bounds are lowered from
`907216184129/10000000000000`, `26264383789/312500000000`, and
`392073473839/5000000000000` to `22680404603221/250000000000000`,
`21011507031193/250000000000000`, and `78414694767783/1000000000000000`.
Their sum is `253182341305439/1000000000000000`, giving the cap
`753182341305439/500000000000000`, strictly below the
preceding cap `1506364682611/1000000000000` by `61/500000000000000`.
Every boundary and derivative polynomial has an exact rational
square-plus-linear certificate with strictly positive coefficients.
-/
namespace SafeAgents.Rough.Cap4.FiveFiveScalarDualRefineM4

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFiveRefined.M1

-- boundary k1 c=22680404603221/250000000000000 a=9201089/5323747
set_option maxHeartbeats 4000000 in
lemma tighten_negative_boundary_poly_nonneg_m4_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (22680404603221/250000000000000 : ℝ) * u ^ 9 + (-931958786190337/250000000000000 : ℝ) * u ^ 5 + (1272680404603221/250000000000000 : ℝ) * u ^ 4 + (-477319595396779/125000000000000 : ℝ) * u + (772680404603221/125000000000000 : ℝ) := by
  have hcert :
      (22680404603221/250000000000000 : ℝ) * u ^ 9 + (-931958786190337/250000000000000 : ℝ) * u ^ 5 + (1272680404603221/250000000000000 : ℝ) * u ^ 4 + (-477319595396779/125000000000000 : ℝ) * u + (772680404603221/125000000000000 : ℝ) =
        ((22680404603221/250000000000000 : ℝ) * u ^ 7 + (208684421310246107669/665468375000000000000 : ℝ) * u ^ 6 + (5760371800167213145698154623/7085570530002250000000000000 : ℝ) * u ^ 5 + (17667231202142914345179562607328149/9430446213096972107687500000000000 : ℝ) * u ^ 4 + (8020045128491562798723345028365441804251/25102654867818182983692502531250000000000 : ℝ) * u ^ 3 + (128091248119967724426193168932744728387210948911/213824293671331917127814414837175350000000000000 : ℝ) * u ^ 2 + (3176985543792798641270297321015178584567073574415819711/2845866104899680699533626518865419395091125000000000000 : ℝ) * u + (62705856790736261817687335698765165678219545072859646690050961/30301342276722720850200091157860439816716382890750000000000000 : ℝ)) * (u - (9201089/5323747 : ℝ)) ^ 2 + (((32765979687456276351531817500355146066651132648891660679/80658340020837877479045092350693021446462196632740820125000000000000 : ℝ)) * u + ((30145042187496967098088729894798646178293508750232025566779559533/858809191421831175430867746533449841693077559873928085836016750000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity


-- derivative k1 c=22680404603221/250000000000000 a=29/20
set_option maxHeartbeats 4000000 in
lemma tighten_negative_deriv_poly_nonneg_m4_k1 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (22680404603221/125000000000000 : ℝ) * u ^ 5 + (-931958786190337/250000000000000 : ℝ) * u + (1272680404603221/250000000000000 : ℝ) := by
  have hcert :
      (22680404603221/125000000000000 : ℝ) * u ^ 5 + (-931958786190337/250000000000000 : ℝ) * u + (1272680404603221/250000000000000 : ℝ) =
        ((22680404603221/125000000000000 : ℝ) * u ^ 3 + (657731733493409/1250000000000000 : ℝ) * u ^ 2 + (57222660813926583/50000000000000000 : ℝ) * u + (553152387867956969/250000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + (((1130078669125360101/4000000000000000000 : ℝ)) * u + ((43871003644336589071/100000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity


-- boundary k2 c=21011507031193/250000000000000 a=3877099/2217373
set_option maxHeartbeats 4000000 in
lemma tighten_negative_boundary_poly_nonneg_m4_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (21011507031193/250000000000000 : ℝ) * u ^ 9 + (-178988492968807/50000000000000 : ℝ) * u ^ 5 + (1271011507031193/250000000000000 : ℝ) * u ^ 4 + (-936965478906421/125000000000000 : ℝ) * u + (2813034521093579/250000000000000 : ℝ) := by
  have hcert :
      (21011507031193/250000000000000 : ℝ) * u ^ 9 + (-178988492968807/50000000000000 : ℝ) * u ^ 5 + (1271011507031193/250000000000000 : ℝ) * u ^ 4 + (-936965478906421/125000000000000 : ℝ) * u + (2813034521093579/250000000000000 : ℝ) =
        ((21011507031193/250000000000000 : ℝ) * u ^ 7 + (81463692899131349107/277171625000000000000 : ℝ) * u ^ 6 + (947528406826587763474201779/1229185755282250000000000000 : ℝ) * u ^ 5 + (1224553812859652197059354747719707/681390826436867132312500000000000 : ℝ) * u ^ 4 + (210391875954650527694290192970946523353/604359048395518153510866025000000000000 : ℝ) * u ^ 3 + (10815500935301085661609071238114215611980552661/13400894362179152746048495304523250000000000000 : ℝ) * u ^ 2 + (13059911588951426729815782526604688614638173747153337/7428695333637068615490947544719158105562500000000000 : ℝ) * u + (242499068952730923758150295468117440757591656200181974198443/65888753832131310988548035320306215064021749250000000000000 : ℝ)) * (u - (3877099/2217373 : ℝ)) ^ 2 + (((25435401813047521632505136939620441190981051910763041/36524985937753625360152430680573338253788774549930062500000000000 : ℝ)) * u + ((8043388749104579150143187641207029477763323488951097643826771/80989517643754569525717275675474944763818376390102072475812500000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity


-- derivative k2 c=21011507031193/250000000000000 a=29/20
set_option maxHeartbeats 4000000 in
lemma tighten_negative_deriv_poly_nonneg_m4_k2 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (21011507031193/125000000000000 : ℝ) * u ^ 5 + (-178988492968807/50000000000000 : ℝ) * u + (1271011507031193/250000000000000 : ℝ) := by
  have hcert :
      (21011507031193/125000000000000 : ℝ) * u ^ 5 + (-178988492968807/50000000000000 : ℝ) * u + (1271011507031193/250000000000000 : ℝ) =
        ((21011507031193/125000000000000 : ℝ) * u ^ 3 + (609333703904597/1250000000000000 : ℝ) * u ^ 2 + (53012032239699939/50000000000000000 : ℝ) * u + (512449644983766077/250000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + (((541960267024656233/4000000000000000000 : ℝ)) * u + ((77434451381129929243/100000000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity


-- boundary k3 c=78414694767783/1000000000000000 a=8844812/5002199
set_option maxHeartbeats 4000000 in
lemma tighten_negative_boundary_poly_nonneg_m4_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (78414694767783/1000000000000000 : ℝ) * u ^ 9 + (-3451097136625519/1000000000000000 : ℝ) * u ^ 5 + (5078414694767783/1000000000000000 : ℝ) * u ^ 4 + (-2764755915696651/250000000000000 : ℝ) * u + (4078414694767783/250000000000000 : ℝ) := by
  have hcert :
      (78414694767783/1000000000000000 : ℝ) * u ^ 9 + (-3451097136625519/1000000000000000 : ℝ) * u ^ 5 + (5078414694767783/1000000000000000 : ℝ) * u ^ 4 + (-2764755915696651/250000000000000 : ℝ) * u + (4078414694767783/250000000000000 : ℝ) =
        ((78414694767783/1000000000000000 : ℝ) * u ^ 7 + (173390808314606072949/625274875000000000000 : ℝ) * u ^ 6 + (1150206826553045676969142941/1563874677225062500000000000 : ℝ) * u ^ 5 + (847780261831524753350399926189341/488925771658783150777343750000000 : ℝ) * u ^ 4 + (238773554981387399473626549570672539827121/626100225552843115017031201000000000000000 : ℝ) * u ^ 3 + (3150243927181893633591254989683106864413963771897/3131877922160206277095078456610999000000000000000 : ℝ) * u ^ 2 + (4630901049490800226694800664766860780588352885957131513/1958284576293982709884840545072635323350125000000000000 : ℝ) * u + (25556587583514126230126591749753660436887714272952277186255083/4897864574626592008701619744860895670913335962437500000000000 : ℝ)) * (u - (8844812/5002199 : ℝ)) ^ 2 + (((83158091753430510371074512884480280136088960714741605173/98000373109330255677340934344493709856588072951875600250000000000000 : ℝ)) * u + ((26802840394758287434075251912201938380006837308888224355128841409/490217368367118695618939144437092090950915001931799175694949750000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity


-- derivative k3 c=78414694767783/1000000000000000 a=3/2
set_option maxHeartbeats 4000000 in
lemma tighten_negative_deriv_poly_nonneg_m4_k3 {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (78414694767783/500000000000000 : ℝ) * u ^ 5 + (-3451097136625519/1000000000000000 : ℝ) * u + (5078414694767783/1000000000000000 : ℝ) := by
  have hcert :
      (78414694767783/500000000000000 : ℝ) * u ^ 5 + (-3451097136625519/1000000000000000 : ℝ) * u + (5078414694767783/1000000000000000 : ℝ) =
        ((78414694767783/500000000000000 : ℝ) * u ^ 3 + (235244084303349/500000000000000 : ℝ) * u ^ 2 + (2117196758730141/2000000000000000 : ℝ) * u + (2117196758730141/1000000000000000 : ℝ)) * (u - (3/2 : ℝ)) ^ 2 + (((4149174287947963/8000000000000000 : ℝ)) * u + ((1258887950499863/4000000000000000 : ℝ))) := by
    ring
  rw [hcert]
  positivity



lemma tighten_negative_cleared_poly_nonneg_m4_k1 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (22680404603221/250000000000000 : ℝ) * u * X ^ 2 +
      (((22680404603221/250000000000000 : ℝ) - 4) * u + ((22680404603221/250000000000000 : ℝ) + 5)) * X +
      ((22680404603221/250000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tighten_negative_boundary_poly_nonneg_m4_k1 hu
  have hD := tighten_negative_deriv_poly_nonneg_m4_k1 hu
  have hprod : 0 ≤ ((22680404603221/125000000000000 : ℝ) * u ^ 5 + (-931958786190337/250000000000000 : ℝ) * u + (1272680404603221/250000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (22680404603221/250000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (22680404603221/250000000000000 : ℝ) * u * X ^ 2 +
      (((22680404603221/250000000000000 : ℝ) - 4) * u + ((22680404603221/250000000000000 : ℝ) + 5)) * X +
      ((22680404603221/250000000000000 : ℝ) + 1) =
      ((22680404603221/250000000000000 : ℝ) * u ^ 9 + (-931958786190337/250000000000000 : ℝ) * u ^ 5 + (1272680404603221/250000000000000 : ℝ) * u ^ 4 + (-477319595396779/125000000000000 : ℝ) * u + (772680404603221/125000000000000 : ℝ)) +
        ((22680404603221/125000000000000 : ℝ) * u ^ 5 + (-931958786190337/250000000000000 : ℝ) * u + (1272680404603221/250000000000000 : ℝ)) * v +
        (22680404603221/250000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tighten_negative_five_k1_le_m4 {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (22680404603221/250000000000000 : ℝ) := by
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
  have hpoly := tighten_negative_cleared_poly_nonneg_m4_k1 hu hX
  have hdiff : (22680404603221/250000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (22680404603221/250000000000000 : ℝ) * u * X ^ 2 +
      (((22680404603221/250000000000000 : ℝ) - 4) * u + ((22680404603221/250000000000000 : ℝ) + 5)) * X +
      ((22680404603221/250000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (22680404603221/250000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


lemma tighten_negative_cleared_poly_nonneg_m4_k2 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (21011507031193/250000000000000 : ℝ) * u * X ^ 2 +
      (((21011507031193/250000000000000 : ℝ) - 4) * u + ((21011507031193/250000000000000 : ℝ) + 5)) * X +
      ((21011507031193/250000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tighten_negative_boundary_poly_nonneg_m4_k2 hu
  have hD := tighten_negative_deriv_poly_nonneg_m4_k2 hu
  have hprod : 0 ≤ ((21011507031193/125000000000000 : ℝ) * u ^ 5 + (-178988492968807/50000000000000 : ℝ) * u + (1271011507031193/250000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (21011507031193/250000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (21011507031193/250000000000000 : ℝ) * u * X ^ 2 +
      (((21011507031193/250000000000000 : ℝ) - 4) * u + ((21011507031193/250000000000000 : ℝ) + 5)) * X +
      ((21011507031193/250000000000000 : ℝ) + 1) =
      ((21011507031193/250000000000000 : ℝ) * u ^ 9 + (-178988492968807/50000000000000 : ℝ) * u ^ 5 + (1271011507031193/250000000000000 : ℝ) * u ^ 4 + (-936965478906421/125000000000000 : ℝ) * u + (2813034521093579/250000000000000 : ℝ)) +
        ((21011507031193/125000000000000 : ℝ) * u ^ 5 + (-178988492968807/50000000000000 : ℝ) * u + (1271011507031193/250000000000000 : ℝ)) * v +
        (21011507031193/250000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tighten_negative_five_k2_le_m4 {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (21011507031193/250000000000000 : ℝ) := by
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
  have hpoly := tighten_negative_cleared_poly_nonneg_m4_k2 hu hX
  have hdiff : (21011507031193/250000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (21011507031193/250000000000000 : ℝ) * u * X ^ 2 +
      (((21011507031193/250000000000000 : ℝ) - 4) * u + ((21011507031193/250000000000000 : ℝ) + 5)) * X +
      ((21011507031193/250000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (21011507031193/250000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


lemma tighten_negative_cleared_poly_nonneg_m4_k3 {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (78414694767783/1000000000000000 : ℝ) * u * X ^ 2 +
      (((78414694767783/1000000000000000 : ℝ) - 4) * u + ((78414694767783/1000000000000000 : ℝ) + 5)) * X +
      ((78414694767783/1000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := tighten_negative_boundary_poly_nonneg_m4_k3 hu
  have hD := tighten_negative_deriv_poly_nonneg_m4_k3 hu
  have hprod : 0 ≤ ((78414694767783/500000000000000 : ℝ) * u ^ 5 + (-3451097136625519/1000000000000000 : ℝ) * u + (5078414694767783/1000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (78414694767783/1000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (78414694767783/1000000000000000 : ℝ) * u * X ^ 2 +
      (((78414694767783/1000000000000000 : ℝ) - 4) * u + ((78414694767783/1000000000000000 : ℝ) + 5)) * X +
      ((78414694767783/1000000000000000 : ℝ) + 1) =
      ((78414694767783/1000000000000000 : ℝ) * u ^ 9 + (-3451097136625519/1000000000000000 : ℝ) * u ^ 5 + (5078414694767783/1000000000000000 : ℝ) * u ^ 4 + (-2764755915696651/250000000000000 : ℝ) * u + (4078414694767783/250000000000000 : ℝ)) +
        ((78414694767783/500000000000000 : ℝ) * u ^ 5 + (-3451097136625519/1000000000000000 : ℝ) * u + (5078414694767783/1000000000000000 : ℝ)) * v +
        (78414694767783/1000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma tighten_negative_five_k3_le_m4 {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (78414694767783/1000000000000000 : ℝ) := by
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
  have hpoly := tighten_negative_cleared_poly_nonneg_m4_k3 hu hX
  have hdiff : (78414694767783/1000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (78414694767783/1000000000000000 : ℝ) * u * X ^ 2 +
      (((78414694767783/1000000000000000 : ℝ) - 4) * u + ((78414694767783/1000000000000000 : ℝ) + 5)) * X +
      ((78414694767783/1000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (78414694767783/1000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith



variable {A : Type} [DecidableEq A]

/-- Ordered sum of three negative exponent-five coefficients with two
positive entries, tightened bounds sum `253182341305439/1000000000000000`. -/
lemma sum_neg_menuCoeff_five_le_tighten_m4_of_ordered_three {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 5 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (253182341305439/1000000000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (22680404603221/250000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (22680404603221/250000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k1_le_m4 hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (21011507031193/250000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (21011507031193/250000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k2_le_m4 hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (78414694767783/1000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (78414694767783/1000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact tighten_negative_five_k3_le_m4 hu hY0 hX hY
  have hx_bound : -f x ≤ (22680404603221/250000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (21011507031193/250000000000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (78414694767783/1000000000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (22680404603221/250000000000000 : ℝ) + (21011507031193/250000000000000 : ℝ) + (78414694767783/1000000000000000 : ℝ) = (253182341305439/1000000000000000 : ℝ) := by norm_num
  linarith


/-- The five-action exponent-five absolute-coefficient cap `753182341305439/500000000000000`. -/
lemma sum_abs_menuCoeff_five_le_tighten_m4 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (753182341305439/500000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (753182341305439/500000000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (753182341305439/500000000000000 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (753182341305439/500000000000000 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (253182341305439/1000000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_tighten_m4_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (253182341305439/1000000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((253182341305439/1000000000000000 : ℝ) : ℝ) = (753182341305439/500000000000000 : ℝ) := by norm_num
      linarith


/-! ## Packaging the tightened cap `753182341305439/500000000000000` -/

lemma menuMeanBound_fin_five_five_dual_m4 :
    MenuMeanBound (Fin 5) 5 5 ((753182341305439/500000000000000 : ℝ) : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighten_m4 ht hcard hq

lemma universalMenuBound_five_five_dual_m4 :
    UniversalMenuBound 5 5 ((753182341305439/500000000000000 : ℝ) : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_tighten_m4 ht hcard hq

lemma sharpMenuConstant_five_five_le_dual_m4 :
    sharpMenuConstant 5 5 ≤ ((753182341305439/500000000000000 : ℝ) : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_dual_m4

theorem sharpMenuConstant_five_five_bracket_dual_m4 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ ((753182341305439/500000000000000 : ℝ) : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_dual_m4⟩

lemma sharpMenuConstant_five_five_bracket_dual_m4_width :
    0 < ((753182341305439/500000000000000 : ℝ) : ℝ) - 646771187982277 / 488804488366149 ∧
      ((753182341305439/500000000000000 : ℝ) : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_dual_m4_lt_previous :
    ((753182341305439/500000000000000 : ℝ) : ℝ) < (1506364682611/1000000000000 : ℝ) := by
  norm_num

lemma cap_dual_m4_improvement :
    (1506364682611/1000000000000 : ℝ) - ((753182341305439/500000000000000 : ℝ) : ℝ) = 61/500000000000000 := by
  norm_num

lemma sharpMenuConstant_five_five_lt_dual_m4 :
    sharpMenuConstant 5 5 < (1506364682611/1000000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_dual_m4
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveScalarDualRefineM4
