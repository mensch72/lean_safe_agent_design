import Trial.Rules.RoughCapFiveFiveScalarDualTightenM2Next
/-!
# A joint variational tightening of the five-action exponent-five cap

All three ordered negative scalar envelopes are lowered by `3/10^14`.
Their new constants are `22680404603181/250000000000000`,
`16809205624881/200000000000000`, and
`78414694767623/1000000000000000`.  Every boundary and derivative polynomial
has a rational square-plus-linear certificate with strictly positive
coefficients.  The resulting explicit cap is
`753182341304752/500000000000000`, strictly below the preceding cap
`753182341304842/500000000000000` by `90/500000000000000`.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveDualPotentialM8RefineM5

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
    0 ≤ (22680404603181/250000000000000 : ℝ) * u ^ 9 + (-931958786190457/250000000000000 : ℝ) * u ^ 5 + (1272680404603181/250000000000000 : ℝ) * u ^ 4 + (-477319595396819/125000000000000 : ℝ) * u + (772680404603181/125000000000000 : ℝ) := by
  have hcert :
      (22680404603181/250000000000000 : ℝ) * u ^ 9 + (-931958786190457/250000000000000 : ℝ) * u ^ 5 + (1272680404603181/250000000000000 : ℝ) * u ^ 4 + (-477319595396819/125000000000000 : ℝ) * u + (772680404603181/125000000000000 : ℝ) =
        ((22680404603181/250000000000000 : ℝ) * u ^ 7 + (5761809616292663008491/18373686250000000000000 : ℝ) * u ^ 6 + (4391251033909652742650629355703/5401477542615025000000000000000 : ℝ) * u ^ 5 + (371856276778929413177915109294152664411/198490107308858947771812500000000000000 : ℝ) * u ^ 4 + (7457139947727765730329348385880946152345473021/23340767714699559371932284600500000000000000000 : ℝ) * u ^ 3 + (5138115228860711878590982911554649290592574978238592193/8577118856480384338262617069905871862500000000000000000 : ℝ) * u ^ 2 + (2814870907976485596088807079350316602347261667859133851534725787/2521492652766869777770419138341516906148450250000000000000000000 : ℝ) * u + (95873866464823754007439259483355484009509914970492462450997403016277951/46329114883618659691360905778882376982642320817234062500000000000000000 : ℝ)) * (u - (254043511/146989490 : ℝ)) ^ 2 + ((191385605199196837024577159286438693256125612241367454106896086149/54479143751156129140133575571007786901330668714732944460025000000000000000000000 : ℝ) * u + (4083442541382315174104675942221322454192831706156644816251046423908313510929/1000982694452390791585296600632361672831909414467193874047175017156250000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma variational_deriv_poly_nonneg_first {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (22680404603181/125000000000000 : ℝ) * u ^ 5 + (-931958786190457/250000000000000 : ℝ) * u + (1272680404603181/250000000000000 : ℝ) := by
  have hcert :
      (22680404603181/125000000000000 : ℝ) * u ^ 5 + (-931958786190457/250000000000000 : ℝ) * u + (1272680404603181/250000000000000 : ℝ) =
        ((22680404603181/125000000000000 : ℝ) * u ^ 3 + (657731733492249/1250000000000000 : ℝ) * u ^ 2 + (57222660813825663/50000000000000000 : ℝ) * u + (553152387866981409/250000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((1130078669095148861/4000000000000000000 : ℝ) * u + (43871003645141035031/100000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_first {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (22680404603181/250000000000000 : ℝ) * u * X ^ 2 +
      (((22680404603181/250000000000000 : ℝ) - 4) * u + ((22680404603181/250000000000000 : ℝ) + 5)) * X +
      ((22680404603181/250000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_first hu
  have hD := variational_deriv_poly_nonneg_first hu
  have hprod : 0 ≤ ((22680404603181/125000000000000 : ℝ) * u ^ 5 + (-931958786190457/250000000000000 : ℝ) * u + (1272680404603181/250000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (22680404603181/250000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (22680404603181/250000000000000 : ℝ) * u * X ^ 2 +
      (((22680404603181/250000000000000 : ℝ) - 4) * u + ((22680404603181/250000000000000 : ℝ) + 5)) * X +
      ((22680404603181/250000000000000 : ℝ) + 1) =
      ((22680404603181/250000000000000 : ℝ) * u ^ 9 + (-931958786190457/250000000000000 : ℝ) * u ^ 5 + (1272680404603181/250000000000000 : ℝ) * u ^ 4 + (-477319595396819/125000000000000 : ℝ) * u + (772680404603181/125000000000000 : ℝ)) +
        ((22680404603181/125000000000000 : ℝ) * u ^ 5 + (-931958786190457/250000000000000 : ℝ) * u + (1272680404603181/250000000000000 : ℝ)) * v +
        (22680404603181/250000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_first_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (22680404603181/250000000000000 : ℝ) := by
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
  have hdiff : (22680404603181/250000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (22680404603181/250000000000000 : ℝ) * u * X ^ 2 +
      (((22680404603181/250000000000000 : ℝ) - 4) * u + ((22680404603181/250000000000000 : ℝ) + 5)) * X +
      ((22680404603181/250000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (22680404603181/250000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


set_option maxHeartbeats 4000000 in
lemma variational_boundary_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (16809205624881/200000000000000 : ℝ) * u ^ 9 + (-143190794375119/40000000000000 : ℝ) * u ^ 5 + (1016809205624881/200000000000000 : ℝ) * u ^ 4 + (-749572383125357/100000000000000 : ℝ) * u + (2250427616874643/200000000000000 : ℝ) := by
  have hcert :
      (16809205624881/200000000000000 : ℝ) * u ^ 9 + (-143190794375119/40000000000000 : ℝ) * u ^ 5 + (1016809205624881/200000000000000 : ℝ) * u ^ 4 + (-749572383125357/100000000000000 : ℝ) * u + (2250427616874643/200000000000000 : ℝ) =
        ((16809205624881/200000000000000 : ℝ) * u ^ 7 + (817687119035844346557/2782094200000000000000 : ℝ) * u ^ 6 + (119329652969583294898804610187/154800962753472800000000000000 : ℝ) * u ^ 5 + (1934938158882338129420481775684940613/1076677151577131766844400000000000000 : ℝ) * u ^ 4 + (8342212570718303878789965795047013873174737/23963338069402073129388460339840000000000000 : ℝ) * u ^ 3 + (1345154007284165490590694984480796079491993144528807/1666706596388067628031187126459972323200000000000000 : ℝ) * u ^ 2 + (163037936605945893360841732961438078496201936178380548868751/92738695098259677943066462472779110650704908800000000000000 : ℝ) * u + (1186975094152834607575288190151406964898915402825907344116654789521/322509732185545850124091419325045527028105440855011200000000000000 : ℝ)) * (u - (48645197/27820942 : ℝ)) ^ 2 + ((3885206820952434322424391473276567957281252719801025245343209/71780196428556834677144321437918166038466830719293576036403200000000000000 : ℝ) * u + (1498236332036739874746053322704587609380584948793495996024958814908423/249624085198435855157052611544209737262819433295660607485170414476800000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma variational_deriv_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (16809205624881/100000000000000 : ℝ) * u ^ 5 + (-143190794375119/40000000000000 : ℝ) * u + (1016809205624881/200000000000000 : ℝ) := by
  have hcert :
      (16809205624881/100000000000000 : ℝ) * u ^ 5 + (-143190794375119/40000000000000 : ℝ) * u + (1016809205624881/200000000000000 : ℝ) =
        ((16809205624881/100000000000000 : ℝ) * u ^ 3 + (487466963121549/1000000000000000 : ℝ) * u ^ 2 + (42409625791574763/40000000000000000 : ℝ) * u + (409959715985222709/200000000000000000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((433568213561938561/3200000000000000000 : ℝ) * u + (61947561106380101731/80000000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_middle {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (16809205624881/200000000000000 : ℝ) * u * X ^ 2 +
      (((16809205624881/200000000000000 : ℝ) - 4) * u + ((16809205624881/200000000000000 : ℝ) + 5)) * X +
      ((16809205624881/200000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_middle hu
  have hD := variational_deriv_poly_nonneg_middle hu
  have hprod : 0 ≤ ((16809205624881/100000000000000 : ℝ) * u ^ 5 + (-143190794375119/40000000000000 : ℝ) * u + (1016809205624881/200000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (16809205624881/200000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (16809205624881/200000000000000 : ℝ) * u * X ^ 2 +
      (((16809205624881/200000000000000 : ℝ) - 4) * u + ((16809205624881/200000000000000 : ℝ) + 5)) * X +
      ((16809205624881/200000000000000 : ℝ) + 1) =
      ((16809205624881/200000000000000 : ℝ) * u ^ 9 + (-143190794375119/40000000000000 : ℝ) * u ^ 5 + (1016809205624881/200000000000000 : ℝ) * u ^ 4 + (-749572383125357/100000000000000 : ℝ) * u + (2250427616874643/200000000000000 : ℝ)) +
        ((16809205624881/100000000000000 : ℝ) * u ^ 5 + (-143190794375119/40000000000000 : ℝ) * u + (1016809205624881/200000000000000 : ℝ)) * v +
        (16809205624881/200000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_middle_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (16809205624881/200000000000000 : ℝ) := by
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
  have hdiff : (16809205624881/200000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (16809205624881/200000000000000 : ℝ) * u * X ^ 2 +
      (((16809205624881/200000000000000 : ℝ) - 4) * u + ((16809205624881/200000000000000 : ℝ) + 5)) * X +
      ((16809205624881/200000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (16809205624881/200000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


set_option maxHeartbeats 4000000 in
lemma variational_boundary_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (78414694767623/1000000000000000 : ℝ) * u ^ 9 + (-3451097136626639/1000000000000000 : ℝ) * u ^ 5 + (5078414694767623/1000000000000000 : ℝ) * u ^ 4 + (-2764755915697131/250000000000000 : ℝ) * u + (4078414694767623/250000000000000 : ℝ) := by
  have hcert :
      (78414694767623/1000000000000000 : ℝ) * u ^ 9 + (-3451097136626639/1000000000000000 : ℝ) * u ^ 5 + (5078414694767623/1000000000000000 : ℝ) * u ^ 4 + (-2764755915697131/250000000000000 : ℝ) * u + (4078414694767623/250000000000000 : ℝ) =
        ((78414694767623/1000000000000000 : ℝ) * u ^ 7 + (92274570482495132873/332756800000000000000 : ℝ) * u ^ 6 + (325752579269539890310306869/442908351784960000000000000 : ℝ) * u ^ 5 + (127776557802670111820847972800873/73690382916618788864000000000000 : ℝ) * u ^ 4 + (46757375055021990855886268317509304866611/122604880050543675011301376000000000000000 : ℝ) * u ^ 3 + (205184267431845015881009286358095777764092782487/203988037750013757785003048566784000000000000000 : ℝ) * u ^ 2 + (642068448147546369947172690198691583586488701124725893/271513626719895111986050809725310520524800000000000000 : ℝ) * u + (117856806906242813890784614283382735720572067510964028609789/22587001395926698450029978020400801954041692160000000000000 : ℝ)) * (u - (5883755/3327568 : ℝ)) ^ 2 + ((26569394260916046716236523358719443995780781944715024351/15031956612208202421593870780277811151321321099493376000000000000000 : ℝ) * u + (6642510958803026143103718328162763002716712894752967421760307/6252482225021552964452284175573434437147498226049871773696000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma variational_deriv_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (78414694767623/500000000000000 : ℝ) * u ^ 5 + (-3451097136626639/1000000000000000 : ℝ) * u + (5078414694767623/1000000000000000 : ℝ) := by
  have hcert :
      (78414694767623/500000000000000 : ℝ) * u ^ 5 + (-3451097136626639/1000000000000000 : ℝ) * u + (5078414694767623/1000000000000000 : ℝ) =
        ((78414694767623/500000000000000 : ℝ) * u ^ 3 + (235244084302869/500000000000000 : ℝ) * u ^ 2 + (2117196758725821/2000000000000000 : ℝ) * u + (2117196758725821/1000000000000000 : ℝ)) * (u - (3/2 : ℝ)) ^ 2 + ((4149174287874203/8000000000000000 : ℝ) * u + (1258887950538103/4000000000000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_third {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (78414694767623/1000000000000000 : ℝ) * u * X ^ 2 +
      (((78414694767623/1000000000000000 : ℝ) - 4) * u + ((78414694767623/1000000000000000 : ℝ) + 5)) * X +
      ((78414694767623/1000000000000000 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_third hu
  have hD := variational_deriv_poly_nonneg_third hu
  have hprod : 0 ≤ ((78414694767623/500000000000000 : ℝ) * u ^ 5 + (-3451097136626639/1000000000000000 : ℝ) * u + (5078414694767623/1000000000000000 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (78414694767623/1000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (78414694767623/1000000000000000 : ℝ) * u * X ^ 2 +
      (((78414694767623/1000000000000000 : ℝ) - 4) * u + ((78414694767623/1000000000000000 : ℝ) + 5)) * X +
      ((78414694767623/1000000000000000 : ℝ) + 1) =
      ((78414694767623/1000000000000000 : ℝ) * u ^ 9 + (-3451097136626639/1000000000000000 : ℝ) * u ^ 5 + (5078414694767623/1000000000000000 : ℝ) * u ^ 4 + (-2764755915697131/250000000000000 : ℝ) * u + (4078414694767623/250000000000000 : ℝ)) +
        ((78414694767623/500000000000000 : ℝ) * u ^ 5 + (-3451097136626639/1000000000000000 : ℝ) * u + (5078414694767623/1000000000000000 : ℝ)) * v +
        (78414694767623/1000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_third_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (78414694767623/1000000000000000 : ℝ) := by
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
  have hdiff : (78414694767623/1000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (78414694767623/1000000000000000 : ℝ) * u * X ^ 2 +
      (((78414694767623/1000000000000000 : ℝ) - 4) * u + ((78414694767623/1000000000000000 : ℝ) + 5)) * X +
      ((78414694767623/1000000000000000 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (78414694767623/1000000000000000 : ℝ) * ((1 + X) * (1 + u * X)) -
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
    (∑ a ∈ n, -f a) ≤ (253182341304752/1000000000000000 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (22680404603181/250000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (22680404603181/250000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (16809205624881/200000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (16809205624881/200000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (78414694767623/1000000000000000 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (78414694767623/1000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
  have hx_bound : -f x ≤ (22680404603181/250000000000000 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (16809205624881/200000000000000 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (78414694767623/1000000000000000 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (22680404603181/250000000000000 : ℝ) + (16809205624881/200000000000000 : ℝ) + (78414694767623/1000000000000000 : ℝ) = (253182341304752/1000000000000000 : ℝ) := by norm_num
  linarith

lemma sum_abs_menuCoeff_five_le_variational_m8refine_m5 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (753182341304752/500000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (753182341304752/500000000000000 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (753182341304752/500000000000000 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (753182341304752/500000000000000 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (253182341304752/1000000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_variational_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (253182341304752/1000000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((253182341304752/1000000000000000 : ℝ) : ℝ) = (753182341304752/500000000000000 : ℝ) := by norm_num
      linarith


/-! ## Packaging the tightened cap `753182341304752/500000000000000` -/

lemma menuMeanBound_fin_five_five_dual_potential_m8refine_m5 :
    MenuMeanBound (Fin 5) 5 5 (753182341304752/500000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_m8refine_m5 ht hcard hq

lemma universalMenuBound_five_five_dual_potential_m8refine_m5 :
    UniversalMenuBound 5 5 (753182341304752/500000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_m8refine_m5 ht hcard hq

lemma sharpMenuConstant_five_five_le_dual_potential_m8refine_m5 :
    sharpMenuConstant 5 5 ≤ (753182341304752/500000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_dual_potential_m8refine_m5

theorem sharpMenuConstant_five_five_bracket_dual_potential_m8refine_m5 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (753182341304752/500000000000000 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_dual_potential_m8refine_m5⟩

lemma sharpMenuConstant_five_five_bracket_dual_potential_m8refine_m5_width :
    0 < (753182341304752/500000000000000 : ℝ) - 646771187982277 / 488804488366149 ∧
      (753182341304752/500000000000000 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_dual_potential_m8refine_m5_lt_previous :
    (753182341304752/500000000000000 : ℝ) < 753182341304842/500000000000000 := by
  norm_num

lemma cap_dual_potential_m8refine_m5_improvement_over_previous :
    (753182341304842/500000000000000 : ℝ) - 753182341304752/500000000000000 = 90/500000000000000 := by
  norm_num

lemma sharpMenuConstant_five_five_lt_previous_dual_potential_m8refine_m5 :
    sharpMenuConstant 5 5 < (753182341304842/500000000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_dual_potential_m8refine_m5
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveDualPotentialM8RefineM5
