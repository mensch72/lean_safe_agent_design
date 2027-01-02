import Trial.Rules.RoughCapFiveFiveDualPotentialM8RefineM5
/-!
# A joint variational tightening of the five-action exponent-five cap (m6)

All three ordered negative scalar envelopes are lowered:
the first from `22680404603181/250000000000000` to `12744507/140479273`,
the middle from `16809205624881/200000000000000` to `12304818/146405705`,
and the third from `78414694767623/1000000000000000` to `25543665/325750997`.
Every boundary and derivative polynomial has a rational square-plus-linear
certificate with strictly positive coefficients.  Their sum is
`154204387761714546193998/609064545999021901987055`, giving the explicit cap
`917473321522450994375051/609064545999021901987055`, strictly below the
preceding cap `753182341304752/500000000000000` by
`420514795638240876424817/3806653412493886887419093750000000000`.
-/

namespace SafeAgents.Rough.Cap4.FiveFiveDualPotentialTightenM6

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
    0 ≤ (12744507/140479273 : ℝ) * u ^ 9 + (-523683571/140479273 : ℝ) * u ^ 5 + (715140872/140479273 : ℝ) * u ^ 4 + (-536428078/140479273 : ℝ) * u + (868364652/140479273 : ℝ) := by
  have hcert :
      (12744507/140479273 : ℝ) * u ^ 9 + (-523683571/140479273 : ℝ) * u ^ 5 + (715140872/140479273 : ℝ) * u ^ 4 + (-536428078/140479273 : ℝ) * u + (868364652/140479273 : ℝ) =
        ((12744507/140479273 : ℝ) * u ^ 7 + (691918541980077/2206441213356325 : ℝ) * u ^ 6 + (112695909399045936679041/138622096314445810082500 : ℝ) * u ^ 5 + (2039477068264435286905152640317/1088635710657625488603019156250 : ℝ) * u ^ 4 + (8740571423090546839530492964685698987/27357894408538817883808856724991250000 : ℝ) * u ^ 3 + (1287049335162325315578325810896103431483698071/2148487262375375782812454516862465964531250000 : ℝ) * u ^ 2 + (150686262124296938313280498696544734456264794369708989/134981075594721596468553548721852972934236765625000000 : ℝ) * u + (1096829802105186652196259068925959678648108379202921127138197/530020909588846155743312006709625441428978278802050781250000 : ℝ)) * (u - (54291511/31413050 : ℝ)) ^ 2 + ((1034697475852635365097449701117991197816033938166636003/133196586671679229861379577858958395783044528967382090351562500000000 : ℝ) * u + (3109553197935702051247182230817716223747020010915351789667163/523013879618349153949626218532794129331570867584852746664768798828125000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma variational_deriv_poly_nonneg_first {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (25489014/140479273 : ℝ) * u ^ 5 + (-523683571/140479273 : ℝ) * u + (715140872/140479273 : ℝ) := by
  have hcert :
      (25489014/140479273 : ℝ) * u ^ 5 + (-523683571/140479273 : ℝ) * u + (715140872/140479273 : ℝ) =
        ((25489014/140479273 : ℝ) * u ^ 3 + (369590703/702396365 : ℝ) * u ^ 2 + (32154391161/28095854600 : ℝ) * u + (310825781223/140479273000 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((635010519467/2247668368000 : ℝ) * u + (24651866791457/56191709200000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_first {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 1 ≤ X) :
    0 ≤ (12744507/140479273 : ℝ) * u * X ^ 2 +
      (((12744507/140479273 : ℝ) - 4) * u + ((12744507/140479273 : ℝ) + 5)) * X +
      ((12744507/140479273 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_first hu
  have hD := variational_deriv_poly_nonneg_first hu
  have hprod : 0 ≤ ((25489014/140479273 : ℝ) * u ^ 5 + (-523683571/140479273 : ℝ) * u + (715140872/140479273 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (12744507/140479273 : ℝ) * u * v ^ 2 := by positivity
  have hid : (12744507/140479273 : ℝ) * u * X ^ 2 +
      (((12744507/140479273 : ℝ) - 4) * u + ((12744507/140479273 : ℝ) + 5)) * X +
      ((12744507/140479273 : ℝ) + 1) =
      ((12744507/140479273 : ℝ) * u ^ 9 + (-523683571/140479273 : ℝ) * u ^ 5 + (715140872/140479273 : ℝ) * u ^ 4 + (-536428078/140479273 : ℝ) * u + (868364652/140479273 : ℝ)) +
        ((25489014/140479273 : ℝ) * u ^ 5 + (-523683571/140479273 : ℝ) * u + (715140872/140479273 : ℝ)) * v +
        (12744507/140479273 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_first_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 1 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (12744507/140479273 : ℝ) := by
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
  have hdiff : (12744507/140479273 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (12744507/140479273 : ℝ) * u * X ^ 2 +
      (((12744507/140479273 : ℝ) - 4) * u + ((12744507/140479273 : ℝ) + 5)) * X +
      ((12744507/140479273 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (12744507/140479273 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


set_option maxHeartbeats 4000000 in
lemma variational_boundary_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (12304818/146405705 : ℝ) * u ^ 9 + (-104819746/29281141 : ℝ) * u ^ 5 + (744333343/146405705 : ℝ) * u ^ 4 + (-1097416732/146405705 : ℝ) * u + (1647377209/146405705 : ℝ) := by
  have hcert :
      (12304818/146405705 : ℝ) * u ^ 9 + (-104819746/29281141 : ℝ) * u ^ 5 + (744333343/146405705 : ℝ) * u ^ 4 + (-1097416732/146405705 : ℝ) * u + (1647377209/146405705 : ℝ) =
        ((12304818/146405705 : ℝ) * u ^ 7 + (219831246091098/747952634315735 : ℝ) * u ^ 6 + (5891079830432870649267/7642231471510589097490 : ℝ) * u ^ 5 + (35082285652828354567508089029/19521189974007368865908347415 : ℝ) * u ^ 4 + (55549007500168967332658818301042041/159566737823903526110367984477259688 : ℝ) * u ^ 3 + (657917317365776817372536168877934118122179/815189284492410145376286316953936544484696 : ℝ) * u ^ 2 + (29286147075277179166824398588945094648422155312715/16658448461473746804654296474423246154229787719328 : ℝ) * u + (78304989540438436924608267044090351917901908692617540839/21276032942794462260493329059187455996401512479377037144 : ℝ)) * (u - (17865461/10217534 : ℝ)) ^ 2 + ((419998312500482892033069682997608087684661094149809/8695543599124898926332297857417433760669453256378367033523315840 : ℝ) * u + (1542426337666806339375440218074818725415179910990632324341/11105876546567628128295468582036222705298500176057085253687952423492320 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma variational_deriv_poly_nonneg_middle {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (24609636/146405705 : ℝ) * u ^ 5 + (-104819746/29281141 : ℝ) * u + (744333343/146405705 : ℝ) := by
  have hcert :
      (24609636/146405705 : ℝ) * u ^ 5 + (-104819746/29281141 : ℝ) * u + (744333343/146405705 : ℝ) =
        ((24609636/146405705 : ℝ) * u ^ 3 + (356839722/732028525 : ℝ) * u ^ 2 + (15522527907/14640570500 : ℝ) * u + (150051103101/73202852500 : ℝ)) * (u - (29/20 : ℝ)) ^ 2 + ((158692149929/1171245640000 : ℝ) * u + (22673690892059/29281141000000 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_middle {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 2 ≤ X) :
    0 ≤ (12304818/146405705 : ℝ) * u * X ^ 2 +
      (((12304818/146405705 : ℝ) - 4) * u + ((12304818/146405705 : ℝ) + 5)) * X +
      ((12304818/146405705 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 2)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_middle hu
  have hD := variational_deriv_poly_nonneg_middle hu
  have hprod : 0 ≤ ((24609636/146405705 : ℝ) * u ^ 5 + (-104819746/29281141 : ℝ) * u + (744333343/146405705 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (12304818/146405705 : ℝ) * u * v ^ 2 := by positivity
  have hid : (12304818/146405705 : ℝ) * u * X ^ 2 +
      (((12304818/146405705 : ℝ) - 4) * u + ((12304818/146405705 : ℝ) + 5)) * X +
      ((12304818/146405705 : ℝ) + 1) =
      ((12304818/146405705 : ℝ) * u ^ 9 + (-104819746/29281141 : ℝ) * u ^ 5 + (744333343/146405705 : ℝ) * u ^ 4 + (-1097416732/146405705 : ℝ) * u + (1647377209/146405705 : ℝ)) +
        ((24609636/146405705 : ℝ) * u ^ 5 + (-104819746/29281141 : ℝ) * u + (744333343/146405705 : ℝ)) * v +
        (12304818/146405705 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_middle_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 2 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (12304818/146405705 : ℝ) := by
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
  have hdiff : (12304818/146405705 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (12304818/146405705 : ℝ) * u * X ^ 2 +
      (((12304818/146405705 : ℝ) - 4) * u + ((12304818/146405705 : ℝ) + 5)) * X +
      ((12304818/146405705 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (12304818/146405705 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) := by
    rw [hdiff]
    exact hpoly
  linarith


set_option maxHeartbeats 4000000 in
lemma variational_boundary_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (25543665/325750997 : ℝ) * u ^ 9 + (-1124198333/325750997 : ℝ) * u ^ 5 + (1654298650/325750997 : ℝ) * u ^ 4 + (-3602487984/325750997 : ℝ) * u + (5314190612/325750997 : ℝ) := by
  have hcert :
      (25543665/325750997 : ℝ) * u ^ 9 + (-1124198333/325750997 : ℝ) * u ^ 5 + (1654298650/325750997 : ℝ) * u ^ 4 + (-3602487984/325750997 : ℝ) * u + (5314190612/325750997 : ℝ) =
        ((25543665/325750997 : ℝ) * u ^ 7 + (101414560809690/365717061070933 : ℝ) * u ^ 6 + (2113862439362837394285/2874105651036652891859 : ℝ) * u ^ 5 + (39165223322510031157616815380/22587087594796821589558021957 : ℝ) * u ^ 4 + (43035949201458508097680659598552/112846740936429715088947961087207 : ℝ) * u ^ 3 + (1403183951212265267694452269264753111710262/1395003351829059717182893327207724124588853 : ℝ) * u ^ 2 + (127710445143719675541056670320124022832433235076/54005342002124662924977425056190089300363268473 : ℝ) * u + (449558649601010858846854717266554775720076128043764857794/86156940041380160021998152090009682131646998814049817637 : ℝ)) * (u - (13895851/7858823 : ℝ)) ^ 2 + ((97723285076953318983874985943790105818974296572688/677092142006819353324559583602466160158876462160827429991461251 : ℝ) * u + (355158573090859028434369432266710873465460627610622828514/5321147298722458090752175320485483916178261994988140305847785482967573 : ℝ)) := by
    ring
  rw [hcert]
  positivity

set_option maxHeartbeats 4000000 in
lemma variational_deriv_poly_nonneg_third {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (51087330/325750997 : ℝ) * u ^ 5 + (-1124198333/325750997 : ℝ) * u + (1654298650/325750997 : ℝ) := by
  have hcert :
      (51087330/325750997 : ℝ) * u ^ 5 + (-1124198333/325750997 : ℝ) * u + (1654298650/325750997 : ℝ) =
        ((51087330/325750997 : ℝ) * u ^ 3 + (153261990/325750997 : ℝ) * u ^ 2 + (689678955/651501994 : ℝ) * u + (689678955/325750997 : ℝ)) * (u - (3/2 : ℝ)) ^ 2 + ((1351597661/2606007976 : ℝ) * u + (410084005/1303003988 : ℝ)) := by
    ring
  rw [hcert]
  positivity

lemma variational_cleared_poly_nonneg_third {u X : ℝ} (hu : 0 ≤ u)
    (hX : u ^ 4 + 3 ≤ X) :
    0 ≤ (25543665/325750997 : ℝ) * u * X ^ 2 +
      (((25543665/325750997 : ℝ) - 4) * u + ((25543665/325750997 : ℝ) + 5)) * X +
      ((25543665/325750997 : ℝ) + 1) := by
  let v : ℝ := X - (u ^ 4 + 3)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hK := variational_boundary_poly_nonneg_third hu
  have hD := variational_deriv_poly_nonneg_third hu
  have hprod : 0 ≤ ((51087330/325750997 : ℝ) * u ^ 5 + (-1124198333/325750997 : ℝ) * u + (1654298650/325750997 : ℝ)) * v := by
    exact mul_nonneg hD hv
  have hsq : 0 ≤ (25543665/325750997 : ℝ) * u * v ^ 2 := by positivity
  have hid : (25543665/325750997 : ℝ) * u * X ^ 2 +
      (((25543665/325750997 : ℝ) - 4) * u + ((25543665/325750997 : ℝ) + 5)) * X +
      ((25543665/325750997 : ℝ) + 1) =
      ((25543665/325750997 : ℝ) * u ^ 9 + (-1124198333/325750997 : ℝ) * u ^ 5 + (1654298650/325750997 : ℝ) * u ^ 4 + (-3602487984/325750997 : ℝ) * u + (5314190612/325750997 : ℝ)) +
        ((51087330/325750997 : ℝ) * u ^ 5 + (-1124198333/325750997 : ℝ) * u + (1654298650/325750997 : ℝ)) * v +
        (25543665/325750997 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma variational_negative_five_third_le {u X Y : ℝ} (hu : 0 ≤ u) (hY0 : 0 ≤ Y)
    (hX : u ^ 4 + 3 ≤ X) (hY : Y ≤ u * X) :
    4 / (1 + X) - 5 / (1 + Y) ≤ (25543665/325750997 : ℝ) := by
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
  have hdiff : (25543665/325750997 : ℝ) * ((1 + X) * (1 + u * X)) -
      ((4 * u - 5) * X - 1) =
      (25543665/325750997 : ℝ) * u * X ^ 2 +
      (((25543665/325750997 : ℝ) - 4) * u + ((25543665/325750997 : ℝ) + 5)) * X +
      ((25543665/325750997 : ℝ) + 1) := by ring
  have hnonneg : 0 ≤ (25543665/325750997 : ℝ) * ((1 + X) * (1 + u * X)) -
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
    (∑ a ∈ n, -f a) ≤ (154204387761714546193998/609064545999021901987055 : ℝ) := by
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
  have hx_bound_menu : -menuCoeff t 5 q x ≤ (12744507/140479273 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (12744507/140479273 : ℝ)) ?_ ?_ ?_ ?_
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
  have hy_bound_menu : -menuCoeff t 5 q y ≤ (12304818/146405705 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (12304818/146405705 : ℝ)) ?_ ?_ ?_ ?_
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
  have hz_bound_menu : -menuCoeff t 5 q z ≤ (25543665/325750997 : ℝ) := by
    refine neg_menuCoeff_five_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (25543665/325750997 : ℝ)) ?_ ?_ ?_ ?_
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
  have hx_bound : -f x ≤ (12744507/140479273 : ℝ) := by rw [hf x hx_t]; exact hx_bound_menu
  have hy_bound : -f y ≤ (12304818/146405705 : ℝ) := by rw [hf y hy_t]; exact hy_bound_menu
  have hz_bound : -f z ≤ (25543665/325750997 : ℝ) := by rw [hf z hz_t]; exact hz_bound_menu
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
  have hconst : (12744507/140479273 : ℝ) + (12304818/146405705 : ℝ) + (25543665/325750997 : ℝ) = (154204387761714546193998/609064545999021901987055 : ℝ) := by norm_num
  linarith

lemma sum_abs_menuCoeff_five_le_variational_tighten_m6 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 5 q a|) ≤ (917473321522450994375051/609064545999021901987055 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 5 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (917473321522450994375051/609064545999021901987055 : ℝ)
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
    have hcap : 2 * (5 / 4 : ℝ) - 1 ≤ (917473321522450994375051/609064545999021901987055 : ℝ) := by norm_num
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
      have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) ≤ (917473321522450994375051/609064545999021901987055 : ℝ) := by norm_num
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
          (∑ a ∈ n, -f a) ≤ (154204387761714546193998/609064545999021901987055 : ℝ) := by
        exact sum_neg_menuCoeff_five_le_variational_of_ordered_three
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (154204387761714546193998/609064545999021901987055 : ℝ) := by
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
      have hcap : 1 + 2 * ((154204387761714546193998/609064545999021901987055 : ℝ) : ℝ) = (917473321522450994375051/609064545999021901987055 : ℝ) := by norm_num
      linarith


/-! ## Packaging the tightened cap `917473321522450994375051/609064545999021901987055` -/

lemma menuMeanBound_fin_five_five_tighten_m6 :
    MenuMeanBound (Fin 5) 5 5 (917473321522450994375051/609064545999021901987055 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_tighten_m6 ht hcard hq

lemma universalMenuBound_five_five_tighten_m6 :
    UniversalMenuBound 5 5 (917473321522450994375051/609064545999021901987055 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_five_le_variational_tighten_m6 ht hcard hq

lemma sharpMenuConstant_five_five_le_tighten_m6 :
    sharpMenuConstant 5 5 ≤ (917473321522450994375051/609064545999021901987055 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_five_five_tighten_m6

theorem sharpMenuConstant_five_five_bracket_tighten_m6 :
    (646771187982277 / 488804488366149 : ℝ) ≤ sharpMenuConstant 5 5 ∧
      sharpMenuConstant 5 5 ≤ (917473321522450994375051/609064545999021901987055 : ℝ) :=
  ⟨SafeAgents.Rough.Cap3.HigherExponentWitnessM7.lowerBound_five_47_26 (by norm_num),
    sharpMenuConstant_five_five_le_tighten_m6⟩

lemma sharpMenuConstant_five_five_bracket_tighten_m6_width :
    0 < (917473321522450994375051/609064545999021901987055 : ℝ) - 646771187982277 / 488804488366149 ∧
      (917473321522450994375051/609064545999021901987055 : ℝ) - 646771187982277 / 488804488366149 < 1 / 5 := by
  constructor <;> norm_num

lemma cap_tighten_m6_lt_previous :
    (917473321522450994375051/609064545999021901987055 : ℝ) < 753182341304752/500000000000000 := by
  norm_num

lemma cap_tighten_m6_improvement_over_previous :
    (753182341304752/500000000000000 : ℝ) - 917473321522450994375051/609064545999021901987055 = 420514795638240876424817/3806653412493886887419093750000000000 := by
  norm_num

lemma sharpMenuConstant_five_five_lt_previous_tighten_m6 :
    sharpMenuConstant 5 5 < (753182341304752/500000000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_five_le_tighten_m6
  norm_num

end SafeAgents.Rough.Cap4.FiveFiveDualPotentialTightenM6
