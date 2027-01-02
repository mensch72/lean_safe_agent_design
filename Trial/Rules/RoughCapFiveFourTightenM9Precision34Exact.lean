import Trial.Rules.RoughCapFiveFourTightenM9Precision33

/-!
# Five-action exponent-four cap tightened at thirty-two decimal precision

The first ordered scalar bound is lowered from
`895440735881951401850571617337 / 10^31` to
`8954407358819514018505716173347 / 10^32`, an exact decrease of
`23 / 10^32`. The second and third ordered scalar certificates are unchanged.
The resulting ordered negative-mass bound is `24878836926119044820665075434947 / 100000000000000000000000000000000`
and the cap is `74878836926119044820665075434947 / 50000000000000000000000000000000`, strictly below the
precision-33 cap `7487883692611904482066507543497 / 5000000000000000000000000000000` by
`23/50000000000000000000000000000000`.

A high-precision computation was used only to locate the boundary maximizer and
choose the smaller rounded-up rational. The proof itself is exact: new
quotient-plus-remainder certificates use the split points `10126656882325581/5000000000000000` and `20253313764651163/10000000000000000`,
and all polynomial identities and signs are discharged by `ring`, `positivity`,
and `norm_num`. No numerical approximation is used as a proof step.
-/

namespace SafeAgents.Rough.Cap4.FiveFourTightenM9Precision34Exact

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FiveFourMaxRatioM9
open SafeAgents.Rough.Cap4.FiveFourThreeHalvesM7
open SafeAgents.Rough.Cap4.FiveFourSharperCap
open SafeAgents.Rough.Cap4.FiveFourTighterM2
open SafeAgents.Rough.Cap4.FiveFourTighterM9
open SafeAgents.Rough.Cap4.FiveFourM4
open SafeAgents.Rough.Cap4.FiveFourTightenM12M2
open SafeAgents.Rough.Cap4.FiveFourTightenM16M10
open SafeAgents.Rough.Cap4.FiveFourTightenM17M8
open SafeAgents.Rough.Cap4.FiveFourTightenM23M5
open SafeAgents.Rough.Cap4.FiveFourTightenM5Cap
open SafeAgents.Rough.Cap4.FiveFourTightenM9Precision32
open SafeAgents.Rough.Cap4.FiveFourTightenM9Precision33

variable {A : Type} [DecidableEq A]

set_option maxHeartbeats 32000000

lemma boundary_poly_nonneg_k1_p34Exact {u : ℝ} (hu : 1 ≤ u) :
    0 ≤ (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u ^ 7 +
      (-273136777923541457944482851479959 / 100000000000000000000000000000000 : ℝ) * u ^ 4 +
      (408954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u ^ 3 +
      (-141045592641180485981494283826653 / 50000000000000000000000000000000 : ℝ) * u +
      (258954407358819514018505716173347 / 50000000000000000000000000000000 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  by_cases hsplit : u ≤ (20253313764651163 / 10000000000000000 : ℝ)
  · have hcert : (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u ^ 7 +
      (-273136777923541457944482851479959 / 100000000000000000000000000000000 : ℝ) * u ^ 4 +
      (408954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u ^ 3 +
      (-141045592641180485981494283826653 / 50000000000000000000000000000000 : ℝ) * u +
      (258954407358819514018505716173347 / 50000000000000000000000000000000 : ℝ) =
        ((8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u ^ 5 +
      (90678210907336459933688202236822212101488489607 / 250000000000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (2754801385685247986587267226356180759681406725082180247926210001 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (763451827152517372302704916609260824695992409304124902061800687367980086778527 / 3125000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (6988720020066801919773062587077718635503954378458473175065356209785469141808681979006253599187 / 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (197279131353196540302899289621967893051172234160021387997175480286749231705901058356136810055953414624032707941 / 156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (10126656882325581 / 5000000000000000 : ℝ)) ^ 2 + (19315392012436055814325628749132709889257349772118482789023754463724531451025154952393505809857098725538982938283 / 15625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + ((-5647397089061940822505207006636939014269854137965624900462072322994316977383742974063266395522648761249559009651 / 1562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (20253313764651163 / 10000000000000000 : ℝ)) := by
      ring
    rw [hcert]
    have hQ : 0 ≤ (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u ^ 5 +
      (90678210907336459933688202236822212101488489607 / 250000000000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (2754801385685247986587267226356180759681406725082180247926210001 / 2500000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (763451827152517372302704916609260824695992409304124902061800687367980086778527 / 3125000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (6988720020066801919773062587077718635503954378458473175065356209785469141808681979006253599187 / 12500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (197279131353196540302899289621967893051172234160021387997175480286749231705901058356136810055953414624032707941 / 156250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by positivity
    have hsq : 0 ≤ (u - (10126656882325581 / 5000000000000000 : ℝ)) ^ 2 := sq_nonneg _
    have hprod := mul_nonneg hQ hsq
    have ha : (-5647397089061940822505207006636939014269854137965624900462072322994316977383742974063266395522648761249559009651 / 1562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) ≤ 0 := by norm_num
    have hd : u - (20253313764651163 / 10000000000000000 : ℝ) ≤ 0 := by linarith
    have hR : 0 ≤ (19315392012436055814325628749132709889257349772118482789023754463724531451025154952393505809857098725538982938283 / 15625000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    have hrem : 0 ≤ ((-5647397089061940822505207006636939014269854137965624900462072322994316977383742974063266395522648761249559009651 / 1562500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (20253313764651163 / 10000000000000000 : ℝ)) :=
      mul_nonneg_of_nonpos_of_nonpos ha hd
    linarith
  · have hsplit' : (20253313764651163 / 10000000000000000 : ℝ) ≤ u := by linarith
    have hcert : (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u ^ 7 +
      (-273136777923541457944482851479959 / 100000000000000000000000000000000 : ℝ) * u ^ 4 +
      (408954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u ^ 3 +
      (-141045592641180485981494283826653 / 50000000000000000000000000000000 : ℝ) * u +
      (258954407358819514018505716173347 / 50000000000000000000000000000000 : ℝ) =
        ((8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u ^ 5 +
      (181356421814672928821783763293158442708693152561 / 500000000000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (11019205542740993034487599793462269106206130200737321726715235329 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (6107614617220149997627182073866577015902288717924594478693546274955947046179209 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (111819520321069019028894224398696216955416971511700084897872338223065736477075656596763868270067 / 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (6312932203302299383672026761536496195776626515060550711782129171991301484726898261146591200605648173169588913763 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (20253313764651163 / 10000000000000000 : ℝ)) ^ 2 + (1453247482076384762079686813520825578831369019951998603677395695981521672117246520169091435578879580623073037069049 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) + ((72691372860990201981027307949441494018887568698959158838432068837925150000887104866444766488114355080572830864861 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (20253313764651163 / 10000000000000000 : ℝ)) := by
      ring
    rw [hcert]
    have hQ : 0 ≤ (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u ^ 5 +
      (181356421814672928821783763293158442708693152561 / 500000000000000000000000000000000000000000000000 : ℝ) * u ^ 4 +
      (11019205542740993034487599793462269106206130200737321726715235329 / 10000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 3 +
      (6107614617220149997627182073866577015902288717924594478693546274955947046179209 / 25000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u ^ 2 +
      (111819520321069019028894224398696216955416971511700084897872338223065736477075656596763868270067 / 200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * u +
      (6312932203302299383672026761536496195776626515060550711782129171991301484726898261146591200605648173169588913763 / 5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by positivity
    have hsq : 0 ≤ (u - (20253313764651163 / 10000000000000000 : ℝ)) ^ 2 := sq_nonneg _
    have hprod := mul_nonneg hQ hsq
    have ha : 0 ≤ (72691372860990201981027307949441494018887568698959158838432068837925150000887104866444766488114355080572830864861 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    have hd : 0 ≤ u - (20253313764651163 / 10000000000000000 : ℝ) := by linarith
    have hR : 0 ≤ (1453247482076384762079686813520825578831369019951998603677395695981521672117246520169091435578879580623073037069049 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
    have hrem : 0 ≤ ((72691372860990201981027307949441494018887568698959158838432068837925150000887104866444766488114355080572830864861 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (u - (20253313764651163 / 10000000000000000 : ℝ)) := mul_nonneg ha hd
    linarith

lemma deriv_poly_nonneg_k1_p34Exact {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ (8954407358819514018505716173347 / 50000000000000000000000000000000 : ℝ) * u ^ 4 +
      (-273136777923541457944482851479959 / 100000000000000000000000000000000 : ℝ) * u +
      (408954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) := by
  have hcert : (8954407358819514018505716173347 / 50000000000000000000000000000000 : ℝ) * u ^ 4 +
      (-273136777923541457944482851479959 / 100000000000000000000000000000000 : ℝ) * u +
      (408954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) =
      ((8954407358819514018505716173347 / 50000000000000000000000000000000 : ℝ) * u ^ 2 +
      (8954407358819514018505716173347 / 15625000000000000000000000000000 : ℝ) * u +
      (26863222076458542055517148520041 / 19531250000000000000000000000000 : ℝ)) * (u - (8 / 5 : ℝ)) ^ 2 + ((2535155301282047176739057011034437 / 12500000000000000000000000000000000 : ℝ)) * u + (35532989348913819742769591932166003 / 62500000000000000000000000000000000 : ℝ) := by
    ring
  rw [hcert]
  positivity

lemma cleared_poly_nonneg_k1_p34Exact {u X : ℝ} (hu : 1 ≤ u)
    (hX : u ^ 3 + 1 ≤ X) :
    0 ≤ (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u * X ^ 2 +
      ((((-291045592641180485981494283826653 / 100000000000000000000000000000000 : ℝ) * u + (408954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ)) * X) + (108954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ)) := by
  let v : ℝ := X - (u ^ 3 + 1)
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hK := boundary_poly_nonneg_k1_p34Exact hu
  have hD := deriv_poly_nonneg_k1_p34Exact hu0
  have hprod : 0 ≤ ((8954407358819514018505716173347 / 50000000000000000000000000000000 : ℝ) * u ^ 4 +
      (-273136777923541457944482851479959 / 100000000000000000000000000000000 : ℝ) * u +
      (408954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ)) * v := mul_nonneg hD hv
  have hsq : 0 ≤ (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u * v ^ 2 := by positivity
  have hid : (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u * X ^ 2 +
      ((((-291045592641180485981494283826653 / 100000000000000000000000000000000 : ℝ) * u + (408954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ)) * X) + (108954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ)) =
      ((8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u ^ 7 +
      (-273136777923541457944482851479959 / 100000000000000000000000000000000 : ℝ) * u ^ 4 +
      (408954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u ^ 3 +
      (-141045592641180485981494283826653 / 50000000000000000000000000000000 : ℝ) * u +
      (258954407358819514018505716173347 / 50000000000000000000000000000000 : ℝ)) + ((8954407358819514018505716173347 / 50000000000000000000000000000000 : ℝ) * u ^ 4 +
      (-273136777923541457944482851479959 / 100000000000000000000000000000000 : ℝ) * u +
      (408954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ)) * v + (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) * u * v ^ 2 := by
    dsimp [v]
    ring
  rw [hid]
  linarith

lemma normalized_neg_four_two_max_le_p34Exact {u X Y : ℝ}
    (hu : 1 ≤ u) (hY0 : 0 ≤ Y) (hX : u ^ 3 + 1 ≤ X) (hY : Y ≤ u * X) :
    3 / (1 + X) - 4 / (1 + Y) ≤ (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) := by
  have hu0 : 0 ≤ u := by linarith
  have huX : 0 ≤ u * X := mul_nonneg hu0 (by nlinarith [pow_nonneg hu0 3])
  have hX0 : 0 ≤ X := by nlinarith [pow_nonneg hu0 3]
  have hdenX : 0 < 1 + X := by linarith
  have hdenY : 0 < 1 + Y := by linarith
  have hdenu : 0 < 1 + u * X := by linarith
  have hcompare : 4 / (1 + u * X) ≤ 4 / (1 + Y) :=
    div_le_div_of_nonneg_left (by norm_num) hdenY (by linarith)
  have hle : 3 / (1 + X) - 4 / (1 + Y) ≤
      3 / (1 + X) - 4 / (1 + u * X) := by linarith
  refine hle.trans ?_
  have hg : 3 / (1 + X) - 4 / (1 + u * X) =
      ((3 * u - 4) * X - 1) / ((1 + X) * (1 + u * X)) := by
    field_simp [hdenX.ne', hdenu.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos hdenX hdenu)]
  have hpoly := cleared_poly_nonneg_k1_p34Exact hu hX
  nlinarith [hpoly]

lemma sum_neg_menuCoeff_four_le_ordered_three_p34Exact {t : Finset A}
    (ht : t.Nonempty) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {f : A → ℝ}
    (hf : ∀ a ∈ t, f a = menuCoeff t 4 q a) {n p : Finset A}
    (hn_card : n.card = 3) (hn_mem : ∀ a ∈ n, a ∈ t ∧ f a < 0)
    (hp_mem : ∀ a ∈ p, a ∈ t ∧ 0 ≤ f a) {x y z b c : A}
    (hx : x ∈ n) (hy : y ∈ n) (hz : z ∈ n) (hb : b ∈ p) (hc : c ∈ p)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hbc : b ≠ c)
    (hxyq : q x ≤ q y) (hyzq : q y ≤ q z) :
    (∑ a ∈ n, -f a) ≤ (24878836926119044820665075434947 / 100000000000000000000000000000000 : ℝ) := by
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
    apply SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
      ht hq hu'.1 hb_t
    · rw [← hf u hu'.1]
      exact hu'.2
    · rw [← hf b hb_t]
      exact hb0
  have hcq : ∀ u ∈ n, q c ≤ q u := by
    intro u hu
    have hu' := hn_mem u hu
    apply SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.le_of_menuCoeff_four_neg_of_nonneg
      ht hq hu'.1 hc_t
    · rw [← hf u hu'.1]
      exact hu'.2
    · rw [← hf c hc_t]
      exact hc0
  have hx_bound_menu : -menuCoeff t 4 q x ≤ (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hx_t
      (r := ({b, c} : Finset A)) (k := 1) (C := (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_two_max_le_p34Exact hu hY0 hX hY
  have hcard_bcx : ({b, c, x} : Finset A).card = 3 :=
    Finset.card_triple_eq_three_iff.2 ⟨hbc, hbx, hcx⟩
  have hy_bound_menu : -menuCoeff t 4 q y ≤ (82548602777328034184569031813 / 1000000000000000000000000000000 : ℝ) := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hy_t
      (r := ({b, c, x} : Finset A)) (k := 2) (C := (82548602777328034184569031813 / 1000000000000000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_three_max_le_p32 hu hY0 hX hY
  have hcard_bcxy : ({b, c, x, y} : Finset A).card = 4 := by
    simp [hbc, hbx, hby, hcx, hcy, hxy]
  have hxzq : q x ≤ q z := hxyq.trans hyzq
  have hz_bound_menu : -menuCoeff t 4 q z ≤ (76695692895667273837024560803 / 1000000000000000000000000000000 : ℝ) := by
    refine neg_menuCoeff_four_le_of_smaller_card ht hq hz_t
      (r := ({b, c, x, y} : Finset A)) (k := 3) (C := (76695692895667273837024560803 / 1000000000000000000000000000000 : ℝ)) ?_ ?_ ?_ ?_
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
      exact normalized_neg_four_four_max_le_p32 hu hY0 hX hY
  have hx_bound : -f x ≤ (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) := by rwa [hf x hx_t]
  have hy_bound : -f y ≤ (82548602777328034184569031813 / 1000000000000000000000000000000 : ℝ) := by rwa [hf y hy_t]
  have hz_bound : -f z ≤ (76695692895667273837024560803 / 1000000000000000000000000000000 : ℝ) := by rwa [hf z hz_t]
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
  have hconst : (8954407358819514018505716173347 / 100000000000000000000000000000000 : ℝ) + (82548602777328034184569031813 / 1000000000000000000000000000000 : ℝ) + (76695692895667273837024560803 / 1000000000000000000000000000000 : ℝ) = (24878836926119044820665075434947 / 100000000000000000000000000000000 : ℝ) := by
    norm_num
  linarith

/-- The tightened five-action exponent-four absolute-coefficient cap. -/
lemma sum_abs_menuCoeff_four_le_p34Exact {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 4 q a|) ≤ (74878836926119044820665075434947 / 50000000000000000000000000000000 : ℝ) := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 4 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ (74878836926119044820665075434947 / 50000000000000000000000000000000 : ℝ)
  have hf : ∀ a ∈ t, f a = menuCoeff t 4 q a := by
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
  by_cases hn2 : n.card ≤ 2
  · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (3 / 28) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (3 / 28 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := hn_mem b hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.FiveFourMaxRatioM9.neg_menuCoeff_four_le_three_twentyEighth_any
            ht hq hb'.1
        _ = (n.card : ℝ) * (3 / 28) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hmul : (n.card : ℝ) * (3 / 28 : ℝ) ≤ 2 * (3 / 28 : ℝ) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (2 * (3 / 28 : ℝ)) ≤ (74878836926119044820665075434947 / 50000000000000000000000000000000 : ℝ) := by norm_num
    linarith
  · have hn3 : 3 ≤ n.card := by omega
    have hp_cases : p.card = 1 ∨ 2 ≤ p.card := by omega
    rcases hp_cases with hp1 | hp2
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.1 hp1
      have hap : a ∈ p := by rw [ha_eq]; simp
      have hat : a ∈ t := (hp_mem a hap).1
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
      have hfa : f a ≤ 311 / 250 := by
        dsimp [f]
        exact menuCoeff_four_le_311_250 ht hcard hq hat
      linarith
    · have hn3card : n.card = 3 := by omega
      have hp2card : p.card = 2 := by omega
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
          (∑ a ∈ n, -f a) ≤ (24878836926119044820665075434947 / 100000000000000000000000000000000 : ℝ) := by
        exact sum_neg_menuCoeff_four_le_ordered_three_p34Exact
          ht hq hf hn3card hn_mem hp_mem hu hv hw hb hc huv huw hvw hbc huvq hvwq
      have hneg_sum : (∑ a ∈ n, -f a) ≤ (24878836926119044820665075434947 / 100000000000000000000000000000000 : ℝ) := by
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
      have hcap : 1 + 2 * ((24878836926119044820665075434947 / 100000000000000000000000000000000 : ℝ)) = (74878836926119044820665075434947 / 50000000000000000000000000000000 : ℝ) := by norm_num
      linarith

/-- The finite five-action menu bound at the tightened precision. -/
lemma menuMeanBound_fin_five_four_p34Exact :
    MenuMeanBound (Fin 5) 5 4 (74878836926119044820665075434947 / 50000000000000000000000000000000 : ℝ) := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_p34Exact ht hcard hq

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_five_four_p34Exact :
    UniversalMenuBound 5 4 (74878836926119044820665075434947 / 50000000000000000000000000000000 : ℝ) := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_four_le_p34Exact ht hcard hq

/-- Upper bound for the five-action exponent-four sharp constant. -/
lemma sharpMenuConstant_five_four_le_p34Exact :
    sharpMenuConstant 5 4 ≤ (74878836926119044820665075434947 / 50000000000000000000000000000000 : ℝ) :=
  sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_five_four_p34Exact

/-- The new cap is strictly below the audited precision-33 cap. -/
lemma sharpMenuConstant_five_four_lt_precision33 :
    sharpMenuConstant 5 4 < (7487883692611904482066507543497 / 5000000000000000000000000000000 : ℝ) := by
  apply lt_of_le_of_lt sharpMenuConstant_five_four_le_p34Exact
  norm_num

/-- Exact rational improvement over the audited precision-33 cap. -/
lemma cap_precision33_improvement_p34Exact :
    (7487883692611904482066507543497 / 5000000000000000000000000000000 : ℝ) -
      (74878836926119044820665075434947 / 50000000000000000000000000000000 : ℝ) =
        (23 / 50000000000000000000000000000000 : ℝ) := by
  norm_num

/-- A decimal-endpoint bracket for the tightened cap. -/
theorem sharpMenuConstant_five_four_bracket_explicit_p34Exact :
    (1486166 / 1000000 : ℝ) ≤ sharpMenuConstant 5 4 ∧
      sharpMenuConstant 5 4 ≤ (74878836926119044820665075434947 / 50000000000000000000000000000000 : ℝ) := by
  constructor
  · apply le_trans ?_ (SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue_le_sharpMenuConstant
      (K := 5) (by norm_num))
    norm_num [SafeAgents.Rough.Cap4.FiveFourSymmetricTight.tightWitnessValue]
  · exact sharpMenuConstant_five_four_le_p34Exact

lemma sharpMenuConstant_five_four_bracket_explicit_width_p34Exact :
    (74878836926119044820665075434947 / 50000000000000000000000000000000 : ℝ) - 1486166 / 1000000 =
      (570536926119044820665075434947 / 50000000000000000000000000000000 : ℝ) := by
  norm_num

end SafeAgents.Rough.Cap4.FiveFourTightenM9Precision34Exact
