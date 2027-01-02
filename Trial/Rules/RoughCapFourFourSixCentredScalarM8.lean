import Trial.Rules.RoughCapFourFourSixExactScalarM8

/-!
# A centred exact-scalar tightening of the four-action exponent-six cap

The scalar parameter is chosen as `a = 5 / (6 * z₀ ^ 5)` at the rational point
`z₀ = 3710536259 / 2483990077`.  Thus the cleared polynomial has zero derivative
at `z₀`; division by `(z - z₀)^2` leaves a positive constant remainder.  All
coefficients of the quartic quotient are positive on `z ≥ 6 / 5`.

The resulting absolute-coefficient cap is strictly below the committed
`FourFourSixExactScalarM8` cap.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixCentredScalarM8

open scoped Real
open Finset Set
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.FourFourSixGlobalMajorant.M8
open SafeAgents.Rough.Cap4.FourFourSixTightenM6

set_option maxHeartbeats 4000000

/-- The improved two-negative joint ratio cap. -/
noncomputable def twoNegCapCentredM8 : ℝ := 472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897

/-- The resulting absolute-coefficient cap, strictly below
`1448171906149957 / 1000000000000000`. -/
noncomputable def absCapCentredM8 : ℝ := 3055798912369637735868320578076800402671219437467 / 2110107853489331409116070202397253891198472095897

variable {A : Type} [DecidableEq A]

/-- Exact square-plus-positive-constant certificate for the further improved
two-negative joint scalar polynomial with constant
`472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897`. -/
lemma two_neg_keyPoly_nonneg_centredM8 {z : ℝ} (hz : 6 / 5 ≤ z) :
    0 ≤ (472845529440153163376125187839773255736373670785 / 4220215706978662818232140404794507782396944191794) * z ^ 6 - 5 * z + 6 +
      472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897 := by
  let y : ℝ := z - 6 / 5
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hcert : (472845529440153163376125187839773255736373670785 / 4220215706978662818232140404794507782396944191794) * z ^ 6 - 5 * z + 6 +
      472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897 =
      (472845529440153163376125187839773255736373670785 / 4220215706978662818232140404794507782396944191794 * y ^ 4 +
        1841156762919429592740742196262679896115470477979 / 2110107853489331409116070202397253891198472095897 * y ^ 3 +
        20560397158533188959754280225087208757401804980769 / 7033692844964438030386900674657512970661573652990 * y ^ 2 +
        290900344203295442808669982642184787813316626560684 / 52752696337233285227901755059931347279961802397425 * y +
        3414553084886295021050158174663350027388309788065237 / 527526963372332852279017550599313472799618023974250) *
        (y - 3648740833 / 12419950385) ^ 2 +
      135003792872926096263849431358765886231 / 3494324646311512697072497149326773518524428215846360276046 := by
    dsimp [y]
    ring
  rw [hcert]
  positivity

/-- The one-variable term bound underlying the improved two-negative
estimate. -/
lemma two_neg_term_le_centredM8 {z : ℝ} (hz : 6 / 5 ≤ z) :
    (5 * z - 6) / z ^ 6 ≤ 472845529440153163376125187839773255736373670785 / 4220215706978662818232140404794507782396944191794 + (472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897) / z ^ 6 := by
  have hz0 : 0 < z := by linarith
  have hz6 : 0 < z ^ 6 := by positivity
  have hp := two_neg_keyPoly_nonneg_centredM8 hz
  have hEq : 472845529440153163376125187839773255736373670785 / 4220215706978662818232140404794507782396944191794 + (472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897) / z ^ 6 - (5 * z - 6) / z ^ 6 =
      ((472845529440153163376125187839773255736373670785 / 4220215706978662818232140404794507782396944191794) * z ^ 6 - 5 * z + 6 + 472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897) / z ^ 6 := by
    field_simp [hz6.ne']
    ring
  have hnonneg : 0 ≤ 472845529440153163376125187839773255736373670785 / 4220215706978662818232140404794507782396944191794 + (472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897) / z ^ 6 - (5 * z - 6) / z ^ 6 := by
    rw [hEq]
    exact div_nonneg hp hz6.le
  linarith

/-- The improved two-negative ratio is at most `472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897`. -/
lemma two_neg_ratio_le_centredM8 {x y : ℝ} (hx : 6 / 5 ≤ x) (hy : 6 / 5 ≤ y) :
    ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
        (1 + 1 / x ^ 6 + 1 / y ^ 6) ≤ 472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx6 : 0 < x ^ 6 := by positivity
  have hy6 : 0 < y ^ 6 := by positivity
  have hD : 0 < 1 + 1 / x ^ 6 + 1 / y ^ 6 := by positivity
  rw [div_le_iff₀ hD]
  have h1 := two_neg_term_le_centredM8 hx
  have h2 := two_neg_term_le_centredM8 hy
  have hR : (472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897) * (1 + 1 / x ^ 6 + 1 / y ^ 6) =
      472845529440153163376125187839773255736373670785 / 4220215706978662818232140404794507782396944191794 + (472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897) / x ^ 6 +
        (472845529440153163376125187839773255736373670785 / 4220215706978662818232140404794507782396944191794 + (472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897) / y ^ 6) := by ring
  linarith

lemma neg_sum_two_menuCoeff_six_le_centredM8 {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a b : A} (ha : a ∈ t) (hb : b ∈ t)
    (hab : a ≠ b) (hfa : menuCoeff t 6 q a < 0)
    (hfb : menuCoeff t 6 q b < 0) :
    -menuCoeff t 6 q a - menuCoeff t 6 q b ≤ 472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897 := by
  let x : ℝ := q a / q a₀
  let y : ℝ := q b / q a₀
  obtain ⟨hxa, hbounda⟩ :=
    neg_menuCoeff_six_le_ratio_bound_m6 ht hq ha₀ hmin ha hfa
  obtain ⟨hyb, hboundb⟩ :=
    neg_menuCoeff_six_le_ratio_bound_m6 ht hq ha₀ hmin hb hfb
  have hq0 : 0 < q a₀ := hq a₀ ha₀
  have hxpos : 0 < x := by dsimp [x]; exact div_pos (hq a ha) hq0
  have hypos : 0 < y := by dsimp [y]; exact div_pos (hq b hb) hq0
  have ha_ne : a ≠ a₀ := by
    intro h
    subst a
    rw [div_self hq0.ne'] at hxa
    norm_num at hxa
  have hb_ne : b ≠ a₀ := by
    intro h
    subst b
    rw [div_self hq0.ne'] at hyb
    norm_num at hyb
  have ha0_ne : a₀ ≠ a := Ne.symm ha_ne
  have hb0_ne : a₀ ≠ b := Ne.symm hb_ne
  let Z₆ : ℝ := ∑ c ∈ t, q c ^ (-6 : ℝ)
  have hZ₆pos : 0 < Z₆ := by
    dsimp [Z₆]
    exact sum_pos (fun c hc => Real.rpow_pos_of_pos (hq c hc) _) ht
  let M : ℝ := q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) + q b ^ (-6 : ℝ)
  have hMpos : 0 < M := by
    dsimp [M]
    have h1 : 0 < q a₀ ^ (-6 : ℝ) := Real.rpow_pos_of_pos hq0 _
    have h2 : 0 < q a ^ (-6 : ℝ) := Real.rpow_pos_of_pos (hq a ha) _
    have h3 : 0 < q b ^ (-6 : ℝ) := Real.rpow_pos_of_pos (hq b hb) _
    positivity
  have hMle : M ≤ Z₆ := by
    have hsubset : ({a₀, a, b} : Finset A) ⊆ t := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact ha₀
      · exact ha
      · exact hb
    have h := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun c hc _ => (Real.rpow_pos_of_pos (hq c hc) (-6 : ℝ)).le)
    have hval : (∑ c ∈ ({a₀, a, b} : Finset A), q c ^ (-6 : ℝ)) =
        q a₀ ^ (-6 : ℝ) + q a ^ (-6 : ℝ) + q b ^ (-6 : ℝ) := by
      rw [Finset.sum_insert (by simp [ha0_ne, hb0_ne]),
        Finset.sum_insert (by simp [hab]), Finset.sum_singleton]
      ring
    rw [hval] at h
    exact h
  have hwa : q a ^ (-6 : ℝ) / Z₆ ≤ q a ^ (-6 : ℝ) / M :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (hq a ha).le (-6 : ℝ)) hMpos hMle
  have hwb : q b ^ (-6 : ℝ) / Z₆ ≤ q b ^ (-6 : ℝ) / M :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg (hq b hb).le (-6 : ℝ)) hMpos hMle
  have hstep1 : -menuCoeff t 6 q a - menuCoeff t 6 q b ≤
      (q a ^ (-6 : ℝ) / Z₆) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / Z₆) * (5 * y - 6) := by
    have hadd := add_le_add hbounda hboundb
    dsimp [x, y]
    linarith
  have hstep2 : (q a ^ (-6 : ℝ) / Z₆) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / Z₆) * (5 * y - 6) ≤
      (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / M) * (5 * y - 6) := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right hwa (by linarith)
    · exact mul_le_mul_of_nonneg_right hwb (by linarith)
  have hqd_a : q a = q a₀ * x := by
    dsimp [x]
    field_simp [hq0.ne']
  have hqd_b : q b = q a₀ * y := by
    dsimp [y]
    field_simp [hq0.ne']
  have hqa : q a ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * x ^ (-6 : ℝ) := by
    rw [hqd_a, Real.mul_rpow hq0.le hxpos.le]
  have hqb : q b ^ (-6 : ℝ) = q a₀ ^ (-6 : ℝ) * y ^ (-6 : ℝ) := by
    rw [hqd_b, Real.mul_rpow hq0.le hypos.le]
  have hMform : M = q a₀ ^ (-6 : ℝ) * (1 + x ^ (-6 : ℝ) + y ^ (-6 : ℝ)) := by
    dsimp [M]
    rw [hqa, hqb]
    ring
  have hxneg : x ^ (-6 : ℝ) = (x ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hxpos.le,
      Real.rpow_natCast]
  have hyneg : y ^ (-6 : ℝ) = (y ^ (6 : ℕ))⁻¹ := by
    rw [show (-6 : ℝ) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg hypos.le,
      Real.rpow_natCast]
  have hfinal : (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
        (q b ^ (-6 : ℝ) / M) * (5 * y - 6) ≤ 472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897 := by
    have hExpr : (q a ^ (-6 : ℝ) / M) * (5 * x - 6) +
          (q b ^ (-6 : ℝ) / M) * (5 * y - 6) =
        ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
          (1 + 1 / x ^ 6 + 1 / y ^ 6) := by
      rw [hMform, hqa, hqb, hxneg, hyneg]
      have hq0pow : q a₀ ^ (-6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
      have hx6 : (x ^ (6 : ℕ)) ≠ 0 := (pow_ne_zero 6 hxpos.ne')
      have hy6 : (y ^ (6 : ℕ)) ≠ 0 := (pow_ne_zero 6 hypos.ne')
      field_simp [hq0pow, hx6, hy6]
    rw [hExpr]
    exact two_neg_ratio_le_centredM8 hxa hyb
  linarith

/-- The sharpened ordered sign-case estimate for the absolute coefficient sum
on at most four actions. -/
lemma sum_abs_menuCoeff_six_le_absCapCentredM8 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ absCapCentredM8 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 6 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ absCapCentredM8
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
    have hfa : f a ≤ positiveCapTightM6 := by
      dsimp [f]
      exact menuCoeff_six_le_positiveCap_m6 ht hcard hq hat
    have hcap : 2 * positiveCapTightM6 - 1 ≤ absCapCentredM8 := by
      norm_num [positiveCapTightM6, absCapCentredM8]
    linarith
  · have hp2 : 2 ≤ p.card := by omega
    have hn_le : n.card ≤ 2 := by omega
    obtain ⟨am, ham, hmin⟩ := Finset.exists_min_image t q ht
    by_cases hn2 : n.card = 2
    · obtain ⟨a, b, hab, hn_eq⟩ := Finset.card_eq_two.mp hn2
      have ha_n : a ∈ n := by rw [hn_eq]; simp
      have hb_n : b ∈ n := by rw [hn_eq]; simp
      have ha_f : f a < 0 := (Finset.mem_filter.1 ha_n).2
      have hb_f : f b < 0 := (Finset.mem_filter.1 hb_n).2
      have ha_t : a ∈ t := (Finset.mem_filter.1 ha_n).1
      have hb_t : b ∈ t := (Finset.mem_filter.1 hb_n).1
      have hsum_n : (∑ c ∈ n, -f c) = -f a - f b := by
        rw [hn_eq, Finset.sum_pair hab]
        ring
      have hneg_two : (∑ c ∈ n, -f c) ≤ 472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897 := by
        rw [hsum_n]
        dsimp [f]
        exact neg_sum_two_menuCoeff_six_le_centredM8 ht hq ham hmin ha_t hb_t hab ha_f hb_f
      rw [habs]
      have hcap : 1 + 2 * (472845529440153163376125187839773255736373670785 / 2110107853489331409116070202397253891198472095897) ≤ absCapCentredM8 := by
        norm_num [absCapCentredM8]
      linarith
    · have hn_le1 : n.card ≤ 1 := by omega
      have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * negativeCapTightM6 := by
        calc
          (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, negativeCapTightM6 := by
            apply sum_le_sum
            intro b hb
            have hb' := Finset.mem_filter.1 hb
            dsimp [f]
            exact neg_menuCoeff_six_le_negativeCap_m6 ht hq ham hmin hb'.1
          _ = (n.card : ℝ) * negativeCapTightM6 := by simp [nsmul_eq_mul]
      have hncardR : (n.card : ℝ) ≤ 1 := by exact_mod_cast hn_le1
      have hB : 0 ≤ negativeCapTightM6 := by norm_num [negativeCapTightM6]
      have hmul : (n.card : ℝ) * negativeCapTightM6 ≤ 1 * negativeCapTightM6 :=
        mul_le_mul_of_nonneg_right hncardR hB
      rw [habs]
      have hcap : 1 + 2 * (1 * negativeCapTightM6) ≤ absCapCentredM8 := by
        norm_num [negativeCapTightM6, absCapCentredM8]
      linarith



/-- The tightened cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_six_absCapCentredM8 :
    MenuMeanBound (Fin 4) 4 6 absCapCentredM8 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCapCentredM8 ht hcard hq

/-- Explicit-fraction form of the further tightened canonical finite menu cap. -/
lemma menuMeanBound_fin_four_six_centredM8 :
    MenuMeanBound (Fin 4) 4 6 (3055798912369637735868320578076800402671219437467 / 2110107853489331409116070202397253891198472095897) := by
  change MenuMeanBound (Fin 4) 4 6 absCapCentredM8
  exact menuMeanBound_fin_four_six_absCapCentredM8

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_four_six_absCapCentredM8 :
    UniversalMenuBound 4 6 absCapCentredM8 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCapCentredM8 ht hcard hq

/-- Upper bound for the four-action exponent-six sharp constant. -/
lemma sharpMenuConstant_four_six_le_absCapCentredM8 :
    sharpMenuConstant 4 6 ≤ absCapCentredM8 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_six_absCapCentredM8

/- The new cap is strictly below the latest committed `ExactScalarM8` cap. -/
lemma absCapCentredM8_lt_absCapExactM8 :
    absCapCentredM8 <
      SafeAgents.Rough.Cap4.FourFourSixExactScalarM8.absCapExactM8 := by
  norm_num [absCapCentredM8,
    SafeAgents.Rough.Cap4.FourFourSixExactScalarM8.absCapExactM8]

/-- Exact decrease from the latest committed `ExactScalarM8` cap. -/
lemma previous_sub_absCapCentredM8 :
    SafeAgents.Rough.Cap4.FourFourSixExactScalarM8.absCapExactM8 -
      absCapCentredM8 =
        647144880396691524009525880213365219576707922227 /
          5275269633723328522790175505993134727996180239742500000000000000 := by
  norm_num [absCapCentredM8,
    SafeAgents.Rough.Cap4.FourFourSixExactScalarM8.absCapExactM8]

/-- The sharp constant itself is strictly below the previous explicit cap. -/
lemma sharpMenuConstant_four_six_lt_absCapExactM8_centredM8 :
    sharpMenuConstant 4 6 <
      SafeAgents.Rough.Cap4.FourFourSixExactScalarM8.absCapExactM8 :=
  sharpMenuConstant_four_six_le_absCapCentredM8.trans_lt
    absCapCentredM8_lt_absCapExactM8

/-- A sharp-constant bracket using the committed symmetric witness and the
centred exact-scalar upper cap. -/
theorem sharpMenuConstant_four_six_bracket_centredM8 :
    SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue ≤
      sharpMenuConstant 4 6 ∧ sharpMenuConstant 4 6 ≤ absCapCentredM8 := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num)
  · exact sharpMenuConstant_four_six_le_absCapCentredM8

/-- Explicit-fraction upper endpoint for the centred bracket. -/
theorem sharpMenuConstant_four_six_bracket_3055798912369637735868320578076800402671219437467_2110107853489331409116070202397253891198472095897 :
    SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue ≤
      sharpMenuConstant 4 6 ∧
      sharpMenuConstant 4 6 ≤
        (3055798912369637735868320578076800402671219437467 /
          2110107853489331409116070202397253891198472095897 : ℝ) := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num)
  · change sharpMenuConstant 4 6 ≤ absCapCentredM8
    exact sharpMenuConstant_four_six_le_absCapCentredM8

/-- A short exact rational lower endpoint, below the imported high-precision witness. -/
lemma shortWitnessLower_le_sharpMenuConstant_centredM8 :
    (7092442201565119 / 5000000000000000 : ℝ) ≤ sharpMenuConstant 4 6 := by
  have hshort : (7092442201565119 / 5000000000000000 : ℝ) ≤
      SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue := by
    norm_num [SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue]
  exact hshort.trans
    (SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num))

/-- The improved sharp-constant bracket with short explicit rational endpoints. -/
theorem sharpMenuConstant_four_six_bracket_rational_centredM8 :
    (7092442201565119 / 5000000000000000 : ℝ) ≤ sharpMenuConstant 4 6 ∧
      sharpMenuConstant 4 6 ≤
        (3055798912369637735868320578076800402671219437467 /
          2110107853489331409116070202397253891198472095897 : ℝ) := by
  constructor
  · exact shortWitnessLower_le_sharpMenuConstant_centredM8
  · exact sharpMenuConstant_four_six_le_absCapCentredM8

/-- The exact width of the short rational bracket. -/
lemma sharpMenuConstant_four_six_bracket_width_centredM8 :
    (3055798912369637735868320578076800402671219437467 /
          2110107853489331409116070202397253891198472095897 : ℝ) -
      7092442201565119 / 5000000000000000 =
        313176571906467449995953003034842672200057505934008898341783257 /
          10550539267446657045580351011986269455992360479485000000000000000 := by
  norm_num

end SafeAgents.Rough.Cap4.FourFourSixCentredScalarM8
