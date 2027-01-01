import Trial.Rules.RoughCapFourFourSixJointRefineM6

/-!
# A strictly sharper two-negative joint bound for the four-action exponent-six cap

The two-negative scalar cap is improved from `2240859531 / 10000000000` to
`8963438123 / 40000000000`.  The cleared polynomial is certified by a
positive-coefficient quartic times a square plus a nonnegative linear remainder.
Consequently the absolute coefficient cap improves strictly from
`7240859531 / 5000000000` to `28963438123 / 20000000000`, a decrease of
exactly `1 / 20000000000`.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixJointRefineNext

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
noncomputable def twoNegCapRefineNext : ℝ := 8963438123 / 40000000000

/-- The resulting absolute-coefficient cap, strictly below `7241 / 5000`. -/
noncomputable def absCapRefineNext : ℝ := 28963438123 / 20000000000

variable {A : Type} [DecidableEq A]

/-- Exact square-plus-nonnegative-linear certificate for the improved
two-negative joint scalar polynomial with constant `8963438123 / 40000000000`. -/
lemma two_neg_keyPoly_nonneg_jointRefineNext {z : ℝ} (hz : 6 / 5 ≤ z) :
    0 ≤ (8963438123 / 80000000000) * z ^ 6 - 5 * z + 6 + 8963438123 / 40000000000 := by
  let y : ℝ := z - 6 / 5
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hcert : (8963438123 / 80000000000) * z ^ 6 - 5 * z + 6 + 8963438123 / 40000000000 =
      (8963438123 / 80000000000 * y ^ 4 + 3490166173022900894439277 / 4000000000000000000000000 * y ^ 3 +
        2338503839928663987151930660803959409969 / 800000000000000000000000000000000000000 * y ^ 2 +
        110288331934230393855515836176802371156510542849834077 / 20000000000000000000000000000000000000000000000000000 * y +
        10356408894994286750156967974283561293848773088277864807460940648523 / 1600000000000000000000000000000000000000000000000000000000000000000) *
        (y - 29378062873799 / 100000000000000) ^ 2 +
      ((163295244867540065291732421563668645887535109134430229230140494246631 / 400000000000000000000000000000000000000000000000000000000000000000000000000000000 * y +
        373929302036655357121791145856651615016230682671992355323364094054480486222026277 / 16000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) := by
    dsimp [y]
    ring
  rw [hcert]
  positivity

/-- The one-variable term bound underlying the improved two-negative
estimate. -/
lemma two_neg_term_le_jointRefineNext {z : ℝ} (hz : 6 / 5 ≤ z) :
    (5 * z - 6) / z ^ 6 ≤ 8963438123 / 80000000000 + (8963438123 / 40000000000) / z ^ 6 := by
  have hz0 : 0 < z := by linarith
  have hz6 : 0 < z ^ 6 := by positivity
  have hp := two_neg_keyPoly_nonneg_jointRefineNext hz
  have hEq : 8963438123 / 80000000000 + (8963438123 / 40000000000) / z ^ 6 - (5 * z - 6) / z ^ 6 =
      ((8963438123 / 80000000000) * z ^ 6 - 5 * z + 6 + 8963438123 / 40000000000) / z ^ 6 := by
    field_simp [hz6.ne']
    ring
  have hnonneg : 0 ≤ 8963438123 / 80000000000 + (8963438123 / 40000000000) / z ^ 6 - (5 * z - 6) / z ^ 6 := by
    rw [hEq]
    exact div_nonneg hp hz6.le
  linarith

/-- The improved two-negative ratio is at most `8963438123 / 40000000000`. -/
lemma two_neg_ratio_le_jointRefineNext {x y : ℝ} (hx : 6 / 5 ≤ x) (hy : 6 / 5 ≤ y) :
    ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
        (1 + 1 / x ^ 6 + 1 / y ^ 6) ≤ 8963438123 / 40000000000 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx6 : 0 < x ^ 6 := by positivity
  have hy6 : 0 < y ^ 6 := by positivity
  have hD : 0 < 1 + 1 / x ^ 6 + 1 / y ^ 6 := by positivity
  rw [div_le_iff₀ hD]
  have h1 := two_neg_term_le_jointRefineNext hx
  have h2 := two_neg_term_le_jointRefineNext hy
  have hR : (8963438123 / 40000000000) * (1 + 1 / x ^ 6 + 1 / y ^ 6) =
      8963438123 / 80000000000 + (8963438123 / 40000000000) / x ^ 6 +
        (8963438123 / 80000000000 + (8963438123 / 40000000000) / y ^ 6) := by ring
  linarith

lemma neg_sum_two_menuCoeff_six_le_jointRefineNext {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a b : A} (ha : a ∈ t) (hb : b ∈ t)
    (hab : a ≠ b) (hfa : menuCoeff t 6 q a < 0)
    (hfb : menuCoeff t 6 q b < 0) :
    -menuCoeff t 6 q a - menuCoeff t 6 q b ≤ 8963438123 / 40000000000 := by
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
        (q b ^ (-6 : ℝ) / M) * (5 * y - 6) ≤ 8963438123 / 40000000000 := by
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
    exact two_neg_ratio_le_jointRefineNext hxa hyb
  linarith

/-- The sharpened ordered sign-case estimate for the absolute coefficient sum
on at most four actions. -/
lemma sum_abs_menuCoeff_six_le_absCapRefineNext {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ absCapRefineNext := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 6 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ absCapRefineNext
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
    have hcap : 2 * positiveCapTightM6 - 1 ≤ absCapRefineNext := by
      norm_num [positiveCapTightM6, absCapRefineNext]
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
      have hneg_two : (∑ c ∈ n, -f c) ≤ 8963438123 / 40000000000 := by
        rw [hsum_n]
        dsimp [f]
        exact neg_sum_two_menuCoeff_six_le_jointRefineNext ht hq ham hmin ha_t hb_t hab ha_f hb_f
      rw [habs]
      have hcap : 1 + 2 * (8963438123 / 40000000000) ≤ absCapRefineNext := by
        norm_num [absCapRefineNext]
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
      have hcap : 1 + 2 * (1 * negativeCapTightM6) ≤ absCapRefineNext := by
        norm_num [negativeCapTightM6, absCapRefineNext]
      linarith


/-- The tightened cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_six_absCapRefineNext :
    MenuMeanBound (Fin 4) 4 6 absCapRefineNext := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCapRefineNext ht hcard hq

/-- Explicit-fraction form of the further tightened canonical finite menu cap. -/
lemma menuMeanBound_fin_four_six_28963438123_20000000000 :
    MenuMeanBound (Fin 4) 4 6 (28963438123 / 20000000000) := by
  change MenuMeanBound (Fin 4) 4 6 absCapRefineNext
  exact menuMeanBound_fin_four_six_absCapRefineNext

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_four_six_absCapRefineNext :
    UniversalMenuBound 4 6 absCapRefineNext := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCapRefineNext ht hcard hq

/-- Upper bound for the four-action exponent-six sharp constant. -/
lemma sharpMenuConstant_four_six_le_absCapRefineNext :
    sharpMenuConstant 4 6 ≤ absCapRefineNext :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_six_absCapRefineNext

/-- The new rational cap is strictly below the previous explicit cap. -/
lemma absCapRefineNext_lt_7241_5000 :
    absCapRefineNext < (7241 / 5000 : ℝ) := by
  norm_num [absCapRefineNext]

/-- The sharp constant itself is strictly below the previous explicit cap. -/
lemma sharpMenuConstant_four_six_lt_7241_5000_jointRefineNext :
    sharpMenuConstant 4 6 < (7241 / 5000 : ℝ) :=
  sharpMenuConstant_four_six_le_absCapRefineNext.trans_lt absCapRefineNext_lt_7241_5000

/-- The new cap is strictly below `362043 / 250000`. -/
lemma absCapRefineNext_lt_362043_250000 :
    absCapRefineNext < (362043 / 250000 : ℝ) := by
  norm_num [absCapRefineNext]

/-- The sharp constant is strictly below `362043 / 250000`. -/
lemma sharpMenuConstant_four_six_lt_362043_250000_jointRefineNext :
    sharpMenuConstant 4 6 < (362043 / 250000 : ℝ) :=
  sharpMenuConstant_four_six_le_absCapRefineNext.trans_lt absCapRefineNext_lt_362043_250000

/-- The new cap strictly improves the committed `JointM9` cap. -/
lemma absCapRefineNext_lt_absCapJointM9 :
    absCapRefineNext <
      SafeAgents.Rough.Cap4.FourFourSixJointTightenM9.absCapJointM9 := by
  norm_num [absCapRefineNext,
    SafeAgents.Rough.Cap4.FourFourSixJointTightenM9.absCapJointM9]

/-- The new cap is strictly below the clean decimal `144817191 / 100000000`. -/
lemma absCapRefineNext_lt_144817191_100000000 :
    absCapRefineNext < (144817191 / 100000000 : ℝ) := by
  norm_num [absCapRefineNext]

/-- The sharp constant is strictly below the clean decimal `144817191 / 100000000`. -/
lemma sharpMenuConstant_four_six_lt_144817191_100000000_refineNext :
    sharpMenuConstant 4 6 < (144817191 / 100000000 : ℝ) :=
  sharpMenuConstant_four_six_le_absCapRefineNext.trans_lt
    absCapRefineNext_lt_144817191_100000000

/-- The sharp constant is strictly below the committed `JointM9` cap. -/
lemma sharpMenuConstant_four_six_lt_absCapJointM9 :
    sharpMenuConstant 4 6 <
      SafeAgents.Rough.Cap4.FourFourSixJointTightenM9.absCapJointM9 :=
  sharpMenuConstant_four_six_le_absCapRefineNext.trans_lt
    absCapRefineNext_lt_absCapJointM9

/-- A sharp-constant bracket using the committed symmetric witness and the
new upper cap. -/
theorem sharpMenuConstant_four_six_bracket_jointRefineNext :
    SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue ≤
      sharpMenuConstant 4 6 ∧ sharpMenuConstant 4 6 ≤ absCapRefineNext := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num)
  · exact sharpMenuConstant_four_six_le_absCapRefineNext

/-- Explicit-fraction upper endpoint for the refined sharp-constant bracket. -/
theorem sharpMenuConstant_four_six_bracket_28963438123_20000000000 :
    SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue ≤
      sharpMenuConstant 4 6 ∧ sharpMenuConstant 4 6 ≤ (28963438123 / 20000000000 : ℝ) := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num)
  · change sharpMenuConstant 4 6 ≤ absCapRefineNext
    exact sharpMenuConstant_four_six_le_absCapRefineNext


/-- The new absolute cap is exactly `1 / 20000000000` below the M6 cap. -/
lemma absCapRefineNext_lt_absCapRefineM6 :
    absCapRefineNext < SafeAgents.Rough.Cap4.FourFourSixJointRefineM6.absCapRefineM6 := by
  norm_num [absCapRefineNext,
    SafeAgents.Rough.Cap4.FourFourSixJointRefineM6.absCapRefineM6]

lemma absCapRefineM6_sub_absCapRefineNext :
    SafeAgents.Rough.Cap4.FourFourSixJointRefineM6.absCapRefineM6 - absCapRefineNext =
      (1 / 20000000000 : ℝ) := by
  norm_num [absCapRefineNext,
    SafeAgents.Rough.Cap4.FourFourSixJointRefineM6.absCapRefineM6]

/-- The sharp constant strictly improves the preceding M6 upper cap. -/
lemma sharpMenuConstant_four_six_lt_absCapRefineM6_refineNext :
    sharpMenuConstant 4 6 <
      SafeAgents.Rough.Cap4.FourFourSixJointRefineM6.absCapRefineM6 :=
  sharpMenuConstant_four_six_le_absCapRefineNext.trans_lt absCapRefineNext_lt_absCapRefineM6

end SafeAgents.Rough.Cap4.FourFourSixJointRefineNext
