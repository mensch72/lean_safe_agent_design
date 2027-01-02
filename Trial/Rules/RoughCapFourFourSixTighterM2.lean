import Trial.Rules.RoughCapFourFourSixCentredScalarM8

/-!
# A further exact-scalar tightening of the four-action exponent-six cap

Starting from the centred certificate at `z₀ = 3710536259 / 2483990077`, we
choose the rational point `z₁ = 92915163990 / 62201344831` and the scalar
`a = 5 / (6 * z₁ ^ 5)`.  This gives a strictly smaller scalar than the
committed `FourFourSixCentredScalarM8` value, while the cleared polynomial
still has a double root at `z₁` and a positive constant remainder.  All
coefficients of the quartic quotient are positive on `z ≥ 6 / 5`.

The resulting absolute-coefficient cap is strictly below the committed
`FourFourSixCentredScalarM8` cap.
-/

namespace SafeAgents.Rough.Cap4.FourFourSixTighterM2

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
noncomputable def twoNegCapTighterM2 : ℝ := 931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000

/-- The resulting absolute-coefficient cap, strictly below the committed
`FourFourSixCentredScalarM8` cap. -/
noncomputable def absCapTighterM2 : ℝ := 3008668655327499032977868366225795773018695859450203151 / 2077563197124993384625301805448999794302196239459970000

variable {A : Type} [DecidableEq A]

/-- Exact square-plus-positive-constant certificate for the further improved
two-negative joint scalar polynomial with constant
`931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000`. -/
lemma two_neg_keyPoly_nonneg_tighterM2 {z : ℝ} (hz : 6 / 5 ≤ z) :
    0 ≤ (931105458202505648352566560776795978716499619990233151 / 8310252788499973538501207221795999177208784957839880000) * z ^ 6 - 5 * z + 6 +
      931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000 := by
  let y : ℝ := z - 6 / 5
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hcert : (931105458202505648352566560776795978716499619990233151 / 8310252788499973538501207221795999177208784957839880000) * z ^ 6 - 5 * z + 6 +
      931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000 =
      (931105458202505648352566560776795978716499619990233151 / 8310252788499973538501207221795999177208784957839880000 * y ^ 4 +
        3021266997050942614596716583298931845061514897763913627 / 3462605328541655641042169675748332990503660399099950000 * y ^ 3 +
        5623136011771769962450382768297690710916909107873985327 / 1923669626967586467245649819860184994724255777277750000 * y ^ 2 +
        3314973661730918820890591592113612914812819686791396913 / 601146758427370771014265568706307810851329930399296875 * y +
        25940506817390233266522436849447874833519048352401110301 / 4007645056182471806761770458042052072342199535995312500) *
        (y - 91367750964 / 311006724155) ^ 2 +
      1760906011111108859873263999461958114417032481 / 258454449665133082651344422656360221978877954622562086381830140000 := by
    dsimp [y]
    ring
  rw [hcert]
  positivity

/-- The one-variable term bound underlying the improved two-negative
estimate. -/
lemma two_neg_term_le_tighterM2 {z : ℝ} (hz : 6 / 5 ≤ z) :
    (5 * z - 6) / z ^ 6 ≤ 931105458202505648352566560776795978716499619990233151 / 8310252788499973538501207221795999177208784957839880000 + (931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000) / z ^ 6 := by
  have hz0 : 0 < z := by linarith
  have hz6 : 0 < z ^ 6 := by positivity
  have hp := two_neg_keyPoly_nonneg_tighterM2 hz
  have hEq : 931105458202505648352566560776795978716499619990233151 / 8310252788499973538501207221795999177208784957839880000 + (931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000) / z ^ 6 - (5 * z - 6) / z ^ 6 =
      ((931105458202505648352566560776795978716499619990233151 / 8310252788499973538501207221795999177208784957839880000) * z ^ 6 - 5 * z + 6 + 931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000) / z ^ 6 := by
    field_simp [hz6.ne']
    ring
  have hnonneg : 0 ≤ 931105458202505648352566560776795978716499619990233151 / 8310252788499973538501207221795999177208784957839880000 + (931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000) / z ^ 6 - (5 * z - 6) / z ^ 6 := by
    rw [hEq]
    exact div_nonneg hp hz6.le
  linarith

/-- The improved two-negative ratio is at most `931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000`. -/
lemma two_neg_ratio_le_tighterM2 {x y : ℝ} (hx : 6 / 5 ≤ x) (hy : 6 / 5 ≤ y) :
    ((5 * x - 6) / x ^ 6 + (5 * y - 6) / y ^ 6) /
        (1 + 1 / x ^ 6 + 1 / y ^ 6) ≤ 931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000 := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hx6 : 0 < x ^ 6 := by positivity
  have hy6 : 0 < y ^ 6 := by positivity
  have hD : 0 < 1 + 1 / x ^ 6 + 1 / y ^ 6 := by positivity
  rw [div_le_iff₀ hD]
  have h1 := two_neg_term_le_tighterM2 hx
  have h2 := two_neg_term_le_tighterM2 hy
  have hR : (931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000) * (1 + 1 / x ^ 6 + 1 / y ^ 6) =
      931105458202505648352566560776795978716499619990233151 / 8310252788499973538501207221795999177208784957839880000 + (931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000) / x ^ 6 +
        (931105458202505648352566560776795978716499619990233151 / 8310252788499973538501207221795999177208784957839880000 + (931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000) / y ^ 6) := by ring
  linarith

lemma neg_sum_two_menuCoeff_six_le_tighterM2 {t : Finset A} (ht : t.Nonempty)
    {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a₀ : A} (ha₀ : a₀ ∈ t)
    (hmin : ∀ b ∈ t, q a₀ ≤ q b) {a b : A} (ha : a ∈ t) (hb : b ∈ t)
    (hab : a ≠ b) (hfa : menuCoeff t 6 q a < 0)
    (hfb : menuCoeff t 6 q b < 0) :
    -menuCoeff t 6 q a - menuCoeff t 6 q b ≤ 931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000 := by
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
        (q b ^ (-6 : ℝ) / M) * (5 * y - 6) ≤ 931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000 := by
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
    exact two_neg_ratio_le_tighterM2 hxa hyb
  linarith

/-- The sharpened ordered sign-case estimate for the absolute coefficient sum
on at most four actions. -/
lemma sum_abs_menuCoeff_six_le_absCapTighterM2 {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 4) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |menuCoeff t 6 q a|) ≤ absCapTighterM2 := by
  classical
  let f : A → ℝ := fun a => menuCoeff t 6 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ absCapTighterM2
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
    have hcap : 2 * positiveCapTightM6 - 1 ≤ absCapTighterM2 := by
      norm_num [positiveCapTightM6, absCapTighterM2]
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
      have hneg_two : (∑ c ∈ n, -f c) ≤ 931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000 := by
        rw [hsum_n]
        dsimp [f]
        exact neg_sum_two_menuCoeff_six_le_tighterM2 ht hq ham hmin ha_t hb_t hab ha_f hb_f
      rw [habs]
      have hcap : 1 + 2 * (931105458202505648352566560776795978716499619990233151 / 4155126394249986769250603610897999588604392478919940000) ≤ absCapTighterM2 := by
        norm_num [absCapTighterM2]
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
      have hcap : 1 + 2 * (1 * negativeCapTightM6) ≤ absCapTighterM2 := by
        norm_num [negativeCapTightM6, absCapTighterM2]
      linarith



/-- The tightened cap as a canonical four-action menu bound. -/
lemma menuMeanBound_fin_four_six_absCapTighterM2 :
    MenuMeanBound (Fin 4) 4 6 absCapTighterM2 := by
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCapTighterM2 ht hcard hq

/-- Explicit-fraction form of the further tightened canonical finite menu cap. -/
lemma menuMeanBound_fin_four_six_tighterM2 :
    MenuMeanBound (Fin 4) 4 6 (3008668655327499032977868366225795773018695859450203151 / 2077563197124993384625301805448999794302196239459970000) := by
  change MenuMeanBound (Fin 4) 4 6 absCapTighterM2
  exact menuMeanBound_fin_four_six_absCapTighterM2

/-- The tightened cap uniformly over all action types. -/
lemma universalMenuBound_four_six_absCapTighterM2 :
    UniversalMenuBound 4 6 absCapTighterM2 := by
  classical
  intro Ar
  apply menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_six_le_absCapTighterM2 ht hcard hq

/-- Upper bound for the four-action exponent-six sharp constant. -/
lemma sharpMenuConstant_four_six_le_absCapTighterM2 :
    sharpMenuConstant 4 6 ≤ absCapTighterM2 :=
  sharpMenuConstant_le_of_bound (by norm_num) universalMenuBound_four_six_absCapTighterM2

/- The new cap is strictly below the latest committed `CentredScalarM8` cap. -/
lemma absCapTighterM2_lt_absCapCentredM8 :
    absCapTighterM2 <
      SafeAgents.Rough.Cap4.FourFourSixCentredScalarM8.absCapCentredM8 := by
  norm_num [absCapTighterM2,
    SafeAgents.Rough.Cap4.FourFourSixCentredScalarM8.absCapCentredM8]

/-- Exact decrease from the latest committed `CentredScalarM8` cap. -/
lemma previous_sub_absCapTighterM2 :
    SafeAgents.Rough.Cap4.FourFourSixCentredScalarM8.absCapCentredM8 -
      absCapTighterM2 =
        14187824955854521740518710032542950433510677584301202672633385431671932261097472851 /
          1461294139457950830082586581656924797377938773123705153869752187147959099700819862493027313777581030000 := by
  norm_num [absCapTighterM2,
    SafeAgents.Rough.Cap4.FourFourSixCentredScalarM8.absCapCentredM8]

/-- The new cap is also strictly below the earlier `ExactScalarM8` cap. -/
lemma absCapTighterM2_lt_absCapExactM8 :
    absCapTighterM2 <
      SafeAgents.Rough.Cap4.FourFourSixExactScalarM8.absCapExactM8 := by
  norm_num [absCapTighterM2,
    SafeAgents.Rough.Cap4.FourFourSixExactScalarM8.absCapExactM8]

/-- Exact decrease from the earlier `ExactScalarM8` cap. -/
lemma previous_sub_absCapExactM8_tighterM2 :
    SafeAgents.Rough.Cap4.FourFourSixExactScalarM8.absCapExactM8 -
      absCapTighterM2 =
        63721425100794687263137039000347217968691443761327 /
          519390799281248346156325451362249948575549059864992500000000000000 := by
  norm_num [absCapTighterM2,
    SafeAgents.Rough.Cap4.FourFourSixExactScalarM8.absCapExactM8]

/-- The sharp constant itself is strictly below the previous explicit cap. -/
lemma sharpMenuConstant_four_six_lt_absCapCentredM8_tighterM2 :
    sharpMenuConstant 4 6 <
      SafeAgents.Rough.Cap4.FourFourSixCentredScalarM8.absCapCentredM8 :=
  sharpMenuConstant_four_six_le_absCapTighterM2.trans_lt
    absCapTighterM2_lt_absCapCentredM8

/-- A sharp-constant bracket using the committed symmetric witness and the
improved exact-scalar upper cap. -/
theorem sharpMenuConstant_four_six_bracket_tighterM2 :
    SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue ≤
      sharpMenuConstant 4 6 ∧ sharpMenuConstant 4 6 ≤ absCapTighterM2 := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num)
  · exact sharpMenuConstant_four_six_le_absCapTighterM2

/-- Explicit-fraction upper endpoint for the improved bracket. -/
theorem sharpMenuConstant_four_six_bracket_3008668655327499032977868366225795773018695859450203151_2077563197124993384625301805448999794302196239459970000 :
    SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue ≤
      sharpMenuConstant 4 6 ∧
      sharpMenuConstant 4 6 ≤
        (3008668655327499032977868366225795773018695859450203151 /
          2077563197124993384625301805448999794302196239459970000 : ℝ) := by
  constructor
  · exact SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num)
  · change sharpMenuConstant 4 6 ≤ absCapTighterM2
    exact sharpMenuConstant_four_six_le_absCapTighterM2

/-- A short exact rational lower endpoint, below the imported high-precision witness. -/
lemma shortWitnessLower_le_sharpMenuConstant_tighterM2 :
    (7092442201565119 / 5000000000000000 : ℝ) ≤ sharpMenuConstant 4 6 := by
  have hshort : (7092442201565119 / 5000000000000000 : ℝ) ≤
      SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue := by
    norm_num [SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue]
  exact hshort.trans
    (SafeAgents.Rough.Cap4.FourFourSixSymmetricMax.M7.fourSixSymWitnessValue_le_sharpMenuConstant
      (K := 4) (by norm_num))

/-- The improved sharp-constant bracket with short explicit rational endpoints. -/
theorem sharpMenuConstant_four_six_bracket_rational_tighterM2 :
    (7092442201565119 / 5000000000000000 : ℝ) ≤ sharpMenuConstant 4 6 ∧
      sharpMenuConstant 4 6 ≤
        (3008668655327499032977868366225795773018695859450203151 /
          2077563197124993384625301805448999794302196239459970000 : ℝ) := by
  constructor
  · exact shortWitnessLower_le_sharpMenuConstant_tighterM2
  · exact sharpMenuConstant_four_six_le_absCapTighterM2

/-- The exact width of the short rational bracket. -/
lemma sharpMenuConstant_four_six_bracket_width_tighterM2 :
    (3008668655327499032977868366225795773018695859450203151 /
          2077563197124993384625301805448999794302196239459970000 : ℝ) -
      7092442201565119 / 5000000000000000 =
        30834638092963977553094759727493503975073002676536024015865121357 /
          1038781598562496692312650902724499897151098119729985000000000000000 := by
  norm_num

end SafeAgents.Rough.Cap4.FourFourSixTighterM2
