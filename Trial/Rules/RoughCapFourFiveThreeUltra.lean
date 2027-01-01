import Trial.Rules.RoughCapFourFiveSymmetricThreeMax

/-!
# Ultra-tight five-entry exponent-three cap

This module sharpens the positive four-ratio scalar certificate to

`cPos = 123706779912001863698 / 100000000000000000000 = 1.23706779912001863698`,

which lies above the true scalar maximum `≈ 1.237067799120018636966...` by
about `1.38e-20`.  The exact rational square certificate is valid for all
`t ≥ 0`.

Together with the two-large-ratio negative scalar bound `3 / 38`, the
five-entry absolute-coefficient cap becomes

`2 * cPos - 1 = 36853389956000931849 / 25000000000000000000 = 1.47413559824003727396`.

This cap lies strictly below the previous symmetric maximum upper bound
`fiveSymMaxUpperBound ≈ 1.474135598240037274008...`, and above the symmetric
witness lower bound `fiveSymWitnessValue ≈ 1.474135598240037273932...`.
The resulting exact bracket for `sharpMenuConstant 5 3` has width below
`10⁻¹⁹`.
-/

namespace SafeAgents.Rough.Cap4.FiveThreeUltra

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough

variable {A : Type} [DecidableEq A]

/-- Exact rational square certificate for the ultra-tight positive key
polynomial.  All coefficients are positive. -/
lemma positive_keyPoly_ultra_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 1979308478592029819168 * t ^ 5 + 1294827119648007454792 * t ^ 3 -
      705172880351992545208 * t ^ 2 + 23706779912001863698 := by
  have hcert : 1979308478592029819168 * t ^ 5 +
      1294827119648007454792 * t ^ 3 -
      705172880351992545208 * t ^ 2 + 23706779912001863698 =
      (1979308478592029819168 * t ^ 3 +
        (31619109957214299434950618777 / 26930135) * t ^ 2 +
        (1855578750074427816130563107714694731593 /
          1021126896934460800) * t +
        1304272155335188025728326403769879357158335553393 /
          4839838992837396327332608000) *
        (t - 5623139003 / 18958815040) ^ 2 +
        (39057512450862689609566820258550030219 /
          73406089830867265412059369306259456000) * t +
        3314785284700649137301553020408396024982077657463 /
          1739615599891296709672278710220532675693772800000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 1979308478592029819168 * t ^ 3 +
      (31619109957214299434950618777 / 26930135) * t ^ 2 +
      (1855578750074427816130563107714694731593 /
        1021126896934460800) * t +
      1304272155335188025728326403769879357158335553393 /
        4839838992837396327332608000 := by
    positivity
  have hprod : 0 ≤
      (1979308478592029819168 * t ^ 3 +
        (31619109957214299434950618777 / 26930135) * t ^ 2 +
        (1855578750074427816130563107714694731593 /
          1021126896934460800) * t +
        1304272155335188025728326403769879357158335553393 /
          4839838992837396327332608000) *
        (t - 5623139003 / 18958815040) ^ 2 :=
    mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤
      (39057512450862689609566820258550030219 /
        73406089830867265412059369306259456000 : ℝ) * t :=
    mul_nonneg (by norm_num) ht
  have hc : (0 : ℝ) ≤
      3314785284700649137301553020408396024982077657463 /
        1739615599891296709672278710220532675693772800000 := by
    norm_num
  linarith

/-- The ultra-tight scalar positive-coefficient estimate. -/
lemma normalized_four_le_ultra {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 4 * t ^ 3) - 2 / (1 + 4 * t ^ 2) ≤
      123706779912001863698 / 100000000000000000000 := by
  have h₃ : 0 < 1 + 4 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 4 * t ^ 2 := by positivity
  have hg : 3 / (1 + 4 * t ^ 3) - 2 / (1 + 4 * t ^ 2) =
      (1 + 12 * t ^ 2 - 8 * t ^ 3) / ((1 + 4 * t ^ 3) * (1 + 4 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [positive_keyPoly_ultra_nonneg ht]

/-- Power-mean relaxation for the ultra-tight positive estimate. -/
lemma ratio_le_of_power_mean_four_ultra {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 4 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤
      123706779912001863698 / 100000000000000000000 := by
  let t : ℝ := Real.sqrt (X / 4)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = X / 4 := by
    dsimp [t]
    exact Real.sq_sqrt (by linarith)
  have htX : 4 * t ^ 2 = X := by rw [htsq]; ring
  have ht3 : 0 ≤ 4 * t ^ 3 := by positivity
  have hsq : (4 * t ^ 3) ^ 2 ≤ Y ^ 2 := by
    calc
      (4 * t ^ 3) ^ 2 = X ^ 3 / 4 := by rw [← htX]; ring
      _ ≤ Y ^ 2 := by linarith
  have htY : 4 * t ^ 3 ≤ Y := (sq_le_sq₀ ht3 hY).mp hsq
  have hdent : 0 < 1 + 4 * t ^ 3 := by positivity
  have hfrac : 3 / (1 + Y) ≤ 3 / (1 + 4 * t ^ 3) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  calc
    3 / (1 + Y) - 2 / (1 + X) ≤ 3 / (1 + 4 * t ^ 3) - 2 / (1 + X) := by
      linarith
    _ = 3 / (1 + 4 * t ^ 3) - 2 / (1 + 4 * t ^ 2) := by rw [htX]
    _ ≤ 123706779912001863698 / 100000000000000000000 :=
      normalized_four_le_ultra ht

/-- Positive coefficient bound for at most four normalized ratios, ultra-tight. -/
lemma normalized_pos_sum_le_ultra {s : Finset A} (hcard : s.card ≤ 4)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 2 / (1 + ∑ a ∈ s, f a ^ 2) ≤
      123706779912001863698 / 100000000000000000000 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg (f a)
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    Finset.sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  have hpow : (∑ a ∈ s, f a ^ 2) ^ 3 ≤
      4 * (∑ a ∈ s, f a ^ 3) ^ 2 := by
    have h := SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest.sum_sq_cubed_le_card_mul_sum_cube_sq
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 4 := by exact_mod_cast hcard
    have hYsq : 0 ≤ (∑ a ∈ s, f a ^ 3) ^ 2 := sq_nonneg _
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hYsq)
  exact ratio_le_of_power_mean_four_ultra hX hY hpow

/-- Every exponent-three coefficient on a menu of cardinality at most five is
at most `123706779912001863698 / 100000000000000000000`. -/
lemma menuCoeff_three_le_ultra {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) :
    SafeAgents.Rough.menuCoeff t 3 q a ≤
      123706779912001863698 / 100000000000000000000 := by
  classical
  have hsum2 : (∑ b ∈ t, (q a / q b) ^ 2) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 2) =
          (q a / q a) ^ 2 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 2) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 2 := by
        rw [div_self (hq a ha).ne']
        norm_num
  have hsum3 : (∑ b ∈ t, (q a / q b) ^ 3) =
      1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
    calc
      (∑ b ∈ t, (q a / q b) ^ 3) =
          (q a / q a) ^ 3 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 :=
        (Finset.add_sum_erase t (fun b => (q a / q b) ^ 3) ha).symm
      _ = 1 + ∑ b ∈ t.erase a, (q a / q b) ^ 3 := by
        rw [div_self (hq a ha).ne']
        norm_num
  rw [SafeAgents.Rough.Cap3.NegativeMassThreeM10.menuCoeff_three_eq_normalized ht hq ha,
    hsum2, hsum3]
  have hcardErase : (t.erase a).card ≤ 4 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_ultra hcardErase hratio

/-- Ultra-tight five-entry exponent-three absolute-coefficient cap
`36853389956000931849 / 25000000000000000000`. -/
lemma sum_abs_menuCoeff_three_le_ultra {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 5) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 3 q a|) ≤
      36853389956000931849 / 25000000000000000000 := by
  classical
  let f : A → ℝ := fun a => SafeAgents.Rough.menuCoeff t 3 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 36853389956000931849 / 25000000000000000000
  have hsum : (∑ a ∈ t, f a) = 1 := by
    dsimp [f]
    exact SafeAgents.Rough.sum_menuCoeff ht hq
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
  have hpnonempty : p.Nonempty := by
    refine ⟨a₀, ?_⟩
    exact Finset.mem_filter.2 ⟨ha₀, not_lt_of_ge ha₀0⟩
  have hp_pos : 0 < p.card := Finset.card_pos.2 hpnonempty
  by_cases hn2 : n.card ≤ 2
  · have hneg_sum : (∑ b ∈ n, -f b) ≤ (n.card : ℝ) * (1 / 10) := by
      calc
        (∑ b ∈ n, -f b) ≤ ∑ _b ∈ n, (1 / 10 : ℝ) := by
          apply sum_le_sum
          intro b hb
          have hb' := Finset.mem_filter.1 hb
          dsimp [f]
          exact SafeAgents.Rough.Cap4.ThreeBelow27.M10.neg_menuCoeff_three_le_one_tenth
            ht hq hb'.1
        _ = (n.card : ℝ) * (1 / 10) := by simp [nsmul_eq_mul]
    have hncardR : (n.card : ℝ) ≤ 2 := by exact_mod_cast hn2
    have hmul : (n.card : ℝ) * (1 / 10) ≤ 2 * (1 / 10) :=
      mul_le_mul_of_nonneg_right hncardR (by norm_num)
    rw [habs]
    have hcap : 1 + 2 * (2 * (1 / 10 : ℝ)) = 7 / 5 := by norm_num
    have hle : (7 / 5 : ℝ) ≤ 36853389956000931849 / 25000000000000000000 := by norm_num
    linarith
  · have hn3 : 3 ≤ n.card := by omega
    have hp_le2 : p.card ≤ 2 := by omega
    have hp_cases : p.card = 1 ∨ p.card = 2 := by omega
    rcases hp_cases with hp1 | hp2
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
      have hfa : f a ≤ 123706779912001863698 / 100000000000000000000 := by
        dsimp [f]
        exact menuCoeff_three_le_ultra ht hcard hq hat
      have hcalc : 2 * (123706779912001863698 / 100000000000000000000 : ℝ) - 1 =
          36853389956000931849 / 25000000000000000000 := by norm_num
      linarith
    · have hp2' : 2 ≤ p.card := by omega
      have hpcR : p.card = 2 := by omega
      have hncardR : n.card = 3 := by omega
      obtain ⟨b, hbp, c, hcp, hbc⟩ := Finset.one_lt_card.1 hp2'
      have hb_t : b ∈ t := (Finset.mem_filter.1 hbp).1
      have hc_t : c ∈ t := (Finset.mem_filter.1 hcp).1
      have hb_nonneg : 0 ≤ f b := le_of_not_gt (Finset.mem_filter.1 hbp).2
      have hc_nonneg : 0 ≤ f c := le_of_not_gt (Finset.mem_filter.1 hcp).2
      have hneg_sum : (∑ x ∈ n, -f x) ≤ (n.card : ℝ) * (3 / 38) := by
        calc
          (∑ x ∈ n, -f x) ≤ ∑ _x ∈ n, (3 / 38 : ℝ) := by
            apply sum_le_sum
            intro x hx
            have hx' := Finset.mem_filter.1 hx
            have hx_t : x ∈ t := hx'.1
            have hx_neg : f x < 0 := hx'.2
            have hbx : b ≠ x := by
              intro h
              subst b
              exact (not_lt_of_ge hb_nonneg) hx_neg
            have hcx : c ≠ x := by
              intro h
              subst c
              exact (not_lt_of_ge hc_nonneg) hx_neg
            have hbq : q b ≤ q x :=
              SafeAgents.Rough.Cap4.FiveThreeBelow.le_of_menuCoeff_three_neg_of_nonneg
                ht hq hx_t hb_t hx_neg hb_nonneg
            have hcq : q c ≤ q x :=
              SafeAgents.Rough.Cap4.FiveThreeBelow.le_of_menuCoeff_three_neg_of_nonneg
                ht hq hx_t hc_t hx_neg hc_nonneg
            dsimp [f]
            exact SafeAgents.Rough.Cap4.FiveThreeNearOptimal.neg_menuCoeff_three_le_three_38_of_two_smaller
              ht hq hx_t hb_t hc_t hbx hcx hbc hbq hcq
          _ = (n.card : ℝ) * (3 / 38) := by simp [nsmul_eq_mul]
      have hncardR' : (n.card : ℝ) = 3 := by exact_mod_cast hncardR
      have hmul : (n.card : ℝ) * (3 / 38) = 9 / 38 := by rw [hncardR']; norm_num
      rw [habs]
      have hcap : 1 + 2 * (9 / 38 : ℝ) = 28 / 19 := by norm_num
      have hle : (28 / 19 : ℝ) ≤ 36853389956000931849 / 25000000000000000000 := by norm_num
      linarith

/-- The ultra-tight cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_five_three_ultra :
    SafeAgents.Rough.MenuMeanBound (Fin 5) 5 3
      (36853389956000931849 / 25000000000000000000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_ultra ht hcard hq

/-- The ultra-tight cap uniformly over all action types. -/
lemma universalMenuBound_five_three_ultra :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 5 3
      (36853389956000931849 / 25000000000000000000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_ultra ht hcard hq

/-- The sharp budget-five exponent-three constant is at most the ultra-tight
cap. -/
lemma sharpMenuConstant_five_three_le_ultra :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ≤
      36853389956000931849 / 25000000000000000000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_five_three_ultra

/-- The symmetric maximum witness lower-bounds the sharp constant. -/
lemma fiveWitness_le_sharpMenuConstant_five_three_ultra :
    SafeAgents.Rough.Cap4.FiveSymmetricThreeMax.fiveSymWitnessValue ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 :=
  SafeAgents.Rough.Cap4.FiveSymmetricThreeMax.fiveSymWitnessValue_le_sharpMenuConstant
    (by norm_num)

/-- Ultra-tight five-entry exponent-three bracket. -/
lemma sharpMenuConstant_five_three_bracket_ultra :
    SafeAgents.Rough.Cap4.FiveSymmetricThreeMax.fiveSymWitnessValue ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ≤
        36853389956000931849 / 25000000000000000000 :=
  ⟨fiveWitness_le_sharpMenuConstant_five_three_ultra,
    sharpMenuConstant_five_three_le_ultra⟩

/-- The ultra-tight universal cap lies strictly below the previous symmetric
maximum upper bound. -/
lemma ultraCap_lt_fiveSymMaxUpperBound :
    (36853389956000931849 / 25000000000000000000 : ℝ) <
      SafeAgents.Rough.Cap4.FiveSymmetricThreeMax.fiveSymMaxUpperBound := by
  norm_num [SafeAgents.Rough.Cap4.FiveSymmetricThreeMax.fiveSymMaxUpperBound]

/-- The ultra-tight bracket width is below `10⁻¹⁹`. -/
lemma five_three_bracket_width_ultra_lt_1e19 :
    (36853389956000931849 / 25000000000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.FiveSymmetricThreeMax.fiveSymWitnessValue <
      1 / 10000000000000000000 := by
  have hcap := ultraCap_lt_fiveSymMaxUpperBound
  have hwidth :=
    SafeAgents.Rough.Cap4.FiveSymmetricThreeMax.fiveSymMax_bracket_width_lt_1e_19
  linarith

/-- The ultra-tight bracket width is below `10⁻¹⁷`. -/
lemma five_three_bracket_width_ultra_lt_1e17 :
    (36853389956000931849 / 25000000000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.FiveSymmetricThreeMax.fiveSymWitnessValue <
      1 / 100000000000000000 := by
  have h := five_three_bracket_width_ultra_lt_1e19
  norm_num at h ⊢
  linarith

/-- The ultra-tight bracket width is below `10⁻¹⁴`. -/
lemma five_three_bracket_width_ultra_lt_1e14 :
    (36853389956000931849 / 25000000000000000000 : ℝ) -
        SafeAgents.Rough.Cap4.FiveSymmetricThreeMax.fiveSymWitnessValue <
      1 / 100000000000000 := by
  have h := five_three_bracket_width_ultra_lt_1e19
  norm_num at h ⊢
  linarith

/-- Improvement over the previous near-optimal cap. -/
lemma oldCap_sub_ultraCap :
    (737067799121 / 500000000000 : ℝ) -
        36853389956000931849 / 25000000000000000000 =
      49068151 / 25000000000000000000 := by
  norm_num

/-- The ultra-tight cap lies strictly below the six-entry symmetric witness. -/
lemma ultraCap_lt_sixWitness :
    (36853389956000931849 / 25000000000000000000 : ℝ) <
      379597425899 / 247608909589 := by
  norm_num

/-- **Unconditional five-versus-six separation at exponent three, ultra-tight
gap.** -/
theorem sharpMenuConstant_five_three_lt_six_ultra :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 3 := by
  calc
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ≤
        (36853389956000931849 / 25000000000000000000 : ℝ) :=
      sharpMenuConstant_five_three_le_ultra
    _ < (379597425899 / 247608909589 : ℝ) := ultraCap_lt_sixWitness
    _ ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 3 :=
      SafeAgents.Rough.Cap4.SixThreeWitness.M6.sixWitness174_49_le_sharpMenuConstant
        (by norm_num)

/-- Uniform five-versus-`K` separation at exponent three for every `K ≥ 6`,
ultra-tight. -/
theorem sharpMenuConstant_five_three_lt_of_six_le_ultra {K : ℕ} (hK : 6 ≤ K) :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 <
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 := by
  calc
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 ≤
        (36853389956000931849 / 25000000000000000000 : ℝ) :=
      sharpMenuConstant_five_three_le_ultra
    _ < (379597425899 / 247608909589 : ℝ) := ultraCap_lt_sixWitness
    _ ≤ SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 :=
      SafeAgents.Rough.Cap4.SixThreeWitness.M6.sixWitness174_49_le_sharpMenuConstant hK

/-- Exact rational separation gap certificate below the six-entry witness. -/
lemma separation_gap_certificate_ultra :
    (379597425899 / 247608909589 : ℝ) -
        36853389956000931849 / 25000000000000000000 =
      364707945811404577801208399939 / 6190222739725000000000000000000 ∧
      (0 : ℝ) <
        364707945811404577801208399939 / 6190222739725000000000000000000 := by
  constructor <;> norm_num

/-- The explicit rational gap lower-bounds the true difference of sharp
constants. -/
theorem separation_gap_le_sharpConstant_sub_of_six_le_ultra {K : ℕ} (hK : 6 ≤ K) :
    (364707945811404577801208399939 / 6190222739725000000000000000000 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 -
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 5 3 := by
  have h5 := sharpMenuConstant_five_three_le_ultra
  have h6 := SafeAgents.Rough.Cap4.SixThreeWitness.M6.sixWitness174_49_le_sharpMenuConstant hK
  rw [← separation_gap_certificate_ultra.1]
  linarith

end SafeAgents.Rough.Cap4.FiveThreeUltra
