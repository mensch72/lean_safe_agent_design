import Trial.Rules.RoughCapFourSixThreeNearOptimal
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Ultra-tight six-entry exponent-three cap and symmetric classification

All constants in this file are exact rationals.  The positive scalar certificate
uses a square decomposition with nonnegative coefficients.  The symmetric
classification is on `r ≥ 3` (the actual maximizer is approximately `3.550894`;
the ray `r ≥ 4` misses it).
-/

namespace SafeAgents.Rough.Cap4.SixSymmetricThreeUltra

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.SixThreeWitness.M6

variable {A : Type} [DecidableEq A]

/-
Exact square certificate for the ultra-tight positive key polynomial.
-/
lemma positive_keyPoly_ultra_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 5493727322495496876107552414523578275 * t ^ 5 + 2833799151412587204611517278721655485 * t ^ 3 - 1503835065871132368863499710820694090 * t ^ 2 + 46243724208471092105301416999249148 := by
  have hcert : 5493727322495496876107552414523578275 * t ^ 5 + 2833799151412587204611517278721655485 * t ^ 3 - 1503835065871132368863499710820694090 * t ^ 2 + 46243724208471092105301416999249148 =
      (5493727322495496876107552414523578275 * t ^ 3 + (61885566932876573999899926015595219497293852071334262059083 / 20000000000000000000000 : ℝ) * t ^ 2 + (165636460304898436138006630762133545425913474478988368067749516043071503127867878257 / 40000000000000000000000000000000000000000000000 : ℝ) * t + (5830801230768099847595816246501334353155321288713854557616269140112532736328993754698156812951262138673067 / 10000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (t - (281619214515207223630993 / 1000000000000000000000000 : ℝ)) ^ 2 + (197872215362914983989077742880580499521272549340013065393776683184548900794878472394194685504630675565531 / 8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t + (1948024688878222818557986374052246112979197280548772883678843857040319677077082037619926299561250758615316943098011395102465897717 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 5493727322495496876107552414523578275 * t ^ 3 + (61885566932876573999899926015595219497293852071334262059083 / 20000000000000000000000 : ℝ) * t ^ 2 + (165636460304898436138006630762133545425913474478988368067749516043071503127867878257 / 40000000000000000000000000000000000000000000000 : ℝ) * t + (5830801230768099847595816246501334353155321288713854557616269140112532736328993754698156812951262138673067 / 10000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by
    positivity
  have hprod : 0 ≤ (5493727322495496876107552414523578275 * t ^ 3 + (61885566932876573999899926015595219497293852071334262059083 / 20000000000000000000000 : ℝ) * t ^ 2 + (165636460304898436138006630762133545425913474478988368067749516043071503127867878257 / 40000000000000000000000000000000000000000000000 : ℝ) * t + (5830801230768099847595816246501334353155321288713854557616269140112532736328993754698156812951262138673067 / 10000000000000000000000000000000000000000000000000000000000000000000000 : ℝ)) * (t - (281619214515207223630993 / 1000000000000000000000000 : ℝ)) ^ 2 :=
    mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤ (197872215362914983989077742880580499521272549340013065393776683184548900794878472394194685504630675565531 / 8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t :=
    mul_nonneg (by norm_num) ht
  have hc : (0 : ℝ) ≤ (1948024688878222818557986374052246112979197280548772883678843857040319677077082037619926299561250758615316943098011395102465897717 / 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) := by norm_num
  linarith

/-- Scalar positive bound for five ratios. -/
lemma normalized_five_le_ultra {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 5 * t ^ 3) - 2 / (1 + 5 * t ^ 2) ≤
      219749092899819875044302096580943131 / 173505368691348782939000679581693983 := by
  have h₃ : 0 < 1 + 5 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 5 * t ^ 2 := by positivity
  have hg : 3 / (1 + 5 * t ^ 3) - 2 / (1 + 5 * t ^ 2) =
      (1 + 15 * t ^ 2 - 10 * t ^ 3) / ((1 + 5 * t ^ 3) * (1 + 5 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [positive_keyPoly_ultra_nonneg ht]

/-- Power-mean relaxation for five ratios. -/
lemma ratio_le_of_power_mean_five_ultra {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 5 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ 219749092899819875044302096580943131 / 173505368691348782939000679581693983 := by
  let t : ℝ := Real.sqrt (X / 5)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have htsq : t ^ 2 = X / 5 := by
    dsimp [t]
    exact Real.sq_sqrt (by linarith)
  have htX : 5 * t ^ 2 = X := by rw [htsq]; ring
  have ht3 : 0 ≤ 5 * t ^ 3 := by positivity
  have hsq : (5 * t ^ 3) ^ 2 ≤ Y ^ 2 := by
    calc
      (5 * t ^ 3) ^ 2 = X ^ 3 / 5 := by rw [← htX]; ring
      _ ≤ Y ^ 2 := by linarith
  have htY : 5 * t ^ 3 ≤ Y := (sq_le_sq₀ ht3 hY).mp hsq
  have hdent : 0 < 1 + 5 * t ^ 3 := by positivity
  have hfrac : 3 / (1 + Y) ≤ 3 / (1 + 5 * t ^ 3) :=
    div_le_div_of_nonneg_left (by norm_num) hdent (by linarith)
  calc
    3 / (1 + Y) - 2 / (1 + X) ≤ 3 / (1 + 5 * t ^ 3) - 2 / (1 + X) := by
      linarith
    _ = 3 / (1 + 5 * t ^ 3) - 2 / (1 + 5 * t ^ 2) := by rw [htX]
    _ ≤ 219749092899819875044302096580943131 / 173505368691348782939000679581693983 := normalized_five_le_ultra ht

/-- Positive coefficient bound for at most five normalized ratios. -/
lemma normalized_pos_sum_le_ultra {s : Finset A} (hcard : s.card ≤ 5)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 2 / (1 + ∑ a ∈ s, f a ^ 2) ≤
      219749092899819875044302096580943131 / 173505368691348782939000679581693983 := by
  have hX : 0 ≤ ∑ a ∈ s, f a ^ 2 :=
    Finset.sum_nonneg fun a _ => sq_nonneg (f a)
  have hY : 0 ≤ ∑ a ∈ s, f a ^ 3 :=
    Finset.sum_nonneg fun a ha => pow_nonneg (hf a ha) 3
  have hpow : (∑ a ∈ s, f a ^ 2) ^ 3 ≤
      5 * (∑ a ∈ s, f a ^ 3) ^ 2 := by
    have h := SafeAgents.Rough.Cap4.ThreeSign.M10.PowerTest.sum_sq_cubed_le_card_mul_sum_cube_sq
      (s := s) (f := f) hf
    have hcardR : (s.card : ℝ) ≤ 5 := by exact_mod_cast hcard
    have hYsq : 0 ≤ (∑ a ∈ s, f a ^ 3) ^ 2 := sq_nonneg _
    exact h.trans (mul_le_mul_of_nonneg_right hcardR hYsq)
  exact ratio_le_of_power_mean_five_ultra hX hY hpow

/-- Every exponent-three coefficient on a menu of cardinality at most six is
at most `219749092899819875044302096580943131 / 173505368691348782939000679581693983`. -/
lemma menuCoeff_three_le_ultra {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : SafeAgents.Rough.menuCoeff t 3 q a ≤ 219749092899819875044302096580943131 / 173505368691348782939000679581693983 := by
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
  have hcardErase : (t.erase a).card ≤ 5 := by
    rw [Finset.card_erase_of_mem ha]
    omega
  have hratio (b : A) (hb : b ∈ t.erase a) : 0 ≤ q a / q b :=
    (div_pos (hq a ha) (hq b (Finset.mem_erase.1 hb).2)).le
  exact normalized_pos_sum_le_ultra hcardErase hratio


/-- Six-entry exponent-three absolute-coefficient cap `265992817108290967149603513580192279 / 173505368691348782939000679581693983`. -/
lemma sum_abs_menuCoeff_three_le_ultra {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 3 q a|) ≤ 265992817108290967149603513580192279 / 173505368691348782939000679581693983 := by
  classical
  let f : A → ℝ := fun a => SafeAgents.Rough.menuCoeff t 3 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 265992817108290967149603513580192279 / 173505368691348782939000679581693983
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
    have hle : (7 / 5 : ℝ) ≤ 265992817108290967149603513580192279 / 173505368691348782939000679581693983 := by norm_num
    linarith
  · have hn3 : 3 ≤ n.card := by omega
    have hp_cases : p.card = 1 ∨ 2 ≤ p.card := by omega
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
      have hfa : f a ≤ 219749092899819875044302096580943131 / 173505368691348782939000679581693983 := by
        dsimp [f]
        exact menuCoeff_three_le_ultra ht hcard hq hat
      have hcap : 2 * (219749092899819875044302096580943131 / 173505368691348782939000679581693983 : ℝ) - 1 = 265992817108290967149603513580192279 / 173505368691348782939000679581693983 := by
        norm_num
      linarith
    · have hneg_bound : (∑ x ∈ n, -f x) ≤ 2479 / 9500 := by
        apply SafeAgents.Rough.Cap4.SixThreeBelow.neg_mass_le_worst (t := t) (n := n) (p := p) (q := q) ht hq
        · exact Finset.filter_subset _ _
        · exact Finset.filter_subset _ _
        · rw [Finset.disjoint_left]
          intro a han hap
          exact (Finset.mem_filter.1 hap).2 (Finset.mem_filter.1 han).2
        · have hh := hcards; omega
        · exact hp2
        · intro x hx; exact (Finset.mem_filter.1 hx).2
        · intro b hb; exact le_of_not_gt (Finset.mem_filter.1 hb).2
      rw [habs]
      have hcap : 1 + 2 * (2479 / 9500 : ℝ) = 7229 / 4750 := by norm_num
      have hle : (7229 / 4750 : ℝ) ≤ 265992817108290967149603513580192279 / 173505368691348782939000679581693983 := by norm_num
      linarith

/-- Six-entry exponent-three cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_six_three_ultra :
    SafeAgents.Rough.MenuMeanBound (Fin 6) 6 3 (265992817108290967149603513580192279 / 173505368691348782939000679581693983) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_ultra ht hcard hq

/-- Six-entry exponent-three cap uniformly over all action types. -/
lemma universalMenuBound_six_three_ultra :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 6 3 (265992817108290967149603513580192279 / 173505368691348782939000679581693983) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_ultra ht hcard hq

/-- Sharp budget-six exponent-three constant cap. -/
lemma sharpMenuConstant_six_three_le_ultra :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 3 ≤ 265992817108290967149603513580192279 / 173505368691348782939000679581693983 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_six_three_ultra

/-! ## Classification of the symmetric six-entry exponent-three maximum -/

/-- A rational lower endpoint for the unique maximizer on `r ≥ 3`. -/
noncomputable def sixMaximizerLower : ℝ :=
  646771326717 / 182143233001

/-- A rational upper endpoint for the unique maximizer on `r ≥ 3`. -/
noncomputable def sixMaximizerUpper : ℝ :=
  1898114867113 / 534545617936

/-- The exact absolute-coefficient sum at `sixMaximizerUpper`. -/
noncomputable def sixSymWitnessValue : ℝ :=
  19547069085471197455521244790003492217650474912541655141534531 /
    12750424862522472365315973869203905548117093931379283950202691

/-- A rigorous rational upper bound for the true symmetric maximum. -/
noncomputable def sixSymMaxUpperBound : ℝ :=
  265992817108290967149603513580192279 /
    173505368691348782939000679581693983

/-- The absolute-coefficient sum on the symmetric six-entry sign regime. -/
noncomputable def sixValue (r : ℝ) : ℝ :=
  (r ^ 5 + 25 * r ^ 3 - 25 * r ^ 2 - 25) / ((r ^ 2 + 5) * (r ^ 3 + 5))

/-- The derivative polynomial, up to the positive factor `-10 * r`. -/
noncomputable def critSixThree (r : ℝ) : ℝ :=
  4 * r ^ 6 - 9 * r ^ 5 - 50 * r ^ 3 - 225 * r + 100

/-- After `r = x + 3`, division of `critSixThree` by `x` gives this ratio. -/
noncomputable def critSixThreeRatio (x : ℝ) : ℝ :=
  4 * x ^ 5 + 63 * x ^ 4 + 405 * x ^ 3 + 1300 * x ^ 2 + 1980 * x + 612 - 1196 / x

/-- The reduced value at a critical point of the symmetric family. -/
noncomputable def sixReduced (r : ℝ) : ℝ :=
  (r ^ 3 + 15 * r - 10) / (r ^ 3 + 3 * r + 2)

lemma sixMaximizer_interval_width :
    sixMaximizerUpper - sixMaximizerLower = 1 / 97363867037380372705936 := by
  norm_num [sixMaximizerUpper, sixMaximizerLower]

lemma three_lt_sixMaximizerLower : (3 : ℝ) < sixMaximizerLower := by
  norm_num [sixMaximizerLower]

lemma three_le_sixMaximizerLower : (3 : ℝ) ≤ sixMaximizerLower :=
  three_lt_sixMaximizerLower.le

lemma one_le_symFSix_of_three_le {r : ℝ} (hr : 3 ≤ r) : 1 ≤ symFSix r := by
  have hr0 : 0 < r := by linarith
  have hpoly : 0 ≤ 2 * r ^ 3 - 3 * r ^ 2 - 5 := by
    rw [show 2 * r ^ 3 - 3 * r ^ 2 - 5 =
      2 * (r - 3) ^ 3 + 15 * (r - 3) ^ 2 + 36 * (r - 3) + 22 by ring]
    positivity
  rw [symFSix, le_div_iff₀ (symDenSix_pos hr0)]
  unfold symNumSix symDenSix
  nlinarith

lemma coeffSum_expression_eq_sixValue (r : ℝ) :
    (2 * symNumSix r - symDenSix r) / symDenSix r = sixValue r := by
  unfold sixValue symNumSix symDenSix
  ring

/-- On `r ≥ 3`, the original six-action coefficient sum is `sixValue`. -/
lemma coeffSum_sixQOf_of_three_le {r : ℝ} (hr : 3 ≤ r) :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 3
      (sixQOf r) a|) = sixValue r := by
  have hr0 : 0 < r := by linarith
  rw [coeffSum_sixQOf hr0 (one_le_symFSix_of_three_le hr),
    coeffSum_expression_eq_sixValue]

lemma sixValue_den_pos {r : ℝ} (hr : 0 < r) :
    0 < (r ^ 2 + 5) * (r ^ 3 + 5) := by
  positivity

lemma hasDerivAt_sixValue {r : ℝ} (hr : 0 < r) :
    HasDerivAt sixValue
      (-10 * r * critSixThree r / ((r ^ 2 + 5) * (r ^ 3 + 5)) ^ 2) r := by
  have hN : HasDerivAt (fun x : ℝ => x ^ 5 + 25 * x ^ 3 - 25 * x ^ 2 - 25)
      (5 * r ^ 4 + 75 * r ^ 2 - 50 * r) r := by
    convert (((hasDerivAt_pow 5 r).add ((hasDerivAt_pow 3 r).const_mul 25)).sub
      ((hasDerivAt_pow 2 r).const_mul 25) |>.sub_const 25) using 1
    (norm_num; ring)
  have hD : HasDerivAt (fun x : ℝ => (x ^ 2 + 5) * (x ^ 3 + 5))
      (5 * r ^ 4 + 15 * r ^ 2 + 10 * r) r := by
    convert ((hasDerivAt_pow 2 r).add_const (5 : ℝ)).mul
      ((hasDerivAt_pow 3 r).add_const (5 : ℝ)) using 1
    (norm_num; ring)
  have hDne : (r ^ 2 + 5) * (r ^ 3 + 5) ≠ 0 := by positivity
  unfold sixValue
  convert hN.div hD hDne using 1
  unfold critSixThree
  field_simp [hDne]
  ring

lemma strictMonoOn_critSixThreeRatio : StrictMonoOn critSixThreeRatio (Ioi 0) := by
  intro a ha b hb hab
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h4 : a ^ 4 < b ^ 4 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have h5 : a ^ 5 < b ^ 5 := pow_lt_pow_left₀ hab ha.le (by norm_num)
  have hinv : 1196 / b < 1196 / a :=
    (div_lt_div_iff_of_pos_left (by norm_num) hb ha).2 hab
  unfold critSixThreeRatio
  linarith

lemma critSixThree_add_three_eq_mul {x : ℝ} (hx : x ≠ 0) :
    critSixThree (x + 3) = x * critSixThreeRatio x := by
  unfold critSixThree critSixThreeRatio
  field_simp [hx]
  ring

lemma critSixThree_ratio_eq_zero_of_root {r : ℝ} (hr : 3 < r)
    (hroot : critSixThree r = 0) : critSixThreeRatio (r - 3) = 0 := by
  have hne : r - 3 ≠ 0 := by linarith
  have hmul : (r - 3) * critSixThreeRatio (r - 3) = 0 := by
    calc
      (r - 3) * critSixThreeRatio (r - 3) = critSixThree (r - 3 + 3) :=
        (critSixThree_add_three_eq_mul hne).symm
      _ = critSixThree r := by rw [show r - 3 + 3 = r by ring]
      _ = 0 := hroot
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma critSixThree_neg_of_lt_root {r r₀ : ℝ} (hr : 3 < r) (hr₀ : 3 < r₀)
    (h : r < r₀) (hroot : critSixThree r₀ = 0) : critSixThree r < 0 := by
  have hratio := critSixThree_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critSixThreeRatio (r - 3) < critSixThreeRatio (r₀ - 3) :=
    strictMonoOn_critSixThreeRatio
      (show r - 3 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r₀ - 3 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critSixThree r = (r - 3) * critSixThreeRatio (r - 3) := by
    calc
      critSixThree r = critSixThree (r - 3 + 3) := by rw [show r - 3 + 3 = r by ring]
      _ = (r - 3) * critSixThreeRatio (r - 3) :=
        critSixThree_add_three_eq_mul (by linarith)
  rw [hfactor]
  exact mul_neg_of_pos_of_neg (by linarith) hlt

lemma critSixThree_pos_of_root_lt {r r₀ : ℝ} (_hr : 3 < r) (hr₀ : 3 < r₀)
    (h : r₀ < r) (hroot : critSixThree r₀ = 0) : 0 < critSixThree r := by
  have hratio := critSixThree_ratio_eq_zero_of_root hr₀ hroot
  have hlt : critSixThreeRatio (r₀ - 3) < critSixThreeRatio (r - 3) :=
    strictMonoOn_critSixThreeRatio
      (show r₀ - 3 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (show r - 3 ∈ Set.Ioi (0 : ℝ) by simp only [Set.mem_Ioi]; linarith)
      (by linarith)
  rw [hratio] at hlt
  have hfactor : critSixThree r = (r - 3) * critSixThreeRatio (r - 3) := by
    calc
      critSixThree r = critSixThree (r - 3 + 3) := by rw [show r - 3 + 3 = r by ring]
      _ = (r - 3) * critSixThreeRatio (r - 3) :=
        critSixThree_add_three_eq_mul (by linarith)
  rw [hfactor]
  exact mul_pos (by linarith) hlt

lemma three_lt_of_critSixThree_eq_zero {r : ℝ} (hr : 3 ≤ r)
    (hroot : critSixThree r = 0) : 3 < r := by
  by_contra! h
  have heq : r = 3 := le_antisymm h hr
  subst r
  norm_num [critSixThree] at hroot

/-- `critSixThree` has at most one root on the closed half-line `r ≥ 3`. -/
lemma critSixThree_root_unique_on_Ici {r r₀ : ℝ} (hr : 3 ≤ r) (hr₀ : 3 ≤ r₀)
    (hroot : critSixThree r = 0) (hroot₀ : critSixThree r₀ = 0) : r = r₀ := by
  have hr3 : 3 < r := three_lt_of_critSixThree_eq_zero hr hroot
  have hr₀3 : 3 < r₀ := three_lt_of_critSixThree_eq_zero hr₀ hroot₀
  rcases lt_trichotomy r r₀ with h | h | h
  · have hneg := critSixThree_neg_of_lt_root hr3 hr₀3 h hroot₀
    linarith
  · exact h
  · have hpos := critSixThree_pos_of_root_lt hr3 hr₀3 h hroot₀
    linarith

lemma critSixThree_maximizerLower_neg : critSixThree sixMaximizerLower < 0 := by
  norm_num [critSixThree, sixMaximizerLower]

lemma critSixThree_maximizerUpper_pos : 0 < critSixThree sixMaximizerUpper := by
  norm_num [critSixThree, sixMaximizerUpper]

/-- The critical polynomial has a root in an interval of width about `10⁻²³`. -/
lemma exists_critSixThree_root :
    ∃ r ∈ Ioo sixMaximizerLower sixMaximizerUpper, critSixThree r = 0 := by
  have hcont : ContinuousOn critSixThree
      (Icc sixMaximizerLower sixMaximizerUpper) := by
    unfold critSixThree
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critSixThree sixMaximizerLower)
      (critSixThree sixMaximizerUpper) :=
    ⟨critSixThree_maximizerLower_neg.le, critSixThree_maximizerUpper_pos.le⟩
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [sixMaximizerLower, sixMaximizerUpper] :
      sixMaximizerLower ≤ sixMaximizerUpper) hcont hzero
  have hlowne : critSixThree sixMaximizerLower ≠ 0 :=
    ne_of_lt critSixThree_maximizerLower_neg
  have hupne : critSixThree sixMaximizerUpper ≠ 0 :=
    ne_of_gt critSixThree_maximizerUpper_pos
  have hrlow : r ≠ sixMaximizerLower := by
    intro h
    subst r
    exact hlowne hreq
  have hrhigh : r ≠ sixMaximizerUpper := by
    intro h
    subst r
    exact hupne hreq
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm hrlow)
  · exact lt_of_le_of_ne hr.2 hrhigh

/-- There is exactly one critical root on `r ≥ 3`. -/
theorem exists_unique_critSixThree_root_on_Ici :
    ∃! r : ℝ, r ∈ Set.Ici 3 ∧ critSixThree r = 0 := by
  obtain ⟨r, hr, hroot⟩ := exists_critSixThree_root
  have hr3 : 3 ≤ r := three_le_sixMaximizerLower.trans hr.1.le
  refine ⟨r, ⟨hr3, hroot⟩, ?_⟩
  intro y hy
  exact critSixThree_root_unique_on_Ici hy.1 hr3 hy.2 hroot

lemma continuousOn_sixValue_Ici : ContinuousOn sixValue (Set.Ici 3) := by
  intro r hr
  change 3 ≤ r at hr
  exact (hasDerivAt_sixValue (r := r) (by linarith : 0 < r)).continuousAt.continuousWithinAt

lemma deriv_sixValue_pos_of_lt_root {r r₀ : ℝ} (hr : 3 < r) (hr₀ : 3 < r₀)
    (h : r < r₀) (hroot : critSixThree r₀ = 0) : 0 < deriv sixValue r := by
  rw [(hasDerivAt_sixValue (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critSixThree_neg_of_lt_root hr hr₀ h hroot
  have hnum : 0 < -10 * r * critSixThree r := by
    have hpos : 0 < (10 * r) * (-critSixThree r) :=
      mul_pos (by positivity) (neg_pos.mpr hcrit)
    nlinarith
  exact div_pos hnum (sq_pos_of_pos (sixValue_den_pos (by linarith)))

lemma deriv_sixValue_neg_of_root_lt {r r₀ : ℝ} (hr : 3 < r) (hr₀ : 3 < r₀)
    (h : r₀ < r) (hroot : critSixThree r₀ = 0) : deriv sixValue r < 0 := by
  rw [(hasDerivAt_sixValue (r := r) (by linarith : 0 < r)).deriv]
  have hcrit := critSixThree_pos_of_root_lt hr hr₀ h hroot
  have hnum : -10 * r * critSixThree r < 0 := by
    have hpos : 0 < (10 * r) * critSixThree r := mul_pos (by positivity) hcrit
    nlinarith
  exact div_neg_of_neg_of_pos hnum (sq_pos_of_pos (sixValue_den_pos (by linarith)))

/-- The symmetric sum has a unique global maximizer on `r ≥ 3`. -/
theorem exists_sixValue_unique_maximizer :
    ∃ r₀ ∈ Ioo sixMaximizerLower sixMaximizerUpper,
      critSixThree r₀ = 0 ∧
      IsMaxOn sixValue (Set.Ici 3) r₀ ∧
      ∀ r ∈ Set.Ici 3, r ≠ r₀ → sixValue r < sixValue r₀ := by
  obtain ⟨r₀, hr₀, hroot⟩ := exists_critSixThree_root
  have hr₀3 : 3 < r₀ := three_lt_sixMaximizerLower.trans hr₀.1
  have hleft : StrictMonoOn sixValue (Icc 3 r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 3 r₀)
    · exact continuousOn_sixValue_Ici.mono (fun _ hr => hr.1)
    · intro r hr
      rw [interior_Icc] at hr
      exact deriv_sixValue_pos_of_lt_root hr.1 hr₀3 hr.2 hroot
  have hright : StrictAntiOn sixValue (Set.Ici r₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici r₀)
    · apply continuousOn_sixValue_Ici.mono
      intro r hr
      change r₀ ≤ r at hr
      change 3 ≤ r
      linarith
    · intro r hr
      rw [interior_Ici] at hr
      change r₀ < r at hr
      exact deriv_sixValue_neg_of_root_lt (by linarith) hr₀3 hr hroot
  have hroot_left : r₀ ∈ Icc 3 r₀ := ⟨hr₀3.le, le_rfl⟩
  have hroot_right : r₀ ∈ Set.Ici r₀ := Set.mem_Ici.mpr le_rfl
  refine ⟨r₀, hr₀, hroot, ?_, ?_⟩
  · rw [isMaxOn_iff]
    intro r hr
    by_cases h : r ≤ r₀
    · exact hleft.monotoneOn ⟨hr, h⟩ hroot_left h
    · have hle : r₀ ≤ r := (not_le.mp h).le
      exact hright.antitoneOn hroot_right hle hle
  · intro r hr hne
    by_cases h : r < r₀
    · exact hleft ⟨hr, h.le⟩ hroot_left h
    · have hle : r₀ ≤ r := not_lt.mp h
      have hlt : r₀ < r := lt_of_le_of_ne hle (Ne.symm hne)
      exact hright hroot_right hlt.le hlt

/-- At a critical point, the symmetric value reduces to `sixReduced`. -/
lemma sixValue_eq_sixReduced_of_crit_eq_zero {r : ℝ} (hr : 0 < r)
    (hroot : critSixThree r = 0) : sixValue r = sixReduced r := by
  have hD : (r ^ 2 + 5) * (r ^ 3 + 5) ≠ 0 := by positivity
  have hE : r ^ 3 + 3 * r + 2 ≠ 0 := by positivity
  unfold sixValue sixReduced
  rw [div_eq_div_iff hD hE]
  unfold critSixThree at hroot
  linear_combination 2 * hroot

/-- The reduced critical-value function is strictly decreasing on `r ≥ 3`. -/
lemma strictAntiOn_sixReduced : StrictAntiOn sixReduced (Set.Ici 3) := by
  intro a ha b hb hab
  change 3 ≤ a at ha
  change 3 ≤ b at hb
  have ha3 : 0 ≤ a - 3 := by linarith
  have hb3 : 0 ≤ b - 3 := by linarith
  have haD : 0 < a ^ 3 + 3 * a + 2 := by positivity
  have hbD : 0 < b ^ 3 + 3 * b + 2 := by positivity
  have hQ : 0 < a ^ 2 * b - a ^ 2 + a * b ^ 2 - a * b - b ^ 2 - 5 := by
    have hQeq : a ^ 2 * b - a ^ 2 + a * b ^ 2 - a * b - b ^ 2 - 5 =
        (a - 3) ^ 2 * (b - 3) + 2 * (a - 3) ^ 2 +
          (a - 3) * (b - 3) ^ 2 + 11 * (a - 3) * (b - 3) +
          18 * (a - 3) + 2 * (b - 3) ^ 2 + 18 * (b - 3) + 22 := by
      ring
    rw [hQeq]
    positivity
  have hfactor : 0 < (b - a) *
      (a ^ 2 * b - a ^ 2 + a * b ^ 2 - a * b - b ^ 2 - 5) :=
    mul_pos (sub_pos.mpr hab) hQ
  unfold sixReduced
  rw [div_lt_div_iff₀ hbD haD]
  nlinarith [hfactor]

lemma sixValue_sixMaximizerUpper :
    sixValue sixMaximizerUpper = sixSymWitnessValue := by
  norm_num [sixValue, sixMaximizerUpper, sixSymWitnessValue]

lemma sixReduced_sixMaximizerLower :
    sixReduced sixMaximizerLower = sixSymMaxUpperBound := by
  norm_num [sixReduced, sixMaximizerLower, sixSymMaxUpperBound]

lemma sixSymWitnessValue_lt_maxUpperBound :
    sixSymWitnessValue < sixSymMaxUpperBound := by
  norm_num [sixSymWitnessValue, sixSymMaxUpperBound]

/-- Strict rational bounds for the value at the unique symmetric maximizer. -/
theorem exists_sixValue_unique_maximizer_value_bounds :
    ∃ r₀ ∈ Ioo sixMaximizerLower sixMaximizerUpper,
      critSixThree r₀ = 0 ∧
      IsMaxOn sixValue (Set.Ici 3) r₀ ∧
      (∀ r ∈ Set.Ici 3, r ≠ r₀ → sixValue r < sixValue r₀) ∧
      sixSymWitnessValue < sixValue r₀ ∧
      sixValue r₀ < sixSymMaxUpperBound := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ := exists_sixValue_unique_maximizer
  have hr₀3 : 3 < r₀ := three_lt_sixMaximizerLower.trans hr₀.1
  refine ⟨r₀, hr₀, hroot, hmax, hunique, ?_, ?_⟩
  · have hUpperIci : sixMaximizerUpper ∈ Set.Ici (3 : ℝ) := by
      change 3 ≤ sixMaximizerUpper
      norm_num [sixMaximizerUpper]
    have hne : sixMaximizerUpper ≠ r₀ := ne_of_gt hr₀.2
    have hlt := hunique sixMaximizerUpper hUpperIci hne
    rwa [sixValue_sixMaximizerUpper] at hlt
  · calc
      sixValue r₀ = sixReduced r₀ :=
        sixValue_eq_sixReduced_of_crit_eq_zero (by linarith) hroot
      _ < sixReduced sixMaximizerLower :=
        strictAntiOn_sixReduced three_le_sixMaximizerLower hr₀3.le hr₀.1
      _ = sixSymMaxUpperBound := sixReduced_sixMaximizerLower

/-- The exact rational bracket for the symmetric maximum has width below `10⁻²³`. -/
lemma sixSymMax_bracket_width_lt_1e_23 :
    sixSymMaxUpperBound - sixSymWitnessValue < (1 : ℝ) / 10 ^ 23 := by
  norm_num [sixSymWitnessValue, sixSymMaxUpperBound]

/-- Exact rational certificate for the original coefficient sum at the upper endpoint. -/
lemma coeffSum_sixQOf_sixMaximizerUpper :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 3
      (sixQOf sixMaximizerUpper) a|) = sixSymWitnessValue := by
  rw [coeffSum_sixQOf_of_three_le
    (by norm_num [sixMaximizerUpper] : (3 : ℝ) ≤ sixMaximizerUpper),
    sixValue_sixMaximizerUpper]

/-- The improved symmetric endpoint value lower-bounds every sharp constant
with budget at least six. -/
theorem sixSymWitnessValue_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) :
    sixSymWitnessValue ≤ sharpMenuConstant K 3 := by
  have h := sixQOf_le_sharpMenuConstant hK (r := sixMaximizerUpper)
    (by norm_num [sixMaximizerUpper])
    (one_le_symFSix_of_three_le (by norm_num [sixMaximizerUpper]))
  rwa [coeffSum_expression_eq_sixValue, sixValue_sixMaximizerUpper] at h

/-- The ultra-tight universal cap and symmetric witness bracket the sharp constant. -/
theorem sharpMenuConstant_six_three_bracket_ultra :
    sixSymWitnessValue ≤ sharpMenuConstant 6 3 ∧
      sharpMenuConstant 6 3 ≤ sixSymMaxUpperBound :=
  ⟨sixSymWitnessValue_le_sharpMenuConstant (by norm_num), by
    simpa [sixSymMaxUpperBound] using sharpMenuConstant_six_three_le_ultra⟩

/-- The full sharp-constant bracket has width below `10⁻²³`. -/
lemma sharpMenuConstant_six_three_bracket_width_ultra_lt_1e_23 :
    sixSymMaxUpperBound - sixSymWitnessValue < (1 : ℝ) / 10 ^ 23 :=
  sixSymMax_bracket_width_lt_1e_23

/-- The new universal cap strictly improves the audited near-optimal cap. -/
lemma ultraCap_lt_nearOptimalCap :
    sixSymMaxUpperBound < (191631546558560277 / 125000000000000000 : ℝ) := by
  norm_num [sixSymMaxUpperBound]

end SafeAgents.Rough.Cap4.SixSymmetricThreeUltra
