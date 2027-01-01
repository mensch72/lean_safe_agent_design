import Trial.Rules.RoughCapFourSixThreeBelow

/-!
# Near-optimal six-entry exponent-three cap

The positive five-ratio scalar bound is sharpened to
`cPos = 316631546558560277 / 250000000000000000 = 1.266526186234241108`.
The resulting absolute-coefficient cap is
`191631546558560277 / 125000000000000000 = 1.533052372468482216`.

The symmetric witness at `r = 17754470370948371 / 5000000000000000 = 3.5508940741896742` has value
`1399612463650249056773728036444562968081751422654085012520415746525182963545863617 / 912958023343082801755590601176073779349657411185585012520415746525182963545863617`.  The exact bracket width is
`17604132273408838028123092410072245745587920754168956328190518299720366115741909 / 114119752917885350219448825147009222418707176398198126565051968315647870443232952125000000000000000 ≈ 1.542601681417577e-19`, hence below `10⁻¹⁸`.
All certificates are exact rational identities; no numerical approximation is
used in the Lean proofs.
-/

namespace SafeAgents.Rough.Cap4.SixThreeNearOptimal

open scoped Real
open Finset
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap4.SixThreeWitness.M6

variable {A : Type} [DecidableEq A]

/-- Exact square certificate for the sharpened five-ratio positive scalar bound. -/
lemma positive_keyPoly_nearOptimal_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ 7915788663964006925 * t ^ 5 + 4083157732792801385 * t ^ 3 -
      2166842267207198615 * t ^ 2 + 66631546558560277 := by
  have hcert : 7915788663964006925 * t ^ 5 + 4083157732792801385 * t ^ 3 -
      2166842267207198615 * t ^ 2 + 66631546558560277 =
      (7915788663964006925 * t ^ 3 +
        (8916952743255701019647119952317374551 / 2000000000000000000) * t ^ 2 +
        (2386618661344588390479410722351126775766570632309458352039 / 400000000000000000000000000000000000000) * t +
        (8401470909439979252223350590629927435223756036377369543513602996304277982719 / 10000000000000000000000000000000000000000000000000000000000)) *
        (t - 28161921451520722363 / 100000000000000000000) ^ 2 +
        (69074845091039041121936278398865380158027751960341954519480657303439310844997 / 800000000000000000000000000000000000000000000000000000000000000000000000000000) * t +
        562023674452365666231484268990511264150506044200812681846004134861270158433781923699054635432089 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
    ring
  rw [hcert]
  have hQ : 0 ≤ 7915788663964006925 * t ^ 3 +
      (8916952743255701019647119952317374551 / 2000000000000000000) * t ^ 2 +
      (2386618661344588390479410722351126775766570632309458352039 / 400000000000000000000000000000000000000) * t +
      (8401470909439979252223350590629927435223756036377369543513602996304277982719 / 10000000000000000000000000000000000000000000000000000000000) := by
    positivity
  have hprod : 0 ≤ (7915788663964006925 * t ^ 3 +
      (8916952743255701019647119952317374551 / 2000000000000000000) * t ^ 2 +
      (2386618661344588390479410722351126775766570632309458352039 / 400000000000000000000000000000000000000) * t +
      (8401470909439979252223350590629927435223756036377369543513602996304277982719 / 10000000000000000000000000000000000000000000000000000000000)) *
      (t - 28161921451520722363 / 100000000000000000000) ^ 2 := mul_nonneg hQ (sq_nonneg _)
  have hlin : 0 ≤ (69074845091039041121936278398865380158027751960341954519480657303439310844997 / 800000000000000000000000000000000000000000000000000000000000000000000000000000 : ℝ) * t :=
    mul_nonneg (by norm_num) ht
  have hc : (0 : ℝ) ≤ 562023674452365666231484268990511264150506044200812681846004134861270158433781923699054635432089 / 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by norm_num
  linarith

/-- Scalar positive bound for five ratios. -/
lemma normalized_five_le_nearOptimal {t : ℝ} (ht : 0 ≤ t) :
    3 / (1 + 5 * t ^ 3) - 2 / (1 + 5 * t ^ 2) ≤
      316631546558560277 / 250000000000000000 := by
  have h₃ : 0 < 1 + 5 * t ^ 3 := by positivity
  have h₂ : 0 < 1 + 5 * t ^ 2 := by positivity
  have hg : 3 / (1 + 5 * t ^ 3) - 2 / (1 + 5 * t ^ 2) =
      (1 + 15 * t ^ 2 - 10 * t ^ 3) / ((1 + 5 * t ^ 3) * (1 + 5 * t ^ 2)) := by
    field_simp [h₃.ne', h₂.ne']
    ring
  rw [hg, div_le_iff₀ (mul_pos h₃ h₂)]
  nlinarith [positive_keyPoly_nearOptimal_nonneg ht]

/-- Power-mean relaxation for five ratios. -/
lemma ratio_le_of_power_mean_five_nearOptimal {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ 3 ≤ 5 * Y ^ 2) :
    3 / (1 + Y) - 2 / (1 + X) ≤ 316631546558560277 / 250000000000000000 := by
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
    _ ≤ 316631546558560277 / 250000000000000000 := normalized_five_le_nearOptimal ht

/-- Positive coefficient bound for at most five normalized ratios. -/
lemma normalized_pos_sum_le_nearOptimal {s : Finset A} (hcard : s.card ≤ 5)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) :
    3 / (1 + ∑ a ∈ s, f a ^ 3) - 2 / (1 + ∑ a ∈ s, f a ^ 2) ≤
      316631546558560277 / 250000000000000000 := by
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
  exact ratio_le_of_power_mean_five_nearOptimal hX hY hpow

/-- Every exponent-three coefficient on a menu of cardinality at most six is
at most `316631546558560277 / 250000000000000000`. -/
lemma menuCoeff_three_le_nearOptimal {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) {a : A}
    (ha : a ∈ t) : SafeAgents.Rough.menuCoeff t 3 q a ≤ 316631546558560277 / 250000000000000000 := by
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
  exact normalized_pos_sum_le_nearOptimal hcardErase hratio


/-- Six-entry exponent-three absolute-coefficient cap `191631546558560277 / 125000000000000000`. -/
lemma sum_abs_menuCoeff_three_le_nearOptimal {t : Finset A} (ht : t.Nonempty)
    (hcard : t.card ≤ 6) {q : A → ℝ} (hq : ∀ a ∈ t, 0 < q a) :
    (∑ a ∈ t, |SafeAgents.Rough.menuCoeff t 3 q a|) ≤ 191631546558560277 / 125000000000000000 := by
  classical
  let f : A → ℝ := fun a => SafeAgents.Rough.menuCoeff t 3 q a
  let n : Finset A := t.filter fun a => f a < 0
  let p : Finset A := t.filter fun a => ¬ f a < 0
  change (∑ a ∈ t, |f a|) ≤ 191631546558560277 / 125000000000000000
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
    have hle : (7 / 5 : ℝ) ≤ 191631546558560277 / 125000000000000000 := by norm_num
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
      have hfa : f a ≤ 316631546558560277 / 250000000000000000 := by
        dsimp [f]
        exact menuCoeff_three_le_nearOptimal ht hcard hq hat
      have hcap : 2 * (316631546558560277 / 250000000000000000 : ℝ) - 1 = 191631546558560277 / 125000000000000000 := by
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
      have hle : (7229 / 4750 : ℝ) ≤ 191631546558560277 / 125000000000000000 := by norm_num
      linarith

/-- Six-entry exponent-three cap packaged as a finite menu-mean bound. -/
lemma menuMeanBound_fin_six_three_nearOptimal :
    SafeAgents.Rough.MenuMeanBound (Fin 6) 6 3 (191631546558560277 / 125000000000000000) := by
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_nearOptimal ht hcard hq

/-- Six-entry exponent-three cap uniformly over all action types. -/
lemma universalMenuBound_six_three_nearOptimal :
    SafeAgents.Rough.Cap3.SharpBudget.UniversalMenuBound 6 3 (191631546558560277 / 125000000000000000) := by
  classical
  intro Ar
  apply SafeAgents.Rough.Cap3.Bridge.menuMeanBound_of_coeffBound
  intro t ht hcard q hq
  exact sum_abs_menuCoeff_three_le_nearOptimal ht hcard hq

/-- Sharp budget-six exponent-three constant cap. -/
lemma sharpMenuConstant_six_three_le_nearOptimal :
    SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 3 ≤ 191631546558560277 / 125000000000000000 :=
  SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant_le_of_bound (by norm_num)
    universalMenuBound_six_three_nearOptimal


/-- The sharpened symmetric six-entry witness has the stated exact value. -/
lemma coeffSum_sixQ_nearOptimal :
    (∑ a : Fin 6, |menuCoeff (Finset.univ : Finset (Fin 6)) 3
      (sixQOf (17754470370948371 / 5000000000000000 : ℝ)) a|) = (1399612463650249056773728036444562968081751422654085012520415746525182963545863617 / 912958023343082801755590601176073779349657411185585012520415746525182963545863617 : ℝ) := by
  rw [coeffSum_sixQOf (by norm_num)
    (by norm_num [symFSix, symNumSix, symDenSix])]
  norm_num [symNumSix, symDenSix]

/-- The sharpened symmetric witness lower-bounds every budget `K ≥ 6`. -/
theorem sixWitnessNearOptimal_le_sharpMenuConstant {K : ℕ} (hK : 6 ≤ K) :
    (1399612463650249056773728036444562968081751422654085012520415746525182963545863617 / 912958023343082801755590601176073779349657411185585012520415746525182963545863617 : ℝ) ≤
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant K 3 := by
  have h := sixQOf_le_sharpMenuConstant hK (r := (17754470370948371 / 5000000000000000 : ℝ))
    (by norm_num) (by norm_num [symFSix, symNumSix, symDenSix])
  have hv : (2 * symNumSix (17754470370948371 / 5000000000000000 : ℝ) - symDenSix (17754470370948371 / 5000000000000000 : ℝ)) /
      symDenSix (17754470370948371 / 5000000000000000 : ℝ) = (1399612463650249056773728036444562968081751422654085012520415746525182963545863617 / 912958023343082801755590601176073779349657411185585012520415746525182963545863617 : ℝ) := by
    norm_num [symNumSix, symDenSix]
  rwa [hv] at h

/-- Exact near-optimal bracket for the budget-six exponent-three constant. -/
lemma sharpMenuConstant_six_three_bracket_nearOptimal :
    (1399612463650249056773728036444562968081751422654085012520415746525182963545863617 / 912958023343082801755590601176073779349657411185585012520415746525182963545863617 : ℝ) ≤
        SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 3 ∧
      SafeAgents.Rough.Cap3.SharpBudget.sharpMenuConstant 6 3 ≤
        (191631546558560277 / 125000000000000000 : ℝ) :=
  ⟨sixWitnessNearOptimal_le_sharpMenuConstant (by norm_num),
    sharpMenuConstant_six_three_le_nearOptimal⟩

/-- Exact width of the near-optimal six-entry exponent-three bracket. -/
lemma six_three_bracket_width_nearOptimal :
    (191631546558560277 / 125000000000000000 : ℝ) - (1399612463650249056773728036444562968081751422654085012520415746525182963545863617 / 912958023343082801755590601176073779349657411185585012520415746525182963545863617 : ℝ) = (17604132273408838028123092410072245745587920754168956328190518299720366115741909 / 114119752917885350219448825147009222418707176398198126565051968315647870443232952125000000000000000 : ℝ) := by
  norm_num

/-- The near-optimal bracket width is below `10⁻¹⁸`. -/
lemma six_three_bracket_width_nearOptimal_lt_1e18 :
    (191631546558560277 / 125000000000000000 : ℝ) - (1399612463650249056773728036444562968081751422654085012520415746525182963545863617 / 912958023343082801755590601176073779349657411185585012520415746525182963545863617 : ℝ) < 1 / 1000000000000000000 := by
  norm_num

/-- Exact improvement over the previous six-entry cap. -/
lemma previous_cap_sub_nearOptimal_cap :
    (766526187 / 500000000 : ℝ) - (191631546558560277 / 125000000000000000 : ℝ) =
      (191439723 / 125000000000000000 : ℝ) := by
  norm_num

/-- The new cap is strictly below the previous audited cap. -/
lemma nearOptimalCap_lt_previous_cap :
    (191631546558560277 / 125000000000000000 : ℝ) < 766526187 / 500000000 := by
  norm_num

end SafeAgents.Rough.Cap4.SixThreeNearOptimal
