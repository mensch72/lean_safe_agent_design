import RevealingGoals.InfoBasic
import RevealingGoals.InfoKL
import RevealingGoals.Analytic

/-!
# Theorem 2: the satisfaction floor, and the decoder route (Remark 2)
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

variable {𝒢 Ξ : Type*} [Fintype 𝒢] [Fintype Ξ]

/-! ### Local helpers -/

namespace SatFloorAux

variable {Ω α : Type*} [Fintype Ω] [Fintype α]

/-- A probability is nonnegative. -/
theorem prob_nonneg (μ : FinProb Ω) (E : Ω → Prop) : 0 ≤ μ.prob E :=
  Finset.sum_nonneg fun ω _ => by split_ifs <;> simp [μ.nonneg]

/-- A probability is at most one. -/
theorem prob_le_one (μ : FinProb Ω) (E : Ω → Prop) : μ.prob E ≤ 1 := by
  rw [← μ.sum_one]
  exact Finset.sum_le_sum fun ω _ => by split_ifs <;> simp [μ.nonneg]

/-- The mass of a point is at most the mass of its image. -/
theorem p_le_law (μ : FinProb Ω) (X : Ω → α) (ω : Ω) : μ.p ω ≤ μ.law X (X ω) := by
  unfold FinProb.law
  have h := Finset.single_le_sum (f := fun ω' => if X ω' = X ω then μ.p ω' else 0)
    (fun ω' _ => by split_ifs <;> simp [μ.nonneg]) (Finset.mem_univ ω)
  simpa using h

/-- A point whose image has zero mass has zero mass. -/
theorem p_eq_zero_of_law (μ : FinProb Ω) (X : Ω → α) (ω : Ω) (h : μ.law X (X ω) = 0) :
    μ.p ω = 0 :=
  le_antisymm (h ▸ p_le_law μ X ω) (μ.nonneg ω)

/-- The law of a Boolean random variable is the Bernoulli law of its success probability. -/
theorem law_bool_eq_bernoulli (μ : FinProb Ω) (b : Ω → Bool) (x : ℝ) (h0 : 0 ≤ x)
    (h1 : x ≤ 1) (h : μ.law b true = x) : μ.law b = (bernoulli x h0 h1).p := by
  have hs := μ.law_sum_one b
  rw [Fintype.sum_bool] at hs
  funext c
  cases c
  · simp only [bernoulli, Bool.false_eq_true, ite_false]
    linarith
  · simpa [bernoulli] using h

end SatFloorAux

/-- Efficacy is a probability. -/
theorem efficacy_bounds (prior : FinProb 𝒢) (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ) :
    0 ≤ efficacy prior P sat ∧ efficacy prior P sat ≤ 1 :=
  ⟨SatFloorAux.prob_nonneg _ _, SatFloorAux.prob_le_one _ _⟩

/-- `K(ξ) ≤ N`. -/
theorem satCount_le_card (sat : 𝒢 → Finset Ξ) (ξ : Ξ) :
    (satCount sat ξ : ℝ) ≤ Fintype.card 𝒢 := by
  unfold satCount
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_univ).le

/-- Specificity lies between `0` and the number of goals. -/
theorem specificity_bounds (prior : FinProb 𝒢) (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ) :
    0 ≤ specificity prior P sat ∧ specificity prior P sat ≤ Fintype.card 𝒢 := by
  unfold specificity FinProb.expect
  constructor
  · exact Finset.sum_nonneg fun ω _ => mul_nonneg ((joint prior P).nonneg ω) (Nat.cast_nonneg _)
  · calc ∑ ω, (joint prior P).p ω * (satCount sat ω.2 : ℝ)
        ≤ ∑ ω, (joint prior P).p ω * (Fintype.card 𝒢 : ℝ) :=
          Finset.sum_le_sum fun ω _ =>
            mul_le_mul_of_nonneg_left (satCount_le_card sat ω.2) ((joint prior P).nonneg ω)
      _ = Fintype.card 𝒢 := by rw [← Finset.sum_mul, (joint prior P).sum_one, one_mul]

/-- Specificity is the trajectory-marginal mean of `K(ξ)`. -/
theorem specificity_eq_sum_law (prior : FinProb 𝒢) (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ) :
    specificity prior P sat =
      ∑ ξ, (joint prior P).law Prod.snd ξ * (satCount sat ξ : ℝ) := by
  unfold specificity FinProb.expect
  rw [FinProb.sum_law_mul]

/-- Efficacy as an expectation of the satisfaction indicator. -/
theorem efficacy_eq_sum (prior : FinProb 𝒢) (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ) :
    efficacy prior P sat =
      ∑ gξ : 𝒢 × Ξ, (joint prior P).p gξ * (if gξ.2 ∈ sat gξ.1 then (1 : ℝ) else 0) := by
  unfold efficacy FinProb.prob
  refine Finset.sum_congr rfl fun gξ _ => ?_
  split_ifs <;> simp

/-- **Theorem 2 (satisfaction floor).** Under the uniform prior, for any finite family of
trajectory goals, possibly overlapping, `d(P̄ ‖ K̄/N) ≤ Rev`. -/
theorem sat_floor [Nonempty 𝒢] (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ) :
    dbin (efficacy (uniform 𝒢) P sat) (specificity (uniform 𝒢) P sat / Fintype.card 𝒢) ≤
      Rev (uniform 𝒢) P := by
  have hN : (0 : ℝ) < Fintype.card 𝒢 := by exact_mod_cast Fintype.card_pos
  -- the joint law `μ` and the product of its marginals `ν`, both on `𝒢 × Ξ`
  let μ : FinProb (𝒢 × Ξ) := joint (uniform 𝒢) P
  let ν : FinProb (𝒢 × Ξ) := joint (uniform 𝒢) (fun _ => μ.map Prod.snd)
  have hνp : ∀ g ξ, ν.p (g, ξ) = 1 / (Fintype.card 𝒢 : ℝ) * μ.law Prod.snd ξ := fun _ _ => rfl
  -- Step 1: revelation is the relative entropy between `μ` and `ν`
  have hRev : Rev (uniform 𝒢) P = klDiv μ.p ν.p := by
    unfold Rev
    rw [MI_eq_klDiv]
    congr 1
    · funext gξ
      rw [joint_law_pair]
      rfl
    · funext gξ
      rw [joint_law_fst]
      rfl
  -- absolute continuity: a vanishing marginal forces the joint mass to vanish
  have hac : ∀ x, ν.p x = 0 → μ.p x = 0 := by
    rintro ⟨g, ξ⟩ h
    rw [hνp] at h
    have hl : μ.law Prod.snd ξ = 0 :=
      (mul_eq_zero.mp h).resolve_left (one_div_pos.mpr hN).ne'
    exact SatFloorAux.p_eq_zero_of_law μ Prod.snd (g, ξ) hl
  -- Step 2: data processing under the success bit
  let b : 𝒢 × Ξ → Bool := fun gξ => decide (gξ.2 ∈ sat gξ.1)
  have hmap := klDiv_map_le μ ν b hac
  -- Step 3: the two images are Bernoulli laws
  obtain ⟨hP0, hP1⟩ := efficacy_bounds (uniform 𝒢) P sat
  obtain ⟨hK0, hK1⟩ := specificity_bounds (uniform 𝒢) P sat
  have hq0 : 0 ≤ specificity (uniform 𝒢) P sat / Fintype.card 𝒢 := div_nonneg hK0 hN.le
  have hq1 : specificity (uniform 𝒢) P sat / Fintype.card 𝒢 ≤ 1 := (div_le_one hN).mpr hK1
  have hμb : μ.law b true = efficacy (uniform 𝒢) P sat := by
    unfold FinProb.law efficacy FinProb.prob
    refine Finset.sum_congr rfl fun gξ _ => ?_
    simp only [b, decide_eq_true_eq]
    split_ifs <;> rfl
  have hνb : ν.law b true = specificity (uniform 𝒢) P sat / Fintype.card 𝒢 := by
    have e1 : ν.law b true = ∑ ξ, ∑ g, (if ξ ∈ sat g then
        1 / (Fintype.card 𝒢 : ℝ) * μ.law Prod.snd ξ else 0) := by
      rw [FinProb.law, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun g _ => ?_
      simp only [b, decide_eq_true_eq]
      split_ifs <;> rfl
    rw [e1, specificity_eq_sum_law, Finset.sum_div]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, satCount]
    ring
  rw [hRev, ← klDiv_bernoulli _ _ hP0 hP1 hq0 hq1,
    ← SatFloorAux.law_bool_eq_bernoulli μ b _ hP0 hP1 hμb,
    ← SatFloorAux.law_bool_eq_bernoulli ν b _ hq0 hq1 hνb]
  exact hmap

/-- The expanded form (Equation vim-expanded), for `0 < K̄ < N`. -/
theorem sat_floor_expanded [Nonempty 𝒢] (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ)
    (hK0 : 0 < specificity (uniform 𝒢) P sat)
    (hK1 : specificity (uniform 𝒢) P sat < Fintype.card 𝒢) :
    log2 (Fintype.card 𝒢) - h2 (efficacy (uniform 𝒢) P sat) -
        efficacy (uniform 𝒢) P sat * log2 (specificity (uniform 𝒢) P sat) -
        (1 - efficacy (uniform 𝒢) P sat) *
          log2 ((Fintype.card 𝒢 : ℝ) - specificity (uniform 𝒢) P sat) ≤
      Rev (uniform 𝒢) P := by
  obtain ⟨hP0, hP1⟩ := efficacy_bounds (uniform 𝒢) P sat
  rw [← dbin_expand hK0 hK1 hP0 hP1]
  exact sat_floor P sat

/-- The average capability lower-bounds the efficacy. -/
theorem avgCap_le_efficacy [Nonempty 𝒢] (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ)
    (w : 𝒢 → Ξ → ℝ) (hw1 : ∀ g ξ, w g ξ ≤ if ξ ∈ sat g then 1 else 0) :
    (∑ g, capW P w g) / Fintype.card 𝒢 ≤ efficacy (uniform 𝒢) P sat := by
  have hN : (0 : ℝ) < Fintype.card 𝒢 := by exact_mod_cast Fintype.card_pos
  have he : efficacy (uniform 𝒢) P sat =
      (∑ g, ∑ ξ, (P g).p ξ * (if ξ ∈ sat g then (1 : ℝ) else 0)) / Fintype.card 𝒢 := by
    rw [efficacy_eq_sum, Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    simp only [joint, uniform]
    ring
  rw [he]
  refine div_le_div_of_nonneg_right ?_ hN.le
  refine Finset.sum_le_sum fun g _ => ?_
  unfold capW FinProb.expect
  exact Finset.sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (hw1 g ξ) ((P g).nonneg ξ)

/-- Substituting the average capability `C̄` for the efficacy is conservative when
`C̄ ≥ K̄/N`. -/
theorem sat_floor_avgCap [Nonempty 𝒢] (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ)
    (w : 𝒢 → Ξ → ℝ) (hw1 : ∀ g ξ, w g ξ ≤ if ξ ∈ sat g then 1 else 0)
    (hK0 : 0 < specificity (uniform 𝒢) P sat)
    (hK1 : specificity (uniform 𝒢) P sat < Fintype.card 𝒢)
    (h : specificity (uniform 𝒢) P sat / Fintype.card 𝒢 ≤ (∑ g, capW P w g) / Fintype.card 𝒢) :
    dbin ((∑ g, capW P w g) / Fintype.card 𝒢)
        (specificity (uniform 𝒢) P sat / Fintype.card 𝒢) ≤
      Rev (uniform 𝒢) P := by
  have hN : (0 : ℝ) < Fintype.card 𝒢 := by exact_mod_cast Fintype.card_pos
  have hq0 : 0 < specificity (uniform 𝒢) P sat / Fintype.card 𝒢 := div_pos hK0 hN
  have hq1 : specificity (uniform 𝒢) P sat / Fintype.card 𝒢 < 1 := (div_lt_one hN).mpr hK1
  exact (dbin_mono_left hq0 hq1 h (avgCap_le_efficacy P sat w hw1)
    (efficacy_bounds (uniform 𝒢) P sat).2).trans (sat_floor P sat)

/-! ### The decoder route (Remark 2) -/

/-- The variational lower bound (Equation vim-generic): for any decoder `q(g | ξ)` with
positive entries, `H(G) + E[log₂ q(G | ξ)] ≤ Rev`. -/
theorem variational_bound (prior : FinProb 𝒢) (P : 𝒢 → FinProb Ξ) (q : Ξ → 𝒢 → ℝ)
    (hq0 : ∀ ξ g, 0 < q ξ g) (hq1 : ∀ ξ, ∑ g, q ξ g = 1) :
    entropy prior.p + (joint prior P).expect (fun gξ => log2 (q gξ.2 gξ.1)) ≤ Rev prior P := by
  let μ : FinProb (𝒢 × Ξ) := joint prior P
  -- the comparison law `(g, ξ) ↦ p(ξ) q(g | ξ)`
  let ν : FinProb (𝒢 × Ξ) :=
    { p := fun gξ => μ.law Prod.snd gξ.2 * q gξ.2 gξ.1
      nonneg := fun gξ => mul_nonneg (μ.law_nonneg _ _) (hq0 _ _).le
      sum_one := by
        rw [Fintype.sum_prod_type_right]
        simp_rw [← Finset.mul_sum, hq1, mul_one]
        exact μ.law_sum_one _ }
  have hνp : ∀ gξ : 𝒢 × Ξ, ν.p gξ = μ.law Prod.snd gξ.2 * q gξ.2 gξ.1 := fun _ => rfl
  have hpos : ∀ ω, 0 < μ.p ω → 0 < μ.law Prod.snd ω.2 :=
    fun ω h => lt_of_lt_of_le h (SatFloorAux.p_le_law μ Prod.snd ω)
  have hac : ∀ x, ν.p x = 0 → μ.p x = 0 := by
    intro x hx
    rcases (μ.nonneg x).lt_or_eq with h | h
    · exfalso
      have : 0 < ν.p x := by rw [hνp]; exact mul_pos (hpos x h) (hq0 _ _)
      linarith
    · exact h.symm
  have hkl := klDiv_nonneg μ ν hac
  -- Gibbs' inequality, expanded term by term
  have hexp : klDiv μ.p ν.p = ∑ ω, μ.p ω * log2 (μ.p ω) -
      ∑ ω, μ.p ω * log2 (μ.law Prod.snd ω.2) - ∑ ω, μ.p ω * log2 (q ω.2 ω.1) := by
    unfold klDiv
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hνp]
    rcases (μ.nonneg ω).lt_or_eq with h | h
    · have h1 := hpos ω h
      have h2 := hq0 ω.2 ω.1
      simp only [log2]
      rw [Real.logb_div h.ne' (mul_pos h1 h2).ne', Real.logb_mul h1.ne' h2.ne']
      ring
    · rw [← h]
      simp
  have hH1 : μ.H Prod.fst = entropy prior.p := by
    unfold FinProb.H
    rw [joint_law_fst]
  have hH2 : μ.H Prod.snd = -∑ ω, μ.p ω * log2 (μ.law Prod.snd ω.2) := by
    unfold FinProb.H entropy
    rw [Finset.sum_neg_distrib, μ.sum_law_mul Prod.snd (fun ξ => log2 (μ.law Prod.snd ξ))]
  have hH3 : μ.H (pair Prod.fst Prod.snd) = -∑ ω, μ.p ω * log2 (μ.p ω) := by
    have : μ.law (pair Prod.fst Prod.snd) = μ.p := by
      funext gξ
      rw [joint_law_pair]
      rfl
    unfold FinProb.H entropy
    rw [this, Finset.sum_neg_distrib]
  show entropy prior.p + μ.expect _ ≤ μ.MI Prod.fst Prod.snd
  unfold FinProb.MI FinProb.expect
  rw [hH1, hH2, hH3]
  linarith

/-- The softmax decoder over satisfaction indicators with log-odds weight `W`. -/
def softmaxDecoder (sat : 𝒢 → Finset Ξ) (W : ℝ) (ξ : Ξ) (g : 𝒢) : ℝ :=
  Real.exp (W * (if ξ ∈ sat g then 1 else 0)) /
    ∑ g', Real.exp (W * (if ξ ∈ sat g' then 1 else 0))

/-- The partition sum is `N + (e^W - 1) K(ξ)`. -/
theorem softmax_partition (sat : 𝒢 → Finset Ξ) (W : ℝ) (ξ : Ξ) :
    ∑ g', Real.exp (W * (if ξ ∈ sat g' then (1 : ℝ) else 0)) =
      (Fintype.card 𝒢 : ℝ) + (Real.exp W - 1) * satCount sat ξ := by
  have h : ∀ g', Real.exp (W * (if ξ ∈ sat g' then (1 : ℝ) else 0)) =
      1 + (if ξ ∈ sat g' then Real.exp W - 1 else 0) := by
    intro g'
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, satCount]
  ring

/-- The decoder route: for every weight `W`, the softmax decoder followed by the Jensen
step gives a lower bound on revelation. Together with `decoderBound_wStar` (the optimal
weight returns `d(P̄ ‖ K̄/N)`) this is the second derivation of Theorem 2. -/
theorem decoder_route [Nonempty 𝒢] (P : 𝒢 → FinProb Ξ) (sat : 𝒢 → Finset Ξ) (W : ℝ) :
    decoderBound (Fintype.card 𝒢) (specificity (uniform 𝒢) P sat)
        (efficacy (uniform 𝒢) P sat) (Real.exp W) ≤
      Rev (uniform 𝒢) P := by
  let μ : FinProb (𝒢 × Ξ) := joint (uniform 𝒢) P
  -- the partition sum `Z(ξ) = N + (e^W - 1) K(ξ)`
  let Z : Ξ → ℝ := fun ξ => (Fintype.card 𝒢 : ℝ) + (Real.exp W - 1) * satCount sat ξ
  have hZ : ∀ ξ, ∑ g', Real.exp (W * (if ξ ∈ sat g' then (1 : ℝ) else 0)) = Z ξ :=
    softmax_partition sat W
  have hZpos : ∀ ξ, 0 < Z ξ := fun ξ => by
    rw [← hZ]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have hq0 : ∀ ξ g, 0 < softmaxDecoder sat W ξ g := fun ξ g =>
    div_pos (Real.exp_pos _) (by rw [hZ]; exact hZpos ξ)
  have hq1 : ∀ ξ, ∑ g, softmaxDecoder sat W ξ g = 1 := fun ξ => by
    unfold softmaxDecoder
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (by rw [hZ]; exact hZpos ξ))
  have hvar := variational_bound (uniform 𝒢) P (softmaxDecoder sat W) hq0 hq1
  rw [entropy_uniform] at hvar
  -- `log₂ q(g | ξ) = 1(ξ ∈ Ξ_g) log₂ e^W - log₂ Z(ξ)`
  have hlogq : ∀ gξ : 𝒢 × Ξ, log2 (softmaxDecoder sat W gξ.2 gξ.1) =
      (if gξ.2 ∈ sat gξ.1 then (1 : ℝ) else 0) * log2 (Real.exp W) - log2 (Z gξ.2) := by
    intro gξ
    unfold softmaxDecoder
    rw [hZ]
    simp only [log2]
    rw [Real.logb_div (Real.exp_pos _).ne' (hZpos gξ.2).ne']
    simp only [Real.logb, Real.log_exp]
    ring
  have hE : (joint (uniform 𝒢) P).expect (fun gξ => log2 (softmaxDecoder sat W gξ.2 gξ.1)) =
      efficacy (uniform 𝒢) P sat * log2 (Real.exp W) -
        ∑ ξ, μ.law Prod.snd ξ * log2 (Z ξ) := by
    unfold FinProb.expect
    simp_rw [hlogq, mul_sub]
    rw [Finset.sum_sub_distrib, efficacy_eq_sum, Finset.sum_mul,
      μ.sum_law_mul Prod.snd (fun ξ => log2 (Z ξ))]
    congr 1
    refine Finset.sum_congr rfl fun gξ _ => ?_
    ring
  -- Jensen's inequality for the concave logarithm, weights `p(ξ)`
  have hJ : ∑ ξ, μ.law Prod.snd ξ * Real.log (Z ξ) ≤
      Real.log (∑ ξ, μ.law Prod.snd ξ * Z ξ) := by
    have h := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := Finset.univ)
      (w := fun ξ => μ.law Prod.snd ξ) (p := Z) (fun ξ _ => μ.law_nonneg _ _)
      (μ.law_sum_one _) (fun ξ _ => hZpos ξ)
    simpa [smul_eq_mul] using h
  have hJ2 : ∑ ξ, μ.law Prod.snd ξ * log2 (Z ξ) ≤
      log2 (∑ ξ, μ.law Prod.snd ξ * Z ξ) := by
    simp only [log2, Real.logb]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right hJ (Real.log_pos one_lt_two).le
  -- the mean of the partition sum is `N + (e^W - 1) K̄`
  have hmean : ∑ ξ, μ.law Prod.snd ξ * Z ξ =
      (Fintype.card 𝒢 : ℝ) + (Real.exp W - 1) * specificity (uniform 𝒢) P sat := by
    rw [specificity_eq_sum_law, Finset.mul_sum]
    have hs := μ.law_sum_one Prod.snd
    calc ∑ ξ, μ.law Prod.snd ξ * Z ξ
        = (Fintype.card 𝒢 : ℝ) * ∑ ξ, μ.law Prod.snd ξ +
            ∑ ξ, (Real.exp W - 1) * (μ.law Prod.snd ξ * (satCount sat ξ : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          simp only [Z]
          ring
      _ = _ := by rw [hs, mul_one]
  rw [hmean] at hJ2
  unfold decoderBound
  rw [hE] at hvar
  linarith

end RevealingGoals
