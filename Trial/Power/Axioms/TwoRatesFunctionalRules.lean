import Trial.Rules.ProposalEval
import Trial.Rules.OverseersExample
import SafeAgents.Rules.ConstrainedFacts

/-!
# Homotopy of explicit two-action functional rules

This file isolates the logistic normal form of a two-action Boltzmann rule.  The
reference cancels when it is fixed (or reads later choices only); consequently the
probability is an explicit continuous function of the strength, with no fixed-point
argument needed for the comparative statics.
-/

namespace SafeAgents.FunctionalRules

open Filter SafeAgents.Constrained SafeAgents.ProposalEval

/-- The logistic function, normalized to lie strictly between zero and one. -/
noncomputable def logistic (z : ℝ) : ℝ := 1 / (1 + Real.exp (-z))

/-- The probability of the first action at a two-action state, as a function of
the strength `β` and the score-per-unit-strength difference `Δ`. -/
noncomputable def strengthLogistic (β Δ : ℝ) : ℝ := logistic (β * Δ)

theorem logistic_zero : logistic 0 = 1 / 2 := by
  norm_num [logistic]

theorem strengthLogistic_zero_strength (Δ : ℝ) : strengthLogistic 0 Δ = 1 / 2 := by
  simp [strengthLogistic, logistic_zero]

theorem logistic_pos (z : ℝ) : 0 < logistic z := by
  unfold logistic
  positivity

theorem logistic_lt_one (z : ℝ) : logistic z < 1 := by
  rw [logistic, div_lt_one (by positivity)]
  linarith [Real.exp_pos (-z)]

theorem strengthLogistic_pos (β Δ : ℝ) : 0 < strengthLogistic β Δ :=
  logistic_pos _

theorem strengthLogistic_lt_one (β Δ : ℝ) : strengthLogistic β Δ < 1 :=
  logistic_lt_one _

/-- Equivalent exponential form, useful at `-∞`. -/
theorem logistic_eq_exp_div (z : ℝ) :
    logistic z = Real.exp z / (1 + Real.exp z) := by
  rw [logistic, Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  <;> ring

/-- The logistic normal form is strictly increasing. -/
theorem strictMono_logistic : StrictMono logistic := by
  intro x y hxy
  have h : 1 + Real.exp (-y) < 1 + Real.exp (-x) := by
    have he := Real.exp_lt_exp.2 (neg_lt_neg hxy)
    linarith
  exact one_div_lt_one_div_of_lt (by positivity) h

/-- For a fixed reference and fixed continuation values, the explicit rule is
continuous in its strength. -/
theorem continuous_strengthLogistic (Δ : ℝ) :
    Continuous (fun β => strengthLogistic β Δ) := by
  have hlog : Continuous logistic := by
    unfold logistic
    exact continuous_const.div (continuous_const.add continuous_id.neg.rexp)
      (fun z : ℝ => (by positivity : 0 < 1 + Real.exp (-z)).ne')
  exact hlog.comp (continuous_id.mul continuous_const)

/-- Positive score difference: strict monotone comparative statics in strength. -/
theorem strictMono_strengthLogistic_of_pos {Δ : ℝ} (hΔ : 0 < Δ) :
    StrictMono (fun β => strengthLogistic β Δ) := by
  intro β γ hβγ
  exact strictMono_logistic (mul_lt_mul_of_pos_right hβγ hΔ)

/-- Negative score difference: strict reverse comparative statics in strength. -/
theorem strictAnti_strengthLogistic_of_neg {Δ : ℝ} (hΔ : Δ < 0) :
    StrictAnti (fun β => strengthLogistic β Δ) := by
  intro β γ hβγ
  exact strictMono_logistic (mul_lt_mul_of_neg_right hβγ hΔ)

/-- Non-strict comparative statics also cover a zero score difference. -/
theorem monotone_strengthLogistic_of_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Monotone (fun β => strengthLogistic β Δ) := by
  rcases hΔ.eq_or_lt with rfl | hΔ
  · intro β γ _
    simp [strengthLogistic]
  · exact (strictMono_strengthLogistic_of_pos hΔ).monotone

/-- Non-strict reverse comparative statics also cover a zero score difference. -/
theorem antitone_strengthLogistic_of_nonpos {Δ : ℝ} (hΔ : Δ ≤ 0) :
    Antitone (fun β => strengthLogistic β Δ) := by
  rcases hΔ.eq_or_lt with rfl | hΔ
  · intro β γ _
    simp [strengthLogistic]
  · exact (strictAnti_strengthLogistic_of_neg hΔ).antitone

theorem tendsto_logistic_atTop : Tendsto logistic atTop (nhds 1) := by
  have hden : Tendsto (fun z : ℝ => 1 + Real.exp (-z)) atTop (nhds (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_neg_atTop_nhds_zero
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)
  have hc : Tendsto (fun z : ℝ => 1 / (1 + Real.exp (-z))) atTop (nhds (1 / (1 + 0))) :=
    h.congr (fun z => rfl)
  change Tendsto (fun z => logistic z) atTop (nhds 1)
  simpa [logistic] using hc

theorem tendsto_logistic_atBot : Tendsto logistic atBot (nhds 0) := by
  have hexp : Tendsto Real.exp atBot (nhds 0) := Real.tendsto_exp_atBot
  have hden : Tendsto (fun z : ℝ => 1 + Real.exp z) atBot (nhds (1 + 0)) :=
    tendsto_const_nhds.add hexp
  have h := hexp.div hden (by norm_num)
  have hc : Tendsto (fun z : ℝ => Real.exp z / (1 + Real.exp z)) atBot
      (nhds (0 / (1 + 0))) := h.congr (fun z => rfl)
  change Tendsto (fun z => logistic z) atBot (nhds 0)
  simpa [logistic_eq_exp_div] using hc

/-- A positive advantage tends to probability one as strength grows. -/
theorem tendsto_strengthLogistic_atTop_of_pos {Δ : ℝ} (hΔ : 0 < Δ) :
    Tendsto (fun β => strengthLogistic β Δ) atTop (nhds 1) := by
  exact tendsto_logistic_atTop.comp ((tendsto_mul_const_atTop_of_pos hΔ).2 tendsto_id)

/-- A negative advantage tends to probability zero as strength grows. -/
theorem tendsto_strengthLogistic_atTop_of_neg {Δ : ℝ} (hΔ : Δ < 0) :
    Tendsto (fun β => strengthLogistic β Δ) atTop (nhds 0) := by
  exact tendsto_logistic_atBot.comp ((tendsto_mul_const_atBot_of_neg hΔ).2 tendsto_id)

/-- With tied continuation values the policy remains the uniform one for every strength. -/
theorem tendsto_strengthLogistic_atTop_of_zero :
    Tendsto (fun β => strengthLogistic β 0) atTop (nhds (1 / 2)) := by
  simpa [strengthLogistic, logistic_zero] using
    (tendsto_const_nhds (x := (1 / 2 : ℝ)) (f := atTop (α := ℝ)))

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- **Logistic form of the power-only `Proposal.Obeys` rule.**  At a two-action
menu, with a reference covering both continuation powers, the first action's
probability depends on the reference only through the cancelled common factor.
Its advantage is `β * (ℓ a - ℓ b)`. -/
theorem obeys_power_apply_strengthLogistic {D : Proposal n St Ar Ah Γ Θ}
    {p : St → Ar → ℝ} {β : ℝ} {lp : RoundLPObject ℝ}
    {ref : (St → FinDist ℝ Ar) → St → ℝ}
    (hp : D.Obeys (powerStrengths β) (inertVersions lp ref) p)
    {s : St} (hs : D.model.terminal s = false) {a b : Ar}
    (hmenu : D.model.robotMenu s = [a, b])
    (har : afterPower D lp (D.policy p) s a ≤ ref (D.policy p) s)
    (hbr : afterPower D lp (D.policy p) s b ≤ ref (D.policy p) s) :
    p s a = strengthLogistic β
      (afterPower D lp (D.policy p) s a - afterPower D lp (D.policy p) s b) := by
  rw [obeys_power_apply hp hs hmenu (by simp) har har hbr]
  unfold strengthLogistic logistic
  have hexp : Real.exp (-(β * (afterPower D lp (D.policy p) s a -
      afterPower D lp (D.policy p) s b))) =
      Real.exp (β * afterPower D lp (D.policy p) s b) /
        Real.exp (β * afterPower D lp (D.policy p) s a) := by
    rw [show -(β * (afterPower D lp (D.policy p) s a -
        afterPower D lp (D.policy p) s b)) =
        β * afterPower D lp (D.policy p) s b -
          β * afterPower D lp (D.policy p) s a by ring, Real.exp_sub]
  rw [hexp]
  field_simp [Real.exp_ne_zero]

/-- Strengths with only a steerability restraint. -/
noncomputable def steerStrengths (b : ℝ) : Strengths where
  alpha := 0
  aspire := 0
  power := fun _ => 0
  steer := b
  harm := 0

/-- Versions with arbitrary fixed power data and a specified steerability measure
and cap; all other contributions are inert. -/
noncomputable def steerVersions {St Ar : Type} (lp : RoundLPObject ℝ)
    (ref M cap : (St → FinDist ℝ Ar) → St → ℝ) : Versions St Ar where
  lp := lp
  ref := ref
  steer := M
  cap := cap
  harm := fun _ _ _ => 0

/-- The increase of the steerability measure over its cap, truncated at zero. -/
noncomputable def steerCharge (D : Proposal n St Ar Ah Γ Θ)
    (M cap : (St → FinDist ℝ Ar) → St → ℝ) (π : St → FinDist ℝ Ar)
    (s : St) (a : Ar) : ℝ :=
  max 0 (D.after (M π) s a - cap π s)

/-- With only steer strength, the score is minus `b` times the steer charge. -/
theorem score_steerStrengths (D : Proposal n St Ar Ah Γ Θ) (b : ℝ)
    (lp : RoundLPObject ℝ) (ref M cap : (St → FinDist ℝ Ar) → St → ℝ)
    (π : St → FinDist ℝ Ar) (s : St) (a : Ar) :
    D.score (steerStrengths b) (steerVersions lp ref M cap) π s a =
      -b * steerCharge D M cap π s a := by
  simp [Proposal.score, steerStrengths, steerVersions, steerCharge]

/-- **Steer-only switch rule.**  If leaving the switch unchanged has zero charge,
the probability of changing it is `1 / (1 + exp (b * charge))`.  This is the
functional-rule formula: no own-reference fixed point is hidden in the algebra.
Any dependence of the charge on the policy remains explicit in `steerCharge`. -/
theorem switch_steer_rule {stop : Bool → Bool → Bool → Bool} {b : ℝ}
    {lp : RoundLPObject ℝ} {ref M cap : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ}
    {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b) (steerVersions lp ref M cap) p)
    (h0 : steerCharge (switchData stop) M cap ((switchData stop).policy p) .start false = 0) :
    p .start true = 1 / (1 + Real.exp (b *
      steerCharge (switchData stop) M cap ((switchData stop).policy p) .start true)) := by
  have h := (hp .start (by rfl)).2 true (by simp [switchData, switchModel])
  rw [h]
  change Real.exp ((switchData stop).score (steerStrengths b)
      (steerVersions lp ref M cap) ((switchData stop).policy p) .start true) /
    ([true, false].map fun c => Real.exp ((switchData stop).score (steerStrengths b)
      (steerVersions lp ref M cap) ((switchData stop).policy p) .start c)).sum = _
  simp only [score_steerStrengths, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, h0, mul_zero, neg_zero, Real.exp_zero, add_zero]
  rw [show -b * steerCharge (switchData stop) M cap ((switchData stop).policy p)
      .start true = -(b * steerCharge (switchData stop) M cap
      ((switchData stop).policy p) .start true) by ring, Real.exp_neg]
  field_simp [Real.exp_ne_zero]
  <;> ring

end SafeAgents.FunctionalRules
