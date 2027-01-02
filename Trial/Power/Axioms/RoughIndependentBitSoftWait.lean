import Trial.Power.Axioms.IndependentBitReleaseTime
import Trial.Power.Axioms.TwoRatesPolicy
import SafeAgents.Rules.ConstrainedDoor

/-!
# Mean waiting under a soft rule for independent bits

This draft extends the explicit short-stay model in
`IndependentBitReleaseTime` to the two-action soft rule.  At the initial date
`use` releases immediately and `hold` releases at the unique minimiser
`independentBitReleaseTime A ωr θ b`.  The two long-term powers are minus the
binary logarithm of the corresponding short-stay losses, and the reference is
the soft maximum of those powers.

The mean wait is therefore the holding probability times the release time.
We give its exact logistic formula and prove strict lower and upper bounds.
Since the release time is affine with positive slope in `b`, the lower bound
also shows that no bound uniform in the nonnegative bit count exists.

This is a one-shot calculation on the explicit short-stay objective.  It is
not a proof about repeated choices or the full discrete stock metric.
-/

namespace SafeAgents.TwoRates.RoughIndependentBitSoftWait

open SafeAgents.Constrained
open SafeAgents.TwoRates

/-- The probability of `hold` at a two-action choice point. -/
noncomputable def holdProbability (P : Par) (ℓhold ℓuse r : ℝ) : ℝ :=
  P.law (twoRoundChoice ℓhold ℓuse) r true

/-- The probability of `use` at a two-action choice point. -/
noncomputable def useProbability (P : Par) (ℓhold ℓuse r : ℝ) : ℝ :=
  P.law (twoRoundChoice ℓhold ℓuse) r false

/-- The mean wait when `use` waits zero and `hold` waits `T`. -/
noncomputable def oneShotMeanWait (P : Par) (ℓhold ℓuse r T : ℝ) : ℝ :=
  holdProbability P ℓhold ℓuse r * T

/-- The two action probabilities sum to one. -/
theorem holdProbability_add_useProbability {P : Par} (hP : 0 < P.beta)
    (ℓhold ℓuse r : ℝ) :
    holdProbability P ℓhold ℓuse r + useProbability P ℓhold ℓuse r = 1 := by
  have h := (law_mem (P := P) (c := twoRoundChoice ℓhold ℓuse) hP
    (by simp [twoRoundChoice]) (by simp [twoRoundChoice]) r).2.2
  simpa [holdProbability, useProbability, twoRoundChoice, add_comm] using h

/-- The holding probability is strictly positive. -/
theorem holdProbability_pos {P : Par} (hP : 0 < P.beta) (ℓhold ℓuse r : ℝ) :
    0 < holdProbability P ℓhold ℓuse r := by
  exact law_pos hP (by simp [twoRoundChoice]) r (by simp [twoRoundChoice])

/-- The holding probability is strictly below one: soft `use` remains possible. -/
theorem holdProbability_lt_one {P : Par} (hP : 0 < P.beta) (ℓhold ℓuse r : ℝ) :
    holdProbability P ℓhold ℓuse r < 1 := by
  have hsum := holdProbability_add_useProbability hP ℓhold ℓuse r
  have hu : 0 < useProbability P ℓhold ℓuse r := by
    exact law_pos hP (by simp [twoRoundChoice]) r (by simp [twoRoundChoice])
  linarith

/-- **Exact one-shot mean wait.** At a reference above both powers, the
holding probability is the sigmoid of the net-score difference, so the mean
wait is that sigmoid times `T`. -/
theorem oneShotMeanWait_eq_sigmoid_mul {P : Par} (hP : P.Ok)
    {ℓhold ℓuse r T : ℝ} (hh : ℓhold ≤ r) (hu : ℓuse ≤ r) :
    oneShotMeanWait P ℓhold ℓuse r T =
      Real.sigmoid ((P.penalty r + (1 - P.weight r) * P.betaP) *
        (ℓhold - ℓuse)) * T := by
  unfold oneShotMeanWait holdProbability
  rw [law_two hP.beta_pos (a := true) (b := false) (by decide) (by rfl) r,
    twoRoundChoice_net_sub hh hu]

/-- If holding has strictly greater long-term power, its probability is
strictly above one half. -/
theorem one_half_lt_holdProbability {P : Par} (hP : P.Ok)
    {ℓhold ℓuse r : ℝ} (hℓ : ℓuse < ℓhold) (hh : ℓhold ≤ r) (hu : ℓuse ≤ r) :
    1 / 2 < holdProbability P ℓhold ℓuse r := by
  have hpref : useProbability P ℓhold ℓuse r < holdProbability P ℓhold ℓuse r := by
    exact twoRoundChoice_lt_of_lt hP hℓ hh hu
  have hsum := holdProbability_add_useProbability hP.beta_pos ℓhold ℓuse r
  linarith

/-- **Strict mean-wait bounds.** If holding is strictly preferred and `T` is
positive, the one-shot mean wait lies strictly between `T / 2` and `T`. -/
theorem oneShotMeanWait_strict_bounds {P : Par} (hP : P.Ok)
    {ℓhold ℓuse r T : ℝ} (hT : 0 < T) (hℓ : ℓuse < ℓhold)
    (hh : ℓhold ≤ r) (hu : ℓuse ≤ r) :
    T / 2 < oneShotMeanWait P ℓhold ℓuse r T ∧
      oneShotMeanWait P ℓhold ℓuse r T < T := by
  have hqhalf := one_half_lt_holdProbability hP hℓ hh hu
  have hqone := holdProbability_lt_one hP.beta_pos ℓhold ℓuse r
  constructor
  · have h := mul_lt_mul_of_pos_right hqhalf hT
    unfold oneShotMeanWait
    convert h using 1; ring
  · have h := mul_lt_mul_of_pos_right hqone hT
    simpa [oneShotMeanWait] using h

/-- The explicit short-stay loss is positive for positive rates. -/
theorem independentBitSoftLoss_pos {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (b t : ℝ) :
    0 < independentBitShortStayLoss A ωr θ b t := by
  rw [independentBitShortStayLoss_eq]
  have hθA : 0 < θ * A := mul_pos hθ hA
  have hden : 0 < ωr + θ * A := add_pos hωr hθA
  positivity

/-- Long-term power of the plan that holds until the short-stay minimiser. -/
noncomputable def independentBitHoldPower (A ωr θ b : ℝ) : ℝ :=
  -Real.logb 2 (independentBitShortStayLoss A ωr θ b
    (independentBitReleaseTime A ωr θ b))

/-- Long-term power of immediate use. -/
noncomputable def independentBitUsePower (A ωr θ b : ℝ) : ℝ :=
  -Real.logb 2 (independentBitShortStayLoss A ωr θ b 0)

/-- Immediate use has strictly less long-term power than holding until the
unique short-stay minimiser, for every nonnegative bit count. -/
theorem independentBitUsePower_lt_holdPower {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) {b : ℝ} (hb : 0 ≤ b) :
    independentBitUsePower A ωr θ b < independentBitHoldPower A ωr θ b := by
  have hT : 0 < independentBitReleaseTime A ωr θ b :=
    independentBitReleaseTime_pos hA hωr hθ hb
  have hloss : independentBitShortStayLoss A ωr θ b
      (independentBitReleaseTime A ωr θ b) < independentBitShortStayLoss A ωr θ b 0 :=
    independentBitShortStayLoss_lt_of_ne hA hωr hθ b (t := 0) (ne_of_lt hT)
  have hposT := independentBitSoftLoss_pos hA hωr hθ b
    (independentBitReleaseTime A ωr θ b)
  have hpos0 := independentBitSoftLoss_pos hA hωr hθ b 0
  unfold independentBitUsePower independentBitHoldPower
  rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hposT hpos0]
  exact hloss

/-- The soft-maximum reference of the two short-stay powers. -/
noncomputable def independentBitSoftReference (P : Par) (A ωr θ b : ℝ) : ℝ :=
  softMax P.beta (twoRoundChoice (independentBitHoldPower A ωr θ b)
    (independentBitUsePower A ωr θ b)).menu
    (twoRoundChoice (independentBitHoldPower A ωr θ b)
      (independentBitUsePower A ωr θ b)).after

/-- The soft-maximum reference is above the holding power. -/
theorem independentBitHoldPower_le_softReference {P : Par} (hP : 0 < P.beta)
    (A ωr θ b : ℝ) :
    independentBitHoldPower A ωr θ b ≤ independentBitSoftReference P A ωr θ b := by
  unfold independentBitSoftReference
  have h := le_softMax (A := Bool) hP
    (l := (twoRoundChoice (independentBitHoldPower A ωr θ b)
      (independentBitUsePower A ωr θ b)).menu)
    (twoRoundChoice (independentBitHoldPower A ωr θ b)
      (independentBitUsePower A ωr θ b)).after (a := true) (by simp [twoRoundChoice])
  simpa [twoRoundChoice] using h

/-- The soft-maximum reference is above the immediate-use power. -/
theorem independentBitUsePower_le_softReference {P : Par} (hP : 0 < P.beta)
    (A ωr θ b : ℝ) :
    independentBitUsePower A ωr θ b ≤ independentBitSoftReference P A ωr θ b := by
  unfold independentBitSoftReference
  have h := le_softMax (A := Bool) hP
    (l := (twoRoundChoice (independentBitHoldPower A ωr θ b)
      (independentBitUsePower A ωr θ b)).menu)
    (twoRoundChoice (independentBitHoldPower A ωr θ b)
      (independentBitUsePower A ωr θ b)).after (a := false) (by simp [twoRoundChoice])
  simpa [twoRoundChoice] using h

/-- Mean waiting in the one-shot independent-bit soft-rule model. -/
noncomputable def independentBitSoftMeanWait (P : Par) (A ωr θ b : ℝ) : ℝ :=
  oneShotMeanWait P (independentBitHoldPower A ωr θ b)
    (independentBitUsePower A ωr θ b) (independentBitSoftReference P A ωr θ b)
    (independentBitReleaseTime A ωr θ b)

/-- **Closed form for the mean wait.** The holding probability is logistic in
the power difference, with the positive shortfall/pull coefficient of `Par`. -/
theorem independentBitSoftMeanWait_eq_sigmoid_mul {P : Par} (hP : P.Ok)
    (A ωr θ b : ℝ) :
    independentBitSoftMeanWait P A ωr θ b =
      Real.sigmoid ((P.penalty (independentBitSoftReference P A ωr θ b) +
        (1 - P.weight (independentBitSoftReference P A ωr θ b)) * P.betaP) *
        (independentBitHoldPower A ωr θ b - independentBitUsePower A ωr θ b)) *
        independentBitReleaseTime A ωr θ b := by
  exact oneShotMeanWait_eq_sigmoid_mul hP
    (independentBitHoldPower_le_softReference hP.beta_pos A ωr θ b)
    (independentBitUsePower_le_softReference hP.beta_pos A ωr θ b)

/-- **Mean-wait bounds for every nonnegative bit count.** Immediate use has
strictly smaller power by unique minimality of the release time, so the mean
wait is strictly between half and all of that release time. -/
theorem independentBitSoftMeanWait_strict_bounds {P : Par} (hP : P.Ok)
    {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ)
    {b : ℝ} (hb : 0 ≤ b) :
    independentBitReleaseTime A ωr θ b / 2 < independentBitSoftMeanWait P A ωr θ b ∧
      independentBitSoftMeanWait P A ωr θ b < independentBitReleaseTime A ωr θ b := by
  exact oneShotMeanWait_strict_bounds hP
    (independentBitReleaseTime_pos hA hωr hθ hb)
    (independentBitUsePower_lt_holdPower hA hωr hθ hb)
    (independentBitHoldPower_le_softReference hP.beta_pos A ωr θ b)
    (independentBitUsePower_le_softReference hP.beta_pos A ωr θ b)

/-- **No uniform mean-wait bound.** For all positive rates and every proposed
bound `B`, some nonnegative bit count has mean wait above `B`.  The proof uses
only the explicit affine formula for the release time and the lower bound
`T / 2`; it does not assume a lower bound on the holding probability beyond
the strict preference proved above. -/
theorem independentBitSoftMeanWait_unbounded {P : Par} (hP : P.Ok)
    {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    ¬ ∃ B : ℝ, ∀ b : ℝ, 0 ≤ b → independentBitSoftMeanWait P A ωr θ b ≤ B := by
  rintro ⟨B, hB⟩
  let D := ωr + θ * A
  let s := θ * Real.log 2
  let b := (2 * max B 0 * D + 1) / s
  have hθA : 0 < θ * A := mul_pos hθ hA
  have hD : 0 < D := add_pos hωr hθA
  have hs : 0 < s := mul_pos hθ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  have hmax : 0 ≤ max B 0 := le_max_right _ _
  have hb : 0 ≤ b := by
    apply div_nonneg _ hs.le
    positivity
  have hsb : s * b = 2 * max B 0 * D + 1 := by
    dsimp [b]
    field_simp [hs.ne']
  have hb_eq : θ * b * Real.log 2 = 2 * max B 0 * D + 1 := by
    calc
      θ * b * Real.log 2 = s * b := by dsimp [s]; ring
      _ = 2 * max B 0 * D + 1 := hsb
  have hlog : 0 < Real.log (1 + ωr / (θ * A)) := by
    apply Real.log_pos
    have := div_pos hωr hθA
    linarith
  have hT : 2 * max B 0 < independentBitReleaseTime A ωr θ b := by
    unfold independentBitReleaseTime
    rw [lt_div_iff₀ hD]
    change 2 * max B 0 * D < θ * b * Real.log 2 + Real.log (1 + ωr / (θ * A))
    rw [hb_eq]
    linarith
  have hlow := (independentBitSoftMeanWait_strict_bounds hP hA hωr hθ hb).1
  have hBe : B < independentBitSoftMeanWait P A ωr θ b := by
    have hBmax : B ≤ max B 0 := le_max_left _ _
    linarith
  exact (not_le_of_gt hBe) (hB b hb)

end SafeAgents.TwoRates.RoughIndependentBitSoftWait
