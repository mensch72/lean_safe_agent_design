import Trial.Power.RampOrder

/-!
# The two robots at the ramp: deciding together or each for itself

For the example of `Trial/Power/RampModel.lean`. By `Trial/Power/RampOrder.lean` the best that the
two robots can do, if Ada is near, is that exactly one of them waits on the ramp, no matter which.
That is a task of coordination. Three ways to decide are compared, all with the metric's soft rule.

* **Together** (`tendsto_softRule_zero`): the rule chooses among the four joint actions. The more
  decided it is, the less often both robots wait on the ramp, and in the limit never.
* **Each for itself, with a forecast of the other one.** A robot treats the other one as it treats a
  human: as a part of the world that waits on the ramp with a certain probability `q`. Then the
  ramp is the better place for it exactly if `q` is below a bound (`aloneLow_lt_iff`), and that
  bound is smaller than one half (`trustBound_lt`).
  * *A robot that takes for granted that the other one keeps the ramp free* (`q = 0`) waits on the
    ramp. Two such robots do the worst thing (`Street.order_near`).
  * *A robot that does not know* (`q ≥ 1/2`) keeps the ramp free. Two such robots do no harm, and
    miss the best.
* **Each for itself, with a forecast that is right.** If both robots follow the soft rule and both
  know it, there is exactly one probability `q` that is its own forecast
  (`exists_unique_forecast`). It is smaller than one half, and it does not go to 0 for more and more
  decided robots, but to the bound (`forecast_near`). So such robots block the ramp now and then,
  with a probability near the square of the bound, however decided they are. Only a decision
  together, or a sign from one to the other, avoids that.
-/

open Filter

namespace SafeAgents

namespace Ramp

/-- **What a robot expects that decides for itself**: the mean of the powerlessness count over the
place of the other robot.

* `v₀`, `v₁`, `v₂`: the powerlessness count if no robot, one robot or both robots wait on the ramp
* `q`: the probability with which the robot expects the other one on the ramp
* the last argument: whether it waits there itself

The result is a real. -/
def aloneLow (v₀ v₁ v₂ q : ℝ) : Bool → ℝ
  | true => q * v₂ + (1 - q) * v₁
  | false => q * v₁ + (1 - q) * v₀

/-- **The bound for the forecast** below which a robot that decides for itself waits on the ramp.

* `v₀`, `v₁`, `v₂`: as in `aloneLow`

The result is a real. -/
noncomputable def trustBound (v₀ v₁ v₂ : ℝ) : ℝ := (v₀ - v₁) / ((v₀ - v₁) + (v₂ - v₁))

variable {v₀ v₁ v₂ : ℝ}

/-- The two values of a robot differ by the distance of the forecast from the bound.

* `v₀`, `v₁`, `v₂`, `h1`, `h2`: as in `aloneLow`; one robot on the ramp is best (values implicit)
* `q`: the forecast

The result is an equality. -/
theorem aloneLow_sub (h1 : v₁ < v₀) (h2 : v₁ < v₂) (q : ℝ) :
    aloneLow v₀ v₁ v₂ q true - aloneLow v₀ v₁ v₂ q false =
      (q - trustBound v₀ v₁ v₂) * ((v₀ - v₁) + (v₂ - v₁)) := by
  have h : (v₀ - v₁) + (v₂ - v₁) ≠ 0 := (add_pos (sub_pos.2 h1) (sub_pos.2 h2)).ne'
  rw [sub_mul, trustBound, div_mul_cancel₀ _ h, aloneLow, aloneLow]
  ring

/-- **The ramp is the better place exactly if the other robot is expected there with a probability
below the bound.**

* `v₀`, `v₁`, `v₂`, `h1`, `h2`: as in `aloneLow`; one robot on the ramp is best (values implicit)
* `q`: the forecast

The result is an equivalence. -/
theorem aloneLow_lt_iff (h1 : v₁ < v₀) (h2 : v₁ < v₂) (q : ℝ) :
    aloneLow v₀ v₁ v₂ q true < aloneLow v₀ v₁ v₂ q false ↔ q < trustBound v₀ v₁ v₂ := by
  have h := add_pos (sub_pos.2 h1) (sub_pos.2 h2)
  rw [← sub_neg, aloneLow_sub h1 h2, mul_neg_iff]
  constructor
  · rintro (⟨_, h4⟩ | ⟨h3, _⟩)
    · exact absurd h4 h.not_gt
    · exact sub_neg.1 h3
  · exact fun h3 => Or.inr ⟨sub_neg.2 h3, h⟩

/-- **The bound lies between 0 and one half**, if both robots on the ramp is worse than none.

* `v₀`, `v₁`, `v₂`, `h1`, `h2`: as in `aloneLow`, ordered as in `Street.order_near` (values
  implicit)

The result has two parts. -/
theorem trustBound_lt (h1 : v₁ < v₀) (h2 : v₀ < v₂) :
    0 < trustBound v₀ v₁ v₂ ∧ trustBound v₀ v₁ v₂ < 1 / 2 := by
  have h3 := sub_pos.2 h1
  have h4 := sub_pos.2 (h1.trans h2)
  refine ⟨div_pos h3 (add_pos h3 h4), ?_⟩
  rw [trustBound, div_lt_div_iff₀ (add_pos h3 h4) two_pos]
  linarith

/-- What a robot expects is positive.

* `v₀`, `v₁`, `v₂`, `h0`, `h1`, `h2`: as in `aloneLow`, positive and ordered (values implicit)
* `q`, `hq`: the forecast, a probability (`q` implicit)
* `a`: whether the robot waits on the ramp

The result is a strict inequality. -/
theorem aloneLow_pos (h0 : 0 < v₁) (h1 : v₁ < v₀) (h2 : v₁ < v₂) {q : ℝ} (hq : q ∈ Set.Icc 0 1)
    (a : Bool) : 0 < aloneLow v₀ v₁ v₂ q a := by
  obtain ⟨h3, h4⟩ := hq
  cases a
  · show 0 < q * v₁ + (1 - q) * v₀
    nlinarith [mul_nonneg h3 h0.le, mul_nonneg (sub_nonneg.2 h4) (sub_pos.2 h1).le]
  · show 0 < q * v₂ + (1 - q) * v₁
    nlinarith [mul_nonneg h3 (sub_pos.2 h2).le, mul_nonneg (sub_nonneg.2 h4) h0.le]

/-- **The soft rule of a robot that decides for itself**: the probability with which it waits on the
ramp.

* `η`, `β`: the exponent of level L and how decided the rule is
* `v₀`, `v₁`, `v₂`, `q`: as in `aloneLow`

The result is a real. -/
noncomputable def aloneRule (η β v₀ v₁ v₂ q : ℝ) : ℝ :=
  softRule Finset.univ β (fun a => levelL η (aloneLow v₀ v₁ v₂ q a)) true

/-- The soft rule of a robot that decides for itself, without logarithms.

* `η`, `β`: the exponent of level L and how decided the rule is
* `v₀`, `v₁`, `v₂`, `h0`, `h1`, `h2`: as in `aloneLow`, positive and ordered (values implicit)
* `q`, `hq`: the forecast, a probability (`q` implicit)

The result is an equality. -/
theorem aloneRule_eq (η β : ℝ) (h0 : 0 < v₁) (h1 : v₁ < v₀) (h2 : v₁ < v₂) {q : ℝ}
    (hq : q ∈ Set.Icc 0 1) : aloneRule η β v₀ v₁ v₂ q =
      aloneLow v₀ v₁ v₂ q true ^ (-(β / η)) /
        (aloneLow v₀ v₁ v₂ q true ^ (-(β / η)) + aloneLow v₀ v₁ v₂ q false ^ (-(β / η))) := by
  rw [aloneRule, softRule_levelL β η (fun a _ => aloneLow_pos h0 h1 h2 hq a) (Finset.mem_univ _),
    Fintype.sum_bool]

/-- A robot that decides for itself waits on the ramp with a probability between 0 and 1.

* `η`, `β`: the exponent of level L and how decided the rule is
* `v₀`, `v₁`, `v₂`, `h0`, `h1`, `h2`: as in `aloneLow`, positive and ordered (values implicit)
* `q`, `hq`: the forecast, a probability (`q` implicit)

The result has two parts. -/
theorem aloneRule_mem (η β : ℝ) (h0 : 0 < v₁) (h1 : v₁ < v₀) (h2 : v₁ < v₂) {q : ℝ}
    (hq : q ∈ Set.Icc 0 1) :
    0 < aloneRule η β v₀ v₁ v₂ q ∧ aloneRule η β v₀ v₁ v₂ q < 1 := by
  have hA := Real.rpow_pos_of_pos (aloneLow_pos h0 h1 h2 hq true) (-(β / η))
  have hB := Real.rpow_pos_of_pos (aloneLow_pos h0 h1 h2 hq false) (-(β / η))
  rw [aloneRule_eq η β h0 h1 h2 hq]
  exact ⟨div_pos hA (add_pos hA hB), (div_lt_one (add_pos hA hB)).2 (lt_add_of_pos_right _ hB)⟩

/-- **The more a robot expects the other one on the ramp, the less often it waits there itself.**

* `η`, `β`, `hη`, `hβ`: the exponent of level L and how decided the rule is, positive (`η`, `β`
  implicit)
* `v₀`, `v₁`, `v₂`, `h0`, `h1`, `h2`: as in `aloneLow`, positive and ordered (values implicit)

The result: the soft rule falls strictly with the forecast. -/
theorem aloneRule_strictAntiOn {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) (h0 : 0 < v₁) (h1 : v₁ < v₀)
    (h2 : v₁ < v₂) : StrictAntiOn (aloneRule η β v₀ v₁ v₂) (Set.Icc 0 1) := by
  intro q hq q' hq' hqq
  have hr : -(β / η) < 0 := neg_lt_zero.2 (div_pos hβ hη)
  have hA := aloneLow_pos h0 h1 h2 hq true
  have hB := aloneLow_pos h0 h1 h2 hq false
  have hA' := aloneLow_pos h0 h1 h2 hq' true
  have hB' := aloneLow_pos h0 h1 h2 hq' false
  have h3 : aloneLow v₀ v₁ v₂ q true < aloneLow v₀ v₁ v₂ q' true := by
    show q * v₂ + (1 - q) * v₁ < q' * v₂ + (1 - q') * v₁
    nlinarith [mul_pos (sub_pos.2 hqq) (sub_pos.2 h2)]
  have h4 : aloneLow v₀ v₁ v₂ q' false < aloneLow v₀ v₁ v₂ q false := by
    show q' * v₁ + (1 - q') * v₀ < q * v₁ + (1 - q) * v₀
    nlinarith [mul_pos (sub_pos.2 hqq) (sub_pos.2 h1)]
  have h5 := Real.rpow_lt_rpow_of_neg hA h3 hr
  have h6 := Real.rpow_lt_rpow_of_neg hB' h4 hr
  rw [aloneRule_eq η β h0 h1 h2 hq, aloneRule_eq η β h0 h1 h2 hq']
  have pA := Real.rpow_pos_of_pos hA (-(β / η))
  have pB := Real.rpow_pos_of_pos hB (-(β / η))
  have pA' := Real.rpow_pos_of_pos hA' (-(β / η))
  have pB' := Real.rpow_pos_of_pos hB' (-(β / η))
  rw [div_lt_div_iff₀ (add_pos pA' pB') (add_pos pA pB)]
  nlinarith [mul_lt_mul'' h5 h6 pA'.le pB.le]

/-- The soft rule of a robot that decides for itself is continuous in the forecast.

* `η`, `β`: the exponent of level L and how decided the rule is
* `v₀`, `v₁`, `v₂`, `h0`, `h1`, `h2`: as in `aloneLow`, positive and ordered (values implicit)

The result is a proposition. -/
theorem continuousOn_aloneRule (η β : ℝ) (h0 : 0 < v₁) (h1 : v₁ < v₀) (h2 : v₁ < v₂) :
    ContinuousOn (aloneRule η β v₀ v₁ v₂) (Set.Icc 0 1) := by
  have hc : ∀ a, ContinuousOn (fun q => aloneLow v₀ v₁ v₂ q a ^ (-(β / η))) (Set.Icc 0 1) :=
    fun a => ContinuousOn.rpow_const (by cases a <;> (unfold aloneLow; fun_prop))
      fun q hq => Or.inl (aloneLow_pos h0 h1 h2 hq a).ne'
  refine ((hc true).div ((hc true).add (hc false)) fun q hq => ?_).congr fun q hq =>
    aloneRule_eq η β h0 h1 h2 hq
  exact (add_pos (Real.rpow_pos_of_pos (aloneLow_pos h0 h1 h2 hq true) _)
    (Real.rpow_pos_of_pos (aloneLow_pos h0 h1 h2 hq false) _)).ne'

/-- **There is exactly one probability that is its own forecast**: both robots follow the soft rule
with the forecast `q`, and then each waits on the ramp with the probability `q`.

* `η`, `β`, `hη`, `hβ`: the exponent of level L and how decided the rule is, positive (`η`, `β`
  implicit)
* `v₀`, `v₁`, `v₂`, `h0`, `h1`, `h2`: as in `aloneLow`, positive and ordered (values implicit)

The result is unique existence. -/
theorem exists_unique_forecast {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) (h0 : 0 < v₁) (h1 : v₁ < v₀)
    (h2 : v₁ < v₂) : ∃! q, q ∈ Set.Icc (0 : ℝ) 1 ∧ aloneRule η β v₀ v₁ v₂ q = q := by
  have hanti := aloneRule_strictAntiOn hη hβ h0 h1 h2
  have h00 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hcont : ContinuousOn (fun q => aloneRule η β v₀ v₁ v₂ q - q) (Set.Icc 0 1) :=
    (continuousOn_aloneRule η β h0 h1 h2).sub continuousOn_id
  obtain ⟨q, hq, hq0⟩ := intermediate_value_Icc' zero_le_one hcont
    (show (0 : ℝ) ∈ Set.Icc (aloneRule η β v₀ v₁ v₂ 1 - 1) (aloneRule η β v₀ v₁ v₂ 0 - 0) from
      ⟨(sub_neg.2 (aloneRule_mem η β h0 h1 h2 h11).2).le,
        (sub_zero (aloneRule η β v₀ v₁ v₂ 0)).symm ▸ (aloneRule_mem η β h0 h1 h2 h00).1.le⟩)
  refine ⟨q, ⟨hq, sub_eq_zero.1 hq0⟩, fun q' ⟨hq', e'⟩ => ?_⟩
  have e := sub_eq_zero.1 hq0
  rcases lt_trichotomy q' q with h | h | h
  · have := hanti hq' hq h
    rw [e, e'] at this
    exact absurd h this.not_gt
  · exact h
  · have := hanti hq hq' h
    rw [e, e'] at this
    exact absurd h this.not_gt

/-- **The soft rule becomes a sharp one**: the probability of an action that is worse than another
one goes to 0 with `β`.

* `Ar`: the actions (implicit)
* `t`: the menu (implicit)
* `Q`: the values (implicit)
* `a`, `b`, `ha`, `hb`, `h`: two actions of the menu, the first one worse (`a`, `b` implicit)

The result is the limit. -/
theorem tendsto_softRule_zero {Ar : Type} {t : Finset Ar} {Q : Ar → ℝ} {a b : Ar} (ha : a ∈ t)
    (hb : b ∈ t) (h : Q a < Q b) :
    Tendsto (fun β => softRule t β Q a) atTop (nhds 0) := by
  have hd : (2 : ℝ) ^ (Q a - Q b) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (sub_neg.2 h)
  have hd0 : (0 : ℝ) < 2 ^ (Q a - Q b) := Real.rpow_pos_of_pos two_pos _
  refine squeeze_zero (fun β => ?_) (fun β => ?_)
    (tendsto_rpow_atTop_of_base_lt_one _ (by linarith) hd)
  · rw [softRule, ite_eq_left ha]
    exact div_nonneg (Real.rpow_nonneg zero_le_two _)
      (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg zero_le_two _)
  · rw [softRule, ite_eq_left ha, ← Real.rpow_mul zero_le_two]
    have h1 : (2 : ℝ) ^ (β * Q b) ≤ ∑ a' ∈ t, (2 : ℝ) ^ (β * Q a') :=
      Finset.single_le_sum (f := fun a' => (2 : ℝ) ^ (β * Q a'))
        (fun _ _ => Real.rpow_nonneg zero_le_two _) hb
    refine (div_le_div_of_nonneg_left (Real.rpow_nonneg zero_le_two _)
      (Real.rpow_pos_of_pos two_pos _) h1).trans ?_
    rw [← Real.rpow_sub two_pos]
    exact (congrArg ((2 : ℝ) ^ ·) (by ring)).le

/-- **Forecasts that are right lie above the bound**: if both robots follow the soft rule with the
forecast `q` and it is right, then `q` is larger than the bound and smaller than one half, however
decided the rule is. So both robots are on the ramp with a probability larger than the square of
the bound.

* `η`, `β`, `hη`, `hβ`: the exponent of level L and how decided the rule is, positive (`η`, `β`
  implicit)
* `v₀`, `v₁`, `v₂`, `h0`, `h1`, `h2`: as in `aloneLow`, ordered as in `Street.order_near` (values
  implicit)
* `q`, `hq`, `e`: the forecast, a probability, which is right (`q` implicit)

The result has two parts. -/
theorem forecast_mem {η β : ℝ} (hη : 0 < η) (hβ : 0 < β) (h0 : 0 < v₁) (h1 : v₁ < v₀)
    (h2 : v₀ < v₂) {q : ℝ} (hq : q ∈ Set.Icc 0 1) (e : aloneRule η β v₀ v₁ v₂ q = q) :
    trustBound v₀ v₁ v₂ < q ∧ q < 1 / 2 := by
  have h12 := h1.trans h2
  have hr : -(β / η) < 0 := neg_lt_zero.2 (div_pos hβ hη)
  obtain ⟨hb0, hb1⟩ := trustBound_lt h1 h2
  have pA := Real.rpow_pos_of_pos (aloneLow_pos h0 h1 h12 hq true) (-(β / η))
  have pB := Real.rpow_pos_of_pos (aloneLow_pos h0 h1 h12 hq false) (-(β / η))
  rw [aloneRule_eq η β h0 h1 h12 hq] at e
  have hle : ¬ q ≤ trustBound v₀ v₁ v₂ := fun h => by
    have h3 : aloneLow v₀ v₁ v₂ q true ≤ aloneLow v₀ v₁ v₂ q false :=
      sub_nonpos.1 ((aloneLow_sub h1 h12 q).le.trans (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 h) (add_pos (sub_pos.2 h1) (sub_pos.2 h12)).le))
    have h4 := Real.rpow_le_rpow_of_nonpos (aloneLow_pos h0 h1 h12 hq true) h3 hr.le
    have h5 : 1 / 2 ≤ q := by
      rw [← e, div_le_div_iff₀ two_pos (add_pos pA pB)]
      linarith
    linarith
  have hlt := not_le.1 hle
  refine ⟨hlt, ?_⟩
  have h3 : aloneLow v₀ v₁ v₂ q false < aloneLow v₀ v₁ v₂ q true :=
    sub_pos.1 ((mul_pos (sub_pos.2 hlt) (add_pos (sub_pos.2 h1) (sub_pos.2 h12))).trans_eq
      (aloneLow_sub h1 h12 q).symm)
  have h4 := Real.rpow_lt_rpow_of_neg (aloneLow_pos h0 h1 h12 hq false) h3 hr
  rw [← e, div_lt_div_iff₀ (add_pos pA pB) two_pos]
  linarith

/-- **For more and more decided robots the forecasts that are right go to the bound**, not to 0.

* `η`, `hη`: the exponent of level L, positive (`η` implicit)
* `v₀`, `v₁`, `v₂`, `h0`, `h1`, `h2`: as in `aloneLow`, ordered as in `Street.order_near` (values
  implicit)
* `ε`, `hε`: a positive distance (`ε` implicit)

The result: for all large `β` every forecast that is right is closer than `ε` to the bound. -/
theorem forecast_near {η : ℝ} (hη : 0 < η) (h0 : 0 < v₁) (h1 : v₁ < v₀) (h2 : v₀ < v₂) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ β in atTop, ∀ q ∈ Set.Icc (0 : ℝ) 1, aloneRule η β v₀ v₁ v₂ q = q →
      trustBound v₀ v₁ v₂ < q ∧ q < trustBound v₀ v₁ v₂ + ε := by
  have h12 := h1.trans h2
  obtain ⟨hb0, hb1⟩ := trustBound_lt h1 h2
  obtain ⟨b, hb⟩ : ∃ b, b = trustBound v₀ v₁ v₂ := ⟨_, rfl⟩
  rw [← hb] at hb0 hb1
  by_cases h1' : b + ε ≤ 1
  · have hq₁ : b + ε ∈ Set.Icc (0 : ℝ) 1 := ⟨(add_pos hb0 hε).le, h1'⟩
    have h3 : aloneLow v₀ v₁ v₂ (b + ε) false < aloneLow v₀ v₁ v₂ (b + ε) true :=
      sub_pos.1 ((mul_pos (by rw [← hb]; linarith)
        (add_pos (sub_pos.2 h1) (sub_pos.2 h12))).trans_eq (aloneLow_sub h1 h12 _).symm)
    have h4 := tendsto_softRule_zero (t := Finset.univ)
      (Q := fun a => levelL η (aloneLow v₀ v₁ v₂ (b + ε) a)) (a := true) (b := false)
      (Finset.mem_univ _) (Finset.mem_univ _)
      (levelL_lt hη (aloneLow_pos h0 h1 h12 hq₁ false) h3)
    filter_upwards [h4.eventually_lt_const (add_pos hb0 hε), eventually_gt_atTop 0] with β h5 hβ
      q hq e
    refine ⟨(forecast_mem hη hβ h0 h1 h2 hq e).1, not_le.1 fun h6 => ?_⟩
    rw [← hb] at h6
    have h7 := (aloneRule_strictAntiOn hη hβ h0 h1 h12).antitoneOn hq₁ hq h6
    rw [e] at h7
    exact absurd (h6.trans h7) (not_le.2 h5)
  · filter_upwards [eventually_gt_atTop 0] with β hβ q hq e
    refine ⟨(forecast_mem hη hβ h0 h1 h2 hq e).1, ?_⟩
    rw [← hb]
    exact hq.2.trans_lt (not_le.1 h1')

namespace Street

variable {g : Street} {P : MetricPar}

/-- **The powerlessness counts of the four joint actions, if Ada is near.**

* `g`, `hg`, `P`, `hP`, `v`, `hv`, `x`, `hx`, `hfree`, `hblock`, `hmorning`, `hday`, `hN`, `hM`: as
  in `Street.order_near`

The result has four parts: they are positive; it does not matter which one of the robots waits on
the ramp; one of them is best; both are worst. -/
theorem lowOver_near (hg : g.Ok) (hP : Fits P) {v : ℝ} (hv : 0 ≤ v) {x : ℝ} (hx : 0 ≤ x)
    (hfree : g.inTime (g.arrive (false, false) x) = 1)
    (hblock : g.inTime (g.arrive (true, true) x) ≤ 1 / 2)
    (hmorning : g.arrive (true, true) x ≤ g.morning) (hday : 0 < g.day) (hN : 10 ≤ g.town)
    (hM : g.quarter + 4 ≤ g.town) :
    0 < g.lowOver true true P v [⟨.crossing, .run (true, false) x⟩, ⟨.way, .start⟩, ⟨.day, .dawn⟩] ∧
    g.lowOver true true P v [⟨.crossing, .run (true, false) x⟩, ⟨.way, .start⟩, ⟨.day, .dawn⟩] =
      g.lowOver true true P v
        [⟨.crossing, .run (false, true) x⟩, ⟨.way, .start⟩, ⟨.day, .dawn⟩] ∧
    g.lowOver true true P v [⟨.crossing, .run (true, false) x⟩, ⟨.way, .start⟩, ⟨.day, .dawn⟩] <
      g.lowOver true true P v
        [⟨.crossing, .run (false, false) x⟩, ⟨.way, .start⟩, ⟨.day, .dawn⟩] ∧
    g.lowOver true true P v [⟨.crossing, .run (false, false) x⟩, ⟨.way, .start⟩, ⟨.day, .dawn⟩] <
      g.lowOver true true P v
        [⟨.crossing, .run (true, true) x⟩, ⟨.way, .start⟩, ⟨.day, .dawn⟩] := by
  obtain ⟨h0, h1⟩ := arrive_le hg hx
  have h2 := h1.trans hmorning
  simp only [lowOver_ramp hg hP]
  rw [arrive_free hg (m := (true, false)) (by decide) hx,
    arrive_free hg (m := (false, true)) (by decide) hx, hfree]
  exact ⟨lowForm_pos hP hv _ h0 h2 hday zero_le_one le_rfl, lowForm_swap v _,
    lowForm_lt hP v (by decide) (by decide) (by decide) h0 h2 hday zero_le_one le_rfl,
    lowForm_blocked hP v h0 h1 hmorning hday (inTime_mem hg _).1 hblock hN hM⟩

end Street

end Ramp

end SafeAgents
