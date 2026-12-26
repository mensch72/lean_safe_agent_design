import SafeAgents.Levels.DiscreteModel

/-!
# Waits rounded to the nearest multiple of the step

`Discretise.roundUp` rounds each wait up to the next multiple of the step `δ`: a value is then too
low by a factor of at least `e^(-n ω δ)`, and never too high.  In another version each wait is
rounded to the *nearest* multiple (`roundNear`).

* `laplace_moved_mem`: a rule that moves each time by at most `a` changes the discounted probability
  of an event at most by the factor `e^(ω a)` up or down, for every law of the wait.
* `waitValue_moved_mem`: a value with at most `n` events to come changes at most by the factor
  `e^(n ω a)` up or down.
* `waitValue_roundNear_mem`: **with the nearest multiple the value changes at most by the factor
  `e^(n ω δ/2)` up or down**, since `a = δ/2` (`abs_roundNear_sub_le`).  The value can be too low
  or too high, each by at most `n ω δ/2` times the larger of the two values.

`VersionsRoundingEx.lean` shows that both factors are right.
-/

namespace SafeAgents.Discretise

open MeasureTheory Set

variable {ω δ : ℝ}

/-! ### The nearest multiple -/

/-- **The time rounded to the nearest multiple of the step** `δ`; a time in the middle between two
multiples is rounded up.

* `δ`: the step
* `t`: the time

The result is the multiple of `δ` that is nearest to `t`. -/
noncomputable def roundNear (δ t : ℝ) : ℝ := round (t / δ) * δ

/-- Rounding to the nearest multiple moves a time by at most half a step.

* `δ`: the step
* `hδ`: the hypothesis that it is positive
* `t`: the time

The result is `|roundNear δ t - t| ≤ δ / 2`. -/
theorem abs_roundNear_sub_le (hδ : 0 < δ) (t : ℝ) : |roundNear δ t - t| ≤ δ / 2 := by
  have h1 := mul_le_mul_of_nonneg_right (abs_sub_round (t / δ)) hδ.le
  have h2 : roundNear δ t - t = -((t / δ - round (t / δ)) * δ) := by
    rw [roundNear]
    field_simp
    ring
  rw [h2, abs_neg, abs_mul, abs_of_pos hδ]
  linarith

/-- A time from 0 on is rounded to a time from 0 on.

* `δ`: the step
* `hδ`: the hypothesis that it is positive
* `t`: the time
* `ht`: the hypothesis `0 ≤ t`

The result is `0 ≤ roundNear δ t`. -/
theorem roundNear_nonneg (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ roundNear δ t := by
  refine mul_nonneg (Int.cast_nonneg ?_) hδ.le
  rw [round_eq]
  exact Int.floor_nonneg.2 (by positivity)

/-- Rounding to the nearest multiple is measurable.

* `δ`: the step

The result is `Measurable (roundNear δ)`. -/
theorem measurable_roundNear (δ : ℝ) : Measurable (roundNear δ) := by
  have h : roundNear δ = fun t => (⌊t / δ + 1 / 2⌋ : ℝ) * δ := funext fun t => by
    rw [roundNear, round_eq]
  rw [h]
  exact (measurable_from_top.comp ((measurable_id.div_const δ).add_const _).floor).mul_const δ

/-! ### Any rule that moves times a little -/

/-- A wait whose times are moved, but not below 0, is a wait.

* `r`: the rule
* `hr`: the hypothesis that it is measurable
* `h0`: the hypothesis that it takes times from 0 on to times from 0 on
* `m`: the law of the wait
* `h`: the hypothesis that it is the law of a wait

The result is `IsTimeLaw (m.map r)`. -/
theorem isTimeLaw_moved {r : ℝ → ℝ} (hr : Measurable r) (h0 : ∀ t, 0 ≤ t → 0 ≤ r t) {m : Measure ℝ}
    (h : IsTimeLaw m) : IsTimeLaw (m.map r) where
  nonneg := by
    rw [Measure.map_apply hr measurableSet_Iio]
    exact measure_mono_null (fun t ht => lt_of_not_ge fun h1 => (h0 t h1).not_gt ht) h.nonneg
  le_one := by
    rw [Measure.map_apply hr MeasurableSet.univ]
    exact h.le_one

/-- **Moving the times of a wait, for every law of the wait**: a rule that moves each time by at
most `a` changes the discounted probability of the event at most by the factor `e^(ω a)` up or down.

* `ω`: the discount rate
* `hω`: the hypothesis `0 ≤ ω`
* `r`: the rule
* `hr`: the hypothesis that it is measurable
* `h0`: the hypothesis that it takes times from 0 on to times from 0 on
* `a`: the bound
* `ha`: the hypothesis that each time is moved by at most `a`
* `m`: the law of the wait
* `h`: the hypothesis that it is the law of a wait

The result is `e^(-ω a) L ≤ L'` and `e^(-ω a) L' ≤ L` for the discounted probabilities `L` before
and `L'` after the times are moved. -/
theorem laplace_moved_mem (hω : 0 ≤ ω) {r : ℝ → ℝ} (hr : Measurable r)
    (h0 : ∀ t, 0 ≤ t → 0 ≤ r t) {a : ℝ} (ha : ∀ t, |r t - t| ≤ a) {m : Measure ℝ}
    (h : IsTimeLaw m) : expFactor ω a * laplace ω m ≤ laplace ω (m.map r) ∧
      expFactor ω a * laplace ω (m.map r) ≤ laplace ω m := by
  have hi : Integrable (fun t => expFactor ω (r t)) m :=
    ((isTimeLaw_moved hr h0 h).integrable hω).comp_measurable hr
  have hl : laplace ω (m.map r) = ∫ t, expFactor ω (r t) ∂m :=
    integral_map hr.aemeasurable (by unfold expFactor; fun_prop)
  rw [hl]
  constructor
  · rw [laplace, ← integral_const_mul]
    refine integral_mono ((h.integrable hω).const_mul _) hi fun t => ?_
    simp only [expFactor, ← Real.exp_add]
    have := mul_le_mul_of_nonneg_left (abs_le.1 (ha t)).2 hω
    exact Real.exp_le_exp.2 (by linarith)
  · rw [laplace, ← integral_const_mul]
    refine integral_mono (hi.const_mul _) (h.integrable hω) fun t => ?_
    simp only [expFactor, ← Real.exp_add]
    have := mul_le_mul_of_nonneg_left (abs_le.1 (ha t)).1 hω
    exact Real.exp_le_exp.2 (by linarith)

/-! ### A whole model -/

variable {X : Type} {rank : X → ℕ}

/-- **Weights that keep at least the share `g`**: the value keeps at least the share `g ^ n`, if at
most `n` events are to come.  The weights may also grow.

* `X`: the states
* `rank`: the rank of each state, a bound for the number of events to come
* `p`: the probabilities of the moves
* `h`: the hypothesis that they lower the rank
* `hp`: the hypothesis that they are not negative
* `c`: the payments on entering a state
* `hc`: the hypothesis that they are not negative
* `w`, `w'`: the weights of the moves in the two models
* `hw`: the hypothesis that those of the first model are not negative
* `g`: the share
* `hg0`, `hg1`: the hypotheses `0 ≤ g` and `g ≤ 1`
* `hlo`: the hypothesis `g * w x y ≤ w' x y` for each move
* `n`: the number of events
* `x`: the state
* `hn`: the hypothesis that its rank is at most `n`

The result is `g ^ n * V ≤ V'` for the values `V`, `V'` of `x` in the two models. -/
theorem waitValue_ge_share {p : Kern ℝ X X} (h : RankDecreasing rank p)
    (hp : ∀ x, Meas.NonNeg (p x)) {c : X → ℝ} (hc : ∀ x, 0 ≤ c x) {w w' : X → X → ℝ}
    (hw : ∀ x y, 0 ≤ w x y) {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1)
    (hlo : ∀ x y, g * w x y ≤ w' x y) {n : ℕ} {x : X} (hn : rank x ≤ n) :
    g ^ n * waitValue rank c p w x ≤ waitValue rank c p w' x := by
  have hk : ∀ x, Meas.NonNeg (Meas.reweight (w x) (p x)) := fun x y => by
    rw [reweight_apply]
    exact mul_nonneg (hp x y) (hw x y)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hg0 hg1 hn)
    (linSolve_nonneg rank _ hk c hc x)).trans ?_
  refine linSolve_ge_share (rankDecreasing_reweight h w) (rankDecreasing_reweight h w') hk hg0 hg1
    (fun x y => ?_) hc (fun x => ?_) x
  · rw [Finsupp.smul_apply, smul_eq_mul, reweight_apply, reweight_apply]
    nlinarith [mul_le_mul_of_nonneg_left (hlo x y) (hp x y)]
  · split_ifs
    · rw [one_mul]
    · exact mul_le_of_le_one_left (hc x) hg1

/-- **A whole model whose waits are moved**: a rule that moves each time by at most `a` changes a
value with at most `n` events to come at most by the factor `e^(n ω a)` up or down.

* `ω`: the discount rate
* `X`: the states
* `rank`: the rank of each state, a bound for the number of events to come
* `p`: the probabilities of the moves
* `h`: the hypothesis that they lower the rank
* `hp`: the hypothesis that they are not negative
* `c`: the payments on entering a state
* `hc`: the hypothesis that they are not negative
* `m`: the law of the wait of each move
* `hm`: the hypothesis that they are laws of waits
* `hω`: the hypothesis `0 ≤ ω`
* `r`: the rule
* `hr`: the hypothesis that it is measurable
* `h0`: the hypothesis that it takes times from 0 on to times from 0 on
* `a`: the bound
* `ha`: the hypothesis that each time is moved by at most `a`
* `n`: the number of events
* `x`: the state
* `hn`: the hypothesis that its rank is at most `n`

The result is `e^(-n ω a) V ≤ V' ≤ e^(n ω a) V`, `V - V' ≤ n ω a V` and `V' - V ≤ n ω a V'` for the
value `V` of `x` with the exact waits and the value `V'` with the moved waits. -/
theorem waitValue_moved_mem {p : Kern ℝ X X} (h : RankDecreasing rank p)
    (hp : ∀ x, Meas.NonNeg (p x)) {c : X → ℝ} (hc : ∀ x, 0 ≤ c x) {m : X → X → Measure ℝ}
    (hm : ∀ x y, IsTimeLaw (m x y)) (hω : 0 ≤ ω) {r : ℝ → ℝ} (hr : Measurable r)
    (h0 : ∀ t, 0 ≤ t → 0 ≤ r t) {a : ℝ} (ha : ∀ t, |r t - t| ≤ a) {n : ℕ} {x : X}
    (hn : rank x ≤ n) :
    let V := waitValue rank c p (fun x y => laplace ω (m x y)) x
    let V' := waitValue rank c p (fun x y => laplace ω ((m x y).map r)) x
    (Real.exp (-(n * ω * a)) * V ≤ V' ∧ V' ≤ Real.exp (n * ω * a) * V) ∧
      V - V' ≤ n * ω * a * V ∧ V' - V ≤ n * ω * a * V' := by
  intro V V'
  have ha0 : 0 ≤ a := (abs_nonneg _).trans (ha 0)
  have hg1 : expFactor ω a ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hw : ∀ x y, 0 ≤ laplace ω (m x y) := fun x y => (laplace_mem hω (hm x y)).1
  have hw' : ∀ x y, 0 ≤ laplace ω ((m x y).map r) := fun x y =>
    (laplace_mem hω (isTimeLaw_moved hr h0 (hm x y))).1
  have e : expFactor ω a ^ n = Real.exp (-(n * ω * a)) := by
    rw [expFactor, ← Real.exp_nat_mul]
    ring_nf
  have h1 : Real.exp (-(n * ω * a)) * V ≤ V' := by
    rw [← e]
    exact waitValue_ge_share h hp hc hw (Real.exp_pos _).le hg1
      (fun x y => (laplace_moved_mem hω hr h0 ha (hm x y)).1) hn
  have h2 : Real.exp (-(n * ω * a)) * V' ≤ V := by
    rw [← e]
    exact waitValue_ge_share h hp hc hw' (Real.exp_pos _).le hg1
      (fun x y => (laplace_moved_mem hω hr h0 ha (hm x y)).2) hn
  have hnn : ∀ w : X → X → ℝ, (∀ x y, 0 ≤ w x y) → 0 ≤ waitValue rank c p w x := fun w hw =>
    linSolve_nonneg rank _ (fun x y => by
      rw [reweight_apply]
      exact mul_nonneg (hp x y) (hw x y)) c hc x
  have hV : 0 ≤ V := hnn _ hw
  have hV' : 0 ≤ V' := hnn _ hw'
  have h3 := Real.one_sub_le_exp_neg (n * ω * a)
  refine ⟨⟨h1, ?_⟩, ?_, ?_⟩
  · have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (n * ω * a)).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h4
  · linarith [mul_le_mul_of_nonneg_right h3 hV]
  · linarith [mul_le_mul_of_nonneg_right h3 hV']

/-- **A whole model with each wait rounded to the nearest multiple of the step**, for every law of
the waits: the value changes at most by the factor `e^(n ω δ/2)` up or down.

* `ω`, `δ`: the discount rate and the step
* `X`: the states
* `rank`: the rank of each state, a bound for the number of events to come
* `p`: the probabilities of the moves
* `h`: the hypothesis that they lower the rank
* `hp`: the hypothesis that they are not negative
* `c`: the payments on entering a state
* `hc`: the hypothesis that they are not negative
* `m`: the law of the wait of each move
* `hm`: the hypothesis that they are laws of waits
* `hω`, `hδ`: the hypotheses `0 ≤ ω` and `0 < δ`
* `n`: the number of events
* `x`: the state
* `hn`: the hypothesis that its rank is at most `n`

The result is `e^(-n ω δ/2) V ≤ V_δ ≤ e^(n ω δ/2) V`, `V - V_δ ≤ n ω δ/2 V` and
`V_δ - V ≤ n ω δ/2 V_δ` for the exact value `V` and the value `V_δ` with rounded waits. -/
theorem waitValue_roundNear_mem {p : Kern ℝ X X} (h : RankDecreasing rank p)
    (hp : ∀ x, Meas.NonNeg (p x)) {c : X → ℝ} (hc : ∀ x, 0 ≤ c x) {m : X → X → Measure ℝ}
    (hm : ∀ x y, IsTimeLaw (m x y)) (hω : 0 ≤ ω) (hδ : 0 < δ) {n : ℕ} {x : X} (hn : rank x ≤ n) :
    let V := waitValue rank c p (fun x y => laplace ω (m x y)) x
    let Vδ := waitValue rank c p (fun x y => laplace ω ((m x y).map (roundNear δ))) x
    (Real.exp (-(n * ω * (δ / 2))) * V ≤ Vδ ∧ Vδ ≤ Real.exp (n * ω * (δ / 2)) * V) ∧
      V - Vδ ≤ n * ω * (δ / 2) * V ∧ Vδ - V ≤ n * ω * (δ / 2) * Vδ :=
  waitValue_moved_mem h hp hc hm hω (measurable_roundNear δ) (fun _ => roundNear_nonneg hδ)
    (abs_roundNear_sub_le hδ) hn

end SafeAgents.Discretise
