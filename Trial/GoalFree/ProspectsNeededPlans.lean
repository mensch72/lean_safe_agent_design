import Trial.GoalFree.ProspectsCount

/-!
# Power without goals, with random times: `AxiomMorePlans` cannot be left out (trial, for review)

The axiom `Prospect.AxiomMorePlans` says that a plan adds nothing if some mixture of the other plans
reaches every outcome no later and no less surely. Of the axioms on prospects it is the only one
that compares two laws of the time to one and the same outcome. This file gives a metric that meets
the other axioms and not this one. (`ProspectsNeeded.lean` treats the others.)

The note's metric weighs a law of the time by the mean of `e^(−r D)`. Here it is weighed by another
number:

* `IsTimeWeight F`: what a weight `F` of a law of the time has to satisfy for the other axioms. It
  is a list of five properties, and the mean of `e^(−r D)` has them, too.
* `Prospect.atOnce F S`: the prospect `S` with every law of the time replaced by the chance `F` of
  the outcome, at once.
* **`ProspectAxioms.atOnce`**: if `X` meets the five axioms and `F` is such a weight, then
  `S ↦ X (S.atOnce F)` meets all of them but perhaps `AxiomMorePlans`.
* `squareDisc r`: the chance that the outcome comes at all, times the *square* of the mean of
  `e^(−r D)` given that it comes. It is such a weight (`isTimeWeight_squareDisc`).
* **`Prospect.morePlans_needed`**: with this weight `AxiomMorePlans` fails for `r > 0`. A plan that
  brings the outcome at once with the chance 1/2, and else much later, is worth less than the plan
  that brings it at once with the chance 1/2, and else not at all.

On situations, where the time to an outcome is fixed, this metric is the note's with the rate `2 r`,
and `AxiomMorePlans` holds there [by hand]. So the part of the axiom that the example violates is
the one that compares times.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `IsTimeWeight`, `Prospect.atOnce`, `squareDisc`.
-/

namespace SafeAgents

open Pool MeasureTheory Set

open scoped ENNReal

namespace GoalFree

/-! ### Weights of a law of the time -/

/-- **A weight of the law of a time** (for review): it says how much an outcome counts that comes
after a random time, or not at all. The mass of the law is the chance that the outcome comes.

* `F`: the weight, a number for each law

The result is a proposition, the conjunction of the fields. -/
structure IsTimeWeight (F : Measure ℝ → ℝ≥0∞) : Prop where
  /-- a chance in front of everything is a factor -/
  smul : ∀ (c : ℝ≥0∞) (μ : Measure ℝ), c ≠ ∞ → F (c • μ) = c * F μ
  /-- two ways to the same outcome, of which at most one occurs, count together at most as much as
  one by one -/
  add_le : ∀ μ ν : Measure ℝ, F (μ + ν) ≤ F μ + F ν
  /-- for a sum of two independent times the weights multiply -/
  conv : ∀ (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν], F (μ ∗ ν) = F μ * F ν
  /-- only what never comes has the weight 0 -/
  eq_zero : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ], F μ = 0 → μ = 0
  /-- the weight is at most the chance that the outcome comes, if nothing comes before now -/
  le_mass : ∀ μ : Measure ℝ, μ (Iio 0) = 0 → F μ ≤ μ univ

/-- what never comes has the weight 0.

* `hF`: `GoalFree.IsTimeWeight F`
* `F`: the weight (implicit), with `hF`

The result is the equation. -/
theorem IsTimeWeight.zero {F : Measure ℝ → ℝ≥0∞} (hF : IsTimeWeight F) : F 0 = 0 := by
  have h := hF.smul 0 0 ENNReal.zero_ne_top
  rwa [zero_smul, zero_mul] at h

/-- **Every outcome comes at once, with its weight as the chance.**

* `F`: the weight of a law of the time
* `S`: the prospect

The result is a prospect with the same outcomes, plans and volumes. -/
noncomputable def Prospect.atOnce (F : Measure ℝ → ℝ≥0∞) (S : Prospect) : Prospect where
  Out := S.Out
  Opt := S.Opt
  law := fun a y => F (S.law a y) • Measure.dirac 0
  vol := S.vol

variable {F : Measure ℝ → ℝ≥0∞}

/-- the prospect with the weights as chances has its laws.

* `hF`, `hS`: `GoalFree.IsTimeWeight F`; `S.Ok`
* `F`: the weight (implicit), with `hF`
* `S`: the prospect (implicit), with `hS`: its laws

The result is `Prospect.Ok`. -/
theorem Prospect.Ok.atOnce (hF : IsTimeWeight F) {S : Prospect} (hS : S.Ok) : (S.atOnce F).Ok where
  mass := fun a => by
    change ∑ y, (F (S.law a y) • Measure.dirac 0 : Measure ℝ) univ ≤ 1
    simp only [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact (Finset.sum_le_sum fun y _ => hF.le_mass _ (hS.later a y)).trans (hS.mass a)
  later := fun a y => by
    change (F (S.law a y) • Measure.dirac 0 : Measure ℝ) (Iio 0) = 0
    rw [_root_.smul_apply, Measure.dirac_apply' _ measurableSet_Iio,
      indicator_of_notMem (by simp), smul_zero]
  vol := hS.vol
  some := by
    obtain ⟨a, y, h⟩ := hS.some
    have := hS.finite a y
    refine ⟨a, y, fun h0 => h (hF.eq_zero _ ?_)⟩
    have h1 : (F (S.law a y) • Measure.dirac 0 : Measure ℝ) univ = 0 := by
      have h2 : (F (S.law a y) • Measure.dirac 0 : Measure ℝ) = 0 := h0
      rw [h2]
      rfl
    rwa [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one] at h1

/-- **If a metric meets the axioms, then the metric that reads the weights as chances at once meets
all of them but perhaps the one on further plans.**

* `hX`, `hF`: `GoalFree.ProspectAxioms X`; `GoalFree.IsTimeWeight F`
* `X`: the metric (implicit), with `hX`: the five axioms
* `F`: the weight (implicit), with `hF`

The result is the conjunction of the other four axioms for `S ↦ X (S.atOnce F)`. -/
theorem ProspectAxioms.atOnce {X : Prospect → ℝ} (hX : ProspectAxioms X) (hF : IsTimeWeight F) :
    Prospect.AxiomUnsteered (fun S => X (S.atOnce F)) ∧
      Prospect.AxiomOneAfterOther (fun S => X (S.atOnce F)) ∧
        Prospect.AxiomSeenLot (fun S => X (S.atOnce F)) ∧
          Prospect.AxiomLotForChoice fun S => X (S.atOnce F) := by
  refine ⟨fun S Ω _ κ hS hκ hz => ?_, fun S T hS hT => ?_, ?_, fun S T hS hT => ?_⟩
  · -- the weights of the new outcomes are at most those that the channel gives
    refine le_trans ?_ (hX.unsteered (S.atOnce F) Ω κ (hS.atOnce hF) hκ hz)
    refine hX.morePlans.pure ((hS.noise hκ hz).atOnce hF) ((hS.atOnce hF).noise hκ hz) fun a =>
      ⟨a, fun z t => ?_⟩
    change (F (∑ y, ENNReal.ofReal (κ y z) • S.law a y) • Measure.dirac 0 : Measure ℝ) (Iic t) ≤
      (∑ y, ENNReal.ofReal (κ y z) • F (S.law a y) • Measure.dirac 0 : Measure ℝ) (Iic t)
    simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul]
    gcongr
    refine (Finset.le_sum_of_subadditive F hF.zero.le hF.add_le _ _).trans
      (Finset.sum_le_sum fun y _ => ?_)
    rw [hF.smul _ _ ENNReal.ofReal_ne_top]
  · have e : (S.andThen T).atOnce F = (S.atOnce F).andThen (T.atOnce F) := by
      have h : ∀ (a : S.Opt × (S.Out → T.Opt)) (z : S.Out × T.Out),
          F (S.law a.1 z.1 ∗ T.law (a.2 z.1) z.2) • Measure.dirac (0 : ℝ) =
            (F (S.law a.1 z.1) • Measure.dirac 0) ∗ (F (T.law (a.2 z.1) z.2) • Measure.dirac 0) :=
        fun a z => by
          have := hS.finite a.1 z.1
          have := hT.finite (a.2 z.1) z.2
          rw [hF.conv, Measure.conv_smul_left, Measure.conv_smul_right, Measure.dirac_conv_dirac,
            smul_smul, add_zero]
      unfold Prospect.atOnce Prospect.andThen
      congr 1
      funext a z
      exact h a z
    change X ((S.andThen T).atOnce F) = _
    rw [e]
    exact hX.oneAfterOther _ _ (hS.atOnce hF) (hT.atOnce hF)
  · obtain ⟨φ, hφ, h⟩ := hX.seenLot
    refine ⟨φ, hφ, fun C _ γ S h0 h1 hS => ?_⟩
    have e : (Prospect.lot γ S).atOnce F = Prospect.lot γ fun c => (S c).atOnce F := by
      unfold Prospect.atOnce Prospect.lot
      congr 1
      funext f z
      rw [hF.smul _ _ ENNReal.ofReal_ne_top, smul_smul]
    change φ (X ((Prospect.lot γ S).atOnce F)) = _
    rw [e]
    exact h C γ _ h0 h1 fun c => (hS c).atOnce hF
  · have e : (S.choice T).atOnce F = (S.atOnce F).choice (T.atOnce F) := by
      unfold Prospect.atOnce Prospect.choice
      congr 1
      funext a z
      rcases a with a | b <;> rcases z with y | z <;> simp [hF.zero]
    have e' : (S.coin T).atOnce F = (S.atOnce F).coin (T.atOnce F) := by
      unfold Prospect.atOnce Prospect.coin
      congr 1
      funext a z
      rcases z with y | z
      · simp only [Sum.elim_inl]
        rw [hF.smul _ _ ENNReal.ofReal_ne_top, smul_smul]
      · simp only [Sum.elim_inr]
        rw [hF.smul _ _ ENNReal.ofReal_ne_top, smul_smul]
    change X ((S.coin T).atOnce F) = X ((S.choice T).atOnce F) - 1
    rw [e, e']
    exact hX.lotForChoice _ _ (hS.atOnce hF) (hT.atOnce hF)

/-! ### The square of the mean discount -/

/-- **The chance that the outcome comes, times the square of the mean discount given that it comes**
(for review): `q · E[e^(−r D) | it comes]²`, with `q` the chance that it comes. An example only.

* `r`: the rate
* `μ`: the law of the time; `q` is its mass

The result is an extended nonnegative real, `E[e^(−r D); it comes]² / q`. -/
noncomputable def squareDisc (r : ℝ) (μ : Measure ℝ) : ℝ≥0∞ := meanDisc r μ ^ 2 / μ univ

/-- the inequality behind it: `(a + b)² / (p + q) ≤ a² / p + b² / q`.

* `a`, `b`, `p`, `q`: extended nonnegative reals

The result is the inequality. -/
theorem add_sq_div_le (a b p q : ℝ≥0∞) : (a + b) ^ 2 / (p + q) ≤ a ^ 2 / p + b ^ 2 / q := by
  -- the cases in which one of the numbers is 0 or infinite
  rcases eq_or_ne p 0 with rfl | hp
  · rcases eq_or_ne a 0 with rfl | ha
    · simp
    · rw [ENNReal.div_zero (pow_ne_zero 2 ha), top_add]
      exact le_top
  rcases eq_or_ne q 0 with rfl | hq
  · rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [ENNReal.div_zero (pow_ne_zero 2 hb), add_top]
      exact le_top
  rcases eq_or_ne p ∞ with rfl | hp'
  · simp
  rcases eq_or_ne q ∞ with rfl | hq'
  · simp
  rcases eq_or_ne a ∞ with rfl | ha
  · simp [ENNReal.top_div_of_ne_top hp']
  rcases eq_or_ne b ∞ with rfl | hb
  · simp [ENNReal.top_div_of_ne_top hq']
  lift a to NNReal using ha
  lift b to NNReal using hb
  lift p to NNReal using hp'
  lift q to NNReal using hq'
  have hp0 : p ≠ 0 := fun h => hp (by rw [h, ENNReal.coe_zero])
  have hq0 : q ≠ 0 := fun h => hq (by rw [h, ENNReal.coe_zero])
  have key : (a + b) ^ 2 / (p + q) ≤ a ^ 2 / p + b ^ 2 / q := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have p0 : (0 : ℝ) < p := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hp0)
    have q0 : (0 : ℝ) < q := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hq0)
    rw [div_add_div _ _ p0.ne' q0.ne', div_le_div_iff₀ (add_pos p0 q0) (mul_pos p0 q0)]
    linarith [sq_nonneg ((a : ℝ) * q - b * p)]
  have hpq : p + q ≠ 0 := fun h => hp0 (add_eq_zero.1 h).1
  rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_pow, ← ENNReal.coe_pow,
    ← ENNReal.coe_pow, ← ENNReal.coe_div hpq, ← ENNReal.coe_div hp0, ← ENNReal.coe_div hq0,
    ← ENNReal.coe_add]
  exact ENNReal.coe_le_coe.2 key

/-- **`squareDisc r` is a weight of a law of the time.**

* `hr`: `0 ≤ r`
* `r`: the rate (implicit), with `hr`: `0 ≤ r`

The result is the list of the five properties. -/
theorem isTimeWeight_squareDisc {r : ℝ} (hr : 0 ≤ r) : IsTimeWeight (squareDisc r) where
  smul := fun c μ hc => by
    unfold squareDisc
    rw [meanDisc_smul, _root_.smul_apply, smul_eq_mul]
    rcases eq_or_ne c 0 with rfl | h0
    · simp
    · rw [mul_pow, pow_two c, mul_assoc, ENNReal.mul_div_mul_left _ _ h0 hc, mul_div_assoc]
  add_le := fun μ ν => by
    unfold squareDisc
    have e : meanDisc r (μ + ν) = meanDisc r μ + meanDisc r ν := lintegral_add_measure _ _ _
    rw [e, _root_.add_apply]
    exact add_sq_div_le _ _ _ _
  conv := fun μ ν _ _ => by
    have m : ∀ μ : Measure ℝ, μ univ = meanDisc 0 μ := fun μ => by simp [meanDisc]
    have h1 : meanDisc 0 μ ≠ ∞ := m μ ▸ measure_ne_top μ univ
    have h2 : meanDisc 0 ν ≠ ∞ := m ν ▸ measure_ne_top ν univ
    unfold squareDisc
    rw [m, m, m, meanDisc_conv, meanDisc_conv, mul_pow, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr h2) (Or.inl h1), mul_mul_mul_comm, ← div_eq_mul_inv, ← div_eq_mul_inv]
  eq_zero := fun μ _ h => by
    unfold squareDisc at h
    rcases ENNReal.div_eq_zero_iff.1 h with h | h
    · exact (meanDisc_eq_zero_iff r μ).1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    · exact absurd h (measure_ne_top μ univ)
  le_mass := fun μ h => by
    refine ENNReal.div_le_of_le_mul ?_
    rw [pow_two]
    exact mul_le_mul' (meanDisc_le_mass hr h) (meanDisc_le_mass hr h)

/-- **The count of the note's metric with another weight of the times**: `∑_y v_y^(1−ζ) f_y^ζ`, with
`f_y` the greatest weight of the outcome `y` over all plans.

* `F`: the weight of a law of the time
* `ζ`: the exponent
* `S`: the prospect

The result is the equation. -/
theorem prospectValue_atOnce (F : Measure ℝ → ℝ≥0∞) (ζ : ℝ) (S : Prospect) :
    prospectValue ζ 0 (S.atOnce F) =
      ∑ y, S.vol y ^ (1 - ζ) * (⨆ a, F (S.law a y)).toReal ^ ζ := by
  refine Finset.sum_congr rfl fun y _ => ?_
  change S.vol y ^ (1 - ζ) *
    (⨆ a, meanDisc 0 (F (S.law a y) • Measure.dirac 0)).toReal ^ ζ = _
  simp only [meanDisc_smul, meanDisc_dirac, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one,
    mul_one]

/-- **With the square of the mean discount a chance that comes later counts against a plan.** The
first plan brings one outcome at once with the chance 1/2, and else nothing. The second one brings
it at once with the chance 1/2, and else after the time at which the discount is 1/4. The second is
sooner and surer, but its weight is 25/64, that of the first 1/2.

* `hζ`, `hr`: `1 ≤ ζ`; `0 < r`
* `ζ`, `r`: the exponent and the rate (implicit), with `hζ`: `1 ≤ ζ`, `hr`: `0 < r`

The result is the negation of the axiom on further plans. -/
theorem not_morePlans_squareDisc {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 < r) :
    ¬ Prospect.AxiomMorePlans fun S => prospectPower ζ 0 (S.atOnce (squareDisc r)) := by
  intro h
  have hF := isTimeWeight_squareDisc hr.le
  have z0 : 0 < ζ := one_pos.trans_le hζ
  obtain ⟨T, hT, eT⟩ : ∃ T : ℝ, 0 ≤ T ∧ Real.exp (-(r * T)) = 1 / 4 := by
    refine ⟨Real.log 4 / r, div_nonneg (Real.log_nonneg (by norm_num)) hr.le, ?_⟩
    rw [mul_div_cancel₀ _ hr.ne', Real.exp_neg, Real.exp_log (by norm_num), one_div]
  obtain ⟨c, hc⟩ : ∃ c, c = ENNReal.ofReal (1 / 2) := ⟨_, rfl⟩
  have c2 : c + c = 1 := by
    rw [hc, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure ℝ, μ = c • Measure.dirac 0 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Measure ℝ, ν = c • Measure.dirac 0 + c • Measure.dirac T := ⟨_, rfl⟩
  have hP : (⟨Unit, Unit, fun _ _ => μ, fun _ => 1⟩ : Prospect).Ok := by
    rw [hμ, hc]
    exact Prospect.ok_point one_half_pos (by norm_num) one_pos le_rfl
  have hQ : (⟨Unit, Unit, fun _ _ => ν, fun _ => 1⟩ : Prospect).Ok := by
    refine ⟨fun _ => ?_, fun _ _ => ?_, fun _ => one_pos, ⟨(), (), fun h0 => ?_⟩⟩
    · change ∑ _ : Unit, ν univ ≤ 1
      simp [hν, c2]
    · change ν (Iio 0) = 0
      rw [hν, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        Measure.dirac_apply' _ measurableSet_Iio, Measure.dirac_apply' _ measurableSet_Iio,
        indicator_of_notMem (by simp), indicator_of_notMem (by simpa using hT), smul_zero, add_zero]
    · have h1 : ν univ = 0 := by
        have h2 : ν = 0 := h0
        rw [h2]
        rfl
      simp [hν, c2] at h1
  have k := h.pure hP hQ fun a => ⟨a, fun _ t => by
    rw [hμ, hν, _root_.add_apply]
    exact le_self_add⟩
  replace k := (prospectPower_le_iff z0 le_rfl (hP.atOnce hF) (hQ.atOnce hF)).1 k
  rw [prospectValue_atOnce, prospectValue_atOnce] at k
  change ∑ _ : Unit, (1 : ℝ) ^ (1 - ζ) * (⨆ _ : Unit, squareDisc r μ).toReal ^ ζ ≤
    ∑ _ : Unit, (1 : ℝ) ^ (1 - ζ) * (⨆ _ : Unit, squareDisc r ν).toReal ^ ζ at k
  have w1 : squareDisc r μ = ENNReal.ofReal (1 / 2) := by
    rw [hμ, hF.smul _ _ (hc ▸ ENNReal.ofReal_ne_top), squareDisc, meanDisc_dirac, hc]
    simp
  have w2 : squareDisc r ν = ENNReal.ofReal (25 / 64) := by
    have m : ν univ = 1 := by simp [hν, c2]
    have d : meanDisc r ν = ENNReal.ofReal (5 / 8) := by
      have e : meanDisc r ν = meanDisc r (c • Measure.dirac 0) + meanDisc r (c • Measure.dirac T) :=
        hν ▸ lintegral_add_measure _ _ _
      rw [e, meanDisc_smul, meanDisc_smul, meanDisc_dirac, meanDisc_dirac, eT, mul_zero, neg_zero,
        Real.exp_zero, hc, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [squareDisc, m, d, div_one, ← ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [w1, w2] at k
  simp only [Real.one_rpow, one_mul, iSup_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_unit, one_smul] at k
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)] at k
  exact absurd k (not_le.2 (Real.rpow_lt_rpow (by norm_num) (by norm_num) z0))

/-- **`AxiomMorePlans` cannot be left out**: the note's metric with the square of the mean discount
in the place of the mean discount meets the other four axioms and not this one.

* `hζ`, `hr`: `1 ≤ ζ`; `0 < r`
* `ζ`, `r`: the exponent and the rate (implicit), with `hζ`: `1 ≤ ζ`, `hr`: `0 < r`

The result is the negation of the axiom and the conjunction of the other four. -/
theorem Prospect.morePlans_needed {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 < r) :
    ¬ AxiomMorePlans (fun S => prospectPower ζ 0 (S.atOnce (squareDisc r))) ∧
      AxiomUnsteered (fun S => prospectPower ζ 0 (S.atOnce (squareDisc r))) ∧
        AxiomOneAfterOther (fun S => prospectPower ζ 0 (S.atOnce (squareDisc r))) ∧
          AxiomSeenLot (fun S => prospectPower ζ 0 (S.atOnce (squareDisc r))) ∧
            AxiomLotForChoice fun S => prospectPower ζ 0 (S.atOnce (squareDisc r)) :=
  ⟨not_morePlans_squareDisc hζ hr,
    (prospect_axioms hζ le_rfl).atOnce (isTimeWeight_squareDisc hr.le)⟩

end GoalFree

end SafeAgents
