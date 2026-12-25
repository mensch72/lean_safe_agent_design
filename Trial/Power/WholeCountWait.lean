import Trial.Power.CompoundMetric
import Trial.Power.WholeCountCore

/-!
# Trial: the capability of a random wait, from axioms

What a count reads of the wait until a waypoint. The wait has a law with finite support on
`[0, ∞)` whose mass is the probability of reaching the waypoint (`IsWaitLaw`); the total of two
independent waits has the convolution of their laws (`waitConv`).

* **The type of durations is ℝ, with laws on `[0, ∞)`** (a technical choice): the other levels of
  the metric (`metricP`, `metricVL`, `metricL`) are defined for durations in ℝ, and a negative
  duration is excluded by a condition on the law, so that no hierarchy has to be translated.
* **The capability** (`IsCapability`, level C): a functional `κ` on such laws that is additive,
  multiplicative under `waitConv`, 1 at the sure wait 0, not increasing in a sure wait, and
  positive at some sure wait `d > 0`. `isCapability_iff`: exactly `κ(μ) = ∫ e^(−ω d) dμ(d)`,
  `ω ≥ 0`. Without the last clause there is one more solution, `κ(μ) = μ({0})`
  (`capability_atZero`): only an immediate landing counts.
* **Two readings of a random wait**, side by side. `B(μ)` is what a waypoint of volume 1 with the
  law `μ` adds, `B(p δ₀) = p^ζ`. *Substitution* (laws that count alike may be exchanged as parts of
  a law) gives `B(μ) = κ(μ)^ζ` (`reading_subst`). *Mean* (given that the waypoint is reached, the
  wait is a chance event over which the count is averaged) gives
  `B(μ) = q^(ζ−1) ∫ e^(−ζ ω d) dμ(d)` with `q` the mass of `μ` (`reading_mean`). They agree on
  every sure wait; the numbers are different when the wait is random, `ζ ≠ 1` and `ω > 0`.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **The law of the wait** until a waypoint, on the event that it is reached: weights that are not
negative, with total mass at most 1 (the probability of reaching the waypoint), on durations that
are not negative.

* `μ`: the law

The result is a proposition, the conjunction of the fields. -/
structure IsWaitLaw (μ : Meas ℝ ℝ) : Prop where
  /-- the weights are not negative and have at most the mass 1 -/
  sub : Meas.IsSubProb μ
  /-- no wait is negative -/
  nonneg : ∀ d ∈ μ.support, 0 ≤ d

/-- **The law of the total of two independent waits**, the convolution `μ ∗ ν`: first a wait with
the law `μ`, then one with the law `ν`. The masses, the probabilities of the two landings, are
multiplied.

* `μ`, `ν`: the laws of the two waits

The result is a law on ℝ. -/
noncomputable def waitConv (μ ν : Meas ℝ ℝ) : Meas ℝ ℝ :=
  Meas.bind μ fun d => Meas.map (fun e => d + e) ν

/-- **The axioms of level C on a random wait** (for review): `κ(μ)` is the capability of reaching a
waypoint after a wait with the law `μ`.

* `κ`: the capability, a functional on the laws of waits

The result is a proposition, the conjunction of the fields. -/
structure IsCapability (κ : Meas ℝ ℝ → ℝ) : Prop where
  /-- **additive**: the capabilities of two ways to the waypoint that exclude each other add up -/
  add : ∀ μ ν, IsWaitLaw μ → IsWaitLaw ν → IsWaitLaw (μ + ν) → κ (μ + ν) = κ μ + κ ν
  /-- **multiplicative**: one wait after the other multiplies the capabilities -/
  conv : ∀ μ ν, IsWaitLaw μ → IsWaitLaw ν → κ (waitConv μ ν) = κ μ * κ ν
  /-- a sure landing at once has the capability 1 -/
  now : κ (Meas.pure 0) = 1
  /-- a longer sure wait does not have a larger capability -/
  antitone : ∀ d e : ℝ, 0 ≤ d → d ≤ e → κ (Meas.pure e) ≤ κ (Meas.pure d)
  /-- some wait `d > 0` leaves a capability -/
  some_wait : ∃ d : ℝ, 0 < d ∧ 0 < κ (Meas.pure d)

namespace WholeCount

/-! ### Laws of waits -/

/-- a multiple of a point mass is a single weight.

* `p`: the weight
* `d`: the point

The result is `p • Meas.pure d = Finsupp.single d p`. -/
theorem smul_pure (p d : ℝ) : p • (Meas.pure d : Meas ℝ ℝ) = Finsupp.single d p := by
  simp [Meas.pure]

/-- the mass of a multiple.

* `p`: the factor
* `μ`: the law

The result is `mass (p • μ) = p * mass μ`. -/
theorem mass_smul (p : ℝ) (μ : Meas ℝ ℝ) : Meas.mass (p • μ) = p * Meas.mass μ := by
  rw [Meas.mass_eq_expect, Meas.expect_smul, ← Meas.mass_eq_expect, smul_eq_mul]

/-- the mass of a sum.

* `μ`, `ν`: the laws

The result is `mass (μ + ν) = mass μ + mass ν`. -/
theorem mass_add (μ ν : Meas ℝ ℝ) : Meas.mass (μ + ν) = Meas.mass μ + Meas.mass ν := by
  rw [Meas.mass_eq_expect, Meas.expect_add, ← Meas.mass_eq_expect, ← Meas.mass_eq_expect]

/-- a multiple of the law of a wait by a probability is the law of a wait.

* `μ`: the law (implicit)
* `h`: it is the law of a wait
* `p`: the factor (implicit)
* `hp`, `hp1`: `0 ≤ p ≤ 1`

The result is `IsWaitLaw (p • μ)`. -/
theorem isWaitLaw_smul {μ : Meas ℝ ℝ} (h : IsWaitLaw μ) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsWaitLaw (p • μ) := by
  refine ⟨⟨(Meas.nonNeg_iff _).2 fun a => ?_, ?_⟩, fun d hd => h.nonneg d (Finsupp.support_smul hd)⟩
  · rw [Finsupp.smul_apply, smul_eq_mul]
    exact mul_nonneg hp ((Meas.nonNeg_iff _).1 h.sub.1 a)
  · rw [mass_smul]
    have h0 : 0 ≤ Meas.mass μ := Finset.sum_nonneg fun a _ => (Meas.nonNeg_iff _).1 h.sub.1 a
    nlinarith [h.sub.2]

/-- a sure wait, reached with the probability `p`, has the law of a wait.

* `d`: the wait (implicit)
* `hd`: `0 ≤ d`
* `p`: the probability (implicit)
* `hp`, `hp1`: `0 ≤ p ≤ 1`

The result is `IsWaitLaw (p • Meas.pure d)`. -/
theorem isWaitLaw_sure {d : ℝ} (hd : 0 ≤ d) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    IsWaitLaw (p • Meas.pure d) := by
  refine isWaitLaw_smul ⟨⟨(Meas.isProb_pure d).1, (Meas.isProb_pure (K := ℝ) d).2.le⟩, ?_⟩ hp hp1
  intro e he
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset he)]
  exact hd

/-- a sum of laws of waits with at most the mass 1 is the law of a wait.

* `μ`, `ν`: the laws (implicit)
* `h`, `h'`: they are laws of waits
* `hm`: the masses add up to at most 1

The result is `IsWaitLaw (μ + ν)`. -/
theorem isWaitLaw_add {μ ν : Meas ℝ ℝ} (h : IsWaitLaw μ) (h' : IsWaitLaw ν)
    (hm : Meas.mass μ + Meas.mass ν ≤ 1) : IsWaitLaw (μ + ν) := by
  classical
  refine ⟨⟨(Meas.nonNeg_iff _).2 fun a => ?_, by rwa [mass_add]⟩, fun d hd => ?_⟩
  · rw [Finsupp.add_apply]
    exact add_nonneg ((Meas.nonNeg_iff _).1 h.sub.1 a) ((Meas.nonNeg_iff _).1 h'.sub.1 a)
  · rcases Finset.mem_union.1 (Finsupp.support_add hd) with hd | hd
    · exact h.nonneg d hd
    · exact h'.nonneg d hd

/-- the total of two waits has the law of a wait.

* `μ`, `ν`: the laws (implicit)
* `h`, `h'`: they are laws of waits

The result is `IsWaitLaw (waitConv μ ν)`. -/
theorem isWaitLaw_conv {μ ν : Meas ℝ ℝ} (h : IsWaitLaw μ) (h' : IsWaitLaw ν) :
    IsWaitLaw (waitConv μ ν) := by
  classical
  refine ⟨h.sub.bind fun d _ => ?_, fun x hx => ?_⟩
  · rw [Meas.map_eq_bind]
    exact h'.sub.bind fun e _ => ⟨(Meas.isProb_pure (d + e)).1, (Meas.isProb_pure (K := ℝ) _).2.le⟩
  · obtain ⟨d, hd, hx⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hx)
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.support_smul hx))
    exact add_nonneg (h.nonneg d hd) (h'.nonneg e he)

/-- a landing at once with the probability `p`, then a wait.

* `p`: the probability
* `μ`: the law of the wait

The result is `waitConv (p • Meas.pure 0) μ = p • μ`. -/
theorem waitConv_now_left (p : ℝ) (μ : Meas ℝ ℝ) : waitConv (p • Meas.pure 0) μ = p • μ := by
  unfold waitConv
  rw [Meas.bind_eq_expect, Meas.expect_smul, Meas.expect_pure]
  congr 1
  have e : (fun e : ℝ => 0 + e) = id := funext fun e => zero_add e
  rw [e]
  exact Finsupp.mapDomain_id

/-- a wait, then a landing at once with the probability `p`.

* `p`: the probability
* `μ`: the law of the wait

The result is `waitConv μ (p • Meas.pure 0) = p • μ`. -/
theorem waitConv_now_right (p : ℝ) (μ : Meas ℝ ℝ) : waitConv μ (p • Meas.pure 0) = p • μ := by
  unfold waitConv
  have e : (fun d : ℝ => Meas.map (fun e => d + e) (p • (Meas.pure 0 : Meas ℝ ℝ))) =
      fun d => p • Meas.pure d := funext fun d => by
    rw [smul_pure, smul_pure, Meas.map, Finsupp.mapDomain_single, add_zero]
  rw [e, Meas.bind_eq_expect, Meas.expect_smul_fun, ← Meas.bind_eq_expect, Meas.bind_pure]

/-- two sure waits.

* `d`, `e`: the waits

The result is `waitConv (Meas.pure d) (Meas.pure e) = Meas.pure (d + e)`. -/
theorem waitConv_sure (d e : ℝ) :
    waitConv (Meas.pure d) (Meas.pure e) = (Meas.pure (d + e) : Meas ℝ ℝ) := by
  unfold waitConv
  rw [Meas.pure_bind, Meas.pure, Meas.map, Finsupp.mapDomain_single, Meas.pure]

/-- the expectation of a function that turns sums into products, under the total of two waits.

* `f`: the function (implicit)
* `hf`: `f (d + e) = f d * f e`
* `μ`, `ν`: the laws

The result is `expect (waitConv μ ν) f = expect μ f * expect ν f`. -/
theorem expect_waitConv {f : ℝ → ℝ} (hf : ∀ d e, f (d + e) = f d * f e) (μ ν : Meas ℝ ℝ) :
    Meas.expect (waitConv μ ν) f = Meas.expect μ f * Meas.expect ν f := by
  unfold waitConv
  rw [Meas.expect_bind]
  have e : ∀ d, Meas.expect (Meas.map (fun e => d + e) ν) f = Meas.expect ν f * f d := fun d => by
    rw [Meas.expect_map]
    show Meas.expect ν (fun e => f (d + e)) = _
    simp only [hf]
    rw [expect_mul_left, mul_comm]
  simp only [e]
  rw [expect_mul_left, mul_comm]

/-- **Induction over the laws of waits**: from no wait at all, one sure wait at a time.

* `P`: the property (implicit)
* `h0`: it holds for the law 0
* `hs`: with `ν` it holds for `p δ_d + ν`, if this is the law of a wait
* `μ`: the law (implicit)
* `hμ`: it is the law of a wait

The result is `P μ`. -/
theorem waitLaw_induction {P : Meas ℝ ℝ → Prop} (h0 : P 0)
    (hs : ∀ (d p : ℝ) (ν : Meas ℝ ℝ), 0 ≤ d → 0 < p → IsWaitLaw ν →
      IsWaitLaw (p • Meas.pure d + ν) → P ν → P (p • Meas.pure d + ν))
    {μ : Meas ℝ ℝ} (hμ : IsWaitLaw μ) : P μ := by
  classical
  revert hμ
  refine Finsupp.induction μ (fun _ => h0) fun d p ν hd hp ih hμ => ?_
  have e0 : ν d = 0 := Finsupp.notMem_support_iff.1 hd
  have h1 : 0 < p := by
    have h := (Meas.nonNeg_iff _).1 hμ.sub.1 d
    rw [Finsupp.add_apply, Finsupp.single_eq_same, e0, add_zero] at h
    exact lt_of_le_of_ne h (Ne.symm hp)
  have hv : ∀ x, x ≠ d → (Finsupp.single d p + ν) x = ν x := fun x hx => by
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hx, zero_add]
  have hd0 : 0 ≤ d := hμ.nonneg d (Finsupp.mem_support_iff.2 (by
    rw [Finsupp.add_apply, Finsupp.single_eq_same, e0, add_zero]; exact hp))
  have hν : IsWaitLaw ν := by
    refine ⟨⟨(Meas.nonNeg_iff _).2 fun x => ?_, ?_⟩, fun x hx => ?_⟩
    · by_cases hx : x = d
      · rw [hx, e0]
      · rw [← hv x hx]; exact (Meas.nonNeg_iff _).1 hμ.sub.1 x
    · have h := hμ.sub.2
      rw [← smul_pure, mass_add, mass_smul, Meas.mass_pure] at h
      linarith
    · have hxd : x ≠ d := fun h => hd (h ▸ hx)
      exact hμ.nonneg x (Finsupp.mem_support_iff.2 (by
        rw [hv x hxd]; exact Finsupp.mem_support_iff.1 hx))
  rw [← smul_pure] at hμ ⊢
  exact hs d p ν hd0 h1 hν hμ (ih hν)

/-! ### The discount of a sure wait -/

/-- the discount turns sums into products.

* `ω`: the discount rate
* `d`, `e`: the waits

The result is `discExp ω (d + e) = discExp ω d * discExp ω e`. -/
theorem discExp_add (ω d e : ℝ) : discExp ω (d + e) = discExp ω d * discExp ω e := by
  unfold discExp
  rw [← Real.exp_add]
  congr 1
  ring

/-- the discount is between 0 and 1.

* `ω`: the discount rate (implicit)
* `hω`: `0 ≤ ω`
* `d`: the wait (implicit)
* `hd`: `0 ≤ d`

The result is `discExp ω d ≤ 1`. -/
theorem discExp_le_one {ω : ℝ} (hω : 0 ≤ ω) {d : ℝ} (hd : 0 ≤ d) : discExp ω d ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hω hd))

/-- **The rate of a discount**: a function of a sure wait that is 1 at 0, turns sums into products,
does not increase and is positive at some `d > 0` is `e^(−ω d)`, with no continuity.

* `β`: the function (implicit)
* `h0`: `β 0 = 1`
* `hadd`: `β (d + e) = β d * β e` for waits `d, e ≥ 0`
* `hanti`: `β` does not increase on `[0, ∞)`
* `hsome`: `β d > 0` for some `d > 0`

The result is a rate `ω ≥ 0` with `β d = discExp ω d` for `d ≥ 0`. -/
theorem exists_rate {β : ℝ → ℝ} (h0 : β 0 = 1)
    (hadd : ∀ d e, 0 ≤ d → 0 ≤ e → β (d + e) = β d * β e)
    (hanti : ∀ d e, 0 ≤ d → d ≤ e → β e ≤ β d) (hsome : ∃ d, 0 < d ∧ 0 < β d) :
    ∃ ω : ℝ, 0 ≤ ω ∧ ∀ d, 0 ≤ d → β d = discExp ω d := by
  obtain ⟨d₀, hd₀, hβ⟩ := hsome
  have hn : ∀ n : ℕ, 0 < β (n * d₀) := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, h0]; exact one_pos
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hadd _ _ (by positivity) hd₀.le]
      exact mul_pos ih hβ
  have hpos : ∀ d, 0 ≤ d → 0 < β d := fun d hd => by
    obtain ⟨n, hn'⟩ := exists_nat_ge (d / d₀)
    exact (hn n).trans_le (hanti d _ hd ((div_le_iff₀ hd₀).1 hn'))
  have hform := lemmaD_mul hpos (Or.inr fun d hd e _ hde => hanti d e hd hde)
    fun d hd e he => hadd d e hd he
  have h1 : β 1 ≤ 1 := (hanti 0 1 le_rfl zero_le_one).trans_eq h0
  refine ⟨-Real.log (β 1), neg_nonneg.2 (Real.log_nonpos (hpos 1 zero_le_one).le h1),
    fun d hd => ?_⟩
  rw [hform d hd, Real.rpow_def_of_pos (hpos 1 zero_le_one), discExp, neg_mul, neg_neg]

end WholeCount

/-! ### The capability -/

open WholeCount

/-- **The capability of a random wait**: the axioms of level C leave one number free, the discount
rate.

* `κ`: the functional

The result is: `κ` meets `IsCapability` exactly if `κ(μ) = ∫ e^(−ω d) dμ(d)` on the laws of waits,
for some `ω ≥ 0`. -/
theorem isCapability_iff (κ : Meas ℝ ℝ → ℝ) : IsCapability κ ↔
    ∃ ω : ℝ, 0 ≤ ω ∧ ∀ μ, IsWaitLaw μ → κ μ = Meas.expect μ (discExp ω) := by
  constructor
  · intro h
    -- a landing at once with the probability `p` has the capability `p`
    have hnow : ∀ p, 0 < p → p ≤ 1 → κ (p • Meas.pure 0) = p := fun p hp hp1 => by
      have hw : ∀ p : ℝ, 0 < p → p ≤ 1 → IsWaitLaw (p • Meas.pure 0) := fun p hp hp1 =>
        isWaitLaw_sure le_rfl hp.le hp1
      have hadd : WeightAdditive fun p : ℝ => κ (p • Meas.pure 0) := fun p q hp hq hpq => by
        show κ ((p + q) • Meas.pure 0) = _
        rw [add_smul]
        exact h.add _ _ (hw p hp (by linarith)) (hw q hq (by linarith))
          (add_smul p q (Meas.pure (0 : ℝ) : Meas ℝ ℝ) ▸ hw (p + q) (add_pos hp hq) hpq)
      have hnn : ∀ p : ℝ, 0 < p → p ≤ 1 → 0 ≤ κ (p • Meas.pure 0) := fun p hp hp1 => by
        have hr := Real.sqrt_pos.2 hp
        have hr1 : √p ≤ 1 := Real.sqrt_le_one.2 hp1
        have e := h.conv _ _ (hw _ hr hr1) (hw _ hr hr1)
        rw [waitConv_now_left, smul_smul, Real.mul_self_sqrt hp.le] at e
        rw [e]
        exact mul_self_nonneg _
      have e := weightAdditive_linear hadd hnn p hp hp1
      simpa only [one_smul, h.now, mul_one] using e
    obtain ⟨ω, hω, hβ⟩ := exists_rate (β := fun d => κ (Meas.pure d)) h.now
      (fun d e hd he => by
        have e' := h.conv (Meas.pure d) (Meas.pure e)
          (by simpa using isWaitLaw_sure hd zero_le_one le_rfl)
          (by simpa using isWaitLaw_sure he zero_le_one le_rfl)
        rwa [waitConv_sure] at e') h.antitone h.some_wait
    refine ⟨ω, hω, fun μ hμ => waitLaw_induction
      (P := fun μ => κ μ = Meas.expect μ (discExp ω)) ?_ ?_ hμ⟩
    · have h0 : IsWaitLaw (0 : Meas ℝ ℝ) := by
        simpa using isWaitLaw_sure (le_refl (0 : ℝ)) le_rfl zero_le_one
      have e := h.add 0 0 h0 h0 (by rwa [add_zero])
      rw [add_zero] at e
      rw [Meas.expect_zero]
      linarith
    · intro d p ν hd hp hν hμ ih
      have hp1 : p ≤ 1 := by
        have h1 := hμ.sub.2
        rw [mass_add, mass_smul, Meas.mass_pure] at h1
        have h2 : 0 ≤ Meas.mass ν := Finset.sum_nonneg fun a _ => (Meas.nonNeg_iff _).1 hν.sub.1 a
        linarith
      have hs : IsWaitLaw (Meas.pure d) := by simpa using isWaitLaw_sure hd zero_le_one le_rfl
      have e := h.conv (p • Meas.pure 0) (Meas.pure d) (isWaitLaw_sure le_rfl hp.le hp1) hs
      rw [waitConv_now_left, hnow p hp hp1] at e
      rw [h.add _ _ (isWaitLaw_smul hs hp.le hp1) hν hμ, ih, e, Meas.expect_add, Meas.expect_smul,
        Meas.expect_pure, smul_eq_mul]
      exact congrArg (p * · + _) (hβ d hd)
  · rintro ⟨ω, hω, hκ⟩
    have hs : ∀ d : ℝ, 0 ≤ d → κ (Meas.pure d) = discExp ω d := fun d hd => by
      rw [hκ _ (by simpa using isWaitLaw_sure hd zero_le_one le_rfl), Meas.expect_pure]
    refine ⟨fun μ ν hμ hν hs => ?_, fun μ ν hμ hν => ?_, ?_, fun d e hd hde => ?_,
      1, one_pos, ?_⟩
    · rw [hκ _ hs, hκ _ hμ, hκ _ hν, Meas.expect_add]
    · rw [hκ _ (isWaitLaw_conv hμ hν), hκ _ hμ, hκ _ hν, expect_waitConv (discExp_add ω)]
    · rw [hs 0 le_rfl, discExp, mul_zero, neg_zero, Real.exp_zero]
    · rw [hs e (hd.trans hde), hs d hd]
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hde hω))
    · rw [hs 1 zero_le_one]
      exact Real.exp_pos _

/-- **The clause on some positive wait is needed**: `κ(μ) = μ({0})`, the probability of a landing at
once, meets the other four clauses, and it is no `∫ e^(−ω d) dμ`.

The result is the conjunction of the four clauses for this functional and the failure of
`IsCapability`. -/
theorem capability_atZero :
    ((∀ μ ν : Meas ℝ ℝ, (μ + ν) 0 = μ 0 + ν 0) ∧
      (∀ μ ν : Meas ℝ ℝ, IsWaitLaw μ → IsWaitLaw ν → waitConv μ ν 0 = μ 0 * ν 0) ∧
      (Meas.pure 0 : Meas ℝ ℝ) 0 = 1 ∧
      ∀ d e : ℝ, 0 ≤ d → d ≤ e → (Meas.pure e : Meas ℝ ℝ) 0 ≤ (Meas.pure d : Meas ℝ ℝ) 0) ∧
    ¬ IsCapability fun μ => μ 0 := by
  classical
  have hp : ∀ d : ℝ, (Meas.pure d : Meas ℝ ℝ) 0 = if d = 0 then 1 else 0 := fun d => by
    rw [Meas.pure, Finsupp.single_apply]
  refine ⟨⟨fun μ ν => Finsupp.add_apply _ _ _, fun μ ν hμ hν => ?_, by simp [hp],
    fun d e hd hde => ?_⟩, fun h => ?_⟩
  · unfold waitConv
    rw [Meas.bind_apply]
    have e : ∀ d ∈ μ.support, μ d * (Meas.map (fun e => d + e) ν) 0 =
        if d = 0 then μ 0 * ν 0 else 0 := fun d hd => by
      split_ifs with h0
      · rw [h0]
        congr 1
        have e : (fun e : ℝ => 0 + e) = id := funext fun e => zero_add e
        rw [e, Meas.map, Finsupp.mapDomain_id]
      · have hz : (Meas.map (fun e => d + e) ν) 0 = 0 := by
          by_contra hne
          obtain ⟨x, hx, hx0⟩ := Finset.mem_image.1
            (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hne))
          have h1 := hμ.nonneg d hd
          have h2 := hν.nonneg x hx
          exact h0 (by linarith)
        rw [hz, mul_zero]
    show ∑ d ∈ μ.support, μ d * (Meas.map (fun e => d + e) ν) 0 = _
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq' μ.support 0]
    split_ifs with h0
    · rfl
    · rw [Finsupp.notMem_support_iff.1 h0, zero_mul]
  · rw [hp, hp]
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (le_antisymm (hde.trans h1.le) hd) h2
    · exact zero_le_one
    · exact le_rfl
  · obtain ⟨d, hd, hd'⟩ := h.some_wait
    simp [hp, hd.ne'] at hd'

/-! ### Two readings of a random wait -/

namespace WholeCount

/-- **What a sure wait counts**: from the product rule and the order of the sure waits.

* `B`: what a waypoint with the law `μ` adds (implicit)
* `ζ`: the exponent of a probability (implicit)
* `hζ`: `ζ > 0`
* `hnow`: a landing at once with the probability `p` adds `p^ζ`
* `hconv`: one wait after the other multiplies
* `hanti`: a longer sure wait does not add more
* `hsome`: some sure wait `d > 0` adds more than 0

The result is a rate `ω ≥ 0` such that a sure wait `d` that is reached with the probability `p` adds
`p^ζ (e^(−ω d))^ζ`. -/
theorem exists_rate_rpow {B : Meas ℝ ℝ → ℝ} {ζ : ℝ} (hζ : 0 < ζ)
    (hnow : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → B (p • Meas.pure 0) = p ^ ζ)
    (hconv : ∀ μ ν, IsWaitLaw μ → IsWaitLaw ν → B (waitConv μ ν) = B μ * B ν)
    (hanti : ∀ d e : ℝ, 0 ≤ d → d ≤ e → B (Meas.pure e) ≤ B (Meas.pure d))
    (hsome : ∃ d : ℝ, 0 < d ∧ 0 < B (Meas.pure d)) :
    ∃ ω : ℝ, 0 ≤ ω ∧ ∀ p d : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ d →
      B (p • Meas.pure d) = p ^ ζ * discExp ω d ^ ζ := by
  have hw : ∀ d : ℝ, 0 ≤ d → IsWaitLaw (Meas.pure d) := fun d hd => by
    simpa using isWaitLaw_sure hd zero_le_one le_rfl
  have h0 : B (Meas.pure 0) = 1 := by simpa using hnow 1 zero_le_one le_rfl
  have hB0 : ∀ d, 0 ≤ d → 0 ≤ B (Meas.pure d) := fun d hd => by
    have e := hconv _ _ (hw (d / 2) (by positivity)) (hw (d / 2) (by positivity))
    rw [waitConv_sure, add_halves] at e
    rw [e]
    exact mul_self_nonneg _
  obtain ⟨ω, hω, hβ⟩ := exists_rate (β := fun d => B (Meas.pure d) ^ (1 / ζ))
    (by simp only [h0, Real.one_rpow])
    (fun d e hd he => by
      show B (Meas.pure (d + e)) ^ (1 / ζ) = _
      rw [← waitConv_sure, hconv _ _ (hw d hd) (hw e he), Real.mul_rpow (hB0 d hd) (hB0 e he)])
    (fun d e hd hde => Real.rpow_le_rpow (hB0 e (hd.trans hde)) (hanti d e hd hde)
      (by positivity))
    (let ⟨d, hd, hd'⟩ := hsome; ⟨d, hd, Real.rpow_pos_of_pos hd' _⟩)
  refine ⟨ω, hω, fun p d hp hp1 hd => ?_⟩
  have e := hconv _ _ (isWaitLaw_sure (le_refl (0 : ℝ)) hp hp1) (hw d hd)
  rw [waitConv_now_left, hnow p hp hp1] at e
  rw [e, ← hβ d hd, ← Real.rpow_mul (hB0 d hd), one_div_mul_cancel hζ.ne', Real.rpow_one]

/-- the capability `∫ e^(−ω d) dμ(d)` is between 0 and the mass of the law.

* `ω`: the discount rate (implicit)
* `hω`: `0 ≤ ω`
* `μ`: the law (implicit)
* `h`: it is the law of a wait

The result is `0 ≤ ∫ e^(−ω d) dμ(d) ≤ mass μ`. -/
theorem capability_mem {ω : ℝ} (hω : 0 ≤ ω) {μ : Meas ℝ ℝ} (h : IsWaitLaw μ) :
    0 ≤ Meas.expect μ (discExp ω) ∧ Meas.expect μ (discExp ω) ≤ Meas.mass μ := by
  refine ⟨Meas.expect_nonneg h.sub.1 fun d _ => (Real.exp_pos _).le, ?_⟩
  rw [Meas.mass_eq_expect]
  exact Meas.expect_mono h.sub.1 fun d hd => discExp_le_one hω (h.nonneg d hd)

/-- **The reading by substitution**: laws that count alike may be exchanged as parts of a law. Then
a random wait is read through its capability alone.

* `B`: what a waypoint with the law `μ` adds (implicit)
* `ζ`: the exponent of a probability (implicit)
* `hζ`, `hnow`, `hconv`, `hanti`, `hsome`: as in `exists_rate_rpow`
* `hsub`: if two laws count alike, then they count alike together with every third law

The result is a rate `ω ≥ 0` with `B μ = (∫ e^(−ω d) dμ(d))^ζ` for every law of a wait. -/
theorem reading_subst {B : Meas ℝ ℝ → ℝ} {ζ : ℝ} (hζ : 0 < ζ)
    (hnow : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → B (p • Meas.pure 0) = p ^ ζ)
    (hconv : ∀ μ ν, IsWaitLaw μ → IsWaitLaw ν → B (waitConv μ ν) = B μ * B ν)
    (hanti : ∀ d e : ℝ, 0 ≤ d → d ≤ e → B (Meas.pure e) ≤ B (Meas.pure d))
    (hsome : ∃ d : ℝ, 0 < d ∧ 0 < B (Meas.pure d))
    (hsub : ∀ μ μ' ν, IsWaitLaw μ → IsWaitLaw μ' → IsWaitLaw ν → IsWaitLaw (μ + ν) →
      IsWaitLaw (μ' + ν) → B μ = B μ' → B (μ + ν) = B (μ' + ν)) :
    ∃ ω : ℝ, 0 ≤ ω ∧ ∀ μ, IsWaitLaw μ → B μ = Meas.expect μ (discExp ω) ^ ζ := by
  obtain ⟨ω, hω, hs⟩ := exists_rate_rpow hζ hnow hconv hanti hsome
  refine ⟨ω, hω, fun μ hμ => ?_⟩
  -- every law counts as much as a landing at once with its capability
  have key : B μ = B (Meas.expect μ (discExp ω) • Meas.pure 0) := by
    refine waitLaw_induction
      (P := fun μ => B μ = B (Meas.expect μ (discExp ω) • Meas.pure 0)) ?_ ?_ hμ
    · rw [Meas.expect_zero, zero_smul]
    · intro d p ν hd hp hν hμ ih
      have hm := hμ.sub.2
      rw [mass_add, mass_smul, Meas.mass_pure, mul_one] at hm
      have hν0 := capability_mem hω hν
      have hp1 : p ≤ 1 := by linarith [hν0.1.trans hν0.2]
      have ha0 : 0 ≤ discExp ω d := (Real.exp_pos _).le
      have ha1 : discExp ω d ≤ 1 := discExp_le_one hω hd
      have hq0 : 0 ≤ p * discExp ω d := mul_nonneg hp.le ha0
      have hqp : p * discExp ω d ≤ p := mul_le_of_le_one_right hp.le ha1
      have w1 := isWaitLaw_sure hd hp.le hp1
      have w2 := isWaitLaw_sure (le_refl (0 : ℝ)) hq0 (hqp.trans hp1)
      have w3 := isWaitLaw_sure (le_refl (0 : ℝ)) hν0.1 (hν0.2.trans (by linarith))
      have m2 : Meas.mass ((p * discExp ω d) • (Meas.pure 0 : Meas ℝ ℝ)) = p * discExp ω d := by
        rw [mass_smul, Meas.mass_pure, mul_one]
      have m3 : Meas.mass (Meas.expect ν (discExp ω) • (Meas.pure 0 : Meas ℝ ℝ)) =
          Meas.expect ν (discExp ω) := by rw [mass_smul, Meas.mass_pure, mul_one]
      have e1 := hsub _ _ ν w1 w2 hν hμ (isWaitLaw_add w2 hν (by rw [m2]; linarith))
        (by rw [hs p d hp.le hp1 hd, hnow _ hq0 (hqp.trans hp1), Real.mul_rpow hp.le ha0])
      have e2 := hsub ν _ ((p * discExp ω d) • Meas.pure 0) hν w3 w2
        (isWaitLaw_add hν w2 (by rw [m2]; linarith))
        (isWaitLaw_add w3 w2 (by rw [m2, m3]; linarith [hν0.2])) ih
      rw [e1, add_comm, e2, ← add_smul, Meas.expect_add, Meas.expect_smul, Meas.expect_pure,
        smul_eq_mul, add_comm]
  have hc := capability_mem hω hμ
  rw [key, hnow _ hc.1 (hc.2.trans hμ.sub.2)]

/-- **The reading by the mean**: given that the waypoint is reached, the wait is a chance event over
which the count is averaged.

* `B`: what a waypoint with the law `μ` adds (implicit)
* `ζ`: the exponent of a probability (implicit)
* `hζ`, `hnow`, `hconv`, `hanti`, `hsome`: as in `exists_rate_rpow`
* `hmean`: `B μ` is the mean, under `μ/q` with `q` the mass of `μ`, of what the sure waits add that
  are reached with the probability `q`

The result is a rate `ω ≥ 0` with `B μ = q^(ζ−1) ∫ (e^(−ω d))^ζ dμ(d)` for every law of a wait that
charges something. -/
theorem reading_mean {B : Meas ℝ ℝ → ℝ} {ζ : ℝ} (hζ : 0 < ζ)
    (hnow : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → B (p • Meas.pure 0) = p ^ ζ)
    (hconv : ∀ μ ν, IsWaitLaw μ → IsWaitLaw ν → B (waitConv μ ν) = B μ * B ν)
    (hanti : ∀ d e : ℝ, 0 ≤ d → d ≤ e → B (Meas.pure e) ≤ B (Meas.pure d))
    (hsome : ∃ d : ℝ, 0 < d ∧ 0 < B (Meas.pure d))
    (hmean : ∀ μ, IsWaitLaw μ →
      Meas.mass μ * B μ = Meas.expect μ fun d => B (Meas.mass μ • Meas.pure d)) :
    ∃ ω : ℝ, 0 ≤ ω ∧ ∀ μ, IsWaitLaw μ → 0 < Meas.mass μ →
      B μ = Meas.mass μ ^ (ζ - 1) * Meas.expect μ fun d => discExp ω d ^ ζ := by
  obtain ⟨ω, hω, hs⟩ := exists_rate_rpow hζ hnow hconv hanti hsome
  refine ⟨ω, hω, fun μ hμ hq => ?_⟩
  have e := hmean μ hμ
  rw [Meas.expect_congr fun d hd => hs _ d hq.le hμ.sub.2 (hμ.nonneg d hd), expect_mul_left] at e
  rw [Real.rpow_sub hq, Real.rpow_one, div_mul_eq_mul_div, eq_div_iff hq.ne', ← e, mul_comm]

end WholeCount

end SafeAgents
