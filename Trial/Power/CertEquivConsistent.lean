import Trial.Power.CertEquivRule

/-!
# Which certainty equivalent agrees with the long-term power metric (trial; task 3.2, B2)

The axioms on decision rules leave a parameter `λ`, how an uncertain successor is summed up
(`Trial/Power/CertEquivRule.lean`). The long-term power metric `L` sums up successors too: at
`ρ = 1` its recursion is `2^(−κ L(s)) = u + γ E 2^(−κ L(s′))`, with `κ = η`, the present term
`u = c(s)` and the robot's discount factor `γ` (`notes/normalisation.md`, Section 2.2). This file
asks when the two agree. The conditions are **separate candidate axioms**, for review; they are
not part of (M1) to (M4) or (D1) to (D7).

* **The metric** `stateL κ γ u ℓ`: the long-term power of a state with the present term `u` and
  the law `ℓ` of `L` at its successors; `stepL κ γ u x`: the same for one sure successor of value
  `x`. `stateL_eq_stepL`: the metric reads `ℓ` through the certainty equivalent with `λ = κ`.
* (M5) `AxiomM5`: laws with the same equivalent give the present state the same long-term power.
  With (M1) alone this forces `m = certEquiv κ` (`axiomM5_iff`), for every present term `u ≥ 0`.
* (M6) `AxiomM6`: it does not matter whether the uncertainty is resolved before or after the
  present step. **The present term decides**: for `u > 0` this holds only for `λ = κ`
  (`axiomM6_iff`), for `u = 0` for every `λ` (`axiomM6_of_zero`).
* `certEquiv_metric_iff`, for every `ρ`: `L` is itself the certainty equivalent with `λ = ηρ` of
  the trajectory power; the equivalent of the successors' `L` is the `L` of the randomly drawn
  successor exactly for `λ = ηρ`.
* **The literal reading** "the equivalent of the successors' `L` is the `L` of the present state"
  is possible only without a present term and without discounting (`stateL_eq_cert_iff`).
* (D8) `AxiomD8`, for decision rules: an action never gets a lower probability than another one
  after which the present state has no higher long-term power. In the family `certRule lam β`,
  `β > 0`, this holds only for `λ = κ` (`certRule_axiomD8_iff`).
* **Together** `policyFormB_iff`: for at least three actions, (D1) for some certainty equivalent,
  the axioms at sure values and (D8) hold exactly for form (b) with `β ≥ 0`, equivalently for
  form (c). Form (a) meets (D8) only for `κ = 1`.

**Status**: every theorem is proved in Lean, with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open Set

variable {A : Type}

/-! ### The metric at one state -/

/-- **The long-term power of a state from the law of `L` at its successors**:
`L(s) = −(1/κ) log₂ (u + γ E 2^(−κ L(s′)))`, the recursion of the metric at `ρ = 1`, where
`κ = η`.

* `κ`: the exponent of the metric
* `γ`: the robot's discount factor
* `u`: the present term `c(s) = 2^(−η P(s))`, at the count level
* `ℓ`: the law of `L` at the successors

The result is a value of `L`. -/
noncomputable def stateL (κ γ u : ℝ) (ℓ : Meas ℝ ℝ) : ℝ :=
  -(1 / κ) * Real.logb 2 (u + γ * ℓ.expect fun x => (2 : ℝ) ^ (-(κ * x)))

/-- **One step of the metric with a sure successor**: the long-term power of a state with the
present term `u` whose one successor has the long-term power `x`.

* `κ`, `γ`, `u`: as in `stateL`
* `x`: the value of `L` at the successor

The result is `−(1/κ) log₂ (u + γ 2^(−κ x))`. -/
noncomputable def stepL (κ γ u x : ℝ) : ℝ :=
  -(1 / κ) * Real.logb 2 (u + γ * (2 : ℝ) ^ (-(κ * x)))

/-- **The metric reads the successors through `certEquiv κ`**: the long-term power of a state is
one step from the certainty equivalent, with `λ = κ`, of the law of `L` at its successors.

* `hκ`, `hℓ`: `κ ≠ 0`; `ℓ.IsProb`
* `κ`: the exponent, not 0 (`hκ`)
* `γ`, `u`: the discount factor and the present term
* `ℓ`: the law of `L` at the successors, a probability (`hℓ`)

The result is `stateL κ γ u ℓ = stepL κ γ u (certEquiv κ ℓ)`. -/
theorem stateL_eq_stepL {κ : ℝ} (hκ : κ ≠ 0) (γ u : ℝ) {ℓ : Meas ℝ ℝ} (hℓ : ℓ.IsProb) :
    stateL κ γ u ℓ = stepL κ γ u (certEquiv κ ℓ) := by
  rw [stateL, stepL, two_rpow_certEquiv hκ hℓ]

/-- One step of the metric, at the count level.

* `hκ`, `hγ`, `hu`: `κ ≠ 0`; `0 < γ`; `0 ≤ u`
* `κ`: the exponent, not 0 (`hκ`)
* `γ`, `u`: positive and not negative (`hγ`, `hu`)
* `x`: the value of `L` at the successor

The result is `2 ^ (−(κ (stepL κ γ u x))) = u + γ 2 ^ (−(κ x))`. -/
theorem two_rpow_stepL {κ γ u : ℝ} (hκ : κ ≠ 0) (hγ : 0 < γ) (hu : 0 ≤ u) (x : ℝ) :
    (2 : ℝ) ^ (-(κ * stepL κ γ u x)) = u + γ * (2 : ℝ) ^ (-(κ * x)) := by
  have hpos : 0 < u + γ * (2 : ℝ) ^ (-(κ * x)) :=
    add_pos_of_nonneg_of_pos hu (mul_pos hγ (Real.rpow_pos_of_pos two_pos _))
  rw [stepL, show -(κ * (-(1 / κ) * Real.logb 2 (u + γ * (2 : ℝ) ^ (-(κ * x))))) =
    Real.logb 2 (u + γ * (2 : ℝ) ^ (-(κ * x))) by field_simp,
    Real.rpow_logb two_pos (by norm_num) hpos]

/-- The function `x ↦ 2 ^ (−(κ x))` takes every value once.

* `hκ`, `h`: `κ ≠ 0`; `2 ^ (-(κ * x)) = 2 ^ (-(κ * y))`
* `κ`: not 0 (`hκ`)
* `x`, `y`: two arguments with the same value (`h`)

The result is `x = y`. -/
theorem two_rpow_neg_mul_inj {κ : ℝ} (hκ : κ ≠ 0) {x y : ℝ}
    (h : (2 : ℝ) ^ (-(κ * x)) = (2 : ℝ) ^ (-(κ * y))) : x = y :=
  mul_left_cancel₀ hκ (neg_injective ((Real.rpow_right_inj two_pos (by norm_num)).1 h))

/-- One step of the metric is strictly increasing in the value at the successor.

* `hκ`, `hγ`, `hu`: `κ ≠ 0`; `0 < γ`; `0 ≤ u`
* `κ`: the exponent, not 0 (`hκ`)
* `γ`, `u`: positive and not negative (`hγ`, `hu`)

The result is `StrictMono (stepL κ γ u)`. -/
theorem stepL_strictMono {κ γ u : ℝ} (hκ : κ ≠ 0) (hγ : 0 < γ) (hu : 0 ≤ u) :
    StrictMono (stepL κ γ u) := by
  have hpos : ∀ x : ℝ, 0 < u + γ * (2 : ℝ) ^ (-(κ * x)) := fun x =>
    add_pos_of_nonneg_of_pos hu (mul_pos hγ (Real.rpow_pos_of_pos two_pos _))
  intro x y hxy
  rw [stepL, stepL, neg_mul, neg_mul, neg_lt_neg_iff]
  rcases lt_or_gt_of_ne hκ with h | h
  · refine mul_lt_mul_of_neg_left (Real.logb_lt_logb one_lt_two (hpos x) ?_) (one_div_neg.2 h)
    have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (show -(κ * x) < -(κ * y) by nlinarith)
    linarith [mul_lt_mul_of_pos_left this hγ]
  · refine mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two (hpos y) ?_) (one_div_pos.2 h)
    have := Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (show -(κ * y) < -(κ * x) by nlinarith)
    linarith [mul_lt_mul_of_pos_left this hγ]

/-! ### Consistency of a certainty equivalent with the metric -/

/-- **(M5), consistency with the long-term power metric**: two laws of `L` at the successors with
the same certainty equivalent give the present state the same long-term power.

* `κ`, `γ`, `u`: the exponent, the discount factor and the present term of the metric
* `m`: the certainty equivalent

The result is that proposition. -/
def AxiomM5 (κ γ u : ℝ) (m : Meas ℝ ℝ → ℝ) : Prop :=
  ∀ ℓ ℓ' : Meas ℝ ℝ, ℓ.IsProb → ℓ'.IsProb → m ℓ = m ℓ' → stateL κ γ u ℓ = stateL κ γ u ℓ'

/-- **(M6), the time of the resolution**: it does not matter whether the uncertainty about the
long-term power `x` after the present step is resolved before the step or after it. Before: the
present state is one of several, each with the sure successor `x`, and `m` sums up their
long-term powers. After: `m` sums up the successors, and the step comes on top.

* `κ`, `γ`, `u`: the exponent, the discount factor and the present term of the metric
* `m`: the certainty equivalent

The result is that proposition. -/
def AxiomM6 (κ γ u : ℝ) (m : Meas ℝ ℝ → ℝ) : Prop :=
  ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → m (ℓ.map (stepL κ γ u)) = stepL κ γ u (m ℓ)

/-- **Consistency with the metric forces `λ = κ`**: a function of laws that keeps sure values
meets (M5) exactly if it is `certEquiv κ`. The axioms (M2) to (M4) are not needed.

* `hκ`, `hγ`, `hu`, `h1`: `κ ≠ 0`; `0 < γ`; `0 ≤ u`; `AxiomM1 m`
* `κ`: the exponent, not 0 (`hκ`)
* `γ`, `u`: positive and not negative (`hγ`, `hu`)
* `m`: a function of laws with (M1) (`h1`)

The result is the equivalence. -/
theorem axiomM5_iff {κ γ u : ℝ} (hκ : κ ≠ 0) (hγ : 0 < γ) (hu : 0 ≤ u) {m : Meas ℝ ℝ → ℝ}
    (h1 : AxiomM1 m) :
    AxiomM5 κ γ u m ↔ ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → m ℓ = certEquiv κ ℓ := by
  constructor
  · intro h ℓ hℓ
    have hp : Meas.IsProb (Meas.pure (m ℓ) : Meas ℝ ℝ) := Meas.isProb_pure _
    have e := h ℓ (Meas.pure (m ℓ)) hℓ hp (h1 _).symm
    rw [stateL_eq_stepL hκ γ u hℓ, stateL_eq_stepL hκ γ u hp,
      (certEquiv_isCertEquiv κ).sure (m ℓ)] at e
    exact ((stepL_strictMono hκ hγ hu).injective e).symm
  · intro h ℓ ℓ' hℓ hℓ' e
    rw [stateL_eq_stepL hκ γ u hℓ, stateL_eq_stepL hκ γ u hℓ', ← h ℓ hℓ, ← h ℓ' hℓ', e]

/-- **The literal reading fails with a present term**: "the certainty equivalent of the
successors' long-term power is the long-term power of the present state" holds at every law only
if there is no present term and no discounting, and then for `certEquiv κ` only.

* `hκ`, `hγ`, `hu`, `h1`: `κ ≠ 0`; `0 < γ`; `0 ≤ u`; `AxiomM1 m`
* `κ`: the exponent, not 0 (`hκ`)
* `γ`, `u`: positive and not negative (`hγ`, `hu`)
* `m`: a function of laws with (M1) (`h1`)

The result is the equivalence. -/
theorem stateL_eq_cert_iff {κ γ u : ℝ} (hκ : κ ≠ 0) (hγ : 0 < γ) (hu : 0 ≤ u)
    {m : Meas ℝ ℝ → ℝ} (h1 : AxiomM1 m) :
    (∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → stateL κ γ u ℓ = m ℓ) ↔
      u = 0 ∧ γ = 1 ∧ ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → m ℓ = certEquiv κ ℓ := by
  have one : ∀ x, stepL κ 1 0 x = x := fun x => two_rpow_neg_mul_inj hκ (by
    rw [two_rpow_stepL hκ one_pos le_rfl, zero_add, one_mul])
  constructor
  · intro h
    have hx : ∀ x : ℝ, u + γ * (2 : ℝ) ^ (-(κ * x)) = (2 : ℝ) ^ (-(κ * x)) := fun x => by
      have hp : Meas.IsProb (Meas.pure x : Meas ℝ ℝ) := Meas.isProb_pure _
      have e := h _ hp
      rw [stateL_eq_stepL hκ γ u hp, (certEquiv_isCertEquiv κ).sure x, h1 x] at e
      rw [← two_rpow_stepL hκ hγ hu, e]
    have e0 := hx 0
    have e1 := hx (-(1 / κ))
    rw [mul_zero, neg_zero, Real.rpow_zero] at e0
    rw [show -(κ * -(1 / κ)) = 1 by field_simp, Real.rpow_one] at e1
    have hγ1 : γ = 1 := by linarith
    have hu0 : u = 0 := by linarith
    refine ⟨hu0, hγ1, fun ℓ hℓ => ?_⟩
    rw [← h ℓ hℓ, stateL_eq_stepL hκ γ u hℓ, hu0, hγ1, one]
  · rintro ⟨rfl, rfl, h⟩ ℓ hℓ
    rw [stateL_eq_stepL hκ 1 0 hℓ, one, h ℓ hℓ]

/-! ### The time of the resolution -/

/-- Without a present term the time of the resolution never matters: one step of the metric is
then a shift of `L`.

* `hκ`, `hγ`, `hm`: `κ ≠ 0`; `0 < γ`; `IsCertEquiv m`
* `κ`: the exponent, not 0 (`hκ`)
* `γ`: the discount factor, positive (`hγ`)
* `m`: a certainty equivalent (`hm`)

The result is (M6) for `u = 0`. -/
theorem axiomM6_of_zero {κ γ : ℝ} (hκ : κ ≠ 0) (hγ : 0 < γ) {m : Meas ℝ ℝ → ℝ}
    (hm : IsCertEquiv m) : AxiomM6 κ γ 0 m := by
  have e : stepL κ γ 0 = fun x => x + -(Real.logb 2 γ / κ) := funext fun x =>
    two_rpow_neg_mul_inj hκ (by
      rw [two_rpow_stepL hκ hγ le_rfl, zero_add,
        show -(κ * (x + -(Real.logb 2 γ / κ))) = Real.logb 2 γ + -(κ * x) by field_simp; ring,
        Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hγ])
  intro ℓ hℓ
  rw [e]
  exact hm.shift ℓ hℓ _

/-- **The present term decides**: with a present term `u > 0` the time of the resolution does not
matter exactly for `λ = κ`. One law with two values of `L` tells every other `λ` apart.

* `hκ`, `hγ`, `hu`: `κ ≠ 0`; `0 < γ`; `0 < u`
* `κ`: the exponent, not 0 (`hκ`)
* `γ`, `u`: positive (`hγ`, `hu`)
* `lam`: the parameter `λ`

The result is `AxiomM6 κ γ u (certEquiv lam) ↔ lam = κ`. -/
theorem axiomM6_iff {κ γ u : ℝ} (hκ : κ ≠ 0) (hγ : 0 < γ) (hu : 0 < u) (lam : ℝ) :
    AxiomM6 κ γ u (certEquiv lam) ↔ lam = κ := by
  constructor
  · intro h
    by_contra hne
    have h3 : (0 : ℝ) < 3 := by norm_num
    -- the values of `L` at which the discounted successor counts `u / 3`, `u` and `3 u`
    have hex : ∀ c : ℝ, 0 < c → ∃ x : ℝ, (2 : ℝ) ^ (-(κ * x)) = c := fun c hc =>
      ⟨-(Real.logb 2 c / κ), by
        rw [show -(κ * -(Real.logb 2 c / κ)) = Real.logb 2 c by field_simp,
          Real.rpow_logb two_pos (by norm_num) hc]⟩
    obtain ⟨y₀, hy₀⟩ := hex (u / γ) (div_pos hu hγ)
    obtain ⟨y₁, hy₁⟩ := hex (u / γ / 3) (div_pos (div_pos hu hγ) h3)
    obtain ⟨y₂, hy₂⟩ := hex (u / γ * 3) (mul_pos (div_pos hu hγ) h3)
    have hT : ∀ y c : ℝ, (2 : ℝ) ^ (-(κ * y)) = u / γ * c →
        (2 : ℝ) ^ (-(κ * stepL κ γ u y)) = u * (1 + c) := fun y c hy => by
      rw [two_rpow_stepL hκ hγ hu.le, hy]
      field_simp
    have t₀ := hT y₀ 1 (by rw [hy₀, mul_one])
    have t₁ := hT y₁ (1 / 3) (by rw [hy₁]; ring)
    have t₂ := hT y₂ 3 hy₂
    -- the weight of `y₁`
    obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (3 : ℝ) ^ (lam / κ) := ⟨_, rfl⟩
    have hq0 : 0 < q := hq ▸ Real.rpow_pos_of_pos h3 _
    have hα : q / (q + 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨(div_pos hq0 (by linarith)).le, (div_le_one (by linarith)).2 (by linarith)⟩
    have h1α : 1 - q / (q + 1) = 1 / (q + 1) := by field_simp; ring
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Meas ℝ ℝ, ℓ = (q / (q + 1)) • Meas.pure y₁ +
        (1 - q / (q + 1)) • Meas.pure y₂ := ⟨_, rfl⟩
    have hℓp : ℓ.IsProb := hℓ ▸ isProb_mix (Meas.isProb_pure _) (Meas.isProb_pure _) hα
    have hE : ∀ f : ℝ → ℝ, ℓ.expect f = (q * f y₁ + f y₂) / (q + 1) := fun f => by
      rw [hℓ, expect_mix, Meas.expect_pure, Meas.expect_pure, h1α]
      field_simp
    by_cases h0 : lam = 0
    · -- the mean: `q = 1`, and the metric is not linear in the successor's value
      subst h0
      have hq1 : q = 1 := by rw [hq, zero_div, Real.rpow_zero]
      have hm : ∀ {ℓ : Meas ℝ ℝ}, certEquiv 0 ℓ = ℓ.expect fun x => x := by
        intro ℓ
        rw [certEquiv, ite_eq_left rfl]
      have e := h ℓ hℓp
      have hmid : (y₁ + y₂) / 2 = y₀ := two_rpow_neg_mul_inj hκ (by
        have hsq : (2 : ℝ) ^ (-(κ * ((y₁ + y₂) / 2))) * (2 : ℝ) ^ (-(κ * ((y₁ + y₂) / 2))) =
            (u / γ) * (u / γ) := by
          rw [← Real.rpow_add two_pos,
            show -(κ * ((y₁ + y₂) / 2)) + -(κ * ((y₁ + y₂) / 2)) = -(κ * y₁) + -(κ * y₂) by ring,
            Real.rpow_add two_pos, hy₁, hy₂]
          ring
        rw [hy₀]
        exact (mul_self_inj_of_nonneg (Real.rpow_nonneg two_pos.le _) (div_pos hu hγ).le).1 hsq)
      rw [hm, hm, Meas.expect_map, hE, hE, hq1, one_mul, one_mul,
        show ((1 : ℝ) + 1) = 2 by norm_num, hmid] at e
      have hsq : (2 : ℝ) ^ (-(κ * stepL κ γ u y₀)) * (2 : ℝ) ^ (-(κ * stepL κ γ u y₀)) =
          (2 : ℝ) ^ (-(κ * stepL κ γ u y₁)) * (2 : ℝ) ^ (-(κ * stepL κ γ u y₂)) := by
        rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← e]
        congr 1
        ring
      rw [t₀, t₁, t₂] at hsq
      nlinarith [mul_pos hu hu]
    · -- a power that is not the mean: compare at the count level
      have hp0 : lam / κ ≠ 0 := div_ne_zero h0 hκ
      have hp1 : lam / κ ≠ 1 := fun e => hne ((div_eq_one_iff_eq hκ).1 e)
      have hpow : ∀ y : ℝ, (2 : ℝ) ^ (-(lam * y)) = ((2 : ℝ) ^ (-(κ * y))) ^ (lam / κ) :=
        fun y => by
          rw [← Real.rpow_mul two_pos.le]
          congr 1
          field_simp
      have hc : 0 < u / γ := div_pos hu hγ
      have hm : certEquiv lam ℓ = y₀ := two_rpow_neg_mul_inj h0 (by
        rw [two_rpow_certEquiv h0 hℓp, hE, hpow, hpow, hpow, hy₀, hy₁, hy₂,
          Real.div_rpow hc.le h3.le, Real.mul_rpow hc.le h3.le, ← hq]
        field_simp
        ring)
      have e := congrArg (fun x : ℝ => (2 : ℝ) ^ (-(lam * x))) (h ℓ hℓp)
      simp only [hm] at e
      rw [two_rpow_certEquiv h0 (hℓp.map _), Meas.expect_map, hE, hpow, hpow, hpow, t₀, t₁, t₂,
        show (1 : ℝ) + 1 / 3 = 2 * 2 / 3 by norm_num, show (1 : ℝ) + 3 = 2 * 2 by norm_num,
        show (1 : ℝ) + 1 = 2 by norm_num, Real.mul_rpow hu.le (by norm_num),
        Real.mul_rpow hu.le (by norm_num), Real.mul_rpow hu.le (by norm_num),
        Real.div_rpow (by norm_num) h3.le, Real.mul_rpow two_pos.le two_pos.le, ← hq] at e
      have hu' : 0 < u ^ (lam / κ) := Real.rpow_pos_of_pos hu _
      have h2 : 0 < (2 : ℝ) ^ (lam / κ) := Real.rpow_pos_of_pos two_pos _
      refine two_rpow_ne_mean hp0 hp1 ?_
      rw [← hq]
      have hq1 : q + 1 ≠ 0 := by linarith
      field_simp at e
      linarith
  · rintro rfl ℓ hℓ
    refine two_rpow_neg_mul_inj hκ ?_
    rw [two_rpow_certEquiv hκ (hℓ.map _), Meas.expect_map, two_rpow_stepL hκ hγ hu.le,
      two_rpow_certEquiv hκ hℓ, add_comm u, ← expect_affine hℓ]
    exact Meas.expect_congr fun x _ => by rw [two_rpow_stepL hκ hγ hu.le, add_comm]

/-! ### The metric as a certainty equivalent of the trajectory power -/

/-- **The metric at a random successor**: on the rescaled scale the long-term power is itself a
certainty equivalent, `L(s) = −(1/κ) log₂ E 2^(−κ T)` with `κ = ηρ` and `T` the power of the
trajectory from `s` on, for every `ρ` (`notes/normalisation.md`, Section 2.2). So a successor that
is drawn at random has a long-term power too. The certainty equivalent with the parameter `λ`
gives this number from the long-term powers of the single successors exactly for `λ = κ`.

* `κ`: the exponent `ηρ` of the metric
* `lam`: the parameter `λ`

The result is the equivalence. On the left, `P` is the law of the successor `i`, `k i` the law of
`T` from it on, `certEquiv κ (k i)` its long-term power, and `certEquiv κ (P.bind k)` that of the
random successor. If `P` is the law of the successor after an action, this is the rescaled `Q_r`
of the paper. -/
theorem certEquiv_metric_iff (κ lam : ℝ) :
    (∀ (ι : Type) (P : Meas ℝ ι) (k : ι → Meas ℝ ℝ), P.IsProb → (∀ i, (k i).IsProb) →
      certEquiv lam (P.map fun i => certEquiv κ (k i)) = certEquiv κ (P.bind k)) ↔ lam = κ := by
  constructor
  · intro h
    refine certEquiv_unique fun ℓ hℓ => ?_
    have e := h ℝ ℓ Meas.pure hℓ fun x => Meas.isProb_pure x
    have hs : (fun x : ℝ => certEquiv κ (Meas.pure x)) = id := funext fun x =>
      (certEquiv_isCertEquiv κ).sure x
    rw [hs, Meas.bind_pure] at e
    exact (congrArg (certEquiv lam) Finsupp.mapDomain_id).symm.trans e
  · rintro rfl ι P k hP hk
    exact (certEquiv_tower lam hP hk).symm

/-! ### Consistency of a decision rule with the metric -/

/-- **(D8), consistency of a decision rule with the long-term power metric**: of two available
actions, the one after which the present state would have no lower long-term power, if it were
chosen for sure, gets no lower probability.

* `A`: the actions
* `κ`, `γ`, `u`: the exponent, the discount factor and the present term of the metric
* `R`: the rule on laws of `L`

The result is that proposition. -/
def AxiomD8 (κ γ u : ℝ) (R : DataRule (FinDist ℝ ℝ) A) : Prop :=
  AxiomD6 succLaws (fun d => -stateL κ γ u d.toFinsupp) R

/-- The members of the family with `λ = κ` and `β ≥ 0` meet (D8).

* `hκ`, `hγ`, `hu`, `hβ`: `κ ≠ 0`; `0 < γ`; `0 ≤ u`; `0 ≤ β`
* `A`: the actions
* `κ`: the exponent, not 0 (`hκ`)
* `γ`, `u`: positive and not negative (`hγ`, `hu`)
* `β`: the parameter, not negative (`hβ`)

The result is `AxiomD8 κ γ u (certRule κ β)`. -/
theorem certRule_axiomD8 {κ γ u β : ℝ} (hκ : κ ≠ 0) (hγ : 0 < γ) (hu : 0 ≤ u) (hβ : 0 ≤ β) :
    AxiomD8 κ γ u (certRule κ β : DataRule (FinDist ℝ ℝ) A) := by
  refine luceRule_axiomD6 (fun d _ => Real.rpow_pos_of_pos two_pos _) fun d hd d' hd' h => ?_
  rw [neg_le_neg_iff, stateL_eq_stepL hκ γ u (FinDist.IsProb.toFinsupp hd'),
    stateL_eq_stepL hκ γ u (FinDist.IsProb.toFinsupp hd),
    (stepL_strictMono hκ hγ hu).le_iff_le] at h
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left h hβ)

/-- **Consistency with the metric singles out `λ = κ` among the decision rules**: for `β > 0` and
at least two actions the rule with the parameters `λ` and `β` meets (D8) only for `λ = κ`.

* `hκ`, `hγ`, `hu`, `hβ`: `κ ≠ 0`; `0 < γ`; `0 ≤ u`; `0 < β`
* `A`: the actions
* `hA`: there are two different actions
* `κ`: the exponent, not 0 (`hκ`)
* `γ`, `u`: positive and not negative (`hγ`, `hu`)
* `β`: the parameter, positive (`hβ`)
* `lam`: the parameter `λ`

The result is the equivalence. -/
theorem certRule_axiomD8_iff (hA : ∃ a b : A, a ≠ b) {κ γ u β : ℝ} (hκ : κ ≠ 0) (hγ : 0 < γ)
    (hu : 0 ≤ u) (hβ : 0 < β) (lam : ℝ) :
    AxiomD8 κ γ u (certRule lam β : DataRule (FinDist ℝ ℝ) A) ↔ lam = κ := by
  constructor
  · intro h
    refine certEquiv_unique fun ℓ hℓ => ?_
    obtain ⟨d, hd, rfl⟩ := exists_toFinsupp_eq hℓ
    have hp : (FinDist.pure (certEquiv κ d.toFinsupp) : FinDist ℝ ℝ) ∈ succLaws :=
      FinDist.isProb_pure _
    have e : -stateL κ γ u d.toFinsupp =
        -stateL κ γ u (FinDist.pure (certEquiv κ d.toFinsupp) : FinDist ℝ ℝ).toFinsupp := by
      rw [stateL_eq_stepL hκ γ u hℓ, stateL_eq_stepL hκ γ u (FinDist.IsProb.toFinsupp hp),
        certEquiv_toFinsupp_pure]
    have hv : ∀ d ∈ succLaws, 0 < (2 : ℝ) ^ (β * certEquiv lam d.toFinsupp) := fun d _ =>
      Real.rpow_pos_of_pos two_pos _
    have hw := le_antisymm (luceRule_weight_le hA hv h hp hd e.ge)
      (luceRule_weight_le hA hv h hd hp e.le)
    rw [certEquiv_toFinsupp_pure] at hw
    exact mul_left_cancel₀ hβ.ne' ((Real.rpow_right_inj two_pos (by norm_num)).1 hw)
  · rintro rfl
    exact certRule_axiomD8 hκ hγ hu hβ.le

/-- **Form (a) agrees with the metric only for `κ = 1`**, for `β > 0` and at least two actions.

* `hκ`, `hγ`, `hu`, `hβ`: `κ ≠ 0`; `0 < γ`; `0 ≤ u`; `0 < β`
* `A`: the actions
* `hA`: there are two different actions
* `κ`: the exponent, not 0 (`hκ`)
* `γ`, `u`: positive and not negative (`hγ`, `hu`)
* `β`: the parameter, positive (`hβ`)

The result is `AxiomD8 κ γ u (policyFormA β) ↔ κ = 1`. -/
theorem policyFormA_axiomD8_iff (hA : ∃ a b : A, a ≠ b) {κ γ u β : ℝ} (hκ : κ ≠ 0) (hγ : 0 < γ)
    (hu : 0 ≤ u) (hβ : 0 < β) :
    AxiomD8 κ γ u (policyFormA β : DataRule (FinDist ℝ ℝ) A) ↔ κ = 1 := by
  have hs := policyFormA_sameOn_certRule (A := A) β
  rw [eq_comm, ← certRule_axiomD8_iff hA hκ hγ hu hβ 1]
  exact ⟨fun h => hs.axiomD6 h, fun h => hs.symm.axiomD6 h⟩

/-- **The answer to question B2 with all axioms together**: with at least three actions, a rule on
laws of `L` meets (D1) for some certainty equivalent, the axioms (D2) to (D6) at sure values, and
(D8), exactly if it is form (b), `π(a) ∝ (E 2^(−κL))^(−β/κ)`, with `β ≥ 0`. With `β/κ` as the
parameter this is form (c).

* `hκ`, `hγ`, `hu`: `κ ≠ 0`; `0 < γ`; `0 ≤ u`
* `A`: the actions
* `hA`: there are three different actions
* `κ`: the exponent, not 0 (`hκ`)
* `γ`, `u`: positive and not negative (`hγ`, `hu`)
* `R`: the rule on laws
* `hR`: `R` obeys the laws of a rule on the admissible laws

The result is the equivalence. -/
theorem policyFormB_iff (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {κ γ u : ℝ} (hκ : κ ≠ 0)
    (hγ : 0 < γ) (hu : 0 ≤ u) {R : DataRule (FinDist ℝ ℝ) A} (hR : R.IsRuleOn succLaws) :
    (AxiomD1Cert R ∧ SureAxioms (onSure R) ∧ AxiomD8 κ γ u R) ↔
      ∃ β : ℝ, 0 ≤ β ∧ SameOn succLaws R (policyFormB κ β) := by
  constructor
  · rintro ⟨h1, hs, h8⟩
    obtain ⟨lam, β, hβ, hsame⟩ := (certRule_iff hA hR).1 ⟨h1, hs⟩
    refine ⟨β, hβ, hsame.trans (SameOn.trans ?_ (policyFormB_sameOn_certRule hκ β).symm)⟩
    rcases eq_or_lt_of_le hβ with h0 | h0
    · have e : (certRule lam β : DataRule (FinDist ℝ ℝ) A) = certRule κ β := by
        simp only [certRule, ← h0, zero_mul]
      rw [e]
      exact fun _ _ _ _ _ => rfl
    · obtain ⟨a, b, -, hab, -, -⟩ := hA
      rw [(certRule_axiomD8_iff ⟨a, b, hab⟩ hκ hγ hu h0 lam).1 (hsame.axiomD6 h8)]
      exact fun _ _ _ _ _ => rfl
  · rintro ⟨β, hβ, hs⟩
    have hs' := hs.trans (policyFormB_sameOn_certRule hκ β)
    obtain ⟨h1, h2⟩ := (certRule_iff hA hR).2 ⟨κ, β, hβ, hs'⟩
    exact ⟨h1, h2, hs'.symm.axiomD6 (certRule_axiomD8 hκ hγ hu hβ)⟩

end SafeAgents
