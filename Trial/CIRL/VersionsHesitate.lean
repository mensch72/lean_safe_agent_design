import SafeAgents.Mind.ShareAgree
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# How long somebody hesitates tells something, too

In the present model a robot learns from what somebody does, not from how long they take.  Here
waiting is an action of its own, in time steps of length `δ`: under each label `θ` the person acts
in each step with chance `λ_θ δ` and waits otherwise.

* The plain rule of Bayes then reads the hesitation: after `n` waits and one act the weight of `θ`
  is `b(θ) (1 - λ_θ δ)^n λ_θ δ` (`stepLik_record`).
* For `δ → 0` the belief after an act at time `t` tends to the one with weights
  `b(θ) λ_θ e^(-λ_θ t)`, the density of the waiting time (`tendsto_belief`).  So the version in
  which the density of the waiting time enters the update is the limit of the present one.
* Example (`two_rates`): two labels with rates 1 and 2, held alike likely.  Who acts at once wants
  the second with chance 2/3, who acts at time `log 4` wants the first with chance 2/3.
-/

namespace SafeAgents.CIRL

open Filter Topology Mind

variable {Θ : Type}

/-- The chance of a record of waits (`false`) and acts (`true`) in steps of one length.

* `Θ`: the labels
* `rate`: the rate of acting under each label
* `δ`: the length of a step
* `θ`: the label
* `o`: the record

The result is the product of the chances. -/
def stepLik (rate : Θ → ℝ) (δ : ℝ) (θ : Θ) (o : List Bool) : ℝ :=
  (o.map fun act => if act then rate θ * δ else 1 - rate θ * δ).prod

/-- The chance to wait `n` times and then to act.

* `Θ`: the labels
* `rate`: the rate of acting under each label
* `δ`: the length of a step
* `θ`: the label
* `n`: the number of waits

The result is the product written as a power. -/
theorem stepLik_record (rate : Θ → ℝ) (δ : ℝ) (θ : Θ) (n : ℕ) :
    stepLik rate δ θ (List.replicate n false ++ [true]) = (1 - rate θ * δ) ^ n * (rate θ * δ) := by
  simp [stepLik]

/-- **The number of waits before time `t`, times the length of a step, tends to `t`.**

* `t`: the time
* `ht`: the hypothesis that it is not negative

The result is the limit for steps that become short. -/
theorem tendsto_steps {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun δ : ℝ => (⌊t / δ⌋₊ : ℝ) * δ) (𝓝[>] 0) (𝓝 t) := by
  have h := (tendsto_nat_floor_mul_div_atTop ht).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine h.congr fun δ => ?_
  simp [Function.comp, div_eq_mul_inv]

/-- **The chance to wait until time `t` tends to `e^(-r t)`.**

* `r`: the rate
* `t`: the time
* `ht`: the hypothesis that it is not negative

The result is the limit for steps that become short. -/
theorem tendsto_wait (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun δ : ℝ => (1 - r * δ) ^ ⌊t / δ⌋₊) (𝓝[>] 0) (𝓝 (Real.exp (-(r * t)))) := by
  have h1 : HasDerivAt (fun δ : ℝ => Real.log (1 - r * δ)) (-r) 0 := by
    have h2 : HasDerivAt (fun δ : ℝ => 1 - r * δ) (-r) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul r).const_sub 1
    simpa using h2.log (by simp)
  have h3 : Tendsto (fun δ : ℝ => δ⁻¹ * Real.log (1 - r * δ)) (𝓝[>] 0) (𝓝 (-r)) := by
    have := (hasDerivAt_iff_tendsto_slope_zero.1 h1).mono_left
      (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun δ hδ => ne_of_gt hδ))
    simpa using this
  have h4 : Tendsto (fun δ : ℝ => (⌊t / δ⌋₊ : ℝ) * Real.log (1 - r * δ)) (𝓝[>] 0)
      (𝓝 (-(r * t))) := by
    have := (tendsto_steps ht).mul h3
    rw [show t * -r = -(r * t) by ring] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : (0 : ℝ) < δ)
    field_simp
  refine ((Real.continuous_exp.tendsto _).comp h4).congr' ?_
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < 1 - r * δ := by
    have : Tendsto (fun δ : ℝ => 1 - r * δ) (𝓝[>] 0) (𝓝 (1 - r * 0)) :=
      ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    exact this.eventually (lt_mem_nhds (by simp))
  filter_upwards [hpos] with δ hδ
  rw [Function.comp, mul_comm, Real.exp_mul, Real.exp_log hδ, Real.rpow_natCast]

variable [DecidableEq Θ]

/-- The belief after a record, written out.

* `Θ`: the labels
* `[DecidableEq Θ]`: equality of the labels can be decided
* `R`: the records
* `p`: the first belief
* `f`: the weight of the record under each label
* `θ`: the label
* `r`: the record

The result is the normalised product. -/
theorem weight_postGiven {R : Type} (p : FinDist ℝ Θ) (f : Θ → R → ℝ) (r : R) (θ : Θ) :
    (postGiven p f r).weight θ = f θ r * p.weight θ * (p.expect fun θ' => f θ' r)⁻¹ := by
  rw [postGiven, normalise_weight, jointGiven]
  congr 1
  · rw [FinDist.weight_eq_expect, FinDist.expect_reweight, FinDist.weight_eq_expect,
      ← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp, ← smul_eq_mul,
      ← Meas.expect_smul_fun]
    refine Meas.expect_congr fun θ' _ => ?_
    by_cases h : θ' = θ
    · simp [h]
    · simp [h]
  · rw [FinDist.mass_eq_expect, FinDist.expect_reweight]
    simp

/-- **In the limit the density of the waiting time enters the belief.**

* `Θ`: the labels
* `[DecidableEq Θ]`: equality of the labels can be decided
* `p`: the first belief about the label
* `rate`: the rate of acting under each label
* `t`: the time of the act
* `ht`: the hypothesis that it is not negative
* `hp`: the hypothesis that the limit weights do not add up to 0
* `θ`: the label

The result is that the belief after waits up to `t` and one act tends, for steps that become short,
to the one with weights `p(θ) rate(θ) e^(-rate(θ) t)`. -/
theorem tendsto_belief (p : FinDist ℝ Θ) (rate : Θ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hp : (p.expect fun θ => rate θ * Real.exp (-(rate θ * t))) ≠ 0) (θ : Θ) :
    Tendsto (fun δ : ℝ => (postGiven p (stepLik rate δ)
        (List.replicate ⌊t / δ⌋₊ false ++ [true])).weight θ) (𝓝[>] 0)
      (𝓝 ((postGiven p (fun θ (s : ℝ) => rate θ * Real.exp (-(rate θ * s))) t).weight θ)) := by
  have hlim : ∀ θ, Tendsto (fun δ : ℝ => rate θ * (1 - rate θ * δ) ^ ⌊t / δ⌋₊) (𝓝[>] 0)
      (𝓝 (rate θ * Real.exp (-(rate θ * t)))) := fun θ => (tendsto_wait (rate θ) ht).const_mul _
  have hsum : Tendsto (fun δ : ℝ => p.expect fun θ => rate θ * (1 - rate θ * δ) ^ ⌊t / δ⌋₊)
      (𝓝[>] 0) (𝓝 (p.expect fun θ => rate θ * Real.exp (-(rate θ * t)))) := by
    simp only [← FinDist.expect_toFinsupp, Meas.expect, Finsupp.sum]
    exact tendsto_finsetSum _ fun θ _ => (hlim θ).const_smul _
  rw [weight_postGiven]
  refine (((hlim θ).mul_const (p.weight θ)).mul (hsum.inv₀ hp)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : (0 : ℝ) < δ)
  rw [weight_postGiven]
  have h1 : (p.expect fun θ' => stepLik rate δ θ' (List.replicate ⌊t / δ⌋₊ false ++ [true]))
      = δ * p.expect fun θ => rate θ * (1 - rate θ * δ) ^ ⌊t / δ⌋₊ := by
    rw [← smul_eq_mul, ← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp,
      ← Meas.expect_smul_fun]
    refine Meas.expect_congr fun θ' _ => ?_
    rw [stepLik_record, smul_eq_mul]; ring
  rw [h1, stepLik_record, mul_inv]
  field_simp

/-- **Example**: two labels with rates 1 (`false`) and 2 (`true`), alike likely at first.

The result is that after an act at time 0 the second has chance 2/3, and after an act at time
`log 4` only 1/3, although the act is the same. -/
theorem two_rates :
    (postGiven (⟨[(false, 1 / 2), (true, 1 / 2)]⟩ : FinDist ℝ Bool)
        (fun θ (s : ℝ) => (if θ then 2 else 1) * Real.exp (-((if θ then 2 else 1) * s))) 0).weight
          true = 2 / 3 ∧
      (postGiven (⟨[(false, 1 / 2), (true, 1 / 2)]⟩ : FinDist ℝ Bool)
        (fun θ (s : ℝ) => (if θ then 2 else 1) * Real.exp (-((if θ then 2 else 1) * s)))
          (Real.log 4)).weight true = 1 / 3 := by
  have h1 : Real.exp (-Real.log 4) = 1 / 4 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have h2 : Real.exp (-(2 * Real.log 4)) = 1 / 16 := by
    rw [show -(2 * Real.log 4) = -Real.log 4 + -Real.log 4 by ring, Real.exp_add, h1]; norm_num
  constructor <;> rw [weight_postGiven] <;>
    norm_num [FinDist.expect, FinDist.weight, h1, h2]

end SafeAgents.CIRL
