import Mathlib.MeasureTheory.Integral.Layercake
import Trial.GoalFree.Own
import Trial.GoalFree.Prospects

/-!
# The note's metric meets the five axioms on prospects

`prospectPower ζ r` (`Prospects.lean`) meets the five axioms for `ζ ≥ 1` and `r ≥ 0`
(`prospect_axioms`). The steps:

* the mean of `e^(−r D)` is linear in the law of `D`, multiplies for a sum of independent times
  (`meanDisc_conv`), and does not rise if each time has been reached with no greater chance
  (`meanDisc_mono`);
* so the best discounted chances multiply for two prospects one after the other (`best_andThen`),
  and lots, choices and changes that nobody steers act on them as in a situation.

**Status**: trial, all proved, no `sorry`. The statements are for review.
-/

namespace SafeAgents

open Pool MeasureTheory Set

open scoped ENNReal

namespace GoalFree

/-! ### The mean of `e^(−r D)` -/

/-- the discount is a measurable function of the time.

* `r`: the rate

The result is the measurability. -/
theorem measurable_disc (r : ℝ) :
    Measurable fun d : ℝ => ENNReal.ofReal (Real.exp (-(r * d))) := by fun_prop

/-- the mean of the discount under a multiple of a law.

* `r`: the rate
* `c`: the factor
* `μ`: the law

The result is the equation. -/
theorem meanDisc_smul (r : ℝ) (c : ℝ≥0∞) (μ : Measure ℝ) :
    meanDisc r (c • μ) = c * meanDisc r μ := lintegral_smul_measure _ _

/-- the mean of the discount under a sum of laws.

* `ι`: the arguments (implicit)
* `r`: the rate
* `s`: the finite set of indices
* `μ`: the laws

The result is the equation. -/
theorem meanDisc_sum (r : ℝ) {ι : Type} (s : Finset ι) (μ : ι → Measure ℝ) :
    meanDisc r (∑ i ∈ s, μ i) = ∑ i ∈ s, meanDisc r (μ i) := lintegral_finsetSum_measure _ _ _

/-- the discount at a sure time.

* `r`: the rate
* `δ`: the time

The result is the equation. -/
theorem meanDisc_dirac (r δ : ℝ) :
    meanDisc r (Measure.dirac δ) = ENNReal.ofReal (Real.exp (-(r * δ))) :=
  lintegral_dirac' _ (measurable_disc r)

/-- **For a sum of two independent times the mean discounts multiply.**

* `[MeasureTheory.SFinite ν]`: the measure is a sum of finite ones
* `r`: the rate
* `μ`, `ν`: the laws of the two times, the second one with finite mass (or a countable sum of such)

The result is the equation. -/
theorem meanDisc_conv (r : ℝ) (μ ν : Measure ℝ) [SFinite ν] :
    meanDisc r (μ ∗ ν) = meanDisc r μ * meanDisc r ν := by
  have e : ∀ x y : ℝ, ENNReal.ofReal (Real.exp (-(r * (x + y)))) =
      ENNReal.ofReal (Real.exp (-(r * x))) * ENNReal.ofReal (Real.exp (-(r * y))) := fun x y => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  unfold meanDisc
  rw [Measure.lintegral_conv (measurable_disc r)]
  simp only [e, lintegral_const_mul _ (measurable_disc r)]
  rw [lintegral_mul_const _ (measurable_disc r)]

/-- the mean discount is 0 only for the law 0.

* `r`: the rate
* `μ`: the law

The result is the equivalence. -/
theorem meanDisc_eq_zero_iff (r : ℝ) (μ : Measure ℝ) : meanDisc r μ = 0 ↔ μ = 0 := by
  unfold meanDisc
  rw [lintegral_eq_zero_iff (measurable_disc r)]
  constructor
  · intro h
    rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
    filter_upwards [h] with d hd
    exact absurd hd (by simpa using Real.exp_pos (-(r * d)))
  · rintro rfl
    rw [ae_zero]
    exact Filter.eventually_bot

/-- the mean discount is at most the chance that the outcome comes.

* `hr`, `h`: `0 ≤ r`; `μ (Set.Iio 0) = 0`
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `μ`: the law (implicit), with `h`: nothing comes before now

The result is the inequality. -/
theorem meanDisc_le_mass {r : ℝ} (hr : 0 ≤ r) {μ : Measure ℝ} (h : μ (Iio 0) = 0) :
    meanDisc r μ ≤ μ univ := by
  rw [← lintegral_one]
  refine lintegral_mono_ae ?_
  have h' : ∀ᵐ d ∂μ, d ∉ Iio (0 : ℝ) := measure_eq_zero_iff_ae_notMem.1 h
  filter_upwards [h'] with d hd
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
  exact neg_nonpos.2 (mul_nonneg hr (not_lt.1 hd))

/-- **What is no sooner and no surer has no greater mean discount.**

* `hr`, `h`: `0 ≤ r`; `∀ (t : ℝ), μ (Set.Iic t) ≤ ν (Set.Iic t)`
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `μ`, `ν`: the two laws (implicit), with `h`: up to each time the first one has no more mass

The result is the inequality. -/
theorem meanDisc_mono {r : ℝ} (hr : 0 ≤ r) {μ ν : Measure ℝ}
    (h : ∀ t, μ (Iic t) ≤ ν (Iic t)) : meanDisc r μ ≤ meanDisc r ν := by
  have hm : Measurable fun d : ℝ => Real.exp (-(r * d)) := by fun_prop
  have hu : μ univ ≤ ν univ := le_of_tendsto_of_tendsto' (tendsto_measure_Iic_atTop μ)
    (tendsto_measure_Iic_atTop ν) h
  unfold meanDisc
  rw [lintegral_eq_lintegral_meas_le μ (Filter.Eventually.of_forall fun d => (Real.exp_pos _).le)
      hm.aemeasurable, lintegral_eq_lintegral_meas_le ν
      (Filter.Eventually.of_forall fun d => (Real.exp_pos _).le) hm.aemeasurable]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  have hs' : 0 < s := hs
  rcases hr.eq_or_lt with h0 | h0
  · subst h0
    by_cases h1 : s ≤ 1
    · simpa [h1] using hu
    · simp [h1]
  · have e : {a : ℝ | s ≤ Real.exp (-(r * a))} = Iic (-Real.log s / r) := by
      ext a
      rw [mem_ofPred_eq, mem_Iic, ← Real.log_le_iff_le_exp hs', le_div_iff₀ h0]
      constructor <;> intro h <;> linarith
    rw [e]
    exact h _

/-! ### The best discounted chance -/

/-- a supremum over all functions that reads one value only is the supremum over this value.

* `[∀ (i : ι), Nonempty (π i)]`: each `π i` is not empty
* `ι`: the arguments (implicit)
* `π`: the types of the values (implicit), none of them empty
* `i`: the argument
* `f`: what is read off the value

The result is the equation. -/
theorem iSup_eval {ι : Type} {π : ι → Type} [∀ i, Nonempty (π i)] (i : ι) (f : π i → ℝ≥0∞) :
    ⨆ b : ∀ i, π i, f (b i) = ⨆ c, f c := by
  classical
  refine le_antisymm (iSup_le fun b => le_iSup f (b i)) (iSup_le fun c => ?_)
  refine le_iSup_of_le (Function.update (fun j => Classical.arbitrary (π j)) i c) ?_
  rw [Function.update_self]

namespace Prospect

variable {S T : Prospect}

/-- an outcome comes with at most the chance 1.

* `hS`: `S.Ok`
* `S`: the prospect (implicit), with `hS`: its laws
* `a`: the plan
* `y`: the outcome

The result is the inequality. -/
theorem Ok.law_le (hS : S.Ok) (a : S.Opt) (y : S.Out) : S.law a y univ ≤ 1 :=
  (Finset.single_le_sum (f := fun y => S.law a y univ) (fun _ _ => zero_le)
    (Finset.mem_univ y)).trans (hS.mass a)

/-- the laws of a prospect have finite mass.

* `hS`: `S.Ok`
* `S`: the prospect (implicit), with `hS`: its laws
* `a`: the plan
* `y`: the outcome

The result is the finiteness. -/
theorem Ok.finite (hS : S.Ok) (a : S.Opt) (y : S.Out) : IsFiniteMeasure (S.law a y) :=
  ⟨(hS.law_le a y).trans_lt ENNReal.one_lt_top⟩

/-- the best discounted chance, before it is read as a real, is at most 1.

* `hS`, `hr`: `S.Ok`; `0 ≤ r`
* `S`: the prospect (implicit), with `hS`: its laws
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `y`: the outcome

The result is the inequality. -/
theorem Ok.iSup_le_one (hS : S.Ok) {r : ℝ} (hr : 0 ≤ r) (y : S.Out) :
    ⨆ a, meanDisc r (S.law a y) ≤ 1 :=
  iSup_le fun a => (meanDisc_le_mass hr (hS.later a y)).trans (hS.law_le a y)

/-- the best discounted chance as an extended real.

* `hS`, `hr`: `S.Ok`; `0 ≤ r`
* `S`: the prospect (implicit), with `hS`: its laws
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `y`: the outcome

The result is the equation. -/
theorem Ok.ofReal_best (hS : S.Ok) {r : ℝ} (hr : 0 ≤ r) (y : S.Out) :
    ENNReal.ofReal (S.best r y) = ⨆ a, meanDisc r (S.law a y) :=
  ENNReal.ofReal_toReal ((hS.iSup_le_one hr y).trans_lt ENNReal.one_lt_top).ne

/-- the best discounted chance is not negative.

* `S`: the prospect
* `r`: the rate
* `y`: the outcome

The result is the inequality. -/
theorem best_nonneg (S : Prospect) (r : ℝ) (y : S.Out) : 0 ≤ S.best r y := ENNReal.toReal_nonneg

/-- the best discounted chance is at least 0 and at most 1.

* `hS`, `hr`: `S.Ok`; `0 ≤ r`
* `S`: the prospect (implicit), with `hS`: its laws
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `y`: the outcome

The result is the upper bound. -/
theorem Ok.best_le_one (hS : S.Ok) {r : ℝ} (hr : 0 ≤ r) (y : S.Out) : S.best r y ≤ 1 := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (hS.iSup_le_one hr y)
  rwa [ENNReal.toReal_one] at h

/-- some outcome has a positive best discounted chance.

* `hS`, `hr`: `S.Ok`; `0 ≤ r`
* `S`: the prospect (implicit), with `hS`: its laws
* `r`: the rate (implicit), with `hr`: `0 ≤ r`

The result is the existence. -/
theorem Ok.exists_best_pos (hS : S.Ok) {r : ℝ} (hr : 0 ≤ r) : ∃ y, 0 < S.best r y := by
  obtain ⟨a, y, h⟩ := hS.some
  refine ⟨y, ?_⟩
  rw [← ENNReal.ofReal_pos, hS.ofReal_best hr]
  exact (pos_iff_ne_zero.2 fun h' => h ((meanDisc_eq_zero_iff r _).1 h')).trans_le
    (le_iSup (fun a => meanDisc r (S.law a y)) a)

/-- **For two prospects one after the other the best discounted chances multiply.**

* `hT`: `T.Ok`
* `S`, `T`: the two prospects (implicit), with `hT`: the laws of the second one
* `r`: the rate
* `y`, `z`: an outcome of each

The result is the equation. -/
theorem best_andThen (S : Prospect) (hT : T.Ok) (r : ℝ) (y : S.Out) (z : T.Out) :
    (S.andThen T).best r (y, z) = S.best r y * T.best r z := by
  have e : ⨆ a : S.Opt × (S.Out → T.Opt), meanDisc r (S.law a.1 y ∗ T.law (a.2 y) z) =
      (⨆ a, meanDisc r (S.law a y)) * ⨆ b, meanDisc r (T.law b z) := by
    have h : ∀ (a : S.Opt) (c : T.Opt), meanDisc r (S.law a y ∗ T.law c z) =
        meanDisc r (S.law a y) * meanDisc r (T.law c z) := fun a c => by
      have := hT.finite c z
      exact meanDisc_conv r _ _
    rw [iSup_prod, ENNReal.iSup_mul]
    refine iSup_congr fun a => ?_
    refine (iSup_eval (π := fun _ : S.Out => T.Opt) y
      fun c => meanDisc r (S.law a y ∗ T.law c z)).trans ?_
    simp only [h]
    rw [ENNReal.mul_iSup]
  exact (congrArg ENNReal.toReal e).trans ENNReal.toReal_mul

/-- the best discounted chances after a lot.

* `[Fintype C]`: `C` is finite
* `h0`: `∀ (c : C), 0 ≤ γ c`
* `C`: the results of the lot (implicit)
* `γ`: their chances (implicit), with `h0`: not negative
* `S`: the prospect after each result
* `r`: the rate
* `c`, `y`: a result and an outcome of its prospect

The result is the equation. -/
theorem best_lot {C : Type} [Fintype C] {γ : C → ℝ} (h0 : ∀ c, 0 ≤ γ c) (S : C → Prospect) (r : ℝ)
    (c : C) (y : (S c).Out) : (lot γ S).best r ⟨c, y⟩ = γ c * (S c).best r y := by
  have e : ⨆ f : ∀ c, (S c).Opt, meanDisc r (ENNReal.ofReal (γ c) • (S c).law (f c) y) =
      ENNReal.ofReal (γ c) * ⨆ a, meanDisc r ((S c).law a y) := by
    refine (iSup_eval (π := fun c => (S c).Opt) c
      fun a => meanDisc r (ENNReal.ofReal (γ c) • (S c).law a y)).trans ?_
    simp only [meanDisc_smul]
    rw [ENNReal.mul_iSup]
  refine (congrArg ENNReal.toReal e).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 c)]
  rfl

/-- the best discounted chances in a choice.

* `S`, `T`: the two prospects
* `r`: the rate

The result is a pair of equations, for the outcomes of the first and of the second prospect. -/
theorem best_choice (S T : Prospect) (r : ℝ) :
    (∀ y, (S.choice T).best r (Sum.inl y) = S.best r y) ∧
      ∀ z, (S.choice T).best r (Sum.inr z) = T.best r z := by
  have h0 : meanDisc r 0 = 0 := (meanDisc_eq_zero_iff r 0).2 rfl
  constructor
  · intro y
    refine congrArg ENNReal.toReal ?_
    change ⨆ a : S.Opt ⊕ T.Opt, meanDisc r ((S.choice T).law a (Sum.inl y)) = _
    rw [iSup_sum]
    change (⨆ a, meanDisc r (S.law a y)) ⊔ ⨆ _ : T.Opt, meanDisc r 0 = _
    rw [iSup_const, h0]
    exact max_eq_left zero_le
  · intro z
    refine congrArg ENNReal.toReal ?_
    change ⨆ a : S.Opt ⊕ T.Opt, meanDisc r ((S.choice T).law a (Sum.inr z)) = _
    rw [iSup_sum]
    change (⨆ _ : S.Opt, meanDisc r 0) ⊔ ⨆ a, meanDisc r (T.law a z) = _
    rw [iSup_const, h0]
    exact max_eq_right zero_le

/-- the best discounted chances after a fair lot in the place of a choice.

* `S`, `T`: the two prospects
* `r`: the rate

The result is a pair of equations, for the outcomes of the first and of the second prospect. -/
theorem best_coin (S T : Prospect) (r : ℝ) :
    (∀ y, (S.coin T).best r (Sum.inl y) = 1 / 2 * S.best r y) ∧
      ∀ z, (S.coin T).best r (Sum.inr z) = 1 / 2 * T.best r z := by
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  constructor
  · intro y
    have e : ⨆ a : S.Opt × T.Opt, meanDisc r (ENNReal.ofReal (1 / 2) • S.law a.1 y) =
        ENNReal.ofReal (1 / 2) * ⨆ a, meanDisc r (S.law a y) := by
      simp only [meanDisc_smul, iSup_prod, iSup_const, ENNReal.mul_iSup]
    refine (congrArg ENNReal.toReal e).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h2]
    rfl
  · intro z
    have e : ⨆ a : S.Opt × T.Opt, meanDisc r (ENNReal.ofReal (1 / 2) • T.law a.2 z) =
        ENNReal.ofReal (1 / 2) * ⨆ a, meanDisc r (T.law a z) := by
      simp only [meanDisc_smul, iSup_prod, iSup_const, ENNReal.mul_iSup]
    refine (congrArg ENNReal.toReal e).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal h2]
    rfl

/-- after a change that nobody steers the best discounted chance of an outcome is at most the mean
of the old ones.

* `[Fintype Ω]`: `Ω` is finite
* `hS`, `hr`, `h0`: `S.Ok`; `0 ≤ r`; `∀ (y : S.Out) (z : Ω), 0 ≤ κ y z`
* `S`: the prospect (implicit), with `hS`: its laws
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `Ω`: the new outcomes (implicit)
* `κ`: the channel (implicit), with `h0`: not negative
* `z`: the new outcome

The result is the inequality. -/
theorem best_noise_le (hS : S.Ok) {r : ℝ} (hr : 0 ≤ r) {Ω : Type} [Fintype Ω]
    {κ : S.Out → Ω → ℝ} (h0 : ∀ y z, 0 ≤ κ y z) (z : Ω) :
    (S.noise κ).best r z ≤ ∑ y, κ y z * S.best r y := by
  have hn : 0 ≤ ∑ y, κ y z * S.best r y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (h0 y z) (S.best_nonneg r y)
  refine ENNReal.toReal_le_of_le_ofReal hn (iSup_le fun a => ?_)
  change meanDisc r (∑ y, ENNReal.ofReal (κ y z) • S.law a y) ≤ _
  rw [meanDisc_sum, ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (h0 y z) (S.best_nonneg r y)]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [meanDisc_smul, ENNReal.ofReal_mul (h0 y z), hS.ofReal_best hr]
  gcongr
  exact le_iSup (fun a => meanDisc r (S.law a y)) a

end Prospect

/-! ### The count -/

open Prospect

/-- the count of a prospect is positive.

* `hr`, `hS`: `0 ≤ r`; `S.Ok`
* `ζ`: the exponent
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `S`: the prospect (implicit), with `hS`: its laws

The result is the inequality. -/
theorem prospectValue_pos (ζ : ℝ) {r : ℝ} (hr : 0 ≤ r) {S : Prospect} (hS : S.Ok) :
    0 < prospectValue ζ r S := by
  obtain ⟨y, hy⟩ := hS.exists_best_pos hr
  exact Finset.sum_pos' (fun y _ => mul_nonneg (Real.rpow_nonneg (hS.vol y).le _)
    (Real.rpow_nonneg (S.best_nonneg r y) _))
    ⟨y, Finset.mem_univ y, mul_pos (Real.rpow_pos_of_pos (hS.vol y) _) (Real.rpow_pos_of_pos hy _)⟩

/-- the count is `2^(ζ X)`, with `X` the power.

* `hζ`, `hr`, `hS`: `0 < ζ`; `0 ≤ r`; `S.Ok`
* `ζ`: the exponent (implicit), with `hζ`: `0 < ζ`
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `S`: the prospect (implicit), with `hS`: its laws

The result is the equation. -/
theorem two_rpow_prospectPower {ζ : ℝ} (hζ : 0 < ζ) {r : ℝ} (hr : 0 ≤ r) {S : Prospect}
    (hS : S.Ok) : (2 : ℝ) ^ (ζ * prospectPower ζ r S) = prospectValue ζ r S := by
  unfold prospectPower
  rw [← mul_assoc, mul_one_div_cancel hζ.ne', one_mul]
  exact Real.rpow_logb two_pos (by norm_num) (prospectValue_pos ζ hr hS)

/-- the powers of two prospects compare as their counts do.

* `hζ`, `hr`, `hS`, `hT`: `0 < ζ`; `0 ≤ r`; `S.Ok`; `T.Ok`
* `ζ`: the exponent (implicit), with `hζ`: `0 < ζ`
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `S`, `T`: the two prospects (implicit), with `hS`, `hT`: their laws

The result is the equivalence. -/
theorem prospectPower_le_iff {ζ : ℝ} (hζ : 0 < ζ) {r : ℝ} (hr : 0 ≤ r) {S T : Prospect}
    (hS : S.Ok) (hT : T.Ok) :
    prospectPower ζ r S ≤ prospectPower ζ r T ↔ prospectValue ζ r S ≤ prospectValue ζ r T := by
  unfold prospectPower
  rw [mul_le_mul_iff_right₀ (one_div_pos.2 hζ)]
  exact Real.logb_le_logb one_lt_two (prospectValue_pos ζ hr hS) (prospectValue_pos ζ hr hT)

/-- **The counts of two prospects one after the other multiply.**

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `ζ`, `r`: the exponent and the rate
* `S`, `T`: the two prospects (implicit), with `hS`, `hT`: their laws

The result is the equation. -/
theorem prospectValue_andThen (ζ r : ℝ) {S T : Prospect} (hS : S.Ok) (hT : T.Ok) :
    prospectValue ζ r (S.andThen T) = prospectValue ζ r S * prospectValue ζ r T := by
  change ∑ z : S.Out × T.Out, (S.vol z.1 * T.vol z.2) ^ (1 - ζ) * (S.andThen T).best r z ^ ζ = _
  rw [Fintype.sum_prod_type, prospectValue, prospectValue, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [best_andThen S hT, Real.mul_rpow (hS.vol y).le (hT.vol z).le,
    Real.mul_rpow (S.best_nonneg r y) (T.best_nonneg r z)]
  ring

/-- **After a seen lot the count is the mean of the counts.**

* `[Fintype C]`: `C` is finite
* `h0`, `hS`: `∀ (c : C), 0 < γ c`; `∀ (c : C), (S c).Ok`
* `ζ`, `r`: the exponent and the rate
* `C`: the results of the lot (implicit)
* `γ`: their chances (implicit), with `h0`: positive
* `S`: the prospect after each result (implicit), with `hS`: their laws

The result is the equation. -/
theorem prospectValue_lot (ζ r : ℝ) {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Prospect}
    (h0 : ∀ c, 0 < γ c) (hS : ∀ c, (S c).Ok) :
    prospectValue ζ r (Prospect.lot γ S) = ∑ c, γ c * prospectValue ζ r (S c) := by
  change ∑ z : Σ c, (S c).Out, (γ z.1 * (S z.1).vol z.2) ^ (1 - ζ) *
    (Prospect.lot γ S).best r z ^ ζ = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [prospectValue, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [best_lot (fun c => (h0 c).le) S r c y, Real.mul_rpow (h0 c).le ((hS c).vol y).le,
    Real.mul_rpow (h0 c).le ((S c).best_nonneg r y)]
  have e : γ c ^ (1 - ζ) * γ c ^ ζ = γ c := by
    rw [← Real.rpow_add (h0 c), sub_add_cancel, Real.rpow_one]
  linear_combination (S c).vol y ^ (1 - ζ) * (S c).best r y ^ ζ * e

/-- **In a choice the counts add up.**

* `ζ`, `r`: the exponent and the rate
* `S`, `T`: the two prospects

The result is the equation. -/
theorem prospectValue_choice (ζ r : ℝ) (S T : Prospect) :
    prospectValue ζ r (S.choice T) = prospectValue ζ r S + prospectValue ζ r T := by
  change ∑ z : S.Out ⊕ T.Out, Sum.elim S.vol T.vol z ^ (1 - ζ) * (S.choice T).best r z ^ ζ = _
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, (best_choice S T r).1, (best_choice S T r).2]
  rfl

/-- a fair lot in the place of a choice divides the count by `2^ζ`.

* `ζ`, `r`: the exponent and the rate
* `S`, `T`: the two prospects

The result is the equation. -/
theorem prospectValue_coin (ζ r : ℝ) (S T : Prospect) :
    prospectValue ζ r (S.coin T) = (1 / 2) ^ ζ * prospectValue ζ r (S.choice T) := by
  rw [prospectValue_choice]
  change ∑ z : S.Out ⊕ T.Out, Sum.elim S.vol T.vol z ^ (1 - ζ) * (S.coin T).best r z ^ ζ = _
  rw [Fintype.sum_sum_type, mul_add, prospectValue, prospectValue, Finset.mul_sum, Finset.mul_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, (best_coin S T r).1, (best_coin S T r).2]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun y _ => ?_) (Finset.sum_congr rfl fun z _ => ?_)
  · rw [Real.mul_rpow (by norm_num) (S.best_nonneg r y)]
    ring
  · rw [Real.mul_rpow (by norm_num) (T.best_nonneg r z)]
    ring

/-- a change that nobody steers does not raise the count, for `ζ ≥ 1`.

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hr`, `hS`, `hκ`: `1 ≤ ζ`; `0 ≤ r`; `S.Ok`; `Pool.IsChannel κ`
* `ζ`, `r`: the exponent and the rate (implicit), with `hζ`: `1 ≤ ζ`, `hr`: `0 ≤ r`
* `S`: the prospect (implicit), with `hS`: its laws
* `Ω`: the new outcomes (implicit)
* `κ`: the channel (implicit), with `hκ`: its laws

The result is the inequality. -/
theorem prospectValue_noise_le {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S : Prospect} (hS : S.Ok)
    {Ω : Type} [Fintype Ω] {κ : S.Out → Ω → ℝ} (hκ : IsChannel κ) :
    prospectValue ζ r (S.noise κ) ≤ prospectValue ζ r S := by
  have h : ∀ z, through κ S.vol z ^ (1 - ζ) * (S.noise κ).best r z ^ ζ ≤
      ∑ y, κ y z * (S.vol y ^ (1 - ζ) * S.best r y ^ ζ) := fun z => by
    have hv : 0 ≤ through κ S.vol z :=
      Finset.sum_nonneg fun y _ => mul_nonneg (hS.vol y).le (hκ.1 y z)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ((S.noise κ).best_nonneg r z)
      (best_noise_le hS hr hκ.1 z) (zero_le_one.trans hζ)) (Real.rpow_nonneg hv _)).trans ?_
    have e : through κ S.vol z = ∑ y, κ y z * S.vol y :=
      Finset.sum_congr rfl fun y _ => mul_comm _ _
    rw [e]
    exact volume_jensen Finset.univ hζ (fun y _ => hκ.1 y z) (fun y _ => hS.vol y)
      fun y _ => S.best_nonneg r y
  have e : ∑ z, ∑ y, κ y z * (S.vol y ^ (1 - ζ) * S.best r y ^ ζ) = prospectValue ζ r S := by
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun y _ => ?_)
    rw [← Finset.sum_mul, hκ.2 y, one_mul]
  exact (Finset.sum_le_sum fun z _ => h z).trans e.le

/-- **Plans that are no sooner and no surer do not raise the best discounted chance.**

* `hr`: `0 ≤ r`
* `h`: `∀ (a : A), ∃ q, ∀ (y : Ω) (t : ℝ), (P a y) (Set.Iic t) ≤ ∑' (b : B), q b * (Q b y) (Set.Iic
  t)`
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `Ω`: the outcomes (implicit)
* `A`, `B`: the two sets of plans (implicit)
* `P`, `Q`: their laws (implicit), with `h`: each plan of the first is no sooner and no surer than
  some mixture of plans of the second
* `y`: the outcome

The result is the inequality of the two suprema. -/
theorem iSup_meanDisc_le {r : ℝ} (hr : 0 ≤ r) {Ω A B : Type} {P : A → Ω → Measure ℝ}
    {Q : B → Ω → Measure ℝ}
    (h : ∀ a, ∃ q : PMF B, ∀ y t, P a y (Iic t) ≤ ∑' b, q b * Q b y (Iic t)) (y : Ω) :
    ⨆ a, meanDisc r (P a y) ≤ ⨆ b, meanDisc r (Q b y) := by
  refine iSup_le fun a => ?_
  obtain ⟨q, hq⟩ := h a
  have h1 : meanDisc r (P a y) ≤ meanDisc r (Measure.sum fun b => q b • Q b y) :=
    meanDisc_mono hr fun t => by
      rw [Measure.sum_apply _ measurableSet_Iic]
      exact hq y t
  refine h1.trans ?_
  have h2 : meanDisc r (Measure.sum fun b => q b • Q b y) = ∑' b, q b * meanDisc r (Q b y) := by
    unfold meanDisc
    rw [lintegral_sum_measure]
    exact tsum_congr fun b => lintegral_smul_measure _ _
  rw [h2]
  calc ∑' b, q b * meanDisc r (Q b y) ≤ ∑' b, q b * ⨆ b, meanDisc r (Q b y) :=
        tsum_le_tsum fun b => by
          change q b * meanDisc r (Q b y) ≤ q b * ⨆ b, meanDisc r (Q b y)
          gcongr
          exact le_iSup (fun b => meanDisc r (Q b y)) b
    _ = ⨆ b, meanDisc r (Q b y) := by rw [ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

/-! ### The laws of the constructions -/

/-- a change that nobody steers keeps the laws of a prospect.

* `[Fintype Ω]`: `Ω` is finite
* `hS`, `hκ`, `hz`: `S.Ok`; `Pool.IsChannel κ`; `∀ (z : Ω), ∃ y, κ y z ≠ 0`
* `S`: the prospect (implicit), with `hS`: its laws
* `Ω`: the new outcomes (implicit)
* `κ`: the channel (implicit), with `hκ`: its laws, and `hz`: each new outcome can occur

The result is `Prospect.Ok` for the new prospect. -/
theorem Prospect.Ok.noise {S : Prospect} (hS : S.Ok) {Ω : Type} [Fintype Ω] {κ : S.Out → Ω → ℝ}
    (hκ : IsChannel κ) (hz : ∀ z, ∃ y, κ y z ≠ 0) : (S.noise κ).Ok where
  mass := fun a => by
    change ∑ z, (∑ y, ENNReal.ofReal (κ y z) • S.law a y) univ ≤ 1
    have e : ∀ z, (∑ y, ENNReal.ofReal (κ y z) • S.law a y) univ =
        ∑ y, ENNReal.ofReal (κ y z) * S.law a y univ := fun z => by
      simp
    simp only [e]
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (hS.mass a)
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun z _ => hκ.1 y z, hκ.2 y,
      ENNReal.ofReal_one, one_mul]
  later := fun a z => by
    change (∑ y, ENNReal.ofReal (κ y z) • S.law a y) (Iio 0) = 0
    simp [hS.later a]
  vol := fun z => by
    obtain ⟨y, hy⟩ := hz z
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hS.vol y).le (hκ.1 y z))
      ⟨y, Finset.mem_univ y, mul_pos (hS.vol y) ((hκ.1 y z).lt_of_ne' hy)⟩
  some := by
    obtain ⟨a, y, h⟩ := hS.some
    obtain ⟨z, hz'⟩ : ∃ z, 0 < κ y z := by
      by_contra hn
      push Not at hn
      have := Finset.sum_nonpos fun z (_ : z ∈ Finset.univ) => hn z
      rw [hκ.2 y] at this
      linarith
    refine ⟨a, z, fun h0 => h ?_⟩
    have h1 : (∑ y, ENNReal.ofReal (κ y z) • S.law a y) univ = 0 := by
      change (S.noise κ).law a z univ = 0
      rw [h0]
      rfl
    rw [_root_.sum_apply, Finset.sum_eq_zero_iff] at h1
    have h2 := h1 y (Finset.mem_univ y)
    rw [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero] at h2
    exact Measure.measure_univ_eq_zero.1 (h2.resolve_left (not_le.2 hz'))

/-- two prospects one after the other keep the laws.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the two prospects (implicit), with `hS`, `hT`: their laws

The result is `Prospect.Ok` for the pair. -/
theorem Prospect.Ok.andThen {S T : Prospect} (hS : S.Ok) (hT : T.Ok) : (S.andThen T).Ok where
  mass := fun a => by
    change ∑ z : S.Out × T.Out, (S.law a.1 z.1 ∗ T.law (a.2 z.1) z.2) univ ≤ 1
    have e : ∀ y z, (S.law a.1 y ∗ T.law (a.2 y) z) univ =
        S.law a.1 y univ * T.law (a.2 y) z univ := fun y z => by
      have := hS.finite a.1 y
      have := hT.finite (a.2 y) z
      rw [Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
        ← univ_prod_univ, Measure.prod_prod]
    rw [Fintype.sum_prod_type]
    simp only [e, ← Finset.mul_sum]
    refine (Finset.sum_le_sum fun y _ => ?_).trans (hS.mass a.1)
    calc S.law a.1 y univ * ∑ z, T.law (a.2 y) z univ ≤ S.law a.1 y univ * 1 := by
          gcongr
          exact hT.mass _
      _ = S.law a.1 y univ := mul_one _
  later := fun a z => by
    have := hS.finite a.1 z.1
    have := hT.finite (a.2 z.1) z.2
    change (S.law a.1 z.1 ∗ T.law (a.2 z.1) z.2) (Iio 0) = 0
    rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Iio]
    refine measure_mono_null (t := (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0)) (fun x hx => ?_) ?_
    · have hx' : x.1 + x.2 < 0 := hx
      rcases lt_or_ge x.1 0 with h | h
      · exact Or.inl ⟨h, trivial⟩
      · exact Or.inr ⟨trivial, mem_Iio.2 (by linarith)⟩
    · refine measure_union_null ?_ ?_
      · rw [Measure.prod_prod, hS.later, zero_mul]
      · rw [Measure.prod_prod, hT.later, mul_zero]
  vol := fun z => mul_pos (hS.vol z.1) (hT.vol z.2)
  some := by
    obtain ⟨a, y, h⟩ := hS.some
    obtain ⟨b, z, h'⟩ := hT.some
    refine ⟨(a, fun _ => b), (y, z), fun h0 => ?_⟩
    have := hT.finite b z
    have h1 := meanDisc_conv 0 (S.law a y) (T.law b z)
    have h2 : S.law a y ∗ T.law b z = 0 := h0
    rw [h2, (meanDisc_eq_zero_iff 0 0).2 rfl] at h1
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · exact h ((meanDisc_eq_zero_iff 0 _).1 h3)
    · exact h' ((meanDisc_eq_zero_iff 0 _).1 h3)

/-- a seen lot keeps the laws.

* `[Fintype C]`: `C` is finite
* `h0`, `h1`, `hS`: `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C), (S c).Ok`
* `C`: the results of the lot (implicit)
* `γ`: their chances (implicit), with `h0`: positive, `h1`: they add up to 1
* `S`: the prospect after each result (implicit), with `hS`: their laws

The result is `Prospect.Ok` for the lot. -/
theorem Prospect.ok_lot {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Prospect} (h0 : ∀ c, 0 < γ c)
    (h1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) : (Prospect.lot γ S).Ok where
  mass := fun f => by
    change ∑ z : Σ c, (S c).Out, (ENNReal.ofReal (γ z.1) • (S z.1).law (f z.1) z.2) univ ≤ 1
    rw [Fintype.sum_sigma]
    calc ∑ c, ∑ y, (ENNReal.ofReal (γ c) • (S c).law (f c) y) univ
        = ∑ c, ENNReal.ofReal (γ c) * ∑ y, (S c).law (f c) y univ :=
          Finset.sum_congr rfl fun c _ => by simp [Finset.mul_sum]
      _ ≤ ∑ c, ENNReal.ofReal (γ c) * 1 :=
          Finset.sum_le_sum fun c _ => by gcongr; exact (hS c).mass _
      _ = 1 := by
          simp only [mul_one]
          rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => (h0 c).le, h1, ENNReal.ofReal_one]
  later := fun f z => by
    change (ENNReal.ofReal (γ z.1) • (S z.1).law (f z.1) z.2) (Iio 0) = 0
    simp [(hS z.1).later]
  vol := fun z => mul_pos (h0 z.1) ((hS z.1).vol z.2)
  some := by
    classical
    obtain ⟨c⟩ : Nonempty C := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      simp at h1
    obtain ⟨a, y, h⟩ := (hS c).some
    refine ⟨Function.update (fun c => Classical.arbitrary (S c).Opt) c a, ⟨c, y⟩, fun h' => h ?_⟩
    have h2 : ENNReal.ofReal (γ c) •
        (S c).law (Function.update (fun c => Classical.arbitrary (S c).Opt) c a c) y = 0 := h'
    rw [Function.update_self] at h2
    have h3 : (ENNReal.ofReal (γ c) • (S c).law a y) univ = 0 := by rw [h2]; rfl
    rw [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero] at h3
    exact Measure.measure_univ_eq_zero.1 (h3.resolve_left (not_le.2 (h0 c)))

/-- a choice keeps the laws.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the two prospects (implicit), with `hS`, `hT`: their laws

The result is `Prospect.Ok` for the choice. -/
theorem Prospect.Ok.choice {S T : Prospect} (hS : S.Ok) (hT : T.Ok) : (S.choice T).Ok where
  mass := by
    rintro (a | b)
    · change ∑ z : S.Out ⊕ T.Out, (Sum.elim (S.law a) (fun _ => 0) z : Measure ℝ) univ ≤ 1
      rw [Fintype.sum_sum_type]
      simpa using hS.mass a
    · change ∑ z : S.Out ⊕ T.Out, (Sum.elim (fun _ => 0) (T.law b) z : Measure ℝ) univ ≤ 1
      rw [Fintype.sum_sum_type]
      simpa using hT.mass b
  later := by
    rintro (a | b) (y | z)
    · exact hS.later a y
    · rfl
    · rfl
    · exact hT.later b z
  vol := by
    rintro (y | z)
    · exact hS.vol y
    · exact hT.vol z
  some := by
    obtain ⟨a, y, h⟩ := hS.some
    exact ⟨Sum.inl a, Sum.inl y, h⟩

/-- a fair lot in the place of a choice keeps the laws.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the two prospects (implicit), with `hS`, `hT`: their laws

The result is `Prospect.Ok` for the lot. -/
theorem Prospect.Ok.coin {S T : Prospect} (hS : S.Ok) (hT : T.Ok) : (S.coin T).Ok where
  mass := fun a => by
    change ∑ z : S.Out ⊕ T.Out, (Sum.elim (fun y => ENNReal.ofReal (1 / 2) • S.law a.1 y)
      (fun z => ENNReal.ofReal (1 / 2) • T.law a.2 z) z : Measure ℝ) univ ≤ 1
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, smul_apply, smul_eq_mul, ← Finset.mul_sum]
    calc ENNReal.ofReal (1 / 2) * ∑ y, S.law a.1 y univ +
          ENNReal.ofReal (1 / 2) * ∑ z, T.law a.2 z univ
        ≤ ENNReal.ofReal (1 / 2) * 1 + ENNReal.ofReal (1 / 2) * 1 := by
          gcongr
          · exact hS.mass _
          · exact hT.mass _
      _ = 1 := by
          rw [mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num
  later := by
    rintro a (y | z)
    · change (ENNReal.ofReal (1 / 2) • S.law a.1 y) (Iio 0) = 0
      simp [hS.later]
    · change (ENNReal.ofReal (1 / 2) • T.law a.2 z) (Iio 0) = 0
      simp [hT.later]
  vol := by
    rintro (y | z)
    · exact hS.vol y
    · exact hT.vol z
  some := by
    obtain ⟨a, y, h⟩ := hS.some
    refine ⟨(a, Classical.arbitrary _), Sum.inl y, fun h' => h ?_⟩
    have h2 : ENNReal.ofReal (1 / 2) • S.law a y = 0 := h'
    have h3 : (ENNReal.ofReal (1 / 2) • S.law a y) univ = 0 := by rw [h2]; rfl
    rw [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero] at h3
    exact Measure.measure_univ_eq_zero.1 (h3.resolve_left (by norm_num))

/-! ### The theorem -/

/-- **The note's metric meets the five axioms on prospects**, for `ζ ≥ 1` and `r ≥ 0`.

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`, `r`: the exponent and the rate (implicit), with `hζ`: `1 ≤ ζ`, `hr`: `0 ≤ r`

The result is the list of axioms. -/
theorem prospect_axioms {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    ProspectAxioms (prospectPower ζ r) := by
  have h0 : 0 < ζ := one_pos.trans_le hζ
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro S Ω _ κ hS hκ hz
    exact (prospectPower_le_iff h0 hr (hS.noise hκ hz) hS).2 (prospectValue_noise_le hζ hr hS hκ)
  · intro Ω _ v A B _ _ P Q hP hQ h
    refine (prospectPower_le_iff h0 hr hP hQ).2 (Finset.sum_le_sum fun y _ => ?_)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Prospect.best_nonneg _ _ _) ?_ h0.le)
      (Real.rpow_nonneg (hP.vol y).le _)
    exact ENNReal.toReal_mono ((hQ.iSup_le_one hr y).trans_lt ENNReal.one_lt_top).ne
      (iSup_meanDisc_le hr h y)
  · intro S T hS hT
    unfold prospectPower
    rw [prospectValue_andThen ζ r hS hT, Real.logb_mul (prospectValue_pos ζ hr hS).ne'
      (prospectValue_pos ζ hr hT).ne', mul_add]
  · refine ⟨fun x => 2 ^ (ζ * x), fun x y h => ?_, fun C _ γ S h1 h2 hS => ?_⟩
    · exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left h h0)
    · simp only [two_rpow_prospectPower h0 hr (Prospect.ok_lot h1 h2 hS),
        two_rpow_prospectPower h0 hr (hS _)]
      exact prospectValue_lot ζ r h1 hS
  · intro S T hS hT
    unfold prospectPower
    rw [prospectValue_coin, Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
      (prospectValue_pos ζ hr (hS.choice hT)).ne', Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
      one_div 2, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    field_simp
    ring

end GoalFree

end SafeAgents
