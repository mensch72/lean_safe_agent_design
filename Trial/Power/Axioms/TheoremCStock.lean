import Trial.Power.Axioms.TwoRatesPlanStatics
import Trial.Power.Axioms.TwoRatesContinuousLeastLossFinal
import Trial.Power.Axioms.TwoRatesContinuousLeastLossAudit
import Trial.Power.OwnReference.StockOwnBetaStatics

/-!
# Theorem C, stated once: how long a stock is held back

A *stock* consists of `R` options that are gone when they are used (`notes/two-rates.md`,
Section 6). Theorem C says which plan for a stock has the least loss. Its parts were spread over
many files. This file states it once in rounds and once in continuous time, and connects the two.

* **`roundBanD_neg_iff`**, **`roundFirstBanCrossing_eq_floor`**: the sign condition that decides
  how long nothing is used has a closed form. With `b = g a^θ`, in the notation of the note
  `b = γ_r γ_h^η`, nothing is used in the first `⌊ln((1 − ab)/(1 − a)) / ln(1/b)⌋` stays
  (`holdBack`).
* **`theoremC_rounds`**: for each number `K ≥ 1` of rounds exactly one plan has the least loss. It
  uses nothing before the stay `min ⌊holdBack⌋ (K − 1)`, something in each later stay, and after
  that stay the counts fall by the factor `k = g^(1/(θ+1))`.
* **`tendsto_mul_floor_holdBack`**: if the stays become short, this time tends to
  `T₀ = ln(1 + θ + ω_r/A)/(ω_r + θ A)` with `A = ζ ω_H` and `θ = η/ζ`, which is the time of the
  continuous model.
* **`theoremC_continuous`**: in continuous time, for a stock of any size `R > 0`, the plan that uses
  nothing before `T₀` and from then on the part `ω_r/(1 + θ) = ζ ω_r/(ζ + η)` of what is left per
  unit of time has the least loss.
* **`theoremC_bits`**: from then on people have `(1/ζ) log₂(1 + (ζ + η) ω_H/ω_r)` bits less than if
  they could use at once everything that is left.
* **`exists_two_stockOwnFixedPoint_discount`**: in the five-state model of `StockChain.lean` with
  the robot's own level as the reference, several behaviours can fit the soft rule, also for
  discount factors below one.
-/

namespace SafeAgents.TwoRates

open Filter Set MeasureTheory
open scoped Topology

/-! ### Rounds: how long nothing is used -/

/-- The sequence whose first negative term is the first date of use, in closed form.

* `ha0`: a stay lets a positive part of the options count.
* `s`: the date.

`D_s (1 − b) = b^(s+1) (1 − a b) − (1 − a)` with `b = g a^θ`. -/
theorem roundBanD_mul_one_sub {a g θ : ℝ} (ha0 : 0 < a) (s : ℕ) :
    roundBanD a g θ s * (1 - roundBanB a g θ) =
      roundBanB a g θ ^ (s + 1) * (1 - a * roundBanB a g θ) - (1 - a) := by
  have hab : g * a ^ (θ + 1) = a * roundBanB a g θ := by
    unfold roundBanB
    rw [Real.rpow_add ha0, Real.rpow_one]
    ring
  induction s with
  | zero =>
      rw [roundBanD_zero, hab]
      ring
  | succ s ih =>
      rw [roundBanD_succ]
      have h : (roundBanB a g θ * roundBanD a g θ s - (1 - a)) * (1 - roundBanB a g θ) =
          roundBanB a g θ * (roundBanD a g θ s * (1 - roundBanB a g θ)) -
            (1 - a) * (1 - roundBanB a g θ) := by ring
      rw [h, ih]
      ring

/-- **Something is used at the date `s` or before, in closed form.**

* `ha0`, `ha1`: a stay lets a part `a` of the options count, `0 < a < 1`.
* `hg0`, `hg1`: the discount factor of the robot for a stay, `0 < g < 1`.
* `hθ`: the exponent `θ = η/ζ` of the loss is positive.
* `s`: the date.

The deciding term is negative at `s` exactly if `b^(s+1) < (1 − a)/(1 − a b)`, `b = g a^θ`. -/
theorem roundBanD_neg_iff {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (s : ℕ) :
    roundBanD a g θ s < 0 ↔
      roundBanB a g θ ^ (s + 1) < (1 - a) / (1 - a * roundBanB a g θ) := by
  have hb0 := roundBanB_pos (θ := θ) ha0 hg0
  have hb1 := roundBanB_lt_one ha0 ha1 hg0 hg1 hθ
  have h1 : 0 < 1 - roundBanB a g θ := by linarith
  have h2 : 0 < 1 - a * roundBanB a g θ := by nlinarith
  have h3 := roundBanD_mul_one_sub (g := g) (θ := θ) ha0 s
  rw [lt_div_iff₀ h2]
  constructor
  · intro h
    have := mul_neg_of_neg_of_pos h h1
    linarith
  · intro h
    by_contra hc
    have := mul_nonneg (not_lt.mp hc) h1.le
    linarith

/-- **How long the least-loss plan of a stock uses nothing**, in stays and before rounding down:
`ln((1 − a b)/(1 − a)) / ln(1/b)` with `b = g a^θ`.

* `a`: the part of the options that counts after a stay.
* `g`: the discount factor of the robot for a stay.
* `θ`: the exponent of the loss, `η/ζ`. -/
noncomputable def holdBack (a g θ : ℝ) : ℝ :=
  Real.log ((1 - a * roundBanB a g θ) / (1 - a)) / -Real.log (roundBanB a g θ)

/-- The waiting time before rounding down is positive.

* `ha0`, `ha1`: `0 < a < 1`.
* `hg0`, `hg1`: `0 < g < 1`.
* `hθ`: `θ > 0`. -/
theorem holdBack_pos {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) : 0 < holdBack a g θ := by
  have hb0 := roundBanB_pos (θ := θ) ha0 hg0
  have hb1 := roundBanB_lt_one ha0 ha1 hg0 hg1 hθ
  have h1 : 0 < 1 - a := by linarith
  refine div_pos (Real.log_pos ?_) (by linarith [Real.log_neg hb0 hb1])
  rw [lt_div_iff₀ h1]
  nlinarith

/-- The deciding term in logarithms.

* `ha0`, `ha1`: `0 < a < 1`.
* `hg0`, `hg1`: `0 < g < 1`.
* `hθ`: `θ > 0`.
* `s`: the date.

It is negative at `s` exactly if the waiting time before rounding down is less than `s + 1`. -/
theorem roundBanD_neg_iff_holdBack {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (s : ℕ) :
    roundBanD a g θ s < 0 ↔ holdBack a g θ < s + 1 := by
  have hb0 := roundBanB_pos (θ := θ) ha0 hg0
  have hb1 := roundBanB_lt_one ha0 ha1 hg0 hg1 hθ
  have h1 : 0 < 1 - a := by linarith
  have h2 : 0 < 1 - a * roundBanB a g θ := by nlinarith
  have hl : 0 < -Real.log (roundBanB a g θ) := by linarith [Real.log_neg hb0 hb1]
  rw [roundBanD_neg_iff ha0 ha1 hg0 hg1 hθ, holdBack, div_lt_iff₀ hl,
    ← Real.log_lt_log_iff (pow_pos hb0 _) (div_pos h1 h2), Real.log_pow,
    Real.log_div h1.ne' h2.ne', Real.log_div h2.ne' h1.ne']
  push_cast
  constructor <;> intro h <;> linarith

/-- **The number of stays in which nothing is used**, if the play is long enough.

* `ha0`, `ha1`: `0 < a < 1`.
* `hg0`, `hg1`: `0 < g < 1`.
* `hθ`: `θ > 0`.

It is `⌊ln((1 − a b)/(1 − a)) / ln(1/b)⌋` with `b = g a^θ = γ_r γ_h^η`. -/
theorem roundFirstBanCrossing_eq_floor {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) :
    roundFirstBanCrossing a g θ = ⌊holdBack a g θ⌋₊ := by
  obtain ⟨hneg, hbefore⟩ := roundFirstBanCrossing_spec
    (exists_roundBanD_neg ha0 ha1 hg0 hg1 hθ)
  symm
  rw [Nat.floor_eq_iff (holdBack_pos ha0 ha1 hg0 hg1 hθ).le]
  refine ⟨?_, (roundBanD_neg_iff_holdBack ha0 ha1 hg0 hg1 hθ _).mp hneg⟩
  rcases Nat.eq_zero_or_pos (roundFirstBanCrossing a g θ) with h0 | h0
  · rw [h0]
    exact_mod_cast (holdBack_pos ha0 ha1 hg0 hg1 hθ).le
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have h := hbefore j (by omega)
    have h' : ¬ holdBack a g θ < (j : ℝ) + 1 := fun hc =>
      not_lt.mpr h ((roundBanD_neg_iff_holdBack ha0 ha1 hg0 hg1 hθ j).mpr hc)
    rw [hj]
    push_cast
    linarith [not_lt.mp h']

/-- **Theorem C in rounds.**

* `ha0`, `ha1`: a stay lets the part `a = γ_h^ζ` of the options count, `0 < a < 1`.
* `hg0`, `hg1`: the discount factor `g = γ_r` of the robot, `0 < g < 1`.
* `hθ`: the exponent `θ = η/ζ` of the loss is positive.
* `hR`: the stock `R` is positive.
* `hK`: there is at least one round.

There is a plan `V` for the stock with the least loss, and every plan with the least loss has the
same counts. It uses something at the date `t < K` exactly from the date
`min ⌊holdBack⌋ (K − 1)` on, and after this date the counts fall by the factor
`k = g^(1/(θ + 1))` per stay. -/
theorem theoremC_rounds {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    ∃ V : ℕ → ℝ, RoundPlan K a R V ∧
      (∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W) ∧
      (∀ W : ℕ → ℝ, RoundPlan K a R W →
        (∀ U : ℕ → ℝ, RoundPlan K a R U → roundLoss g θ K W ≤ roundLoss g θ K U) →
          ∀ t ≤ K, W t = V t) ∧
      (∀ t < K, 0 < roundUse a V t ↔ min ⌊holdBack a g θ⌋₊ (K - 1) ≤ t) ∧
      (∀ t, min ⌊holdBack a g θ⌋₊ (K - 1) < t → t + 1 < K →
        V (t + 1) = roundK g θ * V t) := by
  have hs : roundOptimalBan K a g θ = min ⌊holdBack a g θ⌋₊ (K - 1) := by
    rw [roundOptimalBan, roundFirstBanCrossing_eq_floor ha0 ha1 hg0 hg1 hθ]
  obtain ⟨hplan, hleast⟩ := roundBanCandV_optimalBan_leastLoss ha0 ha1 hg0 hg1 hθ hR hK
  refine ⟨_, hplan, hleast, ?_, ?_, ?_⟩
  · intro W hW hWl t ht
    exact (roundPlan_eq_roundBanCandV_optimalBan_of_leastLoss ha0 ha1 hg0 hg1 hθ hR hK
      hW hWl t ht).symm
  · intro t ht
    rw [← hs]
    exact roundUse_pos_iff_optimalBan_le_of_leastLoss ha0 ha1 hg0 hg1 hθ hR hK hplan hleast ht
  · intro t ht htK
    rw [← hs] at ht
    rw [roundBanCandV_of_tail a g θ R _ htK (by omega),
      roundBanCandV_of_tail a g θ R _ (by omega) ht,
      show t + 1 - roundOptimalBan K a g θ - 1 = (t - roundOptimalBan K a g θ - 1) + 1 by omega,
      pow_succ]
    ring

/-! ### Short stays -/

/-- A quotient of two exponential defects for short times.

* `hc'`: the lower rate is positive.

`(1 − e^(−c d))/(1 − e^(−c' d))` tends to `c/c'` as `d` falls to zero. -/
theorem tendsto_one_sub_exp_div {c c' : ℝ} (hc' : 0 < c') :
    Tendsto (fun d : ℝ => (1 - Real.exp (-(c * d))) / (1 - Real.exp (-(c' * d)))) (𝓝[>] 0)
      (𝓝 (c / c')) := by
  have key : ∀ e : ℝ, Tendsto (fun d : ℝ => d⁻¹ * (1 - Real.exp (-(e * d)))) (𝓝[>] 0) (𝓝 e) := by
    intro e
    have hd : HasDerivAt (fun d : ℝ => 1 - Real.exp (-(e * d))) e 0 := by
      have h1 : HasDerivAt (fun d : ℝ => -(e * d)) (-e) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-e)
      have h2 := (h1.exp).const_sub 1
      simpa using h2
    have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun x hx => ne_of_gt (mem_Ioi.mp hx)
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left (nhdsWithin_mono 0 hsub)
    simpa using h
  refine ((key c).div (key c') hc'.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd0 : d⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt hd)
  simp only [Pi.div_apply]
  exact mul_div_mul_left _ _ hd0

/-- The waiting time in real time, before rounding down, for short stays.

* `hA`: the rate `A = ζ ω_H` at which options fade is positive.
* `hωr`: the rate `ω_r` of the robot is positive.
* `hθ`: the exponent `θ = η/ζ` is positive.

With stays of the length `d`, so `a = e^(−A d)` and `g = e^(−ω_r d)`, the time `d · holdBack` tends
to `T₀ = ln(1 + θ + ω_r/A)/(ω_r + θ A)`. -/
theorem tendsto_mul_holdBack {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    Tendsto (fun d : ℝ => d * holdBack (Real.exp (-(A * d))) (Real.exp (-(ωr * d))) θ) (𝓝[>] 0)
      (𝓝 (ContinuousStock.ban A ωr θ)) := by
  have hB : 0 < ωr + θ * A := by positivity
  have hlim := tendsto_one_sub_exp_div (c := A + (ωr + θ * A)) hA
  have hpos : (A + (ωr + θ * A)) / A ≠ 0 := by positivity
  have hlog := ((Real.continuousAt_log hpos).tendsto.comp hlim).div_const (ωr + θ * A)
  have hval : Real.log ((A + (ωr + θ * A)) / A) / (ωr + θ * A) = ContinuousStock.ban A ωr θ := by
    unfold ContinuousStock.ban ContinuousStock.rateSum
    congr 2
    field_simp
    ring
  rw [hval] at hlog
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  have hd0 : (0 : ℝ) < d := hd
  have hb : roundBanB (Real.exp (-(A * d))) (Real.exp (-(ωr * d))) θ =
      Real.exp (-((ωr + θ * A) * d)) := by
    unfold roundBanB
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have hab : Real.exp (-(A * d)) * Real.exp (-((ωr + θ * A) * d)) =
      Real.exp (-((A + (ωr + θ * A)) * d)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [Function.comp_apply, holdBack, hb, hab, Real.log_exp, neg_neg]
  field_simp

/-- **The round model tends to the continuous one.**

* `hA`: the rate `A = ζ ω_H` at which options fade is positive.
* `hωr`: the rate `ω_r` of the robot is positive.
* `hθ`: the exponent `θ = η/ζ` is positive.

The time in which the least-loss plan uses nothing tends to `T₀` as the stays become short. -/
theorem tendsto_mul_floor_holdBack {A ωr θ : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) :
    Tendsto (fun d : ℝ =>
      d * (⌊holdBack (Real.exp (-(A * d))) (Real.exp (-(ωr * d))) θ⌋₊ : ℝ)) (𝓝[>] 0)
      (𝓝 (ContinuousStock.ban A ωr θ)) := by
  have hup := tendsto_mul_holdBack hA hωr hθ
  have hid : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlow := hup.sub hid
  rw [sub_zero] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have hd0 : (0 : ℝ) < d := hd
    have := Nat.lt_floor_add_one (holdBack (Real.exp (-(A * d))) (Real.exp (-(ωr * d))) θ)
    nlinarith
  · filter_upwards [self_mem_nhdsWithin] with d hd
    have hd0 : (0 : ℝ) < d := hd
    have ha1 : Real.exp (-(A * d)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hg1 : Real.exp (-(ωr * d)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have := Nat.floor_le (holdBack_pos (Real.exp_pos _) ha1 (Real.exp_pos _) hg1 hθ).le
    exact mul_le_mul_of_nonneg_left this hd0.le

/-! ### Continuous time -/

open ContinuousStock ContinuousOptimality

/-- What is left of the normalised plan from the time `t ≥ T₀` on.

* `hωr`: the rate `ω_r` of the robot is positive.
* `hθ`: the exponent `θ` is positive.
* `ht`: the time `t` is not before the first use.

The integral of the use after `t` is the count at `t` times `(A + c)/c`, `c = ω_r/(1 + θ)`. -/
theorem integral_Ioi_use_of_ban_le {A ωr θ t : ℝ} (hωr : 0 < ωr) (hθ : 0 < θ)
    (ht : ban A ωr θ ≤ t) :
    (∫ s in Ioi t, use A ωr θ s) =
      (A + tailRate ωr θ) / tailRate ωr θ * count A ωr θ t := by
  have hc : 0 < tailRate ωr θ := tailRate_pos hωr hθ
  have h1 : (∫ s in Ioi t, use A ωr θ s) =
      ∫ s in Ioi t, ((A + tailRate ωr θ) * Real.exp (tailRate ωr θ * ban A ωr θ)) *
        Real.exp (-tailRate ωr θ * s) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have hs' : ban A ωr θ ≤ s := ht.trans (le_of_lt hs)
    simp only
    rw [use_eq_of_ban_le hs', count_eq_after_exp hs']
    ring
  rw [h1, MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (by linarith),
    count_eq_after_exp ht]
  field_simp

/-- **The least-loss plan for a stock of the size `R` in continuous time**: the normalised plan of
`TwoRatesContinuousTheoremC.lean`, scaled so that it uses `R` in all.

* `A`: the rate `ζ ω_H` at which options fade.
* `ωr`: the rate of the robot.
* `θ`: the exponent `η/ζ` of the loss.
* `R`: the size of the stock.
* `t`: the time.

The value is the number of options that are used per unit of time at `t`. -/
noncomputable def stockPlan (A ωr θ R : ℝ) (t : ℝ) : ℝ :=
  R / totalUseIntegral A ωr θ * use A ωr θ t

/-- **Theorem C in continuous time**, for a stock of any size.

* `hA`: the rate `A = ζ ω_H` at which options fade is positive.
* `hωr`: the rate `ω_r` of the robot is positive.
* `hθ`: the exponent `θ = η/ζ` of the loss is positive.
* `hR`: the stock `R` is positive.

`stockPlan` is a plan that uses `R` in all. Before `T₀ = ban A ω_r θ` it uses nothing, and from then
on the part `ω_r/(1 + θ)` of what is left per unit of time. No other plan that uses at most `R`,
leaves people some options at all times and has a finite loss has a smaller loss. -/
theorem theoremC_continuous {A ωr θ R : ℝ} (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ)
    (hR : 0 < R) :
    IsPlan (stockPlan A ωr θ R) ∧ (∫ s in Ioi 0, stockPlan A ωr θ R s) = R ∧
      (∀ t < ban A ωr θ, stockPlan A ωr θ R t = 0) ∧
      (∀ t, ban A ωr θ ≤ t →
        stockPlan A ωr θ R t = ωr / (1 + θ) * ∫ s in Ioi t, stockPlan A ωr θ R s) ∧
      ∀ n : ℝ → ℝ, IsPlan n → (∫ s in Ioi 0, n s) ≤ R → (∀ t ∈ Ioi 0, 0 < value A n t) →
        IntegrableOn (lossIntegrand A ωr θ n) (Ioi 0) volume →
          loss A ωr θ (stockPlan A ωr θ R) ≤ loss A ωr θ n := by
  have hr : 0 < tailRate ωr θ := tailRate_pos hωr hθ
  have hU : 0 < totalUseIntegral A ωr θ := by
    unfold totalUseIntegral
    positivity
  have hc : 0 < R / totalUseIntegral A ωr θ := div_pos hR hU
  have huse := ContinuousLeastLoss.isPlan_use hA hωr hθ
  refine ⟨⟨fun t ht => mul_nonneg hc.le (huse.1 t ht), huse.2.const_mul _⟩, ?_, ?_, ?_, ?_⟩
  · unfold stockPlan
    rw [MeasureTheory.integral_const_mul,
      ContinuousLeastLoss.integral_use_eq_totalUseIntegral hA hωr hθ]
    field_simp
  · intro t ht
    rw [stockPlan, use_eq_zero_of_lt_ban ht, mul_zero]
  · intro t ht
    have h := integral_Ioi_use_of_ban_le (A := A) hωr hθ ht
    simp only [stockPlan]
    rw [MeasureTheory.integral_const_mul, h, use_eq_of_ban_le ht]
    have h1 : ωr / (1 + θ) = tailRate ωr θ := rfl
    rw [h1]
    field_simp
  · intro n hn htot hpos hint
    have hci : 0 ≤ (R / totalUseIntegral A ωr θ)⁻¹ := (inv_pos.mpr hc).le
    have hplan : IsPlan (fun s => (R / totalUseIntegral A ωr θ)⁻¹ * n s) :=
      ⟨fun t ht => mul_nonneg hci (hn.1 t ht), hn.2.const_mul _⟩
    have htot' : (∫ s in Ioi 0, (R / totalUseIntegral A ωr θ)⁻¹ * n s) ≤
        totalUseIntegral A ωr θ := by
      rw [MeasureTheory.integral_const_mul]
      calc (R / totalUseIntegral A ωr θ)⁻¹ * ∫ s in Ioi 0, n s
          ≤ (R / totalUseIntegral A ωr θ)⁻¹ * R := mul_le_mul_of_nonneg_left htot hci
        _ = totalUseIntegral A ωr θ := by field_simp
    have hpos' : ∀ t ∈ Ioi 0, 0 < value A (fun s => (R / totalUseIntegral A ωr θ)⁻¹ * n s) t := by
      intro t ht
      rw [value_const_mul]
      exact mul_pos (inv_pos.mpr hc) (hpos t ht)
    have hint' : IntegrableOn
        (lossIntegrand A ωr θ (fun s => (R / totalUseIntegral A ωr θ)⁻¹ * n s)) (Ioi 0) volume := by
      refine IntegrableOn.congr_fun
        (hint.const_mul ((R / totalUseIntegral A ωr θ)⁻¹ ^ (-θ))) ?_ measurableSet_Ioi
      intro t ht
      exact (ContinuousLeastLoss.Audit.lossIntegrand_const_mul hn hci ht).symm
    have h := ContinuousLeastLossFinal.loss_use_le_loss hA hωr hθ hplan htot' hpos' hint'
    rw [ContinuousLeastLoss.Audit.loss_const_mul hn hci] at h
    have h1 : loss A ωr θ (stockPlan A ωr θ R) =
        (R / totalUseIntegral A ωr θ) ^ (-θ) * loss A ωr θ (use A ωr θ) :=
      ContinuousLeastLoss.Audit.loss_const_mul huse hc.le
    have h2 : (R / totalUseIntegral A ωr θ) ^ (-θ) *
        (R / totalUseIntegral A ωr θ)⁻¹ ^ (-θ) = 1 := by
      rw [← Real.mul_rpow hc.le hci, mul_inv_cancel₀ hc.ne', Real.one_rpow]
    calc loss A ωr θ (stockPlan A ωr θ R)
        = (R / totalUseIntegral A ωr θ) ^ (-θ) * loss A ωr θ (use A ωr θ) := h1
      _ ≤ (R / totalUseIntegral A ωr θ) ^ (-θ) *
            ((R / totalUseIntegral A ωr θ)⁻¹ ^ (-θ) * loss A ωr θ n) :=
          mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hc.le _)
      _ = loss A ωr θ n := by rw [← mul_assoc, h2, one_mul]

/-- The time `T₀` in the rates of the metric.

* `hζ`: the exponent `ζ` is positive.

`T₀ = ln(1 + η/ζ + ω_r/(ζ ω_H))/(ω_r + η ω_H)`. -/
theorem ban_rates {ζ η ωH ωr : ℝ} (hζ : 0 < ζ) :
    ban (ζ * ωH) ωr (η / ζ) =
      Real.log (1 + η / ζ + ωr / (ζ * ωH)) / (ωr + η * ωH) := by
  unfold ban rateSum
  congr 1
  field_simp

/-- **The bits held back.**

* `hζ`, `hη`: the exponents of the metric are positive.
* `hωH`, `hωr`: both rates are positive.
* `hR`: the stock is positive.
* `ht`: the time `t` is not before the first use.

If people could use at once everything that is left at `t`, they would have
`(1/ζ) log₂(1 + (ζ + η) ω_H/ω_r)` bits more than under the least-loss plan. -/
theorem theoremC_bits {ζ η ωH ωr R t : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (hωH : 0 < ωH)
    (hωr : 0 < ωr) (hR : 0 < R) (ht : ban (ζ * ωH) ωr (η / ζ) ≤ t) :
    1 / ζ * Real.logb 2 (∫ s in Ioi t, stockPlan (ζ * ωH) ωr (η / ζ) R s) -
        1 / ζ * Real.logb 2 (value (ζ * ωH) (stockPlan (ζ * ωH) ωr (η / ζ) R) t) =
      1 / ζ * Real.logb 2 (1 + (ζ + η) * ωH / ωr) := by
  have hA : 0 < ζ * ωH := mul_pos hζ hωH
  have hθ : 0 < η / ζ := div_pos hη hζ
  have hr : 0 < tailRate ωr (η / ζ) := tailRate_pos hωr hθ
  have hU : 0 < totalUseIntegral (ζ * ωH) ωr (η / ζ) := by
    unfold totalUseIntegral
    positivity
  have hc : 0 < R / totalUseIntegral (ζ * ωH) ωr (η / ζ) := div_pos hR hU
  have hcount := count_pos (ζ * ωH) ωr (η / ζ) t
  have h1 : value (ζ * ωH) (stockPlan (ζ * ωH) ωr (η / ζ) R) t =
      R / totalUseIntegral (ζ * ωH) ωr (η / ζ) * count (ζ * ωH) ωr (η / ζ) t :=
    ContinuousLeastLoss.Audit.value_scaled_use hA hωr hθ _ t
  have hratio : (ζ * ωH + tailRate ωr (η / ζ)) / tailRate ωr (η / ζ) =
      1 + (ζ + η) * ωH / ωr := by
    unfold tailRate
    field_simp
    ring
  have h2 : (∫ s in Ioi t, stockPlan (ζ * ωH) ωr (η / ζ) R s) =
      (1 + (ζ + η) * ωH / ωr) * value (ζ * ωH) (stockPlan (ζ * ωH) ωr (η / ζ) R) t := by
    rw [h1]
    simp only [stockPlan]
    rw [MeasureTheory.integral_const_mul, integral_Ioi_use_of_ban_le hωr hθ ht, hratio]
    ring
  have h3 : 0 < 1 + (ζ + η) * ωH / ωr := by positivity
  have h4 : 0 < value (ζ * ωH) (stockPlan (ζ * ωH) ωr (η / ζ) R) t := by
    rw [h1]
    exact mul_pos hc hcount
  rw [h2, Real.logb_mul h3.ne' h4.ne']
  ring

/-! ### Several behaviours that fit the soft rule -/

section OwnLevel

open StockChain.OwnFixedPoint StockChain.OwnFixedPoint.BetaStatics

/-- **Several behaviours can fit the soft rule if the robot's own level is the reference**, also for
discount factors below one.

In the five-state model of `StockChain.lean` with `ζ = η = 1`, `γ_h = 4/5` and `γ_r = 19/20`, at
least two probabilities of holding the stock back satisfy the rule for all large `β`. -/
theorem exists_two_stockOwnFixedPoint_discount :
    ∃ B : ℝ, ∀ β ≥ B, ∃ x y : ℝ, x ≠ y ∧
      stockOwnFixedPoint (4 / 5) 1 (19 / 20) 1 β x ∧
      stockOwnFixedPoint (4 / 5) 1 (19 / 20) 1 β y := by
  have hS : (stockStartCount (4 / 5) 1) ^ (-(1 / 1 : ℝ)) = 5 / 9 := by
    unfold stockStartCount
    rw [Real.rpow_one, show (-(1 / 1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have h2 : (2 : ℝ) ^ (-(1 / 1 : ℝ)) = 1 / 2 := by
    rw [show (-(1 / 1 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  refine exists_two_stockOwnFixedPoint_of_ref_half_le_of_ref_one_gt (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_
  · unfold stockOwnRef stockUseAfter
    refine neg_le_neg (Real.logb_le_logb_of_le (by norm_num) ?_ ?_)
    · unfold stockUseTailLoss
      norm_num
    · unfold stockOwnLoss stockHoldLoss stockUseLoss stockHoldTailLoss stockUseTailLoss
      rw [hS, h2]
      norm_num
  · unfold stockOwnRef stockUseAfter
    refine neg_lt_neg (Real.logb_lt_logb (by norm_num) ?_ ?_)
    · unfold stockOwnLoss stockHoldLoss stockUseLoss stockHoldTailLoss stockUseTailLoss
      rw [hS, h2]
      norm_num
    · unfold stockOwnLoss stockHoldLoss stockUseLoss stockHoldTailLoss stockUseTailLoss
      rw [hS, h2]
      norm_num

end OwnLevel

end SafeAgents.TwoRates
