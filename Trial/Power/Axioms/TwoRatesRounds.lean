import Trial.Power.Axioms.TwoRatesChoices

/-!
# Two rates: Theorem C in rounds — the exchange condition

`notes/two-rates.md`, Section 6 (the rounds version of Theorem C). A stock is used over `K`
rounds; we describe a plan by its counts `V_t` at the dates `t = 0, …, K`, with
`V_t = n_t + a V_(t+1)`, `V_K = 0`, where `n_t = V_t − a V_(t+1)` is what is used at date `t`.
So `a V_(t+1) ≤ V_t` and the total use `∑_{t < K} (V_t − a V_(t+1))` is at most the stock `R`.

**The least-loss plan is a comparison object of the metric, not a rule for the robot.**
`RoundPlan` encodes the possible time profiles of a stock and `roundLoss` the loss the candidate
metric assigns to a profile. A plan with least loss is the counterfactual benchmark of Theorem C
(what the metric itself rewards); no definition or theorem here prescribes a robot policy. The
project's rules decide step by step and do not optimize.

* **`roundLoss`**: the loss of a plan, `∑_{t < K} g^t V_t^(−θ)`.
* **`RoundPlan`**: `V_t > 0` for `t < K`, `V_K = 0`, `a V_(t+1) ≤ V_t`, and total use at most `R`.
* **`shiftUse`**: shifting use by `δ` from date `t + 1` to date `t` (negative `δ`: the other way).
* **`roundTotalUse_shiftUse`**: shifting use between two neighbouring dates leaves the total use
  unchanged. **`roundPlan_shiftUse_pos`**, **`roundPlan_shiftUse_neg`**: a small shift in either
  direction keeps a plan a plan. **`pow_mul_le_of_roundPlan`**: in a plan, `a^(t − j) V_t ≤ V_j`.
* **`roundBracket`**: the exchange bracket `B_t = g^(t+1) V_(t+1)^(−θ−1) −
  (1 − a) ∑_{j ≤ t} g^j a^(t−j) V_j^(−θ−1)`.
* **`roundLoss_shiftUse_ge`**, **`roundLoss_shiftUse_le`** (`δ > 0`),
  **`roundLoss_shiftUse_neg_le`** (`δ = −ε < 0`): the loss changes between `θ δ B_t` at the old and
  at the shifted counts. **`tendsto_roundBracket_shiftUse`**: `B_t` is continuous in `δ` at `0`.
* **`roundExchange_nonneg`**, **`roundExchange_nonpos`**: in a plan that no other plan beats, if
  something is used at date `t + 1`, then `B_t ≥ 0`; if something is used at date `t`, then
  `B_t ≤ 0`. So `B_t = 0` where something is used at both dates.
* **`roundBan_first`**: in a least-loss plan that uses nothing at the first date (`V_0 = a V_1`) but
  something at the second, `1 ≤ a + g a^(θ + 1)`, that is `γ_h^ζ + γ_r γ_h^(ζ + η) ≥ 1`.
* **`roundGeom_of_exchange`**: if a least-loss plan uses something at the three dates `t − 1`, `t`,
  `t + 1`, then `V_(t+1) = k V_t` with `k = g^(1/(θ + 1))`. **`roundFirstRatio`**: at the first
  date, if something is used there and at date `1`, `V_1 = (g/(1 − a))^(1/(θ + 1)) V_0`.
* **`roundGeom_tail`**: if a least-loss plan uses something at every date `s, …, K − 1`, then
  `V_j = k^(j − (s + 1)) V_(s + 1)` for `s + 1 ≤ j < K`, and **`roundStock_tail_geom`** gives the
  use from date `s + 1` on. **`roundShare_tendsto`**: the factor `((1 − a k) geomSum k M + k^M)⁻¹`
  tends to the share `(1 − k)/(1 − a k)` as `M → ∞`.
* **`roundBan_first_gamma`**, **`roundGeom_of_exchange_gamma`**: the ban and the geometric counts
  in the discount factors of the note, `γ_h^ζ + γ_r γ_h^(ζ + η) ≥ 1` and
  `V_(t+1) = γ_r^(ζ/(ζ + η)) V_t` (with `gammaH_pow_exponent`, `gammaR_pow_exponent`).
* **`roundK`**, **`roundC0`**, **`roundD`**, **`roundCandV`**: the explicit candidate least-loss plan
  when there is no ban at the start (`a + g a^(θ + 1) < 1`): `V_0 = C`,
  `V_t = c0 C k^(t − 1)` for `1 ≤ t < K`, with `k = g^(1/(θ+1))`,
  `c0 = (g/(1 − a))^(1/(θ+1))` and `C = R/(1 + (1 − a) c0 geomSum k (K − 1))`.
* **`roundCandV_leastLoss`**, **`exists_leastLossRoundPlan_of_noBan`**: in that case the candidate is a
  plan (`roundCandV_step`, `roundCandV_totalUse`) and no plan has a smaller loss, by the tangent
  inequality `rpow_neg_tangent` and the weights `roundCandV_lambda`. **`roundCandV_use_pos`**:
  every date uses something; **`roundCandV_stock_tail`**: the stock left from date `1` is
  `V_1 ((1 − a k) geomSum k (K − 2) + k^(K − 2))`; **`roundCandV_share_tendsto`**: the share of
  the least-loss plan at date `1` tends to `(1 − k)/(1 − a k)` as the horizon grows;
  **`roundCandV_leastLoss_one`**: in one round the candidate is least-loss without any ban condition.
* **`roundBanV2`**, **`roundBanV2_leastLoss_iff`**: in two rounds the plan `V_0 = a R`, `V_1 = R` that
  uses nothing at the first date is least-loss exactly if `1 ≤ a + g a^(θ + 1)` (that is
  `γ_h^ζ + γ_r γ_h^(ζ+η) ≥ 1`).
-/

namespace SafeAgents

namespace TwoRates

open Finset Filter

/-- **The loss of a plan `V` over `K` rounds**: `∑_{t < K} g^t V_t^(−θ)`. -/
noncomputable def roundLoss (g θ : ℝ) (K : ℕ) (V : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range K, g ^ t * V t ^ (-θ)

/-- **A plan for a stock over `K` rounds**: `V_t > 0` for `t < K`, `V_K = 0`,
`a V_(t+1) ≤ V_t` for `t < K` (nothing used is negative) and total use at most `R`. -/
def RoundPlan (K : ℕ) (a R : ℝ) (V : ℕ → ℝ) : Prop :=
  V K = 0 ∧ (∀ t < K, 0 < V t) ∧ (∀ t < K, a * V (t + 1) ≤ V t) ∧
    (∑ t ∈ Finset.range K, (V t - a * V (t + 1))) ≤ R

/-- **Shifting use by `δ` from date `t + 1` to date `t`**: the counts of the plan that uses `δ`
more at date `t` and `δ` less at date `t + 1` (a negative `δ` shifts the other way). -/
noncomputable def shiftUse (a : ℝ) (t : ℕ) (δ : ℝ) (V : ℕ → ℝ) : ℕ → ℝ :=
  fun j => if j ≤ t then V j + δ * a ^ (t - j) * (1 - a)
           else if j = t + 1 then V (t + 1) - δ else V j

theorem shiftUse_of_le {a : ℝ} {t : ℕ} {δ : ℝ} {V : ℕ → ℝ} {j : ℕ} (hj : j ≤ t) :
    shiftUse a t δ V j = V j + δ * a ^ (t - j) * (1 - a) := by
  simp [shiftUse, hj]

theorem shiftUse_of_gt {a : ℝ} {t : ℕ} {δ : ℝ} {V : ℕ → ℝ} {j : ℕ} (hj : t < j) :
    shiftUse a t δ V j = if j = t + 1 then V (t + 1) - δ else V j := by
  simp [shiftUse, Nat.not_le.mpr hj]

/-- **The total use of a plan**, `∑_{t < K} (V_t − a V_(t+1))`. -/
noncomputable def roundTotalUse (a : ℝ) (K : ℕ) (V : ℕ → ℝ) : ℝ :=
  ∑ t ∈ Finset.range K, (V t - a * V (t + 1))

/-- **Shifting use between two neighbouring dates does not change the total use**. -/
theorem roundTotalUse_shiftUse {a : ℝ} {t : ℕ} {δ : ℝ} {V : ℕ → ℝ} {K : ℕ}
    (ht : t + 1 < K) :
    roundTotalUse a K (shiftUse a t δ V) = roundTotalUse a K V := by
  unfold roundTotalUse
  have hdiff : ∀ j ∈ Finset.range K,
      (shiftUse a t δ V j - a * shiftUse a t δ V (j + 1)) - (V j - a * V (j + 1)) =
        (if j = t then δ else 0) + (if j = t + 1 then -δ else 0) := by
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    by_cases h1 : j < t
    · have hdle : j ≤ t := by omega
      have hdle1 : j + 1 ≤ t := by omega
      have h1' : j ≠ t := by omega
      have h2' : j ≠ t + 1 := by omega
      rw [shiftUse_of_le hdle, shiftUse_of_le hdle1]
      rw [show t - j = (t - (j + 1)) + 1 by omega, pow_succ']
      simp only [h1', h2', ite_false, add_zero]
      ring
    · by_cases h2 : j = t
      · subst h2
        rw [shiftUse_of_le (le_refl j), shiftUse_of_gt (by omega : j < j + 1)]
        simp
        ring
      · by_cases h3 : j = t + 1
        · subst h3
          rw [shiftUse_of_gt (by omega : t < t + 1), shiftUse_of_gt (by omega : t < t + 2)]
          simp
        · have hgt : t < j := by omega
          have h4 : j + 1 ≠ t + 1 := by omega
          rw [shiftUse_of_gt hgt, shiftUse_of_gt (by omega : t < j + 1)]
          simp [h2, h3]
  have hsum : (∑ j ∈ Finset.range K,
      ((if j = t then δ else 0) + (if j = t + 1 then -δ else 0))) = 0 := by
    rw [Finset.sum_add_distrib]
    have h1 : t ∈ Finset.range K := Finset.mem_range.2 (by omega)
    have h2 : t + 1 ∈ Finset.range K := Finset.mem_range.2 ht
    rw [Finset.sum_ite_eq_of_mem' _ _ (fun _ => δ) h1,
      Finset.sum_ite_eq_of_mem' _ _ (fun _ => -δ) h2]
    ring
  have hstep : (∑ j ∈ Finset.range K,
      ((shiftUse a t δ V j - a * shiftUse a t δ V (j + 1)) - (V j - a * V (j + 1)))) = 0 := by
    rw [Finset.sum_congr rfl hdiff]
    exact hsum
  have hstep' : (∑ j ∈ Finset.range K, (shiftUse a t δ V j - a * shiftUse a t δ V (j + 1))) -
      ∑ j ∈ Finset.range K, (V j - a * V (j + 1)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact hstep
  exact sub_eq_zero.mp hstep'

/-- **A small shift keeps a plan a plan**: if `0 < δ` is below what is used at date `t + 1`,
shifting `δ` from date `t + 1` to date `t` keeps every constraint of a plan. -/
theorem roundPlan_shiftUse_pos {K : ℕ} {a R : ℝ} {V : ℕ → ℝ} (hV : RoundPlan K a R V)
    (ha0 : 0 < a) (ha1 : a < 1) {t : ℕ} (ht : t + 1 < K) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : δ < V (t + 1) - a * V (t + 2)) :
    RoundPlan K a R (shiftUse a t δ V) := by
  have hKt : t < K := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- terminal
    rw [shiftUse_of_gt (by omega : t < K), ite_eq_right (by omega : K ≠ t + 1), hV.1]
  · -- positivity
    intro j hj
    by_cases hjt : j ≤ t
    · rw [shiftUse_of_le hjt]
      have h1 : 0 < V j := hV.2.1 j hj
      have h2 : 0 < δ * a ^ (t - j) * (1 - a) := by
        have haa : 0 < a ^ (t - j) := pow_pos ha0 (t - j)
        have hab : 0 < 1 - a := by linarith
        positivity
      linarith
    · by_cases hje : j = t + 1
      · subst hje
        rw [shiftUse_of_gt (by omega : t < t + 1), ite_eq_left rfl]
        have hnonneg : 0 ≤ V (t + 2) := by
          rcases lt_or_eq_of_le (show t + 2 ≤ K by omega) with h | h
          · exact (hV.2.1 _ h).le
          · rw [h, hV.1]
        have hprod : 0 ≤ a * V (t + 2) := mul_nonneg ha0.le hnonneg
        linarith
      · rw [shiftUse_of_gt (by omega : t < j), ite_eq_right hje]
        exact hV.2.1 j hj
  · -- step
    intro j hj
    by_cases hjt : j < t
    · have hjd : j ≤ t := by omega
      have hjd1 : j + 1 ≤ t := by omega
      rw [shiftUse_of_le hjd, shiftUse_of_le hjd1]
      rw [show t - j = (t - (j + 1)) + 1 by omega, pow_succ']
      have h := hV.2.2.1 j hj
      have hexpand : a * (V (j + 1) + δ * a ^ (t - (j + 1)) * (1 - a)) =
          a * V (j + 1) + δ * (a * a ^ (t - (j + 1))) * (1 - a) := by ring
      rw [hexpand]
      linarith
    · by_cases h2 : j = t
      · subst h2
        rw [shiftUse_of_le (le_refl j), shiftUse_of_gt (by omega : j < j + 1), ite_eq_left rfl]
        simp only [Nat.sub_self, pow_zero, mul_one]
        have h := hV.2.2.1 j hj
        linarith
      · by_cases h3 : j = t + 1
        · subst h3
          have hgt2 : t < t + 2 := by omega
          rw [shiftUse_of_gt (by omega : t < t + 1), shiftUse_of_gt hgt2,
            ite_eq_left rfl, ite_eq_right (by omega : t + 2 ≠ t + 1)]
          linarith
        · have hgt : t < j := by omega
          have hgt1 : t < j + 1 := by omega
          rw [shiftUse_of_gt hgt, shiftUse_of_gt hgt1, ite_eq_right h3,
            ite_eq_right (by omega : j + 1 ≠ t + 1)]
          exact hV.2.2.1 j hj
  · -- budget
    change roundTotalUse a K (shiftUse a t δ V) ≤ R
    rw [roundTotalUse_shiftUse ht]
    exact hV.2.2.2


/-! ### Pointwise bounds for the change of `t^(−θ)` -/

/-- For `x > 0` and `c > 0`, `(x + c)^(−θ) − x^(−θ) ≥ −θ x^(−θ−1) c`. -/
theorem rpow_add_neg_sub_ge {θ x c : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hc : 0 < c) :
    -θ * x ^ (-(θ + 1)) * c ≤ (x + c) ^ (-θ) - x ^ (-θ) := by
  have h := (rpow_neg_sub_bounds_pt (θ := θ) (x := x) (y := x + c) hθ hx (by linarith)).2
  rw [add_sub_cancel_left] at h
  linarith

/-- For `x > 0` and `c > 0`, `(x + c)^(−θ) − x^(−θ) ≤ −θ (x + c)^(−θ−1) c`. -/
theorem rpow_add_neg_sub_le {θ x c : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hc : 0 < c) :
    (x + c) ^ (-θ) - x ^ (-θ) ≤ -θ * (x + c) ^ (-(θ + 1)) * c := by
  have h := (rpow_neg_sub_bounds_pt (θ := θ) (x := x) (y := x + c) hθ hx (by linarith)).1
  rw [add_sub_cancel_left] at h
  linarith

/-- For `0 < δ < x`, `(x − δ)^(−θ) − x^(−θ) ≥ θ x^(−θ−1) δ`. -/
theorem rpow_sub_neg_sub_ge {θ x δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδx : δ < x) :
    θ * x ^ (-(θ + 1)) * δ ≤ (x - δ) ^ (-θ) - x ^ (-θ) := by
  have hx : 0 < x := by linarith
  have h := (rpow_neg_sub_bounds_pt (θ := θ) (x := x - δ) (y := x) hθ
    (by linarith) (by linarith)).1
  rwa [show x - (x - δ) = δ by ring] at h

/-- For `0 < δ < x`, `(x − δ)^(−θ) − x^(−θ) ≤ θ (x − δ)^(−θ−1) δ`. -/
theorem rpow_sub_neg_sub_le {θ x δ : ℝ} (hθ : 0 < θ) (hδ : 0 < δ) (hδx : δ < x) :
    (x - δ) ^ (-θ) - x ^ (-θ) ≤ θ * (x - δ) ^ (-(θ + 1)) * δ := by
  have hx : 0 < x := by linarith
  have h := (rpow_neg_sub_bounds_pt (θ := θ) (x := x - δ) (y := x) hθ
    (by linarith) (by linarith)).2
  rwa [show x - (x - δ) = δ by ring] at h

/-! ### The exchange bracket and the change of the loss -/

/-- **The exchange bracket at date `t`**:
`B_t = g^(t+1) V_(t+1)^(−θ−1) − (1 − a) ∑_{j ≤ t} g^j a^(t−j) V_j^(−θ−1)`. -/
noncomputable def roundBracket (a g θ : ℝ) (t : ℕ) (V : ℕ → ℝ) : ℝ :=
  g ^ (t + 1) * V (t + 1) ^ (-(θ + 1)) -
    (1 - a) * ∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * V j ^ (-(θ + 1))

/-- **The change of the loss under a shift is at least `θ δ B_t`** (`δ > 0`): shifting `δ` use
from date `t + 1` to date `t` raises the loss by at least `θ δ B_t` (so if `B_t ≥ 0`, the shift
does not lower the loss). -/
theorem roundLoss_shiftUse_ge {K t : ℕ} {a g θ δ : ℝ} {V : ℕ → ℝ}
    (hθ : 0 < θ) (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (ht : t + 1 < K)
    (hδ0 : 0 < δ) (hδV : δ < V (t + 1))
    (hVpos : ∀ j ≤ t + 1, 0 < V j) :
    θ * δ * roundBracket a g θ t V ≤
      roundLoss g θ K (shiftUse a t δ V) - roundLoss g θ K V := by
  set W := shiftUse a t δ V with hW
  set f : ℕ → ℝ := fun j => g ^ j * (W j ^ (-θ) - V j ^ (-θ)) with hf
  have hdiff : roundLoss g θ K W - roundLoss g θ K V = ∑ j ∈ Finset.range K, f j := by
    unfold roundLoss
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf]
    ring
  rw [hdiff]
  -- split the range at `t + 2`
  have hK : K = (t + 2) + (K - (t + 2)) := by omega
  rw [hK, Finset.sum_range_add]
  have htail : ∑ j ∈ Finset.range (K - (t + 2)), f (t + 2 + j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hgt : t < t + 2 + j := by omega
    have hne : t + 2 + j ≠ t + 1 := by omega
    simp only [hf, hW, shiftUse_of_gt hgt, ite_eq_right hne, sub_self, mul_zero]
  rw [htail, add_zero]
  rw [Finset.sum_range_succ (f := f) (n := t + 1)]
  -- lower bound for the terms `j ≤ t`
  have hlow : -(1 - a) * θ * δ *
      (∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * V j ^ (-(θ + 1))) ≤
      ∑ j ∈ Finset.range (t + 1), f j := by
    have hterm : ∀ j ∈ Finset.range (t + 1),
        -(1 - a) * θ * δ * (g ^ j * a ^ (t - j) * V j ^ (-(θ + 1))) ≤ f j := by
      intro j hj
      have hjt : j ≤ t := by
        have := Finset.mem_range.mp hj; omega
      have hc : 0 < δ * a ^ (t - j) * (1 - a) := by
        have haa : 0 < a ^ (t - j) := pow_pos ha0 (t - j)
        have h1a : 0 < 1 - a := by linarith
        positivity
      have hWj : W j = V j + δ * a ^ (t - j) * (1 - a) := shiftUse_of_le hjt
      have hpos : 0 < V j := hVpos j (by omega)
      have hb := rpow_add_neg_sub_ge (θ := θ) (x := V j) (c := δ * a ^ (t - j) * (1 - a))
        hθ hpos hc
      have hmul := mul_le_mul_of_nonneg_left hb (pow_nonneg hg0.le j)
      calc -(1 - a) * θ * δ * (g ^ j * a ^ (t - j) * V j ^ (-(θ + 1)))
          = g ^ j * (-θ * V j ^ (-(θ + 1)) * (δ * a ^ (t - j) * (1 - a))) := by ring
        _ ≤ g ^ j * (W j ^ (-θ) - V j ^ (-θ)) := by
              rw [hWj]; exact hmul
        _ = f j := rfl
    calc -(1 - a) * θ * δ *
          (∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * V j ^ (-(θ + 1)))
        = ∑ j ∈ Finset.range (t + 1),
            (-(1 - a) * θ * δ * (g ^ j * a ^ (t - j) * V j ^ (-(θ + 1)))) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ j ∈ Finset.range (t + 1), f j := Finset.sum_le_sum hterm
  -- the term `t + 1`
  have hup : θ * δ * (g ^ (t + 1) * V (t + 1) ^ (-(θ + 1))) ≤ f (t + 1) := by
    have hgt : t < t + 1 := by omega
    have hWt : W (t + 1) = V (t + 1) - δ := by
      rw [hW, shiftUse_of_gt hgt, ite_eq_left rfl]
    have hpos : 0 < V (t + 1) := hVpos (t + 1) le_rfl
    have hb := rpow_sub_neg_sub_ge (θ := θ) (x := V (t + 1)) (δ := δ) hθ hδ0 hδV
    have hmul := mul_le_mul_of_nonneg_left hb (pow_nonneg hg0.le (t + 1))
    calc θ * δ * (g ^ (t + 1) * V (t + 1) ^ (-(θ + 1)))
        = g ^ (t + 1) * (θ * V (t + 1) ^ (-(θ + 1)) * δ) := by ring
      _ ≤ g ^ (t + 1) * (W (t + 1) ^ (-θ) - V (t + 1) ^ (-θ)) := by
            rw [hWt]; exact hmul
      _ = f (t + 1) := rfl
  have hsum_low := hlow
  have hsum_tail := hup
  unfold roundBracket
  -- combine
  have hcombine : θ * δ * (g ^ (t + 1) * V (t + 1) ^ (-(θ + 1)) -
      (1 - a) * ∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * V j ^ (-(θ + 1))) =
      θ * δ * (g ^ (t + 1) * V (t + 1) ^ (-(θ + 1))) +
      (-(1 - a) * θ * δ *
        ∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * V j ^ (-(θ + 1))) := by ring
  rw [hcombine]
  linarith

/-- **The change of the loss under a shift is at most `θ δ B_t` at the shifted counts**
(`δ > 0`). -/
theorem roundLoss_shiftUse_le {K t : ℕ} {a g θ δ : ℝ} {V : ℕ → ℝ}
    (hθ : 0 < θ) (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (ht : t + 1 < K)
    (hδ0 : 0 < δ) (hδV : δ < V (t + 1))
    (hVpos : ∀ j ≤ t + 1, 0 < V j) :
    roundLoss g θ K (shiftUse a t δ V) - roundLoss g θ K V ≤
      θ * δ * roundBracket a g θ t (shiftUse a t δ V) := by
  set W := shiftUse a t δ V with hW
  set f : ℕ → ℝ := fun j => g ^ j * (W j ^ (-θ) - V j ^ (-θ)) with hf
  have hdiff : roundLoss g θ K W - roundLoss g θ K V = ∑ j ∈ Finset.range K, f j := by
    unfold roundLoss
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf]
    ring
  rw [hdiff]
  have hK : K = (t + 2) + (K - (t + 2)) := by omega
  rw [hK, Finset.sum_range_add]
  have htail : ∑ j ∈ Finset.range (K - (t + 2)), f (t + 2 + j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hgt : t < t + 2 + j := by omega
    have hne : t + 2 + j ≠ t + 1 := by omega
    simp only [hf, hW, shiftUse_of_gt hgt, ite_eq_right hne, sub_self, mul_zero]
  rw [htail, add_zero]
  rw [Finset.sum_range_succ (f := f) (n := t + 1)]
  -- upper bound for the terms `j ≤ t`
  have hup : ∑ j ∈ Finset.range (t + 1), f j ≤
      -(1 - a) * θ * δ *
        (∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * W j ^ (-(θ + 1))) := by
    have hterm : ∀ j ∈ Finset.range (t + 1),
        f j ≤ -(1 - a) * θ * δ * (g ^ j * a ^ (t - j) * W j ^ (-(θ + 1))) := by
      intro j hj
      have hjt : j ≤ t := by
        have := Finset.mem_range.mp hj; omega
      have hc : 0 < δ * a ^ (t - j) * (1 - a) := by
        have haa : 0 < a ^ (t - j) := pow_pos ha0 (t - j)
        have h1a : 0 < 1 - a := by linarith
        positivity
      have hWj : W j = V j + δ * a ^ (t - j) * (1 - a) := shiftUse_of_le hjt
      have hpos : 0 < V j := hVpos j (by omega)
      have hb := rpow_add_neg_sub_le (θ := θ) (x := V j) (c := δ * a ^ (t - j) * (1 - a))
        hθ hpos hc
      have hmul := mul_le_mul_of_nonneg_left hb (pow_nonneg hg0.le j)
      calc f j = g ^ j * (W j ^ (-θ) - V j ^ (-θ)) := rfl
        _ ≤ g ^ j * (-θ * (V j + δ * a ^ (t - j) * (1 - a)) ^ (-(θ + 1)) *
              (δ * a ^ (t - j) * (1 - a))) := by
            rw [hWj]; exact hmul
        _ = -(1 - a) * θ * δ * (g ^ j * a ^ (t - j) * W j ^ (-(θ + 1))) := by
            rw [hWj]; ring
    calc ∑ j ∈ Finset.range (t + 1), f j
        ≤ ∑ j ∈ Finset.range (t + 1),
            (-(1 - a) * θ * δ * (g ^ j * a ^ (t - j) * W j ^ (-(θ + 1)))) :=
          Finset.sum_le_sum hterm
      _ = -(1 - a) * θ * δ *
            (∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * W j ^ (-(θ + 1))) := by
          rw [Finset.mul_sum]
  -- the term `t + 1`
  have hlow : f (t + 1) ≤ θ * δ * (g ^ (t + 1) * W (t + 1) ^ (-(θ + 1))) := by
    have hgt : t < t + 1 := by omega
    have hWt : W (t + 1) = V (t + 1) - δ := by
      rw [hW, shiftUse_of_gt hgt, ite_eq_left rfl]
    have hpos : 0 < V (t + 1) := hVpos (t + 1) le_rfl
    have hposW : 0 < W (t + 1) := by rw [hWt]; linarith
    have hb := rpow_sub_neg_sub_le (θ := θ) (x := V (t + 1)) (δ := δ) hθ hδ0 hδV
    have hmul := mul_le_mul_of_nonneg_left hb (pow_nonneg hg0.le (t + 1))
    calc f (t + 1) = g ^ (t + 1) * (W (t + 1) ^ (-θ) - V (t + 1) ^ (-θ)) := rfl
      _ ≤ g ^ (t + 1) * (θ * (V (t + 1) - δ) ^ (-(θ + 1)) * δ) := by
            rw [hWt] at hposW ⊢
            exact hmul
      _ = θ * δ * (g ^ (t + 1) * W (t + 1) ^ (-(θ + 1))) := by
            rw [hWt]; ring
  unfold roundBracket
  have hcombine : θ * δ * (g ^ (t + 1) * W (t + 1) ^ (-(θ + 1)) -
      (1 - a) * ∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * W j ^ (-(θ + 1))) =
      θ * δ * (g ^ (t + 1) * W (t + 1) ^ (-(θ + 1))) +
      (-(1 - a) * θ * δ *
        ∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * W j ^ (-(θ + 1))) := by ring
  rw [hcombine]
  linarith


/-- **A lower bound for an earlier count of a plan**: for `j ≤ t < K`,
`a^(t − j) V_t ≤ V_j`. (With `a < 1` this does not say that the counts fall with `t`: a choice
can raise them.) -/
theorem pow_mul_le_of_roundPlan {K : ℕ} {a R : ℝ} {V : ℕ → ℝ} (hV : RoundPlan K a R V)
    (ha0 : 0 ≤ a) {j t : ℕ} (hjt : j ≤ t) (ht : t < K) :
    a ^ (t - j) * V t ≤ V j := by
  induction t, hjt using Nat.le_induction with
  | base => simp
  | succ t hjt ih =>
      have hstep : a * V (t + 1) ≤ V t := hV.2.2.1 t (by omega)
      have hpow : a ^ (t + 1 - j) * V (t + 1) = a ^ (t - j) * (a * V (t + 1)) := by
        rw [show t + 1 - j = (t - j) + 1 by omega, pow_succ']
        ring
      rw [hpow]
      calc a ^ (t - j) * (a * V (t + 1)) ≤ a ^ (t - j) * V t :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg ha0 _)
        _ ≤ V j := ih (by omega)

/-- **A small backward shift keeps a plan a plan**: if `0 < ε` is below what is used at date `t`,
shifting `ε` from date `t` to date `t + 1` keeps every constraint of a plan. -/
theorem roundPlan_shiftUse_neg {K : ℕ} {a R : ℝ} {V : ℕ → ℝ} (hV : RoundPlan K a R V)
    (ha0 : 0 < a) (ha1 : a < 1) {t : ℕ} (ht : t + 1 < K) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < V t - a * V (t + 1)) :
    RoundPlan K a R (shiftUse a t (-ε) V) := by
  have hKt : t < K := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [shiftUse_of_gt (by omega : t < K), ite_eq_right (by omega : K ≠ t + 1), hV.1]
  · intro j hj
    by_cases hjt : j ≤ t
    · rw [shiftUse_of_le hjt]
      have hchain := pow_mul_le_of_roundPlan hV ha0.le hjt hKt
      have hapos : 0 < a ^ (t - j) := pow_pos ha0 (t - j)
      have h1a : 0 < 1 - a := by linarith
      have hVt1 : 0 ≤ V (t + 1) := (hV.2.1 (t + 1) (by omega)).le
      -- ε a^(t−j)(1−a) < a^(t−j) V t ≤ V j
      have hlt : ε * a ^ (t - j) * (1 - a) < a ^ (t - j) * V t := by
        have h1 : (1 - a) < 1 := by linarith
        have h2 : ε * (1 - a) < V t := by
          have h3 : 0 ≤ a * V (t + 1) := mul_nonneg ha0.le hVt1
          nlinarith
        calc ε * a ^ (t - j) * (1 - a) = (ε * (1 - a)) * a ^ (t - j) := by ring
          _ < V t * a ^ (t - j) := mul_lt_mul_of_pos_right h2 hapos
          _ = a ^ (t - j) * V t := by ring
      linarith [hchain]
    · by_cases hje : j = t + 1
      · subst hje
        rw [shiftUse_of_gt (by omega : t < t + 1), ite_eq_left rfl]
        have := hV.2.1 (t + 1) hj
        linarith
      · rw [shiftUse_of_gt (by omega : t < j), ite_eq_right hje]
        exact hV.2.1 j hj
  · intro j hj
    by_cases hjt : j < t
    · have hjd : j ≤ t := by omega
      have hjd1 : j + 1 ≤ t := by omega
      rw [shiftUse_of_le hjd, shiftUse_of_le hjd1]
      rw [show t - j = (t - (j + 1)) + 1 by omega, pow_succ']
      have h := hV.2.2.1 j hj
      have hexpand : a * (V (j + 1) + -ε * a ^ (t - (j + 1)) * (1 - a)) =
          a * V (j + 1) + -ε * (a * a ^ (t - (j + 1))) * (1 - a) := by ring
      rw [hexpand]
      linarith
    · by_cases h2 : j = t
      · subst h2
        rw [shiftUse_of_le (le_refl j), shiftUse_of_gt (by omega : j < j + 1), ite_eq_left rfl]
        simp only [Nat.sub_self, pow_zero, mul_one]
        have h := hV.2.2.1 j hj
        linarith
      · by_cases h3 : j = t + 1
        · subst h3
          have hgt2 : t < t + 2 := by omega
          rw [shiftUse_of_gt (by omega : t < t + 1), shiftUse_of_gt hgt2,
            ite_eq_left rfl, ite_eq_right (by omega : t + 2 ≠ t + 1)]
          have h := hV.2.2.1 (t + 1) hj
          linarith
        · have hgt : t < j := by omega
          have hgt1 : t < j + 1 := by omega
          rw [shiftUse_of_gt hgt, shiftUse_of_gt hgt1, ite_eq_right h3,
            ite_eq_right (by omega : j + 1 ≠ t + 1)]
          exact hV.2.2.1 j hj
  · change roundTotalUse a K (shiftUse a t (-ε) V) ≤ R
    rw [roundTotalUse_shiftUse ht]
    exact hV.2.2.2

/-- **The change of the loss under a backward shift is at most `−θ ε B_t` at the shifted
counts** (`ε > 0`). -/
theorem roundLoss_shiftUse_neg_le {K t : ℕ} {a g θ ε : ℝ} {V : ℕ → ℝ}
    (hθ : 0 < θ) (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (ht : t + 1 < K)
    (hε0 : 0 < ε) (hVpos : ∀ j ≤ t + 1, 0 < V j)
    (hWpos : ∀ j ≤ t + 1, 0 < shiftUse a t (-ε) V j) :
    roundLoss g θ K (shiftUse a t (-ε) V) - roundLoss g θ K V ≤
      -θ * ε * roundBracket a g θ t (shiftUse a t (-ε) V) := by
  set W := shiftUse a t (-ε) V with hW
  set f : ℕ → ℝ := fun j => g ^ j * (W j ^ (-θ) - V j ^ (-θ)) with hf
  have hdiff : roundLoss g θ K W - roundLoss g θ K V = ∑ j ∈ Finset.range K, f j := by
    unfold roundLoss
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hf]
    ring
  rw [hdiff]
  have hK : K = (t + 2) + (K - (t + 2)) := by omega
  rw [hK, Finset.sum_range_add]
  have htail : ∑ j ∈ Finset.range (K - (t + 2)), f (t + 2 + j) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hgt : t < t + 2 + j := by omega
    have hne : t + 2 + j ≠ t + 1 := by omega
    simp only [hf, hW, shiftUse_of_gt hgt, ite_eq_right hne, sub_self, mul_zero]
  rw [htail, add_zero]
  rw [Finset.sum_range_succ (f := f) (n := t + 1)]
  -- upper bound for the terms `j ≤ t`
  have hup : ∑ j ∈ Finset.range (t + 1), f j ≤
      (1 - a) * θ * ε *
        (∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * W j ^ (-(θ + 1))) := by
    have hterm : ∀ j ∈ Finset.range (t + 1),
        f j ≤ (1 - a) * θ * ε * (g ^ j * a ^ (t - j) * W j ^ (-(θ + 1))) := by
      intro j hj
      have hjt : j ≤ t := by
        have := Finset.mem_range.mp hj; omega
      have hpowpos : 0 < a ^ (t - j) := pow_pos ha0 (t - j)
      have h1a : 0 < 1 - a := by linarith
      have hc : 0 < ε * a ^ (t - j) * (1 - a) := by positivity
      have hWj : W j = V j - ε * a ^ (t - j) * (1 - a) := by
        rw [hW, shiftUse_of_le hjt]; ring
      have hpos : 0 < V j := hVpos j (by omega)
      have hposW : 0 < W j := hWpos j (by omega)
      have hδx : ε * a ^ (t - j) * (1 - a) < V j := by
        rw [hWj] at hposW; linarith
      have hb := rpow_sub_neg_sub_le (θ := θ) (x := V j)
        (δ := ε * a ^ (t - j) * (1 - a)) hθ hc hδx
      have hmul := mul_le_mul_of_nonneg_left hb (pow_nonneg hg0.le j)
      calc f j = g ^ j * (W j ^ (-θ) - V j ^ (-θ)) := rfl
        _ ≤ g ^ j * (θ * (V j - ε * a ^ (t - j) * (1 - a)) ^ (-(θ + 1)) *
              (ε * a ^ (t - j) * (1 - a))) := by
            rw [hWj]; exact hmul
        _ = (1 - a) * θ * ε * (g ^ j * a ^ (t - j) * W j ^ (-(θ + 1))) := by
            rw [hWj]; ring
    calc ∑ j ∈ Finset.range (t + 1), f j
        ≤ ∑ j ∈ Finset.range (t + 1),
            ((1 - a) * θ * ε * (g ^ j * a ^ (t - j) * W j ^ (-(θ + 1)))) :=
          Finset.sum_le_sum hterm
      _ = (1 - a) * θ * ε *
            (∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * W j ^ (-(θ + 1))) := by
          rw [Finset.mul_sum]
  -- the term `t + 1`
  have hterm_last : f (t + 1) ≤ -θ * ε * (g ^ (t + 1) * W (t + 1) ^ (-(θ + 1))) := by
    have hgt : t < t + 1 := by omega
    have hWt : W (t + 1) = V (t + 1) + ε := by
      rw [hW, shiftUse_of_gt hgt, ite_eq_left rfl]; ring
    have hpos : 0 < V (t + 1) := hVpos (t + 1) le_rfl
    have hb := rpow_add_neg_sub_le (θ := θ) (x := V (t + 1)) (c := ε) hθ hpos hε0
    have hmul := mul_le_mul_of_nonneg_left hb (pow_nonneg hg0.le (t + 1))
    calc f (t + 1) = g ^ (t + 1) * (W (t + 1) ^ (-θ) - V (t + 1) ^ (-θ)) := rfl
      _ ≤ g ^ (t + 1) * (-θ * (V (t + 1) + ε) ^ (-(θ + 1)) * ε) := by
            rw [hWt]; exact hmul
      _ = -θ * ε * (g ^ (t + 1) * W (t + 1) ^ (-(θ + 1))) := by
            rw [hWt]; ring
  unfold roundBracket
  have hcombine : -θ * ε * (g ^ (t + 1) * W (t + 1) ^ (-(θ + 1)) -
      (1 - a) * ∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * W j ^ (-(θ + 1))) =
      -θ * ε * (g ^ (t + 1) * W (t + 1) ^ (-(θ + 1))) +
      (1 - a) * θ * ε *
        ∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * W j ^ (-(θ + 1)) := by ring
  rw [hcombine]
  linarith

/-- **The exchange bracket is continuous in the shifted amount at `0`**. -/
theorem tendsto_roundBracket_shiftUse {a g θ : ℝ} {t : ℕ} {V : ℕ → ℝ}
    (hVpos : ∀ j ≤ t + 1, 0 < V j) :
    Tendsto (fun δ : ℝ => roundBracket a g θ t (shiftUse a t δ V)) (nhds 0)
      (nhds (roundBracket a g θ t V)) := by
  have hterm : ∀ j ≤ t + 1, Tendsto (fun δ : ℝ => (shiftUse a t δ V j) ^ (-(θ + 1)))
      (nhds 0) (nhds (V j ^ (-(θ + 1)))) := by
    intro j hj
    by_cases hjt : j ≤ t
    · have hca : ContinuousAt (fun δ : ℝ => V j + δ * a ^ (t - j) * (1 - a)) 0 := by
        have h1 : Continuous (fun δ : ℝ => V j + δ * a ^ (t - j) * (1 - a)) := by
          refine continuous_const.add ?_
          exact (continuous_id.mul continuous_const).mul continuous_const
        exact h1.continuousAt
      have hlin : Tendsto (fun δ : ℝ => V j + δ * a ^ (t - j) * (1 - a)) (nhds 0) (nhds (V j)) := by
        simpa using hca.tendsto
      have hcomp := (Real.continuousAt_rpow_const (V j) (-(θ + 1))
        (Or.inl (ne_of_gt (hVpos j hj)))).tendsto.comp hlin
      simpa [Function.comp_def, shiftUse_of_le hjt] using hcomp
    · have hje : j = t + 1 := by omega
      subst hje
      have hca : ContinuousAt (fun δ : ℝ => V (t + 1) - δ) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      have hlin : Tendsto (fun δ : ℝ => V (t + 1) - δ) (nhds 0) (nhds (V (t + 1))) := by
        simpa using hca.tendsto
      have hcomp := (Real.continuousAt_rpow_const (V (t + 1)) (-(θ + 1))
        (Or.inl (ne_of_gt (hVpos (t + 1) hj)))).tendsto.comp hlin
      have hsh : ∀ δ : ℝ, shiftUse a t δ V (t + 1) = V (t + 1) - δ := by
        intro δ
        rw [shiftUse_of_gt (by omega : t < t + 1), ite_eq_left rfl]
      simpa [Function.comp_def, hsh] using hcomp
  have hsum : Tendsto (fun δ : ℝ => ∑ j ∈ Finset.range (t + 1),
        g ^ j * a ^ (t - j) * (shiftUse a t δ V j) ^ (-(θ + 1)))
      (nhds 0) (nhds (∑ j ∈ Finset.range (t + 1),
        g ^ j * a ^ (t - j) * V j ^ (-(θ + 1)))) := by
    refine tendsto_finsetSum (Finset.range (t + 1)) ?_
    intro j hj
    have hjt : j ≤ t := by have := Finset.mem_range.mp hj; omega
    exact (hterm j (by omega)).const_mul (g ^ j * a ^ (t - j))
  have hfirst : Tendsto (fun δ : ℝ => g ^ (t + 1) * (shiftUse a t δ V (t + 1)) ^ (-(θ + 1)))
      (nhds 0) (nhds (g ^ (t + 1) * V (t + 1) ^ (-(θ + 1)))) :=
    (hterm (t + 1) le_rfl).const_mul (g ^ (t + 1))
  have hsub := hfirst.sub (hsum.const_mul (1 - a))
  simpa only [roundBracket] using hsub

/-- **The exchange condition, use at the later date**: in a plan that no other plan beats, if
something is used at date `t + 1`, then `B_t ≥ 0`: moving a little use from `t + 1` to `t` does
not lower the loss. -/
theorem roundExchange_nonneg {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W)
    (hθ : 0 < θ) (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) {t : ℕ} (ht : t + 1 < K)
    (huse : 0 < V (t + 1) - a * V (t + 2)) :
    0 ≤ roundBracket a g θ t V := by
  have hVpos : ∀ j ≤ t + 1, 0 < V j := fun j hj => hV.2.1 j (by omega)
  have hnonneg2 : 0 ≤ a * V (t + 2) := by
    rcases lt_or_eq_of_le (show t + 2 ≤ K by omega) with h | h
    · exact mul_nonneg ha0.le (hV.2.1 _ h).le
    · rw [h, hV.1, mul_zero]
  have hev : ∀ᶠ δ : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ roundBracket a g θ t (shiftUse a t δ V) := by
    have hIio : ∀ᶠ δ : ℝ in nhds (0 : ℝ), δ < V (t + 1) - a * V (t + 2) := Iio_mem_nhds huse
    filter_upwards [self_mem_nhdsWithin, hIio.filter_mono nhdsWithin_le_nhds] with δ hδ0 hδn
    have hδpos : 0 < δ := hδ0
    have hδV : δ < V (t + 1) := by linarith
    have hW : RoundPlan K a R (shiftUse a t δ V) :=
      roundPlan_shiftUse_pos hV ha0 ha1 ht hδpos hδn
    have hleast : roundLoss g θ K V ≤ roundLoss g θ K (shiftUse a t δ V) := hleast _ hW
    have hle := roundLoss_shiftUse_le (K := K) (t := t) (a := a) (g := g) (θ := θ)
      (δ := δ) (V := V) hθ ha0 ha1 hg0 ht hδpos hδV hVpos
    have hθδ : 0 < θ * δ := mul_pos hθ hδpos
    have : 0 ≤ θ * δ * roundBracket a g θ t (shiftUse a t δ V) := by linarith
    exact nonneg_of_mul_nonneg_right this hθδ
  have hlim := (tendsto_roundBracket_shiftUse (a := a) (g := g) (θ := θ) (t := t)
    (V := V) hVpos).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact ge_of_tendsto hlim hev

/-- **The exchange condition, use at the earlier date**: in a plan that no other plan beats, if
something is used at date `t`, then `B_t ≤ 0`: moving a little use from `t` to `t + 1` does not
lower the loss either. -/
theorem roundExchange_nonpos {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W)
    (hθ : 0 < θ) (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) {t : ℕ} (ht : t + 1 < K)
    (huse : 0 < V t - a * V (t + 1)) :
    roundBracket a g θ t V ≤ 0 := by
  have hVpos : ∀ j ≤ t + 1, 0 < V j := fun j hj => hV.2.1 j (by omega)
  have hev : ∀ᶠ ε : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      roundBracket a g θ t (shiftUse a t (-ε) V) ≤ 0 := by
    have hIio : ∀ᶠ ε : ℝ in nhds (0 : ℝ), ε < V t - a * V (t + 1) := Iio_mem_nhds huse
    filter_upwards [self_mem_nhdsWithin, hIio.filter_mono nhdsWithin_le_nhds] with ε hε0 hεn
    have hεpos : 0 < ε := hε0
    have hW : RoundPlan K a R (shiftUse a t (-ε) V) :=
      roundPlan_shiftUse_neg hV ha0 ha1 ht hεpos hεn
    have hleast : roundLoss g θ K V ≤ roundLoss g θ K (shiftUse a t (-ε) V) := hleast _ hW
    have hWpos : ∀ j ≤ t + 1, 0 < shiftUse a t (-ε) V j := fun j hj => hW.2.1 j (by omega)
    have hle := roundLoss_shiftUse_neg_le (K := K) (t := t) (a := a) (g := g) (θ := θ)
      (ε := ε) (V := V) hθ ha0 ha1 hg0 ht hεpos hVpos hWpos
    have hθε : 0 < θ * ε := mul_pos hθ hεpos
    have h2 : -θ * ε * roundBracket a g θ t (shiftUse a t (-ε) V) ≥ 0 := by linarith
    have h3 : θ * ε * roundBracket a g θ t (shiftUse a t (-ε) V) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right h3 hθε
  have hlim := (tendsto_roundBracket_shiftUse (a := a) (g := g) (θ := θ) (t := t)
    (V := V) hVpos)
  have hneg : Tendsto (fun ε : ℝ => -ε) (nhds (0 : ℝ)) (nhds 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have hlim' := (hlim.comp hneg).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact le_of_tendsto hlim' hev


/-- **The ban at the first date**: in a least-loss plan that uses nothing at date `0` (`V_0 = a V_1`)
but something at date `1`, the factor condition of Theorem C in rounds holds:
`1 ≤ a + g a^(θ+1)`, that is `γ_h^ζ + γ_r γ_h^(ζ+η) ≥ 1`. -/
theorem roundBan_first {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W)
    (hθ : 0 < θ) (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hK : 2 ≤ K)
    (hban : V 0 = a * V 1) (huse : 0 < V 1 - a * V 2) :
    1 ≤ a + g * a ^ (θ + 1) := by
  have hbr := roundExchange_nonneg hV hleast hθ ha0 ha1 hg0 (t := 0) (by omega) huse
  have hV0 : 0 < V 0 := hV.2.1 0 (by omega)
  have hV1 : 0 < V 1 := hV.2.1 1 (by omega)
  rw [roundBracket] at hbr
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero,
    one_mul, pow_one] at hbr
  rw [hban, Real.mul_rpow ha0.le hV1.le] at hbr
  -- hbr : 0 ≤ g * V 1^(−q) − (1−a) * (a^(−q) * V 1^(−q))
  have hpowpos : 0 < V 1 ^ (-(θ + 1)) := Real.rpow_pos_of_pos hV1 _
  have hle : (1 - a) * a ^ (-(θ + 1)) ≤ g := by
    have h1 : ((1 - a) * a ^ (-(θ + 1))) * V 1 ^ (-(θ + 1)) ≤ g * V 1 ^ (-(θ + 1)) := by
      nlinarith [hbr]
    exact le_of_mul_le_mul_right h1 hpowpos
  have hapow : 0 < a ^ (θ + 1) := Real.rpow_pos_of_pos ha0 _
  have h2 := mul_le_mul_of_nonneg_right hle hapow.le
  have h3 : (1 - a) * a ^ (-(θ + 1)) * a ^ (θ + 1) = 1 - a := by
    rw [mul_assoc, ← Real.rpow_add ha0, show -(θ + 1) + (θ + 1) = 0 by ring, Real.rpow_zero,
      mul_one]
  rw [h3] at h2
  linarith

/-- **The counts fall at the rate `k = g^(1/(θ+1))`**: in a least-loss plan that uses something at the
three dates `t − 1`, `t`, `t + 1`, the counts satisfy `V_(t+1) = k V_t`, that is
`V_(t+1) = γ_r^(ζ/(ζ+η)) V_t`. -/
theorem roundGeom_of_exchange {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W)
    (hθ : 0 < θ) (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) {t : ℕ}
    (ht1 : 1 ≤ t) (htK : t + 1 < K)
    (huse_prev : 0 < V (t - 1) - a * V t)
    (huse : 0 < V t - a * V (t + 1))
    (huse_next : 0 < V (t + 1) - a * V (t + 2)) :
    V (t + 1) = g ^ (1 / (θ + 1)) * V t := by
  have htm1 : t - 1 + 1 = t := Nat.sub_add_cancel ht1
  have huse_prev' : 0 < V (t - 1) - a * V (t - 1 + 1) := by rwa [htm1]
  have huse' : 0 < V (t - 1 + 1) - a * V (t - 1 + 2) := by
    rw [htm1, show t - 1 + 2 = t + 1 by omega]; exact huse
  have hB : roundBracket a g θ t V = 0 :=
    le_antisymm (roundExchange_nonpos hV hleast hθ ha0 ha1 hg0 htK huse)
      (roundExchange_nonneg hV hleast hθ ha0 ha1 hg0 htK huse_next)
  have hBprev : roundBracket a g θ (t - 1) V = 0 :=
    le_antisymm
      (roundExchange_nonpos hV hleast hθ ha0 ha1 hg0 (by omega) huse_prev')
      (roundExchange_nonneg hV hleast hθ ha0 ha1 hg0 (by omega) huse')
  -- the sum at `t` is `a` times the sum at `t − 1` plus the term `j = t`
  set St : ℝ := ∑ j ∈ Finset.range (t + 1), g ^ j * a ^ (t - j) * V j ^ (-(θ + 1)) with hSt
  set Sp : ℝ := ∑ j ∈ Finset.range t, g ^ j * a ^ (t - 1 - j) * V j ^ (-(θ + 1)) with hSp
  have hdecomp : St = a * Sp + g ^ t * V t ^ (-(θ + 1)) := by
    rw [hSt, Finset.sum_range_succ, hSp]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjt : j < t := Finset.mem_range.mp hj
      rw [show t - j = (t - 1 - j) + 1 by omega, pow_succ']
      ring
    · simp
  rw [roundBracket] at hB
  rw [roundBracket] at hBprev
  rw [htm1] at hBprev
  rw [← hSt] at hB
  rw [← hSp] at hBprev
  have hEq : g ^ (t + 1) * V (t + 1) ^ (-(θ + 1)) = g ^ t * V t ^ (-(θ + 1)) := by
    have h1 : (1 - a) * St = g ^ (t + 1) * V (t + 1) ^ (-(θ + 1)) := by linarith
    have h2 : (1 - a) * Sp = g ^ t * V t ^ (-(θ + 1)) := by linarith
    rw [h1.symm, hdecomp, mul_add]
    have h3 : (1 - a) * (a * Sp) = a * ((1 - a) * Sp) := by ring
    rw [h3, h2]
    ring
  -- divide by `g^t`
  have hgk : 0 < g ^ t := pow_pos hg0 t
  have h1 : g * V (t + 1) ^ (-(θ + 1)) = V t ^ (-(θ + 1)) := by
    rw [pow_succ] at hEq
    have h' : g ^ t * (g * V (t + 1) ^ (-(θ + 1))) = g ^ t * V t ^ (-(θ + 1)) := by
      rw [← mul_assoc]; exact hEq
    exact mul_left_cancel₀ hgk.ne' h'
  have hEq2 : V (t + 1) ^ (-(θ + 1)) = g⁻¹ * V t ^ (-(θ + 1)) := by
    have h2 := congrArg (fun z => g⁻¹ * z) h1
    simpa [← mul_assoc, inv_mul_cancel₀ hg0.ne'] using h2
  set k : ℝ := g ^ (1 / (θ + 1)) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hg0 _
  have hkpow : k ^ (-(θ + 1)) = g⁻¹ := by
    rw [hk, ← Real.rpow_mul hg0.le]
    have hExp : 1 / (θ + 1) * -(θ + 1) = -1 := by field_simp
    rw [hExp, Real.rpow_neg_one]
  have hVt : 0 < V t := hV.2.1 t (by omega)
  have hVt1 : 0 < V (t + 1) := hV.2.1 (t + 1) (by omega)
  have hmul : (k * V t) ^ (-(θ + 1)) = V (t + 1) ^ (-(θ + 1)) := by
    rw [Real.mul_rpow hk0.le hVt.le, hkpow, hEq2]
  exact ((Real.rpow_left_inj hVt1.le (mul_nonneg hk0.le hVt.le)
    (by linarith : -(θ + 1) ≠ 0)).1 hmul.symm)


/-- **`(γ_h^ζ)^(η/ζ + 1) = γ_h^(ζ + η)`**. -/
theorem gammaH_pow_exponent {ζ η ωH : ℝ} (hζ : 0 < ζ) :
    (gammaH ωH ^ ζ) ^ (η / ζ + 1) = gammaH ωH ^ (ζ + η) := by
  have hpos : 0 < gammaH ωH := Real.exp_pos _
  rw [← Real.rpow_mul hpos.le]
  congr 1
  field_simp [hζ.ne']
  ring

/-- **`γ_r^(1/(η/ζ + 1)) = γ_r^(ζ/(ζ + η))`** for `ζ > 0` and `η > 0`. -/
theorem gammaR_pow_exponent {ζ η ωr : ℝ} (hζ : 0 < ζ) (hη : 0 < η) :
    gammaR ωr ^ (1 / (η / ζ + 1)) = gammaR ωr ^ (ζ / (ζ + η)) := by
  congr 1
  have hζη : ζ + η ≠ 0 := by positivity
  field_simp [hζ.ne', hζη]
  ring

/-- **The ban at the first date in the discount factors of the note**: in a least-loss plan with
`a = γ_h^ζ`, `g = γ_r` and `θ = η/ζ` that uses nothing at date `0` (`V_0 = γ_h^ζ V_1`) but
something at date `1`, `γ_h^ζ + γ_r γ_h^(ζ + η) ≥ 1`. -/
theorem roundBan_first_gamma {K : ℕ} {ζ η ωH ωr R : ℝ} {V : ℕ → ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωH : 0 < ωH)
    (hV : RoundPlan K (gammaH ωH ^ ζ) R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K (gammaH ωH ^ ζ) R W →
      roundLoss (gammaR ωr) (η / ζ) K V ≤ roundLoss (gammaR ωr) (η / ζ) K W)
    (hK : 2 ≤ K) (hban : V 0 = gammaH ωH ^ ζ * V 1)
    (huse : 0 < V 1 - gammaH ωH ^ ζ * V 2) :
    1 ≤ gammaH ωH ^ ζ + gammaR ωr * gammaH ωH ^ (ζ + η) := by
  have hγH0 : 0 < gammaH ωH := Real.exp_pos _
  have hγH1 : gammaH ωH < 1 := by
    rw [gammaH, Real.exp_lt_one_iff]; linarith
  have hγR0 : 0 < gammaR ωr := Real.exp_pos _
  have ha1 : gammaH ωH ^ ζ < 1 := Real.rpow_lt_one hγH0.le hγH1 hζ
  have h := roundBan_first hV hleast (div_pos hη hζ)
    (Real.rpow_pos_of_pos hγH0 _) ha1 hγR0 hK hban huse
  have hexp : gammaR ωr * (gammaH ωH ^ ζ) ^ (η / ζ + 1) =
      gammaR ωr * gammaH ωH ^ (ζ + η) := by
    rw [gammaH_pow_exponent hζ]
  rwa [hexp] at h

/-- **The counts fall at the rate `k = γ_r^(ζ/(ζ + η))`**: in a least-loss plan that uses something at
the three dates `t − 1`, `t`, `t + 1`, `V_(t+1) = γ_r^(ζ/(ζ + η)) V_t`. -/
theorem roundGeom_of_exchange_gamma {K : ℕ} {ζ η ωH ωr R : ℝ} {V : ℕ → ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωH : 0 < ωH)
    (hV : RoundPlan K (gammaH ωH ^ ζ) R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K (gammaH ωH ^ ζ) R W →
      roundLoss (gammaR ωr) (η / ζ) K V ≤ roundLoss (gammaR ωr) (η / ζ) K W)
    {t : ℕ} (ht1 : 1 ≤ t) (htK : t + 1 < K)
    (huse_prev : 0 < V (t - 1) - gammaH ωH ^ ζ * V t)
    (huse : 0 < V t - gammaH ωH ^ ζ * V (t + 1))
    (huse_next : 0 < V (t + 1) - gammaH ωH ^ ζ * V (t + 2)) :
    V (t + 1) = gammaR ωr ^ (ζ / (ζ + η)) * V t := by
  have hγH0 : 0 < gammaH ωH := Real.exp_pos _
  have hγH1 : gammaH ωH < 1 := by
    rw [gammaH, Real.exp_lt_one_iff]; linarith
  have hγR0 : 0 < gammaR ωr := Real.exp_pos _
  have ha1 : gammaH ωH ^ ζ < 1 := Real.rpow_lt_one hγH0.le hγH1 hζ
  have h := roundGeom_of_exchange hV hleast (div_pos hη hζ)
    (Real.rpow_pos_of_pos hγH0 _) ha1 hγR0 ht1 htK huse_prev huse huse_next
  rwa [gammaR_pow_exponent hζ hη] at h


/-- **If from some date on something is used at every date, the counts fall geometrically**:
in a least-loss plan that uses something at every date `s, s + 1, …, K − 1`, for every `j` with
`s + 1 ≤ j < K`, `V_j = k^(j − (s + 1)) V_(s + 1)` with `k = g^(1/(θ + 1))`. -/
theorem roundGeom_tail {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W)
    (hθ : 0 < θ) (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) {s : ℕ}
    (huse : ∀ t, s ≤ t → t < K → 0 < V t - a * V (t + 1)) :
    ∀ j, s + 1 ≤ j → j < K →
      V j = (g ^ (1 / (θ + 1))) ^ (j - (s + 1)) * V (s + 1) := by
  intro j hj1 hjK
  induction j, hj1 using Nat.le_induction with
  | base => simp
  | succ j hsj ih =>
      have hprev := huse (j - 1) (by omega) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hprev
      have hstep := roundGeom_of_exchange hV hleast hθ ha0 ha1 hg0 (t := j)
        (by omega) hjK hprev (huse j (by omega) (by omega)) (huse (j + 1) (by omega) hjK)
      calc V (j + 1) = g ^ (1 / (θ + 1)) * V j := hstep
        _ = g ^ (1 / (θ + 1)) * ((g ^ (1 / (θ + 1))) ^ (j - (s + 1)) * V (s + 1)) := by
              rw [ih (by omega)]
        _ = (g ^ (1 / (θ + 1))) ^ (j + 1 - (s + 1)) * V (s + 1) := by
              rw [← mul_assoc, ← pow_succ']
              congr 2
              omega

/-- **The stock left after the ban in the geometric regime**: if a least-loss plan uses something at
every date `s, …, K − 1`, with `s + 1 < K` and `k = g^(1/(θ + 1))`, the use from date `s + 1`
to date `K − 1` is
`V_(s + 1) ((1 − a k) geomSum k (K − s − 2) + k^(K − s − 2))`. -/
theorem roundStock_tail_geom {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W)
    (hθ : 0 < θ) (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) {s : ℕ} (hs : s + 1 < K)
    (huse : ∀ t, s ≤ t → t < K → 0 < V t - a * V (t + 1)) :
    ∑ t ∈ Finset.range (K - (s + 1)), (V (s + 1 + t) - a * V (s + 1 + t + 1)) =
      V (s + 1) * ((1 - a * g ^ (1 / (θ + 1))) * geomSum (g ^ (1 / (θ + 1))) (K - (s + 1) - 1) +
        (g ^ (1 / (θ + 1))) ^ (K - (s + 1) - 1)) := by
  set k : ℝ := g ^ (1 / (θ + 1)) with hk
  set M : ℕ := K - (s + 1) with hM
  have hM1 : 1 ≤ M := by omega
  have hgeom := roundGeom_tail hV hleast hθ ha0 ha1 hg0 huse
  -- split off the last date `K − 1`
  have hsplit : (∑ t ∈ Finset.range M, (V (s + 1 + t) - a * V (s + 1 + t + 1))) =
      (∑ t ∈ Finset.range (M - 1), (V (s + 1 + t) - a * V (s + 1 + t + 1))) +
        (V (s + 1 + (M - 1)) - a * V (s + 1 + (M - 1) + 1)) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega]
    rw [Finset.sum_range_succ]
  rw [hsplit]
  have hlast : s + 1 + (M - 1) + 1 = K := by omega
  have hlastV : V (s + 1 + (M - 1)) = k ^ (M - 1) * V (s + 1) := by
    have h := hgeom (s + 1 + (M - 1)) (by omega) (by omega)
    rw [show s + 1 + (M - 1) - (s + 1) = M - 1 by omega] at h
    rw [← hk] at h
    exact h
  have hlastterm : V (s + 1 + (M - 1)) - a * V (s + 1 + (M - 1) + 1) =
      k ^ (M - 1) * V (s + 1) := by
    rw [hlast, hV.1, mul_zero, sub_zero, hlastV]
  have hfirst : (∑ t ∈ Finset.range (M - 1), (V (s + 1 + t) - a * V (s + 1 + t + 1))) =
      (1 - a * k) * V (s + 1) * geomSum k (M - 1) := by
    have hterm : ∀ t ∈ Finset.range (M - 1),
        V (s + 1 + t) - a * V (s + 1 + t + 1) = (1 - a * k) * V (s + 1) * k ^ t := by
      intro t ht
      have htm : t < M - 1 := Finset.mem_range.mp ht
      have h1 := hgeom (s + 1 + t) (by omega) (by omega)
      have h2 := hgeom (s + 1 + t + 1) (by omega) (by omega)
      have he1 : s + 1 + t - (s + 1) = t := by omega
      have he2 : s + 1 + t + 1 - (s + 1) = t + 1 := by omega
      rw [he1] at h1
      rw [he2] at h2
      rw [← hk] at h1 h2
      rw [h1, h2, pow_succ']
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← geomSum]
  rw [hfirst, hlastterm]
  rw [hk, hM]
  ring



/-- **The ratio at the first date when something is used there and at date `1`**: in a least-loss plan
with `0 < V_0 − a V_1` and `0 < V_1 − a V_2`, `V_1 = (g/(1 − a))^(1/(θ + 1)) V_0`. -/
theorem roundFirstRatio {K : ℕ} {a R g θ : ℝ} {V : ℕ → ℝ}
    (hV : RoundPlan K a R V)
    (hleast : ∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W)
    (hθ : 0 < θ) (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hK : 2 ≤ K)
    (huse0 : 0 < V 0 - a * V 1) (huse1 : 0 < V 1 - a * V 2) :
    V 1 = (g / (1 - a)) ^ (1 / (θ + 1)) * V 0 := by
  have hB : roundBracket a g θ 0 V = 0 :=
    le_antisymm
      (roundExchange_nonpos hV hleast hθ ha0 ha1 hg0 (t := 0) (by omega) huse0)
      (roundExchange_nonneg hV hleast hθ ha0 ha1 hg0 (t := 0) (by omega) huse1)
  rw [roundBracket] at hB
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero,
    one_mul, pow_one] at hB
  have hV0 : 0 < V 0 := hV.2.1 0 (by omega)
  have hV1 : 0 < V 1 := hV.2.1 1 (by omega)
  have h1a : 0 < 1 - a := by linarith
  have hEq : (g * V 1 ^ (-(θ + 1))) = (1 - a) * V 0 ^ (-(θ + 1)) := sub_eq_zero.mp hB
  have hEq2 : V 1 ^ (-(θ + 1)) = (1 - a) / g * V 0 ^ (-(θ + 1)) := by
    have h3 := congrArg (fun z => g⁻¹ * z) hEq
    have h4 : g⁻¹ * (g * V 1 ^ (-(θ + 1))) = V 1 ^ (-(θ + 1)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hg0.ne', one_mul]
    have h5 : g⁻¹ * ((1 - a) * V 0 ^ (-(θ + 1))) = (1 - a) / g * V 0 ^ (-(θ + 1)) := by
      rw [div_eq_mul_inv]; ring
    rw [h4, h5] at h3
    exact h3
  set c : ℝ := (g / (1 - a)) ^ (1 / (θ + 1)) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos (div_pos hg0 h1a) _
  have hcpow : c ^ (-(θ + 1)) = (1 - a) / g := by
    rw [hc, ← Real.rpow_mul (div_pos hg0 h1a).le]
    have hExp : 1 / (θ + 1) * -(θ + 1) = -1 := by field_simp
    rw [hExp, Real.rpow_neg_one, inv_div]
  have hmul : (c * V 0) ^ (-(θ + 1)) = V 1 ^ (-(θ + 1)) := by
    rw [Real.mul_rpow hc0.le hV0.le, hcpow, hEq2]
  exact ((Real.rpow_left_inj hV1.le (mul_nonneg hc0.le hV0.le)
    (by linarith : -(θ + 1) ≠ 0)).1 hmul.symm)


/-- **The share of Theorem C in rounds as a limit**: for `0 ≤ k < 1` and `a k < 1`, the factor
`((1 − a k) geomSum k M + k^M)⁻¹` tends to `(1 − k)/(1 − a k)`. By `roundStock_tail_geom` this
factor is the share of what is left that the count `V_(s+1)` is, when something is used at every
date from `s` on and the horizon is `K = s + 1 + M`. -/
theorem roundShare_tendsto {a k : ℝ} (hak1 : a * k < 1)
    (hk0 : 0 ≤ k) (hk1 : k < 1) :
    Tendsto (fun M : ℕ => ((1 - a * k) * geomSum k M + k ^ M)⁻¹) atTop
      (nhds ((1 - k) / (1 - a * k))) := by
  have h1 : Tendsto (fun M : ℕ => geomSum k M) atTop (nhds (1 / (1 - k))) :=
    geomSum_tendsto_inv hk0 hk1
  have h2 : Tendsto (fun M : ℕ => k ^ M) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1
  have hden : Tendsto (fun M : ℕ => (1 - a * k) * geomSum k M + k ^ M) atTop
      (nhds ((1 - a * k) * (1 / (1 - k)) + 0)) :=
    (h1.const_mul (1 - a * k)).add h2
  have hne : (1 - a * k) * (1 / (1 - k)) + 0 ≠ 0 := by
    have h1k : 0 < 1 - k := by linarith
    have h1ak : 0 < 1 - a * k := by linarith
    positivity
  have hinv := hden.inv₀ hne
  have hval : ((1 - a * k) * (1 / (1 - k)) + 0)⁻¹ = (1 - k) * (1 - a * k)⁻¹ := by
    have h1k : (1 - k) ≠ 0 := by linarith
    have h1ak : (1 - a * k) ≠ 0 := by linarith
    field_simp
    ring
  simpa [hval, div_eq_mul_inv] using hinv


/-! ### The least-loss plan when there is no ban at the start -/

/-- The geometric factor of Theorem C in rounds, `k = g^(1/(θ + 1))`. -/
noncomputable def roundK (g θ : ℝ) : ℝ := g ^ (1 / (θ + 1))

/-- The ratio `c0 = (g/(1 − a))^(1/(θ + 1))` of the first two counts of the least-loss plan when
nothing is held back at the first date. -/
noncomputable def roundC0 (a g θ : ℝ) : ℝ := (g / (1 - a)) ^ (1 / (θ + 1))

/-- The factor by which `R = C` is divided for the candidate least-loss plan:
`1 + (1 − a) c0 geomSum k (K − 1)`. -/
noncomputable def roundD (K : ℕ) (a g θ : ℝ) : ℝ :=
  1 + (1 - a) * roundC0 a g θ * geomSum (roundK g θ) (K - 1)

/-- **The candidate least-loss plan of Theorem C in rounds when there is no ban at the start**:
`V_0 = C`, `V_t = c0 C k^(t − 1)` for `1 ≤ t < K`, `V_t = 0` for `K ≤ t`, where
`C = R / roundD K a g θ`. -/
noncomputable def roundCandV (K : ℕ) (a g θ R : ℝ) : ℕ → ℝ :=
  fun t => if t < K then (if t = 0 then R / roundD K a g θ
    else roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1)) else 0

theorem roundK_pos {g θ : ℝ} (hg0 : 0 < g) : 0 < roundK g θ :=
  Real.rpow_pos_of_pos hg0 _

theorem roundK_lt_one {g θ : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) : roundK g θ < 1 := by
  unfold roundK
  apply Real.rpow_lt_one hg0.le hg1
  positivity

theorem roundK_pow {g θ : ℝ} (hg0 : 0 < g) (hθ : 0 < θ) :
    roundK g θ ^ (θ + 1) = g := by
  unfold roundK
  rw [← Real.rpow_mul hg0.le]
  have h : 1 / (θ + 1) * (θ + 1) = 1 := by field_simp
  rw [h, Real.rpow_one]

theorem roundK_inv_pow {g θ : ℝ} (hg0 : 0 < g) (hθ : 0 < θ) :
    roundK g θ ^ (-(θ + 1)) = g⁻¹ := by
  unfold roundK
  rw [← Real.rpow_mul hg0.le]
  have h : 1 / (θ + 1) * -(θ + 1) = -1 := by field_simp
  rw [h, Real.rpow_neg_one]

theorem roundC0_pos {a g θ : ℝ} (ha1 : a < 1) (hg0 : 0 < g) : 0 < roundC0 a g θ :=
  Real.rpow_pos_of_pos (div_pos hg0 (sub_pos.2 ha1)) _

theorem roundC0_pow {a g θ : ℝ} (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) :
    roundC0 a g θ ^ (θ + 1) = g / (1 - a) := by
  unfold roundC0
  rw [← Real.rpow_mul (div_pos hg0 (sub_pos.2 ha1)).le]
  have h : 1 / (θ + 1) * (θ + 1) = 1 := by field_simp
  rw [h, Real.rpow_one]

theorem roundC0_inv_pow {a g θ : ℝ} (ha1 : a < 1) (hg0 : 0 < g) (hθ : 0 < θ) :
    roundC0 a g θ ^ (-(θ + 1)) = (1 - a) / g := by
  unfold roundC0
  rw [← Real.rpow_mul (div_pos hg0 (sub_pos.2 ha1)).le]
  have h : 1 / (θ + 1) * -(θ + 1) = -1 := by field_simp
  rw [h, Real.rpow_neg_one, inv_div]

theorem roundD_pos {K : ℕ} {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) :
    0 < roundD K a g θ := by
  unfold roundD
  have h1 : 0 < 1 - a := by linarith
  have h2 : 0 < roundC0 a g θ := roundC0_pos ha1 hg0
  have h3 : 0 ≤ geomSum (roundK g θ) (K - 1) :=
    geomSum_nonneg (roundK_pos hg0).le _
  have h4 : 0 < (1 - a) * roundC0 a g θ := mul_pos h1 h2
  nlinarith [mul_nonneg h4.le h3]

theorem roundCandV_eq_zero (K : ℕ) (a g θ R : ℝ) : roundCandV K a g θ R K = 0 := by
  unfold roundCandV
  simp

theorem roundCandV_of_pos {K : ℕ} (a g θ R : ℝ) {t : ℕ} (ht : t < K) (ht0 : t ≠ 0) :
    roundCandV K a g θ R t =
      roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1) := by
  unfold roundCandV
  simp [ht, ht0]

theorem roundCandV_zero_date {K : ℕ} (a g θ R : ℝ) (hK : 0 < K) :
    roundCandV K a g θ R 0 = R / roundD K a g θ := by
  unfold roundCandV
  simp [hK]

theorem roundCandV_pos {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hR : 0 < R) {t : ℕ} (ht : t < K) : 0 < roundCandV K a g θ R t := by
  have hD : 0 < roundD K a g θ := roundD_pos ha0 ha1 hg0
  by_cases ht0 : t = 0
  · subst ht0
    rw [roundCandV_zero_date a g θ R (by omega)]
    exact div_pos hR hD
  · rw [roundCandV_of_pos a g θ R ht ht0]
    have hc : 0 < roundC0 a g θ := roundC0_pos (a := a) (g := g) (θ := θ) ha1 hg0
    have hk := roundK_pos (g := g) (θ := θ) hg0
    positivity

/-- **The step of the candidate plan at date `0`**: `a c0 ≤ 1` when there is no ban. -/
theorem roundCandV_step_zero {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hθ : 0 < θ) (hcond : a + g * a ^ (θ + 1) < 1) :
    a * roundC0 a g θ ≤ 1 := by
  have hq : 0 < θ + 1 := by linarith
  have hc0 : 0 < roundC0 a g θ := roundC0_pos (a := a) (g := g) (θ := θ) ha1 hg0
  have hpos : 0 ≤ a * roundC0 a g θ := mul_nonneg ha0.le hc0.le
  -- raise to the power `θ + 1`
  have hpow : (a * roundC0 a g θ) ^ (θ + 1) ≤ (1 : ℝ) ^ (θ + 1) := by
    rw [Real.one_rpow, Real.mul_rpow ha0.le hc0.le, roundC0_pow ha1 hg0 hθ]
    rw [mul_div_assoc', div_le_one (sub_pos.2 ha1)]
    nlinarith [Real.rpow_pos_of_pos ha0 (θ + 1), hcond]
  exact (Real.rpow_le_rpow_iff hpos zero_le_one hq).1 hpow


/-- **The total use of a plan is its first count plus `(1 − a)` times the later counts**:
for `V_K = 0`, `∑_{t < K} (V_t − a V_(t+1)) = V_0 + (1 − a) ∑_{t < K − 1} V_(t+1)`. -/
theorem roundTotalUse_eq {K : ℕ} {a : ℝ} {V : ℕ → ℝ} (hVK : V K = 0) :
    roundTotalUse a K V = V 0 + (1 - a) * ∑ t ∈ Finset.range (K - 1), V (t + 1) := by
  unfold roundTotalUse
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp [hVK]
  · have hK' : K = (K - 1) + 1 := by omega
    have hA : (∑ t ∈ Finset.range K, V t) =
        (∑ t ∈ Finset.range (K - 1), V (t + 1)) + V 0 := by
      conv_lhs => rw [hK']
      exact Finset.sum_range_succ' (fun t => V t) (K - 1)
    have hB : (∑ t ∈ Finset.range K, V (t + 1)) =
        (∑ t ∈ Finset.range (K - 1), V (t + 1)) + V K := by
      conv_lhs => rw [hK']
      rw [Finset.sum_range_succ]
      simp only [show K - 1 + 1 = K by omega]
    have hsum : (∑ t ∈ Finset.range K, (V t - a * V (t + 1))) =
        (∑ t ∈ Finset.range K, V t) - a * (∑ t ∈ Finset.range K, V (t + 1)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum, hA, hB, hVK]
    ring

/-- **The step of the candidate plan**: `a V_(t+1) ≤ V_t` when there is no ban at the start. -/
theorem roundCandV_step {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hcond : a + g * a ^ (θ + 1) < 1) (hR : 0 < R)
    {t : ℕ} (ht : t < K) :
    a * roundCandV K a g θ R (t + 1) ≤ roundCandV K a g θ R t := by
  have hD : 0 < roundD K a g θ := roundD_pos ha0 ha1 hg0
  have hC : 0 < R / roundD K a g θ := div_pos hR hD
  have hk0 : 0 < roundK g θ := roundK_pos hg0
  have hk1 : roundK g θ < 1 := roundK_lt_one hg0 hg1 hθ
  have hac0 : a * roundC0 a g θ ≤ 1 := roundCandV_step_zero ha0 ha1 hg0 hθ hcond
  by_cases ht0 : t = 0
  · subst ht0
    by_cases hK1 : K = 1
    · subst hK1
      rw [roundCandV_eq_zero, mul_zero]
      exact hC.le
    · have hlt1 : 1 < K := by omega
      have hV1 : roundCandV K a g θ R 1 =
          roundC0 a g θ * (R / roundD K a g θ) := by
        rw [roundCandV_of_pos a g θ R hlt1 (by norm_num)]
        simp
      rw [roundCandV_zero_date a g θ R (by omega), hV1]
      calc a * (roundC0 a g θ * (R / roundD K a g θ))
          = (a * roundC0 a g θ) * (R / roundD K a g θ) := by ring
        _ ≤ 1 * (R / roundD K a g θ) := mul_le_mul_of_nonneg_right hac0 hC.le
        _ = R / roundD K a g θ := one_mul _
  · have ht1 : 1 ≤ t := by omega
    by_cases hnext : t + 1 < K
    · have hVt := roundCandV_of_pos a g θ R ht ht0
      have hVt1 := roundCandV_of_pos a g θ R hnext (by omega)
      rw [show t + 1 - 1 = t by omega] at hVt1
      rw [hVt, hVt1]
      have hpow : roundK g θ ^ t = roundK g θ ^ (t - 1) * roundK g θ := by
        have := pow_succ (roundK g θ) (t - 1)
        rwa [show t - 1 + 1 = t by omega] at this
      rw [hpow]
      have hak : a * roundK g θ ≤ 1 := by nlinarith
      have hfac : 0 ≤ roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1) := by
        have hc0 : 0 < roundC0 a g θ := roundC0_pos (a := a) (g := g) (θ := θ) ha1 hg0
        positivity
      have h1 : (a * roundK g θ) *
          (roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1)) ≤
          1 * (roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1)) :=
        mul_le_mul_of_nonneg_right hak hfac
      calc a * (roundC0 a g θ * (R / roundD K a g θ) *
            (roundK g θ ^ (t - 1) * roundK g θ))
          = (a * roundK g θ) *
            (roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1)) := by ring
        _ ≤ 1 * (roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1)) := h1
        _ = roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1) := by ring
    · have hKt1 : t + 1 = K := by omega
      rw [hKt1, roundCandV_eq_zero, mul_zero]
      exact (roundCandV_pos ha0 ha1 hg0 hR ht).le

/-- **The sum of the later counts of the candidate plan**:
`∑_{t < K − 1} V_(t+1) = c0 C geomSum k (K − 1)`. -/
theorem roundCandV_sum_tail {K : ℕ} {a g θ R : ℝ} :
    (∑ t ∈ Finset.range (K - 1), roundCandV K a g θ R (t + 1)) =
      roundC0 a g θ * (R / roundD K a g θ) * geomSum (roundK g θ) (K - 1) := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp [geomSum]
  · have hterm : ∀ t ∈ Finset.range (K - 1),
        roundCandV K a g θ R (t + 1) =
          roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ t := by
      intro t ht
      have hlt : t + 1 < K := by have := Finset.mem_range.mp ht; omega
      rw [roundCandV_of_pos a g θ R hlt (by omega), show t + 1 - 1 = t by omega]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geomSum]

/-- **The candidate plan uses the whole stock**: for `K ≥ 1` its total use is `R`. -/
theorem roundCandV_totalUse {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hR : 0 < R) (hK : 1 ≤ K) :
    roundTotalUse a K (roundCandV K a g θ R) = R := by
  have hD : 0 < roundD K a g θ := roundD_pos (K := K) (a := a) (g := g) (θ := θ) ha0 ha1 hg0
  have hDne : roundD K a g θ ≠ 0 := hD.ne'
  rw [roundTotalUse_eq (roundCandV_eq_zero K a g θ R), roundCandV_sum_tail,
    roundCandV_zero_date a g θ R (by omega)]
  have hDval : 1 + (1 - a) * roundC0 a g θ * geomSum (roundK g θ) (K - 1) ≠ 0 := by
    simpa [roundD] using hDne
  rw [show roundD K a g θ = 1 + (1 - a) * roundC0 a g θ * geomSum (roundK g θ) (K - 1) from rfl]
  field_simp [hDval]



/-- **The tangent inequality for `x ↦ x^(−θ)`**: for `x, y > 0`,
`y^(−θ) − x^(−θ) ≥ −θ x^(−θ−1) (y − x)`. -/
theorem rpow_neg_tangent {θ x y : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hy : 0 < y) :
    -(θ * x ^ (-(θ + 1)) * (y - x)) ≤ y ^ (-θ) - x ^ (-θ) := by
  rcases le_total x y with hxy | hxy
  · have h := (rpow_neg_sub_bounds_pt hθ hx hxy).2
    linarith
  · have h := (rpow_neg_sub_bounds_pt hθ hy hxy).1
    have h' : -(θ * x ^ (-(θ + 1)) * (y - x)) = θ * x ^ (-(θ + 1)) * (x - y) := by ring
    rw [h']
    exact h

/-- **The weights of the exchange bracket in the candidate plan**: for `1 ≤ t < K`,
`g^t V_t^(−θ−1) = (1 − a) V_0^(−θ−1)`. -/
theorem roundCandV_lambda {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hθ : 0 < θ) (hR : 0 < R) {t : ℕ} (ht1 : 1 ≤ t) (ht : t < K) :
    g ^ t * roundCandV K a g θ R t ^ (-(θ + 1)) =
      (1 - a) * roundCandV K a g θ R 0 ^ (-(θ + 1)) := by
  have hK : 0 < K := by omega
  have hq : θ + 1 ≠ 0 := by linarith
  have hD : 0 < roundD K a g θ := roundD_pos ha0 ha1 hg0
  have hC : 0 < R / roundD K a g θ := div_pos hR hD
  have hc0 : 0 < roundC0 a g θ := roundC0_pos (a := a) (g := g) (θ := θ) ha1 hg0
  have hk : 0 < roundK g θ := roundK_pos hg0
  have hVt := roundCandV_of_pos a g θ R ht (by omega)
  rw [hVt, roundCandV_zero_date a g θ R hK]
  have hcpow : roundC0 a g θ ^ (-(θ + 1)) = (1 - a) / g := roundC0_inv_pow ha1 hg0 hθ
  have hkpow : (roundK g θ ^ (t - 1)) ^ (-(θ + 1)) = (g⁻¹) ^ (t - 1) := by
    rw [← Real.rpow_natCast_mul hk.le (t - 1) (-(θ + 1))]
    rw [show ((t - 1 : ℕ) : ℝ) * (-(θ + 1)) = (-(θ + 1)) * ((t - 1 : ℕ) : ℝ) by ring]
    rw [← rpow_pow_nat hk.le (t - 1), roundK_inv_pow hg0 hθ]
  have hmul : (roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1)) ^ (-(θ + 1)) =
      roundC0 a g θ ^ (-(θ + 1)) * (R / roundD K a g θ) ^ (-(θ + 1)) *
        (roundK g θ ^ (t - 1)) ^ (-(θ + 1)) := by
    rw [Real.mul_rpow (mul_pos hc0 hC).le (pow_pos hk (t - 1)).le,
      Real.mul_rpow hc0.le hC.le]
  rw [hmul, hcpow, hkpow]
  have hgpow : (g⁻¹) ^ (t - 1) = (g ^ t)⁻¹ * g := by
    rw [inv_pow]
    have hpowt : g ^ t = g ^ (t - 1) * g := by
      have := pow_succ g (t - 1)
      rwa [show t - 1 + 1 = t by omega] at this
    rw [hpowt]
    have hgne : g ≠ 0 := hg0.ne'
    have hne : g ^ (t - 1) ≠ 0 := pow_ne_zero _ hgne
    rw [mul_inv]
    field_simp [hgne, hne]
  rw [hgpow]
  field_simp [hg0.ne']


/-- **The candidate plan is least-loss when there is no ban at the start**: if
`a + g a^(θ + 1) < 1` and `R > 0`, then `roundCandV K a g θ R` is a plan and no plan has a
smaller loss. -/
theorem roundCandV_leastLoss {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hcond : a + g * a ^ (θ + 1) < 1) :
    RoundPlan K a R (roundCandV K a g θ R) ∧
      ∀ W : ℕ → ℝ, RoundPlan K a R W →
        roundLoss g θ K (roundCandV K a g θ R) ≤ roundLoss g θ K W := by
  set V := roundCandV K a g θ R with hV
  have hPlan : RoundPlan K a R V := by
    refine ⟨roundCandV_eq_zero K a g θ R, ?_, ?_, ?_⟩
    · intro t ht; exact roundCandV_pos ha0 ha1 hg0 hR ht
    · intro t ht; exact roundCandV_step ha0 ha1 hg0 hg1 hθ hcond hR ht
    · change roundTotalUse a K V ≤ R
      by_cases hK : K = 0
      · subst hK; unfold roundTotalUse; simp [hR.le]
      · have hK1 : 1 ≤ K := by omega
        rw [hV]
        rw [roundCandV_totalUse ha0 ha1 hg0 hR hK1]
  refine ⟨hPlan, fun W hW => ?_⟩
  rcases Nat.eq_zero_or_pos K with hK | hKpos
  · subst hK
    simp [roundLoss]
  have hVzero : V K = 0 := roundCandV_eq_zero K a g θ R
  -- the tangent inequality, term by term
  have hstep : ∀ t < K,
      θ * (g ^ t * V t ^ (-(θ + 1)) * (V t - W t)) ≤
        g ^ t * (W t ^ (-θ) - V t ^ (-θ)) := by
    intro t ht
    have hVt : 0 < V t := roundCandV_pos ha0 ha1 hg0 hR ht
    have hWt : 0 < W t := hW.2.1 t ht
    have h := rpow_neg_tangent (θ := θ) hθ hVt hWt
    have h' : θ * (V t ^ (-(θ + 1)) * (V t - W t)) =
        -(θ * V t ^ (-(θ + 1)) * (W t - V t)) := by ring
    have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg hg0.le t)
    calc θ * (g ^ t * V t ^ (-(θ + 1)) * (V t - W t))
        = g ^ t * (θ * (V t ^ (-(θ + 1)) * (V t - W t))) := by ring
      _ ≤ g ^ t * (W t ^ (-θ) - V t ^ (-θ)) := by
            rw [h']
            simpa [mul_assoc] using hmul
  -- the weighted sum of the differences of the counts
  set S : ℝ := (V 0 - W 0) + (1 - a) *
    ∑ t ∈ Finset.range (K - 1), (V (t + 1) - W (t + 1)) with hSdef
  have hS : S = roundTotalUse a K V - roundTotalUse a K W := by
    rw [roundTotalUse_eq hVzero, roundTotalUse_eq hW.1]
    unfold S
    simp only [Finset.sum_sub_distrib]
    ring
  have hSnonneg : 0 ≤ S := by
    rw [hS, roundCandV_totalUse ha0 ha1 hg0 hR hKpos]
    have hWuse : roundTotalUse a K W ≤ R := hW.2.2.2
    linarith
  have hlam_sum : (∑ t ∈ Finset.range K, g ^ t * V t ^ (-(θ + 1)) * (V t - W t)) =
      V 0 ^ (-(θ + 1)) * S := by
    have hK' : K = (K - 1) + 1 := by omega
    rw [hK', Finset.sum_range_succ']
    have hf0 : g ^ (0 : ℕ) * V 0 ^ (-(θ + 1)) * (V 0 - W 0) =
        V 0 ^ (-(θ + 1)) * (V 0 - W 0) := by simp
    rw [hf0]
    have hft : ∀ t ∈ Finset.range (K - 1),
        g ^ (t + 1) * V (t + 1) ^ (-(θ + 1)) * (V (t + 1) - W (t + 1)) =
          (1 - a) * V 0 ^ (-(θ + 1)) * (V (t + 1) - W (t + 1)) := by
      intro t ht
      have hlt : t + 1 < K := by have := Finset.mem_range.mp ht; omega
      rw [roundCandV_lambda ha0 ha1 hg0 hθ hR (t := t + 1) (by omega) hlt]
    rw [Finset.sum_congr rfl hft, ← Finset.mul_sum]
    unfold S
    ring
  -- combine
  have hsum_step := Finset.sum_le_sum (fun t ht => hstep t (Finset.mem_range.mp ht))
  have hdiff : roundLoss g θ K W - roundLoss g θ K V =
      ∑ t ∈ Finset.range K, g ^ t * (W t ^ (-θ) - V t ^ (-θ)) := by
    unfold roundLoss
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have hθsum : (∑ t ∈ Finset.range K,
      θ * (g ^ t * V t ^ (-(θ + 1)) * (V t - W t))) =
      θ * (V 0 ^ (-(θ + 1)) * S) := by
    rw [← Finset.mul_sum, hlam_sum]
  have hnonneg : 0 ≤ roundLoss g θ K W - roundLoss g θ K V := by
    rw [hdiff]
    refine le_trans ?_ hsum_step
    rw [hθsum]
    have hV0pow : 0 < V 0 ^ (-(θ + 1)) :=
      Real.rpow_pos_of_pos (roundCandV_pos ha0 ha1 hg0 hR (by omega)) _
    exact mul_nonneg hθ.le (mul_nonneg hV0pow.le hSnonneg)
  linarith

/-- **Existence of a least-loss plan when there is no ban at the start**. -/
theorem exists_leastLossRoundPlan_of_noBan {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R)
    (hcond : a + g * a ^ (θ + 1) < 1) :
    ∃ V : ℕ → ℝ, RoundPlan K a R V ∧
      ∀ W : ℕ → ℝ, RoundPlan K a R W → roundLoss g θ K V ≤ roundLoss g θ K W :=
  ⟨roundCandV K a g θ R, roundCandV_leastLoss ha0 ha1 hg0 hg1 hθ hR hcond⟩


/-- **Every date uses something in the candidate plan when there is no ban**:
`0 < V_t − a V_(t+1)` for `t < K`. -/
theorem roundCandV_use_pos {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hcond : a + g * a ^ (θ + 1) < 1)
    {t : ℕ} (ht : t < K) :
    0 < roundCandV K a g θ R t - a * roundCandV K a g θ R (t + 1) := by
  have hD : 0 < roundD K a g θ := roundD_pos ha0 ha1 hg0
  have hC : 0 < R / roundD K a g θ := div_pos hR hD
  have hc0 : 0 < roundC0 a g θ := roundC0_pos (a := a) (g := g) (θ := θ) ha1 hg0
  have hk0 : 0 < roundK g θ := roundK_pos hg0
  have hk1 : roundK g θ < 1 := roundK_lt_one hg0 hg1 hθ
  have hac0_le : a * roundC0 a g θ ≤ 1 := roundCandV_step_zero ha0 ha1 hg0 hθ hcond
  have hcond' : a ^ (θ + 1) * g < 1 - a := by
    have := hcond
    rw [mul_comm g (a ^ (θ + 1))] at this
    linarith
  have hpowlt : (a * roundC0 a g θ) ^ (θ + 1) < 1 := by
    rw [Real.mul_rpow ha0.le hc0.le, roundC0_pow ha1 hg0 hθ, mul_div_assoc',
      div_lt_one (sub_pos.2 ha1)]
    exact hcond'
  have hac0_lt : a * roundC0 a g θ < 1 := by
    rcases lt_or_eq_of_le hac0_le with h | h
    · exact h
    · exfalso
      rw [h, Real.one_rpow] at hpowlt
      linarith
  by_cases ht0 : t = 0
  · subst ht0
    by_cases hK1 : K = 1
    · subst hK1
      rw [roundCandV_eq_zero, mul_zero, sub_zero]
      rw [roundCandV_zero_date a g θ R (by omega)]
      exact hC
    · have h1 : 1 < K := by omega
      have hV1 : roundCandV K a g θ R 1 =
          roundC0 a g θ * (R / roundD K a g θ) := by
        rw [roundCandV_of_pos a g θ R h1 (by norm_num)]
        simp
      rw [roundCandV_zero_date a g θ R (by omega), hV1]
      have hfac : 0 < (R / roundD K a g θ) * (1 - a * roundC0 a g θ) :=
        mul_pos hC (by linarith)
      nlinarith [hfac]
  · have ht1 : 1 ≤ t := by omega
    by_cases hnext : t + 1 < K
    · have hVt := roundCandV_of_pos a g θ R ht ht0
      have hVt1 := roundCandV_of_pos a g θ R hnext (by omega)
      rw [hVt, hVt1]
      have hpow : roundK g θ ^ (t + 1 - 1) = roundK g θ ^ (t - 1) * roundK g θ := by
        rw [show t + 1 - 1 = t by omega]
        have := pow_succ (roundK g θ) (t - 1)
        rwa [show t - 1 + 1 = t by omega] at this
      rw [hpow]
      have hak : a * roundK g θ < 1 := by nlinarith
      have hpos : 0 < roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1) := by
        positivity
      have hfac : 0 < roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1) *
          (1 - a * roundK g θ) := mul_pos hpos (by linarith)
      nlinarith [hfac]
    · have hKt1 : t + 1 = K := by omega
      rw [hKt1, roundCandV_eq_zero, mul_zero, sub_zero]
      exact roundCandV_pos ha0 ha1 hg0 hR ht

/-- **The stock left from date `1` in the candidate least-loss plan**: when `K ≥ 2` and there is no
ban, the use from date `1` to date `K − 1` is
`V_1 ((1 − a k) geomSum k (K − 2) + k^(K − 2))`, so `V_1` is that share of the stock left. -/
theorem roundCandV_stock_tail {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hcond : a + g * a ^ (θ + 1) < 1) (hK : 2 ≤ K) :
    (∑ t ∈ Finset.range (K - 1),
        (roundCandV K a g θ R (1 + t) - a * roundCandV K a g θ R (1 + t + 1))) =
      roundCandV K a g θ R 1 *
        ((1 - a * roundK g θ) * geomSum (roundK g θ) (K - 2) +
          roundK g θ ^ (K - 2)) := by
  have hleast := roundCandV_leastLoss (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hcond
  have h := roundStock_tail_geom (K := K) (a := a) (R := R) (g := g) (θ := θ)
    (V := roundCandV K a g θ R)
    hleast.1 hleast.2 hθ ha0 ha1 hg0
    (s := 0) (by omega) (fun t _ ht => roundCandV_use_pos ha0 ha1 hg0 hg1 hθ hR hcond ht)
  have hK2 : K - (0 + 1) - 1 = K - 2 := by omega
  simpa only [Nat.zero_add, hK2, roundK] using h


/-- **The share of the least-loss plan in the no-ban regime as the horizon grows**: for fixed
parameters with `a + g a^(θ + 1) < 1` and `R > 0`, in the least-loss plan `roundCandV (M + 2) a g θ R`
the count at date `1` divided by the stock used from date `1` on tends to `(1 − k)/(1 − a k)` as
`M → ∞`. -/
theorem roundCandV_share_tendsto {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hcond : a + g * a ^ (θ + 1) < 1) :
    Tendsto (fun M : ℕ => roundCandV (M + 2) a g θ R 1 /
      (∑ t ∈ Finset.range (M + 2 - 1),
        (roundCandV (M + 2) a g θ R (1 + t) -
          a * roundCandV (M + 2) a g θ R (1 + t + 1))))
      atTop (nhds ((1 - roundK g θ) / (1 - a * roundK g θ))) := by
  have hk0 : 0 < roundK g θ := roundK_pos hg0
  have hk1 : roundK g θ < 1 := roundK_lt_one hg0 hg1 hθ
  have hak : a * roundK g θ < 1 := by nlinarith
  have hlim := roundShare_tendsto (a := a) (k := roundK g θ) hak hk0.le hk1
  refine hlim.congr fun M => ?_
  have hK2 : 2 ≤ M + 2 := by omega
  rw [roundCandV_stock_tail ha0 ha1 hg0 hg1 hθ hR hcond hK2]
  have h1 : roundCandV (M + 2) a g θ R 1 ≠ 0 :=
    (roundCandV_pos ha0 ha1 hg0 hR (by omega)).ne'
  rw [show M + 2 - 2 = M by omega]
  field_simp [h1]


/-- **One round**: for `K = 1` the candidate plan is least-loss (there is no ban condition in one
round): `V_0 = R`, `V_1 = 0`. -/
theorem roundCandV_leastLoss_one {a g θ R : ℝ} (hθ : 0 < θ) (hR : 0 < R) :
    RoundPlan 1 a R (roundCandV 1 a g θ R) ∧
      ∀ W : ℕ → ℝ, RoundPlan 1 a R W →
        roundLoss g θ 1 (roundCandV 1 a g θ R) ≤ roundLoss g θ 1 W := by
  have hV0 : roundCandV 1 a g θ R 0 = R := by
    unfold roundCandV
    simp [roundD, geomSum]
  have hV1 : roundCandV 1 a g θ R 1 = 0 := roundCandV_eq_zero 1 a g θ R
  refine ⟨⟨roundCandV_eq_zero 1 a g θ R, ?_, ?_, ?_⟩, ?_⟩
  · intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    rw [hV0]
    exact hR
  · intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    rw [hV0, hV1, mul_zero]
    exact hR.le
  · change roundTotalUse a 1 (roundCandV 1 a g θ R) ≤ R
    unfold roundTotalUse
    simp [hV0, hV1]
  · intro W hW
    have hW1 : W 1 = 0 := hW.1
    have hW0 : 0 < W 0 := hW.2.1 0 (by omega)
    have hbudget : W 0 - a * W 1 ≤ R := by
      have h := hW.2.2.2
      simpa [Finset.sum_range_succ] using h
    have hW0le : W 0 ≤ R := by rw [hW1] at hbudget; linarith
    have hlhs : roundLoss g θ 1 (roundCandV 1 a g θ R) = R ^ (-θ) := by
      unfold roundLoss
      simp [hV0]
    have hrhs : roundLoss g θ 1 W = W 0 ^ (-θ) := by
      unfold roundLoss
      simp
    rw [hlhs, hrhs]
    exact Real.rpow_le_rpow_of_nonpos hW0 hW0le (by linarith)


/-- **The plan of two rounds that uses nothing at the first date and all at the second**:
`V_0 = a R`, `V_1 = R`, `V_2 = 0`. -/
noncomputable def roundBanV2 (a R : ℝ) : ℕ → ℝ :=
  fun t => if t = 0 then a * R else if t = 1 then R else 0

theorem roundBanV2_plan {a R : ℝ} (ha0 : 0 < a) (hR : 0 < R) :
    RoundPlan 2 a R (roundBanV2 a R) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [roundBanV2]
  · intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · simp [roundBanV2]; exact mul_pos ha0 hR
    · simp [roundBanV2]; exact hR
  · intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · simp [roundBanV2]
    · simp [roundBanV2]
      exact hR.le
  · change roundTotalUse a 2 (roundBanV2 a R) ≤ R
    unfold roundTotalUse
    simp [Finset.sum_range_succ, roundBanV2]

/-- **The ban criterion in two rounds**: the plan that uses nothing at date `0` and all at date
`1` is least-loss exactly if `1 ≤ a + g a^(θ + 1)` (that is `γ_h^ζ + γ_r γ_h^(ζ+η) ≥ 1`). -/
theorem roundBanV2_leastLoss_iff {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hθ : 0 < θ) (hR : 0 < R) :
    (∀ W : ℕ → ℝ, RoundPlan 2 a R W →
      roundLoss g θ 2 (roundBanV2 a R) ≤ roundLoss g θ 2 W) ↔
      1 ≤ a + g * a ^ (θ + 1) := by
  constructor
  · intro hleast
    exact roundBan_first (roundBanV2_plan ha0 hR) hleast hθ ha0 ha1 hg0 (by norm_num)
      (by simp [roundBanV2]) (by simp [roundBanV2, hR])
  · intro hcond W hW
    set V := roundBanV2 a R with hV
    have hV0 : V 0 = a * R := by simp [hV, roundBanV2]
    have hV1 : V 1 = R := by simp [hV, roundBanV2]
    have hV2 : V 2 = 0 := by simp [hV, roundBanV2]
    have hV0pos : 0 < V 0 := by rw [hV0]; exact mul_pos ha0 hR
    have hV1pos : 0 < V 1 := by rw [hV1]; exact hR
    have hstep : ∀ t < 2,
        θ * (g ^ t * V t ^ (-(θ + 1)) * (V t - W t)) ≤
          g ^ t * (W t ^ (-θ) - V t ^ (-θ)) := by
      intro t ht
      have hVt : 0 < V t := by
        have ht' : t = 0 ∨ t = 1 := by omega
        rcases ht' with rfl | rfl
        · exact hV0pos
        · exact hV1pos
      have hWt : 0 < W t := hW.2.1 t ht
      have h := rpow_neg_tangent (θ := θ) hθ hVt hWt
      have h' : θ * (V t ^ (-(θ + 1)) * (V t - W t)) =
          -(θ * V t ^ (-(θ + 1)) * (W t - V t)) := by ring
      have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg hg0.le t)
      calc θ * (g ^ t * V t ^ (-(θ + 1)) * (V t - W t))
          = g ^ t * (θ * (V t ^ (-(θ + 1)) * (V t - W t))) := by ring
        _ ≤ g ^ t * (W t ^ (-θ) - V t ^ (-θ)) := by
              rw [h']
              simpa [mul_assoc] using hmul
    -- the weight at date `1` is at least `(1 − a)` times the weight at date `0`
    have hlam : (1 - a) * V 0 ^ (-(θ + 1)) ≤ g * V 1 ^ (-(θ + 1)) := by
      rw [hV0, hV1, Real.mul_rpow ha0.le hR.le]
      have h1 : (1 - a) * a ^ (-(θ + 1)) ≤ g := by
        have hcond' : 1 - a ≤ g * a ^ (θ + 1) := by linarith
        have hneg : 0 ≤ a ^ (-(θ + 1)) := (Real.rpow_pos_of_pos ha0 _).le
        have hmul := mul_le_mul_of_nonneg_right hcond' hneg
        have heq : g * a ^ (θ + 1) * a ^ (-(θ + 1)) = g := by
          rw [mul_assoc, ← Real.rpow_add ha0]
          rw [show θ + 1 + -(θ + 1) = 0 by ring, Real.rpow_zero, mul_one]
        rw [heq] at hmul
        exact hmul
      have hRneg : 0 ≤ R ^ (-(θ + 1)) := (Real.rpow_pos_of_pos hR _).le
      have hmul := mul_le_mul_of_nonneg_right h1 hRneg
      calc (1 - a) * (a ^ (-(θ + 1)) * R ^ (-(θ + 1)))
          = (1 - a) * a ^ (-(θ + 1)) * R ^ (-(θ + 1)) := by ring
        _ ≤ g * R ^ (-(θ + 1)) := hmul
    -- the count of a plan at date `1` is at most `R`
    have hW1le : W 1 ≤ R := by
      have htot : roundTotalUse a 2 W ≤ R := hW.2.2.2
      rw [roundTotalUse_eq hW.1] at htot
      rw [show 2 - 1 = 1 by norm_num, Finset.sum_range_one] at htot
      have hs := hW.2.2.1 0 (by norm_num)
      linarith
    -- the weighted sum is nonnegative
    have hsum_nonneg : 0 ≤ ∑ t ∈ Finset.range 2, g ^ t * V t ^ (-(θ + 1)) * (V t - W t) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, one_mul, pow_one]
      have hb1 := mul_le_mul_of_nonneg_right hlam (sub_nonneg.2 hW1le)
      have hVuse : roundTotalUse a 2 V = V 0 + (1 - a) * V 1 := by
        rw [roundTotalUse_eq (K := 2) (a := a) (V := V) (by rw [hV2])]
        rw [show 2 - 1 = 1 by norm_num, Finset.sum_range_one]
      have hWuse : roundTotalUse a 2 W = W 0 + (1 - a) * W 1 := by
        rw [roundTotalUse_eq (K := 2) (a := a) (V := W) hW.1]
        rw [show 2 - 1 = 1 by norm_num, Finset.sum_range_one]
      have hVval : roundTotalUse a 2 V = R := by
        rw [hVuse, hV0, hV1]; ring
      have hWle : roundTotalUse a 2 W ≤ R := hW.2.2.2
      rw [hWuse] at hWle
      have hinner : 0 ≤ (V 0 - W 0) + (1 - a) * (V 1 - W 1) := by linarith
      have hv0pow : 0 < V 0 ^ (-(θ + 1)) := Real.rpow_pos_of_pos hV0pos _
      have hbase : 0 ≤ V 0 ^ (-(θ + 1)) * ((V 0 - W 0) + (1 - a) * (V 1 - W 1)) :=
        mul_nonneg hv0pow.le hinner
      have hbd : V 0 ^ (-(θ + 1)) * ((V 0 - W 0) + (1 - a) * (V 1 - W 1)) ≤
          V 0 ^ (-(θ + 1)) * (V 0 - W 0) + g * V 1 ^ (-(θ + 1)) * (V 1 - W 1) := by
        have hb1' : (1 - a) * V 0 ^ (-(θ + 1)) * (V 1 - W 1) ≤
            g * V 1 ^ (-(θ + 1)) * (V 1 - W 1) := hb1
        have hdecomp : V 0 ^ (-(θ + 1)) * ((V 0 - W 0) + (1 - a) * (V 1 - W 1)) =
            V 0 ^ (-(θ + 1)) * (V 0 - W 0) +
              (1 - a) * V 0 ^ (-(θ + 1)) * (V 1 - W 1) := by ring
        rw [hdecomp]
        linarith
      linarith
    -- combine
    have hdiff : roundLoss g θ 2 W - roundLoss g θ 2 V =
        ∑ t ∈ Finset.range 2, g ^ t * (W t ^ (-θ) - V t ^ (-θ)) := by
      unfold roundLoss
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    have hsum_step := Finset.sum_le_sum (fun t ht => hstep t (Finset.mem_range.mp ht))
    have hθsum : (∑ t ∈ Finset.range 2,
        θ * (g ^ t * V t ^ (-(θ + 1)) * (V t - W t))) =
        θ * (∑ t ∈ Finset.range 2, g ^ t * V t ^ (-(θ + 1)) * (V t - W t)) := by
      rw [Finset.mul_sum]
    have hnonneg : 0 ≤ roundLoss g θ 2 W - roundLoss g θ 2 V := by
      rw [hdiff]
      refine le_trans ?_ hsum_step
      rw [hθsum]
      exact mul_nonneg hθ.le hsum_nonneg
    linarith

end TwoRates

end SafeAgents
