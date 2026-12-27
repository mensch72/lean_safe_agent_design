import Trial.Power.RemarksLevels
import Trial.Power.UncertainLearning

/-!
# Small facts about uncertain models and about the rates of time

* **`two_doors`**: a person can surely get through one door in one model, and surely through another
  one in another model, with even chances for the models. In each model the count is 2, but from the
  averaged chances it is `1 + 2 · 2^(−ζ)`. This is 2 only for `ζ = 1` (`two_doors_iff`); for `ζ = 2`
  the power is 0.29 bits instead of 0.5 (`two_doors_bits`).
* **`seenCount_eq`**: if the situations of a world are what has been seen so far, the count of the
  note takes the averaged chances of the paths, so it counts as "chances first" does.
* **`model_drawn_first`**: if nature draws the model in a first move that takes no time, and the
  persons are not told, the rule for long-term power gives the mean of the order `η` over the
  models.
* `rates_add`: if the world of a person ends at a constant rate, this rate adds to the rate of the
  discount.
* `still_game`: two persons with 3 goals each that hold, against one with 2 and one with 8. Which of
  the two has more aggregate power can be turned round by a game that stands still in which each has
  4 goals that hold, if the aggregate is `n⁻¹ + n⁻²` summed over the numbers `n` of goals and turned
  round.
-/

namespace SafeAgents.Remarks

open Finset Uncertain

/-- **Two models, two doors.** In the model `m` the person can surely reach the goal `m` and not the
other one. All volumes are 1.

* `ζ`, `hζ`: the exponent of the count, not 0 (`ζ` implicit)

The result: the count is 2 in each model, and it is `1 + 2 · 2^(−ζ)` from the averaged chances if
both models have the probability 1/2. -/
theorem two_doors {ζ : ℝ} (hζ : ζ ≠ 0) :
    (∀ m : Bool, chanceCount ζ (fun _ : Bool => 1) (fun g => if m = g then 1 else 0) = 2) ∧
    chanceCount ζ (fun _ : Bool => 1) (fun g => ∑ m : Bool, 1 / 2 * if m = g then 1 else 0) =
      1 + 2 * 2 ^ (-ζ) := by
  constructor
  · intro m
    rw [chanceCount, Fintype.sum_bool]
    cases m <;> simp [Real.zero_rpow hζ] <;> norm_num
  · rw [chanceCount, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    have h : (1 / 2 : ℝ) ^ ζ = 2 ^ (-ζ) := by
      rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
    simp only [ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false, mul_one, mul_zero,
      add_zero, zero_add, Real.one_rpow, one_mul, h]
    ring

/-- **The two counts agree only for `ζ = 1`.**

* `ζ`: the exponent of the count

The result is the equivalence. -/
theorem two_doors_iff (ζ : ℝ) : 1 + 2 * (2 : ℝ) ^ (-ζ) = 2 ↔ ζ = 1 := by
  constructor
  · intro h
    have h1 : (2 : ℝ) ^ (1 + -ζ) = 2 ^ (0 : ℝ) := by
      rw [Real.rpow_add two_pos, Real.rpow_one, Real.rpow_zero]
      linarith
    have := (Real.strictMono_rpow_of_base_gt_one one_lt_two).injective h1
    linarith
  · rintro rfl
    norm_num

/-- **The example in bits for `ζ = 2`.**

The result: the power is 0.29 bits from the averaged chances, up to 0.005, and it is 0.5 bits in
each model. -/
theorem two_doors_bits : |levelI 2 (1 + 2 * 2 ^ (-2 : ℝ)) - 0.29| ≤ 0.005 ∧ levelI 2 2 = 0.5 := by
  constructor
  · have h := (logb_between (x := 1.5) (n := 100) (p := 58) (q := 59) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num))
    rw [levelI, show (1 + 2 * 2 ^ (-2 : ℝ) : ℝ) = 1.5 by norm_num]
    norm_num at h ⊢
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [levelI, Real.logb_self_eq_one one_lt_two]
    norm_num

/-- **What can be seen on the way**, if the model is uncertain: a finite tree with the chances of
each next sight in each model.

* `M`: the models

The result is a type. -/
inductive Paths (M : Type) : Type 1
  /-- nothing more is seen -/
  | stop : Paths M
  /-- one of finitely many sights comes next

  * `Y`, `[Fintype Y]`: the sights, finitely many
  * `v`: the volume of each sight
  * `q`: its chance in each model
  * `next`: what can be seen after it -/
  | move (Y : Type) [Fintype Y] (v : Y → ℝ) (q : Y → M → ℝ) (next : Y → Paths M) : Paths M

variable {M : Type} [Fintype M]

/-- **The count, if a situation is what has been seen so far.** The chance of a sight is its average
over the models, with the probabilities that the models have by then, and these are updated by
Bayes' rule.

* `M`: the models (implicit)
* `[Fintype M]`: there are finitely many models
* `ζ`: the exponent of the count
* the next argument: what can be seen on the way
* the last argument: the present probability of each model

The result is `1 + ∑_y v_y^(1−ζ) p(y)^ζ (count after y)`. -/
noncomputable def seenCount (ζ : ℝ) : Paths M → (M → ℝ) → ℝ
  | .stop, _ => 1
  | @Paths.move _ _ _ v q next, p => 1 + ∑ y, v y ^ (1 - ζ) * (∑ m, p m * q y m) ^ ζ *
      seenCount ζ (next y) fun m => p m * q y m / ∑ k, p k * q y k

/-- **The count from the averaged chances of whole paths**, as "chances first" counts.

* `M`: the models (implicit)
* `[Fintype M]`: there are finitely many models
* `ζ`: the exponent of the count
* the next argument: what can be seen on the way
* the last argument: for each model its probability times the chance of the path so far in it

The result is the sum over all paths, the empty one included, of `(averaged chance)^ζ`, times
`v^(1−ζ)` for each sight on the path. -/
noncomputable def pathCount (ζ : ℝ) : Paths M → (M → ℝ) → ℝ
  | .stop, c => (∑ m, c m) ^ ζ
  | @Paths.move _ _ _ v q next, c => (∑ m, c m) ^ ζ +
      ∑ y, v y ^ (1 - ζ) * pathCount ζ (next y) fun m => c m * q y m

omit [Fintype M] in
/-- The chances in the tree are not negative.

* `M`: the models (implicit)
* the last argument: what can be seen on the way

The result is a proposition. -/
def Paths.Ok : Paths M → Prop
  | .stop => True
  | @Paths.move _ _ _ _ q next => (∀ y m, 0 ≤ q y m) ∧ ∀ y, (next y).Ok

/-- The count from the averaged chances of the paths, for weights of the models that need not add up
to 1.

* `M`, `[Fintype M]`: the models, finitely many (`M` implicit)
* `ζ`, `hζ`: the exponent of the count, not 0 (`ζ` implicit)
* `T`: what can be seen on the way (implicit); the next argument: its chances are not negative
* the last two arguments: the weight of each model, not negative

The result: it is the `ζ`-th power of the sum of the weights, times `seenCount` for the weights
divided by their sum. -/
theorem pathCount_eq {ζ : ℝ} (hζ : ζ ≠ 0) : ∀ {T : Paths M}, T.Ok → ∀ c : M → ℝ, (∀ m, 0 ≤ c m) →
    pathCount ζ T c = (∑ m, c m) ^ ζ * seenCount ζ T fun m => c m / ∑ k, c k
  | .stop, _, c, _ => by rw [pathCount, seenCount, mul_one]
  | @Paths.move _ Y _ v q next, hT, c, hc => by
    have hs : 0 ≤ ∑ m, c m := sum_nonneg fun m _ => hc m
    have ih : ∀ y, pathCount ζ (next y) (fun m => c m * q y m) =
        (∑ m, c m * q y m) ^ ζ * seenCount ζ (next y) fun m => c m * q y m / ∑ k, c k * q y k :=
      fun y => pathCount_eq hζ (hT.2 y) _ fun m => mul_nonneg (hc m) (hT.1 y m)
    rw [pathCount, seenCount, mul_add, mul_one, mul_sum]
    refine congrArg _ (sum_congr rfl fun y _ => ?_)
    rw [ih y]
    rcases hs.eq_or_lt with h0 | h0
    · have hz : ∀ m, c m = 0 := fun m => (sum_eq_zero_iff_of_nonneg fun m _ => hc m).1 h0.symm m
        (mem_univ m)
      simp [hz, Real.zero_rpow hζ]
    · have e1 : ∑ m, c m / (∑ k, c k) * q y m = (∑ m, c m * q y m) / ∑ k, c k := by
        rw [sum_div]
        exact sum_congr rfl fun m _ => by ring
      have hq : 0 ≤ ∑ m, c m * q y m := sum_nonneg fun m _ => mul_nonneg (hc m) (hT.1 y m)
      have e2 : (fun m => c m / (∑ k, c k) * q y m / ∑ j, c j / (∑ k, c k) * q y j) =
          fun m => c m * q y m / ∑ k, c k * q y k := funext fun m => by
        rw [e1]
        field_simp
      rw [e2, e1, Real.div_rpow hq hs]
      have h1 : (∑ m, c m) ^ ζ ≠ 0 := (Real.rpow_pos_of_pos h0 ζ).ne'
      field_simp

/-- **If a situation is what has been seen so far, the count takes the averaged chances of the
paths**, so it counts as "chances first" does.

* `M`, `[Fintype M]`: the models, finitely many (`M` implicit)
* `ζ`, `hζ`: the exponent of the count, not 0 (`ζ` implicit)
* `T`, `hT`: what can be seen on the way, with chances that are not negative (`T` implicit)
* `p`, `hp`: the probability of each model (`p` implicit)

The result is the equation. -/
theorem seenCount_eq {ζ : ℝ} (hζ : ζ ≠ 0) {T : Paths M} (hT : T.Ok) {p : M → ℝ} (hp : IsLaw p) :
    seenCount ζ T p = pathCount ζ T p := by
  rw [pathCount_eq hζ hT p hp.1, hp.2, Real.one_rpow, one_mul]
  simp only [div_one]

/-- **If nature draws the model in a first move that takes no time, the rule for long-term power
gives the mean of the order `η` over the models**: "models last" with `lam = η`.

* `M`, `[Fintype M]`: the models, finitely many (`M` implicit)
* `η`: the exponent of long-term power
* `ω`: its rate of time
* `κ`: its factor for the present
* `P`: the present aggregate power, which plays no part here
* `p`: the probability of each model
* `L`: the long-term power in each model

The result: the value of the rule for a first move with the wait 0 is `levelP η p L`. -/
theorem model_drawn_first (η ω κ P : ℝ) (p L : M → ℝ) :
    levelL η (∑ m, p m * (κ * (1 - expFactor ω 0) * 2 ^ (-(η * P)) +
      expFactor ω 0 * 2 ^ (-(η * L m)))) = levelP η p L := by
  have e : expFactor ω 0 = 1 := by simp [expFactor]
  simp only [e, sub_self, mul_zero, zero_mul, zero_add, one_mul]
  rfl

/-- **The rate at which a world ends adds to the rate of the discount.**

* `ω`: the rate of the discount
* `lam`: the constant rate at which the world ends, so that it lasts for the time `d` with the
  chance `e^(−lam d)`
* `μ`: the weights of the waiting times

The result: the mean discount times the chance that the world lasts is the mean discount with the
rate `ω + lam`. -/
theorem rates_add (ω lam : ℝ) (μ : Meas ℝ ℝ) :
    Meas.expect μ (fun d => expFactor ω d * expFactor lam d) =
      Meas.expect μ fun d => expFactor (ω + lam) d := by
  refine congrArg _ (funext fun d => ?_)
  rw [expFactor, expFactor, expFactor, ← Real.exp_add]
  congr 1
  ring

/-- **An order of the aggregate that a game that stands still turns round.** For a person with `n`
goals that hold take `f(n) = 1/n + 1/n²`; more power for all means a smaller sum of these numbers.

The result: two persons with 3 goals each have more than one with 2 and one with 8. With 4 times as
many goals it is the other way round. -/
theorem still_game : let f : ℝ → ℝ := fun n => 1 / n + 1 / n ^ 2
    f 3 + f 3 < f 2 + f 8 ∧ f (4 * 2) + f (4 * 8) < f (4 * 3) + f (4 * 3) := by
  norm_num

end SafeAgents.Remarks
