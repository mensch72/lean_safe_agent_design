import Trial.Power.UncertainLearning

/-!
# How much averaged chances can hide: the least bound

It is uncertain which of `k` equally likely models holds. One version of a person's power averages
the chances of each goal over the models first ("chances first"). By `even_models_bits` in
`UncertainLearning.lean` this gives, for `ζ ≥ 1`, at most `(1 − 1/ζ) log₂ k` bits less than the
power that belongs to the mean of the counts.

* `even_models_least`: **this is the least bound that depends only on `ζ` and `k`.**
* `look_pays_four`: an example with numbers for `look_pays` in `UncertainLook.lean`, on a look that
  makes up for a loss.

## The example for the bound

In each model `n` doors are open, different ones in each model. If one knows the model, the count is
`1 + n`. From the averaged chances it is `1 + n k^(1 − ζ)` (`own_doors`). For many doors the
quotient of the two counts tends to `k^(ζ − 1)` (`quotient_tends`), and `1/ζ` times its logarithm is
the bound.
-/

namespace SafeAgents
open Finset WholeLow WholeAgg Filter Topology
namespace Uncertain

/-- With `n` open doors in each of `k` equally likely models, different ones in each, the count is
`1 + n` in each model and `1 + n k^(1 − ζ)` from the averaged chances.

* `k`, `hk`: the number of models; positive
* `n`: the number of open doors in each model
* `ζ`, `hζ`: the exponent for chances; not 0

The result is the two equations. A door is a pair of the model in which it is open and its number
there. -/
theorem own_doors {k : ℕ} (hk : 0 < k) (n : ℕ) {ζ : ℝ} (hζ : ζ ≠ 0) :
    (∀ m : Fin k, chanceCount ζ (fun _ => 1)
      (fun g : Fin k × Fin n => if g.1 = m then 1 else 0) = 1 + n) ∧
    chanceCount ζ (fun _ => 1)
        (fun g : Fin k × Fin n => ∑ m : Fin k, 1 / (k : ℝ) * if g.1 = m then 1 else 0) =
      1 + n * (k : ℝ) ^ (1 - ζ) := by
  obtain ⟨h1, h2⟩ := own_goals hk hζ
  have e : ∀ F : Fin k → ℝ, ∑ g : Fin k × Fin n, F g.1 = n * ∑ g, F g := fun F => by
    rw [Fintype.sum_prod_type_right]
    show ∑ _y : Fin n, ∑ x, F x = _
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor
  · intro m
    have h := h1 m
    unfold chanceCount at h ⊢
    rw [e fun g => (1 : ℝ) ^ (1 - ζ) * (if g = m then 1 else 0) ^ ζ]
    linear_combination (n : ℝ) * h
  · unfold chanceCount at h2 ⊢
    rw [e fun g => (1 : ℝ) ^ (1 - ζ) * (∑ m : Fin k, 1 / (k : ℝ) * if g = m then 1 else 0) ^ ζ]
    linear_combination (n : ℝ) * h2

/-- The quotient of `1 + n` and `1 + n q` tends to `1/q` if `n` grows.

* `q`, `hq`: a positive number

The result is the limit. -/
theorem quotient_tends {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => (1 + (n : ℝ)) / (1 + n * q)) atTop (𝓝 (1 / q)) := by
  have a : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h := (a.add_const 1).div (a.add_const q) (by simpa using hq.ne')
  rw [zero_add, zero_add] at h
  refine h.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Pi.div_apply]
  field_simp

/-- **The least bound for what averaged chances can hide.** For `ζ ≥ 1` and `k` equally likely
models, a number `B` bounds the difference between the power of the mean count and the power from
the averaged chances, whatever the goals, their volumes and their chances are, if and only if `B` is
at least `(1 − 1/ζ) log₂ k`.

* `ζ`, `hζ`: the exponent for chances; at least 1
* `k`, `hk`: the number of models; positive
* `B`: a number of bits (implicit)

The result is the equivalence. -/
theorem even_models_least {ζ : ℝ} (hζ : 1 ≤ ζ) {k : ℕ} (hk : 0 < k) {B : ℝ} :
    (∀ (G : Type) [Fintype G] (v : G → ℝ), (∀ g, 0 < v g) → ∀ c : Fin k → G → ℝ,
      (∀ m g, 0 ≤ c m g ∧ c m g ≤ 1) →
        levelI ζ (∑ m, 1 / (k : ℝ) * chanceCount ζ v (c m)) -
          levelI ζ (chanceCount ζ v fun g => ∑ m, 1 / (k : ℝ) * c m g) ≤ B) ↔
      (1 - 1 / ζ) * Real.logb 2 k ≤ B := by
  have ζ0 : 0 < ζ := one_pos.trans_le hζ
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨fun h => ?_, fun h G _ v hv c hc => ?_⟩
  · have hq : (0 : ℝ) < (k : ℝ) ^ (1 - ζ) := Real.rpow_pos_of_pos k0 _
    have h1 : Tendsto (fun n : ℕ =>
        1 / ζ * Real.logb 2 ((1 + (n : ℝ)) / (1 + n * (k : ℝ) ^ (1 - ζ)))) atTop
          (𝓝 (1 / ζ * Real.logb 2 (1 / (k : ℝ) ^ (1 - ζ)))) :=
      (((Real.continuousAt_log (one_div_pos.2 hq).ne').tendsto.comp
        (quotient_tends hq)).div_const (Real.log 2)).const_mul (1 / ζ)
    refine le_of_eq_of_le ?_ (le_of_tendsto' h1 fun n => ?_)
    · rw [one_div ((k : ℝ) ^ (1 - ζ)), ← Real.rpow_neg k0.le, Real.logb_rpow_eq_mul_logb_of_pos k0]
      field_simp
      ring
    · obtain ⟨h2, h3⟩ := own_doors hk n ζ0.ne'
      have h4 := h (Fin k × Fin n) (fun _ => 1) (fun _ => one_pos)
        (fun m g => if g.1 = m then 1 else 0) fun m g => by split_ifs <;> norm_num
      rw [h3, sum_congr rfl fun m _ => by rw [h2 m], sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel k0.ne', one_mul] at h4
      rw [Real.logb_div (by positivity) (by positivity), mul_sub]
      exact h4
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have h1 := (even_models_bits hζ hv (c := c) fun m g => (hc m g).1).1
    rw [Fintype.card_fin] at h1
    linarith

/-- An example with numbers, for `ζ = 2`: in each of four equally likely models the person can
surely reach one goal, another one in each. From the averaged chances the count is 1.25. If one
learns which model holds, but the chance of the goal there falls to `1/2`, the count is 1.25, too.
So a look can hide a loss.

The result is the two equations. -/
theorem look_pays_four :
    chanceCount 2 (fun _ => 1) (fun g : Fin 4 => ∑ m : Fin 4, 1 / 4 * if g = m then 1 else 0) =
        5 / 4 ∧
      ∀ m : Fin 4, chanceCount 2 (fun _ => 1) (fun g : Fin 4 => if g = m then 1 / 2 else 0) =
        5 / 4 := by
  constructor
  · have h := (own_goals (k := 4) (by norm_num) (ζ := 2) two_ne_zero).2
    norm_num at h ⊢
    exact h
  · intro m
    unfold chanceCount
    have e : ∀ g : Fin 4, (1 : ℝ) ^ ((1 : ℝ) - 2) * (if g = m then (1 / 2 : ℝ) else 0) ^ (2 : ℝ) =
        if g = m then 1 / 4 else 0 := fun g => by
      split_ifs <;> norm_num
    rw [sum_congr rfl fun g _ => e g, sum_ite_eq']
    norm_num

end Uncertain
end SafeAgents
