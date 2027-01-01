import Trial.Rules.RoughCapThreeBridge
import Trial.Rules.RoughCapThreeUpper
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace SafeAgents.Rough.Cap3.ExponentRegularityM8

open scoped Real NNReal Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-- Softmax weights in logarithmic coordinates, with nonnegative exponent `r`. -/
noncomputable def expWeight (t : Finset A) (r : ℝ) (x : A → ℝ) (a : A) : ℝ :=
  Real.exp (-r * x a) / ∑ b ∈ t, Real.exp (-r * x b)

/-- The weighted mean of the log-coordinates. -/
noncomputable def expWeightMean (t : Finset A) (r : ℝ) (x : A → ℝ) : ℝ :=
  ∑ a ∈ t, expWeight t r x a * x a

lemma expWeight_pos (t : Finset A) (ht : t.Nonempty) (r : ℝ) (x : A → ℝ)
    {a : A} (ha : a ∈ t) : 0 < expWeight t r x a := by
  unfold expWeight
  exact div_pos (Real.exp_pos _)
    (sum_pos (fun b _ => Real.exp_pos _) ht)

lemma sum_expWeight (t : Finset A) (ht : t.Nonempty) (r : ℝ) (x : A → ℝ) :
    ∑ a ∈ t, expWeight t r x a = 1 := by
  have hZ : 0 < ∑ b ∈ t, Real.exp (-r * x b) :=
    sum_pos (fun b _ => Real.exp_pos _) ht
  simp only [expWeight]
  rw [← sum_div]
  exact div_self hZ.ne'

lemma expWeight_le_one (t : Finset A) (ht : t.Nonempty) (r : ℝ) (x : A → ℝ)
    {a : A} (ha : a ∈ t) : expWeight t r x a ≤ 1 := by
  have h := single_le_sum (f := fun b => expWeight t r x b)
    (fun b _ => (expWeight_pos t ht r x (a := b) (by assumption)).le) ha
  rw [sum_expWeight t ht r x] at h
  exact h

lemma hasDerivAt_expWeight (t : Finset A) (ht : t.Nonempty) (x : A → ℝ) (a : A)
    (r : ℝ) :
    HasDerivAt (fun r => expWeight t r x a)
      (expWeight t r x a * (expWeightMean t r x - x a)) r := by
  have hterm (b : A) : HasDerivAt (fun r : ℝ => Real.exp (-r * x b))
      (-x b * Real.exp (-r * x b)) r := by
    have hlin : HasDerivAt (fun r : ℝ => -r * x b) (-x b) r := by
      have h := (hasDerivAt_id r).const_mul (-x b)
      convert h using 1
      · funext y
        simp only [id_eq]
        ring
      · ring
    simpa only [mul_comm] using hlin.exp
  have hZ : HasDerivAt (fun r : ℝ => ∑ b ∈ t, Real.exp (-r * x b))
      (∑ b ∈ t, -x b * Real.exp (-r * x b)) r := by
    have h := HasDerivAt.sum (u := t) (fun b _ => hterm b)
    convert h using 1
    funext y
    simp
  have hZne : (∑ b ∈ t, Real.exp (-r * x b)) ≠ 0 :=
    (sum_pos (fun b _ => Real.exp_pos _) ht).ne'
  have hmean : expWeightMean t r x =
      (∑ b ∈ t, Real.exp (-r * x b) * x b) /
        (∑ b ∈ t, Real.exp (-r * x b)) := by
    unfold expWeightMean expWeight
    calc
      (∑ a ∈ t, Real.exp (-r * x a) / (∑ b ∈ t, Real.exp (-r * x b)) * x a) =
          ∑ a ∈ t, (Real.exp (-r * x a) * x a) /
            (∑ b ∈ t, Real.exp (-r * x b)) := by
              apply sum_congr rfl
              intro b _
              ring
      _ = _ := by rw [sum_div]
  have hZderiv : (∑ b ∈ t, -x b * Real.exp (-r * x b)) =
      -(∑ b ∈ t, Real.exp (-r * x b) * x b) := by
    calc
      (∑ b ∈ t, -x b * Real.exp (-r * x b)) =
          ∑ b ∈ t, -(Real.exp (-r * x b) * x b) := by
            apply sum_congr rfl
            intro b _
            ring
      _ = _ := by rw [sum_neg_distrib]
  have h := (hterm a).div hZ hZne
  change HasDerivAt
    ((fun r : ℝ => Real.exp (-r * x a)) /
      (fun r : ℝ => ∑ b ∈ t, Real.exp (-r * x b)))
    (expWeight t r x a * (expWeightMean t r x - x a)) r
  convert h using 1
  rw [hmean, hZderiv]
  simp only [expWeight, neg_mul]
  field_simp [hZne]
  ring

end SafeAgents.Rough.Cap3.ExponentRegularityM8
