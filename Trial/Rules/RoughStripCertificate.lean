import Trial.Rules.RoughLogMeanBound
import Trial.Rules.RoughExpInterval
import Trial.Rules.RoughGenericCapTransfer
import Trial.Rules.RoughGenericCollapse

/-!
# A rational tangent/Bernstein certificate for the bounded strip

On each x-interval, convexity gives lower tangents for exp(x) and exp(-x).
Their rational base values are rounded-down scaled Taylor lower bounds.
After normalization to a box, the resulting polynomial has bidegree (1,2).
Every leaf below has nonnegative tensor-Bernstein coefficients; `positivity`
proves the displayed weighted sum nonnegative and `nlinarith` checks its
ring identity with the certificate.  The Python generator is in this directory.
-/

namespace SafeAgents.Rough.StripBoxes

open SafeAgents.Rough SafeAgents.Rough.CoordinateBridge
open Hierarchy Constrained OpenHier Finset
open scoped Real
open Set

lemma pow_taylorLower_le_exp {y : ℝ} {k n : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hy : |y / (k : ℝ)| ≤ 1)
    (hlower : 0 ≤ SafeAgents.Rough.ExpInterval.taylorLower n (y / (k : ℝ))) :
    (SafeAgents.Rough.ExpInterval.taylorLower n (y / (k : ℝ))) ^ k ≤ Real.exp y := by
  rw [SafeAgents.Rough.ExpInterval.exp_eq_exp_div_pow y hk]
  exact pow_le_pow_left₀ hlower
    (SafeAgents.Rough.ExpInterval.taylorLower_le_exp hy hn) k

lemma tangent_lower_of_le {m e x : ℝ} (he : e ≤ Real.exp m)
    (hfactor : 0 ≤ 1 + x - m) : e * (1 + x - m) ≤ Real.exp x := by
  have hmul := mul_le_mul_of_nonneg_right he hfactor
  have h := SafeAgents.Rough.ExponentialLib.exp_tangent_le m x
  have heq : 1 + (x - m) = 1 + x - m := by ring
  rw [heq] at h
  exact hmul.trans h

lemma neg_tangent_lower_of_le {m f x : ℝ} (hf : f ≤ Real.exp (-m))
    (hfactor : 0 ≤ 1 + m - x) : f * (1 + m - x) ≤ Real.exp (-x) := by
  have hmul := mul_le_mul_of_nonneg_right hf hfactor
  have h := SafeAgents.Rough.ExponentialLib.exp_tangent_le (-m) (-x)
  have heq : 1 + (-x - -m) = 1 + m - x := by ring
  rw [heq] at h
  exact hmul.trans h

lemma xbounds_0 {x : ℝ} (hx₀ : (0 : ℝ) ≤ x) (hx₁ : x ≤ (3 / 5 : ℝ)) :
    (674929 / 500000 : ℝ) * (1 + x - (3 / 10 : ℝ)) ≤ Real.exp x ∧
    (370409 / 500000 : ℝ) * (1 + (3 / 10 : ℝ) - x) ≤ Real.exp (-x) := by
  have he : (674929 / 500000 : ℝ) ≤ Real.exp (3 / 10 : ℝ) := by
    have h := pow_taylorLower_le_exp (y := (3 / 10 : ℝ)) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hf : (370409 / 500000 : ℝ) ≤ Real.exp (-((3 / 10 : ℝ))) := by
    have h := pow_taylorLower_le_exp (y := (-(3 / 10 : ℝ))) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor
  · exact tangent_lower_of_le he (by linarith)
  · exact neg_tangent_lower_of_le hf (by linarith)

lemma xbounds_1 {x : ℝ} (hx₀ : (3 / 5 : ℝ) ≤ x) (hx₁ : x ≤ (6 / 5 : ℝ)) :
    (2459603 / 1000000 : ℝ) * (1 + x - (9 / 10 : ℝ)) ≤ Real.exp x ∧
    (406569 / 1000000 : ℝ) * (1 + (9 / 10 : ℝ) - x) ≤ Real.exp (-x) := by
  have he : (2459603 / 1000000 : ℝ) ≤ Real.exp (9 / 10 : ℝ) := by
    have h := pow_taylorLower_le_exp (y := (9 / 10 : ℝ)) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hf : (406569 / 1000000 : ℝ) ≤ Real.exp (-((9 / 10 : ℝ))) := by
    have h := pow_taylorLower_le_exp (y := (-(9 / 10 : ℝ))) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor
  · exact tangent_lower_of_le he (by linarith)
  · exact neg_tangent_lower_of_le hf (by linarith)

lemma xbounds_2 {x : ℝ} (hx₀ : (0 : ℝ) ≤ x) (hx₁ : x ≤ (6 / 5 : ℝ)) :
    (911059 / 500000 : ℝ) * (1 + x - (3 / 5 : ℝ)) ≤ Real.exp x ∧
    (548811 / 1000000 : ℝ) * (1 + (3 / 5 : ℝ) - x) ≤ Real.exp (-x) := by
  have he : (911059 / 500000 : ℝ) ≤ Real.exp (3 / 5 : ℝ) := by
    have h := pow_taylorLower_le_exp (y := (3 / 5 : ℝ)) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hf : (548811 / 1000000 : ℝ) ≤ Real.exp (-((3 / 5 : ℝ))) := by
    have h := pow_taylorLower_le_exp (y := (-(3 / 5 : ℝ))) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor
  · exact tangent_lower_of_le he (by linarith)
  · exact neg_tangent_lower_of_le hf (by linarith)

lemma xbounds_3 {x : ℝ} (hx₀ : (6 / 5 : ℝ) ≤ x) (hx₁ : x ≤ (9 / 5 : ℝ)) :
    (4481689 / 1000000 : ℝ) * (1 + x - (3 / 2 : ℝ)) ≤ Real.exp x ∧
    (22313 / 100000 : ℝ) * (1 + (3 / 2 : ℝ) - x) ≤ Real.exp (-x) := by
  have he : (4481689 / 1000000 : ℝ) ≤ Real.exp (3 / 2 : ℝ) := by
    have h := pow_taylorLower_le_exp (y := (3 / 2 : ℝ)) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hf : (22313 / 100000 : ℝ) ≤ Real.exp (-((3 / 2 : ℝ))) := by
    have h := pow_taylorLower_le_exp (y := (-(3 / 2 : ℝ))) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor
  · exact tangent_lower_of_le he (by linarith)
  · exact neg_tangent_lower_of_le hf (by linarith)

lemma xbounds_4 {x : ℝ} (hx₀ : (9 / 5 : ℝ) ≤ x) (hx₁ : x ≤ (12 / 5 : ℝ)) :
    (8166169 / 1000000 : ℝ) * (1 + x - (21 / 10 : ℝ)) ≤ Real.exp x ∧
    (15307 / 125000 : ℝ) * (1 + (21 / 10 : ℝ) - x) ≤ Real.exp (-x) := by
  have he : (8166169 / 1000000 : ℝ) ≤ Real.exp (21 / 10 : ℝ) := by
    have h := pow_taylorLower_le_exp (y := (21 / 10 : ℝ)) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hf : (15307 / 125000 : ℝ) ≤ Real.exp (-((21 / 10 : ℝ))) := by
    have h := pow_taylorLower_le_exp (y := (-(21 / 10 : ℝ))) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor
  · exact tangent_lower_of_le he (by linarith)
  · exact neg_tangent_lower_of_le hf (by linarith)

lemma xbounds_5 {x : ℝ} (hx₀ : (6 / 5 : ℝ) ≤ x) (hx₁ : x ≤ (3 / 2 : ℝ)) :
    (154297 / 40000 : ℝ) * (1 + x - (27 / 20 : ℝ)) ≤ Real.exp x ∧
    (6481 / 25000 : ℝ) * (1 + (27 / 20 : ℝ) - x) ≤ Real.exp (-x) := by
  have he : (154297 / 40000 : ℝ) ≤ Real.exp (27 / 20 : ℝ) := by
    have h := pow_taylorLower_le_exp (y := (27 / 20 : ℝ)) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hf : (6481 / 25000 : ℝ) ≤ Real.exp (-((27 / 20 : ℝ))) := by
    have h := pow_taylorLower_le_exp (y := (-(27 / 20 : ℝ))) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor
  · exact tangent_lower_of_le he (by linarith)
  · exact neg_tangent_lower_of_le hf (by linarith)

lemma xbounds_6 {x : ℝ} (hx₀ : (3 / 2 : ℝ) ≤ x) (hx₁ : x ≤ (9 / 5 : ℝ)) :
    (5206979 / 1000000 : ℝ) * (1 + x - (33 / 20 : ℝ)) ≤ Real.exp x ∧
    (192049 / 1000000 : ℝ) * (1 + (33 / 20 : ℝ) - x) ≤ Real.exp (-x) := by
  have he : (5206979 / 1000000 : ℝ) ≤ Real.exp (33 / 20 : ℝ) := by
    have h := pow_taylorLower_le_exp (y := (33 / 20 : ℝ)) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hf : (192049 / 1000000 : ℝ) ≤ Real.exp (-((33 / 20 : ℝ))) := by
    have h := pow_taylorLower_le_exp (y := (-(33 / 20 : ℝ))) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor
  · exact tangent_lower_of_le he (by linarith)
  · exact neg_tangent_lower_of_le hf (by linarith)

lemma xbounds_7 {x : ℝ} (hx₀ : (9 / 5 : ℝ) ≤ x) (hx₁ : x ≤ (21 / 10 : ℝ)) :
    (7028687 / 1000000 : ℝ) * (1 + x - (39 / 20 : ℝ)) ≤ Real.exp x ∧
    (71137 / 500000 : ℝ) * (1 + (39 / 20 : ℝ) - x) ≤ Real.exp (-x) := by
  have he : (7028687 / 1000000 : ℝ) ≤ Real.exp (39 / 20 : ℝ) := by
    have h := pow_taylorLower_le_exp (y := (39 / 20 : ℝ)) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hf : (71137 / 500000 : ℝ) ≤ Real.exp (-((39 / 20 : ℝ))) := by
    have h := pow_taylorLower_le_exp (y := (-(39 / 20 : ℝ))) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor
  · exact tangent_lower_of_le he (by linarith)
  · exact neg_tangent_lower_of_le hf (by linarith)

lemma xbounds_8 {x : ℝ} (hx₀ : (21 / 10 : ℝ) ≤ x) (hx₁ : x ≤ (12 / 5 : ℝ)) :
    (1897547 / 200000 : ℝ) * (1 + x - (9 / 4 : ℝ)) ≤ Real.exp x ∧
    (105399 / 1000000 : ℝ) * (1 + (9 / 4 : ℝ) - x) ≤ Real.exp (-x) := by
  have he : (1897547 / 200000 : ℝ) ≤ Real.exp (9 / 4 : ℝ) := by
    have h := pow_taylorLower_le_exp (y := (9 / 4 : ℝ)) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hf : (105399 / 1000000 : ℝ) ≤ Real.exp (-((9 / 4 : ℝ))) := by
    have h := pow_taylorLower_le_exp (y := (-(9 / 4 : ℝ))) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor
  · exact tangent_lower_of_le he (by linarith)
  · exact neg_tangent_lower_of_le hf (by linarith)

lemma xbounds_9 {x : ℝ} (hx₀ : (21 / 10 : ℝ) ≤ x) (hx₁ : x ≤ (9 / 4 : ℝ)) :
    (1100273 / 125000 : ℝ) * (1 + x - (87 / 40 : ℝ)) ≤ Real.exp x ∧
    (14201 / 125000 : ℝ) * (1 + (87 / 40 : ℝ) - x) ≤ Real.exp (-x) := by
  have he : (1100273 / 125000 : ℝ) ≤ Real.exp (87 / 40 : ℝ) := by
    have h := pow_taylorLower_le_exp (y := (87 / 40 : ℝ)) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hf : (14201 / 125000 : ℝ) ≤ Real.exp (-((87 / 40 : ℝ))) := by
    have h := pow_taylorLower_le_exp (y := (-(87 / 40 : ℝ))) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor
  · exact tangent_lower_of_le he (by linarith)
  · exact neg_tangent_lower_of_le hf (by linarith)

lemma xbounds_10 {x : ℝ} (hx₀ : (9 / 4 : ℝ) ≤ x) (hx₁ : x ≤ (12 / 5 : ℝ)) :
    (10226679 / 1000000 : ℝ) * (1 + x - (93 / 40 : ℝ)) ≤ Real.exp x ∧
    (97783 / 1000000 : ℝ) * (1 + (93 / 40 : ℝ) - x) ≤ Real.exp (-x) := by
  have he : (10226679 / 1000000 : ℝ) ≤ Real.exp (93 / 40 : ℝ) := by
    have h := pow_taylorLower_le_exp (y := (93 / 40 : ℝ)) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hf : (97783 / 1000000 : ℝ) ≤ Real.exp (-((93 / 40 : ℝ))) := by
    have h := pow_taylorLower_le_exp (y := (-(93 / 40 : ℝ))) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor
  · exact tangent_lower_of_le he (by linarith)
  · exact neg_tangent_lower_of_le hf (by linarith)

lemma xbounds_11 {x : ℝ} (hx₀ : (9 / 4 : ℝ) ≤ x) (hx₁ : x ≤ (93 / 40 : ℝ)) :
    (246257 / 25000 : ℝ) * (1 + x - (183 / 80 : ℝ)) ≤ Real.exp x ∧
    (101519 / 1000000 : ℝ) * (1 + (183 / 80 : ℝ) - x) ≤ Real.exp (-x) := by
  have he : (246257 / 25000 : ℝ) ≤ Real.exp (183 / 80 : ℝ) := by
    have h := pow_taylorLower_le_exp (y := (183 / 80 : ℝ)) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hf : (101519 / 1000000 : ℝ) ≤ Real.exp (-((183 / 80 : ℝ))) := by
    have h := pow_taylorLower_le_exp (y := (-(183 / 80 : ℝ))) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor
  · exact tangent_lower_of_le he (by linarith)
  · exact neg_tangent_lower_of_le hf (by linarith)

lemma xbounds_12 {x : ℝ} (hx₀ : (93 / 40 : ℝ) ≤ x) (hx₁ : x ≤ (12 / 5 : ℝ)) :
    (10617461 / 1000000 : ℝ) * (1 + x - (189 / 80 : ℝ)) ≤ Real.exp x ∧
    (11773 / 125000 : ℝ) * (1 + (189 / 80 : ℝ) - x) ≤ Real.exp (-x) := by
  have he : (10617461 / 1000000 : ℝ) ≤ Real.exp (189 / 80 : ℝ) := by
    have h := pow_taylorLower_le_exp (y := (189 / 80 : ℝ)) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hf : (11773 / 125000 : ℝ) ≤ Real.exp (-((189 / 80 : ℝ))) := by
    have h := pow_taylorLower_le_exp (y := (-(189 / 80 : ℝ))) (k := 3) (n := 10)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial])
    norm_num [SafeAgents.Rough.ExpInterval.taylorLower,
      SafeAgents.Rough.ExpInterval.taylorSum, SafeAgents.Rough.ExpInterval.taylorError,
      Finset.sum_range_succ, Nat.factorial] at h
    linarith
  constructor
  · exact tangent_lower_of_le he (by linarith)
  · exact neg_tangent_lower_of_le hf (by linarith)

lemma box_0 {x u : ℝ} (hx₀ : (0 : ℝ) ≤ x) (hx₁ : x ≤ (3 / 5 : ℝ))
    (hu₀ : (0 : ℝ) ≤ u) (hu₁ : u ≤ (1 / 2 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_0 hx₀ hx₁
  have hxa : 0 ≤ x - (0 : ℝ) := by linarith
  have hxb : 0 ≤ (3 / 5 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (0 : ℝ) := by linarith
  have hud : 0 ≤ (1 / 2 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (9724503 / 250000 : ℝ) * ((3 / 5 : ℝ) - x) * ((1 / 2 : ℝ) - u) ^ 2 +
    (9724503 / 125000 : ℝ) * ((3 / 5 : ℝ) - x) * (u - (0 : ℝ)) * ((1 / 2 : ℝ) - u) +
    (146866499 / 1000000 : ℝ) * ((3 / 5 : ℝ) - x) * (u - (0 : ℝ)) ^ 2 +
    (8774077 / 250000 : ℝ) * (x - (0 : ℝ)) * ((1 / 2 : ℝ) - u) ^ 2 +
    (3774077 / 125000 : ℝ) * (x - (0 : ℝ)) * (u - (0 : ℝ)) * ((1 / 2 : ℝ) - u) +
    (73617801 / 1000000 : ℝ) * (x - (0 : ℝ)) * (u - (0 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_1 {x u : ℝ} (hx₀ : (3 / 5 : ℝ) ≤ x) (hx₁ : x ≤ (6 / 5 : ℝ))
    (hu₀ : (0 : ℝ) ≤ u) (hu₁ : u ≤ (1 / 2 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_1 hx₀ hx₁
  have hxa : 0 ≤ x - (3 / 5 : ℝ) := by linarith
  have hxb : 0 ≤ (6 / 5 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (0 : ℝ) := by linarith
  have hud : 0 ≤ (1 / 2 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (17217221 / 500000 : ℝ) * ((6 / 5 : ℝ) - x) * ((1 / 2 : ℝ) - u) ^ 2 +
    (7217221 / 250000 : ℝ) * ((6 / 5 : ℝ) - x) * (u - (0 : ℝ)) * ((1 / 2 : ℝ) - u) +
    (147008251 / 2000000 : ℝ) * ((6 / 5 : ℝ) - x) * (u - (0 : ℝ)) ^ 2 +
    (21974839 / 500000 : ℝ) * (x - (3 / 5 : ℝ)) * ((1 / 2 : ℝ) - u) ^ 2 +
    (1974839 / 250000 : ℝ) * (x - (3 / 5 : ℝ)) * (u - (0 : ℝ)) * ((1 / 2 : ℝ) - u) +
    (49205169 / 2000000 : ℝ) * (x - (3 / 5 : ℝ)) * (u - (0 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_2 {x u : ℝ} (hx₀ : (0 : ℝ) ≤ x) (hx₁ : x ≤ (6 / 5 : ℝ))
    (hu₀ : (1 / 2 : ℝ) ≤ u) (hu₁ : u ≤ (1 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_2 hx₀ hx₁
  have hxa : 0 ≤ x - (0 : ℝ) := by linarith
  have hxb : 0 ≤ (6 / 5 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (1 / 2 : ℝ) := by linarith
  have hud : 0 ≤ (1 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (17234039 / 250000 : ℝ) * ((6 / 5 : ℝ) - x) * ((1 : ℝ) - u) ^ 2 +
    (753649 / 3125 : ℝ) * ((6 / 5 : ℝ) - x) * (u - (1 / 2 : ℝ)) * ((1 : ℝ) - u) +
    (27984901 / 125000 : ℝ) * ((6 / 5 : ℝ) - x) * (u - (1 / 2 : ℝ)) ^ 2 +
    (7690809 / 1000000 : ℝ) * (x - (0 : ℝ)) * ((1 : ℝ) - u) ^ 2 +
    (1622773 / 50000 : ℝ) * (x - (0 : ℝ)) * (u - (1 / 2 : ℝ)) * ((1 : ℝ) - u) +
    (13325393 / 250000 : ℝ) * (x - (0 : ℝ)) * (u - (1 / 2 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_3 {x u : ℝ} (hx₀ : (6 / 5 : ℝ) ≤ x) (hx₁ : x ≤ (9 / 5 : ℝ))
    (hu₀ : (0 : ℝ) ≤ u) (hu₁ : u ≤ (1 / 2 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_3 hx₀ hx₁
  have hxa : 0 ≤ x - (6 / 5 : ℝ) := by linarith
  have hxb : 0 ≤ (9 / 5 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (0 : ℝ) := by linarith
  have hud : 0 ≤ (1 / 2 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (21371823 / 500000 : ℝ) * ((9 / 5 : ℝ) - x) * ((1 / 2 : ℝ) - u) ^ 2 +
    (1371823 / 250000 : ℝ) * ((9 / 5 : ℝ) - x) * (u - (0 : ℝ)) * ((1 / 2 : ℝ) - u) +
    (23697441 / 1000000 : ℝ) * ((9 / 5 : ℝ) - x) * (u - (0 : ℝ)) ^ 2 +
    (38261957 / 500000 : ℝ) * (x - (6 / 5 : ℝ)) * ((1 / 2 : ℝ) - u) ^ 2 +
    (8261957 / 250000 : ℝ) * (x - (6 / 5 : ℝ)) * (u - (0 : ℝ)) * ((1 / 2 : ℝ) - u) +
    (5114419 / 1000000 : ℝ) * (x - (6 / 5 : ℝ)) * (u - (0 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_4 {x u : ℝ} (hx₀ : (9 / 5 : ℝ) ≤ x) (hx₁ : x ≤ (12 / 5 : ℝ))
    (hu₀ : (0 : ℝ) ≤ u) (hu₁ : u ≤ (1 / 2 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_4 hx₀ hx₁
  have hxa : 0 ≤ x - (9 / 5 : ℝ) := by linarith
  have hxb : 0 ≤ (12 / 5 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (0 : ℝ) := by linarith
  have hud : 0 ≤ (1 / 2 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (37163183 / 500000 : ℝ) * ((12 / 5 : ℝ) - x) * ((1 / 2 : ℝ) - u) ^ 2 +
    (7163183 / 250000 : ℝ) * ((12 / 5 : ℝ) - x) * (u - (0 : ℝ)) * ((1 / 2 : ℝ) - u) +
    (308197 / 100000 : ℝ) * ((12 / 5 : ℝ) - x) * (u - (0 : ℝ)) ^ 2 +
    (76160197 / 500000 : ℝ) * (x - (9 / 5 : ℝ)) * ((1 / 2 : ℝ) - u) ^ 2 +
    (36160197 / 250000 : ℝ) * (x - (9 / 5 : ℝ)) * (u - (0 : ℝ)) * ((1 / 2 : ℝ) - u) +
    (640699 / 20000 : ℝ) * (x - (9 / 5 : ℝ)) * (u - (0 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_5 {x u : ℝ} (hx₀ : (6 / 5 : ℝ) ≤ x) (hx₁ : x ≤ (3 / 2 : ℝ))
    (hu₀ : (1 / 2 : ℝ) ≤ u) (hu₁ : u ≤ (3 / 4 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_5 hx₀ hx₁
  have hxa : 0 ≤ x - (6 / 5 : ℝ) := by linarith
  have hxb : 0 ≤ (3 / 2 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (1 / 2 : ℝ) := by linarith
  have hud : 0 ≤ (3 / 4 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (5394631 / 25000 : ℝ) * ((3 / 2 : ℝ) - x) * ((3 / 4 : ℝ) - u) ^ 2 +
    (1883581 / 3125 : ℝ) * ((3 / 2 : ℝ) - x) * (u - (1 / 2 : ℝ)) * ((3 / 4 : ℝ) - u) +
    (25487727 / 50000 : ℝ) * ((3 / 2 : ℝ) - x) * (u - (1 / 2 : ℝ)) ^ 2 +
    (2668049 / 25000 : ℝ) * (x - (6 / 5 : ℝ)) * ((3 / 4 : ℝ) - u) ^ 2 +
    (782499 / 3125 : ℝ) * (x - (6 / 5 : ℝ)) * (u - (1 / 2 : ℝ)) * ((3 / 4 : ℝ) - u) +
    (12645833 / 50000 : ℝ) * (x - (6 / 5 : ℝ)) * (u - (1 / 2 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_6 {x u : ℝ} (hx₀ : (3 / 2 : ℝ) ≤ x) (hx₁ : x ≤ (9 / 5 : ℝ))
    (hu₀ : (1 / 2 : ℝ) ≤ u) (hu₁ : u ≤ (3 / 4 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_6 hx₀ hx₁
  have hxa : 0 ≤ x - (3 / 2 : ℝ) := by linarith
  have hxb : 0 ≤ (9 / 5 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (1 / 2 : ℝ) := by linarith
  have hud : 0 ≤ (3 / 4 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (52662969 / 500000 : ℝ) * ((9 / 5 : ℝ) - x) * ((3 / 4 : ℝ) - u) ^ 2 +
    (24782867 / 100000 : ℝ) * ((9 / 5 : ℝ) - x) * (u - (1 / 2 : ℝ)) * ((3 / 4 : ℝ) - u) +
    (503593861 / 2000000 : ℝ) * ((9 / 5 : ℝ) - x) * (u - (1 / 2 : ℝ)) ^ 2 +
    (34955231 / 500000 : ℝ) * (x - (3 / 2 : ℝ)) * ((3 / 4 : ℝ) - u) ^ 2 +
    (206589 / 4000 : ℝ) * (x - (3 / 2 : ℝ)) * (u - (1 / 2 : ℝ)) * ((3 / 4 : ℝ) - u) +
    (159386739 / 2000000 : ℝ) * (x - (3 / 2 : ℝ)) * (u - (1 / 2 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_7 {x u : ℝ} (hx₀ : (6 / 5 : ℝ) ≤ x) (hx₁ : x ≤ (9 / 5 : ℝ))
    (hu₀ : (3 / 4 : ℝ) ≤ u) (hu₁ : u ≤ (1 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_3 hx₀ hx₁
  have hxa : 0 ≤ x - (6 / 5 : ℝ) := by linarith
  have hxb : 0 ≤ (9 / 5 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (3 / 4 : ℝ) := by linarith
  have hud : 0 ≤ (1 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (239558739 / 1000000 : ℝ) * ((9 / 5 : ℝ) - x) * ((1 : ℝ) - u) ^ 2 +
    (85605031 / 125000 : ℝ) * ((9 / 5 : ℝ) - x) * (u - (3 / 4 : ℝ)) * ((1 : ℝ) - u) +
    (63279413 / 125000 : ℝ) * ((9 / 5 : ℝ) - x) * (u - (3 / 4 : ℝ)) ^ 2 +
    (23410201 / 1000000 : ℝ) * (x - (6 / 5 : ℝ)) * ((1 : ℝ) - u) ^ 2 +
    (12295429 / 125000 : ℝ) * (x - (6 / 5 : ℝ)) * (u - (3 / 4 : ℝ)) * ((1 : ℝ) - u) +
    (15442967 / 125000 : ℝ) * (x - (6 / 5 : ℝ)) * (u - (3 / 4 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_8 {x u : ℝ} (hx₀ : (9 / 5 : ℝ) ≤ x) (hx₁ : x ≤ (21 / 10 : ℝ))
    (hu₀ : (1 / 2 : ℝ) ≤ u) (hu₁ : u ≤ (3 / 4 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_7 hx₀ hx₁
  have hxa : 0 ≤ x - (9 / 5 : ℝ) := by linarith
  have hxb : 0 ≤ (21 / 10 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (1 / 2 : ℝ) := by linarith
  have hud : 0 ≤ (3 / 4 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (16973019 / 250000 : ℝ) * ((21 / 10 : ℝ) - x) * ((3 / 4 : ℝ) - u) ^ 2 +
    (11943699 / 250000 : ℝ) * ((21 / 10 : ℝ) - x) * (u - (1 / 2 : ℝ)) * ((3 / 4 : ℝ) - u) +
    (77880381 / 1000000 : ℝ) * ((21 / 10 : ℝ) - x) * (u - (1 / 2 : ℝ)) ^ 2 +
    (31622221 / 250000 : ℝ) * (x - (9 / 5 : ℝ)) * ((3 / 4 : ℝ) - u) ^ 2 +
    (11547061 / 250000 : ℝ) * (x - (9 / 5 : ℝ)) * (u - (1 / 2 : ℝ)) * ((3 / 4 : ℝ) - u) +
    (8001979 / 1000000 : ℝ) * (x - (9 / 5 : ℝ)) * (u - (1 / 2 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_9 {x u : ℝ} (hx₀ : (21 / 10 : ℝ) ≤ x) (hx₁ : x ≤ (12 / 5 : ℝ))
    (hu₀ : (1 / 2 : ℝ) ≤ u) (hu₁ : u ≤ (3 / 4 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_8 hx₀ hx₁
  have hxa : 0 ≤ x - (21 / 10 : ℝ) := by linarith
  have hxb : 0 ≤ (12 / 5 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (1 / 2 : ℝ) := by linarith
  have hud : 0 ≤ (3 / 4 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (61831927 / 500000 : ℝ) * ((12 / 5 : ℝ) - x) * ((3 / 4 : ℝ) - u) ^ 2 +
    (20329801 / 500000 : ℝ) * ((12 / 5 : ℝ) - x) * (u - (1 / 2 : ℝ)) * ((3 / 4 : ℝ) - u) +
    (10657443 / 2000000 : ℝ) * ((12 / 5 : ℝ) - x) * (u - (1 / 2 : ℝ)) ^ 2 +
    (152581233 / 500000 : ℝ) * (x - (21 / 10 : ℝ)) * ((3 / 4 : ℝ) - u) ^ 2 +
    (144872079 / 500000 : ℝ) * (x - (21 / 10 : ℝ)) * (u - (1 / 2 : ℝ)) * ((3 / 4 : ℝ) - u) +
    (128872997 / 2000000 : ℝ) * (x - (21 / 10 : ℝ)) * (u - (1 / 2 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_10 {x u : ℝ} (hx₀ : (9 / 5 : ℝ) ≤ x) (hx₁ : x ≤ (21 / 10 : ℝ))
    (hu₀ : (3 / 4 : ℝ) ≤ u) (hu₁ : u ≤ (7 / 8 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_7 hx₀ hx₁
  have hxa : 0 ≤ x - (9 / 5 : ℝ) := by linarith
  have hxb : 0 ≤ (21 / 10 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (3 / 4 : ℝ) := by linarith
  have hud : 0 ≤ (7 / 8 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (77880381 / 250000 : ℝ) * ((21 / 10 : ℝ) - x) * ((7 / 8 : ℝ) - u) ^ 2 +
    (41950749 / 50000 : ℝ) * ((21 / 10 : ℝ) - x) * (u - (3 / 4 : ℝ)) * ((7 / 8 : ℝ) - u) +
    (625491117 / 1000000 : ℝ) * ((21 / 10 : ℝ) - x) * (u - (3 / 4 : ℝ)) ^ 2 +
    (8001979 / 250000 : ℝ) * (x - (9 / 5 : ℝ)) * ((7 / 8 : ℝ) - u) ^ 2 +
    (182363 / 50000 : ℝ) * (x - (9 / 5 : ℝ)) * (u - (3 / 4 : ℝ)) * ((7 / 8 : ℝ) - u) +
    (59941963 / 1000000 : ℝ) * (x - (9 / 5 : ℝ)) * (u - (3 / 4 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_11 {x u : ℝ} (hx₀ : (9 / 5 : ℝ) ≤ x) (hx₁ : x ≤ (21 / 10 : ℝ))
    (hu₀ : (7 / 8 : ℝ) ≤ u) (hu₁ : u ≤ (1 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_7 hx₀ hx₁
  have hxa : 0 ≤ x - (9 / 5 : ℝ) := by linarith
  have hxb : 0 ≤ (21 / 10 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (7 / 8 : ℝ) := by linarith
  have hud : 0 ≤ (1 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (625491117 / 1000000 : ℝ) * ((21 / 10 : ℝ) - x) * ((1 : ℝ) - u) ^ 2 +
    (103934343 / 62500 : ℝ) * ((21 / 10 : ℝ) - x) * (u - (7 / 8 : ℝ)) * ((1 : ℝ) - u) +
    (35483001 / 31250 : ℝ) * ((21 / 10 : ℝ) - x) * (u - (7 / 8 : ℝ)) ^ 2 +
    (59941963 / 1000000 : ℝ) * (x - (9 / 5 : ℝ)) * ((1 : ℝ) - u) ^ 2 +
    (14757537 / 62500 : ℝ) * (x - (9 / 5 : ℝ)) * (u - (7 / 8 : ℝ)) * ((1 : ℝ) - u) +
    (8265039 / 31250 : ℝ) * (x - (9 / 5 : ℝ)) * (u - (7 / 8 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_12 {x u : ℝ} (hx₀ : (21 / 10 : ℝ) ≤ x) (hx₁ : x ≤ (9 / 4 : ℝ))
    (hu₀ : (3 / 4 : ℝ) ≤ u) (hu₁ : u ≤ (7 / 8 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_9 hx₀ hx₁
  have hxa : 0 ≤ x - (21 / 10 : ℝ) := by linarith
  have hxb : 0 ≤ (9 / 4 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (3 / 4 : ℝ) := by linarith
  have hud : 0 ≤ (7 / 8 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (9315273 / 62500 : ℝ) * ((9 / 4 : ℝ) - x) * ((7 / 8 : ℝ) - u) ^ 2 +
    (2256353 / 12500 : ℝ) * ((9 / 4 : ℝ) - x) * (u - (3 / 4 : ℝ)) * ((7 / 8 : ℝ) - u) +
    (52083041 / 250000 : ℝ) * ((9 / 4 : ℝ) - x) * (u - (3 / 4 : ℝ)) ^ 2 +
    (15256087 / 62500 : ℝ) * (x - (21 / 10 : ℝ)) * ((7 / 8 : ℝ) - u) ^ 2 +
    (1320319 / 12500 : ℝ) * (x - (21 / 10 : ℝ)) * (u - (3 / 4 : ℝ)) * ((7 / 8 : ℝ) - u) +
    (7411839 / 250000 : ℝ) * (x - (21 / 10 : ℝ)) * (u - (3 / 4 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_13 {x u : ℝ} (hx₀ : (9 / 4 : ℝ) ≤ x) (hx₁ : x ≤ (12 / 5 : ℝ))
    (hu₀ : (3 / 4 : ℝ) ≤ u) (hu₁ : u ≤ (7 / 8 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_10 hx₀ hx₁
  have hxa : 0 ≤ x - (9 / 4 : ℝ) := by linarith
  have hxb : 0 ≤ (12 / 5 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (3 / 4 : ℝ) := by linarith
  have hud : 0 ≤ (7 / 8 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (120456199 / 500000 : ℝ) * ((12 / 5 : ℝ) - x) * ((7 / 8 : ℝ) - u) ^ 2 +
    (1986659 / 20000 : ℝ) * ((12 / 5 : ℝ) - x) * (u - (3 / 4 : ℝ)) * ((7 / 8 : ℝ) - u) +
    (53092463 / 2000000 : ℝ) * ((12 / 5 : ℝ) - x) * (u - (3 / 4 : ℝ)) ^ 2 +
    (314134281 / 500000 : ℝ) * (x - (9 / 4 : ℝ)) * ((7 / 8 : ℝ) - u) ^ 2 +
    (61532321 / 100000 : ℝ) * (x - (9 / 4 : ℝ)) * (u - (3 / 4 : ℝ)) * ((7 / 8 : ℝ) - u) +
    (293906977 / 2000000 : ℝ) * (x - (9 / 4 : ℝ)) * (u - (3 / 4 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_14 {x u : ℝ} (hx₀ : (21 / 10 : ℝ) ≤ x) (hx₁ : x ≤ (9 / 4 : ℝ))
    (hu₀ : (7 / 8 : ℝ) ≤ u) (hu₁ : u ≤ (1 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_9 hx₀ hx₁
  have hxa : 0 ≤ x - (21 / 10 : ℝ) := by linarith
  have hxb : 0 ≤ (9 / 4 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (7 / 8 : ℝ) := by linarith
  have hud : 0 ≤ (1 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (52083041 / 250000 : ℝ) * ((9 / 4 : ℝ) - x) * ((1 : ℝ) - u) ^ 2 +
    (10200319 / 15625 : ℝ) * ((9 / 4 : ℝ) - x) * (u - (7 / 8 : ℝ)) * ((1 : ℝ) - u) +
    (9708696 / 15625 : ℝ) * ((9 / 4 : ℝ) - x) * (u - (7 / 8 : ℝ)) ^ 2 +
    (7411839 / 250000 : ℝ) * (x - (21 / 10 : ℝ)) * ((1 : ℝ) - u) ^ 2 +
    (202561 / 15625 : ℝ) * (x - (21 / 10 : ℝ)) * (u - (7 / 8 : ℝ)) * ((1 : ℝ) - u) +
    (2366184 / 15625 : ℝ) * (x - (21 / 10 : ℝ)) * (u - (7 / 8 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_15 {x u : ℝ} (hx₀ : (9 / 4 : ℝ) ≤ x) (hx₁ : x ≤ (12 / 5 : ℝ))
    (hu₀ : (7 / 8 : ℝ) ≤ u) (hu₁ : u ≤ (15 / 16 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_10 hx₀ hx₁
  have hxa : 0 ≤ x - (9 / 4 : ℝ) := by linarith
  have hxb : 0 ≤ (12 / 5 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (7 / 8 : ℝ) := by linarith
  have hud : 0 ≤ (15 / 16 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (53092463 / 500000 : ℝ) * ((12 / 5 : ℝ) - x) * ((15 / 16 : ℝ) - u) ^ 2 +
    (59944439 / 500000 : ℝ) * ((12 / 5 : ℝ) - x) * (u - (7 / 8 : ℝ)) * ((15 / 16 : ℝ) - u) +
    (363659263 / 2000000 : ℝ) * ((12 / 5 : ℝ) - x) * (u - (7 / 8 : ℝ)) ^ 2 +
    (293906977 / 500000 : ℝ) * (x - (9 / 4 : ℝ)) * ((15 / 16 : ℝ) - u) ^ 2 +
    (266397721 / 500000 : ℝ) * (x - (9 / 4 : ℝ)) * (u - (7 / 8 : ℝ)) * ((15 / 16 : ℝ) - u) +
    (209760657 / 2000000 : ℝ) * (x - (9 / 4 : ℝ)) * (u - (7 / 8 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_16 {x u : ℝ} (hx₀ : (9 / 4 : ℝ) ≤ x) (hx₁ : x ≤ (93 / 40 : ℝ))
    (hu₀ : (15 / 16 : ℝ) ≤ u) (hu₁ : u ≤ (1 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_11 hx₀ hx₁
  have hxa : 0 ≤ x - (9 / 4 : ℝ) := by linarith
  have hxb : 0 ≤ (93 / 40 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (15 / 16 : ℝ) := by linarith
  have hud : 0 ≤ (1 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (240651987 / 400000 : ℝ) * ((93 / 40 : ℝ) - x) * ((1 : ℝ) - u) ^ 2 +
    (21169533 / 12500 : ℝ) * ((93 / 40 : ℝ) - x) * (u - (15 / 16 : ℝ)) * ((1 : ℝ) - u) +
    (22316814 / 15625 : ℝ) * ((93 / 40 : ℝ) - x) * (u - (15 / 16 : ℝ)) ^ 2 +
    (83146573 / 400000 : ℝ) * (x - (9 / 4 : ℝ)) * ((1 : ℝ) - u) ^ 2 +
    (4194147 / 12500 : ℝ) * (x - (9 / 4 : ℝ)) * (u - (15 / 16 : ℝ)) * ((1 : ℝ) - u) +
    (7119666 / 15625 : ℝ) * (x - (9 / 4 : ℝ)) * (u - (15 / 16 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

lemma box_17 {x u : ℝ} (hx₀ : (93 / 40 : ℝ) ≤ x) (hx₁ : x ≤ (12 / 5 : ℝ))
    (hu₀ : (15 / 16 : ℝ) ≤ u) (hu₁ : u ≤ (1 : ℝ)) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  obtain ⟨hE, hF⟩ := xbounds_12 hx₀ hx₁
  have hxa : 0 ≤ x - (93 / 40 : ℝ) := by linarith
  have hxb : 0 ≤ (12 / 5 : ℝ) - x := by linarith
  have huc : 0 ≤ u - (15 / 16 : ℝ) := by linarith
  have hud : 0 ≤ (1 : ℝ) - u := by linarith
  have hbern : 0 ≤
    (51142429 / 250000 : ℝ) * ((12 / 5 : ℝ) - x) * ((1 : ℝ) - u) ^ 2 +
    (5140458 / 15625 : ℝ) * ((12 / 5 : ℝ) - x) * (u - (15 / 16 : ℝ)) * ((1 : ℝ) - u) +
    (7068978 / 15625 : ℝ) * ((12 / 5 : ℝ) - x) * (u - (15 / 16 : ℝ)) ^ 2 +
    (113615891 / 250000 : ℝ) * (x - (93 / 40 : ℝ)) * ((1 : ℝ) - u) ^ 2 +
    (4148982 / 15625 : ℝ) * (x - (93 / 40 : ℝ)) * (u - (15 / 16 : ℝ)) * ((1 : ℝ) - u) +
    (2046222 / 15625 : ℝ) * (x - (93 / 40 : ℝ)) * (u - (15 / 16 : ℝ)) ^ 2 := by
    positivity
  have hF' := mul_le_mul_of_nonneg_left hF (show 0 ≤ 33 * u ^ 2 by positivity)
  dsimp [SafeAgents.Rough.LogMeanBound.quadraticCertificate]
  nlinarith [hbern, hE, hF']

/-- The missing bounded-strip hypothesis, proved by the box certificates above. -/
theorem strip_certificate (x u : ℝ) (hx : 0 ≤ x) (hxB : x ≤ (12 / 5 : ℝ))
    (hu : 0 ≤ u) (huB : u ≤ 1) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u := by
  by_cases h0 : x ≤ (6 / 5 : ℝ)
  ·
    by_cases h1 : u ≤ (1 / 2 : ℝ)
    ·
      by_cases h2 : x ≤ (3 / 5 : ℝ)
      ·
        exact box_0 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
      ·
        exact box_1 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
    ·
      exact box_2 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
  ·
    by_cases h3 : u ≤ (1 / 2 : ℝ)
    ·
      by_cases h4 : x ≤ (9 / 5 : ℝ)
      ·
        exact box_3 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
      ·
        exact box_4 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
    ·
      by_cases h5 : x ≤ (9 / 5 : ℝ)
      ·
        by_cases h6 : u ≤ (3 / 4 : ℝ)
        ·
          by_cases h7 : x ≤ (3 / 2 : ℝ)
          ·
            exact box_5 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
          ·
            exact box_6 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
        ·
          exact box_7 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
      ·
        by_cases h8 : u ≤ (3 / 4 : ℝ)
        ·
          by_cases h9 : x ≤ (21 / 10 : ℝ)
          ·
            exact box_8 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
          ·
            exact box_9 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
        ·
          by_cases h10 : x ≤ (21 / 10 : ℝ)
          ·
            by_cases h11 : u ≤ (7 / 8 : ℝ)
            ·
              exact box_10 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
            ·
              exact box_11 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
          ·
            by_cases h12 : u ≤ (7 / 8 : ℝ)
            ·
              by_cases h13 : x ≤ (9 / 4 : ℝ)
              ·
                exact box_12 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
              ·
                exact box_13 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
            ·
              by_cases h14 : x ≤ (9 / 4 : ℝ)
              ·
                exact box_14 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
              ·
                by_cases h15 : u ≤ (15 / 16 : ℝ)
                ·
                  exact box_15 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
                ·
                  by_cases h16 : x ≤ (93 / 40 : ℝ)
                  ·
                    exact box_16 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)
                  ·
                    exact box_17 (x := x) (u := u) (by linarith) (by linarith) (by linarith) (by linarith)

theorem quadraticCertificate_nonneg_global {x u : ℝ} (hx : 0 ≤ x)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ SafeAgents.Rough.LogMeanBound.quadraticCertificate x u :=
  SafeAgents.Rough.LogMeanBound.quadraticCertificate_nonneg_of_bounded_strip
    strip_certificate hx hu hu1

theorem pairU_le_eleven_div_ten {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) : pairU t w ≤ (11 / 10 : ℝ) :=
  SafeAgents.Rough.LogMeanBound.pairU_le_eleven_div_ten_of_bounded_strip
    strip_certificate ht hw hw1

theorem pairValue_le_six_div_five {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) : pairValue t w ≤ (6 / 5 : ℝ) :=
  SafeAgents.Rough.LogMeanBound.pairValue_le_six_div_five_of_bounded_strip
    strip_certificate ht hw hw1

theorem capAt_six_div_five : SafeAgents.Rough.GenericCapTransfer.CapAt (6 / 5) := by
  intro t w ht hw hw1
  exact pairValue_le_six_div_five ht hw hw1

theorem scalarCap_six_div_five : SafeAgents.Rough.GenericCollapse.ScalarCap (6 / 5) := by
  intro t w ht hw hw1
  exact pairValue_le_six_div_five ht hw hw1

theorem leastInf_two_eq_selfPace_of_high_of_one_div_ten_le
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀)
    (hβlarge : (1 / 10 : ℝ) ≤ m.β) :
    LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) := by
  exact SafeAgents.Rough.GenericCapTransfer.cap_leastInf_two_eq_selfPace_of_high_of_threshold_le
    capAt_six_div_five hζ hξ hη hβ hp₀ hω hregime h0 (by linarith)

theorem leastInf_two_two_eq_36_div_25_example
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hβeq : m.β = 1 / 10) (hηeq : m.η = 1 / 100) :
    LeastInfimum.leastLevelBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ ∧
      LeastInfimum.leastPowerBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ := by
  exact SafeAgents.Rough.GenericCapTransfer.cap_leastInf_two_two_eq_36_div_25_example_of_capAt_le
    (C := (6 / 5 : ℝ)) (by norm_num) capAt_six_div_five
    hζ hξ hη hβ hp₀ hω h0 hβeq hηeq

theorem leastInf_two_two_eq_36_div_25_example_of_genericCollapse
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    (hβeq : m.β = 1 / 10) (hηeq : m.η = 1 / 100) :
    LeastInfimum.leastLevelBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ ∧
      LeastInfimum.leastPowerBound m 2 ε₀ 2 = (36 / 25 : ℝ) * ε₀ := by
  exact SafeAgents.Rough.GenericCollapse.leastInf_two_two_eq_36_div_25_example_of_cap_le_six_fifths
    (C := (6 / 5 : ℝ)) hζ hξ hη hβ hp₀ hω h0 hβeq hηeq
    (by norm_num) scalarCap_six_div_five

end SafeAgents.Rough.StripBoxes
