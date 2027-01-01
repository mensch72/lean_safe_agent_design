import Trial.Rules.RoughSoftStructural

/-!
# Scaling laws for the one-sided recurrence and the soft-rule scores

The recurrence homogeneity is a normalization of the *numerical candidate*, not by itself
a transport of hierarchies.  The score identity likewise does not assert that changing
`MetricPar.β` leaves `OpenHier.Consistent` unchanged.
-/

namespace SafeAgents.Rough.Normalization

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough.MissingSoft

/-- Multiplication by a nonnegative scalar commutes with `max`. -/
theorem m7_max_mul_left {c a b : ℝ} (hc : 0 ≤ c) :
    max (c * a) (c * b) = c * max a b := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab, max_eq_right (mul_le_mul_of_nonneg_left hab hc)]
  · rw [max_eq_left hba, max_eq_left (mul_le_mul_of_nonneg_left hba hc)]

/-- The two components of `wayBounds` are jointly homogeneous of degree one in their
error inputs.  No sign hypothesis on the inputs or on `β` is needed. -/
theorem m7_wayBounds_homogeneous (m : MetricPar) {ε ε₀ c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    wayPower m (c * ε) (c * ε₀) n = c * wayPower m ε ε₀ n ∧
      wayLevel m (c * ε) (c * ε₀) n = c * wayLevel m ε ε₀ n := by
  induction n with
  | zero => constructor <;> simp [wayPower_zero, wayLevel_zero]
  | succ n ih =>
      have hh : wayHalf m (c * ε) (c * ε₀) (n + 1) =
          c * wayHalf m ε ε₀ (n + 1) := by
        simp only [wayHalf]
        rw [ih.2]
        ring
      constructor
      · rw [wayPower_succ, wayPower_succ, hh, ih.1]
        ring
      · rw [wayLevel_succ, wayLevel_succ, hh, ih.1, ih.2]
        have hmax := m7_max_mul_left (c := c)
          (a := wayPower m ε ε₀ n + ε +
            2 * wayHalf m ε ε₀ (n + 1) * max 1 (1 / m.η))
          (b := wayLevel m ε ε₀ n + 2 * wayHalf m ε ε₀ (n + 1) / m.η) hc
        rw [← hmax]
        congr 1 <;> ring

/-- Homogeneity of the power candidate with zero edge error. -/
theorem m7_wayPower_homogeneous (m : MetricPar) {ε c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    wayPower m (c * ε) 0 n = c * wayPower m ε 0 n := by
  simpa using (m7_wayBounds_homogeneous m (ε₀ := 0) hc n).1

/-- Homogeneity of the long-term candidate with zero edge error. -/
theorem m7_wayLevel_homogeneous (m : MetricPar) {ε c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    wayLevel m (c * ε) 0 n = c * wayLevel m ε 0 n := by
  simpa using (m7_wayBounds_homogeneous m (ε₀ := 0) hc n).2

/-- Multiplying all scores by `c` is the same as multiplying the softness by `c`.
This is an identity of the scalar soft rule, not a hierarchy fixed-point transport. -/
theorem m7_softRule_score_mul {Ar : Type} (t : Finset Ar) (β c : ℝ)
    (Q : Ar → ℝ) (a : Ar) :
    softRule t β (fun a => c * Q a) a = softRule t (β * c) Q a := by
  simp only [softRule, mul_assoc]

/-- Adding a common constant to every score leaves the soft rule unchanged. -/
theorem m7_softRule_add_const {Ar : Type} (t : Finset Ar) (β c : ℝ)
    (Q : Ar → ℝ) (a : Ar) :
    softRule t β (fun a => Q a + c) a = softRule t β Q a := by
  classical
  by_cases ha : a ∈ t
  · simp only [softRule, ha, ite_true]
    have hweight : ∀ b ∈ t, (2 : ℝ) ^ (β * (Q b + c)) =
        (2 : ℝ) ^ (β * c) * (2 : ℝ) ^ (β * Q b) := by
      intro b _
      rw [show β * (Q b + c) = β * c + β * Q b by ring, Real.rpow_add two_pos]
    rw [hweight a ha, Finset.sum_congr rfl hweight, ← Finset.mul_sum,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos two_pos _).ne']
  · simp [softRule, ha]

/-- Scores can be normalized to zero at any reference action without changing the policy. -/
theorem m7_softRule_sub_reference {Ar : Type} (t : Finset Ar) (β : ℝ)
    (Q : Ar → ℝ) (reference a : Ar) :
    softRule t β (fun b => Q b - Q reference) a = softRule t β Q a := by
  simpa [sub_eq_add_neg] using m7_softRule_add_const t β (-Q reference) Q a

end SafeAgents.Rough.Normalization
