import Trial.Power.Axioms.TwoRates
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The short-stay optimal release time

This file formalises the continuous short-stay calculation in Section 4 of
`notes/two-rates.md`.  For `B = ωr - r > 0` and `D = A - ωr > 0`, the
exponential objective is

`(exp (-B * t) - exp (-(B + D) * t)) / D`.

Its unique global maximiser is `log (1 + D / B) / D`.  The proof centres time
at this point and applies Bernoulli's inequality for a real exponent; no
derivative or compactness argument is needed.
-/

namespace SafeAgents

namespace TwoRates

/-- The continuous short-stay value of releasing an asset at time `t`. -/
noncomputable def shortStayReleaseValue (B D t : ℝ) : ℝ :=
  (Real.exp (-B * t) - Real.exp (-(B + D) * t)) / D

/-- The candidate optimal release time for the continuous short-stay objective. -/
noncomputable def shortStayReleaseTime (B D : ℝ) : ℝ :=
  Real.log (1 + D / B) / D

/-- The candidate release time is positive when both rate gaps are positive. -/
theorem shortStayReleaseTime_pos {B D : ℝ} (hB : 0 < B) (hD : 0 < D) :
    0 < shortStayReleaseTime B D := by
  apply div_pos _ hD
  apply Real.log_pos
  have h := div_pos hD hB
  linarith

/-- The defining exponential identity at the candidate release time. -/
theorem shortStayRelease_exp_time {B D : ℝ} (hB : 0 < B) (hD : 0 < D) :
    Real.exp (D * shortStayReleaseTime B D) = 1 + D / B := by
  have hp : 0 < 1 + D / B := by positivity
  have harg : D * (Real.log (1 + D / B) / D) = Real.log (1 + D / B) := by
    field_simp [hD.ne']
  rw [shortStayReleaseTime, harg, Real.exp_log hp]

/-- The two exponentials at the candidate time have ratio `1 + D / B`. -/
theorem shortStayRelease_exp_neg_time {B D : ℝ} (hB : 0 < B) (hD : 0 < D) :
    Real.exp (-B * shortStayReleaseTime B D) =
      (1 + D / B) * Real.exp (-(B + D) * shortStayReleaseTime B D) := by
  calc
    Real.exp (-B * shortStayReleaseTime B D) =
        Real.exp (D * shortStayReleaseTime B D +
          (-(B + D) * shortStayReleaseTime B D)) := by
            congr 1
            ring
    _ = Real.exp (D * shortStayReleaseTime B D) *
          Real.exp (-(B + D) * shortStayReleaseTime B D) := by
            rw [Real.exp_add]
    _ = (1 + D / B) * Real.exp (-(B + D) * shortStayReleaseTime B D) := by
          rw [shortStayRelease_exp_time hB hD]

/-- The objective's value at the candidate release time. -/
theorem shortStayReleaseValue_time {B D : ℝ} (hB : 0 < B) (hD : 0 < D) :
    shortStayReleaseValue B D (shortStayReleaseTime B D) =
      Real.exp (-(B + D) * shortStayReleaseTime B D) / B := by
  rw [shortStayReleaseValue, shortStayRelease_exp_neg_time hB hD]
  field_simp [hB.ne', hD.ne']
  ring

/-- Away from the candidate time, the objective is strictly smaller. -/
theorem shortStayReleaseValue_lt_of_ne {B D : ℝ} (hB : 0 < B) (hD : 0 < D)
    {t : ℝ} (ht : t ≠ shortStayReleaseTime B D) :
    shortStayReleaseValue B D t <
      shortStayReleaseValue B D (shortStayReleaseTime B D) := by
  let p : ℝ := 1 + D / B
  let T : ℝ := shortStayReleaseTime B D
  let x : ℝ := Real.exp (-B * (t - T))
  let x0 : ℝ := Real.exp (-(B + D) * T)
  change shortStayReleaseValue B D t < shortStayReleaseValue B D T
  have hp : 1 < p := by
    dsimp [p]
    have h := div_pos hD hB
    linarith
  have hBp : B * p = B + D := by
    dsimp [p]
    field_simp [hB.ne']
  have hfactor : Real.exp (-B * T) = p * x0 := by
    exact shortStayRelease_exp_neg_time hB hD
  have hx : 0 < x := by
    dsimp [x]
    positivity
  have hx0 : 0 < x0 := by
    dsimp [x0]
    positivity
  have hxpow : x ^ p = Real.exp (-(B + D) * (t - T)) := by
    rw [Real.rpow_def_of_pos hx]
    have hlog : Real.log x = -B * (t - T) := by
      dsimp [x]
      exact Real.log_exp _
    rw [hlog]
    congr 1
    calc
      -B * (t - T) * p = -(B * p) * (t - T) := by ring
      _ = -(B + D) * (t - T) := by rw [hBp]
  have hexpB : Real.exp (-B * t) = p * x0 * x := by
    calc
      Real.exp (-B * t) = Real.exp (-B * T) * Real.exp (-B * (t - T)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ = Real.exp (-B * T) * x := by rfl
      _ = p * x0 * x := by rw [hfactor]
  have hexpBD : Real.exp (-(B + D) * t) = x0 * x ^ p := by
    calc
      Real.exp (-(B + D) * t) =
          Real.exp (-(B + D) * T) * Real.exp (-(B + D) * (t - T)) := by
            rw [← Real.exp_add]
            congr 1
            ring
      _ = x0 * Real.exp (-(B + D) * (t - T)) := by rfl
      _ = x0 * x ^ p := by rw [hxpow]
  have hvalue_t : shortStayReleaseValue B D t = (x0 / D) * (p * x - x ^ p) := by
    rw [shortStayReleaseValue, hexpB, hexpBD]
    ring
  have hvalue_T : shortStayReleaseValue B D T = (x0 / D) * (p - 1) := by
    rw [shortStayReleaseValue, hfactor]
    ring
  have hgap : shortStayReleaseValue B D T - shortStayReleaseValue B D t =
      (x0 / D) * (x ^ p - (1 + p * (x - 1))) := by
    rw [hvalue_T, hvalue_t]
    ring
  have hxne : x - 1 ≠ 0 := by
    intro hzero
    have hx1 : x = 1 := sub_eq_zero.mp hzero
    have hexp : Real.exp (-B * (t - T)) = 1 := by
      simpa [x] using hx1
    have harg : -B * (t - T) = 0 := (Real.exp_eq_one_iff _).mp hexp
    have htT : t - T = 0 := by
      rcases mul_eq_zero.mp harg with hBzero | htT
      · exfalso
        apply hB.ne'
        linarith
      · exact htT
    apply ht
    dsimp [T] at htT
    linarith
  have hs : -1 ≤ x - 1 := by linarith
  have hbern : 1 + p * (x - 1) < x ^ p := by
    have h := one_add_mul_self_lt_rpow_one_add (s := x - 1) hs hxne hp
    have hone : 1 + (x - 1) = x := by ring
    rwa [hone] at h
  have hpos : 0 < shortStayReleaseValue B D T - shortStayReleaseValue B D t := by
    rw [hgap]
    exact mul_pos (div_pos hx0 hD) (sub_pos.mpr hbern)
  linarith

/-- The candidate release time is a global maximiser of the objective. -/
theorem shortStayReleaseValue_le {B D : ℝ} (hB : 0 < B) (hD : 0 < D) (t : ℝ) :
    shortStayReleaseValue B D t ≤
      shortStayReleaseValue B D (shortStayReleaseTime B D) := by
  by_cases ht : t = shortStayReleaseTime B D
  · subst t
    exact le_rfl
  · exact (shortStayReleaseValue_lt_of_ne hB hD ht).le

/-- Equality in the global bound characterises the candidate release time. -/
theorem shortStayReleaseValue_eq_iff {B D : ℝ} (hB : 0 < B) (hD : 0 < D) (t : ℝ) :
    shortStayReleaseValue B D t =
        shortStayReleaseValue B D (shortStayReleaseTime B D) ↔
      t = shortStayReleaseTime B D := by
  constructor
  · intro heq
    by_contra ht
    have hlt := shortStayReleaseValue_lt_of_ne hB hD ht
    linarith
  · intro ht
    subst t
    rfl

/-- The candidate value is the greatest value in the whole range of the objective. -/
theorem isGreatest_range_shortStayReleaseValue {B D : ℝ} (hB : 0 < B) (hD : 0 < D) :
    IsGreatest (Set.range (shortStayReleaseValue B D))
      (shortStayReleaseValue B D (shortStayReleaseTime B D)) := by
  constructor
  · exact ⟨shortStayReleaseTime B D, rfl⟩
  · rintro y ⟨t, rfl⟩
    exact shortStayReleaseValue_le hB hD t

/-- The short-stay objective written in the rates of `notes/two-rates.md`. -/
noncomputable def shortStayRateValue (A ωr r t : ℝ) : ℝ :=
  shortStayReleaseValue (ωr - r) (A - ωr) t

/-- The optimal short-stay release time written in the rates of the note. -/
noncomputable def shortStayBestReleaseTime (A ωr r : ℝ) : ℝ :=
  shortStayReleaseTime (ωr - r) (A - ωr)

/-- The rate-form objective is the difference of the two exponentials in the note. -/
theorem shortStayRateValue_eq (A ωr r t : ℝ) :
    shortStayRateValue A ωr r t =
      (Real.exp ((r - ωr) * t) - Real.exp ((r - A) * t)) / (A - ωr) := by
  unfold shortStayRateValue shortStayReleaseValue
  have h₁ : -(ωr - r) * t = (r - ωr) * t := by ring
  have h₂ : -((ωr - r) + (A - ωr)) * t = (r - A) * t := by ring
  rw [h₁, h₂]

/-- The logarithmic release-time formula from Section 4 of the note. -/
theorem shortStayBestReleaseTime_eq {A ωr r : ℝ} (hr : r < ωr) :
    shortStayBestReleaseTime A ωr r =
      Real.log ((A - r) / (ωr - r)) / (A - ωr) := by
  have hωr : ωr - r ≠ 0 := sub_ne_zero.mpr hr.ne'
  have harg : 1 + (A - ωr) / (ωr - r) = (A - r) / (ωr - r) := by
    field_simp [hωr]
    ring
  simp only [shortStayBestReleaseTime, shortStayReleaseTime, harg]

/-- The rate-form candidate release time is positive. -/
theorem shortStayBestReleaseTime_pos {A ωr r : ℝ} (hr : r < ωr) (hA : ωr < A) :
    0 < shortStayBestReleaseTime A ωr r :=
  shortStayReleaseTime_pos (sub_pos.mpr hr) (sub_pos.mpr hA)

/-- The formula in the note gives a global maximiser of the rate-form objective. -/
theorem shortStayRateValue_le {A ωr r : ℝ} (hr : r < ωr) (hA : ωr < A) (t : ℝ) :
    shortStayRateValue A ωr r t ≤
      shortStayRateValue A ωr r (shortStayBestReleaseTime A ωr r) :=
  shortStayReleaseValue_le (sub_pos.mpr hr) (sub_pos.mpr hA) t

/-- The rate-form global maximiser is unique. -/
theorem shortStayRateValue_lt_of_ne {A ωr r : ℝ} (hr : r < ωr) (hA : ωr < A)
    {t : ℝ} (ht : t ≠ shortStayBestReleaseTime A ωr r) :
    shortStayRateValue A ωr r t <
      shortStayRateValue A ωr r (shortStayBestReleaseTime A ωr r) :=
  shortStayReleaseValue_lt_of_ne (sub_pos.mpr hr) (sub_pos.mpr hA) ht

end TwoRates

end SafeAgents
