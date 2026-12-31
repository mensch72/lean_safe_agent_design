import Trial.Power.Axioms.TwoRatesIndependentBits
import Trial.Power.Axioms.TwoRatesReleaseTime

/-!
# The large-bit short-stay release time

Section 4 of `notes/two-rates.md` gives the release time
`(θ * b * log 2 + log (1 + ωr / (θ * A))) / (ωr + θ * A)` for a
resource opening `b` independent bits, where `A = ζ * ωH` and `θ = η / ζ`.
In the large-bit short-stay calculation the two non-negligible terms of the
loss are
`exp (-θ * b * log 2 + θ * A * t) / (ωr + θ * A) + exp (-ωr * t) / ωr`.
This file proves that their sum has a unique global minimiser, exactly at the
stated time, and then rewrites the result in the original rates.

The variational statement here concerns this explicit short-stay objective.
The separate discrete one-date plan and the error in its large-bit
approximation are not formalised here.
-/

namespace SafeAgents.TwoRates

/-- A positive combination of a growing and a decaying exponential. -/
noncomputable def expPairObjective (C p D r t : ℝ) : ℝ :=
  C * Real.exp (p * t) + D * Real.exp (-r * t)

/-- The critical time of `expPairObjective`. -/
noncomputable def expPairMinTime (C p D r : ℝ) : ℝ :=
  Real.log (D * r / (C * p)) / (p + r)

theorem expPair_ratio_pos {C p D r : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hD : 0 < D) (hr : 0 < r) : 0 < D * r / (C * p) :=
  div_pos (mul_pos hD hr) (mul_pos hC hp)

/-- The defining exponential identity at the critical time. -/
theorem exp_expPairMinTime {C p D r : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hD : 0 < D) (hr : 0 < r) :
    Real.exp ((p + r) * expPairMinTime C p D r) = D * r / (C * p) := by
  have hpr : p + r ≠ 0 := (add_pos hp hr).ne'
  have harg : (p + r) * (Real.log (D * r / (C * p)) / (p + r)) =
      Real.log (D * r / (C * p)) := by
    field_simp
  unfold expPairMinTime
  rw [harg, Real.exp_log (expPair_ratio_pos hC hp hD hr)]

/-- At the critical time the growing and decaying derivative terms agree. -/
theorem expPair_critical {C p D r : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hD : 0 < D) (hr : 0 < r) :
    C * p * Real.exp (p * expPairMinTime C p D r) =
      D * r * Real.exp (-r * expPairMinTime C p D r) := by
  have h := exp_expPairMinTime hC hp hD hr
  rw [show (p + r) * expPairMinTime C p D r =
    p * expPairMinTime C p D r - (-r * expPairMinTime C p D r) by ring,
    Real.exp_sub] at h
  have hexp : Real.exp (p * expPairMinTime C p D r) =
      (D * r / (C * p)) * Real.exp (-r * expPairMinTime C p D r) :=
    (div_eq_iff (Real.exp_pos _).ne').mp h
  rw [hexp]
  field_simp

/-- Away from the critical time the objective is strictly larger.  The proof
is the tangent lower bound for each exponential; the critical identity makes
the two first-order terms cancel. -/
theorem expPairObjective_lt_of_ne {C p D r : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hD : 0 < D) (hr : 0 < r) {t : ℝ}
    (ht : t ≠ expPairMinTime C p D r) :
    expPairObjective C p D r (expPairMinTime C p D r) <
      expPairObjective C p D r t := by
  let T := expPairMinTime C p D r
  have htT : t - T ≠ 0 := sub_ne_zero.mpr ht
  have hpt : p * (t - T) ≠ 0 := mul_ne_zero hp.ne' htT
  have hrt : -r * (t - T) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hr.ne') htT
  have h₁ := Real.add_one_lt_exp hpt
  have h₂ := Real.add_one_lt_exp hrt
  have hCexp : 0 < C * Real.exp (p * T) := mul_pos hC (Real.exp_pos _)
  have hDexp : 0 < D * Real.exp (-r * T) := mul_pos hD (Real.exp_pos _)
  have h₁' := mul_lt_mul_of_pos_left h₁ hCexp
  have h₂' := mul_lt_mul_of_pos_left h₂ hDexp
  have e₁ : C * Real.exp (p * T) * Real.exp (p * (t - T)) =
      C * Real.exp (p * t) := by
    calc
      C * Real.exp (p * T) * Real.exp (p * (t - T)) =
          C * (Real.exp (p * T) * Real.exp (p * (t - T))) := by ring
      _ = C * Real.exp (p * T + p * (t - T)) := by rw [Real.exp_add]
      _ = C * Real.exp (p * t) := by congr 2; ring
  have e₂ : D * Real.exp (-r * T) * Real.exp (-r * (t - T)) =
      D * Real.exp (-r * t) := by
    calc
      D * Real.exp (-r * T) * Real.exp (-r * (t - T)) =
          D * (Real.exp (-r * T) * Real.exp (-r * (t - T))) := by ring
      _ = D * Real.exp (-r * T + -r * (t - T)) := by rw [Real.exp_add]
      _ = D * Real.exp (-r * t) := by congr 2; ring
  have hcrit := expPair_critical hC hp hD hr
  change C * p * Real.exp (p * T) = D * r * Real.exp (-r * T) at hcrit
  have hcritΔ := congrArg (fun x : ℝ => x * (t - T)) hcrit
  change C * Real.exp (p * T) + D * Real.exp (-r * T) <
    C * Real.exp (p * t) + D * Real.exp (-r * t)
  rw [← e₁, ← e₂]
  dsimp [T] at h₁' h₂' hcritΔ ⊢
  nlinarith

/-- The critical time is a global minimiser. -/
theorem expPairObjective_min {C p D r : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hD : 0 < D) (hr : 0 < r) (t : ℝ) :
    expPairObjective C p D r (expPairMinTime C p D r) ≤
      expPairObjective C p D r t := by
  by_cases ht : t = expPairMinTime C p D r
  · subst t
    exact le_rfl
  · exact (expPairObjective_lt_of_ne hC hp hD hr ht).le

/-- Equality with the minimum characterises the critical time. -/
theorem expPairObjective_eq_iff {C p D r : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hD : 0 < D) (hr : 0 < r) (t : ℝ) :
    expPairObjective C p D r t =
        expPairObjective C p D r (expPairMinTime C p D r) ↔
      t = expPairMinTime C p D r := by
  constructor
  · intro heq
    by_contra ht
    have hlt := expPairObjective_lt_of_ne hC hp hD hr ht
    linarith
  · intro ht
    subst t
    rfl

/-- The explicit large-bit short-stay loss objective. -/
noncomputable def independentBitShortStayLoss (A ωr θ b t : ℝ) : ℝ :=
  expPairObjective (Real.exp (-(θ * b * Real.log 2)) / (ωr + θ * A))
    (θ * A) (1 / ωr) ωr t

/-- The two surviving exponential terms, with their original denominators. -/
theorem independentBitShortStayLoss_eq (A ωr θ b t : ℝ) :
    independentBitShortStayLoss A ωr θ b t =
      Real.exp (-(θ * b * Real.log 2) + θ * A * t) / (ωr + θ * A) +
        Real.exp (-ωr * t) / ωr := by
  unfold independentBitShortStayLoss expPairObjective
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  ring

/-- The release time from the independent-bit calculation in Section 4. -/
noncomputable def independentBitReleaseTime (A ωr θ b : ℝ) : ℝ :=
  (θ * b * Real.log 2 + Real.log (1 + ωr / (θ * A))) / (ωr + θ * A)

/-- The closed-form release time is the critical time of the explicit
short-stay objective. -/
theorem independentBitReleaseTime_eq_expPairMinTime {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (b : ℝ) :
    independentBitReleaseTime A ωr θ b =
      expPairMinTime (Real.exp (-(θ * b * Real.log 2)) / (ωr + θ * A))
        (θ * A) (1 / ωr) ωr := by
  have hp : 0 < θ * A := mul_pos hθ hA
  have hq : 0 < ωr + θ * A := add_pos hωr hp
  have hratio : (1 / ωr) * ωr /
      ((Real.exp (-(θ * b * Real.log 2)) / (ωr + θ * A)) * (θ * A)) =
        Real.exp (θ * b * Real.log 2) * (1 + ωr / (θ * A)) := by
    rw [Real.exp_neg]
    field_simp
    ring
  unfold independentBitReleaseTime expPairMinTime
  rw [hratio, Real.log_mul (Real.exp_pos _).ne'
    (by positivity : 1 + ωr / (θ * A) ≠ 0), Real.log_exp]
  ring

/-- The independent-bit release time is positive for a nonnegative number of
bits and positive rates. -/
theorem independentBitReleaseTime_pos {A ωr θ b : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (hb : 0 ≤ b) :
    0 < independentBitReleaseTime A ωr θ b := by
  have hp : 0 < θ * A := mul_pos hθ hA
  have hlog : 0 < Real.log (1 + ωr / (θ * A)) := by
    apply Real.log_pos
    have := div_pos hωr hp
    linarith
  have hc : 0 ≤ θ * b * Real.log 2 :=
    mul_nonneg (mul_nonneg hθ.le hb) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  exact div_pos (by linarith) (add_pos hωr hp)

/-- The stated release time globally minimises the large-bit short-stay
objective. -/
theorem independentBitShortStayLoss_min {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (b t : ℝ) :
    independentBitShortStayLoss A ωr θ b (independentBitReleaseTime A ωr θ b) ≤
      independentBitShortStayLoss A ωr θ b t := by
  rw [independentBitReleaseTime_eq_expPairMinTime hA hωr hθ]
  exact expPairObjective_min
    (div_pos (Real.exp_pos _) (add_pos hωr (mul_pos hθ hA)))
    (mul_pos hθ hA) (one_div_pos.mpr hωr) hωr t

/-- The global minimiser is strict at every other time. -/
theorem independentBitShortStayLoss_lt_of_ne {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (b : ℝ) {t : ℝ}
    (ht : t ≠ independentBitReleaseTime A ωr θ b) :
    independentBitShortStayLoss A ωr θ b (independentBitReleaseTime A ωr θ b) <
      independentBitShortStayLoss A ωr θ b t := by
  rw [independentBitReleaseTime_eq_expPairMinTime hA hωr hθ] at ht ⊢
  exact expPairObjective_lt_of_ne
    (div_pos (Real.exp_pos _) (add_pos hωr (mul_pos hθ hA)))
    (mul_pos hθ hA) (one_div_pos.mpr hωr) hωr ht

/-- Equality with the short-stay minimum characterises the release time. -/
theorem independentBitShortStayLoss_eq_iff {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (b t : ℝ) :
    independentBitShortStayLoss A ωr θ b t =
        independentBitShortStayLoss A ωr θ b (independentBitReleaseTime A ωr θ b) ↔
      t = independentBitReleaseTime A ωr θ b := by
  rw [independentBitReleaseTime_eq_expPairMinTime hA hωr hθ]
  exact expPairObjective_eq_iff
    (div_pos (Real.exp_pos _) (add_pos hωr (mul_pos hθ hA)))
    (mul_pos hθ hA) (one_div_pos.mpr hωr) hωr t

/-- The minimum is attained, so it is the least element of the range of the
short-stay objective. -/
theorem isLeast_range_independentBitShortStayLoss {A ωr θ : ℝ}
    (hA : 0 < A) (hωr : 0 < ωr) (hθ : 0 < θ) (b : ℝ) :
    IsLeast (Set.range (independentBitShortStayLoss A ωr θ b))
      (independentBitShortStayLoss A ωr θ b (independentBitReleaseTime A ωr θ b)) := by
  constructor
  · exact ⟨independentBitReleaseTime A ωr θ b, rfl⟩
  · rintro y ⟨t, rfl⟩
    exact independentBitShortStayLoss_min hA hωr hθ b t

/-- The same release time written in the original rates `A = ζ * ωH` and
`θ = η / ζ`. -/
noncomputable def independentBitRateReleaseTime (ζ η ωH ωr b : ℝ) :=
  independentBitReleaseTime (ζ * ωH) ωr (η / ζ) b

/-- The original-rate formula is exactly the expression in the note. -/
theorem independentBitRateReleaseTime_eq {ζ η ωH ωr : ℝ}
    (hζ : 0 < ζ) (b : ℝ) :
    independentBitRateReleaseTime ζ η ωH ωr b =
      ((η / ζ) * b * Real.log 2 + Real.log (1 + ωr / (η * ωH))) /
        (ωr + η * ωH) := by
  have hθA : (η / ζ) * (ζ * ωH) = η * ωH := by
    field_simp [hζ.ne']
  unfold independentBitRateReleaseTime independentBitReleaseTime
  rw [hθA]

/-- Positivity of the release time in the original rates. -/
theorem independentBitRateReleaseTime_pos {ζ η ωH ωr b : ℝ}
    (hζ : 0 < ζ) (hη : 0 < η) (hωH : 0 < ωH) (hωr : 0 < ωr) (hb : 0 ≤ b) :
    0 < independentBitRateReleaseTime ζ η ωH ωr b := by
  exact independentBitReleaseTime_pos (mul_pos hζ hωH) hωr (div_pos hη hζ) hb

end SafeAgents.TwoRates
