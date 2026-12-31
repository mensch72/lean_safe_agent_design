import Trial.Power.BirthsCountedTimeDivisor

/-!
# Comparing counted lacks with different weights and divisors

The numerator and the divisor can change together in the birth/death axioms.
This file isolates their exact contribution: for nonnegative weights and
positive divisors, comparison of two present lacks is comparison of two
cross-multiplied numerators.  The same inequality on every reachable situation
is sufficient for comparison of the long-term values.
-/

namespace SafeAgents.CountedTime

open WholeLow Births

variable {S H : Type}

/-- The weighted powerlessness sum before division by the divisor. -/
noncomputable def numerator [Fintype H] (ξ : ℝ) (w : S → H → S → ℝ)
    (I : H → S → ℝ) (s u : S) : ℝ :=
  ∑ h, w s h u * lowOf ξ (I h u)

/-- Nonnegative effective weights make the numerator nonnegative. -/
theorem numerator_nonneg [Fintype H] (ξ : ℝ) (w : S → H → S → ℝ)
    (I : H → S → ℝ) (s u : S) (hw : ∀ h, 0 ≤ w s h u) :
    0 ≤ numerator ξ w I s u := by
  unfold numerator
  exact Finset.sum_nonneg fun h _ => mul_nonneg (hw h) (lowOf_pos _ _).le

/-- The counted sum is the numerator divided by the divisor. -/
theorem countedSum_eq_numerator_div [Fintype H] (ξ : ℝ) (w : S → H → S → ℝ)
    (n : S → S → ℝ) (I : H → S → ℝ) (s u : S) :
    countedSum ξ w n I s u = numerator ξ w I s u / n s u :=
  rfl

/-- **Exact difference of two counted sums.**  No relation between the two
profiles is needed; only the two divisors must be nonzero. -/
theorem countedSum_sub_countedSum [Fintype H] (ξ : ℝ)
    (w w' : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I I' : H → S → ℝ) (s u : S) (hn : n s u ≠ 0) (hn' : n' s u ≠ 0) :
    countedSum ξ w' n' I' s u - countedSum ξ w n I s u =
      (numerator ξ w' I' s u * n s u - numerator ξ w I s u * n' s u) /
        (n' s u * n s u) := by
  simp only [countedSum_eq_numerator_div]
  field_simp [hn, hn']

/-- **Sharp comparison of two present lacks.**  With nonnegative weights and
positive divisors, the outer positive power and the divisions can both be
removed.  The right-hand side is the old numerator times the new divisor at
most the new numerator times the old divisor. -/
theorem present_le_iff_cross_mul [Fintype H] {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (w w' : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I I' : H → S → ℝ) (s u : S)
    (hw : ∀ h, 0 ≤ w s h u) (hw' : ∀ h, 0 ≤ w' s h u)
    (hn : 0 < n s u) (hn' : 0 < n' s u) :
    present ξ η w n I s u ≤ present ξ η w' n' I' s u ↔
      numerator ξ w I s u * n' s u ≤ numerator ξ w' I' s u * n s u := by
  change (numerator ξ w I s u / n s u) ^ (η / ξ) ≤
    (numerator ξ w' I' s u / n' s u) ^ (η / ξ) ↔ _
  rw [Real.rpow_le_rpow_iff
    (div_nonneg (numerator_nonneg ξ w I s u hw) hn.le)
    (div_nonneg (numerator_nonneg ξ w' I' s u hw') hn'.le)
    (div_pos hη hξ)]
  exact div_le_div_iff₀ hn hn'

/-- **Sharp equality of two present lacks**, under the same hypotheses as
`present_le_iff_cross_mul`. -/
theorem present_eq_iff_cross_mul [Fintype H] {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (w w' : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I I' : H → S → ℝ) (s u : S)
    (hw : ∀ h, 0 ≤ w s h u) (hw' : ∀ h, 0 ≤ w' s h u)
    (hn : 0 < n s u) (hn' : 0 < n' s u) :
    present ξ η w n I s u = present ξ η w' n' I' s u ↔
      numerator ξ w I s u * n' s u = numerator ξ w' I' s u * n s u := by
  change (numerator ξ w I s u / n s u) ^ (η / ξ) =
    (numerator ξ w' I' s u / n' s u) ^ (η / ξ) ↔ _
  rw [Real.rpow_left_inj
    (div_nonneg (numerator_nonneg ξ w I s u hw) hn.le)
    (div_nonneg (numerator_nonneg ξ w' I' s u hw') hn'.le)
    (div_ne_zero hη.ne' hξ.ne')]
  exact div_eq_div_iff hn.ne' hn'.ne'

/-- **Sharp strict comparison of two present lacks**, under the same
hypotheses as `present_le_iff_cross_mul`. -/
theorem present_lt_iff_cross_mul [Fintype H] {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η)
    (w w' : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I I' : H → S → ℝ) (s u : S)
    (hw : ∀ h, 0 ≤ w s h u) (hw' : ∀ h, 0 ≤ w' s h u)
    (hn : 0 < n s u) (hn' : 0 < n' s u) :
    present ξ η w n I s u < present ξ η w' n' I' s u ↔
      numerator ξ w I s u * n' s u < numerator ξ w' I' s u * n s u := by
  change (numerator ξ w I s u / n s u) ^ (η / ξ) <
    (numerator ξ w' I' s u / n' s u) ^ (η / ξ) ↔ _
  rw [Real.rpow_lt_rpow_iff
    (div_nonneg (numerator_nonneg ξ w I s u hw) hn.le)
    (div_nonneg (numerator_nonneg ξ w' I' s u hw') hn'.le)
    (div_pos hη hξ)]
  exact div_lt_div_iff₀ hn hn'

/-- **A reachable-situation criterion for the over-time comparison.**  If the
cross-multiplied inequality holds wherever the evaluation can reach, the old
long-term lack is at most the new one.  No total-weight form of either divisor
is assumed. -/
theorem lowAt_le_lowAt_of_cross_mul_on_reach [Fintype H]
    (F : Flow S) (p : LongPar)
    (w w' : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I I' : H → S → ℝ) (s : S)
    (hw : ∀ u, F.Reach s u → ∀ h, 0 ≤ w s h u)
    (hw' : ∀ u, F.Reach s u → ∀ h, 0 ≤ w' s h u)
    (hn : ∀ u, F.Reach s u → 0 < n s u)
    (hn' : ∀ u, F.Reach s u → 0 < n' s u)
    (h : ∀ u, F.Reach s u →
      numerator p.ξ w I s u * n' s u ≤ numerator p.ξ w' I' s u * n s u) :
    lowAt F p w n I s ≤ lowAt F p w' n' I' s := by
  unfold lowAt lowFrom
  apply Births.longLow_mono p s
  intro u hu
  exact (present_le_iff_cross_mul p.ξ_pos p.η_pos w w' n n' I I' s u
    (hw u hu) (hw' u hu) (hn u hu) (hn' u hu)).2 (h u hu)

/-- **A reachable-situation criterion for over-time equality.**  Equality of
the cross-multiplied products at every reachable situation gives equality of
the two long-term lacks. -/
theorem lowAt_eq_lowAt_of_cross_mul_on_reach [Fintype H]
    (F : Flow S) (p : LongPar)
    (w w' : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I I' : H → S → ℝ) (s : S)
    (hw : ∀ u, F.Reach s u → ∀ h, 0 ≤ w s h u)
    (hw' : ∀ u, F.Reach s u → ∀ h, 0 ≤ w' s h u)
    (hn : ∀ u, F.Reach s u → 0 < n s u)
    (hn' : ∀ u, F.Reach s u → 0 < n' s u)
    (h : ∀ u, F.Reach s u →
      numerator p.ξ w I s u * n' s u = numerator p.ξ w' I' s u * n s u) :
    lowAt F p w n I s = lowAt F p w' n' I' s := by
  unfold lowAt lowFrom
  apply Births.longLow_congr p s
  intro u hu
  exact (present_eq_iff_cross_mul p.ξ_pos p.η_pos w w' n n' I I' s u
    (hw u hu) (hw' u hu) (hn u hu) (hn' u hu)).2 (h u hu)

/-- **The edge-only over-time comparison is exact.**  On `stays`, the
long-term comparison is equivalent to the cross-multiplied inequality at the
evaluation situation itself. -/
theorem lowAt_stays_le_iff_cross_mul [Fintype H]
    (p : LongPar) (w w' : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I I' : H → S → ℝ) (s : S)
    (hw : ∀ h, 0 ≤ w s h s) (hw' : ∀ h, 0 ≤ w' s h s)
    (hn : 0 < n s s) (hn' : 0 < n' s s) :
    lowAt (stays : Flow S) p w n I s ≤ lowAt (stays : Flow S) p w' n' I' s ↔
      numerator p.ξ w I s s * n' s s ≤ numerator p.ξ w' I' s s * n s s := by
  simp only [lowAt, lowFrom_stays]
  rw [mul_le_mul_iff_right₀ p.κ_pos]
  exact present_le_iff_cross_mul p.ξ_pos p.η_pos w w' n n' I I' s s hw hw' hn hn'

/-- **The edge-only over-time equality is exact**, with the same cross-
multiplied product now required to be equal. -/
theorem lowAt_stays_eq_iff_cross_mul [Fintype H]
    (p : LongPar) (w w' : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I I' : H → S → ℝ) (s : S)
    (hw : ∀ h, 0 ≤ w s h s) (hw' : ∀ h, 0 ≤ w' s h s)
    (hn : 0 < n s s) (hn' : 0 < n' s s) :
    lowAt (stays : Flow S) p w n I s = lowAt (stays : Flow S) p w' n' I' s ↔
      numerator p.ξ w I s s * n' s s = numerator p.ξ w' I' s s * n s s := by
  simp only [lowAt, lowFrom_stays]
  constructor
  · intro h
    apply (present_eq_iff_cross_mul p.ξ_pos p.η_pos w w' n n' I I' s s
      hw hw' hn hn').1
    exact mul_left_cancel₀ p.κ_pos.ne' h
  · intro h
    rw [(present_eq_iff_cross_mul p.ξ_pos p.η_pos w w' n n' I I' s s
      hw hw' hn hn').2 h]

/-! ### A finite divisor-only reversal -/

/-- The constant-one divisor on the four-situation fork. -/
def flatDivisor : Four → Four → ℝ := fun _ _ => 1

/-- With the power profile and numerator fixed, the flat divisor gives present
lack one at `now`, evaluated at `left`. -/
theorem present_flatDivisor_now_left :
    present onePar.ξ onePar.η unitWeight flatDivisor forkPower .now .left = 1 := by
  norm_num [present, countedSum, numerator, unitWeight, flatDivisor, forkPower, onePar, lowOf]

/-- Changing only the divisor to `forkDivisor` changes that present lack to
one quarter. -/
theorem present_forkDivisor_now_left :
    present onePar.ξ onePar.η unitWeight forkDivisor forkPower .now .left = 1 / 4 := by
  norm_num [present, countedSum, numerator, unitWeight, forkDivisor, forkPower, onePar, lowOf]

/-- **The cross-product criterion detects the finite reversal.**  The old lack
is not at most the new one: the old numerator times the new divisor is four,
whereas the new numerator times the old divisor is one. -/
theorem not_present_le_flat_forkDivisor :
    ¬ present onePar.ξ onePar.η unitWeight flatDivisor forkPower .now .left ≤
      present onePar.ξ onePar.η unitWeight forkDivisor forkPower .now .left := by
  rw [present_le_iff_cross_mul onePar.ξ_pos onePar.η_pos
    unitWeight unitWeight flatDivisor forkDivisor forkPower forkPower .now .left
    (fun h => by norm_num [unitWeight]) (fun h => by norm_num [unitWeight])
    (by norm_num [flatDivisor]) (forkDivisor_pos .now .left)]
  norm_num [numerator, unitWeight, flatDivisor, forkDivisor, forkPower, onePar, lowOf]

end SafeAgents.CountedTime

namespace SafeAgents.OpenHier

open Hierarchy SafeAgents.CountedTime

variable {H A Ar ι : Type} {St : ι → Type}

/-- **The comparison criterion directly for `OpenHier.countedLow`.**  The two
profiles may have different weights, divisors, policies, and hence different
powers.  Nonnegativity of the two effective weights and positivity of the two
divisors and exponents are the only hypotheses. -/
theorem countedLow_le_iff_cross_mul [Fintype H] (N : OpenHier H A Ar ι St)
    (w w' : Sit ι St → H → Sit ι St → ℝ) (n n' : Sit ι St → Sit ι St → ℝ)
    (p p' : Sit ι St → Ar → ℝ) (s u : Sit ι St)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η)
    (hw : ∀ h, 0 ≤ w s h u) (hw' : ∀ h, 0 ≤ w' s h u)
    (hn : 0 < n s u) (hn' : 0 < n' s u) :
    N.countedLow w n p s u ≤ N.countedLow w' n' p' s u ↔
      numerator N.par.ξ w (fun h u => levelI N.par.ζ (N.V p h u)) s u * n' s u ≤
        numerator N.par.ξ w' (fun h u => levelI N.par.ζ (N.V p' h u)) s u * n s u := by
  rw [← CountedTime.present_eq_countedLow N w n p s u,
    ← CountedTime.present_eq_countedLow N w' n' p' s u]
  exact CountedTime.present_le_iff_cross_mul hξ hη w w' n n' _ _ s u hw hw' hn hn'

/-- **The equality criterion directly for `OpenHier.countedLow`.** -/
theorem countedLow_eq_iff_cross_mul [Fintype H] (N : OpenHier H A Ar ι St)
    (w w' : Sit ι St → H → Sit ι St → ℝ) (n n' : Sit ι St → Sit ι St → ℝ)
    (p p' : Sit ι St → Ar → ℝ) (s u : Sit ι St)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η)
    (hw : ∀ h, 0 ≤ w s h u) (hw' : ∀ h, 0 ≤ w' s h u)
    (hn : 0 < n s u) (hn' : 0 < n' s u) :
    N.countedLow w n p s u = N.countedLow w' n' p' s u ↔
      numerator N.par.ξ w (fun h u => levelI N.par.ζ (N.V p h u)) s u * n' s u =
        numerator N.par.ξ w' (fun h u => levelI N.par.ζ (N.V p' h u)) s u * n s u := by
  rw [← CountedTime.present_eq_countedLow N w n p s u,
    ← CountedTime.present_eq_countedLow N w' n' p' s u]
  exact CountedTime.present_eq_iff_cross_mul hξ hη w w' n n' _ _ s u hw hw' hn hn'

end SafeAgents.OpenHier
