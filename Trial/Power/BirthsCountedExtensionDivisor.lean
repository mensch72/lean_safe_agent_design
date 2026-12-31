import Trial.Power.BirthsCountedExtension

/-!
# Dummy invariance after a zero-weight extension

The added coordinate has no effect on the numerator.  Consequently, only the
divisor can obstruct dummy invariance.  This file makes that obstruction
exact on the edge-only flow and gives the reachable-situation sufficient
condition for an arbitrary flow.
-/

namespace SafeAgents.CountedExtension

open SafeAgents.CountedTime SafeAgents.WholeLow

variable {S H : Type}

/-- A zero-weight extension preserves the value at `s` when the old and new
divisors agree in every situation reachable from `s`.  No condition is needed
at unreachable situations. -/
theorem lowAt_extend_of_divisor_eq_on_reach [Fintype H]
    (F : Births.Flow S) (p : Births.LongPar)
    (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I : H → S → ℝ) (x : ℝ) (s : S)
    (hn : ∀ u, F.Reach s u → n' s u = n s u) :
    lowAt F p w n I s =
      lowAt F p (extendWeight w) n' (extendPower I x) s := by
  unfold lowAt lowFrom
  apply Births.longLow_congr p s
  intro u hu
  unfold present
  rw [countedSum_extend_of_divisor_eq p.ξ w n n' I x s u (hn u hu)]

/-- On the edge-only flow, agreement of the divisors at the evaluation
situation suffices for dummy invariance. -/
theorem lowAt_stays_extend_of_divisor_eq_at [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I : H → S → ℝ) (x : ℝ) (s : S) (hn : n' s s = n s s) :
    lowAt (Births.stays : Births.Flow S) p w n I s =
      lowAt (Births.stays : Births.Flow S) p (extendWeight w) n'
        (extendPower I x) s := by
  simp only [lowAt, lowFrom_stays, present]
  rw [countedSum_extend_of_divisor_eq p.ξ w n n' I x s s hn]

/-- **Exact local obstruction on the edge-only flow.**  If the old weights at
`s` are nonnegative and at least one is positive, and both divisors are
positive, then extension preserves even one fixed profile's value exactly
when the two divisors agree at `s`.  The added coordinate's arbitrary power
`x` is irrelevant because its effective weight is zero. -/
theorem lowAt_stays_extend_iff_divisor_eq_of_pos [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I : H → S → ℝ) (x : ℝ) (s : S)
    (hw : ∀ h, 0 ≤ w s h s) (hpos : ∃ h, 0 < w s h s)
    (hn : 0 < n s s) (hn' : 0 < n' s s) :
    lowAt (Births.stays : Births.Flow S) p w n I s =
      lowAt (Births.stays : Births.Flow S) p (extendWeight w) n'
        (extendPower I x) s ↔ n' s s = n s s := by
  have hA : 0 < ∑ h, w s h s * lowOf p.ξ (I h s) := by
    obtain ⟨h₀, hh₀⟩ := hpos
    exact Finset.sum_pos'
      (fun h _ => mul_nonneg (hw h) (lowOf_pos p.ξ _).le)
      ⟨h₀, Finset.mem_univ h₀, mul_pos hh₀ (lowOf_pos p.ξ _)⟩
  constructor
  · intro h
    simp only [lowAt, lowFrom_stays, present] at h
    rw [countedSum_extend] at h
    simp only [countedSum] at h
    have hpow := mul_left_cancel₀ p.κ_pos.ne' h
    have hsum : (∑ h, w s h s * lowOf p.ξ (I h s)) / n s s =
        (∑ h, w s h s * lowOf p.ξ (I h s)) / n' s s :=
      (Real.rpow_left_inj (div_pos hA hn).le (div_pos hA hn').le
        (div_ne_zero p.η_pos.ne' p.ξ_pos.ne')).1 hpow
    exact mul_left_cancel₀ hA.ne' ((div_eq_div_iff hn.ne' hn'.ne').1 hsum)
  · intro h
    exact lowAt_stays_extend_of_divisor_eq_at p w n n' I x s h

/-- Dummy invariance restricted to the edge-only flow. -/
def DummyInvarianceStays [Fintype H] (p : Births.LongPar)
    (w : S → H → S → ℝ) (n n' : S → S → ℝ) : Prop :=
  ∀ (I : H → S → ℝ) (s : S) (x : ℝ),
    lowAt (Births.stays : Births.Flow S) p w n I s =
      lowAt (Births.stays : Births.Flow S) p (extendWeight w) n'
        (extendPower I x) s

/-- **Sharp local criterion for all profiles on the edge-only flow.**  With
nonnegative old weights and positive divisors, a zero-weight extension leaves
all values at `s` unchanged exactly when either the divisor is unchanged at
`s` or all old weights at `s` vanish.  In the latter case both counted sums
are zero, so even a changed divisor cannot affect the value. -/
theorem stays_extend_invariant_at_iff [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ) (s : S)
    (hw : ∀ h, 0 ≤ w s h s) (hn : 0 < n s s) (hn' : 0 < n' s s) :
    (∀ (I : H → S → ℝ) (x : ℝ),
      lowAt (Births.stays : Births.Flow S) p w n I s =
        lowAt (Births.stays : Births.Flow S) p (extendWeight w) n'
          (extendPower I x) s) ↔
      n' s s = n s s ∨ ∀ h, w s h s = 0 := by
  constructor
  · intro h
    by_cases hz : ∀ h, w s h s = 0
    · exact Or.inr hz
    · left
      push Not at hz
      obtain ⟨h₀, hh₀⟩ := hz
      have hpos : ∃ h, 0 < w s h s :=
        ⟨h₀, lt_of_le_of_ne (hw h₀) (Ne.symm hh₀)⟩
      apply (lowAt_stays_extend_iff_divisor_eq_of_pos p w n n'
        (fun _ _ => 0) 0 s hw hpos hn hn').1
      exact h (fun _ _ => 0) 0
  · rintro (hdiv | hz) I x
    · exact lowAt_stays_extend_of_divisor_eq_at p w n n' I x s hdiv
    · have hsum : (∑ h, w s h s * lowOf p.ξ (I h s)) = 0 := by
        apply Finset.sum_eq_zero
        intro h _
        rw [hz h, zero_mul]
      have hcount : countedSum p.ξ w n I s s = 0 := by
        simp [countedSum, hsum]
      have hcount' : countedSum p.ξ (extendWeight w) n' (extendPower I x) s s = 0 := by
        rw [countedSum_extend, hsum, zero_div]
      simp [lowAt, lowFrom_stays, present, hcount, hcount',
        Real.zero_rpow (div_ne_zero p.η_pos.ne' p.ξ_pos.ne')]

/-- **Exact edge-only dummy-invariance criterion.**  The disjunction is
situational: at a situation with a positive old weight the divisor must be
unchanged, while at an all-zero-weight situation its change is immaterial. -/
theorem dummyInvarianceStays_iff [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (hw : ∀ s h, 0 ≤ w s h s)
    (hn : ∀ s, 0 < n s s) (hn' : ∀ s, 0 < n' s s) :
    DummyInvarianceStays p w n n' ↔
      ∀ s, n' s s = n s s ∨ ∀ h, w s h s = 0 := by
  constructor
  · intro h s
    exact (stays_extend_invariant_at_iff p w n n' s (hw s) (hn s) (hn' s)).1
      (fun I x => h I s x)
  · intro h I s x
    exact ((stays_extend_invariant_at_iff p w n n' s (hw s) (hn s) (hn' s)).2
      (h s)) I x

/-- Full dummy invariance, which quantifies over every flow, implies the
edge-only necessary condition at every situation. -/
theorem dummyInvariance_stays_condition [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (hw : ∀ s h, 0 ≤ w s h s)
    (hn : ∀ s, 0 < n s s) (hn' : ∀ s, 0 < n' s s)
    (h : DummyInvariance p w n n') :
    ∀ s, n' s s = n s s ∨ ∀ h, w s h s = 0 := by
  apply (dummyInvarianceStays_iff p w n n' hw hn hn').1
  intro I s x
  exact h Births.stays I s x

/-- For an arbitrary flow family, divisor agreement on every reachable pair
is sufficient for full dummy invariance. -/
theorem dummyInvariance_of_divisor_eq_on_reach [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (hn : ∀ (F : Births.Flow S) (s u : S), F.Reach s u → n' s u = n s u) :
    DummyInvariance p w n n' := by
  intro F I s x
  exact lowAt_extend_of_divisor_eq_on_reach F p w n n' I x s (hn F s)

/-- The one-player example fails even for the edge-only flow alone. -/
theorem not_dummyInvarianceStays_unit :
    ¬ DummyInvarianceStays (S := Unit) (H := Unit) unitPar oneWeight oneDivisor twoDivisor := by
  intro h
  exact dead_zero_weight_divisor_counterexample (h onePower () 0)

end SafeAgents.CountedExtension
