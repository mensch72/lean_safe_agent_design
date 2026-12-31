import Trial.Power.BirthsCountedExtensionDivisor
import Trial.Power.BirthsWhole

/-!
# Exact classification of dummy invariance under a varying divisor

A zero-weight extension leaves the numerator unchanged, so only the divisor can
obstruct dummy invariance.  The edge-only flow gives the diagonal condition.
For two distinct situations, the one-step flow from the evaluation to the other
situation reduces the same argument to that other situation: the present value
at the evaluation is common to both sides and the discount factor is positive.
Consequently the reachable-situation condition is not only sufficient but also
necessary when dummy invariance is required for every flow.
-/

namespace SafeAgents.CountedExtension.Classification

open SafeAgents.CountedTime SafeAgents.WholeLow

variable {S H : Type}

/-- Dummy invariance on the edge-only flow gives equality of the two present
values at the evaluation situation itself. -/
theorem present_extend_diagonal_of_dummyInvariance [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (h : DummyInvariance p w n n') (I : H → S → ℝ) (s : S) (x : ℝ) :
    present p.ξ p.η w n I s s =
      present p.ξ p.η (extendWeight w) n' (extendPower I x) s s := by
  have e := h Births.stays I s x
  simp only [lowAt, lowFrom_stays] at e
  exact mul_left_cancel₀ p.κ_pos.ne' e

/-- At one fixed evaluation and summed situation, a positive old numerator
makes equality before and after a zero-weight extension equivalent to equality
of the two divisors. -/
theorem present_extend_iff_divisor_eq_of_pos [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I : H → S → ℝ) (x : ℝ) (s u : S)
    (hw : ∀ h, 0 ≤ w s h u) (hpos : ∃ h, 0 < w s h u)
    (hn : 0 < n s u) (hn' : 0 < n' s u) :
    present p.ξ p.η w n I s u =
        present p.ξ p.η (extendWeight w) n' (extendPower I x) s u ↔
      n' s u = n s u := by
  have hA : 0 < ∑ h, w s h u * lowOf p.ξ (I h u) := by
    obtain ⟨h₀, hh₀⟩ := hpos
    exact Finset.sum_pos'
      (fun h _ => mul_nonneg (hw h) (lowOf_pos p.ξ _).le)
      ⟨h₀, Finset.mem_univ h₀, mul_pos hh₀ (lowOf_pos p.ξ _)⟩
  constructor
  · intro h
    unfold present at h
    rw [countedSum_extend] at h
    simp only [countedSum] at h
    have hsum : (∑ h, w s h u * lowOf p.ξ (I h u)) / n s u =
        (∑ h, w s h u * lowOf p.ξ (I h u)) / n' s u :=
      (Real.rpow_left_inj (div_pos hA hn).le (div_pos hA hn').le
        (div_ne_zero p.η_pos.ne' p.ξ_pos.ne')).1 h
    exact mul_left_cancel₀ hA.ne' ((div_eq_div_iff hn.ne' hn'.ne').1 hsum)
  · intro h
    unfold present
    rw [countedSum_extend_of_divisor_eq p.ξ w n n' I x s u h]

/-- On the one-step flow from `s` to a distinct `u`, dummy invariance forces
the divisors to agree at `u` whenever some old weight there is positive. -/
theorem divisor_eq_of_dummyInvariance_oneStep [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (h : DummyInvariance p w n n') {s u : S} (hsu : s ≠ u)
    (I : H → S → ℝ) (x : ℝ)
    (hw : ∀ h, 0 ≤ w s h u) (hpos : ∃ h, 0 < w s h u)
    (hn : 0 < n s u) (hn' : 0 < n' s u) :
    n' s u = n s u := by
  apply (present_extend_iff_divisor_eq_of_pos p w n n' I x s u hw hpos hn hn').1
  have e := h (Births.oneStep hsu) I s x
  change Births.longLow (Births.oneStep hsu) p (present p.ξ p.η w n I s) s =
    Births.longLow (Births.oneStep hsu) p
      (present p.ξ p.η (extendWeight w) n' (extendPower I x) s) s at e
  rw [Births.oneStep_value hsu, Births.oneStep_value hsu] at e
  rw [present_extend_diagonal_of_dummyInvariance p w n n' h I s x] at e
  have e' := add_left_cancel e
  exact mul_left_cancel₀ (mul_pos (Real.exp_pos _) p.κ_pos).ne' e'

/-- If at every reachable situation either the divisor is unchanged or all old
weights vanish, a zero-weight extension preserves the long-term value. -/
theorem lowAt_extend_of_invariant_on_reach [Fintype H]
    (F : Births.Flow S) (p : Births.LongPar)
    (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I : H → S → ℝ) (x : ℝ) (s : S)
    (h : ∀ u, F.Reach s u → n' s u = n s u ∨ ∀ h, w s h u = 0) :
    lowAt F p w n I s =
      lowAt F p (extendWeight w) n' (extendPower I x) s := by
  unfold lowAt lowFrom
  apply Births.longLow_congr p s
  intro u hu
  unfold present
  have hc : countedSum p.ξ w n I s u =
      countedSum p.ξ (extendWeight w) n' (extendPower I x) s u := by
    rcases h u hu with hdiv | hz
    · exact countedSum_extend_of_divisor_eq p.ξ w n n' I x s u hdiv
    · rw [countedSum_extend]
      simp [countedSum, hz]
  rw [hc]

/-- **Exact dummy-invariance classification.**  For nonnegative old weights and
positive divisors, a zero-weight extension preserves every long-term value for
every flow exactly when, at each evaluation and summed situation, either the
divisor is unchanged or all old weights there vanish.  In the latter case both
numerators are zero, so the divisor is immaterial. -/
theorem dummyInvariance_iff [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (hw : ∀ s h u, 0 ≤ w s h u)
    (hn : ∀ s u, 0 < n s u) (hn' : ∀ s u, 0 < n' s u) :
    DummyInvariance p w n n' ↔
      ∀ s u, n' s u = n s u ∨ ∀ h, w s h u = 0 := by
  constructor
  · intro h s u
    by_cases hsu : s = u
    · subst u
      exact (stays_extend_invariant_at_iff p w n n' s
        (fun h => hw s h s) (hn s s) (hn' s s)).1
        (fun I x => h Births.stays I s x)
    · by_cases hz : ∀ h, w s h u = 0
      · exact Or.inr hz
      · left
        push Not at hz
        obtain ⟨h₀, hh₀⟩ := hz
        have hpos : ∃ h, 0 < w s h u :=
          ⟨h₀, lt_of_le_of_ne (hw s h₀ u) (Ne.symm hh₀)⟩
        exact divisor_eq_of_dummyInvariance_oneStep p w n n' h hsu
          (fun _ _ => 0) 0 (fun h => hw s h u) hpos (hn s u) (hn' s u)
  · intro h F I s x
    apply lowAt_extend_of_invariant_on_reach F p w n n' I x s
    intro u _
    exact h s u

/-- **Positive-weight classification.**  With a nonempty player type and
strictly positive old weights, dummy invariance for every flow holds exactly
when the old and extended divisors are identical at every pair of situations. -/
theorem dummyInvariance_iff_divisor_eq_of_pos [Fintype H] [Nonempty H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (hw : ∀ s h u, 0 < w s h u)
    (hn : ∀ s u, 0 < n s u) (hn' : ∀ s u, 0 < n' s u) :
    DummyInvariance p w n n' ↔ ∀ s u, n' s u = n s u := by
  constructor
  · intro h s u
    rcases (dummyInvariance_iff p w n n' (fun s h u => (hw s h u).le) hn hn').1 h s u with
      hdiv | hz
    · exact hdiv
    · exact ((hw s (Classical.choice inferInstance) u).ne' (hz _)).elim
  · intro h
    apply (dummyInvariance_iff p w n n' (fun s h u => (hw s h u).le) hn hn').2
    intro s u
    exact Or.inl (h s u)

/-- **Reachable-situation form of the exact classification.**  The previous
sufficient condition, quantified over all flows, is also necessary.  The
zero-weight alternative is needed only at situations where every old weight
vanishes. -/
theorem dummyInvariance_iff_on_reach [Fintype H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (hw : ∀ s h u, 0 ≤ w s h u)
    (hn : ∀ s u, 0 < n s u) (hn' : ∀ s u, 0 < n' s u) :
    DummyInvariance p w n n' ↔
      ∀ (F : Births.Flow S) (s u : S), F.Reach s u →
        (n' s u = n s u ∨ ∀ h, w s h u = 0) := by
  constructor
  · intro h F s u _
    exact (dummyInvariance_iff p w n n' hw hn hn').1 h s u
  · intro h F I s x
    apply lowAt_extend_of_invariant_on_reach F p w n n' I x s
    intro u hu
    exact h F s u hu

/-- For strictly positive weights on a nonempty player type, full dummy
invariance is exactly divisor agreement on every reachable pair in every flow. -/
theorem dummyInvariance_iff_divisor_eq_on_reach_of_pos [Fintype H] [Nonempty H]
    (p : Births.LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (hw : ∀ s h u, 0 < w s h u)
    (hn : ∀ s u, 0 < n s u) (hn' : ∀ s u, 0 < n' s u) :
    DummyInvariance p w n n' ↔
      ∀ (F : Births.Flow S) (s u : S), F.Reach s u → n' s u = n s u := by
  constructor
  · intro h F s u _
    exact (dummyInvariance_iff_divisor_eq_of_pos p w n n' hw hn hn').1 h s u
  · exact dummyInvariance_of_divisor_eq_on_reach p w n n'

/-- **Classification uniformly in evaluation-independent positive weights.**
For a fixed pair of positive divisors, dummy invariance for every positive
weight function independent of the evaluation is equivalent to equality of the
two divisors.  Evaluation-independence of the weights is not needed for the
reverse direction. -/
theorem forall_evalIndependent_dummyInvariance_iff [Fintype H] [Nonempty H]
    (p : Births.LongPar) (n n' : S → S → ℝ)
    (hn : ∀ s u, 0 < n s u) (hn' : ∀ s u, 0 < n' s u) :
    (∀ (w : S → H → S → ℝ), (∀ s h u, 0 < w s h u) →
      (∀ s s' u h, w s h u = w s' h u) → DummyInvariance p w n n') ↔
    ∀ s u, n' s u = n s u := by
  constructor
  · intro h
    let w : S → H → S → ℝ := fun _ _ _ => 1
    have hw : ∀ s h u, 0 < w s h u := by intros; norm_num [w]
    have hwi : ∀ s s' u h, w s h u = w s' h u := by intros; rfl
    exact (dummyInvariance_iff_divisor_eq_of_pos p w n n' hw hn hn').1 (h w hw hwi)
  · intro h w _ _
    exact dummyInvariance_of_divisor_eq p w n n' h

end SafeAgents.CountedExtension.Classification
