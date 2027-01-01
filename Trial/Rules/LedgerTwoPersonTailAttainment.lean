import Trial.Rules.LedgerTwoPersonRatioStructure

/-!
# Eventual tail bounds and finite attainment of the ledger constant

A bounded sequence whose eventual tail lies strictly below its supremum must
attain that supremum at some finite index.  We apply this order/limsup criterion
to the normalized two-person origin values, with the explicit rational threshold
`19 / 50`.
-/

namespace SafeAgents.Ledger.ExactFour.Convergence.TailM9

open Filter Set
open SafeAgents.Ledger.TwoPersonAsymptotic
open SafeAgents.Rough.TwoPersonRatioStructure

/-- An eventual bound strictly below the supremum also bounds the limsup
strictly below that supremum. -/
theorem limsup_lt_sSup_range_of_eventual_le {a : ℕ → ℝ}
    (ha' : BddBelow (range a)) {c : ℝ} (hc : c < sSup (range a))
    (h : ∀ᶠ n in atTop, a n ≤ c) :
    limsup a atTop < sSup (range a) :=
  (limsup_le_of_le ha'.isBoundedUnder_of_range.isCoboundedUnder_le h).trans_lt hc

/-- A bounded sequence with an eventual tail strictly below its supremum
attains its supremum at a finite index. -/
theorem exists_eq_sSup_range_of_eventual_le {a : ℕ → ℝ}
    (ha : BddAbove (range a)) (ha' : BddBelow (range a))
    {c : ℝ} (hc : c < sSup (range a))
    (h : ∀ᶠ n in atTop, a n ≤ c) :
    ∃ n, a n = sSup (range a) := by
  by_cases hno : ∃ n, a n = sSup (range a)
  · exact hno
  · have heq := csSup_range_eq_limsup_of_not_exists ha ha' hno
    have hlt := limsup_lt_sSup_range_of_eventual_le ha' hc h
    rw [← heq] at hlt
    exact (lt_irrefl _ hlt).elim

/-- The same attainment criterion with an explicit tail starting index. -/
theorem exists_eq_sSup_range_of_tail_le {a : ℕ → ℝ}
    (ha : BddAbove (range a)) (ha' : BddBelow (range a))
    {N : ℕ} {c : ℝ} (hc : c < sSup (range a))
    (h : ∀ n ≥ N, a n ≤ c) :
    ∃ n, a n = sSup (range a) :=
  exists_eq_sSup_range_of_eventual_le ha ha' hc (eventually_atTop.2 ⟨N, h⟩)

/-- An eventual normalized-ratio bound strictly below the least constant forces
the asymptotic constant to be strictly smaller. -/
theorem asymptoticConstantFromTwo_lt_leastConstantFromTwo_of_eventual_le
    {c : ℝ} (hc : c < leastConstantFromTwo)
    (h : ∀ᶠ k in atTop, shiftedOriginRatio k ≤ c) :
    asymptoticConstantFromTwo < leastConstantFromTwo := by
  exact limsup_lt_sSup_range_of_eventual_le shiftedOriginRatio_bddBelow hc h

/-- Such an eventual bound forces finite attainment of the least constant. -/
theorem exists_shiftedOriginRatio_eq_leastConstantFromTwo_of_eventual_le
    {c : ℝ} (hc : c < leastConstantFromTwo)
    (h : ∀ᶠ k in atTop, shiftedOriginRatio k ≤ c) :
    ∃ k, shiftedOriginRatio k = leastConstantFromTwo := by
  exact exists_eq_sSup_range_of_eventual_le
    shiftedOriginRatio_bddAbove shiftedOriginRatio_bddBelow hc h

/-- Explicit rational threshold: if the eventual normalized ratio is at most
`19 / 50`, the least constant is attained at a finite shifted index. -/
theorem exists_shiftedOriginRatio_eq_leastConstantFromTwo_of_eventual_le_19_50
    (h : ∀ᶠ k in atTop, shiftedOriginRatio k ≤ 19 / 50) :
    ∃ k, shiftedOriginRatio k = leastConstantFromTwo :=
  exists_shiftedOriginRatio_eq_leastConstantFromTwo_of_eventual_le
    ratio_three_gt_19_50_leastConstantFromTwo h

/-- In original horizon coordinates, the explicit `19 / 50` tail hypothesis
forces attainment at some horizon at least three. -/
theorem exists_horizon_three_eq_leastConstantFromTwo_of_eventual_le_19_50
    (h : ∀ᶠ k in atTop, shiftedOriginRatio k ≤ 19 / 50) :
    ∃ n : ℕ, 3 ≤ n ∧ originRatio n = leastConstantFromTwo := by
  apply exists_horizon_three_le_eq_leastConstantFromTwo_of_asymptotic_lt
  exact (limsup_le_of_le
    shiftedOriginRatio_bddBelow.isBoundedUnder_of_range.isCoboundedUnder_le h).trans_lt
      ratio_three_gt_19_50_leastConstantFromTwo

end SafeAgents.Ledger.ExactFour.Convergence.TailM9
