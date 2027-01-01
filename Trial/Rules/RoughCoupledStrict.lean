import Trial.Rules.RoughMisplacedInfimum

/-!
# Strict coupled-recurrence gaps at every horizon from two onward

The coupled and refined recurrences agree at ranks zero and one.  At rank two,
positive softness and a positive direct power error make the coupled policy shift
strictly smaller.  This makes both coupled components strictly smaller, and the
strict gaps propagate to every later rank.
-/

namespace SafeAgents.Rough.CoupledStrict

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough
open SafeAgents.Rough.TightRecurrence
open SafeAgents.Rough.MisplacedCoupled
open SafeAgents.Rough.MisplacedHorizon
open SafeAgents.Rough.MisplacedInfimum

variable {m : MetricPar} {εV εL ε₀ : ℝ}

/-- The exact one-step identity for the gap between the refined and coupled powers. -/
theorem powerRec_succ_sub_coupledPower_succ (m : MetricPar) (εV εL ε₀ : ℝ) (n : ℕ) :
    powerRec m εV εL ε₀ (n + 1) - coupledPower m εV εL ε₀ (n + 1) =
      (powerRec m εV εL ε₀ n - coupledPower m εV εL ε₀ n) +
        2 * m.β * (ruleBound m εV εL ε₀ n - coupledLevel m εV εL ε₀ n) := by
  rw [powerRec, coupledPower_succ]
  simp only [ruleHalf, coupledHalf]
  ring

/-- Under the usual nonnegativity hypotheses, the power gap is nondecreasing. -/
theorem powerRec_sub_coupledPower_le_succ (m : MetricPar) (hη : 0 < m.η)
    (hβ : 0 ≤ m.β) (hV : 0 ≤ εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) (n : ℕ) :
    powerRec m εV εL ε₀ n - coupledPower m εV εL ε₀ n ≤
      powerRec m εV εL ε₀ (n + 1) - coupledPower m εV εL ε₀ (n + 1) := by
  have hlevel : coupledLevel m εV εL ε₀ n ≤ ruleBound m εV εL ε₀ n :=
    (coupled_le_tight (εV := εV) (εL := εL) (ε₀ := ε₀)
      m hη hβ hV hL h0 n).2.trans
        (rec_le_ruleBound (εV := εV) (εL := εL) (ε₀ := ε₀)
          m hη hβ hV hL h0 n).2
  have hnonneg : 0 ≤ 2 * m.β *
      (ruleBound m εV εL ε₀ n - coupledLevel m εV εL ε₀ n) :=
    mul_nonneg (mul_nonneg (by norm_num) hβ) (sub_nonneg.mpr hlevel)
  calc
    powerRec m εV εL ε₀ n - coupledPower m εV εL ε₀ n ≤
        (powerRec m εV εL ε₀ n - coupledPower m εV εL ε₀ n) +
          2 * m.β * (ruleBound m εV εL ε₀ n - coupledLevel m εV εL ε₀ n) := by
      linarith
    _ = powerRec m εV εL ε₀ (n + 1) - coupledPower m εV εL ε₀ (n + 1) :=
      (powerRec_succ_sub_coupledPower_succ m εV εL ε₀ n).symm

/-- At rank two the coupled policy shift is strictly smaller than the old shift. -/
theorem coupledHalf_two_lt_ruleHalf_two_of_pos (m : MetricPar) (hβ : 0 < m.β)
    (hV : 0 < εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) :
    coupledHalf m εV εL ε₀ 2 < ruleHalf m εV εL ε₀ 2 := by
  change m.β * (coupledLevel m εV εL ε₀ 1 + εL) <
    m.β * (ruleBound m εV εL ε₀ 1 + εL)
  apply mul_lt_mul_of_pos_left _ hβ
  have hlevel : coupledLevel m εV εL ε₀ 1 < ruleBound m εV εL ε₀ 1 := by
    rw [coupledLevel_one_eq_longRec]
    exact longRec_one_lt_ruleBound m hβ hV hL h0
  linarith

/-- Both coupled components are strictly below their refined counterparts at rank two. -/
theorem coupled_lt_tight_two_of_pos (m : MetricPar) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hV : 0 < εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) :
    coupledPower m εV εL ε₀ 2 < powerRec m εV εL ε₀ 2 ∧
      coupledLevel m εV εL ε₀ 2 < longRec m εV εL ε₀ 2 := by
  have hHalf := coupledHalf_two_lt_ruleHalf_two_of_pos (εV := εV) (εL := εL) (ε₀ := ε₀)
    m hβ hV hL h0
  have hpower : coupledPower m εV εL ε₀ 1 = powerRec m εV εL ε₀ 1 := by
    rw [coupledPower_one', powerRec_one']
  have hlevel : coupledLevel m εV εL ε₀ 1 = longRec m εV εL ε₀ 1 :=
    coupledLevel_one_eq_longRec m εV εL ε₀
  have htwo : 2 * coupledHalf m εV εL ε₀ 2 < 2 * ruleHalf m εV εL ε₀ 2 := by
    linarith
  have hμ : 0 < max 1 (1 / m.η) := zero_lt_one.trans_le (le_max_left _ _)
  have hinv : 0 < 1 / m.η := by positivity
  constructor
  · rw [coupledPower_succ, powerRec]
    linarith
  · rw [coupledLevel_succ, longRec]
    apply max_lt
    · have hmul := mul_lt_mul_of_pos_right htwo hμ
      have hcurrent :
          2 * max 1 (1 / m.η) * coupledHalf m εV εL ε₀ 2 +
              (coupledPower m εV εL ε₀ 1 + εV + εL) <
            2 * max 1 (1 / m.η) * ruleHalf m εV εL ε₀ 2 +
              (powerRec m εV εL ε₀ 1 + εV + εL) := by
        rw [hpower]
        nlinarith
      exact hcurrent.trans_le (le_max_left _ _)
    · have hmul := mul_lt_mul_of_pos_right htwo hinv
      have hdiv : 2 * coupledHalf m εV εL ε₀ 2 / m.η <
          2 * ruleHalf m εV εL ε₀ 2 / m.η := by
        simpa only [div_eq_mul_inv, one_div, one_mul] using hmul
      have hlater : 2 * coupledHalf m εV εL ε₀ 2 / m.η +
            (coupledLevel m εV εL ε₀ 1 + εL) <
          2 * ruleHalf m εV εL ε₀ 2 / m.η +
            (longRec m εV εL ε₀ 1 + εL) := by
        rw [hlevel]
        linarith
      exact hlater.trans_le (le_max_right _ _)

/-- Strict component gaps propagate from one rank to the next. -/
theorem coupled_lt_tight_step_of_lt (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hV : 0 ≤ εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) {n : ℕ}
    (hstrict : coupledPower m εV εL ε₀ n < powerRec m εV εL ε₀ n ∧
      coupledLevel m εV εL ε₀ n < longRec m εV εL ε₀ n) :
    coupledPower m εV εL ε₀ (n + 1) < powerRec m εV εL ε₀ (n + 1) ∧
      coupledLevel m εV εL ε₀ (n + 1) < longRec m εV εL ε₀ (n + 1) := by
  have hH := coupledHalf_le_ruleHalf (εV := εV) (εL := εL) (ε₀ := ε₀)
    m hη hβ hV hL h0 (n + 1)
  have hμ0 : 0 ≤ max 1 (1 / m.η) := zero_le_one.trans (le_max_left _ _)
  have hinv0 : 0 ≤ 1 / m.η := by positivity
  have htwo : 2 * coupledHalf m εV εL ε₀ (n + 1) ≤
      2 * ruleHalf m εV εL ε₀ (n + 1) := by
    linarith
  constructor
  · rw [coupledPower_succ, powerRec]
    linarith [hstrict.1]
  · rw [coupledLevel_succ, longRec]
    apply max_lt
    · have hmul := mul_le_mul_of_nonneg_right htwo hμ0
      have hcurrent :
          2 * max 1 (1 / m.η) * coupledHalf m εV εL ε₀ (n + 1) +
              (coupledPower m εV εL ε₀ n + εV + εL) <
            2 * max 1 (1 / m.η) * ruleHalf m εV εL ε₀ (n + 1) +
              (powerRec m εV εL ε₀ n + εV + εL) := by
        nlinarith [hstrict.1]
      exact hcurrent.trans_le (le_max_left _ _)
    · have hmul := mul_le_mul_of_nonneg_right htwo hinv0
      have hdiv : 2 * coupledHalf m εV εL ε₀ (n + 1) / m.η ≤
          2 * ruleHalf m εV εL ε₀ (n + 1) / m.η := by
        simpa only [div_eq_mul_inv, one_div, one_mul] using hmul
      have hlater : 2 * coupledHalf m εV εL ε₀ (n + 1) / m.η +
            (coupledLevel m εV εL ε₀ n + εL) <
          2 * ruleHalf m εV εL ε₀ (n + 1) / m.η +
            (longRec m εV εL ε₀ n + εL) := by
        linarith [hstrict.2]
      exact hlater.trans_le (le_max_right _ _)

/-- From rank two onward, both coupled components are strictly sharper than the
refined recurrences which still use `ruleBound` for their policy shift. -/
theorem coupled_lt_tight_of_two_le (m : MetricPar) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hV : 0 < εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) {n : ℕ} (hn : 2 ≤ n) :
    coupledPower m εV εL ε₀ n < powerRec m εV εL ε₀ n ∧
      coupledLevel m εV εL ε₀ n < longRec m εV εL ε₀ n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  induction k with
  | zero =>
      simpa using coupled_lt_tight_two_of_pos (εV := εV) (εL := εL) (ε₀ := ε₀)
        m hη hβ hV hL h0
  | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 by omega]
      exact coupled_lt_tight_step_of_lt (εV := εV) (εL := εL) (ε₀ := ε₀)
        m hη hβ.le hV.le hL h0 (n := k + 2) (ih (by omega))

/-- The coupled power bound is strictly below `powerRec` at every rank from two onward. -/
theorem coupledPower_lt_powerRec_of_two_le (m : MetricPar) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hV : 0 < εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀)
    {n : ℕ} (hn : 2 ≤ n) :
    coupledPower m εV εL ε₀ n < powerRec m εV εL ε₀ n :=
  (coupled_lt_tight_of_two_le m hη hβ hV hL h0 hn).1

/-- The coupled level bound is strictly below `longRec` at every rank from two onward. -/
theorem coupledLevel_lt_longRec_of_two_le (m : MetricPar) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hV : 0 < εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀)
    {n : ℕ} (hn : 2 ≤ n) :
    coupledLevel m εV εL ε₀ n < longRec m εV εL ε₀ n :=
  (coupled_lt_tight_of_two_le m hη hβ hV hL h0 hn).2

/-- The two power recurrences agree at ranks zero and one, without any hypotheses. -/
theorem coupledPower_eq_powerRec_of_le_one (m : MetricPar) (εV εL ε₀ : ℝ)
    {n : ℕ} (hn : n ≤ 1) :
    coupledPower m εV εL ε₀ n = powerRec m εV εL ε₀ n := by
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · rfl
  · rw [coupledPower_one', powerRec_one']

/-- The two level recurrences agree at ranks zero and one, without any hypotheses. -/
theorem coupledLevel_eq_longRec_of_le_one (m : MetricPar) (εV εL ε₀ : ℝ)
    {n : ℕ} (hn : n ≤ 1) :
    coupledLevel m εV εL ε₀ n = longRec m εV εL ε₀ n := by
  have hn' : n = 0 ∨ n = 1 := by omega
  rcases hn' with rfl | rfl
  · rfl
  · exact coupledLevel_one_eq_longRec m εV εL ε₀

/-- With positive softness and direct power error, power recurrence equality holds
exactly at ranks zero and one. -/
theorem coupledPower_eq_powerRec_iff_of_pos (m : MetricPar) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hV : 0 < εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) (n : ℕ) :
    coupledPower m εV εL ε₀ n = powerRec m εV εL ε₀ n ↔ n ≤ 1 := by
  constructor
  · intro heq
    by_contra hn
    have hn2 : 2 ≤ n := by omega
    exact (ne_of_lt (coupledPower_lt_powerRec_of_two_le
      (εV := εV) (εL := εL) (ε₀ := ε₀) m hη hβ hV hL h0 hn2)) heq
  · exact coupledPower_eq_powerRec_of_le_one m εV εL ε₀

/-- With positive softness and direct power error, level recurrence equality holds
exactly at ranks zero and one. -/
theorem coupledLevel_eq_longRec_iff_of_pos (m : MetricPar) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hV : 0 < εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) (n : ℕ) :
    coupledLevel m εV εL ε₀ n = longRec m εV εL ε₀ n ↔ n ≤ 1 := by
  constructor
  · intro heq
    by_contra hn
    have hn2 : 2 ≤ n := by omega
    exact (ne_of_lt (coupledLevel_lt_longRec_of_two_le
      (εV := εV) (εL := εL) (ε₀ := ε₀) m hη hβ hV hL h0 hn2)) heq
  · exact coupledLevel_eq_longRec_of_le_one m εV εL ε₀

/-- For misplaced chance, the strict power gap persists at every horizon from two onward. -/
theorem misplaced_coupledPower_lt_powerRec_of_two_le (m : MetricPar)
    (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (δ : ℝ) (hδ : 0 < δ) (h1 : δ < 1) {n : ℕ} (hn : 2 ≤ n) :
    coupledPower m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 n <
      powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 n := by
  apply coupledPower_lt_powerRec_of_two_le m hη hβ _ _ le_rfl hn
  · exact div_pos (bitsLost_pos' hδ h1) (lt_min hζ zero_lt_one)
  · exact (div_pos (bitsLost_pos' hδ h1) hη).le

/-- The older refined bound is valid but not least at any misplaced-chance horizon
from two onward. -/
theorem powerRec_valid_but_not_least_misplaced_of_two_le (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (δ : ℝ) (hβ : 0 < m.β)
    (hδ : 0 < δ) (h1 : δ < 1) {n : ℕ} (hn : 2 ≤ n) :
    SoftMisplacedBoundAt m δ n
        (powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 n) ∧
      ¬ LeastSoftMisplacedBoundAt m δ n
        (powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 n) := by
  constructor
  · exact softMisplacedBoundAt_powerRec hζ hξ hη δ hβ.le hδ.le h1 n
  · intro hleast
    have hle := hleast.2 _
      (softMisplacedBoundAt_coupledPower hζ hξ hη δ hβ.le hδ.le h1 n)
    exact (not_le_of_gt (misplaced_coupledPower_lt_powerRec_of_two_le
      m hζ hη hβ δ hδ h1 hn)) hle

/-- Consequently the exact least misplaced-chance value is strictly below `powerRec`
at every horizon from two onward. -/
theorem softMisplacedBoundInf_lt_powerRec_of_two_le (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (δ : ℝ) (hβ : 0 < m.β) (hδ : 0 < δ) (h1 : δ < 1) {n : ℕ} (hn : 2 ≤ n) :
    softMisplacedBoundInf m δ n <
      powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 n := by
  have hle := (leastSoftMisplacedBoundAt_inf hζ hξ hη hp hω hβ.le hδ.le h1 n).2 _
    (softMisplacedBoundAt_coupledPower hζ hξ hη δ hβ.le hδ.le h1 n)
  exact hle.trans_lt (misplaced_coupledPower_lt_powerRec_of_two_le
    m hζ hη hβ δ hδ h1 hn)

end SafeAgents.Rough.CoupledStrict
