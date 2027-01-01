import Trial.Rules.LedgerTwoPersonQuadraticThree
import Trial.Rules.LedgerTwoPersonHorizonFourLower
import Trial.Rules.LedgerTwoPersonLimsup

/-!
# A recursive quadratic envelope for the two-person ledger

The global quadratic majorant for the exact horizon-two formula propagates
through the Bellman recursion.  The half-difference variance increases by at
most `1 / 4` per offer, so the constant term increases by `1 / 9` per step.
At horizon four this gives the explicit origin upper bound `113 / 144`.
-/

namespace SafeAgents.Ledger.TwoPersonQuadraticEnvelope

open Finset SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers
  SafeAgents.Ledger.TwoPersonValue SafeAgents.Ledger.TwoPersonValue.SqrtHalf
  SafeAgents.Ledger.TwoPersonMetric SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
  SafeAgents.Ledger.TwoPersonDeficitBound
  SafeAgents.Ledger.TwoPersonQuadraticThree
  SafeAgents.Ledger.TwoPersonHorizonFourLower
  SafeAgents.Ledger.TwoPersonAsymptotic

/-- The radial part of the recursive quadratic majorant at horizon `n`. -/
noncomputable def radialBound (n : ℕ) (h : ℝ) : ℝ :=
  4 / 9 * h ^ 2 + ((n : ℝ) / 9 + 49 / 144)

/-- One offer-averaged step for the recursive quadratic majorant. -/
lemma actionAvg_radialBound_le {o : Offer Bool Bool} (ho : o.Within 1)
    (n : ℕ) (D : ℝ × ℝ) :
    actionAvg o (fun a => radialBound n (halfDiff (move D o a))) ≤
      radialBound (n + 1) (halfDiff D) := by
  have hsq := actionAvg_sq_halfDiff_move ho D
  have hrange := halfDiff_move_range (G := 1) ho D
  have hrange_sq :
      (halfDiff (move D o true) - halfDiff (move D o false)) ^ 2 ≤ 1 := by
    rw [abs_le] at hrange
    nlinarith [mul_nonneg
      (by linarith : 0 ≤ 1 - (halfDiff (move D o true) -
        halfDiff (move D o false)))
      (by linarith : 0 ≤ 1 + (halfDiff (move D o true) -
        halfDiff (move D o false)))]
  have hpq : o.lot true * o.lot false ≤ 1 / 4 := by
    have hlaw := lot_sum ho
    nlinarith [sq_nonneg (o.lot true - o.lot false)]
  have hvar : o.lot true * o.lot false *
      (halfDiff (move D o true) - halfDiff (move D o false)) ^ 2 ≤ 1 / 4 := by
    have h := mul_le_mul hpq hrange_sq (sq_nonneg _)
      (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  calc
    actionAvg o (fun a => radialBound n (halfDiff (move D o a))) =
        4 / 9 * actionAvg o (fun a => (halfDiff (move D o a)) ^ 2) +
          ((n : ℝ) / 9 + 49 / 144) := by
      unfold radialBound actionAvg
      have hsum := lot_sum ho
      linear_combination ((n : ℝ) / 9 + 49 / 144) * hsum
    _ = 4 / 9 * ((halfDiff D) ^ 2 + o.lot true * o.lot false *
        (halfDiff (move D o true) - halfDiff (move D o false)) ^ 2) +
          ((n : ℝ) / 9 + 49 / 144) := by rw [hsq]
    _ ≤ 4 / 9 * ((halfDiff D) ^ 2 + 1 / 4) +
          ((n : ℝ) / 9 + 49 / 144) := by
      have h := mul_le_mul_of_nonneg_left hvar (by norm_num : (0 : ℝ) ≤ 4 / 9)
      nlinarith
    _ = radialBound (n + 1) (halfDiff D) := by
      unfold radialBound
      push_cast
      ring

/-- The quadratic majorant is valid at every state and every horizon at least
two.  The midpoint is preserved exactly by each offer average. -/
theorem value_le_quadraticEnvelope (n : ℕ) (hn : 2 ≤ n) (D : ℝ × ℝ) :
    value 1 n D ≤ mid D + radialBound n (halfDiff D) := by
  induction n, hn using Nat.le_induction generalizing D with
  | base =>
      convert value_two_le_quadratic D using 1 <;> norm_num [radialBound]
  | succ n hn ih =>
      change sSup (nextValues 1 (value 1 n) D) ≤ _
      apply csSup_le (nextValues_nonempty (by norm_num) _ _)
      rintro x ⟨o, ho, rfl⟩
      have hmin : min (value 1 n (move D o false)) (value 1 n (move D o true)) ≤
          actionAvg o (fun a => value 1 n (move D o a)) := by
        simpa only [actionAvg, min_comm] using
          (min_le_actionAvg ho (fun a => value 1 n (move D o a)))
      refine hmin.trans ?_
      have hvals : actionAvg o (fun a => value 1 n (move D o a)) ≤
          actionAvg o (fun a => mid (move D o a) +
            radialBound n (halfDiff (move D o a))) := by
        unfold actionAvg
        exact add_le_add
          (mul_le_mul_of_nonneg_left (ih (move D o true)) (ho.law.1 true))
          (mul_le_mul_of_nonneg_left (ih (move D o false)) (ho.law.1 false))
      refine hvals.trans ?_
      rw [actionAvg_add, actionAvg_mid_move ho]
      exact add_le_add le_rfl (actionAvg_radialBound_le ho n D)

/-- At the origin the recursive envelope is affine in the horizon. -/
theorem value_origin_le_quadraticEnvelope (n : ℕ) (hn : 2 ≤ n) :
    value 1 n (0, 0) ≤ (n : ℝ) / 9 + 49 / 144 := by
  have h := value_le_quadraticEnvelope n hn (0, 0)
  simpa [radialBound, mid, halfDiff] using h

/-- The horizon-four origin upper bound certified by two variance steps. -/
theorem value_four_origin_le_113_144 : value 1 4 (0, 0) ≤ 113 / 144 := by
  have h := value_origin_le_quadraticEnvelope 4 (by norm_num)
  norm_num at h ⊢
  exact h

/-- Two-sided rigorous bounds for the exact horizon-four origin value. -/
theorem value_four_origin_bounds :
    (7 - Real.sqrt 31) / 2 ≤ value 1 4 (0, 0) ∧
      value 1 4 (0, 0) ≤ 113 / 144 := by
  constructor
  · simpa only [fourCandidate] using fourCandidate_le_value_four_origin_unit
  · exact value_four_origin_le_113_144

/-- The normalized horizon-four origin ratio is at most `113 / 288`. -/
theorem originRatio_four_le_113_288 : originRatio 4 ≤ 113 / 288 := by
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [originRatio]
  simp only [Nat.cast_ofNat]
  rw [hs]
  have h := div_le_div_of_nonneg_right value_four_origin_le_113_144 (by norm_num : (0 : ℝ) ≤ 2)
  norm_num at h ⊢
  exact h

end SafeAgents.Ledger.TwoPersonQuadraticEnvelope
