import Trial.Rules.LedgerTwoPersonHorizonTwoGeneral
import Trial.Rules.LedgerTwoPersonSlack

/-!
# An additive improvement of the two-person square-root bound

For horizons at least two, the exact two-step formula leaves a uniform
additive deficit in the variance bound.  The proof propagates that deficit by
averaging over each offer's own lot and uses slack saturation on the linear
branch.
-/

namespace SafeAgents.Ledger.TwoPersonDeficitBound

open Finset SafeAgents.Ledger.TwoPersonOffers SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf
open SafeAgents.Ledger.TwoPersonSmallHorizons
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
open SafeAgents.Ledger.TwoPersonSlack

/-- The unit-gain square-root term, without its midpoint. -/
noncomputable def deficitSqrt (n : ℕ) (h : ℝ) : ℝ :=
  Real.sqrt (h ^ 2 + (n : ℝ) / 4)

/-- The radial upper bound with an additive deficit of `1 / 32`. -/
noncomputable def deficitRadial (n : ℕ) (h : ℝ) : ℝ :=
  max |h| (deficitSqrt n h - 1 / 32)

/-- The polynomial estimate behind the exact two-step base case. -/
lemma one_le_twoStep_product {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 ≤ (3 - 2 * t) * (t ^ 2 + 1 / 2) := by
  have ht3 : t ^ 3 ≤ t ^ 2 := by
    have h := mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht1)
    nlinarith
  nlinarith [sq_nonneg (t - 1 / 2)]

/-- The exact two-step radial formula is below the deficit bound. -/
lemma radialTwoUnit_le_deficit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    4 - t - 2 * Real.sqrt (3 - 2 * t) ≤
      Real.sqrt (t ^ 2 + (2 : ℝ) / 4) - 1 / 32 := by
  let A := Real.sqrt (3 - 2 * t)
  let B := Real.sqrt (t ^ 2 + (2 : ℝ) / 4)
  have hA0 : 0 ≤ 3 - 2 * t := by linarith
  have hB0 : 0 ≤ t ^ 2 + (2 : ℝ) / 4 := by positivity
  have hAsq : A ^ 2 = 3 - 2 * t := Real.sq_sqrt hA0
  have hBsq : B ^ 2 = t ^ 2 + (2 : ℝ) / 4 := Real.sq_sqrt hB0
  have hP := one_le_twoStep_product ht0 ht1
  have hAB : 1 ≤ A * B := by
    rw [← Real.sqrt_mul hA0]
    have hs := Real.sqrt_le_sqrt hP
    norm_num only [Real.sqrt_one] at hs
    convert hs using 1 <;> norm_num
  have hleft0 : 0 ≤ 4 - t + 1 / 32 := by linarith
  have hright0 : 0 ≤ B + 2 * A := by
    dsimp only [A, B]
    positivity
  have hsq : (4 - t + 1 / 32) ^ 2 ≤ (B + 2 * A) ^ 2 := by
    norm_num only [Nat.cast_ofNat] at hBsq ⊢
    nlinarith [hAsq, hBsq, hAB, ht0]
  have hmain : 4 - t + 1 / 32 ≤ B + 2 * A :=
    (sq_le_sq₀ hleft0 hright0).1 hsq
  dsimp only [A, B] at hmain
  norm_num only [Nat.cast_ofNat] at hmain ⊢
  linarith

/-- On the exact two-step formula's nonsaturated branch, the deficit bound
applies. -/
lemma radialTwoFormula_le_deficit (h : ℝ) :
    radialTwoFormula 1 h ≤ deficitRadial 2 h := by
  unfold radialTwoFormula
  split_ifs with hh
  · have ht0 : 0 ≤ |h| := abs_nonneg h
    have hmain := radialTwoUnit_le_deficit ht0 hh
    norm_num [abs_abs, div_one] at hmain ⊢
    unfold deficitRadial deficitSqrt
    norm_num
    linarith [le_max_right |h| (Real.sqrt (h ^ 2 + 1 / 2) - 1 / 32)]
  · exact le_max_left _ _

/-- Every state within radius `(n + 3) / 2` lies on the square-root branch.
The numerical choice `1 / 32` makes the squared inequality particularly
simple. -/
lemma abs_le_deficitSqrt_sub {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : |x| ≤ ((n : ℝ) + 3) / 2) :
    |x| ≤ deficitSqrt n x - 1 / 32 := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqrt : |x| + 1 / 32 ≤ deficitSqrt n x := by
    rw [deficitSqrt, Real.le_sqrt (by positivity) (by positivity)]
    have habs : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith [abs_nonneg x]
  linarith

/-- The square-root-branch rewrite used at both continuations. -/
lemma deficitRadial_eq_of_le {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (hx : |x| ≤ ((n : ℝ) + 3) / 2) :
    deficitRadial n x = deficitSqrt n x - 1 / 32 :=
  max_eq_right (abs_le_deficitSqrt_sub hn hx)

/-- The offer-averaged square-root step, isolated from the midpoint. -/
lemma actionAvg_deficitSqrt_le {o : Offer Bool Bool} (ho : o.Within 1)
    (n : ℕ) (D : ℝ × ℝ) :
    actionAvg o (fun a => deficitSqrt n (halfDiff (move D o a))) ≤
      deficitSqrt (n + 1) (halfDiff D) := by
  have h := actionAvg_sqrtBound_le (G := 1) ho n D
  dsimp only [sqrtBound, deficitSqrt] at h ⊢
  rw [actionAvg_add, actionAvg_mid_move ho] at h
  push_cast at h ⊢
  norm_num only [one_pow, mul_one] at h ⊢
  linarith

/-- Each continuation half-difference moves by at most the unit gain bound. -/
lemma abs_halfDiff_move_sub_le {o : Offer Bool Bool} (ho : o.Within 1)
    (D : ℝ × ℝ) (a : Bool) :
    |halfDiff (move D o a) - halfDiff D| ≤ 1 := by
  let p := o.lot false
  let q := o.lot true
  let x := halfDiff (move D o false) - halfDiff D
  let z := halfDiff (move D o true) - halfDiff D
  have hp : 0 ≤ p := ho.law.1 false
  have hq : 0 ≤ q := ho.law.1 true
  have hpq : p + q = 1 := by
    dsimp only [p, q]
    simpa only [Fintype.sum_bool, add_comm] using ho.law.2
  have hp1 : p ≤ 1 := by linarith
  have hq1 : q ≤ 1 := by linarith
  have havg := actionAvg_halfDiff_move (G := 1) ho D
  have hmean : p * x + q * z = 0 := by
    dsimp only [actionAvg] at havg
    dsimp only [p, q, x, z]
    linear_combination havg - halfDiff D * hpq
  have hrange : |x - z| ≤ 1 := by
    have hxyz : x - z = halfDiff (move D o false) - halfDiff (move D o true) := by
      dsimp only [x, z]
      ring
    rw [hxyz, abs_sub_comm]
    exact halfDiff_move_range (G := 1) ho D
  have hx : x = q * (x - z) := eq_mul_sub_of_weighted hpq hmean
  have hz : z = p * (z - x) := eq_mul_sub_of_weighted' hpq hmean
  cases a with
  | false =>
      change |x| ≤ 1
      rw [hx, abs_mul, abs_of_nonneg hq]
      calc
        q * |x - z| ≤ 1 * |x - z| :=
          mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
        _ ≤ 1 := by simpa using hrange
  | true =>
      change |z| ≤ 1
      rw [hz, abs_mul, abs_of_nonneg hp]
      calc
        p * |z - x| ≤ 1 * |z - x| :=
          mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
        _ ≤ 1 := by
          rw [abs_sub_comm]
          simpa using hrange

/-- The one-step scalar inequality away from the slack-saturated branch. -/
lemma actionAvg_deficitRadial_le {o : Offer Bool Bool} (ho : o.Within 1)
    {n : ℕ} (hn : 2 ≤ n) (D : ℝ × ℝ)
    (hsmall : |halfDiff D| ≤ ((n : ℝ) + 1) / 2) :
    actionAvg o (fun a => deficitRadial n (halfDiff (move D o a))) ≤
      deficitSqrt (n + 1) (halfDiff D) - 1 / 32 := by
  have hf := abs_halfDiff_move_sub_le ho D false
  have ht := abs_halfDiff_move_sub_le ho D true
  have hf' : |halfDiff (move D o false)| ≤ ((n : ℝ) + 3) / 2 := by
    have h := abs_sub_abs_le_abs_sub (halfDiff (move D o false)) (halfDiff D)
    linarith
  have ht' : |halfDiff (move D o true)| ≤ ((n : ℝ) + 3) / 2 := by
    have h := abs_sub_abs_le_abs_sub (halfDiff (move D o true)) (halfDiff D)
    linarith
  have hfrw := deficitRadial_eq_of_le hn hf'
  have htrw := deficitRadial_eq_of_le hn ht'
  simp only [actionAvg, hfrw, htrw]
  have havg := actionAvg_deficitSqrt_le ho n D
  have hpq : o.lot false + o.lot true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using ho.law.2
  simp only [actionAvg] at havg ⊢
  push_cast at havg ⊢
  linarith [havg, hpq]

/-- The additive-deficit bound at every state and every horizon at least two. -/
theorem value_le_deficitBound (n : ℕ) (hn : 2 ≤ n) (D : ℝ × ℝ) :
    value 1 n D ≤ mid D + deficitRadial n (halfDiff D) := by
  induction n, hn using Nat.le_induction generalizing D with
  | base =>
      rw [value_two_eq (by norm_num : (0 : ℝ) < 1)]
      exact add_le_add le_rfl (radialTwoFormula_le_deficit _)
  | succ n hn ih =>
      by_cases hlarge : ((n + 1 : ℕ) : ℝ) ≤ 2 * |halfDiff D|
      · rw [value_eq_mid_add_radialValue (by norm_num) (n + 1) D,
          radialValue_eq_abs_of_slack (by norm_num) (n + 1) _ (by simpa using hlarge)]
        exact add_le_add le_rfl (le_max_left _ _)
      · have hsmall : |halfDiff D| ≤ ((n : ℝ) + 1) / 2 := by
          push_cast at hlarge ⊢
          linarith
        change sSup (nextValues 1 (value 1 n) D) ≤ _
        apply csSup_le (nextValues_nonempty (by norm_num) _ _)
        rintro x ⟨o, ho, rfl⟩
        have hmin : min (value 1 n (move D o false)) (value 1 n (move D o true)) ≤
            actionAvg o (fun a => value 1 n (move D o a)) := by
          simpa only [actionAvg, min_comm] using
            (min_le_actionAvg ho (fun a => value 1 n (move D o a)))
        have hvals : actionAvg o (fun a => value 1 n (move D o a)) ≤
            actionAvg o (fun a => mid (move D o a) +
              deficitRadial n (halfDiff (move D o a))) := by
          unfold actionAvg
          exact add_le_add
            (mul_le_mul_of_nonneg_left (ih (move D o true)) (ho.law.1 true))
            (mul_le_mul_of_nonneg_left (ih (move D o false)) (ho.law.1 false))
        rw [actionAvg_add, actionAvg_mid_move ho] at hvals
        have havg := actionAvg_deficitRadial_le ho hn D hsmall
        have hmax := le_max_right |halfDiff D|
          (deficitSqrt (n + 1) (halfDiff D) - 1 / 32)
        push_cast at havg hmax ⊢
        unfold deficitRadial
        linarith

/-- At the origin, the unit-gain value improves `value_sqrt_half` by `1 / 32`
at every horizon at least two. -/
theorem value_origin_le_sqrt_sub (n : ℕ) (hn : 2 ≤ n) :
    value 1 n (0, 0) ≤ Real.sqrt n / 2 - 1 / 32 := by
  have h := value_le_deficitBound n hn (0, 0)
  have hsqrt : deficitSqrt n 0 = Real.sqrt n / 2 := by
    rw [deficitSqrt]
    norm_num only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Nat.cast_ofNat]
    rw [show (n : ℝ) / 4 = (n : ℝ) * (1 / 4) by ring,
      Real.sqrt_mul (Nat.cast_nonneg n)]
    norm_num
    ring
  have hdef : deficitRadial n 0 = deficitSqrt n 0 - 1 / 32 := by
    unfold deficitRadial
    apply max_eq_right
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hsqrt0 : 1 / 32 ≤ deficitSqrt n 0 := by
      rw [hsqrt]
      have hs : (1 : ℝ) ≤ Real.sqrt n := by
        rw [Real.one_le_sqrt]
        exact_mod_cast (show 1 ≤ n by omega)
      linarith [Real.sqrt_nonneg n]
    linarith
  simp only [mid, halfDiff, add_zero, sub_self, zero_div, abs_zero] at h
  rw [hdef, hsqrt] at h
  simpa using h

end SafeAgents.Ledger.TwoPersonDeficitBound
