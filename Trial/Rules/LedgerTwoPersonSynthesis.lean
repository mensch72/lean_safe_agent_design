import Trial.Rules.LedgerMany
import Trial.Rules.LedgerTwoPersonOffers

/-!
# Checked two-person consequences of the ledger estimates

The main lower-bound theorem packages the policy-dependent tilt offers from
`LedgerMany.two_kinds` with the explicit rational constant `1/8`.  The upper-bound
theorem is deliberately finite-horizon: at one choice, an arbitrary finite menu
has an action for which both shortfalls are at most `G/2`.
-/

namespace SafeAgents.Ledger

open Finset

/-- The square-root factor in the two-kind lower bound is at least the factor
obtained by replacing `sqrt 3` by `2`. -/
theorem eighth_sqrt_le_quarter_sqrt_div_three (n : ℕ) :
    (1 / 8 : ℝ) * Real.sqrt n ≤ (1 / 4 : ℝ) * Real.sqrt ((n : ℝ) / 3) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsqrt : Real.sqrt ((n : ℝ) / 3) = Real.sqrt n / Real.sqrt 3 :=
    Real.sqrt_div hn 3
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have h3 : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  have hinv : (1 / 2 : ℝ) ≤ 1 / Real.sqrt 3 := by
    rw [le_div_iff₀ h3pos]
    linarith
  have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hinv hsn
  rw [hsqrt]
  calc
    (1 / 8 : ℝ) * Real.sqrt n = (1 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.sqrt n) := by ring
    _ ≤ (1 / 4 : ℝ) * ((1 / Real.sqrt 3) * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ = (1 / 4 : ℝ) * (Real.sqrt n / Real.sqrt 3) := by ring

/-- **An explicit two-person lower bound for every no-lot rule.**  For every
policy and every horizon `n`, the tilt-offer construction gives a valid play of
exactly `n` choices in which one of the two persons lacks at least
`(1/8) * G * sqrt n`.  In particular this holds for all large `n`; the constant
is positive and independent of the policy and of `n`. -/
theorem two_person_no_lot_lower_bound_eighth {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j - (1 / 8 : ℝ) * G * Real.sqrt n := by
  obtain ⟨l, hl, hlen, j, hj⟩ := two_kinds hG n w
  refine ⟨l, hl, hlen, j, ?_⟩
  have hcoef := eighth_sqrt_le_quarter_sqrt_div_three n
  have hGcoef := mul_le_mul_of_nonneg_left hcoef hG.le
  have hfinal : (1 / 8 : ℝ) * G * Real.sqrt n ≤ G / 4 * Real.sqrt ((n : ℝ) / 3) := by
    calc
      (1 / 8 : ℝ) * G * Real.sqrt n = G * ((1 / 8 : ℝ) * Real.sqrt n) := by ring
      _ ≤ G * ((1 / 4 : ℝ) * Real.sqrt ((n : ℝ) / 3)) := hGcoef
      _ = G / 4 * Real.sqrt ((n : ℝ) / 3) := by ring
  linarith

/-- The sharper constant supplied directly by the random-walk estimate is
`1/(4*sqrt 3)`; the preceding theorem only uses the rational underestimate
`1/8`. -/
theorem two_person_no_lot_lower_bound_sharp_constant {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j - (1 / (4 * Real.sqrt 3) : ℝ) * G * Real.sqrt n := by
  obtain ⟨l, hl, hlen, j, hj⟩ := two_kinds hG n w
  refine ⟨l, hl, hlen, j, ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsqrt : Real.sqrt ((n : ℝ) / 3) = Real.sqrt n / Real.sqrt 3 :=
    Real.sqrt_div hn 3
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have heq : (1 / (4 * Real.sqrt 3) : ℝ) * G * Real.sqrt n =
      G / 4 * Real.sqrt ((n : ℝ) / 3) := by
    rw [hsqrt]
    field_simp [h3pos.ne']
  rw [heq]
  exact hj

/-- At one choice, every finite-menu two-person offer has an action whose two
shortfalls are at most `G/2`.  This is the `due`/`got` form of the one-step
minimax upper bound. -/
theorem two_person_one_step_upper {A : Type} [Fintype A] [Nonempty A]
    {o : Offer A Bool} {G : ℝ} (hG : 0 ≤ G) (ho : o.Within G) :
    ∃ a : A, ∀ j : Bool, o.mean j - o.gain a j ≤ G / 2 := by
  obtain ⟨a, ha⟩ := TwoPersonOffers.exists_pairLoss_le_half
    (p := o.lot) (x := fun a => o.gain a false) (y := fun a => o.gain a true)
    (G := G) ho.law hG
    (fun a => ho.nonneg a false) (fun a => ho.le a false)
    (fun a => ho.nonneg a true) (fun a => ho.le a true)
  refine ⟨a, fun j => ?_⟩
  change max (o.mean false - o.gain a false) (o.mean true - o.gain a true) ≤ G / 2 at ha
  cases j
  · exact (le_max_left _ _).trans ha
  · exact (le_max_right _ _).trans ha

/-- The one-step upper bound as a no-lot policy on the singleton play. -/
theorem two_person_one_step_policy {A : Type} [Fintype A] [Nonempty A]
    {o : Offer A Bool} {G : ℝ} (hG : 0 ≤ G) (ho : o.Within G) :
    ∃ w : List (Offer A Bool) → A, ∀ j : Bool,
      due [o] j - (1 / 2 : ℝ) * G * Real.sqrt 1 ≤ got w [o] j := by
  obtain ⟨a, ha⟩ := two_person_one_step_upper hG ho
  let w : List (Offer A Bool) → A := fun _ => a
  refine ⟨w, fun j => ?_⟩
  have hj := ha j
  simp only [Real.sqrt_one, mul_one]
  simp only [due, got, w]
  linarith

/-- The explicit one-step constant is below the note's rounded `0.589`. -/
theorem one_step_constant_lt_0_589 : (1 / 2 : ℝ) < 0.589 := by
  norm_num

/-- More importantly, it is strictly below the exact generic two-person
constant `sqrt(log 2 / 2)`, not merely below its decimal rounding. -/
theorem one_step_constant_lt_generic :
    (1 / 2 : ℝ) < Real.sqrt (Real.log 2 / 2) := by
  rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hlog : (2 / 3 : ℝ) < Real.log 2 := by
    convert Real.lt_log_one_add_of_pos (x := (1 : ℝ)) (by norm_num) using 1 <;> norm_num
  nlinarith

end SafeAgents.Ledger
