import Trial.Power.Axioms.TwoRatesAccount

/-!
# Section 9: the recursive-contract account on a mere wait

This file formalises the first precise claim in `notes/two-rates.md`, Section 9.
For a step of count weight `w`, forecast probability `p`, and duration `D`, the
multiplier in the note is

`stepFactor w p ωr D = w / (exp (-(ωr * D)) * p)`.

On a mere wait, `p = 1`, `D = d`, and `w = expFactor ωH d ^ ζ`; thus the
multiplier is `a / g`, where `a = expFactor ωH d ^ ζ` and `g = expFactor ωr d`.
With a constant value `u > 0` for each new option, `constantAccount` is the
recursion `m 0 = u`, `m (n + 1) = u + r * m n`.  Its solution is
`u * ∑_{k < n + 1} r ^ k`, and it is bounded exactly when `r < 1`.

The final theorems identify this condition with Axiom A, with the boundedness
criterion `promiseSum_bounded_iff`, and (by contraposition) with Axiom B as
formalised by `waitB_iff`.  “Bounded above” is the notion used by those two
existing lemmas; an absolute-value boundedness theorem is also proved.
-/

namespace SafeAgents.TwoRates.SectionNineAccount

open Finset Filter

/-- The multiplier in Section 9's recursion for one step. -/
noncomputable def stepFactor (w p ωr D : ℝ) : ℝ :=
  w / (Real.exp (-(ωr * D)) * p)

/-- The step multiplier on a mere wait: probability one, duration `d`, and count
weight `a = expFactor ωH d ^ ζ`. -/
noncomputable def mereWaitFactor (ζ ωH ωr d : ℝ) : ℝ :=
  stepFactor (expFactor ωH d ^ ζ) 1 ωr d

/-- The Section 9 account with constant factor `r` and constant increment `u`.
The initial account already contains the value of the option at time zero. -/
noncomputable def constantAccount (r u : ℝ) : ℕ → ℝ
  | 0 => u
  | n + 1 => u + r * constantAccount r u n

@[simp] theorem constantAccount_zero (r u : ℝ) :
    constantAccount r u 0 = u := rfl

theorem constantAccount_succ (r u : ℝ) (n : ℕ) :
    constantAccount r u (n + 1) = u + r * constantAccount r u n := rfl

/-- The constant-increment recursion is the constant-increment specialisation of
the existing general account in `TwoRatesAccount.lean`. -/
theorem constantAccount_eq_account (r u : ℝ) (n : ℕ) :
    constantAccount r u n = account r (fun _ => u) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [constantAccount_succ, account_succ, ih]

/-- **Explicit solution of the recursion**: the account at time `n` is `u` times
the geometric sum with `n + 1` terms. -/
theorem constantAccount_eq_geomSum (r u : ℝ) (n : ℕ) :
    constantAccount r u n = u * geomSum r (n + 1) := by
  induction n with
  | zero => simp [constantAccount, geomSum]
  | succ n ih =>
      rw [constantAccount_succ, ih]
      calc
        u + r * (u * geomSum r (n + 1)) = u * (1 + r * geomSum r (n + 1)) := by ring
        _ = u * geomSum r (n + 2) := by
          have h := geomSum_succ_eq r (n + 1)
          rw [show n + 2 = (n + 1) + 1 by omega, h]

/-- The explicit solution written as the finite sum in the note. -/
theorem constantAccount_eq_sum (r u : ℝ) (n : ℕ) :
    constantAccount r u n = u * ∑ k ∈ range (n + 1), r ^ k := by
  change constantAccount r u n = u * geomSum r (n + 1)
  exact constantAccount_eq_geomSum r u n

/-- **Boundedness criterion**, in the bounded-above sense used by
`promiseSum_bounded_iff`. -/
theorem constantAccount_boundedAbove_iff {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    (∃ C : ℝ, ∀ n : ℕ, constantAccount r u n ≤ C) ↔ r < 1 := by
  simpa only [constantAccount_eq_account] using
    (account_bounded_iff (r := r) (u := fun _ => u) (c := u) (M := u)
      hr hu (fun _ => le_rfl) (fun _ => le_rfl))

/-- The account is nonnegative when its factor and increment are positive. -/
theorem constantAccount_nonneg {r u : ℝ} (hr : 0 < r) (hu : 0 < u) (n : ℕ) :
    0 ≤ constantAccount r u n := by
  induction n with
  | zero => exact hu.le
  | succ n ih =>
      rw [constantAccount_succ]
      exact add_nonneg hu.le (mul_nonneg hr.le ih)

/-- **Boundedness in the usual absolute-value sense**.  For positive `r` and `u`,
this is equivalent to boundedness above by `constantAccount_nonneg`. -/
theorem constantAccount_absBounded_iff {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    (∃ C : ℝ, ∀ n : ℕ, |constantAccount r u n| ≤ C) ↔ r < 1 := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := h
    apply (constantAccount_boundedAbove_iff hr hu).1
    exact ⟨C, fun n => (le_abs_self (constantAccount r u n)).trans (hC n)⟩
  · intro hr1
    obtain ⟨C, hC⟩ := (constantAccount_boundedAbove_iff hr hu).2 hr1
    exact ⟨C, fun n => by
      rw [abs_of_nonneg (constantAccount_nonneg hr hu n)]
      exact hC n⟩

/-- On a mere wait the literal Section 9 step factor is the ratio `a / g`. -/
theorem mereWaitFactor_eq_ratio (ζ ωH ωr d : ℝ) :
    mereWaitFactor ζ ωH ωr d = expFactor ωH d ^ ζ / expFactor ωr d := by
  simp [mereWaitFactor, stepFactor, expFactor]

theorem mereWaitFactor_pos (ζ ωH ωr d : ℝ) :
    0 < mereWaitFactor ζ ωH ωr d := by
  rw [mereWaitFactor_eq_ratio]
  exact div_pos (Real.rpow_pos_of_pos (Real.exp_pos _) _) (Real.exp_pos _)

/-- **The factor condition is Axiom A**: `a / g < 1` exactly when
`γ_h ^ ζ < γ_r`. -/
theorem mereWaitFactor_lt_one_iff_axiomA {ζ ωH ωr d : ℝ} (hd : 0 < d) :
    mereWaitFactor ζ ωH ωr d < 1 ↔ gammaH ωH ^ ζ < gammaR ωr := by
  have hg : 0 < expFactor ωr d := Real.exp_pos _
  rw [mereWaitFactor_eq_ratio, div_lt_one hg]
  exact (expFactor_rpow_lt_expFactor_iff hd).trans gammaH_rpow_lt_gammaR_iff.symm

/-- **Section 9's mere-wait claim**: the absolutely bounded account exists
exactly under Axiom A. -/
theorem mereWaitAccount_absBounded_iff_axiomA {ζ ωH ωr d u : ℝ}
    (hd : 0 < d) (hu : 0 < u) :
    (∃ C : ℝ, ∀ n : ℕ, |constantAccount (mereWaitFactor ζ ωH ωr d) u n| ≤ C) ↔
      gammaH ωH ^ ζ < gammaR ωr := by
  rw [constantAccount_absBounded_iff (mereWaitFactor_pos ζ ωH ωr d) hu,
    mereWaitFactor_lt_one_iff_axiomA hd]

/-- The same mere-wait criterion in the bounded-above sense used by the existing
sum lemmas. -/
theorem mereWaitAccount_boundedAbove_iff_axiomA {ζ ωH ωr d u : ℝ}
    (hd : 0 < d) (hu : 0 < u) :
    (∃ C : ℝ, ∀ n : ℕ, constantAccount (mereWaitFactor ζ ωH ωr d) u n ≤ C) ↔
      gammaH ωH ^ ζ < gammaR ωr := by
  rw [constantAccount_boundedAbove_iff (mereWaitFactor_pos ζ ωH ωr d) hu,
    mereWaitFactor_lt_one_iff_axiomA hd]

/-- In rates, Axiom A is `ωr < ζ * ωH`. -/
theorem mereWaitAccount_boundedAbove_iff_rate {ζ ωH ωr d u : ℝ}
    (hd : 0 < d) (hu : 0 < u) :
    (∃ C : ℝ, ∀ n : ℕ, constantAccount (mereWaitFactor ζ ωH ωr d) u n ≤ C) ↔
      ωr < ζ * ωH := by
  rw [mereWaitAccount_boundedAbove_iff_axiomA hd hu, gammaH_rpow_lt_gammaR_iff]

/-- **Exact correspondence with `promiseSum_bounded_iff`**: under that lemma's
hypotheses, its promise sum and the constant account with ratio `a / g` are
bounded above for precisely the same parameter values. -/
theorem constantAccount_boundedAbove_iff_promiseSum_bounded
    {a g κ θ M Δ u : ℝ} {Vx Vy : ℕ → ℝ}
    (ha : 0 < a) (hg0 : 0 < g) (hg1 : g < 1)
    (hκ : 0 < κ) (hθ : 0 < θ) (hM : 1 ≤ M) (hΔ : 0 < Δ) (hu : 0 < u)
    (hx1 : ∀ j, 1 ≤ j → 1 ≤ Vx j)
    (hsub : ∀ j, 1 ≤ j → Vy j - Vx j = a ^ j * Δ)
    (hyM : ∀ j, 1 ≤ j → Vy j ≤ M) :
    (∃ C : ℝ, ∀ K : ℕ, constantAccount (a / g) u K ≤ C) ↔
      (∃ C : ℝ, ∀ K : ℕ, promiseSum κ g θ Vx Vy K ≤ C) := by
  rw [constantAccount_boundedAbove_iff (div_pos ha hg0) hu,
    promiseSum_bounded_iff hκ hg0 hg1 hθ hM hΔ ha hx1 hsub hyM,
    div_lt_one hg0]

/-- **Exact correspondence with `waitB_iff`**: the account is bounded above
exactly when the Axiom B sum condition fails. -/
theorem constantAccount_boundedAbove_iff_not_waitB {a g u : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hu : 0 < u) :
    (∃ C : ℝ, ∀ K : ℕ, constantAccount (a / g) u K ≤ C) ↔
      ¬ (∀ R : ℝ, 0 < R → a * R < 1 → ∃ K0 : ℕ, ∀ K ≥ K0,
        R ^ K * waitWeight a g K ≤ 1) := by
  rw [constantAccount_boundedAbove_iff (div_pos ha hg) hu,
    waitB_iff ha hg, div_lt_one hg, not_le]

/-- Equivalently, unboundedness of the account is exactly Axiom B's sum
condition.  Thus Axiom A is the bounded regime and Axiom B the unbounded one. -/
theorem constantAccount_unboundedAbove_iff_waitB {a g u : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hu : 0 < u) :
    (¬ ∃ C : ℝ, ∀ K : ℕ, constantAccount (a / g) u K ≤ C) ↔
      (∀ R : ℝ, 0 < R → a * R < 1 → ∃ K0 : ℕ, ∀ K ≥ K0,
        R ^ K * waitWeight a g K ≤ 1) := by
  rw [constantAccount_boundedAbove_iff (div_pos ha hg) hu,
    waitB_iff ha hg, div_lt_one hg, not_lt]

end SafeAgents.TwoRates.SectionNineAccount
