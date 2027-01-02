import Mathlib

/-!
# The repeated soft rule on independent bits: the exact backward recurrence

This module formalizes the recurrence computed by `tools/rates/soft_wait.py`.
It is a finite-horizon backward-induction model, not the one-shot model in
`RoughIndependentBitSoftWait`.  The state contains the baseline count and loss,
the anticipated count and mean loss after a hold, and the mean wait.  A step
prepends one stay and chooses release/hold with probabilities determined by the
ratio of the two losses.

The main goal is a bound uniform in the bit multiplier `X = 2^b` when `0 < s < 1`.
The proof uses the actual update order: the ratio at the next state is bounded
using the *previous* mean loss.  In particular, it does not identify the current
ratio with a stationary equation.
-/

namespace SafeAgents.TwoRates.RoughSoftWaitRecurrence

/-- Parameters of the explicit repeated soft-rule recurrence. -/
structure Params where
  a : ℝ
  g : ℝ
  θ : ℝ
  ζ : ℝ
  s : ℝ
  X : ℝ

namespace Params

/-- Positivity and discount hypotheses used by the recurrence. -/
structure Valid (P : Params) where
  a_pos : 0 < P.a
  a_lt_one : P.a < 1
  g_pos : 0 < P.g
  g_lt_one : P.g < 1
  theta_pos : 0 < P.θ
  zeta_pos : 0 < P.ζ
  s_pos : 0 < P.s
  X_pos : 0 < P.X

end Params

/-- The five quantities carried by the backward computation. -/
structure State where
  W : ℝ
  M : ℝ
  V : ℝ
  L : ℝ
  E : ℝ

namespace State

/-- Invariants needed for the next backward step.  The upper bound on `W` is
the finite geometric-series bound; `M_lower` records the first term of `M`. -/
structure Invariant (P : Params) (σ : State) where
  W_one : 1 ≤ σ.W
  W_bound : σ.W ≤ (1 - P.a)⁻¹
  M_pos : 0 < σ.M
  M_lower : σ.W ^ (-P.θ) ≤ σ.M
  V_pos : 0 < σ.V
  L_pos : 0 < σ.L
  E_nonneg : 0 ≤ σ.E

end State

/-- The terminal state used by the script: all counts and losses are one and
no stay has yet been prepended. -/
def initial : State := ⟨1, 1, 1, 1, 0⟩

/-- Count after an immediate release. -/
noncomputable def releaseCount (P : Params) (σ : State) : ℝ :=
  1 + P.a * P.X * σ.W

/-- Count after holding for one stay. -/
noncomputable def holdCount (P : Params) (σ : State) : ℝ :=
  1 + P.a * σ.V

/-- Loss after an immediate release. -/
noncomputable def releaseLoss (P : Params) (σ : State) : ℝ :=
  (releaseCount P σ) ^ (-P.θ) + P.g * σ.M

/-- Loss after holding for one stay. -/
noncomputable def holdLoss (P : Params) (σ : State) : ℝ :=
  (holdCount P σ) ^ (-P.θ) + P.g * σ.L

/-- The hold/release loss ratio `R = ℓ_h / ℓ_r`. -/
noncomputable def lossRatio (P : Params) (σ : State) : ℝ :=
  holdLoss P σ / releaseLoss P σ

/-- The positive weight `R^s` in the two-action soft rule. -/
noncomputable def lossWeight (P : Params) (σ : State) : ℝ :=
  (lossRatio P σ) ^ P.s

/-- Probability of holding for another stay. -/
noncomputable def holdProb (P : Params) (σ : State) : ℝ :=
  1 / (1 + lossWeight P σ)

/-- Probability of releasing now. -/
noncomputable def releaseProb (P : Params) (σ : State) : ℝ :=
  lossWeight P σ / (1 + lossWeight P σ)

/-- Prepend one stay to the backward computation.  The order of the fields is
the order in `soft_wait.py`: first compute the two losses and probabilities
from the old state, then update the anticipated continuation and the wait. -/
noncomputable def step (P : Params) (σ : State) : State where
  W := 1 + P.a * σ.W
  M := (1 + P.a * σ.W) ^ (-P.θ) + P.g * σ.M
  V := (releaseProb P σ) ^ P.ζ * releaseCount P σ +
    (holdProb P σ) ^ P.ζ * holdCount P σ
  L := releaseProb P σ * releaseLoss P σ + holdProb P σ * holdLoss P σ
  E := holdProb P σ * (1 + σ.E)

/-- The state after `n` prepended stays. -/
noncomputable def state (P : Params) : ℕ → State
  | 0 => initial
  | n + 1 => step P (state P n)

/-- Finite-horizon mean wait, in stays. -/
noncomputable def meanWait (P : Params) (n : ℕ) : ℝ := (state P n).E

@[simp] theorem state_zero (P : Params) : state P 0 = initial := rfl

@[simp] theorem state_succ (P : Params) (n : ℕ) :
    state P (n + 1) = step P (state P n) := rfl

@[simp] theorem meanWait_zero (P : Params) : meanWait P 0 = 0 := rfl

@[simp] theorem meanWait_succ (P : Params) (n : ℕ) :
    meanWait P (n + 1) = holdProb P (state P n) * (1 + meanWait P n) := rfl

namespace State

theorem W_pos {P : Params} {σ : State} (h : σ.Invariant P) : 0 < σ.W :=
  zero_lt_one.trans_le h.W_one

end State

theorem releaseCount_pos {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : 0 < releaseCount P σ := by
  have hW := State.W_pos hσ
  have hprod : 0 < P.a * P.X * σ.W := mul_pos (mul_pos hP.a_pos hP.X_pos) hW
  unfold releaseCount
  linarith

theorem holdCount_pos {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : 0 < holdCount P σ := by
  have hprod : 0 < P.a * σ.V := mul_pos hP.a_pos hσ.V_pos
  unfold holdCount
  linarith

theorem releaseLoss_pos {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : 0 < releaseLoss P σ := by
  exact add_pos (Real.rpow_pos_of_pos (releaseCount_pos hP hσ) _)
    (mul_pos hP.g_pos hσ.M_pos)

theorem holdLoss_pos {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : 0 < holdLoss P σ := by
  exact add_pos (Real.rpow_pos_of_pos (holdCount_pos hP hσ) _)
    (mul_pos hP.g_pos hσ.L_pos)

theorem lossRatio_pos {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : 0 < lossRatio P σ := by
  exact div_pos (holdLoss_pos hP hσ) (releaseLoss_pos hP hσ)

theorem lossWeight_pos {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : 0 < lossWeight P σ := by
  exact Real.rpow_pos_of_pos (lossRatio_pos hP hσ) _

theorem probDenominator_pos {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : 0 < 1 + lossWeight P σ := by
  have := lossWeight_pos hP hσ
  linarith

theorem holdProb_pos {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : 0 < holdProb P σ := by
  exact div_pos zero_lt_one (probDenominator_pos hP hσ)

theorem releaseProb_pos {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : 0 < releaseProb P σ := by
  exact div_pos (lossWeight_pos hP hσ) (probDenominator_pos hP hσ)

theorem releaseProb_add_holdProb {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : releaseProb P σ + holdProb P σ = 1 := by
  have h := (probDenominator_pos hP hσ).ne'
  unfold releaseProb holdProb
  field_simp [h]
  ring

theorem holdProb_lt_one {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : holdProb P σ < 1 := by
  have hw := lossWeight_pos hP hσ
  have hd := probDenominator_pos hP hσ
  unfold holdProb
  rw [div_lt_one hd]
  linarith

theorem releaseProb_lt_one {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : releaseProb P σ < 1 := by
  have hsum := releaseProb_add_holdProb hP hσ
  have hh := holdProb_pos hP hσ
  linarith

theorem initial_invariant {P : Params} (hP : P.Valid) : initial.Invariant P := by
  have h1a : 0 < 1 - P.a := sub_pos.mpr hP.a_lt_one
  have h1a_le : 1 - P.a ≤ 1 := by linarith [hP.a_pos]
  constructor
  · norm_num [initial]
  · exact (one_le_inv₀ h1a).2 h1a_le
  · norm_num [initial]
  · simp [initial]
  · norm_num [initial]
  · norm_num [initial]
  · norm_num [initial]

theorem step_invariant {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : (step P σ).Invariant P := by
  have h1a : 0 < 1 - P.a := sub_pos.mpr hP.a_lt_one
  have hW : 0 < σ.W := State.W_pos hσ
  have hWmul : σ.W * (1 - P.a) ≤ 1 := by
    calc
      σ.W * (1 - P.a) ≤ (1 - P.a)⁻¹ * (1 - P.a) :=
        mul_le_mul_of_nonneg_right hσ.W_bound h1a.le
      _ = 1 := by field_simp [h1a.ne']
  have hWgrowth : σ.W ≤ 1 + P.a * σ.W := by nlinarith
  have hinv_id : 1 + P.a * (1 - P.a)⁻¹ = (1 - P.a)⁻¹ := by
    field_simp [h1a.ne']
    ring
  have hWone : 1 ≤ 1 + P.a * σ.W := by
    have : 0 < P.a * σ.W := mul_pos hP.a_pos hW
    linarith
  have hWbound : 1 + P.a * σ.W ≤ (1 - P.a)⁻¹ := by
    calc
      1 + P.a * σ.W ≤ 1 + P.a * (1 - P.a)⁻¹ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hσ.W_bound hP.a_pos.le)
      _ = (1 - P.a)⁻¹ := hinv_id
  have hMpos : 0 < (1 + P.a * σ.W) ^ (-P.θ) + P.g * σ.M :=
    add_pos (Real.rpow_pos_of_pos (by linarith) _) (mul_pos hP.g_pos hσ.M_pos)
  have hVpos : 0 < (releaseProb P σ) ^ P.ζ * releaseCount P σ +
      (holdProb P σ) ^ P.ζ * holdCount P σ := by
    exact add_pos
      (mul_pos (Real.rpow_pos_of_pos (releaseProb_pos hP hσ) _)
        (releaseCount_pos hP hσ))
      (mul_pos (Real.rpow_pos_of_pos (holdProb_pos hP hσ) _)
        (holdCount_pos hP hσ))
  have hLpos : 0 < releaseProb P σ * releaseLoss P σ +
      holdProb P σ * holdLoss P σ := by
    exact add_pos (mul_pos (releaseProb_pos hP hσ) (releaseLoss_pos hP hσ))
      (mul_pos (holdProb_pos hP hσ) (holdLoss_pos hP hσ))
  constructor
  · exact hWone
  · exact hWbound
  · exact hMpos
  · exact le_add_of_nonneg_right (mul_nonneg hP.g_pos.le hσ.M_pos.le)
  · exact hVpos
  · exact hLpos
  · exact mul_nonneg (holdProb_pos hP hσ).le (by linarith [hσ.E_nonneg])

theorem state_invariant {P : Params} (hP : P.Valid) (n : ℕ) :
    (state P n).Invariant P := by
  induction n with
  | zero => exact initial_invariant hP
  | succ n ih => exact step_invariant hP ih

end SafeAgents.TwoRates.RoughSoftWaitRecurrence

namespace SafeAgents.TwoRates.RoughSoftWaitRecurrence

@[simp] theorem step_W (P : Params) (σ : State) :
    (step P σ).W = 1 + P.a * σ.W := rfl

@[simp] theorem step_M (P : Params) (σ : State) :
    (step P σ).M = (1 + P.a * σ.W) ^ (-P.θ) + P.g * σ.M := rfl

@[simp] theorem step_V (P : Params) (σ : State) :
    (step P σ).V = (releaseProb P σ) ^ P.ζ * releaseCount P σ +
      (holdProb P σ) ^ P.ζ * holdCount P σ := rfl

@[simp] theorem step_L (P : Params) (σ : State) :
    (step P σ).L = releaseProb P σ * releaseLoss P σ +
      holdProb P σ * holdLoss P σ := rfl

@[simp] theorem step_E (P : Params) (σ : State) :
    (step P σ).E = holdProb P σ * (1 + σ.E) := rfl

/-- The baseline count increases along the backward iteration. -/
theorem W_le_step {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : σ.W ≤ (step P σ).W := by
  have h1a : 0 < 1 - P.a := sub_pos.mpr hP.a_lt_one
  have hWmul : σ.W * (1 - P.a) ≤ 1 := by
    calc
      σ.W * (1 - P.a) ≤ (1 - P.a)⁻¹ * (1 - P.a) :=
        mul_le_mul_of_nonneg_right hσ.W_bound h1a.le
      _ = 1 := by field_simp [h1a.ne']
  rw [step_W]
  nlinarith

/-- The release count increases along the backward iteration. -/
theorem releaseCount_le_step {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) : releaseCount P σ ≤ releaseCount P (step P σ) := by
  have hW := W_le_step hP hσ
  have hcoef : 0 ≤ P.a * P.X := mul_nonneg hP.a_pos.le hP.X_pos.le
  have hmul := mul_le_mul_of_nonneg_left hW hcoef
  unfold releaseCount
  exact add_le_add le_rfl hmul

/-- The negative-power term in the release loss decreases along the iteration. -/
theorem releaseCount_rpow_step_le {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) :
    (releaseCount P (step P σ)) ^ (-P.θ) ≤ (releaseCount P σ) ^ (-P.θ) := by
  exact Real.rpow_le_rpow_of_nonpos (releaseCount_pos hP hσ)
    (releaseCount_le_step hP hσ) (neg_nonpos.mpr hP.theta_pos.le)

/-- The baseline negative-power term also decreases. -/
theorem W_rpow_step_le {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) :
    (step P σ).W ^ (-P.θ) ≤ σ.W ^ (-P.θ) := by
  exact Real.rpow_le_rpow_of_nonpos (State.W_pos hσ)
    (W_le_step hP hσ) (neg_nonpos.mpr hP.theta_pos.le)

/-- **Release-loss growth, with a constant independent of the bit multiplier.**
The constant `2+g` is deliberately a little weaker than the constant in the
informal note; it makes the induction completely explicit. -/
theorem releaseLoss_step_le {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) :
    releaseLoss P (step P σ) ≤ (2 + P.g) * releaseLoss P σ := by
  have hU := releaseCount_rpow_step_le hP hσ
  have hUle : (releaseCount P (step P σ)) ^ (-P.θ) ≤ releaseLoss P σ := by
    apply hU.trans
    unfold releaseLoss
    exact le_add_of_nonneg_right (mul_nonneg hP.g_pos.le hσ.M_pos.le)
  have hWr : (step P σ).W ^ (-P.θ) ≤ σ.M :=
    (W_rpow_step_le hP hσ).trans hσ.M_lower
  have hGM : P.g * σ.M ≤ releaseLoss P σ := by
    unfold releaseLoss
    exact le_add_of_nonneg_left
      (Real.rpow_nonneg (releaseCount_pos hP hσ).le _)
  have hWterm : P.g * (step P σ).W ^ (-P.θ) ≤ releaseLoss P σ := by
    exact (mul_le_mul_of_nonneg_left hWr hP.g_pos.le).trans hGM
  have hGterm : P.g * (P.g * σ.M) ≤ P.g * releaseLoss P σ :=
    mul_le_mul_of_nonneg_left hGM hP.g_pos.le
  have heq : releaseLoss P (step P σ) =
      (releaseCount P (step P σ)) ^ (-P.θ) +
        P.g * (step P σ).W ^ (-P.θ) + P.g * (P.g * σ.M) := by
    simp only [releaseLoss, step_M, step_W]
    ring
  rw [heq]
  calc
    (releaseCount P (step P σ)) ^ (-P.θ) +
          P.g * (step P σ).W ^ (-P.θ) + P.g * (P.g * σ.M) ≤
        releaseLoss P σ + releaseLoss P σ + P.g * releaseLoss P σ :=
      add_le_add (add_le_add hUle hWterm) hGterm
    _ = (2 + P.g) * releaseLoss P σ := by ring

/-- At the terminal state, `X ≥ 1` makes the release count at least the hold
count, so the first loss ratio is at least one. -/
theorem initial_holdCount_le_releaseCount {P : Params} (hP : P.Valid)
    (hX : 1 ≤ P.X) : holdCount P initial ≤ releaseCount P initial := by
  have hmul := mul_le_mul_of_nonneg_left hX hP.a_pos.le
  simp only [holdCount, releaseCount, initial]
  nlinarith

theorem initial_releaseLoss_le_holdLoss {P : Params} (hP : P.Valid)
    (hX : 1 ≤ P.X) : releaseLoss P initial ≤ holdLoss P initial := by
  have hi := initial_invariant hP
  have hc := initial_holdCount_le_releaseCount hP hX
  have hr := Real.rpow_le_rpow_of_nonpos (holdCount_pos hP hi) hc
    (neg_nonpos.mpr hP.theta_pos.le)
  simp only [releaseLoss, holdLoss, initial] at *
  linarith

theorem initial_lossRatio_ge_one {P : Params} (hP : P.Valid)
    (hX : 1 ≤ P.X) : 1 ≤ lossRatio P initial := by
  have hi := initial_invariant hP
  have hA := releaseLoss_pos hP hi
  have hle := initial_releaseLoss_le_holdLoss hP hX
  unfold lossRatio
  rw [le_div_iff₀ hA]
  simpa using hle

end SafeAgents.TwoRates.RoughSoftWaitRecurrence

namespace SafeAgents.TwoRates.RoughSoftWaitRecurrence

/-- The algebraic part of the ratio recurrence, isolated from the model. -/
theorem ratio_step_algebra (A R g C s : ℝ) (hA : A ≠ 0) (hC : C ≠ 0)
    (hD : 1 + R ^ s ≠ 0) :
    g * ((R ^ s / (1 + R ^ s)) * A + (1 / (1 + R ^ s)) * (R * A)) / (C * A) =
      (g / C) * ((R + R ^ s) / (1 + R ^ s)) := by
  field_simp [hA, hC, hD] ; ring

/-- A uniform elementary lower bound for the factor in the ratio recurrence. -/
theorem half_min_rpow_le_ratio {R s : ℝ} (hR : 0 < R) (hs : 0 < s)
    (hs1 : s < 1) :
    (min 1 R) ^ s / 2 ≤ (R + R ^ s) / (1 + R ^ s) := by
  have hRs : 0 < R ^ s := Real.rpow_pos_of_pos hR s
  have hd : 0 < 1 + R ^ s := by linarith
  by_cases h : R ≤ 1
  · have hmin : min 1 R = R := min_eq_right h
    rw [hmin]
    have hRs1 : R ^ s ≤ 1 := Real.rpow_le_one hR.le h hs.le
    have hRRs : R ≤ R ^ s := by
      have hh := Real.rpow_le_rpow_of_exponent_ge hR h (show s ≤ 1 by linarith)
      simpa using hh
    have hfirst : R ^ s / 2 ≤ R ^ s / (1 + R ^ s) := by
      exact div_le_div_of_nonneg_left hRs.le hd (by linarith)
    have hsecond : R ^ s / (1 + R ^ s) ≤ (R + R ^ s) / (1 + R ^ s) := by
      exact div_le_div_of_nonneg_right (by linarith) hd.le
    exact hfirst.trans hsecond
  · have h1R : 1 ≤ R := le_of_not_ge h
    have hmin : min 1 R = 1 := min_eq_left h1R
    rw [hmin]
    simp only [Real.one_rpow]
    have hratio : 1 ≤ (R + R ^ s) / (1 + R ^ s) := by
      rw [le_div_iff₀ hd]
      linarith
    linarith

/-- **The exact backward ratio recurrence.**  The next hold loss contains `g`
times the previous mean loss, while the next release loss grows by at most
`2+g`.  Substituting the two soft probabilities gives the displayed bound. -/
theorem lossRatio_step_ge {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) :
    (P.g / (2 + P.g)) *
        ((lossRatio P σ + (lossRatio P σ) ^ P.s) /
          (1 + (lossRatio P σ) ^ P.s)) ≤ lossRatio P (step P σ) := by
  have hσ' := step_invariant hP hσ
  have hA := releaseLoss_pos hP hσ
  have hB := holdLoss_pos hP hσ
  have hA' := releaseLoss_pos hP hσ'
  have hB' := holdLoss_pos hP hσ'
  have hR := lossRatio_pos hP hσ
  have hw := lossWeight_pos hP hσ
  have hd := probDenominator_pos hP hσ
  have hC : 0 < 2 + P.g := by linarith [hP.g_pos]
  have hBeq : holdLoss P σ = lossRatio P σ * releaseLoss P σ := by
    dsimp [lossRatio]
    field_simp [hA.ne']
  have hnextL : P.g * (step P σ).L ≤ holdLoss P (step P σ) := by
    unfold holdLoss
    exact le_add_of_nonneg_left
      (Real.rpow_nonneg (holdCount_pos hP hσ').le _)
  have hprod : P.g * (step P σ).L * releaseLoss P (step P σ) ≤
      holdLoss P (step P σ) * ((2 + P.g) * releaseLoss P σ) := by
    calc
      P.g * (step P σ).L * releaseLoss P (step P σ) ≤
          holdLoss P (step P σ) * releaseLoss P (step P σ) :=
        mul_le_mul_of_nonneg_right hnextL hA'.le
      _ ≤ holdLoss P (step P σ) * ((2 + P.g) * releaseLoss P σ) :=
        mul_le_mul_of_nonneg_left (releaseLoss_step_le hP hσ) hB'.le
  have hdiv : P.g * (step P σ).L / ((2 + P.g) * releaseLoss P σ) ≤
      holdLoss P (step P σ) / releaseLoss P (step P σ) := by
    rw [div_le_div_iff₀ (mul_pos hC hA) hA']
    exact hprod
  calc
    (P.g / (2 + P.g)) *
          ((lossRatio P σ + (lossRatio P σ) ^ P.s) /
            (1 + (lossRatio P σ) ^ P.s)) =
        P.g * (((lossRatio P σ) ^ P.s / (1 + (lossRatio P σ) ^ P.s)) *
            releaseLoss P σ + (1 / (1 + (lossRatio P σ) ^ P.s)) *
            (lossRatio P σ * releaseLoss P σ)) /
            ((2 + P.g) * releaseLoss P σ) :=
      (ratio_step_algebra (releaseLoss P σ) (lossRatio P σ) P.g (2 + P.g) P.s
        hA.ne' hC.ne' hd.ne').symm
    _ = P.g * (step P σ).L / ((2 + P.g) * releaseLoss P σ) := by
      rw [step_L, releaseProb, holdProb, lossWeight, hBeq]
    _ ≤ holdLoss P (step P σ) / releaseLoss P (step P σ) := hdiv
    _ = lossRatio P (step P σ) := rfl

end SafeAgents.TwoRates.RoughSoftWaitRecurrence

namespace SafeAgents.TwoRates.RoughSoftWaitRecurrence

/-- The scalar coefficient in the lower-bound recurrence. -/
noncomputable def softKappa (g : ℝ) : ℝ := g / (2 * (2 + g))

/-- The positive fixed point used as a uniform lower bound for the loss ratio. -/
noncomputable def softFixedLower (g s : ℝ) : ℝ :=
  (softKappa g) ^ (1 / (1 - s))

/-- The corresponding uniform upper bound for a holding probability. -/
noncomputable def softHoldBound (g s : ℝ) : ℝ :=
  1 / (1 + (softFixedLower g s) ^ s)

theorem softKappa_pos {g : ℝ} (hg : 0 < g) : 0 < softKappa g := by
  have hC : 0 < 2 + g := by linarith
  exact div_pos hg (mul_pos (by norm_num) hC)

theorem softKappa_lt_one {g : ℝ} (hg : 0 < g) : softKappa g < 1 := by
  have hC : 0 < 2 + g := by linarith
  have hd : 0 < 2 * (2 + g) := mul_pos (by norm_num) hC
  unfold softKappa
  rw [div_lt_one hd]
  linarith

theorem softFixedLower_pos {g s : ℝ} (hg : 0 < g) : 0 < softFixedLower g s := by
  exact Real.rpow_pos_of_pos (softKappa_pos hg) _

theorem softFixedLower_le_one {g s : ℝ} (hg : 0 < g) (_hs : 0 < s)
    (hs1 : s < 1) : softFixedLower g s ≤ 1 := by
  apply Real.rpow_le_one (softKappa_pos hg).le (softKappa_lt_one hg).le
  have hd : 0 < 1 - s := sub_pos.mpr hs1
  positivity

/-- The fixed-point identity behind the uniform scalar bound. -/
theorem rpow_fixed_identity {κ s : ℝ} (hκ : 0 < κ) (hs1 : s < 1) :
    κ * (κ ^ (1 / (1 - s))) ^ s = κ ^ (1 / (1 - s)) := by
  have hd : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
  calc
    κ * (κ ^ (1 / (1 - s))) ^ s =
        κ ^ (1 : ℝ) * κ ^ ((1 / (1 - s)) * s) := by
      rw [Real.rpow_one, Real.rpow_mul hκ.le]
    _ = κ ^ (1 + (1 / (1 - s)) * s) := by rw [Real.rpow_add hκ]
    _ = κ ^ (1 / (1 - s)) := by
      congr 1
      field_simp [hd]
      ring

theorem softFixedLower_identity {g s : ℝ} (hg : 0 < g) (hs1 : s < 1) :
    softKappa g * (softFixedLower g s) ^ s = softFixedLower g s := by
  exact rpow_fixed_identity (softKappa_pos hg) hs1

/-- The ratio recurrence implies the same recurrence for `min 1 R`, with
coefficient `softKappa g`. -/
theorem softKappa_min_rpow_le_lossRatio_step {P : Params} (hP : P.Valid)
    {σ : State} (hσ : σ.Invariant P) (hs1 : P.s < 1) :
    softKappa P.g * (min 1 (lossRatio P σ)) ^ P.s ≤
      lossRatio P (step P σ) := by
  have hR := lossRatio_pos hP hσ
  have hC : 0 < 2 + P.g := by linarith [hP.g_pos]
  have hhalf := half_min_rpow_le_ratio hR hP.s_pos hs1
  calc
    softKappa P.g * (min 1 (lossRatio P σ)) ^ P.s =
        (P.g / (2 + P.g)) * ((min 1 (lossRatio P σ)) ^ P.s / 2) := by
      unfold softKappa
      field_simp [hC.ne']
    _ ≤ (P.g / (2 + P.g)) *
        ((lossRatio P σ + (lossRatio P σ) ^ P.s) /
          (1 + (lossRatio P σ) ^ P.s)) :=
      mul_le_mul_of_nonneg_left hhalf (div_pos hP.g_pos hC).le
    _ ≤ lossRatio P (step P σ) := lossRatio_step_ge hP hσ

/-- **Uniform lower bound for every finite-horizon loss ratio.**  The initial
ratio is at least one when `X ≥ 1`; thereafter the fixed-point identity keeps
the truncated ratio above `softFixedLower g s`. -/
theorem softFixedLower_le_min_lossRatio_state {P : Params} (hP : P.Valid)
    (hs1 : P.s < 1) (hX : 1 ≤ P.X) (n : ℕ) :
    softFixedLower P.g P.s ≤ min 1 (lossRatio P (state P n)) := by
  induction n with
  | zero =>
      have hR := initial_lossRatio_ge_one hP hX
      rw [state_zero, min_eq_left hR]
      exact softFixedLower_le_one hP.g_pos hP.s_pos hs1
  | succ n ih =>
      have hσ := state_invariant hP n
      have hrec := softKappa_min_rpow_le_lossRatio_step hP hσ hs1
      have hpow : (softFixedLower P.g P.s) ^ P.s ≤
          (min 1 (lossRatio P (state P n))) ^ P.s :=
        Real.rpow_le_rpow (softFixedLower_pos hP.g_pos).le ih hP.s_pos.le
      have hnext : softFixedLower P.g P.s ≤ lossRatio P (state P (n + 1)) := by
        rw [state_succ]
        calc
          softFixedLower P.g P.s =
              softKappa P.g * (softFixedLower P.g P.s) ^ P.s :=
            (softFixedLower_identity hP.g_pos hs1).symm
          _ ≤ softKappa P.g * (min 1 (lossRatio P (state P n))) ^ P.s :=
            mul_le_mul_of_nonneg_left hpow (softKappa_pos hP.g_pos).le
          _ ≤ lossRatio P (step P (state P n)) := hrec
      exact le_min (softFixedLower_le_one hP.g_pos hP.s_pos hs1) hnext

theorem softFixedLower_le_lossRatio_state {P : Params} (hP : P.Valid)
    (hs1 : P.s < 1) (hX : 1 ≤ P.X) (n : ℕ) :
    softFixedLower P.g P.s ≤ lossRatio P (state P n) := by
  exact (softFixedLower_le_min_lossRatio_state hP hs1 hX n).trans
    (min_le_right _ _)

end SafeAgents.TwoRates.RoughSoftWaitRecurrence

namespace SafeAgents.TwoRates.RoughSoftWaitRecurrence

theorem softHoldBound_pos {g s : ℝ} (hg : 0 < g) : 0 < softHoldBound g s := by
  have hL := softFixedLower_pos (s := s) hg
  have hw := Real.rpow_pos_of_pos hL s
  unfold softHoldBound
  positivity

theorem softHoldBound_lt_one {g s : ℝ} (hg : 0 < g) : softHoldBound g s < 1 := by
  have hL := softFixedLower_pos (s := s) hg
  have hw := Real.rpow_pos_of_pos hL s
  have hd : 0 < 1 + (softFixedLower g s) ^ s := by linarith
  unfold softHoldBound
  rw [div_lt_one hd]
  linarith

/-- A uniform upper bound for every holding probability in the iteration. -/
theorem holdProb_state_le_softHoldBound {P : Params} (hP : P.Valid)
    (hs1 : P.s < 1) (hX : 1 ≤ P.X) (n : ℕ) :
    holdProb P (state P n) ≤ softHoldBound P.g P.s := by
  have hR := softFixedLower_le_lossRatio_state hP hs1 hX n
  have hL := softFixedLower_pos (s := P.s) hP.g_pos
  have hpow : (softFixedLower P.g P.s) ^ P.s ≤ (lossRatio P (state P n)) ^ P.s :=
    Real.rpow_le_rpow hL.le hR hP.s_pos.le
  have hd : 1 + (softFixedLower P.g P.s) ^ P.s ≤
      1 + (lossRatio P (state P n)) ^ P.s := by linarith
  have hdpos : 0 < 1 + (softFixedLower P.g P.s) ^ P.s := by
    have := Real.rpow_pos_of_pos hL P.s
    linarith
  unfold holdProb softHoldBound lossWeight
  exact div_le_div_of_nonneg_left zero_le_one hdpos hd

/-- **Uniform finite-horizon mean-wait bound.**  The right-hand side depends
only on `g` and `s`, not on `X`, the bit count, or the horizon. -/
theorem meanWait_le_softHoldBound_div {P : Params} (hP : P.Valid)
    (hs1 : P.s < 1) (hX : 1 ≤ P.X) (n : ℕ) :
    meanWait P n ≤ softHoldBound P.g P.s / (1 - softHoldBound P.g P.s) := by
  have hq := softHoldBound_pos (s := P.s) hP.g_pos
  have hq1 := softHoldBound_lt_one (s := P.s) hP.g_pos
  induction n with
  | zero =>
      rw [meanWait_zero]
      exact div_nonneg hq.le (sub_pos.mpr hq1).le
  | succ n ih =>
      rw [meanWait_succ]
      have hh := holdProb_state_le_softHoldBound hP hs1 hX n
      have hE : 0 ≤ meanWait P n := (state_invariant hP n).E_nonneg
      have hfactor : 0 ≤ 1 + meanWait P n := by linarith
      have hfirst : holdProb P (state P n) * (1 + meanWait P n) ≤
          softHoldBound P.g P.s * (1 + meanWait P n) :=
        mul_le_mul_of_nonneg_right hh hfactor
      have hsecond : softHoldBound P.g P.s * (1 + meanWait P n) ≤
          softHoldBound P.g P.s *
            (1 + softHoldBound P.g P.s / (1 - softHoldBound P.g P.s)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl ih) hq.le
      have hid : softHoldBound P.g P.s *
          (1 + softHoldBound P.g P.s / (1 - softHoldBound P.g P.s)) =
          softHoldBound P.g P.s / (1 - softHoldBound P.g P.s) := by
        have hqne : 1 - softHoldBound P.g P.s ≠ 0 := (sub_pos.mpr hq1).ne'
        field_simp [hqne]
        ring
      exact hfirst.trans (hsecond.trans_eq hid)

/-- The supremum of all finite-horizon expectations is bounded by the same
constant.  This does not assume that the sequence has a limit. -/
noncomputable def meanWaitSup (P : Params) : ℝ := sSup (Set.range (meanWait P))

theorem meanWaitSup_le_softHoldBound_div {P : Params} (hP : P.Valid)
    (hs1 : P.s < 1) (hX : 1 ≤ P.X) :
    meanWaitSup P ≤ softHoldBound P.g P.s / (1 - softHoldBound P.g P.s) := by
  unfold meanWaitSup
  apply csSup_le (Set.range_nonempty _)
  rintro x ⟨n, rfl⟩
  exact meanWait_le_softHoldBound_div hP hs1 hX n

/-- Parameters specialized to `X = 2^b`, the multiplier from `b` independent
bits. -/
noncomputable def bitParams (a g θ ζ s b : ℝ) : Params where
  a := a
  g := g
  θ := θ
  ζ := ζ
  s := s
  X := (2 : ℝ) ^ b

theorem bitParams_valid {a g θ ζ s b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 0 < s) :
    (bitParams a g θ ζ s b).Valid := by
  exact ⟨ha, ha1, hg, hg1, hθ, hζ, hs, Real.rpow_pos_of_pos (by norm_num) b⟩

theorem bitParams_X_ge_one {a g θ ζ s b : ℝ} (hb : 0 ≤ b) :
    1 ≤ (bitParams a g θ ζ s b).X := by
  exact Real.one_le_rpow (by norm_num) hb

/-- **Independent bits, `β < η` (`s = β/η < 1`).**  There is one finite bound
for every nonnegative real bit count and every finite horizon.  The bound is
explicitly `q/(1-q)` with `q = softHoldBound g s`; in particular it does not
contain `b`. -/
theorem meanWait_independentBits_bounded {a g θ ζ s : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 0 < s) (hs1 : s < 1) :
    ∃ B : ℝ, ∀ (b : ℝ) (n : ℕ), 0 ≤ b →
      meanWait (bitParams a g θ ζ s b) n ≤ B := by
  refine ⟨softHoldBound g s / (1 - softHoldBound g s), ?_⟩
  intro b n hb
  exact meanWait_le_softHoldBound_div
    (bitParams_valid ha ha1 hg hg1 hθ hζ hs) hs1 (bitParams_X_ge_one hb) n

/-- The same uniform bound applies to the supremum over finite horizons for
all nonnegative bit counts. -/
theorem meanWaitSup_independentBits_bounded {a g θ ζ s : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 0 < s) (hs1 : s < 1) :
    ∃ B : ℝ, ∀ (b : ℝ), 0 ≤ b →
      meanWaitSup (bitParams a g θ ζ s b) ≤ B := by
  refine ⟨softHoldBound g s / (1 - softHoldBound g s), ?_⟩
  intro b hb
  exact meanWaitSup_le_softHoldBound_div
    (bitParams_valid ha ha1 hg hg1 hθ hζ hs) hs1 (bitParams_X_ge_one hb)

end SafeAgents.TwoRates.RoughSoftWaitRecurrence

namespace SafeAgents.TwoRates.RoughSoftWaitRecurrence

/-- Simplify the explicit holding-probability bound. -/
theorem one_div_add_div_one_sub {w : ℝ} (hw : 0 < w) :
    (1 / (1 + w)) / (1 - 1 / (1 + w)) = 1 / w := by
  have hd : 1 + w ≠ 0 := by linarith
  field_simp [hd, hw.ne']
  ring

theorem softHoldBound_div_one_sub {g s : ℝ} (hg : 0 < g) :
    softHoldBound g s / (1 - softHoldBound g s) =
      1 / (softFixedLower g s) ^ s := by
  have hL := softFixedLower_pos (s := s) hg
  have hw := Real.rpow_pos_of_pos hL s
  unfold softHoldBound
  exact one_div_add_div_one_sub hw

/-- The same mean-wait bound with the denominator simplified to `1/L^s`. -/
theorem meanWait_le_inv_softFixedLower_rpow {P : Params} (hP : P.Valid)
    (hs1 : P.s < 1) (hX : 1 ≤ P.X) (n : ℕ) :
    meanWait P n ≤ 1 / (softFixedLower P.g P.s) ^ P.s := by
  calc
    meanWait P n ≤ softHoldBound P.g P.s / (1 - softHoldBound P.g P.s) :=
      meanWait_le_softHoldBound_div hP hs1 hX n
    _ = 1 / (softFixedLower P.g P.s) ^ P.s :=
      softHoldBound_div_one_sub hP.g_pos

/-- Parameters in the notation of `notes/two-rates.md` Section 8. -/
noncomputable def rateParams (β η ζ ωH ωr d b : ℝ) : Params :=
  bitParams (Real.exp (-(ζ * ωH * d))) (Real.exp (-(ωr * d)))
    (η / ζ) ζ (β / η) b

theorem rateParams_valid {β η ζ ωH ωr d b : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hζ : 0 < ζ)
    (hωH : 0 < ωH) (hωr : 0 < ωr) (hd : 0 < d) :
    (rateParams β η ζ ωH ωr d b).Valid := by
  unfold rateParams
  apply bitParams_valid
  · exact Real.exp_pos _
  · rw [Real.exp_lt_one_iff]
    have : 0 < ζ * ωH * d := by positivity
    linarith
  · exact Real.exp_pos _
  · rw [Real.exp_lt_one_iff]
    have : 0 < ωr * d := by positivity
    linarith
  · exact div_pos hη hζ
  · exact hζ
  · exact div_pos hβ hη

theorem rateParams_s_lt_one {β η ζ ωH ωr d b : ℝ}
    (hη : 0 < η) (hβη : β < η) :
    (rateParams β η ζ ωH ωr d b).s < 1 := by
  change β / η < 1
  exact (div_lt_one hη).2 hβη

/-- **The Section 8 bounded-wait claim in rate notation.**  For positive
rates and stay length, `β < η` gives a single explicit bound for all
nonnegative bit counts and all finite horizons.  Here `a = exp(-ζωH d)`,
`g = exp(-ωr d)`, `θ = η/ζ`, and `s = β/η`. -/
theorem meanWait_rate_independentBits_bounded {β η ζ ωH ωr d : ℝ}
    (hβ : 0 < β) (hη : 0 < η) (hβη : β < η) (hζ : 0 < ζ)
    (hωH : 0 < ωH) (hωr : 0 < ωr) (hd : 0 < d) :
    ∃ B : ℝ, ∀ (b : ℝ) (n : ℕ), 0 ≤ b →
      meanWait (rateParams β η ζ ωH ωr d b) n ≤ B := by
  refine ⟨softHoldBound (Real.exp (-(ωr * d))) (β / η) /
    (1 - softHoldBound (Real.exp (-(ωr * d))) (β / η)), ?_⟩
  intro b n hb
  have hX : 1 ≤ (rateParams β η ζ ωH ωr d b).X := by
    change 1 ≤ (2 : ℝ) ^ b
    exact Real.one_le_rpow (by norm_num) hb
  exact meanWait_le_softHoldBound_div
    (rateParams_valid hβ hη hζ hωH hωr hd)
    (rateParams_s_lt_one hη hβη) hX n

end SafeAgents.TwoRates.RoughSoftWaitRecurrence
