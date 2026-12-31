import Trial.Power.UncertainCountableTime
import Trial.Power.UncertainModelDiscount

/-!
# The boundary case `η = 0` of the countable belief rule

At `η = 0`, `lowOf 0 x = 1` for every power `x`, and `levelPCount 0 p f = 0`
for every model law and every family of powers.  Consequently `TimeRule 0`
does not constrain the powers at all: for a lawful transition row it reduces
to the scalar identity `1 = κ (1 - a s) + a s`.

This file records those degenerate values, the exact scalar reduction of the
countable aggregate equation at `η = 0`, and proves the `η = 0` instance of
`beliefs_timeRule_tsum` with no `η ≠ 0` hypothesis and no summability
hypotheses.
-/

namespace SafeAgents

open scoped BigOperators
open WholeLow

namespace Uncertain.Countable

variable {M O : Type}

/-- At exponent zero the powerlessness of every power is one. -/
theorem lowOf_zero_exponent (x : ℝ) : lowOf 0 x = 1 := by
  unfold lowOf
  norm_num

/-- At exponent zero `levelL` is identically zero (including when its argument
is zero). -/
theorem levelL_zero_exponent (V : ℝ) : levelL 0 V = 0 := by
  unfold levelL
  norm_num

/-- The countable order-zero mean is zero for every prior and every family of
powers; no summability assumption is needed. -/
theorem levelPCount_zero (p : M → ℝ) (f : M → ℝ) :
    levelPCount 0 p f = 0 := by
  unfold levelPCount
  rw [levelL_zero_exponent]

/-- The powerlessness of the countable order-zero mean is one. -/
theorem lowOf_levelPCount_zero (p : M → ℝ) (f : M → ℝ) :
    lowOf 0 (levelPCount 0 p f) = 1 := by
  rw [levelPCount_zero, lowOf_zero_exponent]

variable {S : Type} [Fintype S]

/-- `TimeRule` at `η = 0`, without assuming that the transition row is a law:
the two powers `P` and `L` disappear and only the discounted row sum remains. -/
theorem timeRule_zero_iff_rowSum {κ : ℝ} {a : S → ℝ} {T : S → S → ℝ}
    {P L : S → ℝ} :
    TimeRule 0 κ a T P L ↔
      ∀ s, 1 = κ * (1 - a s) + a s * ∑ s', T s s' := by
  constructor
  · intro h s
    have hs := h s
    simp only [lowOf_zero_exponent, mul_one] at hs
    exact hs
  · intro h s
    simp only [lowOf_zero_exponent, mul_one]
    exact h s

/-- If every transition row is a probability law, `TimeRule 0` reduces to the
single scalar identity `1 = κ (1 - a s) + a s`, independent of `P` and `L`. -/
theorem timeRule_zero_iff {κ : ℝ} {a : S → ℝ} {T : S → S → ℝ}
    (hT : ∀ s, IsLaw (T s)) {P L : S → ℝ} :
    TimeRule 0 κ a T P L ↔ ∀ s, 1 = κ * (1 - a s) + a s := by
  rw [timeRule_zero_iff_rowSum]
  constructor
  · intro h s
    have hs := h s
    simpa [(hT s).2] using hs
  · intro h s
    have hs := h s
    simpa [(hT s).2] using hs

/-- For a countable model law and lawful transition rows, the probabilities of
the next situation sum to one.  This uses the finite sum over `S` and does not
require any summability hypothesis on the powers. -/
theorem sum_seenChanceTsum_eq_one {T : M → S → S → ℝ}
    (hT : ∀ m s, IsLaw (T m s)) {p : M → ℝ} (hp : IsLawTsum p) (s : S) :
    ∑ s', seenChanceTsum p (fun m => T m s) s' = 1 := by
  classical
  have hT0 : ∀ m s s', 0 ≤ T m s s' := fun m s s' => (hT m s).1 s'
  have hT1 : ∀ m s s', T m s s' ≤ 1 := fun m s s' =>
    isLaw_apply_le_one (hT m s) s'
  have hsum : ∀ s', Summable fun m => p m * T m s s' := by
    intro s'
    apply Summable.of_nonneg_of_le (f := fun m => p m)
      (g := fun m => p m * T m s s')
    · intro m
      exact mul_nonneg (hp.1 m) (hT0 m s s')
    · intro m
      simpa using mul_le_mul_of_nonneg_left (hT1 m s s') (hp.1 m)
    · exact hp.2.1
  calc
    ∑ s', seenChanceTsum p (fun m => T m s) s'
      = ∑ s', ∑' m, p m * T m s s' := rfl
    _ = ∑' m, ∑ s', p m * T m s s' := by
      simpa using (Summable.tsum_finsetSum (s := Finset.univ)
        (f := fun s' m => p m * T m s s') (fun s' _ => hsum s')).symm
    _ = ∑' m, p m * (∑ s', T m s s') := by
      apply tsum_congr
      intro m
      rw [Finset.mul_sum]
    _ = ∑' m, p m := by
      apply tsum_congr
      intro m
      rw [(hT m s).2, mul_one]
    _ = 1 := hp.2.2

variable {H : Type} [Fintype H]

/-- **Exact degeneration of the countable aggregate equation at `η = 0`.**
Under a countable model law and lawful transition rows, the full aggregate
equation (with all its zero-denominator cases) is equivalent to the scalar
identity `1 = κ (1 - a s) + a s`.  No summability hypotheses on the powers
occur. -/
theorem etaZero_aggregate_iff (κ ξ : ℝ) (a : S → ℝ)
    {T : M → S → S → ℝ} (hT : ∀ m s, IsLaw (T m s)) (w : H → ℝ)
    (I : M → S → H → ℝ) (L : M → S → ℝ)
    {p : M → ℝ} (hp : IsLawTsum p) (s : S) :
    (lowOf 0 (levelPCount 0 p (fun m => L m s)) =
        κ * (1 - a s) *
            lowOf 0 (levelPCount 0 p (fun m => levelP ξ w (I m s))) +
          a s * ∑ s', seenChanceTsum p (fun m => T m s) s' *
            lowOf 0 (levelPCount 0
              (beliefAfterTsum p (fun m => T m s) s') (fun m => L m s')))
      ↔ 1 = κ * (1 - a s) + a s := by
  have hsum := sum_seenChanceTsum_eq_one hT hp s
  simp only [lowOf_zero_exponent, levelPCount_zero, mul_one, hsum]

/-- **The countable belief time rule at `η = 0`.**  Each model satisfies
`TimeRule 0`; then the aggregate belief rule holds at `η = 0`, with no
`η ≠ 0` hypothesis and no summability hypotheses on the present or long-term
powers.  Zero denominator cases are immaterial because every order-zero mean
and its powerlessness are constants. -/
theorem beliefs_timeRule_tsum_zero (κ ξ : ℝ) (a : S → ℝ)
    {T : M → S → S → ℝ} (hT : ∀ m s, IsLaw (T m s))
    (w : H → ℝ) (I : M → S → H → ℝ) (L : M → S → ℝ)
    (h : ∀ m, TimeRule 0 κ a (T m) (fun s => levelP ξ w (I m s)) (L m))
    {p : M → ℝ} (hp : IsLawTsum p) (s : S) :
    lowOf 0 (levelPCount 0 p (fun m => L m s)) =
      κ * (1 - a s) *
          lowOf 0 (levelPCount 0 p (fun m => levelP ξ w (I m s))) +
        a s * ∑ s', seenChanceTsum p (fun m => T m s) s' *
          lowOf 0 (levelPCount 0
            (beliefAfterTsum p (fun m => T m s) s') (fun m => L m s')) := by
  rw [etaZero_aggregate_iff κ ξ a hT w I L hp s]
  obtain ⟨m, _⟩ := exists_pos_of_isLawTsum hp
  exact (timeRule_zero_iff (hT := fun t => hT m t)).mp (h m) s

/-- At exponent zero the finite aggregate `levelP` is also identically zero. -/
theorem levelP_zero_exponent {H : Type} [Fintype H] (w I : H → ℝ) :
    levelP 0 w I = 0 := by
  unfold levelP
  norm_num

end Uncertain.Countable

namespace Uncertain

variable {M H S : Type} [Fintype M] [Fintype H] [Fintype S]

/-- The finite common-discount belief rule at `η = 0`.  This is the finite
analogue of `beliefs_timeRule_tsum_zero`; again no nonzero-order or
summability hypothesis occurs. -/
theorem beliefs_timeRule_zero (κ ξ : ℝ) (a : S → ℝ)
    {T : M → S → S → ℝ} (hT : ∀ m s, IsLaw (T m s))
    (w : H → ℝ) (I : M → S → H → ℝ) (L : M → S → ℝ)
    (h : ∀ m, TimeRule 0 κ a (T m) (fun s => levelP ξ w (I m s)) (L m))
    {p : M → ℝ} (hp : IsLaw p) (s : S) :
    lowOf 0 (levelP 0 p (fun m => L m s)) =
      κ * (1 - a s) * lowOf 0 (modelsLast 0 ξ w M p (fun m => I m s)) +
        a s * ∑ s', seenChance p (fun m => T m s) s' *
          lowOf 0 (levelP 0 (beliefAfter p (fun m => T m s) s')
            (fun m => L m s')) := by
  have hseen : ∑ s', seenChance p (fun m => T m s) s' = 1 :=
    (seenChance_law hp (fun m => hT m s)).2
  have hweighted : ∑ m, p m = ∑ m, p m * (κ * (1 - a s) + a s) := by
    apply Finset.sum_congr rfl
    intro m _
    have hrule := ((Countable.timeRule_zero_iff (hT := fun t => hT m t)).mp (h m)) s
    rw [← hrule, mul_one]
  have hscalar : 1 = κ * (1 - a s) + a s := by
    calc
      1 = ∑ m, p m := hp.2.symm
      _ = ∑ m, p m * (κ * (1 - a s) + a s) := hweighted
      _ = (∑ m, p m) * (κ * (1 - a s) + a s) := by rw [Finset.sum_mul]
      _ = 1 * (κ * (1 - a s) + a s) := by rw [hp.2]
      _ = κ * (1 - a s) + a s := one_mul _
  simp only [Countable.lowOf_zero_exponent, mul_one]
  rw [hseen, mul_one]
  exact hscalar

/-- The finite model-dependent-discount belief rule at `η = 0`.  The powers,
survival belief and wait beliefs all disappear; the equation becomes
`1 = κ * survivalMass p a s + ∑ s', waitChance p a T s s'`. -/
theorem beliefs_timeRule_modelDiscount_zero (κ ξ : ℝ)
    (a : M → S → ℝ)
    {T : M → S → S → ℝ} (hT : ∀ m s, IsLaw (T m s))
    (w : H → ℝ) (I : M → S → H → ℝ) (L : M → S → ℝ)
    (h : ∀ m, TimeRule 0 κ (a m) (T m)
      (fun s => levelP ξ w (I m s)) (L m))
    {p : M → ℝ} (hp : IsLaw p) (s : S) :
    lowOf 0 (levelP 0 p (fun m => L m s)) =
      κ * survivalMass p a s *
          lowOf 0 (levelP 0 (survivalBelief p a s)
            (fun m => levelP ξ w (I m s))) +
        ∑ s', waitChance p a T s s' *
          lowOf 0 (levelP 0 (waitBelief p a T s s') (fun m => L m s')) := by
  have hweighted : ∑ m, p m =
      ∑ m, p m * (κ * (1 - a m s) + a m s) := by
    apply Finset.sum_congr rfl
    intro m _
    have hrule := ((Countable.timeRule_zero_iff (hT := fun t => hT m t)).mp (h m)) s
    rw [← hrule, mul_one]
  have hagg : 1 = κ * survivalMass p a s + ∑ s', waitChance p a T s s' := by
    have hwait := sum_waitChance p a hT s
    calc
      1 = ∑ m, p m := hp.2.symm
      _ = ∑ m, p m * (κ * (1 - a m s) + a m s) := hweighted
      _ = κ * survivalMass p a s + ∑ m, p m * a m s := by
        unfold survivalMass
        calc
          ∑ m, p m * (κ * (1 - a m s) + a m s)
              = ∑ m, (κ * (p m * (1 - a m s)) + p m * a m s) := by
                apply Finset.sum_congr rfl
                intro m _
                ring
          _ = κ * (∑ m, p m * (1 - a m s)) + ∑ m, p m * a m s := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = κ * survivalMass p a s + ∑ s', waitChance p a T s s' := by
        rw [show (∑ m, p m * a m s) = ∑ s', waitChance p a T s s' from hwait.symm]
  simp only [Countable.lowOf_zero_exponent, mul_one]
  exact hagg

end Uncertain

end SafeAgents
