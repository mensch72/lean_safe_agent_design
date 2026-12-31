import Trial.Power.BirthsCountedAggTime
import Trial.Power.BirthsCountedDivisorScale

/-!
# Varying divisors in the aggregate and value-level over-time recursions

This file connects an arbitrary situation-pair divisor to the aggregate-power
recursion, proves that the whole long-term family determines such a divisor,
and separates evaluation-only scaling from scaling at the summed situation.
-/

namespace SafeAgents.CountedAggTime.VaryingDivisor

open WholeLow Births SafeAgents.CountedTime

variable {S H : Type}

/-- The aggregate power associated with an arbitrary divisor depending on both
the evaluation and the situation where the sum is taken. -/
noncomputable def dividedSituated (ξ : ℝ) (n : S → S → ℝ) : Counted.Agg S :=
  fun _ _ w I s u => levelL ξ (SafeAgents.CountedTime.countedSum ξ w n I s u)

/-- The present aggregate powerlessness is exactly the counted-time present
powerlessness, on positive weights and divisors. -/
theorem present_dividedSituated [Fintype H] [Nonempty H]
    {ξ η : ℝ} {w : S → H → S → ℝ} {n : S → S → ℝ}
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u)
    (I : H → S → ℝ) (s u : S) :
    SafeAgents.CountedAggTime.present (dividedSituated ξ n) η w I s u =
      SafeAgents.CountedTime.present ξ η w n I s u := by
  unfold SafeAgents.CountedAggTime.present dividedSituated
    SafeAgents.CountedTime.present
  exact SafeAgents.Counted.lowOf_levelL_div
    (SafeAgents.CountedTime.countedSum_pos hw hn I s u)

/-- The aggregate and counted-time long-term recursions coincide for an
arbitrary situation-pair divisor. -/
theorem lowFrom_dividedSituated [Fintype H] [Nonempty H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u)
    (I : H → S → ℝ) (s u : S) :
    SafeAgents.CountedAggTime.lowFrom F p (dividedSituated p.ξ n) w I s u =
      SafeAgents.CountedTime.lowFrom F p w n I s u := by
  unfold SafeAgents.CountedAggTime.lowFrom SafeAgents.CountedTime.lowFrom
  apply congrArg (fun y : S → ℝ => longLow F p y u)
  funext v
  exact present_dividedSituated hw hn I s v

/-- Evaluation-independence of the aggregate long-term family for an arbitrary
situation-pair divisor is exactly independence of every normalized coefficient. -/
theorem lowFrom_dividedSituated_evalIndependent_iff_normalized [Fintype H] [Nonempty H]
    (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u) :
    (∀ (F : Flow S) (I : H → S → ℝ) (s s' u : S),
      SafeAgents.CountedAggTime.lowFrom F p (dividedSituated p.ξ n) w I s u =
        SafeAgents.CountedAggTime.lowFrom F p (dividedSituated p.ξ n) w I s' u) ↔
      ∀ s s' u h, SafeAgents.CountedTime.normalized w n s h u =
        SafeAgents.CountedTime.normalized w n s' h u := by
  constructor
  · intro h
    apply (SafeAgents.CountedTime.lowFrom_evalIndependent_iff_normalized p w n hw hn).1
    intro F I s s' u
    rw [← lowFrom_dividedSituated F p w n hw hn I s u,
      ← lowFrom_dividedSituated F p w n hw hn I s' u]
    exact h F I s s' u
  · intro h F I s s' u
    rw [lowFrom_dividedSituated F p w n hw hn I s u,
      lowFrom_dividedSituated F p w n hw hn I s' u]
    exact (SafeAgents.CountedTime.lowFrom_evalIndependent_iff_normalized p w n hw hn).2 h
      F I s s' u

/-- For fixed positive effective weights, the entire long-term family determines
the divisor at every evaluation/situation pair.  Necessity already uses only the
edge-only flow and one fixed power profile. -/
theorem lowFrom_eq_iff_divisor_eq [Fintype H] [Nonempty H]
    (p : LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u) (hn' : ∀ s u, 0 < n' s u) :
    (∀ (F : Flow S) (I : H → S → ℝ) (s u : S),
      SafeAgents.CountedTime.lowFrom F p w n I s u =
        SafeAgents.CountedTime.lowFrom F p w n' I s u) ↔
      ∀ s u, n s u = n' s u := by
  constructor
  · intro h s u
    let I : H → S → ℝ := fun _ _ => 0
    have e := h stays I s u
    rw [SafeAgents.CountedTime.lowFrom_stays,
      SafeAgents.CountedTime.lowFrom_stays] at e
    have hp := mul_left_cancel₀ p.κ_pos.ne' e
    have hsum : SafeAgents.CountedTime.countedSum p.ξ w n I s u =
        SafeAgents.CountedTime.countedSum p.ξ w n' I s u := by
      apply (Real.rpow_left_inj
        (SafeAgents.CountedTime.countedSum_pos hw hn I s u).le
        (SafeAgents.CountedTime.countedSum_pos hw hn' I s u).le
        (div_ne_zero p.η_pos.ne' p.ξ_pos.ne')).1
      exact hp
    have hA : 0 < ∑ h, w s h u * lowOf p.ξ (I h u) :=
      Finset.sum_pos (fun h _ => mul_pos (hw s h u) (lowOf_pos _ _)) Finset.univ_nonempty
    have hc := (div_eq_div_iff (hn s u).ne' (hn' s u).ne').1 hsum
    exact (mul_left_cancel₀ hA.ne' hc).symm
  · intro h F I s u
    have e : n = n' := by
      funext s u
      exact h s u
    subst n'
    rfl

/-- A divisor reading only the summed situation preserves evaluation-independence
when the raw effective weights have it. -/
theorem lowFrom_evalIndependent_situationDivisor [Fintype H] [Nonempty H]
    (p : LongPar) (w : S → H → S → ℝ) (d : S → ℝ)
    (hwpos : ∀ s h u, 0 < w s h u) (hd : ∀ u, 0 < d u)
    (hw : ∀ s s' u h, w s h u = w s' h u) :
    ∀ (F : Flow S) (I : H → S → ℝ) (s s' u : S),
      SafeAgents.CountedTime.lowFrom F p w (fun _ u => d u) I s u =
        SafeAgents.CountedTime.lowFrom F p w (fun _ u => d u) I s' u := by
  apply (SafeAgents.CountedTime.lowFrom_evalIndependent_iff_normalized p w
    (fun _ u => d u) hwpos (fun _ u => hd u)).2
  intro s s' u h
  unfold SafeAgents.CountedTime.normalized
  rw [hw s s' u h]

/-- Multiply a divisor by a factor read only at the situation where the sum is
taken, rather than at the evaluation. -/
noncomputable def scaleDivisorAt (d : S → ℝ) (n : S → S → ℝ) : S → S → ℝ :=
  fun s u => d u * n s u

/-- Scaling at the summed situation scales the counted sum locally. -/
theorem countedSum_scaleDivisorAt [Fintype H] (ξ : ℝ)
    (w : S → H → S → ℝ) (n : S → S → ℝ) (d : S → ℝ)
    (I : H → S → ℝ) (s u : S) :
    SafeAgents.CountedTime.countedSum ξ w (scaleDivisorAt d n) I s u =
      (d u)⁻¹ * SafeAgents.CountedTime.countedSum ξ w n I s u := by
  simp only [SafeAgents.CountedTime.countedSum, scaleDivisorAt, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Scaling at the summed situation scales the present lack locally. -/
theorem present_scaleDivisorAt [Fintype H] {ξ η : ℝ}
    (w : S → H → S → ℝ) (n : S → S → ℝ) (d : S → ℝ)
    (hw : ∀ s h u, 0 ≤ w s h u) (hn : ∀ s u, 0 < n s u) (hd : ∀ u, 0 < d u)
    (I : H → S → ℝ) (s u : S) :
    SafeAgents.CountedTime.present ξ η w (scaleDivisorAt d n) I s u =
      ((d u)⁻¹) ^ (η / ξ) * SafeAgents.CountedTime.present ξ η w n I s u := by
  unfold SafeAgents.CountedTime.present
  rw [countedSum_scaleDivisorAt]
  exact Real.mul_rpow (inv_pos.2 (hd u)).le
    (SafeAgents.CountedTime.DivisorScale.countedSum_nonneg hw hn I s u)

/-- On the edge-only flow, a summed-situation factor scales the long-term value
by the factor at that same situation.  Away from this flow the future terms can
carry other factors into the value. -/
theorem lowFrom_stays_scaleDivisorAt [Fintype H]
    (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ) (d : S → ℝ)
    (hw : ∀ s h u, 0 ≤ w s h u) (hn : ∀ s u, 0 < n s u) (hd : ∀ u, 0 < d u)
    (I : H → S → ℝ) (s u : S) :
    SafeAgents.CountedTime.lowFrom stays p w (scaleDivisorAt d n) I s u =
      ((d u)⁻¹) ^ (p.η / p.ξ) *
        SafeAgents.CountedTime.lowFrom stays p w n I s u := by
  rw [SafeAgents.CountedTime.lowFrom_stays, SafeAgents.CountedTime.lowFrom_stays,
    present_scaleDivisorAt w n d hw hn hd I s u]
  ring

/-- The discounted recursion preserves strict positivity of the present
function. -/
theorem longLow_pos (F : Flow S) (p : LongPar) {y : S → ℝ}
    (hy : ∀ u, 0 < y u) (s : S) : 0 < longLow F p y s := by
  induction hn : F.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : F.edge s
    · rw [longLow_edge hs]
      exact mul_pos p.κ_pos (hy s)
    · rw [longLow_step hs]
      apply WholeLow.expect_pos_on (F.prob s hs)
      intro a ha
      have hrec : 0 < longLow F p y a.2 :=
        ih _ (hn ▸ F.lower s hs a ha) a.2 rfl
      have hdisc : expFactor p.r a.1 ≤ 1 :=
        expFactor_le_one p.r_pos.le (F.wait_nonneg s hs a ha)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg p.κ_pos.le (sub_nonneg.2 hdisc)) (hy s).le)
        (mul_pos (expFactor_pos _ _) hrec)

/-- Positive effective weights and divisors make every counted-time long-term
powerlessness strictly positive. -/
theorem lowFrom_pos [Fintype H] [Nonempty H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u)
    (I : H → S → ℝ) (s u : S) :
    0 < SafeAgents.CountedTime.lowFrom F p w n I s u := by
  unfold SafeAgents.CountedTime.lowFrom
  apply longLow_pos F p
  intro v
  unfold SafeAgents.CountedTime.present
  exact Real.rpow_pos_of_pos (SafeAgents.CountedTime.countedSum_pos hw hn I s v) _

/-- Long-term power in bits, obtained from long-term powerlessness by
`L = -(1 / η) log₂ V`. -/
noncomputable def longPowerFrom [Fintype H] (F : Flow S) (p : LongPar)
    (w : S → H → S → ℝ) (n : S → S → ℝ) (I : H → S → ℝ) (s u : S) : ℝ :=
  -(1 / p.η) * Real.logb 2 (SafeAgents.CountedTime.lowFrom F p w n I s u)

/-- Long-term power evaluated at the evaluation's own situation. -/
noncomputable def longPowerAt [Fintype H] (F : Flow S) (p : LongPar)
    (w : S → H → S → ℝ) (n : S → S → ℝ) (I : H → S → ℝ) (s : S) : ℝ :=
  longPowerFrom F p w n I s s

/-- **Evaluation-only divisor scaling is an additive shift of long-term power.**
Multiplying the divisor by `c s` adds `(1 / ξ) log₂ (c s)` to every long-term
power made from that evaluation, independently of the flow and future profile. -/
theorem longPowerFrom_scaleDivisor [Fintype H] [Nonempty H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ) (c : S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u) (hc : ∀ s, 0 < c s)
    (I : H → S → ℝ) (s u : S) :
    longPowerFrom F p w (SafeAgents.CountedTime.DivisorScale.scaleDivisor c n) I s u =
      longPowerFrom F p w n I s u + (1 / p.ξ) * Real.logb 2 (c s) := by
  have hscale : 0 < SafeAgents.CountedTime.DivisorScale.scaleFactor p.ξ p.η c s :=
    SafeAgents.CountedTime.DivisorScale.scaleFactor_pos (hc s)
  have hlow : 0 < SafeAgents.CountedTime.lowFrom F p w n I s u :=
    lowFrom_pos F p w n hw hn I s u
  unfold longPowerFrom
  rw [SafeAgents.CountedTime.DivisorScale.lowFrom_scaleDivisor F p w n c
    (fun s h u => (hw s h u).le) hn hc I s u]
  rw [Real.logb_mul hscale.ne' hlow.ne']
  simp only [SafeAgents.CountedTime.DivisorScale.scaleFactor]
  rw [Real.logb_rpow_eq_mul_logb_of_pos (inv_pos.2 (hc s)), Real.logb_inv]
  field_simp [p.η_pos.ne', p.ξ_pos.ne']
  ring

/-- The same additive shift for long-term power at the evaluation's own
situation. -/
theorem longPowerAt_scaleDivisor [Fintype H] [Nonempty H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ) (c : S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u) (hc : ∀ s, 0 < c s)
    (I : H → S → ℝ) (s : S) :
    longPowerAt F p w (SafeAgents.CountedTime.DivisorScale.scaleDivisor c n) I s =
      longPowerAt F p w n I s + (1 / p.ξ) * Real.logb 2 (c s) := by
  exact longPowerFrom_scaleDivisor F p w n c hw hn hc I s s

/-- On the edge-only flow, a summed-situation factor also gives an additive
shift of long-term power, now with the factor read at `u`. -/
theorem longPowerFrom_stays_scaleDivisorAt [Fintype H] [Nonempty H]
    (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ) (d : S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u) (hd : ∀ u, 0 < d u)
    (I : H → S → ℝ) (s u : S) :
    longPowerFrom stays p w (scaleDivisorAt d n) I s u =
      longPowerFrom stays p w n I s u + (1 / p.ξ) * Real.logb 2 (d u) := by
  have hfactor : 0 < ((d u)⁻¹) ^ (p.η / p.ξ) :=
    Real.rpow_pos_of_pos (inv_pos.2 (hd u)) _
  have hlow : 0 < SafeAgents.CountedTime.lowFrom stays p w n I s u :=
    lowFrom_pos stays p w n hw hn I s u
  unfold longPowerFrom
  rw [lowFrom_stays_scaleDivisorAt p w n d (fun s h u => (hw s h u).le) hn hd I s u]
  rw [Real.logb_mul hfactor.ne' hlow.ne',
    Real.logb_rpow_eq_mul_logb_of_pos (inv_pos.2 (hd u)), Real.logb_inv]
  field_simp [p.η_pos.ne', p.ξ_pos.ne']
  ring

/-- For a separated divisor `c s * d u`, the evaluation factor contributes only
the additive shift already identified; the remaining value is that of the
situation-only divisor `d u`. -/
theorem longPowerFrom_separatedDivisor [Fintype H] [Nonempty H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (c d : S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hd : ∀ u, 0 < d u) (hc : ∀ s, 0 < c s)
    (I : H → S → ℝ) (s u : S) :
    longPowerFrom F p w (fun s u => c s * d u) I s u =
      longPowerFrom F p w (fun _ u => d u) I s u +
        (1 / p.ξ) * Real.logb 2 (c s) := by
  exact longPowerFrom_scaleDivisor F p w (fun _ u => d u) c hw
    (fun _ u => hd u) hc I s u

/-- The evaluation factor in a separated divisor cancels from every difference
between two long-term powers at the same evaluation. -/
theorem longPowerFrom_separatedDivisor_sub [Fintype H] [Nonempty H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (c d : S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hd : ∀ u, 0 < d u) (hc : ∀ s, 0 < c s)
    (I : H → S → ℝ) (s u v : S) :
    longPowerFrom F p w (fun s u => c s * d u) I s u -
        longPowerFrom F p w (fun s u => c s * d u) I s v =
      longPowerFrom F p w (fun _ u => d u) I s u -
        longPowerFrom F p w (fun _ u => d u) I s v := by
  rw [longPowerFrom_separatedDivisor F p w c d hw hd hc I s u,
    longPowerFrom_separatedDivisor F p w c d hw hd hc I s v]
  ring

/-- Consequently the evaluation factor in a separated divisor does not change
any order comparison between two situations at a fixed evaluation. -/
theorem longPowerFrom_separatedDivisor_le_iff [Fintype H] [Nonempty H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (c d : S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hd : ∀ u, 0 < d u) (hc : ∀ s, 0 < c s)
    (I : H → S → ℝ) (s u v : S) :
    (longPowerFrom F p w (fun s u => c s * d u) I s u ≤
        longPowerFrom F p w (fun s u => c s * d u) I s v) ↔
      (longPowerFrom F p w (fun _ u => d u) I s u ≤
        longPowerFrom F p w (fun _ u => d u) I s v) := by
  have h := longPowerFrom_separatedDivisor_sub F p w c d hw hd hc I s u v
  constructor
  · intro hle
    linarith
  · intro hle
    linarith

/-- The constant-one divisor on the four-situation example. -/
def flatUnitDivisor : Four → Four → ℝ := fun _ _ => 1

/-- A positive factor which changes only at the left future situation. -/
def leftFactor : Four → ℝ
  | .left => 4
  | _ => 1

/-- A situation-only divisor: it does not read the evaluation at all. -/
def leftDivisor : Four → Four → ℝ := fun _ u => leftFactor u

/-- The left factor is positive. -/
theorem leftFactor_pos (u : Four) : 0 < leftFactor u := by
  cases u <;> norm_num [leftFactor]

/-- The situation-only divisor is positive. -/
theorem leftDivisor_pos (s u : Four) : 0 < leftDivisor s u := by
  exact leftFactor_pos u

/-- This situation-only divisor is the summed-situation scaling of the flat one. -/
theorem leftDivisor_eq_scaleDivisorAt :
    leftDivisor = scaleDivisorAt leftFactor flatUnitDivisor := by
  funext s u
  simp [leftDivisor, scaleDivisorAt, flatUnitDivisor]

/-- The situation-only example remains evaluation-independent over time. -/
theorem lowFrom_evalIndependent_leftDivisor :
    ∀ (F : Flow Four) (I : Unit → Four → ℝ) (s s' u : Four),
      SafeAgents.CountedTime.lowFrom F onePar unitWeight leftDivisor I s u =
        SafeAgents.CountedTime.lowFrom F onePar unitWeight leftDivisor I s' u := by
  exact lowFrom_evalIndependent_situationDivisor onePar unitWeight leftFactor
    unitWeight_pos_and_evalIndependent.1 leftFactor_pos unitWeight_pos_and_evalIndependent.2

/-- At `now`, the situation-only scaling leaves the present lack unchanged. -/
theorem present_leftDivisor_now_eq_flatUnitDivisor :
    SafeAgents.CountedTime.present onePar.ξ onePar.η unitWeight leftDivisor forkPower .now .now =
      SafeAgents.CountedTime.present onePar.ξ onePar.η unitWeight flatUnitDivisor
        forkPower .now .now := by
  norm_num [SafeAgents.CountedTime.present, SafeAgents.CountedTime.countedSum,
    unitWeight, leftDivisor, leftFactor, flatUnitDivisor, forkPower, onePar, lowOf]

/-- The flat-divisor value at `now` on the two-step fork. -/
theorem lowFrom_fork_flatUnitDivisor_now :
    SafeAgents.CountedTime.lowFrom fork onePar unitWeight flatUnitDivisor forkPower .now .now =
      1 - (1 / 4 : ℝ) * expFactor 1 1 := by
  unfold SafeAgents.CountedTime.lowFrom
  rw [fork_now]
  norm_num [onePar, SafeAgents.CountedTime.present, SafeAgents.CountedTime.countedSum,
    unitWeight, flatUnitDivisor, forkPower, lowOf, Real.rpow_neg_one]
  ring

/-- Changing only the divisor at the future `left` situation changes the value
at `now`, despite leaving the present lack at `now` unchanged. -/
theorem lowFrom_fork_leftDivisor_now :
    SafeAgents.CountedTime.lowFrom fork onePar unitWeight leftDivisor forkPower .now .now =
      1 - (5 / 8 : ℝ) * expFactor 1 1 := by
  unfold SafeAgents.CountedTime.lowFrom
  rw [fork_now]
  norm_num [onePar, SafeAgents.CountedTime.present, SafeAgents.CountedTime.countedSum,
    unitWeight, leftDivisor, leftFactor, forkPower, lowOf, Real.rpow_neg_one]
  ring

/-- **A summed-situation factor propagates through the recursion.**  The present
value at `now` is unchanged, but the long-term value strictly decreases because
the divisor at the reachable `left` situation increased. -/
theorem situationOnly_scaling_changes_recursion_not_present_now :
    SafeAgents.CountedTime.present onePar.ξ onePar.η unitWeight leftDivisor forkPower .now .now =
        SafeAgents.CountedTime.present onePar.ξ onePar.η unitWeight flatUnitDivisor
          forkPower .now .now ∧
      SafeAgents.CountedTime.lowFrom fork onePar unitWeight leftDivisor forkPower .now .now <
        SafeAgents.CountedTime.lowFrom fork onePar unitWeight flatUnitDivisor forkPower .now .now := by
  refine ⟨present_leftDivisor_now_eq_flatUnitDivisor, ?_⟩
  rw [lowFrom_fork_leftDivisor_now, lowFrom_fork_flatUnitDivisor_now]
  have he : 0 < expFactor (1 : ℝ) 1 := expFactor_pos _ _
  linarith

end SafeAgents.CountedAggTime.VaryingDivisor
