import Trial.Power.BirthsCountedScaled

/-!
# Evaluation-only divisor scaling with situation-dependent weights

Multiplying a divisor by a positive factor depending only on the evaluation
scales every value made from that evaluation by one positive factor.  The
factor cancels from the own-values cut and from comparisons between two next
situations.  Unlike `BirthsCountedScaled.lean`, no evaluation-independence or
proportionality hypothesis on the normalized coefficients is needed: the
theorems below say that adding such a factor preserves the *status* of an
arbitrary baseline rule.
-/

namespace SafeAgents.CountedTime.DivisorScale

open WholeLow Births Relation

variable {S H : Type}

/-- Multiply a divisor by a factor read only at the evaluation situation. -/
noncomputable def scaleDivisor (c : S → ℝ) (n : S → S → ℝ) : S → S → ℝ :=
  fun s u => c s * n s u

/-- The positive factor acquired by present and long-term powerlessness. -/
noncomputable def scaleFactor (ξ η : ℝ) (c : S → ℝ) (s : S) : ℝ :=
  ((c s)⁻¹) ^ (η / ξ)

/-- The long-term scale factor is positive. -/
theorem scaleFactor_pos {ξ η : ℝ} {c : S → ℝ} {s : S} (hc : 0 < c s) :
    0 < scaleFactor ξ η c s := by
  exact Real.rpow_pos_of_pos (inv_pos.2 hc) _

/-- Scaling the divisor scales the counted sum by the inverse factor. -/
theorem countedSum_scaleDivisor [Fintype H] (ξ : ℝ) (w : S → H → S → ℝ)
    (n : S → S → ℝ) (c : S → ℝ) (I : H → S → ℝ) (s u : S) :
    countedSum ξ w (scaleDivisor c n) I s u =
      (c s)⁻¹ * countedSum ξ w n I s u := by
  simp only [countedSum, scaleDivisor, div_eq_mul_inv, mul_inv_rev]
  ring

/-- At a fixed evaluation, equality of counted sums is unchanged by scaling. -/
theorem countedSum_scaleDivisor_eq_iff [Fintype H] (ξ : ℝ) (w : S → H → S → ℝ)
    (n : S → S → ℝ) (c : S → ℝ) (hc : ∀ s, 0 < c s)
    (I I' : H → S → ℝ) (s u : S) :
    countedSum ξ w (scaleDivisor c n) I s u =
        countedSum ξ w (scaleDivisor c n) I' s u ↔
      countedSum ξ w n I s u = countedSum ξ w n I' s u := by
  rw [countedSum_scaleDivisor, countedSum_scaleDivisor]
  constructor
  · exact mul_left_cancel₀ (inv_ne_zero (hc s).ne')
  · intro h
    rw [h]

/-- Nonnegative weights and a positive divisor make the counted sum nonnegative. -/
theorem countedSum_nonneg [Fintype H] {ξ : ℝ} {w : S → H → S → ℝ}
    {n : S → S → ℝ} (hw : ∀ s h u, 0 ≤ w s h u) (hn : ∀ s u, 0 < n s u)
    (I : H → S → ℝ) (s u : S) : 0 ≤ countedSum ξ w n I s u := by
  exact div_nonneg
    (Finset.sum_nonneg fun h _ => mul_nonneg (hw s h u) (lowOf_pos _ _).le)
    (hn s u).le

/-- Scaling the divisor scales the present lack by an exact positive power. -/
theorem present_scaleDivisor [Fintype H] {ξ η : ℝ}
    (w : S → H → S → ℝ) (n : S → S → ℝ) (c : S → ℝ)
    (hw : ∀ s h u, 0 ≤ w s h u) (hn : ∀ s u, 0 < n s u)
    (hc : ∀ s, 0 < c s) (I : H → S → ℝ) (s u : S) :
    present ξ η w (scaleDivisor c n) I s u =
      scaleFactor ξ η c s * present ξ η w n I s u := by
  unfold present scaleFactor
  rw [countedSum_scaleDivisor]
  exact Real.mul_rpow (inv_pos.2 (hc s)).le (countedSum_nonneg hw hn I s u)

/-- Scaling the divisor scales the whole long-term family from one evaluation. -/
theorem lowFrom_scaleDivisor [Fintype H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (c : S → ℝ) (hw : ∀ s h u, 0 ≤ w s h u) (hn : ∀ s u, 0 < n s u)
    (hc : ∀ s, 0 < c s) (I : H → S → ℝ) (s u : S) :
    lowFrom F p w (scaleDivisor c n) I s u =
      scaleFactor p.ξ p.η c s * lowFrom F p w n I s u := by
  unfold lowFrom
  rw [show present p.ξ p.η w (scaleDivisor c n) I s =
      (fun v => scaleFactor p.ξ p.η c s * present p.ξ p.η w n I s v) by
    funext v
    exact present_scaleDivisor w n c hw hn hc I s v]
  exact SafeAgents.CountedTime.Scaled.longLow_smul F p _ _ u

/-- The same scaling law for a value evaluated at its own situation. -/
theorem lowAt_scaleDivisor [Fintype H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (c : S → ℝ) (hw : ∀ s h u, 0 ≤ w s h u) (hn : ∀ s u, 0 < n s u)
    (hc : ∀ s, 0 < c s) (I : H → S → ℝ) (s : S) :
    lowAt F p w (scaleDivisor c n) I s =
      scaleFactor p.ξ p.η c s * lowAt F p w n I s := by
  exact lowFrom_scaleDivisor F p w n c hw hn hc I s s

/-- At a fixed evaluation, equality of own-values is unchanged by scaling. -/
theorem lowAt_scaleDivisor_eq_iff [Fintype H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (c : S → ℝ) (hw : ∀ s h u, 0 ≤ w s h u) (hn : ∀ s u, 0 < n s u)
    (hc : ∀ s, 0 < c s) (I I' : H → S → ℝ) (s : S) :
    lowAt F p w (scaleDivisor c n) I s = lowAt F p w (scaleDivisor c n) I' s ↔
      lowAt F p w n I s = lowAt F p w n I' s := by
  rw [lowAt_scaleDivisor F p w n c hw hn hc,
    lowAt_scaleDivisor F p w n c hw hn hc]
  constructor
  · exact mul_left_cancel₀ (scaleFactor_pos (ξ := p.ξ) (η := p.η) (hc s)).ne'
  · intro h
    rw [h]

/-- At a fixed evaluation, every own-value inequality is unchanged by scaling. -/
theorem lowAt_scaleDivisor_le_iff [Fintype H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (c : S → ℝ) (hw : ∀ s h u, 0 ≤ w s h u) (hn : ∀ s u, 0 < n s u)
    (hc : ∀ s, 0 < c s) (I I' : H → S → ℝ) (s : S) :
    lowAt F p w (scaleDivisor c n) I s ≤ lowAt F p w (scaleDivisor c n) I' s ↔
      lowAt F p w n I s ≤ lowAt F p w n I' s := by
  rw [lowAt_scaleDivisor F p w n c hw hn hc,
    lowAt_scaleDivisor F p w n c hw hn hc,
    mul_le_mul_iff_right₀ (scaleFactor_pos (ξ := p.ξ) (η := p.η) (hc s))]

/-- At a fixed evaluation, every order comparison is unchanged by scaling. -/
theorem lowFrom_scaleDivisor_le_iff [Fintype H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (c : S → ℝ) (hw : ∀ s h u, 0 ≤ w s h u) (hn : ∀ s u, 0 < n s u)
    (hc : ∀ s, 0 < c s) (I : H → S → ℝ) (s u v : S) :
    lowFrom F p w (scaleDivisor c n) I s u ≤
        lowFrom F p w (scaleDivisor c n) I s v ↔
      lowFrom F p w n I s u ≤ lowFrom F p w n I s v := by
  rw [lowFrom_scaleDivisor F p w n c hw hn hc,
    lowFrom_scaleDivisor F p w n c hw hn hc,
    mul_le_mul_iff_right₀ (scaleFactor_pos (ξ := p.ξ) (η := p.η) (hc s))]

/-- **Own-values cut is invariant under evaluation-only divisor scaling.** -/
theorem cutOwn_scaleDivisor_iff [Fintype H]
    (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ) (c : S → ℝ)
    (hw : ∀ s h u, 0 ≤ w s h u) (hn : ∀ s u, 0 < n s u)
    (hc : ∀ s, 0 < c s) :
    CutOwn p w (scaleDivisor c n) ↔ CutOwn p w n := by
  simp only [CutOwn, countedSum_scaleDivisor_eq_iff p.ξ w n c hc,
    lowAt_scaleDivisor_eq_iff _ p w n c hw hn hc]

/-- **Common order is invariant under evaluation-only divisor scaling.** -/
theorem sameOrder_scaleDivisor_iff [Fintype H]
    (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ) (c : S → ℝ)
    (hw : ∀ s h u, 0 ≤ w s h u) (hn : ∀ s u, 0 < n s u)
    (hc : ∀ s, 0 < c s) :
    SameOrder p w (scaleDivisor c n) ↔ SameOrder p w n := by
  simp only [SameOrder, lowFrom_scaleDivisor_le_iff _ p w n c hw hn hc]

/-- Both over-time axioms together are invariant, in both directions. -/
theorem cutOwn_and_sameOrder_scaleDivisor_iff [Fintype H]
    (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ) (c : S → ℝ)
    (hw : ∀ s h u, 0 ≤ w s h u) (hn : ∀ s u, 0 < n s u)
    (hc : ∀ s, 0 < c s) :
    (CutOwn p w (scaleDivisor c n) ∧ SameOrder p w (scaleDivisor c n)) ↔
      (CutOwn p w n ∧ SameOrder p w n) :=
  and_congr (cutOwn_scaleDivisor_iff p w n c hw hn hc)
    (sameOrder_scaleDivisor_iff p w n c hw hn hc)

/-- A total-weight divisor times an evaluation factor has exactly the same
own-values-cut and common-order status as the total-weight divisor alone.
The weights may depend on both situations. -/
theorem cutOwn_and_sameOrder_totalWeight_evalFactor_iff [Fintype H]
    (p : LongPar) (w : S → H → S → ℝ) (d : ℝ → ℝ) (c : S → ℝ)
    (hw : ∀ s h u, 0 ≤ w s h u)
    (hd : ∀ s u, 0 < d (∑ h, w s h u)) (hc : ∀ s, 0 < c s) :
    (CutOwn p w (fun s u => c s * d (∑ h, w s h u)) ∧
        SameOrder p w (fun s u => c s * d (∑ h, w s h u))) ↔
      (CutOwn p w (fun s u => d (∑ h, w s h u)) ∧
        SameOrder p w (fun s u => d (∑ h, w s h u))) := by
  exact cutOwn_and_sameOrder_scaleDivisor_iff p w
    (fun s u => d (∑ h, w s h u)) c hw hd hc

/-! ### Why the factor must not read the summed situation -/

/-- The unscaled one-player rule satisfies both axioms. -/
theorem cutOwn_and_sameOrder_unitDivisor :
    CutOwn onePar unitWeight (fun _ _ => (1 : ℝ)) ∧
      SameOrder onePar unitWeight (fun _ _ => (1 : ℝ)) := by
  apply cutOwn_and_sameOrder_of_normalized onePar unitWeight (fun _ _ => (1 : ℝ))
  · exact unitWeight_pos_and_evalIndependent.1
  · intros
    norm_num
  · intros
    norm_num [normalized, unitWeight]

/-- The fork divisor is not an evaluation-only scaling of the unit divisor:
at evaluation `now` it would have to be both four and one. -/
theorem forkDivisor_not_evalOnlyScale_unitDivisor :
    ¬ ∃ c : Four → ℝ, ∀ s u,
      forkDivisor s u = scaleDivisor c (fun _ _ => (1 : ℝ)) s u := by
  rintro ⟨c, hc⟩
  have hleft := hc .now .left
  have hright := hc .now .right
  norm_num [forkDivisor, scaleDivisor] at hleft hright
  linarith

/-- **Sharpness for `SameOrder`.**  The unit divisor has common order, while
the existing four-state fork divisor does not.  The preceding theorem shows
that this counterexample is outside the evaluation-only scaling hypothesis:
its factor also reads the situation where the sum is taken. -/
theorem sameOrder_unitDivisor_but_not_forkDivisor :
    SameOrder onePar unitWeight (fun _ _ => (1 : ℝ)) ∧
      ¬ SameOrder onePar unitWeight forkDivisor :=
  ⟨cutOwn_and_sameOrder_unitDivisor.2, not_sameOrder_forkDivisor⟩

/-! ### Bridge to `OpenHier.countedLow` -/

variable {A Ar ι : Type} {St : ι → Type}

/-- The present-value scaling law is definitionally also a law for
`OpenHier.countedLow`. -/
theorem countedLow_scaleDivisor [Fintype H]
    (N : OpenHier H A Ar ι St) (w : Sit ι St → H → Sit ι St → ℝ)
    (n : Sit ι St → Sit ι St → ℝ) (c : Sit ι St → ℝ)
    (hw : ∀ s h u, 0 ≤ w s h u) (hn : ∀ s u, 0 < n s u)
    (hc : ∀ s, 0 < c s) (ρ : Sit ι St → Ar → ℝ) (s u : Sit ι St) :
    N.countedLow w (scaleDivisor c n) ρ s u =
      scaleFactor N.par.ξ N.par.η c s * N.countedLow w n ρ s u := by
  rw [← present_eq_countedLow N w (scaleDivisor c n) ρ s u,
    ← present_eq_countedLow N w n ρ s u]
  exact present_scaleDivisor w n c hw hn hc
    (fun h u => levelI N.par.ζ (N.V ρ h u)) s u

end SafeAgents.CountedTime.DivisorScale
