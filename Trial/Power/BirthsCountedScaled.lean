import Trial.Power.BirthsCountedTimeDivisor

/-!
# Evaluation-scaled divisors in the over-time counting axioms

Full evaluation-independence is not needed for `CutOwn` and `SameOrder`.
It suffices that all normalised coefficients at an evaluation `s` are a
positive scalar `a s` times one evaluation-independent family `b`.
The scalar changes long-term powerlessness only by a positive factor, which
cancels from the own-values cut and from comparisons between two situations.
-/

namespace SafeAgents.CountedTime.Scaled

open WholeLow Births Relation

variable {S H : Type}

/-- The evaluation-independent weighted sum underlying an evaluation-scaled rule. -/
noncomputable def baseSum [Fintype H] (ξ : ℝ) (b : H → S → ℝ)
    (I : H → S → ℝ) (u : S) : ℝ :=
  ∑ h, b h u * lowOf ξ (I h u)

/-- The evaluation-independent present lack underlying an evaluation-scaled rule. -/
noncomputable def basePresent [Fintype H] (ξ η : ℝ) (b : H → S → ℝ)
    (I : H → S → ℝ) (u : S) : ℝ :=
  baseSum ξ b I u ^ (η / ξ)

/-- The evaluation-independent long-term lack underlying an evaluation-scaled rule. -/
noncomputable def baseLow [Fintype H] (F : Flow S) (p : LongPar)
    (b : H → S → ℝ) (I : H → S → ℝ) (u : S) : ℝ :=
  longLow F p (basePresent p.ξ p.η b I) u

/-- The discounted recursion is homogeneous in its present-value function. -/
theorem longLow_smul (F : Flow S) (p : LongPar) (c : ℝ) (y : S → ℝ) (s : S) :
    longLow F p (fun u => c * y u) s = c * longLow F p y s := by
  induction hn : F.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : F.edge s
    · rw [longLow_edge hs, longLow_edge hs]
      ring
    · rw [longLow_step hs, longLow_step hs]
      have hnext (a : ℝ × S) (ha : a ∈ (F.next s).support) :
          longLow F p (fun u => c * y u) a.2 = c * longLow F p y a.2 := by
        exact ih _ (hn ▸ F.lower s hs a ha) a.2 rfl
      rw [Meas.expect_congr
        (f := fun (a : ℝ × S) => p.κ * (1 - expFactor p.r a.1) * (c * y s) +
          expFactor p.r a.1 * longLow F p (fun u => c * y u) a.2)
        (g := fun (a : ℝ × S) => p.κ * (1 - expFactor p.r a.1) * (c * y s) +
          expFactor p.r a.1 * (c * longLow F p y a.2))
        (fun a ha => by rw [hnext a ha])]
      rw [show (fun (a : ℝ × S) => p.κ * (1 - expFactor p.r a.1) * (c * y s) +
          expFactor p.r a.1 * (c * longLow F p y a.2)) =
          (fun (a : ℝ × S) => c * (p.κ * (1 - expFactor p.r a.1) * y s +
          expFactor p.r a.1 * longLow F p y a.2)) by
        funext a
        ring]
      simpa [smul_eq_mul] using
        (Meas.expect_smul_fun (F.next s) c
          (fun a => p.κ * (1 - expFactor p.r a.1) * y s +
            expFactor p.r a.1 * longLow F p y a.2))

/-- An evaluation-scaled normalised coefficient gives an evaluation-scaled sum. -/
theorem countedSum_eq_evalScaled [Fintype H] (ξ : ℝ)
    (w : S → H → S → ℝ) (n : S → S → ℝ) (a : S → ℝ) (b : H → S → ℝ)
    (hc : ∀ s h u, normalized w n s h u = a s * b h u)
    (I : H → S → ℝ) (s u : S) :
    countedSum ξ w n I s u = a s * baseSum ξ b I u := by
  rw [countedSum_eq_sum_normalized]
  unfold baseSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [hc]
  ring

/-- Positivity of the underlying sum follows locally from positivity of the
original weights and divisor; no separate positivity hypothesis on `b` is needed. -/
theorem baseSum_pos_of_evalScaled [Fintype H] [Nonempty H] {ξ : ℝ}
    {w : S → H → S → ℝ} {n : S → S → ℝ} {a : S → ℝ} {b : H → S → ℝ}
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u)
    (ha : ∀ s, 0 < a s) (hc : ∀ s h u, normalized w n s h u = a s * b h u)
    (I : H → S → ℝ) (s u : S) : 0 < baseSum ξ b I u := by
  have hb (h : H) : 0 < b h u := by
    apply pos_of_mul_pos_right (a := a s) _ (ha s).le
    rw [← hc s h u]
    exact div_pos (hw s h u) (hn s u)
  exact Finset.sum_pos (fun h _ => mul_pos (hb h) (lowOf_pos _ _)) Finset.univ_nonempty

/-- The present lack acquires exactly the positive scalar `(a s) ^ (η / ξ)`. -/
theorem present_eq_evalScaled [Fintype H] [Nonempty H] {ξ η : ℝ}
    {w : S → H → S → ℝ} {n : S → S → ℝ} {a : S → ℝ} {b : H → S → ℝ}
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u)
    (ha : ∀ s, 0 < a s) (hc : ∀ s h u, normalized w n s h u = a s * b h u)
    (I : H → S → ℝ) (s u : S) :
    present ξ η w n I s u = (a s) ^ (η / ξ) * basePresent ξ η b I u := by
  unfold present basePresent
  rw [countedSum_eq_evalScaled ξ w n a b hc]
  exact Real.mul_rpow (ha s).le (baseSum_pos_of_evalScaled hw hn ha hc I s u).le

/-- Every long-term value acquires only the positive evaluation scalar. -/
theorem lowFrom_eq_evalScaled [Fintype H] [Nonempty H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (a : S → ℝ) (b : H → S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u)
    (ha : ∀ s, 0 < a s) (hc : ∀ s h u, normalized w n s h u = a s * b h u)
    (I : H → S → ℝ) (s u : S) :
    lowFrom F p w n I s u = (a s) ^ (p.η / p.ξ) * baseLow F p b I u := by
  unfold lowFrom baseLow
  rw [show present p.ξ p.η w n I s =
      (fun v => (a s) ^ (p.η / p.ξ) * basePresent p.ξ p.η b I v) by
    funext v
    exact present_eq_evalScaled hw hn ha hc I s v]
  exact longLow_smul F p _ _ u

/-- The underlying evaluation-independent family satisfies the counted-set cut. -/
theorem base_cutSet [Fintype H] (p : LongPar) (b : H → S → ℝ) :
    ∀ (F : Flow S) (I I' : H → S → ℝ) (s : S), ¬ F.edge s →
      baseSum p.ξ b I s = baseSum p.ξ b I' s →
      (∀ u, F.Moves s u → baseLow F p b I u = baseLow F p b I' u) →
      baseLow F p b I s = baseLow F p b I' s := by
  intro F I I' s hs hcount hnext
  unfold baseLow
  rw [longLow_step hs, longLow_step hs]
  refine Meas.expect_congr fun a ha => ?_
  have h1 := hnext a.2 ⟨hs, a.1, ha⟩
  change longLow F p (basePresent p.ξ p.η b I) a.2 =
    longLow F p (basePresent p.ξ p.η b I') a.2 at h1
  have hp : basePresent p.ξ p.η b I s = basePresent p.ξ p.η b I' s :=
    congrArg (fun x : ℝ => x ^ (p.η / p.ξ)) hcount
  rw [h1, hp]

/-- **General positive-divisor theorem.**  If the normalised coefficients are
proportional across evaluations, with a positive proportionality factor depending
only on the evaluation, then both the version's own values suffice and earlier
and later evaluations rank alike.  Unlike `cutOwn_and_sameOrder_of_normalized`,
this does not require the long-term family itself to be evaluation-independent. -/
theorem cutOwn_and_sameOrder_of_evalScaled [Fintype H] [Nonempty H]
    (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (a : S → ℝ) (b : H → S → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hn : ∀ s u, 0 < n s u)
    (ha : ∀ s, 0 < a s) (hc : ∀ s h u, normalized w n s h u = a s * b h u) :
    CutOwn p w n ∧ SameOrder p w n := by
  have hscale (s : S) : 0 < (a s) ^ (p.η / p.ξ) := Real.rpow_pos_of_pos (ha s) _
  constructor
  · unfold CutOwn
    intro F I I' s hs hcount hnext
    have hcount' : baseSum p.ξ b I s = baseSum p.ξ b I' s := by
      apply mul_left_cancel₀ (ha s).ne'
      rw [← countedSum_eq_evalScaled p.ξ w n a b hc,
        ← countedSum_eq_evalScaled p.ξ w n a b hc]
      exact hcount
    have hnext' : ∀ u, F.Moves s u → baseLow F p b I u = baseLow F p b I' u := by
      intro u hu
      have e := hnext u hu
      change lowFrom F p w n I u u = lowFrom F p w n I' u u at e
      rw [lowFrom_eq_evalScaled F p w n a b hw hn ha hc,
        lowFrom_eq_evalScaled F p w n a b hw hn ha hc] at e
      exact mul_left_cancel₀ (hscale u).ne' e
    have e := base_cutSet p b F I I' s hs hcount' hnext'
    change lowFrom F p w n I s s = lowFrom F p w n I' s s
    rw [lowFrom_eq_evalScaled F p w n a b hw hn ha hc,
      lowFrom_eq_evalScaled F p w n a b hw hn ha hc, e]
  · unfold SameOrder
    intro F I s s' _ u v _ _
    rw [lowFrom_eq_evalScaled F p w n a b hw hn ha hc,
      lowFrom_eq_evalScaled F p w n a b hw hn ha hc,
      lowFrom_eq_evalScaled F p w n a b hw hn ha hc,
      lowFrom_eq_evalScaled F p w n a b hw hn ha hc,
      mul_le_mul_iff_right₀ (hscale s), mul_le_mul_iff_right₀ (hscale s')]

/-- **Separated divisors.**  With evaluation-independent raw weights, a divisor
`f s * n₀ u` preserves both axioms.  Taking `n₀ u = d (∑ h, w₀ h u) * g u`
includes a total-weight divisor with an arbitrary positive factor depending only
on the evaluation, only on the situation where the sum is taken, or on both. -/
theorem cutOwn_and_sameOrder_of_separatedDivisor [Fintype H] [Nonempty H]
    (p : LongPar) (w₀ : H → S → ℝ) (n₀ : S → ℝ) (f : S → ℝ)
    (hw₀ : ∀ h u, 0 < w₀ h u) (hn₀ : ∀ u, 0 < n₀ u) (hf : ∀ s, 0 < f s) :
    CutOwn p (fun _ h u => w₀ h u) (fun s u => f s * n₀ u) ∧
      SameOrder p (fun _ h u => w₀ h u) (fun s u => f s * n₀ u) := by
  apply cutOwn_and_sameOrder_of_evalScaled p _ _ (fun s => (f s)⁻¹)
    (fun h u => w₀ h u / n₀ u)
  · intro s h u
    exact hw₀ h u
  · intro s u
    exact mul_pos (hf s) (hn₀ u)
  · intro s
    exact inv_pos.2 (hf s)
  · intro s h u
    unfold normalized
    dsimp
    field_simp [(hf s).ne', (hn₀ u).ne']

/-! ### A separated divisor for which evaluation-independence fails -/

/-- A positive factor depending only on the evaluation. -/
def evalOnlyFactor : Four → ℝ
  | .now => 4
  | _ => 1

/-- A positive separated divisor which really changes with the evaluation. -/
def evalOnlyDivisor : Four → Four → ℝ := fun s _ => evalOnlyFactor s

theorem evalOnlyFactor_pos (s : Four) : 0 < evalOnlyFactor s := by
  cases s <;> norm_num [evalOnlyFactor]

theorem evalOnlyDivisor_pos (s u : Four) : 0 < evalOnlyDivisor s u := by
  exact evalOnlyFactor_pos s

/-- The normalised coefficients are evaluation-scaled, with base coefficient one. -/
theorem normalized_evalOnlyDivisor (s : Four) (h : Unit) (u : Four) :
    normalized unitWeight evalOnlyDivisor s h u = (evalOnlyFactor s)⁻¹ * 1 := by
  cases s <;> cases u <;>
    norm_num [normalized, unitWeight, evalOnlyDivisor, evalOnlyFactor]

/-- **The two axioms hold even though the divisor varies with the evaluation.** -/
theorem cutOwn_and_sameOrder_evalOnlyDivisor :
    CutOwn onePar unitWeight evalOnlyDivisor ∧ SameOrder onePar unitWeight evalOnlyDivisor := by
  apply cutOwn_and_sameOrder_of_evalScaled onePar unitWeight evalOnlyDivisor
    (fun s => (evalOnlyFactor s)⁻¹) (fun _ _ => (1 : ℝ))
  · exact unitWeight_pos_and_evalIndependent.1
  · exact evalOnlyDivisor_pos
  · intro s
    exact inv_pos.2 (evalOnlyFactor_pos s)
  · exact normalized_evalOnlyDivisor

/-- The stronger normalised-coefficient independence condition really fails. -/
theorem not_normalized_evalOnlyDivisor :
    ¬ (∀ s s' u h, normalized unitWeight evalOnlyDivisor s h u =
      normalized unitWeight evalOnlyDivisor s' h u) := by
  intro h
  have e := h .before .now .left ()
  norm_num [normalized, unitWeight, evalOnlyDivisor, evalOnlyFactor] at e

/-- Hence evaluation-scaling is strictly weaker than evaluation-independence:
this example satisfies `CutOwn` and `SameOrder`, but its long-term family is not
independent of the evaluation. -/
theorem not_lowFrom_evalIndependent_evalOnlyDivisor :
    ¬ (∀ (F : Flow Four) (I : Unit → Four → ℝ) (s s' u : Four),
      lowFrom F onePar unitWeight evalOnlyDivisor I s u =
        lowFrom F onePar unitWeight evalOnlyDivisor I s' u) := by
  intro h
  apply not_normalized_evalOnlyDivisor
  exact (lowFrom_evalIndependent_iff_normalized onePar unitWeight evalOnlyDivisor
    unitWeight_pos_and_evalIndependent.1 evalOnlyDivisor_pos).1 h

end SafeAgents.CountedTime.Scaled
