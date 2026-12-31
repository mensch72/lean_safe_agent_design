import Trial.Power.BirthsCountedDivisorClassification

/-!
# Varying divisors with general effective weights

The over-time scaling argument needs no evaluation-independence of the raw
weights: it applies whenever the *normalized* coefficients are evaluation
scaled.  For separated and total-weight divisors, a useful raw-weight
condition ensuring this is evaluation-proportionality.  Without some such
condition, even divisor one can fail both axioms; the fork example can be
transferred by changing only the weights, since the axioms read the normalized
coefficients.
-/

namespace SafeAgents.CountedTime.GeneralWeight

open WholeLow Births Relation
open SafeAgents.CountedTime.DivisorClassification

variable {S H : Type}

/-- Positive weights which differ between evaluations only by a positive
scalar.  The common factor `w₀` may still depend on the player and on the
situation where the sum is taken. -/
def EvalProportional (w : S → H → S → ℝ) : Prop :=
  ∃ a : S → ℝ, ∃ w₀ : H → S → ℝ,
    (∀ s, 0 < a s) ∧ (∀ h u, 0 < w₀ h u) ∧
      ∀ s h u, w s h u = a s * w₀ h u

/-- Positive evaluation-independent weights are evaluation-proportional. -/
theorem evalProportional_of_evalIndependent [Nonempty S]
    (w : S → H → S → ℝ) (hwpos : ∀ s h u, 0 < w s h u)
    (hw : EvalIndependent w) : EvalProportional w := by
  classical
  let s₀ : S := Classical.arbitrary S
  refine ⟨fun _ => 1, fun h u => w s₀ h u, fun _ => one_pos, ?_, ?_⟩
  · intro h u
    exact hwpos s₀ h u
  · intro s h u
    simp only [one_mul]
    exact hw s s₀ u h

/-- **Separated divisors for general evaluation-proportional weights.**
This removes the evaluation-independence hypothesis from the separated
 divisor theorem: an evaluation-only factor in the raw weights is absorbed
into the positive evaluation scale of the normalized coefficients. -/
theorem cutOwn_and_sameOrder_of_separated_evalProportional
    [Fintype H] [Nonempty H]
    (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (hw : EvalProportional w) (hn : SeparatedDivisor n) :
    CutOwn p w n ∧ SameOrder p w n := by
  obtain ⟨a, w₀, ha, hw₀, hwa⟩ := hw
  obtain ⟨c, d, hc, hd, hcd⟩ := hn
  apply Scaled.cutOwn_and_sameOrder_of_evalScaled p w n
    (fun s => a s / c s) (fun h u => w₀ h u / d u)
  · intro s h u
    rw [hwa]
    exact mul_pos (ha s) (hw₀ h u)
  · intro s u
    rw [hcd]
    exact mul_pos (hc s) (hd u)
  · intro s
    exact div_pos (ha s) (hc s)
  · intro s h u
    unfold normalized
    rw [hwa, hcd]
    field_simp [(hc s).ne', (hd u).ne']

/-- **Power-of-total-weight divisors for general evaluation-proportional
weights.**  If `w s h u = a s * w₀ h u`, the total weight is `a s * W₀ u`.
Consequently the normalized coefficients have evaluation scale
`a s / (a s)^θ` and common base `w₀ h u / (W₀ u)^θ`. -/
theorem cutOwn_and_sameOrder_totalWeight_rpow_evalProportional
    [Fintype H] [Nonempty H]
    (p : LongPar) (w : S → H → S → ℝ) (θ : ℝ)
    (hw : EvalProportional w) :
    CutOwn p w (fun s u => (∑ h, w s h u) ^ θ) ∧
      SameOrder p w (fun s u => (∑ h, w s h u) ^ θ) := by
  obtain ⟨a, w₀, ha, hw₀, hwa⟩ := hw
  let W₀ : S → ℝ := fun u => ∑ h, w₀ h u
  have hW₀ (u : S) : 0 < W₀ u := by
    exact Finset.sum_pos (fun h _ => hw₀ h u) Finset.univ_nonempty
  have hsum (s u : S) : (∑ h, w s h u) = a s * W₀ u := by
    simp_rw [hwa]
    dsimp [W₀]
    rw [Finset.mul_sum]
  apply Scaled.cutOwn_and_sameOrder_of_evalScaled p w _
    (fun s => a s / (a s) ^ θ) (fun h u => w₀ h u / (W₀ u) ^ θ)
  · intro s h u
    rw [hwa]
    exact mul_pos (ha s) (hw₀ h u)
  · intro s u
    rw [hsum]
    exact Real.rpow_pos_of_pos (mul_pos (ha s) (hW₀ u)) θ
  · intro s
    exact div_pos (ha s) (Real.rpow_pos_of_pos (ha s) θ)
  · intro s h u
    unfold normalized
    dsimp only
    rw [hwa, hsum, Real.mul_rpow (ha s).le (hW₀ u).le]
    have haθ : (a s) ^ θ ≠ 0 := (Real.rpow_pos_of_pos (ha s) θ).ne'
    have hWθ : (W₀ u) ^ θ ≠ 0 := (Real.rpow_pos_of_pos (hW₀ u) θ).ne'
    field_simp [haθ, hWθ]

/-! ### Normalized coefficients determine both axioms -/

/-- Equal normalized coefficients give equal counted sums, even when the raw
weights and divisors are different. -/
theorem countedSum_congr_normalized [Fintype H] {ξ : ℝ}
    {w w' : S → H → S → ℝ} {n n' : S → S → ℝ}
    (h : ∀ s i u, normalized w n s i u = normalized w' n' s i u)
    (I : H → S → ℝ) (s u : S) :
    countedSum ξ w n I s u = countedSum ξ w' n' I s u := by
  rw [countedSum_eq_sum_normalized, countedSum_eq_sum_normalized]
  apply Finset.sum_congr rfl
  intro i _
  rw [h]

/-- Equal normalized coefficients give equal present lacks. -/
theorem present_congr_normalized [Fintype H] {ξ η : ℝ}
    {w w' : S → H → S → ℝ} {n n' : S → S → ℝ}
    (h : ∀ s i u, normalized w n s i u = normalized w' n' s i u)
    (I : H → S → ℝ) (s u : S) :
    present ξ η w n I s u = present ξ η w' n' I s u := by
  unfold present
  rw [countedSum_congr_normalized h]

/-- Equal normalized coefficients give equal long-term families. -/
theorem lowFrom_congr_normalized [Fintype H] (p : LongPar)
    {w w' : S → H → S → ℝ} {n n' : S → S → ℝ}
    (h : ∀ s i u, normalized w n s i u = normalized w' n' s i u)
    (F : Flow S) (I : H → S → ℝ) (s u : S) :
    lowFrom F p w n I s u = lowFrom F p w' n' I s u := by
  have hp : present p.ξ p.η w n I s = present p.ξ p.η w' n' I s := by
    funext v
    exact present_congr_normalized h I s v
  unfold lowFrom
  rw [hp]

/-- Equal normalized coefficients give equal own-situation values. -/
theorem lowAt_congr_normalized [Fintype H] (p : LongPar)
    {w w' : S → H → S → ℝ} {n n' : S → S → ℝ}
    (h : ∀ s i u, normalized w n s i u = normalized w' n' s i u)
    (F : Flow S) (I : H → S → ℝ) (s : S) :
    lowAt F p w n I s = lowAt F p w' n' I s := by
  exact lowFrom_congr_normalized p h F I s s

/-- `CutOwn` depends on the raw weights and divisor only through their
normalized coefficients. -/
theorem cutOwn_congr_normalized [Fintype H] (p : LongPar)
    {w w' : S → H → S → ℝ} {n n' : S → S → ℝ}
    (h : ∀ s i u, normalized w n s i u = normalized w' n' s i u) :
    CutOwn p w n ↔ CutOwn p w' n' := by
  simp only [CutOwn, countedSum_congr_normalized h, lowAt_congr_normalized p h]

/-- `SameOrder` depends on the raw weights and divisor only through their
normalized coefficients. -/
theorem sameOrder_congr_normalized [Fintype H] (p : LongPar)
    {w w' : S → H → S → ℝ} {n n' : S → S → ℝ}
    (h : ∀ s i u, normalized w n s i u = normalized w' n' s i u) :
    SameOrder p w n ↔ SameOrder p w' n' := by
  simp only [SameOrder, lowFrom_congr_normalized p h]

/-! ### Divisor one can fail for general positive weights -/

/-- The constant-one divisor. -/
def oneDivisor : Four → Four → ℝ := fun _ _ => 1

/-- Positive general weights whose normalized coefficients with divisor one
are exactly those of `unitWeight` with `forkDivisor`. -/
noncomputable def forkWeight : Four → Unit → Four → ℝ :=
  fun s _ u => 1 / forkDivisor s u

/-- The transferred weights are positive. -/
theorem forkWeight_pos (s : Four) (h : Unit) (u : Four) :
    0 < forkWeight s h u := by
  exact one_div_pos.2 (forkDivisor_pos s u)

/-- The normalized-coefficient identity used to transfer the fork example. -/
theorem normalized_forkWeight_oneDivisor (s : Four) (h : Unit) (u : Four) :
    normalized forkWeight oneDivisor s h u =
      normalized unitWeight forkDivisor s h u := by
  simp [normalized, forkWeight, oneDivisor, unitWeight]

/-- **Evaluation-independence cannot be dropped from the separated-divisor
theorem, even for divisor one:** these positive general weights fail `CutOwn`. -/
theorem not_cutOwn_forkWeight_oneDivisor :
    ¬ CutOwn onePar forkWeight oneDivisor := by
  intro hcut
  apply not_cutOwn_forkDivisor
  exact (cutOwn_congr_normalized onePar normalized_forkWeight_oneDivisor).1 hcut

/-- The same general weights with divisor one also fail `SameOrder`. -/
theorem not_sameOrder_forkWeight_oneDivisor :
    ¬ SameOrder onePar forkWeight oneDivisor := by
  intro horder
  apply not_sameOrder_forkDivisor
  exact (sameOrder_congr_normalized onePar normalized_forkWeight_oneDivisor).1 horder

/-- Divisor one is separated, so the preceding two theorems are a direct
counterexample to the separated-divisor theorem without a raw-weight factor
condition. -/
theorem oneDivisor_separated : SeparatedDivisor oneDivisor := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => one_pos, fun _ => one_pos, ?_⟩
  intro s u
  simp [oneDivisor]

/-- Raw weights with a genuine evaluation-only factor. -/
def evalScaledUnitWeight : Four → Unit → Four → ℝ :=
  fun s _ _ => Scaled.evalOnlyFactor s

/-- **The positive generalization is strict.**  These weights are positive and
evaluation-proportional but not evaluation-independent; divisor one is
separated, and both axioms nevertheless hold. -/
theorem evalScaledUnitWeight_generalization :
    EvalProportional evalScaledUnitWeight ∧
    ¬ EvalIndependent evalScaledUnitWeight ∧
    CutOwn onePar evalScaledUnitWeight oneDivisor ∧
    SameOrder onePar evalScaledUnitWeight oneDivisor := by
  have hprop : EvalProportional evalScaledUnitWeight := by
    refine ⟨Scaled.evalOnlyFactor, fun _ _ => 1,
      Scaled.evalOnlyFactor_pos, fun _ _ => one_pos, ?_⟩
    intro s h u
    simp [evalScaledUnitWeight]
  have hnot : ¬ EvalIndependent evalScaledUnitWeight := by
    intro hw
    have e := hw .before .now .left ()
    norm_num [evalScaledUnitWeight, Scaled.evalOnlyFactor] at e
  have hax := cutOwn_and_sameOrder_of_separated_evalProportional
    onePar evalScaledUnitWeight oneDivisor hprop oneDivisor_separated
  exact ⟨hprop, hnot, hax.1, hax.2⟩

/-- The transferred weights are genuinely not evaluation-proportional.  The
four entries at rows `before`, `now` and columns `left`, `right` obstruct a
rank-one factorization. -/
theorem forkWeight_not_evalProportional : ¬ EvalProportional forkWeight := by
  rintro ⟨a, w₀, ha, hw₀, hwa⟩
  have hbl := hwa .before () .left
  have hbr := hwa .before () .right
  have hnl := hwa .now () .left
  have hnr := hwa .now () .right
  norm_num [forkWeight, forkDivisor] at hbl hbr hnl hnr
  have hcolumns : w₀ () .left = w₀ () .right := by
    apply mul_left_cancel₀ (ha .before).ne'
    exact hbl.symm.trans hbr
  have hfalse : (1 / 4 : ℝ) = 1 := by
    calc
      1 / 4 = a .now * w₀ () .left := hnl
      _ = a .now * w₀ () .right := by rw [hcolumns]
      _ = 1 := hnr.symm
  norm_num at hfalse

/-- In particular, the transferred weights are not evaluation-independent. -/
theorem forkWeight_not_evalIndependent : ¬ EvalIndependent forkWeight := by
  intro hw
  have e := hw .before .now .left ()
  norm_num [forkWeight, forkDivisor] at e

/-- **The total-weight theorem also needs a raw-weight hypothesis.**  Take the
constant positive function `d = 1`.  Its total-weight divisor is definitionally
one, yet these positive general weights fail both axioms. -/
theorem totalWeightDivisor_generalWeight_counterexample :
    (∀ s h u, 0 < forkWeight s h u) ∧
    (∀ s u, 0 < (fun _ : ℝ => (1 : ℝ)) (∑ h, forkWeight s h u)) ∧
    ¬ CutOwn onePar forkWeight
      (fun s u => (fun _ : ℝ => (1 : ℝ)) (∑ h, forkWeight s h u)) ∧
    ¬ SameOrder onePar forkWeight
      (fun s u => (fun _ : ℝ => (1 : ℝ)) (∑ h, forkWeight s h u)) := by
  refine ⟨forkWeight_pos, ?_, ?_, ?_⟩
  · intros
    norm_num
  · change ¬ CutOwn onePar forkWeight oneDivisor
    exact not_cutOwn_forkWeight_oneDivisor
  · change ¬ SameOrder onePar forkWeight oneDivisor
    exact not_sameOrder_forkWeight_oneDivisor

/-- The diagonal example's `SameOrder` theorem also does not extend to
arbitrary general weights.  Off-diagonal invariance itself remains valid, so
failure for divisor one transfers to `diagonalDivisor`. -/
theorem not_sameOrder_diagonalDivisor_forkWeight :
    ¬ SameOrder onePar forkWeight diagonalDivisor := by
  intro horder
  apply not_sameOrder_forkWeight_oneDivisor
  have hn : OffDiagonalEq oneDivisor diagonalDivisor := by
    intro s u hsu
    exact offDiagonal_unit_diagonalDivisor s u hsu
  exact (sameOrder_offDiagonal_iff onePar forkWeight oneDivisor diagonalDivisor hn).2 horder

end SafeAgents.CountedTime.GeneralWeight
