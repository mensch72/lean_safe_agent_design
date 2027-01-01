import Trial.Rules.LedgerTwoPersonMetric
import Trial.Rules.LedgerTwoPersonThreeStep

/-!
# The asymptotic constant for the two-person shortfall game

The least constant for horizons at least two is the supremum of the normalized
origin values.  For a bounded real sequence, that supremum is either its limsup
or is attained at a finite index.  Thus an asymptotic analysis and a finite
horizon computation are the only two possible ways to determine the constant.
-/

namespace SafeAgents.Ledger.TwoPersonAsymptotic

open Filter Set
open SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonSmallHorizons
open SafeAgents.Ledger.TwoPersonThreeStep

/-! ## A supremum/limsup alternative for bounded real sequences -/

/-- If a bounded real sequence does not attain its supremum, its supremum is its
limsup.  The finite initial segment is essential: an eventual upper bound below
the supremum would otherwise leave only finitely many possible maximizers. -/
theorem csSup_range_eq_limsup_of_not_exists {a : ℕ → ℝ}
    (ha : BddAbove (range a)) (ha' : BddBelow (range a))
    (hno : ¬ ∃ n, a n = sSup (range a)) :
    sSup (range a) = limsup a atTop := by
  have hlt (n : ℕ) : a n < sSup (range a) := by
    apply lt_of_le_of_ne (le_csSup ha ⟨n, rfl⟩)
    intro heq
    exact hno ⟨n, heq⟩
  apply le_antisymm
  · apply le_limsup_of_le ha.isBoundedUnder_of_range
    intro b hb
    by_contra! hbs
    rw [eventually_atTop] at hb
    obtain ⟨N, hN⟩ := hb
    let s := Finset.range (N + 1)
    have hs : s.Nonempty := Finset.nonempty_range_iff.2 (Nat.succ_ne_zero N)
    let M := max (s.sup' hs a) b
    have hM : M < sSup (range a) := by
      apply max_lt
      · rw [Finset.sup'_lt_iff]
        intro i _
        exact hlt i
      · exact hbs
    have hle : sSup (range a) ≤ M := by
      apply csSup_le (range_nonempty a)
      rintro x ⟨n, rfl⟩
      by_cases hn : n < N + 1
      · exact (Finset.le_sup' a (Finset.mem_range.2 hn)).trans (le_max_left _ _)
      · have hnN : N ≤ n := by omega
        exact (hN n hnN).trans (le_max_right _ _)
    exact (not_lt_of_ge hle) hM
  · apply limsup_le_of_le ha'.isBoundedUnder_of_range.isCoboundedUnder_le
    exact Eventually.of_forall fun n => le_csSup ha ⟨n, rfl⟩

/-- The supremum of a bounded real sequence is either its limsup or a value
attained at one finite index. -/
theorem csSup_range_eq_limsup_or_exists (a : ℕ → ℝ)
    (ha : BddAbove (range a)) (ha' : BddBelow (range a)) :
    sSup (range a) = limsup a atTop ∨ ∃ n, a n = sSup (range a) := by
  by_cases h : ∃ n, a n = sSup (range a)
  · exact Or.inr h
  · exact Or.inl (csSup_range_eq_limsup_of_not_exists ha ha' h)

/-! ## Normalized origin values -/

/-- The origin value at unit gain bound, normalized by `sqrt n`. -/
noncomputable def originRatio (n : ℕ) : ℝ :=
  value 1 n (0, 0) / Real.sqrt n

/-- Index horizons `n = k + 2`, so every index of this sequence is in the
open problem's range `n ≥ 2`. -/
noncomputable def shiftedOriginRatio (k : ℕ) : ℝ :=
  originRatio (k + 2)

/-- A constant works for all gain bounds and all horizons `n ≥ 2`. -/
def IsUniformConstantFromTwo (c : ℝ) : Prop :=
  ∀ (G : ℝ), 0 ≤ G → ∀ n : ℕ, 2 ≤ n →
    value G n (0, 0) ≤ c * G * Real.sqrt n

/-- The supremum of all normalized origin values with `n ≥ 2`. -/
noncomputable def leastConstantFromTwo : ℝ :=
  sSup (range shiftedOriginRatio)

/-- The asymptotic normalized origin value. -/
noncomputable def asymptoticConstantFromTwo : ℝ :=
  limsup shiftedOriginRatio atTop

theorem value_origin_nonneg {G : ℝ} (hG : 0 ≤ G) (n : ℕ) :
    0 ≤ value G n (0, 0) := by
  have h := max_le_value hG n (0, 0)
  simpa using h

theorem originRatio_nonneg (n : ℕ) : 0 ≤ originRatio n := by
  exact div_nonneg (value_origin_nonneg (by norm_num) n) (Real.sqrt_nonneg n)

theorem shiftedOriginRatio_nonneg (k : ℕ) : 0 ≤ shiftedOriginRatio k := by
  exact originRatio_nonneg (k + 2)

theorem originRatio_le_half {n : ℕ} (hn : 0 < n) : originRatio n ≤ 1 / 2 := by
  rw [originRatio, div_le_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))]
  simpa using (value_sqrt_half (G := 1) (by norm_num) n)

theorem shiftedOriginRatio_le_half (k : ℕ) : shiftedOriginRatio k ≤ 1 / 2 := by
  apply originRatio_le_half
  omega

theorem shiftedOriginRatio_bddAbove : BddAbove (range shiftedOriginRatio) := by
  refine ⟨1 / 2, ?_⟩
  rintro x ⟨k, rfl⟩
  exact shiftedOriginRatio_le_half k

theorem shiftedOriginRatio_bddBelow : BddBelow (range shiftedOriginRatio) := by
  refine ⟨0, ?_⟩
  rintro x ⟨k, rfl⟩
  exact shiftedOriginRatio_nonneg k

theorem shiftedOriginRatio_le_leastConstantFromTwo (k : ℕ) :
    shiftedOriginRatio k ≤ leastConstantFromTwo := by
  exact le_csSup shiftedOriginRatio_bddAbove ⟨k, rfl⟩

theorem leastConstantFromTwo_le_of_forall {c : ℝ}
    (h : ∀ k, shiftedOriginRatio k ≤ c) : leastConstantFromTwo ≤ c := by
  apply csSup_le (range_nonempty shiftedOriginRatio)
  rintro x ⟨k, rfl⟩
  exact h k

theorem leastConstantFromTwo_le_half : leastConstantFromTwo ≤ 1 / 2 := by
  exact leastConstantFromTwo_le_of_forall shiftedOriginRatio_le_half

/-- Unit-gain normalized bounds are equivalent to bounds at every gain scale. -/
theorem isUniformConstantFromTwo_iff (c : ℝ) :
    IsUniformConstantFromTwo c ↔ ∀ k, shiftedOriginRatio k ≤ c := by
  constructor
  · intro h k
    have hk := h 1 (by norm_num) (k + 2) (by omega)
    rw [shiftedOriginRatio, originRatio,
      div_le_iff₀ (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < (k + 2 : ℕ)))]
    simpa using hk
  · intro h G hG n hn
    by_cases hG0 : G = 0
    · subst G
      simp [value_zero_gain_origin]
    · have hGpos : 0 < G := lt_of_le_of_ne hG (Ne.symm hG0)
      have hnpos : 0 < n := by omega
      have hratio : originRatio n ≤ c := by
        have hk := h (n - 2)
        rwa [shiftedOriginRatio, Nat.sub_add_cancel hn] at hk
      have hunit : value 1 n (0, 0) ≤ c * Real.sqrt n := by
        rw [originRatio, div_le_iff₀ (Real.sqrt_pos.2 (Nat.cast_pos.2 hnpos))] at hratio
        exact hratio
      have hs := value_scale (G := 1) (c := G) (by norm_num) hGpos n (0, 0)
      simp only [mul_one, scaleState, mul_zero] at hs
      rw [hs]
      calc
        G * value 1 n (0, 0) ≤ G * (c * Real.sqrt n) :=
          mul_le_mul_of_nonneg_left hunit hGpos.le
        _ = c * G * Real.sqrt n := by ring

/-- **Exact characterization of the least `n ≥ 2` constant.** -/
theorem isLeast_uniformConstantFromTwo :
    IsLeast {c : ℝ | IsUniformConstantFromTwo c} leastConstantFromTwo := by
  constructor
  · change IsUniformConstantFromTwo leastConstantFromTwo
    rw [isUniformConstantFromTwo_iff]
    exact shiftedOriginRatio_le_leastConstantFromTwo
  · intro c hc
    apply leastConstantFromTwo_le_of_forall
    exact (isUniformConstantFromTwo_iff c).1 hc

/-- The asymptotic constant never exceeds the finite-horizon supremum. -/
theorem asymptoticConstantFromTwo_le_leastConstantFromTwo :
    asymptoticConstantFromTwo ≤ leastConstantFromTwo := by
  apply limsup_le_of_le
    shiftedOriginRatio_bddBelow.isBoundedUnder_of_range.isCoboundedUnder_le
  exact Eventually.of_forall shiftedOriginRatio_le_leastConstantFromTwo

theorem zero_le_asymptoticConstantFromTwo : 0 ≤ asymptoticConstantFromTwo := by
  exact le_limsup_of_frequently_le
    (Frequently.of_forall shiftedOriginRatio_nonneg)
    shiftedOriginRatio_bddAbove.isBoundedUnder_of_range

theorem asymptoticConstantFromTwo_le_half : asymptoticConstantFromTwo ≤ 1 / 2 := by
  exact asymptoticConstantFromTwo_le_leastConstantFromTwo.trans
    leastConstantFromTwo_le_half

/-- **The least constant is either asymptotic or attained at a finite horizon.**
In the second case the displayed index `k` corresponds to horizon `k + 2`. -/
theorem leastConstantFromTwo_eq_asymptotic_or_exists :
    leastConstantFromTwo = asymptoticConstantFromTwo ∨
      ∃ k, shiftedOriginRatio k = leastConstantFromTwo := by
  exact csSup_range_eq_limsup_or_exists shiftedOriginRatio
    shiftedOriginRatio_bddAbove shiftedOriginRatio_bddBelow

/-- If the finite-horizon supremum is strictly larger than the limsup, some
finite horizon attains the least constant. -/
theorem exists_eq_leastConstantFromTwo_of_asymptotic_lt
    (h : asymptoticConstantFromTwo < leastConstantFromTwo) :
    ∃ k, shiftedOriginRatio k = leastConstantFromTwo := by
  rcases leastConstantFromTwo_eq_asymptotic_or_exists with heq | hex
  · exact (h.ne heq.symm).elim
  · exact hex

/-- In original horizon coordinates, a constant strictly above the limsup is
attained at some explicit horizon `n ≥ 2`. -/
theorem exists_horizon_eq_leastConstantFromTwo_of_asymptotic_lt
    (h : asymptoticConstantFromTwo < leastConstantFromTwo) :
    ∃ n : ℕ, 2 ≤ n ∧ originRatio n = leastConstantFromTwo := by
  obtain ⟨k, hk⟩ := exists_eq_leastConstantFromTwo_of_asymptotic_lt h
  refine ⟨k + 2, by omega, ?_⟩
  simpa only [shiftedOriginRatio] using hk

/-- The horizon-three construction gives an explicit lower endpoint for the
least constant. -/
theorem three_normalized_le_leastConstantFromTwo :
    threeConstant / Real.sqrt 3 ≤ leastConstantFromTwo := by
  have h := value_three_origin_lower (G := 1) (by norm_num)
  have hratio : threeConstant / Real.sqrt 3 ≤ originRatio 3 := by
    rw [originRatio]
    norm_num only [Nat.cast_ofNat]
    rw [div_le_div_iff_of_pos_right (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3))]
    simpa using h
  have hle : originRatio 3 ≤ leastConstantFromTwo := by
    have hk := shiftedOriginRatio_le_leastConstantFromTwo 1
    simpa [shiftedOriginRatio] using hk
  exact hratio.trans hle

/-- The currently proved interval for the exact least constant. -/
theorem leastConstantFromTwo_bounds :
    threeConstant / Real.sqrt 3 ≤ leastConstantFromTwo ∧
      leastConstantFromTwo ≤ 1 / 2 :=
  ⟨three_normalized_le_leastConstantFromTwo, leastConstantFromTwo_le_half⟩

/-! ## Why a naive block lower bound cannot be used -/

/-- Origin values are **not** superadditive under horizon concatenation.
Already `V₂ < V₁ + V₁`, so a proof of a positive asymptotic lower bound cannot
simply concatenate independently optimal finite-horizon strategies. -/
theorem not_origin_superadditive :
    ¬ ∀ m n : ℕ, value 1 m (0, 0) + value 1 n (0, 0) ≤
      value 1 (m + n) (0, 0) := by
  intro h
  have h11 := h 1 1
  norm_num only [Nat.reduceAdd] at h11
  rw [value_two_origin_pos (by norm_num), value_one_origin (by norm_num)] at h11
  have hs : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    norm_num
  norm_num at h11
  nlinarith

end SafeAgents.Ledger.TwoPersonAsymptotic
