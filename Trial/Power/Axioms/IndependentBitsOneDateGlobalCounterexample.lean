import Trial.Power.Axioms.IndependentBitsOneDateNonlocal

/-!
# A global one-date counterexample for independent bits at exponent two

The adjacent-stay example at `θ = 2` is also a counterexample to the global
one-date reduction for the actual infinite loss.  Two bits are released in each
of stays zero and one.  Every plan releasing all four bits on one date has
strictly larger `bitsLoss`.
-/

namespace SafeAgents.TwoRates.IndependentBitsOneDateGlobalCounterexample

open Finset SafeAgents.TwoRates
open SafeAgents.TwoRates.IndependentBitsOneDateNonlocal

/-- Releases of `x` at stay zero and `y` at stay one. -/
noncomputable def firstTwo (x y : ℝ) : ℕ → ℝ :=
  fun t => oneDate x 0 t + oneDate y 1 t

lemma isBitsPlan_firstTwo {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IsBitsPlan (x + y) (firstTwo x y) := by
  unfold firstTwo
  exact isBitsPlan_add (isBitsPlan_oneDate hx 0) (isBitsPlan_oneDate hy 1)

lemma zeroAfter_firstTwo (x y : ℝ) : ZeroAfter (firstTwo x y) 2 := by
  intro t ht
  have h0 : t ≠ 0 := by omega
  have h1 : t ≠ 1 := by omega
  simp [firstTwo, oneDate, h0, h1]

@[simp] lemma firstTwo_zero (x y : ℝ) : firstTwo x y 0 = x := by
  norm_num [firstTwo, oneDate]

@[simp] lemma firstTwo_one (x y : ℝ) : firstTwo x y 1 = y := by
  norm_num [firstTwo, oneDate]

lemma zeroAfter_oneDate (B : ℝ) (T : ℕ) : ZeroAfter (oneDate B T) (T + 1) := by
  intro t ht
  have h : t ≠ T := by omega
  simp [oneDate, h]

@[simp] lemma oneDate_self (B : ℝ) (T : ℕ) : oneDate B T T = B := by
  simp [oneDate]

@[simp] lemma oneDate_eq_zero_of_ne {B : ℝ} {T t : ℕ} (h : t ≠ T) :
    oneDate B T t = 0 := by
  simp [oneDate, h]

/-- Delaying a one-date release cannot increase the bits used before any stay. -/
lemma usedBits_oneDate_antitone {B : ℝ} (hB : 0 ≤ B) {T U : ℕ} (hTU : T ≤ U) (s : ℕ) :
    usedBits (oneDate B U) s ≤ usedBits (oneDate B T) s := by
  rw [usedBits_oneDate, usedBits_oneDate]
  by_cases hU : U < s
  · have hT : T < s := hTU.trans_lt hU
    simp [hU, hT]
  · by_cases hT : T < s
    · simp [hU, hT, hB]
    · simp [hU, hT]

/-- At stay zero, the count is monotone in the whole used-bits history. -/
lemma bitsCount_zero_le_of_usedBits_le {a B C : ℝ} {b c : ℕ → ℝ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hb : IsBitsPlan B b) (hc : IsBitsPlan C c)
    (h : ∀ s, usedBits b s ≤ usedBits c s) :
    bitsCount a b 0 ≤ bitsCount a c 0 := by
  unfold bitsCount
  apply Summable.tsum_le_tsum
  · intro s
    simp only [zero_add, usedBits_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one_le_two (h s)) (pow_nonneg ha0 s)
  · exact summable_bitsCount ha0 ha1 hb 0
  · exact summable_bitsCount ha0 ha1 hc 0

/-- The count just after a one-date release is the no-bits baseline. -/
lemma bitsCount_oneDate_after {a B : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (T : ℕ) :
    bitsCount a (oneDate B T) (T + 1) = (1 - a)⁻¹ :=
  bitsCount_eq_baseline_of_zeroAfter ha0 ha1 (zeroAfter_oneDate B T) (le_refl _)

/-- The count in the stay of a one-date release. -/
lemma bitsCount_oneDate_release {a B : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hB : 0 ≤ B) (T : ℕ) :
    bitsCount a (oneDate B T) T = 1 + a * (2 : ℝ) ^ B * (1 - a)⁻¹ := by
  have h := bitsCount_eq ha0 ha1 (isBitsPlan_oneDate hB T) T
  rw [oneDate_self, bitsCount_oneDate_after ha0 ha1] at h
  exact h

/-- The four-bit plan releasing two bits in each of the first two stays. -/
noncomputable def splitPlan : ℕ → ℝ := firstTwo 2 2

@[simp] lemma splitPlan_zero : splitPlan 0 = 2 := by
  simp [splitPlan]

@[simp] lemma splitPlan_one : splitPlan 1 = 2 := by
  simp [splitPlan]

lemma isBitsPlan_splitPlan : IsBitsPlan 4 splitPlan := by
  unfold splitPlan
  have h := isBitsPlan_firstTwo (x := (2 : ℝ)) (y := (2 : ℝ)) (by norm_num) (by norm_num)
  norm_num at h
  exact h

lemma zeroAfter_splitPlan : ZeroAfter splitPlan 2 := by
  exact zeroAfter_firstTwo 2 2

lemma bitsCount_splitPlan_two : bitsCount (1 / 4) splitPlan 2 = 4 / 3 := by
  have h := bitsCount_eq_baseline_of_zeroAfter (a := (1 / 4 : ℝ)) (b := splitPlan)
    (N := 2) (t := 2) (by norm_num) (by norm_num) zeroAfter_splitPlan (le_refl 2)
  norm_num at h ⊢
  exact h

lemma bitsCount_splitPlan_one : bitsCount (1 / 4) splitPlan 1 = 7 / 3 := by
  have h := bitsCount_eq (a := (1 / 4 : ℝ)) (B := (4 : ℝ)) (b := splitPlan)
    (by norm_num) (by norm_num) isBitsPlan_splitPlan 1
  rw [splitPlan_one, bitsCount_splitPlan_two] at h
  norm_num [Real.rpow_natCast] at h ⊢
  exact h

lemma bitsCount_splitPlan_zero : bitsCount (1 / 4) splitPlan 0 = 10 / 3 := by
  have h := bitsCount_eq (a := (1 / 4 : ℝ)) (B := (4 : ℝ)) (b := splitPlan)
    (by norm_num) (by norm_num) isBitsPlan_splitPlan 0
  rw [splitPlan_zero, bitsCount_splitPlan_one] at h
  norm_num [Real.rpow_natCast] at h ⊢
  exact h

lemma bitsCount_oneDate_four_zero : bitsCount (1 / 4) (oneDate 4 0) 0 = 19 / 3 := by
  have h := bitsCount_oneDate_release (a := (1 / 4 : ℝ)) (B := (4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 0
  norm_num [Real.rpow_natCast] at h ⊢
  exact h

lemma bitsCount_oneDate_four_one_one : bitsCount (1 / 4) (oneDate 4 1) 1 = 19 / 3 := by
  have h := bitsCount_oneDate_release (a := (1 / 4 : ℝ)) (B := (4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 1
  norm_num [Real.rpow_natCast] at h ⊢
  exact h

lemma bitsCount_oneDate_four_one_zero : bitsCount (1 / 4) (oneDate 4 1) 0 = 31 / 12 := by
  have h := bitsCount_eq (a := (1 / 4 : ℝ)) (B := (4 : ℝ)) (b := oneDate 4 1)
    (by norm_num) (by norm_num) (isBitsPlan_oneDate (by norm_num) 1) 0
  rw [show oneDate 4 1 0 = 0 by norm_num [oneDate], bitsCount_oneDate_four_one_one] at h
  norm_num [Real.rpow_natCast] at h ⊢
  exact h

lemma bitsCount_oneDate_four_two_two : bitsCount (1 / 4) (oneDate 4 2) 2 = 19 / 3 := by
  have h := bitsCount_oneDate_release (a := (1 / 4 : ℝ)) (B := (4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) 2
  norm_num [Real.rpow_natCast] at h ⊢
  exact h

lemma bitsCount_oneDate_four_two_one : bitsCount (1 / 4) (oneDate 4 2) 1 = 31 / 12 := by
  have h := bitsCount_eq (a := (1 / 4 : ℝ)) (B := (4 : ℝ)) (b := oneDate 4 2)
    (by norm_num) (by norm_num) (isBitsPlan_oneDate (by norm_num) 2) 1
  rw [show oneDate 4 2 1 = 0 by norm_num [oneDate], bitsCount_oneDate_four_two_two] at h
  norm_num [Real.rpow_natCast] at h ⊢
  exact h

lemma bitsCount_oneDate_four_two_zero : bitsCount (1 / 4) (oneDate 4 2) 0 = 79 / 48 := by
  have h := bitsCount_eq (a := (1 / 4 : ℝ)) (B := (4 : ℝ)) (b := oneDate 4 2)
    (by norm_num) (by norm_num) (isBitsPlan_oneDate (by norm_num) 2) 0
  rw [show oneDate 4 2 0 = 0 by norm_num [oneDate], bitsCount_oneDate_four_two_one] at h
  norm_num [Real.rpow_natCast] at h ⊢
  exact h

/-- The exact infinite loss of the split plan. -/
lemma bitsLoss_splitPlan : bitsLoss (1 / 4) (1 / 3) 2 splitPlan = 9603 / 39200 := by
  rw [bitsLoss_eq_prefix_add_tail (a := (1 / 4 : ℝ)) (g := (1 / 3 : ℝ)) (θ := (2 : ℝ))
    (B := (4 : ℝ)) (b := splitPlan) (N := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) isBitsPlan_splitPlan zeroAfter_splitPlan]
  norm_num [Finset.sum_range_succ, bitsCount_splitPlan_zero, bitsCount_splitPlan_one,
    Real.rpow_neg, Real.rpow_natCast]

lemma bitsLoss_oneDate_four_zero :
    bitsLoss (1 / 4) (1 / 3) 2 (oneDate 4 0) = 3537 / 11552 := by
  rw [bitsLoss_eq_prefix_add_tail (a := (1 / 4 : ℝ)) (g := (1 / 3 : ℝ)) (θ := (2 : ℝ))
    (B := (4 : ℝ)) (b := oneDate 4 0) (N := 1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (isBitsPlan_oneDate (by norm_num) 0) (zeroAfter_oneDate 4 0)]
  norm_num [Finset.sum_range_succ, bitsCount_oneDate_four_zero, Real.rpow_neg, Real.rpow_natCast]

lemma bitsLoss_oneDate_four_one :
    bitsLoss (1 / 4) (1 / 3) 2 (oneDate 4 1) = 2796507 / 11101472 := by
  rw [bitsLoss_eq_prefix_add_tail (a := (1 / 4 : ℝ)) (g := (1 / 3 : ℝ)) (θ := (2 : ℝ))
    (B := (4 : ℝ)) (b := oneDate 4 1) (N := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (isBitsPlan_oneDate (by norm_num) 1) (zeroAfter_oneDate 4 1)]
  norm_num [Finset.sum_range_succ, bitsCount_oneDate_four_one_zero,
    bitsCount_oneDate_four_one_one, Real.rpow_neg, Real.rpow_natCast]

/-- Every later one-date plan has larger loss than the split plan.  For `T ≥ 2`,
the stay-zero term alone already gives the required bound. -/
lemma bitsLoss_splitPlan_lt_oneDate (T : ℕ) :
    bitsLoss (1 / 4) (1 / 3) 2 splitPlan < bitsLoss (1 / 4) (1 / 3) 2 (oneDate 4 T) := by
  cases T with
  | zero =>
      rw [bitsLoss_splitPlan, bitsLoss_oneDate_four_zero]
      norm_num
  | succ T =>
      cases T with
      | zero =>
          rw [bitsLoss_splitPlan, bitsLoss_oneDate_four_one]
          norm_num
      | succ T =>
          have hT : 2 ≤ T + 2 := by omega
          have hplan : IsBitsPlan 4 (oneDate 4 (T + 2)) :=
            isBitsPlan_oneDate (by norm_num) _
          have hused : ∀ s, usedBits (oneDate 4 (T + 2)) s ≤ usedBits (oneDate 4 2) s :=
            fun s => usedBits_oneDate_antitone (by norm_num) hT s
          have hcount : bitsCount (1 / 4) (oneDate 4 (T + 2)) 0 ≤ 79 / 48 := by
            calc
              bitsCount (1 / 4) (oneDate 4 (T + 2)) 0 ≤ bitsCount (1 / 4) (oneDate 4 2) 0 :=
                bitsCount_zero_le_of_usedBits_le (by norm_num) (by norm_num) hplan
                  (isBitsPlan_oneDate (by norm_num) 2) hused
              _ = 79 / 48 := bitsCount_oneDate_four_two_zero
          have hVpos : 0 < bitsCount (1 / 4) (oneDate 4 (T + 2)) 0 :=
            one_pos.trans_le (one_le_bitsCount (by norm_num) (by norm_num) hplan 0)
          have hpow : (79 / 48 : ℝ) ^ (-(2 : ℝ)) ≤
              bitsCount (1 / 4) (oneDate 4 (T + 2)) 0 ^ (-(2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hVpos hcount (by norm_num)
          have hterm := term_le_bitsLoss (a := (1 / 4 : ℝ)) (g := (1 / 3 : ℝ))
            (θ := (2 : ℝ)) (B := (4 : ℝ)) (b := oneDate 4 (T + 2))
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hplan 0
          simp only [pow_zero, one_mul] at hterm
          have hlower : (2304 / 6241 : ℝ) ≤ bitsLoss (1 / 4) (1 / 3) 2 (oneDate 4 (T + 2)) := by
            calc
              (2304 / 6241 : ℝ) = (79 / 48 : ℝ) ^ (-(2 : ℝ)) := by
                norm_num [Real.rpow_neg, Real.rpow_natCast]
              _ ≤ bitsCount (1 / 4) (oneDate 4 (T + 2)) 0 ^ (-(2 : ℝ)) := hpow
              _ ≤ bitsLoss (1 / 4) (1 / 3) 2 (oneDate 4 (T + 2)) := hterm
          rw [bitsLoss_splitPlan]
          exact (by norm_num : (9603 / 39200 : ℝ) < 2304 / 6241).trans_le hlower

/-- The global one-date reduction is false at `θ = 2`: this feasible four-bit
plan is strictly better than every plan using all four bits on one date. -/
theorem global_oneDate_counterexample_theta_two :
    IsBitsPlan 4 splitPlan ∧
      ∀ T, bitsLoss (1 / 4) (1 / 3) 2 splitPlan <
        bitsLoss (1 / 4) (1 / 3) 2 (oneDate 4 T) :=
  ⟨isBitsPlan_splitPlan, bitsLoss_splitPlan_lt_oneDate⟩

/-- Negation of the statement that every actual plan has a no-worse one-date plan. -/
theorem not_global_oneDate_reduction_theta_two :
    ¬ ∀ b : ℕ → ℝ, IsBitsPlan 4 b →
      ∃ T, bitsLoss (1 / 4) (1 / 3) 2 (oneDate 4 T) ≤ bitsLoss (1 / 4) (1 / 3) 2 b := by
  intro h
  obtain ⟨T, hT⟩ := h splitPlan isBitsPlan_splitPlan
  exact (not_le_of_gt (bitsLoss_splitPlan_lt_oneDate T)) hT

end SafeAgents.TwoRates.IndependentBitsOneDateGlobalCounterexample
