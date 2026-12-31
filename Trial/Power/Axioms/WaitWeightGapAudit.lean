import Trial.Power.Axioms.TwoRates

/-!
# Gap audit: scaling and order-free bounds for `waitWeight`

The merged development has order-dependent convergence lemmas and a bound by a
common dominant rate. This file supplies the exact scaling law, pairwise weak and
strict monotonicity, a scaled max-rate bound, and a single convergence criterion
with no order hypothesis.
-/

namespace SafeAgents.TwoRates.WaitWeightGapAudit

open Finset Filter

/-- Multiplying both rates by `R` multiplies the `K`-th wait weight by `R ^ K`. -/
theorem waitWeight_scale (a g R : ℝ) (K : ℕ) :
    R ^ K * waitWeight a g K = waitWeight (a * R) (g * R) K := by
  simp only [waitWeight, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have htle : t ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hpow : R ^ t * R ^ (K - t) = R ^ K := by
    rw [← pow_add]
    congr 1
    omega
  rw [mul_pow, mul_pow]
  calc
    R ^ K * (g ^ t * a ^ (K - t)) =
        (g ^ t * a ^ (K - t)) * (R ^ t * R ^ (K - t)) := by rw [hpow]; ring
    _ = g ^ t * R ^ t * (a ^ (K - t) * R ^ (K - t)) := by ring

/-- `waitWeight` is jointly monotone in its two rates when the smaller rates are
nonnegative. -/
theorem waitWeight_mono {a b g h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hg : 0 ≤ g) (hgh : g ≤ h) (K : ℕ) :
    waitWeight a g K ≤ waitWeight b h K := by
  simp only [waitWeight]
  apply Finset.sum_le_sum
  intro t ht
  apply mul_le_mul
  · exact pow_le_pow_left₀ hg hgh t
  · exact pow_le_pow_left₀ ha hab (K - t)
  · exact pow_nonneg ha _
  · exact pow_nonneg (hg.trans hgh) _

/-- At a positive index, strictly increasing the first rate strictly increases
the wait weight, even when the second rate also changes weakly. -/
theorem waitWeight_lt_of_a_lt {a b g h : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hg : 0 ≤ g) (hgh : g ≤ h) {K : ℕ} (hK : 0 < K) :
    waitWeight a g K < waitWeight b h K := by
  simp only [waitWeight]
  refine Finset.sum_lt_sum (fun t _ => ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
  · apply mul_le_mul
    · exact pow_le_pow_left₀ hg hgh t
    · exact pow_le_pow_left₀ ha hab.le (K - t)
    · exact pow_nonneg ha _
    · exact pow_nonneg (hg.trans hgh) _
  · simp only [Nat.sub_zero, pow_zero, one_mul]
    exact pow_lt_pow_left₀ hab ha (by omega)

/-- At a positive index, strictly increasing the second rate strictly increases
the wait weight, even when the first rate also changes weakly. -/
theorem waitWeight_lt_of_g_lt {a b g h : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hg : 0 ≤ g) (hgh : g < h) {K : ℕ} (hK : 0 < K) :
    waitWeight a g K < waitWeight b h K := by
  simp only [waitWeight]
  refine Finset.sum_lt_sum (fun t _ => ?_)
    ⟨K, Finset.mem_range.mpr (Nat.lt_succ_self K), ?_⟩
  · apply mul_le_mul
    · exact pow_le_pow_left₀ hg hgh.le t
    · exact pow_le_pow_left₀ ha hab (K - t)
    · exact pow_nonneg ha _
    · exact pow_nonneg (hg.trans hgh.le) _
  · simp only [Nat.sub_self, pow_zero, mul_one]
    exact pow_lt_pow_left₀ hgh hg (by omega)

/-- An explicit bound depending only on the larger rate. In particular, no
ordering between `a` and `g` is needed. -/
theorem waitWeight_R_le_max {a g R : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hR : 0 ≤ R)
    (K : ℕ) :
    R ^ K * waitWeight a g K ≤ ((K : ℝ) + 1) * (max a g * R) ^ K := by
  calc
    R ^ K * waitWeight a g K ≤ R ^ K * waitWeight (max a g) (max a g) K :=
      mul_le_mul_of_nonneg_left
        (waitWeight_mono ha (le_max_left _ _) hg (le_max_right _ _) K)
        (pow_nonneg hR _)
    _ = R ^ K * (((K : ℝ) + 1) * (max a g) ^ K) := by rw [waitWeight_eq_of_eq]
    _ = ((K : ℝ) + 1) * (max a g * R) ^ K := by rw [mul_pow]; ring

/-- **Order-free geometric convergence.** If both rates are nonnegative and
`max a g * R < 1`, then `R ^ K * waitWeight a g K` tends to zero. This combines
the two order-dependent convergence lemmas in `TwoRates.lean`. -/
theorem waitWeight_R_tendsto_zero_of_max_mul_lt_one {a g R : ℝ}
    (ha : 0 ≤ a) (hg : 0 ≤ g) (hR : 0 ≤ R) (hmax : max a g * R < 1) :
    Tendsto (fun K : ℕ => R ^ K * waitWeight a g K) atTop (nhds 0) := by
  have hmax0 : 0 ≤ max a g := ha.trans (le_max_left _ _)
  have h0 : 0 ≤ max a g * R := mul_nonneg hmax0 hR
  have hupper : Tendsto (fun K : ℕ => ((K : ℝ) + 1) * (max a g * R) ^ K)
      atTop (nhds 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one h0 hmax
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one h0 hmax
    have h := h1.add h2
    simpa [add_mul, one_mul] using h
  have hnonneg : ∀ K : ℕ, 0 ≤ R ^ K * waitWeight a g K := by
    intro K
    apply mul_nonneg (pow_nonneg hR _)
    simp only [waitWeight]
    exact Finset.sum_nonneg fun t _ =>
      mul_nonneg (pow_nonneg hg _) (pow_nonneg ha _)
  refine squeeze_zero hnonneg ?_ hupper
  intro K
  exact waitWeight_R_le_max ha hg hR K

end SafeAgents.TwoRates.WaitWeightGapAudit
