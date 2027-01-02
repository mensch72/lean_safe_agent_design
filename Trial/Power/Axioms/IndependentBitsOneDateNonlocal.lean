import Trial.Power.Axioms.IndependentBitsOneDate

/-!
# A nonlocal obstruction for the independent-bits one-date question

The adjacent-stay endpoint theorem does not extend verbatim to two arbitrary
stays.  This module gives an exact three-stay witness for the actual infinite
loss, while leaving the global one-date question separate.
-/

namespace SafeAgents.TwoRates.IndependentBitsOneDateNonlocal

open Finset SafeAgents.TwoRates

/-- A plan is zero from `N` onwards. -/
def ZeroAfter (b : ℕ → ℝ) (N : ℕ) : Prop := ∀ t, N ≤ t → b t = 0

/-- Releases of `x` at stay zero and `y` at stay two. -/
noncomputable def twoDate (x y : ℝ) : ℕ → ℝ :=
  fun t => oneDate x 0 t + oneDate y 2 t

lemma usedBits_add (b c : ℕ → ℝ) (t : ℕ) :
    usedBits (fun s => b s + c s) t = usedBits b t + usedBits c t := by
  simp only [usedBits, Finset.sum_add_distrib]

lemma isBitsPlan_add {B C : ℝ} {b c : ℕ → ℝ}
    (hb : IsBitsPlan B b) (hc : IsBitsPlan C c) :
    IsBitsPlan (B + C) (fun t => b t + c t) where
  nonneg t := add_nonneg (hb.nonneg t) (hc.nonneg t)
  used_le t := by
    rw [usedBits_add]
    exact add_le_add (hb.used_le t) (hc.used_le t)

lemma isBitsPlan_twoDate {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IsBitsPlan (x + y) (twoDate x y) := by
  exact isBitsPlan_add (isBitsPlan_oneDate hx 0) (isBitsPlan_oneDate hy 2)

lemma zeroAfter_twoDate (x y : ℝ) : ZeroAfter (twoDate x y) 3 := by
  intro t ht
  have h0 : t ≠ 0 := by omega
  have h2 : t ≠ 2 := by omega
  simp [twoDate, oneDate, h0, h2]

@[simp] lemma twoDate_zero (x y : ℝ) : twoDate x y 0 = x := by
  norm_num [twoDate, oneDate]

@[simp] lemma twoDate_one (x y : ℝ) : twoDate x y 1 = 0 := by
  norm_num [twoDate, oneDate]

@[simp] lemma twoDate_two (x y : ℝ) : twoDate x y 2 = y := by
  norm_num [twoDate, oneDate]

lemma usedBits_eq_of_zeroAfter {b : ℕ → ℝ} {N t : ℕ}
    (h : ZeroAfter b N) (ht : N ≤ t) (s : ℕ) :
    usedBits b (t + s) = usedBits b t := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [show t + (s + 1) = (t + s) + 1 by omega, usedBits_succ, ih]
      have hz : b (t + s) = 0 := h (t + s) (by omega)
      rw [hz, add_zero]

lemma bitsCount_eq_baseline_of_zeroAfter {a : ℝ} {b : ℕ → ℝ} {N t : ℕ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (h : ZeroAfter b N) (ht : N ≤ t) :
    bitsCount a b t = (1 - a)⁻¹ := by
  unfold bitsCount
  simp_rw [usedBits_eq_of_zeroAfter h ht, sub_self, Real.rpow_zero, mul_one]
  exact tsum_geometric_of_lt_one ha0 ha1

lemma bitsCount_twoDate_three {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    bitsCount a (twoDate x y) 3 = (1 - a)⁻¹ :=
  bitsCount_eq_baseline_of_zeroAfter ha0 ha1 (zeroAfter_twoDate x y) (le_refl 3)

lemma bitsCount_twoDate_two {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    bitsCount a (twoDate x y) 2 = 1 + a * (2 : ℝ) ^ y * (1 - a)⁻¹ := by
  rw [bitsCount_eq ha0 ha1 (isBitsPlan_twoDate hx hy) 2]
  rw [twoDate_two, bitsCount_twoDate_three ha0 ha1]

lemma bitsCount_twoDate_one {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    bitsCount a (twoDate x y) 1 =
      1 + a * (1 + a * (2 : ℝ) ^ y * (1 - a)⁻¹) := by
  rw [bitsCount_eq ha0 ha1 (isBitsPlan_twoDate hx hy) 1]
  rw [twoDate_one, bitsCount_twoDate_two ha0 ha1 hx hy]
  norm_num

lemma bitsCount_twoDate_zero {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    bitsCount a (twoDate x y) 0 =
      1 + a * (2 : ℝ) ^ x * (1 + a * (1 + a * (2 : ℝ) ^ y * (1 - a)⁻¹)) := by
  rw [bitsCount_eq ha0 ha1 (isBitsPlan_twoDate hx hy) 0]
  rw [twoDate_zero, bitsCount_twoDate_one ha0 ha1 hx hy]

/-- For a plan with no releases after `N`, the infinite loss is its finite
prefix plus the geometric baseline tail. -/
lemma bitsLoss_eq_prefix_add_tail {a g θ B : ℝ} {b : ℕ → ℝ} {N : ℕ}
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hg0 : 0 ≤ g) (hg1 : g < 1) (hθ : 0 ≤ θ)
    (hplan : IsBitsPlan B b) (hzero : ZeroAfter b N) :
    bitsLoss a g θ b =
      (∑ t ∈ range N, g ^ t * bitsCount a b t ^ (-θ)) +
        (g ^ N * (1 - g)⁻¹) * ((1 - a)⁻¹) ^ (-θ) := by
  have hs := summable_bitsLoss ha0 ha1 hg0 hg1 hθ hplan
  have hcount (t : ℕ) : bitsCount a b (t + N) = (1 - a)⁻¹ :=
    bitsCount_eq_baseline_of_zeroAfter ha0 ha1 hzero (by omega)
  rw [bitsLoss, ← hs.sum_add_tsum_nat_add N]
  congr 1
  calc
    (∑' t, g ^ (t + N) * bitsCount a b (t + N) ^ (-θ)) =
        ∑' t, g ^ (t + N) * ((1 - a)⁻¹) ^ (-θ) := by simp_rw [hcount]
    _ = ∑' t, g ^ t * (g ^ N * ((1 - a)⁻¹) ^ (-θ)) := by
      apply tsum_congr
      intro t
      rw [pow_add]
      ring
    _ = (∑' t, g ^ t) * (g ^ N * ((1 - a)⁻¹) ^ (-θ)) := tsum_mul_right
    _ = (g ^ N * (1 - g)⁻¹) * ((1 - a)⁻¹) ^ (-θ) := by
      rw [tsum_geometric_of_lt_one hg0 hg1]
      ring

lemma bitsLoss_twoDate_three {a g x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hg0 : 0 ≤ g) (hg1 : g < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    bitsLoss a g 1 (twoDate x y) =
      (bitsCount a (twoDate x y) 0)⁻¹ +
        g * (bitsCount a (twoDate x y) 1)⁻¹ +
        g ^ 2 * (bitsCount a (twoDate x y) 2)⁻¹ +
        (g ^ 3 * (1 - g)⁻¹) * ((1 - a)⁻¹)⁻¹ := by
  rw [bitsLoss_eq_prefix_add_tail ha0 ha1 hg0 hg1 (by norm_num : (0 : ℝ) ≤ 1)
    (isBitsPlan_twoDate hx hy) (zeroAfter_twoDate x y)]
  norm_num [Finset.sum_range_succ, Real.rpow_neg_one]

lemma bitsLoss_twoDate_five_one :
    bitsLoss (1 / 5) (1 / 2) 1 (twoDate 5 1) = 78019 / 90870 := by
  rw [bitsLoss_twoDate_three (a := (1 / 5 : ℝ)) (g := (1 / 2 : ℝ))
    (x := (5 : ℝ)) (y := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [bitsCount_twoDate_zero (a := (1 / 5 : ℝ)) (x := (5 : ℝ)) (y := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [bitsCount_twoDate_one (a := (1 / 5 : ℝ)) (x := (5 : ℝ)) (y := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [bitsCount_twoDate_two (a := (1 / 5 : ℝ)) (x := (5 : ℝ)) (y := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Real.rpow_natCast, Real.rpow_neg_one]

lemma bitsLoss_twoDate_six_zero :
    bitsLoss (1 / 5) (1 / 2) 1 (twoDate 6 0) = 73 / 85 := by
  rw [bitsLoss_twoDate_three (a := (1 / 5 : ℝ)) (g := (1 / 2 : ℝ))
    (x := (6 : ℝ)) (y := (0 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [bitsCount_twoDate_zero (a := (1 / 5 : ℝ)) (x := (6 : ℝ)) (y := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [bitsCount_twoDate_one (a := (1 / 5 : ℝ)) (x := (6 : ℝ)) (y := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [bitsCount_twoDate_two (a := (1 / 5 : ℝ)) (x := (6 : ℝ)) (y := (0 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Real.rpow_natCast, Real.rpow_neg_one]

lemma bitsLoss_twoDate_zero_six :
    bitsLoss (1 / 5) (1 / 2) 1 (twoDate 0 6) = 37804 / 43945 := by
  rw [bitsLoss_twoDate_three (a := (1 / 5 : ℝ)) (g := (1 / 2 : ℝ))
    (x := (0 : ℝ)) (y := (6 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)]
  rw [bitsCount_twoDate_zero (a := (1 / 5 : ℝ)) (x := (0 : ℝ)) (y := (6 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [bitsCount_twoDate_one (a := (1 / 5 : ℝ)) (x := (0 : ℝ)) (y := (6 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  rw [bitsCount_twoDate_two (a := (1 / 5 : ℝ)) (x := (0 : ℝ)) (y := (6 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [Real.rpow_natCast, Real.rpow_neg_one]

/-- Moving the six bits between stays zero and two does not always have an
endpoint no worse than the split `(5,0,1)`.  This is a counterexample to the
nonlocal strengthening of the adjacent-stay lemma, not to the global
one-date conjecture. -/
theorem nonlocal_endpoint_counterexample :
    bitsLoss (1 / 5) (1 / 2) 1 (twoDate 5 1) <
      bitsLoss (1 / 5) (1 / 2) 1 (twoDate 6 0) ∧
    bitsLoss (1 / 5) (1 / 2) 1 (twoDate 5 1) <
      bitsLoss (1 / 5) (1 / 2) 1 (twoDate 0 6) := by
  rw [bitsLoss_twoDate_five_one, bitsLoss_twoDate_six_zero, bitsLoss_twoDate_zero_six]
  norm_num

end SafeAgents.TwoRates.IndependentBitsOneDateNonlocal
