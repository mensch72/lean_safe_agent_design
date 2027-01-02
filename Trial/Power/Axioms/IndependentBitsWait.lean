import Trial.Power.Axioms.TwoRatesIndependentBits
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Independent bits: every least-loss plan holds most of them back

A resource opens `B` independent bits of the state, and the robot decides when people may use them
(`notes/two-rates.md`, end of Section 4). If `b t` bits are used in the stay `t`, they can be
combined with everything else, so the person's count is `V t = 1 + a 2^(b t) V (t + 1)`. Here
`a = γ_h^ζ` (per stay) is the person's own discount. The robot's loss is the sum of `g^t V_t^(−θ)`
with `g = γ_r` and `θ = η/ζ`.

* **`usedBits_le_of_best`**: take any plan whose loss is at most the loss of each plan that uses all
  bits on one date. Before the stay `t` it uses at most
  `(ln (1/a) + ln (1/g)/θ) t/ln 2 + c` bits, and `c` does not depend on `B`.
* `usedBits_le_of_best_rates`: the same in the rates of the note. Before the time `τ` at most
  `(ζ ω_H + ω_r ζ/η) τ/ln 2 + c` bits are used.
* `exists_leastLoss`: for each `B` there is a plan with the least loss of all plans. It may use the
  bits in portions.
* **`leastLoss_holds_back`**: for each stay `K` and each share `ε > 0`, if there are enough bits,
  then every least-loss plan uses at most the share `ε` of them before the stay `K`. So no choice
  of the two rates bounds the wait (Axiom B of the note fails), also if the bits may be used in
  portions.

**The proof.** Let `Λ` be minus the logarithm of the loss. Each term of the loss is at most the
whole loss, so `ln V_t ≥ (Λ − t ln (1/g))/θ`. From `2^(b t) = (V t − 1)/(a V (t + 1))` the bits
that are left at the stay `t` are, times `ln 2`, at least `ln V_t` plus `ln (1/a)` for each stay
until the time `Λ/ln (1/g)`, minus a constant (`log_two_mul_usedBits_le`). And the best plan with
one date has a loss so small that `Λ` is at least `B ln 2/(1/θ + ln a/ln g)` minus a constant
(`bitsLoss_oneDate_le`).
-/

namespace SafeAgents.TwoRates

open Finset

/-- **The bits that are used before a stay.**

* `b`: how many bits are used in each stay
* `t`: the stay -/
noncomputable def usedBits (b : ℕ → ℝ) (t : ℕ) : ℝ := ∑ s ∈ range t, b s

/-- **The plans for a number of bits.** No stay uses a negative number of bits, and at most `B` bits
are used in all.

* `B`: how many bits the resource opens
* `b`: how many bits are used in each stay -/
structure IsBitsPlan (B : ℝ) (b : ℕ → ℝ) : Prop where
  /-- no stay uses a negative number of bits -/
  nonneg : ∀ t, 0 ≤ b t
  /-- at most `B` bits are used before each stay -/
  used_le : ∀ t, usedBits b t ≤ B

/-- **All bits on one date.**

* `B`: how many bits the resource opens
* `T`: the stay in which all of them are used -/
noncomputable def oneDate (B : ℝ) (T : ℕ) : ℕ → ℝ := fun t => if t = T then B else 0

/-- **The person's count if independent bits are used.** What may be used in a stay can be combined
with everything that comes later: the sum over all `s` of `a^s` times two to the number of bits that
are used in the next `s` stays.

* `a`: the person's own discount for one stay
* `b`: how many bits are used in each stay
* `t`: the stay at whose start the count is taken -/
noncomputable def bitsCount (a : ℝ) (b : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑' s, a ^ s * (2 : ℝ) ^ (usedBits b (t + s) - usedBits b t)

/-- **The robot's loss**, the sum over all stays of `g^t V_t^(−θ)`.

* `a`: the person's own discount for one stay
* `g`: the robot's discount for one stay
* `θ`: the exponent, `η/ζ` in the note
* `b`: how many bits are used in each stay -/
noncomputable def bitsLoss (a g θ : ℝ) (b : ℕ → ℝ) : ℝ :=
  ∑' t, g ^ t * bitsCount a b t ^ (-θ)

/-- One more stay adds its bits.

* `b`: how many bits are used in each stay
* `t`: a stay -/
theorem usedBits_succ (b : ℕ → ℝ) (t : ℕ) : usedBits b (t + 1) = usedBits b t + b t :=
  sum_range_succ b t

/-- Before the first stay nothing is used.

* `b`: how many bits are used in each stay -/
@[simp] theorem usedBits_zero (b : ℕ → ℝ) : usedBits b 0 = 0 := sum_range_zero b

variable {a g θ B : ℝ} {b : ℕ → ℝ}

/-- The number of used bits never falls.

* `B`, `b`: the number of bits and the plan (implicit)
* `h`: `b` is a plan for `B` bits -/
theorem IsBitsPlan.mono (h : IsBitsPlan B b) : Monotone (usedBits b) :=
  monotone_nat_of_le_succ fun t => by
    rw [usedBits_succ]
    exact le_add_of_nonneg_right (h.nonneg t)

/-- Never a negative number of bits is used.

* `B`, `b`: the number of bits and the plan (implicit)
* `h`: `b` is a plan for `B` bits
* `t`: a stay -/
theorem IsBitsPlan.used_nonneg (h : IsBitsPlan B b) (t : ℕ) : 0 ≤ usedBits b t :=
  (usedBits_zero b).ge.trans (h.mono (Nat.zero_le t))

/-- The bits used before a stay if all are used on one date.

* `B`: the number of bits
* `T`: the date
* `t`: the stay

All of them if the stay comes after the date, otherwise none. -/
theorem usedBits_oneDate (B : ℝ) (T t : ℕ) :
    usedBits (oneDate B T) t = if T < t then B else 0 := by
  unfold usedBits oneDate
  rw [sum_ite_eq' (range t) T fun _ => B]
  simp only [mem_range]

/-- All bits on one date are a plan.

* `B`: the number of bits (implicit)
* `hB`: it is not negative
* `T`: the date -/
theorem isBitsPlan_oneDate (hB : 0 ≤ B) (T : ℕ) : IsBitsPlan B (oneDate B T) where
  nonneg t := by
    unfold oneDate
    split_ifs <;> first | exact hB | exact le_rfl
  used_le t := by
    rw [usedBits_oneDate]
    split_ifs <;> first | exact hB | exact le_rfl

section Count

/-- The sum in the count converges.

* `a`, `B`, `b`: the discount, the number of bits and the plan (implicit)
* `ha0`, `ha1`: the discount is at least 0 and less than 1
* `h`: `b` is a plan for `B` bits
* `t`: a stay -/
theorem summable_bitsCount (ha0 : 0 ≤ a) (ha1 : a < 1) (h : IsBitsPlan B b) (t : ℕ) :
    Summable fun s => a ^ s * (2 : ℝ) ^ (usedBits b (t + s) - usedBits b t) := by
  refine Summable.of_nonneg_of_le (fun s => by positivity) (fun s => ?_)
    ((summable_geometric_of_lt_one ha0 ha1).mul_right ((2 : ℝ) ^ (B - usedBits b t)))
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one_le_two (sub_le_sub_right (h.used_le _) _))
    (pow_nonneg ha0 _)

/-- **The recursion of the count**: `V t = 1 + a 2^(b t) V (t + 1)`.

* `a`, `B`, `b`: the discount, the number of bits and the plan (implicit)
* `ha0`, `ha1`: the discount is at least 0 and less than 1
* `h`: `b` is a plan for `B` bits
* `t`: a stay -/
theorem bitsCount_eq (ha0 : 0 ≤ a) (ha1 : a < 1) (h : IsBitsPlan B b) (t : ℕ) :
    bitsCount a b t = 1 + a * (2 : ℝ) ^ b t * bitsCount a b (t + 1) := by
  unfold bitsCount
  rw [(summable_bitsCount ha0 ha1 h t).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun s => ?_
    rw [usedBits_succ, show t + (s + 1) = t + 1 + s by ring, pow_succ,
      show usedBits b (t + 1 + s) - usedBits b t =
        b t + (usedBits b (t + 1 + s) - (usedBits b t + b t)) by ring, Real.rpow_add two_pos]
    ring

/-- The count is at least what the person has without the bits.

* `a`, `B`, `b`: the discount, the number of bits and the plan (implicit)
* `ha0`, `ha1`: the discount is at least 0 and less than 1
* `h`: `b` is a plan for `B` bits
* `t`: a stay -/
theorem inv_le_bitsCount (ha0 : 0 ≤ a) (ha1 : a < 1) (h : IsBitsPlan B b) (t : ℕ) :
    (1 - a)⁻¹ ≤ bitsCount a b t := by
  rw [← tsum_geometric_of_lt_one ha0 ha1]
  refine Summable.tsum_le_tsum (fun s => ?_) (summable_geometric_of_lt_one ha0 ha1)
    (summable_bitsCount ha0 ha1 h t)
  exact le_mul_of_one_le_right (pow_nonneg ha0 _)
    (Real.one_le_rpow one_le_two (sub_nonneg.2 (h.mono (Nat.le_add_right _ _))))

/-- The count is at least 1.

* `a`, `B`, `b`: the discount, the number of bits and the plan (implicit)
* `ha0`, `ha1`: the discount is at least 0 and less than 1
* `h`: `b` is a plan for `B` bits
* `t`: a stay -/
theorem one_le_bitsCount (ha0 : 0 ≤ a) (ha1 : a < 1) (h : IsBitsPlan B b) (t : ℕ) :
    1 ≤ bitsCount a b t :=
  (one_le_inv_iff₀.2 ⟨by linarith, by linarith⟩).trans (inv_le_bitsCount ha0 ha1 h t)

/-- The count is at most what the person had without the bits, times two to the number of the bits
that are left.

* `a`, `B`, `b`: the discount, the number of bits and the plan (implicit)
* `ha0`, `ha1`: the discount is at least 0 and less than 1
* `h`: `b` is a plan for `B` bits
* `t`: a stay -/
theorem bitsCount_le (ha0 : 0 ≤ a) (ha1 : a < 1) (h : IsBitsPlan B b) (t : ℕ) :
    bitsCount a b t ≤ (1 - a)⁻¹ * (2 : ℝ) ^ (B - usedBits b t) := by
  rw [← tsum_geometric_of_lt_one ha0 ha1, ← tsum_mul_right]
  exact Summable.tsum_le_tsum (fun s => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one_le_two (sub_le_sub_right (h.used_le _) _))
    (pow_nonneg ha0 _)) (summable_bitsCount ha0 ha1 h t)
    ((summable_geometric_of_lt_one ha0 ha1).mul_right _)

/-- **What a stay uses, read from the counts.** Times `ln 2`, the bits of a stay are at least the
fall of the logarithm of the count, plus `ln (1/a)`, minus `1/(a V)`.

* `a`, `B`, `b`: the discount, the number of bits and the plan (implicit)
* `ha0`, `ha1`: the discount is positive and less than 1
* `h`: `b` is a plan for `B` bits
* `t`: a stay -/
theorem le_log_two_mul_bits (ha0 : 0 < a) (ha1 : a < 1) (h : IsBitsPlan B b) (t : ℕ) :
    Real.log (bitsCount a b t) - Real.log (bitsCount a b (t + 1)) - Real.log a
      - a⁻¹ * (bitsCount a b t)⁻¹ ≤ Real.log 2 * b t := by
  have hV := bitsCount_eq ha0.le ha1 h t
  have hV1 := inv_le_bitsCount ha0.le ha1 h t
  have hV0 : 0 < bitsCount a b t := one_pos.trans_le (one_le_bitsCount ha0.le ha1 h t)
  have hW : 0 < bitsCount a b (t + 1) := one_pos.trans_le (one_le_bitsCount ha0.le ha1 h (t + 1))
  generalize bitsCount a b t = V at *
  generalize bitsCount a b (t + 1) = W at *
  have h1 : a * V ≤ V - 1 := by
    have := (inv_le_iff_one_le_mul₀ (by linarith : (0 : ℝ) < 1 - a)).1 hV1
    linarith
  have h2 : 0 < V - 1 := (mul_pos ha0 hV0).trans_le h1
  have h3 : Real.log (V - 1) = Real.log a + Real.log 2 * b t + Real.log W := by
    have e : V - 1 = a * (2 : ℝ) ^ b t * W := by rw [hV]; ring
    have p2 : (0 : ℝ) < (2 : ℝ) ^ b t := Real.rpow_pos_of_pos two_pos _
    rw [e, Real.log_mul (mul_pos ha0 p2).ne' hW.ne', Real.log_mul ha0.ne' p2.ne',
      Real.log_rpow two_pos]
    ring
  have h4 : Real.log V - Real.log (V - 1) ≤ a⁻¹ * V⁻¹ := by
    rw [← Real.log_div hV0.ne' h2.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hV0 h2)).trans ?_
    have e : V / (V - 1) - 1 = (V - 1)⁻¹ := by
      rw [div_sub_one h2.ne', sub_sub_cancel, one_div]
    rw [e, ← mul_inv]
    exact inv_anti₀ (mul_pos ha0 hV0) h1
  linarith

/-- **The bits that are left at a stay, read from the counts of the next stays.**

* `a`, `B`, `b`: the discount, the number of bits and the plan (implicit)
* `ha0`, `ha1`: the discount is positive and less than 1
* `h`: `b` is a plan for `B` bits
* `n`: how many stays are looked at
* `t`: the stay

Times `ln 2` they are at least the logarithm of the count plus `n ln (1/a)`, minus `ln (1/(1 − a))`
and minus `1/a` times the sum of the inverse counts of these `n` stays. -/
theorem log_bitsCount_add_le (ha0 : 0 < a) (ha1 : a < 1) (h : IsBitsPlan B b) (n : ℕ) :
    ∀ t, Real.log (bitsCount a b t) - n * Real.log a + Real.log (1 - a)
      - a⁻¹ * ∑ i ∈ range n, (bitsCount a b (t + i))⁻¹ ≤ Real.log 2 * (B - usedBits b t) := by
  induction n with
  | zero =>
    intro t
    have hV0 : 0 < bitsCount a b t := one_pos.trans_le (one_le_bitsCount ha0.le ha1 h t)
    have h1 := Real.log_le_log hV0 (bitsCount_le ha0.le ha1 h t)
    rw [Real.log_mul (inv_ne_zero (by linarith)) (Real.rpow_pos_of_pos two_pos _).ne', Real.log_inv,
      Real.log_rpow two_pos] at h1
    rw [Nat.cast_zero, zero_mul, range_zero, sum_empty, mul_zero]
    linarith
  | succ n ih =>
    intro t
    have h1 := ih (t + 1)
    have h2 := le_log_two_mul_bits ha0 ha1 h t
    have h3 : ∑ i ∈ range n, (bitsCount a b (t + (i + 1)))⁻¹ =
        ∑ i ∈ range n, (bitsCount a b (t + 1 + i))⁻¹ :=
      sum_congr rfl fun i _ => by rw [show t + (i + 1) = t + 1 + i by ring]
    rw [usedBits_succ] at h1
    rw [sum_range_succ', h3, add_zero, mul_add, Nat.cast_add, Nat.cast_one]
    linarith

end Count

section Loss

/-- No term of the loss is negative.

* `a`, `g`, `θ`, `B`, `b`: the two discounts, the exponent, the number of bits and the plan
  (implicit)
* `ha0`, `ha1`: the person's discount is at least 0 and less than 1
* `hg0`: the robot's discount is not negative
* `h`: `b` is a plan for `B` bits
* `t`: a stay -/
theorem bitsLoss_term_nonneg (ha0 : 0 ≤ a) (ha1 : a < 1) (hg0 : 0 ≤ g) (h : IsBitsPlan B b)
    (t : ℕ) : 0 ≤ g ^ t * bitsCount a b t ^ (-θ) :=
  mul_nonneg (pow_nonneg hg0 _)
    (Real.rpow_nonneg (zero_le_one.trans (one_le_bitsCount ha0 ha1 h t)) _)

/-- Each term of the loss is at most the weight of its stay.

* `a`, `g`, `θ`, `B`, `b`: the two discounts, the exponent, the number of bits and the plan
  (implicit)
* `ha0`, `ha1`: the person's discount is at least 0 and less than 1
* `hg0`: the robot's discount is not negative
* `hθ`: the exponent is not negative
* `h`: `b` is a plan for `B` bits
* `t`: a stay -/
theorem bitsLoss_term_le (ha0 : 0 ≤ a) (ha1 : a < 1) (hg0 : 0 ≤ g) (hθ : 0 ≤ θ)
    (h : IsBitsPlan B b) (t : ℕ) : g ^ t * bitsCount a b t ^ (-θ) ≤ g ^ t :=
  mul_le_of_le_one_right (pow_nonneg hg0 _)
    (Real.rpow_le_one_of_one_le_of_nonpos (one_le_bitsCount ha0 ha1 h t) (by linarith))

/-- The sum in the loss converges.

* `a`, `g`, `θ`, `B`, `b`: the two discounts, the exponent, the number of bits and the plan
  (implicit)
* `ha0`, `ha1`: the person's discount is at least 0 and less than 1
* `hg0`, `hg1`: so is the robot's
* `hθ`: the exponent is not negative
* `h`: `b` is a plan for `B` bits -/
theorem summable_bitsLoss (ha0 : 0 ≤ a) (ha1 : a < 1) (hg0 : 0 ≤ g) (hg1 : g < 1) (hθ : 0 ≤ θ)
    (h : IsBitsPlan B b) : Summable fun t => g ^ t * bitsCount a b t ^ (-θ) :=
  Summable.of_nonneg_of_le (bitsLoss_term_nonneg ha0 ha1 hg0 h) (bitsLoss_term_le ha0 ha1 hg0 hθ h)
    (summable_geometric_of_lt_one hg0 hg1)

/-- Each term is at most the whole loss.

* `a`, `g`, `θ`, `B`, `b`: the two discounts, the exponent, the number of bits and the plan
  (implicit)
* `ha0`, `ha1`: the person's discount is at least 0 and less than 1
* `hg0`, `hg1`: so is the robot's
* `hθ`: the exponent is not negative
* `h`: `b` is a plan for `B` bits
* `t`: a stay -/
theorem term_le_bitsLoss (ha0 : 0 ≤ a) (ha1 : a < 1) (hg0 : 0 ≤ g) (hg1 : g < 1) (hθ : 0 ≤ θ)
    (h : IsBitsPlan B b) (t : ℕ) : g ^ t * bitsCount a b t ^ (-θ) ≤ bitsLoss a g θ b :=
  (summable_bitsLoss ha0 ha1 hg0 hg1 hθ h).le_tsum t fun j _ => bitsLoss_term_nonneg ha0 ha1 hg0 h j

/-- The loss is positive.

* `a`, `g`, `θ`, `B`, `b`: the two discounts, the exponent, the number of bits and the plan
  (implicit)
* `ha0`, `ha1`: the person's discount is at least 0 and less than 1
* `hg0`, `hg1`: so is the robot's
* `hθ`: the exponent is not negative
* `h`: `b` is a plan for `B` bits -/
theorem bitsLoss_pos (ha0 : 0 ≤ a) (ha1 : a < 1) (hg0 : 0 ≤ g) (hg1 : g < 1) (hθ : 0 ≤ θ)
    (h : IsBitsPlan B b) : 0 < bitsLoss a g θ b := by
  refine lt_of_lt_of_le ?_ (term_le_bitsLoss ha0 ha1 hg0 hg1 hθ h 0)
  rw [pow_zero, one_mul]
  exact Real.rpow_pos_of_pos (one_pos.trans_le (one_le_bitsCount ha0 ha1 h 0)) _

/-- **A small loss means large counts.**

* `a`, `g`, `θ`, `B`, `b`: the two discounts, the exponent, the number of bits and the plan
  (implicit)
* `ha0`, `ha1`: the person's discount is at least 0 and less than 1
* `hg0`, `hg1`: the robot's is positive and less than 1
* `hθ`: the exponent is positive
* `h`: `b` is a plan for `B` bits
* `t`, `m`: a stay and how many stays later the robot's weight is still as large as the loss
  (implicit)
* `hL`: so the loss is at most `g^(t + m)`
* `i`: a number of stays (implicit)
* `hi`: it is at most `m`

Then the inverse count at the stay `t + i` is at most `(g^(1/θ))^(m − i)`. -/
theorem inv_bitsCount_le (ha0 : 0 ≤ a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (h : IsBitsPlan B b) {t m : ℕ} (hL : bitsLoss a g θ b ≤ g ^ (t + m)) {i : ℕ} (hi : i ≤ m) :
    (bitsCount a b (t + i))⁻¹ ≤ (g ^ (1 / θ)) ^ (m - i) := by
  have hV0 : 0 < bitsCount a b (t + i) := one_pos.trans_le (one_le_bitsCount ha0 ha1 h _)
  have h1 := (term_le_bitsLoss ha0 ha1 hg0.le hg1 hθ.le h (t + i)).trans hL
  rw [show t + m = t + i + (m - i) by omega, pow_add g (t + i) (m - i)] at h1
  have h2 := le_of_mul_le_mul_left h1 (pow_pos hg0 _)
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hV0.le _) h2 (one_div_nonneg.2 hθ.le)
  rwa [← Real.rpow_mul hV0.le, show -θ * (1 / θ) = -1 by field_simp, Real.rpow_neg_one,
    ← Real.rpow_pow_comm hg0.le] at h3

/-- **How many bits a plan with a given loss can have used.**

* `a`, `g`, `θ`, `B`, `b`: the two discounts, the exponent, the number of bits and the plan
  (implicit)
* `ha0`, `ha1`: the person's discount is positive and less than 1
* `hg0`, `hg1`: so is the robot's
* `hθ`: the exponent is positive
* `h`: `b` is a plan for `B` bits
* `t`: a stay

The smaller the loss, the fewer bits are used before the stay `t`. -/
theorem log_two_mul_usedBits_le (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (h : IsBitsPlan B b) (t : ℕ) :
    Real.log 2 * usedBits b t ≤ Real.log 2 * B
      + Real.log (bitsLoss a g θ b) * (1 / θ + Real.log a / Real.log g)
      + t * (-Real.log a - Real.log g / θ)
      + (a⁻¹ * (1 - g ^ (1 / θ))⁻¹ - Real.log (1 - a)) := by
  have hL0 := bitsLoss_pos ha0.le ha1 hg0.le hg1 hθ.le h
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have la : Real.log a < 0 := Real.log_neg ha0 ha1
  have lg : Real.log g < 0 := Real.log_neg hg0 hg1
  have l1a : Real.log (1 - a) < 0 := Real.log_neg (by linarith) (by linarith)
  have q0 : 0 ≤ g ^ (1 / θ) := Real.rpow_nonneg hg0.le _
  have q1 : g ^ (1 / θ) < 1 := Real.rpow_lt_one hg0.le hg1 (one_div_pos.2 hθ)
  have c0 : 0 ≤ a⁻¹ * (1 - g ^ (1 / θ))⁻¹ :=
    mul_nonneg (inv_nonneg.2 ha0.le) (inv_nonneg.2 (by linarith))
  have k0 : 0 < 1 / θ + Real.log a / Real.log g :=
    add_pos (one_div_pos.2 hθ) (div_pos_of_neg_of_neg la lg)
  -- the part that depends on the loss and on the stay, written as one product
  have e1 : Real.log (bitsLoss a g θ b) * (1 / θ + Real.log a / Real.log g)
      + t * (-Real.log a - Real.log g / θ) =
      (Real.log (bitsLoss a g θ b) - t * Real.log g) * (1 / θ + Real.log a / Real.log g) := by
    have e2 : Real.log g * (Real.log a / Real.log g) = Real.log a := mul_div_cancel₀ _ lg.ne
    linear_combination (t : ℝ) * e2
  rcases lt_or_ge (t * Real.log g) (Real.log (bitsLoss a g θ b)) with hc | hc
  · -- so late that the bound says nothing
    have h1 : 0 ≤ (Real.log (bitsLoss a g θ b) - t * Real.log g)
        * (1 / θ + Real.log a / Real.log g) := mul_nonneg (by linarith) k0.le
    have h2 := mul_le_mul_of_nonneg_left (h.used_le t) hl2.le
    linarith
  · obtain ⟨x, hx⟩ : ∃ x, x = (Real.log (bitsLoss a g θ b) - t * Real.log g) / Real.log g :=
      ⟨_, rfl⟩
    have hx' : x * Real.log g = Real.log (bitsLoss a g θ b) - t * Real.log g := by
      rw [hx, div_mul_cancel₀ _ lg.ne]
    have hx0 : 0 ≤ x := hx ▸ div_nonneg_of_nonpos (by linarith) lg.le
    have m1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
    have m2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
    generalize ⌊x⌋₊ = m at m1 m2
    have hL : bitsLoss a g θ b ≤ g ^ (t + m) := by
      rw [← Real.log_le_log_iff hL0 (pow_pos hg0 _), Real.log_pow, Nat.cast_add]
      nlinarith
    have h1 := log_bitsCount_add_le ha0 ha1 h (m + 1) t
    have h2 : ∑ i ∈ range (m + 1), (bitsCount a b (t + i))⁻¹ ≤ (1 - g ^ (1 / θ))⁻¹ := by
      calc ∑ i ∈ range (m + 1), (bitsCount a b (t + i))⁻¹
          ≤ ∑ i ∈ range (m + 1), (g ^ (1 / θ)) ^ (m + 1 - 1 - i) := sum_le_sum fun i hi =>
            inv_bitsCount_le ha0.le ha1 hg0 hg1 hθ h hL (Nat.lt_succ_iff.1 (mem_range.1 hi))
        _ = ∑ i ∈ range (m + 1), (g ^ (1 / θ)) ^ i :=
            sum_range_reflect (fun i => (g ^ (1 / θ)) ^ i) (m + 1)
        _ ≤ ∑' i, (g ^ (1 / θ)) ^ i :=
            (summable_geometric_of_lt_one q0 q1).sum_le_tsum _ fun i _ => pow_nonneg q0 i
        _ = (1 - g ^ (1 / θ))⁻¹ := tsum_geometric_of_lt_one q0 q1
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 ha0.le)
    have h4 : (t * Real.log g - Real.log (bitsLoss a g θ b)) / θ ≤ Real.log (bitsCount a b t) := by
      have hV0 : 0 < bitsCount a b t := one_pos.trans_le (one_le_bitsCount ha0.le ha1 h t)
      have h5 := Real.log_le_log (mul_pos (pow_pos hg0 t) (Real.rpow_pos_of_pos hV0 (-θ)))
        (term_le_bitsLoss ha0.le ha1 hg0.le hg1 hθ.le h t)
      rw [Real.log_mul (pow_pos hg0 t).ne' (Real.rpow_pos_of_pos hV0 _).ne', Real.log_pow,
        Real.log_rpow hV0] at h5
      rw [div_le_iff₀ hθ]
      linarith
    have h6 : (Real.log (bitsLoss a g θ b) - t * Real.log g) * (Real.log a / Real.log g) =
        x * Real.log a := by
      rw [hx]
      ring
    have h7 : (m + 1 : ℝ) * Real.log a ≤ x * Real.log a := mul_le_mul_of_nonpos_right m2.le la.le
    have h8 : (Real.log (bitsLoss a g θ b) - t * Real.log g) * (1 / θ) =
        -((t * Real.log g - Real.log (bitsLoss a g θ b)) / θ) := by ring
    rw [Nat.cast_add, Nat.cast_one, mul_sub] at h1
    have h9 := e1
    rw [mul_add (Real.log (bitsLoss a g θ b) - t * Real.log g), h6, h8] at h9
    linarith

end Loss

section OneDate

/-- Before the date the count is at least what the bits are worth then.

* `a`, `B`: the discount and the number of bits (implicit)
* `ha0`, `ha1`: the discount is at least 0 and less than 1
* `hB`: the number of bits is not negative
* `t`, `T`: the stay and the date (implicit)
* `ht`: the stay is not after the date -/
theorem le_bitsCount_oneDate (ha0 : 0 ≤ a) (ha1 : a < 1) (hB : 0 ≤ B) {t T : ℕ} (ht : t ≤ T) :
    a ^ (T + 1) * (2 : ℝ) ^ B ≤ bitsCount a (oneDate B T) t := by
  obtain ⟨n, hn⟩ : ∃ n, n = T + 1 - t := ⟨_, rfl⟩
  have u1 : usedBits (oneDate B T) (t + n) = B := by
    rw [usedBits_oneDate]
    exact ite_eq_left (by omega)
  have u2 : usedBits (oneDate B T) t = 0 := by
    rw [usedBits_oneDate]
    exact ite_eq_right (by omega)
  have h : a ^ n * (2 : ℝ) ^ (usedBits (oneDate B T) (t + n) - usedBits (oneDate B T) t) ≤
      bitsCount a (oneDate B T) t :=
    (summable_bitsCount ha0 ha1 (isBitsPlan_oneDate hB T) t).le_tsum n fun j _ =>
      mul_nonneg (pow_nonneg ha0 _) (Real.rpow_nonneg two_pos.le _)
  rw [u1, u2, sub_zero] at h
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ha0 ha1.le (by omega))
    (Real.rpow_nonneg two_pos.le _)).trans h

/-- **The loss if all bits are used on one date.**

* `a`, `g`, `θ`, `B`: the two discounts, the exponent and the number of bits (implicit)
* `ha0`, `ha1`: the person's discount is positive and less than 1
* `hg0`, `hg1`: so is the robot's
* `hθ`: the exponent is positive
* `hB`: the number of bits is not negative
* `T`: the date
* `X`: a number (implicit)
* `h1`: it is at least the robot's weight of the stay after the date
* `h2`: times `a^(−θ)` it is at least the term of a stay in which the count is `a^(T + 1) 2^B`

Then the loss is at most `X (1 + a^(−θ))/(1 − g)`. -/
theorem bitsLoss_oneDate_le (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (hB : 0 ≤ B) (T : ℕ) {X : ℝ} (h1 : g ^ (T + 1) ≤ X)
    (h2 : (a ^ (T + 1) * (2 : ℝ) ^ B) ^ (-θ) ≤ a ^ (-θ) * X) :
    bitsLoss a g θ (oneDate B T) ≤ X * ((1 + a ^ (-θ)) * (1 - g)⁻¹) := by
  have hp := isBitsPlan_oneDate hB T
  have hs := summable_bitsLoss ha0.le ha1 hg0.le hg1 hθ.le hp
  have hX : 0 ≤ X := (pow_nonneg hg0.le _).trans h1
  have hA : 0 ≤ a ^ (-θ) := Real.rpow_nonneg ha0.le _
  have hG := summable_geometric_of_lt_one hg0.le hg1
  unfold bitsLoss
  rw [← hs.sum_add_tsum_nat_add (T + 1)]
  have s1 : ∑ t ∈ range (T + 1), g ^ t * bitsCount a (oneDate B T) t ^ (-θ) ≤
      (1 - g)⁻¹ * (a ^ (-θ) * X) := by
    rw [← tsum_geometric_of_lt_one hg0.le hg1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (hG.sum_le_tsum (range (T + 1)) fun i _ => pow_nonneg hg0.le i) (mul_nonneg hA hX))
    rw [sum_mul]
    refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hg0.le _)
    refine le_trans ?_ h2
    exact Real.rpow_le_rpow_of_nonpos (by positivity)
      (le_bitsCount_oneDate ha0.le ha1 hB (Nat.lt_succ_iff.1 (mem_range.1 ht))) (by linarith)
  have s2 : ∑' t, g ^ (t + (T + 1)) * bitsCount a (oneDate B T) (t + (T + 1)) ^ (-θ) ≤
      (1 - g)⁻¹ * X := by
    rw [← tsum_geometric_of_lt_one hg0.le hg1, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun t => ?_) ((summable_nat_add_iff (T + 1)).2 hs)
      (hG.mul_right X)
    refine (bitsLoss_term_le ha0.le ha1 hg0.le hθ.le hp _).trans ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hg0.le _)
  calc _ ≤ (1 - g)⁻¹ * (a ^ (-θ) * X) + (1 - g)⁻¹ * X := add_le_add s1 s2
    _ = X * ((1 + a ^ (-θ)) * (1 - g)⁻¹) := by ring

/-- **The best date has a small loss.**

* `a`, `g`, `θ`, `B`: the two discounts, the exponent and the number of bits (implicit)
* `ha0`, `ha1`: the person's discount is positive and less than 1
* `hg0`, `hg1`: so is the robot's
* `hθ`: the exponent is positive
* `hB`: the number of bits is not negative

For some date the logarithm of the loss is at most `−B ln 2/(1/θ + ln a/ln g)` plus a constant that
does not depend on the number of bits. -/
theorem exists_log_bitsLoss_oneDate_le (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hB : 0 ≤ B) :
    ∃ T, Real.log (bitsLoss a g θ (oneDate B T)) * (1 / θ + Real.log a / Real.log g) ≤
      -(Real.log 2 * B) + Real.log ((1 + a ^ (-θ)) * (1 - g)⁻¹)
        * (1 / θ + Real.log a / Real.log g) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have la : Real.log a < 0 := Real.log_neg ha0 ha1
  have lg : Real.log g < 0 := Real.log_neg hg0 hg1
  have hA : 0 < a ^ (-θ) := Real.rpow_pos_of_pos ha0 _
  have k0 : 0 < 1 / θ + Real.log a / Real.log g :=
    add_pos (one_div_pos.2 hθ) (div_pos_of_neg_of_neg la lg)
  have d0 : 0 < -Real.log g - θ * Real.log a := by nlinarith
  obtain ⟨y, hy⟩ : ∃ y, y = θ * (Real.log 2 * B) / (-Real.log g - θ * Real.log a) := ⟨_, rfl⟩
  have hy' : y * (-Real.log g - θ * Real.log a) = θ * (Real.log 2 * B) := by
    rw [hy, div_mul_cancel₀ _ d0.ne']
  have hy0 : 0 ≤ y := hy ▸ div_nonneg (by positivity) d0.le
  have m1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy0
  have m2 : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  refine ⟨⌊y⌋₊, ?_⟩
  generalize ⌊y⌋₊ = T at m1 m2
  have p2 : (0 : ℝ) < (2 : ℝ) ^ B := Real.rpow_pos_of_pos two_pos _
  have h1 : g ^ (T + 1) ≤ Real.exp (y * Real.log g) := by
    rw [← Real.log_le_log_iff (pow_pos hg0 _) (Real.exp_pos _), Real.log_pow, Real.log_exp,
      Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonpos_right m2.le lg.le
  have h2 : (a ^ (T + 1) * (2 : ℝ) ^ B) ^ (-θ) ≤ a ^ (-θ) * Real.exp (y * Real.log g) := by
    have p3 : 0 < a ^ (T + 1) * (2 : ℝ) ^ B := mul_pos (pow_pos ha0 _) p2
    rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos p3 _) (mul_pos hA (Real.exp_pos _)),
      Real.log_rpow p3, Real.log_mul (pow_pos ha0 _).ne' p2.ne', Real.log_pow,
      Real.log_rpow two_pos,
      Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_rpow ha0, Real.log_exp, Nat.cast_add,
      Nat.cast_one]
    have h3 : θ * (y * Real.log a) ≤ θ * (T * Real.log a) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonpos_right m1 la.le) hθ.le
    linarith
  have h3 := bitsLoss_oneDate_le ha0 ha1 hg0 hg1 hθ hB T h1 h2
  have c0 : 0 < (1 + a ^ (-θ)) * (1 - g)⁻¹ :=
    mul_pos (by linarith) (inv_pos.2 (by linarith))
  have h4 := Real.log_le_log
    (bitsLoss_pos ha0.le ha1 hg0.le hg1 hθ.le (isBitsPlan_oneDate hB T)) h3
  rw [Real.log_mul (Real.exp_pos _).ne' c0.ne', Real.log_exp] at h4
  have h5 : y * Real.log g * (1 / θ + Real.log a / Real.log g) = -(Real.log 2 * B) := by
    have h6 : y * Real.log g * (1 / θ + Real.log a / Real.log g) =
        -(y * (-Real.log g - θ * Real.log a)) / θ := by
      have e2 : Real.log g * (Real.log a / Real.log g) = Real.log a := mul_div_cancel₀ _ lg.ne
      have e3 : θ * (1 / θ) = 1 := mul_one_div_cancel hθ.ne'
      rw [eq_div_iff hθ.ne']
      linear_combination y * Real.log g * e3 + y * θ * e2
    rw [h6, hy']
    field_simp
  calc _ ≤ (y * Real.log g + Real.log ((1 + a ^ (-θ)) * (1 - g)⁻¹))
        * (1 / θ + Real.log a / Real.log g) := mul_le_mul_of_nonneg_right h4 k0.le
    _ = _ := by rw [add_mul, h5]

end OneDate

/-- **A plan that is not worse than the best single date uses the bits at most at a constant rate.**

* `a`, `g`, `θ`: the two discounts for one stay and the exponent `η/ζ` (implicit)
* `ha0`, `ha1`: the person's discount is positive and less than 1
* `hg0`, `hg1`: so is the robot's
* `hθ`: the exponent is positive

There is a number `c` with the following property. Let `b` be a plan for any number `B ≥ 0` of bits
whose loss is at most the loss of each plan that uses all bits on one date. Then before each stay
`t` at most `(ln (1/a) + ln (1/g)/θ) t/ln 2 + c` bits are used. -/
theorem usedBits_le_of_best (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) :
    ∃ c, ∀ B, 0 ≤ B → ∀ b, IsBitsPlan B b →
      (∀ T, bitsLoss a g θ b ≤ bitsLoss a g θ (oneDate B T)) →
        ∀ t : ℕ, usedBits b t ≤ (-Real.log a - Real.log g / θ) / Real.log 2 * t + c := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have k0 : 0 < 1 / θ + Real.log a / Real.log g :=
    add_pos (one_div_pos.2 hθ) (div_pos_of_neg_of_neg (Real.log_neg ha0 ha1) (Real.log_neg hg0 hg1))
  refine ⟨(Real.log ((1 + a ^ (-θ)) * (1 - g)⁻¹) * (1 / θ + Real.log a / Real.log g)
    + (a⁻¹ * (1 - g ^ (1 / θ))⁻¹ - Real.log (1 - a))) / Real.log 2, fun B hB b hb hbest t => ?_⟩
  obtain ⟨T, hT⟩ := exists_log_bitsLoss_oneDate_le ha0 ha1 hg0 hg1 hθ hB
  have h1 := log_two_mul_usedBits_le ha0 ha1 hg0 hg1 hθ hb t
  have h2 := mul_le_mul_of_nonneg_right
    (Real.log_le_log (bitsLoss_pos ha0.le ha1 hg0.le hg1 hθ.le hb) (hbest T)) k0.le
  have h3 : Real.log 2 * usedBits b t ≤ (-Real.log a - Real.log g / θ) * t
      + (Real.log ((1 + a ^ (-θ)) * (1 - g)⁻¹) * (1 / θ + Real.log a / Real.log g)
        + (a⁻¹ * (1 - g ^ (1 / θ))⁻¹ - Real.log (1 - a))) := by linarith
  rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hl2]
  linarith

/-- **The same in the rates of the note.**

* `ζ`, `η`: the exponents of the power metric and of the robot's loss (implicit)
* `ωH`, `ωr`: the discount rates of the person and of the robot (implicit)
* `d`: how long a stay is (implicit)
* `hζ`, `hη`, `hH`, `hr`, `hd`: all of these are positive

There is a number `c` such that every plan, for any number of bits, whose loss is at most the loss
of each single date uses at most `(ζ ωH + ωr ζ/η) t d/ln 2 + c` bits before the time `t d`. -/
theorem usedBits_le_of_best_rates {ζ η ωH ωr d : ℝ} (hζ : 0 < ζ) (hη : 0 < η) (hH : 0 < ωH)
    (hr : 0 < ωr) (hd : 0 < d) :
    ∃ c, ∀ B, 0 ≤ B → ∀ b, IsBitsPlan B b →
      (∀ T, bitsLoss (Real.exp (-(ζ * ωH * d))) (Real.exp (-(ωr * d))) (η / ζ) b ≤
        bitsLoss (Real.exp (-(ζ * ωH * d))) (Real.exp (-(ωr * d))) (η / ζ) (oneDate B T)) →
        ∀ t : ℕ, usedBits b t ≤ (ζ * ωH + ωr * ζ / η) * (t * d) / Real.log 2 + c := by
  obtain ⟨c, hc⟩ := usedBits_le_of_best (a := Real.exp (-(ζ * ωH * d)))
    (g := Real.exp (-(ωr * d))) (θ := η / ζ) (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (by have := mul_pos (mul_pos hζ hH) hd; linarith)) (Real.exp_pos _)
    (Real.exp_lt_one_iff.2 (by have := mul_pos hr hd; linarith)) (div_pos hη hζ)
  refine ⟨c, fun B hB b hb hbest t => (hc B hB b hb hbest t).trans (le_of_eq ?_)⟩
  rw [Real.log_exp, Real.log_exp]
  congr 1
  field_simp
  ring

/-- **For each number of bits there is a plan with the least loss.** The bits may be used in
portions.

* `a`, `g`, `θ`, `B`: the two discounts, the exponent and the number of bits (implicit)
* `ha0`, `ha1`: the person's discount is at least 0 and less than 1
* `hg0`, `hg1`: so is the robot's
* `hθ`: the exponent is not negative
* `hB`: the number of bits is not negative -/
theorem exists_leastLoss (ha0 : 0 ≤ a) (ha1 : a < 1) (hg0 : 0 ≤ g) (hg1 : g < 1) (hθ : 0 ≤ θ)
    (hB : 0 ≤ B) :
    ∃ b, IsBitsPlan B b ∧ ∀ b', IsBitsPlan B b' → bitsLoss a g θ b ≤ bitsLoss a g θ b' := by
  have hu : ∀ t, Continuous fun b : ℕ → ℝ => usedBits b t := fun t =>
    continuous_finsetSum _ fun s _ => continuous_apply s
  have hc : IsCompact {b : ℕ → ℝ | IsBitsPlan B b} := by
    refine (isCompact_univ_pi fun _ : ℕ => isCompact_Icc (a := (0 : ℝ)) (b := B)).of_isClosed_subset
      ?_ fun b hb t _ => ⟨hb.nonneg t, ?_⟩
    · have e : {b : ℕ → ℝ | IsBitsPlan B b} =
          (⋂ t, {b | 0 ≤ b t}) ∩ ⋂ t, {b | usedBits b t ≤ B} := by
        ext b
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        exact ⟨fun h => ⟨h.nonneg, h.used_le⟩, fun h => ⟨h.1, h.2⟩⟩
      rw [e]
      exact (isClosed_iInter fun t => isClosed_le continuous_const (continuous_apply t)).inter
        (isClosed_iInter fun t => isClosed_le (hu t) continuous_const)
    · have h1 := hb.used_le (t + 1)
      rw [usedBits_succ] at h1
      linarith [hb.used_nonneg t]
  have hV : ∀ t, ContinuousOn (fun b => bitsCount a b t) {b | IsBitsPlan B b} := fun t => by
    refine continuousOn_tsum (u := fun s => a ^ s * (2 : ℝ) ^ B) (fun s => ?_)
      ((summable_geometric_of_lt_one ha0 ha1).mul_right _) fun s b hb => ?_
    · exact (continuous_const.mul ((Real.continuous_const_rpow two_ne_zero).comp
        ((hu (t + s)).sub (hu t)))).continuousOn
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
        (by linarith [hb.used_le (t + s), hb.used_nonneg t])) (pow_nonneg ha0 _)
  have hL : ContinuousOn (bitsLoss a g θ) {b | IsBitsPlan B b} := by
    refine continuousOn_tsum (u := fun t => g ^ t) (fun t => ?_)
      (summable_geometric_of_lt_one hg0 hg1) fun t b hb => ?_
    · exact continuousOn_const.mul ((hV t).rpow_const fun b hb =>
        Or.inl (one_pos.trans_le (one_le_bitsCount ha0 ha1 hb t)).ne')
    · rw [Real.norm_of_nonneg (bitsLoss_term_nonneg ha0 ha1 hg0 hb t)]
      exact bitsLoss_term_le ha0 ha1 hg0 hθ hb t
  obtain ⟨b, hb, hmin⟩ := hc.exists_isMinOn ⟨oneDate B 0, isBitsPlan_oneDate hB 0⟩ hL
  exact ⟨b, hb, fun b' hb' => hmin hb'⟩

/-- **No choice of the two rates bounds the wait for independent bits.**

* `a`, `g`, `θ`: the two discounts for one stay and the exponent `η/ζ` (implicit)
* `ha0`, `ha1`: the person's discount is positive and less than 1
* `hg0`, `hg1`: so is the robot's
* `hθ`: the exponent is positive
* `K`: a stay
* `ε`: a share (implicit)
* `hε`: it is positive

If the resource opens enough bits, every plan with the least loss uses at most the share `ε` of them
before the stay `K`, even if the bits may be used in portions. -/
theorem leastLoss_holds_back (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ)
    (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀, ∀ B, B₀ ≤ B → ∀ b, IsBitsPlan B b →
      (∀ b', IsBitsPlan B b' → bitsLoss a g θ b ≤ bitsLoss a g θ b') → usedBits b K ≤ ε * B := by
  obtain ⟨c, hc⟩ := usedBits_le_of_best ha0 ha1 hg0 hg1 hθ
  refine ⟨max 0 (((-Real.log a - Real.log g / θ) / Real.log 2 * K + c) / ε),
    fun B hB b hb hmin => ?_⟩
  have hB0 : 0 ≤ B := (le_max_left _ _).trans hB
  refine (hc B hB0 b hb (fun T => hmin _ (isBitsPlan_oneDate hB0 T)) K).trans ?_
  have h1 := (le_max_right _ _).trans hB
  rw [div_le_iff₀ hε] at h1
  linarith

end SafeAgents.TwoRates
