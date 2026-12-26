import Trial.GoalFree.Family

/-!
# Trial: when a lot is drawn, power falls on average

`Family.lean` shows that no metric of the family from `regKlyubin ζ r` to `ζ * power ζ r` rises on
average, in bits, when a lot that is seen is drawn (`AxiomLotNoGain`). Here is the strict version.
For `regKlyubin ζ r`, the end with `β = 0`, the average stays the same. For every other metric of
the family it falls, unless all results of the lot are worth the same.

* **`lot_drawn_lt_iff`**: for a metric that takes the mean of a positive order after a lot that is
  seen, the mean of the values after the draw is less than the value before it exactly if two
  results of the lot have different values.
* **`familyPower_drawn_lt_iff`**: this is so for `familyPower β ζ r` with `0 < β ≤ 1`.
* `power_drawn_lt_iff`: with `β = 1` it is so for the individual power `power ζ r` itself.
* `familyPower_drawn_eq_iff`: the two sides are equal for every lot exactly for `β = 0`.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

namespace GoalFree

variable {X : Situation → ℝ} {β ζ r : ℝ}

/-- **To draw a lot that is seen lowers the metric on average, unless all results are worth the
same**, if the metric takes the mean of a positive order of the numbers of options.

* `[Fintype C]`: `C` is finite
* `h0`, `hm`, `hγ`, `hγ1`: `0 < β`; `GoalFree.AxiomSeenLotMean β X`; `∀ (c : C), 0 < γ c`; `∑ c, γ c
  = 1`
* `hS`: `∀ (c : C), (S c).Ok`
* `X`: the metric (implicit), in bits
* `β`: the order of the mean (implicit), with `h0`: positive, `hm`: the metric takes this mean
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `hγ`: positive, `hγ1`: of sum 1
* `S`: the situation after each result (implicit), with `hS`: their laws

The result is the equivalence: the mean of the values after the draw is less than the value before
it if and only if two results of the lot have different values. -/
theorem lot_drawn_lt_iff (h0 : 0 < β) (hm : AxiomSeenLotMean β X) {C : Type} [Fintype C]
    {γ : C → ℝ} {S : C → Situation} (hγ : ∀ c, 0 < γ c) (hγ1 : ∑ c, γ c = 1)
    (hS : ∀ c, (S c).Ok) :
    ∑ c, γ c * X (S c) < X (lot γ S) ↔ ∃ c c', X (S c) ≠ X (S c') := by
  have l2 : 0 < Real.log 2 * β := mul_pos (Real.log_pos one_lt_two) h0
  have e : ∀ x : ℝ, (2 : ℝ) ^ (β * x) = Real.exp (Real.log 2 * β * x) := fun x => by
    rw [Real.rpow_def_of_pos two_pos, mul_assoc]
  have j := strictConvexOn_exp.map_sum_lt_iff_of_pos (t := Finset.univ) (w := γ)
    (p := fun c => Real.log 2 * β * X (S c)) (fun c _ => hγ c) hγ1 fun c _ => Set.mem_univ _
  have h := hm C γ S hγ hγ1 hS
  simp only [e] at h
  simp only [smul_eq_mul, ← h, Real.exp_lt_exp, Finset.mem_univ, true_and, ne_eq,
    mul_right_inj' l2.ne'] at j
  have k : ∑ c, γ c * (Real.log 2 * β * X (S c)) = Real.log 2 * β * ∑ c, γ c * X (S c) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _
  rw [k, mul_lt_mul_iff_right₀ l2] at j
  exact j

/-- **For every metric of the family but `regKlyubin ζ r` to draw a lot that is seen lowers the
metric on average, unless all results are worth the same.**

* `[Fintype C]`: `C` is finite
* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `hγ`, `hγ1`, `hS`: `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C), (S c).Ok`
* `β`: the order of the mean (implicit), with `h0`: positive, `h1`: at most 1
* `ζ`, `r`: the two other numbers (implicit), with `hζ`: at least 1, `hr`: at least 0
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `hγ`: positive, `hγ1`: of sum 1
* `S`: the situation after each result (implicit), with `hS`: their laws

The result is the equivalence: the mean of the values after the draw is less than the value before
it if and only if two results of the lot have different values. -/
theorem familyPower_drawn_lt_iff (h0 : 0 < β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {C : Type}
    [Fintype C] {γ : C → ℝ} {S : C → Situation} (hγ : ∀ c, 0 < γ c) (hγ1 : ∑ c, γ c = 1)
    (hS : ∀ c, (S c).Ok) :
    ∑ c, γ c * familyPower β ζ r (S c) < familyPower β ζ r (lot γ S) ↔
      ∃ c c', familyPower β ζ r (S c) ≠ familyPower β ζ r (S c') :=
  lot_drawn_lt_iff h0 (familyPower_mean h0 h1 hζ hr).2 hγ hγ1 hS

/-- **The same for the individual power**, which is the end of the family with `β = 1`, divided by
`ζ`.

* `[Fintype C]`: `C` is finite
* `hζ`, `hr`, `hγ`, `hγ1`: `1 ≤ ζ`; `0 ≤ r`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`
* `hS`: `∀ (c : C), (S c).Ok`
* `ζ`, `r`: the numbers of the metric (implicit), with `hζ`: at least 1, `hr`: at least 0
* `C`: the results of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `hγ`: positive, `hγ1`: of sum 1
* `S`: the situation after each result (implicit), with `hS`: their laws

The result is the equivalence: the mean of the powers after the draw is less than the power before
it if and only if two results of the lot have different powers. -/
theorem power_drawn_lt_iff (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {C : Type} [Fintype C] {γ : C → ℝ}
    {S : C → Situation} (hγ : ∀ c, 0 < γ c) (hγ1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) :
    ∑ c, γ c * power ζ r (S c) < power ζ r (lot γ S) ↔
      ∃ c c', power ζ r (S c) ≠ power ζ r (S c') := by
  have z0 : 0 < ζ := one_pos.trans_le hζ
  have h := familyPower_drawn_lt_iff one_pos le_rfl hζ hr hγ hγ1 hS
  simp only [familyPower_one, mul_left_comm _ ζ, ← Finset.mul_sum, mul_lt_mul_iff_right₀ z0, ne_eq,
    mul_right_inj' z0.ne'] at h
  exact h

/-- **Only for `β = 0` nothing changes on average, whatever the lot is.**

* `h0`, `h1`, `hζ`, `hr`: `0 ≤ β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `β`: the order of the mean (implicit), with `h0`: at least 0, `h1`: at most 1
* `ζ`, `r`: the two other numbers (implicit), with `hζ`: at least 1, `hr`: at least 0

The result is the equivalence of `AxiomSeenLotBits` and `β = 0`. -/
theorem familyPower_drawn_eq_iff (h0 : 0 ≤ β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    AxiomSeenLotBits (familyPower β ζ r) ↔ β = 0 := by
  constructor
  · intro hb
    by_contra hβ
    obtain ⟨hX, hs, -⟩ := familyPower_axioms h0 h1 hζ hr
    exact not_mean_of_bits (hX.shared hs) hX.optionsAdd hβ
      (familyPower_mean (lt_of_le_of_ne h0 (Ne.symm hβ)) h1 hζ hr).2 hb
  · rintro rfl
    rw [familyPower_zero]
    exact regKlyubin_lot ζ r

end GoalFree

end SafeAgents
