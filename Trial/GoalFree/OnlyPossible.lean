import Trial.GoalFree.EveryOrder

/-!
# Metrics for which only counts what is possible: weights on the outcomes

`everyOrder_iff` lists the metrics that meet the axioms on options and take some mean after a seen
lot, except those for which only counts which outcomes each plan can lead to, and not how likely
they are (`AxiomOnlyPossible`). The files `OnlyPossible*.lean` are about these. After a seen lot
they take the mean of an order `β < 0`; here `ρ` stands for `−β`.

**The construction.** Say for each situation which weights `b` on its outcomes are admissible. The
loss of a situation is the greatest lower bound of `∑_y w_y b_y^(1 + ρ)` over the admissible
weights, where `w_y = v_y 2^(ρ s δ_y)` for an outcome of volume `v_y` with the delay `δ_y`; and the
power is `−1/ρ` times the logarithm of the loss to the base 2. If the admissible weights fit the
ways in which situations are put together (`WeightRule`), then this power meets the axioms on
options, after a seen lot it takes the mean of order `−ρ`, and only what is possible counts
(`WeightRule.axioms`).

A weight says how much is still open after an outcome. In the first example of
`OnlyPossibleTwo.lean` the plan is drawn at random, and the weight of an outcome is at least the
chance that the drawn plan is one of those that can lead to it.

Definitions: `WeightRule`, `lossWeight`, `weightSum`, `weightLoss`, `weightPower`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-- **Admissible weights on the outcomes that fit the ways in which situations are put together.**
They read only which outcomes each plan can lead to (`relabel`).

* `A`: which weights on the outcomes of a situation are admissible

The result is a proposition, the conjunction of the fields. -/
structure WeightRule (A : ∀ S : Situation, (S.Out → ℝ) → Prop) : Prop where
  /-- admissible weights are not negative -/
  nonneg : ∀ {S : Situation} {b : S.Out → ℝ}, A S b → ∀ y, 0 ≤ b y
  /-- they add up to at least 1 -/
  large : ∀ {S : Situation} {b : S.Out → ℝ}, S.Ok → A S b → 1 ≤ ∑ y, b y
  /-- the weight 1 on every outcome is admissible -/
  one : ∀ {S : Situation}, S.Ok → A S fun _ => 1
  /-- weights are carried back along a reading of the outcomes: let each plan `j` of `T` stand for a
  plan `f j` of `S`, and read each outcome `y` of `S` as an outcome `g y` of `T`; if all that `f j`
  can lead to is read as something that `j` can lead to, with at most the same weight, then the
  weights on `S` are admissible -/
  relabel : ∀ {S T : Situation} {b : S.Out → ℝ} {b' : T.Out → ℝ} (f : T.menu.Opt → S.menu.Opt)
    (g : S.Out → T.Out), A T b' → (∀ y, 0 ≤ b y) →
      (∀ j y, S.menu.law (f j) y ≠ 0 → T.menu.law j (g y) ≠ 0 ∧ b' (g y) ≤ b y) → A S b
  /-- for two situations one after the other, products of admissible weights are admissible -/
  pair : ∀ {S T : Situation} {b : S.Out → ℝ} {b' : T.Out → ℝ}, A S b → A T b' →
    A (S.andThen T) fun z => b z.1 * b' z.2
  /-- and all admissible weights come from admissible weights `m` on the first situation and, after
  each outcome with a weight that is not 0, admissible weights on the second -/
  split : ∀ {S T : Situation} {b : S.Out × T.Out → ℝ}, S.Ok → T.Ok → A (S.andThen T) b →
    ∃ m : S.Out → ℝ, A S m ∧ ∀ y, m y = 0 ∨ A T fun z => b (y, z) / m y
  /-- for a choice between two situations, admissible weights are put together with two shares that
  add up to 1 -/
  join : ∀ {S T : Situation} {b : S.Out → ℝ} {b' : T.Out → ℝ} {l m : ℝ}, A S b → A T b' →
    0 ≤ l → 0 ≤ m → l + m = 1 →
      A (S.choice T) (Sum.elim (fun y => l * b y) fun y => m * b' y)
  /-- and all admissible weights come from two such shares -/
  part : ∀ {S T : Situation} {b : S.Out ⊕ T.Out → ℝ}, S.Ok → T.Ok → A (S.choice T) b →
    ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ l + m = 1 ∧ (l = 0 ∨ A S fun y => b (Sum.inl y) / l) ∧
      (m = 0 ∨ A T fun y => b (Sum.inr y) / m)
  /-- for a seen lot, weights that are admissible in each case are admissible -/
  ofLot : ∀ {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Situation} {b : (Σ c, (S c).Out) → ℝ},
    (∀ c, 0 < γ c) → (∀ c, A (S c) fun y => b ⟨c, y⟩) → A (lot γ S) b

variable {A : ∀ S : Situation, (S.Out → ℝ) → Prop} {ρ s : ℝ}

/-- how much an outcome adds to the loss at the weight 1: its volume, raised by its delay.

* `ρ`: minus the order of the mean after a seen lot, meant to be positive
* `s`: the rate of the delays
* `S`: the situation
* `y`: the outcome

The result is a number. -/
noncomputable def lossWeight (ρ s : ℝ) (S : Situation) (y : S.Out) : ℝ :=
  S.vol y * 2 ^ (ρ * (s * S.delay y))

/-- the sum that belongs to weights on the outcomes: `∑_y w_y b_y^(1 + ρ)`.

* `ρ`: minus the order of the mean after a seen lot, meant to be positive
* `s`: the rate of the delays
* `S`: the situation
* `b`: the weights

The result is a number. -/
noncomputable def weightSum (ρ s : ℝ) (S : Situation) (b : S.Out → ℝ) : ℝ :=
  ∑ y, lossWeight ρ s S y * b y ^ (1 + ρ)

/-- **the loss of a situation:** the greatest lower bound of the sums over the admissible weights.

* `A`: which weights are admissible
* `ρ`: minus the order of the mean after a seen lot, meant to be positive
* `s`: the rate of the delays
* `S`: the situation

The result is a number. -/
noncomputable def weightLoss (A : ∀ S : Situation, (S.Out → ℝ) → Prop) (ρ s : ℝ)
    (S : Situation) : ℝ :=
  ⨅ b : {b : S.Out → ℝ // A S b}, weightSum ρ s S b.1

/-- **the power that belongs to admissible weights:** `−1/ρ` times the logarithm of the loss to the
base 2.

* `A`: which weights are admissible
* `ρ`: minus the order of the mean after a seen lot, meant to be positive
* `s`: the rate of the delays
* `S`: the situation

The result is a number, in bits. -/
noncomputable def weightPower (A : ∀ S : Situation, (S.Out → ℝ) → Prop) (ρ s : ℝ)
    (S : Situation) : ℝ :=
  -(1 / ρ) * Real.logb 2 (weightLoss A ρ s S)

/-- what an outcome adds is positive.

* `hS`: `S.Ok`
* `ρ`: minus the order of the mean after a seen lot
* `s`: the rate of the delays
* `S`: the situation (implicit), with `hS`: its laws
* `y`: the outcome

The result is the inequality. -/
theorem lossWeight_pos (ρ s : ℝ) {S : Situation} (hS : S.Ok) (y : S.Out) :
    0 < lossWeight ρ s S y :=
  mul_pos (hS.vol y) (Real.rpow_pos_of_pos two_pos _)

/-- the sum is not negative.

* `hS`, `hb`: `S.Ok`; `∀ (y : S.Out), 0 ≤ b y`
* `ρ`: minus the order of the mean after a seen lot
* `s`: the rate of the delays
* `S`: the situation (implicit), with `hS`: its laws
* `b`: the weights (implicit), with `hb`: not negative

The result is the inequality. -/
theorem weightSum_nonneg (ρ s : ℝ) {S : Situation} (hS : S.Ok) {b : S.Out → ℝ}
    (hb : ∀ y, 0 ≤ b y) : 0 ≤ weightSum ρ s S b :=
  Finset.sum_nonneg fun y _ =>
    mul_nonneg (lossWeight_pos ρ s hS y).le (Real.rpow_nonneg (hb y) _)

/-- the sum for weights that are all changed by one factor.

* `hb`, `hl`: `∀ (y : S.Out), 0 ≤ b y`; `0 ≤ l`
* `ρ`: minus the order of the mean after a seen lot
* `s`: the rate of the delays
* `S`: the situation (implicit)
* `b`: the weights (implicit), with `hb`: not negative
* `l`: the factor (implicit), with `hl`: not negative

The result is the equation. -/
theorem weightSum_smul (ρ s : ℝ) {S : Situation} {b : S.Out → ℝ} (hb : ∀ y, 0 ≤ b y) {l : ℝ}
    (hl : 0 ≤ l) : weightSum ρ s S (fun y => l * b y) = l ^ (1 + ρ) * weightSum ρ s S b := by
  rw [weightSum, weightSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by
    rw [Real.mul_rpow hl (hb y)]
    ring

/-- the loss is at most the sum for admissible weights.

* `hA`, `hS`, `h`: `GoalFree.WeightRule A`; `S.Ok`; `A S b`
* `A`: which weights are admissible (implicit), with `hA`: it fits the ways in which situations are
  put together
* `ρ`, `s`: minus the order of the mean after a seen lot, and the rate of the delays (implicit)
* `S`: the situation (implicit), with `hS`: its laws
* `b`: the weights (implicit), with `h`: admissible

The result is the inequality. -/
theorem WeightRule.loss_le (hA : WeightRule A) {S : Situation} (hS : S.Ok) {b : S.Out → ℝ}
    (h : A S b) : weightLoss A ρ s S ≤ weightSum ρ s S b :=
  ciInf_le (f := fun b : {b : S.Out → ℝ // A S b} => weightSum ρ s S b.1)
    ⟨0, fun _ ⟨b, e⟩ => e ▸ weightSum_nonneg ρ s hS (hA.nonneg b.2)⟩ ⟨b, h⟩

/-- what is at most the sum for all admissible weights is at most the loss.

* `hA`, `hS`: `GoalFree.WeightRule A`; `S.Ok`
* `h`: `∀ (b : S.Out → ℝ), A S b → c ≤ GoalFree.weightSum ρ s S b`
* `A`: which weights are admissible (implicit), with `hA`: it fits the ways in which situations are
  put together
* `ρ`, `s`: minus the order of the mean after a seen lot, and the rate of the delays (implicit)
* `S`: the situation (implicit), with `hS`: its laws
* `c`: the lower bound (implicit), with `h`: the property

The result is the inequality. -/
theorem WeightRule.le_loss (hA : WeightRule A) {S : Situation} (hS : S.Ok) {c : ℝ}
    (h : ∀ b, A S b → c ≤ weightSum ρ s S b) : c ≤ weightLoss A ρ s S :=
  have : Nonempty {b : S.Out → ℝ // A S b} := ⟨⟨_, hA.one hS⟩⟩
  le_ciInf fun b => h b.1 b.2

/-- some admissible weights come as near to the loss as one likes.

* `hA`, `hS`, `h`: `GoalFree.WeightRule A`; `S.Ok`; `0 < ε`
* `A`: which weights are admissible (implicit), with `hA`: it fits the ways in which situations are
  put together
* `ρ`: minus the order of the mean after a seen lot
* `s`: the rate of the delays
* `S`: the situation (implicit), with `hS`: its laws
* `ε`: how near (implicit), with `h`: positive

The result is the existence of the weights. -/
theorem WeightRule.exists_lt (hA : WeightRule A) (ρ s : ℝ) {S : Situation} (hS : S.Ok) {ε : ℝ}
    (h : 0 < ε) : ∃ b, A S b ∧ weightSum ρ s S b < weightLoss A ρ s S + ε := by
  have : Nonempty {b : S.Out → ℝ // A S b} := ⟨⟨_, hA.one hS⟩⟩
  obtain ⟨b, hb⟩ := exists_lt_of_ciInf_lt (show (⨅ b : {b : S.Out → ℝ // A S b},
    weightSum ρ s S b.1) < weightLoss A ρ s S + ε from lt_add_of_pos_right _ h)
  exact ⟨b.1, b.2, hb⟩

/-- the loss is positive, since the weights add up to at least 1.

* `hA`, `h0`, `hS`: `GoalFree.WeightRule A`; `0 < ρ`; `S.Ok`
* `A`: which weights are admissible (implicit), with `hA`: it fits the ways in which situations are
  put together
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem WeightRule.loss_pos (hA : WeightRule A) (h0 : 0 < ρ) (s : ℝ) {S : Situation} (hS : S.Ok) :
    0 < weightLoss A ρ s S := by
  classical
  have ne : (Finset.univ : Finset S.Out).Nonempty := by
    by_contra h
    have := hA.large hS (hA.one hS)
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at this
    exact absurd this (by norm_num)
  obtain ⟨y0, -, hy0⟩ := Finset.exists_min_image Finset.univ (lossWeight ρ s S) ne
  have n0 : (0 : ℝ) < Fintype.card S.Out := by
    exact_mod_cast Finset.card_pos.2 ne
  refine lt_of_lt_of_le (mul_pos (lossWeight_pos ρ s hS y0)
    (Real.rpow_pos_of_pos (one_div_pos.2 n0) (1 + ρ))) (hA.le_loss hS fun b hb => ?_)
  obtain ⟨y, -, hy⟩ : ∃ y ∈ Finset.univ, 1 / (Fintype.card S.Out : ℝ) ≤ b y := by
    refine Finset.exists_le_of_sum_le ne ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one_div_cancel n0.ne']
    exact hA.large hS hb
  refine le_trans ?_ (Finset.single_le_sum (f := fun y => lossWeight ρ s S y * b y ^ (1 + ρ))
    (fun z _ => mul_nonneg (lossWeight_pos ρ s hS z).le (Real.rpow_nonneg (hA.nonneg hb z) _))
    (Finset.mem_univ y))
  exact mul_le_mul (hy0 y (Finset.mem_univ y))
    (Real.rpow_le_rpow (one_div_pos.2 n0).le hy (by linarith))
    (Real.rpow_nonneg (one_div_pos.2 n0).le _) (lossWeight_pos ρ s hS y).le

/-- the loss is `2^(−ρ X)` for the power `X`.

* `hA`, `h0`, `hS`: `GoalFree.WeightRule A`; `0 < ρ`; `S.Ok`
* `A`: which weights are admissible (implicit), with `hA`: it fits the ways in which situations are
  put together
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays
* `S`: the situation (implicit), with `hS`: its laws

The result is the equation. -/
theorem WeightRule.two_rpow (hA : WeightRule A) (h0 : 0 < ρ) (s : ℝ) {S : Situation} (hS : S.Ok) :
    (2 : ℝ) ^ (-ρ * weightPower A ρ s S) = weightLoss A ρ s S := by
  rw [weightPower, ← mul_assoc, neg_mul_neg, mul_one_div_cancel h0.ne', one_mul,
    Real.rpow_logb two_pos (by norm_num) (hA.loss_pos h0 s hS)]

/-- **after a seen lot the loss is the mean of the losses.**

* `[Fintype C]`: `C` is finite
* `hA`, `hγ`, `hγ1`, `hS`: `GoalFree.WeightRule A`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c :
  C), (S c).Ok`
* `A`: which weights are admissible (implicit), with `hA`: it fits the ways in which situations are
  put together
* `ρ`: minus the order of the mean after a seen lot
* `s`: the rate of the delays
* `C`: the cases of the lot (implicit)
* `γ`: their chances (implicit), with `hγ`, `hγ1`: positive, adding up to 1
* `S`: the situation in each case (implicit), with `hS`: their laws

The result is the equation. -/
theorem WeightRule.loss_lot (hA : WeightRule A) (ρ s : ℝ) {C : Type} [Fintype C]
    {γ : C → ℝ} {S : C → Situation} (hγ : ∀ c, 0 < γ c) (hγ1 : ∑ c, γ c = 1)
    (hS : ∀ c, (S c).Ok) :
    weightLoss A ρ s (lot γ S) = ∑ c, γ c * weightLoss A ρ s (S c) := by
  have e : ∀ b : (Σ c, (S c).Out) → ℝ, weightSum ρ s (lot γ S) b
      = ∑ c, γ c * weightSum ρ s (S c) fun y => b ⟨c, y⟩ := fun b => by
    refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun c _ => ?_)
    rw [weightSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    show γ c * (S c).vol y * 2 ^ (ρ * (s * (S c).delay y)) * b ⟨c, y⟩ ^ (1 + ρ) = _
    rw [lossWeight]
    ring
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (hA.le_loss (ok_lot hγ hγ1 hS) fun b hb => ?_)
  · choose b hb hb' using fun c => hA.exists_lt ρ s (hS c) hε
    refine (hA.loss_le (ok_lot hγ hγ1 hS)
      (hA.ofLot (b := fun w => b w.1 w.2) hγ hb)).trans ?_
    rw [e]
    calc _ ≤ ∑ c, γ c * (weightLoss A ρ s (S c) + ε) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hb' c).le (hγ c).le
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hγ1, one_mul]
  · refine le_trans ?_ (e b).ge
    exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hA.loss_le (hS c)
      (hA.relabel (S := S c) (T := lot γ S) (fun f => f c) (fun y => ⟨c, y⟩) hb
        (fun y => hA.nonneg hb _) fun f y hy => ⟨mul_ne_zero (hγ c).ne' hy, le_rfl⟩)) (hγ c).le

/-- **for two situations one after the other the losses are multiplied.**

* `hA`, `h0`, `hS`, `hT`: `GoalFree.WeightRule A`; `0 < ρ`; `S.Ok`; `T.Ok`
* `A`: which weights are admissible (implicit), with `hA`: it fits the ways in which situations are
  put together
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws

The result is the equation. -/
theorem WeightRule.loss_andThen (hA : WeightRule A) (h0 : 0 < ρ) (s : ℝ) {S T : Situation}
    (hS : S.Ok) (hT : T.Ok) :
    weightLoss A ρ s (S.andThen T) = weightLoss A ρ s S * weightLoss A ρ s T := by
  have t0 : 1 + ρ ≠ 0 := by positivity
  have e : ∀ b : S.Out × T.Out → ℝ, weightSum ρ s (S.andThen T) b
      = ∑ y, lossWeight ρ s S y * weightSum ρ s T fun z => b (y, z) := fun b => by
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun y _ => ?_)
    rw [weightSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    show S.vol y * T.vol z * 2 ^ (ρ * (s * (S.delay y + T.delay z))) * b (y, z) ^ (1 + ρ) = _
    rw [lossWeight, lossWeight, mul_add, mul_add, Real.rpow_add two_pos]
    ring
  have S0 := hA.loss_pos h0 s hS
  have T0 := hA.loss_pos h0 s hT
  refine le_antisymm ?_ (hA.le_loss (hS.andThen hT) fun b hb => ?_)
  · have one : ∀ b b', A S b → A T b' →
        weightLoss A ρ s (S.andThen T) ≤ weightSum ρ s S b * weightSum ρ s T b' :=
      fun b b' hb hb' => by
        refine (hA.loss_le (hS.andThen hT) (hA.pair hb hb')).trans (le_of_eq ((e _).trans ?_))
        rw [weightSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [weightSum_smul ρ s (hA.nonneg hb') (hA.nonneg hb y)]
        ring
    have two : ∀ b, A S b →
        weightLoss A ρ s (S.andThen T) ≤ weightSum ρ s S b * weightLoss A ρ s T := fun b hb => by
      have b0 : 0 < weightSum ρ s S b := S0.trans_le (hA.loss_le hS hb)
      rw [mul_comm, ← div_le_iff₀ b0]
      exact hA.le_loss hT fun b' hb' => by
        rw [div_le_iff₀ b0, mul_comm]
        exact one b b' hb hb'
    rw [← div_le_iff₀ T0]
    exact hA.le_loss hS fun b hb => by
      rw [div_le_iff₀ T0]
      exact two b hb
  · obtain ⟨m, hm, h⟩ := hA.split hS hT hb
    refine le_trans ?_ (e b).ge
    calc _ ≤ weightSum ρ s S m * weightLoss A ρ s T :=
          mul_le_mul_of_nonneg_right (hA.loss_le hS hm) T0.le
      _ = ∑ y, lossWeight ρ s S y * (m y ^ (1 + ρ) * weightLoss A ρ s T) := by
          rw [weightSum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
      _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_
          (lossWeight_pos ρ s hS y).le
    rcases h y with h | h
    · rw [h, Real.zero_rpow t0, zero_mul]
      exact weightSum_nonneg ρ s hT fun z => hA.nonneg hb _
    · by_cases m0 : m y = 0
      · rw [m0, Real.zero_rpow t0, zero_mul]
        exact weightSum_nonneg ρ s hT fun z => hA.nonneg hb _
      refine (mul_le_mul_of_nonneg_left (hA.loss_le hT h)
        (Real.rpow_nonneg (hA.nonneg hm y) _)).trans (le_of_eq ?_)
      rw [← weightSum_smul ρ s (hA.nonneg h) (hA.nonneg hm y)]
      exact congrArg _ (funext fun z => mul_div_cancel₀ _ m0)

/-- **over a choice between two situations the numbers of options add up**, written with the losses.
The best shares of the two are in the proportion of their numbers of options (`share_min`).

* `hA`, `h0`, `hS`, `hT`: `GoalFree.WeightRule A`; `0 < ρ`; `S.Ok`; `T.Ok`
* `A`: which weights are admissible (implicit), with `hA`: it fits the ways in which situations are
  put together
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws

The result is the equation. -/
theorem WeightRule.loss_choice (hA : WeightRule A) (h0 : 0 < ρ) (s : ℝ) {S T : Situation}
    (hS : S.Ok) (hT : T.Ok) :
    weightLoss A ρ s (S.choice T) ^ (-(1 / ρ))
      = weightLoss A ρ s S ^ (-(1 / ρ)) + weightLoss A ρ s T ^ (-(1 / ρ)) := by
  have t0 : 1 + ρ ≠ 0 := by positivity
  have t0' : 0 ≤ 1 + ρ := by positivity
  have S0 := hA.loss_pos h0 s hS
  have T0 := hA.loss_pos h0 s hT
  have e : ∀ b : S.Out ⊕ T.Out → ℝ, weightSum ρ s (S.choice T) b
      = weightSum ρ s S (fun y => b (Sum.inl y)) + weightSum ρ s T fun y => b (Sum.inr y) :=
    fun b => Fintype.sum_sum_type _
  have hs : -(1 / ρ) = 1 / (1 - (1 + ρ)) := by
    rw [sub_add_cancel_left, one_div, one_div, inv_neg]
  obtain ⟨low, at_⟩ := share_min (by linarith : 1 < 1 + ρ) hs S0 T0
  have P : 0 < weightLoss A ρ s S ^ (-(1 / ρ)) := Real.rpow_pos_of_pos S0 _
  have Q : 0 < weightLoss A ρ s T ^ (-(1 / ρ)) := Real.rpow_pos_of_pos T0 _
  have key : weightLoss A ρ s (S.choice T)
      = (weightLoss A ρ s S ^ (-(1 / ρ)) + weightLoss A ρ s T ^ (-(1 / ρ))) ^ (1 / -(1 / ρ)) := by
    refine le_antisymm ?_ (hA.le_loss (hS.choice hT) fun b hb => ?_)
    · rw [← at_]
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨b, hb, hb'⟩ := hA.exists_lt ρ s hS (half_pos hε)
      obtain ⟨b', hb1, hb1'⟩ := hA.exists_lt ρ s hT (half_pos hε)
      have l0 := (div_pos P (add_pos P Q)).le
      have m0 := (div_pos Q (add_pos P Q)).le
      have lm : weightLoss A ρ s S ^ (-(1 / ρ))
            / (weightLoss A ρ s S ^ (-(1 / ρ)) + weightLoss A ρ s T ^ (-(1 / ρ)))
          + weightLoss A ρ s T ^ (-(1 / ρ))
            / (weightLoss A ρ s S ^ (-(1 / ρ)) + weightLoss A ρ s T ^ (-(1 / ρ))) = 1 := by
        rw [← add_div, div_self (add_pos P Q).ne']
      refine (hA.loss_le (hS.choice hT) (hA.join hb hb1 l0 m0 lm)).trans ((e _).le.trans ?_)
      generalize weightLoss A ρ s S ^ (-(1 / ρ))
        / (weightLoss A ρ s S ^ (-(1 / ρ)) + weightLoss A ρ s T ^ (-(1 / ρ))) = l at *
      generalize weightLoss A ρ s T ^ (-(1 / ρ))
        / (weightLoss A ρ s S ^ (-(1 / ρ)) + weightLoss A ρ s T ^ (-(1 / ρ))) = m at *
      have h1 := weightSum_smul ρ s (hA.nonneg hb) l0
      have h2 := weightSum_smul ρ s (hA.nonneg hb1) m0
      refine (add_le_add h1.le h2.le).trans ?_
      have l1 : l ^ (1 + ρ) ≤ 1 := Real.rpow_le_one l0 (by linarith) t0'
      have m1 : m ^ (1 + ρ) ≤ 1 := Real.rpow_le_one m0 (by linarith) t0'
      have l2 : 0 ≤ l ^ (1 + ρ) := Real.rpow_nonneg l0 _
      have m2 : 0 ≤ m ^ (1 + ρ) := Real.rpow_nonneg m0 _
      nlinarith [mul_le_mul_of_nonneg_left hb'.le l2, mul_le_mul_of_nonneg_left hb1'.le m2,
        mul_le_mul_of_nonneg_right l1 (half_pos hε).le,
        mul_le_mul_of_nonneg_right m1 (half_pos hε).le]
    · obtain ⟨l, m, l0, m0, lm, h1, h2⟩ := hA.part hS hT hb
      refine (low l m l0 m0 lm).trans (le_trans ?_ (e b).ge)
      have one : ∀ {U : Situation} (_ : U.Ok) {x : U.Out → ℝ} (_ : ∀ y, 0 ≤ x y) {k : ℝ}
          (_ : 0 ≤ k) (_ : k = 0 ∨ A U fun y => x y / k),
          k ^ (1 + ρ) * weightLoss A ρ s U ≤ weightSum ρ s U x := fun {U} hU {x} hx {k} hk h => by
        rcases eq_or_lt_of_le hk with h' | h'
        · rw [← h', Real.zero_rpow t0, zero_mul]
          exact weightSum_nonneg ρ s hU hx
        · have h := h.resolve_left h'.ne'
          refine (mul_le_mul_of_nonneg_left (hA.loss_le hU h)
            (Real.rpow_nonneg hk _)).trans (le_of_eq ?_)
          rw [← weightSum_smul ρ s (hA.nonneg h) hk]
          exact congrArg _ (funext fun z => mul_div_cancel₀ _ h'.ne')
      exact add_le_add (one hS (fun y => hA.nonneg hb _) l0 h1)
        (one hT (fun y => hA.nonneg hb _) m0 h2)
  rw [key, ← Real.rpow_mul (add_pos P Q).le, one_div_mul_cancel (neg_ne_zero.2
    (one_div_pos.2 h0).ne'), Real.rpow_one]

/-- **what happens after an outcome without being steered does not raise the power.** From weights
`b` for what comes later one gets weights for the outcomes before: for each outcome the mean of
order `1 + ρ` of the weights of what can follow. It is at least the weight of something that can
follow.

* `hA`, `h0`, `hs`: `GoalFree.WeightRule A`; `0 < ρ`; `0 ≤ s`
* `A`: which weights are admissible (implicit), with `hA`: it fits the ways in which situations are
  put together
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays (implicit), with `hs`: not negative

The result is the axiom. -/
theorem WeightRule.unsteered (hA : WeightRule A) (h0 : 0 < ρ) (hs : 0 ≤ s) :
    AxiomUnsteered (weightPower A ρ s) := fun S Ω _ κ d hS hκ hz hd => by
  classical
  have t0 : 0 < 1 + ρ := by positivity
  have hN := hS.noise hκ hz hd
  rw [← loss_le_iff h0, hA.two_rpow h0 s hS, hA.two_rpow h0 s hN]
  refine hA.le_loss hN fun b hb => ?_
  have b0 := hA.nonneg hb
  have nn : ∀ y z, 0 ≤ κ y z * b z ^ (1 + ρ) := fun y z =>
    mul_nonneg (hκ.1 y z) (Real.rpow_nonneg (b0 z) _)
  have g : ∀ y, ∃ z, κ y z ≠ 0 ∧ b z ≤ (∑ z, κ y z * b z ^ (1 + ρ)) ^ (1 / (1 + ρ)) := fun y => by
    have ne : (Finset.univ.filter fun z => κ y z ≠ 0).Nonempty := by
      by_contra h
      have := hκ.2 y
      rw [Finset.sum_eq_zero fun z _ => by
        by_contra h'
        exact h ⟨z, by simpa using h'⟩] at this
      exact zero_ne_one this
    obtain ⟨z, hz, h⟩ := Finset.exists_min_image _ b ne
    refine ⟨z, (Finset.mem_filter.1 hz).2, ?_⟩
    rw [one_div]
    refine (Real.le_rpow_inv_iff_of_pos (b0 z) (Finset.sum_nonneg fun z _ => nn y z) t0).2 ?_
    calc b z ^ (1 + ρ) = ∑ z', κ y z' * b z ^ (1 + ρ) := by rw [← Finset.sum_mul, hκ.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun z' _ => by
        by_cases k0 : κ y z' = 0
        · rw [k0, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (b0 z)
            (h z' (Finset.mem_filter.2 ⟨Finset.mem_univ _, k0⟩)) t0.le) (hκ.1 y z')
  choose g hg hg' using g
  refine (hA.loss_le hS (hA.relabel (S := S) (T := S.noise κ d) id g hb
    (fun y => Real.rpow_nonneg (Finset.sum_nonneg fun z _ => nn y z) _) fun i y hy =>
      ⟨?_, hg' y⟩)).trans ?_
  · refine ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (mul_nonneg ((hS.menu i).1 y) (hκ.1 y (g y)))
      (mul_ne_zero hy (hg y)).symm) ?_)
    exact Finset.single_le_sum (f := fun ω => S.menu.law i ω * κ ω (g y))
      (fun ω _ => mul_nonneg ((hS.menu i).1 ω) (hκ.1 ω _)) (Finset.mem_univ y)
  · calc _ = ∑ y, ∑ z, lossWeight ρ s S y * (κ y z * b z ^ (1 + ρ)) :=
          Finset.sum_congr rfl fun y _ => by
            rw [← Real.rpow_mul (Finset.sum_nonneg fun z _ => nn y z),
              one_div_mul_cancel t0.ne', Real.rpow_one, Finset.mul_sum]
      _ = ∑ z, ∑ y, lossWeight ρ s S y * (κ y z * b z ^ (1 + ρ)) := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun z _ => ?_
    show _ ≤ (∑ y, S.vol y * κ y z) * 2 ^ (ρ * (s * d z)) * b z ^ (1 + ρ)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    by_cases k0 : κ y z = 0
    · simp [k0]
    · have h2 : (2 : ℝ) ^ (ρ * (s * S.delay y)) ≤ 2 ^ (ρ * (s * d z)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hd y z k0) hs) h0.le)
      calc _ = S.vol y * κ y z * b z ^ (1 + ρ) * 2 ^ (ρ * (s * S.delay y)) := by
            rw [lossWeight]
            ring
        _ ≤ S.vol y * κ y z * b z ^ (1 + ρ) * 2 ^ (ρ * (s * d z)) :=
            mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg (hS.vol y).le (hκ.1 y z))
              (Real.rpow_nonneg (b0 z) _))
        _ = _ := by ring

/-- **admissible weights give a metric for which only counts what is possible.**

* `hA`, `h0`, `hs`: `GoalFree.WeightRule A`; `0 < ρ`; `0 ≤ s`
* `A`: which weights are admissible (implicit), with `hA`: it fits the ways in which situations are
  put together
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays (implicit), with `hs`: not negative

The result: the power meets the axioms on options, after a seen lot it takes the mean of order `−ρ`,
and only counts which outcomes each plan can lead to. -/
theorem WeightRule.axioms (hA : WeightRule A) (h0 : 0 < ρ) (hs : 0 ≤ s) :
    OptionAxioms (weightPower A ρ s) ∧ AxiomSeenLotMean (-ρ) (weightPower A ρ s) ∧
      AxiomOnlyPossible (weightPower A ρ s) := by
  classical
  refine ⟨⟨hA.unsteered h0 hs, fun Ω _ v d M L hv hd hM hL h => ?_, fun S Ω _ v d hS hv hd => ?_,
    fun S T hS hT => ?_, fun S T hS hT => ?_⟩, fun C _ γ S hγ hγ1 hS => ?_, fun S L hS hL h => ?_⟩
  · have hm : (⟨Ω, M, v, d⟩ : Situation).Ok := ⟨hM, hv, hd⟩
    have hl : (⟨Ω, L, v, d⟩ : Situation).Ok := ⟨hL, hv, hd⟩
    have f : ∀ i, ∃ j, ∀ y, L.law j y ≠ 0 → M.law i y ≠ 0 := fun i => by
      obtain ⟨r, r0, r1, hr⟩ := h i
      obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
        by_contra h'
        push Not at h'
        rw [Finset.sum_eq_zero fun j _ => h' j] at r1
        exact zero_ne_one r1
      refine ⟨j, fun y hy => ?_⟩
      rw [hr]
      exact ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne (mul_nonneg (r0 j) ((hL j).1 y))
        (mul_ne_zero hj hy).symm) (Finset.single_le_sum (f := fun j => r j * L.law j y)
          (fun j _ => mul_nonneg (r0 j) ((hL j).1 y)) (Finset.mem_univ j)))
    choose f hf using f
    rw [← loss_le_iff h0, hA.two_rpow h0 s hl, hA.two_rpow h0 s hm]
    exact hA.le_loss hm fun b hb => by
      have b0 := hA.nonneg hb
      exact hA.loss_le hl (hA.relabel (S := ⟨Ω, L, v, d⟩) (T := ⟨Ω, M, v, d⟩) f id hb b0
        fun i y hy => ⟨hf i y hy, le_rfl⟩)
  · have hI := hS.idle hv hd
    obtain ⟨i0⟩ : Nonempty S.menu.Opt := S.menu.ne
    obtain ⟨y0⟩ : Nonempty S.Out := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := (hS.menu i0).2
      rw [Finset.univ_eq_empty, Finset.sum_empty] at this
      exact zero_ne_one this
    have e : ∀ b : S.Out ⊕ Ω → ℝ, weightSum ρ s (S.idle v d) b
        = weightSum ρ s S (fun y => b (Sum.inl y)) + ∑ z, v z * 2 ^ (ρ * (s * d z))
          * b (Sum.inr z) ^ (1 + ρ) := fun b => Fintype.sum_sum_type _
    have eq : weightLoss A ρ s (S.idle v d) = weightLoss A ρ s S := by
      refine le_antisymm (hA.le_loss hS fun b hb => ?_) (hA.le_loss hI fun b hb => ?_)
      · refine (hA.loss_le hI (b := Sum.elim b fun _ => 0) (hA.relabel (S := S.idle v d) (T := S) id
          (Sum.elim id fun _ => y0) hb (fun y => ?_) fun i y hy => ?_)).trans ?_
        · rcases y with y | z
          · exact hA.nonneg hb y
          · exact le_rfl
        · rcases y with y | z
          · exact ⟨hy, le_rfl⟩
          · exact absurd rfl hy
        · refine ((e _).trans ?_).le
          rw [Finset.sum_eq_zero fun z _ => ?_, add_zero]
          · rfl
          · show v z * 2 ^ (ρ * (s * d z)) * (0 : ℝ) ^ (1 + ρ) = 0
            rw [Real.zero_rpow (by positivity), mul_zero]
      · refine (hA.loss_le hS (hA.relabel (S := S) (T := S.idle v d) id Sum.inl hb
          (fun y => hA.nonneg hb _) fun i y hy => ⟨hy, le_rfl⟩)).trans (le_trans ?_ (e b).ge)
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (hv z).le
          (Real.rpow_pos_of_pos two_pos _).le) (Real.rpow_nonneg (hA.nonneg hb _) _))
    rw [weightPower, eq, weightPower]
  · rw [weightPower, hA.loss_andThen h0 s hS hT, Real.logb_mul (hA.loss_pos h0 s hS).ne'
      (hA.loss_pos h0 s hT).ne', mul_add, weightPower, weightPower]
  · have two : ∀ {U : Situation}, U.Ok → (2 : ℝ) ^ weightPower A ρ s U
        = weightLoss A ρ s U ^ (-(1 / ρ)) := fun {U} hU => by
      rw [weightPower, mul_comm, Real.rpow_mul two_pos.le,
        Real.rpow_logb two_pos (by norm_num) (hA.loss_pos h0 s hU)]
    rw [two (hS.choice hT), two hS, two hT]
    exact hA.loss_choice h0 s hS hT
  · rw [hA.two_rpow h0 s (ok_lot hγ hγ1 hS), hA.loss_lot ρ s hγ hγ1 hS]
    exact Finset.sum_congr rfl fun c _ => by rw [hA.two_rpow h0 s (hS c)]
  · have hS' : (⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩ : Situation).Ok := ⟨hL, hS.vol, hS.delay⟩
    have eq : weightLoss A ρ s ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩ = weightLoss A ρ s S :=
      le_antisymm
        (hA.le_loss hS fun b hb => by
          have b0 := hA.nonneg hb
          exact hA.loss_le hS' (hA.relabel (S := ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩) (T := S)
            id id hb b0 fun i y hy => ⟨fun h' => hy ((h i y).2 h'), le_rfl⟩))
        (hA.le_loss hS' fun b hb => by
          have b0 := hA.nonneg hb
          exact hA.loss_le hS (hA.relabel (S := S)
            (T := ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩) id id hb b0
            fun i y hy => ⟨fun h' => hy ((h i y).1 h'), le_rfl⟩))
    rw [weightPower, eq, weightPower]

end GoalFree

end SafeAgents
