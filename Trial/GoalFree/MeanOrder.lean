import Trial.GoalFree.BetweenEnds
import Trial.GoalFree.UniqueBelow
import Trial.GoalFree.UniqueAbove
import Trial.GoalFree.BitsChoice

/-!
# Which orders the mean after a seen lot can have (trial, for review)

`AxiomSeenLotMean β X`: after a lot that is seen, the number of options `2^X` is the mean of order
`β` of the numbers after its results (`Between.lean`). Two facts on the order, for metrics that meet
the shared axioms and for which options add up:

* `order_le_one`: it is at most 1;
* `order_unique`: a metric has at most one positive order. The mean in bits counts as the order 0; a
  metric that takes it has no other order (`not_mean_of_bits`).

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {β β' : ℝ}

/-! ### The free choice between two outcomes, once and many times -/

/-- **the free choice between two sure outcomes of volume 1 is worth one bit**, if options add up.

* `hX`, `ho`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomOptionsAdd X`
* `X`: the metric (implicit), with `hX`: the shared axioms, `ho`: options add up

The result is the equation. -/
theorem freeChoice_bool (hX : AxiomsShared X) (ho : AxiomOptionsAdd X) :
    X (freeChoice Bool) = 1 := by
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  have e : X (freeChoice Bool) = X ((sure 1 0).choice (sure 1 0)) := by
    refine eq_of_relabel hX (o1.choice o1) (ok_freeChoice Bool) Equiv.boolEquivPUnitSumPUnit.symm
      ?_ ?_ ?_ ?_
    · rintro (y | y) <;> rfl
    · rintro (y | y) <;> rfl
    · intro (i : Bool)
      refine ⟨Equiv.boolEquivPUnitSumPUnit i, ?_⟩
      rcases i with _ | _ <;> rintro (y | y)
      · exact pickOne_law_self (B := Bool) false
      · exact pickOne_law_ne (B := Bool) (show true ≠ false by decide)
      · exact pickOne_law_ne (B := Bool) (show false ≠ true by decide)
      · exact pickOne_law_self (B := Bool) true
    · intro (i : Unit ⊕ Unit)
      refine ⟨Equiv.boolEquivPUnitSumPUnit.symm i, ?_⟩
      rcases i with i | i <;> rintro (y | y)
      · exact (pickOne_law_self (B := Bool) false).symm
      · exact (pickOne_law_ne (B := Bool) (show true ≠ false by decide)).symm
      · exact (pickOne_law_ne (B := Bool) (show false ≠ true by decide)).symm
      · exact (pickOne_law_self (B := Bool) true).symm
  have h := ho (sure 1 0) (sure 1 0) o1 o1
  rw [← e, sureWorld_of hX, Real.rpow_zero, one_add_one_eq_two] at h
  have h1 := congrArg (Real.logb 2) h
  rwa [Real.logb_rpow two_pos (by norm_num), Real.logb_self_eq_one one_lt_two] at h1

/-- `n` free choices between two sure outcomes, one after the other: all outcomes have volume 1 and
no delay, and there are `2^n` of them.

* `n`: how many choices

The result is the conjunction of the three facts. -/
theorem copies_freeChoice (n : ℕ) : (∀ z, (copies (freeChoice Bool) n).vol z = 1) ∧
    (∀ z, (copies (freeChoice Bool) n).delay z = 0) ∧
      ∑ _z : (copies (freeChoice Bool) n).Out, (1 : ℝ) = 2 ^ n := by
  induction n with
  | zero =>
    refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
    show ∑ _z : Unit, (1 : ℝ) = 2 ^ 0
    simp
  | succ n ih =>
    refine ⟨fun z => ?_, fun z => ?_, ?_⟩
    · show (copies (freeChoice Bool) n).vol z.1 * 1 = 1
      rw [ih.1, mul_one]
    · show (copies (freeChoice Bool) n).delay z.1 + 0 = 0
      rw [ih.2.1, add_zero]
    · show ∑ _z : (copies (freeChoice Bool) n).Out × Bool, (1 : ℝ) = 2 ^ (n + 1)
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun _ _ => ?_ : _ = ∑ _x, (1 : ℝ) * 2).trans ?_
      · rw [Fintype.sum_bool]
        norm_num
      · rw [← Finset.sum_mul, ih.2.2, pow_succ]

/-! ### The order is at most 1 -/

/-- **the order of the mean is at most 1.** Take a free choice among `K = 2^k` sure outcomes. Draw
one of them, each with the same chance, and let the person only accept or reject it. The drawn
outcome is accepted with the chance `1/K`, whatever the plan is, so this is at least as good as to
have the whole choice with the chance `1/K` only. Accepting or rejecting is worth at most one bit.
For an order above 1 the mean gives the small chance of a very large choice more than that.

* `hX`, `ho`, `hm`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomOptionsAdd X`;
  `GoalFree.AxiomSeenLotMean β X`
* `X`: the metric (implicit), with `hX`: the shared axioms, `ho`: options add up
* `β`: the order (implicit), with `hm`: the metric takes this mean after a lot that is seen

The result is the inequality. -/
theorem order_le_one (hX : AxiomsShared X) (ho : AxiomOptionsAdd X) (hm : AxiomSeenLotMean β X) :
    β ≤ 1 := by
  by_contra h1
  rw [not_le] at h1
  have β0 : 0 < β := one_pos.trans h1
  have β1 : 0 < β - 1 := sub_pos.2 h1
  obtain ⟨k, hk⟩ := exists_nat_gt (β / (β - 1))
  have k0 : k ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero] at hk
    exact absurd (div_pos β0 β1) hk.not_gt
  obtain ⟨v1, d0, c1⟩ := copies_freeChoice k
  have oS : (copies (freeChoice Bool) k).Ok := ok_copies (ok_freeChoice Bool) k
  have xS : X (copies (freeChoice Bool) k) = k := by
    rw [copies_power hX (ok_freeChoice Bool), freeChoice_bool hX ho, mul_one]
  generalize copies (freeChoice Bool) k = S at v1 d0 c1 oS xS
  have K1 : (1 : ℝ) < 2 ^ k := one_lt_pow₀ one_lt_two k0
  have K0 : (0 : ℝ) < 2 ^ k := one_pos.trans K1
  have hm1 : ∀ i y, S.menu.law i y ≤ (fun _ : S.Out => (1 : ℝ)) y := fun i y =>
    (S.menu.le_reach y i).trans (Menu.reach_le_one oS.menu y)
  have oA := ok_accept oS (g := fun _ => (1 : ℝ)) (fun _ => one_pos) hm1
  have a0 : ∀ b : Bool, (0 : ℝ) < cond b (1 / 2 ^ k) (1 - 1 / 2 ^ k) := by
    rintro (_ | _)
    · exact sub_pos.2 ((div_lt_one K0).2 K1)
    · exact one_div_pos.2 K0
  have a1 : ∑ b : Bool, (cond b (1 / 2 ^ k) (1 - 1 / 2 ^ k) : ℝ) = 1 := by
    rw [Fintype.sum_bool]
    show (1 : ℝ) / 2 ^ k + (1 - 1 / 2 ^ k) = 1
    ring
  have b1 : ∑ _y : S.Out, (1 : ℝ) / 2 ^ k = 1 := by
    rw [← Finset.sum_div, c1, div_self K0.ne']
  have ok1 : (sure ((2 : ℝ) ^ k / (2 ^ k - 1)) 0).Ok :=
    ok_sure (div_pos K0 (sub_pos.2 K1)) le_rfl
  have le := above_lot hX oS (g := fun _ => (1 : ℝ)) (fun _ => one_pos) hm1 K1 a0 a1
    (fun _ => one_div_pos.2 K0) b1 ok1
  have two : ∀ M : Menu Bool, M.Ok → X ⟨Bool, M, fun _ => 1, fun _ => 0⟩ ≤ 1 := fun M hM =>
    (hX.morePlans Bool (fun _ => 1) (fun _ => 0) M (pickOne Bool) (fun _ => one_pos)
      (fun _ => le_rfl) hM (pickOne_ok Bool).1 fun i => ⟨M.law i, (hM i).1, (hM i).2, fun y =>
        (mix_pickOne (M.law i) y).symm⟩).trans (freeChoice_bool hX ho).le
  have hA : ∀ y, X (accept S (fun _ => 1) y) ≤ 1 := fun y => by
    have ev : (fun b : Bool => cond b (S.vol y / (1 : ℝ)) 1) = fun _ => 1 := funext fun b => by
      cases b
      · rfl
      · show S.vol y / 1 = 1
        rw [v1, div_one]
    have ed : (fun b : Bool => cond b (S.delay y) (0 : ℝ)) = fun _ => 0 := funext fun b => by
      cases b
      · rfl
      · exact d0 y
    show X ⟨Bool, (accept S (fun _ => 1) y).menu, fun b => cond b (S.vol y / (1 : ℝ)) 1,
      fun b => cond b (S.delay y) 0⟩ ≤ 1
    rw [ev, ed]
    exact two _ (oA y).menu
  have e1 := hm Bool _ _ a0 a1 (ok_cond oS ok1)
  have e2 := hm S.Out _ _ (fun _ => one_div_pos.2 K0) b1 oA
  have mono := Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left le β0.le)
  rw [e1, e2] at mono
  have lo : 1 / 2 ^ k * (2 : ℝ) ^ (β * k) ≤ ∑ b : Bool, cond b (1 / 2 ^ k) (1 - 1 / 2 ^ k)
      * (2 : ℝ) ^ (β * X (cond b S (sure ((2 : ℝ) ^ k / (2 ^ k - 1)) 0))) := by
    rw [Fintype.sum_bool]
    show _ ≤ 1 / 2 ^ k * (2 : ℝ) ^ (β * X S) + _
    rw [xS]
    exact le_add_of_nonneg_right (mul_nonneg (a0 false).le (Real.rpow_nonneg two_pos.le _))
  have up : ∑ y : S.Out, (1 : ℝ) / 2 ^ k * (2 : ℝ) ^ (β * X (accept S (fun _ => 1) y)) ≤ 2 ^ β :=
    calc _ ≤ ∑ _y : S.Out, (1 : ℝ) / 2 ^ k * (2 : ℝ) ^ β := Finset.sum_le_sum fun y _ =>
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_of_le_one_right β0.le (hA y))) (one_div_pos.2 K0).le
      _ = _ := by rw [← Finset.sum_mul, b1, one_mul]
  have fin := lo.trans (mono.trans up)
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos,
    Real.rpow_le_rpow_left_iff one_lt_two] at fin
  rw [div_lt_iff₀ β1] at hk
  linarith

/-! ### There is only one order -/

/-- the value of a fair lot between one sure outcome (0 bits) and a free choice between two (1 bit),
if the metric takes the mean of order `β`.

* `hX`, `ho`, `hm`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomOptionsAdd X`;
  `GoalFree.AxiomSeenLotMean β X`
* `X`: the metric (implicit), with `hX`: the shared axioms, `ho`: options add up
* `β`: the order (implicit), with `hm`: the metric takes this mean after a lot that is seen

The result is the equation for the value, in the power of 2 to `β` times it. -/
theorem fairLot_mean (hX : AxiomsShared X) (ho : AxiomOptionsAdd X) (hm : AxiomSeenLotMean β X) :
    (2 : ℝ) ^ (β * X (lot (fun _ : Bool => 1 / 2) fun b => cond b (freeChoice Bool) (sure 1 0)))
      = (2 ^ β + 1) / 2 := by
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  rw [hm Bool _ _ (fun _ => one_half_pos) (by rw [Fintype.sum_bool]; norm_num)
    (ok_cond (ok_freeChoice Bool) o1), Fintype.sum_bool]
  show 1 / 2 * (2 : ℝ) ^ (β * X (freeChoice Bool)) + 1 / 2 * 2 ^ (β * X (sure 1 0)) = _
  rw [freeChoice_bool hX ho, sureWorld_of hX, mul_one, mul_zero, Real.rpow_zero]
  ring

/-- the same value, if the metric takes the mean in bits: half a bit.

* `hX`, `ho`, `hm`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomOptionsAdd X`;
  `GoalFree.AxiomSeenLotBits X`
* `X`: the metric (implicit), with `hX`: the shared axioms, `ho`: options add up, `hm`: after a lot
  that is seen it takes the mean in bits

The result is the equation. -/
theorem fairLot_bits (hX : AxiomsShared X) (ho : AxiomOptionsAdd X) (hm : AxiomSeenLotBits X) :
    X (lot (fun _ : Bool => 1 / 2) fun b => cond b (freeChoice Bool) (sure 1 0)) = 1 / 2 := by
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  rw [hm Bool _ _ (fun _ => one_half_pos) (by rw [Fintype.sum_bool]; norm_num)
    (ok_cond (ok_freeChoice Bool) o1), Fintype.sum_bool]
  show 1 / 2 * X (freeChoice Bool) + 1 / 2 * X (sure 1 0) = _
  rw [freeChoice_bool hX ho, sureWorld_of hX]
  ring

/-- the mean of order `β` of the numbers 1 and 2 grows strictly with the order.

* `h0`, `h`, `hx`: `0 < β`; `β < β'`; `2 ^ (β * x) = (2 ^ β + 1) / 2`
* `β`, `β'`: the orders (implicit), with `h0`: positive, `h`: the second is larger
* `x`: the mean of order `β`, in bits (implicit), with `hx`: the equation for it

The result is the inequality. -/
theorem fairMean_lt (h0 : 0 < β) (h : β < β') {x : ℝ} (hx : (2 : ℝ) ^ (β * x) = (2 ^ β + 1) / 2) :
    (2 : ℝ) ^ (β' * x) < (2 ^ β' + 1) / 2 := by
  have h1 : 1 < β' / β := (one_lt_div h0).2 h
  have ne : (2 : ℝ) ^ β ≠ 1 := (Real.one_lt_rpow one_lt_two h0).ne'
  have c := (strictConvexOn_rpow h1).2 (Real.rpow_nonneg two_pos.le β) (zero_le_one' ℝ) ne
    (one_half_pos (α := ℝ)) one_half_pos (by norm_num)
  have e : ∀ t : ℝ, ((2 : ℝ) ^ (β * t)) ^ (β' / β) = 2 ^ (β' * t) := fun t => by
    rw [← Real.rpow_mul two_pos.le]
    congr 1
    field_simp
  have e1 := e 1
  rw [mul_one, mul_one] at e1
  simp only [smul_eq_mul, mul_one, Real.one_rpow, e1] at c
  have e2 : (1 / 2 : ℝ) * 2 ^ β + 1 / 2 = 2 ^ (β * x) := by
    rw [hx]
    ring
  rw [e2, e] at c
  linarith

/-- the mean of order `β ≠ 0` of the numbers 1 and 2 is not their geometric mean.

* `h0`: `β ≠ 0`
* `β`: the order (implicit), with `h0`: not 0

The result is the inequality. -/
theorem fairMean_bits_lt (h0 : β ≠ 0) : (2 : ℝ) ^ (β * (1 / 2)) < (2 ^ β + 1) / 2 := by
  have t0 : (2 : ℝ) ^ (β * (1 / 2)) ≠ 1 := fun h => by
    have h1 := congrArg (Real.logb 2) h
    rw [Real.logb_rpow two_pos (by norm_num), Real.logb_one] at h1
    exact h0 (by linarith)
  have t1 : (2 : ℝ) ^ β = 2 ^ (β * (1 / 2)) * 2 ^ (β * (1 / 2)) := by
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  rw [t1]
  have := sq_pos_of_ne_zero (sub_ne_zero.2 t0)
  nlinarith

/-- **a metric takes the mean of at most one positive order** after a lot that is seen, if options
add up.

* `hX`, `ho`, `h0`, `h0'`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomOptionsAdd X`; `0 < β`; `0 <
  β'`
* `h`, `h'`: `GoalFree.AxiomSeenLotMean β X`; `GoalFree.AxiomSeenLotMean β' X`
* `X`: the metric (implicit), with `hX`: the shared axioms, `ho`: options add up
* `β`, `β'`: the orders (implicit), with `h0`, `h0'`: positive, `h`, `h'`: the metric takes both
  means

The result is the equation. -/
theorem order_unique (hX : AxiomsShared X) (ho : AxiomOptionsAdd X) (h0 : 0 < β) (h0' : 0 < β')
    (h : AxiomSeenLotMean β X) (h' : AxiomSeenLotMean β' X) : β = β' := by
  rcases lt_trichotomy β β' with l | l | l
  · exact absurd (fairLot_mean hX ho h') (fairMean_lt h0 l (fairLot_mean hX ho h)).ne
  · exact l
  · exact absurd (fairLot_mean hX ho h) (fairMean_lt h0' l (fairLot_mean hX ho h')).ne

/-- **and not the mean in bits as well.**

* `hX`, `ho`, `h0`, `h`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomOptionsAdd X`; `β ≠ 0`;
  `GoalFree.AxiomSeenLotMean β X`
* `hb`: `GoalFree.AxiomSeenLotBits X`
* `X`: the metric (implicit), with `hX`: the shared axioms, `ho`: options add up
* `β`: the order (implicit), with `h0`: not 0, `h`: the metric takes this mean, `hb`: and the mean
  in bits

The result is a contradiction. -/
theorem not_mean_of_bits (hX : AxiomsShared X) (ho : AxiomOptionsAdd X) (h0 : β ≠ 0)
    (h : AxiomSeenLotMean β X) (hb : AxiomSeenLotBits X) : False := by
  have e := fairLot_mean hX ho h
  rw [fairLot_bits hX ho hb] at e
  exact (fairMean_bits_lt h0).ne e

end GoalFree

end SafeAgents
