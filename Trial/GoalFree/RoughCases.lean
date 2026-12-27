import Trial.GoalFree.Rough

/-!
# Klyubin's empowerment has no bound for small errors in the chances

The test: with the chance `c` the person has a free choice between `n + 1` things, otherwise one
sure outcome comes, which can be told apart from the others (`manyCases n c`). All volumes are 1.
For a metric that takes the mean in bits after a seen lot, such as Klyubin's empowerment, this
situation is worth `c log₂(n+1)` bits and a part that does not depend on `n`
(`SureForm.manyCases_bits`). A small error in `c` therefore costs as many bits as one likes, if the
choice is rich enough (`bits_unbounded`). For a metric that takes the mean of order `β ≠ 0` the
number of options is `((n+1)^β c^z + (1−c)^z)^(1/β)` with `z = 1 + bβ` (`SureForm.manyCases_mean`),
and errors by a factor stay errors by a factor.

The two chances that are compared are `1/2` and `2^(−ε)/2`. They and their counterparts are right up
to the factor `2^ε` (`upto_half`).
-/

namespace SafeAgents
namespace GoalFree

open Finset Pool Rough

variable {X : Situation → ℝ} {K β ζ r b s ε c c' : ℝ}

/-- **with the chance `c` a free choice between `n + 1` things, otherwise one sure outcome.** All
outcomes have the volume 1 and come at once.

* `n`: the free choice is between `n + 1` things
* `c`: the chance of the free choice

The result is the situation. -/
noncomputable def manyCases (n : ℕ) (c : ℝ) : Situation :=
  ⟨Fin (n + 1) ⊕ Unit, eitherLot c (pickOne (Fin (n + 1))) (Menu.single fun _ => 1),
    fun _ => 1, fun _ => 0⟩

/-- it is a seen lot between a free choice and a sure outcome, whose volumes are such that in the
lot each outcome has the volume 1.

* `c`: the chance of the free choice (implicit)
* `n`: the free choice is between `n + 1` things
* `c0`: `0 < c`
* `c1`: `c < 1`

The result is the equation. -/
theorem manyCases_eq (n : ℕ) (c0 : 0 < c) (c1 : c < 1) : manyCases n c
    = (pick (Fin (n + 1)) (fun _ => 1 / c) fun _ => 0).either c (sure (1 / (1 - c)) 0) := by
  have e1 : (fun _ => 1 : Fin (n + 1) ⊕ Unit → ℝ) = Sum.elim (fun _ => c * (1 / c))
      fun _ => (1 - c) * (1 / (1 - c)) := by
    funext z
    rcases z with z | z
    · exact (mul_one_div_cancel c0.ne').symm
    · exact (mul_one_div_cancel (sub_pos.2 c1).ne').symm
  have e2 : (fun _ => 0 : Fin (n + 1) ⊕ Unit → ℝ) = Sum.elim (fun _ => 0) fun _ => 0 := by
    funext z
    rcases z with z | z <;> rfl
  show (⟨Fin (n + 1) ⊕ Unit, eitherLot c (pickOne (Fin (n + 1))) (Menu.single fun _ => 1),
      fun _ => 1, fun _ => 0⟩ : Situation) =
    ⟨Fin (n + 1) ⊕ Unit, eitherLot c (pickOne (Fin (n + 1))) (Menu.single fun _ => 1),
      Sum.elim (fun _ => c * (1 / c)) fun _ => (1 - c) * (1 / (1 - c)),
      Sum.elim (fun _ => 0) fun _ => 0⟩
  rw [← e1, ← e2]

/-- it is a situation with its laws.

* `c`: the chance of the free choice (implicit)
* `n`: the free choice is between `n + 1` things
* `c0`: `0 < c`
* `c1`: `c < 1`

The result: the situation is sound. -/
theorem ok_manyCases (n : ℕ) (c0 : 0 < c) (c1 : c < 1) : (manyCases n c).Ok := by
  rw [manyCases_eq n c0 c1]
  exact ok_either (ok_pick (fun _ => one_div_pos.2 c0) fun _ => le_rfl)
    (ok_sure (one_div_pos.2 (sub_pos.2 c1)) le_rfl) c0 c1

/-- if the chances of both cases are right up to a factor, so is every chance of every plan.

* `ε`: the error of the chances, in bits (implicit)
* `c`: the chance of the free choice (implicit)
* `c'`: the second chance of the free choice (implicit)
* `n`: the free choice is between `n + 1` things
* `h`: `Upto ε c c'`
* `h'`: `Upto ε (1 - c) (1 - c')`
* `i`: a plan
* `y`: an outcome

The result: the chances of `y` under the plan `i` are right up to `2^ε`. -/
theorem manyCases_upto (n : ℕ) (h : Upto ε c c') (h' : Upto ε (1 - c) (1 - c')) :
    ∀ i y, Upto ε ((manyCases n c).menu.law i y) ((manyCases n c').menu.law i y) := by
  show ∀ (i : Fin (n + 1) × Unit) (y : Fin (n + 1) ⊕ Unit),
    Upto ε (Sum.elim (fun y => c * (pickOne (Fin (n + 1))).law i.1 y) (fun _ => (1 - c) * 1) y)
      (Sum.elim (fun y => c' * (pickOne (Fin (n + 1))).law i.1 y) (fun _ => (1 - c') * 1) y)
  rintro i (y | y)
  · have h0 : 0 ≤ (pickOne (Fin (n + 1))).law i.1 y := ((pickOne_ok (Fin (n + 1))).1 i.1).1 y
    show Upto ε (c * _) (c' * _)
    rw [mul_comm c, mul_comm c']
    exact h.const_mul h0
  · show Upto ε ((1 - c) * 1) ((1 - c') * 1)
    rw [mul_one, mul_one]
    exact h'

/-- **the number of options of this situation for a metric with the mean of order `β`.**

* `X`: the metric (implicit)
* `β`: the order of the mean after a seen lot (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `c`: the chance of the free choice (implicit)
* `h`: `SureForm X b s`
* `hm`: `AxiomSeenLotMean β X`
* `n`: the free choice is between `n + 1` things
* `c0`: `0 < c`
* `c1`: `c < 1`

The result is the equation. -/
theorem SureForm.manyCases_mean (h : SureForm X b s) (hm : AxiomSeenLotMean β X) (n : ℕ)
    (c0 : 0 < c) (c1 : c < 1) : (2 : ℝ) ^ (β * X (manyCases n c)) =
      ((n : ℝ) + 1) ^ β * c ^ (1 + b * β) + (1 - c) ^ (1 + b * β) := by
  have c1' : 0 < 1 - c := sub_pos.2 c1
  have n0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have okP : (pick (Fin (n + 1)) (fun _ => 1 / c) fun _ => 0).Ok :=
    ok_pick (fun _ => one_div_pos.2 c0) fun _ => le_rfl
  have okS : (GoalFree.sure (1 / (1 - c)) 0).Ok := ok_sure (one_div_pos.2 c1') le_rfl
  have sc : ∀ {x : ℝ}, 0 < x → sureCount b s (1 / x) 0 = x ^ b := fun {x} x0 => by
    rw [sureCount, mul_zero, neg_zero, Real.rpow_zero, mul_one, one_div, Real.inv_rpow x0.le,
      Real.rpow_neg x0.le, inv_inv]
  have key := fun {x : ℝ} (x0 : 0 < x) => (Real.rpow_mul x0.le b β).symm
  rw [manyCases_eq n c0 c1, either_mean h.shared hm okP okS c0 c1, mul_comm β,
    Real.rpow_mul two_pos.le, h.two_rpow_pick _ _ _ (fun _ => one_div_pos.2 c0) fun _ => le_rfl,
    mul_comm β, Real.rpow_mul two_pos.le, h.two_rpow_sure (one_div_pos.2 c1') le_rfl, sc c1',
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sc c0, Nat.cast_add, Nat.cast_one,
    Real.mul_rpow n0 (Real.rpow_nonneg c0.le _),
    key c0, key c1', Real.rpow_add c0, Real.rpow_add c1', Real.rpow_one, Real.rpow_one]
  ring

/-- **its power for a metric with the mean in bits**: `c` times the bits of the free choice, and a
part that does not depend on their number.

* `X`: the metric (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `c`: the chance of the free choice (implicit)
* `h`: `SureForm X b s`
* `hb`: `AxiomSeenLotBits X`
* `n`: the free choice is between `n + 1` things
* `c0`: `0 < c`
* `c1`: `c < 1`

The result is the equation. -/
theorem SureForm.manyCases_bits (h : SureForm X b s) (hb : AxiomSeenLotBits X) (n : ℕ)
    (c0 : 0 < c) (c1 : c < 1) : X (manyCases n c) = c * Real.logb 2 ((n : ℝ) + 1) +
      b * (c * Real.logb 2 c + (1 - c) * Real.logb 2 (1 - c)) := by
  have c1' : 0 < 1 - c := sub_pos.2 c1
  have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have okP : (pick (Fin (n + 1)) (fun _ => 1 / c) fun _ => 0).Ok :=
    ok_pick (fun _ => one_div_pos.2 c0) fun _ => le_rfl
  have okS : (GoalFree.sure (1 / (1 - c)) 0).Ok := ok_sure (one_div_pos.2 c1') le_rfl
  have eP : X (pick (Fin (n + 1)) (fun _ => 1 / c) fun _ => 0) =
      Real.logb 2 ((n : ℝ) + 1) + b * Real.logb 2 c := by
    have e := h.two_rpow_pick (Fin (n + 1)) (fun _ => 1 / c) (fun _ => 0)
      (fun _ => one_div_pos.2 c0) fun _ => le_rfl
    have e2 : ∑ _ : Fin (n + 1), sureCount b s (1 / c) 0 = ((n : ℝ) + 1) * c ^ b := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sureCount, mul_zero, neg_zero,
        Real.rpow_zero, mul_one, one_div, Real.inv_rpow c0.le, Real.rpow_neg c0.le, inv_inv,
        Nat.cast_add, Nat.cast_one]
    rw [e2] at e
    rw [← Real.logb_rpow (b := 2) (x := X _) two_pos (by norm_num), e,
      Real.logb_mul n0.ne' (Real.rpow_pos_of_pos c0 b).ne', Real.logb_rpow_eq_mul_logb_of_pos c0]
  have eS : X (GoalFree.sure (1 / (1 - c)) 0) = b * Real.logb 2 (1 - c) := by
    rw [h.sure (one_div_pos.2 c1') le_rfl, one_div, Real.logb_inv]
    ring
  obtain ⟨g0, g1, e⟩ := either_lot h.shared okP okS c0 c1
  rw [manyCases_eq n c0 c1, e, hb Bool _ _ g0 g1 (ok_cond okP okS), Fintype.sum_bool]
  show c * X (pick (Fin (n + 1)) (fun _ => 1 / c) fun _ => 0) +
    (1 - c) * X (GoalFree.sure (1 / (1 - c)) 0) = _
  rw [eP, eS]
  ring

/-- the chances `1/2` and `2^(−ε)/2` are right up to the factor `2^ε`, and so are the chances of the
opposite.

* `ε`: the error of the chances, in bits (implicit)
* `hε`: `0 ≤ ε`

The result: both statements. -/
theorem upto_half (hε : 0 ≤ ε) : Upto ε (1 / 2) (2 ^ (-ε) / 2) ∧
    Upto ε (1 - 1 / 2) (1 - 2 ^ (-ε) / 2) := by
  have p : (0 : ℝ) < 2 ^ ε := Real.rpow_pos_of_pos two_pos _
  have h1 : (1 : ℝ) ≤ 2 ^ ε := Real.one_le_rpow one_le_two hε
  have q : (2 : ℝ) ^ ε * 2 ^ (-ε) = 1 := by rw [Real.rpow_neg two_pos.le, mul_inv_cancel₀ p.ne']
  have q1 : (2 : ℝ) ^ (-ε) ≤ 1 := by
    rw [Real.rpow_neg two_pos.le]
    exact inv_le_one_of_one_le₀ h1
  have q2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 q1)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- the second chance is strictly between 0 and 1.

* `ε`: the error of the chances, in bits (implicit)
* `hε`: `0 ≤ ε`

The result: the two inequalities. -/
theorem half_mem (hε : 0 ≤ ε) : 0 < (2 : ℝ) ^ (-ε) / 2 ∧ (2 : ℝ) ^ (-ε) / 2 < 1 := by
  have p : (0 : ℝ) < 2 ^ (-ε) := Real.rpow_pos_of_pos two_pos _
  have q1 : (2 : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hε)
  constructor <;> linarith

/-- **where power is the mean in bits after a seen lot, the smallest error in the chances can cost
as many bits as one likes.** This is so for Klyubin's empowerment and for its regularised versions.

* `X`: the metric (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `h`: `SureForm X b s`
* `hb`: `AxiomSeenLotBits X`
* `hε`: `0 < ε`
* `B`: a number of bits

The result: a situation and other laws for its plans, right up to `2^ε`, such that the power rises
by more than `B` bits. -/
theorem bits_unbounded (h : SureForm X b s) (hb : AxiomSeenLotBits X) (hε : 0 < ε) (B : ℝ) :
    ∃ (S : Situation) (L : S.menu.Opt → S.Out → ℝ), S.Ok ∧ (∀ i, IsLaw (L i)) ∧
      (∀ i y, Upto ε (S.menu.law i y) (L i y)) ∧
        B < X ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩ - X S := by
  obtain ⟨u0, u1⟩ := half_mem hε.le
  set c : ℝ := 2 ^ (-ε) / 2 with hc
  have hu := upto_half hε.le
  have hlt : c < 1 / 2 := by
    have : (2 : ℝ) ^ (-ε) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hε)
    rw [hc]
    linarith
  set R : ℝ := b * (1 / 2 * Real.logb 2 (1 / 2) + (1 - 1 / 2) * Real.logb 2 (1 - 1 / 2)) -
    b * (c * Real.logb 2 c + (1 - c) * Real.logb 2 (1 - c)) with hR
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ ((B - R) / (1 / 2 - c)))
  have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hl : (B - R) / (1 / 2 - c) < Real.logb 2 ((n : ℝ) + 1) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two n0]
    linarith
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hl
  refine ⟨manyCases n c, (manyCases n (1 / 2)).menu.law, ok_manyCases n u0 u1,
    (ok_manyCases n one_half_pos one_half_lt_one).menu, ?_, ?_⟩
  · exact manyCases_upto n hu.1.symm hu.2.symm
  · show B < X (manyCases n (1 / 2)) - X (manyCases n c)
    rw [h.manyCases_bits hb n u0 u1, h.manyCases_bits hb n one_half_pos one_half_lt_one]
    linarith

/-- **so such a metric does not meet the axiom, for any `K`.**

* `X`: the metric (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `h`: `SureForm X b s`
* `hb`: `AxiomSeenLotBits X`
* `K`: the constant: the error of the power for each bit of error in the chances

The result is the negation. -/
theorem not_rough_of_bits (h : SureForm X b s) (hb : AxiomSeenLotBits X) (K : ℝ) :
    ¬ AxiomRough K X := by
  intro hK
  obtain ⟨S, L, hS, hL, hu, hB⟩ := bits_unbounded h hb one_pos (K * 1)
  have := hK S L 1 hS hL zero_le_one hu
  rw [abs_sub_comm] at this
  exact absurd ((le_abs_self _).trans this) (not_le.2 hB)

end GoalFree
end SafeAgents
