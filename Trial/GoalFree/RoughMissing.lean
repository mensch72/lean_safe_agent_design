import Trial.GoalFree.RoughLeast
import Trial.Power.RoughShift

/-!
# Misplaced chance, for metrics without goals

`Rough.lean` treats chances that are wrong by a small factor. If the model puts some chance in the
wrong place instead, for example because it does not know an outcome at all, no metric with the
axioms on options and on seen lots has a bound that depends only on the amount of misplaced chance
(`shift_not_bdd`). The reason is that a person can have very many plans. A little chance of a very
rich choice is enough if the order `β` of the mean is positive or 0, and a little chance to lose a
very rich choice is enough if it is negative.

`Trial/Power/RoughShift.lean` has the bounds that exist where a person has one own action and the
volumes are limited.
-/

namespace SafeAgents
namespace GoalFree

open Finset Pool Rough Filter
open scoped Topology

variable {X : Situation → ℝ} {β b s : ℝ}

/-- **the errors that misplaced chance can cause**: all differences in power between two situations
that differ only in the chances, where under each plan the chances are `d` apart in total.

* `X`: the metric
* `d`: the amount of misplaced chance

The result is the set of these numbers. -/
def shiftErrors (X : Situation → ℝ) (d : ℝ) : Set ℝ :=
  {e | ∃ (S : Situation) (L : S.menu.Opt → S.Out → ℝ), S.Ok ∧ (∀ i, IsLaw (L i)) ∧
    (∀ i, shift (S.menu.law i) (L i) ≤ d) ∧
      e = |X S - X ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩|}

/-- how much chance is misplaced between two of the test situations.

* `n`: the free choice is between `n + 1` things
* `c`: the chance of the free choice
* `c'`: the second chance of the free choice
* `i`: a plan

The result is the equation. -/
theorem manyCases_shift (n : ℕ) (c c' : ℝ) (i : (manyCases n c).menu.Opt) :
    shift ((manyCases n c).menu.law i) ((manyCases n c').menu.law i) = 2 * |c - c'| := by
  obtain ⟨k, u⟩ := i
  show ∑ y : Fin (n + 1) ⊕ Unit,
    |Sum.elim (fun y => c * (pickOne (Fin (n + 1))).law k y) (fun _ => (1 - c) * 1) y -
      Sum.elim (fun y => c' * (pickOne (Fin (n + 1))).law k y) (fun _ => (1 - c') * 1) y| = _
  have h1 : ∀ y : Fin (n + 1), |c * (pickOne (Fin (n + 1))).law k y -
      c' * (pickOne (Fin (n + 1))).law k y| = |c - c'| * (pickOne (Fin (n + 1))).law k y :=
        fun y => by
    rw [← sub_mul, abs_mul, abs_of_nonneg (((pickOne_ok (Fin (n + 1))).1 k).1 y)]
  have h2 : ∑ y, (pickOne (Fin (n + 1))).law k y = 1 := ((pickOne_ok (Fin (n + 1))).1 k).2
  have h3 : (1 - c) * 1 - (1 - c') * 1 = -(c - c') := by ring
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, h1, h3, abs_neg]
  rw [← mul_sum, h2, sum_const, card_univ, Fintype.card_unit, one_smul]
  ring

/-- the bits of a free choice grow without bound.

The result is the limit. -/
theorem tendsto_bits : Tendsto (fun n : ℕ => Real.logb 2 ((n : ℝ) + 1)) atTop atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- a set that contains numbers which grow with the bits of a free choice has no bound.

* `D`: the set (implicit)
* `a`: the rate of growth (implicit)
* `R`: a constant part (implicit)
* `ha`: `0 < a`
* `f`: the numbers in the set (implicit)
* `hf`: `∀ (n : ℕ), f n ∈ D`
* `h`: `∀ (n : ℕ), a * Real.logb 2 (↑n + 1) + R ≤ f n`

The result is the negation. -/
theorem not_bdd_of_grow {D : Set ℝ} {a R : ℝ} (ha : 0 < a) {f : ℕ → ℝ} (hf : ∀ n, f n ∈ D)
    (h : ∀ n : ℕ, a * Real.logb 2 ((n : ℝ) + 1) + R ≤ f n) : ¬ BddAbove D := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := ((tendsto_bits.const_mul_atTop ha).eventually_gt_atTop (B - R)).exists
  have := (h n).trans (hB (hf n))
  linarith

/-- the power of the test situation under the mean of order `β`, as a logarithm.

* `X`: the metric (implicit)
* `β`: the order of the mean after a seen lot (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `h`: `SureForm X b s`
* `hm`: `AxiomSeenLotMean β X`
* `n`: the free choice is between `n + 1` things
* `c`: the chance of the free choice (implicit)
* `c0`: `0 < c`
* `c1`: `c < 1`

The result is the equation. -/
theorem SureForm.manyCases_log (h : SureForm X b s) (hm : AxiomSeenLotMean β X) (n : ℕ) {c : ℝ}
    (c0 : 0 < c) (c1 : c < 1) : β * X (manyCases n c) =
      Real.logb 2 (((n : ℝ) + 1) ^ β * c ^ (1 + b * β) + (1 - c) ^ (1 + b * β)) := by
  rw [← h.manyCases_mean hm n c0 c1, Real.logb_rpow two_pos (by norm_num)]

/-- **a free choice between `n + 1` things that never fails**, with one further outcome that cannot
happen.

* `n`: the free choice is between `n + 1` things

The result is the situation. -/
noncomputable def withLoss (n : ℕ) : Situation :=
  (freeChoice (Fin (n + 1))).idle (fun _ : Unit => 1) fun _ => 0

/-- it is a situation with its laws.

* `n`: the free choice is between `n + 1` things

The result: the situation is sound. -/
theorem ok_withLoss (n : ℕ) : (withLoss n).Ok :=
  (ok_freeChoice (Fin (n + 1))).idle (fun _ => one_pos) fun _ => le_rfl

/-- how much chance is misplaced if the choice fails with the chance `1 − c`.

* `n`: the free choice is between `n + 1` things
* `c`: the chance that the choice does not fail
* `i`: a plan

The result is the equation. -/
theorem withLoss_shift (n : ℕ) (c : ℝ) (i : (withLoss n).menu.Opt) :
    shift ((withLoss n).menu.law i) ((manyCases n c).menu.law (i, ())) = 2 * |1 - c| := by
  show ∑ y : Fin (n + 1) ⊕ Unit, |Sum.elim ((pickOne (Fin (n + 1))).law i) (fun _ => 0) y -
      Sum.elim (fun y => c * (pickOne (Fin (n + 1))).law i y) (fun _ => (1 - c) * 1) y| = _
  have h1 : ∀ y : Fin (n + 1), |(pickOne (Fin (n + 1))).law i y -
      c * (pickOne (Fin (n + 1))).law i y| = |1 - c| * (pickOne (Fin (n + 1))).law i y :=
        fun y => by
    rw [← one_sub_mul, abs_mul, abs_of_nonneg (((pickOne_ok (Fin (n + 1))).1 i).1 y)]
  have h2 : ∑ y, (pickOne (Fin (n + 1))).law i y = 1 := ((pickOne_ok (Fin (n + 1))).1 i).2
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, h1, zero_sub, mul_one, abs_neg]
  rw [← mul_sum, h2, sum_const, card_univ, Fintype.card_unit, one_smul]
  ring

/-- with these chances it has the power of the test situation.

* `X`: the metric (implicit)
* `hX`: `AxiomsShared X`
* `n`: the free choice is between `n + 1` things
* `c`: the chance that the choice does not fail (implicit)
* `c0`: `0 < c`
* `c1`: `c < 1`

The result is the equation. -/
theorem withLoss_other (hX : AxiomsShared X) (n : ℕ) {c : ℝ} (c0 : 0 < c) (c1 : c < 1) :
    X ⟨(withLoss n).Out, ⟨(withLoss n).menu.Opt, fun i => (manyCases n c).menu.law (i, ())⟩,
      (withLoss n).vol, (withLoss n).delay⟩ = X (manyCases n c) := by
  refine eq_of_relabel hX (ok_manyCases n c0 c1) (ok_other (ok_withLoss n) fun i =>
    (ok_manyCases n c0 c1).menu (i, ())) (Equiv.refl (Fin (n + 1) ⊕ Unit)) ?_ ?_
      (fun i => ⟨(i, ()), fun _ => rfl⟩) fun j => ⟨j.1, fun _ => rfl⟩
  · rintro (y | y) <;> rfl
  · rintro (y | y) <;> rfl

/-- **No metric with the axioms on options and on seen lots has a bound for misplaced chance**,
however little of it there is.

* `X`: the metric (implicit)
* `hX`: `OptionAxioms X`
* `hs`: `AxiomSeenLot X`
* `d`: the amount of misplaced chance (implicit)
* `hd`: `0 < d`

The result: the errors have no bound. -/
theorem shift_not_bdd (hX : OptionAxioms X) (hs : AxiomSeenLot X) {d : ℝ} (hd : 0 < d) :
    ¬ BddAbove (shiftErrors X d) := by
  obtain ⟨b, s, h⟩ := hX.exists_form hs
  obtain ⟨e, e0, e1, ed⟩ : ∃ e : ℝ, 0 < e ∧ e < 1 ∧ 2 * e ≤ d :=
    ⟨min (d / 2) (1 / 2), lt_min (half_pos hd) one_half_pos,
      (min_le_right _ _).trans_lt one_half_lt_one, by linarith [min_le_left (d / 2) (1 / 2)]⟩
  have np : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have mem : ∀ (n : ℕ) {c c' : ℝ}, 0 < c → c < 1 → 0 < c' → c' < 1 → |c - c'| ≤ e →
      |X (manyCases n c) - X (manyCases n c')| ∈ shiftErrors X d := fun n c c' c0 c1 c0' c1' hc =>
    ⟨manyCases n c, (manyCases n c').menu.law, ok_manyCases n c0 c1, (ok_manyCases n c0' c1').menu,
      fun i => (manyCases_shift n c c' i).trans_le (by linarith), rfl⟩
  rcases hX.bits_or_order hs with hb | ⟨β, b0, -, hm⟩
  · have e2 : |e - e / 2| ≤ e := by
      rw [sub_half, abs_of_pos (half_pos e0)]
      exact half_le_self e0.le
    refine not_bdd_of_grow (R := b * (e * Real.logb 2 e + (1 - e) * Real.logb 2 (1 - e)) -
      b * (e / 2 * Real.logb 2 (e / 2) + (1 - e / 2) * Real.logb 2 (1 - e / 2))) (half_pos e0)
        (fun n => mem n e0 e1 (half_pos e0) (by linarith) e2) fun n => ?_
    refine le_trans (le_of_eq ?_) (le_abs_self _)
    rw [h.manyCases_bits hb n e0 e1, h.manyCases_bits hb n (half_pos e0) (by linarith)]
    ring
  · rcases lt_or_gt_of_ne b0 with hn | hp
    · have c0 : 0 < 1 - e := sub_pos.2 e1
      have c1 : 1 - e < 1 := by linarith
      refine not_bdd_of_grow (a := 1) (R := -((1 + b * β) * Real.logb 2 e / β)) one_pos
        (f := fun n => |X (withLoss n) - X (manyCases n (1 - e))|) (fun n =>
          ⟨withLoss n, fun i => (manyCases n (1 - e)).menu.law (i, ()), ok_withLoss n,
            fun i => (ok_manyCases n c0 c1).menu (i, ()), fun i => ?_, ?_⟩) fun n => ?_
      · rw [withLoss_shift, sub_sub_cancel, abs_of_pos e0]
        exact ed
      · rw [withLoss_other (hX.shared hs) n c0 c1]
      · have le : X (manyCases n (1 - e)) ≤ (1 + b * β) * Real.logb 2 e / β := by
          rw [le_div_iff_of_neg hn, mul_comm (X _), h.manyCases_log hm n c0 c1, sub_sub_cancel,
            ← Real.logb_rpow_eq_mul_logb_of_pos e0]
          exact Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos e0 _)
            (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (np n).le _)
              (Real.rpow_nonneg c0.le _)))
        have ew : X (withLoss n) = Real.logb 2 ((n : ℝ) + 1) := by
          refine (hX.outOfReach _ Unit _ _ (ok_freeChoice (Fin (n + 1))) (fun _ => one_pos)
            fun _ => le_rfl).trans ?_
          rw [h.freeChoice_eq, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
        refine le_trans ?_ (le_abs_self _)
        rw [ew]
        linarith
    · have z1 : 1 ≤ 1 + b * β := le_add_of_nonneg_right (mul_nonneg h.vol hp.le)
      have small : ∀ n : ℕ, ((n : ℝ) + 1) ^ (-β) ≤ 1 := fun n =>
        Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_left n.cast_nonneg)
          (neg_nonpos.2 hp.le)
      have small0 : ∀ n : ℕ, 0 < ((n : ℝ) + 1) ^ (-β) := fun n => Real.rpow_pos_of_pos (np n) _
      have c0 : ∀ n : ℕ, 0 < e * ((n : ℝ) + 1) ^ (-β) := fun n => mul_pos e0 (small0 n)
      have c1 : ∀ n : ℕ, e * ((n : ℝ) + 1) ^ (-β) ≤ e := fun n =>
        mul_le_of_le_one_right e0.le (small n)
      refine not_bdd_of_grow (a := 1) (R := (1 + b * β) * Real.logb 2 e / β - 1 / β) one_pos
        (fun n => mem n e0 e1 (c0 n) ((c1 n).trans_lt e1) ?_) fun n => ?_
      · rw [abs_of_nonneg (sub_nonneg.2 (c1 n))]
        linarith [c0 n]
      · have q : ((n : ℝ) + 1) ^ β * ((n : ℝ) + 1) ^ (-β) = 1 := by
          rw [← Real.rpow_add (np n), add_neg_cancel, Real.rpow_zero]
        have lo : Real.logb 2 ((n : ℝ) + 1) + (1 + b * β) * Real.logb 2 e / β ≤
            X (manyCases n e) := by
          have : β * Real.logb 2 ((n : ℝ) + 1) + (1 + b * β) * Real.logb 2 e ≤
              β * X (manyCases n e) := by
            rw [h.manyCases_log hm n e0 e1, ← Real.logb_rpow_eq_mul_logb_of_pos e0,
              ← Real.logb_rpow_eq_mul_logb_of_pos (np n), ← Real.logb_mul
                (Real.rpow_pos_of_pos (np n) _).ne' (Real.rpow_pos_of_pos e0 _).ne']
            exact Real.logb_le_logb_of_le one_lt_two (mul_pos (Real.rpow_pos_of_pos (np n) _)
              (Real.rpow_pos_of_pos e0 _)) (le_add_of_nonneg_right
                (Real.rpow_nonneg (sub_nonneg.2 e1.le) _))
          rw [← mul_le_mul_iff_right₀ hp, mul_add, mul_div_cancel₀ _ b0]
          exact this
        have hi : X (manyCases n (e * ((n : ℝ) + 1) ^ (-β))) ≤ 1 / β := by
          have c2 := (c1 n).trans_lt e1
          rw [le_div_iff₀ hp, mul_comm, h.manyCases_log hm n (c0 n) c2,
            Real.logb_le_iff_le_rpow one_lt_two (add_pos_of_pos_of_nonneg (mul_pos
              (Real.rpow_pos_of_pos (np n) _) (Real.rpow_pos_of_pos (c0 n) _))
                (Real.rpow_nonneg (sub_nonneg.2 c2.le) _)), Real.rpow_one]
          have a1 : (e * ((n : ℝ) + 1) ^ (-β)) ^ (1 + b * β) ≤ e * ((n : ℝ) + 1) ^ (-β) := by
            have := Real.rpow_le_rpow_of_exponent_ge (c0 n) c2.le z1
            rwa [Real.rpow_one] at this
          have a2 : (1 - e * ((n : ℝ) + 1) ^ (-β)) ^ (1 + b * β) ≤ 1 :=
            Real.rpow_le_one (sub_nonneg.2 c2.le) (by linarith [c0 n]) (by linarith)
          have a3 := mul_le_mul_of_nonneg_left a1 (Real.rpow_nonneg (np n).le β)
          have a4 : ((n : ℝ) + 1) ^ β * (e * ((n : ℝ) + 1) ^ (-β)) = e := by
            rw [mul_left_comm, q, mul_one]
          linarith
        refine le_trans ?_ (le_abs_self _)
        linarith

end GoalFree
end SafeAgents
