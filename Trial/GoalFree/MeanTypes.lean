import Trial.GoalFree.MeanCover
import Trial.GoalFree.MeanWords

/-!
# The mean of order β: outcomes of finitely many types (trial, for review)

Second part of the lower bound of `MeanBelow.lean`. All pairs of a plan and an outcome are sorted
into finitely many types, by the chance, the volume and the delay, each up to the factor 2 or the
time 1. For the outcomes of one type under each plan, the covering lemma `cover_sum_le` turns the
bound for disjoint sets (`SureForm.family_le`) into a bound for the sum over the outcomes that
defines the metric of `Between.lean`. This bound is the same for all types (`type_term`). So the
whole sum is at most `2^(β X)`, times a constant, the number of the types, and the number of
doublings that exceed the number of outcomes (`SureForm.sum_le_types`).

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {β b ρ : ℝ}

/-! ### Outcomes of one type -/

/-- a power with an exponent of at most 1 of a sum is at most the sum of the powers.

* `s`: a finite set of indices
* `hf`, `t0`, `t1`: `∀ (i : ι), 0 ≤ f i`; `0 < t`; `t ≤ 1`
* `ι`: the index (implicit), with `s`: the finitely many places that are added up
* `f`: the numbers (implicit), with `hf`: not negative
* `t`: the exponent (implicit), with `t0`, `t1`: positive and at most 1

The result is the inequality. -/
theorem rpow_sum_le_sum {ι : Type} (s : Finset ι) {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) {t : ℝ}
    (t0 : 0 < t) (t1 : t ≤ 1) : (∑ i ∈ s, f i) ^ t ≤ ∑ i ∈ s, f i ^ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, Real.zero_rpow t0.ne']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Real.rpow_add_le_add_rpow (hf a) (Finset.sum_nonneg fun i _ => hf i) t0.le t1).trans
      (add_le_add_right ih _)

/-- **the bound for one type does not depend on the type**, up to a constant.

* `w0`, `v0`: `0 < w`; `0 < v`
* `β`, `b`, `ρ`: the order and the two numbers of the metric
* `w`, `v`: the chance and the volume of the type (implicit), with `w0`, `v0`: positive
* `δ`: its delay
* `x`: the power of the situation

The result is the equation. -/
theorem type_term (β b ρ : ℝ) {w v : ℝ} (w0 : 0 < w) (v0 : 0 < v) (δ x : ℝ) :
    sureCount b ρ (v / 2) (δ - 1) ^ β * (2 * w) ^ (1 + b * β)
        * (2 / w * (2 ^ (β * (x + (1 + b))) / sureCount b ρ (2 * v / w) δ ^ β))
      = 2 ^ (2 + β * (1 + 4 * b + ρ)) * 2 ^ (β * x) := by
  obtain ⟨w, rfl⟩ : ∃ z : ℝ, w = 2 ^ z :=
    ⟨Real.logb 2 w, (Real.rpow_logb two_pos (by norm_num) w0).symm⟩
  obtain ⟨v, rfl⟩ : ∃ z : ℝ, v = 2 ^ z :=
    ⟨Real.logb 2 v, (Real.rpow_logb two_pos (by norm_num) v0).symm⟩
  have e1 : (2 : ℝ) ^ v / 2 = 2 ^ (v - 1) := (Real.rpow_sub_one two_ne_zero v).symm
  have e2 : 2 * (2 : ℝ) ^ w = 2 ^ (1 + w) := by rw [Real.rpow_add two_pos, Real.rpow_one]
  have e3 : 2 * (2 : ℝ) ^ v / 2 ^ w = 2 ^ (1 + v - w) := by
    rw [Real.rpow_sub two_pos, Real.rpow_add two_pos, Real.rpow_one]
  have e4 : 2 / (2 : ℝ) ^ w = 2 ^ (1 - w) := by rw [Real.rpow_sub two_pos, Real.rpow_one]
  rw [e1, e2, e3, e4]
  simp only [sureCount, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
    ← Real.rpow_sub two_pos]
  congr 1
  ring

/-- **a bound for the sum that defines the metric between the two**, from finitely many types.

* `[Fintype T]`: `T` is finite
* `h`, `hm`, `h0`, `h1`: `GoalFree.SureForm X b ρ`; `GoalFree.AxiomSeenLotMean β X`; `0 < β`; `β <
  1`
* `hS`, `hp`, `w0`, `v0`: `S.Ok`; `GoalFree.IsLaw p`; `∀ (k : T), 0 < w k`; `∀ (k : T), 0 < v k`
* `δ0`, `hJ`: `∀ (k : T), 0 ≤ δ k`; `Fintype.card S.Out < 2 ^ J`
* `hw`: `∀ (i : S.menu.Opt) (y : S.Out), S.menu.law i y ≠ 0 → w (τ i y) ≤ S.menu.law i y ∧
  S.menu.law i y ≤ 2 * w (τ i y)`
* `hv`: `∀ (i : S.menu.Opt) (y : S.Out), S.menu.law i y ≠ 0 → S.vol y ≤ v (τ i y) ∧ v (τ i y) ≤ 2 *
  S.vol y`
* `hδ`: `∀ (i : S.menu.Opt) (y : S.Out), S.menu.law i y ≠ 0 → S.delay y ≤ δ (τ i y) ∧ δ (τ i y) ≤
  S.delay y + 1`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form, `hm`: after a seen
  lot the metric takes the mean of order `β`
* `β`: the order (implicit), with `h0`, `h1`: between 0 and 1
* `S`: the situation (implicit), with `hS`: its laws
* `p`: the chances of the plans (implicit), with `hp`: a probability law
* `T`: the types, finitely many (implicit)
* `τ`: the type of each outcome under each plan
* `w`, `v`, `δ`: the chance, the volume and the delay of each type (implicit), with `w0`, `v0`,
  `δ0`: positive, positive and not negative, `hw`, `hv`, `hδ`: where the plan may yield the outcome,
  the true numbers differ from them at most by the factor 2 and by the time 1
* `J`: a number (implicit), with `hJ`: there are less than `2^J` outcomes

The result is the inequality. -/
theorem SureForm.sum_le_types (h : SureForm X b ρ) (hm : AxiomSeenLotMean β X) (h0 : 0 < β)
    (h1 : β < 1) {S : Situation} (hS : S.Ok) {p : S.menu.Opt → ℝ} (hp : IsLaw p) {T : Type}
    [Fintype T] (τ : S.menu.Opt → S.Out → T) {w v δ : T → ℝ} (w0 : ∀ k, 0 < w k)
    (v0 : ∀ k, 0 < v k) (δ0 : ∀ k, 0 ≤ δ k)
    (hw : ∀ i y, S.menu.law i y ≠ 0 → w (τ i y) ≤ S.menu.law i y ∧
      S.menu.law i y ≤ 2 * w (τ i y))
    (hv : ∀ i y, S.menu.law i y ≠ 0 → S.vol y ≤ v (τ i y) ∧ v (τ i y) ≤ 2 * S.vol y)
    (hδ : ∀ i y, S.menu.law i y ≠ 0 → S.delay y ≤ δ (τ i y) ∧ δ (τ i y) ≤ S.delay y + 1)
    {J : ℕ} (hJ : Fintype.card S.Out < 2 ^ J) :
    ∑ y, sureCount b ρ (S.vol y) (S.delay y) ^ β
        * (∑ i, p i * S.menu.law i y ^ ((1 + b * β) / (1 - β))) ^ (1 - β)
      ≤ Fintype.card T * (2 * J * (2 ^ (2 + β * (1 + 4 * b + ρ)) * 2 ^ (β * X S))) := by
  classical
  have b1 : 0 < 1 - β := sub_pos.2 h1
  have a0 : 0 < (1 + b * β) / (1 - β) := div_pos (by linarith [mul_nonneg h.vol h0.le]) b1
  obtain ⟨E, hE⟩ : ∃ E : T → S.menu.Opt → Finset S.Out, ∀ k i y,
      y ∈ E k i ↔ S.menu.law i y ≠ 0 ∧ τ i y = k :=
    ⟨fun k i => Finset.univ.filter fun y => S.menu.law i y ≠ 0 ∧ τ i y = k, fun k i y => by simp⟩
  obtain ⟨c, hc⟩ : ∃ c : T → S.Out → ℝ, ∀ k y,
      ∑ i, p i * (if y ∈ E k i then (1 : ℝ) else 0) = c k y := ⟨_, fun _ _ => rfl⟩
  have i0 : ∀ k i y, (0 : ℝ) ≤ if y ∈ E k i then 1 else 0 := fun k i y => by
    split_ifs <;> norm_num
  have c0 : ∀ k y, 0 ≤ c k y := fun k y => hc k y ▸ Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp.1 i) (i0 k i y)
  have w2 : ∀ k, 0 < 2 * w k := fun k => mul_pos two_pos (w0 k)
  -- one outcome
  have one : ∀ y, sureCount b ρ (S.vol y) (S.delay y) ^ β
      * (∑ i, p i * S.menu.law i y ^ ((1 + b * β) / (1 - β))) ^ (1 - β)
        ≤ ∑ k, sureCount b ρ (v k / 2) (δ k - 1) ^ β * (2 * w k) ^ (1 + b * β)
          * c k y ^ (1 - β) := fun y => by
    have l1 : ∑ i, p i * S.menu.law i y ^ ((1 + b * β) / (1 - β))
        ≤ ∑ k, (2 * w k) ^ ((1 + b * β) / (1 - β)) * c k y := by
      have e : ∑ k, (2 * w k) ^ ((1 + b * β) / (1 - β)) * c k y = ∑ i, p i
          * ∑ k, (2 * w k) ^ ((1 + b * β) / (1 - β)) * (if y ∈ E k i then 1 else 0) := by
        simp only [← hc, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _
      rw [e]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.1 i)
      have n0 : ∀ k, 0 ≤ (2 * w k) ^ ((1 + b * β) / (1 - β))
          * (if y ∈ E k i then (1 : ℝ) else 0) := fun k =>
        mul_nonneg (Real.rpow_nonneg (w2 k).le _) (i0 k i y)
      rcases eq_or_ne (S.menu.law i y) 0 with hz | hz
      · rw [hz, Real.zero_rpow a0.ne']
        exact Finset.sum_nonneg fun k _ => n0 k
      · refine le_trans ?_ (Finset.single_le_sum (fun k _ => n0 k) (Finset.mem_univ (τ i y)))
        rw [ite_eq_left ((hE _ _ _).2 ⟨hz, rfl⟩), mul_one]
        exact Real.rpow_le_rpow ((hS.menu i).1 y) (hw i y hz).2 a0.le
    have l2 : (∑ i, p i * S.menu.law i y ^ ((1 + b * β) / (1 - β))) ^ (1 - β)
        ≤ ∑ k, (2 * w k) ^ (1 + b * β) * c k y ^ (1 - β) := by
      refine (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i)
        (Real.rpow_nonneg ((hS.menu i).1 y) _)) l1 b1.le).trans ((rpow_sum_le_sum _ (fun k =>
          mul_nonneg (Real.rpow_nonneg (w2 k).le _) (c0 k y)) b1 (by linarith)).trans
            (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)))
      rw [Real.mul_rpow (Real.rpow_nonneg (w2 k).le _) (c0 k y), ← Real.rpow_mul (w2 k).le,
        div_mul_cancel₀ _ b1.ne']
    refine (mul_le_mul_of_nonneg_left l2 (Real.rpow_nonneg (sureCount_pos (hS.vol y) _).le
      _)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases eq_or_ne (c k y) 0 with hz | hz
    · rw [hz, Real.zero_rpow b1.ne', mul_zero, mul_zero, mul_zero]
    · obtain ⟨i, hi⟩ : ∃ i, y ∈ E k i := by
        by_contra hn
        push Not at hn
        exact hz (hc k y ▸ Finset.sum_eq_zero fun i _ => by rw [ite_eq_right (hn i), mul_zero])
      obtain ⟨z, rfl⟩ := (hE k i y).1 hi
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
        (sureCount_pos (hS.vol y) _).le ?_ h0.le) (Real.rpow_nonneg (w2 _).le _))
          (Real.rpow_nonneg (c0 _ y) _)
      exact sureCount_anti h.vol h.rate (half_pos (v0 _)) (by linarith [(hv i y z).2])
        (by linarith [(hδ i y z).2])
  refine (Finset.sum_le_sum fun y _ => one y).trans ?_
  rw [Finset.sum_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  -- one type
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← Finset.mul_sum]
  have u0 : 0 < sureCount b ρ (2 * v k / w k) (δ k) :=
    sureCount_pos (div_pos (mul_pos two_pos (v0 k)) (w0 k)) _
  have cov := cover_sum_le h0 h1 hp (E k) (A := 2 / w k * (2 ^ (β * (X S + (1 + b)))
      / sureCount b ρ (2 * v k / w k) (δ k) ^ β))
    (mul_nonneg (div_pos two_pos (w0 k)).le (div_nonneg (Real.rpow_nonneg two_pos.le _)
      (Real.rpow_nonneg u0.le _)))
    (fun s F hs hF dis mem => h.family_le hm h0 hS (w0 k) (δ0 k)
      (fun i y hy => by
        obtain ⟨z, rfl⟩ := (hE k i y).1 hy
        exact (hw i y z).1)
      (fun i y hy => by
        obtain ⟨z, rfl⟩ := (hE k i y).1 hy
        exact (hv i y z).1)
      (fun i y hy => by
        obtain ⟨z, rfl⟩ := (hE k i y).1 hy
        exact (hδ i y z).1) hs hF dis mem) J ∅ fun i => (Finset.card_le_univ _).trans_lt hJ
  rw [Finset.compl_empty] at cov
  simp only [hc] at cov
  refine (mul_le_mul_of_nonneg_left cov (mul_nonneg (Real.rpow_nonneg (sureCount_pos
    (half_pos (v0 k)) _).le _) (Real.rpow_nonneg (w2 k).le _))).trans (le_of_eq ?_)
  rw [← type_term β b ρ (w0 k) (v0 k) (δ k) (X S)]
  ring

end GoalFree

end SafeAgents
