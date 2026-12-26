import Trial.GoalFree.NoLotsSlots
import Trial.GoalFree.ProspectsFamilyIff
import Trial.GoalFree.ProspectsFamilyLoss

/-!
# Prospects without the axiom on seen lots: random times, and any number of plans

**`PointForm.eq_family`**: a metric that meets the five axioms and has the three numbers of a member
of the family `prospectFamily β ζ r` is this member.

* `PointForm.bounded_le`: two metrics with the same numbers differ by a bounded number of bits on a
  prospect in which everything comes up to some time. The prospect with slots
  (`NoLotsSlots.lean`) has fixed times, finitely many of its plans do up to a factor 2 in the
  chances (`PointForm.slots_le_slots`), and there the metrics agree (`PointForm.timed_eq`).
* **`PointForm.eq_of_bounded`**: they agree on it, since for `n` plays the bound grows only like the
  logarithm of `n`.
* `pointForm_family`: the numbers of a member of the family are `c = ζ - 1`, `χ = ζ - 1 + 1/β` and
  `ρ = ζ r / ln 2`.
* For all prospects what comes late is cut off, or comes earlier; the values of the family have the
  limits that this needs (`exists_family_limits`).
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

open Prospect

variable {X Y : Prospect → ℝ} {c χ ρ : ℝ} {P : Prospect} {M : ℕ}

/-- the power of one outcome in terms of the three numbers.

* `X`: the metric, in bits (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `p`, `hp`, `hp'`: the chance (implicit), `0 < p ≤ 1`
* `a`, `ha`: the volume (implicit), positive
* `δ`, `hδ`: the time (implicit), not negative

The result is the equation. -/
theorem PointForm.point_eq (h : PointForm X c χ ρ) {p a δ : ℝ} (hp : 0 < p) (hp' : p ≤ 1)
    (ha : 0 < a) (hδ : 0 ≤ δ) :
    X (Prospect.point p a δ) = χ * Real.logb 2 p - c * Real.logb 2 a - ρ * δ := by
  have e := congrArg (Real.logb 2) (h.point hp hp' ha hδ)
  rw [Real.logb_rpow two_pos (by norm_num), sureCount,
    Real.logb_mul (Real.rpow_pos_of_pos hp _).ne'
      (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos two_pos _)).ne',
    Real.logb_mul (Real.rpow_pos_of_pos ha _).ne' (Real.rpow_pos_of_pos two_pos _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hp, Real.logb_rpow_eq_mul_logb_of_pos ha,
    Real.logb_rpow two_pos (by norm_num)] at e
  rw [e]
  ring

/-- the power of `n + 1` plays of a prospect, one after the other.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `S`, `hS`: the prospect (implicit), whose laws are as they should be (`Prospect.Ok`)
* `n`: the number of further plays

The result is the equation. -/
theorem NoLotAxioms.again (hX : NoLotAxioms X) {S : Prospect} (hS : S.Ok) :
    ∀ n : ℕ, X (S.again n) = (n + 1) * X S
  | 0 => by simp [Prospect.again]
  | n + 1 => by
    have e : X (S.again (n + 1)) = X (S.again n) + X S :=
      hX.oneAfterOther _ _ (hS.again n) hS
    rw [e, hX.again hS n]
    push_cast
    ring

/-- on a prospect with slots two metrics with the same numbers differ by at most `χ` bits. The idea:
for some finitely many plans, each plan has at most twice the chances of a mixture of these
(`exists_net`).

* `X`: the metric, in bits (implicit)
* `Y`: a second metric (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `h2`: `Y` meets them and has the same numbers
* `P`, `hP`: the prospect (implicit), whose laws are as they should be (`Prospect.Ok`)
* `M`, `hM`: a time (implicit) after which nothing comes

The result is the inequality. -/
theorem PointForm.slots_le_slots (h : PointForm X c χ ρ) (h2 : PointForm Y c χ ρ) (hP : P.Ok)
    (hM : ∀ a y, P.law a y (Ioi (M : ℝ)) = 0) : X (P.slots M 0) ≤ Y (P.slots M 0) + χ := by
  classical
  have o := hP.timedOk_slots hM
  have : Nonempty P.Out := by
    obtain ⟨_, y, _⟩ := hP.some
    exact ⟨y⟩
  obtain ⟨I, _, g, hg⟩ := exists_net (q := P.slot M) o.nonneg o.le_one
  have on : TimedOk (fun i => P.slot M (g i)) (fun p => P.vol p.1 / ((M : ℝ) + 1))
      fun p => ((p.2 : ℕ) : ℝ) + 0 := by
    refine ⟨fun i => o.nonneg _, fun i => o.total _, o.vol, o.delay, ?_⟩
    obtain ⟨a, y, hay⟩ := o.some
    obtain ⟨w, hw, hwy⟩ := hg a
    by_contra hn
    push Not at hn
    have h3 := (hwy y).trans (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hw.1 i) (hn i y))
    linarith
  have : Nonempty I := by
    obtain ⟨i, _⟩ := on.some
    exact ⟨i⟩
  have o1 := timedOk_point (one_half_pos (α := ℝ)) (by norm_num) one_pos (le_refl (0 : ℝ))
  have l1 : X (P.slots M 0) + X (Prospect.point (1 / 2) 1 0) ≤ X (timed (fun i => P.slot M (g i))
      (fun p => P.vol p.1 / ((M : ℝ) + 1)) fun p => ((p.2 : ℕ) : ℝ) + 0) := by
    refine (h.ax.timed_mul o o1).symm.le.trans ?_
    refine h.ax.timed_le (o.mul o1) on
      (κ := fun z (y : (P.Out × Fin (M + 1)) × Unit) => if z = y.1 then 1 else 0)
      (fun z y => by split_ifs <;> norm_num) (fun z => ?_) (fun y => ?_) (fun z y hzy => ?_)
      fun a => ?_
    · rw [Fintype.sum_prod_type]
      simp
    · show ∑ z, P.vol z.1 / ((M : ℝ) + 1) * (if z = y.1 then 1 else 0) ≤
        P.vol y.1.1 / ((M : ℝ) + 1) * 1
      rw [Finset.sum_congr rfl fun z _ => mul_ite _ _ _ _, Finset.sum_congr rfl fun z _ => by
        rw [mul_zero], Finset.sum_ite_eq' Finset.univ y.1, ite_eq_left (Finset.mem_univ _)]
    · have : z = y.1 := by
        by_contra hn
        exact hzy (ite_eq_right hn)
      rw [this]
      exact (add_zero _).ge
    · obtain ⟨w, hw, hwy⟩ := hg a.1
      refine ⟨I, inferInstance, w, id, hw, fun y => ?_⟩
      refine le_trans (le_of_eq ?_) ((hwy y.1).trans (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (le_of_eq ?_) (hw.1 i)))
      · exact mul_one_div _ _
      · simp
  have l2 : Y (timed (fun i => P.slot M (g i)) (fun p => P.vol p.1 / ((M : ℝ) + 1))
      fun p => ((p.2 : ℕ) : ℝ) + 0) ≤ Y (P.slots M 0) :=
    h2.ax.timed_le_equiv on o (Equiv.refl _) (fun _ => le_rfl) (fun _ => le_rfl)
      fun i => ⟨g i, fun _ => le_rfl⟩
  rw [h.timed_eq h2 on] at l1
  have e := h.point_eq (one_half_pos (α := ℝ)) (by norm_num) one_pos (le_refl (0 : ℝ))
  rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two, Real.logb_one, ← one_div] at e
  linarith

/-- two metrics with the same numbers differ by a bounded number of bits on a prospect in which
everything comes up to some time.

* `X`: the metric, in bits (implicit)
* `Y`: a second metric (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `h2`: `Y` meets them and has the same numbers
* `P`, `hP`: the prospect (implicit), whose laws are as they should be (`Prospect.Ok`)
* `M`, `hM`: a time (implicit) after which nothing comes

The result is the inequality. -/
theorem PointForm.bounded_le (h : PointForm X c χ ρ) (h2 : PointForm Y c χ ρ) (hP : P.Ok)
    (hM : ∀ a y, P.law a y (Ioi (M : ℝ)) = 0) :
    X P ≤ Y P + (χ + ρ + χ * Real.logb 2 ((M : ℝ) + 1)) := by
  have M0 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have l1 := h.ax.le_slots hP hM
  have l2 := h.slots_le_slots h2 hP hM
  have l3 := h2.ax.slots_le hP hM
  have e := h2.point_eq (one_div_pos.2 M0) ((div_le_one M0).2 (by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    linarith)) one_pos (zero_le_one' ℝ)
  rw [one_div, Real.logb_inv, Real.logb_one, ← one_div] at e
  linarith

/-- on such a prospect one metric is at most the other.

* `X`: the metric, in bits (implicit)
* `Y`: a second metric (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `h2`: `Y` meets them and has the same numbers
* `P`, `hP`: the prospect (implicit), whose laws are as they should be (`Prospect.Ok`)
* `M`, `hM`: a time (implicit) after which nothing comes

The result is the inequality. -/
theorem PointForm.le_of_bounded (h : PointForm X c χ ρ) (h2 : PointForm Y c χ ρ) (hP : P.Ok)
    (hM : ∀ a y, P.law a y (Ioi (M : ℝ)) = 0) : X P ≤ Y P := by
  have χ0 : 0 ≤ χ := by linarith [h.vol, h.chance]
  have key : (2 : ℝ) ^ X P ≤ 2 ^ Y P := by
    refine le_of_pow_growth (K := 2 ^ (χ + ρ)) (m := M) (ζ := χ) (Real.rpow_pos_of_pos two_pos _)
      (Real.rpow_pos_of_pos two_pos _).le (Nat.cast_nonneg _) χ0 fun n => ?_
    have l := h.bounded_le h2 (hP.again n) (again_Ioi hP hM n)
    rw [h.ax.again hP, h2.ax.again hP] at l
    push_cast at l
    have K0 : (0 : ℝ) < ((n : ℝ) + 1) * M + 1 := by positivity
    calc ((2 : ℝ) ^ X P) ^ (n + 1) = 2 ^ (((n : ℝ) + 1) * X P) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
          push_cast
          rw [mul_comm]
      _ ≤ 2 ^ (((n : ℝ) + 1) * Y P + (χ + ρ + χ * Real.logb 2 (((n : ℝ) + 1) * M + 1))) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two l
      _ = 2 ^ (χ + ρ) * (((n : ℝ) + 1) * M + 1) ^ χ * (2 ^ Y P) ^ (n + 1) := by
          rw [Real.rpow_add two_pos, Real.rpow_add two_pos, mul_comm χ (Real.logb 2 _),
            Real.rpow_mul two_pos.le (Real.logb 2 _), Real.rpow_logb two_pos (by norm_num) K0,
            ← Real.rpow_natCast (2 ^ Y P), ← Real.rpow_mul two_pos.le (Y P)]
          push_cast
          rw [mul_comm (Y P)]
          ring
  exact (Real.rpow_le_rpow_left_iff one_lt_two).1 key

/-- **Two metrics with the same numbers agree on prospects in which everything comes up to some
time.**

* `X`: the metric, in bits (implicit)
* `Y`: a second metric (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `h2`: `Y` meets them and has the same numbers
* `P`, `hP`: the prospect (implicit), whose laws are as they should be (`Prospect.Ok`)
* `M`, `hM`: a time (implicit) after which nothing comes

The result is the equation. -/
theorem PointForm.eq_of_bounded (h : PointForm X c χ ρ) (h2 : PointForm Y c χ ρ) (hP : P.Ok)
    (hM : ∀ a y, P.law a y (Ioi (M : ℝ)) = 0) : X P = Y P :=
  le_antisymm (h.le_of_bounded h2 hP hM) (h2.le_of_bounded h hP hM)

/-! ### The numbers of the family -/

variable {β ζ r : ℝ}

/-- **The three numbers of a member of the family.**

* `β`, `h0`, `h1`: the order of the mean after a seen lot (implicit), `0 < β ≤ 1`
* `ζ`, `hζ`: how strongly unreliable outcomes are discounted (implicit), at least 1
* `r`, `hr`: the discount rate (implicit), not negative

The result is `PointForm`. -/
theorem pointForm_family (h0 : 0 < β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    PointForm (prospectFamily β ζ r) (ζ - 1) (ζ - 1 + 1 / β) (ζ * r / Real.log 2) where
  ax := (prospectFamily_axioms h0 h1 hζ hr).1.noLot
  vol := by linarith
  chance := by linarith [(one_le_div h0).2 h1]
  rate := div_nonneg (mul_nonneg (zero_le_one.trans hζ) hr) (Real.log_pos one_lt_two).le
  point := fun {p a δ} hp hp' ha hδ => by
    have hY := (prospectFamily_axioms h0 h1 hζ hr).1.noLot
    have e1 := hY.point_mul one_pos le_rfl ha hδ hp hp' one_pos (le_refl (0 : ℝ))
    rw [one_mul, mul_one, add_zero] at e1
    have e2 : prospectFamily β ζ r (point 1 a δ)
        = -((ζ - 1) * Real.logb 2 a) - ζ * r / Real.log 2 * δ := by
      rw [← toProspect_sure, prospectFamily_toProspect h0 h1 hζ hr (ok_sure ha hδ),
        familyPower_sure hζ β r ha δ]
    have e3 : prospectFamily β ζ r (point p 1 0) = (ζ - 1 + 1 / β) * Real.logb 2 p := by
      have e := prospectFamily_thin h0 h1 hζ hr (ok_point one_pos le_rfl one_pos le_rfl) hp hp'
      have e4 : (point 1 1 0).thin p = point p 1 0 := by
        unfold Prospect.thin point
        simp
      have e5 : prospectFamily β ζ r (point 1 1 0) = 0 := by
        rw [← toProspect_sure, prospectFamily_toProspect h0 h1 hζ hr (ok_sure one_pos le_rfl),
          familyPower_sure hζ β r one_pos 0]
        simp
      rw [e4, e5, one_div p, Real.logb_inv] at e
      rw [e]
      ring
    rw [e1, e2, e3, sureCount, Real.rpow_add two_pos, sub_eq_add_neg, Real.rpow_add two_pos,
      mul_comm (ζ - 1 + 1 / β) (Real.logb 2 p), Real.rpow_mul two_pos.le,
      Real.rpow_logb two_pos (by norm_num) hp, mul_comm (ζ - 1) (Real.logb 2 a), ← mul_neg,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) ha]
    ring

/-- **A metric with the numbers of a member of the family is this member, on all prospects.**

* `X`: the metric, in bits (implicit)
* `P`: the prospect (implicit)
* `β`, `h0`, `h1`: the order of the mean after a seen lot (implicit), `0 < β ≤ 1`
* `ζ`, `hζ`: how strongly unreliable outcomes are discounted (implicit), at least 1
* `r`, `hr`: the discount rate (implicit), not negative
* `h`: `X` meets the five axioms and has these numbers
* `hS`: the laws of the prospect are as they should be (`Prospect.Ok`)

The result is the equation. -/
theorem PointForm.eq_family (h0 : 0 < β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r)
    (h : PointForm X (ζ - 1) (ζ - 1 + 1 / β) (ζ * r / Real.log 2)) (hS : P.Ok) :
    X P = prospectFamily β ζ r P := by
  have h2 := pointForm_family h0 h1 hζ hr
  obtain ⟨V, hV, hl⟩ := exists_family_limits h0 h1 hζ hr
  refine le_antisymm ?_ ?_
  · by_contra hn
    obtain ⟨N, hN⟩ := (hl P hS).2 _ (hV P hS ▸
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left (not_le.1 hn) h0))
    have hE := hS.early N
    have hle : X P ≤ X (P.early N) := h.ax.morePlans.pure hS hE
      fun a => ⟨a, fun y t => P.le_early N a y t⟩
    have hb : ∀ a y, (P.early N).law a y (Ioi (N : ℝ)) = 0 := fun a y => by
      change ((P.law a y).restrict (Iic (N : ℝ)) +
        P.law a y (Ioi (N : ℝ)) • Measure.dirac (N : ℝ)) (Ioi (N : ℝ)) = 0
      rw [_root_.add_apply, _root_.smul_apply, Measure.restrict_apply measurableSet_Ioi,
        Ioi_inter_Iic, Ioc_self, measure_empty, Measure.dirac_apply' _ measurableSet_Ioi,
        indicator_of_notMem (by simp), smul_zero, add_zero]
    exact absurd hN (hV _ hE ▸ Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left (hle.trans (h.eq_of_bounded h2 hE hb).le) h0.le)).not_gt
  · by_contra hn
    obtain ⟨N, hC, hN⟩ := (hl P hS).1 _ (hV P hS ▸
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left (not_le.1 hn) h0))
    have hb : ∀ a y, (P.cut N).law a y (Ioi (N : ℝ)) = 0 := fun a y => by
      change (P.law a y).restrict (Iic (N : ℝ)) (Ioi (N : ℝ)) = 0
      rw [Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Iic, Ioc_self, measure_empty]
    have hle : X (P.cut N) ≤ X P := h.ax.morePlans.pure hC hS
      fun a => ⟨a, fun _ _ => Measure.restrict_apply_le _ _⟩
    rw [h.eq_of_bounded h2 hC hb] at hle
    exact absurd hN (hV _ hC ▸ Real.rpow_le_rpow_of_exponent_le one_le_two
      (mul_le_mul_of_nonneg_left hle h0.le)).not_gt

end GoalFree

end SafeAgents
