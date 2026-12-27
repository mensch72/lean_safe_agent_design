import Trial.GoalFree.OnlyPossibleTwo
import Trial.GoalFree.EveryOrderIff

/-!
# Metrics for which only counts what is possible: a lower bound

**The idea.** Each such metric has at least the power that belongs to `PlanWeights`. The proof is
that of `LowPowerSlots.lean` with a single label: a shift that is seen, the plan of the shifted
slot, and a number that says which of the slots that can lead to the outcome it is. Outcomes that
the plans in question cannot lead to need no reading. In `LowPowerUnused.lean` this followed from `b
ρ < 1`; here `b ρ = 1`, and it follows from the axiom on outcomes out of reach (`AxiomOutOfReach`).
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {ρ s : ℝ}

/-- **outcomes without a reading do not matter if outcomes that no plan can reach do not count.**

* `hX`, `hs`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomsShared X`
* `X`: the metric (implicit), with `hX`: it meets the axioms on options, `hs`: and the shared axioms

The result is the property. -/
theorem OptionAxioms.partialReads (hX : OptionAxioms X) (hs : AxiomsShared X) :
    PartialReads X := fun {S T} hS hT g hv hd hl => by
  classical
  have ind : ∀ (y : S.Out) (z : T.Out),
      (g y).elim 0 (fun w => if w = z then (1 : ℝ) else 0) = if g y = some z then 1 else 0 :=
    fun y z => by
      rcases g y with _ | w
      · simp
      · simp
  have okI : (T.idle (fun y : {y // g y = none} => S.vol y) fun y => S.delay y).Ok :=
    hT.idle (fun y => hS.vol _) fun y => hS.delay _
  rw [← hX.outOfReach T {y // g y = none} (fun y => S.vol y) (fun y => S.delay y) hT
    (fun y => hS.vol _) fun y => hS.delay _]
  refine le_of_simulated hs hS okI (fun y => Sum.elim (fun z => if g y = some z then 1 else 0)
    fun w => if w.1 = y then 1 else 0) ⟨fun y w => ?_, fun y => ?_⟩ (fun w => ?_) (fun y w hw => ?_)
    fun i => ?_
  · rcases w with z | u
    · show (0 : ℝ) ≤ if g y = some z then 1 else 0
      split_ifs
      exacts [zero_le_one, le_rfl]
    · show (0 : ℝ) ≤ if u.1 = y then 1 else 0
      split_ifs
      exacts [zero_le_one, le_rfl]
  · refine (Fintype.sum_sum_type _).trans ?_
    show ∑ z, (if g y = some z then (1 : ℝ) else 0)
      + ∑ u : {y // g y = none}, (if u.1 = y then (1 : ℝ) else 0) = 1
    rcases hg : g y with _ | w
    · rw [Finset.sum_eq_zero fun z _ => ite_eq_right (by simp), zero_add,
        Finset.sum_eq_single (⟨y, hg⟩ : {y // g y = none})
          (fun u _ hu => ite_eq_right fun e => hu (Subtype.ext e))
          fun h => absurd (Finset.mem_univ _) h]
      exact ite_eq_left rfl
    · rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {y // g y = none})) fun u _ =>
        ite_eq_right fun e => by
          have := u.2
          rw [e, hg] at this
          exact Option.some_ne_none _ this, add_zero]
      simp
  · rcases w with z | u
    · show T.vol z = ∑ y, S.vol y * if g y = some z then 1 else 0
      have e := hv fun w => if w = z then 1 else 0
      simp only [ind] at e
      rw [← e]
      simp
    · show S.vol u.1 = ∑ y, S.vol y * if u.1 = y then 1 else 0
      simp
  · rcases w with z | u
    · refine hd y z ?_
      by_contra hc
      exact hw (ite_eq_right hc)
    · have : u.1 = y := by
        by_contra hc
        exact hw (ite_eq_right hc)
      exact this ▸ le_rfl
  · obtain ⟨j, hj⟩ := hl i
    refine ⟨j, fun w => ?_⟩
    rcases w with z | u
    · show T.menu.law i z = ∑ y, S.menu.law j y * if g y = some z then 1 else 0
      have e := hj fun w => if w = z then 1 else 0
      simp only [ind] at e
      rw [← e]
      simp
    · show 0 = ∑ y, S.menu.law j y * if u.1 = y then 1 else 0
      have e := hj fun _ => 1
      simp only [mul_one, (hT.menu i).2] at e
      have e2 : ∑ y, S.menu.law j y * (1 - (g y).elim 0 fun _ => 1) = 0 := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, (hS.menu j).2, ← e, sub_self]
      have e3 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg ((hS.menu j).1 y) (by
        rcases g y with _ | w <;> simp)).1 e2 u.1 (Finset.mem_univ _)
      rw [u.2] at e3
      simp at e3
      simp [e3]

/-- what an outcome adds to the loss, written with its number of options as a sure outcome.

* `h0`, `hS`: `0 < ρ`; `S.Ok`
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays (implicit)
* `S`: the situation (implicit), with `hS`: its laws
* `y`: the outcome

The result is the equation. -/
theorem lossWeight_eq (h0 : 0 < ρ) {S : Situation} (hS : S.Ok) (y : S.Out) :
    sureCount (1 / ρ) s (S.vol y) (S.delay y) ^ (-ρ) = lossWeight ρ s S y := by
  rw [sureCount_rpow (hS.vol y), one_div_mul_cancel h0.ne', Real.rpow_one, lossWeight]

/-- **the lower bound: the power that belongs to `PlanWeights`.**

* `hX`, `h`, `h0`, `hr`, `hS`: `GoalFree.OptionAxioms X`; `GoalFree.SureForm X (1 / ρ) s`; `0 < ρ`;
  `GoalFree.AxiomSeenLotMean (-ρ) X`; `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms on options, `h`: the powers of sure
  outcomes, `hr`: after a seen lot it takes the mean of order `−ρ`
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays (implicit)
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem OptionAxioms.plan_le (hX : OptionAxioms X) (h : SureForm X (1 / ρ) s) (h0 : 0 < ρ)
    (hr : AxiomSeenLotMean (-ρ) X) {S : Situation} (hS : S.Ok) :
    weightPower PlanWeights ρ s S ≤ X S := by
  classical
  refine (loss_le_iff h0).1 ?_
  rw [planWeights_rule.two_rpow h0 s hS]
  refine planWeights_rule.le_loss hS fun b hb => ?_
  obtain ⟨p, hp, hb⟩ := hb
  have w0 := fun y => (lossWeight_pos ρ s hS y).le
  refine (le_sum_of_slots (I := S.menu.Opt) (Y := S.Out) (u := lossWeight ρ s S) w0
    (f := fun k y => if S.menu.law k y = 0 then 0 else 1)
    (fun k y => by split_ifs <;> norm_num) (by linarith : 0 < 1 + ρ)
    (fun n _ i => ?_) hp).trans (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.sum_nonneg fun k _ => mul_nonneg (hp.1 k) (by
        split_ifs <;> norm_num)) (le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) (hb y))
        (by linarith)) (w0 y))
  · have l := h.slots_loss h0 hr (hX.partialReads h.shared) hS i fun _ _ => ()
    rw [Fintype.card_unit, Nat.cast_one, Real.one_rpow, one_mul, one_div_mul_cancel h0.ne',
      sub_self, Fintype.sum_prod_type] at l
    refine l.trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
    rw [Fintype.sum_unique, Real.rpow_zero, one_mul, lossWeight_eq h0 hS, mul_comm, add_comm ρ 1,
      Fintype.card_fin, ← Finset.mul_sum, one_div_mul_eq_div]
    congr 3
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact congrArg (fun F : Finset (Fin n) => (F.card : ℝ)) (Finset.ext fun t => by
      rw [mem_slotsAt, Finset.mem_filter]
      simp)
  · split_ifs
    · rw [mul_zero]
    · rw [mul_one]

end GoalFree

end SafeAgents
