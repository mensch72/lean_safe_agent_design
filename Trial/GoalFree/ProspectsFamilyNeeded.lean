import Trial.GoalFree.ProspectsFamilyList
import Trial.GoalFree.ProspectsNeeded
import Trial.GoalFree.ProspectsNeededPlans

/-!
# Which axioms of the family on prospects cannot be left out (trial, for review)

The list `ProspectOptionAxioms` has six axioms on metrics of prospects, with random times and plans
that may come to nothing. For five of them this file has a metric that meets the other five and not
this one.

| Left out | The metric | Theorem |
|---|---|---|
| `AxiomUnsteered` | `ζ * prospectPower ζ r`, `0 < ζ < 1` | `Prospect.optionUnsteered_needed` |
| `AxiomMorePlans` | `ζ ≥ 1`, another weight of times | `Prospect.optionMorePlans_needed` |
| `AxiomOneAfterOther` | one of the family, plus 1 | `Prospect.optionOneAfterOther_needed` |
| `AxiomOutOfReach` | `log₂` of the total volume | `Prospect.outOfReach_needed` |
| `AxiomOptionsAdd` | twice one of the family | `Prospect.optionsAdd_needed` |

**Status**: proved with the standard axioms only; no `sorry`. Whether `AxiomSeenLot` follows from
the other five is open. New definition: `Prospect.totalVol`, an example.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

namespace Prospect

variable {X : Prospect → ℝ} {β ζ r : ℝ}

/-- **That nobody steers cannot be left out**: `ζ` times the individual power with `0 < ζ < 1`.

* `h0`, `h1`, `hr`: `0 < ζ`; `ζ < 1`; `0 ≤ r`
* `ζ`, `r`: the numbers (implicit), with `h0`, `h1`: between 0 and 1, `hr`: at least 0

The result is the negation of the axiom and the conjunction of the other five. -/
theorem optionUnsteered_needed (h0 : 0 < ζ) (h1 : ζ < 1) (hr : 0 ≤ r) :
    ¬ AxiomUnsteered (fun S => ζ * prospectPower ζ r S) ∧
      AxiomMorePlans (fun S => ζ * prospectPower ζ r S) ∧
      AxiomOneAfterOther (fun S => ζ * prospectPower ζ r S) ∧
      AxiomSeenLot (fun S => ζ * prospectPower ζ r S) ∧
      AxiomOutOfReach (fun S => ζ * prospectPower ζ r S) ∧
      AxiomOptionsAdd (fun S => ζ * prospectPower ζ r S) := by
  obtain ⟨h2, h3, h4, h5, -⟩ := unsteered_needed h0 h1 hr
  refine ⟨fun h => h2 fun S Ω _ κ hS hκ hz => le_of_mul_le_mul_left (h S Ω κ hS hκ hz) h0,
    fun Ω _ v A B _ _ P Q hP hQ h => mul_le_mul_of_nonneg_left (h3 Ω v A B P Q hP hQ h) h0.le,
    fun S T hS hT => by simp only [h4 S T hS hT, mul_add], ?_, prospectPower_optionsAdd h0 hr⟩
  obtain ⟨φ, hφ, h⟩ := h5
  refine ⟨fun x => φ (ζ⁻¹ * x), fun x y hxy => hφ (mul_lt_mul_of_pos_left hxy (inv_pos.2 h0)),
    fun C _ γ S g0 g1 hS => ?_⟩
  simp only [inv_mul_cancel_left₀ h0.ne']
  exact h C γ S g0 g1 hS

/-- **That the numbers of options add up cannot be left out**: twice a metric with the list.

* `hX`: `GoalFree.ProspectOptionAxioms X`
* `X`: the metric (implicit), with `hX`: the list

The result is the negation of the axiom and the conjunction of the other five. -/
theorem optionsAdd_needed (hX : ProspectOptionAxioms X) :
    ¬ AxiomOptionsAdd (fun S => 2 * X S) ∧ ProspectShared (fun S => 2 * X S) ∧
      AxiomOutOfReach (fun S => 2 * X S) := by
  refine ⟨fun h => ?_, hX.toProspectShared.smul two_pos, fun S Ω _ v hS hv => by
    simp only [hX.outOfReach S Ω v hS hv]⟩
  have o : (point 1 1 0).Ok := ok_point one_pos le_rfl one_pos le_rfl
  have h1 := h _ _ o o
  have h2 := hX.optionsAdd _ _ o o
  rw [hX.point_one, Real.rpow_zero] at h2
  simp only [hX.point_one, mul_zero, Real.rpow_zero] at h1
  rw [mul_comm, Real.rpow_mul zero_le_two, h2] at h1
  norm_num at h1

/-- **That the powers of two unrelated prospects add up cannot be left out**: a metric with the
list, plus 1.

* `hX`: `GoalFree.ProspectOptionAxioms X`
* `X`: the metric (implicit), with `hX`: the list

The result is the negation of the axiom and the conjunction of the other five. -/
theorem optionOneAfterOther_needed (hX : ProspectOptionAxioms X) :
    ¬ AxiomOneAfterOther (fun S => X S + 1) ∧ AxiomUnsteered (fun S => X S + 1) ∧
      AxiomMorePlans (fun S => X S + 1) ∧ AxiomSeenLot (fun S => X S + 1) ∧
      AxiomOutOfReach (fun S => X S + 1) ∧ AxiomOptionsAdd (fun S => X S + 1) := by
  refine ⟨fun h => ?_, fun S Ω _ κ hS hκ hz => add_le_add_left (hX.unsteered S Ω κ hS hκ hz) 1,
    fun Ω _ v A B _ _ P Q hP hQ h => add_le_add_left (hX.morePlans Ω v A B P Q hP hQ h) 1, ?_,
    fun S Ω _ v hS hv => by simp only [hX.outOfReach S Ω v hS hv], fun S T hS hT => ?_⟩
  · have o : (point 1 1 0).Ok := ok_point one_pos le_rfl one_pos le_rfl
    have h1 := h _ _ o o
    simp only [hX.oneAfterOther _ _ o o] at h1
    linarith
  · obtain ⟨φ, hφ, h⟩ := hX.seenLot
    refine ⟨fun x => φ (x - 1), fun x y hxy => hφ (sub_lt_sub_right hxy 1),
      fun C _ γ S g0 g1 hS => ?_⟩
    simp only [add_sub_cancel_right]
    exact h C γ S g0 g1 hS
  · simp only [Real.rpow_add two_pos, hX.optionsAdd S T hS hT, add_mul]

/-- **The total volume of the outcomes**, whether they can be brought about or not.

* `S`: the prospect

The result is a real. -/
noncomputable def totalVol (S : Prospect) : ℝ := ∑ y, S.vol y

/-- the total volume is positive.

* `hS`: `S.Ok`
* `S`: the prospect (implicit), with `hS`: its laws

The result is the inequality. -/
theorem Ok.totalVol_pos {S : Prospect} (hS : S.Ok) : 0 < S.totalVol :=
  Finset.sum_pos (fun y _ => hS.vol y) (by
    obtain ⟨_, y, _⟩ := hS.some
    exact ⟨y, Finset.mem_univ y⟩)

/-- **That what is out of reach does not matter cannot be left out**: `log₂` of the total volume.

The result is the negation of the axiom and the conjunction of the other five. -/
theorem outOfReach_needed : ¬ AxiomOutOfReach (fun S => Real.logb 2 S.totalVol) ∧
    ProspectShared (fun S => Real.logb 2 S.totalVol) ∧
      AxiomOptionsAdd (fun S => Real.logb 2 S.totalVol) := by
  have two : ∀ {S : Prospect}, S.Ok → (2 : ℝ) ^ Real.logb 2 S.totalVol = S.totalVol :=
    fun hS => Real.rpow_logb two_pos (by norm_num) hS.totalVol_pos
  refine ⟨fun h => ?_, ⟨fun S Ω _ κ hS hκ hz => ?_, fun Ω _ v A B _ _ P Q hP hQ h => le_rfl,
    fun S T hS hT => ?_, fun x => 2 ^ x, fun x y h => Real.rpow_lt_rpow_of_exponent_lt one_lt_two h,
    fun C _ γ S g0 g1 hS => ?_⟩, fun S T hS hT => ?_⟩
  · have o : (point 1 1 0).Ok := ok_point one_pos le_rfl one_pos le_rfl
    have h1 := h _ Unit (fun _ => 1) o fun _ => one_pos
    have h2 := congrArg (fun x : ℝ => (2 : ℝ) ^ x) h1
    simp only [two o, two (o.idle (v := fun _ : Unit => (1 : ℝ)) fun _ => one_pos)] at h2
    have e1 : ((point 1 1 0).idle fun _ : Unit => (1 : ℝ)).totalVol = (point 1 1 0).totalVol + 1 :=
      (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) rfl (Fintype.sum_unique fun _ : Unit => 1))
    rw [e1] at h2
    linarith
  · refine le_of_eq (congrArg (Real.logb 2) ?_)
    show ∑ z, ∑ y, S.vol y * κ y z = ∑ y, S.vol y
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, hκ.2 y, mul_one]
  · have e : (S.andThen T).totalVol = S.totalVol * T.totalVol :=
      (Fintype.sum_prod_type _).trans (Finset.sum_mul_sum _ _ _ _).symm
    show Real.logb 2 (S.andThen T).totalVol = _
    rw [e, Real.logb_mul hS.totalVol_pos.ne' hT.totalVol_pos.ne']
  · have e : (Prospect.lot γ S).totalVol = ∑ c, γ c * (S c).totalVol :=
      (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun c _ =>
        (Finset.mul_sum Finset.univ (fun y => (S c).vol y) (γ c)).symm)
    show (2 : ℝ) ^ Real.logb 2 (Prospect.lot γ S).totalVol = ∑ c, γ c * 2 ^ Real.logb 2 _
    rw [two (ok_lot g0 g1 hS), e]
    exact Finset.sum_congr rfl fun c _ => by rw [two (hS c)]
  · show (2 : ℝ) ^ Real.logb 2 (S.choice T).totalVol = _
    rw [two (hS.choice hT), two hS, two hT]
    exact Fintype.sum_sum_type _

/-- **That slower and less sure plans add nothing cannot be left out**: `ζ` times the individual
power, where an outcome that comes with the chance `q` after the wait `D` counts
`q * E[e^(−r D)] ^ 2`.

* `hζ`, `hr`: `1 ≤ ζ`; `0 < r`
* `ζ`, `r`: the numbers (implicit), with `hζ`: at least 1, `hr`: positive

The result is the negation of the axiom and the conjunction of the other five. -/
theorem optionMorePlans_needed (hζ : 1 ≤ ζ) (hr : 0 < r) :
    ¬ AxiomMorePlans (fun S => ζ * prospectPower ζ 0 (S.atOnce (squareDisc r))) ∧
      AxiomUnsteered (fun S => ζ * prospectPower ζ 0 (S.atOnce (squareDisc r))) ∧
      AxiomOneAfterOther (fun S => ζ * prospectPower ζ 0 (S.atOnce (squareDisc r))) ∧
      AxiomSeenLot (fun S => ζ * prospectPower ζ 0 (S.atOnce (squareDisc r))) ∧
      AxiomOutOfReach (fun S => ζ * prospectPower ζ 0 (S.atOnce (squareDisc r))) ∧
      AxiomOptionsAdd (fun S => ζ * prospectPower ζ 0 (S.atOnce (squareDisc r))) := by
  have h0 : 0 < ζ := one_pos.trans_le hζ
  have hF := isTimeWeight_squareDisc hr.le
  obtain ⟨h2, h3, h4, h5, -⟩ := morePlans_needed hζ hr
  obtain ⟨h6, h7⟩ := prospectPower_optionsAdd h0 (le_refl (0 : ℝ))
  refine ⟨fun h => h2 fun Ω _ v A B _ _ P Q hP hQ h' =>
      le_of_mul_le_mul_left (h Ω v A B P Q hP hQ h') h0,
    fun S Ω _ κ hS hκ hz => mul_le_mul_of_nonneg_left (h3 S Ω κ hS hκ hz) h0.le,
    fun S T hS hT => by simp only [h4 S T hS hT, mul_add], ?_, fun S Ω _ v hS hv => ?_,
    fun S T hS hT => ?_⟩
  · obtain ⟨φ, hφ, h⟩ := h5
    refine ⟨fun x => φ (ζ⁻¹ * x), fun x y hxy => hφ (mul_lt_mul_of_pos_left hxy (inv_pos.2 h0)),
      fun C _ γ S g0 g1 hS => ?_⟩
    simp only [inv_mul_cancel_left₀ h0.ne']
    exact h C γ S g0 g1 hS
  · have e : (S.idle v).atOnce (squareDisc r) = (S.atOnce (squareDisc r)).idle v := by
      unfold Prospect.atOnce Prospect.idle
      congr 1
      funext a z
      rcases z with y | z <;> simp [hF.zero]
    show ζ * prospectPower ζ 0 ((S.idle v).atOnce (squareDisc r)) = _
    rw [e]
    exact h6 _ Ω v (hS.atOnce hF) hv
  · have e : (S.choice T).atOnce (squareDisc r)
        = (S.atOnce (squareDisc r)).choice (T.atOnce (squareDisc r)) := by
      unfold Prospect.atOnce Prospect.choice
      congr 1
      funext a z
      rcases a with a | b <;> rcases z with y | z <;> simp [hF.zero]
    show (2 : ℝ) ^ (ζ * prospectPower ζ 0 ((S.choice T).atOnce (squareDisc r))) = _
    rw [e]
    exact h7 _ _ (hS.atOnce hF) (hT.atOnce hF)

end Prospect

end GoalFree

end SafeAgents
