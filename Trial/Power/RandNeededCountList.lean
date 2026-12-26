import Trial.Power.RandNeededCountRivals
import Trial.Power.RandNeededChance
import Trial.Power.WholeMetricIndep

/-!
# Trial: none of the 25 conditions for durations with any law follows from the others

`TimeMetricClause` (`RandNeededCount.lean`) lists the 25 conditions that are left of the complete
list `TimeMetricAxioms` for durations with any law. **`timeMetricClause_needed`**: for each of them
there are four functions, the count `Φ` from the data, the power `f` of one player, the power `Ψ` of
all players and the rule `R` for one move, that meet the other 24 and not this one.

| Left out | Example |
|---|---|
| one of the nine axioms on the count | `timeCount_needed`, from `RandNeededCountRivals.lean` |
| no waypoint, no power | one bit more for everybody (`timePower_needed`) |
| bits | twice the power of one player (`timePower_needed`) |
| (P1) to (P5) | `WholeMetric.exists_onlyFails_agg`; durations play no role there |
| nine conditions on a move | `RandNeeded.lean`, `RandNeededRules.lean`, `RandNeededChance.lean` |

`RandNeededCountHier.lean` carries this over to metrics on hierarchies.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory Set WholeCount WholeLow WholeAgg WholeMetric
open scoped ENNReal

/-- **An example in the family meets exactly the other axioms on the count**, and both axioms on the
power of one player.

* `a`, `f`, `g`, `β`, `α`, `B`, `ζ`: the axiom and the member of the family (implicit)
* `h`: it is an example for `a`

The result is the conjunction of the two statements. -/
theorem WholeCount.TimeFamExcept.needed {a : TimeCountClause} {f g : ℝ → ℝ} {β α : ℝ}
    {B : Measure ℝ → ℝ} {ζ : ℝ} (h : TimeFamExcept a f g β α B ζ) :
    (∀ b : TimeCountClause, b.Holds (timeFam f g β α B) ↔ b ≠ a) ∧
      PowerAxioms (timeFam f g β α B) (famPower f g ζ) :=
  ⟨fun b => ⟨fun hb e => h.fails (e ▸ hb), fun hb => timeFam_holds h.base b (h.cond b hb)⟩,
    timeFam_power h.base h.exp_ne h.gate⟩

/-- **None of the nine axioms on the count follows from the others and the axioms on the power of
one player.**

* `a`: the axiom

The result is a function `Φ` of the data that meets exactly the axioms other than `a`, and a power
`f` of one player that goes with it. For `sameData` one waypoint is enough to see that `Φ` fails. -/
theorem timeCount_needed (a : TimeCountClause) :
    ∃ (Φ : Multiset TimeDatum → ℝ) (f : ℝ → ℝ), (∀ b : TimeCountClause, b.Holds Φ ↔ b ≠ a) ∧
      PowerAxioms Φ f ∧ (a = .sameData → ∃ e : TimeDatum, e.Good ∧ Φ {e} ≠ Φ {e.joint}) := by
  cases a with
  | theEnd => exact ⟨_, _, timeExcept_theEnd.needed.1, timeExcept_theEnd.needed.2, nofun⟩
  | sameData =>
    exact ⟨_, _, timeExcept_sameData.1.needed.1, timeExcept_sameData.1.needed.2,
      fun _ => timeExcept_sameData.2⟩
  | separate => exact ⟨_, _, timeExcept_separate.needed.1, timeExcept_separate.needed.2, nofun⟩
  | flat => exact ⟨_, _, timeExcept_flat.needed.1, timeExcept_flat.needed.2, nofun⟩
  | sooner => exact ⟨_, _, timeExcept_sooner.needed.1, timeExcept_sooner.needed.2, nofun⟩
  | someWait => exact ⟨_, _, timeExcept_someWait.needed.1, timeExcept_someWait.needed.2, nofun⟩
  | exchange => exact ⟨_, _, timeExcept_exchange.needed.1, timeExcept_exchange.needed.2, nofun⟩
  | unit => exact ⟨_, _, timeExcept_unit.needed.1, timeExcept_unit.needed.2, nofun⟩
  | split => exact ⟨_, _, timeExcept_split.needed.1, timeExcept_split.needed.2, nofun⟩

/-- **Neither of the two axioms on the power of one player follows from the rest.** With the count
of the note, one bit more for everybody breaks only the axiom that there is no power without a
waypoint; twice the power breaks only the axiom that halving a chance costs one bit.

* `hζ`: `0 < ζ`
* `ζ`, `ω`: the exponent and the discount rate of the count (implicit), with `hζ`: `0 < ζ`
* `R`, `Ψ`: the other two functions, which play no role

The result is the conjunction of the two statements. -/
theorem timePower_needed {ζ ω : ℝ} (hζ : 0 < ζ) (Ψ : Multiset (ℝ × ℝ) → ℝ)
    (R : MoveRule RandTime) :
    (¬ TimeMetricClause.noPower.Holds (timeCount ζ ω) (fun x => levelI ζ x + 1) Ψ R ∧
      TimeMetricClause.bits.Holds (timeCount ζ ω) (fun x => levelI ζ x + 1) Ψ R) ∧
    (TimeMetricClause.noPower.Holds (timeCount ζ ω) (fun x => 2 * levelI ζ x) Ψ R ∧
      ¬ TimeMetricClause.bits.Holds (timeCount ζ ω) (fun x => 2 * levelI ζ x) Ψ R) := by
  have h := powerAxioms_levelI (ω := ω) hζ
  have h0 : levelI ζ 1 = 0 := by rw [levelI, Real.logb_one, mul_zero]
  have hg : TimeDatum.Good ⟨1, 1, Measure.dirac 0, 1⟩ := good_one one_pos (isTimeLaw_dirac le_rfl)
  refine ⟨⟨fun k => ?_, fun k n c x x' hc hc1 hx hx' hk hn e => ?_⟩, ?_, fun k => ?_⟩
  · have k' : levelI ζ (timeCount ζ ω 0) + 1 = 0 := k
    rw [timeCount_zero, h0] at k'
    norm_num at k'
  · show levelI ζ x' + 1 = levelI ζ x + 1 + Real.logb 2 c
    rw [h.bits k n c x x' hc hc1 hx hx' hk hn e]
    ring
  · show 2 * levelI ζ (timeCount ζ ω 0) = 0
    rw [timeCount_zero, h0, mul_zero]
  · -- the chance 1/2 of the count `2^ζ` counts like the count 1 for sure
    have hx : (1 : ℝ) ≤ 2 ^ ζ := Real.one_le_rpow one_le_two hζ.le
    have e1 : (1 / 2 : ℝ) ^ ζ * 2 ^ ζ = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have e2 := timeCount_gate ζ ω (show (0 : ℝ) ≤ 1 / 2 by norm_num) (2 ^ ζ)
    have e3 := timeCount_gate ζ ω zero_le_one 1
    rw [e1] at e2
    rw [ENNReal.ofReal_one, one_smul, Real.one_rpow, mul_one] at e3
    have k' : 2 * levelI ζ 1 = 2 * levelI ζ (2 ^ ζ) + Real.logb 2 (1 / 2) :=
      k ⟨1, 1, Measure.dirac 0, 1⟩ 0 (1 / 2) (2 ^ ζ) 1 (by norm_num) (by norm_num) hx le_rfl hg
        forall_mem_none (e2.trans e3.symm)
    have e4 : levelI ζ (2 ^ ζ) = 1 := by
      rw [levelI, Real.logb_rpow two_pos (by norm_num), one_div_mul_cancel hζ.ne']
    rw [h0, e4, one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two] at k'
    norm_num at k'

/-- **Each condition of the shorter list is independent of the others.**

* `c`: the condition

The result is a choice of four functions that meet exactly the conditions other than `c`. For
`sameData` one waypoint is enough to see that the count fails; this is used on hierarchies. -/
theorem timeMetricClause_needed (c : TimeMetricClause) :
    ∃ (Φ : Multiset TimeDatum → ℝ) (f : ℝ → ℝ) (Ψ : Multiset (ℝ × ℝ) → ℝ) (R : MoveRule RandTime),
      (∀ c' : TimeMetricClause, c'.Holds Φ f Ψ R ↔ c' ≠ c) ∧
        (c = .count .sameData → ∃ e : TimeDatum, e.Good ∧ Φ {e} ≠ Φ {e.joint}) := by
  have only : ∀ {Φ : Multiset TimeDatum → ℝ} {f : ℝ → ℝ} {Ψ : Multiset (ℝ × ℝ) → ℝ}
      {R : MoveRule RandTime} {c : TimeMetricClause}, ¬ c.Holds Φ f Ψ R →
        (∀ c' : TimeMetricClause, c' ≠ c → c'.Holds Φ f Ψ R) →
          ∀ c' : TimeMetricClause, c'.Holds Φ f Ψ R ↔ c' ≠ c := fun hn h c' =>
    ⟨fun hc' e => hn (e ▸ hc'), h c'⟩
  -- the functions of the note meet all conditions, and with another power all but one
  obtain ⟨Φ, f, Ψ, R, h, ⟨f₁, n1, b1⟩, f₂, n2, b2⟩ : ∃ (Φ : Multiset TimeDatum → ℝ) (f : ℝ → ℝ)
      (Ψ : Multiset (ℝ × ℝ) → ℝ) (R : MoveRule RandTime),
      (∀ c : TimeMetricClause, c.Holds Φ f Ψ R) ∧
      (∃ f₁, ¬ TimeMetricClause.noPower.Holds Φ f₁ Ψ R ∧ TimeMetricClause.bits.Holds Φ f₁ Ψ R) ∧
        ∃ f₂, TimeMetricClause.noPower.Holds Φ f₂ Ψ R ∧ ¬ TimeMetricClause.bits.Holds Φ f₂ Ψ R := by
    have hR := (lowRand_iff (lowRuleUnit 1 1 (RandTime.disc 1))).2
      ⟨1, 1, 1, one_pos, one_pos, one_pos, fun _ _ _ => rfl⟩
    have pow := timePower_needed (ω := 0) one_pos (aggOf 1) (lowRuleUnit 1 1 (RandTime.disc 1))
    exact ⟨timeCount 1 0, levelI 1, aggOf 1, _, (timeParts_iff_short _ _ _ _).1
      ⟨timeCountAxioms_timeCount one_pos le_rfl, powerAxioms_levelI one_pos,
        (aggAxioms_iff _).2 ⟨1, one_pos, fun _ _ => rfl⟩, hR.1, hR.2⟩, ⟨_, pow.1⟩, _, pow.2⟩
  cases c with
  | count a =>
    obtain ⟨Φ, f, ha, hf, hs⟩ := timeCount_needed a
    refine ⟨Φ, f, Ψ, R, only (fun k => (ha a).1 k rfl) fun c' hc' => ?_, fun e => hs (by
      injection e)⟩
    cases c' with
    | count b => exact (ha b).2 fun e => hc' (congrArg _ e)
    | noPower => exact hf.noPower
    | bits => exact hf.bits
    | together b => exact h (.together b)
    | noTime => exact h .noTime
    | cutWait => exact h .cutWait
    | chanceBefore => exact h .chanceBefore
    | chanceAfter => exact h .chanceAfter
    | shift => exact h .shift
    | monoLater => exact h .monoLater
    | monoPower => exact h .monoPower
    | noCompTime => exact h .noCompTime
    | lawOnly => exact h .lawOnly
  | noPower =>
    refine ⟨Φ, f₁, Ψ, R, only n1 fun c' hc' => ?_, nofun⟩
    cases c'
    exacts [h (.count _), absurd rfl hc', b1, h (.together _), h .noTime, h .cutWait,
      h .chanceBefore, h .chanceAfter, h .shift, h .monoLater, h .monoPower, h .noCompTime,
      h .lawOnly]
  | bits =>
    refine ⟨Φ, f₂, Ψ, R, only b2 fun c' hc' => ?_, nofun⟩
    cases c'
    exacts [h (.count _), n2, absurd rfl hc', h (.together _), h .noTime, h .cutWait,
      h .chanceBefore, h .chanceAfter, h .shift, h .monoLater, h .monoPower, h .noCompTime,
      h .lawOnly]
  | together b =>
    obtain ⟨Ψ', hb⟩ := exists_onlyFails_agg b
    refine ⟨Φ, f, Ψ', R, only (fun k => (hb b).1 k rfl) fun c' hc' => ?_, nofun⟩
    cases c'
    exacts [h (.count _), h .noPower, h .bits, (hb _).2 fun e => hc' (congrArg _ e), h .noTime,
      h .cutWait, h .chanceBefore, h .chanceAfter, h .shift, h .monoLater, h .monoPower,
      h .noCompTime, h .lawOnly]
  | noTime =>
    obtain ⟨R', r, r7⟩ := rand_noTime_needed
    refine ⟨Φ, f, Ψ, R', only (fun k => (r .noTime).1 k rfl) fun c' hc' => ?_, nofun⟩
    cases c'
    exacts [h (.count _), h .noPower, h .bits, h (.together _), absurd rfl hc',
      (r .cutWait).2 nofun, (r .chanceBefore).2 nofun, (r .chanceAfter).2 nofun, (r .shift).2 nofun,
      (r .monoLater).2 nofun, (r .monoPower).2 nofun, (r .noComp).2 nofun, r7]
  | cutWait =>
    obtain ⟨R', r, r7⟩ := rand_cutWait_needed
    refine ⟨Φ, f, Ψ, R', only (fun k => (r .cutWait).1 k rfl) fun c' hc' => ?_, nofun⟩
    cases c'
    exacts [h (.count _), h .noPower, h .bits, h (.together _), (r .noTime).2 nofun,
      absurd rfl hc', (r .chanceBefore).2 nofun, (r .chanceAfter).2 nofun, (r .shift).2 nofun,
      (r .monoLater).2 nofun, (r .monoPower).2 nofun, (r .noComp).2 nofun, r7]
  | chanceBefore =>
    obtain ⟨R', r, r7⟩ := rand_chanceBefore_needed
    refine ⟨Φ, f, Ψ, R', only (fun k => (r .chanceBefore).1 k rfl) fun c' hc' => ?_, nofun⟩
    cases c'
    exacts [h (.count _), h .noPower, h .bits, h (.together _), (r .noTime).2 nofun,
      (r .cutWait).2 nofun, absurd rfl hc', (r .chanceAfter).2 nofun, (r .shift).2 nofun,
      (r .monoLater).2 nofun, (r .monoPower).2 nofun, (r .noComp).2 nofun, r7]
  | chanceAfter =>
    obtain ⟨R', r, r7⟩ := rand_chanceAfter_needed
    refine ⟨Φ, f, Ψ, R', only (fun k => (r .chanceAfter).1 k rfl) fun c' hc' => ?_, nofun⟩
    cases c'
    exacts [h (.count _), h .noPower, h .bits, h (.together _), (r .noTime).2 nofun,
      (r .cutWait).2 nofun, (r .chanceBefore).2 nofun, absurd rfl hc', (r .shift).2 nofun,
      (r .monoLater).2 nofun, (r .monoPower).2 nofun, (r .noComp).2 nofun, r7]
  | shift =>
    obtain ⟨R', r, r7⟩ := rand_shift_needed
    refine ⟨Φ, f, Ψ, R', only (fun k => (r .shift).1 k rfl) fun c' hc' => ?_, nofun⟩
    cases c'
    exacts [h (.count _), h .noPower, h .bits, h (.together _), (r .noTime).2 nofun,
      (r .cutWait).2 nofun, (r .chanceBefore).2 nofun, (r .chanceAfter).2 nofun, absurd rfl hc',
      (r .monoLater).2 nofun, (r .monoPower).2 nofun, (r .noComp).2 nofun, r7]
  | monoLater =>
    obtain ⟨R', r, r7⟩ := rand_monoLater_needed
    refine ⟨Φ, f, Ψ, R', only (fun k => (r .monoLater).1 k rfl) fun c' hc' => ?_, nofun⟩
    cases c'
    exacts [h (.count _), h .noPower, h .bits, h (.together _), (r .noTime).2 nofun,
      (r .cutWait).2 nofun, (r .chanceBefore).2 nofun, (r .chanceAfter).2 nofun, (r .shift).2 nofun,
      absurd rfl hc', (r .monoPower).2 nofun, (r .noComp).2 nofun, r7]
  | monoPower =>
    obtain ⟨R', r, r7⟩ := rand_monoPower_needed
    refine ⟨Φ, f, Ψ, R', only (fun k => (r .monoPower).1 k rfl) fun c' hc' => ?_, nofun⟩
    cases c'
    exacts [h (.count _), h .noPower, h .bits, h (.together _), (r .noTime).2 nofun,
      (r .cutWait).2 nofun, (r .chanceBefore).2 nofun, (r .chanceAfter).2 nofun, (r .shift).2 nofun,
      (r .monoLater).2 nofun, absurd rfl hc', (r .noComp).2 nofun, r7]
  | noCompTime =>
    obtain ⟨R', r, r7⟩ := rand_noComp_needed
    refine ⟨Φ, f, Ψ, R', only (fun k => (r .noComp).1 k rfl) fun c' hc' => ?_, nofun⟩
    cases c'
    exacts [h (.count _), h .noPower, h .bits, h (.together _), (r .noTime).2 nofun,
      (r .cutWait).2 nofun, (r .chanceBefore).2 nofun, (r .chanceAfter).2 nofun, (r .shift).2 nofun,
      (r .monoLater).2 nofun, (r .monoPower).2 nofun, absurd rfl hc', r7]
  | lawOnly =>
    obtain ⟨R', r, r7⟩ := rand_lawOnly_needed
    refine ⟨Φ, f, Ψ, R', only r7 fun c' hc' => ?_, nofun⟩
    cases c'
    exacts [h (.count _), h .noPower, h .bits, h (.together _), r.noTime, r.cut.cutWait,
      r.cut.chanceBefore, r.cut.chanceAfter, r.shift, r.monoLater, r.monoPower, r.noComp,
      absurd rfl hc']

end SafeAgents
