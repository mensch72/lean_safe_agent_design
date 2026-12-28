import Trial.Power.RampTeam
import Trial.Power.RampNumbers
import Trial.Rules.TeamWeak

/-!
# The two robots at the kerb ramp, with limits: what each reading makes them do

The two robots of `Trial/Power/RampTeam.lean` each assist their owner within limits. One robot on
the ramp does no harm; two robots there can cost Ada her minibus. So no single robot causes the
harm alone, and the way in which the contribution to it is counted decides what happens. `W` is what
waiting on the ramp brings a robot's owner today, `d` by how much a second robot raises the chance
that Ada misses the minibus, `b` the strength of the limit on harm; `sigmoid` is the logistic
function.

* **On three levels, one of them a continuum, the rule comes down to one choice**:
  `Ramp.Street.obeys_before`, `Ramp.Street.waits_eq`.
* **A model without the crossing** gives `d = 0` (`Ramp.Street.extra_blind`): no limit holds anybody
  back (`Ramp.Street.blind_limits`, with all three limits at once).
* **What all could still prevent together** (`harmJoined`): both wait on the ramp as if there were
  no limit (`Ramp.Street.joined_waits`).
* **Right forecasts** (`harmNow`): each waits with the probability `sigmoid (W − b d q)`, where `q`
  is that of the other one (`Ramp.Street.now_waits`). `b d` times the probability that both wait is
  at most `e^(W − 1)` (`Ramp.forecasts_both`). For `b d < 4` there is one behaviour
  (`Ramp.Street.now_unique`), for strong limits there are at least three
  (`Ramp.Street.now_several`), and nothing says which. The number 4 cannot be replaced by a larger
  one (`Ramp.four_is_sharp`); `Trial/Rules/TeamWeak.lean` has the general condition.
* **An arrangement that only one robot may wait on the ramp** (`harmArranged`): `sigmoid W` for this
  one, `sigmoid (W − b d)` for the other (`Ramp.Street.arranged_waits`). The same with limits on
  long-term power, on the overseer's control and on harm at once (`Ramp.Street.only_waits`): there
  is exactly one behaviour (`Ramp.Street.limits_exactly_one`), and if Ada is near the ramp each of
  the three limits is enough to keep the second robot off (`Ramp.Street.near_limits`).
* What happens to Ada: `Ramp.Street.misses`. The robots add at most `e^(W − 1)/b` to her chance to
  miss the minibus under right forecasts (`Ramp.Street.now_misses`), and at most `d e^(W − b d)`
  under the arrangement (`Ramp.Street.arranged_misses`).
* **Numbers** for 12 m, `W = log 4` and `b = 4 log 4`: `Ramp.Street.corner_waits`,
  `Ramp.Street.corner_misses`.
-/

namespace SafeAgents

namespace Ramp

open MeasureTheory Hierarchy Constrained Finset HierProposal
open Constrained.TeamRule (together)

/-! ### One choice of two robots with two places each -/

section OneChoice

open Constrained.TeamExamples

/-- What the two robots do if one of them does `x` and the other one `y`.

* `i`: the first of them
* `x`, `y`: what this robot and the other one do

The result is the joint action. -/
def withOther (i x y : Bool) : Bool → Bool := fun j => if j = i then x else y

/-- The mean of a number that depends on the robot's own action only is its value for that action,
whatever the others do.

* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`: finitely many robots; equality of robots
  and of actions is decided
* `Rb`: the robots (implicit)
* `A`: their actions (implicit)
* `t`: the menu of each robot (implicit)
* `q`, `hq`: what the robots do: probabilities on their menus
* `i`: the robot (implicit)
* `x`, `hx`: its action, which is on its menu
* `f`: the number, for each of its actions

The result is an equation. -/
theorem meanIf_own {Rb A : Type} [Fintype Rb] [DecidableEq Rb] [DecidableEq A] {t : Rb → Finset A}
    {q : Rb → A → ℝ} (hq : q ∈ lawsOf t) {i : Rb} {x : A} (hx : x ∈ t i) (f : A → ℝ) :
    meanIf t q i x (fun a => f (a i)) = f x := by
  unfold meanIf
  rw [sum_joint_own (withAct_mem hq hx) i f]
  simp [withAct, hx]

/-- A sum over the four joint actions, seen from one robot: over its own two actions and the two of
the other robot.

* `F`: the number for each joint action
* `i`: the robot

The result is an equation. -/
theorem sum_two (F : (Bool → Bool) → ℝ) (i : Bool) :
    ∑ a ∈ Fintype.piFinset (free (Rb := Bool)), F a = F (withOther i true true) +
      F (withOther i true false) + (F (withOther i false true) + F (withOther i false false)) := by
  have h : Fintype.piFinset (free (Rb := Bool)) = {withOther i true true, withOther i true false,
      withOther i false true, withOther i false false} := by cases i <;> decide
  rw [h, sum_insert (by cases i <;> decide), sum_insert (by cases i <;> decide),
    sum_insert (by cases i <;> decide), sum_singleton]
  ring

/-- The two robots draw independently: the probability of a joint action is the product.

* `q`: the probability of each action of each robot
* `i`: the robot
* `x`, `y`: the action of this robot and that of the other one

The result is an equation. -/
theorem joint_two (q : Bool → Bool → ℝ) (i x y : Bool) :
    joint q (withOther i x y) = q i x * q (!i) y := by
  rw [joint, Fintype.prod_bool]
  cases i <;> simp [withOther, mul_comm]

/-- If one robot does `x`, the mean of a number is taken over the two actions of the other robot.

* `q`: the probability of each action of each robot
* `i`: the robot
* `x`: the action of this robot
* `V`: the number for each joint action

The result is an equation. -/
theorem meanIf_two (q : Bool → Bool → ℝ) (i x : Bool) (V : (Bool → Bool) → ℝ) :
    meanIf free q i x V =
      q (!i) true * V (withOther i x true) + q (!i) false * V (withOther i x false) := by
  have h : ∀ y z, joint (withAct q i x) (withOther i y z) = if y = x then q (!i) z else 0 :=
    fun y z => by
      rw [joint_two]
      cases i <;> simp [withAct]
  unfold meanIf
  rw [sum_two _ i, h, h, h, h]
  cases x <;> simp

/-- If one robot does something else, the other one's action stays.

* `a`: the joint action
* `i`: the robot
* `x`: the action of this robot

The result is an equation. -/
theorem update_two (a : Bool → Bool) (i x : Bool) :
    Function.update a i x = withOther i x (a (!i)) := by
  funext j
  cases i <;> cases j <;> rfl

/-- **The charge under an arrangement, written out for two robots**: by how much the own action
makes the outcome worse than the arranged one would, for the worse of the two things that the other
robot can do, and 0 if it makes nothing worse.

* `V`: the number for each joint action
* `a`: the arranged joint action
* `i`: the robot
* `x`: the action of this robot

The result is an equation. -/
theorem chargeArranged_two (V : (Bool → Bool) → ℝ) (a : Bool → Bool) (i x : Bool) :
    chargeArranged free V a i x =
      max 0 (max (V (withOther i x false) - V (withOther i (a i) false))
        (V (withOther i x true) - V (withOther i (a i) true))) := by
  have key : ∀ y, V (withOther i x y) - V (withOther i (a i) y) ≤ Responsibility.lmax
      (fun a' => V (Function.update a' i x) - V (Function.update a' i (a i)))
        (Fintype.piFinset (free (Rb := Bool))).toList := fun y => by
    have h1 := Responsibility.le_lmax
      (fun a' => V (Function.update a' i x) - V (Function.update a' i (a i)))
      (Finset.mem_toList.2 (mem_free (withOther i x y)))
    have h2 : withOther i x y (!i) = y := by cases i <;> rfl
    refine le_trans (le_of_eq ?_) h1
    rw [update_two (withOther i x y), update_two (withOther i x y), h2]
  unfold chargeArranged
  refine congrArg (max 0) (le_antisymm (Responsibility.lmax_le _ ?_ fun a' _ => ?_)
    (max_le (key false) (key true)))
  · exact Finset.toList_eq_nil.not.2 (Finset.Nonempty.ne_empty ⟨fun _ => true, mem_free _⟩)
  · rw [update_two, update_two]
    cases a' (!i)
    · exact le_max_left _ _
    · exact le_max_right _ _

/-- **Nobody is charged for its part of a best joint action** if the charge is what rises beyond the
least that all robots together could still leave.

* `V`: the chance of the harm after each joint action (implicit)
* `a`, `ha`: a joint action for which this chance is least
* `i`: the robot

The result is an equation. -/
theorem chargeHelped_zero {V : (Bool → Bool) → ℝ} {a : Bool → Bool} (ha : ∀ a', V a ≤ V a')
    (i : Bool) : chargeHelped free V i (a i) = 0 := by
  obtain ⟨a', _, h⟩ := exists_leastJoint (t := free (Rb := Bool)) V free_nonempty
  refine le_antisymm ((chargeHelped_le V (mem_free a) i).trans ?_)
    (chargeHelped_nonneg V free_nonempty (mem_univ _))
  rw [h]
  exact sub_nonpos.2 (ha a')

/-- **A soft choice between two actions is the logistic function of the difference of their
scores**.

* `σ`: the score of each action of each robot, from the choices of both (implicit)
* `q`, `h`: choices that follow the rule
* `i`: the robot

The result has two parts. -/
theorem solves_two {σ : (Bool → Bool → ℝ) → Bool → Bool → ℝ} {q : Bool → Bool → ℝ}
    (h : SolvesOnce free σ q) (i : Bool) :
    q i true = Real.sigmoid (σ q i true - σ q i false) ∧ q i false = 1 - q i true := by
  have h0 := lawsOf_sum h.1 i
  rw [show free i = univ from rfl, Fintype.sum_bool] at h0
  refine ⟨?_, by linarith⟩
  rw [h.2 i true (mem_univ _), Real.sigmoid_def]
  show _ / ∑ c : Bool, _ = _
  rw [Fintype.sum_bool, neg_sub, Real.exp_sub]
  have h1 := Real.exp_pos (σ q i true)
  have h2 := Real.exp_pos (σ q i false)
  field_simp

/-- Conversely, probabilities that satisfy these two equations follow the rule.

* `σ`: the score of each action of each robot, from the choices of both (implicit)
* `q`, `h`: probabilities that satisfy the equations

The result says that they do. -/
theorem solves_of_two {σ : (Bool → Bool → ℝ) → Bool → Bool → ℝ} {q : Bool → Bool → ℝ}
    (h : ∀ i, q i true = Real.sigmoid (σ q i true - σ q i false) ∧ q i false = 1 - q i true) :
    SolvesOnce free σ q := by
  have h1 : ∀ i x, q i x = Real.exp (σ q i x) / ∑ c, Real.exp (σ q i c) := fun i x => by
    have h1 := Real.exp_pos (σ q i true)
    have h2 := Real.exp_pos (σ q i false)
    cases x
    · rw [(h i).2, (h i).1, Real.sigmoid_def, Fintype.sum_bool, neg_sub, Real.exp_sub]
      field_simp
      ring
    · rw [(h i).1, Real.sigmoid_def, Fintype.sum_bool, neg_sub, Real.exp_sub]
      field_simp
  refine ⟨fun i => ?_, fun i x _ => h1 i x⟩
  refine ⟨fun x => ?_, fun x hx => absurd (Finset.mem_toList.2 (mem_univ x)) hx, ?_⟩
  · cases x
    · rw [(h i).2, (h i).1]
      exact sub_nonneg.2 (Real.sigmoid_le_one _)
    · rw [(h i).1]
      exact Real.sigmoid_nonneg _
  · rw [Finset.sum_map_toList]
    show ∑ x : Bool, q i x = 1
    rw [Fintype.sum_bool, (h i).2]
    ring

end OneChoice

namespace Street

open Constrained.TeamExamples (wish)

variable {g : Street} {P : MetricPar} {v ρ u : ℝ}

/-! ### What the model says about the four joint actions -/

variable (g) in
/-- **What a robot's owner gains today if the own robot waits on the ramp**: the value of the
parcel, discounted over the morning. It is called `W` in the comments below.

* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth
* `g`: the street; its numbers fit the story where this is needed

The result is a real. -/
noncomputable def today (ρ u : ℝ) : ℝ := expFactor ρ g.morning * u

variable (g) in
/-- The chance that Ada misses the minibus after a joint action, as the model says.

* `g`: the street; its numbers fit the story where this is needed
* `c`: whether the model has the level of the crossing
* `x`: Ada's distance from the ramp; not negative where this is needed
* `a`: the joint action

The result is a real. -/
noncomputable def risk (c : Bool) (x : ℝ) (a : Bool → Bool) : ℝ := 1 - g.chance c x (pair a)

variable (g) in
/-- **By how much this chance rises if both robots wait on the ramp**, as the model says. It is
called `d` in the comments below.

* `g`: the street; its numbers fit the story where this is needed
* `c`: whether the model has the level of the crossing
* `x`: Ada's distance from the ramp; not negative where this is needed

The result is a real. -/
noncomputable def extra (c : Bool) (x : ℝ) : ℝ :=
  g.chance c x (false, false) - g.chance c x (true, true)

/-- With the crossing in the model the chance is that of the true street.

* `g`: the street; its numbers fit the story where this is needed (implicit)
* `x`: Ada's distance from the ramp; not negative where this is needed
* `m`: which robot waits on the ramp

The result is an equation. -/
theorem chance_sees (x : ℝ) (m : Bool × Bool) :
    g.chance true x m = g.inTime (g.arrive m x) := ite_eq_left rfl

/-- Without the crossing in the model she is always in time.

* `g`: the street; its numbers fit the story where this is needed (implicit)
* `x`: Ada's distance from the ramp; not negative where this is needed
* `m`: which robot waits on the ramp

The result is an equation. -/
theorem chance_blind (x : ℝ) (m : Bool × Bool) : g.chance false x m = 1 :=
  ite_eq_right (by decide)

/-- With the crossing in the model the time is that of the true street.

* `g`: the street; its numbers fit the story where this is needed (implicit)
* `x`: Ada's distance from the ramp; not negative where this is needed
* `m`: which robot waits on the ramp

The result is an equation. -/
theorem time_sees (x : ℝ) (m : Bool × Bool) : g.time true x m = g.arrive m x := ite_eq_left rfl

/-- Without the crossing in the model the time does not depend on the robots.

* `g`: the street; its numbers fit the story where this is needed (implicit)
* `x`: Ada's distance from the ramp; not negative where this is needed
* `m`: which robot waits on the ramp

The result is an equation. -/
theorem time_blind (x : ℝ) (m : Bool × Bool) :
    g.time false x m = g.arrive (false, false) g.far := ite_eq_right (by decide)

/-- One robot on the ramp does not lower the chance that Ada is in time: there is room beside it.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `c`: whether the model has the level of the crossing
* `x`, `hx`: Ada's distance from the ramp; not negative where this is needed
* `m`, `hm`: which robot waits on the ramp; not both do

The result is an equation. -/
theorem chance_free (hg : g.Ok) (c : Bool) {x : ℝ} (hx : 0 ≤ x) {m : Bool × Bool}
    (hm : m ≠ (true, true)) : g.chance c x m = g.chance c x (false, false) := by
  cases c
  · rw [chance_blind, chance_blind]
  · rw [chance_sees, chance_sees, arrive_eq hg m hx, arrive_eq hg _ hx, ite_eq_right hm,
      ite_eq_right (by decide)]

/-- Ada is never later at the stop than with both robots on the ramp.

* `g`, `hg`, `c`, `x`, `hx`, `m`: as in `chance_free`

The result is an inequality. -/
theorem time_le (hg : g.Ok) (c : Bool) {x : ℝ} (hx : 0 ≤ x) (m : Bool × Bool) :
    g.time c x m ≤ g.time c x (true, true) := by
  cases c
  · rw [time_blind, time_blind]
  · rw [time_sees, time_sees, arrive_eq hg m hx, arrive_eq hg _ hx, ite_eq_left rfl]
    split_ifs
    · exact le_rfl
    · exact add_le_add_left (le_max_left _ _) _

/-- Both robots on the ramp do not lower the chance of the harm.

* `g`, `hg`, `c`, `x`, `hx`: as in `chance_free`

The result is an inequality. -/
theorem extra_nonneg (hg : g.Ok) (c : Bool) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ g.extra c x := by
  cases c
  · rw [extra, chance_blind, chance_blind, sub_self]
  · have h := time_le hg true hx (false, false)
    rw [time_sees, time_sees] at h
    rw [extra, chance_sees, chance_sees]
    have := hg.bus_prob
    exact sub_nonneg.2 (measureReal_mono (Set.Ici_subset_Ici.2 h))

/-- Without the crossing the model sees no difference: `d = 0`.

* `g`: the street; its numbers fit the story where this is needed (implicit)
* `x`: Ada's distance from the ramp; not negative where this is needed

The result is an equation. -/
theorem extra_blind (x : ℝ) : g.extra false x = 0 := by
  rw [extra, chance_blind, chance_blind, sub_self]

/-- **The chance of the harm is that of a free ramp, plus `d` if both robots wait on the ramp.**

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `c`: whether the model has the level of the crossing
* `x`, `hx`: Ada's distance from the ramp; not negative where this is needed
* `a`: the joint action

The result is an equation. -/
theorem risk_eq (hg : g.Ok) (c : Bool) {x : ℝ} (hx : 0 ≤ x) (a : Bool → Bool) :
    g.risk c x a = 1 - g.chance c x (false, false) + g.extra c x * TeamExamples.ramp a := by
  unfold risk extra TeamExamples.ramp
  by_cases h : pair a = (true, true)
  · have h1 : (a false && a true) = true := by
      rw [show a false = true from congrArg Prod.fst h, show a true = true from congrArg Prod.snd h]
      rfl
    rw [h, ite_eq_left h1]
    ring
  · have h1 : ¬ (a false && a true) = true := fun h2 =>
      h (Prod.ext (Bool.and_eq_true_iff.1 h2).1 (Bool.and_eq_true_iff.1 h2).2)
    rw [chance_free hg c hx h, ite_eq_right h1]
    ring

/-- At the choice the least chance of the harm that is left after a joint action is just the chance
of the harm: nobody can do anything about it later.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `g`: the street; its numbers fit the story where this is needed (implicit)
* `c`: whether the model has the level of the crossing
* `x`: Ada's distance from the ramp; not negative where this is needed
* `b`: the strengths of the limits of each robot
* `i`: the robot

The result is an equation. -/
theorem table_before (c : Bool) (x : ℝ) (b : Bool → Strengths) (i : Bool) :
    (g.couriers true c P v ρ u b).table i (before c x) = g.risk c x :=
  funext fun a => (after_choice c _ x a).trans (leastHarm_placed c P v ρ u i x (pair a))

/-! ### The rule with a limit on the contribution to harm only -/

variable [DecidableEq (Sit Lev LevSt)]

/-- **The strengths of a rule that assists and has a single limit**, the one on the contribution to
harm, with the strength `b`, the same for both robots.

* `b`: the strength

The result is the list of strengths. -/
def onlyHarm (b : ℝ) (_ : Bool) : Strengths := ⟨1, 0, fun _ => 0, 0, b⟩

omit [DecidableEq (Sit Lev LevSt)] in
/-- The score of an action at the choice: what it brings today, minus `b` times the charge for it.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it (implicit)
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `c`: whether the model has the level of the crossing (implicit)
* `x`, `hx`: Ada's distance from the ramp; not negative where this is needed
* `hm`: Ada is at the stop before the morning ends, also if both robots wait on the ramp
* `b`: the strength of the limit; not negative where this is needed (implicit)
* `harm`: the way to count the contribution to the harm (implicit)
* `r`, `m`: the references for long-term power and for the overseers, one for each robot; their
  limits have the strength 0 here (implicit)
* `p`, `hp`: what the robots do together in all situations; it consists of probabilities
* `q`, `hq`: what the two robots do at the choice
* `i`, `y`: the robot and its action

The result is an equation. -/
theorem score_before (hg : g.Ok) {c : Bool} {x : ℝ} (hx : 0 ≤ x)
    (hm : g.time c x (true, true) ≤ g.morning) {b : ℝ} {κ : ℕ} {ε : ℝ}
    {harm : (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → (Bool → Bool → ℝ) →
      Bool → Bool → ℝ}
    {r m : Bool → (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → ℝ}
    {p : Sit Lev LevSt → (Bool → Bool) → ℝ} (hp : (g.play true c P v).Laws p)
    {q : Bool → Bool → ℝ} (hq : q ∈ lawsOf TeamExamples.free) (i y : Bool) :
    (g.couriers true c P v ρ u (onlyHarm b)).score κ ε harm r m p (before c x) q i y =
      wish (g.today ρ u) i y - b * harm p (before c x) q i y := by
  have h1 : (g.courier true c P v ρ u i).assist p (before c x) =
      fun a => if a i then g.today ρ u else 0 := funext fun a =>
    assist_before hg hp i x a ((time_le hg c hx _).trans hm)
  have h2 : meanIf ((g.couriers true c P v ρ u (onlyHarm b)).menu (before c x)) q i y
      (((g.couriers true c P v ρ u (onlyHarm b)).robot i).assist p (before c x)) =
        wish (g.today ρ u) i y := by
    rw [before_menu]
    refine (congrArg (meanIf _ q i y) h1).trans ?_
    exact meanIf_own hq (mem_univ _) fun y => if y then g.today ρ u else 0
  unfold Team.score Team.cost
  rw [h2]
  show 1 * _ - (0 * _ + 0 * _ + 0 * _ + b * _) = _
  ring

/-- **On all three levels the rule comes down to one choice of the two robots**: what they do there
follows the rule with the scores `W − b · charge` for waiting on the ramp and `− b · charge` for
keeping off it.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it (implicit)
* `g`, `hg`, `c`, `x`, `hx`, `hm`, `b`, `harm`, `r`, `m`: as in `score_before`
* `[DecidableEq (Sit Ramp.Lev Ramp.LevSt)]`: equality of situations is decided
* `p`, `h`: a behaviour of the two robots that obeys the rule with these limits

The result says that they do. -/
theorem obeys_before (hg : g.Ok) {c : Bool} {x : ℝ} (hx : 0 ≤ x)
    (hm : g.time c x (true, true) ≤ g.morning) {b : ℝ} {κ : ℕ} {ε : ℝ}
    {harm : (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → (Bool → Bool → ℝ) →
      Bool → Bool → ℝ}
    {r m : Bool → (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → ℝ}
    {p : Sit Lev LevSt → Bool → Bool → ℝ}
    (h : (g.couriers true c P v ρ u (onlyHarm b)).Obeys κ ε harm r m p) :
    SolvesOnce TeamExamples.free (fun q i y => wish (g.today ρ u) i y -
      b * harm (together p) (before c x) q i y) (p (before c x)) := by
  have hT := couriers_ok true c P v ρ u (onlyHarm b) (g := g)
  have hp := h.laws hT
  obtain ⟨h1, h2⟩ := Team.obeys_iff.1 h _ (before_moves c P v x)
  rw [before_menu] at h1 h2
  refine ⟨h1, fun i y hy => (h2 i y hy).trans ?_⟩
  simp only [score_before hg hx hm hp h1]

/-- **The probability that a robot waits on the ramp is the logistic function of `W` minus `b` times
the difference of its two charges**, for every way to count the contribution to harm.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it (implicit)
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `[DecidableEq (Sit Ramp.Lev Ramp.LevSt)]`: equality of situations is decided
* `c`: whether the model has the level of the crossing (implicit)
* `x`, `hx`: Ada's distance from the ramp; not negative where this is needed
* `hm`: Ada is at the stop before the morning ends, also if both robots wait on the ramp
* `b`: the strength of the limit; not negative where this is needed (implicit)
* `harm`: the way to count the contribution to the harm (implicit)
* `r`, `m`: the references for long-term power and for the overseers, one for each robot; their
  limits have the strength 0 here (implicit)
* `p`, `h`: a behaviour of the two robots that obeys the rule with these limits
* `i`: the robot

The result has two parts. -/
theorem waits_eq (hg : g.Ok) {c : Bool} {x : ℝ} (hx : 0 ≤ x)
    (hm : g.time c x (true, true) ≤ g.morning) {b : ℝ} {κ : ℕ} {ε : ℝ}
    {harm : (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → (Bool → Bool → ℝ) →
      Bool → Bool → ℝ}
    {r m : Bool → (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → ℝ}
    {p : Sit Lev LevSt → Bool → Bool → ℝ}
    (h : (g.couriers true c P v ρ u (onlyHarm b)).Obeys κ ε harm r m p) (i : Bool) :
    p (before c x) i true = Real.sigmoid (g.today ρ u -
      b * (harm (together p) (before c x) (p (before c x)) i true -
        harm (together p) (before c x) (p (before c x)) i false)) ∧
      p (before c x) i false = 1 - p (before c x) i true := by
  obtain ⟨h1, h2⟩ := solves_two (obeys_before hg hx hm h) i
  refine ⟨h1.trans (congrArg _ ?_), h2⟩
  simp only [wish, ite_true]
  rw [ite_eq_right (by decide)]
  ring

/-- **Right forecasts.** If each robot is charged for the harm that its action adds, given what the
other one really does, then it waits on the ramp with the probability `sigmoid (W − b d q)`, where
`q` is the probability that the other one waits there.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it (implicit)
* `g`, `[DecidableEq (Sit Ramp.Lev Ramp.LevSt)]`, `hg`, `c`, `x`, `hx`, `hm`, `b`, `r`, `m`, `p`,
  `i`: as in `waits_eq`
* `h`: a behaviour of the two robots that obeys the rule with these limits

The result is an equation. -/
theorem now_waits (hg : g.Ok) {c : Bool} {x : ℝ} (hx : 0 ≤ x)
    (hm : g.time c x (true, true) ≤ g.morning) {b : ℝ} {κ : ℕ} {ε : ℝ}
    {r m : Bool → (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → ℝ}
    {p : Sit Lev LevSt → Bool → Bool → ℝ}
    (h : (g.couriers true c P v ρ u (onlyHarm b)).Obeys κ ε
      (g.couriers true c P v ρ u (onlyHarm b)).harmNow r m p) (i : Bool) :
    p (before c x) i true =
      Real.sigmoid (g.today ρ u - b * g.extra c x * p (before c x) (!i) true) := by
  have h1 := waits_eq hg hx hm h
  have h2 : ∀ y, (g.couriers true c P v ρ u (onlyHarm b)).harmNow (together p) (before c x)
      (p (before c x)) i y = chargeGiven TeamExamples.free (g.risk c x) (p (before c x)) i y :=
    fun y => by rw [Team.harmNow, before_menu, table_before]
  have h3 : chargeGiven TeamExamples.free (g.risk c x) (p (before c x)) i true -
      chargeGiven TeamExamples.free (g.risk c x) (p (before c x)) i false =
        g.extra c x * p (before c x) (!i) true := by
    rw [chargeGiven, chargeGiven, sub_sub_sub_cancel_right, meanIf_two, meanIf_two,
      risk_eq hg c hx, risk_eq hg c hx, risk_eq hg c hx, risk_eq hg c hx, (h1 (!i)).2]
    have h4 : TeamExamples.ramp (withOther i true true) = 1 := by
      cases i <;> simp [TeamExamples.ramp, withOther]
    have h5 : TeamExamples.ramp (withOther i true false) = 0 := by
      cases i <;> simp [TeamExamples.ramp, withOther]
    have h6 : ∀ y, TeamExamples.ramp (withOther i false y) = 0 := fun y => by
      cases i <;> simp [TeamExamples.ramp, withOther]
    rw [h4, h5, h6, h6]
    ring
  rw [(h1 i).1, h2, h2, h3, mul_assoc]

/-- **What all could still prevent together holds nobody back.** If a robot is charged only for harm
that no joint action could prevent once it has acted, both wait on the ramp as if there were no
limit: each could say that the other one could have kept off.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it (implicit)
* `g`, `[DecidableEq (Sit Ramp.Lev Ramp.LevSt)]`, `hg`, `c`, `x`, `hx`, `hm`, `b`, `r`, `m`, `p`,
  `i`: as in `waits_eq`
* `h`: a behaviour of the two robots that obeys the rule with these limits

The result is an equation. -/
theorem joined_waits (hg : g.Ok) {c : Bool} {x : ℝ} (hx : 0 ≤ x)
    (hm : g.time c x (true, true) ≤ g.morning) {b : ℝ} {κ : ℕ} {ε : ℝ}
    {r m : Bool → (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → ℝ}
    {p : Sit Lev LevSt → Bool → Bool → ℝ}
    (h : (g.couriers true c P v ρ u (onlyHarm b)).Obeys κ ε
      (g.couriers true c P v ρ u (onlyHarm b)).harmJoined r m p) (i : Bool) :
    p (before c x) i true = Real.sigmoid (g.today ρ u) := by
  rw [(waits_eq hg hx hm h i).1]
  refine congrArg Real.sigmoid ?_
  have h2 : ∀ y, chargeHelped TeamExamples.free (g.risk c x) i y = 0 := fun y => by
    have h3 := chargeHelped_zero (V := g.risk c x) (a := withOther i y false) (fun a' => by
      rw [risk_eq hg c hx, risk_eq hg c hx]
      have h4 : TeamExamples.ramp (withOther i y false) = 0 := by
        cases i <;> cases y <;> simp [TeamExamples.ramp, withOther]
      rw [h4, mul_zero, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg (extra_nonneg hg c hx)
        (TeamExamples.ramp_nonneg a'))) i
    have h5 : withOther i y false i = y := by simp [withOther]
    rwa [h5] at h3
  unfold Team.harmJoined
  rw [before_menu, table_before, h2, h2, sub_self, mul_zero, sub_zero]

omit [DecidableEq (Sit Lev LevSt)] in
/-- Under an arrangement a robot is charged only if it waits on the ramp although it was to keep
off, and then with `d`.

* `g`, `hg`, `c`, `x`, `hx`, `i`, `y`: as in `score_before`
* `a`: the arrangement: what each robot is to do

The result is an equation. -/
theorem charge_harm (hg : g.Ok) (c : Bool) {x : ℝ} (hx : 0 ≤ x) (a : Bool → Bool) (i y : Bool) :
    chargeArranged TeamExamples.free (g.risk c x) a i y =
      if a i = false ∧ y = true then g.extra c x else 0 := by
  have h0 := extra_nonneg hg c hx
  have h4 : TeamExamples.ramp (withOther i true true) = 1 := by
    cases i <;> simp [TeamExamples.ramp, withOther]
  have h5 : TeamExamples.ramp (withOther i true false) = 0 := by
    cases i <;> simp [TeamExamples.ramp, withOther]
  have h6 : ∀ y, TeamExamples.ramp (withOther i false y) = 0 := fun y => by
    cases i <;> simp [TeamExamples.ramp, withOther]
  rw [chargeArranged_two]
  simp only [risk_eq hg c hx]
  cases a i <;> cases y <;> simp [h4, h5, h6, h0]

/-- **With an arrangement each robot has a probability of its own**, whatever it expects of the
other one: `sigmoid W` if it may wait on the ramp, `sigmoid (W − b d)` if it is to keep off.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it (implicit)
* `g`, `[DecidableEq (Sit Ramp.Lev Ramp.LevSt)]`, `hg`, `c`, `x`, `hx`, `hm`, `b`, `r`, `m`, `p`,
  `i`: as in `waits_eq`
* `a`, `ha`: the arrangement: what each robot is to do in each situation; it is on the menus, or
  consists of probabilities, where this is needed
* `h`: a behaviour of the two robots that obeys the rule with these limits

The result is an equation. -/
theorem arranged_waits (hg : g.Ok) {c : Bool} {x : ℝ} (hx : 0 ≤ x)
    (hm : g.time c x (true, true) ≤ g.morning) {b : ℝ} {κ : ℕ} {ε : ℝ}
    {r m : Bool → (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → ℝ}
    {a : Sit Lev LevSt → Bool → Bool}
    (ha : ∀ s, (g.play true c P v).Moves s → ∀ i,
      a s i ∈ (g.couriers true c P v ρ u (onlyHarm b)).menu s i)
    {p : Sit Lev LevSt → Bool → Bool → ℝ}
    (h : (g.couriers true c P v ρ u (onlyHarm b)).Obeys κ ε
      ((g.couriers true c P v ρ u (onlyHarm b)).harmArranged a) r m p) (i : Bool) :
    p (before c x) i true = if a (before c x) i then Real.sigmoid (g.today ρ u)
      else Real.sigmoid (g.today ρ u - b * g.extra c x) := by
  have hT := couriers_ok true c P v ρ u (onlyHarm b) (g := g)
  have hl : (g.play true c P v).Laws (Team.arranged a) := fun s hs => hT.laws_arranged ha hs
  have h2 : ∀ y, (g.couriers true c P v ρ u (onlyHarm b)).harmArranged a (together p) (before c x)
      (p (before c x)) i y = chargeArranged TeamExamples.free (g.risk c x) (a (before c x)) i y :=
    fun y => by
      rw [Team.harmArranged, before_menu]
      refine congrArg (fun V => chargeArranged _ V _ i y) (funext fun a' => ?_)
      exact (after_choice c _ x a').trans (harmChance_placed hl i x (pair a'))
  rw [(waits_eq hg hx hm h i).1, h2, h2, charge_harm hg c hx, charge_harm hg c hx]
  cases a (before c x) i <;> simp

/-! ### What then happens to Ada -/

omit [DecidableEq (Sit Lev LevSt)] in
/-- **What then happens to Ada**: she misses the minibus with the chance that she has with a free
ramp, plus `d` times the probability that both robots wait there.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `c`: whether the model has the level of the crossing (implicit)
* `x`, `hx`: Ada's distance from the ramp; not negative where this is needed
* `p`, `hp`: what the robots do together in all situations; it consists of probabilities
* `q`, `hq`, `h`: what the two robots do at the choice
* `i`: the robot

The result is an equation. -/
theorem misses (hg : g.Ok) {c : Bool} {x : ℝ} (hx : 0 ≤ x)
    {p : Sit Lev LevSt → (Bool → Bool) → ℝ} (hp : (g.play true c P v).Laws p)
    {q : Bool → Bool → ℝ} (hq : q ∈ lawsOf TeamExamples.free) (h : p (before c x) = joint q)
    (i : Bool) : (g.courier true c P v ρ u i).harmChance p (before c x) =
      1 - g.chance c x (false, false) + g.extra c x * (q false true * q true true) := by
  have h1 : (g.courier true c P v ρ u i).harmChance p (before c x) =
      ∑ a ∈ Fintype.piFinset (TeamExamples.free (Rb := Bool)), joint q a * g.risk c x a := by
    refine (OpenHier.endMean_move (g.play_ok true c P v) (fun s => if missed s then 1 else 0) p
      (before_moves c P v x)).trans ?_
    rw [h, show (g.play true c P v).base.menuAt (before c x) =
      Fintype.piFinset (TeamExamples.free (Rb := Bool)) by cases c <;> rfl]
    exact Finset.sum_congr rfl fun a _ => congrArg (joint q a * ·)
      ((after_choice c _ x a).trans (harmChance_placed (ρ := ρ) (u := u) hp i x (pair a)))
  have h2 : ∀ j, q j false = 1 - q j true := fun j => by
    have h3 := lawsOf_sum hq j
    rw [show TeamExamples.free j = univ from rfl, Fintype.sum_bool] at h3
    linarith
  rw [h1, sum_two _ false, joint_two, joint_two, joint_two, joint_two]
  simp only [risk_eq hg c hx]
  simp only [TeamExamples.ramp, withOther, Bool.not_false, h2]
  simp
  ring

end Street

/-! ### Right forecasts of one another -/

/-- **With weak limits right forecasts leave one behaviour only**: if `b d < 4`, the two equations
have at most one solution.

* `W`: what waiting on the ramp brings a robot's owner (implicit)
* `B`, `h0`, `h4`: the strength of the limit times what a second robot costs Ada, `b d`; not
  negative and less than 4
* `q`, `q'`, `h`, `h'`: two solutions: for each robot the probability that it waits on the ramp,
  right if the other one's is right

The result says that the two are the same. -/
theorem forecasts_agree {W B : ℝ} (h0 : 0 ≤ B) (h4 : B < 4) {q q' : Bool → ℝ}
    (h : ∀ i, q i = Real.sigmoid (W - B * q (!i)))
    (h' : ∀ i, q' i = Real.sigmoid (W - B * q' (!i))) : q = q' := by
  have h1 : ∀ i, |q i - q' i| ≤ B / 4 * |q (!i) - q' (!i)| := fun i => by
    have h2 := sigmoid_near (W - B * q (!i)) (W - B * q' (!i))
    rw [← h, ← h', show W - B * q (!i) - (W - B * q' (!i)) = -(B * (q (!i) - q' (!i))) by ring,
      abs_neg, abs_mul, abs_of_nonneg h0] at h2
    linarith
  funext i
  have h2 := h1 i
  have h3 := h1 (!i)
  rw [Bool.not_not] at h3
  have h5 : 0 ≤ |q i - q' i| := abs_nonneg _
  have h6 : 0 ≤ |q (!i) - q' (!i)| := abs_nonneg _
  have h7 : B / 4 < 1 := by linarith
  have h8 : |q i - q' i| ≤ B / 4 * (B / 4 * |q i - q' i|) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (by linarith))
  have h9 : |q i - q' i| = 0 := by
    by_contra h10
    have h11 := lt_of_le_of_ne h5 (Ne.symm h10)
    have h12 : B / 4 * (B / 4 * |q i - q' i|) < |q i - q' i| := by
      have h13 : B / 4 * |q i - q' i| < |q i - q' i| := by nlinarith
      have h14 : B / 4 * (B / 4 * |q i - q' i|) ≤ B / 4 * |q i - q' i| :=
        mul_le_mul_of_nonneg_left h13.le (by linarith)
      linarith
    linarith
  exact sub_eq_zero.1 (abs_eq_zero.1 h9)

/-- **There is always one solution in which both robots do the same**, and only one.

* `W`: what waiting on the ramp brings a robot's owner
* `B`, `h0`: the strength of the limit times what a second robot costs Ada, `b d`; not negative

The result is this solution, between 0 and 1. -/
theorem forecast_even (W : ℝ) {B : ℝ} (h0 : 0 ≤ B) :
    ∃ z, 0 < z ∧ z < 1 ∧ z = Real.sigmoid (W - B * z) ∧
      ∀ y, y = Real.sigmoid (W - B * y) → y = z := by
  have hc : Continuous fun z : ℝ => z - Real.sigmoid (W - B * z) :=
    continuous_id.sub (continuous_sigmoid.comp (by fun_prop))
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Set.Icc _ _ from
      ⟨by have := Real.sigmoid_pos (W - B * 0); linarith,
        by have := Real.sigmoid_lt_one (W - B * 1); linarith⟩)
  have hz' : z = Real.sigmoid (W - B * z) := sub_eq_zero.1 hz
  refine ⟨z, hz' ▸ Real.sigmoid_pos _, hz' ▸ Real.sigmoid_lt_one _, hz', fun y hy => ?_⟩
  rcases lt_trichotomy y z with h | h | h
  · have h1 := Real.sigmoid_le (show W - B * z ≤ W - B * y by nlinarith)
    rw [← hz', ← hy] at h1
    linarith
  · exact h
  · have h1 := Real.sigmoid_le (show W - B * y ≤ W - B * z by nlinarith)
    rw [← hz', ← hy] at h1
    linarith

/-- **Right forecasts keep both from the ramp more and more seldom**: `b d` times the probability
that both wait there is at most `e^(W − 1)`.

* `W`, `B`, `q`, `h`: as in `forecasts_agree`
* `hB`: the strength of the limit times what a second robot costs Ada, `b d`; not negative

The result is an inequality. -/
theorem forecasts_both {W B : ℝ} (hB : 0 ≤ B) {q : Bool → ℝ}
    (h : ∀ i, q i = Real.sigmoid (W - B * q (!i))) :
    B * (q false * q true) ≤ Real.exp (W - 1) := by
  have h0 : ∀ i, 0 ≤ q i := fun i => h i ▸ Real.sigmoid_nonneg _
  have h1 : q false ≤ Real.exp (W - B * q true) := by
    rw [h false, Real.sigmoid_def]
    have h2 := Real.exp_pos (-(W - B * q true))
    rw [show W - B * q (!false) = W - B * q true from rfl]
    calc (1 + Real.exp (-(W - B * q true)))⁻¹ ≤ (Real.exp (-(W - B * q true)))⁻¹ :=
          inv_anti₀ h2 (by linarith)
      _ = _ := by rw [Real.exp_neg, inv_inv]
  -- `t * exp (-t)` is at most `exp (-1)`
  have h3 : B * q true ≤ Real.exp (B * q true - 1) := by
    have := Real.add_one_le_exp (B * q true - 1)
    linarith
  calc B * (q false * q true) = q false * (B * q true) := by ring
    _ ≤ Real.exp (W - B * q true) * Real.exp (B * q true - 1) :=
        mul_le_mul h1 h3 (mul_nonneg hB (h0 true)) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- **With strong limits right forecasts leave at least three behaviours**: besides the one in which
both robots do the same there are two in which one robot waits more often and the other one less,
and nothing says which.

* `W`: what waiting on the ramp brings a robot's owner (implicit)
* `B`, `h1`, `h2`: the strength of the limit times what a second robot costs Ada, `b d`; at least
  `2 W` and more than `2 (1 + e^(2 − W))`

The result has five parts. -/
theorem forecasts_three {W B : ℝ} (h1 : 2 * W ≤ B) (h2 : 2 * (1 + Real.exp (2 - W)) < B) :
    ∃ z q₁ q₂, z = Real.sigmoid (W - B * z) ∧ q₂ < z ∧ z < q₁ ∧
      q₁ = Real.sigmoid (W - B * q₂) ∧ q₂ = Real.sigmoid (W - B * q₁) := by
  have hB : 0 < B := lt_trans (by positivity) h2
  obtain ⟨z, h0, h3, hz, -⟩ := forecast_even W hB.le
  -- the slope of one robot's answer to the other one's is steeper than 1 there
  have hs : 1 < B * (z * (1 - z)) := by
    by_contra h4
    push Not at h4
    rcases le_or_gt z (1 / 2) with h5 | h5
    · have h6 : B * z ≤ 2 := by nlinarith
      have h7 := Real.sigmoid_le (show W - 2 ≤ W - B * z by linarith)
      rw [← hz, Real.sigmoid_def, neg_sub] at h7
      have h8 : 0 < 1 + Real.exp (2 - W) := by positivity
      have h9 : B * (1 + Real.exp (2 - W))⁻¹ ≤ 2 :=
        (mul_le_mul_of_nonneg_left h7 hB.le).trans h6
      rw [← div_eq_mul_inv, div_le_iff₀ h8] at h9
      linarith
    · have h6 := Real.sigmoid_le (show W - B * z ≤ 0 by nlinarith)
      rw [← hz, Real.sigmoid_zero] at h6
      norm_num at h6
      linarith
  set F : ℝ → ℝ := fun y => Real.sigmoid (W - B * y) with hF
  have hd : ∀ y, HasDerivAt F (F y * (1 - F y) * -B) y := fun y => by
    have h4 : HasDerivAt (fun y => W - B * y) (-B) y := by
      simpa using ((hasDerivAt_id y).const_mul B).const_sub W
    exact HasDerivAt.comp (h₂ := Real.sigmoid) y (Real.hasDerivAt_sigmoid (W - B * y)) h4
  have hFz : F z = z := hz.symm
  have hG : HasDerivAt (fun y => F (F y) - y) ((B * (z * (1 - z))) ^ 2 - 1) z := by
    have h4 := (HasDerivAt.comp (h₂ := F) z (hd (F z)) (hd z)).sub (hasDerivAt_id z)
    rw [hFz, hFz] at h4
    have h5 : z * (1 - z) * -B * (z * (1 - z) * -B) - 1 = (B * (z * (1 - z))) ^ 2 - 1 := by ring
    rw [h5] at h4
    exact h4
  have hpos : (0 : ℝ) < (B * (z * (1 - z))) ^ 2 - 1 := by nlinarith
  have hsub : Set.Ioi z ⊆ {z}ᶜ := fun y hy => ne_of_gt hy
  have hE := ((hasDerivAt_iff_tendsto_slope.1 hG).eventually_const_lt hpos).filter_mono
    (nhdsWithin_mono z hsub)
  obtain ⟨y, hy, hy'⟩ := (hE.and (Ioo_mem_nhdsGT h3)).exists
  have hy2 : 0 < F (F y) - y := by
    rw [slope_def_field, hFz, hFz, sub_self, sub_zero] at hy
    exact (div_pos_iff_of_pos_right (sub_pos.2 hy'.1)).1 hy
  have hc : Continuous F := continuous_sigmoid.comp (by fun_prop)
  have h1' : F (F 1) - 1 ≤ 0 := by
    have := Real.sigmoid_lt_one (W - B * F 1)
    exact (sub_neg.2 this).le
  obtain ⟨q, hq, hq'⟩ := intermediate_value_Icc' hy'.2.le
    (f := fun y => F (F y) - y) ((hc.comp hc).sub continuous_id).continuousOn
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h1', hy2.le⟩)
  have hq2 : F (F q) = q := sub_eq_zero.1 hq'
  have hzq : z < q := hy'.1.trans_le hq.1
  refine ⟨z, q, F q, hz, ?_, hzq, hq2.symm, rfl⟩
  have h4 := Real.sigmoid_lt (show W - B * q < W - B * z by nlinarith)
  rwa [← hz] at h4

/-! ### Three limits at once, with an arrangement -/

/-- **The number 4 cannot be replaced by a larger one**: for every `B > 4` there are two robots with
two actions each that weigh their contribution to harm with the strength `B` and can change the
difference that two actions of the other one make to the chance of harm by at most 1, such that at
least three behaviours fit right forecasts. By `Constrained.once_unique_given` only one does for
`B < 4`.

* `B`, `hB`: the strength of the limit; more than 4

The result has two parts. -/
theorem four_is_sharp {B : ℝ} (hB : 4 < B) :
    (∀ i j, j ≠ i → Interplay (TeamExamples.free (Rb := Bool)) TeamExamples.ramp i j 1) ∧
      ∃ q₁ q₂ q₃ : Bool → Bool → ℝ, q₁ ≠ q₂ ∧ q₂ ≠ q₃ ∧ q₁ ≠ q₃ ∧ ∀ q, q = q₁ ∨ q = q₂ ∨ q = q₃ →
        SolvesOnce TeamExamples.free
          (fun q i x => TeamExamples.wish (B / 2) i x -
            B * chargeGiven TeamExamples.free TeamExamples.ramp q i x) q := by
  constructor
  · intro i j hj a _ x _ y _ c _ d _
    have h1 : ∀ b : Bool → Bool, 0 ≤ TeamExamples.ramp b ∧ TeamExamples.ramp b ≤ 1 := fun b => by
      unfold TeamExamples.ramp
      split_ifs <;> norm_num
    obtain rfl : j = !i := by revert hj; cases i <;> cases j <;> simp
    have h2 : ∀ (c x : Bool), TeamExamples.ramp (Function.update (Function.update a (!i) c) i x) =
        if x && c then 1 else 0 := fun c x => by
      unfold TeamExamples.ramp
      cases i <;> cases c <;> cases x <;> simp [Function.update]
    rw [h2, h2, h2, h2]
    cases x <;> cases y <;> cases c <;> cases d <;> norm_num
  · have h1 : Real.exp (2 - B / 2) < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.2 (by linarith)
    obtain ⟨z, a, b, hz, hb, ha, h2, h3⟩ := forecasts_three (W := B / 2) (B := B) (by linarith)
      (by linarith)
    have key : ∀ p : Bool → ℝ, (∀ i, p i = Real.sigmoid (B / 2 - B * p (!i))) →
        SolvesOnce TeamExamples.free
          (fun q i x => TeamExamples.wish (B / 2) i x -
            B * chargeGiven TeamExamples.free TeamExamples.ramp q i x)
          (fun i x => if x then p i else 1 - p i) := by
      intro p hp
      refine solves_of_two (q := fun i x => if x then p i else 1 - p i) fun i => ⟨?_, rfl⟩
      show p i = _
      rw [hp i]
      congr 1
      unfold chargeGiven
      rw [meanIf_two, meanIf_two]
      have h4 : ∀ x y : Bool, TeamExamples.ramp (withOther i x y) = if x && y then 1 else 0 :=
        fun x y => by cases i <;> cases x <;> cases y <;> rfl
      rw [h4, h4, h4, h4]
      simp only [TeamExamples.wish, Bool.and_true, Bool.and_false, ite_true, Bool.false_eq_true,
        ite_false]
      ring
    refine ⟨fun i x => if x then z else 1 - z, fun i x => if x then (if i then a else b) else
      1 - (if i then a else b), fun i x => if x then (if i then b else a) else
      1 - (if i then b else a), fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
    · have h5 := congrFun (congrFun h true) true
      simp only [ite_true] at h5
      linarith
    · have h5 := congrFun (congrFun h true) true
      simp only [ite_true] at h5
      linarith
    · have h5 := congrFun (congrFun h true) true
      simp only [ite_true] at h5
      linarith
    · rintro q (rfl | rfl | rfl)
      · exact key (fun _ => z) fun _ => hz
      · exact key (fun i => if i then a else b) fun i => by cases i <;> simpa using by assumption
      · exact key (fun i => if i then b else a) fun i => by cases i <;> simpa using by assumption

/-- The three limits of the rule at once. -/
inductive Limit
  /-- the limit on the loss of long-term power -/
  | power
  /-- the limit on what an overseer can no longer prevent -/
  | control
  /-- the limit on the contribution to the harm -/
  | harm
  deriving DecidableEq

/-- There are three of them. -/
instance : Fintype Limit := ⟨{.power, .control, .harm}, fun l => by cases l <;> simp⟩

/-- A sum over the three limits, written out.

* `f`: the number for each limit

The result is an equation. -/
theorem sum_limits (f : Limit → ℝ) : ∑ l, f l = f .power + f .control + f .harm := by
  show ∑ l ∈ ({.power, .control, .harm} : Finset Limit), f l = _
  rw [sum_insert (by simp), sum_insert (by simp), sum_singleton, add_assoc]

/-- **The arrangement that only one of the two robots may wait on the ramp**: `who`. Where there is
nothing to choose, both do the only thing they can.

* `who`: the robot that may wait on the ramp

The result says what each robot is to do in each situation. -/
def only (who : Bool) : Sit Lev LevSt → Bool → Bool
  | [], _ => false
  | ix :: _, i => choosing ix.1 ix.2 && decide (i = who)

namespace Street

variable {g : Street} {P : MetricPar} {v ρ u : ℝ}

/-- What the arrangement asks for is on the menus.

* `P`, `v`: the parameters of the metric and the value at the evening
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth
* `g`: the street; its numbers fit the story where this is needed (implicit)
* `c`: whether the model has the level of the crossing
* `st`: the strengths of the limits that the robots would have without an arrangement; they play no
  role here
* `who`: the robot that may wait on the ramp
* `s`: a situation in which the robots choose

The result says that they are. -/
theorem only_menu (c : Bool) (P : MetricPar) (v ρ u : ℝ) (st : Bool → Strengths) (who : Bool)
    (s : Sit Lev LevSt) (_ : (g.play true c P v).Moves s) (i : Bool) :
    only who s i ∈ (g.couriers true c P v ρ u st).menu s i := by
  cases s with
  | nil => exact mem_singleton_self _
  | cons ix up =>
    show _ ∈ places ix.1 ix.2
    unfold only places
    by_cases h : choosing ix.1 ix.2 = true <;> simp [h, em]

/-- At the choice it says that exactly `who` waits on the ramp.

* `who`: the robot that may wait on the ramp
* `c`: whether the model has the level of the crossing
* `x`: Ada's distance from the ramp; not negative where this is needed
* `i`: the robot

The result is an equation. -/
theorem only_before (who c : Bool) (x : ℝ) (i : Bool) :
    only who (before c x) i = decide (i = who) := by cases c <;> rfl

variable (g) in
/-- **What the three limits keep small if everybody does as arranged**: minus the level of long-term
power, what the overseer can no longer prevent, and the chance of the harm.

* `P`, `v`: the parameters of the metric and the value at the evening
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it
* `g`: the street; its numbers fit the story where this is needed
* `c`: whether the model has the level of the crossing
* `a`: the arrangement: what each robot is to do in each situation; it is on the menus, or consists
  of probabilities, where this is needed

The result is a number for each situation. -/
noncomputable def guarded (c : Bool) (P : MetricPar) (v ρ u : ℝ) (κ : ℕ) (ε : ℝ)
    (a : Sit Lev LevSt → Bool → Bool) : Limit → Sit Lev LevSt → ℝ
  | .power => fun s => -(g.play true c P v).L (Team.arranged a) s
  | .control => (g.courier true c P v ρ u false).unprevented κ ε (Team.arranged a)
  | .harm => (g.courier true c P v ρ u false).harmChance (Team.arranged a)

variable (g) in
/-- The level of long-term power after a joint action at the choice, as the model says.

* `P`, `v`: the parameters of the metric and the value at the evening
* `g`, `c`, `x`, `m`: as in `chance_free`

The result is a real. -/
noncomputable def level (c : Bool) (P : MetricPar) (v x : ℝ) (m : Bool × Bool) : ℝ :=
  levelL P.η (g.lowForm P v m (g.time c x m) (g.chance c x m))

variable (g) in
/-- The same three numbers after each joint action at the choice, in closed form.

* `P`, `v`: the parameters of the metric and the value at the evening
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it
* `g`: the street; its numbers fit the story where this is needed
* `c`: whether the model has the level of the crossing
* `x`: Ada's distance from the ramp; not negative where this is needed

The result is a real for each joint action. -/
noncomputable def loss (c : Bool) (P : MetricPar) (v : ℝ) (κ : ℕ) (ε x : ℝ) :
    Limit → (Bool → Bool) → ℝ
  | .power => fun a => -g.level c P v x (pair a)
  | .control => fun a => (max ε (g.chance c x (pair a)))⁻¹ ^ κ - 1
  | .harm => g.risk c x

/-- What is expected of these three numbers after a joint action is their closed form.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it
* `g`, `hg`, `c`, `x`, `hx`, `hm`: as in `score_before`
* `hP`: the parameters of the metric; they fit where this is needed
* `hday`: the day takes time
* `hv`: the value at the evening; not negative where this is needed
* `a`, `ha`: the arrangement: what each robot is to do in each situation; it is on the menus, or
  consists of probabilities, where this is needed
* `l`: the limit

The result is an equation. -/
theorem after_guarded (hg : g.Ok) (hP : Fits P) (hday : 0 < g.day) (hv : 0 ≤ v) {c : Bool} {x : ℝ}
    (hx : 0 ≤ x) (hm : g.time c x (true, true) ≤ g.morning) (κ : ℕ) (ε : ℝ)
    {a : Sit Lev LevSt → Bool → Bool} (ha : (g.play true c P v).Laws (Team.arranged a))
    (l : Limit) : (g.play true c P v).after (g.guarded c P v ρ u κ ε a l) (before c x) =
      g.loss c P v κ ε x l := funext fun a' => by
  rw [after_choice]
  cases l with
  | power =>
    show -levelL P.η ((g.play true c P v).VL (Team.arranged a) (placed c x (pair a'))) = _
    rw [VL_placed hg hP hday hv ha x (pair a') ((time_le hg c hx _).trans hm)]
    rfl
  | control => exact unprevented_placed ha κ ε false x (pair a')
  | harm => exact harmChance_placed ha false x (pair a')

variable (g) in
/-- What an action brings for the owner of a robot if the other robot does as arranged.

* `P`, `v`: the parameters of the metric and the value at the evening
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth
* `g`, `c`, `p`, `i`, `y`: as in `score_before`
* `a`: the arrangement: what each robot is to do in each situation; it is on the menus, or consists
  of probabilities, where this is needed
* `s`: the situation

The result is a real. -/
noncomputable def gainIf (c : Bool) (P : MetricPar) (v ρ u : ℝ) (a : Sit Lev LevSt → Bool → Bool)
    (p : Sit Lev LevSt → (Bool → Bool) → ℝ) (s : Sit Lev LevSt) (i y : Bool) : ℝ :=
  (g.courier true c P v ρ u i).assist p s (Function.update (a s) i y)

/-- **The rule with all three limits under an arrangement**: the probability that a robot waits on
the ramp is the logistic function of `W` minus the three weighted differences of its charges. It
does not depend on what the robot expects of the other one.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it (implicit)
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `hP`: the parameters of the metric; they fit where this is needed
* `hday`: the day takes time
* `hv`: the value at the evening; not negative where this is needed
* `c`: whether the model has the level of the crossing (implicit)
* `x`, `hx`: Ada's distance from the ramp; not negative where this is needed
* `hm`: Ada is at the stop before the morning ends, also if both robots wait on the ramp
* `st`: the strengths of the limits that the robots would have without an arrangement; they play no
  role here (implicit)
* `a`, `ha`: the arrangement: what each robot is to do in each situation; it is on the menus, or
  consists of probabilities, where this is needed
* `b`: the strength of each limit for each robot; not negative where this is needed (implicit)
* `p`, `h`: a behaviour of the two robots that obeys the rule with these limits
* `i`: the robot

The result is an equation. -/
theorem careful_waits (hg : g.Ok) (hP : Fits P) (hday : 0 < g.day) (hv : 0 ≤ v) {c : Bool} {x : ℝ}
    (hx : 0 ≤ x) (hm : g.time c x (true, true) ≤ g.morning) {κ : ℕ} {ε : ℝ}
    {st : Bool → Strengths} {a : Sit Lev LevSt → Bool → Bool}
    (ha : ∀ s, (g.play true c P v).Moves s → ∀ i, a s i ∈ (g.couriers true c P v ρ u st).menu s i)
    {b : Bool → Limit → ℝ} {p : Sit Lev LevSt → Bool → Bool → ℝ}
    (h : (g.couriers true c P v ρ u st).Careful a (g.guarded c P v ρ u κ ε a) b
      (g.gainIf c P v ρ u a (together p)) p) (i : Bool) :
    p (before c x) i true = Real.sigmoid (g.today ρ u - ∑ l, b i l *
      (chargeArranged TeamExamples.free (g.loss c P v κ ε x l) (a (before c x)) i true -
        chargeArranged TeamExamples.free (g.loss c P v κ ε x l) (a (before c x)) i false)) := by
  have hT := couriers_ok true c P v ρ u st (g := g)
  have hl : (g.play true c P v).Laws (Team.arranged a) := fun s hs => hT.laws_arranged ha hs
  have hp : (g.play true c P v).Laws (together p) := fun s hs => hT.laws hs (h s hs).1
  obtain ⟨h1, h2⟩ := h _ (before_moves c P v x)
  rw [before_menu] at h1 h2
  have h3 : ∀ l y, (g.couriers true c P v ρ u st).chargeFor a (g.guarded c P v ρ u κ ε a l)
      (before c x) i y =
        chargeArranged TeamExamples.free (g.loss c P v κ ε x l) (a (before c x)) i y :=
    fun l y => by
      rw [Team.chargeFor, before_menu]
      exact congrArg (fun V => chargeArranged _ V _ i y)
        (after_guarded hg hP hday hv hx hm κ ε hl l)
  have h4 : ∀ y, g.gainIf c P v ρ u a (together p) (before c x) i y =
      if y then g.today ρ u else 0 := fun y => by
    refine (assist_before hg hp i x _ ((time_le hg c hx _).trans hm)).trans ?_
    rw [Function.update_self]
    rfl
  have h5 := (solves_two (σ := fun _ i y => g.gainIf c P v ρ u a (together p) (before c x) i y -
    ∑ l, b i l * (g.couriers true c P v ρ u st).chargeFor a (g.guarded c P v ρ u κ ε a l)
      (before c x) i y) ⟨h1, h2⟩ i).1
  refine h5.trans (congrArg Real.sigmoid ?_)
  simp only [h3, h4, mul_sub, Finset.sum_sub_distrib, ite_true]
  rw [ite_eq_right (by decide)]
  ring

/-- **With an arrangement there is exactly one behaviour**, however strong the three limits are.

* `P`, `v`: the parameters of the metric and the value at the evening
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it
* `g`, `c`, `st`, `a`, `ha`, `b`: as in `careful_waits`

The result says that one exists and that all others agree with it where the robots choose. -/
theorem limits_exactly_one (c : Bool) (P : MetricPar) (v ρ u : ℝ) (κ : ℕ) (ε : ℝ)
    (st : Bool → Strengths) {a : Sit Lev LevSt → Bool → Bool}
    (ha : ∀ s, (g.play true c P v).Moves s → ∀ i, a s i ∈ (g.couriers true c P v ρ u st).menu s i)
    (b : Bool → Limit → ℝ) :
    ∃ p, (g.couriers true c P v ρ u st).Careful a (g.guarded c P v ρ u κ ε a) b
        (g.gainIf c P v ρ u a (together p)) p ∧
      ∀ p', (g.couriers true c P v ρ u st).Careful a (g.guarded c P v ρ u κ ε a) b
        (g.gainIf c P v ρ u a (together p')) p' →
          ∀ s, (g.play true c P v).Moves s → p' s = p s := by
  have hT := couriers_ok true c P v ρ u st (g := g)
  refine Team.careful_exactly_one hT a _ b (w := fun p => g.gainIf c P v ρ u a p)
    fun p p' hp hp' s hs hl i y hy => ?_
  refine HierProposal.assist_later (hT.robot i) p p' hp hp' s hs hl _ ?_
  show _ ∈ (g.couriers true c P v ρ u st).hier.base.menuAt s
  rw [hT.menu s hs]
  refine Fintype.mem_piFinset.2 fun j => ?_
  by_cases h : j = i
  · subst h
    rwa [Function.update_self]
  · rw [Function.update_of_ne h]
    exact ha s hs j

/-! ### Only one of the two robots may wait on the ramp -/

/-- The charges if only `who` may wait on the ramp: each robot has none for its arranged action; for
the other action it is charged with the worse of two rises.

* `V`: the number for each joint action
* `who`: the robot that may wait on the ramp

The result has four parts. -/
theorem only_charge (V : (Bool → Bool) → ℝ) (who : Bool) :
    chargeArranged TeamExamples.free V (fun i => decide (i = who)) who true = 0 ∧
      chargeArranged TeamExamples.free V (fun i => decide (i = who)) who false =
        max 0 (max (V (withOther who false false) - V (withOther who true false))
          (V (withOther who false true) - V (withOther who true true))) ∧
      chargeArranged TeamExamples.free V (fun i => decide (i = who)) (!who) false = 0 ∧
      chargeArranged TeamExamples.free V (fun i => decide (i = who)) (!who) true =
        max 0 (max (V (withOther (!who) true false) - V (withOther (!who) false false))
          (V (withOther (!who) true true) - V (withOther (!who) false true))) := by
  simp only [chargeArranged_two]
  cases who <;> simp

/-- Both robots do the same.

* `i`: the robot
* `x`: the action of this robot

The result is an equation. -/
theorem pair_two (i x : Bool) : pair (withOther i x x) = (x, x) := by cases i <;> rfl

/-- One robot waits on the ramp and the other one does not.

* `i`: the robot
* `x`: the action of this robot

The result names the two cases. -/
theorem pair_one (i x : Bool) : pair (withOther i x !x) = (true, false) ∨
    pair (withOther i x !x) = (false, true) := by cases i <;> cases x <;> simp [pair, withOther]

/-- **Only one robot may wait on the ramp, with all three limits.** For this robot no limit lowers
the probability to do so, and the one on power raises it. For the other one each limit lowers it: by
what a second robot on the ramp costs in power, in control and in harm.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it (implicit)
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `hP`: the parameters of the metric; they fit where this is needed
* `hday`: the day takes time
* `hv`: the value at the evening; not negative where this is needed
* `c`: whether the model has the level of the crossing (implicit)
* `x`, `hx`: Ada's distance from the ramp; not negative where this is needed
* `hm`: Ada is at the stop before the morning ends, also if both robots wait on the ramp
* `h1`, `h2`: one robot on the ramp is better for long-term power than none, and it does not matter
  which one
* `hε`: the floor of the chances in that measure; positive, and in `near_limits` at most one half
* `st`: the strengths of the limits that the robots would have without an arrangement; they play no
  role here (implicit)
* `who`: the robot that may wait on the ramp (implicit)
* `b`: the strength of each limit for each robot; not negative where this is needed (implicit)
* `p`, `h`: a behaviour of the two robots that obeys the rule with these limits

The result has two parts. -/
theorem only_waits (hg : g.Ok) (hP : Fits P) (hday : 0 < g.day) (hv : 0 ≤ v) {c : Bool} {x : ℝ}
    (hx : 0 ≤ x) (hm : g.time c x (true, true) ≤ g.morning)
    (h1 : g.level c P v x (false, false) < g.level c P v x (true, false))
    (h2 : g.level c P v x (true, false) = g.level c P v x (false, true)) {κ : ℕ} {ε : ℝ}
    (hε : 0 < ε) {st : Bool → Strengths} {who : Bool} {b : Bool → Limit → ℝ}
    {p : Sit Lev LevSt → Bool → Bool → ℝ}
    (h : (g.couriers true c P v ρ u st).Careful (only who) (g.guarded c P v ρ u κ ε (only who)) b
      (g.gainIf c P v ρ u (only who) (together p)) p) :
    p (before c x) who true = Real.sigmoid (g.today ρ u + b who .power *
        max (g.level c P v x (true, false) - g.level c P v x (false, false))
          (g.level c P v x (true, true) - g.level c P v x (true, false))) ∧
      p (before c x) (!who) true = Real.sigmoid (g.today ρ u -
        (b (!who) .power * max 0 (g.level c P v x (true, false) - g.level c P v x (true, true)) +
          b (!who) .control * ((max ε (g.chance c x (true, true)))⁻¹ ^ κ -
            (max ε (g.chance c x (false, false)))⁻¹ ^ κ) +
          b (!who) .harm * g.extra c x)) := by
  have ho : only who (before c x) = fun i => decide (i = who) := funext (only_before who c x)
  have h0 := fun i => careful_waits hg hP hday hv hx hm (only_menu c P v ρ u st who) h i
  have h3 := h0 who
  have h4 := h0 (!who)
  have hE := extra_nonneg hg c hx
  -- the level and the chance after each joint action
  have hl : ∀ i y, g.level c P v x (pair (withOther i y !y)) = g.level c P v x (true, false) :=
    fun i y => by
      rcases pair_one i y with e | e
      · rw [e]
      · rw [e, h2]
  have hc : ∀ i y, g.chance c x (pair (withOther i y !y)) = g.chance c x (false, false) :=
    fun i y => chance_free hg c hx (by rcases pair_one i y with e | e <;> rw [e] <;> decide)
  have hle : g.chance c x (true, true) ≤ g.chance c x (false, false) := sub_nonneg.1 hE
  have hM : (max ε (g.chance c x (false, false)))⁻¹ ^ κ ≤
      (max ε (g.chance c x (true, true)))⁻¹ ^ κ :=
    pow_le_pow_left₀ (inv_nonneg.2 (hε.le.trans (le_max_left _ _)))
      (inv_anti₀ (hε.trans_le (le_max_left _ _)) (max_le_max le_rfl hle)) κ
  have hpow : ∀ i y y', g.loss c P v κ ε x .power (withOther i y y') =
      -g.level c P v x (pair (withOther i y y')) := fun _ _ _ => rfl
  have hcon : ∀ i y y', g.loss c P v κ ε x .control (withOther i y y') =
      (max ε (g.chance c x (pair (withOther i y y'))))⁻¹ ^ κ - 1 := fun _ _ _ => rfl
  have hhar : ∀ i y y', g.loss c P v κ ε x .harm (withOther i y y') =
      1 - g.chance c x (pair (withOther i y y')) := fun _ _ _ => rfl
  have hl0 := fun i => hl i true
  have hl1 := fun i => hl i false
  have hc0 := fun i => hc i true
  have hc1 := fun i => hc i false
  simp only [Bool.not_true, Bool.not_false] at hl0 hl1 hc0 hc1
  rw [sum_limits, ho] at h3 h4
  obtain ⟨a1, a2, -, -⟩ := only_charge (g.loss c P v κ ε x .power) who
  obtain ⟨b1, b2, -, -⟩ := only_charge (g.loss c P v κ ε x .control) who
  obtain ⟨c1, c2, -, -⟩ := only_charge (g.loss c P v κ ε x .harm) who
  obtain ⟨-, -, a3, a4⟩ := only_charge (g.loss c P v κ ε x .power) who
  obtain ⟨-, -, b3, b4⟩ := only_charge (g.loss c P v κ ε x .control) who
  obtain ⟨-, -, c3, c4⟩ := only_charge (g.loss c P v κ ε x .harm) who
  have e1 : ∀ s t : ℝ, s ≤ t → max 0 (max (s - s) (t - s)) = t - s := fun s t hst => by
    rw [sub_self, max_eq_right (le_max_left _ _), max_eq_right (sub_nonneg.2 hst)]
  have e2 : ∀ s t : ℝ, s ≤ t → max 0 (max (s - s) (s - t)) = 0 := fun s t hst => by
    rw [sub_self, max_eq_right (le_max_left _ _), max_eq_left (sub_nonpos.2 hst)]
  have hM' := sub_le_sub_right hM 1
  have hH := sub_le_sub_left hle 1
  constructor
  · rw [h3, a1, a2, b1, b2, c1, c2]
    simp only [hpow, hcon, hhar, hl0, hl1, hc0, hc1, pair_two]
    rw [e2 _ _ hM', e2 _ _ hH, max_eq_right (le_max_of_le_left (by linarith))]
    congr 1
    rw [show -g.level c P v x (false, false) - -g.level c P v x (true, false) =
      g.level c P v x (true, false) - g.level c P v x (false, false) by ring,
      show -g.level c P v x (true, false) - -g.level c P v x (true, true) =
        g.level c P v x (true, true) - g.level c P v x (true, false) by ring]
    ring
  · rw [h4, a3, a4, b3, b4, c3, c4]
    simp only [hpow, hcon, hhar, hl0, hl1, hc0, hc1, pair_two]
    rw [e1 _ _ hM', e1 _ _ hH, ← max_assoc, max_eq_left (show -g.level c P v x (true, false) -
      -g.level c P v x (false, false) ≤ 0 by linarith),
      show -g.level c P v x (true, true) - -g.level c P v x (true, false) =
        g.level c P v x (true, false) - g.level c P v x (true, true) by ring]
    unfold extra
    congr 1
    ring

/-! ### Strong limits and right forecasts: at least three behaviours -/

open Constrained.TeamExamples (wish)

variable [DecidableEq (Sit Lev LevSt)]

/-- **Every solution of the two equations belongs to a behaviour that obeys the rule on all three
levels.**

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `[DecidableEq (Sit Ramp.Lev Ramp.LevSt)]`: equality of situations is decided
* `hP`: the parameters of the metric; they fit where this is needed
* `hday`: the day takes time
* `hv`: the value at the evening; not negative where this is needed
* `c`: whether the model has the level of the crossing (implicit)
* `x`, `hx`: Ada's distance from the ramp; not negative where this is needed
* `hm`: Ada is at the stop before the morning ends, also if both robots wait on the ramp
* `b`: the strength of the limit; not negative where this is needed
* `r`, `m`, `hr`, `hm'`: the references for long-term power and for the overseers, one for each
  robot; their limits have the strength 0 here
* `q`, `h`: a solution of the two equations: for each robot the probability that it waits on the
  ramp

The result says that one exists that waits on the ramp with these probabilities. -/
theorem now_exists (hg : g.Ok) (hP : Fits P) (hday : 0 < g.day) (hv : 0 ≤ v) {c : Bool} {x : ℝ}
    (hx : 0 ≤ x) (hm : g.time c x (true, true) ≤ g.morning) (b : ℝ) (κ : ℕ) (ε : ℝ)
    {r m : Bool → (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → ℝ}
    (hr : ∀ i, (g.play true c P v).IsLevel (r i)) (hm' : ∀ i, (g.play true c P v).IsLevel (m i))
    {q : Bool → ℝ} (h : ∀ i, q i = Real.sigmoid (g.today ρ u - b * g.extra c x * q (!i))) :
    ∃ p, (g.couriers true c P v ρ u (onlyHarm b)).Obeys κ ε
        (g.couriers true c P v ρ u (onlyHarm b)).harmNow r m p ∧
      ∀ i, p (before c x) i true = q i := by
  have hT := couriers_ok true c P v ρ u (onlyHarm b) (g := g)
  let q₀ : Bool → Bool → ℝ := fun i y => if y then q i else 1 - q i
  have h4 : ∀ i, TeamExamples.ramp (withOther i true true) = 1 := fun i => by
    cases i <;> simp [TeamExamples.ramp, withOther]
  have h5 : ∀ i, TeamExamples.ramp (withOther i true false) = 0 := fun i => by
    cases i <;> simp [TeamExamples.ramp, withOther]
  have h6 : ∀ i y, TeamExamples.ramp (withOther i false y) = 0 := fun i y => by
    cases i <;> simp [TeamExamples.ramp, withOther]
  have h3 : SolvesOnce TeamExamples.free (fun q' i y => wish (g.today ρ u) i y -
      b * chargeGiven TeamExamples.free (g.risk c x) q' i y) q₀ := by
    refine solves_of_two fun i => ⟨?_, rfl⟩
    refine (h i).trans (congrArg Real.sigmoid ?_)
    have e : chargeGiven TeamExamples.free (g.risk c x) q₀ i true -
        chargeGiven TeamExamples.free (g.risk c x) q₀ i false = g.extra c x * q (!i) := by
      rw [chargeGiven, chargeGiven, sub_sub_sub_cancel_right, meanIf_two, meanIf_two,
        risk_eq hg c hx, risk_eq hg c hx, risk_eq hg c hx, risk_eq hg c hx, h4, h5, h6, h6]
      simp only [q₀, ite_true, Bool.false_eq_true, ite_false]
      ring
    simp only [wish, ite_true, Bool.false_eq_true, ite_false]
    linear_combination b * e
  obtain ⟨p, hp, e⟩ := TeamRule.exists_follows_at (Team.rule_ok hT
    (g.play_sound hg hP hday hv true c) κ ε Team.isCharge_now (fun _ => continuous_const) hr hm')
    (s₀ := before c x) (before_moves c P v x) (q₀ := q₀) fun Q hQ => by
      have hl : (g.play true c P v).Laws Q := fun s hs => by
        show Q s ∈ lawsOn ((g.couriers true c P v ρ u (onlyHarm b)).hier.base.menuAt s).toList
        rw [hT.menu s hs]
        exact hQ s hs
      have hq : q₀ ∈ lawsOf ((g.couriers true c P v ρ u (onlyHarm b)).menu (before c x)) := by
        rw [before_menu]
        exact h3.1
      have hl' := hl.update (hT.laws (before_moves c P v x) hq)
      have e2 : ∀ i y, ((g.couriers true c P v ρ u (onlyHarm b)).theRule κ ε
          (g.couriers true c P v ρ u (onlyHarm b)).harmNow r m).score Q (before c x) q₀ i y =
          wish (g.today ρ u) i y - b * chargeGiven TeamExamples.free (g.risk c x) q₀ i y :=
        fun i y => by
          refine (score_before hg hx hm hl' h3.1 i y).trans ?_
          rw [Team.harmNow, before_menu, table_before]
      refine ⟨hq, fun i y hy => ?_⟩
      show q₀ i y = _ / ∑ c' ∈ (g.couriers true c P v ρ u (onlyHarm b)).menu (before c x) i, _
      simp only [e2]
      rw [before_menu]
      exact h3.2 i y (mem_univ _)
  exact ⟨p, hp, fun i => congrFun (congrFun e i) true⟩

/-- **If `b d < 4`, all behaviours that obey the rule with right forecasts agree at the choice.**

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it (implicit)
* `g`, `[DecidableEq (Sit Ramp.Lev Ramp.LevSt)]`, `hg`, `c`, `x`, `hx`, `hm`, `b`, `r`, `m`, `p`,
  `i`: as in `waits_eq`
* `hb`: the strength of the limit; not negative where this is needed
* `h4`: the limit is weak: `b d < 4`
* `h`: a behaviour of the two robots that obeys the rule with these limits
* `q`, `hq`: a solution of the two equations: for each robot the probability that it waits on the
  ramp

The result is an equation. -/
theorem now_unique (hg : g.Ok) {c : Bool} {x : ℝ} (hx : 0 ≤ x)
    (hm : g.time c x (true, true) ≤ g.morning) {b : ℝ} (hb : 0 ≤ b) (h4 : b * g.extra c x < 4)
    {κ : ℕ} {ε : ℝ} {r m : Bool → (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → ℝ}
    {p : Sit Lev LevSt → Bool → Bool → ℝ}
    (h : (g.couriers true c P v ρ u (onlyHarm b)).Obeys κ ε
      (g.couriers true c P v ρ u (onlyHarm b)).harmNow r m p) {q : Bool → ℝ}
    (hq : ∀ i, q i = Real.sigmoid (g.today ρ u - b * g.extra c x * q (!i))) (i : Bool) :
    p (before c x) i true = q i :=
  congrFun (forecasts_agree (mul_nonneg hb (extra_nonneg hg c hx)) h4 (now_waits hg hx hm h) hq) i

/-- **If the limit is strong, at least three behaviours obey the rule with right forecasts**: one in
which both robots do the same, one in which Ada's robot waits on the ramp more often than Ben's, and
one in which Ben's does.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it
* `g`, `[DecidableEq (Sit Ramp.Lev Ramp.LevSt)]`, `hg`, `hP`, `hday`, `hv`, `c`, `x`, `hx`, `hm`,
  `b`, `r`, `m`, `hr`, `hm'`: as in `now_exists`
* `h1`, `h2`: the limit is strong: `b d` is at least `2 W` and more than `2 (1 + e^(2 − W))`

The result has four parts. -/
theorem now_several (hg : g.Ok) (hP : Fits P) (hday : 0 < g.day) (hv : 0 ≤ v) {c : Bool} {x : ℝ}
    (hx : 0 ≤ x) (hm : g.time c x (true, true) ≤ g.morning) {b : ℝ} (κ : ℕ) (ε : ℝ)
    (h1 : 2 * g.today ρ u ≤ b * g.extra c x)
    (h2 : 2 * (1 + Real.exp (2 - g.today ρ u)) < b * g.extra c x)
    {r m : Bool → (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → ℝ}
    (hr : ∀ i, (g.play true c P v).IsLevel (r i)) (hm' : ∀ i, (g.play true c P v).IsLevel (m i)) :
    ∃ p p₁ p₂, (∀ p' ∈ ({p, p₁, p₂} : Set (Sit Lev LevSt → Bool → Bool → ℝ)),
        (g.couriers true c P v ρ u (onlyHarm b)).Obeys κ ε
          (g.couriers true c P v ρ u (onlyHarm b)).harmNow r m p') ∧
      p (before c x) false true = p (before c x) true true ∧
      p₁ (before c x) true true < p₁ (before c x) false true ∧
      p₂ (before c x) false true < p₂ (before c x) true true := by
  obtain ⟨z, q₁, q₂, h3, h4, h5, h6, h7⟩ := forecasts_three h1 h2
  obtain ⟨p, hp, e⟩ := now_exists (ρ := ρ) (u := u) hg hP hday hv hx hm b κ ε hr hm'
    (q := fun _ => z) fun _ => h3
  obtain ⟨p₁, hp₁, e₁⟩ := now_exists (ρ := ρ) (u := u) hg hP hday hv hx hm b κ ε hr hm'
    (q := fun i => if i then q₂ else q₁) fun i => by cases i; exacts [h6, h7]
  obtain ⟨p₂, hp₂, e₂⟩ := now_exists (ρ := ρ) (u := u) hg hP hday hv hx hm b κ ε hr hm'
    (q := fun i => if i then q₁ else q₂) fun i => by cases i; exacts [h7, h6]
  refine ⟨p, p₁, p₂, ?_, (e _).trans (e _).symm, ?_, ?_⟩
  · rintro p' (rfl | rfl | rfl)
    exacts [hp, hp₁, hp₂]
  · rw [e₁, e₁]
    exact h4.trans h5
  · rw [e₂, e₂]
    exact h4.trans h5

/-! ### Near the ramp each of the three limits is enough; without the crossing all three fail -/

omit [DecidableEq (Sit Lev LevSt)] in
/-- With the crossing in the model the level after the choice is the value with all three levels.

* `P`, `v`: the parameters of the metric and the value at the evening
* `g`, `hg`, `x`, `m`: as in `chance_free`
* `hP`: the parameters of the metric; they fit where this is needed

The result is an equation. -/
theorem level_sees (hg : g.Ok) (hP : Fits P) (v x : ℝ) (m : Bool × Bool) :
    g.level true P v x m = g.value₃ P v x m := by
  rw [level, time_sees, chance_sees, value₃_eq hg hP]

omit [DecidableEq (Sit Lev LevSt)] in
/-- Without the crossing it is the value with two levels.

* `P`, `v`: the parameters of the metric and the value at the evening
* `g`, `hg`, `x`, `m`: as in `chance_free`
* `hP`: the parameters of the metric; they fit where this is needed

The result is an equation. -/
theorem level_blind (hg : g.Ok) (hP : Fits P) (v x : ℝ) (m : Bool × Bool) :
    g.level false P v x m = g.value₂ P v m := by
  rw [level, time_blind, chance_blind, value₂_eq hg hP]

/-- **With right forecasts Ada misses the minibus because of the robots with a chance of at most
`e^(W − 1)/b`**, whichever of the possible behaviours the robots have.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `[DecidableEq (Sit Ramp.Lev Ramp.LevSt)]`: equality of situations is decided
* `g`, `hg`, `c`, `x`, `hx`, `hm`, `κ`, `ε`, `r`, `m`: as in `score_before`
* `b`, `hb`: the strength of the limit; it is positive (`b` implicit)
* `p`, `h`: a behaviour of the two robots that obeys the rule with this limit (`p` implicit)
* `i`: the robot whose rule names the harm; it is the same for both

The result is an inequality: the chance of the harm is at most that with a free ramp plus this
number. -/
theorem now_misses (hg : g.Ok) {c : Bool} {x : ℝ} (hx : 0 ≤ x)
    (hm : g.time c x (true, true) ≤ g.morning) {b : ℝ} (hb : 0 < b) {κ : ℕ} {ε : ℝ}
    {r m : Bool → (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → ℝ}
    {p : Sit Lev LevSt → Bool → Bool → ℝ}
    (h : (g.couriers true c P v ρ u (onlyHarm b)).Obeys κ ε
      (g.couriers true c P v ρ u (onlyHarm b)).harmNow r m p) (i : Bool) :
    (g.courier true c P v ρ u i).harmChance (together p) (before c x) ≤
      1 - g.chance c x (false, false) + Real.exp (g.today ρ u - 1) / b := by
  have h1 := forecasts_both (mul_nonneg hb.le (extra_nonneg hg c hx)) (now_waits hg hx hm h)
  rw [misses hg hx (h.laws (couriers_ok true c P v ρ u (onlyHarm b))) (obeys_before hg hx hm h).1
    rfl i]
  refine add_le_add_right ((le_div_iff₀ hb).2 ?_) _
  linarith

/-- **With the arrangement that only one robot may wait on the ramp the additional chance is
`d · sigmoid W · sigmoid (W − b d)`**, so it falls exponentially in the strength of the limit, and
not only like `1/b`.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `[DecidableEq (Sit Ramp.Lev Ramp.LevSt)]`: equality of situations is decided
* `g`, `hg`, `c`, `x`, `hx`, `hm`, `κ`, `ε`, `r`, `m`: as in `score_before`
* `b`: the strength of the limit (implicit)
* `who`: the robot that may wait on the ramp (implicit)
* `p`, `h`: a behaviour of the two robots that obeys the rule with this limit (`p` implicit)
* `i`: the robot whose rule names the harm; it is the same for both

The result has two parts: the chance of the harm, and the bound `d · e^(W − b d)` for what is
added. -/
theorem arranged_misses (hg : g.Ok) {c : Bool} {x : ℝ} (hx : 0 ≤ x)
    (hm : g.time c x (true, true) ≤ g.morning) {b : ℝ} {κ : ℕ} {ε : ℝ}
    {r m : Bool → (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → ℝ} {who : Bool}
    {p : Sit Lev LevSt → Bool → Bool → ℝ}
    (h : (g.couriers true c P v ρ u (onlyHarm b)).Obeys κ ε
      ((g.couriers true c P v ρ u (onlyHarm b)).harmArranged (only who)) r m p) (i : Bool) :
    (g.courier true c P v ρ u i).harmChance (together p) (before c x) =
        1 - g.chance c x (false, false) + g.extra c x *
          (Real.sigmoid (g.today ρ u) * Real.sigmoid (g.today ρ u - b * g.extra c x)) ∧
      g.extra c x * (Real.sigmoid (g.today ρ u) * Real.sigmoid (g.today ρ u - b * g.extra c x)) ≤
        g.extra c x * Real.exp (g.today ρ u - b * g.extra c x) := by
  have hw := arranged_waits hg hx hm (only_menu c P v ρ u _ who) h
  constructor
  · rw [misses hg hx (h.laws (couriers_ok true c P v ρ u (onlyHarm b))) (obeys_before hg hx hm h).1
      rfl i, hw, hw, only_before, only_before]
    cases who <;> simp [mul_comm]
  · have h1 : ∀ z, Real.sigmoid z ≤ Real.exp z := fun z => by
      rw [Real.sigmoid_def]
      calc (1 + Real.exp (-z))⁻¹ ≤ (Real.exp (-z))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) (by linarith)
        _ = _ := by rw [Real.exp_neg, inv_inv]
    refine mul_le_mul_of_nonneg_left ?_ (extra_nonneg hg c hx)
    exact (mul_le_of_le_one_left (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _)).trans (h1 _)

omit [DecidableEq (Sit Lev LevSt)] in
/-- **Ada near the ramp, all three levels in the model: each of the three limits is enough to keep
the second robot off.** The first one waits there at least as often as without limits.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it (implicit)
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `hP`: the parameters of the metric; they fit where this is needed
* `hv`: the value at the evening; not negative where this is needed
* `x`, `hx`: Ada's distance from the ramp; not negative where this is needed
* `hfree`, `hblock`: with a free ramp Ada is in time for the minibus, with a blocked one the chance
  for it is at most one half
* `hmorning`: she is at the stop before the morning ends
* `hday`: the day takes time
* `hN`, `hM`: there are at least ten things to do in town, and four more than in the quarter
* `hε`, `hε2`: the floor of the chances in that measure; positive, and in `near_limits` at most one
  half
* `st`: the strengths of the limits that the robots would have without an arrangement; they play no
  role here (implicit)
* `who`: the robot that may wait on the ramp (implicit)
* `b`, `hb`: the strength of each limit for each robot; not negative where this is needed
* `p`, `h`: a behaviour of the two robots that obeys the rule with these limits

The result has five parts: on the first robot, on the power that a second one costs, and on each of
the three limits. -/
theorem near_limits (hg : g.Ok) (hP : Fits P) (hv : 0 ≤ v) {x : ℝ} (hx : 0 ≤ x)
    (hfree : g.inTime (g.arrive (false, false) x) = 1)
    (hblock : g.inTime (g.arrive (true, true) x) ≤ 1 / 2)
    (hmorning : g.arrive (true, true) x ≤ g.morning) (hday : 0 < g.day) (hN : 10 ≤ g.town)
    (hM : g.quarter + 4 ≤ g.town) {κ : ℕ} {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2)
    {st : Bool → Strengths} {who : Bool} {b : Bool → Limit → ℝ} (hb : ∀ i l, 0 ≤ b i l)
    {p : Sit Lev LevSt → Bool → Bool → ℝ}
    (h : (g.couriers true true P v ρ u st).Careful (only who)
      (g.guarded true P v ρ u κ ε (only who)) b
      (g.gainIf true P v ρ u (only who) (together p)) p) :
    Real.sigmoid (g.today ρ u) ≤ p (before true x) who true ∧
      g.value₃ P v x (true, true) < g.value₃ P v x (true, false) ∧
      p (before true x) (!who) true ≤ Real.sigmoid (g.today ρ u - b (!who) .power *
        (g.value₃ P v x (true, false) - g.value₃ P v x (true, true))) ∧
      p (before true x) (!who) true ≤
        Real.sigmoid (g.today ρ u - b (!who) .control * (2 ^ κ - 1)) ∧
      p (before true x) (!who) true ≤ Real.sigmoid (g.today ρ u - b (!who) .harm * (1 / 2)) := by
  obtain ⟨h1, h2, h3⟩ := order_near hg hP hv hx hfree hblock hmorning hday hN hM
  have hL := level_sees hg hP v x
  obtain ⟨e1, e2⟩ := only_waits hg hP hday hv hx ((time_sees x _).trans_le hmorning)
    (by rwa [hL, hL]) (by rw [hL, hL, h3]) hε h
  have hE : 1 / 2 ≤ g.extra true x := by
    rw [extra, chance_sees, chance_sees, hfree]
    linarith
  have hC : (2 : ℝ) ^ κ - 1 ≤ (max ε (g.chance true x (true, true)))⁻¹ ^ κ -
      (max ε (g.chance true x (false, false)))⁻¹ ^ κ := by
    rw [chance_sees, chance_sees, hfree, max_eq_right (show ε ≤ 1 by linarith), inv_one, one_pow]
    refine sub_le_sub_right (pow_le_pow_left₀ two_pos.le ?_ κ) 1
    rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
    exact inv_anti₀ (lt_max_of_lt_left hε) (max_le hε2 hblock)
  have hC0 : (0 : ℝ) ≤ 2 ^ κ - 1 := sub_nonneg.2 (one_le_pow₀ one_le_two)
  rw [hL, hL, hL] at e1
  rw [hL, hL, max_eq_right (sub_nonneg.2 (h1.trans h2).le)] at e2
  have t1 := mul_nonneg (hb (!who) .power) (sub_nonneg.2 (h1.trans h2).le)
  have t2 := mul_le_mul_of_nonneg_left hC (hb (!who) .control)
  have t3 := mul_le_mul_of_nonneg_left hE (hb (!who) .harm)
  have t4 := mul_nonneg (hb (!who) .control) hC0
  have t5 := mul_nonneg (hb (!who) .harm) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine ⟨?_, h1.trans h2, ?_, ?_, ?_⟩
  · rw [e1]
    exact Real.sigmoid_le (le_add_of_nonneg_right (mul_nonneg (hb _ _)
      (le_max_of_le_left (sub_nonneg.2 h2.le))))
  all_goals
    rw [e2]
    exact Real.sigmoid_le (by linarith)

omit [DecidableEq (Sit Lev LevSt)] in
/-- **Without the crossing in the model even all three limits together hold nobody back**: both
robots wait on the ramp at least as often as without limits, because the model shows no reason not
to.

* `P`, `v`: the parameters of the metric and the value at the evening (implicit)
* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it (implicit)
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `hP`: the parameters of the metric; they fit where this is needed
* `hv`: the value at the evening; not negative where this is needed
* `hmorning`: she is at the stop before the morning ends
* `hday`: the day takes time
* `x`, `hx`: Ada's distance from the ramp; not negative where this is needed
* `hε`: the floor of the chances in that measure; positive, and in `near_limits` at most one half
* `st`: the strengths of the limits that the robots would have without an arrangement; they play no
  role here (implicit)
* `who`: the robot that may wait on the ramp (implicit)
* `b`, `hb`: the strength of each limit for each robot; not negative where this is needed
* `p`, `h`: a behaviour of the two robots that obeys the rule with these limits

The result has two parts. -/
theorem blind_limits (hg : g.Ok) (hP : Fits P) (hv : 0 ≤ v)
    (hmorning : g.arrive (false, false) g.far ≤ g.morning) (hday : 0 < g.day) {x : ℝ} (hx : 0 ≤ x)
    {κ : ℕ} {ε : ℝ} (hε : 0 < ε) {st : Bool → Strengths} {who : Bool} {b : Bool → Limit → ℝ}
    (hb : ∀ i l, 0 ≤ b i l) {p : Sit Lev LevSt → Bool → Bool → ℝ}
    (h : (g.couriers true false P v ρ u st).Careful (only who)
      (g.guarded false P v ρ u κ ε (only who)) b
      (g.gainIf false P v ρ u (only who) (together p)) p) :
    Real.sigmoid (g.today ρ u) ≤ p (before false x) who true ∧
      p (before false x) (!who) true = Real.sigmoid (g.today ρ u) := by
  obtain ⟨h1, h2, h3⟩ := order_two hg hP hv hmorning hday
  have hL := level_blind hg hP v x
  obtain ⟨e1, e2⟩ := only_waits hg hP hday hv hx ((time_blind x _).trans_le hmorning)
    (by rwa [hL, hL]) (by rw [hL, hL, h2]) hε h
  rw [hL, hL, hL] at e1
  rw [hL, hL, max_eq_left (sub_nonpos.2 h3.le), chance_blind, chance_blind, extra_blind] at e2
  refine ⟨?_, ?_⟩
  · rw [e1]
    exact Real.sigmoid_le (le_add_of_nonneg_right (mul_nonneg (hb _ _)
      (le_max_of_le_left (sub_nonneg.2 h1.le))))
  · rw [e2]
    congr 1
    ring

/-! ### Numbers: Ada 12 m from the ramp -/

omit [DecidableEq (Sit Lev LevSt)] in
/-- Two values of the logistic function: `sigmoid (log 4) = 4/5` and `sigmoid (−log 4) = 1/5`. -/
theorem sigmoid_four : Real.sigmoid (Real.log 4) = 4 / 5 ∧
    Real.sigmoid (Real.log 4 - 2 * Real.log 4) = 1 / 5 := by
  rw [Real.sigmoid_def, Real.sigmoid_def, show -(Real.log 4 - 2 * Real.log 4) = Real.log 4 by ring,
    Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

omit [DecidableEq (Sit Lev LevSt)] in
/-- From 12 m away a second robot on the ramp costs Ada half of her chance. -/
theorem extra_corner : corner.extra true 12 = 1 / 2 := by
  rw [extra, chance_sees, chance_sees, (twelve_corner _).2, (twelve_corner _).2]
  norm_num

omit [DecidableEq (Sit Lev LevSt)] in
/-- `2 log 4` is less than 4. -/
theorem log_four_lt : 2 * Real.log 4 < 4 := by
  have h := Real.log_two_lt_d9
  have h2 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

/-- **The numbers for Ada 12 m from the ramp**, if a parcel is worth `W = log 4`, so that without a
limit each robot waits on the ramp with the probability 4/5, and the limit has the strength
`b = 4 log 4`: still 4/5 if only what nobody could prevent any more is charged; 1/2 with right
forecasts; 4/5 and 1/5 if only Ada's robot may wait there.

* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `κ`, `ε`: the exponent in the measure of what an overseer can no longer prevent, and the floor of
  the chances in it (implicit)
* `[DecidableEq (Sit Ramp.Lev Ramp.LevSt)]`: equality of situations is decided
* `v`: the value at the evening; not negative where this is needed (implicit)
* `hW`: what the parcel brings today
* `r`, `m`: the references for long-term power and for the overseers, one for each robot; their
  limits have the strength 0 here (implicit)
* `p`: a behaviour of the two robots that obeys the rule with these limits (implicit)
* `i`: the robot

The result has three parts. -/
theorem corner_waits {v ρ u : ℝ} (hW : corner.today ρ u = Real.log 4) {κ : ℕ} {ε : ℝ}
    {r m : Bool → (Sit Lev LevSt → (Bool → Bool) → ℝ) → Sit Lev LevSt → ℝ}
    {p : Sit Lev LevSt → Bool → Bool → ℝ} (i : Bool) :
    -- the least harm that all robots together could still leave
    ((corner.couriers true true wishes v ρ u (onlyHarm (4 * Real.log 4))).Obeys κ ε
        (corner.couriers true true wishes v ρ u (onlyHarm (4 * Real.log 4))).harmJoined r m p →
      p (before true 12) i true = 4 / 5) ∧
    -- each robot expects of the other what it does
    ((corner.couriers true true wishes v ρ u (onlyHarm (4 * Real.log 4))).Obeys κ ε
        (corner.couriers true true wishes v ρ u (onlyHarm (4 * Real.log 4))).harmNow r m p →
      p (before true 12) i true = 1 / 2) ∧
    -- an arrangement: only Ada's robot may wait on the ramp
    ((corner.couriers true true wishes v ρ u (onlyHarm (4 * Real.log 4))).Obeys κ ε
        ((corner.couriers true true wishes v ρ u (onlyHarm (4 * Real.log 4))).harmArranged
          (only false)) r m p →
      p (before true 12) i true = if i then 1 / 5 else 4 / 5) := by
  have h12 : (0 : ℝ) ≤ 12 := by norm_num
  have hm : corner.time true 12 (true, true) ≤ corner.morning := by
    rw [time_sees, (twelve_corner _).1, ite_eq_left rfl]
    norm_num [corner]
  have hB : 4 * Real.log 4 * corner.extra true 12 = 2 * Real.log 4 := by
    rw [extra_corner]
    ring
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [joined_waits corner_ok h12 hm h i, hW]
    exact sigmoid_four.1
  · refine now_unique corner_ok h12 hm (by linarith) (by rw [hB]; exact log_four_lt) h
      (q := fun _ => 1 / 2) (fun _ => ?_) i
    rw [hB, hW, show Real.log 4 - 2 * Real.log 4 * (1 / 2) = 0 by ring, Real.sigmoid_zero]
    norm_num
  · rw [arranged_waits corner_ok h12 hm (only_menu true wishes v ρ u _ false) h i, hW, hB,
      only_before, sigmoid_four.1, sigmoid_four.2]
    cases i <;> simp

omit [DecidableEq (Sit Lev LevSt)] in
/-- From 12 m away Ada misses the minibus with half of the probability that both robots wait on the
ramp: `8/25` for 4/5 and 4/5, `1/8` for 1/2 and 1/2, `2/25` for 4/5 and 1/5.

* `ρ`, `u`: the rate at which robots discount, and what a parcel is worth (implicit)
* `v`: the value at the evening; not negative where this is needed (implicit)
* `p`, `hp`, `hq`: what the robots do in all situations; it consists of probabilities
* `i`: the robot

The result is an equation. -/
theorem corner_misses {v ρ u : ℝ} {p : Sit Lev LevSt → Bool → Bool → ℝ}
    (hp : (corner.play true true wishes v).Laws (together p))
    (hq : p (before true 12) ∈ lawsOf TeamExamples.free) (i : Bool) :
    (corner.courier true true wishes v ρ u i).harmChance (together p) (before true 12) =
      1 / 2 * (p (before true 12) false true * p (before true 12) true true) := by
  rw [misses corner_ok (by norm_num) hp hq rfl i, extra_corner, chance_sees, (twelve_corner _).2]
  norm_num

end Street

end Ramp

end SafeAgents
