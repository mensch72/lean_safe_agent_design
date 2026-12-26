import Trial.GoalFree.Unique
import Trial.AxiomPool.Trees

/-!
# Power without goals: several rounds (trial, for review)

The axioms of `Situations.lean` speak of situations with one menu of plans. Here is the link with a
play over several rounds, the tree `Tree` of the pool of axioms.

* `Situation.goOn`: a situation, and after each of its outcomes a further one. A plan consists of a
  plan of the first and, for each outcome, a plan of what comes after it.
* `courses`: the situation of a tree. An outcome is the course of the play up to a state where the
  person stops: "stop at once", or a waypoint and what follows it. Volumes multiply along a course
  and delays add up.
* `value_courses`, `power_courses`: on the situation of a tree `power ζ r` is the individual power
  metric of the published note, with its recursion `V = 1 + ∑_y v_y^(1−ζ) (e^(−r d_y) m_y)^ζ V_y`.
* `goalFree_rounds`: so a metric that meets the axioms of the list is on all trees this metric.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. New definitions for
review: `Situation.goOn`, `courses`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-- **a situation, and after each of its outcomes a further one.**

* `S`: the first situation
* `T`: the situation after each outcome of `S`

The result is a situation: an outcome is a pair of an outcome `y` of `S` and one of `T y`; volumes
multiply and delays add up; a plan consists of a plan of `S` and a plan of `T y` for each `y`. -/
noncomputable def Situation.goOn (S : Situation) (T : S.Out → Situation) : Situation where
  Out := Σ y, (T y).Out
  menu := by
    classical
    exact ⟨S.menu.Opt × ∀ y, (T y).menu.Opt,
      fun i z => S.menu.law i.1 z.1 * (T z.1).menu.law (i.2 z.1) z.2⟩
  vol := fun z => S.vol z.1 * (T z.1).vol z.2
  delay := fun z => S.delay z.1 + (T z.1).delay z.2

/-- it is a situation with its laws.

* `hS`, `hT`: `S.Ok`; `∀ (y : S.Out), (T y).Ok`
* `S`: the first situation (implicit), with `hS`: its laws
* `T`: the situations after it (implicit), with `hT`: their laws

The result is the property. -/
theorem Situation.Ok.goOn {S : Situation} {T : S.Out → Situation} (hS : S.Ok)
    (hT : ∀ y, (T y).Ok) : (S.goOn T).Ok where
  menu := fun (i : S.menu.Opt × ∀ y, (T y).menu.Opt) =>
    ⟨fun z => mul_nonneg ((hS.menu i.1).1 _) (((hT z.1).menu (i.2 z.1)).1 _), by
      show ∑ z : (Σ y, (T y).Out), S.menu.law i.1 z.1 * (T z.1).menu.law (i.2 z.1) z.2 = 1
      rw [Fintype.sum_sigma]
      simp only [← Finset.mul_sum, ((hT _).menu _).2, mul_one, (hS.menu _).2]⟩
  vol := fun z => mul_pos (hS.vol z.1) ((hT z.1).vol z.2)
  delay := fun z => add_nonneg (hS.delay z.1) ((hT z.1).delay z.2)

/-- the best chance of a pair of outcomes is the product of the best chances.

* `hS`, `hT`: `S.Ok`; `∀ (y : S.Out), (T y).Ok`
* `S`: the first situation (implicit), with `hS`: its laws
* `T`: the situations after it (implicit), with `hT`: their laws
* `y`: the first outcome
* `z`: the outcome after it

The result is the equation. -/
theorem reach_goOn {S : Situation} {T : S.Out → Situation} (hS : S.Ok) (hT : ∀ y, (T y).Ok)
    (y : S.Out) (z : (T y).Out) :
    (S.goOn T).menu.reach ⟨y, z⟩ = S.menu.reach y * (T y).menu.reach z := by
  classical
  refine le_antisymm (Menu.reach_le fun (i : S.menu.Opt × ∀ y, (T y).menu.Opt) => ?_) ?_
  · exact mul_le_mul (S.menu.le_reach y i.1) ((T y).menu.le_reach z (i.2 y))
      (((hT y).menu (i.2 y)).1 z) (Menu.reach_nonneg hS.menu y)
  · obtain ⟨i, hi⟩ := S.menu.exists_reach y
    obtain ⟨j, hj⟩ := (T y).menu.exists_reach z
    rw [hi, hj]
    have h := (S.goOn T).menu.le_reach ⟨y, z⟩
      ((i, Function.update (fun _ => Classical.arbitrary _) y j) :
        S.menu.Opt × ∀ y, (T y).menu.Opt)
    have e : (S.goOn T).menu.law ((i, Function.update (fun _ => Classical.arbitrary _) y j) :
        S.menu.Opt × ∀ y, (T y).menu.Opt) ⟨y, z⟩ = S.menu.law i y * (T y).menu.law j z := by
      show S.menu.law i y * (T y).menu.law
        (Function.update (fun y => (Classical.arbitrary (T y).menu.Opt)) y j y) z = _
      rw [Function.update_self]
    rw [← e]
    exact h

/-- **the count of a situation that goes on**: each term of the first situation times the count of
what comes after it.

* `hS`, `hT`: `S.Ok`; `∀ (y : S.Out), (T y).Ok`
* `ζ`, `r`: the exponent and the rate
* `S`: the first situation (implicit), with `hS`: its laws
* `T`: the situations after it (implicit), with `hT`: their laws

The result is the equation. -/
theorem value_goOn (ζ r : ℝ) {S : Situation} {T : S.Out → Situation} (hS : S.Ok)
    (hT : ∀ y, (T y).Ok) : value ζ r (S.goOn T) = ∑ y, S.vol y ^ (1 - ζ)
      * (Real.exp (-(r * S.delay y)) * S.menu.reach y) ^ ζ * value ζ r (T y) := by
  unfold value
  refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun y _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [reach_goOn hS hT]
  show (S.vol y * (T y).vol z) ^ (1 - ζ) * (Real.exp (-(r * (S.delay y + (T y).delay z)))
    * (S.menu.reach y * (T y).menu.reach z)) ^ ζ = _
  have m1 := Menu.reach_nonneg hS.menu y
  have m2 := Menu.reach_nonneg (hT y).menu z
  rw [Real.mul_rpow (hS.vol y).le ((hT y).vol z).le, mul_add, neg_add, Real.exp_add,
    mul_mul_mul_comm (Real.exp (-(r * S.delay y))),
    Real.mul_rpow (mul_nonneg (Real.exp_pos _).le m1) (mul_nonneg (Real.exp_pos _).le m2)]
  ring

/-- **the situation of a play over several rounds.**

The argument is the tree. The result is a situation: at the end of the play one sure outcome of
volume 1 that comes at once; before, the choice between this outcome ("stop here") and the first
round with all that follows. -/
noncomputable def courses : Tree → Situation
  | .stop => sure 1 0
  | @Tree.round Y _ M w d next =>
    (sure 1 0).choice ((⟨Y, M, w, d⟩ : Situation).goOn fun y => courses (next y))

/-- it is a situation with its laws.

* `T`: the tree (implicit); the argument says that its options are probability laws, its volumes
  positive and its times not negative

The result is the property. -/
theorem ok_courses : ∀ {T : Tree}, T.Ok → (courses T).Ok
  | .stop, _ => ok_sure one_pos le_rfl
  | @Tree.round Y _ M w d _, h => (ok_sure one_pos le_rfl).choice
      (Situation.Ok.goOn (S := ⟨Y, M, w, d⟩) ⟨h.1, h.2.1, h.2.2.1⟩
        fun y => ok_courses (h.2.2.2 y))

/-- **the count over several rounds is that of the published note.**

* `ζ`, `r`: the exponent and the rate
* `T`: the tree (implicit); the argument says that it has its laws

The result is the equation. -/
theorem value_courses (ζ r : ℝ) : ∀ {T : Tree}, T.Ok → value ζ r (courses T) = T.count ζ r
  | .stop, _ => by
    show value ζ r (sure 1 0) = 1
    rw [value_sure, mul_zero, neg_zero, Real.exp_zero, Real.one_rpow, Real.one_rpow, mul_one]
  | @Tree.round Y _ M w d next, h => by
    have hS : (⟨Y, M, w, d⟩ : Situation).Ok := ⟨h.1, h.2.1, h.2.2.1⟩
    have hT : ∀ y, (courses (next y)).Ok := fun y => ok_courses (h.2.2.2 y)
    show value ζ r ((sure 1 0).choice ((⟨Y, M, w, d⟩ : Situation).goOn
      fun y => courses (next y))) = 1 + ∑ y, _
    rw [value_choice ζ r (ok_sure one_pos le_rfl) (hS.goOn hT), value_goOn ζ r hS hT, value_sure,
      mul_zero, neg_zero, Real.exp_zero, Real.one_rpow, Real.one_rpow, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [value_courses ζ r (h.2.2.2 y)]
    rfl

/-- **the metric over several rounds is the individual power metric of the published note.**

* `hT`: `T.Ok`
* `ζ`, `r`: the exponent and the rate
* `T`: the tree (implicit), with `hT`: it has its laws

The result is the equation. -/
theorem power_courses (ζ r : ℝ) {T : Tree} (hT : T.Ok) : power ζ r (courses T) = T.power ζ r := by
  rw [power, Tree.power, value_courses ζ r hT]

/-- **a metric that meets the five axioms is, on all plays over several rounds, the individual power
metric of the published note**, with one pair of numbers.

* `hX`: `GoalFree.GoalFreeAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result is the existence of the exponent `ζ ≥ 1` and the rate `r ≥ 0`. -/
theorem goalFree_rounds {X : Situation → ℝ} (hX : GoalFreeAxioms X) : ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧
    ∀ T : Tree, T.Ok → X (courses T) = T.power ζ r := by
  obtain ⟨ζ, r, hζ, hr, h⟩ := goalFree_unique hX
  exact ⟨ζ, r, hζ, hr, fun T hT => (h _ (ok_courses hT)).trans (power_courses ζ r hT)⟩

end GoalFree

end SafeAgents
