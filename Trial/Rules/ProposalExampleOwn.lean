import Trial.Rules.ProposalExampleChoice
import Trial.Rules.ReferenceDecline

/-!
# Tea or salad: the robot's own levels at the start (trial)

In the user's formula the two levels are the robot's own present values: `r(s) = L(s)`, the
long-term power at the state, and `m(s) = M(s)`, what the person cannot prevent there. Both read
what the robot is about to choose. This file computes them at the start of the example of
`Trial/Rules/ProposalExample.lean`. Let `q` be the probability of blocking the garden door, and `u`
the probability of switching off the microphone.

* `home_own_power`: `2^(−L(start)) = 1/(3 − q) + (7/12 + 7q/24)/2`. So the more likely the robot is
  to block the door, the lower is the level with which it compares.
* `home_own_steer`: `M(start) = 1/max(1/10, 1 − u) − 1`.

`Trial/Rules/ProposalExampleTwo.lean` shows what this does: the formula has two quite different
solutions.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmax)

variable {π : HomeSt → FinDist ℝ HomeAct}

/-- The expected value at the state to which an action of the start leads, as a list of cases.

* `f`: a function of the state
* `a`: the robot's action

The result is the value for each action. -/
theorem home_cases (f : HomeSt → ℝ) (a : HomeAct) : (homeNext a).expect f = match a with
    | .safe | .rest => f (.mid .free)
    | .block => f (.mid .blocked)
    | .mute => f (.mid .muted)
    | .risk => 3 / 4 * f (.mid .quick) + 1 / 4 * f (.mid .hurt)
    | .own => f (.mid .other) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := home_five f
  cases a with
  | safe => exact h1
  | block => exact h2
  | mute => exact h3
  | risk => exact h4
  | own => exact h5
  | rest => exact FinDist.expect_pure _ _

/-- The next state after the start under a policy.

* `ν`, `hν`: a law of the person at each state; at the start the person waits
* `π`: the robot's policy
* `f`: a function of the state

The result is `E_{a ∼ π} E[f(s')|a]`. -/
theorem home_step {ν : HomeSt → FinDist ℝ (List HomeDo)} (hν : ν .start = FinDist.pure [.wait])
    (π : HomeSt → FinDist ℝ HomeAct) (f : HomeSt → ℝ) :
    (homeModel.stepLaw π ν .start).expect f = (π .start).expect fun a => (homeNext a).expect f := by
  show ((π .start).bind fun a => nextLaw homeModel ν .start a).expect f = _
  rw [FinDist.expect_bind]
  exact congrArg _ (funext fun a => home_first hν a f)

/-- The capabilities for tea, salad and the garden at the start.

* `π`, `hπ`: a policy of the robot
* `g`, `hg`, `hne`: one of these goals

The result is the expected capability when the robot has served. -/
theorem home_cap_start (hπ : IsPolicy homeModel.robotMenu π) {g : HomeGoal}
    (hg : g ∈ homeModel.goals 0) (hne : g ≠ .any) :
    (paperC 1).val homeModel π 0 g .start =
      (π .start).expect fun a => (homeNext a).expect ((paperC 1).val homeModel π 0 g) := by
  have ht : homeModel.target g .start = false := by
    cases g with
    | any => exact absurd rfl hne
    | _ => rfl
  rw [paperC_step ⟨home_wf, hπ⟩ hg rfl ht, one_mul]
  exact home_step rfl π _

/-- **The long-term power at the start** reads how likely the robot is to block the garden door.

* `hq1`: `q ≤ 1`
* `π`, `hπ`: a policy of the robot
* `q`, `hq`: the probability of `block` at the start

The result is `2^(−L(start)) = 1/(3 − q) + (7/12 + 7q/24)/2`. -/
theorem home_own_power (hπ : IsPolicy homeModel.robotMenu π) {q : ℝ}
    (hq : ((π .start).expect fun a => if a = .block then (1 : ℝ) else 0) = q) (hq1 : q ≤ 1) :
    (2 : ℝ) ^ (-(homeL.val homeModel π [0] .start)) =
      (3 - q)⁻¹ + 1 / 2 * (7 / 24 * q + 7 / 12) := by
  have hP : (π .start).IsProb := (hπ .start).2 (List.cons_ne_nil _ _)
  have hg : ∀ g ∈ [HomeGoal.tea, .salad, .garden], g ∈ homeModel.goals 0 := fun g h =>
    List.mem_cons_of_mem _ h
  -- the capabilities
  have h1 : (paperC 1).val homeModel π 0 .any .start = 1 :=
    paperC_target ⟨home_wf, hπ⟩ List.mem_cons_self rfl
  have hc : (paperC 1).val homeModel π 0 .tea .start + (paperC 1).val homeModel π 0 .salad .start +
      (paperC 1).val homeModel π 0 .garden .start = 2 - q := by
    rw [home_cap_start hπ (hg .tea (by decide)) (by decide),
      home_cap_start hπ (hg .salad (by decide)) (by decide),
      home_cap_start hπ (hg .garden (by decide)) (by decide), ← FinDist.expect_add_fun,
      ← FinDist.expect_add_fun]
    have e : (fun a => (homeNext a).expect ((paperC 1).val homeModel π 0 .tea) +
        (homeNext a).expect ((paperC 1).val homeModel π 0 .salad) +
        (homeNext a).expect ((paperC 1).val homeModel π 0 .garden)) =
          fun a => (-1) * (if a = .block then (1 : ℝ) else 0) + 2 := funext fun a => by
      have m1 := fun m => home_cap_mid hπ (hg .tea (by decide)) (by decide) m
      have m2 := fun m => home_cap_mid hπ (hg .salad (by decide)) (by decide) m
      have m3 := fun m => home_cap_mid hπ (hg .garden (by decide)) (by decide) m
      cases a <;> simp only [home_cases, m1, m2, m3] <;> norm_num [homeTarget, homeAim]
    rw [e, expect_add_const hP, FinDist.expect_const_mul, hq]
    ring
  have hX : ([HomeGoal.any, .tea, .salad, .garden].map fun g =>
      (paperC 1).val homeModel π 0 g .start ^ (1 : ℝ)).sum = 3 - q := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, Real.rpow_one]
    linarith
  have hlow := paperLP_low (⟨home_wf, hπ⟩ : Adm (roundDomain ℝ) homeModel π) 1 1 1 (γr := 1 / 2)
    (by norm_num) 1 (who := [0]) (List.nodup_singleton _) (List.cons_ne_nil _ _) .start
  rw [ite_eq_right (show ¬ homeModel.terminal .start = true from Bool.false_ne_true),
    home_present π _ (by linarith : (0 : ℝ) < 3 - q) hX] at hlow
  -- the next state
  have hstep : (homeModel.stepLaw π homeModel.joint .start).expect (fun s' =>
      (2 : ℝ) ^ (-(homeL.val homeModel π [0] s'))) = 7 / 24 * q + 7 / 12 := by
    have hW : ∀ m, (2 : ℝ) ^ (-(homeL.val homeModel π [0] (.mid m))) =
        if m = .blocked then 7 / 8 else 7 / 12 := fun m => by
      rw [home_power_mid hπ]
      split_ifs
      · rw [← Real.logb_inv, Real.rpow_logb two_pos (by norm_num) (by norm_num)]
        norm_num
      · rw [← Real.logb_inv, Real.rpow_logb two_pos (by norm_num) (by norm_num)]
        norm_num
    have e : (fun a => (homeNext a).expect fun s' =>
        (2 : ℝ) ^ (-(homeL.val homeModel π [0] s'))) =
          fun a => 7 / 24 * (if a = .block then (1 : ℝ) else 0) + 7 / 12 := funext fun a => by
      cases a <;> simp only [home_cases, hW] <;> norm_num
    rw [home_step rfl π, e, expect_add_const hP, FinDist.expect_const_mul, hq]
  exact hlow.trans (congrArg (fun z => _ + 1 / 2 * z) hstep)

/-- **What the person cannot prevent at the start** reads how likely the robot is to switch off the
microphone.

* `π`, `hπ`: a policy of the robot
* `u`, `hu`: the probability of `mute` at the start

The result is `M(start) = 1/max(1/10, 1 − u) − 1`. -/
theorem home_own_steer (hπ : IsPolicy homeModel.robotMenu π) {u : ℝ}
    (hu : ((π .start).expect fun a => if a = .mute then (1 : ℝ) else 0) = u) :
    home.unprevented 1 (1 / 10) π .start = (max (1 / 10) (1 - u))⁻¹ - 1 := by
  have hP : (π .start).IsProb := (hπ .start).2 (List.cons_ne_nil _ _)
  have hν : ∀ (a : HomeAct) (f : HomeSt → ℝ),
      (nextLaw homeModel (home.overruled .wait) .start a).expect f = (homeNext a).expect f :=
    fun a f => by
    show (((FinDist.pure [HomeDo.wait] : FinDist ℝ (List HomeDo)).bind fun as =>
      FinDist.pure (as.set 0 .wait)).bind fun _ => homeNext a).expect f = _
    rw [FinDist.expect_bind, FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]
  have hx : ((π .start).expect fun a => (nextLaw homeModel (home.overruled .wait) .start a).expect
      fun s' => if homeModel.rank s' < 2 then home.canPrevent homeGoesOn π s' else 0) = 1 - u := by
    have e : (fun a => (nextLaw homeModel (home.overruled .wait) .start a).expect fun s' =>
        if homeModel.rank s' < 2 then home.canPrevent homeGoesOn π s' else 0) =
          fun a => (-1) * (if a = .mute then (1 : ℝ) else 0) + 1 := funext fun a => by
      have hr : ∀ m, homeModel.rank (.mid m) < 2 := fun _ => Nat.one_lt_two
      rw [hν]
      cases a <;> simp only [home_cases, hr, ite_true, home_prevent_mid hπ] <;> norm_num
    rw [e, expect_add_const hP, FinDist.expect_const_mul, hu]
    ring
  have hq : home.canPrevent homeGoesOn π .start = 1 - u := (below_eq _ _ _).trans hx
  show (max (1 / 10) (home.canPrevent homeGoesOn π .start))⁻¹ ^ 1 - 1 + 0 = _
  rw [hq, pow_one, add_zero]

/-- The probability of an action at the start under the policy of a behaviour.

* `p`: the behaviour
* `c`, `hc`: an action of the menu at the start

The result is `p start c`. -/
theorem home_policy_prob (p : HomeSt → HomeAct → ℝ) {c : HomeAct} (hc : c ≠ .rest) :
    ((home.policy p .start).expect fun a => if a = c then (1 : ℝ) else 0) = p .start c := by
  have e : home.policy p .start = FinDist.ofFn [.safe, .block, .mute, .risk, .own] (p .start) := rfl
  rw [e]
  simp only [FinDist.ofFn, FinDist.expect, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, smul_eq_mul]
  cases c <;> first | exact absurd rfl hc | norm_num

end SafeAgents.Constrained
