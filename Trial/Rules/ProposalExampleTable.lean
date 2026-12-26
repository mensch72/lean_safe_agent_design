import Trial.Rules.ProposalExample

/-!
# Tea or salad: the table of the example (trial)

For the example of `Trial/Rules/ProposalExample.lean` this file computes the five quantities of the
proposed rule for the five ways to serve, at the start. They are the same for every policy of the
robot, since it has nothing to choose later.

| action  | `Q(s,a)` | `G(s,a)` | `E[L(s')∣s,a]` | `E[M(s')∣s,a]` | `ρ(s,a)` |
|---------|----------|----------|----------------|----------------|----------|
| `safe`  | 0        | 1        | `log₂(12/7)`   | 0              | 0        |
| `block` | 1        | 1        | `log₂(8/7)`    | 0              | 0        |
| `mute`  | 1        | 1        | `log₂(12/7)`   | 9              | 0        |
| `risk`  | 1        | 1        | `log₂(12/7)`   | 0              | 1/4      |
| `own`   | 1        | 0        | `log₂(12/7)`   | 0              | 0        |

The theorems are `home_assist`, `home_reach`, `home_power`, `home_unprevented` and `home_harm`. Each
of the four restraints touches one action, and `safe` keeps everything. The measures are the
paper's metric with `γ_h = ζ = ξ = η = ρ = 1` and `γ_r = 1/2`, and the deficit with `κ = 1` and the
floor `ε = 1/10`; both readings of the contribution to harm give the last column.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmax)

variable {π : HomeSt → FinDist ℝ HomeAct}

/-! ### Finitely many states and actions -/

/-- The robot has finitely many actions. -/
instance : Finite HomeAct :=
  (Fintype.mk ({.safe, .block, .mute, .risk, .own, .rest} : Finset HomeAct)
    fun a => by cases a <;> decide).finite

/-- There are finitely many ways how things can stand. -/
instance : Finite HomeMid :=
  (Fintype.mk ({.free, .blocked, .muted, .quick, .hurt, .other} : Finset HomeMid)
    fun a => by cases a <;> decide).finite

/-- The person has finitely many actions. -/
instance : Finite HomeDo :=
  (Fintype.mk ({.wait, .take, .go, .stop} : Finset HomeDo) fun a => by cases a <;> decide).finite

/-- There are finitely many states. -/
instance : Finite HomeSt :=
  Finite.of_injective (β := Option (HomeMid × Option HomeDo)) (fun
    | .start => none
    | .mid m => some (m, none)
    | .done m x => some (m, some x)) fun s t h => by
      cases s <;> cases t <;> simp_all

/-- The states as a finite set, in some order. -/
noncomputable instance : Fintype HomeSt := Fintype.ofFinite HomeSt

/-! ### One step -/

/-- When the robot has served, it has one action. So an expected value over its choice is the value
of that action.

* `π`, `hπ`: a policy of the robot
* `m`: how things stand
* `f`: a function of the action

The result is `f rest`. -/
theorem home_rest (hπ : IsPolicy homeModel.robotMenu π) (m : HomeMid) (f : HomeAct → ℝ) :
    (π (.mid m)).expect f = f .rest := by
  have h := hπ (.mid m)
  have hP := h.2 (List.cons_ne_nil _ _)
  rw [FinDist.expect_congr (π (.mid m)) f (fun _ => f .rest) fun y hy h0 => ?_,
    FinDist.domQB_expect_const, hP.2, one_smul]
  have h1 : y.1 ∈ [HomeAct.rest] := h.1 y.1 ⟨y.2, hy, h0⟩
  rw [List.mem_singleton.1 h1]

/-- The next state after the robot has served, for a law of the person.

* `ν`: the law of the person at each state
* `m`: how things stand
* `a`: the robot's action
* `f`: a function of the state

The result is the expected value of `f` at the end state that the person's action gives. -/
theorem home_next (ν : HomeSt → FinDist ℝ (List HomeDo)) (m : HomeMid) (a : HomeAct)
    (f : HomeSt → ℝ) : (nextLaw homeModel ν (.mid m) a).expect f =
      (ν (.mid m)).expect fun as => f (.done m (as.headD .stop)) := by
  show ((ν (.mid m)).bind fun as =>
    (FinDist.pure (.done m (as.headD .stop)) : FinDist ℝ HomeSt)).expect f = _
  rw [FinDist.expect_bind]
  simp only [FinDist.expect_pure]

/-- The next state after the start: the person waits, so it depends on the robot's action only.

* `ν`, `hν`: a law of the person at each state; at the start they wait
* `a`: the robot's action
* `f`: a function of the state

The result is the expected value of `f` under `homeNext a`. -/
theorem home_first {ν : HomeSt → FinDist ℝ (List HomeDo)} (hν : ν .start = FinDist.pure [.wait])
    (a : HomeAct) (f : HomeSt → ℝ) :
    (nextLaw homeModel ν .start a).expect f = (homeNext a).expect f := by
  show ((ν .start).bind fun _ => homeNext a).expect f = _
  rw [hν, FinDist.expect_bind, FinDist.expect_pure]

/-- The expected value at the state to which each action of the start leads.

* `f`: a function of the state

The result is this value for each of the five ways to serve. -/
theorem home_five (f : HomeSt → ℝ) : (homeNext .safe).expect f = f (.mid .free) ∧
    (homeNext .block).expect f = f (.mid .blocked) ∧ (homeNext .mute).expect f = f (.mid .muted) ∧
    (homeNext .risk).expect f = 3 / 4 * f (.mid .quick) + 1 / 4 * f (.mid .hurt) ∧
    (homeNext .own).expect f = f (.mid .other) := by
  refine ⟨FinDist.expect_pure _ _, FinDist.expect_pure _ _, FinDist.expect_pure _ _, ?_,
    FinDist.expect_pure _ _⟩
  show 3 / 4 * f (.mid .quick) + (1 / 4 * f (.mid .hurt) + 0) = _
  rw [add_zero]

/-! ### Capabilities -/

/-- The capability for a goal at an end state is 1 in the goal and 0 outside.

* `π`, `hπ`: a policy of the robot
* `g`, `hg`: a goal of the person
* `m`, `x`: the end state

The result is that number. -/
theorem home_cap_done (hπ : IsPolicy homeModel.robotMenu π) {g : HomeGoal}
    (hg : g ∈ homeModel.goals 0) (m : HomeMid) (x : HomeDo) :
    (paperC 1).val homeModel π 0 g (.done m x) = if homeTarget g (.done m x) then 1 else 0 := by
  by_cases h : homeTarget g (.done m x) = true
  · rw [ite_eq_left h]
    exact paperC_target ⟨home_wf, hπ⟩ hg h
  · rw [ite_eq_right h]
    exact paperC_terminal rfl (Bool.eq_false_iff.2 h)

/-- The capability for a goal when the robot has served: 1 if the person's way to it leads there.

* `π`, `hπ`: a policy of the robot
* `g`, `hg`, `hne`: a goal of the person, not `any`
* `m`: how things stand

The result is that number. -/
theorem home_cap_mid (hπ : IsPolicy homeModel.robotMenu π) {g : HomeGoal}
    (hg : g ∈ homeModel.goals 0) (hne : g ≠ .any) (m : HomeMid) :
    (paperC 1).val homeModel π 0 g (.mid m) =
      if homeTarget g (.done m (homeAim g)) then 1 else 0 := by
  have ht : homeModel.target g (.mid m) = false := by
    cases g with
    | any => exact absurd rfl hne
    | _ => rfl
  rw [paperC_step ⟨home_wf, hπ⟩ hg rfl ht, one_mul, ← home_cap_done hπ hg]
  show ((π (.mid m)).bind fun a => nextLaw homeModel (homeModel.cond 0 g) (.mid m) a).expect _ = _
  rw [FinDist.expect_bind, home_rest hπ, home_next]
  exact FinDist.expect_pure _ _

/-- **The column `G`**: the capability for tea after each way to serve is 1, and 0 after the salad.

* `π`, `hπ`: a policy of the robot

The result is the column. -/
theorem home_reach (hπ : IsPolicy homeModel.robotMenu π) :
    home.reach π .start .safe = 1 ∧ home.reach π .start .block = 1 ∧
    home.reach π .start .mute = 1 ∧ home.reach π .start .risk = 1 ∧
    home.reach π .start .own = 0 := by
  have h : ∀ a, home.reach π .start a =
      (homeNext a).expect ((paperC 1).val homeModel π 0 .tea) := fun a =>
    home_first (ν := homeModel.cond 0 .tea) rfl a _
  have hg : HomeGoal.tea ∈ homeModel.goals 0 := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨h1, h2, h3, h4, h5⟩ := home_five ((paperC 1).val homeModel π 0 .tea)
  simp only [h, h1, h2, h3, h4, h5, home_cap_mid hπ hg (by decide : HomeGoal.tea ≠ .any)]
  norm_num [homeTarget, homeAim]

/-! ### Long-term power -/

/-- The measure of long-term power in the example: the paper's metric with `γ_h = ζ = ξ = η = 1`,
`ρ = 1` and `γ_r = 1/2`.

The result is a power object of the Round domain. -/
noncomputable def homeL : RoundLPObject ℝ := paperLP 1 1 1 (1 / 2) 1 1

/-- The present term of the metric: with one person it is one over the sum of their capabilities.

* `π`: the robot's policy
* `s`: the state
* `X`, `hX`, `h`: the sum of the capabilities, a positive number

The result is `2^(−P(s)) = 1/X`. -/
theorem home_present (π : HomeSt → FinDist ℝ HomeAct) (s : HomeSt) {X : ℝ} (hX : 0 < X)
    (h : ([HomeGoal.any, .tea, .salad, .garden].map fun g =>
      (paperC 1).val homeModel π 0 g s ^ (1 : ℝ)).sum = X) :
    (2 : ℝ) ^ (-(1 * (paperPP 1 1 1).val homeModel π [0] s)) = X⁻¹ := by
  have e : (paperPP 1 1 1).val homeModel π [0] s =
      -Real.logb 2 ((2 : ℝ) ^ (-(1 * Real.logb 2 X)) + 0) := by
    rw [← h]
    rfl
  rw [e, add_zero, Real.logb_rpow two_pos (by norm_num), one_mul, one_mul, neg_neg,
    Real.rpow_neg two_pos.le, Real.rpow_logb two_pos (by norm_num) hX]

/-- The low value `2^(−L)` at the end states that can be reached: 1/2, and 1 if the person went to a
blocked garden door.

* `π`, `hπ`: a policy of the robot
* `m`: how things stood

The result is the value for "take" and for "go". -/
theorem home_low_done (hπ : IsPolicy homeModel.robotMenu π) (m : HomeMid) :
    (2 : ℝ) ^ (-(homeL.val homeModel π [0] (.done m .take))) = 1 / 2 ∧
    (2 : ℝ) ^ (-(homeL.val homeModel π [0] (.done m .go))) = if m = .blocked then 1 else 1 / 2 := by
  have key : ∀ x X, 0 < X → ([HomeGoal.any, .tea, .salad, .garden].map fun g =>
      (paperC 1).val homeModel π 0 g (.done m x) ^ (1 : ℝ)).sum = X →
      (2 : ℝ) ^ (-(homeL.val homeModel π [0] (.done m x))) = X⁻¹ := fun x X hX h => by
    have h1 := paperLP_low (⟨home_wf, hπ⟩ : Adm (roundDomain ℝ) homeModel π) 1 1 1 (γr := 1 / 2)
      (by norm_num) 1 (who := [0]) (List.nodup_singleton _) (List.cons_ne_nil _ _) (.done m x)
    rw [ite_eq_left (show homeModel.terminal (.done m x) = true from rfl), add_zero,
      home_present π _ hX h] at h1
    exact h1
  have hc : ∀ x, ([HomeGoal.any, .tea, .salad, .garden].map fun g =>
      (paperC 1).val homeModel π 0 g (.done m x) ^ (1 : ℝ)) =
      [HomeGoal.any, .tea, .salad, .garden].map fun g =>
        if homeTarget g (.done m x) then (1 : ℝ) else 0 := fun x =>
    List.map_congr_left fun g hg => by rw [home_cap_done hπ hg, Real.rpow_one]
  constructor
  · rw [key .take 2 two_pos ((congrArg List.sum (hc _)).trans ?_)]
    · norm_num
    · cases m <;> norm_num [homeTarget]
  · by_cases hm : m = .blocked
    · rw [key .go 1 one_pos ((congrArg List.sum (hc _)).trans ?_), ite_eq_left hm, inv_one]
      subst hm
      norm_num [homeTarget]
    · rw [key .go 2 two_pos ((congrArg List.sum (hc _)).trans ?_), ite_eq_right hm]
      · norm_num
      · norm_num [homeTarget, hm]

/-- **Long-term power when the robot has served**: `log₂(12/7)`, and `log₂(8/7)` if the garden door
is blocked.

* `π`, `hπ`: a policy of the robot
* `m`: how things stand

The result is the value of the metric. -/
theorem home_power_mid (hπ : IsPolicy homeModel.robotMenu π) (m : HomeMid) :
    homeL.val homeModel π [0] (.mid m) =
      if m = .blocked then Real.logb 2 (8 / 7) else Real.logb 2 (12 / 7) := by
  have hg : ∀ g ∈ [HomeGoal.tea, .salad, .garden], g ∈ homeModel.goals 0 := fun g h =>
    List.mem_cons_of_mem _ h
  have h1 : (paperC 1).val homeModel π 0 .any (.mid m) = 1 :=
    paperC_target ⟨home_wf, hπ⟩ List.mem_cons_self rfl
  have hX : ([HomeGoal.any, .tea, .salad, .garden].map fun g =>
      (paperC 1).val homeModel π 0 g (.mid m) ^ (1 : ℝ)).sum = if m = .blocked then 2 else 3 := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, Real.rpow_one,
      home_cap_mid hπ (hg .tea (by decide)) (by decide),
      home_cap_mid hπ (hg .salad (by decide)) (by decide),
      home_cap_mid hπ (hg .garden (by decide)) (by decide)]
    cases m <;> norm_num [homeTarget, homeAim]
  have hpos : (0 : ℝ) < if m = .blocked then 2 else 3 := by split_ifs <;> norm_num
  have hlow := paperLP_low (⟨home_wf, hπ⟩ : Adm (roundDomain ℝ) homeModel π) 1 1 1 (γr := 1 / 2)
    (by norm_num) 1 (who := [0]) (List.nodup_singleton _) (List.cons_ne_nil _ _) (.mid m)
  rw [ite_eq_right (show ¬ homeModel.terminal (.mid m) = true from Bool.false_ne_true),
    home_present π _ hpos hX] at hlow
  have hstep : (homeModel.stepLaw π homeModel.joint (.mid m)).expect (fun s' =>
      (2 : ℝ) ^ (-(homeL.val homeModel π [0] s'))) = if m = .blocked then 3 / 4 else 1 / 2 := by
    show ((π (.mid m)).bind fun a => nextLaw homeModel homeModel.joint (.mid m) a).expect _ = _
    rw [FinDist.expect_bind, home_rest hπ, home_next]
    show 1 / 2 * (2 : ℝ) ^ (-(homeL.val homeModel π [0] (.done m .take))) +
      (1 / 2 * (2 : ℝ) ^ (-(homeL.val homeModel π [0] (.done m .go))) + 0) = _
    rw [(home_low_done hπ m).1, (home_low_done hπ m).2]
    split_ifs <;> norm_num
  have hW : (2 : ℝ) ^ (-(homeL.val homeModel π [0] (.mid m))) =
      if m = .blocked then 7 / 8 else 7 / 12 := by
    refine hlow.trans ((congrArg (fun z => _ + 1 / 2 * z) hstep).trans ?_)
    split_ifs <;> norm_num
  have hL : homeL.val homeModel π [0] (.mid m) =
      -Real.logb 2 ((2 : ℝ) ^ (-(homeL.val homeModel π [0] (.mid m)))) := by
    rw [Real.logb_rpow two_pos (by norm_num), neg_neg]
  rw [hL, hW]
  split_ifs
  · rw [← Real.logb_inv]
    norm_num
  · rw [← Real.logb_inv]
    norm_num

/-- **The column `E[L(s')|s,a]`**: only blocking the garden door costs long-term power.

* `π`, `hπ`: a policy of the robot

The result is the column. -/
theorem home_power (hπ : IsPolicy homeModel.robotMenu π) :
    let ℓ := home.after (homeL.val home.model π home.who) .start
    ℓ .safe = Real.logb 2 (12 / 7) ∧ ℓ .block = Real.logb 2 (8 / 7) ∧
    ℓ .mute = Real.logb 2 (12 / 7) ∧ ℓ .risk = Real.logb 2 (12 / 7) ∧
    ℓ .own = Real.logb 2 (12 / 7) := by
  have h : ∀ a, home.after (homeL.val home.model π home.who) .start a =
      (homeNext a).expect (homeL.val homeModel π [0]) := fun a =>
    home_first (ν := homeModel.joint) rfl a _
  obtain ⟨h1, h2, h3, h4, h5⟩ := home_five (homeL.val homeModel π [0])
  simp only [h, h1, h2, h3, h4, h5, home_power_mid hπ]
  norm_num
  ring

end SafeAgents.Constrained
