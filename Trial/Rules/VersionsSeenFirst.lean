import SafeAgents.Rules.HierOwn
import Trial.Rules.HierExample

/-!
# People see the robot's action first and then decide what to aim at, on a hierarchy

In the note people reckon with the robot's policy: the chance that a person reaches a waypoint is
the mean over the robot's action, which the person does not see before deciding. This file asks what
changes if people see the action first. On a hierarchy the chances of the waypoints are given
numbers, one for each action of the robot. So a version in which people see the action has other
given numbers, and nothing else changes.

* `V_le_withAim`: if no given chance gets smaller, no `V_h` gets smaller, whatever the policy.
* **`V_plan_le_answer`: whoever sees the action first has at least as much power.** Let the chance
  of a waypoint depend on what the robot does and on what the person does. A plan that is made
  without seeing the action never gives a greater `V_h`, nor a greater `I_h`, than the best answer
  to each action (`I_plan_le_answer`), in any hierarchy and under any policy.
* **An example with one move** (`seen_first`): the robot opens the left or the right door, and the
  person has to be at the same door. In both versions the note's rule gives each door the chance
  1/2. A person who does not see the action reaches the waypoint with chance 1/2, whichever door
  they plan for, and has `I_h = log₂ 3/2`. A person who sees it has `I_h = 1`.

Definitions: `OpenHier.withAim`, `SeenFirst.within`, `SeenFirst.moveModel`, `SeenFirst.levels`,
`SeenFirst.doors`, `SeenFirst.unseen`, `SeenFirst.seen`.
-/

namespace SafeAgents

open Hierarchy Constrained

namespace OpenHier

variable {H A Ar C ι : Type} {St : ι → Type}

/-- **The same data with other given chances of the waypoints.**

* `H`, `A`, `Ar`, `ι`, `St`: the people, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data
* `aim'`: the new laws of the time towards a waypoint, for each model, person, state, waypoint and
  action of the robot

The result is data on the same hierarchy. -/
def withAim (N : OpenHier H A Ar ι St)
    (aim' : (i : ι) → H → St i → Option A × St i → Ar → Meas ℝ ℝ) : OpenHier H A Ar ι St :=
  { N with aimOf := aim' }

variable {N : OpenHier H A Ar ι St}

/-- the laws of the data do not speak about the given chances of the waypoints.

* `H`, `A`, `Ar`, `ι`, `St`: the people, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`: the data (implicit) and their laws
* `aim'`: other laws of the time towards the waypoints

The result is that the new data meet the laws, too. -/
theorem Ok.withAim (hN : N.Ok) (aim' : (i : ι) → H → St i → Option A × St i → Ar → Meas ℝ ℝ) :
    (N.withAim aim').Ok := ⟨hN.hand, hN.way, hN.act, hN.menu⟩

/-- **If no given chance gets smaller, no `V_h` gets smaller**, whatever the policy of the robot.

* `H`, `A`, `Ar`, `ι`, `St`: the people, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `hS`: the data (implicit), their laws and their signs
* `p`, `hp`: a policy that gives laws on the menus
* `aim'`: other laws of the time towards the waypoints
* `h`: the person
* `hle`: for each waypoint and each action of the robot, the discounted chance is at most the new
  one
* `s`: the situation

The result is the inequality. -/
theorem V_le_withAim (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    (aim' : (i : ι) → H → St i → Option A × St i → Ar → Meas ℝ ℝ) (h : H)
    (hle : ∀ i x y a, Meas.expect (N.aimOf i h x y a) (expFactor N.par.ωH) ≤
      Meas.expect (aim' i h x y a) (expFactor N.par.ωH)) (s : Sit ι St) :
    N.V p h s ≤ (N.withAim aim').V p h s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      rw [V_hand hN p h hμ, V_hand (hN.withAim aim') p h hμ]
      exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' =>
        ih _ (hk ▸ hN.hand s μ hμ s' hs') s' rfl
    | none =>
      cases he : N.base.atEdge s with
      | true =>
        rw [V_edge p h hμ he, V_edge (N := N.withAim aim') p h hμ he]
        exact le_rfl
      | false =>
        cases s with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          rw [V_move hN p h hμ ht, V_move (hN.withAim aim') p h hμ ht]
          refine add_le_add_right (Finset.sum_le_sum fun y hy => ?_) 1
          have hq : 0 ≤ ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
              Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH) :=
            Finset.sum_nonneg fun a _ => mul_nonneg ((hp _ ⟨hμ, he⟩).1 a)
              (Meas.expect_nonneg (hS.aim ix.1 h ix.2 y a) fun d _ => (Real.exp_pos _).le)
          have hw : 0 ≤ (N.base.model ix.1).wayW h y / N.par.p₀ := by
            refine div_nonneg (mul_nonneg ?_ (hS.stateW ix.1 y.2)) hS.unit
            cases ha : y.1 with
            | none => exact zero_le_one
            | some a => exact hS.actW ix.1 h a
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq
              (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle ix.1 ix.2 y a)
                ((hp _ ⟨hμ, he⟩).1 a)) hS.zeta.le) (Real.rpow_nonneg hw _))
            (ih _ (hk ▸ hN.way ix.1 ix.2 up hμ ht h y hy) _ rfl)
            (zero_le_one.trans (one_le_V hN hS hp h _)) ?_
          exact mul_nonneg (Real.rpow_nonneg hw _) (Real.rpow_nonneg (hq.trans
            (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle ix.1 ix.2 y a)
              ((hp _ ⟨hμ, he⟩).1 a))) _)

section Table

variable (N) (within : (i : ι) → H → St i → Option A × St i → Ar → C → Meas ℝ ℝ)

/-- **A plan that is made without seeing the robot's action never gives a greater `V_h` than the
best answer to each action**, in any hierarchy and under any policy of the robot.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the people, their actions, the robot's actions, what a person can
  do in one move, the names of the models, the states of each model (implicit)
* `N`: the data; their own chances of the waypoints are replaced
* `within`: the law of the time towards a waypoint, for each action of the robot and each act of the
  person
* `plan`: what each person does who does not see the action, for each state and each waypoint that
  they aim at
* `answer`: what each person does who sees it, for each action
* `hN`, `hS`: the laws and the signs of the data with the plan
* `p`, `hp`: a policy (implicit) that gives laws on the menus
* `h`, `s`: the person and the situation
* `best`: no act has a greater discounted chance than the answer

The result is the inequality. -/
theorem V_plan_le_answer (plan : (i : ι) → H → St i → Option A × St i → C)
    (answer : (i : ι) → H → St i → Option A × St i → Ar → C)
    (hN : (N.withAim fun i h x y a => within i h x y a (plan i h x y)).Ok)
    (hS : (N.withAim fun i h x y a => within i h x y a (plan i h x y)).Sound)
    {p : Sit ι St → Ar → ℝ}
    (hp : (N.withAim fun i h x y a => within i h x y a (plan i h x y)).Laws p) (h : H)
    (s : Sit ι St) (best : ∀ i x y a c, Meas.expect (within i h x y a c) (expFactor N.par.ωH) ≤
      Meas.expect (within i h x y a (answer i h x y a)) (expFactor N.par.ωH)) :
    (N.withAim fun i h x y a => within i h x y a (plan i h x y)).V p h s ≤
      (N.withAim fun i h x y a => within i h x y a (answer i h x y a)).V p h s :=
  V_le_withAim hN hS hp (fun i h x y a => within i h x y a (answer i h x y a)) h
    (fun i x y a => best i x y a _) s

/-- **The same for the power `I_h`.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the people, their actions, the robot's actions, what a person can
  do in one move, the names of the models, the states of each model (implicit)
* `N`, `within`, `plan`, `answer`, `hN`, `hS`, `p`, `hp`, `h`, `s`, `best`: as in `V_plan_le_answer`

The result is the inequality. -/
theorem I_plan_le_answer (plan : (i : ι) → H → St i → Option A × St i → C)
    (answer : (i : ι) → H → St i → Option A × St i → Ar → C)
    (hN : (N.withAim fun i h x y a => within i h x y a (plan i h x y)).Ok)
    (hS : (N.withAim fun i h x y a => within i h x y a (plan i h x y)).Sound)
    {p : Sit ι St → Ar → ℝ}
    (hp : (N.withAim fun i h x y a => within i h x y a (plan i h x y)).Laws p) (h : H)
    (s : Sit ι St) (best : ∀ i x y a c, Meas.expect (within i h x y a c) (expFactor N.par.ωH) ≤
      Meas.expect (within i h x y a (answer i h x y a)) (expFactor N.par.ωH)) :
    levelI N.par.ζ ((N.withAim fun i h x y a => within i h x y a (plan i h x y)).V p h s) ≤
      levelI N.par.ζ ((N.withAim fun i h x y a => within i h x y a (answer i h x y a)).V p h s) :=
  mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two
    (zero_lt_one.trans_le (one_le_V hN hS hp h s))
    (V_plan_le_answer N within plan answer hN hS hp h s best)) (one_div_pos.2 hS.zeta).le

end Table

end OpenHier

namespace SeenFirst

open HierExample

/-! ### Two doors -/

/-- **Whether the person reaches the waypoint**: they have to be at the door that the robot opens.

* `a`, `c`: the door that the robot opens and the door where the person is

The result is the law of the time: at once, or never. -/
noncomputable def within (a c : Bool) : Meas ℝ ℝ := if a = c then Meas.pure 0 else 0

/-- **One move**: the robot opens the left or the right door. State 1 is behind the doors, state 2
is outside. The person's only waypoint is state 1. What the robot expects of the person is the same
in both versions: each of the two states has the chance 1/2, whatever the robot does.

The result is a model with the states of `HierExample.ways`. -/
noncomputable def moveModel : WayModel ℝ ℝ Unit Unit Bool (Fin 3) :=
  { ways with
    moveLawOf := fun _ _ => (1 / 2 : ℝ) • Meas.pure (0, 1) + (1 / 2 : ℝ) • Meas.pure (0, 2) }

/-- **A coarse model with one move, and a finer one that describes it.**

The result is a hierarchy with the hand-overs of `HierExample.twoLevels`. -/
noncomputable def levels : Hierarchy ℝ ℝ Unit Unit Bool Bool Place :=
  { twoLevels with model := fun _ => moveModel }

/-- **The data for given chances of the waypoint**; every rate and exponent is 1, and so is the
number of goals at each end.

* `aim`: the law of the time towards the waypoint, for each action of the robot

The result is the data. -/
noncomputable def doors (aim : Bool → Meas ℝ ℝ) : OpenHier Unit Unit Bool Bool Place where
  base := levels
  aimOf _ _ _ _ a := aim a
  par := ⟨1, 1, 1, 1, 1, 1, 1⟩
  edgeV _ _ := 1
  edgeVL _ := 1

/-- **The person does not see the action** and plans for one door.

* `c`: this door

The result is the data. -/
noncomputable def unseen (c : Bool) : OpenHier Unit Unit Bool Bool Place :=
  doors fun a => within a c

/-- **The person sees the action** and goes to the door that the robot opens.

The result is the data. -/
noncomputable def seen : OpenHier Unit Unit Bool Bool Place := doors fun a => within a a

/-- the robot chooses at the start of the finer model, and only there.

* `aim`: the given chances
* `s`: the situation

The result is the equivalence. -/
theorem doors_moves (aim : Bool → Meas ℝ ℝ) (s : Sit Bool Place) :
    (doors aim).Moves s ↔ ∃ up, s = (⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up :=
  moves_iff s

/-- **The data meet the laws.**

* `aim`: the given chances

The result is `Ok`. -/
theorem doors_ok (aim : Bool → Meas ℝ ℝ) : (doors aim).Ok where
  hand s μ hμ s' hs' := HierExample.ok.hand s μ hμ s' hs'
  way i x up h ht _ y hy := HierExample.ok.way i x up h ht () y hy
  act i x up h ht a _ m hm := by
    obtain ⟨up', e⟩ := (doors_moves aim (⟨i, x⟩ :: up)).1 ⟨h, ht⟩
    cases e
    have h1 := Finsupp.support_add hm
    have h2 : m.2 = (1 : Fin 3) ∨ m.2 = (2 : Fin 3) := by
      rcases Finset.mem_union.1 h1 with h | h
      · exact Or.inl (congrArg Prod.snd (Finset.mem_singleton.1
          (Finsupp.support_single_subset (Finsupp.support_smul h))))
      · exact Or.inr (congrArg Prod.snd (Finset.mem_singleton.1
          (Finsupp.support_single_subset (Finsupp.support_smul h))))
    show HierExample.rank ((⟨true, m.2⟩ : Σ i, Place i) :: up) <
      HierExample.rank ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up)
    rcases h2 with h2 | h2 <;> rw [h2] <;> simp [HierExample.rank]
  menu s hs he := by
    obtain ⟨up, rfl⟩ := (doors_moves aim s).1 ⟨hs, he⟩
    exact Finset.univ_nonempty

/-- the number of goals at an end is 1.

* `aim`: the given chances
* `p`: the policy
* `e`, `he`: the end
* `up`, `i`: the chain above, and the model

The result is the equation. -/
theorem doors_V_end (aim : Bool → Meas ℝ ℝ) (p : Sit Bool Place → Bool → ℝ) {e : Fin 3}
    (he : e ≠ 0) (up : Sit Bool Place) :
    ∀ i, (doors aim).V p () ((⟨i, e⟩ : Σ i, Place i) :: up) = 1 := by
  induction up with
  | nil => exact fun i => OpenHier.V_edge (N := doors aim) p () (hand_last i he) (edge_end i he [])
  | cons j up ih =>
    intro i
    rw [OpenHier.V_hand (doors_ok aim) p () (s := (⟨i, e⟩ : Σ i, Place i) :: j :: up)
      (μ := Meas.pure ((⟨false, e⟩ : Σ i, Place i) :: up)) (hand_end i he j up), Meas.expect_pure]
    exact ih false

/-- **The count at the start is 1 plus the chance of the waypoint**, which is the mean over the
robot's action.

* `aim`: the given chances
* `p`: the policy
* `up`: the chain above

The result is the equation. -/
theorem doors_V_start (aim : Bool → Meas ℝ ℝ) (p : Sit Bool Place → Bool → ℝ)
    (up : Sit Bool Place) :
    (doors aim).V p () ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) =
      1 + ∑ a, p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) a *
        Meas.expect (aim a) (expFactor 1) := by
  refine (OpenHier.V_move (doors_ok aim) p () (ix := ⟨true, (0 : Fin 3)⟩) (up := up)
    (hand_start up) rfl).trans ?_
  have e : ((doors aim).base.model true).ways () (0 : Fin 3) = {(none, (1 : Fin 3))} := rfl
  have m : ((doors aim).base.model true).robotMenu (0 : Fin 3) = Finset.univ := rfl
  have w : ((doors aim).base.model true).wayW () ((none : Option Unit), (1 : Fin 3)) /
      (doors aim).par.p₀ = 1 := by
    show (1 : ℝ) * 1 / 1 = 1
    norm_num
  rw [e, m, Finset.sum_singleton, w, doors_V_end aim p (by decide) up true, mul_one]
  show 1 + termReal 1 1 _ = _
  rw [termReal, Real.one_rpow, one_mul, Real.rpow_one]
  rfl

/-- **The note's rule gives each door the chance 1/2**, whatever the given chances of the waypoint
are, since the two actions have the same consequences for the robot's score.

* `aim`: the given chances
* `p`: a policy

The result is the equivalence: the policies that fit are those with 1/2 for each door at the start
of the finer model. -/
theorem doors_consistent_iff (aim : Bool → Meas ℝ ℝ) (p : Sit Bool Place → Bool → ℝ) :
    (doors aim).Consistent p ↔
      ∀ up a, p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) a = 1 / 2 := by
  have key : ∀ (up : Sit Bool Place) (a : Bool), ((doors aim).under p).metricPi (doors aim).par
      (fun h s => (doors aim).edgeV h (flat s)) (fun s => (doors aim).edgeVL (flat s))
      (lift ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up)) a = 1 / 2 := fun up a => by
    have hQ : (doors aim).Q p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) a =
        (doors aim).Q p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) true := by
      rw [OpenHier.Q_eq (doors_ok aim), OpenHier.Q_eq (doors_ok aim)]
      rfl
    have hQ' : ∀ b, (doors aim).Q p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) b =
        (doors aim).Q p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) true := fun b => by
      rw [OpenHier.Q_eq (doors_ok aim), OpenHier.Q_eq (doors_ok aim)]
      rfl
    show softRule Finset.univ 1 ((doors aim).Q p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up)) a = _
    rw [softRule, ite_eq_left (Finset.mem_univ a), Fintype.sum_bool, hQ, hQ' false]
    have := Real.rpow_pos_of_pos two_pos
      (1 * (doors aim).Q p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) true)
    field_simp
    norm_num
  refine ⟨fun h up a => ?_, fun h s hs a => ?_⟩
  · rw [h _ ((doors_moves aim _).2 ⟨up, rfl⟩) a, key]
  · obtain ⟨up, rfl⟩ := (doors_moves aim s).1 hs
    rw [key, h]

/-- a waypoint that is reached at once has the discounted chance 1.

* `a`: the action

The result is the equation. -/
theorem within_same (a : Bool) : Meas.expect (within a a) (expFactor 1) = 1 := by
  rw [within, ite_eq_left rfl, Meas.expect_pure, expFactor, mul_zero, neg_zero, Real.exp_zero]

/-- the chances of a person who planned for one door add up to 1 over the two actions.

* `c`: this door

The result is the equation. -/
theorem within_sum (c : Bool) : ∑ a, 1 / 2 * Meas.expect (within a c) (expFactor 1) = 1 / 2 := by
  have h : ∀ a c, a ≠ c → Meas.expect (within a c) (expFactor 1) = 0 := fun a c hac => by
    rw [within, ite_eq_right hac]; exact Meas.expect_zero _
  rw [Fintype.sum_bool]
  cases c
  · rw [within_same, h true false (by decide)]; norm_num
  · rw [within_same, h false true (by decide)]; norm_num

/-- **People who see the robot's action first have more power, on a hierarchy**: only the given
chances of the waypoint differ between the two versions.

* `c`: the door for which a person plans who does not see the action
* `p`: a policy
* `up`: the chain above

The result: the note's rule has the same policies in both versions; under each of them `I_h` at the
start of the finer model is `log₂ (3/2)` for a person who does not see the action and 1 for a person
who sees it; and the first is smaller. -/
theorem seen_first (c : Bool) (p : Sit Bool Place → Bool → ℝ) (up : Sit Bool Place) :
    ((unseen c).Consistent p ↔ seen.Consistent p) ∧
      (seen.Consistent p →
        levelI (unseen c).par.ζ ((unseen c).V p () ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up)) =
          Real.logb 2 (3 / 2) ∧
        levelI seen.par.ζ (seen.V p () ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up)) = 1) ∧
      Real.logb 2 (3 / 2) < 1 := by
  refine ⟨(doors_consistent_iff _ p).trans (doors_consistent_iff _ p).symm, fun h => ?_, ?_⟩
  · have hp := (doors_consistent_iff _ p).1 h
    constructor
    · show 1 / (1 : ℝ) * Real.logb 2 _ = _
      rw [unseen, doors_V_start, Finset.sum_congr rfl fun a _ => by rw [hp up a], within_sum]
      norm_num
    · show 1 / (1 : ℝ) * Real.logb 2 _ = _
      rw [seen, doors_V_start, Finset.sum_congr rfl fun a _ => by rw [hp up a, within_same]]
      norm_num
  · rw [Real.logb_lt_iff_lt_rpow one_lt_two (by norm_num)]
    norm_num

end SeenFirst

end SafeAgents
