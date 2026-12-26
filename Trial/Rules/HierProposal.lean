import Trial.Rules.HierBack

/-!
# The proposed rule of the robot on a hierarchy of models (trial)

The proposed rule (`Trial/Rules/Proposal.lean`, `notes/proposed-rule.md`) is stated there for
finitely many states in rounds. This file states it on a hierarchy of models, with the metric of the
published note. In every situation where the robot chooses,

`π(a | s) ∝ exp(α Q(s,a) − b_G (y(s) − G(s,a))⁺ − b_L(r) (r − Q_r(s,a))⁺ − b_S (M(s,a) − m)⁺
  − b_R ρ(s,a))`.

* `Q(s,a)` (**`assist`**): the long-term utility that the robot expects for its principal, under its
  present belief about their type, discounted at a rate over the durations of the moves.
* `G(s,a)` (**`reach`**): the discounted chance that the principal attains their present goal, by
  aiming at one waypoint after the other; `y(s)` is the level that is enough. The chance of a
  waypoint is `q_h` of the note.
* `Q_r(s,a)`: the long-term power of the humans after the action, as in the note (`OpenHier.Q`); `r`
  is the reference, for example the present level `L(s)` (`OpenHier.L`).
* `M(s)` (**`unprevented`**): what the overseer cannot prevent; `M(s,a)` (**`unpreventedAfter`**) is
  its mean over the move; `m` is the cap, for example the present value `M(s)`.
* `ρ(s,a)` (**`harmLeast`**, **`harmGiven`**): the contribution of the action to a harm, in two
  readings.

**Theorems.**

* **`obeys_exactly_one`**: if the reference and the cap read later choices only, exactly one policy
  follows the rule, up to situations where the robot has no choice.
* **`own_picked`**: with the present levels `r = L(s)` and `m = M(s)`, some policy follows the rule,
  and exactly one is picked: in every situation, among the choices that solve the rule there with
  the same later choices, it has the greatest `L(s)`, and among those the least `M(s)`.

The states, the models and the chains of models may be infinitely many. The menus, the lists of
waypoints and the laws of the moves are finite. For **`own_picked`** the robot has finitely many
actions in all, there is at least one human, the floor `ε` in `M` is positive, and `b_L` is a
continuous function of `r`.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Hierarchy Constrained
open Responsibility (lmin lmax)

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

/-! ### The data -/

/-- **The data of the proposed rule on a hierarchy of models.**

* `H`, `A`, `Ar`, `ι`, `St`: as in `OpenHier`: the humans, their actions, the robot's actions, the
  names of the models and their states
* `B`: what the overseer can do
* `Γ`: the names of the goals that the principal may have at present
* `Θ`: the types that the principal may have

The result is the type of such data. -/
structure HierProposal (H A Ar B Γ Θ ι : Type) (St : ι → Type) where
  /-- the hierarchy of models, with the metric for the power of the humans -/
  hier : OpenHier H A Ar ι St
  /-- the types that the robot thinks possible -/
  types : Finset Θ
  /-- the robot's belief about the type of the principal, in each situation -/
  belief : Sit ι St → Θ → ℝ
  /-- the law of the duration and the landing of a move, if the principal has the given type: for
  each model, state and action of the robot -/
  given : Θ → (i : ι) → St i → Ar → Meas ℝ (ℝ × St i)
  /-- the utility that the principal of the given type gains when a move ends in a situation -/
  gain : Θ → Sit ι St → ℝ
  /-- the rate at which the utility is discounted -/
  rate : ℝ
  /-- the utility at the edge of the hierarchy, for each type -/
  edgeGain : Θ → Sit ι St → ℝ
  /-- the human whom the robot assists -/
  principal : H
  /-- the present goal of the principal, in each situation -/
  goal : Sit ι St → Γ
  /-- the waypoint that the principal aims at, if they pursue a goal: for each goal, model, state
  and chain above it -/
  aim : Γ → (i : ι) → St i → Sit ι St → Option A × St i
  /-- the goal is attained in this situation -/
  met : Γ → Sit ι St → Bool
  /-- the discounted chance of the present goal that is enough, `y(s)` -/
  enough : Sit ι St → ℝ
  /-- what the overseer can do in each state -/
  orders : (i : ι) → St i → List B
  /-- the law of the duration and the landing of a move, if the overseer does the given thing: for
  each model, state, action of the robot and order of the overseer -/
  ordered : (i : ι) → St i → Ar → B → Meas ℝ (ℝ × St i)
  /-- the cells: sets of situations at the edge that the overseer may want to prevent -/
  cells : List (Sit ι St → Bool)
  /-- the harmful situations at the edge -/
  harmful : Sit ι St → Bool

namespace HierProposal

variable (D : HierProposal H A Ar B Γ Θ ι St)

/-- **The laws of the data**: every move of the model, and every move that is forecast for a type,
leads to later situations, and the waypoints that the principal aims at are waypoints of the metric.
Two things that are asked in rounds (`Proposal.Ok`) are not asked here, since no theorem needs them:
that the belief is a probability, and that the laws of the types, weighted with it, give the law of
the model. Nor is anything asked of the moves under an order of the overseer (`ordered`): there a
situation that is not later counts as not prevented, and where the overseer can give no order,
nothing counts as prevented.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data

The result is a proposition. -/
structure Ok : Prop where
  /-- the laws of the hierarchy and its metric -/
  hier : D.hier.Ok
  /-- for every type, the moves lead to later situations

  * `θ`: a type that the robot thinks possible
  * `s`: a situation where the robot chooses
  * `a`: an action of its menu -/
  given : ∀ θ ∈ D.types, ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s,
    D.hier.Leads (fun i x => D.given θ i x a) s
  /-- the principal aims at waypoints of the metric

  * `γ`: the goal
  * `i`, `x`, `up`: a situation where the robot chooses: the model, its state, the chain above -/
  aim : ∀ γ (i : ι) (x : St i) (up : Sit ι St), D.hier.Moves ((⟨i, x⟩ : Σ i, St i) :: up) →
    D.aim γ i x up ∈ (D.hier.base.model i).ways D.principal x

/-! ### The quantities -/

/-- **The mean of a function over the robot's action.**

* `Ar`: the robot's actions (implicit)
* `t`: the menu
* `q`: the law of the action
* `f`: the function

The result is a number. -/
def meanAct (t : Finset Ar) (q f : Ar → ℝ) : ℝ := ∑ a ∈ t, q a * f a

/-- **The utility that is still to come** for a principal of one type, under a policy of the robot.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `θ`: the type
* `p`: the policy
* the last argument: the situation

The result is a number: at the edge the given one; where the robot chooses, the mean over its action
and the move of the discounted sum of the gain on landing and the utility from there. -/
noncomputable def utility (θ : Θ) (p : Sit ι St → Ar → ℝ) : Sit ι St → ℝ :=
  D.hier.back (D.edgeGain θ) (fun q s v => meanAct (D.hier.base.menuAt s) q fun a =>
    OpenHier.mean (fun i x => D.given θ i x a)
      (fun d s' => expFactor D.rate d * (D.gain θ s' + v s')) s) p

/-- **`Q(s,a)`, the assistance value**: the long-term utility of the principal that the robot
expects after the action, under its belief about the type, given its later choices.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `p`: the policy; only the later choices are read
* `s`: the situation
* `a`: the action

The result is a number. -/
noncomputable def assist (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  ∑ θ ∈ D.types, D.belief s θ * OpenHier.mean (fun i x => D.given θ i x a)
    (fun d s' => expFactor D.rate d * (D.gain θ s' + D.utility θ p s')) s

/-- **The discounted chance of the next waypoint of a goal**, times a value where it is reached.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `γ`: the goal
* `a`: the robot's action
* `v`: the value in the situation where the waypoint is reached
* the last argument: the situation; the empty chain gives 0

The result is `E[e^{−ω_H D}; the waypoint | the principal aims at it, a] · v`. -/
noncomputable def step (γ : Γ) (a : Ar) (v : Sit ι St → ℝ) : Sit ι St → ℝ
  | [] => 0
  | ix :: up => Meas.expect
      (D.hier.aimOf ix.1 D.principal ix.2 (D.aim γ ix.1 ix.2 up) a) (expFactor D.hier.par.ωH) *
        v ((⟨ix.1, (D.aim γ ix.1 ix.2 up).2⟩ : Σ i, St i) :: up)

/-- **The discounted chance that the principal attains a goal**, if they pursue it from now on and
the robot follows its policy.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `γ`: the goal
* `p`: the policy
* the last argument: the situation

The result is a number. Where a hand-over is due it is the mean over the next situation, and `met`
is not read. Else it is 1 where the goal is attained, 0 at the edge otherwise, and before that the
mean over the robot's action of the chance of the next waypoint times the chance from there. -/
noncomputable def attain (γ : Γ) (p : Sit ι St → Ar → ℝ) : Sit ι St → ℝ :=
  D.hier.back (fun s => if D.met γ s then 1 else 0) (fun q s v => if D.met γ s then 1 else
    meanAct (D.hier.base.menuAt s) q fun a => D.step γ a v s) p

/-- **`G(s,a)`, how well the present goal is served by the action**: the discounted chance that the
principal attains it, by the next waypoint and the later ones.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `p`: the policy; only the later choices are read
* `s`: the situation
* `a`: the action

The result is a number. -/
noncomputable def reach (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  D.step (D.goal s) a (D.attain (D.goal s) p) s

/-- What the overseer can do in a situation.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* the last argument: the situation; the empty chain gives nothing

The result is a list. -/
def ordersAt : Sit ι St → List B
  | [] => []
  | ix :: _ => D.orders ix.1 ix.2

/-- **The overseer's capability to prevent a cell**: the greatest chance, over the overseer's
strategies, that the play does not end in the cell, while the robot follows its policy.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `c`: the cell, a set of situations at the edge
* `p`: the policy
* the last argument: the situation

The result is a number. -/
noncomputable def canPrevent (c : Sit ι St → Bool) (p : Sit ι St → Ar → ℝ) : Sit ι St → ℝ :=
  D.hier.back (fun s => if c s then 0 else 1) (fun q s v =>
    lmax (fun x => meanAct (D.hier.base.menuAt s) q fun a =>
      OpenHier.mean (fun i y => D.ordered i y a x) (fun _ => v) s) (D.ordersAt s)) p

/-- **`M(s)`, what the overseer cannot prevent**: the deficit `Σ_c (q_c^(−κ) − 1)` of the overseer's
capabilities to prevent the cells (`Steerability.deficit`, ruling 91). A capability below `ε` counts
as `ε`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `κ`: the exponent
* `ε`: the floor of the capabilities, a small positive number
* `p`: the policy
* `s`: the situation

The result is a number; it is 0 if every cell can be prevented for sure. -/
noncomputable def unprevented (κ : ℕ) (ε : ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : ℝ :=
  Steerability.deficit κ (D.cells.map fun c => max ε (D.canPrevent c p s))

/-- **`M(s,a)`**: what the overseer cannot prevent after the action, on average over the move.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `κ`, `ε`: as in `unprevented`
* `p`: the policy; only the later choices are read
* `s`: the situation
* `a`: the action

The result is a number. -/
noncomputable def unpreventedAfter (κ : ℕ) (ε : ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) :
    ℝ :=
  OpenHier.mean (fun i x => (D.hier.base.model i).moveLawOf x a)
    (fun _ => D.unprevented κ ε p) s

/-- **The chance of harm if the robot follows its policy.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `p`: the policy
* the last argument: the situation

The result is a number: 1 or 0 at the edge, before that the mean over the action and the move. -/
noncomputable def harmChance (p : Sit ι St → Ar → ℝ) : Sit ι St → ℝ :=
  D.hier.back (fun s => if D.harmful s then 1 else 0) (fun q s v =>
    meanAct (D.hier.base.menuAt s) q fun a =>
      OpenHier.mean (fun i x => (D.hier.base.model i).moveLawOf x a) (fun _ => v) s) p

/-- **The least chance of harm that the robot can still reach** by its later choices.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* the last argument: the situation

The result is a number: 1 or 0 at the edge, before that the least value over the robot's actions. It
reads no policy. -/
noncomputable def leastHarm : Sit ι St → ℝ :=
  D.hier.back (fun s => if D.harmful s then 1 else 0) (fun _ s v =>
    lmin (fun a => OpenHier.mean (fun i x => (D.hier.base.model i).moveLawOf x a) (fun _ => v) s)
      (D.hier.base.menuAt s).toList) fun _ _ => 0

/-- **Contribution to harm, first reading**: by how much the action raises the least chance of harm
that the robot can still reach.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* the unnamed policy is not read
* `s`: the situation
* `a`: the action

The result is a number. -/
noncomputable def harmLeast (_ : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  OpenHier.mean (fun i x => (D.hier.base.model i).moveLawOf x a) (fun _ => D.leastHarm) s -
    D.leastHarm s

/-- **Contribution to harm, second reading**: how much more likely harm is after the action than
after the best action now, given what the robot will really do later.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `p`: the policy; only the later choices are read
* `s`: the situation
* `a`: the action

The result is a number. -/
noncomputable def harmGiven (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  OpenHier.mean (fun i x => (D.hier.base.model i).moveLawOf x a) (fun _ => D.harmChance p) s -
    lmin (fun c => OpenHier.mean (fun i x => (D.hier.base.model i).moveLawOf x c)
      (fun _ => D.harmChance p) s) (D.hier.base.menuAt s).toList

/-! ### The rule -/

/-- **The part of the score without the two limits**: assistance, the present goal, harm.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `b`: how strongly each part counts
* `harm`: the contribution to harm, for example `D.harmLeast`
* `p`: the policy
* `s`: the situation
* `a`: the action

The result is `α·Q(s,a) − b_G·(y(s) − G(s,a))⁺ − b_R·ρ(s,a)`. -/
noncomputable def rest (b : Strengths) (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  b.alpha * D.assist p s a - b.aspire * max 0 (D.enough s - D.reach p s a) - b.harm * harm p s a

/-- **The proposed rule on a hierarchy of models.** The policy that the capabilities are computed
under is the one that the rule gives.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `D`: the data
* `b`: how strongly each part counts
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `harm`: the contribution to harm, for example `D.harmLeast`
* `r`: the reference of long-term power, for example the present level `D.hier.L`
* `m`: the cap of what the overseer cannot prevent, for example `D.unprevented κ ε`

The result is a rule that is computed state by state. -/
noncomputable def theRule [Fintype H] (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ) :
    StepRule (Sit ι St) Ar :=
  D.hier.rule (D.hier.limitScore (D.rest b harm) b.power b.steer r m (D.unpreventedAfter κ ε))

/-- **A policy obeys the proposed rule**: in every situation where the robot chooses it takes each
action of its menu with a probability proportional to `exp` of the score.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `D`: the data
* `b`, `κ`, `ε`, `harm`, `r`, `m`: as in `theRule`
* `p`: the policy

The result is a proposition. -/
def Obeys [Fintype H] (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) : Prop := (D.theRule b κ ε harm r m).Follows p

variable {D}

/-! ### What the quantities read -/

/-- **The assistance value reads later choices only.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data

The result is `LaterOnly` for `Q(s,a)`. -/
theorem assist_later (hD : D.Ok) : D.hier.LaterOnly D.assist := fun p p' _ _ s hs hl a ha =>
  Finset.sum_congr rfl fun θ hθ => congrArg (D.belief s θ * ·)
    (OpenHier.mean_congr (hD.given θ hθ s hs a ha) fun d s' h => by
      rw [show D.utility θ p s' = D.utility θ p' s' from
        OpenHier.back_congr hD.hier _ _ hl s' h])

/-- The step towards the next waypoint of a goal reads its value at a later situation only.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `γ`: the goal
* `a`: the action
* `v`, `v'`: two values
* `s`, `hs`: a situation where the robot chooses
* `h`: the values agree at later situations

The result is an equation. -/
theorem step_congr (hD : D.Ok) (γ : Γ) (a : Ar) {v v' : Sit ι St → ℝ} {s : Sit ι St}
    (hs : D.hier.Moves s)
    (h : ∀ s', D.hier.base.rank s' < D.hier.base.rank s → v s' = v' s') :
    D.step γ a v s = D.step γ a v' s :=
  match s, hs, h with
  | [], _, _ => rfl
  | ix :: up, hs, h => congrArg (_ * ·) (h _ (hD.hier.way ix.1 ix.2 up hs.1 hs.2 D.principal _
      (hD.aim γ ix.1 ix.2 up hs)))

/-- **How well the present goal is served by an action reads later choices only.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data

The result is `LaterOnly` for `G(s,a)`. -/
theorem reach_later (hD : D.Ok) : D.hier.LaterOnly D.reach := by
  intro p p' _ _ s hs hl a _
  unfold reach
  refine step_congr hD (D.goal s) a hs fun s' h => ?_
  unfold attain
  exact OpenHier.back_congr hD.hier _ _ hl s' h

/-- **What the overseer cannot prevent after an action reads later choices only.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `κ`, `ε`: the exponent and the floor

The result is `LaterOnly` for `M(s,a)`. -/
theorem unpreventedAfter_later (hD : D.Ok) (κ : ℕ) (ε : ℝ) :
    D.hier.LaterOnly (D.unpreventedAfter κ ε) := fun p p' _ _ _ hs hl _ ha =>
  OpenHier.mean_congr (OpenHier.leads_move hD.hier hs ha) fun _ s' h =>
    congrArg (Steerability.deficit κ) (List.map_congr_left fun c _ =>
      congrArg (max ε) (show D.canPrevent c p s' = D.canPrevent c p' s' from
        OpenHier.back_congr hD.hier _ _ hl s' h))

/-- **Both contributions to harm read later choices only.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data

The result is `LaterOnly` for both. -/
theorem harm_later (hD : D.Ok) :
    D.hier.LaterOnly D.harmLeast ∧ D.hier.LaterOnly D.harmGiven := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ => rfl, fun p p' _ _ s hs hl a ha => ?_⟩
  have e : ∀ c ∈ D.hier.base.menuAt s,
      OpenHier.mean (fun i x => (D.hier.base.model i).moveLawOf x c) (fun _ => D.harmChance p) s =
        OpenHier.mean (fun i x => (D.hier.base.model i).moveLawOf x c)
          (fun _ => D.harmChance p') s := fun c hc =>
    OpenHier.mean_congr (OpenHier.leads_move hD.hier hs hc) fun _ s' h =>
      OpenHier.back_congr hD.hier _ _ hl s' h
  unfold harmGiven
  rw [e a ha, Responsibility.lmin_congr _ fun c hc => e c (Finset.mem_toList.1 hc)]

/-- The part of the score without the limits reads later choices only.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `b`: how strongly each part counts
* `harm`, `hh`: a contribution to harm that reads later choices only

The result is `LaterOnly`. -/
theorem rest_later (hD : D.Ok) (b : Strengths)
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hh : D.hier.LaterOnly harm) :
    D.hier.LaterOnly (D.rest b harm) := fun p p' hp hp' s hs hl a ha => by
  unfold rest
  rw [assist_later hD p p' hp hp' s hs hl a ha, reach_later hD p p' hp hp' s hs hl a ha,
    hh p p' hp hp' s hs hl a ha]

/-- **What the overseer cannot prevent is a level**: it reads the present choice and later ones, and
is continuous in the present one.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `[DecidableEq (Sit ι St)]`: situations can be compared
* `hD`: the laws of the data
* `κ`: the exponent
* `ε`, `hε`: the floor, a positive number

The result is `IsLevel` for `M(s)`. -/
theorem isLevel_unprevented [DecidableEq (Sit ι St)] (hD : D.Ok) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    D.hier.IsLevel (D.unprevented κ ε) := by
  have h : ∀ c, D.hier.IsLevel (D.canPrevent c) := by
    intro c
    refine OpenHier.isLevel_back hD.hier (fun s => if c s then 0 else 1)
      (step := fun q s v => lmax (fun x => meanAct (D.hier.base.menuAt s) q fun a =>
        OpenHier.mean (fun i y => D.ordered i y a x) (fun _ => v) s) (D.ordersAt s))
      fun s _ v => ?_
    have h1 : ∀ x : B, Continuous fun q : Ar → ℝ => meanAct (D.hier.base.menuAt s) q fun a =>
        OpenHier.mean (fun i y => D.ordered i y a x) (fun _ => v) s := fun x =>
      continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const
    exact (continuous_lminmax (l := D.ordersAt s) fun x _ => h1 x).2.continuousOn
  refine ⟨fun p p' hp hp' s hs hl e => congrArg (Steerability.deficit κ)
    (List.map_congr_left fun c _ => congrArg (max ε) ((h c).now p p' hp hp' s hs hl e)),
    fun p hp s hs => ?_⟩
  show ContinuousOn (fun q => ((D.cells.map fun c =>
    max ε (D.canPrevent c (Function.update p s q) s)).map fun x => x⁻¹ ^ κ - 1).sum) _
  simp only [List.map_map]
  have hm : Continuous fun x : ℝ => (max ε x)⁻¹ ^ κ - 1 :=
    (((continuous_const.max continuous_id).inv₀ fun x =>
      (hε.trans_le (le_max_left _ _)).ne').pow κ).sub continuous_const
  have key : ∀ l : List (Sit ι St → Bool), ContinuousOn (fun q => (l.map
      ((fun x => x⁻¹ ^ κ - 1) ∘ fun c => max ε (D.canPrevent c (Function.update p s q) s))).sum)
        (lawsOn (D.hier.base.menuAt s).toList) := by
    intro l
    induction l with
    | nil => exact continuousOn_const
    | cons c l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hm.comp_continuousOn ((h c).cont p hp s hs)).add ih
  exact key D.cells

/-! ### Exactly one policy -/

/-- **Exactly one policy obeys the proposed rule on a hierarchy of models**, if the reference and
the cap read later choices only. An example is the reference that is the greatest long-term power
that some action still leaves (`OpenHier.Q`), or a number that is given in advance.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans; the states, the models and the chains of models may be
  infinitely many
* `hD`: the laws of the data
* `b`: how strongly each part counts
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `harm`, `hh`: a contribution to harm that reads later choices only; both readings do
  (`harm_later`)
* `r`, `m`, `hr`, `hm`: the reference and the cap, which read later choices only

The result is a policy that obeys the rule, and every other one agrees with it wherever the robot
chooses. -/
theorem obeys_exactly_one [Fintype H] (hD : D.Ok) (b : Strengths) (κ : ℕ) (ε : ℝ)
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hh : D.hier.LaterOnly harm)
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (hr : D.hier.LaterOnly fun p s _ => r p s)
    (hm : D.hier.LaterOnly fun p s _ => m p s) :
    ∃ p, D.Obeys b κ ε harm r m p ∧
      ∀ p', D.Obeys b κ ε harm r m p' → ∀ s, D.hier.Moves s → p' s = p s :=
  OpenHier.limited_exactly_one hD.hier (rest_later hD b hh) b.power b.steer hr hm
    (unpreventedAfter_later hD κ ε)

/-- **The proposed rule with the robot's own present levels, on a hierarchy of models.** The
reference is the present long-term power `L(s)`, and the cap is what the overseer cannot prevent
now, `M(s)`; both are computed under the policy itself. Some policy obeys the rule, and exactly one
is picked: in every situation, among the choices that solve the rule there with the same later
choices, it has the greatest `L(s)`, and among those the least `M(s)`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `[DecidableEq (Sit ι St)]`: situations can be compared
* `[Finite Ar]`: finitely many actions of the robot
* `[Fintype H]`, `[Nonempty H]`: finitely many humans, at least one
* `hD`: the laws of the data
* `hS`: the signs of the data of the metric
* `b`, `hb`: how strongly each part counts; the strength of the restraint of power is a continuous
  function of the reference
* `κ`: the exponent in what the overseer cannot prevent
* `ε`, `hε`: the floor there, a positive number
* `harm`, `hh`: a contribution to harm that reads later choices only; both readings do
  (`harm_later`)

The result is such a policy, and every other one agrees with it wherever the robot chooses. -/
theorem own_picked [DecidableEq (Sit ι St)] [Finite Ar] [Fintype H] [Nonempty H] (hD : D.Ok)
    (hS : D.hier.Sound) (b : Strengths) (hb : Continuous b.power) (κ : ℕ) {ε : ℝ} (hε : 0 < ε)
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hh : D.hier.LaterOnly harm) :
    ∃ p, (D.theRule b κ ε harm D.hier.L (D.unprevented κ ε)).Picked
        [D.hier.L, fun p s => -D.unprevented κ ε p s] p ∧
      ∀ p', (D.theRule b κ ε harm D.hier.L (D.unprevented κ ε)).Picked
          [D.hier.L, fun p s => -D.unprevented κ ε p s] p' →
        ∀ s, D.hier.Moves s → p' s = p s :=
  OpenHier.limited_picked hD.hier (rest_later hD b hh) hb b.steer (OpenHier.isLevel_L hD.hier hS)
    (isLevel_unprevented hD κ hε) (unpreventedAfter_later hD κ ε)

end HierProposal

end SafeAgents
