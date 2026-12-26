import Trial.GoalFree.ProspectsRounds
import Trial.Power.RandMetricIff

/-!
# Trial: the outlook of a player in a hierarchy of models

The published note reads the power of a player in a hierarchy of models with random waits, with
hand-overs from one model to another, and with an edge at which the coarsest model stops. This file
reads the same data as a prospect, without a goal:

* `WayModel.aims`: what a player can aim at in one move: to stop at once, or one of the waypoints.
  Under the plan "aim at `y`" the waypoint `y` comes at a random time with the law that the model
  gives for this aim. If the move ends elsewhere, nothing comes of the plan.
* `Hierarchy.outlook`: the prospect of the player `h` at a situation. A plan is an aim for the next
  move together with a plan for what follows. A hand-over is a lot whose result the player sees. At
  the edge a prospect is given.
* **`prospectValue_outlook`**: its count is the count `V_h` of the published note, for every
  exponent `ζ > 0` and every rate `r ≥ 0`, if the counts at the edge are those of the given
  prospects.

What else may happen under an aim does not matter for the metrics that meet the axioms: they read
only the best chances (`prospectAxioms_iff`), and the note takes the best chance of a waypoint to be
the one under the aim at it.

**Status**: definitions, for review; theorems proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory GoalFree
open scoped ENNReal

variable {H A Ar : Type}

/-! ### One move -/

/-- **The discounted chance is the mean of the discount.**

* `r`: the rate
* `μ`: the law of a time

The result is the equation between the two integrals. -/
theorem laplace_eq_meanDisc (r : ℝ) (μ : Measure ℝ) : laplace r μ = (meanDisc r μ).toReal := by
  have hm : Measurable fun t : ℝ => Real.exp (-(r * t)) := by fun_prop
  exact integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le) hm.aestronglyMeasurable

open Classical in
/-- **What a player can aim at in one move** (for review): to stop at once, or one of the waypoints.

* `H`, `A`, `Ar`: the players, the players' actions and the robot's actions (implicit)
* `X`: the states of the model (implicit)
* `M`: the model
* `p₀`: the yardstick, the weight of volume 1
* `h`: the player
* `x`: the state

The result is a prospect. Its outcomes are "stop" (`none`), with the volume 1, and the waypoints
`y`, with the volumes `Ψ_h(y)/p₀`; its plans are the same: under the plan `y` the outcome `y` comes
with the law of the time that the model gives for the aim `y`, and otherwise nothing comes. -/
noncomputable def WayModel.aims {X : Type} (M : WayModel ℝ RandTime H A Ar X) (p₀ : ℝ) (h : H)
    (x : X) : Prospect where
  Out := Option {y // y ∈ M.ways h x}
  Opt := Option {y // y ∈ M.ways h x}
  law := fun a o => if a = o then o.elim (Measure.dirac 0) fun y => mixLaw (M.aimLaw h x y.1) else 0
  vol := fun o => o.elim 1 fun y => M.wayW h y.1 / p₀

section Move

variable {X : Type} {M : WayModel ℝ RandTime H A Ar X} {p₀ : ℝ}

/-- the law of the outcome that is aimed at.

* `H`, `A`, `Ar`, `X`: the players, the players' actions, the robot's actions, the states of the
  model (implicit)
* `M`, `p₀`: the model and the yardstick
* `h`, `x`: the player and the state
* `o`: the outcome

The result is the equation. -/
theorem WayModel.aims_law_self (M : WayModel ℝ RandTime H A Ar X) (p₀ : ℝ) (h : H) (x : X)
    (o : Option {y // y ∈ M.ways h x}) : (M.aims p₀ h x).law o o =
      o.elim (Measure.dirac 0) fun y => mixLaw (M.aimLaw h x y.1) := by
  classical
  exact ite_eq_left rfl

/-- an outcome that is not aimed at does not come.

* `H`, `A`, `Ar`, `X`: the players, the players' actions, the robot's actions, the states of the
  model (implicit)
* `hne`: `a ≠ o`
* `M`, `p₀`: the model and the yardstick
* `h`, `x`: the player and the state
* `a`, `o`: the aim and the outcome (implicit), with `hne`: they differ

The result is the equation. -/
theorem WayModel.aims_law_ne (M : WayModel ℝ RandTime H A Ar X) (p₀ : ℝ) (h : H) (x : X)
    {a o : Option {y // y ∈ M.ways h x}} (hne : a ≠ o) : (M.aims p₀ h x).law a o = 0 := by
  classical
  exact ite_eq_right hne

/-- the prospect of one move meets the laws.

* `H`, `A`, `Ar`, `X`: the players, the players' actions, the robot's actions, the states of the
  model (implicit)
* `hM`, `hp`: `M.Sound`; `0 < p₀`
* `M`, `p₀`: the model and the yardstick (implicit), with `hM`: its data are sound, and `hp`: the
  yardstick is positive
* `h`, `x`: the player and the state

The result is the property. -/
theorem WayModel.Sound.ok_aims (hM : M.Sound) (hp : 0 < p₀) (h : H) (x : X) :
    (M.aims p₀ h x).Ok := by
  classical
  have hl : ∀ o : Option {y // y ∈ M.ways h x}, IsTimeLaw ((M.aims p₀ h x).law o o) := fun o => by
    rw [WayModel.aims_law_self]
    cases o with
    | none => exact isTimeLaw_dirac le_rfl
    | some y => exact isTimeLaw_mixLaw (hM.aim_sub h x y.1)
  refine ⟨fun (a : Option {y // y ∈ M.ways h x}) => ?_,
    fun (a o : Option {y // y ∈ M.ways h x}) => ?_, fun (o : Option {y // y ∈ M.ways h x}) => ?_,
    ⟨(none : Option {y // y ∈ M.ways h x}), (none : Option {y // y ∈ M.ways h x}), ?_⟩⟩
  · change ∑ o : Option {y // y ∈ M.ways h x}, (M.aims p₀ h x).law a o Set.univ ≤ 1
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) fun o _ ho => by
      rw [WayModel.aims_law_ne M p₀ h x ho.symm]; rfl]
    exact (hl a).le_one
  · by_cases e : a = o
    · rw [e]
      exact (hl o).nonneg
    · rw [WayModel.aims_law_ne M p₀ h x e]
      rfl
  · cases o with
    | none => exact one_pos
    | some y =>
      refine div_pos (mul_pos ?_ (hM.stateW_pos _)) hp
      cases y.1.1 with
      | none => exact one_pos
      | some a => exact hM.actW_pos h a
  · rw [WayModel.aims_law_self]
    intro h0
    have e : (Measure.dirac (0 : ℝ)) Set.univ = 0 := by
      have e' : Measure.dirac (0 : ℝ) = 0 := h0
      rw [e']
      rfl
    rw [measure_univ] at e
    exact one_ne_zero e

/-- **The best discounted chance of an outcome is the one under the aim at it.**

* `H`, `A`, `Ar`, `X`: the players, the players' actions, the robot's actions, the states of the
  model (implicit)
* `M`, `p₀`: the model and the yardstick
* `h`, `x`: the player and the state
* `r`: the rate
* `o`: the outcome

The result is the equation. -/
theorem WayModel.best_aims (M : WayModel ℝ RandTime H A Ar X) (p₀ : ℝ) (h : H) (x : X) (r : ℝ)
    (o : Option {y // y ∈ M.ways h x}) : (M.aims p₀ h x).best r o =
      laplace r (o.elim (Measure.dirac 0) fun y => mixLaw (M.aimLaw h x y.1)) := by
  rw [laplace_eq_meanDisc, ← WayModel.aims_law_self M p₀ h x o]
  refine congrArg ENNReal.toReal (le_antisymm
    (iSup_le fun (a : Option {y // y ∈ M.ways h x}) => ?_)
    (le_iSup (fun a : Option {y // y ∈ M.ways h x} => meanDisc r ((M.aims p₀ h x).law a o)) o))
  by_cases e : a = o
  · rw [e]
  · rw [WayModel.aims_law_ne M p₀ h x e, (meanDisc_eq_zero_iff r 0).2 rfl]
    exact bot_le

/-- **What follows an aim**: after "stop" nothing more comes; after a waypoint a given prospect.

* `H`, `A`, `Ar`, `X`: the players, their actions, the robot's actions and the states of the model
  (implicit)
* `M`: the model
* `h`, `x`: the player and the state
* `next`: the prospect after each waypoint
* the last argument: the outcome

The result is a prospect. -/
noncomputable def WayModel.afterAim (M : WayModel ℝ RandTime H A Ar X) (h : H) (x : X)
    (next : Option A × X → Prospect) : Option {y // y ∈ M.ways h x} → Prospect
  | none => Prospect.point 1 1 0
  | some y => next y.1

/-- **The outlook before one move**: an aim, and after it what follows.

* `H`, `A`, `Ar`, `X`: the players, their actions, the robot's actions and the states of the model
  (implicit)
* `M`: the model
* `p₀`: the yardstick
* `h`, `x`: the player and the state
* `next`: the prospect after each waypoint

The result is a prospect. -/
noncomputable def WayModel.outlook (M : WayModel ℝ RandTime H A Ar X) (p₀ : ℝ) (h : H) (x : X)
    (next : Option A × X → Prospect) : Prospect :=
  (M.aims p₀ h x).goOn (M.afterAim h x next)

/-- the outlook before one move meets the laws.

* `H`, `A`, `Ar`, `X`: the players, the players' actions, the robot's actions, the states of the
  model (implicit)
* `hM`, `hp`, `hn`: `M.Sound`; `0 < p₀`; `∀ y ∈ M.ways h x, (next y).Ok`
* `M`, `p₀`: the model and the yardstick (implicit), with `hM`: its data are sound, and `hp`: the
  yardstick is positive
* `h`, `x`: the player and the state
* `next`: the prospects after the waypoints (implicit), with `hn`: their laws

The result is the property. -/
theorem WayModel.Sound.ok_outlook (hM : M.Sound) (hp : 0 < p₀) (h : H) (x : X)
    {next : Option A × X → Prospect} (hn : ∀ y ∈ M.ways h x, (next y).Ok) :
    (M.outlook p₀ h x next).Ok := by
  refine (hM.ok_aims hp h x).goOn fun o => ?_
  match o with
  | none => exact ok_point_one
  | some y => exact hn y.1 y.2

/-- **The count of the outlook before one move is the recursion of the published note**:
`1 + ∑_y (Ψ_h(y)/p₀)^(1−ζ) q_h(y)^ζ V(y)`.

* `H`, `A`, `Ar`, `X`: the players, the players' actions, the robot's actions, the states of the
  model (implicit)
* `hr`, `hM`, `hp`, `hn`: `0 ≤ r`; `M.Sound`; `0 < p₀`; `∀ y ∈ M.ways h x, (next y).Ok`
* `ζ`, `r`: the exponent and the rate, with `hr`: `0 ≤ r`
* `M`, `p₀`: the model and the yardstick (implicit), with `hM`: its data are sound, and `hp`: the
  yardstick is positive
* `h`, `x`: the player and the state
* `next`: the prospects after the waypoints (implicit), with `hn`: their laws

The result is the equation. -/
theorem WayModel.Sound.prospectValue_outlook (ζ : ℝ) {r : ℝ} (hr : 0 ≤ r) (hM : M.Sound)
    (hp : 0 < p₀) (h : H) (x : X) {next : Option A × X → Prospect}
    (hn : ∀ y ∈ M.ways h x, (next y).Ok) : prospectValue ζ r (M.outlook p₀ h x next) =
      1 + ∑ y ∈ M.ways h x, M.wayTerm (termReal ζ) p₀ (RandTime.disc r) h x y *
        prospectValue ζ r (next y) := by
  have hT : ∀ o : (M.aims p₀ h x).Out, (M.afterAim h x next o).Ok := fun o =>
    match o with
    | none => ok_point_one
    | some y => hn y.1 y.2
  rw [WayModel.outlook, prospectValue_goOn ζ r (hM.ok_aims hp h x) hT]
  change ∑ o : Option {y // y ∈ M.ways h x}, _ = _
  rw [Fintype.sum_option]
  congr 1
  · have e : (M.aims p₀ h x).best r (none : Option {y // y ∈ M.ways h x}) = 1 := by
      rw [WayModel.best_aims]
      change laplace r (Measure.dirac 0) = 1
      rw [laplace_dirac, WholeCount.discExp_zero]
    rw [e]
    change (1 : ℝ) ^ (1 - ζ) * 1 ^ ζ * prospectValue ζ r (Prospect.point 1 1 0) = 1
    rw [prospectValue_point_one, Real.one_rpow, Real.one_rpow, one_mul, one_mul]
  · rw [← Finset.sum_coe_sort (M.ways h x)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e : (M.aims p₀ h x).best r (some y : Option {y // y ∈ M.ways h x}) =
        M.aimQ (RandTime.disc r) h x y.1 := by
      rw [WayModel.best_aims]
      exact laplace_mixLaw hr ((Meas.nonNeg_iff _).1 (hM.aim_sub h x y.1).1)
    rw [e]
    rfl

end Move

/-! ### Recursion on a rank

`rankFix` of the core is for values in `Type`; prospects live one universe higher. -/

/-- the values after `n` steps of a recursion.

* `X`, `β`: the states and the values (implicit)
* `F`: one step: the value of a state from the values of the others
* `bot`: the starting values
* the last arguments: the number of steps, and the state

The result is a value. -/
def stepRec {X : Type} {β : Type 1} (F : X → (X → β) → β) (bot : X → β) : ℕ → X → β
  | 0 => bot
  | n + 1 => fun x => F x (stepRec F bot n)

/-- more steps than the rank give the same value.

* `hF`: `∀ (x : X) (v v' : X → β), (∀ (y : X), rank y < rank x → v y = v' y) → F x v = F x v'`
* `X`, `β`: the states and the values (implicit)
* `rank`: the rank (implicit)
* `F`: one step (implicit), with `hF`: it reads values of lower rank only
* `bot`: the starting values
* `n`, `m`, `x`: two numbers of steps and a state, with ranks below both numbers

The result is the equation. -/
theorem stepRec_stable {X : Type} {β : Type 1} {rank : X → ℕ} {F : X → (X → β) → β}
    (hF : ∀ x v v', (∀ y, rank y < rank x → v y = v' y) → F x v = F x v') (bot : X → β) :
    ∀ n m x, rank x < n → rank x < m → stepRec F bot n x = stepRec F bot m x
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, m + 1, x, h, h' => hF x _ _ fun y hy =>
    stepRec_stable hF bot n m y (hy.trans_le (Nat.lt_succ_iff.1 h))
      (hy.trans_le (Nat.lt_succ_iff.1 h'))

/-! ### A hierarchy -/

namespace Hierarchy

variable {ι : Type} {St : ι → Type}

/-- **One step of the outlook of a player in a hierarchy** (for review).

* `H`, `A`, `Ar`: the players, the players' actions and the robot's actions (implicit)
* `ι`, `St`: the nodes of the hierarchy and the states of each node (implicit)
* `Hy`: the hierarchy
* `p₀`: the yardstick, the weight of volume 1
* `h`: the player
* `B`: the prospect of the player at each situation at the edge
* `s`: the situation
* `v`: the prospect of the player at each later situation

The result is a prospect: if a hand-over is due, the lot over the next situations, whose result the
player sees; at the edge the given prospect; elsewhere the aims of the next move, with the later
prospect after each waypoint (`WayModel.outlook`). -/
noncomputable def outlookStep (Hy : Hierarchy ℝ RandTime H A Ar ι St) (p₀ : ℝ) (h : H)
    (B : Sit ι St → Prospect) (s : Sit ι St) (v : Sit ι St → Prospect) : Prospect :=
  match Hy.hand s with
  | some μ => Prospect.lot (fun c : μ.support => μ c) fun c => v c
  | none => match s with
    | [] => B []
    | ix :: up => if (Hy.model ix.1).terminal ix.2 then B (ix :: up)
      else (Hy.model ix.1).outlook p₀ h ix.2 fun y => v ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)

/-- **The outlook of a player at a situation of a hierarchy** (for review), by recursion on the
rank.

* `H`, `A`, `Ar`: the players, the players' actions and the robot's actions (implicit)
* `ι`, `St`: the nodes of the hierarchy and the states of each node (implicit)
* `Hy`: the hierarchy
* `p₀`: the yardstick, the weight of volume 1
* `h`: the player
* `B`: the prospect of the player at each situation at the edge
* `s`: the situation

The result is a prospect. -/
noncomputable def outlook (Hy : Hierarchy ℝ RandTime H A Ar ι St) (p₀ : ℝ) (h : H)
    (B : Sit ι St → Prospect) (s : Sit ι St) : Prospect :=
  stepRec (Hy.outlookStep p₀ h B) B (Hy.rank s + 1) s

variable {Hy : Hierarchy ℝ RandTime H A Ar ι St}

/-- one step of the outlook reads later situations only.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hl`, `e`: `Hy.Lawful`; `∀ (s' : Sit ι St), Hy.rank s' < Hy.rank s → v s' = v' s'`
* `Hy`: the hierarchy (implicit), with `hl`: hand-overs and moves lower its rank
* `p₀`, `h`, `B`: the yardstick, the player and the prospects at the edge
* `s`: the situation
* `v`, `v'`: two assignments of prospects, with `e`: they agree where the rank is lower

The result is the equation. -/
theorem outlookStep_congr (hl : Hy.Lawful) (p₀ : ℝ) (h : H) (B : Sit ι St → Prospect)
    (s : Sit ι St) (v v' : Sit ι St → Prospect) (e : ∀ s', Hy.rank s' < Hy.rank s → v s' = v' s') :
    Hy.outlookStep p₀ h B s v = Hy.outlookStep p₀ h B s v' := by
  unfold outlookStep
  cases hμ : Hy.hand s with
  | some μ =>
    exact congrArg (Prospect.lot fun c : μ.support => μ c)
      (funext fun c => e _ (hl.hand s μ hμ c c.2))
  | none =>
    cases s with
    | nil => rfl
    | cons ix up =>
      by_cases ht : (Hy.model ix.1).terminal ix.2 = true
      · simp only [ht, ite_true]
      · have ht' : (Hy.model ix.1).terminal ix.2 = false := by simpa using ht
        simp only [ht', Bool.false_eq_true, ite_false]
        refine congrArg (Prospect.goOn _) (funext fun o => ?_)
        match o with
        | none => rfl
        | some y => exact e _ (hl.way ix.1 ix.2 up hμ ht' h y.1 y.2)

/-- the outlook is a fixed point of its step.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hl`: `Hy.Lawful`
* `Hy`: the hierarchy (implicit), with `hl`: hand-overs and moves lower its rank
* `p₀`, `h`, `B`: the yardstick, the player and the prospects at the edge
* `s`: the situation

The result is the equation. -/
theorem outlook_eq (hl : Hy.Lawful) (p₀ : ℝ) (h : H) (B : Sit ι St → Prospect) (s : Sit ι St) :
    Hy.outlook p₀ h B s = Hy.outlookStep p₀ h B s (Hy.outlook p₀ h B) :=
  outlookStep_congr hl p₀ h B s _ _ fun s' h' =>
    stepRec_stable (outlookStep_congr hl p₀ h B) B _ _ s' h' (Nat.lt_succ_self _)

/-- **The outlook at a hand-over** is a lot over the next situations, whose result the player sees.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hl`, `hμ`: `Hy.Lawful`; `Hy.hand s = some μ`
* `Hy`: the hierarchy (implicit), with `hl`: hand-overs and moves lower its rank
* `p₀`, `h`, `B`: the yardstick, the player and the prospects at the edge
* `s`, `μ`: the situation and the law of the next one (implicit), with `hμ`: a hand-over is due

The result is the equation. -/
theorem outlook_hand (hl : Hy.Lawful) (p₀ : ℝ) (h : H) (B : Sit ι St → Prospect) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : Hy.hand s = some μ) : Hy.outlook p₀ h B s =
      Prospect.lot (fun c : μ.support => μ c) fun c => Hy.outlook p₀ h B c := by
  refine (outlook_eq hl p₀ h B s).trans ?_
  unfold outlookStep
  rw [hμ]

/-- **The outlook at the edge** is the given one.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hl`, `hs`, `he`: `Hy.Lawful`; `Hy.hand s = none`; `Hy.atEdge s = true`
* `Hy`: the hierarchy (implicit), with `hl`: hand-overs and moves lower its rank
* `p₀`, `h`, `B`: the yardstick, the player and the prospects at the edge
* `s`: the situation (implicit), with `hs`: no hand-over is due, and `he`: it is at the edge

The result is the equation. -/
theorem outlook_edge (hl : Hy.Lawful) (p₀ : ℝ) (h : H) (B : Sit ι St → Prospect) {s : Sit ι St}
    (hs : Hy.hand s = none) (he : Hy.atEdge s = true) : Hy.outlook p₀ h B s = B s := by
  refine (outlook_eq hl p₀ h B s).trans ?_
  unfold outlookStep
  rw [hs]
  cases s with
  | nil => rfl
  | cons ix up =>
    have ht : (Hy.model ix.1).terminal ix.2 = true := he
    simp only [ht, ite_true]

/-- **The outlook where a move is due**: an aim, and after it the outlook of what follows.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hl`: `Hy.Lawful`
* `Hy`: the hierarchy (implicit), with `hl`: hand-overs and moves lower its rank
* `p₀`, `h`, `B`: the yardstick, the player and the prospects at the edge
* `ix`, `up`: the finest model with its state, and the coarser ones (implicit)
* `hs`, `ht`: no hand-over is due, and the state is not terminal

The result is the equation. -/
theorem outlook_move (hl : Hy.Lawful) (p₀ : ℝ) (h : H) (B : Sit ι St → Prospect)
    {ix : Σ i, St i} {up : Sit ι St} (hs : Hy.hand (ix :: up) = none)
    (ht : (Hy.model ix.1).terminal ix.2 = false) : Hy.outlook p₀ h B (ix :: up) =
      (Hy.model ix.1).outlook p₀ h ix.2 fun y =>
        Hy.outlook p₀ h B ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
  refine (outlook_eq hl p₀ h B (ix :: up)).trans ?_
  unfold outlookStep
  rw [hs]
  simp only [ht, Bool.false_eq_true, ite_false]

/-- **The outlook of a player meets the laws of a prospect.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hl`, `hS`, `hp`, `hB`: `Hy.Lawful`; `Hy.Sound`; `0 < p₀`; `∀ (s : Sit ι St), (B s).Ok`
* `Hy`: the hierarchy (implicit), with `hl`: hand-overs and moves lower its rank, and `hS`: its data
  are sound
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `h`: the player
* `B`: the prospects at the edge (implicit), with `hB`: their laws
* `s`: the situation

The result is the property. -/
theorem ok_outlook (hl : Hy.Lawful) (hS : Hy.Sound) {p₀ : ℝ} (hp : 0 < p₀) (h : H)
    {B : Sit ι St → Prospect} (hB : ∀ s, (B s).Ok) (s : Sit ι St) : (Hy.outlook p₀ h B s).Ok := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | some μ =>
      have hP := hS.hand_prob hμ
      rw [outlook_hand hl p₀ h B hμ]
      refine Prospect.ok_lot (fun c => lt_of_le_of_ne ((Meas.nonNeg_iff μ).1 hP.1 c)
        (Finsupp.mem_support_iff.1 c.2).symm) ?_ fun c => ih _ (hn ▸ hl.hand s μ hμ c c.2) c rfl
      exact (Finset.sum_coe_sort μ.support fun s => μ s).trans hP.2
    | none =>
      cases he : Hy.atEdge s with
      | true => exact outlook_edge hl p₀ h B hμ he ▸ hB s
      | false =>
        cases s with
        | nil => simp [atEdge] at he
        | cons ix up =>
          rw [outlook_move hl p₀ h B hμ he]
          exact (hS.model ix.1).ok_outlook hp h ix.2 fun y hy =>
            ih _ (hn ▸ hl.way ix.1 ix.2 up hμ he h y hy) _ rfl

/-- **The count of the outlook of a player is the count of the published note.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `hl`, `hS`, `hp`, `hr`: `Hy.Lawful`; `Hy.Sound`; `0 < p₀`; `0 ≤ r`
* `hB`: `∀ (h : H) (s : Sit ι St), (B h s).Ok`
* `Hy`: the hierarchy (implicit), with `hl`: hand-overs and moves lower its rank, and `hS`: its data
  are sound
* `p₀`: the yardstick (implicit), with `hp`: it is positive
* `ζ`, `r`: the exponent and the rate (`r` implicit), with `hr`: `0 ≤ r`
* `B`: the prospects of all players at the edge (implicit), with `hB`: their laws
* `h`, `s`: the player and the situation

The result is the equation: `V_h(s)`, with the counts of the given prospects at the edge. -/
theorem prospectValue_outlook (hl : Hy.Lawful) (hS : Hy.Sound) {p₀ : ℝ} (hp : 0 < p₀) (ζ : ℝ)
    {r : ℝ} (hr : 0 ≤ r) {B : H → Sit ι St → Prospect} (hB : ∀ h s, (B h s).Ok) (h : H)
    (s : Sit ι St) : prospectValue ζ r (Hy.outlook p₀ h (B h) s) =
      Hy.count (termReal ζ) p₀ (RandTime.disc r) (fun h s => prospectValue ζ r (B h s)) h s := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | some μ =>
      have hP := hS.hand_prob hμ
      rw [outlook_hand hl p₀ h (B h) hμ, Hy.count_hand hl.hand hl.way _ _ _ _ h hμ]
      refine (prospectValue_lot ζ r (C := μ.support) (γ := fun c => μ c)
        (S := fun c => Hy.outlook p₀ h (B h) c)
        (fun c => lt_of_le_of_ne ((Meas.nonNeg_iff μ).1 hP.1 c)
          (Finsupp.mem_support_iff.1 c.2).symm)
        fun c => ok_outlook hl hS hp h (hB h) c).trans ?_
      refine (Finset.sum_congr rfl fun (c : μ.support) _ => congrArg (μ c * ·)
        (ih _ (hn ▸ hl.hand s μ hμ c c.2) c rfl)).trans ?_
      exact Finset.sum_coe_sort μ.support fun s' => μ s' *
        Hy.count (termReal ζ) p₀ (RandTime.disc r) (fun h s => prospectValue ζ r (B h s)) h s'
    | none =>
      cases he : Hy.atEdge s with
      | true => rw [outlook_edge hl p₀ h (B h) hμ he, Hy.count_edge _ _ _ _ h hμ he]
      | false =>
        cases s with
        | nil => simp [atEdge] at he
        | cons ix up =>
          rw [outlook_move hl p₀ h (B h) hμ he,
            Hy.count_move hl.hand hl.way (termReal ζ) p₀ (RandTime.disc r) _ h hμ he,
            (hS.model ix.1).prospectValue_outlook ζ hr hp h ix.2 fun y _ =>
              ok_outlook hl hS hp h (hB h) _]
          exact congrArg (1 + ·) (Finset.sum_congr rfl fun y hy => congrArg (_ * ·)
            (ih _ (hn ▸ hl.way ix.1 ix.2 up hμ he h y hy) _ rfl))

end Hierarchy

end SafeAgents
