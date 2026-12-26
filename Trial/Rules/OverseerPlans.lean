import SafeAgents.Rules.HierProposal
import SafeAgents.Rules.HierWorst

/-!
# The overseer's capability is the best of all its plans, on hierarchies of models

`HierProposal.canPrevent c p s` is computed backwards. Here it is shown to be what its name says:
the greatest chance, over everything that the overseer may do, that a play from `s` does not end in
the cell `c`, while the robot follows `p` (`canPrevent_isGreatest`). The overseer may order at
random, and its order may depend on all that has happened. It does not see the robot's present
action. A plan that names one order for each situation is enough (`exists_plan`).

For this, a move under an order must be a law that leads to later situations (`OrdersOk`). The laws
of the data, `HierProposal.Ok`, do not ask for it, and without it the number is something else: if
the orders keep the situation as it is, even a cell that is never reached counts as not prevented
(`canPrevent_stay`); with these laws such a cell is prevented for sure (`canPrevent_never`).

A second version is an overseer that sees the robot's present action before it gives its order
(`canPreventSeen`). Its capability is the greatest chance over all behaviours that may read the
present action (`canPreventSeen_isGreatest`), so it is at least as great (`canPrevent_le_seen`).
Where the robot's policy leaves nothing to chance the two versions agree (`canPreventSeen_eq`).
`Trial/Rules/OverseerPlansExample.lean` has an example in which they are 1/2 and 1.
-/

namespace SafeAgents

open Hierarchy Constrained

open Responsibility (lmax lmax_le le_lmax exists_lmax_eq lmax_congr)

open OpenHier (meanAct_mono meanAct_const)

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

namespace HierProposal

/-- A mean over the robot's action and a mean over something that does not depend on it can be taken
in either order.

* `Ar`, `X`: the robot's actions, and the outcomes of the other law (implicit)
* `t`, `q`: the menu, and the weights of the actions
* `μ`: the other law
* `g`: the function

The result is an equation. -/
theorem meanAct_expect {X : Type} (t : Finset Ar) (q : Ar → ℝ) (μ : Meas ℝ X) (g : Ar → X → ℝ) :
    meanAct t q (fun a => Meas.expect μ (g a)) =
      Meas.expect μ fun x => meanAct t q fun a => g a x := by
  simp only [meanAct, Meas.expect, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring

variable (D : HierProposal H A Ar B Γ Θ ι St)

/-- **The overseer's orders, as things that may be done during a move.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data

The result is the list of the orders in each situation, and the law of a move under each. -/
def orderMoves : Reactions ι St Ar B where
  may := D.ordersAt
  law := D.ordered

/-- **The laws of the moves under an order**: the overseer can do something wherever the robot
chooses, and each move under an order is a probability that leads to later situations only.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data

The result is a proposition. -/
abbrev OrdersOk : Prop := D.orderMoves.Ok D.hier

/-- 0 for the situations of a cell, and 1 for all others.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `c`: the cell
* `s`: the situation

The result is a number. -/
def outside (c : Sit ι St → Bool) (s : Sit ι St) : ℝ := if c s then 0 else 1

/-- **The chance that a play does not end in the cell**, if the overseer behaves in a given way and
the robot follows its policy.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `ν`: how the overseer behaves: for all that has happened, the situation and the robot's present
  action a law on the orders
* `c`: the cell, a set of situations at the edge
* `p`: the robot's policy
* `s`: the situation
* `past`: what has happened before

The result is a number. -/
noncomputable def prevents (ν : HierPeople ι St Ar B) (c : Sit ι St → Bool) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) (past : List (Sit ι St × Option (Ar × B × ℝ))) : ℝ :=
  D.hier.play D.orderMoves ν p (outside c) (fun _ _ => 0) s past

/-- **The overseer does not see the robot's present action.**

* `Ar`, `B`, `ι`, `St`: the robot's actions, what the overseer can do, the names of the models, the
  states of each model (implicit)
* `ν`: how the overseer behaves

The result is a proposition: its law on the orders is the same for all present actions. -/
def Unseen (ν : HierPeople ι St Ar B) : Prop := ∀ past s a a', ν past s a = ν past s a'

/-- **The overseer's capability to prevent a cell, if it sees the robot's present action first.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `c`: the cell, a set of situations at the edge
* `p`: the policy
* the last argument: the situation

The result is a number: as `canPrevent`, but the best order is taken for each action of the robot.
-/
noncomputable def canPreventSeen (c : Sit ι St → Bool) (p : Sit ι St → Ar → ℝ) : Sit ι St → ℝ :=
  D.hier.back (outside c) (fun q s v => meanAct (D.hier.base.menuAt s) q fun a =>
    lmax (fun x => OpenHier.mean (fun i y => D.ordered i y a x) (fun _ => v) s) (D.ordersAt s)) p

variable {D}

/-! ### One step -/

/-- The overseer's capability where the robot chooses.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hO`: the laws of the moves under an order
* `c`, `p`: the cell and the policy
* `s`, `hs`: a situation where the robot chooses

The result is an equation: the best order for the mean over the robot's action and the move. -/
theorem canPrevent_move (hO : D.OrdersOk) (c : Sit ι St → Bool) (p : Sit ι St → Ar → ℝ)
    {s : Sit ι St} (hs : D.hier.Moves s) : D.canPrevent c p s =
      lmax (fun x => meanAct (D.hier.base.menuAt s) (p s) fun a =>
        D.orderMoves.after (D.canPrevent c p) s a x) (D.ordersAt s) := by
  refine (OpenHier.back_move _ _ p hs).trans (lmax_congr _ fun x hx => ?_)
  exact Finset.sum_congr rfl fun a ha => congrArg (p s a * ·)
    (OpenHier.mean_congr (hO.leads s hs a ha x hx) fun _ _ h => ite_eq_left h)

/-- The capability of an overseer that sees the robot's present action, where the robot chooses.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hO`: the laws of the moves under an order
* `c`, `p`: the cell and the policy
* `s`, `hs`: a situation where the robot chooses

The result is an equation: the mean over the robot's action of the best order. -/
theorem canPreventSeen_move (hO : D.OrdersOk) (c : Sit ι St → Bool) (p : Sit ι St → Ar → ℝ)
    {s : Sit ι St} (hs : D.hier.Moves s) : D.canPreventSeen c p s =
      meanAct (D.hier.base.menuAt s) (p s) fun a =>
        lmax (D.orderMoves.after (D.canPreventSeen c p) s a) (D.ordersAt s) := by
  refine (OpenHier.back_move _ _ p hs).trans (Finset.sum_congr rfl fun a ha =>
    congrArg (p s a * ·) (lmax_congr _ fun x hx => ?_))
  exact OpenHier.mean_congr (hO.leads s hs a ha x hx) fun _ _ h => ite_eq_left h

/-! ### No behaviour does better -/

/-- **No behaviour that does not see the robot's present action prevents the cell with a greater
chance** than the overseer's capability.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the hierarchy
* `hO`: the laws of the moves under an order
* `ν`, `hν`, `hu`: how the overseer behaves (implicit): it gives orders that it can give, and does
  not see the robot's present action
* `p`, `hp`: a policy of the robot
* `c`: the cell
* `s`: the situation
* `past`: what has happened before

The result is the inequality, for all that may have happened before. -/
theorem prevents_le (hN : D.hier.Ok) (hS : D.hier.Sound) (hO : D.OrdersOk)
    {ν : HierPeople ι St Ar B}
    (hν : D.orderMoves.Within D.hier ν) (hu : Unseen ν) {p : Sit ι St → Ar → ℝ} (hp : D.hier.Laws p)
    (c : Sit ι St → Bool) (s : Sit ι St) :
    ∀ past, D.prevents ν c p s past ≤ D.canPrevent c p s := by
  refine OpenHier.hier_induction hN (T := fun s => ∀ past,
    D.prevents ν c p s past ≤ D.canPrevent c p s)
    (fun s μ hμ ih past => ?_) (fun s hs he past => ?_) (fun s hs ih past => ?_) s
  · rw [prevents, OpenHier.play_hand hN _ _ hμ, canPrevent, OpenHier.back_hand hN _ _ p hμ]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' _
  · rw [prevents, OpenHier.play_edge _ _ hs he, canPrevent, OpenHier.back_edge _ _ p hs he]
    exact le_rfl
  · obtain ⟨a₀, ha₀⟩ := hN.menu s hs.1 hs.2
    have hq := hν past s hs a₀ ha₀
    rw [prevents, OpenHier.play_move hO hν _ _ hs, canPrevent_move hO c p hs]
    refine (meanAct_mono (g := fun a => Meas.expect (ν past s a₀) fun x =>
      D.orderMoves.after (D.canPrevent c p) s a x) (hp s hs) fun a ha => ?_).trans ?_
    · rw [zero_add, hu past s a a₀]
      exact Meas.expect_mono hq.1.1 fun x hx => Reactions.mean_mono hO hs ha (hq.2 x hx)
        fun d s' h' => ih s' h' _
    · rw [meanAct_expect]
      refine (Meas.expect_mono hq.1.1 fun x hx => le_lmax (fun x =>
        meanAct (D.hier.base.menuAt s) (p s) fun a => D.orderMoves.after (D.canPrevent c p) s a x)
          (hq.2 x hx) rfl).trans (le_of_eq ?_)
      rw [compound_expect_const, hq.1.2, mul_one]
      rfl

/-- **No behaviour at all prevents the cell with a greater chance** than the capability of an
overseer that sees the robot's present action.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the hierarchy
* `hO`: the laws of the moves under an order
* `ν`, `hν`: how the overseer behaves (implicit): it gives orders that it can give
* `p`, `hp`: a policy of the robot
* `c`: the cell
* `s`: the situation
* `past`: what has happened before

The result is the inequality, for all that may have happened before. -/
theorem prevents_le_seen (hN : D.hier.Ok) (hS : D.hier.Sound) (hO : D.OrdersOk)
    {ν : HierPeople ι St Ar B} (hν : D.orderMoves.Within D.hier ν) {p : Sit ι St → Ar → ℝ}
    (hp : D.hier.Laws p) (c : Sit ι St → Bool) (s : Sit ι St) :
    ∀ past, D.prevents ν c p s past ≤ D.canPreventSeen c p s := by
  refine OpenHier.hier_induction hN (T := fun s => ∀ past,
    D.prevents ν c p s past ≤ D.canPreventSeen c p s)
    (fun s μ hμ ih past => ?_) (fun s hs he past => ?_) (fun s hs ih past => ?_) s
  · rw [prevents, OpenHier.play_hand hN _ _ hμ, canPreventSeen, OpenHier.back_hand hN _ _ p hμ]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' _
  · rw [prevents, OpenHier.play_edge _ _ hs he, canPreventSeen, OpenHier.back_edge _ _ p hs he]
  · rw [prevents, OpenHier.play_move hO hν _ _ hs, canPreventSeen_move hO c p hs]
    refine meanAct_mono (hp s hs) fun a ha => ?_
    have hq := hν past s hs a ha
    rw [zero_add]
    refine (Meas.expect_mono hq.1.1 (g := fun _ => lmax (D.orderMoves.after
      (D.canPreventSeen c p) s a) (D.ordersAt s)) fun x hx => ?_).trans (le_of_eq ?_)
    · exact (Reactions.mean_mono hO hs ha (hq.2 x hx) fun d s' h' => ih s' h' _).trans
        (le_lmax (D.orderMoves.after (D.canPreventSeen c p) s a) (hq.2 x hx) rfl)
    · rw [compound_expect_const, hq.1.2, mul_one]

/-! ### Some behaviour does as well -/

/-- A behaviour that gives one order for each situation and each present action gives orders that it
can give, if each of them is on the list.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `x`, `hx`: the order for each situation and action, on the list wherever the robot chooses

The result is a proposition. -/
theorem within_of_mem {x : Sit ι St → Ar → B}
    (hx : ∀ s, D.hier.Moves s → ∀ a, x s a ∈ D.ordersAt s) :
    D.orderMoves.Within D.hier fun _ s a => Meas.pure (x s a) := fun _ s hs a _ =>
  ⟨Meas.isProb_pure _, fun b hb => by
    have e : b = x s a := by
      by_contra hne
      exact (Finsupp.mem_support_iff.1 hb) (Finsupp.single_eq_of_ne hne)
    rw [e]
    exact hx s hs a⟩

/-- **A plan that names one order for each situation reaches the overseer's capability**, everywhere
at once. It reads neither the past nor the robot's present action.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hN`: the laws of the hierarchy
* `hO`: the laws of the moves under an order
* `b₀`: something that the overseer can do somewhere
* `c`, `p`: the cell and the robot's policy

The result is such a plan. -/
theorem exists_plan (hN : D.hier.Ok) (hO : D.OrdersOk) (b₀ : B) (c : Sit ι St → Bool)
    (p : Sit ι St → Ar → ℝ) : ∃ x : Sit ι St → B, (∀ s, D.hier.Moves s → x s ∈ D.ordersAt s) ∧
      ∀ s past, D.prevents (fun _ s _ => Meas.pure (x s)) c p s past = D.canPrevent c p s := by
  classical
  have h1 : ∀ s, ∃ x : B, D.hier.Moves s → x ∈ D.ordersAt s ∧ D.canPrevent c p s =
      meanAct (D.hier.base.menuAt s) (p s) fun a =>
        D.orderMoves.after (D.canPrevent c p) s a x := by
    intro s
    by_cases hs : D.hier.Moves s
    · obtain ⟨x, hx, h⟩ := exists_lmax_eq (fun x => meanAct (D.hier.base.menuAt s) (p s) fun a =>
        D.orderMoves.after (D.canPrevent c p) s a x) (hO.ne_nil s hs)
      exact ⟨x, fun _ => ⟨hx, (canPrevent_move hO c p hs).trans h⟩⟩
    · exact ⟨b₀, fun h => absurd h hs⟩
  choose x hx using h1
  have hν := within_of_mem (D := D) (x := fun s _ => x s) fun s hs _ => (hx s hs).1
  refine ⟨x, fun s hs => (hx s hs).1, fun s => ?_⟩
  refine OpenHier.hier_induction hN (T := fun s => ∀ past,
    D.prevents (fun _ s _ => Meas.pure (x s)) c p s past = D.canPrevent c p s)
    (fun s μ hμ ih past => ?_) (fun s hs he past => ?_) (fun s hs ih past => ?_) s
  · rw [prevents, OpenHier.play_hand hN _ _ hμ, canPrevent, OpenHier.back_hand hN _ _ p hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs' _
  · rw [prevents, OpenHier.play_edge _ _ hs he, canPrevent, OpenHier.back_edge _ _ p hs he]
    rfl
  · rw [prevents, OpenHier.play_move hO hν _ _ hs, (hx s hs).2]
    refine Finset.sum_congr rfl fun a ha => congrArg (p s a * ·) ?_
    beta_reduce
    rw [zero_add, Meas.expect_pure]
    exact OpenHier.mean_congr (hO.leads s hs a ha _ (hx s hs).1) fun d s' h' => ih s' h' _

/-- **A behaviour that names one order for each situation and each present action of the robot
reaches the capability of an overseer that sees this action.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hN`: the laws of the hierarchy
* `hO`: the laws of the moves under an order
* `b₀`: something that the overseer can do somewhere
* `c`, `p`: the cell and the robot's policy

The result is such a behaviour. -/
theorem exists_reply (hN : D.hier.Ok) (hO : D.OrdersOk) (b₀ : B) (c : Sit ι St → Bool)
    (p : Sit ι St → Ar → ℝ) :
    ∃ x : Sit ι St → Ar → B, (∀ s, D.hier.Moves s → ∀ a, x s a ∈ D.ordersAt s) ∧
      ∀ s past,
        D.prevents (fun _ s a => Meas.pure (x s a)) c p s past = D.canPreventSeen c p s := by
  classical
  have h1 : ∀ s a, ∃ x : B, D.hier.Moves s → x ∈ D.ordersAt s ∧
      lmax (D.orderMoves.after (D.canPreventSeen c p) s a) (D.ordersAt s) =
        D.orderMoves.after (D.canPreventSeen c p) s a x := by
    intro s a
    by_cases hs : D.hier.Moves s
    · obtain ⟨x, hx, h⟩ := exists_lmax_eq (D.orderMoves.after (D.canPreventSeen c p) s a)
        (hO.ne_nil s hs)
      exact ⟨x, fun _ => ⟨hx, h⟩⟩
    · exact ⟨b₀, fun h => absurd h hs⟩
  choose x hx using h1
  have hν := within_of_mem (D := D) (x := x) fun s hs a => (hx s a hs).1
  refine ⟨x, fun s hs a => (hx s a hs).1, fun s => ?_⟩
  refine OpenHier.hier_induction hN (T := fun s => ∀ past,
    D.prevents (fun _ s a => Meas.pure (x s a)) c p s past = D.canPreventSeen c p s)
    (fun s μ hμ ih past => ?_) (fun s hs he past => ?_) (fun s hs ih past => ?_) s
  · rw [prevents, OpenHier.play_hand hN _ _ hμ, canPreventSeen, OpenHier.back_hand hN _ _ p hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs' _
  · rw [prevents, OpenHier.play_edge _ _ hs he, canPreventSeen, OpenHier.back_edge _ _ p hs he]
  · rw [prevents, OpenHier.play_move hO hν _ _ hs, canPreventSeen_move hO c p hs]
    refine Finset.sum_congr rfl fun a ha => congrArg (p s a * ·) ?_
    beta_reduce
    rw [zero_add, Meas.expect_pure, (hx s a hs).2]
    exact OpenHier.mean_congr (hO.leads s hs a ha _ (hx s a hs).1) fun d s' h' => ih s' h' _

/-! ### The two capabilities -/

/-- **The overseer's capability is the greatest chance to prevent the cell**, over all behaviours
that do not see the robot's present action.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the hierarchy
* `hO`: the laws of the moves under an order
* `b₀`: something that the overseer can do somewhere
* `p`, `hp`: a policy of the robot
* `c`: the cell
* `s`, `past`: the situation, and what has happened before

The result is a proposition. -/
theorem canPrevent_isGreatest (hN : D.hier.Ok) (hS : D.hier.Sound) (hO : D.OrdersOk) (b₀ : B)
    {p : Sit ι St → Ar → ℝ} (hp : D.hier.Laws p) (c : Sit ι St → Bool) (s : Sit ι St)
    (past : List (Sit ι St × Option (Ar × B × ℝ))) :
    IsGreatest {v | ∃ ν, D.orderMoves.Within D.hier ν ∧ Unseen ν ∧ v = D.prevents ν c p s past}
      (D.canPrevent c p s) := by
  obtain ⟨x, hx, h⟩ := exists_plan hN hO b₀ c p
  refine ⟨⟨_, within_of_mem (x := fun s _ => x s) fun s hs _ => hx s hs, fun _ _ _ _ => rfl,
    (h s past).symm⟩, ?_⟩
  rintro _ ⟨ν, hν, hu, rfl⟩
  exact prevents_le hN hS hO hν hu hp c s past

/-- **The capability of an overseer that sees the robot's present action is the greatest chance to
prevent the cell**, over all behaviours.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the hierarchy
* `hO`: the laws of the moves under an order
* `b₀`: something that the overseer can do somewhere
* `p`, `hp`: a policy of the robot
* `c`: the cell
* `s`, `past`: the situation, and what has happened before

The result is a proposition. -/
theorem canPreventSeen_isGreatest (hN : D.hier.Ok) (hS : D.hier.Sound) (hO : D.OrdersOk) (b₀ : B)
    {p : Sit ι St → Ar → ℝ} (hp : D.hier.Laws p) (c : Sit ι St → Bool) (s : Sit ι St)
    (past : List (Sit ι St × Option (Ar × B × ℝ))) :
    IsGreatest {v | ∃ ν, D.orderMoves.Within D.hier ν ∧ v = D.prevents ν c p s past}
      (D.canPreventSeen c p s) := by
  obtain ⟨x, hx, h⟩ := exists_reply hN hO b₀ c p
  refine ⟨⟨_, within_of_mem hx, (h s past).symm⟩, ?_⟩
  rintro _ ⟨ν, hν, rfl⟩
  exact prevents_le_seen hN hS hO hν hp c s past

/-- **To see the robot's present action never lowers the overseer's capability.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the hierarchy
* `hO`: the laws of the moves under an order
* `b₀`: something that the overseer can do somewhere
* `p`, `hp`: a policy of the robot
* `c`: the cell
* `s`: the situation

The result is the inequality. -/
theorem canPrevent_le_seen (hN : D.hier.Ok) (hS : D.hier.Sound) (hO : D.OrdersOk) (b₀ : B)
    {p : Sit ι St → Ar → ℝ} (hp : D.hier.Laws p) (c : Sit ι St → Bool) (s : Sit ι St) :
    D.canPrevent c p s ≤ D.canPreventSeen c p s := by
  obtain ⟨⟨ν, hν, -, e⟩, -⟩ := canPrevent_isGreatest hN hS hO b₀ hp c s []
  exact e.le.trans (prevents_le_seen hN hS hO hν hp c s [])

/-- **Where the robot's policy leaves nothing to chance, seeing its present action does not help.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hN`: the laws of the hierarchy
* `hO`: the laws of the moves under an order
* `p`, `hp`, `hd`: a policy of the robot that takes one action for sure in each situation
* `c`: the cell
* `s`: the situation

The result is the equation. -/
theorem canPreventSeen_eq (hN : D.hier.Ok) (hO : D.OrdersOk) {p : Sit ι St → Ar → ℝ}
    (hp : D.hier.Laws p) (hd : ∀ s, D.hier.Moves s → ∃ a ∈ D.hier.base.menuAt s,
      ∀ b ∈ D.hier.base.menuAt s, b ≠ a → p s b = 0) (c : Sit ι St → Bool) (s : Sit ι St) :
    D.canPreventSeen c p s = D.canPrevent c p s := by
  refine OpenHier.hier_induction hN (T := fun s => D.canPreventSeen c p s = D.canPrevent c p s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [canPreventSeen, OpenHier.back_hand hN _ _ p hμ, canPrevent, OpenHier.back_hand hN _ _ p hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs'
  · rw [canPreventSeen, OpenHier.back_edge _ _ p hs he, canPrevent, OpenHier.back_edge _ _ p hs he]
    rfl
  · obtain ⟨a, ha, h0⟩ := hd s hs
    have one : ∀ f : Ar → ℝ, meanAct (D.hier.base.menuAt s) (p s) f = f a := fun f => by
      have e : ∀ g : Ar → ℝ, meanAct (D.hier.base.menuAt s) (p s) g = p s a * g a := fun g =>
        Finset.sum_eq_single_of_mem a ha fun b hb hne => by rw [h0 b hb hne, zero_mul]
      have h1 := e fun _ => 1
      rw [meanAct_const (hp s hs), mul_one] at h1
      rw [e f, ← h1, one_mul]
    rw [canPreventSeen_move hO c p hs, canPrevent_move hO c p hs, one]
    refine lmax_congr _ fun x hx => ?_
    rw [one]
    exact OpenHier.mean_congr (hO.leads s hs a ha x hx) fun _ s' h' => ih s' h'

/-! ### It is a chance -/

/-- a play in which the end counts 1 and nothing else counts brings 1.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the hierarchy
* `hO`: the laws of the moves under an order
* `ν`, `hν`: how the overseer behaves (implicit): it gives orders that it can give
* `p`, `hp`: a policy of the robot
* `s`, `past`: the situation, and what has happened before

The result is the equation. -/
theorem play_one (hN : D.hier.Ok) (hS : D.hier.Sound) (hO : D.OrdersOk) {ν : HierPeople ι St Ar B}
    (hν : D.orderMoves.Within D.hier ν) {p : Sit ι St → Ar → ℝ} (hp : D.hier.Laws p) (s : Sit ι St)
    (past : List (Sit ι St × Option (Ar × B × ℝ))) :
    D.hier.play D.orderMoves ν p (fun _ => 1) (fun _ _ => 0) s past = 1 := by
  have hc : ∀ s μ, D.hier.base.hand s = some μ → Meas.expect μ (fun _ : Sit ι St => (1 : ℝ)) = 1 :=
    fun s μ hμ => by rw [compound_expect_const, (hS.handed s μ hμ).2, mul_one]
  have hm : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, ∀ x ∈ D.orderMoves.may s,
      (0 : ℝ) + D.orderMoves.after (fun _ => 1) s a x = 1 := fun s hs a ha x hx => by
    rw [zero_add]
    exact Reactions.mean_const hO hs ha hx 1
  exact le_antisymm
    (OpenHier.play_le hN hS hO hν hp (f := fun _ => 1) (fun _ _ _ => le_rfl)
      (fun s μ hμ => (hc s μ hμ).le) (fun s hs a ha x hx => (hm s hs a ha x hx).le) s past)
    (OpenHier.le_play hN hS hO hν hp (f := fun _ => 1) (fun _ _ _ => le_rfl)
      (fun s μ hμ => (hc s μ hμ).ge) (fun s hs a ha x hx => (hm s hs a ha x hx).ge) s past)

/-- **The play ends in the cell or it does not**: the chance that it does not end in the cell, and
the chance that it does not end outside the cell, add up to 1.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the hierarchy
* `hO`: the laws of the moves under an order
* `ν`, `hν`: how the overseer behaves (implicit): it gives orders that it can give
* `p`, `hp`: a policy of the robot
* `c`: the cell
* `s`, `past`: the situation, and what has happened before

The result is the equation. -/
theorem prevents_add (hN : D.hier.Ok) (hS : D.hier.Sound) (hO : D.OrdersOk)
    {ν : HierPeople ι St Ar B} (hν : D.orderMoves.Within D.hier ν) {p : Sit ι St → Ar → ℝ}
    (hp : D.hier.Laws p) (c : Sit ι St → Bool) (s : Sit ι St)
    (past : List (Sit ι St × Option (Ar × B × ℝ))) :
    D.prevents ν c p s past + D.prevents ν (fun s => !c s) p s past = 1 := by
  have h := OpenHier.play_lin (p := p) hN hO hν (outside c) (outside fun s => !c s) (fun _ _ => 0)
    (fun _ _ => 0) 1 1 s past
  have e : (fun s : Sit ι St => 1 * outside c s + 1 * outside (fun s => !c s) s) = fun _ => 1 := by
    funext s
    unfold outside
    cases h : c s <;> simp [h]
  have e' : (fun (_ : Sit ι St) (_ : Ar) => (1 : ℝ) * 0 + 1 * 0) = fun _ _ => 0 := by
    funext _ _
    ring
  rw [e, e', play_one hN hS hO hν hp s past, one_mul, one_mul] at h
  exact h.symm

/-- **A cell that is never reached is prevented for sure**, with the laws for moves under an order.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the hierarchy
* `hO`: the laws of the moves under an order
* `b₀`: something that the overseer can do somewhere
* `p`, `hp`: a policy of the robot
* `s`: the situation

The result is that the overseer's capability to prevent the empty cell is 1. -/
theorem canPrevent_never (hN : D.hier.Ok) (hS : D.hier.Sound) (hO : D.OrdersOk) (b₀ : B)
    {p : Sit ι St → Ar → ℝ} (hp : D.hier.Laws p) (s : Sit ι St) :
    D.canPrevent (fun _ => false) p s = 1 := by
  obtain ⟨⟨ν, hν, -, e⟩, -⟩ := canPrevent_isGreatest hN hS hO b₀ hp (fun _ => false) s []
  exact e.trans (play_one hN hS hO hν hp s [])

/-! ### Without the laws -/

/-- The laws of the data ask nothing of the moves under an order.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `hD`: data that meet the laws
* `o`: any other laws for the moves under an order

The result is that the data with these moves meet the laws, too. -/
theorem ok_ordered (hD : D.Ok) (o : (i : ι) → St i → Ar → B → Meas ℝ (ℝ × St i)) :
    ({ D with ordered := o } : HierProposal H A Ar B Γ Θ ι St).Ok :=
  ⟨hD.hier, hD.given, hD.aim⟩

/-- **If the orders keep the situation as it is, nothing counts as prevented**, not even a cell that
is never reached.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `t`: the duration of the moves that keep the situation
* `c`: the cell
* `p`: the robot's policy
* `s`, `hs`: a situation where the robot chooses

The result is that the capability is 0. -/
theorem canPrevent_stay (D : HierProposal H A Ar B Γ Θ ι St) (t : ℝ) (c : Sit ι St → Bool)
    (p : Sit ι St → Ar → ℝ) {s : Sit ι St} (hs : D.hier.Moves s) :
    ({ D with ordered := fun _ x _ _ => Meas.pure (t, x) } :
      HierProposal H A Ar B Γ Θ ι St).canPrevent c p s = 0 := by
  refine (OpenHier.back_move _ _ p hs).trans ?_
  have h0 : ∀ x : B, (meanAct (D.hier.base.menuAt s) (p s) fun a => OpenHier.mean
      (fun i y => (Meas.pure (t, y) : Meas ℝ (ℝ × St i))) (fun _ s' =>
        if D.hier.base.rank s' < D.hier.base.rank s then
          ({ D with ordered := fun _ x _ _ => Meas.pure (t, x) } :
            HierProposal H A Ar B Γ Θ ι St).canPrevent c p s' else 0) s) = 0 := fun x => by
    refine Finset.sum_eq_zero fun a _ => ?_
    cases s with
    | nil => exact mul_zero _
    | cons ix up =>
      refine (congrArg (p (ix :: up) a * ·) (Meas.expect_pure _ _)).trans ?_
      simp only [lt_irrefl, ite_false, mul_zero]
  rcases hl : D.ordersAt s with _ | ⟨x, l⟩
  · show lmax _ (D.ordersAt s) = 0
    rw [hl]
    rfl
  · obtain ⟨y, -, h⟩ := exists_lmax_eq (fun x => meanAct (D.hier.base.menuAt s) (p s) fun a =>
      OpenHier.mean (fun i y => (Meas.pure (t, y) : Meas ℝ (ℝ × St i))) (fun _ s' =>
        if D.hier.base.rank s' < D.hier.base.rank s then
          ({ D with ordered := fun _ x _ _ => Meas.pure (t, x) } :
            HierProposal H A Ar B Γ Θ ι St).canPrevent c p s' else 0) s)
      (show D.ordersAt s ≠ [] by rw [hl]; exact List.cons_ne_nil _ _)
    exact h.trans (h0 y)

end HierProposal

end SafeAgents
