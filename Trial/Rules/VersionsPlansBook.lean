import SafeAgents.Rules.HierPlay

/-!
# On a hierarchy: plans that bind the robot for a while

A **plan** names an action for each state, and after each move and each hand-over between models it
goes on or ends (`PlanBook`). It binds the robot until it ends, or until its action is not
available. `OpenHier.withPlans` is the hierarchy in which the robot chooses plans: each state also
says what is left of the plan that is going on. Where a plan binds, it is the only choice, else
those that are offered. People are taken to know what is left of the plan, and a goal of theirs may
name it.

The file shows that, without the plans, the hand-overs and the edge of this hierarchy are the former
ones (`withPlans_hand`, `withPlans_atEdge`), and what a person can aim at (`mem_withPlans_ways`).
For the note's rule in it see `Trial/Rules/VersionsPlans.lean`.

Definitions: `PlanBook`, `PlanBook.landed`, `PlanBook.carriedTo`, `PlanBook.openPlans`,
`PlanBook.Ok`, `withoutPlans`, `OpenHier.withPlans`.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar Pl ι : Type} {St : ι → Type}

/-- **Plans that bind the robot for a while**: what a plan does, when it ends, and which plans are
offered.

* `Ar`, `Pl`, `ι`, `St`: the robot's actions, the robot's plans, the names of the models, the states
  of each model

The result is a type. -/
structure PlanBook (Ar Pl ι : Type) (St : ι → Type) where
  /-- the action that a plan takes in a state of a model -/
  act : Pl → (i : ι) → St i → Ar
  /-- what is left of a plan after a move that ends in a state; `none`: the plan has ended -/
  rest : Pl → (i : ι) → St i → Option Pl
  /-- what is left of a plan when a hand-over leads into a state; `none`: the plan has ended -/
  carry : Pl → (i : ι) → St i → Option Pl
  /-- the plans that the robot can take up in a state, where no plan binds it -/
  offer : (i : ι) → St i → Finset Pl

namespace PlanBook

variable (B : PlanBook Ar Pl ι St)

/-- **A move ends in a state while a plan is followed**: the state, and what is left of the plan.

* `Ar`, `Pl`, `ι`, `St`: the robot's actions, the robot's plans, the names of the models, the states
  of each model (implicit)
* `B`: the plans
* `i`, `π`, `x`: the model, the plan, and the state in which the move ends

The result is a state with what is left of the plan. -/
def landed (i : ι) (π : Pl) (x : St i) : St i × Option Pl := (x, B.rest π i x)

/-- **A hand-over leads into a state**, and a plan may be going on.

* `Ar`, `Pl`, `ι`, `St`: the robot's actions, the robot's plans, the names of the models, the states
  of each model (implicit)
* `B`: the plans
* `i`, `o`, `x`: the model, the plan that is going on (or `none`), and the state

The result is a state with what is left of the plan. -/
def carriedTo (i : ι) (o : Option Pl) (x : St i) : St i × Option Pl :=
  (x, o.bind fun π => B.carry π i x)

open Classical in
/-- **The plans that the robot can follow now**: the one that binds it, as long as its action is
available, else those that are offered.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `B`, `N`: the plans and the data of the hierarchy
* `i`, `q`: the model, and the state with the plan that is going on

The result is a finite set of plans. -/
noncomputable def openPlans (N : OpenHier H A Ar ι St) (i : ι) (q : St i × Option Pl) : Finset Pl :=
  if h : ∃ π, q.2 = some π ∧ B.act π i q.1 ∈ (N.base.model i).robotMenu q.1 then {h.choose}
  else B.offer i q.1

/-- **The laws of plans**: what is offered can be done, and something is offered.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `B`, `N`: the plans and the data of the hierarchy

The result is a proposition. -/
structure Ok (N : OpenHier H A Ar ι St) : Prop where
  /-- what an offered plan does now is available -/
  act_mem : ∀ i x, ∀ π ∈ B.offer i x, B.act π i x ∈ (N.base.model i).robotMenu x
  /-- where some action is available, some plan is offered -/
  some_plan : ∀ i x, ((N.base.model i).robotMenu x).Nonempty → (B.offer i x).Nonempty

variable {B}

/-- Where the action of the plan that is going on is available, this plan is the only choice.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `B`, `N`: the plans and the data of the hierarchy (implicit)
* `i`, `x`, `π`, `h`: a model, a state and a plan whose action is available (the first three
  implicit)

The result is an equation. -/
theorem openPlans_bound {N : OpenHier H A Ar ι St} {i : ι} {x : St i} {π : Pl}
    (h : B.act π i x ∈ (N.base.model i).robotMenu x) : B.openPlans N i (x, some π) = {π} := by
  have h1 : ∃ π', (x, some π).2 = some π' ∧ B.act π' i x ∈ (N.base.model i).robotMenu x :=
    ⟨π, rfl, h⟩
  unfold openPlans
  rw [dite_eq_left h1, ← Option.some.inj h1.choose_spec.1]

/-- Where no plan is going on, the plans that are offered can be chosen.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `B`: the plans (implicit)
* `N`, `i`, `x`: the data of the hierarchy, a model and a state

The result is an equation. -/
theorem openPlans_free (N : OpenHier H A Ar ι St) (i : ι) (x : St i) :
    B.openPlans N i (x, none) = B.offer i x := by
  unfold openPlans
  exact dite_eq_right fun ⟨_, h, _⟩ => nomatch h

/-- Where the action of the plan that is going on is not available, the plan is dropped.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `B`, `N`: the plans and the data of the hierarchy (implicit)
* `i`, `x`, `π`, `h`: a model, a state and a plan whose action is not available (the first three
  implicit)

The result is an equation. -/
theorem openPlans_dropped {N : OpenHier H A Ar ι St} {i : ι} {x : St i} {π : Pl}
    (h : B.act π i x ∉ (N.base.model i).robotMenu x) :
    B.openPlans N i (x, some π) = B.offer i x := by
  unfold openPlans
  exact dite_eq_right fun ⟨π', h1, h2⟩ => h (by rw [Option.some.inj h1]; exact h2)

/-- What a plan does that the robot can follow now is available.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `B`, `N`, `hB`: the plans, the data of the hierarchy, and the laws of plans (the first two
  implicit)
* `i`, `q`, `π`, `h`: a model, a state with the plan that is going on, and a plan that can be
  followed now (the first three implicit)

The result is a membership. -/
theorem act_open {N : OpenHier H A Ar ι St} (hB : B.Ok N) {i : ι} {q : St i × Option Pl} {π : Pl}
    (h : π ∈ B.openPlans N i q) : B.act π i q.1 ∈ (N.base.model i).robotMenu q.1 := by
  unfold openPlans at h
  split_ifs at h with h1
  · rw [Finset.mem_singleton.1 h]
    exact h1.choose_spec.2
  · exact hB.act_mem _ _ _ h

end PlanBook

/-- **The situation without the plans.**

* `Pl`, `ι`, `St`: the robot's plans, the names of the models, the states of each model (implicit)
* `s`: the situation with plans

The result is a situation of the former hierarchy. -/
def withoutPlans (s : Sit ι fun i => St i × Option Pl) : Sit ι St :=
  s.map fun ix => ⟨ix.1, ix.2.1⟩

open Classical in
/-- **The hierarchy in which the robot chooses plans.** Each state also says what is left of the
plan that is going on. A move is the one of the plan's present action, and a hand-over takes the
plan along, as `PlanBook.carry` says. The metric, the numbers at the edge and the ranks are the
former ones.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `N`, `B`: the data of the hierarchy and the plans

The result is the data of a hierarchy whose robot has the plans as actions. -/
noncomputable def OpenHier.withPlans (N : OpenHier H A Ar ι St) (B : PlanBook Ar Pl ι St) :
    OpenHier H A Pl ι fun i => St i × Option Pl where
  base :=
    { model := fun i =>
        { terminal := fun q => (N.base.model i).terminal q.1
          stateW := fun q => (N.base.model i).stateW q.1
          actW := (N.base.model i).actW
          ways := fun h q => ((N.base.model i).ways h q.1 ×ˢ B.openPlans N i q).image fun yπ =>
            (yπ.1.1, B.landed i yπ.2 yπ.1.2)
          aimLaw := fun _ _ _ => 0
          moveLaw := fun _ => 0
          robotMenu := B.openPlans N i
          moveLawOf := fun q π => Meas.map (fun m => (m.1, B.landed i π m.2))
            ((N.base.model i).moveLawOf q.1 (B.act π i q.1))
          rank := fun q => (N.base.model i).rank q.1 }
      humans := N.base.humans
      root := N.base.root
      parent := N.base.parent
      depth := N.base.depth
      enter := fun i q => (N.base.enter i q.1).map fun cμ =>
        ⟨cμ.1, Meas.map (B.carriedTo cμ.1 q.2) cμ.2⟩
      exit := fun c q => Meas.map (B.carriedTo (N.base.parent c) q.2) (N.base.exit c q.1)
      rank := fun s => N.base.rank (withoutPlans s) }
  aimOf := fun i h q y π => if y.2 = B.landed i π y.2.1 then
    N.aimOf i h q.1 (y.1, y.2.1) (B.act π i q.1) else 0
  par := N.par
  edgeV := fun h s => N.edgeV h (withoutPlans s)
  edgeVL := fun s => N.edgeVL (withoutPlans s)

namespace OpenHier

variable {N : OpenHier H A Ar ι St} {B : PlanBook Ar Pl ι St}

/-! ### Hand-overs -/

/-- Chains with the same rest differ if their first states differ.

* `ι`, `St`: the names of the models and the states of each model (implicit)
* `j`, `up`: the first model and the rest of the chain

The result is a proposition. -/
theorem cons_injective (j : ι) (up : Sit ι St) :
    Function.Injective fun x : St j => (⟨j, x⟩ : Σ i, St i) :: up := fun _ _ h =>
  eq_of_heq (Sigma.mk.inj (List.cons.inj h).1).2

/-- If the image of a law under an injective map is a probability, the law is one.

* `α`, `β`, `f`, `hf`: the points, the points of the image, and an injective map (the first three
  implicit)
* `d`, `h`: a law whose image is a probability (the first implicit)

The result is a proposition. -/
theorem isProb_of_map {α β : Type} {f : α → β} (hf : Function.Injective f) {d : Meas ℝ α}
    (h : Meas.IsProb (Meas.map f d)) : Meas.IsProb d :=
  ⟨fun a => (h.1 (f a)).trans_eq (Finsupp.mapDomain_apply_of_injective hf d a),
    (Meas.mass_map f d).symm.trans h.2⟩

/-- The hand-over where a finer model ends.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `i`, `x`, `jy`, `up`, `h`: a chain whose first state is terminal (all but the last implicit)

The result is an equation. -/
theorem hand_exit {i : ι} {x : St i} {jy : Σ i, St i} {up : Sit ι St}
    (h : (N.base.model i).terminal x = true) :
    N.base.hand ((⟨i, x⟩ : Σ i, St i) :: jy :: up) = some (Meas.map
      (fun x => (⟨N.base.parent i, x⟩ : Σ i, St i) :: up) (N.base.exit i x)) := ite_eq_left h

/-- The hand-over where a model does not end.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `i`, `x`, `up`, `h`: a chain whose first state is not terminal (all but the last implicit)

The result is an equation. -/
theorem hand_enter {i : ι} {x : St i} {up : Sit ι St}
    (h : (N.base.model i).terminal x = false) :
    N.base.hand ((⟨i, x⟩ : Σ i, St i) :: up) = (N.base.enter i x).map fun cμ =>
      Meas.map (fun z => (⟨cμ.1, z⟩ : Σ i, St i) :: ⟨i, x⟩ :: up) cμ.2 :=
  ite_eq_right (by show ¬(N.base.model i).terminal x = true; simp [h])

/-- Where the coarsest model ends, no hand-over is due.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `i`, `x`, `h`: a terminal state (the first two implicit)

The result is an equation. -/
theorem hand_single {i : ι} {x : St i} (h : (N.base.model i).terminal x = true) :
    N.base.hand [(⟨i, x⟩ : Σ i, St i)] = none := ite_eq_left h

/-- With plans: the hand-over where a finer model ends.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `N`, `B`: the data of the hierarchy and the plans (implicit)
* `i`, `q`, `jy`, `up`, `h`: a chain whose first state is terminal (all but the last implicit)

The result is an equation. -/
theorem withPlans_exit {i : ι} {q : St i × Option Pl} {jy : Σ i, St i × Option Pl}
    {up : Sit ι fun i => St i × Option Pl} (h : (N.base.model i).terminal q.1 = true) :
    (N.withPlans B).base.hand ((⟨i, q⟩ : Σ i, St i × Option Pl) :: jy :: up) =
      some (Meas.map (fun x => (⟨N.base.parent i, B.carriedTo (N.base.parent i) q.2 x⟩ :
        Σ i, St i × Option Pl) :: up) (N.base.exit i q.1)) := by
  refine (hand_exit (N := N.withPlans B) h).trans (congrArg some ?_)
  exact Meas.map_map _ _ _

/-- With plans: the hand-over where a model does not end.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `N`, `B`: the data of the hierarchy and the plans (implicit)
* `i`, `q`, `up`, `h`: a chain whose first state is not terminal (all but the last implicit)

The result is an equation. -/
theorem withPlans_enter {i : ι} {q : St i × Option Pl}
    {up : Sit ι fun i => St i × Option Pl} (h : (N.base.model i).terminal q.1 = false) :
    (N.withPlans B).base.hand ((⟨i, q⟩ : Σ i, St i × Option Pl) :: up) =
      (N.base.enter i q.1).map fun cμ => Meas.map (fun x => (⟨cμ.1, B.carriedTo cμ.1 q.2 x⟩ :
        Σ i, St i × Option Pl) :: ⟨i, q⟩ :: up) cμ.2 := by
  refine (hand_enter (N := N.withPlans B) h).trans ((Option.map_map _ _ _).trans ?_)
  exact congrArg (fun f => Option.map f (N.base.enter i q.1))
    (funext fun cμ => Meas.map_map _ _ _)

/-- **Without the plans the hand-overs are the former ones.**

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `N`, `B`: the data of the hierarchy and the plans (implicit)
* `s`: a situation with plans

The result is an equation. -/
theorem withPlans_hand (s : Sit ι fun i => St i × Option Pl) :
    N.base.hand (withoutPlans s) =
      ((N.withPlans B).base.hand s).map (Meas.map withoutPlans) := by
  match s with
  | [] => rfl
  | ⟨i, q⟩ :: up =>
    cases h : (N.base.model i).terminal q.1 with
    | true =>
      match up with
      | [] =>
        rw [hand_single (N := N.withPlans B) h]
        exact hand_single h
      | jy :: up =>
        rw [withPlans_exit h]
        refine (hand_exit h).trans (congrArg some ?_)
        exact (Meas.map_map (fun x => (⟨N.base.parent i, B.carriedTo (N.base.parent i) q.2 x⟩ :
          Σ i, St i × Option Pl) :: up) withoutPlans (N.base.exit i q.1)).symm
    | false =>
      rw [withPlans_enter h, Option.map_map]
      refine (hand_enter h).trans ?_
      exact congrArg (fun f => Option.map f (N.base.enter i q.1)) (funext fun cμ =>
        (Meas.map_map (fun x => (⟨cμ.1, B.carriedTo cμ.1 q.2 x⟩ : Σ i, St i × Option Pl) ::
          ⟨i, q⟩ :: up) withoutPlans cμ.2).symm)

/-- What a hand-over can lead to with plans it can also lead to without them.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `N`, `B`: the data of the hierarchy and the plans (implicit)
* `s`, `μ`, `h`: a situation and the hand-over that is due (the first two implicit)

The result is the former hand-over with this property. -/
theorem withPlans_support {s : Sit ι fun i => St i × Option Pl}
    {μ : Meas ℝ (Sit ι fun i => St i × Option Pl)} (h : (N.withPlans B).base.hand s = some μ) :
    ∃ μ₀, N.base.hand (withoutPlans s) = some μ₀ ∧
      ∀ s' ∈ μ.support, withoutPlans s' ∈ μ₀.support := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨i, q⟩ :: up =>
    cases ht : (N.base.model i).terminal q.1 with
    | true =>
      match up with
      | [] => exact absurd ((hand_single (N := N.withPlans B) ht).symm.trans h) (by simp)
      | jy :: up =>
        rw [withPlans_exit ht] at h
        obtain rfl := Option.some.inj h
        refine ⟨_, hand_exit ht, fun s' hs' => ?_⟩
        obtain ⟨x, hx, rfl⟩ := exists_of_mem_support_map' hs'
        exact mem_support_map (cons_injective _ _) hx
    | false =>
      rw [withPlans_enter ht] at h
      obtain ⟨cμ, hc, rfl⟩ := Option.map_eq_some_iff.1 h
      refine ⟨_, (hand_enter ht).trans (congrArg (Option.map _) hc), fun s' hs' => ?_⟩
      obtain ⟨x, hx, rfl⟩ := exists_of_mem_support_map' hs'
      exact mem_support_map (cons_injective _ _) hx

/-- Where no hand-over is due with plans, none is due without them.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `N`, `B`: the data of the hierarchy and the plans (implicit)
* `s`, `h`: a situation where no hand-over is due (the first implicit)

The result is an equation. -/
theorem withPlans_none {s : Sit ι fun i => St i × Option Pl}
    (h : (N.withPlans B).base.hand s = none) : N.base.hand (withoutPlans s) = none := by
  rw [withPlans_hand (B := B), h]
  rfl

/-- The edge is the former one.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `N`, `B`: the data of the hierarchy and the plans (implicit)
* `s`: a situation with plans

The result is an equation. -/
theorem withPlans_atEdge (s : Sit ι fun i => St i × Option Pl) :
    (N.withPlans B).base.atEdge s = N.base.atEdge (withoutPlans s) := by
  cases s <;> rfl

/-- **What a person can aim at**: a former waypoint, with what one of the plans leaves there.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `N`, `B`: the data of the hierarchy and the plans (implicit)
* `i`, `h`, `q`, `z`: a model, a person, a state with the plan that is going on, and a waypoint
  (implicit)

The result is an equivalence. -/
theorem mem_withPlans_ways {i : ι} {h : H} {q : St i × Option Pl}
    {z : Option A × St i × Option Pl} :
    z ∈ ((N.withPlans B).base.model i).ways h q ↔ ∃ y ∈ (N.base.model i).ways h q.1,
      ∃ π ∈ B.openPlans N i q, (y.1, B.landed i π y.2) = z := by
  classical
  refine Finset.mem_image.trans ⟨fun ⟨yπ, h1, h2⟩ => ?_, fun ⟨y, h1, π, h2, h3⟩ => ?_⟩
  · exact ⟨yπ.1, (Finset.mem_product.1 h1).1, yπ.2, (Finset.mem_product.1 h1).2, h2⟩
  · exact ⟨(y, π), Finset.mem_product.2 ⟨h1, h2⟩, h3⟩

/-- Where the robot chooses with plans, it chooses without them.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `N`, `B`: the data of the hierarchy and the plans (implicit)
* `s`, `h`: a situation where the robot chooses (the first implicit)

The result is a proposition. -/
theorem withPlans_moves {s : Sit ι fun i => St i × Option Pl} (h : (N.withPlans B).Moves s) :
    N.Moves (withoutPlans s) := ⟨withPlans_none h.1, (withPlans_atEdge s).symm.trans h.2⟩

end OpenHier

end SafeAgents
