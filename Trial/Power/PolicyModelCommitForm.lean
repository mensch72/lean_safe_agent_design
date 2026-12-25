import Trial.Power.PolicyModelCommit
import Trial.Power.PolicyModelSwitch

/-!
# Commitments as a component of the state (trial; plan task 3.6)

Decision 13: "commitments are state components that restrict availability (L3), a device separate
from hypothetical policies".  Since the menu is a function of the label, a commitment restricts it
only if the owner's information state shows the commitment (plan, Section 5.6).

* `GameSig.withCommitment`: the signature whose information states show the commitment status and
  whose menus keep only the actions that the status allows.
* `EventGameForm.withCommitment`: the form on the same states whose status is a component `c` of
  the state; which actions enter into a commitment is part of the form that is given.
* `EventGameForm.withCommitment_wf`: it is well-formed when the form is and the status always
  leaves an action.
* `jointValue_withCommitment`: the joint recursion on it is the one on the given form with the
  same policy models, so a commitment acts through the menus only.
* `commitmentGainsNothing_form`: if power is evaluated under the *same* models on both forms, a
  commitment gains nothing.
* `adversary_le_commitment`: a commitment also binds the adversary of an aim: the capability under
  the adversary is at least as large with the commitment as without it.  A policy to which the AI
  players are bound (a resolution) leaves the adversary free.  So under the adversarial basis a
  commitment can gain: `Trial/Power/PolicyModelTree1Commit.lean`.
-/

namespace SafeAgents

open EventGameForm

variable {S : GameSig} {X K D Γ C : Type}

/-- The signature in which the **information states show a commitment status**, and the menus keep
only the actions that the status allows.

* `S`: the signature
* `C`: the commitment statuses
* `[DecidableEq C]`: statuses are compared
* `allow`: whether the status allows the action at an event of this type

The result is the signature with the information states `S.B × C` and the restricted menus. -/
def GameSig.withCommitment (S : GameSig) (C : Type) [DecidableEq C]
    (allow : C → S.E → S.A → Bool) : GameSig :=
  { S with
    B := S.B × C
    decB := inferInstance
    menu := fun e b => (S.menu e b.1).filter (allow b.2 e) }

/-- The form in which the **commitment status is a component of the state that restricts
availability** (decision 13, L3): every mover observes the status `c x` of the state `x`, and only
the actions that it allows are available.  States, moves, laws, waits and ranks are those of the
given form.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `C`: the commitment statuses
* `[DecidableEq C]`: statuses are compared
* `G`: the event game form
* `c`: the commitment status of a state
* `allow`: whether the status allows the action at an event of this type

The result is the form over `S.withCommitment C allow`. -/
def EventGameForm.withCommitment [DecidableEq C] (G : EventGameForm S X K D) (c : X → C)
    (allow : C → S.E → S.A → Bool) : EventGameForm (S.withCommitment C allow) X K D where
  info i x := (G.info i x, c x)
  pre := G.pre
  land := G.land
  hold m := G.hold ⟨m.src, m.e, m.y, m.a, m.dst⟩
  wp := G.wp
  rank := G.rank

/-- The menus of the form with a commitment.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `C`: the commitment statuses
* `[DecidableEq C]`: statuses are compared
* `G`: the event game form
* `c`: the commitment status of a state
* `allow`: whether the status allows the action at an event of this type
* `e`, `y`: the event and the state of the draw

The result: the menu at `e` and `y` is the menu of `G` there without the actions that the status
`c y` does not allow. -/
theorem EventGameForm.withCommitment_menuAt [DecidableEq C] (G : EventGameForm S X K D)
    (c : X → C) (allow : C → S.E → S.A → Bool) (e : S.E) (y : X) :
    (G.withCommitment c allow).menuAt e y = (G.menuAt e y).filter (allow (c y) e) := rfl

/-- The form with a commitment is **well-formed** when the given form is and at every draw the
status leaves an action.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `C`: the commitment statuses
* `[DecidableEq C]`: statuses are compared
* `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: what well-formedness needs
* `G`: the event game form
* `hG`: `G` is well-formed
* `c`: the commitment status of a state
* `allow`: whether the status allows the action at an event of this type
* `hne`: at every draw of `G` some action of the menu is allowed

The result is `(G.withCommitment c allow).WF`. -/
theorem EventGameForm.withCommitment_wf [DecidableEq C] [Semiring K] [PartialOrder K] [WaitWF D]
    {G : EventGameForm S X K D} (hG : G.WF) (c : X → C) (allow : C → S.E → S.A → Bool)
    (hne : ∀ x p, (G.pre x).Charges p → (G.menuAt p.1 p.2).filter (allow (c p.2) p.1) ≠ []) :
    (G.withCommitment c allow).WF where
  pre_nonneg := hG.pre_nonneg
  pre_mass := hG.pre_mass
  menu_ok x p hp := ⟨hne x p hp, (hG.menu_ok x p hp).2.filter _⟩
  chance_forced x p hp hk := by
    have h1 : (G.menuAt p.1 p.2).length = 1 := hG.chance_forced x p hp hk
    have h2 := List.length_filter_le (allow (c p.2) p.1) (G.menuAt p.1 p.2)
    have h3 := List.length_pos_iff.2 (hne x p hp)
    show ((G.menuAt p.1 p.2).filter (allow (c p.2) p.1)).length = 1
    omega
  land_prob x p hp a ha := hG.land_prob x p hp a (List.mem_filter.1 ha).1
  rank_lt m hm := hG.rank_lt (m := ⟨m.src, m.e, m.y, m.a, m.dst⟩)
    ⟨hm.1, (List.mem_filter.1 hm.2.1).1, hm.2.2⟩
  hold_wf m hm := hG.hold_wf ⟨m.src, m.e, m.y, m.a, m.dst⟩
    ⟨hm.1, (List.mem_filter.1 hm.2.1).1, hm.2.2⟩

/-- The data of the joint recursion on the form with a commitment: the same data, read on moves of
the new signature.

* `S`, `X`, `K`: the signature, states and scalars
* `Γ`: the aims
* `C`: the commitment statuses
* `[DecidableEq C]`: statuses are compared
* `J`: the data of the joint recursion
* `allow`: whether the status allows the action at an event of this type

The result is the data over `S.withCommitment C allow`. -/
def JointData.withCommitment [DecidableEq C] (J : JointData S X K Γ)
    (allow : C → S.E → S.A → Bool) : JointData (S.withCommitment C allow) X K Γ where
  ai := J.ai
  cm g m := J.cm g ⟨m.src, m.e, m.y, m.a, m.dst⟩
  κ g m := J.κ g ⟨m.src, m.e, m.y, m.a, m.dst⟩
  cont := J.cont
  σ := J.σ
  F := J.F
  κ₀ m := J.κ₀ ⟨m.src, m.e, m.y, m.a, m.dst⟩
  σ₀ := J.σ₀

/-- **A commitment acts through the menus only**: for the same policy models the joint recursion
on the form with the commitment has the value of the joint recursion on the given form.  What
changes is which policy models obey the laws there: they charge allowed actions only.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `C`: the commitment statuses
* `[DecidableEq C]`: statuses are compared
* `[Semiring K]`: weights are added and multiplied
* `G`: the event game form
* `J`: the data of the joint recursion
* `c`: the commitment status of a state
* `allow`: whether the status allows the action at an event of this type
* `eval`, `path`: the policy models for the capability components and for the path law

The result is the equation of the two values. -/
theorem jointValue_withCommitment [DecidableEq C] [Semiring K] (G : EventGameForm S X K D)
    (J : JointData S X K Γ) (c : X → C) (allow : C → S.E → S.A → Bool)
    (eval : Γ → PolicyModel S X K ((Γ → K) × K)) (path : PolicyModel S X K ((Γ → K) × K)) :
    jointValue (G.withCommitment c allow) (J.withCommitment allow) eval path
      = jointValue G J eval path := rfl

/-- **A commitment gains nothing when power is evaluated under the same policy models**
(decision 13; ρ = 1, β_r = ∞): if the evaluation models are the same on both forms and read the
capability components only, the aggregate under the rule of least value on the given form is at
every state at most the aggregate under the rule on the form with the commitment.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `C`: the commitment statuses
* `[DecidableEq C]`: statuses are compared
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: `K` is a linearly ordered semiring
* `[WaitWF D]`: the laws of waiting times have a notion of well-formedness
* `G`: the event game form
* `hG`: `G` is well-formed
* `J`: the data of the joint recursion
* `t`, `t'`: the tie rules on the two forms
* `ht`, `ht'`: they obey the laws of a tie rule
* `c`: the commitment status of a state
* `allow`: whether the status allows the action at an event of this type
* `hne`: at every draw of `G` some action of the menu is allowed
* `eval`: for each aim, the policy model under which its capability is evaluated on both forms
* `he`: every `eval g` obeys the laws of a policy model on `G`
* `hcap`: every `eval g` reads the capability components only
* `hσ`: the behaviour `J.σ g` is on the menu, for every aim `g`
* `hσ₀`: the behaviour `J.σ₀` is a policy at the draws of `G`
* `hκ₀`: no weight of the aggregate is negative
* `x`: the state

The result: the aggregate at `x` without the commitment is at most the aggregate with it. -/
theorem commitmentGainsNothing_form [DecidableEq C] [Semiring K] [LinearOrder K]
    [IsOrderedRing K] [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (J : JointData S X K Γ)
    {t t' : TieRule K S.A} (ht : t.IsTie) (ht' : t'.IsTie) (c : X → C)
    (allow : C → S.E → S.A → Bool)
    (hne : ∀ x p, (G.pre x).Charges p → (G.menuAt p.1 p.2).filter (allow (c p.2) p.1) ≠ [])
    {eval : Γ → PolicyModel S X K ((Γ → K) × K)} (he : ∀ g, (eval g).IsModel G)
    (hcap : ∀ g, (eval g).ReadsFst G) (hσ : ∀ g, (J.σ g).OnMenu G)
    (hσ₀ : J.σ₀.IsPolicyAtDraws G) (hκ₀ : ∀ m, 0 ≤ J.κ₀ m) (x : X) :
    (jointValue G J eval (PolicyModel.ofRule G (leastRule t) Prod.snd) x).2
      ≤ (jointValue (G.withCommitment c allow) (J.withCommitment allow) eval
          (PolicyModel.ofRule (G.withCommitment c allow) (leastRule t') Prod.snd) x).2 :=
  commitmentGainsNothing hG J ht ht' he hcap
    (menu' := fun e y => (G.menuAt e y).filter (allow (c y) e))
    (fun _ _ _ ha => (List.mem_filter.1 ha).1) (fun x p hp => hne x p hp) hσ hσ₀ hκ₀ x

/-- **A commitment also binds the adversary**: under the adversarial basis (ruling 69 (b)) the
capability of every aim is with the commitment at least as large as without it.  A resolution,
which binds the policy but not the availability, leaves the adversary all its actions.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `C`: the commitment statuses
* `[DecidableEq C]`: statuses are compared
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: `K` is a linearly ordered semiring
* `[WaitWF D]`: the laws of waiting times have a notion of well-formedness
* `G`: the event game form
* `hG`: `G` is well-formed
* `J`: the data of the joint recursion
* `t`, `t'`: the tie rules of the adversaries on the two forms
* `ht`, `ht'`: they obey the laws of a tie rule
* `c`: the commitment status of a state
* `allow`: whether the status allows the action at an event of this type
* `hne`: at every draw of `G` some action of the menu is allowed
* `path`, `path'`: the policy models for the path law on the two forms
* `hpath`, `hpath'`: they obey the laws of a policy model on `G`
* `hσ`: the behaviour `J.σ g` is a policy at the draws of `G`, for every aim `g`
* `hσ₀`: the behaviour `J.σ₀` is on the menu
* `hκ`: no weight of a capability component is negative
* `g`: the aim
* `x`: the state

The result: the component `g` at `x` under the adversaries without the commitment is at most the
component `g` at `x` under the adversaries with it. -/
theorem adversary_le_commitment [DecidableEq C] [Semiring K] [LinearOrder K] [IsOrderedRing K]
    [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (J : JointData S X K Γ)
    {t t' : TieRule K S.A} (ht : t.IsTie) (ht' : t'.IsTie) (c : X → C)
    (allow : C → S.E → S.A → Bool)
    (hne : ∀ x p, (G.pre x).Charges p → (G.menuAt p.1 p.2).filter (allow (c p.2) p.1) ≠ [])
    {path path' : PolicyModel S X K ((Γ → K) × K)} (hpath : path.IsModel G)
    (hpath' : path'.IsModel G) (hσ : ∀ g, (J.σ g).IsPolicyAtDraws G) (hσ₀ : J.σ₀.OnMenu G)
    (hκ : ∀ g m, 0 ≤ J.κ g m) (g : Γ) (x : X) :
    (jointValue G J (fun g => PolicyModel.adversary G t g) path x).1 g
      ≤ (jointValue (G.withCommitment c allow) (J.withCommitment allow)
          (fun g => PolicyModel.adversary (G.withCommitment c allow) t' g) path' x).1 g :=
  jointValue_adversary_le hG J ht
    (eval' := fun g => PolicyModel.ofRuleOn (fun e y => (G.menuAt e y).filter (allow (c y) e))
      (leastRule t') fun v => v.1 g)
    (fun _ => PolicyModel.ofRuleOn_isModel G (fun _ _ _ ha => (List.mem_filter.1 ha).1)
      (fun x p hp => hne x p hp) (leastRule_isRule ht') _)
    hpath hpath' hσ hσ₀ hκ g x

end SafeAgents
