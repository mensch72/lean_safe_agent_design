import Trial.Power.PolicyModelBinding

/-!
# Commitments: restricted availability gains nothing (trial; plan task 3.6)

Decision 13: a commitment is a state component that restricts availability (L3), a device
separate from hypothetical policy models.  Here the restriction is a map `menu'` that gives, at
each draw, the actions that remain available; it reads the state of the draw, so a component of
the state can switch it on.

* `PolicyModel.ofRuleOn menu' r score`: a decision rule applied on the restricted menus.
  `PolicyModel.ofRule G r score` is the case `menu' = G.menuAt`.
* `PolicyModel.ofRuleOn_isModel`: it obeys the laws of a policy model on `G` when the restricted
  menus are parts of the menus and are not empty at the draws of `G`.
* `commitmentGainsNothing`: when power is evaluated under policy models that read the
  capability components only, the aggregate under the rule on the full menus is at every state
  at most the aggregate under the rule on the restricted menus.

The evaluation models are the same on both sides.  A commitment that removes an action which an
evaluation model charges changes that model, hence power; this case is not covered (for the
adversarial basis of capability it is the normal case, since the adversary of the restricted
form has fewer actions).
-/

namespace SafeAgents

open EventGameForm

variable {S : GameSig} {X K D V Γ : Type}

/-- The policy model of a **decision rule applied on restricted menus**: at a draw the rule
gets the actions that remain available there, `menu' e y`, and the scores of their values.  The
restriction reads the state `y` of the draw: a commitment is a component of the state that makes
`menu'` smaller (decision 13, L3).

* `S`, `X`, `K`: the signature, states and scalars
* `V`: the values of the actions
* `menu'`: the actions that remain available at each draw
* `r`: the decision rule
* `score`: the number that the rule reads from the value of an action

The result is the policy model `fun e y q => r (menu' e y) fun a => score (q a)`. -/
def PolicyModel.ofRuleOn (menu' : S.E → X → List S.A) (r : DecisionRule K S.A) (score : V → K) :
    PolicyModel S X K V := fun e y q => r (menu' e y) fun a => score (q a)

/-- On the full menus the restricted rule is the rule.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values of the actions
* `G`: the event game form
* `r`: the decision rule
* `score`: the number that the rule reads from the value of an action

The result is `PolicyModel.ofRuleOn G.menuAt r score = PolicyModel.ofRule G r score`. -/
theorem PolicyModel.ofRuleOn_menuAt (G : EventGameForm S X K D) (r : DecisionRule K S.A)
    (score : V → K) : PolicyModel.ofRuleOn G.menuAt r score = PolicyModel.ofRule G r score :=
  rfl

/-- A decision rule on restricted menus obeys the laws of a policy model on the form, when
every restricted menu is a part of the menu and is not empty at the draws of the form.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values of the actions
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `menu'`: the actions that remain available at each draw
* `hsub`: every action of a restricted menu is in the menu of the form
* `hne`: at every draw of the form the restricted menu is not empty
* `r`: the decision rule
* `hr`: `r` obeys the laws of a decision rule
* `score`: the number that the rule reads from the value of an action

The result is `(PolicyModel.ofRuleOn menu' r score).IsModel G`. -/
theorem PolicyModel.ofRuleOn_isModel [Semiring K] [PartialOrder K] (G : EventGameForm S X K D)
    {menu' : S.E → X → List S.A} (hsub : ∀ e y a, a ∈ menu' e y → a ∈ G.menuAt e y)
    (hne : ∀ x d, (G.pre x).Charges d → menu' d.1 d.2 ≠ []) {r : DecisionRule K S.A}
    (hr : r.IsRule) (score : V → K) : (PolicyModel.ofRuleOn menu' r score).IsModel G where
  onMenu e y _ a h := hsub e y a (hr.onList _ _ a h)
  reads e y _ _ h := hr.reads _ _ _ fun a ha => congrArg score (h a (hsub e y a ha))
  prob x d hd _ _ := hr.prob _ _ (hne x d hd)

/-- **A commitment gains nothing** (decision 13; ρ = 1, β_r = ∞): when power is evaluated under
policy models that read the capability components only, the aggregate under the rule of least
value on the full menus is at every state at most the aggregate under the rule of least value
on restricted menus (with any tie rules).  Removing later options of the AI players, by a state
component or otherwise, does not lower the cost, as long as the models under which power is
evaluated stay the same.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: `K` is a linearly ordered semiring
* `[WaitWF D]`: the laws of waiting times have a notion of well-formedness
* `G`: the event game form
* `hG`: `G` is well-formed
* `J`: the data of the joint recursion
* `t`, `t'`: the tie rules on the full and on the restricted menus
* `ht`, `ht'`: they obey the laws of a tie rule
* `eval`: the policy models under which capability is evaluated
* `he`: every `eval g` obeys the laws of a policy model on `G`
* `hcap`: every `eval g` reads the capability components only
* `menu'`: the actions that remain available at each draw
* `hsub`: every action of a restricted menu is in the menu of the form
* `hne`: at every draw of the form the restricted menu is not empty
* `hσ`: the behaviour `J.σ g` is on the menu, for every aim `g`
* `hσ₀`: the behaviour `J.σ₀` is a policy at the draws of `G`
* `hκ₀`: no weight of the aggregate is negative
* `x`: the state

The result: the aggregate at `x` under the rule on the full menus is at most the aggregate at
`x` under the rule on the restricted menus. -/
theorem commitmentGainsNothing [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} (hG : G.WF) (J : JointData S X K Γ) {t t' : TieRule K S.A}
    (ht : t.IsTie) (ht' : t'.IsTie) {eval : Γ → PolicyModel S X K ((Γ → K) × K)}
    (he : ∀ g, (eval g).IsModel G) (hcap : ∀ g, (eval g).ReadsFst G)
    {menu' : S.E → X → List S.A} (hsub : ∀ e y a, a ∈ menu' e y → a ∈ G.menuAt e y)
    (hne : ∀ x d, (G.pre x).Charges d → menu' d.1 d.2 ≠ []) (hσ : ∀ g, (J.σ g).OnMenu G)
    (hσ₀ : J.σ₀.IsPolicyAtDraws G) (hκ₀ : ∀ m, 0 ≤ J.κ₀ m) (x : X) :
    (jointValue G J eval (PolicyModel.ofRule G (leastRule t) Prod.snd) x).2
      ≤ (jointValue G J eval (PolicyModel.ofRuleOn menu' (leastRule t') Prod.snd) x).2 :=
  bindingGainsNothing hG J ht he hcap
    (PolicyModel.ofRuleOn_isModel G hsub hne (leastRule_isRule ht') Prod.snd) hσ hσ₀ hκ₀ x

end SafeAgents
