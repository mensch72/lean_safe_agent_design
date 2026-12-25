import SafeAgents.Power.PolicyModelCompare

/-!
# Decision rules, tie rules and policy models of the AI players (trial; plan task 3.6)

Definitions for decision 13 (power under a policy model of the AI players) with its amendment
EM-6, written here for review (plan rule 37).  Nothing here is chosen: each definition is a
candidate, and its docstring says what it means and why it has this form.

* `DecisionRule K A`, `DecisionRule.IsRule`: a decision rule is a total, single-valued map from
  the values of the available actions to a weighted list of them; its laws.
* `TieRule K A`, `TieRule.IsTie`, `uniformTie`: the tie rule is a parameter of the rule; the
  default is the uniform distribution on the best actions (`uniformTie_isTie`).
* `leastActions`, `leastRule`: the rule that puts all weight on the actions of least value and
  divides it by the tie rule (the case β_r = ∞ of the paper's rule, stated on costs);
  `leastRule_isRule`, `leastRule_charges`.
* `PolicyModel S X K V`, `PolicyModel.IsModel`: a policy model of the AI players reads the values
  of the actions at a draw (the metrics, actual and hypothetical) and returns the law of the
  action; its laws.  `PolicyModel.ofPolicy` (reads no metric), `PolicyModel.ofRule` (a decision
  rule applied to a score of the values), `PolicyModel.IgnoresMetrics`, `PolicyModel.ReadsFst`,
  `PolicyModel.ChargesLeast`.

The joint backward induction that uses these models is in `Trial/Power/PolicyModelJoint.lean`.
-/

namespace SafeAgents

variable {K A : Type}

/-! ### Decision rules and tie rules -/

/-- A **decision rule** (decision 13, amendment EM-6): a total, single-valued map from the values
of the available actions to a weighted list of actions.  The first argument lists the available
actions, the second gives the value of each action.  Whether a large or a small value is good is
not part of the type: `leastRule` prefers small values (costs).  The laws are
`DecisionRule.IsRule`.  A function is used, and not a relation, because the amendment asks for
exactly this: with a set-valued rule the joint backward induction has several solutions.

* `K`: the scalars (weights and values)
* `A`: the actions

The result is the type `List A → (A → K) → FinDist K A`. -/
abbrev DecisionRule (K A : Type) : Type := List A → (A → K) → FinDist K A

/-- The **laws of a decision rule**: it charges only available actions, it reads the values of
the available actions only, and on a non-empty list it is a probability.  That the rule is total
and single-valued is in its type.

* `K`: the scalars
* `A`: the actions
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `r`: the decision rule

The result is a proposition. -/
structure DecisionRule.IsRule [Semiring K] [PartialOrder K] (r : DecisionRule K A) : Prop where
  /-- only actions of the list are charged

  * `K`, `A`, `[Semiring K]`, `[PartialOrder K]`, `r`: as in `DecisionRule.IsRule`
  * `self`: the proof of the laws
  * `l`: the available actions
  * `q`: the values of the actions
  * `a`: the action -/
  onList : ∀ l q a, (r l q).Charges a → a ∈ l
  /-- the rule reads the values of the available actions only

  * `K`, `A`, `[Semiring K]`, `[PartialOrder K]`, `r`: as in `DecisionRule.IsRule`
  * `self`: the proof of the laws
  * `l`: the available actions
  * `q`, `q'`: two assignments of values that agree on the list -/
  reads : ∀ l q q', (∀ a ∈ l, q a = q' a) → r l q = r l q'
  /-- on a non-empty list the rule is a probability

  * `K`, `A`, `[Semiring K]`, `[PartialOrder K]`, `r`: as in `DecisionRule.IsRule`
  * `self`: the proof of the laws
  * `l`: the available actions
  * `q`: the values of the actions -/
  prob : ∀ l q, l ≠ [] → (r l q).IsProb

/-- A **tie rule** (amendment EM-6: "its tie rule is a parameter of the rule"): how the weight is
divided among the best actions.  It maps the list of the best actions to a weighted list of them.
`uniformTie` is the default; weights by the volume of the actions (ruling 64) are another
instance.

* `K`: the scalars
* `A`: the actions

The result is the type `List A → FinDist K A`. -/
abbrev TieRule (K A : Type) : Type := List A → FinDist K A

/-- The **laws of a tie rule**: it charges only actions of the list, and on a non-empty list it
is a probability.

* `K`: the scalars
* `A`: the actions
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `t`: the tie rule

The result is a proposition. -/
structure TieRule.IsTie [Semiring K] [PartialOrder K] (t : TieRule K A) : Prop where
  /-- only actions of the list are charged

  * `K`, `A`, `[Semiring K]`, `[PartialOrder K]`, `t`: as in `TieRule.IsTie`
  * `self`: the proof of the laws
  * `l`: the best actions
  * `a`: the action -/
  onList : ∀ l a, (t l).Charges a → a ∈ l
  /-- on a non-empty list the tie rule is a probability

  * `K`, `A`, `[Semiring K]`, `[PartialOrder K]`, `t`: as in `TieRule.IsTie`
  * `self`: the proof of the laws
  * `l`: the best actions -/
  prob : ∀ l, l ≠ [] → (t l).IsProb

/-- The **uniform tie rule**: every listed action gets the weight one over the length of the
list.  The default of amendment EM-6 for β_r = ∞ ("the uniform distribution on the optimal
actions"), which is the limit of the paper's rule as β_r grows.  An action listed twice gets the
weight twice; the menus of a well-formed form list no action twice.

* `K`: the scalars
* `A`: the actions
* `[DivisionRing K]`: weights can be divided
* `l`: the list of the best actions

The result is the weighted list with weight `1 / l.length` at each entry of `l`. -/
def uniformTie [DivisionRing K] : TieRule K A := fun l =>
  ⟨l.map fun a => (a, 1 / (l.length : K))⟩

/-- auxiliary: the sum of the weights of a list with one constant weight.

* `K`: the scalars
* `A`: the points
* `[Semiring K]`: the scalars form a semiring
* `l`: the list of points
* `c`: the weight

The result is `l.length * c`. -/
theorem sum_map_pair_const [Semiring K] (l : List A) (c : K) :
    ((l.map fun a => (a, c)).map Prod.snd).sum = (l.length : K) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    rw [ih, add_comm]

/-- The uniform tie rule obeys the laws of a tie rule, over an ordered field.

* `K`: the scalars
* `A`: the actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is `(uniformTie : TieRule K A).IsTie`. -/
theorem uniformTie_isTie [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (uniformTie : TieRule K A).IsTie where
  onList l a h := by
    obtain ⟨w, hw, -⟩ := h
    obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hw
    exact (Prod.mk.inj hbe).1 ▸ hb
  prob l hl := by
    have hn : (l.length : K) ≠ 0 := Nat.cast_ne_zero.2 fun h => hl (List.length_eq_zero_iff.1 h)
    refine ⟨fun p hp => ?_, ?_⟩
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hp
      exact one_div_nonneg.2 (Nat.cast_nonneg _)
    · show ((l.map fun a => (a, 1 / (l.length : K))).map Prod.snd).sum = 1
      rw [sum_map_pair_const, mul_one_div_cancel hn]

/-- The **actions of least value** on a list: those whose value is at most the value of every
listed action, in listed order.  A device of `leastRule`.

* `K`: the values
* `A`: the actions
* `[LinearOrder K]`: values are compared
* `l`: the available actions
* `q`: the values of the actions

The result is the sublist of `l` of the actions `a` with `q a ≤ q b` for all `b` in `l`. -/
def leastActions [LinearOrder K] (l : List A) (q : A → K) : List A :=
  l.filter fun a => l.all fun b => decide (q a ≤ q b)

/-- Membership in the list of the actions of least value.

* `K`: the values
* `A`: the actions
* `[LinearOrder K]`: values are compared
* `l`: the available actions
* `q`: the values of the actions
* `a`: the action

The result: `a` is in `leastActions l q` if and only if it is in `l` and its value is at most
the value of every action in `l`. -/
theorem mem_leastActions [LinearOrder K] {l : List A} {q : A → K} {a : A} :
    a ∈ leastActions l q ↔ a ∈ l ∧ ∀ b ∈ l, q a ≤ q b := by
  simp only [leastActions, List.mem_filter, List.all_eq_true, decide_eq_true_eq]

/-- A non-empty list has an action of least value.

* `K`: the values
* `A`: the actions
* `[LinearOrder K]`: values are compared
* `q`: the values of the actions
* `l`: the available actions, not empty

The result is an action of `l` whose value is at most the value of every action in `l`. -/
theorem exists_least_of_ne_nil [LinearOrder K] (q : A → K) :
    ∀ l : List A, l ≠ [] → ∃ a ∈ l, ∀ b ∈ l, q a ≤ q b
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_singleton.2 rfl, fun b hb => by rw [List.mem_singleton.1 hb]⟩
  | a :: c :: l, _ => by
    obtain ⟨m, hm, hmin⟩ := exists_least_of_ne_nil q (c :: l) (List.cons_ne_nil c l)
    rcases le_total (q a) (q m) with h | h
    · refine ⟨a, List.mem_cons.2 (Or.inl rfl), fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with hba | hb
      · rw [hba]
      · exact h.trans (hmin b hb)
    · refine ⟨m, List.mem_cons.2 (Or.inr hm), fun b hb => ?_⟩
      rcases List.mem_cons.1 hb with hba | hb
      · rw [hba]; exact h
      · exact hmin b hb

/-- The list of the actions of least value of a non-empty list is not empty.

* `K`: the values
* `A`: the actions
* `[LinearOrder K]`: values are compared
* `l`: the available actions
* `q`: the values of the actions
* `hl`: `l` is not empty

The result is `leastActions l q ≠ []`. -/
theorem leastActions_ne_nil [LinearOrder K] {l : List A} (q : A → K) (hl : l ≠ []) :
    leastActions l q ≠ [] := by
  obtain ⟨a, ha, hmin⟩ := exists_least_of_ne_nil q l hl
  exact List.ne_nil_of_mem (mem_leastActions.2 ⟨ha, hmin⟩)

/-- The list of the actions of least value reads the values on the list only.

* `K`: the values
* `A`: the actions
* `[LinearOrder K]`: values are compared
* `l`: the available actions
* `q`, `q'`: two assignments of values
* `h`: `q` and `q'` agree on `l`

The result is `leastActions l q = leastActions l q'`. -/
theorem leastActions_congr [LinearOrder K] {l : List A} {q q' : A → K}
    (h : ∀ a ∈ l, q a = q' a) : leastActions l q = leastActions l q' := by
  unfold leastActions
  apply List.filter_congr
  intro a ha
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun hq b hb => by rw [← h a ha, ← h b hb]; exact hq b hb,
    fun hq b hb => by rw [h a ha, h b hb]; exact hq b hb⟩

/-- The **rule of least value** with a tie rule: all weight goes to the actions of least value
and is divided among them by the tie rule `t`.  With values that are costs this is the paper's
rule at β_r = ∞ (there: the largest `Q_r`, and `Q_r` falls as the cost rises); with
`t = uniformTie` it is the default of amendment EM-6.

* `K`: the scalars
* `A`: the actions
* `[LinearOrder K]`: values are compared
* `t`: the tie rule

The result is the decision rule `fun l q => t (leastActions l q)`. -/
def leastRule [LinearOrder K] (t : TieRule K A) : DecisionRule K A := fun l q =>
  t (leastActions l q)

/-- The rule of least value charges only available actions of least value.

* `K`: the scalars
* `A`: the actions
* `[Semiring K]`, `[LinearOrder K]`: weights are added, values are compared
* `t`: the tie rule
* `ht`: `t` obeys the laws of a tie rule
* `l`: the available actions
* `q`: the values of the actions
* `a`: the action
* `h`: the rule charges `a`

The result: `a` is in `l` and `q a ≤ q b` for every `b` in `l`. -/
theorem leastRule_charges [Semiring K] [LinearOrder K] {t : TieRule K A} (ht : t.IsTie)
    {l : List A} {q : A → K} {a : A} (h : (leastRule t l q).Charges a) :
    a ∈ l ∧ ∀ b ∈ l, q a ≤ q b :=
  mem_leastActions.1 (ht.onList _ a h)

/-- The rule of least value obeys the laws of a decision rule, for every tie rule that obeys
the laws of a tie rule.

* `K`: the scalars
* `A`: the actions
* `[Semiring K]`, `[LinearOrder K]`: weights are added, values are compared
* `t`: the tie rule
* `ht`: `t` obeys the laws of a tie rule

The result is `(leastRule t).IsRule`. -/
theorem leastRule_isRule [Semiring K] [LinearOrder K] {t : TieRule K A} (ht : t.IsTie) :
    (leastRule t).IsRule where
  onList _ _ _ h := (leastRule_charges ht h).1
  reads _ _ _ h := congrArg t (leastActions_congr h)
  prob _ q hl := ht.prob _ (leastActions_ne_nil q hl)

/-! ### Policy models -/

variable {S : GameSig} {X D V : Type}

/-- A **policy model of the AI players that may read the metrics** (decision 13): the law of the
action at a draw (the event `e` at the state `y`) as a function of the values of the actions
there.  In the joint backward induction the value of an action is the pair of its capability
components and its aggregate (`V = (Γ → K) × K`), so a model can follow the aggregate (the
planned policy), one capability component (an adversary of one aim) or nothing (a reference
policy).  The model is a function of the state and of the values at this state; for a player who
does not observe the state this is the state-wise idealisation (ruling 65).

* `S`: the signature
* `X`: the states
* `K`: the scalars
* `V`: the values of the actions that the model reads

The result is the type `S.E → X → (S.A → V) → FinDist K S.A`. -/
abbrev PolicyModel (S : GameSig) (X K V : Type) : Type := S.E → X → (S.A → V) → FinDist K S.A

/-- The **laws of a policy model** on a form: it charges only actions of the menu, it reads the
values of the actions of the menu only, and at every draw of the form with a non-empty menu it
is a probability.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values of the actions
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `p`: the policy model
* `G`: the event game form

The result is a proposition. -/
structure PolicyModel.IsModel [Semiring K] [PartialOrder K] (p : PolicyModel S X K V)
    (G : EventGameForm S X K D) : Prop where
  /-- only actions of the menu are charged

  * `S`, `X`, `K`, `D`, `V`, `[Semiring K]`, `[PartialOrder K]`, `p`, `G`: as in
    `PolicyModel.IsModel`
  * `self`: the proof of the laws
  * `e`, `y`: the event and the state of the draw
  * `q`: the values of the actions
  * `a`: the action -/
  onMenu : ∀ e y q a, (p e y q).Charges a → a ∈ G.menuAt e y
  /-- the model reads the values of the actions of the menu only

  * `S`, `X`, `K`, `D`, `V`, `[Semiring K]`, `[PartialOrder K]`, `p`, `G`: as in
    `PolicyModel.IsModel`
  * `self`: the proof of the laws
  * `e`, `y`: the event and the state of the draw
  * `q`, `q'`: two assignments of values that agree on the menu -/
  reads : ∀ e y q q', (∀ a ∈ G.menuAt e y, q a = q' a) → p e y q = p e y q'
  /-- a probability at every draw of the form whose menu is not empty

  * `S`, `X`, `K`, `D`, `V`, `[Semiring K]`, `[PartialOrder K]`, `p`, `G`: as in
    `PolicyModel.IsModel`
  * `self`: the proof of the laws
  * `x`: the state before the draw
  * `d`: the draw, charged at `x`
  * `q`: the values of the actions -/
  prob : ∀ x d, (G.pre x).Charges d → G.menuAt d.1 d.2 ≠ [] → ∀ q, (p d.1 d.2 q).IsProb

/-- The policy model that **reads no metric**: a state policy.  A reference policy (the passive
basis of ruling 69) and a policy to which later choices are bound are of this form.

* `S`, `X`, `K`: the signature, states and scalars
* `V`: the values of the actions (not read)
* `σ`: the state policy

The result is the policy model `fun e y _ => σ e y`. -/
def PolicyModel.ofPolicy (σ : StatePolicy S X K) : PolicyModel S X K V := fun e y _ => σ e y

/-- The policy model of a **decision rule applied to a score** of the values: at a draw the rule
gets the menu and, for each action, the score of its value.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values of the actions
* `G`: the event game form (it gives the menus)
* `r`: the decision rule
* `score`: the number that the rule reads from the value of an action

The result is the policy model `fun e y q => r (G.menuAt e y) fun a => score (q a)`. -/
def PolicyModel.ofRule (G : EventGameForm S X K D) (r : DecisionRule K S.A) (score : V → K) :
    PolicyModel S X K V := fun e y q => r (G.menuAt e y) fun a => score (q a)

/-- A policy model **does not depend on the metrics**: its law is the same for all values of the
actions.

* `S`, `X`, `K`: the signature, states and scalars
* `V`: the values of the actions
* `p`: the policy model

The result is a proposition. -/
def PolicyModel.IgnoresMetrics (p : PolicyModel S X K V) : Prop :=
  ∀ e y q q', p e y q = p e y q'

/-- A policy model on pairs of values **reads the first components only**, on the menu.  With
`V` the capability components and `W` the aggregate: the model reads capability but not the
aggregate, hence not the planned policy (the passive basis and the adversarial basis of C of
ruling 63 are of this kind).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`, `W`: the two components of the values of the actions
* `p`: the policy model
* `G`: the event game form (it gives the menus)

The result is a proposition. -/
def PolicyModel.ReadsFst {W : Type} (p : PolicyModel S X K (V × W))
    (G : EventGameForm S X K D) : Prop :=
  ∀ e y q q', (∀ a ∈ G.menuAt e y, (q a).1 = (q' a).1) → p e y q = p e y q'

/-- A policy model **charges only actions of least score** on the menu.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values of the actions
* `[Zero K]`, `[LE K]`: weights are compared with 0, scores with each other
* `p`: the policy model
* `G`: the event game form (it gives the menus)
* `score`: the number read from the value of an action

The result is a proposition. -/
def PolicyModel.ChargesLeast [Zero K] [LE K] (p : PolicyModel S X K V)
    (G : EventGameForm S X K D) (score : V → K) : Prop :=
  ∀ e y q a, (p e y q).Charges a → ∀ b ∈ G.menuAt e y, score (q a) ≤ score (q b)

/-- A state policy that is a policy at the draws of a form gives a policy model that obeys the
laws.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values of the actions
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`

The result is `(PolicyModel.ofPolicy σ).IsModel G`. -/
theorem PolicyModel.ofPolicy_isModel [Semiring K] [PartialOrder K] {G : EventGameForm S X K D}
    {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) :
    (PolicyModel.ofPolicy σ : PolicyModel S X K V).IsModel G where
  onMenu e y _ a h := hσ.onMenu e y a h
  reads _ _ _ _ _ := rfl
  prob x d hd hne _ := hσ.prob x d hd hne

/-- The policy model of a state policy does not depend on the metrics.

* `S`, `X`, `K`: the signature, states and scalars
* `V`: the values of the actions
* `σ`: the state policy

The result is `(PolicyModel.ofPolicy σ).IgnoresMetrics`. -/
theorem PolicyModel.ofPolicy_ignoresMetrics (σ : StatePolicy S X K) :
    (PolicyModel.ofPolicy σ : PolicyModel S X K V).IgnoresMetrics := fun _ _ _ _ => rfl

/-- A policy model that does not depend on the metrics reads the first components only.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`, `W`: the two components of the values of the actions
* `p`: the policy model
* `hp`: `p` does not depend on the metrics
* `G`: the event game form

The result is `p.ReadsFst G`. -/
theorem PolicyModel.IgnoresMetrics.readsFst {W : Type} {p : PolicyModel S X K (V × W)}
    (hp : p.IgnoresMetrics) (G : EventGameForm S X K D) : p.ReadsFst G :=
  fun e y q q' _ => hp e y q q'

/-- The policy model of a decision rule that obeys the laws of a rule obeys the laws of a
policy model.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values of the actions
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `r`: the decision rule
* `hr`: `r` obeys the laws of a decision rule
* `score`: the number that the rule reads from the value of an action

The result is `(PolicyModel.ofRule G r score).IsModel G`. -/
theorem PolicyModel.ofRule_isModel [Semiring K] [PartialOrder K] (G : EventGameForm S X K D)
    {r : DecisionRule K S.A} (hr : r.IsRule) (score : V → K) :
    (PolicyModel.ofRule G r score).IsModel G where
  onMenu _ _ _ a h := hr.onList _ _ a h
  reads _ _ _ _ h := hr.reads _ _ _ fun a ha => congrArg score (h a ha)
  prob _ _ _ hne _ := hr.prob _ _ hne

/-- The policy model of the rule of least value charges only actions of least score.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values of the actions
* `[Semiring K]`, `[LinearOrder K]`: weights are added, values are compared
* `G`: the event game form
* `t`: the tie rule
* `ht`: `t` obeys the laws of a tie rule
* `score`: the number that the rule reads from the value of an action

The result is `(PolicyModel.ofRule G (leastRule t) score).ChargesLeast G score`. -/
theorem PolicyModel.ofRule_leastRule_chargesLeast [Semiring K] [LinearOrder K]
    (G : EventGameForm S X K D) {t : TieRule K S.A} (ht : t.IsTie) (score : V → K) :
    (PolicyModel.ofRule G (leastRule t) score).ChargesLeast G score :=
  fun _ _ _ _ ha b hb => (leastRule_charges ht ha).2 b hb

end SafeAgents
