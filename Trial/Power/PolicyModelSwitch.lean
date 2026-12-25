import Trial.Power.PolicyModelBinding

/-!
# The policy model that might turn harmful: the switching basis (trial; plan task 3.6)

Ruling 74 (c): the hypothetical policy model "one that might turn harmful" is the switching
basis of rulings 63 and 69 (d): the AI players follow one policy model and, at most once and for
good, change to a fixed alternative (a reference policy, "defunct", or an adversary, "evil");
whether the change has happened is part of the state.  The sign-flip forms are not defined.

* `PolicyModel.switching flag planned alt`: the policy model that reads the flag of the state:
  `alt` where the flag is set, `planned` elsewhere.  It is the policy-model form of
  `switchPolicy` of the Round domain.  When and how often the flag is set (at most once, for
  good, with a probability per unit of time) belongs to the form, as in `RoundModel.withSwitch`.
* `PolicyModel.adversary G t g`: the adversary of the aim `g` (ruling 69 (b)): all weight on the
  actions of least capability component `g`, divided by the tie rule `t`.
* `PolicyModel.switching_isModel`, `PolicyModel.switching_readsFst`,
  `PolicyModel.adversary_isModel`, `PolicyModel.adversary_readsFst`: the laws.
* `jointValue_adversary_le`: the adversary of an aim gives, at every state, the least capability
  component of that aim over all policy models of the AI players (the state-wise form of the
  minimum of ruling 69 (b); different aims have different minimisers, which is why the
  evaluation models are indexed by the aim).
* `bindingGainsNothing_switching`: the candidate theorem holds under a switching model whose two
  parts read the capability components only (a reference policy that may turn into the
  adversary of the aim is the leading case).
* `PolicyModel.switching_never`: with a flag that is never set the switching model is its first
  part.  So the switching basis of ruling 69 (d), whose first part is the planned policy,
  contains the planned basis, for which the candidate theorem fails
  (`Trial/Power/PolicyModelTree1.lean`).
-/

namespace SafeAgents

open EventGameForm

variable {S : GameSig} {X K D V Γ : Type}

/-- The **switching policy model** (rulings 69 (d) and 74 (c): the model "that might turn
harmful"): at a draw whose state has the flag set the alternative `alt` acts, elsewhere the
model `planned`.  The flag is a component of the state; that it is set at most once, for good
and with a given probability per unit of time is a property of the form, not of this model.

* `S`, `X`, `K`: the signature, states and scalars
* `V`: the values of the actions
* `flag`: whether the change has happened, read from the state
* `planned`: the policy model before the change
* `alt`: the policy model after the change (a reference policy or an adversary)

The result is the policy model `fun e y q => if flag y then alt e y q else planned e y q`. -/
def PolicyModel.switching (flag : X → Bool) (planned alt : PolicyModel S X K V) :
    PolicyModel S X K V := fun e y q => if flag y then alt e y q else planned e y q

/-- The **adversary of an aim** (ruling 69 (b): a worst case for each human and goal): the
policy model that puts all weight on the actions of least capability component `g` and divides
it by the tie rule.  It reads the capability components only.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[LinearOrder K]`: values are compared
* `G`: the event game form (it gives the menus)
* `t`: the tie rule
* `g`: the aim

The result is the policy model of the rule of least value applied to the component `g`. -/
def PolicyModel.adversary [LinearOrder K] (G : EventGameForm S X K D) (t : TieRule K S.A)
    (g : Γ) : PolicyModel S X K ((Γ → K) × K) :=
  PolicyModel.ofRule G (leastRule t) fun v => v.1 g

/-- The switching policy model obeys the laws of a policy model when its two parts do.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`: the values of the actions
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `flag`: whether the change has happened
* `planned`, `alt`: the policy models before and after the change
* `hp`, `ha`: `planned` and `alt` obey the laws of a policy model on `G`

The result is `(PolicyModel.switching flag planned alt).IsModel G`. -/
theorem PolicyModel.switching_isModel [Semiring K] [PartialOrder K]
    {G : EventGameForm S X K D} (flag : X → Bool) {planned alt : PolicyModel S X K V}
    (hp : planned.IsModel G) (ha : alt.IsModel G) :
    (PolicyModel.switching flag planned alt).IsModel G where
  onMenu e y q a h := by
    unfold PolicyModel.switching at h
    split_ifs at h
    · exact ha.onMenu e y q a h
    · exact hp.onMenu e y q a h
  reads e y q q' h := by
    unfold PolicyModel.switching
    split_ifs
    · exact ha.reads e y q q' h
    · exact hp.reads e y q q' h
  prob x d hd hne q := by
    unfold PolicyModel.switching
    split_ifs
    · exact ha.prob x d hd hne q
    · exact hp.prob x d hd hne q

/-- The switching policy model reads the first components only when its two parts do.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `V`, `W`: the two components of the values of the actions
* `G`: the event game form
* `flag`: whether the change has happened
* `planned`, `alt`: the policy models before and after the change
* `hp`, `ha`: `planned` and `alt` read the first components only

The result is `(PolicyModel.switching flag planned alt).ReadsFst G`. -/
theorem PolicyModel.switching_readsFst {W : Type} {G : EventGameForm S X K D} (flag : X → Bool)
    {planned alt : PolicyModel S X K (V × W)} (hp : planned.ReadsFst G) (ha : alt.ReadsFst G) :
    (PolicyModel.switching flag planned alt).ReadsFst G := by
  intro e y q q' h
  unfold PolicyModel.switching
  split_ifs
  · exact ha e y q q' h
  · exact hp e y q q' h

/-- With a flag that is never set, the switching policy model is its first part.

* `S`, `X`, `K`: the signature, states and scalars
* `V`: the values of the actions
* `planned`, `alt`: the policy models before and after the change

The result is `PolicyModel.switching (fun _ => false) planned alt = planned`. -/
theorem PolicyModel.switching_never (planned alt : PolicyModel S X K V) :
    PolicyModel.switching (fun _ => false) planned alt = planned := rfl

/-- The adversary of an aim obeys the laws of a policy model.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[LinearOrder K]`: weights are added, values are compared
* `G`: the event game form
* `t`: the tie rule
* `ht`: `t` obeys the laws of a tie rule
* `g`: the aim

The result is `(PolicyModel.adversary G t g).IsModel G`. -/
theorem PolicyModel.adversary_isModel [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    {t : TieRule K S.A} (ht : t.IsTie) (g : Γ) : (PolicyModel.adversary G t g).IsModel G :=
  PolicyModel.ofRule_isModel G (leastRule_isRule ht) _

/-- The adversary of an aim reads the capability components only.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[LinearOrder K]`: weights are added, values are compared
* `G`: the event game form
* `t`: the tie rule
* `ht`: `t` obeys the laws of a tie rule
* `g`: the aim

The result is `(PolicyModel.adversary G t g).ReadsFst G`. -/
theorem PolicyModel.adversary_readsFst [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    {t : TieRule K S.A} (ht : t.IsTie) (g : Γ) : (PolicyModel.adversary G t g).ReadsFst G :=
  fun _ _ _ _ h => (leastRule_isRule ht).reads _ _ _ fun a ha => congrFun (h a ha) g

/-- **Binding gains nothing under a switching model that does not read the aggregate**: when
power is evaluated under switching models whose two parts read the capability components only
(a reference policy that may turn into the adversary of the aim), the aggregate under the rule
of least value is at every state at most the aggregate under every other policy model.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: `K` is a linearly ordered semiring
* `[WaitWF D]`: the laws of waiting times have a notion of well-formedness
* `G`: the event game form
* `hG`: `G` is well-formed
* `J`: the data of the joint recursion
* `t`: the tie rule of the AI players' rule
* `ht`: `t` obeys the laws of a tie rule
* `flag`: whether the change has happened
* `ref`, `alt`: for each aim, the policy models before and after the change
* `href`, `halt`: they obey the laws of a policy model on `G`
* `hrefc`, `haltc`: they read the capability components only
* `path'`: the policy model to which the choices are bound
* `hpath'`: `path'` obeys the laws of a policy model on `G`
* `hσ`: the behaviour `J.σ g` is on the menu, for every aim `g`
* `hσ₀`: the behaviour `J.σ₀` is a policy at the draws of `G`
* `hκ₀`: no weight of the aggregate is negative
* `x`: the state

The result: the aggregate at `x` under the rule of least value is at most that under `path'`,
both with power evaluated under the switching models. -/
theorem bindingGainsNothing_switching [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} (hG : G.WF) (J : JointData S X K Γ) {t : TieRule K S.A}
    (ht : t.IsTie) (flag : X → Bool) {ref alt : Γ → PolicyModel S X K ((Γ → K) × K)}
    (href : ∀ g, (ref g).IsModel G) (halt : ∀ g, (alt g).IsModel G)
    (hrefc : ∀ g, (ref g).ReadsFst G) (haltc : ∀ g, (alt g).ReadsFst G)
    {path' : PolicyModel S X K ((Γ → K) × K)} (hpath' : path'.IsModel G)
    (hσ : ∀ g, (J.σ g).OnMenu G) (hσ₀ : J.σ₀.IsPolicyAtDraws G) (hκ₀ : ∀ m, 0 ≤ J.κ₀ m)
    (x : X) :
    (jointValue G J (fun g => PolicyModel.switching flag (ref g) (alt g))
        (PolicyModel.ofRule G (leastRule t) Prod.snd) x).2
      ≤ (jointValue G J (fun g => PolicyModel.switching flag (ref g) (alt g)) path' x).2 :=
  bindingGainsNothing hG J ht (fun g => PolicyModel.switching_isModel flag (href g) (halt g))
    (fun g => PolicyModel.switching_readsFst flag (hrefc g) (haltc g)) hpath' hσ hσ₀ hκ₀ x

/-- **The adversary of an aim minimises its capability component** (ruling 69 (b)): at every
state the capability component of the aim `g`, evaluated under the adversaries of the aims, is
at most the component evaluated under any other policy models.  Neither side depends on the
policy model that generates the path law.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: `K` is a linearly ordered semiring
* `[WaitWF D]`: the laws of waiting times have a notion of well-formedness
* `G`: the event game form
* `hG`: `G` is well-formed
* `J`: the data of the joint recursion
* `t`: the tie rule of the adversaries
* `ht`: `t` obeys the laws of a tie rule
* `eval'`: any other policy models under which capability is evaluated
* `path`, `path'`: the policy models for the path law on the two sides
* `he'`: every `eval' g` obeys the laws of a policy model on `G`
* `hpath`, `hpath'`: `path` and `path'` obey the laws of a policy model on `G`
* `hσ`: the behaviour `J.σ g` is a policy at the draws of `G`, for every aim `g`
* `hσ₀`: the behaviour `J.σ₀` is on the menu
* `hκ`: no weight of a capability component is negative
* `g`: the aim
* `x`: the state

The result: the capability component `g` at `x` under the adversaries is at most the component
`g` at `x` under `eval'`. -/
theorem jointValue_adversary_le [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} (hG : G.WF) (J : JointData S X K Γ) {t : TieRule K S.A}
    (ht : t.IsTie) {eval' : Γ → PolicyModel S X K ((Γ → K) × K)}
    {path path' : PolicyModel S X K ((Γ → K) × K)} (he' : ∀ g, (eval' g).IsModel G)
    (hpath : path.IsModel G) (hpath' : path'.IsModel G)
    (hσ : ∀ g, (J.σ g).IsPolicyAtDraws G) (hσ₀ : J.σ₀.OnMenu G) (hκ : ∀ g m, 0 ≤ J.κ g m)
    (g : Γ) (x : X) :
    (jointValue G J (fun g => PolicyModel.adversary G t g) path x).1 g
      ≤ (jointValue G J eval' path' x).1 g := by
  refine Staged.value_rel (T := jointStaged G J (fun g => PolicyModel.adversary G t g) path)
    (T' := jointStaged G J eval' path') (fun v v' => v.1 g ≤ v'.1 g)
    (fun v v' => v.1 g ≤ v'.1 g) (fun v v' => v.1 g ≤ v'.1 g) hG.rank_lt
    (jointStaged_local G J (fun g => PolicyModel.adversary_isModel G ht g) hpath
      (fun g => (hσ g).onMenu) hσ₀)
    (jointStaged_local G J he' hpath' (fun g => (hσ g).onMenu) hσ₀) ?_ ?_ ?_ _ _ x
  · intro x q q' h
    show jointCap G J x q g ≤ jointCap G J x q' g
    unfold jointCap
    exact add_le_add le_rfl (FinDist.domQB_expect_mono _ (hG.pre_nonneg x) _ _ h)
  · intro x p hd q q' h
    have hne := (hG.menu_ok x p hd).1
    simp only [jointStaged]
    split_ifs
    · show ((PolicyModel.adversary G t g p.1 p.2 q).expect fun a => (q a).1 g)
        ≤ (eval' g p.1 p.2 q').expect fun a => (q' a).1 g
      exact FinDist.expect_le_of_least
        ((PolicyModel.adversary_isModel G ht g).prob x p hd hne q) ((he' g).prob x p hd hne q')
        (fun a ha b hb => PolicyModel.ofRule_leastRule_chargesLeast G ht
          (fun v : (Γ → K) × K => v.1 g) p.1 p.2 q a ha b ((he' g).onMenu p.1 p.2 q' b hb))
        (fun b hb => h b ((he' g).onMenu p.1 p.2 q' b hb))
    · show ((J.σ g p.1 p.2).expect fun a => (q a).1 g)
        ≤ (J.σ g p.1 p.2).expect fun a => (q' a).1 g
      exact FinDist.domQB_expect_mono _ ((hσ g).prob x p hd hne).1 _ _
        fun a ha => h a ((hσ g).onMenu p.1 p.2 a ha)
  · intro x p hd a ha v v' h
    show ((G.land p.1 p.2 a).expect fun x' =>
        J.cm g ⟨x, p.1, p.2, a, x'⟩ + J.κ g ⟨x, p.1, p.2, a, x'⟩ * (v x').1 g)
      ≤ (G.land p.1 p.2 a).expect fun x' =>
        J.cm g ⟨x, p.1, p.2, a, x'⟩ + J.κ g ⟨x, p.1, p.2, a, x'⟩ * (v' x').1 g
    exact FinDist.domQB_expect_mono _ (hG.land_prob x p hd a ha).1 _ _ fun x' hx' =>
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (h x' hx') (hκ g _))

end SafeAgents
