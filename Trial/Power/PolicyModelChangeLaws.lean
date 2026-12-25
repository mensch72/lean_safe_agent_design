import Trial.Power.PolicyModelChange

/-!
# What the switching basis with a probability per unit of time does (trial; plan task 3.6)

Theorems on `switchValue` of `Trial/Power/PolicyModelChange.lean` (rulings 69 (d) and 74 (c)).

* `switchValue_after`: a component after the change is the capability under the alternative.
* `switchValue_never`: with probability 0 of a change the basis is the one without a change.

The candidate theorem and the comparison of alternatives are in
`Trial/Power/PolicyModelChangeBinding.lean`.
-/

namespace SafeAgents

open EventGameForm

variable {S : GameSig} {X K D Γ : Type}

/-- auxiliary: the action stage under the switching basis at a move of an AI player

* `S`, `X`, `K`, `D`, `Γ`: the signature, states, scalars, laws of waiting times and aims
* `[Semiring K]`: weights are added and multiplied
* `G`, `J`, `w`: the event game form, the data of the recursion, the weights of the change
* `planned`, `alt`, `path`: the policy models before and after the change and for the path law
* `x`, `e`, `y`: the state, the event and the state of the draw
* `h`: the owner of `e` is an AI player
* `q`: the values of the actions

The result is the pair of the means under `switchEval planned alt` and under `path`. -/
theorem switchStaged_act_ai [Semiring K] (G : EventGameForm S X K D) (J : JointData S X K Γ)
    (w : SwitchWeights S X K Γ) (planned alt : Γ → PolicyModel S X K ((Γ → K) × K))
    (path : PolicyModel S X K ((Γ → K) × K)) (x : X) (e : S.E) (y : X)
    (h : J.ai (S.owner e) = true) (q : S.A → (Bool × Γ → K) × K) :
    (switchStaged G J w planned alt path).act x e y q
      = (fun p => (switchEval planned alt p e y q).expect fun a => (q a).1 p,
          (path e y fun a => atFlag false (q a)).expect fun a => (q a).2) :=
  ite_eq_left h

/-- auxiliary: the action stage under the switching basis at a move of another player

* `S`, `X`, `K`, `D`, `Γ`: the signature, states, scalars, laws of waiting times and aims
* `[Semiring K]`: weights are added and multiplied
* `G`, `J`, `w`: the event game form, the data of the recursion, the weights of the change
* `planned`, `alt`, `path`: the policy models before and after the change and for the path law
* `x`, `e`, `y`: the state, the event and the state of the draw
* `h`: the owner of `e` is not an AI player
* `q`: the values of the actions

The result is the pair of the means under the behaviours `J.σ` and `J.σ₀`. -/
theorem switchStaged_act_other [Semiring K] (G : EventGameForm S X K D) (J : JointData S X K Γ)
    (w : SwitchWeights S X K Γ) (planned alt : Γ → PolicyModel S X K ((Γ → K) × K))
    (path : PolicyModel S X K ((Γ → K) × K)) (x : X) (e : S.E) (y : X)
    (h : ¬ J.ai (S.owner e) = true) (q : S.A → (Bool × Γ → K) × K) :
    (switchStaged G J w planned alt path).act x e y q
      = (fun p => (J.σ p.2 e y).expect fun a => (q a).1 p,
          (J.σ₀ e y).expect fun a => (q a).2) :=
  ite_eq_right h

/-- auxiliary: the action stage of the joint recursion at a move of an AI player

* `S`, `X`, `K`, `D`, `Γ`: the signature, states, scalars, laws of waiting times and aims
* `[Semiring K]`: weights are added and multiplied
* `G`, `J`: the event game form and the data of the recursion
* `eval`, `path`: the policy models for the capability components and for the path law
* `x`, `e`, `y`: the state, the event and the state of the draw
* `h`: the owner of `e` is an AI player
* `q`: the values of the actions

The result is the pair of the means under `eval` and under `path`. -/
theorem jointStaged_act_ai [Semiring K] (G : EventGameForm S X K D) (J : JointData S X K Γ)
    (eval : Γ → PolicyModel S X K ((Γ → K) × K)) (path : PolicyModel S X K ((Γ → K) × K)) (x : X)
    (e : S.E) (y : X) (h : J.ai (S.owner e) = true) (q : S.A → (Γ → K) × K) :
    (jointStaged G J eval path).act x e y q
      = (fun g => (eval g e y q).expect fun a => (q a).1 g,
          (path e y q).expect fun a => (q a).2) :=
  ite_eq_left h

/-- auxiliary: the action stage of the joint recursion at a move of another player

* `S`, `X`, `K`, `D`, `Γ`: the signature, states, scalars, laws of waiting times and aims
* `[Semiring K]`: weights are added and multiplied
* `G`, `J`: the event game form and the data of the recursion
* `eval`, `path`: the policy models for the capability components and for the path law
* `x`, `e`, `y`: the state, the event and the state of the draw
* `h`: the owner of `e` is not an AI player
* `q`: the values of the actions

The result is the pair of the means under the behaviours `J.σ` and `J.σ₀`. -/
theorem jointStaged_act_other [Semiring K] (G : EventGameForm S X K D) (J : JointData S X K Γ)
    (eval : Γ → PolicyModel S X K ((Γ → K) × K)) (path : PolicyModel S X K ((Γ → K) × K)) (x : X)
    (e : S.E) (y : X) (h : ¬ J.ai (S.owner e) = true) (q : S.A → (Γ → K) × K) :
    (jointStaged G J eval path).act x e y q
      = (fun g => (J.σ g e y).expect fun a => (q a).1 g,
          (J.σ₀ e y).expect fun a => (q a).2) :=
  ite_eq_right h

/-- **After the change the alternative acts for good**: the component `(true, g)` is the
capability of the aim `g` evaluated under the alternative, as in the joint recursion without a
flag, whatever the model before the change and the path law are.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `hG`: every move lowers the rank
* `J`: the data of the joint recursion
* `w`: the weights of the change
* `planned`, `alt`: for each aim, the policy models before and after the change
* `path`, `path'`: the policy models for the path law on the two sides
* `hpl`, `ha`, `hp`, `hp'`: the policy models obey the laws of a policy model on `G`
* `hac`: every `alt g` reads the capability components only
* `hσ`, `hσ₀`: the behaviours of the other players are on the menu
* `x`: the state
* `g`: the aim

The result: at `x` the component `(true, g)` of `switchValue G J w planned alt path` is the
component `g` of `jointValue G J alt path'`. -/
theorem switchValue_after [Semiring K] [PartialOrder K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) (J : JointData S X K Γ) (w : SwitchWeights S X K Γ)
    {planned alt : Γ → PolicyModel S X K ((Γ → K) × K)}
    {path path' : PolicyModel S X K ((Γ → K) × K)} (hpl : ∀ g, (planned g).IsModel G)
    (ha : ∀ g, (alt g).IsModel G) (hac : ∀ g, (alt g).ReadsFst G) (hp : path.IsModel G)
    (hp' : path'.IsModel G) (hσ : ∀ g, (J.σ g).OnMenu G) (hσ₀ : J.σ₀.OnMenu G) (x : X) (g : Γ) :
    (switchValue G J w planned alt path x).1 (true, g) = (jointValue G J alt path' x).1 g := by
  refine Staged.value_rel (T := switchStaged G J w planned alt path)
    (T' := jointStaged G J alt path') (fun v v' => ∀ g, v.1 (true, g) = v'.1 g)
    (fun v v' => ∀ g, v.1 (true, g) = v'.1 g) (fun v v' => ∀ g, v.1 (true, g) = v'.1 g) hG
    (switchStaged_local G J w hpl ha hp hσ hσ₀) (jointStaged_local G J ha hp' hσ hσ₀)
    ?_ ?_ ?_ _ _ x g
  · intro x q q' h g
    show (if G.isTerminal x then J.cont g x else 0)
        + ((G.pre x).expect fun p => (q p.1 p.2).1 (true, g))
      = (if G.isTerminal x then J.cont g x else 0) + (G.pre x).expect fun p => (q' p.1 p.2).1 g
    rw [expect_congr_charges (G.pre x) (fun p => (q p.1 p.2).1 (true, g))
      (fun p => (q' p.1 p.2).1 g) fun p hd => h p hd g]
  · intro x p _ q q' h g
    by_cases hai : J.ai (S.owner p.1) = true
    · rw [switchStaged_act_ai G J w planned alt path x p.1 p.2 hai,
        jointStaged_act_ai G J alt path' x p.1 p.2 hai]
      show ((alt g p.1 p.2 fun a => atFlag true (q a)).expect fun a => (q a).1 (true, g))
        = (alt g p.1 p.2 q').expect fun a => (q' a).1 g
      rw [hac g p.1 p.2 (fun a => atFlag true (q a)) q' fun a hm => funext fun g' => h a hm g']
      exact expect_congr_charges _ _ _ fun a hc => h a ((ha g).onMenu p.1 p.2 q' a hc) g
    · rw [switchStaged_act_other G J w planned alt path x p.1 p.2 hai,
        jointStaged_act_other G J alt path' x p.1 p.2 hai]
      exact expect_congr_charges _ _ _ fun a hc => h a (hσ g p.1 p.2 a hc) g
  · intro x p _ a _ v v' h g
    show ((G.land p.1 p.2 a).expect fun x' =>
        J.cm g ⟨x, p.1, p.2, a, x'⟩ + J.κ g ⟨x, p.1, p.2, a, x'⟩ * (v x').1 (true, g))
      = (G.land p.1 p.2 a).expect fun x' =>
        J.cm g ⟨x, p.1, p.2, a, x'⟩ + J.κ g ⟨x, p.1, p.2, a, x'⟩ * (v' x').1 g
    exact expect_congr_charges _ _ _ fun x' hx' => by rw [h x' hx' g]

/-- **No change, no difference**: with probability 0 of a change (`stay` is the whole weight of
the continuation and `leave` is 0) the components before the change and the aggregate are those
of the joint recursion without a flag.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `hG`: every move lowers the rank
* `J`: the data of the joint recursion
* `w`: the weights of the change
* `hstay`, `hleave`: `w.stay g m = J.κ g m` and `w.leave g m = 0`
* `planned`, `alt`: for each aim, the policy models before and after the change
* `path`: the policy model that generates the path law
* `hpl`, `ha`, `hp`: the policy models obey the laws of a policy model on `G`
* `hσ`, `hσ₀`: the behaviours of the other players are on the menu
* `x`: the state

The result is `atFlag false (switchValue G J w planned alt path x) = jointValue G J planned path x`.
-/
theorem switchValue_never [Semiring K] [PartialOrder K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) (J : JointData S X K Γ) (w : SwitchWeights S X K Γ)
    (hstay : ∀ g m, w.stay g m = J.κ g m) (hleave : ∀ g m, w.leave g m = 0)
    {planned alt : Γ → PolicyModel S X K ((Γ → K) × K)}
    {path : PolicyModel S X K ((Γ → K) × K)} (hpl : ∀ g, (planned g).IsModel G)
    (ha : ∀ g, (alt g).IsModel G) (hp : path.IsModel G) (hσ : ∀ g, (J.σ g).OnMenu G)
    (hσ₀ : J.σ₀.OnMenu G) (x : X) :
    atFlag false (switchValue G J w planned alt path x) = jointValue G J planned path x := by
  refine Staged.value_rel (T := switchStaged G J w planned alt path)
    (T' := jointStaged G J planned path) (fun v v' => atFlag false v = v')
    (fun v v' => atFlag false v = v') (fun v v' => atFlag false v = v') hG
    (switchStaged_local G J w hpl ha hp hσ hσ₀) (jointStaged_local G J hpl hp hσ hσ₀)
    ?_ ?_ ?_ _ _ x
  · intro x q q' h
    have hc : (fun g => jointCap G J.flagged x q (false, g)) = jointCap G J x q' :=
      funext fun g => by
        show (if G.isTerminal x then J.cont g x else 0)
            + ((G.pre x).expect fun p => (q p.1 p.2).1 (false, g))
          = (if G.isTerminal x then J.cont g x else 0) + (G.pre x).expect fun p => (q' p.1 p.2).1 g
        rw [expect_congr_charges (G.pre x) (fun p => (q p.1 p.2).1 (false, g))
          (fun p => (q' p.1 p.2).1 g) fun p hd => congrFun (congrArg Prod.fst (h p hd)) g]
    show ((fun g => jointCap G J.flagged x q (false, g)),
        J.F x (fun g => jointCap G J.flagged x q (false, g))
          + (G.pre x).expect fun p => (q p.1 p.2).2)
      = (jointCap G J x q', J.F x (jointCap G J x q') + (G.pre x).expect fun p => (q' p.1 p.2).2)
    rw [hc, expect_congr_charges (G.pre x) (fun p => (q p.1 p.2).2) (fun p => (q' p.1 p.2).2)
      fun p hd => congrArg Prod.snd (h p hd)]
  · intro x p _ q q' h
    by_cases hai : J.ai (S.owner p.1) = true
    · rw [switchStaged_act_ai G J w planned alt path x p.1 p.2 hai,
        jointStaged_act_ai G J planned path x p.1 p.2 hai]
      refine Prod.ext (funext fun g => ?_) ?_
      · show ((planned g p.1 p.2 fun a => atFlag false (q a)).expect fun a => (q a).1 (false, g))
          = (planned g p.1 p.2 q').expect fun a => (q' a).1 g
        rw [(hpl g).reads p.1 p.2 (fun a => atFlag false (q a)) q' h]
        exact expect_congr_charges _ _ _ fun a hc =>
          congrFun (congrArg Prod.fst (h a ((hpl g).onMenu p.1 p.2 q' a hc))) g
      · show ((path p.1 p.2 fun a => atFlag false (q a)).expect fun a => (q a).2)
          = (path p.1 p.2 q').expect fun a => (q' a).2
        rw [hp.reads p.1 p.2 (fun a => atFlag false (q a)) q' h]
        exact expect_congr_charges _ _ _ fun a hc =>
          congrArg Prod.snd (h a (hp.onMenu p.1 p.2 q' a hc))
    · rw [switchStaged_act_other G J w planned alt path x p.1 p.2 hai,
        jointStaged_act_other G J planned path x p.1 p.2 hai]
      refine Prod.ext (funext fun g => ?_) ?_
      · exact expect_congr_charges _ _ _ fun a hc =>
          congrFun (congrArg Prod.fst (h a (hσ g p.1 p.2 a hc))) g
      · exact expect_congr_charges _ _ _ fun a hc => congrArg Prod.snd (h a (hσ₀ p.1 p.2 a hc))
  · intro x p _ a _ v v' h
    refine Prod.ext (funext fun g => ?_) ?_
    · show ((G.land p.1 p.2 a).expect fun x' => J.cm g ⟨x, p.1, p.2, a, x'⟩
          + (w.stay g ⟨x, p.1, p.2, a, x'⟩ * (v x').1 (false, g)
            + w.leave g ⟨x, p.1, p.2, a, x'⟩ * (v x').1 (true, g)))
        = (G.land p.1 p.2 a).expect fun x' =>
          J.cm g ⟨x, p.1, p.2, a, x'⟩ + J.κ g ⟨x, p.1, p.2, a, x'⟩ * (v' x').1 g
      exact expect_congr_charges _ _ _ fun x' hx' => by
        rw [hstay, hleave, zero_mul, add_zero, ← h x' hx']; rfl
    · show ((G.land p.1 p.2 a).expect fun x' => J.κ₀ ⟨x, p.1, p.2, a, x'⟩ * (v x').2)
        = (G.land p.1 p.2 a).expect fun x' => J.κ₀ ⟨x, p.1, p.2, a, x'⟩ * (v' x').2
      exact expect_congr_charges _ _ _ fun x' hx' => by rw [← h x' hx']; rfl

end SafeAgents
