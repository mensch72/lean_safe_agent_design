import Trial.Power.PolicyModelJoint

/-!
# Binding later choices gains nothing (trial; plan task 3.6, the candidate theorem)

The candidate theorem of decision 13 and ruling 63, proved on the joint backward induction of
`Trial/Power/PolicyModelJoint.lean` (aggregate stage linear: ρ = 1).

* `jointValue_fst_eq`: if every policy model under which capability is evaluated reads the
  capability components only (it does not read the aggregate, hence not the planned policy),
  then the capability components do not depend on the policy model that generates the path law.
  The per-state term of the aggregate is then a fixed function of the state.
* `jointValue_least_le`: under the same hypothesis, a path model that charges only actions of
  least aggregate (the rule at β_r = ∞, with any tie rule) gives at every state an aggregate
  that is at most the aggregate under every other path model.  Since the aggregate is a cost
  (`2 ^ (-L)` in the paper), no other policy of the AI players does better at any state: an
  ordinary Markov decision problem, by backward induction.
* `bindingGainsNothing`: the same for the rule of least value with a tie rule;
  `bindingGainsNothing_of_ignoresMetrics`: the case in the wording of the plan (the policy model
  under which power is evaluated does not depend on the metrics).

"Binding" here is any other policy model on the same form: a fixed policy at later states, a
policy supported on a part of the menu, another tie rule, a soft rule.  The hypothesis covers the
passive basis and the adversarial basis of capability; it excludes the planned basis
(`eval g = path`), for which the statement fails (Tree 1 of the note on dynamic consistency).
No sign condition on the per-state term is needed; the weights `κ₀` of the aggregate must not be
negative.
-/

namespace SafeAgents

open EventGameForm

variable {S : GameSig} {X K D Γ : Type}

/-- The capability components of the draw stage do not depend on the path model, and agree for
two assignments of values whose capability components agree at the charged draws.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `J`: the data of the joint recursion
* `eval`: the policy models under which capability is evaluated
* `path`, `path'`: two policy models for the path law
* `x`: the state
* `q`, `q'`: two assignments of values to the draws
* `h`: the capability components of `q` and `q'` agree at the charged draws

The result: the first components of the two draw stages at `x` are equal. -/
theorem jointStaged_draw_fst [Semiring K] (G : EventGameForm S X K D) (J : JointData S X K Γ)
    (eval : Γ → PolicyModel S X K ((Γ → K) × K)) (path path' : PolicyModel S X K ((Γ → K) × K))
    (x : X) {q q' : S.E → X → (Γ → K) × K}
    (h : ∀ p, (G.pre x).Charges p → (q p.1 p.2).1 = (q' p.1 p.2).1) :
    ((jointStaged G J eval path).draw x q).1 = ((jointStaged G J eval path').draw x q').1 := by
  show jointCap G J x q = jointCap G J x q'
  funext g
  unfold jointCap
  rw [expect_congr_charges (G.pre x) (fun p => (q p.1 p.2).1 g) (fun p => (q' p.1 p.2).1 g)
    fun p hp => congrFun (h p hp) g]

/-- The capability components of the action stage do not depend on the path model when the
evaluation models read the capability components only, and agree for two assignments of values
whose capability components agree on the menu.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `J`: the data of the joint recursion
* `eval`: the policy models under which capability is evaluated
* `path`, `path'`: two policy models for the path law
* `he`: every `eval g` obeys the laws of a policy model on `G`
* `hcap`: every `eval g` reads the capability components only
* `hσ`: the behaviour `J.σ g` is on the menu, for every aim `g`
* `x`: the state before the draw
* `e`, `y`: the event and the state of the draw
* `q`, `q'`: two assignments of values to the actions
* `h`: the capability components of `q` and `q'` agree on the menu

The result: the first components of the two action stages are equal. -/
theorem jointStaged_act_fst [Semiring K] [PartialOrder K] (G : EventGameForm S X K D)
    (J : JointData S X K Γ) {eval : Γ → PolicyModel S X K ((Γ → K) × K)}
    (path path' : PolicyModel S X K ((Γ → K) × K)) (he : ∀ g, (eval g).IsModel G)
    (hcap : ∀ g, (eval g).ReadsFst G) (hσ : ∀ g, (J.σ g).OnMenu G) (x : X) (e : S.E) (y : X)
    {q q' : S.A → (Γ → K) × K} (h : ∀ a ∈ G.menuAt e y, (q a).1 = (q' a).1) :
    ((jointStaged G J eval path).act x e y q).1
      = ((jointStaged G J eval path').act x e y q').1 := by
  simp only [jointStaged]
  split_ifs
  · funext g
    show ((eval g e y q).expect fun a => (q a).1 g) = (eval g e y q').expect fun a => (q' a).1 g
    rw [hcap g e y q q' h]
    exact expect_congr_charges _ _ _ fun a ha => congrFun (h a ((he g).onMenu e y q' a ha)) g
  · funext g
    show ((J.σ g e y).expect fun a => (q a).1 g) = (J.σ g e y).expect fun a => (q' a).1 g
    exact expect_congr_charges _ _ _ fun a ha => congrFun (h a (hσ g e y a ha)) g

/-- The capability components of the landing stage do not depend on the path model, and agree
for two assignments of values whose capability components agree at the charged landing states.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `J`: the data of the joint recursion
* `eval`: the policy models under which capability is evaluated
* `path`, `path'`: two policy models for the path law
* `x`: the state before the draw
* `e`, `y`: the event and the state of the draw
* `a`: the action
* `v`, `v'`: two assignments of values to the states
* `h`: the capability components of `v` and `v'` agree at the charged landing states

The result: the first components of the two landing stages are equal. -/
theorem jointStaged_land_fst [Semiring K] (G : EventGameForm S X K D) (J : JointData S X K Γ)
    (eval : Γ → PolicyModel S X K ((Γ → K) × K)) (path path' : PolicyModel S X K ((Γ → K) × K))
    (x : X) (e : S.E) (y : X) (a : S.A) {v v' : X → (Γ → K) × K}
    (h : ∀ x', (G.land e y a).Charges x' → (v x').1 = (v' x').1) :
    ((jointStaged G J eval path).land x e y a v).1
      = ((jointStaged G J eval path').land x e y a v').1 := by
  funext g
  show ((G.land e y a).expect fun x' =>
      J.cm g ⟨x, e, y, a, x'⟩ + J.κ g ⟨x, e, y, a, x'⟩ * (v x').1 g)
    = (G.land e y a).expect fun x' =>
      J.cm g ⟨x, e, y, a, x'⟩ + J.κ g ⟨x, e, y, a, x'⟩ * (v' x').1 g
  exact expect_congr_charges _ _ _ fun x' hx' => by rw [h x' hx']

/-- **Capability does not depend on the path model** when the policy models under which it is
evaluated read the capability components only: the capability components of the joint value are
the same for every policy model that generates the path law.  This is the step "power is then a
fixed function of the state" of ruling 63.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[PartialOrder K]`: weights are added and compared with 0
* `G`: the event game form
* `hG`: the rank law of `G`: every move lowers the rank
* `J`: the data of the joint recursion
* `eval`: the policy models under which capability is evaluated
* `path`, `path'`: two policy models for the path law
* `he`: every `eval g` obeys the laws of a policy model on `G`
* `hcap`: every `eval g` reads the capability components only
* `hpath`, `hpath'`: `path` and `path'` obey the laws of a policy model on `G`
* `hσ`, `hσ₀`: the behaviour of the other players is on the menu
* `x`: the state

The result: the capability components of `jointValue G J eval path` and of
`jointValue G J eval path'` at `x` are equal. -/
theorem jointValue_fst_eq [Semiring K] [PartialOrder K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) (J : JointData S X K Γ) {eval : Γ → PolicyModel S X K ((Γ → K) × K)}
    {path path' : PolicyModel S X K ((Γ → K) × K)} (he : ∀ g, (eval g).IsModel G)
    (hcap : ∀ g, (eval g).ReadsFst G) (hpath : path.IsModel G) (hpath' : path'.IsModel G)
    (hσ : ∀ g, (J.σ g).OnMenu G) (hσ₀ : J.σ₀.OnMenu G) (x : X) :
    (jointValue G J eval path x).1 = (jointValue G J eval path' x).1 :=
  Staged.value_rel (T := jointStaged G J eval path) (T' := jointStaged G J eval path')
    (fun v v' => v.1 = v'.1) (fun v v' => v.1 = v'.1) (fun v v' => v.1 = v'.1) hG
    (jointStaged_local G J he hpath hσ hσ₀) (jointStaged_local G J he hpath' hσ hσ₀)
    (fun x _ _ h => jointStaged_draw_fst G J eval path path' x h)
    (fun x p _ _ _ h => jointStaged_act_fst G J path path' he hcap hσ x p.1 p.2 h)
    (fun x p _ a _ _ _ h => jointStaged_land_fst G J eval path path' x p.1 p.2 a h)
    _ _ x

/-- **The path model of least aggregate is best at every state** (the candidate theorem of
ruling 63, in the form of a Markov decision problem): when the policy models under which
capability is evaluated read the capability components only, a path model that charges only
actions of least aggregate gives the same capability components as, and an aggregate at most
that of, every other path model.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `[WaitWF D]`: the laws of waiting times have a notion of well-formedness
* `G`: the event game form
* `hG`: `G` is well-formed
* `J`: the data of the joint recursion
* `eval`: the policy models under which capability is evaluated
* `path`: the path model that charges only actions of least aggregate
* `path'`: any other path model
* `he`: every `eval g` obeys the laws of a policy model on `G`
* `hcap`: every `eval g` reads the capability components only
* `hpath`: `path` obeys the laws of a policy model on `G`
* `hleast`: `path` charges only actions of least aggregate on the menu
* `hpath'`: `path'` obeys the laws of a policy model on `G`
* `hσ`: the behaviour `J.σ g` is on the menu, for every aim `g`
* `hσ₀`: the behaviour `J.σ₀` is a policy at the draws of `G`
* `hκ₀`: no weight of the aggregate is negative
* `x`: the state

The result: at `x` the capability components under `path` and `path'` are equal, and the
aggregate under `path` is at most the aggregate under `path'`. -/
theorem jointValue_least_le [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} (hG : G.WF) (J : JointData S X K Γ)
    {eval : Γ → PolicyModel S X K ((Γ → K) × K)}
    {path path' : PolicyModel S X K ((Γ → K) × K)} (he : ∀ g, (eval g).IsModel G)
    (hcap : ∀ g, (eval g).ReadsFst G) (hpath : path.IsModel G)
    (hleast : path.ChargesLeast G Prod.snd) (hpath' : path'.IsModel G)
    (hσ : ∀ g, (J.σ g).OnMenu G) (hσ₀ : J.σ₀.IsPolicyAtDraws G) (hκ₀ : ∀ m, 0 ≤ J.κ₀ m)
    (x : X) :
    (jointValue G J eval path x).1 = (jointValue G J eval path' x).1 ∧
      (jointValue G J eval path x).2 ≤ (jointValue G J eval path' x).2 := by
  refine Staged.value_rel (T := jointStaged G J eval path) (T' := jointStaged G J eval path')
    (fun v v' => v.1 = v'.1 ∧ v.2 ≤ v'.2) (fun v v' => v.1 = v'.1 ∧ v.2 ≤ v'.2)
    (fun v v' => v.1 = v'.1 ∧ v.2 ≤ v'.2) hG.rank_lt
    (jointStaged_local G J he hpath hσ hσ₀.onMenu)
    (jointStaged_local G J he hpath' hσ hσ₀.onMenu) ?_ ?_ ?_ _ _ x
  · intro x q q' h
    have hc := jointStaged_draw_fst G J eval path path' x fun p hd => (h p hd).1
    refine ⟨hc, ?_⟩
    have hc' : jointCap G J x q = jointCap G J x q' := hc
    show J.F x (jointCap G J x q) + ((G.pre x).expect fun p => (q p.1 p.2).2)
      ≤ J.F x (jointCap G J x q') + (G.pre x).expect fun p => (q' p.1 p.2).2
    rw [hc']
    exact add_le_add le_rfl
      (FinDist.domQB_expect_mono _ (hG.pre_nonneg x) _ _ fun p hd => (h p hd).2)
  · intro x p hd q q' h
    refine ⟨jointStaged_act_fst G J path path' he hcap hσ x p.1 p.2 fun a ha => (h a ha).1, ?_⟩
    have hne := (hG.menu_ok x p hd).1
    simp only [jointStaged]
    split_ifs
    · exact FinDist.expect_le_of_least (hpath.prob x p hd hne q) (hpath'.prob x p hd hne q')
        (fun a ha b hb => hleast p.1 p.2 q a ha b (hpath'.onMenu p.1 p.2 q' b hb))
        (fun b hb => (h b (hpath'.onMenu p.1 p.2 q' b hb)).2)
    · exact FinDist.domQB_expect_mono _ (hσ₀.prob x p hd hne).1 _ _
        fun a ha => (h a (hσ₀.onMenu p.1 p.2 a ha)).2
  · intro x p hd a ha v v' h
    refine ⟨jointStaged_land_fst G J eval path path' x p.1 p.2 a fun x' hx' => (h x' hx').1, ?_⟩
    show ((G.land p.1 p.2 a).expect fun x' => J.κ₀ ⟨x, p.1, p.2, a, x'⟩ * (v x').2)
      ≤ (G.land p.1 p.2 a).expect fun x' => J.κ₀ ⟨x, p.1, p.2, a, x'⟩ * (v' x').2
    exact FinDist.domQB_expect_mono _ (hG.land_prob x p hd a ha).1 _ _ fun x' hx' =>
      mul_le_mul_of_nonneg_left (h x' hx').2 (hκ₀ _)

/-- **Binding the later choices of the AI players gains nothing** (the candidate theorem of
decision 13 and ruling 63; ρ = 1, β_r = ∞): when power is evaluated under policy models that
read the capability components only, the aggregate under the rule of least value, with any tie
rule, is at every state at most the aggregate under every other policy model of the AI players
on the same form.  The aggregate is a cost, so replacing the rule at later states by anything
else does not lower it.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: `K` is a linearly ordered semiring
* `[WaitWF D]`: the laws of waiting times have a notion of well-formedness
* `G`: the event game form
* `hG`: `G` is well-formed
* `J`: the data of the joint recursion
* `t`: the tie rule
* `ht`: `t` obeys the laws of a tie rule
* `eval`: the policy models under which capability is evaluated
* `he`: every `eval g` obeys the laws of a policy model on `G`
* `hcap`: every `eval g` reads the capability components only
* `path'`: the policy model to which the choices are bound
* `hpath'`: `path'` obeys the laws of a policy model on `G`
* `hσ`: the behaviour `J.σ g` is on the menu, for every aim `g`
* `hσ₀`: the behaviour `J.σ₀` is a policy at the draws of `G`
* `hκ₀`: no weight of the aggregate is negative
* `x`: the state

The result: the aggregate at `x` under the rule of least value applied to the aggregate is at
most the aggregate at `x` under `path'`. -/
theorem bindingGainsNothing [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} (hG : G.WF) (J : JointData S X K Γ) {t : TieRule K S.A}
    (ht : t.IsTie) {eval : Γ → PolicyModel S X K ((Γ → K) × K)} (he : ∀ g, (eval g).IsModel G)
    (hcap : ∀ g, (eval g).ReadsFst G) {path' : PolicyModel S X K ((Γ → K) × K)}
    (hpath' : path'.IsModel G) (hσ : ∀ g, (J.σ g).OnMenu G) (hσ₀ : J.σ₀.IsPolicyAtDraws G)
    (hκ₀ : ∀ m, 0 ≤ J.κ₀ m) (x : X) :
    (jointValue G J eval (PolicyModel.ofRule G (leastRule t) Prod.snd) x).2
      ≤ (jointValue G J eval path' x).2 :=
  (jointValue_least_le hG J he hcap (PolicyModel.ofRule_isModel G (leastRule_isRule ht) Prod.snd)
    (PolicyModel.ofRule_leastRule_chargesLeast G ht Prod.snd) hpath' hσ hσ₀ hκ₀ x).2

/-- The candidate theorem in the wording of the plan: binding gains nothing when the policy
models under which power is evaluated **do not depend on the metrics**.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: `K` is a linearly ordered semiring
* `[WaitWF D]`: the laws of waiting times have a notion of well-formedness
* `G`: the event game form
* `hG`: `G` is well-formed
* `J`: the data of the joint recursion
* `t`: the tie rule
* `ht`: `t` obeys the laws of a tie rule
* `eval`: the policy models under which capability is evaluated
* `he`: every `eval g` obeys the laws of a policy model on `G`
* `hign`: no `eval g` depends on the metrics
* `path'`: the policy model to which the choices are bound
* `hpath'`: `path'` obeys the laws of a policy model on `G`
* `hσ`: the behaviour `J.σ g` is on the menu, for every aim `g`
* `hσ₀`: the behaviour `J.σ₀` is a policy at the draws of `G`
* `hκ₀`: no weight of the aggregate is negative
* `x`: the state

The result: the aggregate at `x` under the rule of least value applied to the aggregate is at
most the aggregate at `x` under `path'`. -/
theorem bindingGainsNothing_of_ignoresMetrics [Semiring K] [LinearOrder K] [IsOrderedRing K]
    [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (J : JointData S X K Γ)
    {t : TieRule K S.A} (ht : t.IsTie) {eval : Γ → PolicyModel S X K ((Γ → K) × K)}
    (he : ∀ g, (eval g).IsModel G) (hign : ∀ g, (eval g).IgnoresMetrics)
    {path' : PolicyModel S X K ((Γ → K) × K)} (hpath' : path'.IsModel G)
    (hσ : ∀ g, (J.σ g).OnMenu G) (hσ₀ : J.σ₀.IsPolicyAtDraws G) (hκ₀ : ∀ m, 0 ≤ J.κ₀ m)
    (x : X) :
    (jointValue G J eval (PolicyModel.ofRule G (leastRule t) Prod.snd) x).2
      ≤ (jointValue G J eval path' x).2 :=
  bindingGainsNothing hG J ht he (fun g => (hign g).readsFst G) hpath' hσ hσ₀ hκ₀ x

end SafeAgents
