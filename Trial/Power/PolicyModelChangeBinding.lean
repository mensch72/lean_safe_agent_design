import Trial.Power.PolicyModelChangeLaws

/-!
# Trial: Binding gains nothing if the policy may turn harmful; the adversary is the worst change

Theorems on `switchValue` of `Trial/Power/PolicyModelChange.lean`, the switching basis with a
probability of the change per unit of time (rulings 69 (d) and 74 (c)).

* `bindingGainsNothing_change`: the candidate theorem of decision 13 under the switching basis,
  for models before and after the change that read the capability components only.
* `switchValue_adversary_le`: when the policy before the change reads no metric, the adversary of
  the aim is the worst alternative: it gives the least capability, before and after the change.
* `switchValue_adversary_le_planned`: a possible change to the adversary never raises capability.

For the planned policy before the change the candidate theorem fails also with a positive
probability of a change: `Trial/Power/PolicyModelTree1Change.lean`.
-/

namespace SafeAgents

open EventGameForm

variable {S : GameSig} {X K D Γ : Type}

/-- **Binding gains nothing under the switching basis** (decision 13; ρ = 1, β_r = ∞) when the
models before and after the change read the capability components only: the aggregate under the
rule of least value is at every state at most the aggregate under every other policy model.  The
change may have any probability per unit of time.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: `K` is a linearly ordered semiring
* `[WaitWF D]`: the laws of waiting times have a notion of well-formedness
* `G`: the event game form
* `hG`: `G` is well-formed
* `J`: the data of the joint recursion
* `w`: the weights of the change
* `t`: the tie rule of the AI players' rule
* `ht`: `t` obeys the laws of a tie rule
* `planned`, `alt`: for each aim, the policy models before and after the change
* `hpl`, `ha`: they obey the laws of a policy model on `G`
* `hplc`, `hac`: they read the capability components only
* `path'`: the policy model to which the choices are bound
* `hpath'`: `path'` obeys the laws of a policy model on `G`
* `hσ`: the behaviour `J.σ g` is on the menu, for every aim `g`
* `hσ₀`: the behaviour `J.σ₀` is a policy at the draws of `G`
* `hκ₀`: no weight of the aggregate is negative
* `x`: the state

The result: the aggregate at `x` under the rule of least value is at most that under `path'`. -/
theorem bindingGainsNothing_change [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} (hG : G.WF) (J : JointData S X K Γ) (w : SwitchWeights S X K Γ)
    {t : TieRule K S.A} (ht : t.IsTie) {planned alt : Γ → PolicyModel S X K ((Γ → K) × K)}
    (hpl : ∀ g, (planned g).IsModel G) (ha : ∀ g, (alt g).IsModel G)
    (hplc : ∀ g, (planned g).ReadsFst G) (hac : ∀ g, (alt g).ReadsFst G)
    {path' : PolicyModel S X K ((Γ → K) × K)} (hpath' : path'.IsModel G)
    (hσ : ∀ g, (J.σ g).OnMenu G) (hσ₀ : J.σ₀.IsPolicyAtDraws G) (hκ₀ : ∀ m, 0 ≤ J.κ₀ m)
    (x : X) :
    (switchValue G J w planned alt (PolicyModel.ofRule G (leastRule t) Prod.snd) x).2
      ≤ (switchValue G J w planned alt path' x).2 := by
  have hrule : (PolicyModel.ofRule G (leastRule t) Prod.snd :
      PolicyModel S X K ((Γ → K) × K)).IsModel G :=
    PolicyModel.ofRule_isModel G (leastRule_isRule ht) Prod.snd
  have hev := switchEval_isModel hpl ha
  have hevc : ∀ p, (switchEval planned alt p).ReadsFst G
    | (true, g) => fun e y _ _ h => hac g e y _ _ fun a hm => funext fun g' =>
        congrFun (h a hm) (true, g')
    | (false, g) => fun e y _ _ h => hplc g e y _ _ fun a hm => funext fun g' =>
        congrFun (h a hm) (false, g')
  have hσf : ∀ p, (J.flagged.σ p).OnMenu G := fun p => hσ p.2
  refine (Staged.value_rel
    (T := switchStaged G J w planned alt (PolicyModel.ofRule G (leastRule t) Prod.snd))
    (T' := switchStaged G J w planned alt path') (fun v v' => v.1 = v'.1 ∧ v.2 ≤ v'.2)
    (fun v v' => v.1 = v'.1 ∧ v.2 ≤ v'.2) (fun v v' => v.1 = v'.1 ∧ v.2 ≤ v'.2) hG.rank_lt
    (switchStaged_local G J w hpl ha hrule hσ hσ₀.onMenu)
    (switchStaged_local G J w hpl ha hpath' hσ hσ₀.onMenu) ?_ ?_ ?_ _ _ x).2
  · intro x q q' h
    have hc : jointCap G J.flagged x q = jointCap G J.flagged x q' :=
      jointStaged_draw_fst G J.flagged (switchEval planned alt) (path'.atFlag false)
        (path'.atFlag false) x fun p hd => (h p hd).1
    refine ⟨hc, ?_⟩
    show J.flagged.F x (jointCap G J.flagged x q) + ((G.pre x).expect fun p => (q p.1 p.2).2)
      ≤ J.flagged.F x (jointCap G J.flagged x q') + (G.pre x).expect fun p => (q' p.1 p.2).2
    rw [hc]
    exact add_le_add le_rfl
      (FinDist.domQB_expect_mono _ (hG.pre_nonneg x) _ _ fun p hd => (h p hd).2)
  · intro x p hd q q' h
    have hne := (hG.menu_ok x p hd).1
    refine ⟨jointStaged_act_fst G J.flagged _ _ hev hevc hσf x p.1 p.2 fun a hm => (h a hm).1, ?_⟩
    by_cases hai : J.ai (S.owner p.1) = true
    · rw [switchStaged_act_ai G J w planned alt _ x p.1 p.2 hai,
        switchStaged_act_ai G J w planned alt path' x p.1 p.2 hai]
      exact FinDist.expect_le_of_least (hrule.prob x p hd hne _) (hpath'.prob x p hd hne _)
        (fun a hm b hb => PolicyModel.ofRule_leastRule_chargesLeast G ht Prod.snd p.1 p.2
          (fun a => atFlag false (q a)) a hm b (hpath'.onMenu p.1 p.2 _ b hb))
        (fun b hb => (h b (hpath'.onMenu p.1 p.2 _ b hb)).2)
    · rw [switchStaged_act_other G J w planned alt _ x p.1 p.2 hai,
        switchStaged_act_other G J w planned alt path' x p.1 p.2 hai]
      exact FinDist.domQB_expect_mono _ (hσ₀.prob x p hd hne).1 _ _
        fun a hm => (h a (hσ₀.onMenu p.1 p.2 a hm)).2
  · intro x p hd a hm v v' h
    refine ⟨funext fun k => ?_, ?_⟩
    · show ((G.land p.1 p.2 a).expect fun x' =>
          J.cm k.2 ⟨x, p.1, p.2, a, x'⟩ + switchNext J w ⟨x, p.1, p.2, a, x'⟩ (v x') k)
        = (G.land p.1 p.2 a).expect fun x' =>
          J.cm k.2 ⟨x, p.1, p.2, a, x'⟩ + switchNext J w ⟨x, p.1, p.2, a, x'⟩ (v' x') k
      refine expect_congr_charges _ _ _ fun x' hx' => ?_
      obtain ⟨b, g⟩ := k
      cases b <;> simp only [switchNext, (h x' hx').1]
    · show ((G.land p.1 p.2 a).expect fun x' => J.κ₀ ⟨x, p.1, p.2, a, x'⟩ * (v x').2)
        ≤ (G.land p.1 p.2 a).expect fun x' => J.κ₀ ⟨x, p.1, p.2, a, x'⟩ * (v' x').2
      exact FinDist.domQB_expect_mono _ (hG.land_prob x p hd a hm).1 _ _ fun x' hx' =>
        mul_le_mul_of_nonneg_left (h x' hx').2 (hκ₀ _)

/-- **The adversary of the aim is the worst alternative** (ruling 69 (b) and (d)): when the policy
before the change reads no metric, the capability components of the aim `g`, before and after the
change, are least if the alternative is the adversary of the aim.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: `K` is a linearly ordered semiring
* `[WaitWF D]`: the laws of waiting times have a notion of well-formedness
* `G`: the event game form
* `hG`: `G` is well-formed
* `J`: the data of the joint recursion
* `w`: the weights of the change
* `t`: the tie rule of the adversaries
* `ht`: `t` obeys the laws of a tie rule
* `planned`: for each aim, the policy model before the change
* `hpl`, `hign`: it obeys the laws of a policy model on `G` and reads no metric
* `alt'`: any other alternatives
* `ha'`: they obey the laws of a policy model on `G`
* `path`, `path'`: the policy models for the path law on the two sides
* `hpath`, `hpath'`: they obey the laws of a policy model on `G`
* `hσ`: the behaviour `J.σ g` is a policy at the draws of `G`, for every aim `g`
* `hσ₀`: the behaviour `J.σ₀` is on the menu
* `hκ`, `hstay`, `hleave`: no weight of a capability component is negative
* `x`: the state
* `g`: the aim
* `b`: whether the change has happened

The result: the component `(b, g)` at `x` with the adversaries as alternatives is at most the
component `(b, g)` at `x` with the alternatives `alt'`. -/
theorem switchValue_adversary_le [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} (hG : G.WF) (J : JointData S X K Γ) (w : SwitchWeights S X K Γ)
    {t : TieRule K S.A} (ht : t.IsTie) {planned alt' : Γ → PolicyModel S X K ((Γ → K) × K)}
    (hpl : ∀ g, (planned g).IsModel G) (hign : ∀ g, (planned g).IgnoresMetrics)
    (ha' : ∀ g, (alt' g).IsModel G) {path path' : PolicyModel S X K ((Γ → K) × K)}
    (hpath : path.IsModel G) (hpath' : path'.IsModel G) (hσ : ∀ g, (J.σ g).IsPolicyAtDraws G)
    (hσ₀ : J.σ₀.OnMenu G) (hκ : ∀ g m, 0 ≤ J.κ g m) (hstay : ∀ g m, 0 ≤ w.stay g m)
    (hleave : ∀ g m, 0 ≤ w.leave g m) (x : X) (g : Γ) (b : Bool) :
    (switchValue G J w planned (fun g => PolicyModel.adversary G t g) path x).1 (b, g)
      ≤ (switchValue G J w planned alt' path' x).1 (b, g) := by
  have hadv := fun g : Γ => PolicyModel.adversary_isModel (K := K) G ht g
  refine Staged.value_rel
    (T := switchStaged G J w planned (fun g => PolicyModel.adversary G t g) path)
    (T' := switchStaged G J w planned alt' path') (fun v v' => ∀ b, v.1 (b, g) ≤ v'.1 (b, g))
    (fun v v' => ∀ b, v.1 (b, g) ≤ v'.1 (b, g)) (fun v v' => ∀ b, v.1 (b, g) ≤ v'.1 (b, g))
    hG.rank_lt (switchStaged_local G J w hpl hadv hpath (fun g => (hσ g).onMenu) hσ₀)
    (switchStaged_local G J w hpl ha' hpath' (fun g => (hσ g).onMenu) hσ₀) ?_ ?_ ?_ _ _ x b
  · intro x q q' h b
    show jointCap G J.flagged x q (b, g) ≤ jointCap G J.flagged x q' (b, g)
    unfold jointCap
    exact add_le_add le_rfl
      (FinDist.domQB_expect_mono _ (hG.pre_nonneg x) _ _ fun p hd => h p hd b)
  · intro x p hd q q' h b
    have hne := (hG.menu_ok x p hd).1
    by_cases hai : J.ai (S.owner p.1) = true
    · rw [switchStaged_act_ai G J w planned _ path x p.1 p.2 hai,
        switchStaged_act_ai G J w planned alt' path' x p.1 p.2 hai]
      cases b with
      | true =>
        show ((PolicyModel.adversary G t g p.1 p.2 fun a => atFlag true (q a)).expect
            fun a => (q a).1 (true, g))
          ≤ (alt' g p.1 p.2 fun a => atFlag true (q' a)).expect fun a => (q' a).1 (true, g)
        exact FinDist.expect_le_of_least ((hadv g).prob x p hd hne _)
          ((ha' g).prob x p hd hne _)
          (fun a hm b hb => PolicyModel.ofRule_leastRule_chargesLeast G ht
            (fun v : (Γ → K) × K => v.1 g) p.1 p.2 (fun a => atFlag true (q a)) a hm b
            ((ha' g).onMenu p.1 p.2 _ b hb))
          (fun b hb => h b ((ha' g).onMenu p.1 p.2 _ b hb) true)
      | false =>
        show ((planned g p.1 p.2 fun a => atFlag false (q a)).expect fun a => (q a).1 (false, g))
          ≤ (planned g p.1 p.2 fun a => atFlag false (q' a)).expect fun a => (q' a).1 (false, g)
        rw [hign g p.1 p.2 (fun a => atFlag false (q a)) fun a => atFlag false (q' a)]
        exact FinDist.domQB_expect_mono _ ((hpl g).prob x p hd hne _).1 _ _
          fun a hm => h a ((hpl g).onMenu p.1 p.2 _ a hm) false
    · rw [switchStaged_act_other G J w planned _ path x p.1 p.2 hai,
        switchStaged_act_other G J w planned alt' path' x p.1 p.2 hai]
      exact FinDist.domQB_expect_mono _ ((hσ g).prob x p hd hne).1 _ _
        fun a hm => h a ((hσ g).onMenu p.1 p.2 a hm) b
  · intro x p hd a hm v v' h b
    show ((G.land p.1 p.2 a).expect fun x' =>
        J.cm g ⟨x, p.1, p.2, a, x'⟩ + switchNext J w ⟨x, p.1, p.2, a, x'⟩ (v x') (b, g))
      ≤ (G.land p.1 p.2 a).expect fun x' =>
        J.cm g ⟨x, p.1, p.2, a, x'⟩ + switchNext J w ⟨x, p.1, p.2, a, x'⟩ (v' x') (b, g)
    refine FinDist.domQB_expect_mono _ (hG.land_prob x p hd a hm).1 _ _ fun x' hx' =>
      add_le_add le_rfl ?_
    cases b with
    | true => exact mul_le_mul_of_nonneg_left (h x' hx' true) (hκ g _)
    | false =>
      exact add_le_add (mul_le_mul_of_nonneg_left (h x' hx' false) (hstay g _))
        (mul_le_mul_of_nonneg_left (h x' hx' true) (hleave g _))

/-- **A possible change to the adversary never raises capability** (the hedge of ruling 74 (c)):
when the policy before the change reads no metric, the capability of the aim `g` under the
switching basis with the adversary as alternative is at every state at most its capability under
this policy without a change.

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `Γ`: the aims
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: `K` is a linearly ordered semiring
* `[WaitWF D]`: the laws of waiting times have a notion of well-formedness
* `G`: the event game form
* `hG`: `G` is well-formed
* `J`: the data of the joint recursion
* `w`: the weights of the change
* `hw`: they split the weight of the continuation
* `t`: the tie rule of the adversaries
* `ht`: `t` obeys the laws of a tie rule
* `planned`: for each aim, the policy model before the change
* `hpl`, `hign`: it obeys the laws of a policy model on `G` and reads no metric
* `path`, `path'`: the policy models for the path law on the two sides
* `hpath`, `hpath'`: they obey the laws of a policy model on `G`
* `hσ`: the behaviour `J.σ g` is a policy at the draws of `G`, for every aim `g`
* `hσ₀`: the behaviour `J.σ₀` is on the menu
* `hκ`, `hstay`, `hleave`: no weight of a capability component is negative
* `x`: the state
* `g`: the aim

The result: the component `(false, g)` of `switchValue` at `x` is at most the component `g` of
`jointValue G J planned path'` at `x`. -/
theorem switchValue_adversary_le_planned [Semiring K] [LinearOrder K] [IsOrderedRing K]
    [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (J : JointData S X K Γ)
    (w : SwitchWeights S X K Γ) (hw : w.Splits J) {t : TieRule K S.A} (ht : t.IsTie)
    {planned : Γ → PolicyModel S X K ((Γ → K) × K)} (hpl : ∀ g, (planned g).IsModel G)
    (hign : ∀ g, (planned g).IgnoresMetrics) {path path' : PolicyModel S X K ((Γ → K) × K)}
    (hpath : path.IsModel G) (hpath' : path'.IsModel G) (hσ : ∀ g, (J.σ g).IsPolicyAtDraws G)
    (hσ₀ : J.σ₀.OnMenu G) (hκ : ∀ g m, 0 ≤ J.κ g m) (hstay : ∀ g m, 0 ≤ w.stay g m)
    (hleave : ∀ g m, 0 ≤ w.leave g m) (x : X) (g : Γ) :
    (switchValue G J w planned (fun g => PolicyModel.adversary G t g) path x).1 (false, g)
      ≤ (jointValue G J planned path' x).1 g := by
  have hadv := fun g : Γ => PolicyModel.adversary_isModel (K := K) G ht g
  refine Staged.value_rel
    (T := switchStaged G J w planned (fun g => PolicyModel.adversary G t g) path)
    (T' := jointStaged G J planned path') (fun v v' => ∀ b, v.1 (b, g) ≤ v'.1 g)
    (fun v v' => ∀ b, v.1 (b, g) ≤ v'.1 g) (fun v v' => ∀ b, v.1 (b, g) ≤ v'.1 g)
    hG.rank_lt (switchStaged_local G J w hpl hadv hpath (fun g => (hσ g).onMenu) hσ₀)
    (jointStaged_local G J hpl hpath' (fun g => (hσ g).onMenu) hσ₀) ?_ ?_ ?_ _ _ x false
  · intro x q q' h b
    show (if G.isTerminal x then J.cont g x else 0)
        + ((G.pre x).expect fun p => (q p.1 p.2).1 (b, g))
      ≤ (if G.isTerminal x then J.cont g x else 0) + (G.pre x).expect fun p => (q' p.1 p.2).1 g
    exact add_le_add le_rfl
      (FinDist.domQB_expect_mono _ (hG.pre_nonneg x) _ _ fun p hd => h p hd b)
  · intro x p hd q q' h b
    have hne := (hG.menu_ok x p hd).1
    by_cases hai : J.ai (S.owner p.1) = true
    · rw [switchStaged_act_ai G J w planned _ path x p.1 p.2 hai,
        jointStaged_act_ai G J planned path' x p.1 p.2 hai]
      cases b with
      | true =>
        show ((PolicyModel.adversary G t g p.1 p.2 fun a => atFlag true (q a)).expect
            fun a => (q a).1 (true, g)) ≤ (planned g p.1 p.2 q').expect fun a => (q' a).1 g
        exact FinDist.expect_le_of_least ((hadv g).prob x p hd hne _)
          ((hpl g).prob x p hd hne _)
          (fun a hm b hb => PolicyModel.ofRule_leastRule_chargesLeast G ht
            (fun v : (Γ → K) × K => v.1 g) p.1 p.2 (fun a => atFlag true (q a)) a hm b
            ((hpl g).onMenu p.1 p.2 _ b hb))
          (fun b hb => h b ((hpl g).onMenu p.1 p.2 _ b hb) true)
      | false =>
        show ((planned g p.1 p.2 fun a => atFlag false (q a)).expect fun a => (q a).1 (false, g))
          ≤ (planned g p.1 p.2 q').expect fun a => (q' a).1 g
        rw [hign g p.1 p.2 (fun a => atFlag false (q a)) q']
        exact FinDist.domQB_expect_mono _ ((hpl g).prob x p hd hne _).1 _ _
          fun a hm => h a ((hpl g).onMenu p.1 p.2 _ a hm) false
    · rw [switchStaged_act_other G J w planned _ path x p.1 p.2 hai,
        jointStaged_act_other G J planned path' x p.1 p.2 hai]
      exact FinDist.domQB_expect_mono _ ((hσ g).prob x p hd hne).1 _ _
        fun a hm => h a ((hσ g).onMenu p.1 p.2 a hm) b
  · intro x p hd a hm v v' h b
    show ((G.land p.1 p.2 a).expect fun x' =>
        J.cm g ⟨x, p.1, p.2, a, x'⟩ + switchNext J w ⟨x, p.1, p.2, a, x'⟩ (v x') (b, g))
      ≤ (G.land p.1 p.2 a).expect fun x' =>
        J.cm g ⟨x, p.1, p.2, a, x'⟩ + J.κ g ⟨x, p.1, p.2, a, x'⟩ * (v' x').1 g
    refine FinDist.domQB_expect_mono _ (hG.land_prob x p hd a hm).1 _ _ fun x' hx' =>
      add_le_add le_rfl ?_
    cases b with
    | true => exact mul_le_mul_of_nonneg_left (h x' hx' true) (hκ g _)
    | false =>
      rw [← hw g ⟨x, p.1, p.2, a, x'⟩, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (h x' hx' false) (hstay g _))
        (mul_le_mul_of_nonneg_left (h x' hx' true) (hleave g _))

end SafeAgents
