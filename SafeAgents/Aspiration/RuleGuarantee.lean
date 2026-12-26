import SafeAgents.Aspiration.Rule
import SafeAgents.Aspiration.SetValuedSplit

/-!
# The guarantee of the aspiration rule (plan task 9.2)

The statements `feas_eq_values_hist` and `guarantee` of `SafeAgents/Aspiration/Rule.lean`, proved
(statements unchanged).

* **The step of a history-dependent policy.**  `hist_value_eq`: the value at `(x, h)` of the rule
  whose label is the history, written with the kernels of the underlying form.
* **Soundness.**  `hist_value_mem_feas`: the value at `(x, h)` lies in the feasibility set of `x`.
* **Locality in the history.**  `hist_value_congr`: the value at `(x, h)` reads the policy at the
  extensions of `h` only.
* **Completeness.**  `exists_hist_value_eq`: every point of the feasibility set of `x` is the value
  at `(x, h₀)` of a history-dependent policy, for every history `h₀` (by induction on the rank;
  the points of the entries of one draw, action or landing state are merged by convexity, and
  the policies of the landing states are glued along the appended move).
* `feas_eq_values_hist` and `guarantee` follow.
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V : Type}

section Guarantee

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

omit [LinearOrder K] in
/-- two integrands that agree at the charged points have the same expectation.

* `K`, `V`: the weights and the vector space
* `α`: the points of the weighted list
* `[Field K]`, `[AddCommGroup V]`, `[Module K V]`: the field of the weights and the vector space
* `d`: the weighted list
* `f`, `g`: the two integrands
* `h`: the hypothesis `f a = g a` at every charged point `a`

The result is `d.expect f = d.expect g`. -/
theorem expect_congr_of_charges {α : Type} (d : FinDist K α) (f g : α → V)
    (h : ∀ a, d.Charges a → f a = g a) : d.expect f = d.expect g :=
  FinDist.expect_congr d f g fun p hp hp0 => h p.1 ⟨p.2, hp, hp0⟩

/-- the feasibility set of a state–action pair, unfolded.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion
* `x`, `e`, `y`, `a`: the source, the event type, the pre-event state and the action

The result is the equality of `P.feasAct x e y a` with the weighted sum over the landing states
`x'` of `{cm m} + κ m • P.feas x'`. -/
theorem SetSpec.feasAct_eq {G : EventGameForm S X K D} (P : SetSpec G V) (x : X) (e : S.E)
    (y : X) (a : S.A) :
    P.feasAct x e y a = (G.land e y a).setSum fun x' =>
      {P.cm ⟨x, e, y, a, x'⟩} + P.κ ⟨x, e, y, a, x'⟩ • P.feas x' := rfl

/-- the feasibility set of a pending move, unfolded.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion
* `x`, `e`, `y`: the source, the event type and the pre-event state

The result is the equality of `P.feasPend x e y` with the hull of the union of the sets
`P.feasAct x e y a` over the menu at a free mover's move, and with their weighted sum under
`P.σ e y` elsewhere. -/
theorem SetSpec.feasPend_eq {G : EventGameForm S X K D} (P : SetSpec G V) (x : X) (e : S.E)
    (y : X) :
    P.feasPend x e y = if P.free (S.owner e) then
        convexHull K (⋃ a ∈ G.menuAt e y, P.feasAct x e y a)
      else (P.σ e y).setSum (P.feasAct x e y) := rfl

/-- the feasibility set of a state, unfolded.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `x`: the state

The result is the equality of `P.feas x` with the continuation set (at a terminal state; `0`
elsewhere) plus the weighted sum of the sets `P.feasPend x e y` over the draws. -/
theorem SetSpec.feas_eq_sum {G : EventGameForm S X K D} (P : SetSpec G V) (hG : G.RankLaw)
    (hσ : P.σ.OnMenu G) (x : X) :
    P.feas x = (if G.isTerminal x then P.cont x else 0)
      + (G.pre x).setSum fun p => P.feasPend x p.1 p.2 :=
  P.feas_eq hG hσ x

/-- **the step of a history-dependent policy**: the value at `(x, h)` of the rule whose label is
the history, with the kernels of the underlying form.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the arithmetic of the vectors
* `G`: the event game form
* `P`: the set-valued specification
* `contV`: the continuation value at terminal states
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `x₀`: the start state of the histories
* `pol`: the history-dependent policy
* `hpol`: the hypothesis that `pol h` is on the menus of `G` for every history `h`
* `x`, `h`: the state and the history

The result is the equation: the value at `(x, h)` is the continuation value (at a terminal state;
`0` elsewhere) plus the expectation, over the draws, the actions (under `pol h` at a free mover's
move and `P.σ` elsewhere) and the landing states, of `cm m + κ m • value (x', h ++ [m'])`, where
`m'` is the appended move. -/
theorem hist_value_eq {G : EventGameForm S X K D} (P : SetSpec G V) (contV : X → V)
    (hG : G.RankLaw) (hσ : P.σ.OnMenu G) (x₀ : X) (pol : List (Move S X) → StatePolicy S X K)
    (hpol : ∀ h, (pol h).OnMenu G) (x : X) (h : List (Move S X)) :
    (AspRule.ofHistory x₀ (fun _ => (Set.univ : Set V)) pol).value P contV (x, h)
      = (if G.isTerminal x then contV x else 0) + (G.pre x).expect fun p =>
          (if P.free (S.owner p.1) then pol h p.1 p.2 else P.σ p.1 p.2).expect fun a =>
            (G.land p.1 p.2 a).expect fun x' =>
              P.cm ⟨x, p.1, p.2, a, x'⟩ + P.κ ⟨x, p.1, p.2, a, x'⟩ •
                (AspRule.ofHistory x₀ (fun _ => (Set.univ : Set V)) pol).value P contV
                  (x', h ++ [⟨endState x₀ h, p.1, p.2, a, x'⟩]) := by
  rw [AspRule.value_eq _ P contV hG (fun ℓ e y a ha => hpol ℓ e y a ha) hσ (x, h)]
  simp only [Staged.step, AspRule.lin, Staged.linear, AspRule.form, augment_isTerminal]
  simp only [augment, FinDist.expect_map, AspRule.policy, AspRule.ofHistory, Move.forget]

/-- **soundness of history-dependent policies**: the value at `(x, h)` lies in the feasibility set
of `x`, for every state and every history.

* `x`: the state
* `h`: an element of `List (Move S X)`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `P`: the set-valued specification
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `x₀`: the start state of the histories
* `pol`: the history-dependent policy
* `hpol`: the hypothesis that `pol h` is a policy at the draws for every history `h`

The result is, for every state `x` and history `h`, that the value at `(x, h)` lies in
`P.feas x`. -/
theorem hist_value_mem_feas [IsStrictOrderedRing K] [WaitWF D] {G : EventGameForm S X K D}
    (hG : G.WF) (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V)
    (hcont : ∀ x, P.cont x = {contV x}) (x₀ : X) (pol : List (Move S X) → StatePolicy S X K)
    (hpol : ∀ h, (pol h).IsPolicyAtDraws G) :
    ∀ (x : X) (h : List (Move S X)),
      (AspRule.ofHistory x₀ (fun _ => (Set.univ : Set V)) pol).value P contV (x, h) ∈ P.feas x := by
  intro x
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro h
    rw [hist_value_eq P contV hG.rank_lt hσ.onMenu x₀ pol (fun h => (hpol h).onMenu) x h,
      P.feas_eq_sum hG.rank_lt hσ.onMenu x]
    refine Set.add_mem_add ?_ (expect_mem_setSum _ _ _ fun p hp => ?_)
    · split_ifs
      · rw [hcont]
        rfl
      · exact Set.zero_mem_zero
    · have hland : ∀ a ∈ G.menuAt p.1 p.2,
          ((G.land p.1 p.2 a).expect fun x' =>
            P.cm ⟨x, p.1, p.2, a, x'⟩ + P.κ ⟨x, p.1, p.2, a, x'⟩ •
              (AspRule.ofHistory x₀ (fun _ => (Set.univ : Set V)) pol).value P contV
                (x', h ++ [⟨endState x₀ h, p.1, p.2, a, x'⟩]))
            ∈ P.feasAct x p.1 p.2 a := fun a ha => by
        rw [P.feasAct_eq]
        refine expect_mem_setSum _ _ _ fun x' hx' =>
          Set.add_mem_add rfl (Set.smul_mem_smul_set ?_)
        exact ih (G.rank x') (by rw [← hn]; exact hG.rank_lt ⟨x, p.1, p.2, a, x'⟩ ⟨hp, ha, hx'⟩)
          x' rfl _
      rw [P.feasPend_eq]
      split_ifs with hfree
      · exact expect_mem_convex _ ((hpol h).prob x p hp (hG.menu_ok x p hp).1) _
          (convex_convexHull _ _) _ fun a ha =>
            subset_convexHull K _ (Set.mem_iUnion₂.2 ⟨a, (hpol h).onMenu _ _ a ha,
              hland a ((hpol h).onMenu _ _ a ha)⟩)
      · exact expect_mem_setSum _ _ _ fun a ha => hland a (hσ.onMenu _ _ a ha)

/-- **locality in the history**: two history-dependent policies that agree at every extension of
`h` have the same value at `(x, h)`.

* `x`: the state
* `h`: an element of `List (Move S X)`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the arithmetic of the vectors
* `G`: the event game form
* `P`: the set-valued specification
* `contV`: the continuation value at terminal states
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `x₀`: the start state of the histories
* `pol`, `pol'`: the two history-dependent policies
* `hpol`, `hpol'`: the hypotheses that they are on the menus of `G` after every history

The result is, for every state `x` and history `h` with `pol (h ++ t) = pol' (h ++ t)` for every
`t`, the equality of the two values at `(x, h)`. -/
theorem hist_value_congr {G : EventGameForm S X K D} (P : SetSpec G V) (contV : X → V)
    (hG : G.RankLaw) (hσ : P.σ.OnMenu G) (x₀ : X) (pol pol' : List (Move S X) → StatePolicy S X K)
    (hpol : ∀ h, (pol h).OnMenu G) (hpol' : ∀ h, (pol' h).OnMenu G) :
    ∀ (x : X) (h : List (Move S X)), (∀ t, pol (h ++ t) = pol' (h ++ t)) →
      (AspRule.ofHistory x₀ (fun _ => (Set.univ : Set V)) pol).value P contV (x, h)
        = (AspRule.ofHistory x₀ (fun _ => (Set.univ : Set V)) pol').value P contV (x, h) := by
  intro x
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro h hag
    rw [hist_value_eq P contV hG hσ x₀ pol hpol x h, hist_value_eq P contV hG hσ x₀ pol' hpol' x h]
    have h0 : pol h = pol' h := by simpa using hag []
    rw [h0]
    congr 1
    refine expect_congr_of_charges _ _ _ fun p hp => expect_congr_of_charges _ _ _ fun a ha =>
      expect_congr_of_charges _ _ _ fun x' hx' => ?_
    have ha' : a ∈ G.menuAt p.1 p.2 := by
      split_ifs at ha
      · exact hpol' h _ _ a ha
      · exact hσ _ _ a ha
    rw [ih (G.rank x') (by rw [← hn]; exact hG ⟨x, p.1, p.2, a, x'⟩ ⟨hp, ha', hx'⟩) x' rfl _
      fun t => by rw [List.append_assoc]; exact hag _]

/-- **completeness of history-dependent policies**: every point of the feasibility set of `x` is
the value at `(x, h₀)` of a history-dependent policy, for every history `h₀`.  By induction on the
rank: the point is split over the draws, the actions and the landing states (the points of the
entries that list the same draw, action or landing state are merged by convexity), and the
policies of the landing states are glued along the appended move.

* `x`: the state
* `h₀`: an element of `List (Move S X)`
* `u`: a value
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `P`: the set-valued specification
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `x₀`: the start state of the histories

The result is, for every state `x`, history `h₀` and point `u ∈ P.feas x`, a history-dependent
policy `pol`, a policy at the draws after every history, whose value at `(x, h₀)` is `u`. -/
theorem exists_hist_value_eq [IsStrictOrderedRing K] [WaitWF D] {G : EventGameForm S X K D}
    (hG : G.WF) (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V)
    (hcont : ∀ x, P.cont x = {contV x}) (x₀ : X) :
    ∀ (x : X) (h₀ : List (Move S X)) (u : V), u ∈ P.feas x →
      ∃ pol : List (Move S X) → StatePolicy S X K, (∀ h, (pol h).IsPolicyAtDraws G) ∧
        (AspRule.ofHistory x₀ (fun _ => (Set.univ : Set V)) pol).value P contV (x, h₀) = u := by
  classical
  have hfeas : ∀ x, Convex K (P.feas x) := fun x =>
    P.feas_convex hG.rank_lt hσ.onMenu (fun x => by rw [hcont]; exact convex_singleton _) x
  have hact : ∀ x e y a, Convex K (P.feasAct x e y a) := fun x e y a => by
    rw [P.feasAct_eq]
    exact setSum_convex _ _ fun x' _ => (convex_singleton _).add ((hfeas x').smul _)
  have hpend : ∀ x e y, Convex K (P.feasPend x e y) := fun x e y => by
    rw [P.feasPend_eq]
    split_ifs
    · exact convex_convexHull _ _
    · exact setSum_convex _ _ fun a _ => hact x e y a
  intro x
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro h₀ u hu
    rw [P.feas_eq_sum hG.rank_lt hσ.onMenu x] at hu
    obtain ⟨c, hc, s, hs, rfl⟩ := Set.mem_add.1 hu
    have hc' : c = if G.isTerminal x then contV x else 0 := by
      split_ifs at hc ⊢
      · rw [hcont] at hc
        exact hc
      · exact hc
    obtain ⟨f, hf, rfl⟩ := exists_expect_eq_of_mem_setSum (G.pre x) (hG.pre_nonneg x) _
      (fun p _ => hpend x p.1 p.2) hs
    -- the law and the points of the landing states, draw by draw
    have hdraw : ∀ p : S.E × X, ∃ (q : FinDist K S.A) (v : S.A → X → V), (G.pre x).Charges p →
        ((P.free (S.owner p.1) = true → q.IsProb ∧ ∀ a, q.Charges a → a ∈ G.menuAt p.1 p.2) ∧
          (P.free (S.owner p.1) = false → q = P.σ p.1 p.2)) ∧
        (∀ a, q.Charges a → ∀ x', (G.land p.1 p.2 a).Charges x' → v a x' ∈ P.feas x') ∧
        (q.expect fun a => (G.land p.1 p.2 a).expect fun x' =>
          P.cm ⟨x, p.1, p.2, a, x'⟩ + P.κ ⟨x, p.1, p.2, a, x'⟩ • v a x') = f p := by
      intro p
      by_cases hp : (G.pre x).Charges p
      swap
      · exact ⟨P.σ p.1 p.2, fun _ _ => 0, fun h => absurd h hp⟩
      have hq : ∃ q : FinDist K S.A,
          ((P.free (S.owner p.1) = true → q.IsProb ∧ ∀ a, q.Charges a → a ∈ G.menuAt p.1 p.2) ∧
            (P.free (S.owner p.1) = false → q = P.σ p.1 p.2)) ∧ q.NonNeg ∧
          (∀ a, q.Charges a → a ∈ G.menuAt p.1 p.2) ∧ f p ∈ q.setSum (P.feasAct x p.1 p.2) := by
        have hfp := hf p hp
        rw [P.feasPend_eq] at hfp
        by_cases hfree : P.free (S.owner p.1) = true
        · rw [ite_eq_left hfree] at hfp
          have hmix := convexHull_subset_mix_of_any (K := K) _ _ hfp
          simp only [mix, Set.mem_iUnion] at hmix
          obtain ⟨q, ⟨hq, hqm⟩, huq⟩ := hmix
          exact ⟨q, ⟨fun _ => ⟨hq, hqm⟩, fun h => (by rw [hfree] at h; cases h)⟩, hq.1, hqm, huq⟩
        · rw [ite_eq_right hfree] at hfp
          exact ⟨P.σ p.1 p.2, ⟨fun h => absurd h hfree, fun _ => rfl⟩,
            (hσ.prob x p hp (hG.menu_ok x p hp).1).1, hσ.onMenu _ _, hfp⟩
      obtain ⟨q, hq1, hq0, hqm, hfq⟩ := hq
      obtain ⟨g, hg, hgsum⟩ := exists_expect_eq_of_mem_setSum q hq0 _
        (fun a _ => hact x p.1 p.2 a) hfq
      have hact' : ∀ a, ∃ v : X → V, q.Charges a →
          (∀ x', (G.land p.1 p.2 a).Charges x' → v x' ∈ P.feas x') ∧
          ((G.land p.1 p.2 a).expect fun x' =>
            P.cm ⟨x, p.1, p.2, a, x'⟩ + P.κ ⟨x, p.1, p.2, a, x'⟩ • v x') = g a := by
        intro a
        by_cases ha : q.Charges a
        swap
        · exact ⟨fun _ => 0, fun h => absurd h ha⟩
        have hga := hg a ha
        rw [P.feasAct_eq] at hga
        obtain ⟨w, hw, hwsum⟩ := exists_expect_eq_of_mem_setSum (G.land p.1 p.2 a)
          (hG.land_prob x p hp a (hqm a ha)).1 _
          (fun x' _ => (convex_singleton _).add ((hfeas x').smul _)) hga
        have hex : ∀ x', ∃ v, (G.land p.1 p.2 a).Charges x' →
            v ∈ P.feas x' ∧ w x' = P.cm ⟨x, p.1, p.2, a, x'⟩ + P.κ ⟨x, p.1, p.2, a, x'⟩ • v := by
          intro x'
          by_cases hc : (G.land p.1 p.2 a).Charges x'
          · obtain ⟨c', hc', w', hw', hcw⟩ := Set.mem_add.1 (hw x' hc)
            obtain ⟨v, hv, rfl⟩ := Set.mem_smul_set.1 hw'
            rw [Set.mem_singleton_iff] at hc'
            subst hc'
            exact ⟨v, fun _ => ⟨hv, hcw.symm⟩⟩
          · exact ⟨0, fun h => absurd h hc⟩
        choose v hv using hex
        refine ⟨v, fun _ => ⟨fun x' hx' => (hv x' hx').1, ?_⟩⟩
        rw [← hwsum]
        exact expect_congr_of_charges _ _ _ fun x' hx' => (hv x' hx').2.symm
      choose v hv using hact'
      refine ⟨q, v, fun _ => ⟨hq1, fun a ha x' hx' => (hv a ha).1 x' hx', ?_⟩⟩
      rw [← hgsum]
      exact expect_congr_of_charges _ _ _ fun a ha => (hv a ha).2
    choose q v hqv using hdraw
    have hqmenu : ∀ p, (G.pre x).Charges p → ∀ a, (q p).Charges a → a ∈ G.menuAt p.1 p.2 := by
      intro p hp a ha
      by_cases hfree : P.free (S.owner p.1) = true
      · exact ((hqv p hp).1.1 hfree).2 a ha
      · rw [(hqv p hp).1.2 (by simpa using hfree)] at ha
        exact hσ.onMenu _ _ a ha
    have hqprob : ∀ p, (G.pre x).Charges p → (q p).IsProb := by
      intro p hp
      by_cases hfree : P.free (S.owner p.1) = true
      · exact ((hqv p hp).1.1 hfree).1
      · rw [(hqv p hp).1.2 (by simpa using hfree)]
        exact hσ.prob x p hp (hG.menu_ok x p hp).1
    -- the policies of the landing states, by the induction hypothesis
    have hsub : ∀ (p : S.E × X) (a : S.A) (x' : X),
        ∃ pol : List (Move S X) → StatePolicy S X K, (∀ h, (pol h).IsPolicyAtDraws G) ∧
          ((G.pre x).Charges p → (q p).Charges a → (G.land p.1 p.2 a).Charges x' →
            (AspRule.ofHistory x₀ (fun _ => (Set.univ : Set V)) pol).value P contV
              (x', h₀ ++ [⟨endState x₀ h₀, p.1, p.2, a, x'⟩]) = v p a x') := by
      intro p a x'
      by_cases hc : (G.pre x).Charges p ∧ (q p).Charges a ∧ (G.land p.1 p.2 a).Charges x'
      · obtain ⟨hp, ha, hx'⟩ := hc
        obtain ⟨pol, hpol, hval⟩ := ih (G.rank x')
          (by rw [← hn]; exact hG.rank_lt ⟨x, p.1, p.2, a, x'⟩ ⟨hp, hqmenu p hp a ha, hx'⟩)
          x' rfl (h₀ ++ [⟨endState x₀ h₀, p.1, p.2, a, x'⟩]) (v p a x')
          ((hqv p hp).2.1 a ha x' hx')
        exact ⟨pol, hpol, fun _ _ _ => hval⟩
      · exact ⟨fun _ => P.σ, fun _ => hσ, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hc⟩
    choose sub hsubpol hsubval using hsub
    -- the glued policy
    let base : StatePolicy S X K := fun e y =>
      if (G.pre x).Charges (e, y) then q (e, y) else P.σ e y
    have hbase : base.IsPolicyAtDraws G := by
      constructor
      · intro e y a ha
        simp only [base] at ha
        split_ifs at ha with hch
        · exact hqmenu (e, y) hch a ha
        · exact hσ.onMenu e y a ha
      · intro x'' p' hp' hne
        simp only [base]
        split_ifs with hch
        · exact hqprob (p'.1, p'.2) hch
        · exact hσ.prob x'' p' hp' hne
    let pol : List (Move S X) → StatePolicy S X K := fun h =>
      if h = h₀ then base else
        match h.drop h₀.length with
        | m :: _ => sub (m.e, m.y) m.a m.dst h
        | [] => P.σ
    have hpolP : ∀ h, (pol h).IsPolicyAtDraws G := by
      intro h
      simp only [pol]
      split_ifs
      · exact hbase
      · split
        · exact hsubpol _ _ _ _
        · exact hσ
    refine ⟨pol, hpolP, ?_⟩
    rw [hist_value_eq P contV hG.rank_lt hσ.onMenu x₀ pol (fun h => (hpolP h).onMenu) x h₀, ← hc']
    congr 1
    refine expect_congr_of_charges _ _ _ fun p hp => ?_
    have hpolh : (if P.free (S.owner p.1) then pol h₀ p.1 p.2 else P.σ p.1 p.2) = q p := by
      have hb : pol h₀ p.1 p.2 = q p := by
        simp only [pol, base, ite_eq_left rfl]
        rw [ite_eq_left hp]
      by_cases hfree : P.free (S.owner p.1) = true
      · rw [ite_eq_left hfree, hb]
      · rw [ite_eq_right hfree]
        exact ((hqv p hp).1.2 (by simpa using hfree)).symm
    rw [hpolh, ← (hqv p hp).2.2]
    refine expect_congr_of_charges _ _ _ fun a ha =>
      expect_congr_of_charges _ _ _ fun x' hx' => ?_
    rw [← hsubval p a x' hp ha hx']
    congr 2
    apply hist_value_congr P contV hG.rank_lt hσ.onMenu x₀ pol (sub p a x')
      (fun h => (hpolP h).onMenu) (fun h => (hsubpol p a x' h).onMenu)
    intro t
    have hne : h₀ ++ [(⟨endState x₀ h₀, p.1, p.2, a, x'⟩ : Move S X)] ++ t ≠ h₀ := by
      intro hh
      have hl := congrArg List.length hh
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      omega
    have hd : (h₀ ++ [(⟨endState x₀ h₀, p.1, p.2, a, x'⟩ : Move S X)] ++ t).drop h₀.length
        = ⟨endState x₀ h₀, p.1, p.2, a, x'⟩ :: t := by
      rw [List.append_assoc, List.drop_left]
      rfl
    simp only [pol, ite_eq_right hne, hd]

variable [IsStrictOrderedRing K]

/-- **completeness with history-dependent policies**: the feasibility set at `x₀` is the set of the
values at `(x₀, [])` of the free movers' history-dependent policies on the menu, for singleton
continuation sets (task 9.2).  No hypothesis like `SourceDetermined` is needed: the
history records the source.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `P`: the set-valued specification: free movers, `σ`, `cm`, `κ` and continuation sets
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `x₀`: the start state

The result is the equality of `P.feas x₀` with the set of the values `(AspRule.ofHistory x₀ (fun
_ => Set.univ) pol).value P contV (x₀, [])` over the history-dependent policies `pol` that are
policies at the draws. -/
theorem feas_eq_values_hist [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V)
    (hcont : ∀ x, P.cont x = {contV x}) (x₀ : X) :
    P.feas x₀ = {u | ∃ pol : List (Move S X) → StatePolicy S X K, (∀ h, (pol h).IsPolicyAtDraws G) ∧
      u = (AspRule.ofHistory x₀ (fun _ => Set.univ) pol).value P contV (x₀, [])} := by
  ext u
  constructor
  · intro hu
    obtain ⟨pol, hpol, hval⟩ := exists_hist_value_eq hG P hσ contV hcont x₀ x₀ [] u hu
    exact ⟨pol, hpol, hval.symm⟩
  · rintro ⟨pol, hpol, rfl⟩
    exact hist_value_mem_feas hG P hσ contV hcont x₀ pol hpol x₀ []

/-- **the guarantee** (plan Section 5.11, test case 2): if the aspiration meets the feasibility set
at `x₀`, some history-dependent policy on the menu of the free movers has its value at `x₀` in the
aspiration.  As an existence statement it needs neither memory nor propagation; it follows from
`feas_eq_values_hist`, and the convexity of the aspiration is not used.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `P`: the set-valued specification: free movers, `σ`, `cm`, `κ` and continuation sets
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `x₀`: the start state
* `ℰ₀`: the aspiration at `x₀`
* `hmeet`: the hypothesis that `ℰ₀` meets the feasibility set `P.feas x₀`

The result is a history-dependent policy `pol`, a policy at the draws after every history, whose
value at `(x₀, [])` lies in `ℰ₀`. -/
theorem guarantee [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V) (hcont : ∀ x, P.cont x = {contV x}) (x₀ : X)
    (ℰ₀ : Set V) (hmeet : (ℰ₀ ∩ P.feas x₀).Nonempty) :
    ∃ pol : List (Move S X) → StatePolicy S X K, (∀ h, (pol h).IsPolicyAtDraws G) ∧
      (AspRule.ofHistory x₀ (fun _ => Set.univ) pol).value P contV (x₀, []) ∈ ℰ₀ := by
  obtain ⟨u, hu, hf⟩ := hmeet
  rw [feas_eq_values_hist hG P hσ contV hcont x₀] at hf
  obtain ⟨pol, hpol, rfl⟩ := hf
  exact ⟨pol, hpol, hu⟩

end Guarantee

end Aspiration

end SafeAgents
