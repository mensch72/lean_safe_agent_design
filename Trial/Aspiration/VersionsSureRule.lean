import Trial.Aspiration.VersionsSure

/-!
# Aspirations that are met in every single play: handing on branch by branch

`VersionsSure.lean` defines a backward recursion (`SetSpec.sure`) that asks each branch of chance,
not only their mean, to stay inside an aspiration.

* `AspRule.AllPlaysIn.mem_sure`: what any rule achieves in every play, the recursion keeps; the rule
  may have any memory and may use lots.
* `AspRule.SplitsSurely`: a rule hands its aspiration on branch by branch, where `AspRule.Splits`
  asks for the mean over the branches only.  `AspRule.allPlaysIn_mean`: then every play has its
  total in the aspiration.
* `SetSpec.surePol`: the choice of an action after which every branch keeps the old aspiration less
  what the move brought; it draws no lots (`surePol_pureOn`).

The rule made from this choice, and the equivalence, are in `VersionsSurePolicy.lean`.
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V Λ : Type} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {G : EventGameForm S X K D}

/-! ### What a rule achieves in every play, the recursion keeps -/

/-- If all totals lie in a set, they lie in every larger set.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `Λ`: the labels, the memory of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars
  and of the vectors
* `G`: the event game form
* `r`: the rule of the free movers
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `contV`: the value of a terminal state
* `z`: the start state with the label at the start
* `ℰ`, `ℰ'`: the two sets
* `h`: the hypothesis that all totals lie in `ℰ`
* `hs`: the hypothesis `ℰ ⊆ ℰ'`

The result is that all totals lie in `ℰ'`. -/
theorem AspRule.AllPlaysIn.mono {r : AspRule S X K V Λ} {P : SetSpec G V} {contV : X → V}
    {z : X × Λ} {ℰ ℰ' : Set V} (h : r.AllPlaysIn P contV z ℰ) (hs : ℰ ⊆ ℰ') :
    r.AllPlaysIn P contV z ℰ' := fun t ht => hs (h t ht)

variable [IsStrictOrderedRing K] [WaitWF D]

/-- **What any rule achieves in every play, the recursion keeps.**  The rule may have any memory and
may use lots.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `Λ`: the labels, the memory of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  arithmetic of the scalars and of the vectors
* `G`: the event game form
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: the hypothesis that `G` is well formed
* `r`: the rule of the free movers
* `hr`: the hypothesis that the rule is a policy at the draws, for every label
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `hσ`: the hypothesis that the policy of the others is a policy at the draws
* `contV`: the value of a terminal state
* `x`: the state
* `ℓ`: the label
* `ℰ`: the set
* `h`: the hypothesis that every play from `x` with the label `ℓ` has its total in `ℰ`

The result is `ℰ ∈ P.sure contV x`. -/
theorem AspRule.AllPlaysIn.mem_sure (hG : G.WF) {r : AspRule S X K V Λ}
    (hr : ∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G) {P : SetSpec G V}
    (hσ : P.σ.IsPolicyAtDraws G) {contV : X → V} {x : X} {ℓ : Λ} {ℰ : Set V}
    (h : r.AllPlaysIn P contV (x, ℓ) ℰ) : ℰ ∈ P.sure contV x := by
  induction hn : G.rank x using Nat.strong_induction_on generalizing x ℓ ℰ with
  | _ n ih =>
    rw [r.allPlaysIn_iff hG hr P hσ] at h
    refine (mem_sure_iff P contV hG.rank_lt hσ.onMenu x ℰ).2
      ⟨h.1, fun p hp => ⟨fun hf => ?_, fun hf a ha x' hx' => ?_⟩⟩
    · obtain ⟨a, ha⟩ := exists_charges_of_mass (r.pol (r.updDraw ℓ x p.1 p.2) p.1 p.2)
        ((hr _).prob x p hp (hG.menu_ok x p hp).1).2
      have hon := (hr _).onMenu _ _ a ha
      refine ⟨a, hon, fun x' hx' => ih (G.rank x') ?_ (h.2 p hp a ?_ x' hx') rfl⟩
      · rw [← hn]
        exact hG.rank_lt ⟨x, p.1, p.2, a, x'⟩ ⟨hp, hon, hx'⟩
      · simpa only [AspRule.policy, hf, ↓reduceIte] using ha
    · refine ih (G.rank x') ?_ (h.2 p hp a ?_ x' hx') rfl
      · rw [← hn]
        exact hG.rank_lt ⟨x, p.1, p.2, a, x'⟩ ⟨hp, hσ.onMenu _ _ a ha, hx'⟩
      · simpa only [AspRule.policy, hf, Bool.false_eq_true, ↓reduceIte] using ha

/-! ### Handing on branch by branch -/

omit [WaitWF D] [IsStrictOrderedRing K] in
/-- **The rule hands on branch by branch** at the state `x` with the label `ℓ`: a terminal state has
its value in the aspiration, and after every possible move the new aspiration lies in the old one
less what the move brought.  (`AspRule.Splits` asks this only for the mean over the branches.)

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `Λ`: the labels, the memory of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars
  and of the vectors
* `G`: the event game form
* `r`: the rule of the free movers
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `contV`: the value of a terminal state
* `x`: the state
* `ℓ`: the label at `x`

The result is a proposition, the conjunction of its two fields. -/
structure AspRule.SplitsSurely (r : AspRule S X K V Λ) (P : SetSpec G V) (contV : X → V) (x : X)
    (ℓ : Λ) : Prop where
  /-- at a terminal state its value lies in the aspiration -/
  term : G.isTerminal x = true → contV x ∈ r.mean ℓ
  /-- after every move that is possible under the rule, the new aspiration lies in the old one less
  what the move brought -/
  move : ∀ p, (G.pre x).Charges p →
    ∀ a, (r.policy P.free P.σ p.1 (p.2, r.updDraw ℓ x p.1 p.2)).Charges a →
      ∀ x', (G.land p.1 p.2 a).Charges x' →
        r.mean (r.updLand (r.updDraw ℓ x p.1 p.2) p.1 p.2 a x')
          ⊆ P.less ⟨x, p.1, p.2, a, x'⟩ (r.mean ℓ)

/-- **A rule that hands on branch by branch meets its aspiration in every play**: if a condition on
the state and the label is kept by every move and implies `SplitsSurely`, every play from there has
its total in the aspiration of the label.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `Λ`: the labels, the memory of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  arithmetic of the scalars and of the vectors
* `G`: the event game form
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: the hypothesis that `G` is well formed
* `r`: the rule of the free movers
* `hr`: the hypothesis that the rule is a policy at the draws, for every label
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `hσ`: the hypothesis that the policy of the others is a policy at the draws
* `contV`: the value of a terminal state
* `Inv`: the condition on the state and the label
* `hsplit`: the hypothesis that the condition implies `SplitsSurely`
* `hstep`: the hypothesis that every possible move keeps the condition
* `x`: the state
* `ℓ`: the label
* `hx`: the hypothesis that the condition holds at `x` with `ℓ`

The result is `r.AllPlaysIn P contV (x, ℓ) (r.mean ℓ)`. -/
theorem AspRule.allPlaysIn_mean (hG : G.WF) (r : AspRule S X K V Λ)
    (hr : ∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V) (Inv : X → Λ → Prop)
    (hsplit : ∀ x ℓ, Inv x ℓ → r.SplitsSurely P contV x ℓ)
    (hstep : ∀ x ℓ, Inv x ℓ → ∀ p, (G.pre x).Charges p →
      ∀ a, (r.policy P.free P.σ p.1 (p.2, r.updDraw ℓ x p.1 p.2)).Charges a →
        ∀ x', (G.land p.1 p.2 a).Charges x' →
          Inv x' (r.updLand (r.updDraw ℓ x p.1 p.2) p.1 p.2 a x'))
    (x : X) (ℓ : Λ) (hx : Inv x ℓ) : r.AllPlaysIn P contV (x, ℓ) (r.mean ℓ) := by
  induction hn : G.rank x using Nat.strong_induction_on generalizing x ℓ with
  | _ n ih =>
    refine (r.allPlaysIn_iff hG hr P hσ contV x ℓ _).2
      ⟨(hsplit x ℓ hx).term, fun p hp a ha x' hx' => ?_⟩
    have hon : a ∈ G.menuAt p.1 p.2 :=
      r.policy_onMenu P.σ P.free (fun ℓ e y a ha => (hr ℓ).onMenu e y a ha) hσ.onMenu _ _ a ha
    refine (ih (G.rank x') ?_ x' _ (hstep x ℓ hx p hp a ha x' hx') rfl).mono
      ((hsplit x ℓ hx).move p hp a ha x' hx')
    rw [← hn]
    exact hG.rank_lt ⟨x, p.1, p.2, a, x'⟩ ⟨hp, hon, hx'⟩

/-! ### One rule for every start and every aspiration -/

omit [WaitWF D] [IsStrictOrderedRing K] in
open Classical in
/-- **The choice of the rule** at a pending move that came from the state `x` with the aspiration
`ℰ`: an action after which every landing state keeps `ℰ` less what the move brought, if the menu
has one, and else the first action of the menu.  No lots are drawn.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars
  and of the vectors
* `G`: the event game form
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `contV`: the value of a terminal state
* `x`: the state from which the pending move came
* `ℰ`: the aspiration at `x`

The result is a state policy. -/
noncomputable def SetSpec.surePol (P : SetSpec G V) (contV : X → V) (x : X) (ℰ : Set V) :
    StatePolicy S X K := fun e y =>
  if h : ∃ a ∈ G.menuAt e y, ∀ x', (G.land e y a).Charges x' →
      P.less ⟨x, e, y, a, x'⟩ ℰ ∈ P.sure contV x' then FinDist.pure h.choose
  else match G.menuAt e y with
    | [] => FinDist.zero
    | a :: _ => FinDist.pure a

omit [WaitWF D] in
/-- The choice of the rule is a policy, and it draws no lots.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  arithmetic of the scalars and of the vectors
* `G`: the event game form
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `contV`: the value of a terminal state
* `x`: the state from which the pending move came
* `ℰ`: the aspiration at `x`

The result is `PureOn G (P.surePol contV x ℰ)`. -/
theorem surePol_pureOn (P : SetSpec G V) (contV : X → V) (x : X) (ℰ : Set V) :
    PureOn G (P.surePol contV x ℰ) := by
  have key : ∀ e y, (G.menuAt e y = [] ∧ P.surePol contV x ℰ e y = FinDist.zero) ∨
      ∃ a ∈ G.menuAt e y, P.surePol contV x ℰ e y = FinDist.pure a := by
    intro e y
    unfold SetSpec.surePol
    split_ifs with h
    · exact Or.inr ⟨_, h.choose_spec.1, rfl⟩
    · cases hm : G.menuAt e y with
      | nil => exact Or.inl ⟨rfl, rfl⟩
      | cons a l => exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
  refine ⟨⟨fun e y a ha => ?_, fun e y hne => ?_⟩, fun e y hne => ?_⟩
  · rcases key e y with ⟨-, h0⟩ | ⟨b, hb, h0⟩
    · rw [h0] at ha
      obtain ⟨w, hw, -⟩ := ha
      simp [FinDist.zero] at hw
    · rw [h0] at ha
      rwa [ha.of_pure]
  · rcases key e y with ⟨h, -⟩ | ⟨b, -, h0⟩
    · exact absurd h hne
    · rw [h0]
      exact FinDist.isProb_pure b
  · rcases key e y with ⟨h, -⟩ | ⟨b, -, h0⟩
    · exact absurd h hne
    · exact ⟨b, h0⟩

omit [WaitWF D] [IsStrictOrderedRing K] in
/-- Where some action leads only to states that keep the aspiration, the rule takes such an action.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the scalars
  and of the vectors
* `G`: the event game form
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `contV`: the value of a terminal state
* `x`: the state from which the pending move came
* `ℰ`: the aspiration at `x`
* `e`, `y`: the kind of event and the state before the choice
* `h`: the hypothesis that the menu has such an action
* `a`: the action that the rule takes
* `ha`: the hypothesis that the rule may take `a`
* `x'`: a landing state
* `hx'`: the hypothesis that `a` may lead to `x'`

The result is that `x'` keeps `ℰ` less what the move brought. -/
theorem surePol_spec (P : SetSpec G V) (contV : X → V) {x : X} {ℰ : Set V} {e : S.E} {y : X}
    (h : ∃ a ∈ G.menuAt e y, ∀ x', (G.land e y a).Charges x' →
      P.less ⟨x, e, y, a, x'⟩ ℰ ∈ P.sure contV x') {a : S.A}
    (ha : (P.surePol contV x ℰ e y).Charges a) {x' : X} (hx' : (G.land e y a).Charges x') :
    P.less ⟨x, e, y, a, x'⟩ ℰ ∈ P.sure contV x' := by
  unfold SetSpec.surePol at ha
  rw [dite_eq_left h] at ha
  obtain rfl := ha.of_pure
  exact h.choose_spec.2 x' hx'

end Aspiration

end SafeAgents
