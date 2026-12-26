import SafeAgents.Aspiration.RuleGuarantee

/-!
# A rule whose labels code the history reaches every aspiration that can be reached

The statement `exists_rule` of `SafeAgents/Aspiration/Rule.lean`, proved here unchanged.  **It does
not carry its intended meaning.**  It asks only that the value of a rule with labels `Set V` lies in
the aspiration; nothing asks that a label is an aspiration of the state where it is held.  So the
labels can code the finitely many histories from `x₀`, and the statement is the guarantee
(`SafeAgents/Aspiration/RuleGuarantee.lean`) in another form: neither the family nor its convexity
is needed (`exists_rule_of_meets`).

The intended statement, a rule that propagates its aspirations inside the family, is
`ExistsPropagatingRule` (`SafeAgents/Aspiration/RulePropagates.lean`).  It is false
(`not_existsPropagatingRule`, `Trial/Aspiration/RuleCounter.lean`) and holds with
`SourceDetermined G` (`exists_rule_of_sourceDetermined`, `SafeAgents/Aspiration/RuleRepair.lean`).

* **Codes of histories.**  `AspRule.ofCode`, `ofCode_value`: a rule whose labels are codes of the
  histories has the value of the history-dependent policy.  `exists_code`: in a non-trivial vector
  space the histories from `x₀` have codes in `Set V`, with any chosen set as the code of the empty
  history.
* **The statement.**  `exists_rule_of_meets`, `exists_rule`.
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V : Type}

/-! ### Labels that code histories -/

/-- **the rule whose labels are codes of histories**: the law decodes the label and plays the
history-dependent law; the landing decodes the label, appends the move and codes the result.  The
meaning of the labels is a separate argument: it is not used by the law or the updates.

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the vectors of values
* `Λ`: the labels
* `x₀`: the start state of the histories
* `mean`: the meaning of the labels
* `pol`: the law as a function of the history, the event type and the pre-event state
* `c`: the code of a history
* `d`: the history of a code

The result is a rule with labels `Λ`. -/
def AspRule.ofCode {Λ : Type} (x₀ : X) (mean : Λ → Set V)
    (pol : List (Move S X) → S.E → X → FinDist K S.A) (c : List (Move S X) → Λ)
    (d : Λ → List (Move S X)) : AspRule S X K V Λ where
  mean := mean
  pol ℓ := pol (d ℓ)
  updDraw ℓ _ _ _ := ℓ
  updLand ℓ e y a x' := c (d ℓ ++ [⟨EventGameForm.endState x₀ (d ℓ), e, y, a, x'⟩])

section Guarantee

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- **a rule whose labels are codes of histories has the value of the history-dependent policy**.

* `x`: a state
* `h`: an element of `List (Move S X)`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels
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
* `mean`: the meaning of the labels
* `c`, `d`: the code of a history and the history of a code
* `hcd`: the hypothesis `d (c h) = h` for every history `h` of `G` from `x₀`

The result is, for every state `x` and every history `h` from `x₀` that ends at `x`, the equality
of the value at `(x, c h)` of the rule `AspRule.ofCode x₀ mean pol c d` with the value at `(x, h)`
of the rule whose label is the history. -/
theorem ofCode_value {Λ : Type} {G : EventGameForm S X K D} (P : SetSpec G V) (contV : X → V)
    (hG : G.RankLaw) (hσ : P.σ.OnMenu G) (x₀ : X) (pol : List (Move S X) → StatePolicy S X K)
    (hpol : ∀ h, (pol h).OnMenu G) (mean : Λ → Set V) (c : List (Move S X) → Λ)
    (d : Λ → List (Move S X)) (hcd : ∀ h, G.IsHistory x₀ h → d (c h) = h) :
    ∀ (x : X) (h : List (Move S X)), G.IsHistory x₀ h → endState x₀ h = x →
      (AspRule.ofCode x₀ mean pol c d).value P contV (x, c h)
        = (AspRule.ofHistory x₀ (fun _ => (Set.univ : Set V)) pol).value P contV (x, h) := by
  intro x
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    intro h hh hx
    rw [hist_value_eq P contV hG hσ x₀ pol hpol x h,
      AspRule.value_eq _ P contV hG (fun ℓ e y a ha => hpol (d ℓ) e y a ha) hσ (x, c h)]
    simp only [Staged.step, AspRule.lin, Staged.linear, AspRule.form, augment_isTerminal]
    simp only [augment, FinDist.expect_map, AspRule.policy, AspRule.ofCode, Move.forget, hcd h hh]
    congr 1
    refine expect_congr_of_charges _ _ _ fun p hp => expect_congr_of_charges _ _ _ fun a ha =>
      expect_congr_of_charges _ _ _ fun x' hx' => ?_
    have ha' : a ∈ G.menuAt p.1 p.2 := by
      split_ifs at ha
      · exact hpol h _ _ a ha
      · exact hσ _ _ a ha
    have hmv : G.IsMove ⟨x, p.1, p.2, a, x'⟩ := ⟨hp, ha', hx'⟩
    have hih := ih (G.rank x') (by rw [← hn]; exact hG _ hmv) x' rfl
      (h ++ [⟨endState x₀ h, p.1, p.2, a, x'⟩])
      (isHistory_append_singleton G h x₀ _ hh rfl (by rw [hx]; exact hmv))
      (endState_append_singleton x₀ h _)
    rw [← hih]
    rfl

variable [IsStrictOrderedRing K]

/-- **histories have codes in `Set V`**: in a non-trivial vector space over an ordered field the
finitely many histories from `x₀` are coded by different sets, the empty history by the set `ℰ`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[Nontrivial V]`: `V` has two different vectors
* `G`: the event game form
* `hG`: the hypothesis that `G` satisfies the rank law
* `x₀`: the start state
* `ℰ`: the set that codes the empty history

The result is a code `c` and a decoding `d` with `c [] = ℰ` and `d (c h) = h` for every history `h`
of `G` from `x₀`. -/
theorem exists_code [Nontrivial V] {G : EventGameForm S X K D} (hG : G.RankLaw) (x₀ : X)
    (ℰ : Set V) : ∃ (c : List (Move S X) → Set V) (d : Set V → List (Move S X)),
      c [] = ℰ ∧ ∀ h, G.IsHistory x₀ h → d (c h) = h := by
  classical
  have hfin : {h | G.IsHistory x₀ h}.Finite :=
    (G.histories (G.rank x₀) x₀).finite_toSet.subset fun h hh =>
      (G.mem_histories _ _ _).2 ⟨hh, G.isHistory_length_le hG h x₀ hh⟩
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1 hfin.countable
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hg : Function.Injective fun n : ℕ => ({(n : K) • v} : Set V) := fun m n hmn =>
    Nat.cast_injective (R := K) (smul_left_injective K hv (Set.singleton_injective hmn))
  let c : List (Move S X) → Set V := fun h =>
    Equiv.swap ({(f [] : K) • v} : Set V) ℰ {(f h : K) • v}
  have hc : Set.InjOn c {h | G.IsHistory x₀ h} := fun h hh h' hh' he =>
    hf hh hh' (hg ((Equiv.swap _ _).injective he))
  exact ⟨c, Function.invFunOn c {h | G.IsHistory x₀ h}, Equiv.swap_apply_left _ _,
    fun h hh => hc.leftInvOn_invFunOn hh⟩

/-- **a rule with labels `Set V` reaches every aspiration that meets the feasibility set**: the
guarantee, with the history coded in the label.  The labels after the first move are codes, not
aspirations of the states where they are held.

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
* `x₀`: the start state
* `ℰ`: the aspiration at `x₀`
* `hmeet`: the hypothesis that `ℰ` meets the feasibility set `P.feas x₀`

The result is a rule `r` with labels `Set V`, `r.mean = id`, whose laws are policies at the draws,
with `r.value P contV (x₀, ℰ) ∈ ℰ`. -/
theorem exists_rule_of_meets [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V) (hcont : ∀ x, P.cont x = {contV x}) (x₀ : X)
    (ℰ : Set V) (hmeet : (ℰ ∩ P.feas x₀).Nonempty) :
    ∃ r : AspRule S X K V (Set V), r.mean = id ∧
      (∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G) ∧ r.value P contV (x₀, ℰ) ∈ ℰ := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · obtain ⟨u, hu, -⟩ := hmeet
    refine ⟨⟨id, fun _ => P.σ, fun ℓ _ _ _ => ℓ, fun ℓ _ _ _ _ => ℓ⟩, rfl, fun _ => hσ, ?_⟩
    rw [Subsingleton.elim (AspRule.value _ P contV (x₀, ℰ)) u]
    exact hu
  · obtain ⟨pol, hpol, hval⟩ := guarantee hG P hσ contV hcont x₀ ℰ hmeet
    obtain ⟨c, d, hc, hcd⟩ := exists_code (V := V) hG.rank_lt x₀ ℰ
    refine ⟨AspRule.ofCode x₀ id pol c d, rfl, fun ℓ => hpol (d ℓ), ?_⟩
    have h := ofCode_value P contV hG.rank_lt hσ.onMenu x₀ pol (fun h => (hpol h).onMenu) id c d
      hcd x₀ [] trivial rfl
    rw [hc] at h
    rw [h]
    exact hval

/-- **a rule with aspiration sets as labels reaches the aspiration** [proved]: for every non-empty
aspiration inside the family's set at `x₀` there is a rule, with labels `Set V`, whose value lies in
the aspiration (task 9.2).  The statement was meant to say that the rule propagates inside the
family, but it does not ask this: its proof (`exists_rule_of_meets`) codes the histories in the
labels, and the convexity of the family is not used.  The statement with the intended meaning is
`ExistsPropagatingRule` (`SafeAgents/Aspiration/RulePropagates.lean`); it is false, and
`exists_rule_of_sourceDetermined` is its repair (`SafeAgents/Aspiration/RuleRepair.lean`).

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
* `F`: the family of sets, at the states, the pending moves and the actions
* `hF`: the hypothesis that `F` is self-supporting for `P`
* `hst`, `hpend`, `hact`: the hypotheses that the sets of `F` are convex
* `x₀`: the start state
* `ℰ`: the aspiration at `x₀`
* `hℰ`: the hypothesis `ℰ ⊆ F.st x₀`
* `hne`: the hypothesis that `ℰ` is not empty

The result is a rule `r` with labels `Set V`, `r.mean = id`, on the menus of `G`, with
`r.value P contV (x₀, ℰ) ∈ ℰ`. -/
theorem exists_rule [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V) (hcont : ∀ x, P.cont x = {contV x})
    {F : Family G V} (hF : P.SelfSupporting F) (hst : ∀ x, Convex K (F.st x))
    (hpend : ∀ x e y, Convex K (F.pend x e y)) (hact : ∀ x e y a, Convex K (F.act x e y a))
    (x₀ : X) (ℰ : Set V) (hℰ : ℰ ⊆ F.st x₀) (hne : ℰ.Nonempty) :
    ∃ r : AspRule S X K V (Set V), r.mean = id ∧ r.OnMenu G ∧ r.value P contV (x₀, ℰ) ∈ ℰ := by
  -- the convexity of the family is not used
  have _ := And.intro hst (And.intro hpend hact)
  obtain ⟨u, hu⟩ := hne
  obtain ⟨r, hr, hpol, hval⟩ := exists_rule_of_meets hG P hσ contV hcont x₀ ℰ
    ⟨u, hu, hF.subset_feas hG.rank_lt hσ.onMenu x₀ (hℰ hu)⟩
  exact ⟨r, hr, fun ℓ e y a ha => (hpol ℓ).onMenu e y a ha, hval⟩

end Guarantee

end Aspiration

end SafeAgents
