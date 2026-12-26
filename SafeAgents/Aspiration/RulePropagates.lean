import SafeAgents.Aspiration.Rule
import SafeAgents.Aspiration.SetValuedSplit

/-!
# A rule that propagates its aspirations inside a family (plan task 9.2)

`exists_rule` (`Trial/Aspiration/RuleExists.lean`) asks only that the value of a rule lies in the
aspiration; its labels may be any sets.  This file states what "a rule that propagates inside a
self-supporting family" means.

* **The pairs reached.**  `AspRule.Reached` (positive probability under the rule),
  `AspRule.step_charges_iff`, `AspRule.reached_next`.
* **Propagation, two readings.**  `AspRule.PropagatesFrom` (weak: at every pair reached the label
  means a non-empty set inside `F.st`, and the rule splits it) and `AspRule.PropagatesAt` (strong:
  the stages are crossed by `DrawSplit`, `ActSplit` and `LandSplit` inside the family).
  `PropagatesAt.splits`, `PropagatesAt.next`, `propagatesFrom_of_propagatesAt`;
  `PropagatesFrom.value_mem`: such a rule fulfils the aspiration at the start.
* **The intended claim.**  `ExistsPropagatingRule`: the hypotheses of `exists_rule`, with the
  conclusion `PropagatesFrom`.  It is false (`not_existsPropagatingRule` in
  `Trial/Aspiration/RuleCounter.lean`): the rule's law does not read the source of a move.  The
  repairs are proved in `SafeAgents/Aspiration/RuleRepair.lean`: with `SourceDetermined G`
  (`exists_rule_of_sourceDetermined`; more generally `exists_rule_of_sharedDrawsAgree`), and with
  the source stored in the label (`exists_rule_sourceLabel`).
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V : Type}

namespace AspRule

/-! ### The pairs reached under a rule -/

section Reached

variable {Λ : Type} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {G : EventGameForm S X K D}

/-- **the pairs reached under the rule**: `z` is reached from `z₀` in finitely many steps of the
augmented form closed by the rule's policy (`EventGameForm.step`), each of non-zero weight.
Actions of the menu that the rule does not charge are not counted.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the event game form
* `r`: the rule
* `P`: the set-valued specification, read for the free movers and the policy `σ` of the others
* `z₀`: the start pair of a state and a label
* `z`: the pair that is reached

The result is a proposition: the reflexive and transitive closure of "the closed one-step kernel
charges". -/
def Reached (r : AspRule S X K V Λ) (P : SetSpec G V) (z₀ z : X × Λ) : Prop :=
  Relation.ReflTransGen
    (fun z z' => ((r.form G).step (r.policy P.free P.σ) z).Charges z') z₀ z

/-- one step of the rule, written with the kernels of the underlying form.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the event game form
* `r`: the rule
* `P`: the set-valued specification
* `z`, `z'`: the pairs before and after the step

The result is: the closed one-step kernel charges `z'` at `z` iff there are a charged draw `p`, an
action `a` charged by the rule's policy after the draw, and a charged landing state `z'.1`, with
`z'.2` the label after the landing. -/
theorem step_charges_iff (r : AspRule S X K V Λ) (P : SetSpec G V) (z z' : X × Λ) :
    ((r.form G).step (r.policy P.free P.σ) z).Charges z' ↔
      ∃ p a, (G.pre z.1).Charges p ∧
        (r.policy P.free P.σ p.1 (p.2, r.updDraw z.2 z.1 p.1 p.2)).Charges a ∧
        (G.land p.1 p.2 a).Charges z'.1 ∧
        z'.2 = r.updLand (r.updDraw z.2 z.1 p.1 p.2) p.1 p.2 a z'.1 := by
  constructor
  · intro h
    obtain ⟨m, hm, rfl⟩ := FinDist.charges_map_iff.1 h
    obtain ⟨q, hq, h1⟩ := FinDist.Charges.of_bind hm
    obtain ⟨a, ha, h2⟩ := FinDist.Charges.of_bind h1
    obtain ⟨w, hw, rfl⟩ := FinDist.charges_map_iff.1 h2
    simp only [form, augment] at hq
    obtain ⟨p, hp, rfl⟩ := FinDist.charges_map_iff.1 hq
    obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 hw
    exact ⟨p, a, hp, ha, hx', rfl⟩
  · rintro ⟨p, a, hp, ha, hx', hz⟩
    obtain ⟨x', ℓ'⟩ := z'
    simp only at hx' hz
    subst hz
    refine FinDist.charges_map_iff.2
      ⟨⟨z, p.1, (p.2, r.updDraw z.2 z.1 p.1 p.2), a,
        (x', r.updLand (r.updDraw z.2 z.1 p.1 p.2) p.1 p.2 a x')⟩, ?_, rfl⟩
    refine FinDist.charges_bind (a := (p.1, (p.2, r.updDraw z.2 z.1 p.1 p.2))) ?_
      (FinDist.charges_bind (a := a) ha (FinDist.charges_map_iff.2
        ⟨(x', r.updLand (r.updDraw z.2 z.1 p.1 p.2) p.1 p.2 a x'), ?_, rfl⟩))
    · exact FinDist.charges_map_iff.2 ⟨p, hp, rfl⟩
    · exact FinDist.charges_map_iff.2 ⟨x', hx', rfl⟩

/-- the pair after a charged draw, a charged action and a charged landing is reached.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the event game form
* `r`: the rule
* `P`: the set-valued specification
* `z₀`, `z`: the start pair and a pair reached from it
* `h`: the hypothesis that `z` is reached from `z₀`
* `p`, `a`, `x'`: the draw, the action and the landing state
* `hp`, `ha`, `hx'`: the hypotheses that they are charged (`a` by the rule's policy)

The result is that `x'` with the label after the landing is reached from `z₀`. -/
theorem reached_next {r : AspRule S X K V Λ} {P : SetSpec G V} {z₀ z : X × Λ}
    (h : r.Reached P z₀ z) {p : S.E × X} (hp : (G.pre z.1).Charges p) {a : S.A}
    (ha : (r.policy P.free P.σ p.1 (p.2, r.updDraw z.2 z.1 p.1 p.2)).Charges a) {x' : X}
    (hx' : (G.land p.1 p.2 a).Charges x') :
    r.Reached P z₀ (x', r.updLand (r.updDraw z.2 z.1 p.1 p.2) p.1 p.2 a x') :=
  h.tail ((r.step_charges_iff P _ _).2 ⟨p, a, hp, ha, hx', rfl⟩)

end Reached

/-! ### Propagation inside a family: two readings -/

section Propagates

variable {Λ : Type} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {G : EventGameForm S X K D}

/-- **the rule propagates its aspirations inside the family from a pair on** (the weak reading):
at every pair reached from `z₀` the label means a non-empty set inside the family's set at the
state, and the rule splits this set (`AspRule.Splits`).  Nothing is asked of the labels between
the draw and the landing, nor that the sets are convex or that the free movers' laws are
probabilities.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the event game form
* `r`: the rule
* `P`: the set-valued specification
* `contV`: the continuation value at terminal states
* `F`: the family of sets
* `z₀`: the start pair of a state and a label

The result is the proposition: for every `z` reached from `z₀`, `r.mean z.2 ⊆ F.st z.1`, the set
`r.mean z.2` is not empty and `r.Splits P contV z.1 z.2`. -/
def PropagatesFrom (r : AspRule S X K V Λ) (P : SetSpec G V) (contV : X → V) (F : Family G V)
    (z₀ : X × Λ) : Prop :=
  ∀ z, r.Reached P z₀ z →
    r.mean z.2 ⊆ F.st z.1 ∧ (r.mean z.2).Nonempty ∧ r.Splits P contV z.1 z.2

/-- **the rule propagates the aspiration of a pair** (the strong reading, stage by stage as in the
paper's Algorithm 1): the continuation value lies in the aspiration at a terminal state; the
labels after the draw are a `DrawSplit` inside the family; at every charged draw there are
aspirations of the actions that form an `ActSplit` with the law of the rule (a probability on the
menu at a free mover's move, `σ` elsewhere), and the labels after the landing are a `LandSplit` of
them.  The aspirations of the actions are not stored in a label, so they are quantified.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the event game form
* `r`: the rule
* `P`: the set-valued specification
* `contV`: the continuation value at terminal states
* `F`: the family of sets
* `x`: the state
* `ℓ`: the label at `x`

The result is a proposition, the conjunction of its three fields. -/
structure PropagatesAt (r : AspRule S X K V Λ) (P : SetSpec G V) (contV : X → V) (F : Family G V)
    (x : X) (ℓ : Λ) : Prop where
  /-- at a terminal state the continuation value lies in the aspiration -/
  term : G.isTerminal x = true → contV x ∈ r.mean ℓ
  /-- the labels after the draw split the aspiration, inside the family -/
  draw : G.isTerminal x = false →
    SetSpec.DrawSplit F x (r.mean ℓ) fun e y => r.mean (r.updDraw ℓ x e y)
  /-- the law of the rule and the labels after the landing split the aspiration of the pending
  move, through aspirations of the actions inside the family -/
  move : ∀ p, (G.pre x).Charges p → ∃ ℰ' : S.A → Set V,
    P.ActSplit F x p.1 p.2 (r.mean (r.updDraw ℓ x p.1 p.2))
        (r.policy P.free P.σ p.1 (p.2, r.updDraw ℓ x p.1 p.2)) ℰ' ∧
      ∀ a, (r.policy P.free P.σ p.1 (p.2, r.updDraw ℓ x p.1 p.2)).Charges a →
        P.LandSplit F x p.1 p.2 a (ℰ' a) fun x' =>
          r.mean (r.updLand (r.updDraw ℓ x p.1 p.2) p.1 p.2 a x')

/-- the strong reading implies the splits.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the event game form
* `r`: the rule
* `P`: the set-valued specification
* `contV`: the continuation value at terminal states
* `F`: the family of sets
* `x`, `ℓ`: the state and its label
* `h`: the hypothesis that the rule propagates at `(x, ℓ)`

The result is `r.Splits P contV x ℓ`. -/
theorem PropagatesAt.splits {r : AspRule S X K V Λ} {P : SetSpec G V} {contV : X → V}
    {F : Family G V} {x : X} {ℓ : Λ} (h : r.PropagatesAt P contV F x ℓ) :
    r.Splits P contV x ℓ where
  term := h.term
  draw ht := (h.draw ht).2
  move p hp := by
    obtain ⟨ℰ', hact, hland⟩ := h.move p hp
    exact (setSum_mono _ _ _ fun a ha => (hland a ha).2).trans hact.2.2.2

/-- the strong reading keeps the labels inside the family along the charged moves.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the event game form
* `r`: the rule
* `P`: the set-valued specification
* `contV`: the continuation value at terminal states
* `F`: the family of sets
* `x`, `ℓ`: the state and its label
* `h`: the hypothesis that the rule propagates at `(x, ℓ)`
* `p`, `a`, `x'`: the draw, the action and the landing state
* `hp`, `ha`, `hx'`: the hypotheses that they are charged (`a` by the rule's policy)

The result is that the label after the landing means a non-empty aspiration inside `F.st x'`. -/
theorem PropagatesAt.next {r : AspRule S X K V Λ} {P : SetSpec G V} {contV : X → V}
    {F : Family G V} {x : X} {ℓ : Λ} (h : r.PropagatesAt P contV F x ℓ) {p : S.E × X}
    (hp : (G.pre x).Charges p) {a : S.A}
    (ha : (r.policy P.free P.σ p.1 (p.2, r.updDraw ℓ x p.1 p.2)).Charges a) {x' : X}
    (hx' : (G.land p.1 p.2 a).Charges x') :
    r.mean (r.updLand (r.updDraw ℓ x p.1 p.2) p.1 p.2 a x') ⊆ F.st x' ∧
      (r.mean (r.updLand (r.updDraw ℓ x p.1 p.2) p.1 p.2 a x')).Nonempty := by
  obtain ⟨ℰ', -, hland⟩ := h.move p hp
  exact (hland a ha).1 x' hx'

/-- **the strong reading implies the weak one**: a rule that propagates at every pair whose label
means a non-empty set inside the family propagates from every such pair on.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the event game form
* `r`: the rule
* `P`: the set-valued specification
* `contV`: the continuation value at terminal states
* `F`: the family of sets
* `h`: the hypothesis that the rule propagates at every pair whose label means a non-empty set
  inside the family
* `z₀`: the start pair
* `hz`, `hne`: the hypotheses that the start label means a non-empty set inside `F.st z₀.1`

The result is `r.PropagatesFrom P contV F z₀`. -/
theorem propagatesFrom_of_propagatesAt {r : AspRule S X K V Λ} {P : SetSpec G V} {contV : X → V}
    {F : Family G V}
    (h : ∀ x ℓ, r.mean ℓ ⊆ F.st x → (r.mean ℓ).Nonempty → r.PropagatesAt P contV F x ℓ)
    (z₀ : X × Λ) (hz : r.mean z₀.2 ⊆ F.st z₀.1) (hne : (r.mean z₀.2).Nonempty) :
    r.PropagatesFrom P contV F z₀ := by
  have key : ∀ z, r.Reached P z₀ z → r.mean z.2 ⊆ F.st z.1 ∧ (r.mean z.2).Nonempty := by
    intro z hr
    induction hr with
    | refl => exact ⟨hz, hne⟩
    | tail _ hs ih =>
      obtain ⟨p, a, hp, ha, hx', he⟩ := (r.step_charges_iff P _ _).1 hs
      rw [he]
      exact (h _ _ ih.1 ih.2).next hp ha hx'
  exact fun z hr => ⟨(key z hr).1, (key z hr).2, (h _ _ (key z hr).1 (key z hr).2).splits⟩

/-- **a rule that propagates from a pair on fulfils the aspiration there**: its value at the start
pair lies in the meaning of the start label (`AspRule.value_mem`, with the pairs reached in place
of an invariant; the family is not used).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the event game form
* `r`: the rule
* `P`: the set-valued specification
* `contV`: the continuation value at terminal states
* `F`: the family of sets
* `z₀`: the start pair
* `h`: the hypothesis `r.PropagatesFrom P contV F z₀`
* `hG`: the hypothesis that `G` satisfies the rank law
* `hr`: the hypothesis `r.OnMenu G`
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`

The result is `r.value P contV z₀ ∈ r.mean z₀.2`. -/
theorem PropagatesFrom.value_mem {r : AspRule S X K V Λ} {P : SetSpec G V} {contV : X → V}
    {F : Family G V} {z₀ : X × Λ} (h : r.PropagatesFrom P contV F z₀) (hG : G.RankLaw)
    (hr : r.OnMenu G) (hσ : P.σ.OnMenu G) : r.value P contV z₀ ∈ r.mean z₀.2 := by
  have hon := r.policy_onMenu P.σ P.free hr hσ
  refine value_induction (G.augment_rankLaw r.updDraw r.updLand hG)
    (Staged.linear_local _ _ hon _ _ _) 0
    (fun z u => r.Reached P z₀ z → u ∈ r.mean z.2) ?_ z₀ Relation.ReflTransGen.refl
  rintro ⟨x, ℓ⟩ v hv hx
  have hs := (h _ hx).2.2
  simp only [Staged.step, Staged.linear, form, augment_isTerminal]
  simp only [augment, FinDist.expect_map]
  by_cases ht : G.isTerminal x = true
  · have hnil : (G.pre x).entries = [] := by
      simpa [isTerminal] using ht
    simp only [ht, ↓reduceIte, FinDist.expect, hnil, List.map_nil, List.sum_nil, add_zero]
    exact hs.term ht
  · have ht' : G.isTerminal x = false := by simpa using ht
    simp only [ht', Bool.false_eq_true, ↓reduceIte, zero_add]
    refine hs.draw ht' (expect_mem_setSum _ _ _ fun p hp => hs.move p hp ?_)
    refine expect_mem_setSum _ _ _ fun a ha => expect_mem_setSum _ _ _ fun x' hx' => ?_
    have ha' : a ∈ G.menuAt p.1 p.2 := hon _ _ a ha
    refine Set.add_mem_add rfl (Set.smul_mem_smul_set ?_)
    have hmove : (G.augment r.updDraw r.updLand).IsMove
        ⟨(x, ℓ), p.1, (p.2, r.updDraw ℓ x p.1 p.2), a,
          (x', r.updLand (r.updDraw ℓ x p.1 p.2) p.1 p.2 a x')⟩ :=
      (G.augment_isMove r.updDraw r.updLand _).2 ⟨⟨hp, ha', hx'⟩, rfl, rfl⟩
    exact hv _ hmove rfl (reached_next hx hp ha hx')

end Propagates

end AspRule

/-! ### The intended claim -/

/-- **the intended form of `exists_rule`**, as a claim: under the hypotheses of `exists_rule` there
is a rule on the menus, with aspiration sets as labels, that propagates its aspirations inside the
family from `(x₀, ℰ)` on (`AspRule.PropagatesFrom`, the weak reading).  By
`AspRule.PropagatesFrom.value_mem` this implies the conclusion of `exists_rule`.  Status
[disproved]: `not_existsPropagatingRule` (`Trial/Aspiration/RuleCounter.lean`); with
`SourceDetermined G` it holds, in the strong reading (`exists_rule_of_sourceDetermined`,
`SafeAgents/Aspiration/RuleRepair.lean`).

No parameters.  Bound in the statement: `S`, `X`, `K`, `D`, `V`, the signature, the states, the
scalars (an ordered field), the laws of waiting times and the vectors of values; `G`, a well-formed
form; `P`, the set-valued specification, with `P.σ` a policy at the draws; `contV`, the continuation
value at terminal states, with `P.cont x = {contV x}`; `F`, a self-supporting family of convex
sets; `x₀`, the start state; `ℰ`, a non-empty aspiration inside `F.st x₀`; `r`, the rule.

The result is a proposition. -/
def ExistsPropagatingRule : Prop :=
  ∀ (S : GameSig) (X K D V : Type) [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
    [IsStrictOrderedRing K] [WaitWF D] (G : EventGameForm S X K D) (P : SetSpec G V)
    (contV : X → V) (F : Family G V) (x₀ : X) (ℰ : Set V),
    G.WF → P.σ.IsPolicyAtDraws G → (∀ x, P.cont x = {contV x}) → P.SelfSupporting F →
    (∀ x, Convex K (F.st x)) → (∀ x e y, Convex K (F.pend x e y)) →
    (∀ x e y a, Convex K (F.act x e y a)) → ℰ ⊆ F.st x₀ → ℰ.Nonempty →
    ∃ r : AspRule S X K V (Set V), r.mean = id ∧ r.OnMenu G ∧ r.PropagatesFrom P contV F (x₀, ℰ)

end Aspiration

end SafeAgents
