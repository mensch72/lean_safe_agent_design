import Trial.Aspiration.Rule
import Trial.Aspiration.SetValuedSplit

/-!
# Trial: a rule that keeps its aspirations inside a family (plan task 9.2)

`exists_rule` (`Trial/Aspiration/RuleExists.lean`) asks only that the value of a rule lies in the
aspiration; its labels may be any sets.  This file states what "a rule that propagates inside a
self-supporting family" means, and proves it where the source of a move can be read.

* **The pairs reached.**  `AspRule.Reached` (positive probability under the rule),
  `AspRule.step_charges_iff`, `AspRule.reached_next`.
* **Propagation, two readings.**  `AspRule.KeepsInside` (weak: at every reached pair the label
  means a non-empty aspiration inside `F.st`, and the rule splits it) and `AspRule.PropagatesAt`
  (strong: the stages are crossed by `DrawSplit`, `ActSplit` and `LandSplit` inside the family).
  `PropagatesAt.splits`, `PropagatesAt.next`, `keepsInside_of_propagatesAt`;
  `KeepsInside.value_mem`: the value then lies in the aspiration.
* **The intended claim.**  `ExistsPropagatingRule`: the hypotheses of `exists_rule`, with the
  conclusion `KeepsInside`.  It is false (`not_existsPropagatingRule` in
  `Trial/Aspiration/RuleCounter.lean`): the rule's law does not read the source of a move.
* **The repairs.**  `exists_rule_of_sourceDetermined`: with `SourceDetermined G` one rule
  propagates (strong reading) from every state and every non-empty aspiration in the family
  (`sourceDetermined_of_pre_self`: the hypothesis holds where every event is drawn at the source
  itself).  `exists_rule_sourceLabel`: the same for every form, with the source stored in the
  label.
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

/-- **the rule keeps its aspirations inside the family** (the weak reading of "propagates"): at
every pair reached from `z₀` the label means a non-empty aspiration inside the family's set at the
state, and the rule splits this aspiration (`AspRule.Splits`).  Nothing is asked of the labels
between the draw and the landing, nor that the free movers' laws are probabilities.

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
def KeepsInside (r : AspRule S X K V Λ) (P : SetSpec G V) (contV : X → V) (F : Family G V)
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

/-- **the strong reading implies the weak one**: a rule that propagates every non-empty aspiration
inside the family keeps its aspirations inside the family from every such aspiration.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the event game form
* `r`: the rule
* `P`: the set-valued specification
* `contV`: the continuation value at terminal states
* `F`: the family of sets
* `h`: the hypothesis that the rule propagates at every pair whose label means a non-empty
  aspiration inside the family
* `z₀`: the start pair
* `hz`, `hne`: the hypotheses that the start label means a non-empty aspiration inside `F.st z₀.1`

The result is `r.KeepsInside P contV F z₀`. -/
theorem keepsInside_of_propagatesAt {r : AspRule S X K V Λ} {P : SetSpec G V} {contV : X → V}
    {F : Family G V}
    (h : ∀ x ℓ, r.mean ℓ ⊆ F.st x → (r.mean ℓ).Nonempty → r.PropagatesAt P contV F x ℓ)
    (z₀ : X × Λ) (hz : r.mean z₀.2 ⊆ F.st z₀.1) (hne : (r.mean z₀.2).Nonempty) :
    r.KeepsInside P contV F z₀ := by
  have key : ∀ z, r.Reached P z₀ z → r.mean z.2 ⊆ F.st z.1 ∧ (r.mean z.2).Nonempty := by
    intro z hr
    induction hr with
    | refl => exact ⟨hz, hne⟩
    | tail _ hs ih =>
      obtain ⟨p, a, hp, ha, hx', he⟩ := (r.step_charges_iff P _ _).1 hs
      rw [he]
      exact (h _ _ ih.1 ih.2).next hp ha hx'
  exact fun z hr => ⟨(key z hr).1, (key z hr).2, (h _ _ (key z hr).1 (key z hr).2).splits⟩

/-- **a rule that keeps its aspirations inside the family reaches the aspiration**: its value at
the start pair lies in the meaning of the start label (`AspRule.value_mem`, with the pairs reached
in place of an invariant; the family is not used).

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
* `h`: the hypothesis `r.KeepsInside P contV F z₀`
* `hG`: the hypothesis that `G` satisfies the rank law
* `hr`: the hypothesis `r.OnMenu G`
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`

The result is `r.value P contV z₀ ∈ r.mean z₀.2`. -/
theorem KeepsInside.value_mem {r : AspRule S X K V Λ} {P : SetSpec G V} {contV : X → V}
    {F : Family G V} {z₀ : X × Λ} (h : r.KeepsInside P contV F z₀) (hG : G.RankLaw)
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
is a rule on the menus, with aspiration sets as labels, that keeps its aspirations inside the
family from `(x₀, ℰ)` (`AspRule.KeepsInside`).  By `AspRule.KeepsInside.value_mem` this implies the
conclusion of `exists_rule`.  Status [disproved]: `not_existsPropagatingRule`
(`Trial/Aspiration/RuleCounter.lean`); with `SourceDetermined G` it holds
(`exists_rule_of_sourceDetermined`).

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
    ∃ r : AspRule S X K V (Set V), r.mean = id ∧ r.OnMenu G ∧ r.KeepsInside P contV F (x₀, ℰ)

/-! ### The repairs -/

section Repair

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] [IsStrictOrderedRing K]

/-- the crossing of one pending move, for a given source: a law and labels after the landing that
serve the aspiration `ℓ` of the pending move whenever it is a non-empty set inside the family.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `P`: the set-valued specification
* `hσ`: the hypothesis that `P.σ` is a policy at the draws
* `F`: the family of sets
* `hF`: the hypothesis that `F` is self-supporting for `P`
* `hst`, `hact`: the hypotheses that the sets of `F` at states and at actions are convex
* `x`: the source
* `e`, `y`: the event type and the pre-event state of the pending move
* `ℓ`: the aspiration of the pending move

The result is a law `q` on the menu of `(e, y)`, equal to `P.σ e y` or a probability, and sets
`L a x'`, such that, if `x` draws `(e, y)` and `ℓ` is a non-empty set inside `F.pend x e y`, there
are aspirations `ℰ'` of the actions with `P.ActSplit F x e y ℓ q ℰ'` and, at every charged action
`a`, `P.LandSplit F x e y a (ℰ' a) (L a)`. -/
theorem exists_crossing [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) {F : Family G V} (hF : P.SelfSupporting F)
    (hst : ∀ x, Convex K (F.st x)) (hact : ∀ x e y a, Convex K (F.act x e y a))
    (x : X) (e : S.E) (y : X) (ℓ : Set V) :
    ∃ (q : FinDist K S.A) (L : S.A → X → Set V),
      (∀ a, q.Charges a → a ∈ G.menuAt e y) ∧ (q = P.σ e y ∨ q.IsProb) ∧
      ((G.pre x).Charges (e, y) → ℓ ⊆ F.pend x e y → ℓ.Nonempty →
        ∃ ℰ' : S.A → Set V, P.ActSplit F x e y ℓ q ℰ' ∧
          ∀ a, q.Charges a → P.LandSplit F x e y a (ℰ' a) (L a)) := by
  classical
  by_cases h : (G.pre x).Charges (e, y) ∧ ℓ ⊆ F.pend x e y ∧ ℓ.Nonempty
  swap
  · exact ⟨P.σ e y, fun _ _ => ∅, hσ.onMenu e y, Or.inl rfl,
      fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  obtain ⟨hp, hℓ, hne⟩ := h
  obtain ⟨q, ℰ', hq⟩ := P.exists_actSplit hG hσ hF hact x (e, y) hp ℓ hℓ hne
  have hmenu : ∀ a, q.Charges a → a ∈ G.menuAt e y := by
    intro a ha
    by_cases hfree : P.free (S.owner e) = true
    · exact (hq.1 hfree).2 a ha
    · rw [hq.2.1 (by simpa using hfree)] at ha
      exact hσ.onMenu e y a ha
  have hprob : q = P.σ e y ∨ q.IsProb := by
    by_cases hfree : P.free (S.owner e) = true
    · exact Or.inr (hq.1 hfree).1
    · exact Or.inl (hq.2.1 (by simpa using hfree))
  have hL : ∀ a, ∃ L : X → Set V, q.Charges a → P.LandSplit F x e y a (ℰ' a) L := by
    intro a
    by_cases ha : q.Charges a
    · obtain ⟨L, hL⟩ := P.exists_landSplit hG hF hst x (e, y) hp a (hmenu a ha) (ℰ' a)
        (hq.2.2.1 a ha).1 (hq.2.2.1 a ha).2
      exact ⟨L, fun _ => hL⟩
    · exact ⟨fun _ => ∅, fun h => absurd h ha⟩
  choose L hL using hL
  exact ⟨q, L, hmenu, hprob, fun _ _ _ => ⟨ℰ', hq, hL⟩⟩

omit [IsStrictOrderedRing K] in
/-- a rule that reads off the chosen crossings propagates every non-empty aspiration inside the
family.  The two repairs differ only in how the rule finds the source of a pending move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`, `Λ`: the vectors of values and the labels of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the event game form
* `P`: the set-valued specification
* `contV`: the continuation value at terminal states
* `hcont`: the hypothesis that the continuation sets are the singletons `{contV x}`
* `F`: the family of sets
* `hF`: the hypothesis that `F` is self-supporting for `P`
* `r`: the rule
* `D'`: the chosen aspirations after the draw, for every source and aspiration
* `hD`: the hypothesis that they are draw splits
* `q`, `L`: the chosen laws and aspirations after the landing, for every source, pending move and
  aspiration
* `hcross`: the hypothesis that they cross every pending move (`exists_crossing`)
* `hrD`, `hrq`, `hrL`: the hypotheses that the rule's labels after the draw, its laws and its labels
  after the landing are the chosen ones, at the charged draws
* `x`, `ℓ`: the state and its label
* `hℓ`, `hne`: the hypotheses that the label means a non-empty aspiration inside `F.st x`

The result is `r.PropagatesAt P contV F x ℓ`. -/
theorem propagatesAt_of_crossing {Λ : Type} {G : EventGameForm S X K D} (P : SetSpec G V)
    (contV : X → V) (hcont : ∀ x, P.cont x = {contV x}) {F : Family G V}
    (hF : P.SelfSupporting F) (r : AspRule S X K V Λ) (D' : X → Set V → S.E → X → Set V)
    (hD : ∀ x ℓ, G.isTerminal x = false → ℓ ⊆ F.st x → ℓ.Nonempty →
      SetSpec.DrawSplit F x ℓ (D' x ℓ))
    (q : X → S.E → X → Set V → FinDist K S.A) (L : X → S.E → X → Set V → S.A → X → Set V)
    (hcross : ∀ x e y ℓ, (G.pre x).Charges (e, y) → ℓ ⊆ F.pend x e y → ℓ.Nonempty →
      ∃ ℰ' : S.A → Set V, P.ActSplit F x e y ℓ (q x e y ℓ) ℰ' ∧
        ∀ a, (q x e y ℓ).Charges a → P.LandSplit F x e y a (ℰ' a) (L x e y ℓ a))
    (hrD : ∀ ℓ x e y, r.mean (r.updDraw ℓ x e y) = D' x (r.mean ℓ) e y)
    (hrq : ∀ ℓ x e y, (G.pre x).Charges (e, y) →
      r.pol (r.updDraw ℓ x e y) e y = q x e y (D' x (r.mean ℓ) e y))
    (hrL : ∀ ℓ x e y a x', (G.pre x).Charges (e, y) →
      r.mean (r.updLand (r.updDraw ℓ x e y) e y a x') = L x e y (D' x (r.mean ℓ) e y) a x')
    (x : X) (ℓ : Λ) (hℓ : r.mean ℓ ⊆ F.st x) (hne : (r.mean ℓ).Nonempty) :
    r.PropagatesAt P contV F x ℓ where
  term ht := by
    obtain ⟨u, hu⟩ := hne
    have h1 := hF.st x (hℓ hu)
    have hnil : (G.pre x).entries = [] := by simpa [isTerminal] using ht
    have h2 : u = contV x := by
      simpa [SetSpec.stages, ht, hcont, FinDist.setSum, hnil] using h1
    exact h2 ▸ hu
  draw ht := by
    simp only [hrD]
    exact hD x _ ht hℓ hne
  move := by
    rintro ⟨e, y⟩ hp
    have ht : G.isTerminal x = false := by
      by_contra h
      have hnil : (G.pre x).entries = [] := by simpa [isTerminal] using h
      obtain ⟨w, hw, -⟩ := hp
      rw [hnil] at hw
      cases hw
    obtain ⟨hin, hne'⟩ := (hD x _ ht hℓ hne).1 (e, y) hp
    obtain ⟨ℰ', hact, hland⟩ := hcross x e y _ hp hin hne'
    have hlaw : r.policy P.free P.σ e (y, r.updDraw ℓ x e y)
        = q x e y (D' x (r.mean ℓ) e y) := by
      simp only [AspRule.policy]
      split_ifs with hfree
      · exact hrq ℓ x e y hp
      · exact (hact.2.1 (by simpa using hfree)).symm
    refine ⟨ℰ', ?_, ?_⟩
    · simp only [hlaw, hrD]
      exact hact
    · simp only [hlaw, hrL _ _ _ _ _ _ hp]
      exact hland

/-- a charged draw of a well-formed form belongs to a move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the weights
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `x`: the source
* `p`: the draw
* `hp`: the hypothesis that the draw law at `x` charges `p`

The result is a move of `G` with source `x`, event type `p.1` and pre-event state `p.2`. -/
theorem exists_isMove_of_charges [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) {x : X}
    {p : S.E × X} (hp : (G.pre x).Charges p) :
    ∃ m, G.IsMove m ∧ m.src = x ∧ m.e = p.1 ∧ m.y = p.2 := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hG.menu_ok x p hp).1
  obtain ⟨x', hx'⟩ := exists_charges_of_mass _ (hG.land_prob x p hp a ha).2
  exact ⟨⟨x, p.1, p.2, a, x'⟩, ⟨hp, ha, hx'⟩, rfl, rfl, rfl⟩

/-- **the repair of the intended claim** (`ExistsPropagatingRule` with `SourceDetermined G`): if the
pre-event state of a move determines its source, there is one rule on the menus, with aspiration
sets as labels, that propagates every non-empty aspiration inside a self-supporting family of
convex sets, stage by stage (`AspRule.PropagatesAt`), from every state.  Its laws are policies at
the draws; it keeps its aspirations inside the family; and its value lies in the aspiration.
This statement carries the meaning that `exists_rule` was meant to have.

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
* `hsrc`: the hypothesis that the pre-event state of a move determines its source

The result is a rule `r` with labels `Set V`, `r.mean = id`, on the menus of `G`, whose laws are
policies at the draws, such that for every state `x` and every non-empty `ℰ ⊆ F.st x` the rule
propagates at `(x, ℰ)`, keeps its aspirations inside `F` from `(x, ℰ)`, and has its value there
in `ℰ`. -/
theorem exists_rule_of_sourceDetermined [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V)
    (hcont : ∀ x, P.cont x = {contV x}) {F : Family G V} (hF : P.SelfSupporting F)
    (hst : ∀ x, Convex K (F.st x)) (hpend : ∀ x e y, Convex K (F.pend x e y))
    (hact : ∀ x e y a, Convex K (F.act x e y a)) (hsrc : SourceDetermined G) :
    ∃ r : AspRule S X K V (Set V), r.mean = id ∧ r.OnMenu G ∧
      (∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G) ∧
      ∀ (x : X) (ℰ : Set V), ℰ ⊆ F.st x → ℰ.Nonempty →
        r.PropagatesAt P contV F x ℰ ∧ r.KeepsInside P contV F (x, ℰ) ∧
          r.value P contV (x, ℰ) ∈ ℰ := by
  classical
  have hD : ∀ (x : X) (ℓ : Set V), ∃ D' : S.E → X → Set V,
      G.isTerminal x = false → ℓ ⊆ F.st x → ℓ.Nonempty → SetSpec.DrawSplit F x ℓ D' := by
    intro x ℓ
    by_cases h : G.isTerminal x = false ∧ ℓ ⊆ F.st x ∧ ℓ.Nonempty
    · obtain ⟨D', hD'⟩ := P.exists_drawSplit hG hF hpend x h.1 ℓ h.2.1 h.2.2
      exact ⟨D', fun _ _ _ => hD'⟩
    · exact ⟨fun _ _ => ∅, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose D' hD using hD
  choose q L hmenu hprob hcross using exists_crossing hG P hσ hF hst hact
  let s : S.E → X → X := fun e y =>
    if h : ∃ x, (G.pre x).Charges (e, y) then h.choose else y
  have hs : ∀ x e y, (G.pre x).Charges (e, y) → s e y = x := by
    intro x e y hp
    have hex : ∃ x, (G.pre x).Charges (e, y) := ⟨x, hp⟩
    simp only [s, hex, dite_true]
    obtain ⟨m, hm, h1, -, h2⟩ := exists_isMove_of_charges hG hex.choose_spec
    obtain ⟨m', hm', h1', -, h2'⟩ := exists_isMove_of_charges hG hp
    rw [← h1, ← h1']
    exact hsrc m m' hm hm' (h2.trans h2'.symm)
  let r : AspRule S X K V (Set V) :=
    { mean := id
      pol := fun ℓ e y => q (s e y) e y ℓ
      updDraw := fun ℓ x e y => D' x ℓ e y
      updLand := fun ℓ e y a x' => L (s e y) e y ℓ a x' }
  have hpol : ∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G := fun ℓ =>
    ⟨fun e y a ha => hmenu (s e y) e y ℓ a ha, fun x p hp hne => by
      rcases hprob (s p.1 p.2) p.1 p.2 ℓ with h | h
      · change (q (s p.1 p.2) p.1 p.2 ℓ).IsProb
        rw [h]
        exact hσ.prob x p hp hne
      · exact h⟩
  have hon : r.OnMenu G := fun ℓ e y a ha => (hpol ℓ).onMenu e y a ha
  have hprop : ∀ x ℓ, r.mean ℓ ⊆ F.st x → (r.mean ℓ).Nonempty → r.PropagatesAt P contV F x ℓ :=
    propagatesAt_of_crossing P contV hcont hF r D' hD q L hcross (fun _ _ _ _ => rfl)
      (fun ℓ x e y hp => by simp only [r, hs x e y hp, id])
      (fun ℓ x e y a x' hp => by simp only [r, hs x e y hp, id])
  refine ⟨r, rfl, hon, hpol, fun x ℰ hℰ hne => ?_⟩
  have hk := AspRule.keepsInside_of_propagatesAt hprop (x, ℰ) hℰ hne
  exact ⟨hprop x ℰ hℰ hne, hk, hk.value_mem hG.rank_lt hon hσ.onMenu⟩

/-- **a second repair, without a hypothesis on the form: the source is stored in the label.**  The
labels are pairs of a state and an aspiration, with the aspiration as meaning; the draw writes the
source of the pending move into the first component, and the law reads it there.  In this form one
rule propagates every non-empty aspiration inside the family from every state.  The rule then
acts on the source even where the information of the mover at the pre-event state does not show it
(question D11: the memory of a rule is not part of the information states).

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

The result is a rule `r` with labels `X × Set V`, `r.mean = Prod.snd`, on the menus of `G`, whose
laws are policies at the draws, such that for every state `x`, every non-empty `ℰ ⊆ F.st x` and
every state `z` stored beside it the rule propagates at `(x, (z, ℰ))`, keeps its aspirations
inside `F` from there, and has its value there in `ℰ`. -/
theorem exists_rule_sourceLabel [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V)
    (hcont : ∀ x, P.cont x = {contV x}) {F : Family G V} (hF : P.SelfSupporting F)
    (hst : ∀ x, Convex K (F.st x)) (hpend : ∀ x e y, Convex K (F.pend x e y))
    (hact : ∀ x e y a, Convex K (F.act x e y a)) :
    ∃ r : AspRule S X K V (X × Set V), r.mean = Prod.snd ∧ r.OnMenu G ∧
      (∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G) ∧
      ∀ (x : X) (ℰ : Set V), ℰ ⊆ F.st x → ℰ.Nonempty → ∀ z : X,
        r.PropagatesAt P contV F x (z, ℰ) ∧ r.KeepsInside P contV F (x, (z, ℰ)) ∧
          r.value P contV (x, (z, ℰ)) ∈ ℰ := by
  classical
  have hD : ∀ (x : X) (ℓ : Set V), ∃ D' : S.E → X → Set V,
      G.isTerminal x = false → ℓ ⊆ F.st x → ℓ.Nonempty → SetSpec.DrawSplit F x ℓ D' := by
    intro x ℓ
    by_cases h : G.isTerminal x = false ∧ ℓ ⊆ F.st x ∧ ℓ.Nonempty
    · obtain ⟨D', hD'⟩ := P.exists_drawSplit hG hF hpend x h.1 ℓ h.2.1 h.2.2
      exact ⟨D', fun _ _ _ => hD'⟩
    · exact ⟨fun _ _ => ∅, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose D' hD using hD
  choose q L hmenu hprob hcross using exists_crossing hG P hσ hF hst hact
  let r : AspRule S X K V (X × Set V) :=
    { mean := Prod.snd
      pol := fun ℓ e y => q ℓ.1 e y ℓ.2
      updDraw := fun ℓ x e y => (x, D' x ℓ.2 e y)
      updLand := fun ℓ e y a x' => (ℓ.1, L ℓ.1 e y ℓ.2 a x') }
  have hpol : ∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G := fun ℓ =>
    ⟨fun e y a ha => hmenu ℓ.1 e y ℓ.2 a ha, fun x p hp hne => by
      rcases hprob ℓ.1 p.1 p.2 ℓ.2 with h | h
      · change (q ℓ.1 p.1 p.2 ℓ.2).IsProb
        rw [h]
        exact hσ.prob x p hp hne
      · exact h⟩
  have hon : r.OnMenu G := fun ℓ e y a ha => (hpol ℓ).onMenu e y a ha
  have hprop : ∀ x ℓ, r.mean ℓ ⊆ F.st x → (r.mean ℓ).Nonempty → r.PropagatesAt P contV F x ℓ :=
    propagatesAt_of_crossing P contV hcont hF r D' hD q L hcross (fun _ _ _ _ => rfl)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)
  refine ⟨r, rfl, hon, hpol, fun x ℰ hℰ hne z => ?_⟩
  have hk := AspRule.keepsInside_of_propagatesAt hprop (x, (z, ℰ)) hℰ hne
  exact ⟨hprop x (z, ℰ) hℰ hne, hk, hk.value_mem hG.rank_lt hon hσ.onMenu⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the hypothesis `SourceDetermined` holds where the pre-event state is the source itself, as in
the decision processes of the aspiration paper (a state, an action, the next state).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`: the arithmetic of the weights
* `G`: the event game form
* `h`: the hypothesis that every charged draw from `x` has the pre-event state `x`

The result is `SourceDetermined G`. -/
theorem sourceDetermined_of_pre_self {G : EventGameForm S X K D}
    (h : ∀ x p, (G.pre x).Charges p → p.2 = x) : SourceDetermined G :=
  fun _ _ hm hm' hy => ((h _ _ hm.1).symm.trans hy).trans (h _ _ hm'.1)

end Repair

end Aspiration

end SafeAgents
