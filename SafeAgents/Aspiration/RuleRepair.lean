import SafeAgents.Aspiration.RulePropagates

/-!
# Repairs of the claim that a propagating rule exists (plan task 9.2)

`ExistsPropagatingRule` (`SafeAgents/Aspiration/RulePropagates.lean`) is false because the law of a
rule does not read the source of a pending move, while the contributions may
(`Trial/Aspiration/RuleCounter.lean`).  The repairs:

* `exists_rule_of_sharedDrawsAgree` (the general form): if the source does not matter at shared
  draws (`SharedDrawsAgree`), one rule, with aspiration sets as labels, propagates (strong reading)
  from every state and every non-empty aspiration in the family.  Two cases:
  `exists_rule_of_sourceDetermined`, where no two states share a draw
  (`sharedDrawsAgree_of_sourceDetermined`; `sourceDetermined_of_pre_self`: this holds where every
  event is drawn at the source itself); and the family of the feasibility sets, if contributions
  and factors do not read the source (`sharedDrawsAgree_feasFamily`).
* `exists_rule_sourceLabel`: the same for every form, with the source stored in the label.

In all of them the rule writes point aspirations only.  The steps: `pointOf` and the splits into
points (`drawSplit_pointOf`, `landSplit_pointOf`); the crossings of one draw and of one pending
move (`exists_drawCrossing`, `exists_crossing`); a rule that reads off the chosen crossings
propagates (`propagatesAt_of_crossing`).
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V : Type}

/-! ### Splits into point aspirations -/

section Points

open Classical in
/-- a set with one chosen point of `A`, empty if `A` is empty.

* `V`: the vectors of values
* `A`: the set

The result is `{u}` for a chosen `u ∈ A`, or `∅`. -/
noncomputable def pointOf (A : Set V) : Set V := if h : A.Nonempty then {h.some} else ∅

/-- the chosen point lies in the set.

* `V`: the vectors of values
* `A`: the set

The result is `pointOf A ⊆ A`. -/
theorem pointOf_subset (A : Set V) : pointOf A ⊆ A := by
  unfold pointOf
  split_ifs with h
  · exact Set.singleton_subset_iff.2 h.some_mem
  · exact Set.empty_subset _

/-- a non-empty set has a chosen point.

* `V`: the vectors of values
* `A`: the set
* `h`: the hypothesis that it is not empty

The result is `(pointOf A).Nonempty`. -/
theorem pointOf_nonempty {A : Set V} (h : A.Nonempty) : (pointOf A).Nonempty := by
  simp [pointOf, h]

/-- the set with the chosen point has at most one element, so it is convex
(`Set.Subsingleton.convex`).

* `V`: the vectors of values
* `A`: the set

The result is `(pointOf A).Subsingleton`. -/
theorem pointOf_subsingleton (A : Set V) : (pointOf A).Subsingleton := by
  unfold pointOf
  split_ifs
  · exact Set.subsingleton_singleton
  · exact Set.subsingleton_empty

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] {G : EventGameForm S X K D}

/-- a draw split stays one when every set is replaced by one of its points.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the event game form
* `F`: the family of sets
* `x`: the state
* `ℰ`: the aspiration at `x`
* `ℰ'`: the aspirations after the draw
* `h`: the hypothesis that they are a draw split

The result is `SetSpec.DrawSplit F x ℰ (fun e y => pointOf (ℰ' e y))`. -/
theorem drawSplit_pointOf {F : Family G V} {x : X} {ℰ : Set V} {ℰ' : S.E → X → Set V}
    (h : SetSpec.DrawSplit F x ℰ ℰ') :
    SetSpec.DrawSplit F x ℰ fun e y => pointOf (ℰ' e y) :=
  ⟨fun p hp => ⟨(pointOf_subset _).trans (h.1 p hp).1, pointOf_nonempty (h.1 p hp).2⟩,
    (setSum_mono _ _ _ fun _ _ => pointOf_subset _).trans h.2⟩

/-- a landing split stays one when every set is replaced by one of its points.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the arithmetic of the weights
  and of the vectors
* `G`: the event game form
* `P`: the set-valued specification
* `F`: the family of sets
* `x`, `e`, `y`, `a`: the source, the event type, the pre-event state and the action
* `ℰ`: the aspiration of the action
* `ℰ'`: the aspirations after the landing
* `h`: the hypothesis that they are a landing split

The result is `P.LandSplit F x e y a ℰ (fun x' => pointOf (ℰ' x'))`. -/
theorem landSplit_pointOf {P : SetSpec G V} {F : Family G V} {x : X} {e : S.E} {y : X} {a : S.A}
    {ℰ : Set V} {ℰ' : X → Set V} (h : P.LandSplit F x e y a ℰ ℰ') :
    P.LandSplit F x e y a ℰ fun x' => pointOf (ℰ' x') :=
  ⟨fun x' hx' => ⟨(pointOf_subset _).trans (h.1 x' hx').1, pointOf_nonempty (h.1 x' hx').2⟩,
    (setSum_mono _ _ _ fun _ _ => Set.add_subset_add_left
      (Set.smul_set_mono (pointOf_subset _))).trans h.2⟩

end Points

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
`L a x'` of at most one point, such that, if `x` draws `(e, y)` and `ℓ` is a non-empty set inside
`F.pend x e y`, there are aspirations `ℰ'` of the actions with `P.ActSplit F x e y ℓ q ℰ'` and, at
every charged action `a`, `P.LandSplit F x e y a (ℰ' a) (L a)`. -/
theorem exists_crossing [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) {F : Family G V} (hF : P.SelfSupporting F)
    (hst : ∀ x, Convex K (F.st x)) (hact : ∀ x e y a, Convex K (F.act x e y a))
    (x : X) (e : S.E) (y : X) (ℓ : Set V) :
    ∃ (q : FinDist K S.A) (L : S.A → X → Set V),
      (∀ a, q.Charges a → a ∈ G.menuAt e y) ∧ (q = P.σ e y ∨ q.IsProb) ∧
      (∀ a x', (L a x').Subsingleton) ∧
      ((G.pre x).Charges (e, y) → ℓ ⊆ F.pend x e y → ℓ.Nonempty →
        ∃ ℰ' : S.A → Set V, P.ActSplit F x e y ℓ q ℰ' ∧
          ∀ a, q.Charges a → P.LandSplit F x e y a (ℰ' a) (L a)) := by
  classical
  by_cases h : (G.pre x).Charges (e, y) ∧ ℓ ⊆ F.pend x e y ∧ ℓ.Nonempty
  swap
  · exact ⟨P.σ e y, fun _ _ => ∅, hσ.onMenu e y, Or.inl rfl,
      fun _ _ => Set.subsingleton_empty, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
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
  exact ⟨q, fun a x' => pointOf (L a x'), hmenu, hprob, fun _ _ => pointOf_subsingleton _,
    fun _ _ _ => ⟨ℰ', hq, fun a ha => landSplit_pointOf (hL a ha)⟩⟩

/-- the crossing of the draw: aspirations of at most one point after the draw that serve the
aspiration `ℓ` of a state whenever it is a non-empty set inside the family.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `P`: the set-valued specification
* `F`: the family of sets
* `hF`: the hypothesis that `F` is self-supporting for `P`
* `hpend`: the hypothesis that the sets of `F` at pending moves are convex
* `x`: the state
* `ℓ`: the aspiration at `x`

The result is sets `D' e y` of at most one point such that, if `x` is not terminal and `ℓ` is a
non-empty set inside `F.st x`, `SetSpec.DrawSplit F x ℓ D'`. -/
theorem exists_drawCrossing [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF) (P : SetSpec G V)
    {F : Family G V} (hF : P.SelfSupporting F) (hpend : ∀ x e y, Convex K (F.pend x e y)) (x : X)
    (ℓ : Set V) : ∃ D' : S.E → X → Set V, (∀ e y, (D' e y).Subsingleton) ∧
      (G.isTerminal x = false → ℓ ⊆ F.st x → ℓ.Nonempty → SetSpec.DrawSplit F x ℓ D') := by
  by_cases h : G.isTerminal x = false ∧ ℓ ⊆ F.st x ∧ ℓ.Nonempty
  · obtain ⟨D', hD'⟩ := P.exists_drawSplit hG hF hpend x h.1 ℓ h.2.1 h.2.2
    exact ⟨fun e y => pointOf (D' e y), fun _ _ => pointOf_subsingleton _,
      fun _ _ _ => drawSplit_pointOf hD'⟩
  · exact ⟨fun _ _ => ∅, fun _ _ => Set.subsingleton_empty, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩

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

/-- in a well-formed form with `SourceDetermined` two states that draw the same pending move are
equal.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the weights
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `hsrc`: the hypothesis that the pre-event state of a move determines its source
* `x`, `x'`: the two states
* `p`: the pending move
* `hp`, `hp'`: the hypotheses that both draw `p` with non-zero weight

The result is `x = x'`. -/
theorem source_unique [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    (hsrc : SourceDetermined G) {x x' : X} {p : S.E × X} (hp : (G.pre x).Charges p)
    (hp' : (G.pre x').Charges p) : x = x' := by
  obtain ⟨m, hm, h1, -, h2⟩ := exists_isMove_of_charges hG hp
  obtain ⟨m', hm', h1', -, h2'⟩ := exists_isMove_of_charges hG hp'
  rw [← h1, ← h1']
  exact hsrc m m' hm hm' (h2.trans h2'.symm)

/-- **the source does not matter at shared draws**: two states that draw the same pending move have
the same sets of the family there, and the same contributions and factors of its moves.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the arithmetic of the vectors
* `G`: the event game form
* `P`: the set-valued specification, read for `P.cm` and `P.κ`
* `F`: the family of sets, read at the pending moves and the actions

The result is the proposition that, for all states `x`, `x'` and every pending move `p` that both
draw with non-zero weight, `F.pend`, `F.act`, `P.cm` and `P.κ` agree at the sources `x` and `x'` of
`p`. -/
def SharedDrawsAgree {G : EventGameForm S X K D} (P : SetSpec G V) (F : Family G V) : Prop :=
  ∀ x x' p, (G.pre x).Charges p → (G.pre x').Charges p →
    F.pend x p.1 p.2 = F.pend x' p.1 p.2 ∧ F.act x p.1 p.2 = F.act x' p.1 p.2 ∧
      ∀ a z, P.cm ⟨x, p.1, p.2, a, z⟩ = P.cm ⟨x', p.1, p.2, a, z⟩ ∧
        P.κ ⟨x, p.1, p.2, a, z⟩ = P.κ ⟨x', p.1, p.2, a, z⟩

/-- with `SourceDetermined` no two states share a draw, so the source does not matter at shared
draws.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the arithmetic of the vectors
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `hsrc`: the hypothesis that the pre-event state of a move determines its source
* `P`: the set-valued specification
* `F`: the family of sets

The result is `SharedDrawsAgree P F`. -/
theorem sharedDrawsAgree_of_sourceDetermined [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    (hsrc : SourceDetermined G) (P : SetSpec G V) (F : Family G V) : SharedDrawsAgree P F := by
  intro x x' p hp hp'
  obtain rfl := source_unique hG hsrc hp hp'
  exact ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩

omit [IsStrictOrderedRing K] in
/-- if the contributions and the factors do not read the source, the source does not matter for the
family of the feasibility sets.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the arithmetic of the vectors
* `G`: the event game form
* `P`: the set-valued specification
* `h`: the hypothesis that `P.cm` and `P.κ` have the same value at two moves that differ in the
  source only

The result is `SharedDrawsAgree P P.feasFamily`. -/
theorem sharedDrawsAgree_feasFamily {G : EventGameForm S X K D} (P : SetSpec G V)
    (h : ∀ x x' e y a z, P.cm ⟨x, e, y, a, z⟩ = P.cm ⟨x', e, y, a, z⟩ ∧
      P.κ ⟨x, e, y, a, z⟩ = P.κ ⟨x', e, y, a, z⟩) : SharedDrawsAgree P P.feasFamily := by
  intro x x' p _ _
  have hact : P.feasAct x p.1 p.2 = P.feasAct x' p.1 p.2 := by
    funext a
    simp only [SetSpec.feasAct, SetSpec.stages, (h x x' p.1 p.2 a _).1, (h x x' p.1 p.2 a _).2]
  refine ⟨?_, hact, fun a z => h x x' p.1 p.2 a z⟩
  change P.stages.act x p.1 p.2 (P.feasAct x p.1 p.2)
    = P.stages.act x' p.1 p.2 (P.feasAct x' p.1 p.2)
  rw [hact]
  rfl

/-- **the general repair of the intended claim** (`ExistsPropagatingRule` with
`SharedDrawsAgree P F`): if the source does not matter at shared draws, there is one rule on the
menus, with aspiration sets as labels, that propagates every non-empty aspiration inside a
self-supporting family of convex sets, stage by stage (`AspRule.PropagatesAt`), from every state
on, and fulfils it.  Its laws are policies at the draws.  The labels that it writes have at most
one point, so they are convex: point aspirations suffice.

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
* `hsh`: the hypothesis that the source does not matter at shared draws

The result is a rule `r` with labels `Set V`, `r.mean = id`, on the menus of `G`, whose laws are
policies at the draws and whose updates write sets of at most one point, such that for every
state `x` and every non-empty `ℰ ⊆ F.st x` the rule propagates at `(x, ℰ)` (strong reading) and
from `(x, ℰ)` on (weak reading), and has its value there in `ℰ`. -/
theorem exists_rule_of_sharedDrawsAgree [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V)
    (hcont : ∀ x, P.cont x = {contV x}) {F : Family G V} (hF : P.SelfSupporting F)
    (hst : ∀ x, Convex K (F.st x)) (hpend : ∀ x e y, Convex K (F.pend x e y))
    (hact : ∀ x e y a, Convex K (F.act x e y a)) (hsh : SharedDrawsAgree P F) :
    ∃ r : AspRule S X K V (Set V), r.mean = id ∧ r.OnMenu G ∧
      (∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G) ∧
      (∀ ℓ x e y, (r.mean (r.updDraw ℓ x e y)).Subsingleton) ∧
      (∀ ℓ e y a x', (r.mean (r.updLand ℓ e y a x')).Subsingleton) ∧
      ∀ (x : X) (ℰ : Set V), ℰ ⊆ F.st x → ℰ.Nonempty →
        r.PropagatesAt P contV F x ℰ ∧ r.PropagatesFrom P contV F (x, ℰ) ∧
          r.value P contV (x, ℰ) ∈ ℰ := by
  classical
  choose D' hDs hD using exists_drawCrossing hG P hF hpend
  choose q L hmenu hprob hLs hcross using exists_crossing hG P hσ hF hst hact
  let s : S.E → X → X := fun e y =>
    if h : ∃ x, (G.pre x).Charges (e, y) then h.choose else y
  -- the crossing chosen for one source of a pending move serves its other sources
  have hcross' : ∀ x e y ℓ, (G.pre x).Charges (e, y) → ℓ ⊆ F.pend x e y → ℓ.Nonempty →
      ∃ ℰ' : S.A → Set V, P.ActSplit F x e y ℓ (q (s e y) e y ℓ) ℰ' ∧
        ∀ a, (q (s e y) e y ℓ).Charges a →
          P.LandSplit F x e y a (ℰ' a) (L (s e y) e y ℓ a) := by
    intro x e y ℓ hp hℓ hne
    have hex : ∃ x, (G.pre x).Charges (e, y) := ⟨x, hp⟩
    have hs : (G.pre (s e y)).Charges (e, y) := by
      simp only [s, hex, dite_true]
      exact hex.choose_spec
    obtain ⟨h1, h2, h3⟩ := hsh x (s e y) (e, y) hp hs
    simp only at h1 h2 h3
    obtain ⟨ℰ', hA, hB⟩ := hcross (s e y) e y ℓ hs (h1 ▸ hℓ) hne
    refine ⟨ℰ', ?_, fun a ha => ?_⟩
    · simpa only [SetSpec.ActSplit, h2] using hA
    · simpa only [SetSpec.LandSplit, (h3 a _).1, (h3 a _).2] using hB a ha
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
    propagatesAt_of_crossing P contV hcont hF r D' hD (fun _ e y ℓ => q (s e y) e y ℓ)
      (fun _ e y ℓ => L (s e y) e y ℓ) hcross' (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ _ _ _ => rfl)
  refine ⟨r, rfl, hon, hpol, fun ℓ x e y => hDs x ℓ e y,
    fun ℓ e y a x' => hLs (s e y) e y ℓ a x', fun x ℰ hℰ hne => ?_⟩
  have hk := AspRule.propagatesFrom_of_propagatesAt hprop (x, ℰ) hℰ hne
  exact ⟨hprop x ℰ hℰ hne, hk, hk.value_mem hG.rank_lt hon hσ.onMenu⟩

/-- **the repair of the intended claim** (`ExistsPropagatingRule` with `SourceDetermined G`): if the
pre-event state of a move determines its source, there is one rule on the menus, with aspiration
sets as labels, that propagates every non-empty aspiration inside a self-supporting family of
convex sets, stage by stage (`AspRule.PropagatesAt`), from every state on, and fulfils it.  Its
laws are policies at the draws.  The labels that it writes have at most one point, so they are
convex: point aspirations suffice.  This statement carries the meaning that `exists_rule` was
meant to have.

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
policies at the draws and whose updates write sets of at most one point, such that for every
state `x` and every non-empty `ℰ ⊆ F.st x` the rule propagates at `(x, ℰ)` (strong reading) and
from `(x, ℰ)` on (weak reading), and has its value there in `ℰ`. -/
theorem exists_rule_of_sourceDetermined [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V)
    (hcont : ∀ x, P.cont x = {contV x}) {F : Family G V} (hF : P.SelfSupporting F)
    (hst : ∀ x, Convex K (F.st x)) (hpend : ∀ x e y, Convex K (F.pend x e y))
    (hact : ∀ x e y a, Convex K (F.act x e y a)) (hsrc : SourceDetermined G) :
    ∃ r : AspRule S X K V (Set V), r.mean = id ∧ r.OnMenu G ∧
      (∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G) ∧
      (∀ ℓ x e y, (r.mean (r.updDraw ℓ x e y)).Subsingleton) ∧
      (∀ ℓ e y a x', (r.mean (r.updLand ℓ e y a x')).Subsingleton) ∧
      ∀ (x : X) (ℰ : Set V), ℰ ⊆ F.st x → ℰ.Nonempty →
        r.PropagatesAt P contV F x ℰ ∧ r.PropagatesFrom P contV F (x, ℰ) ∧
          r.value P contV (x, ℰ) ∈ ℰ :=
  exists_rule_of_sharedDrawsAgree hG P hσ contV hcont hF hst hpend hact
    (sharedDrawsAgree_of_sourceDetermined hG hsrc P F)

/-- **a second repair, without a hypothesis on the form: the source is stored in the label.**  The
labels are pairs of a state and an aspiration, with the aspiration as meaning; the draw writes the
source of the pending move into the first component, and the law reads it there.  In this form one
rule propagates every non-empty aspiration inside the family from every state on, and fulfils it.
The rule then acts on the source even where the information of the mover at the pre-event state
does not show it (question D11: the memory of a rule is not part of the information states).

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
laws are policies at the draws and whose updates write aspirations of at most one point, such
that for every state `x`, every non-empty `ℰ ⊆ F.st x` and every state `z` stored beside it the
rule propagates at `(x, (z, ℰ))` (strong reading) and from there on (weak reading), and has its
value there in `ℰ`. -/
theorem exists_rule_sourceLabel [WaitWF D] {G : EventGameForm S X K D} (hG : G.WF)
    (P : SetSpec G V) (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V)
    (hcont : ∀ x, P.cont x = {contV x}) {F : Family G V} (hF : P.SelfSupporting F)
    (hst : ∀ x, Convex K (F.st x)) (hpend : ∀ x e y, Convex K (F.pend x e y))
    (hact : ∀ x e y a, Convex K (F.act x e y a)) :
    ∃ r : AspRule S X K V (X × Set V), r.mean = Prod.snd ∧ r.OnMenu G ∧
      (∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G) ∧
      (∀ ℓ x e y, (r.mean (r.updDraw ℓ x e y)).Subsingleton) ∧
      (∀ ℓ e y a x', (r.mean (r.updLand ℓ e y a x')).Subsingleton) ∧
      ∀ (x : X) (ℰ : Set V), ℰ ⊆ F.st x → ℰ.Nonempty → ∀ z : X,
        r.PropagatesAt P contV F x (z, ℰ) ∧ r.PropagatesFrom P contV F (x, (z, ℰ)) ∧
          r.value P contV (x, (z, ℰ)) ∈ ℰ := by
  classical
  choose D' hDs hD using exists_drawCrossing hG P hF hpend
  choose q L hmenu hprob hLs hcross using exists_crossing hG P hσ hF hst hact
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
  refine ⟨r, rfl, hon, hpol, fun ℓ x e y => hDs x ℓ.2 e y,
    fun ℓ e y a x' => hLs ℓ.1 e y ℓ.2 a x', fun x ℰ hℰ hne z => ?_⟩
  have hk := AspRule.propagatesFrom_of_propagatesAt hprop (x, (z, ℰ)) hℰ hne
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
