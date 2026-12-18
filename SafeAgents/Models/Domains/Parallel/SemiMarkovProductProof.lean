import SafeAgents.Models.Domains.Parallel.TickProductProof
import SafeAgents.Models.Domains.SemiMarkov
import SafeAgents.Models.Discount

/-!
# The parallel products on the SemiMarkov domain: proofs

Proofs of statements on the race product `parA` stated in the trial of the parallel products on
the SemiMarkov domain, with the statements unchanged.

* `parA_timed`: the race product of timed members is timed, with the later of the two times
  (`parTime`) and the winner's event time (`parEventTime`).  The time is in the states of the
  product by `EventGameForm.parA_timeInState`, and the product has event times by
  `EventGameForm.parA_eventTimes`.

Lemmas on the record of the race product, for a matching whose map back is also a right inverse:

* `EventGameForm.parA_liftInfo_inl`, `EventGameForm.parA_liftInfo_inr`: the lift of a policy of
  the product to an event type of one component is the lift of that component's policy;
* `EventGameForm.parA_isPolicyOn`: the product of policies of the components is a policy of the
  product at its draws;
* `HumanModel.par_wf`: the laws of the record of the product (`HumanModel.WF`);
* `GoalSet.listed_par`, `GoalSet.par_wf`: the pair of two listed goal sets is listed, and the pair
  of two goal sets of reach goals satisfies the laws of a goal set.

Repairs of two statements of the trials that are false as stated, both with the added hypothesis
`μ (κ j) = j`:

* `parA_isSemiMarkov_of_inverse`: the race product of timed members is a member of the
  SemiMarkov domain;
* `parA_isTick_reach`: the race product of members of the Tick domain satisfies the clauses of the
  Tick domain, with waits of 0 or 1 units along the histories from the start states.

Specification: `notes/semi-markov-domain.md`, Sections 3.3, 8.3 and 11.5.
-/

namespace SafeAgents

variable {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ K : Type}

namespace EventGameForm

section Record

variable {D : Type} [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D]
  {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D} {μ : S₁.M → S₂.M}
  {κ : S₂.M → S₁.M} {fixed : K → D} {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}

omit [DecidableEq X₂] [NoWait D] in
/-- A draw of component 1's race law is a draw of its pre-event kernel.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`: as in `parLaw₁`
* `G₁`: the first form
* `x`: the product state
* `p`: the draw
* `h`: `parLaw₁ G₁ x` charges `p`

The result is that `G₁.pre x.1` charges `p`. -/
private theorem parSGS_law₁_charges {x : ParState S₁ S₂ X₁ X₂} {p : S₁.E × X₁}
    (h : (parLaw₁ G₁ x).Charges p) : (G₁.pre x.1).Charges p := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ <;> simp only [parLaw₁] at h <;> try exact h
  split_ifs at h with hc
  · rwa [FinDist.Charges.of_pure h]
  · exact absurd h (FinDist.not_charges_zero _)

omit [DecidableEq X₁] [NoWait D] in
/-- A draw of component 2's race law is a draw of its pre-event kernel.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parLaw₂`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₂]`: as in `parLaw₂`
* `G₂`: the second form
* `x`: the product state
* `p`: the draw
* `h`: `parLaw₂ G₂ x` charges `p`

The result is that `G₂.pre x.2.1` charges `p`. -/
private theorem parSGS_law₂_charges {x : ParState S₁ S₂ X₁ X₂} {p : S₂.E × X₂}
    (h : (parLaw₂ G₂ x).Charges p) : (G₂.pre x.2.1).Charges p := by
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ <;> simp only [parLaw₂] at h <;> try exact h
  split_ifs at h with hc
  · rwa [FinDist.Charges.of_pure h]
  · exact absurd h (FinDist.not_charges_zero _)

/-- **The lift of a product of joint policies at an event of component 1** is the lift of
component 1's joint policy, its actions sent into the product: the tuple that component 1's law
reads is the tuple of the information states of its own believed players.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `own₁`, `own₂`: the own movers of the two records
* `σ₁`, `σ₂`: the two joint policies
* `e₁`: an event type of component 1
* `y`: a pre-event state of the product

The result is the equality of the lifted product policy at `(inl e₁, y)` with the image under
`Sum.inl` of the lift of `σ₁` at `(e₁, y.1)`. -/
theorem parA_liftInfo_inl (own₁ : S₁.M → Bool) (own₂ : S₂.M → Bool) (σ₁ : InfoPolicy S₁ K)
    (σ₂ : InfoPolicy S₂ K) (e₁ : S₁.E) (y : ParState S₁ S₂ X₁ X₂) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).liftInfo
        (believed (GameSig.par S₁ S₂ κ) fun i => own₁ i && own₂ (μ i))
        (InfoPolicy.par κ own₁ own₂ σ₁ σ₂) (Sum.inl e₁) y
      = (G₁.liftInfo (believed S₁ own₁) σ₁ e₁ y.1).map Sum.inl := by
  have h1 : (fun i => if believed S₁ own₁ i = true then
        ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).infoTuple
          (believed (GameSig.par S₁ S₂ κ) fun i => own₁ i && own₂ (μ i)) y i).map Prod.fst
        else none) = G₁.infoTuple (believed S₁ own₁) y.1 := by
    funext i
    by_cases hi : believed S₁ own₁ i = true
    · have hk : S₁.kind i = Kind.player ∧ own₁ i = false := by simpa [believed] using hi
      simp [EventGameForm.infoTuple, believed, GameSig.par, hk.1, hk.2, parA]
    · simp [EventGameForm.infoTuple, hi]
  show (σ₁ e₁ fun i => if believed S₁ own₁ i = true then
      ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).infoTuple
        (believed (GameSig.par S₁ S₂ κ) fun i => own₁ i && own₂ (μ i)) y i).map Prod.fst
      else none).map Sum.inl = _
  rw [h1]
  rfl

/-- **The lift of a product of joint policies at an event of component 2** is the lift of
component 2's joint policy, its actions sent into the product, for a matching of the movers: the
tuple that component 2's law reads is the tuple of the information states of its own believed
players.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `own₁`, `own₂`: the own movers of the two records
* `σ₁`, `σ₂`: the two joint policies
* `e₂`: an event type of component 2
* `y`: a pre-event state of the product

The result is the equality of the lifted product policy at `(inr e₂, y)` with the image under
`Sum.inr` of the lift of `σ₂` at `(e₂, y.2.1)`. -/
theorem parA_liftInfo_inr (hμ : GameSig.IsMatching S₁ S₂ μ κ) (own₁ : S₁.M → Bool)
    (own₂ : S₂.M → Bool) (σ₁ : InfoPolicy S₁ K) (σ₂ : InfoPolicy S₂ K) (e₂ : S₂.E)
    (y : ParState S₁ S₂ X₁ X₂) :
    (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).liftInfo
        (believed (GameSig.par S₁ S₂ κ) fun i => own₁ i && own₂ (μ i))
        (InfoPolicy.par κ own₁ own₂ σ₁ σ₂) (Sum.inr e₂) y
      = (G₂.liftInfo (believed S₂ own₂) σ₂ e₂ y.2.1).map Sum.inr := by
  have h2 : (fun j => if believed S₂ own₂ j = true then
        ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).infoTuple
          (believed (GameSig.par S₁ S₂ κ) fun i => own₁ i && own₂ (μ i)) y (κ j)).map Prod.snd
        else none) = G₂.infoTuple (believed S₂ own₂) y.2.1 := by
    funext j
    by_cases hj : believed S₂ own₂ j = true
    · have hk : S₂.kind j = Kind.player ∧ own₂ j = false := by simpa [believed] using hj
      have hb : μ (κ j) = j := hμ.to_back j hk.1
      have hκ : S₁.kind (κ j) = Kind.player := by rw [← hμ.kind_eq (κ j), hb, hk.1]
      simp [EventGameForm.infoTuple, believed, GameSig.par, hκ, hb, hk.2, parA]
    · simp [EventGameForm.infoTuple, hj]
  show (σ₂ e₂ fun j => if believed S₂ own₂ j = true then
      ((G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).infoTuple
        (believed (GameSig.par S₁ S₂ κ) fun i => own₁ i && own₂ (μ i)) y (κ j)).map Prod.snd
      else none).map Sum.inr = _
  rw [h2]
  rfl

omit [NoWait D] in
/-- **The draws of the race product are draws of the components**: a draw `(inl e₁, y)` comes
from a charged draw `(e₁, y.1)` of component 1 at some state, a draw `(inr e₂, y)` from a charged
draw `(e₂, y.2.1)` of component 2.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: as in `parPre`
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`: as in `parPre`
* `G₁`, `G₂`: the two forms
* `t₁`, `τ₁`, `τ₂`: the times and event times of `parPre`
* `x`: the product state
* `p`: the draw
* `h`: `parPre G₁ G₂ t₁ τ₁ τ₂ x` charges `p`

The result is the disjunction of the two cases. -/
private theorem parSGS_pre_charges {x : ParState S₁ S₂ X₁ X₂}
    {p : (S₁.E ⊕ S₂.E) × ParState S₁ S₂ X₁ X₂} (h : (parPre G₁ G₂ t₁ τ₁ τ₂ x).Charges p) :
    (∃ e₁ z₁, p.1 = .inl e₁ ∧ (G₁.pre z₁).Charges (e₁, p.2.1)) ∨
      (∃ e₂ z₂, p.1 = .inr e₂ ∧ (G₂.pre z₂).Charges (e₂, p.2.2.1)) := by
  obtain ⟨x₁, x₂, φ⟩ := x
  have race : ∀ φ : ParPhase S₁.E X₁ S₂.E X₂,
      (FinDist.race (parLaw₁ G₁ (x₁, x₂, φ)) (parLaw₂ G₂ (x₁, x₂, φ)) (fun p => τ₁ p.2)
        (fun p => τ₂ p.2) (fun p q => (Sum.inl p.1, (p.2, x₂, ParPhase.in₁ q)))
        (fun p q => (Sum.inr p.1, (x₁, p.2, ParPhase.in₂ q)))
        (fun p₁ p₂ => (Sum.inl p₁.1, (p₁.2, x₂, ParPhase.joint₁ x₁ p₂)))).Charges p →
      (∃ e₁ z₁, p.1 = .inl e₁ ∧ (G₁.pre z₁).Charges (e₁, p.2.1)) ∨
        (∃ e₂ z₂, p.1 = .inr e₂ ∧ (G₂.pre z₂).Charges (e₂, p.2.2.1)) := by
    intro φ h
    rcases FinDist.race_charges_draws h with ⟨a, q, ha, rfl⟩ | ⟨b, q, hb, rfl⟩ |
      ⟨a, b, ha, -, rfl⟩
    · exact Or.inl ⟨a.1, x₁, rfl, parSGS_law₁_charges ha⟩
    · exact Or.inr ⟨b.1, x₂, rfl, parSGS_law₂_charges hb⟩
    · exact Or.inl ⟨a.1, x₁, rfl, parSGS_law₁_charges ha⟩
  cases φ with
  | fresh => exact race .fresh h
  | pend₁ p₁ => exact race (.pend₁ p₁) h
  | pend₂ p₂ => exact race (.pend₂ p₂) h
  | in₁ q =>
    obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 h
    exact Or.inl ⟨p'.1, x₁, rfl, hp'⟩
  | in₂ q =>
    obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 h
    exact Or.inr ⟨p'.1, x₂, rfl, hp'⟩
  | joint₁ old p₂ =>
    simp only [parPre] at h
    split_ifs at h
    · obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 h
      exact Or.inl ⟨p'.1, x₁, rfl, hp'⟩
    · exact absurd h (FinDist.not_charges_zero _)
  | jointMid new p₂ =>
    simp only [parPre] at h
    split_ifs at h with hg
    · rw [FinDist.Charges.of_pure h]
      exact Or.inr ⟨p₂.1, x₂, rfl, hg.1⟩
    · exact absurd h (FinDist.not_charges_zero _)
  | joint₂ new =>
    simp only [parPre] at h
    split_ifs at h
    · obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 h
      exact Or.inr ⟨p'.1, x₂, rfl, hp'⟩
    · exact absurd h (FinDist.not_charges_zero _)

/-- **The product of two joint policies that are policies on the believed players is a policy on
the believed players of the race product**, for a matching of the movers whose map back is also a
right inverse (every mover of `S₂` is matched back to itself) and own movers that are matched with
own movers both ways.  At an event of component `k` a believed owner of the product is a believed
owner of component `k`, and the law of the product is the image of component `k`'s law.

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the component states, the scalars and the
  laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `[PartialOrder K]` is the order of `K` (`LinearOrder`), in which being a policy is stated
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hκ`: every mover of `S₂` is matched back to itself, `μ (κ j) = j`
* `own₁`, `own₂`: the own movers of the two records
* `ho₁`: an own mover of component 1 is matched with an own mover of component 2
* `ho₂`: an own mover of component 2 is matched back to an own mover of component 1
* `σ₁`, `σ₂`: the two joint policies
* `h₁`, `h₂`: `σ₁` is a policy on the believed players of `G₁`, `σ₂` on those of `G₂`

The result is that `InfoPolicy.par κ own₁ own₂ σ₁ σ₂` is a policy on the believed players of
`G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂`. -/
theorem parA_isPolicyOn (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hκ : ∀ j, μ (κ j) = j)
    {own₁ : S₁.M → Bool} {own₂ : S₂.M → Bool} (ho₁ : ∀ i, own₁ i = true → own₂ (μ i) = true)
    (ho₂ : ∀ j, own₂ j = true → own₁ (κ j) = true) {σ₁ : InfoPolicy S₁ K}
    {σ₂ : InfoPolicy S₂ K} (h₁ : σ₁.IsPolicyOn G₁ (believed S₁ own₁))
    (h₂ : σ₂.IsPolicyOn G₂ (believed S₂ own₂)) :
    (InfoPolicy.par κ own₁ own₂ σ₁ σ₂).IsPolicyOn (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂)
      (believed (GameSig.par S₁ S₂ κ) fun i => own₁ i && own₂ (μ i)) := by
  -- a believed owner of the product is a believed owner of its component
  have hb₁ : ∀ i, believed (GameSig.par S₁ S₂ κ) (fun i => own₁ i && own₂ (μ i)) i = true →
      believed S₁ own₁ i = true := by
    intro i hi
    have hk : S₁.kind i = Kind.player ∧ (own₁ i && own₂ (μ i)) = false := by
      have h := hi
      simp only [believed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      exact h
    have ho : own₁ i = false := by
      cases h : own₁ i
      · rfl
      · have := hk.2
        rw [h, ho₁ i h] at this
        exact absurd this (by decide)
    simp [believed, hk.1, ho]
  have hb₂ : ∀ j, believed (GameSig.par S₁ S₂ κ) (fun i => own₁ i && own₂ (μ i)) (κ j) = true →
      believed S₂ own₂ j = true := by
    intro j hj
    have hk : S₁.kind (κ j) = Kind.player ∧ (own₁ (κ j) && own₂ (μ (κ j))) = false := by
      have h := hj
      simp only [believed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      exact h
    have hk₂ : S₂.kind j = Kind.player := by rw [← hκ j, hμ.kind_eq, hk.1]
    have ho : own₂ j = false := by
      cases h : own₂ j
      · rfl
      · have := hk.2
        rw [hκ j, h, ho₂ j h] at this
        exact absurd this (by decide)
    simp [believed, hk₂, ho]
  refine ⟨fun e he y a ha => ?_, fun x p hp hb hne => ?_⟩
  · cases e with
    | inl e₁ =>
      rw [parA_liftInfo_inl] at ha
      obtain ⟨a₁, ha₁, rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map_of_mem (h₁.onMenu e₁ (hb₁ _ he) y.1 a₁ ha₁)
    | inr e₂ =>
      rw [parA_liftInfo_inr hμ] at ha
      obtain ⟨a₂, ha₂, rfl⟩ := FinDist.charges_map_iff.1 ha
      have hm₂ := h₂.onMenu e₂ (hb₂ _ he) y.2.1 a₂ ha₂
      show Sum.inr a₂ ∈ (S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y.2.1)).map Sum.inr
      rw [hκ]
      exact List.mem_map_of_mem hm₂
  · obtain ⟨e, y⟩ := p
    rcases parSGS_pre_charges hp with ⟨e₁, z₁, he, hc⟩ | ⟨e₂, z₂, he, hc⟩
    · simp only at he
      subst he
      rw [parA_liftInfo_inl]
      have hne₁ : G₁.menuAt e₁ y.1 ≠ [] := by
        intro h0
        apply hne
        show (G₁.menuAt e₁ y.1).map Sum.inl = []
        rw [h0, List.map_nil]
      exact (h₁.prob z₁ (e₁, y.1) hc (hb₁ _ hb) hne₁).map _
    · simp only at he
      subst he
      rw [parA_liftInfo_inr hμ]
      have hne₂ : G₂.menuAt e₂ y.2.1 ≠ [] := by
        intro h0
        apply hne
        show (S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y.2.1)).map Sum.inr = []
        rw [hκ]
        show (G₂.menuAt e₂ y.2.1).map Sum.inr = []
        rw [h0, List.map_nil]
      exact (h₂.prob z₂ (e₂, y.2.1) hc (hb₂ _ hb) hne₂).map _

end Record

end EventGameForm

/-! ### The laws of the record of the race product -/

section RecordLaws

variable {D : Type} [Ring K] [LinearOrder K] [DecidableEq X₁] [DecidableEq X₂] [NoWait D]
  {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D} {μ : S₁.M → S₂.M}
  {κ : S₂.M → S₁.M} {fixed : K → D} {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}

/-- **The laws of the record hold for the race product** (`HumanModel.WF`), for a matching of the
movers whose map back is also a right inverse, and own movers that are matched with own movers
both ways.  A human counts in the product only where its match counts, so the conditioned
policies of the product are products of conditioned policies of the components.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`, `D`: the signatures, the goal labels, the component
  states, the scalars and the laws of waiting times
* `[Ring K]`, `[LinearOrder K]`, `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in
  `parA`
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of `parA`
* `H₁`, `H₂`: the records of the two components
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hκ`: every mover of `S₂` is matched back to itself, `μ (κ j) = j`
* `ho₁`: an own mover of `H₁` is matched with an own mover of `H₂`
* `ho₂`: an own mover of `H₂` is matched back to an own mover of `H₁`
* `hd₁`, `hd₂`: the laws of the records `H₁` on `G₁` and `H₂` on `G₂`

The result is `(HumanModel.par μ κ H₁ H₂).WF` on `G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂`, with the goal
sets read as goal families. -/
theorem HumanModel.par_wf (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hκ : ∀ j, μ (κ j) = j)
    (ho₁ : ∀ i, H₁.own i = true → H₂.own (μ i) = true)
    (ho₂ : ∀ j, H₂.own j = true → H₁.own (κ j) = true)
    (hd₁ : H₁.WF G₁ GoalSet.toGoalFamily) (hd₂ : H₂.WF G₂ GoalSet.toGoalFamily) :
    (HumanModel.par μ κ H₁ H₂).WF (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂) GoalSet.toGoalFamily := by
  refine ⟨fun i hi => ?_, fun x => ?_, fun x h hh' => ?_, ?_, fun x h hh' g hg a ha => ?_⟩
  · have hi' : (H₁.own i && H₂.own (μ i)) = true := hi
    exact hd₁.own_player i (Bool.and_eq_true_iff.1 hi').1
  · exact (hd₁.relevant_nodup x.1).filter _
  · obtain ⟨hm1, -⟩ := List.mem_filter.1 hh'
    have hb : SafeAgents.believed S₁ H₁.own h = true := hd₁.relevant_believed x.1 h hm1
    have hk : S₁.kind h = Kind.player ∧ H₁.own h = false := by simpa [SafeAgents.believed] using hb
    show SafeAgents.believed (GameSig.par S₁ S₂ κ) (fun i => H₁.own i && H₂.own (μ i)) h = true
    simp [SafeAgents.believed, GameSig.par, hk.1, hk.2]
  · exact EventGameForm.parA_isPolicyOn hμ hκ ho₁ ho₂ hd₁.joint_isPolicy hd₂.joint_isPolicy
  · obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hh'
    have hm2' : μ h ∈ H₂.relevant x.2.1 := of_decide_eq_true hm2
    have ha' : (a.1, a.2) ∈ ((H₁.goals h).aims g.1).zip ((H₂.goals (μ h)).aims g.2) := ha
    obtain ⟨a1, a2⟩ := List.of_mem_zip ha'
    exact EventGameForm.parA_isPolicyOn hμ hκ ho₁ ho₂ (hd₁.cond_isPolicy x.1 h hm1 g.1 hg.1 a.1 a1)
      (hd₂.cond_isPolicy x.2.1 (μ h) hm2' g.2 hg.2 a.2 a2)

end RecordLaws

/-! ### The goal sets of the record of the race product -/

section GoalSets

variable {Γ₁ Γ₂ X₁ X₂ K P : Type}

/-- **The pair of two listed goal sets is listed**: the pairs of the listed goals, with the pairs
of the targets and the products of the volumes.

* `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`: the goal labels, the states and the scalars
* `P`: the third component of the product states
* `[Mul K]`: the product of volumes
* `goals₁`, `target₁`, `volume₁`: the data of the first listed goal set
* `goals₂`, `target₂`, `volume₂`: the data of the second

The result is the equality of the pair with the listed goal set of the pairs. -/
theorem GoalSet.listed_par [Mul K] (goals₁ : List Γ₁) (target₁ : Γ₁ → X₁ → Bool)
    (volume₁ : Γ₁ → K) (goals₂ : List Γ₂) (target₂ : Γ₂ → X₂ → Bool) (volume₂ : Γ₂ → K) :
    ((GoalSet.listed goals₁ target₁ volume₁).par (GoalSet.listed goals₂ target₂ volume₂) :
        GoalSet (Γ₁ × Γ₂) (Γ₁ × Γ₂) (X₁ × X₂ × P) K)
      = GoalSet.listed (goals₁.product goals₂) (fun g x => target₁ g.1 x.1 && target₂ g.2 x.2.1)
          (fun g => volume₁ g.1 * volume₂ g.2) := by
  simp only [GoalSet.par, GoalSet.listed, Meaning.par, GoalSet.mk.injEq, GoalFamily.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · funext ⟨g₁, g₂⟩
    exact propext List.pair_mem_product.symm
  · trivial
  · funext g
    rfl
  · trivial

/-- **The laws of a goal set hold for the pair of two goal sets of reach goals**: the volumes are
products of positive volumes, and a pair of goals with one aim each has one aim.

* `Γ₁`, `Γ₂`, `X₁`, `X₂`, `K`: the goal labels (also the aims), the states and the scalars
* `P`: the third component of the product states
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `𝒢₁`, `𝒢₂`: the two goal sets
* `w₁`, `w₂`: their laws (`GoalSet.WF`)
* `r₁`, `r₂`: every goal of their carriers is a reach goal

The result is `GoalSet.WF` of `𝒢₁.par 𝒢₂` on `X₁ × X₂ × P`. -/
theorem GoalSet.par_wf [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {𝒢₁ : GoalSet Γ₁ Γ₁ X₁ K} {𝒢₂ : GoalSet Γ₂ Γ₂ X₂ K} (w₁ : 𝒢₁.WF) (w₂ : 𝒢₂.WF)
    (r₁ : ∀ g, 𝒢₁.carrier g → ∃ t, 𝒢₁.meaning g = Meaning.reach t)
    (r₂ : ∀ g, 𝒢₂.carrier g → ∃ t, 𝒢₂.meaning g = Meaning.reach t) :
    (𝒢₁.par 𝒢₂ : GoalSet (Γ₁ × Γ₂) (Γ₁ × Γ₂) (X₁ × X₂ × P) K).WF := by
  refine ⟨fun g hg => ?_, fun g t hg _ => ?_, fun g cells hg hm => ?_⟩
  · exact mul_pos (w₁.volume_pos g.1 hg.1) (w₂.volume_pos g.2 hg.2)
  · obtain ⟨t₁, e₁⟩ := r₁ g.1 hg.1
    obtain ⟨t₂, e₂⟩ := r₂ g.2 hg.2
    show ((𝒢₁.aims g.1).zip (𝒢₂.aims g.2)).length = 1
    rw [List.length_zip, w₁.aims_reach g.1 t₁ hg.1 e₁, w₂.aims_reach g.2 t₂ hg.2 e₂]
    rfl
  · have hm' : ((𝒢₁.meaning g.1).par (𝒢₂.meaning g.2) : Meaning (X₁ × X₂ × P))
        = Meaning.waypoints cells := hm
    cases h₁ : 𝒢₁.meaning g.1 <;> cases h₂ : 𝒢₂.meaning g.2 <;>
      simp [h₁, h₂, Meaning.par] at hm'

end GoalSets

/-! ### The race product of two timed members -/

section Race

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **the race product of timed members is timed**, with the later of the two times and the
winner's event time

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, in the scalars
* `t₂`, `τ₂`: the times and event times of component 2, in the scalars
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `ht₁`, `ht₂`: the components are timed with `t₁`, `τ₁` and with `t₂`, `τ₂`
  (`Timed WaitLaw.fixed`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)

The result is `Timed WaitLaw.fixed (parTime t₁ t₂) (parEventTime t₁ τ₁ t₂ τ₂)` for the form of
`W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂` (proved). -/
theorem parA_timed (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) :
    (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm.Timed WaitLaw.fixed (parTime t₁ t₂)
      (parEventTime t₁ τ₁ t₂ τ₂) := by
  -- the clauses of the components and the matching are not needed, only their times
  have _h : _ ∧ _ ∧ _ ∧ IsStrictOrderedRing K := ⟨h₁, h₂, hμ, inferInstance⟩
  exact ⟨EventGameForm.parA_timeInState _ _ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂ hm ht₁.time ht₂.time,
    EventGameForm.parA_eventTimes hm ht₁.events ht₂.events⟩

/-- **The race product of timed members is a member of the SemiMarkov domain** when the map back
`κ` is also a right inverse of the matching, `μ (κ j) = j` for every mover `j` of `S₂`: the
statement `ParAIsSemiMarkov` of the trial with this hypothesis added.  Without it a mover of `S₂`
that is not a player can be sent back to a believed human of the product, whose joint policy
then has to choose for that mover's events off their menus (`not_parAIsSemiMarkov` in the trial
of the products on the SemiMarkov domain).

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the times and event times of component 1, in the scalars
* `t₂`, `τ₂`: the times and event times of component 2, in the scalars
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the SemiMarkov domain (`IsSemiMarkov`)
* `ht₁`, `ht₂`: the components are timed with `t₁`, `τ₁` and with `t₂`, `τ₂`
  (`Timed WaitLaw.fixed`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hκ`: every mover of `S₂` is matched back to itself, `μ (κ j) = j`

The result is `IsSemiMarkov` of the product world model `W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂` and record
`HumanModel.par μ κ H₁ H₂`, with robot `r₁`, counted humans `humans₁` and start states `parStart`
(proved). -/
theorem parA_isSemiMarkov_of_inverse (h₁ : IsSemiMarkov W₁ H₁ r₁ humans₁ start₁)
    (ht₁ : W₁.toEventGameForm.Timed WaitLaw.fixed t₁ τ₁)
    (h₂ : IsSemiMarkov W₂ H₂ r₂ humans₂ start₂)
    (ht₂ : W₂.toEventGameForm.Timed WaitLaw.fixed t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hκ : ∀ j, μ (κ j) = j) :
    IsSemiMarkov (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) r₁ humans₁ parStart := by
  have hmem₂ : ∀ h ∈ humans₁, μ h ∈ humans₂ := fun h hmem => hh ▸ List.mem_map_of_mem hmem
  have ho₁ : ∀ i, H₁.own i = true → H₂.own (μ i) = true := fun i hi => by
    rw [h₂.robot, (h₁.robot i).1 hi, hr]
  have ho₂ : ∀ j, H₂.own j = true → H₁.own (κ j) = true := fun j hj => by
    rw [h₁.robot, (h₂.robot j).1 hj, ← hr, hμ.back_to]
  refine
    { gameWF := EventGameForm.parA_wf (hμ := hμ) (hm := hm)
        (hfix := fun _ hd => WaitLaw.fixed_wf hd) (hnone := WaitLaw.none_wf) (hG₁ := h₁.gameWF)
        (hG₂ := h₂.gameWF) (he₁ := ht₁.events) (he₂ := ht₂.events)
      dataWF := ⟨HumanModel.par_wf hμ hκ ho₁ ho₂ h₁.dataWF.1 h₂.dataWF.1, fun h hmem =>
        GoalSet.par_wf (h₁.dataWF.2 h hmem) (h₂.dataWF.2 (μ h) (hmem₂ h hmem)) (h₁.reach h hmem)
          (h₂.reach (μ h) (hmem₂ h hmem))⟩
      flat := ?_
      posWeights := fun x h hh' => h₁.posWeights x.1 h (List.mem_filter.1 hh').1
      robot := ?_
      relevant_eq := ?_
      listed := ?_
      reach := ?_
      starts := EventGameForm.parA_startStates
      sub := ?_ }
  · intro x h hh' g hg
    obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hh'
    have hm2' : μ h ∈ H₂.relevant x.2.1 := of_decide_eq_true hm2
    show (H₁.goals h).volume g.1 * (H₂.goals (μ h)).volume g.2 = 1
    rw [h₁.flat x.1 h hm1 g.1 hg.1, h₂.flat x.2.1 (μ h) hm2' g.2 hg.2, mul_one]
  · intro i
    show (H₁.own i && H₂.own (μ i)) = true ↔ i = r₁
    rw [Bool.and_eq_true, h₁.robot i, h₂.robot (μ i)]
    exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, hr]⟩⟩
  · intro x
    show (H₁.relevant x.1).filter (fun h => decide (μ h ∈ H₂.relevant x.2.1)) = humans₁
    rw [h₁.relevant_eq x.1, h₂.relevant_eq x.2.1, List.filter_eq_self]
    intro h hmem
    exact decide_eq_true (hmem₂ h hmem)
  · intro h hmem
    obtain ⟨g₁, u₁, v₁, e₁⟩ := h₁.listed h hmem
    obtain ⟨g₂, u₂, v₂, e₂⟩ := h₂.listed (μ h) (hmem₂ h hmem)
    refine ⟨g₁.product g₂, fun g x => u₁ g.1 x.1 && u₂ g.2 x.2.1, fun g => v₁ g.1 * v₂ g.2, ?_⟩
    show (H₁.goals h).par (H₂.goals (μ h)) = _
    rw [e₁, e₂, GoalSet.listed_par]
  · intro h hmem g hg
    obtain ⟨u₁, e₁⟩ := h₁.reach h hmem g.1 hg.1
    obtain ⟨u₂, e₂⟩ := h₂.reach (μ h) (hmem₂ h hmem) g.2 hg.2
    refine ⟨fun x => u₁ x.1 && u₂ x.2.1, ?_⟩
    show (Meaning.par ((H₁.goals h).meaning g.1) ((H₂.goals (μ h)).meaning g.2)) = _
    rw [e₁, e₂]
    rfl
  · intro m _ hw
    exact ite_eq_right_iff.2 fun h => absurd (h.symm.trans hw) (by decide)

end Race

/-! ### The race product of two members of the Tick domain -/

section TickRace

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq X₁] [DecidableEq X₂]
  {W₁ : WorldModel S₁ X₁ K} {W₂ : WorldModel S₂ X₂ K}
  {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ K) Γ₁ X₁ K}
  {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ K) Γ₂ X₂ K}
  {r₁ : S₁.M} {r₂ : S₂.M} {humans₁ : List S₁.M} {humans₂ : List S₂.M}
  {start₁ : X₁ → Bool} {start₂ : X₂ → Bool} {t₁ τ₁ : X₁ → ℤ} {t₂ τ₂ : X₂ → ℤ}
  {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M}

/-- **The clauses of the Tick domain for the race product**, along every history from a start
state: with the hypothesis `μ (κ j) = j` of `parA_isSemiMarkov_of_inverse`, the race product of
two members of the Tick domain is a member of the SemiMarkov domain with unit weights, it is timed
with the integer time `parTime t₁ t₂` and event time `parEventTime t₁ τ₁ t₂ τ₂`, and every move
that ends an event and lies on a history from a start state lasts 0 or 1 units.  This repairs the
statement `ParAIsTick` of the trial (`not_parAIsTick` there): the clause `unit` of `IsTick` asks
for 0 or 1 units at every move, and fails at a state that no start state reaches.

* `S₁`, `S₂`: the signatures of the two components
* `Γ₁`, `Γ₂`: the goal labels (and aim labels) of the two records
* `X₁`, `X₂`: the states of the two components
* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form a linearly ordered
  field; the race compares and subtracts times
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared (the pending draws of
  the race product)
* `W₁`, `W₂`: the world models of the two components
* `H₁`, `H₂`: the records of the two components, whose goal families are goal sets with volume
* `r₁`, `r₂`: the robots of the two components
* `humans₁`, `humans₂`: the counted humans of the two components
* `start₁`, `start₂`: the start states of the two components
* `t₁`, `τ₁`: the integer times and event times of component 1 (cast to `K` in `parZ`)
* `t₂`, `τ₂`: the integer times and event times of component 2 (cast to `K` in `parZ`)
* `μ`: the match in `S₂` of each mover of the product
* `κ`: the owner in the product of each mover of `S₂`
* `h₁`, `h₂`: the components are members of the Tick domain with these times (`IsTick`)
* `hμ`: `μ` and `κ` are a matching of the movers (`GameSig.IsMatching`)
* `hm`: every owner of a draw of `W₂` is matched back to itself (`ParMatched`)
* `hr`: the robot is sent to the robot, `μ r₁ = r₂`
* `hh`: the counted humans are sent to the counted humans in their order,
  `humans₁.map μ = humans₂`
* `hκ`: every mover of `S₂` is matched back to itself, `μ (κ j) = j`

The result is the conjunction of `IsSemiMarkov` of `W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂` and
`HumanModel.par μ κ H₁ H₂` with robot `r₁`, counted humans `humans₁` and start states
`parStart`; of `Timed WaitLaw.fixed` with the casts of `parTime t₁ t₂` and
`parEventTime t₁ τ₁ t₂ τ₂`; of unit weights; and of waits of 0 or 1 units of `parTime t₁ t₂`
at the last move of every history from a state with `parStart` that ends an event (proved). -/
theorem parA_isTick_reach (h₁ : IsTick W₁ H₁ r₁ humans₁ start₁ t₁ τ₁)
    (h₂ : IsTick W₂ H₂ r₂ humans₂ start₂ t₂ τ₂) (hμ : GameSig.IsMatching S₁ S₂ μ κ)
    (hm : W₂.toEventGameForm.ParMatched μ κ) (hr : μ r₁ = r₂) (hh : humans₁.map μ = humans₂)
    (hκ : ∀ j, μ (κ j) = j) :
    IsSemiMarkov (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂) r₁ humans₁ parStart ∧
      (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm.Timed WaitLaw.fixed
        (fun x => ((parTime t₁ t₂ x : ℤ) : K))
        (fun y => ((parEventTime t₁ τ₁ t₂ τ₂ y : ℤ) : K)) ∧
      (HumanModel.par μ κ H₁ H₂).UnitWeights ∧
      ∀ x, parStart x = true → ∀ l m, (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).toEventGameForm.IsHistory x
        (l ++ [m]) → (W₁.parZ W₂ μ κ t₁ τ₁ t₂ τ₂).wp m.e m.y = true →
          parTime t₁ t₂ m.dst = parTime t₁ t₂ m.src ∨
            parTime t₁ t₂ m.dst = parTime t₁ t₂ m.src + 1 := by
  have e₁ : (fun x : ParState S₁ S₂ X₁ X₂ => ((parTime t₁ t₂ x : ℤ) : K))
      = parTime (fun x => (t₁ x : K)) (fun x => (t₂ x : K)) :=
    funext fun x => (parTime_cast t₁ t₂ x).symm
  have e₂ : (fun y : ParState S₁ S₂ X₁ X₂ =>
      ((parEventTime t₁ τ₁ t₂ τ₂ y : ℤ) : K))
      = parEventTime (fun x => (t₁ x : K)) (fun x => (τ₁ x : K)) (fun x => (t₂ x : K))
        (fun x => (τ₂ x : K)) :=
    funext fun y => (parEventTime_cast t₁ τ₁ t₂ τ₂ y).symm
  have hs₁ : ∀ m, W₁.toEventGameForm.IsMove m → W₁.toEventGameForm.wp m.e m.y = false →
      t₁ m.dst = t₁ m.src := fun m hm' hw => Int.cast_injective ((h₁.time m hm').2 hw)
  refine ⟨parA_isSemiMarkov_of_inverse h₁.toSemiMarkov h₁.timed h₂.toSemiMarkov h₂.timed hμ hm hr
    hh hκ, ?_, HumanModel.par_unitWeights h₁.unitWeights, fun x hx l m hl hw =>
      EventGameForm.parA_unit_of_history hm hs₁ h₁.unit h₂.unit x hx l m hl hw⟩
  rw [e₁, e₂]
  exact parA_timed h₁.toSemiMarkov h₁.timed h₂.toSemiMarkov h₂.timed hμ hm

end TickRace

end SafeAgents
