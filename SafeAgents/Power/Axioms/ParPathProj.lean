import SafeAgents.Power.Axioms.ParPairCap
import SafeAgents.Power.Axioms.TickReadings

/-!
# Histories of the race product projected to its components

`parHist₁` and `parHist₂` select the component moves of a product history. Component 1's state
between the two parts of a joint event is read from the stored landing in the phase. With that
convention, both projections are histories of the component forms.
-/

namespace SafeAgents

/-- **Component 1's state at a product state**: its displayed state, except between the two
parts of a joint event, where its landing is stored in the phase.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `x`: the product state

The result is the state from which component 1's next projected move starts. -/
def parHistSrc₁ {S₁ S₂ : GameSig} {X₁ X₂ : Type}
    (x : ParState S₁ S₂ X₁ X₂) : X₁ :=
  match x.2.2 with
  | .jointMid new _ => new
  | .joint₂ new => new
  | _ => x.1

/-- **The component-1 projection of a product move**, if it is a move of component 1.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `m`: the product move

The result is the component move, with its landing read from a `jointMid` phase if needed. -/
def parMove₁ {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) : Option (Move S₁ X₁) :=
  match m.e, m.a with
  | .inl e, .inl a => some ⟨m.src.1, e, m.y.1, a, match m.dst.2.2 with
      | .jointMid new _ => new
      | _ => m.dst.1⟩
  | _, _ => none

/-- **Projecting a nonempty product history prefixes the projection of its first move.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `m`: the first product move
* `hist`: the remaining product history

The result is the decomposition of `parHist₁ (m :: hist)`. -/
theorem parHist₁_cons {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hist : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    parHist₁ (m :: hist) = (parMove₁ m).toList ++ parHist₁ hist := by
  obtain ⟨src, e, y, a, dst⟩ := m
  cases e <;> cases a <;> rfl

/-- **The component-2 projection of a product move**, if it is a move of component 2.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `m`: the product move

The result is the corresponding component-2 move, or `none` for a component-1 move. -/
def parMove₂ {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) : Option (Move S₂ X₂) :=
  match m.e, m.a with
  | .inr e, .inr a => some ⟨m.src.2.1, e, m.y.2.1, a, m.dst.2.1⟩
  | _, _ => none

/-- **Projecting a nonempty product history to component 2 prefixes its first projected move.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `m`: the first product move
* `hist`: the remaining product history

The result is the decomposition of `parHist₂ (m :: hist)`. -/
theorem parHist₂_cons {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hist : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    parHist₂ (m :: hist) = (parMove₂ m).toList ++ parHist₂ hist := by
  obtain ⟨src, e, y, a, dst⟩ := m
  cases e <;> cases a <;> rfl

/-- **The two component histories of a product history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `hist`: the product history

The result is the pair `(parHist₁ hist, parHist₂ hist)`. -/
def parHistPair {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (hist : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    List (Move S₁ X₁) × List (Move S₂ X₂) :=
  (parHist₁ hist, parHist₂ hist)

/-- **The paired projection of a nonempty product history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `m`: the first product move
* `hist`: the remaining product history

The result prefixes each component history by the optional projection of `m`. -/
theorem parHistPair_cons {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hist : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    parHistPair (m :: hist) =
      ((parMove₁ m).toList ++ (parHistPair hist).1,
        (parMove₂ m).toList ++ (parHistPair hist).2) := by
  rw [parHistPair, parHistPair, parHist₁_cons, parHist₂_cons]

/-- **Component 1's pending pre-event draw stored in a product state**, if any.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `x`: the product state

The result is the stored draw in `pend₁` or `in₂`, and `none` otherwise. -/
def parPending₁ {S₁ S₂ : GameSig} {X₁ X₂ : Type} (x : ParState S₁ S₂ X₁ X₂) :
    Option (S₁.E × X₁) :=
  match x.2.2 with
  | .pend₁ p => some p
  | .in₂ q => q
  | _ => none

/-- **Component 2's pending pre-event draw stored in a product state**, if any.

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `x`: the product state

The result is the draw stored in `pend₂`, `in₁`, `joint₁`, or `jointMid`, and `none` otherwise. -/
def parPending₂ {S₁ S₂ : GameSig} {X₁ X₂ : Type} (x : ParState S₁ S₂ X₁ X₂) :
    Option (S₂.E × X₂) :=
  match x.2.2 with
  | .pend₂ p => some p
  | .in₁ q => q
  | .joint₁ _ p => some p
  | .jointMid _ p => some p
  | _ => none

section PrePhases

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] {G₁ : EventGameForm S₁ X₁ K D}
  {G₂ : EventGameForm S₂ X₂ K D} {t₁ τ₁ : X₁ → K} {τ₂ : X₂ → K}

omit [IsStrictOrderedRing K] in
/-- **A pre-event state outside the second part of a joint event displays component 1's current
state.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable component-state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the data of `EventGameForm.parPre`
* `src`: the source product state
* `e`, `y`: a charged product draw
* `h`: the charge
* `hy`: the draw's phase is not `joint₂`

The result is `parHistSrc₁ src = src.1`. -/
theorem parHistSrc₁_eq_self {src : ParState S₁ S₂ X₁ X₂}
    {e : S₁.E ⊕ S₂.E} {y : ParState S₁ S₂ X₁ X₂}
    (h : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ src).Charges (e, y))
    (hy : ∀ new, y.2.2 ≠ .joint₂ new) : parHistSrc₁ src = src.1 := by
  obtain ⟨x₁, x₂, φ⟩ := src
  cases φ <;> try rfl
  case jointMid new p =>
    simp only [EventGameForm.parPre] at h
    split_ifs at h with hg
    · have he := FinDist.Charges.of_pure h
      simp_all
    · exact absurd h (FinDist.not_charges_zero _)
  case joint₂ new =>
    simp only [EventGameForm.parPre] at h
    split_ifs at h with hg
    · obtain ⟨p, hp, he⟩ := FinDist.charges_map_iff.1 h
      exact (hy new (congrArg (fun z => z.2.2) (congrArg Prod.snd he)).symm).elim
    · exact absurd h (FinDist.not_charges_zero _)

omit [IsStrictOrderedRing K] in
/-- **A draw in the second part of a joint event comes from a phase storing the same landing of
component 1.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable component-state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the data of `EventGameForm.parPre`
* `src`: the source product state
* `e`: the event type
* `y₁`, `y₂`: the component states of the draw
* `new`: component 1's stored landing
* `h`: the charge

The result is `jointMid new p` for some `p`, or `joint₂ new`, as the source phase. -/
theorem parSG_pre_joint₂_phase {src : ParState S₁ S₂ X₁ X₂}
    {e : S₁.E ⊕ S₂.E} {y₁ : X₁} {y₂ : X₂} {new : X₁}
    (h : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ src).Charges (e, (y₁, y₂, .joint₂ new))) :
    (∃ p, src.2.2 = .jointMid new p) ∨ src.2.2 = .joint₂ new := by
  obtain ⟨x₁, x₂, φ⟩ := src
  cases φ with
  | in₁ q =>
    obtain ⟨a, -, ha⟩ := FinDist.charges_map_iff.1 h
    simp at ha
  | in₂ q =>
    obtain ⟨a, -, ha⟩ := FinDist.charges_map_iff.1 h
    simp at ha
  | joint₁ old p₂ =>
    simp only [EventGameForm.parPre] at h
    split_ifs at h
    · obtain ⟨a, -, ha⟩ := FinDist.charges_map_iff.1 h
      simp at ha
    · exact absurd h (FinDist.not_charges_zero _)
  | jointMid new' p =>
    simp only [EventGameForm.parPre] at h
    split_ifs at h with hg
    · have ha := FinDist.Charges.of_pure h
      simp only [Prod.mk.injEq, ParPhase.joint₂.injEq] at ha
      obtain ⟨-, -, -, rfl⟩ := ha
      exact Or.inl ⟨p, rfl⟩
    · exact absurd h (FinDist.not_charges_zero _)
  | joint₂ new' =>
    simp only [EventGameForm.parPre] at h
    split_ifs at h with hg
    · obtain ⟨a, -, ha⟩ := FinDist.charges_map_iff.1 h
      simp only [Prod.mk.injEq, ParPhase.joint₂.injEq] at ha
      obtain ⟨-, -, -, rfl⟩ := ha
      exact Or.inr rfl
    · exact absurd h (FinDist.not_charges_zero _)
  | fresh =>
    rcases FinDist.race_charges h with ⟨a, q, ha⟩ | ⟨b, q, ha⟩ | ⟨a, b, ha⟩ <;>
      simp at ha
  | pend₁ p =>
    rcases FinDist.race_charges h with ⟨a, q, ha⟩ | ⟨b, q, ha⟩ | ⟨a, b, ha⟩ <;>
      simp at ha
  | pend₂ p =>
    rcases FinDist.race_charges h with ⟨a, q, ha⟩ | ⟨b, q, ha⟩ | ⟨a, b, ha⟩ <;>
      simp at ha

omit [IsStrictOrderedRing K] in
/-- **Component 1's tracked state at a draw in the second part of a joint event is the stored
landing.**

* `S₁`, `S₂`, `X₁`, `X₂`, `K`, `D`: the signatures, states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable component-state equality
* `G₁`, `G₂`, `t₁`, `τ₁`, `τ₂`: the data of `EventGameForm.parPre`
* `src`: the source product state
* `e`: the event type
* `y₁`, `y₂`: the component states of the draw
* `new`: component 1's stored landing
* `h`: the charge

The result is `parHistSrc₁ src = new`. -/
theorem parHistSrc₁_eq_new_of_pre_joint₂ {src : ParState S₁ S₂ X₁ X₂}
    {e : S₁.E ⊕ S₂.E} {y₁ : X₁} {y₂ : X₂} {new : X₁}
    (h : (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ src).Charges (e, (y₁, y₂, .joint₂ new))) :
    parHistSrc₁ src = new := by
  rcases parSG_pre_joint₂_phase h with ⟨p, hφ⟩ | hφ
  · obtain ⟨x₁, x₂, φ⟩ := src
    simp only at hφ
    subst φ
    rfl
  · obtain ⟨x₁, x₂, φ⟩ := src
    simp only at hφ
    subst φ
    rfl


end PrePhases

section Projection

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D] {G₁ : EventGameForm S₁ X₁ K D}
  {G₂ : EventGameForm S₂ X₂ K D} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {fixed : K → D}
  {t₁ τ₁ : X₁ → K} {t₂ τ₂ : X₂ → K}

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The first projection of a product history is a component history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `G₁`, `G₂`: the component forms
* `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hm`: every owner of a draw of component 2 is matched back to itself
* `x`: the start state
* `hist`: the product history

The premise is that `hist` is a history from `x`. The result is that `parHist₁ hist` is a history
of component 1 from `parHistSrc₁ x`. -/
theorem parHist₁_isHistory (hm : EventGameForm.ParMatched G₂ μ κ) :
    ∀ (x : ParState S₁ S₂ X₁ X₂)
      (hist : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))),
      (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).IsHistory x hist →
      G₁.IsHistory (parHistSrc₁ x) (parHist₁ hist) := by
  intro x hist hh
  induction hist generalizing x with
  | nil => trivial
  | cons m l ih =>
    obtain ⟨hsrc, hmv, hl⟩ := hh
    subst x
    obtain ⟨src, e, y, a, dst⟩ := m
    obtain ⟨sx₁, sx₂, sφ⟩ := src
    rcases EventGameForm.parA_isMove_cases hm hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, rfl, rfl, -, -, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, rfl, rfl, -, -, -, rfl, rfl, rfl, rfl⟩
    · have hs := (parHistSrc₁_eq_self (y := (y₁, (sx₁, sx₂, sφ).2.1, .in₁ q)) hmv.1
        (by simp)).symm
      split_ifs with hwp <;> cases q <;>
        simp only [hwp, ↓reduceIte, parHist₁, List.filterMap_cons, ParPhase.after₁] at hl ⊢ <;>
        exact ⟨hs, hmv₁, ih _ hl⟩
    · have hs := parHistSrc₁_eq_self (y := (sx₁, y₂, .in₂ q)) hmv.1 (by simp)
      split_ifs with hwp <;> cases q <;>
        simp only [hwp, Bool.false_eq_true, ↓reduceIte, parHist₁, List.filterMap_cons,
          ParPhase.after₂] at hl ⊢ <;>
        rw [hs] <;>
        simpa only [Bool.false_eq_true, parHistSrc₁, parHist₁, ParPhase.after₂] using ih _ hl
    · split_ifs with hwp <;>
        simp only [hwp, ↓reduceIte, parHist₁, List.filterMap_cons] at hl ⊢ <;>
        exact ⟨(parHistSrc₁_eq_self (y := (y₁, (sx₁, sx₂, sφ).2.1, .joint₁ old p₂)) hmv.1
        (by simp)).symm, hmv₁, ih _ hl⟩
    · cases hwp : G₂.wp e₂ y₂ <;>
        simp only [hwp, Bool.false_eq_true, ↓reduceIte, parHist₁, List.filterMap_cons] at hl ⊢ <;>
        rw [parHistSrc₁_eq_new_of_pre_joint₂ hmv.1] <;>
        simpa only [hwp, Bool.false_eq_true, parHistSrc₁, parHist₁] using ih _ hl

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The second projection of a product history is a component history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`, `[NoWait D]`: as in `parA`
* `G₁`, `G₂`: the component forms
* `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hm`: every owner of a draw of component 2 is matched back to itself
* `x`: the start state
* `hist`: the product history

The premise is that `hist` is a history from `x`. The result is that `parHist₂ hist` is a history
of component 2 from its displayed state in `x`. -/
theorem parHist₂_isHistory (hm : EventGameForm.ParMatched G₂ μ κ) :
    ∀ (x : ParState S₁ S₂ X₁ X₂)
      (hist : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))),
      (G₁.parA G₂ μ κ fixed t₁ τ₁ t₂ τ₂).IsHistory x hist →
      G₂.IsHistory x.2.1 (parHist₂ hist) := by
  intro x hist hh
  induction hist generalizing x with
  | nil => trivial
  | cons m l ih =>
    obtain ⟨hsrc, hmv, hl⟩ := hh
    subst x
    obtain ⟨src, e, y, a, dst⟩ := m
    obtain ⟨sx₁, sx₂, sφ⟩ := src
    rcases EventGameForm.parA_isMove_cases hm hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, rfl, rfl, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, rfl, rfl, -, -, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, rfl, rfl, -, -, -, rfl, rfl, rfl, rfl⟩
    · split_ifs with hwp <;>
        simp only [hwp, ↓reduceIte, parHist₂, List.filterMap_cons, ParPhase.after₁] at hl ⊢ <;>
        exact ih _ hl
    · split_ifs with hwp <;> cases q <;>
        simp only [hwp, ↓reduceIte, parHist₂, List.filterMap_cons] at hl ⊢ <;>
        exact ⟨rfl, hmv₂, ih _ hl⟩
    · split_ifs with hwp <;>
        simp only [hwp, ↓reduceIte, parHist₂, List.filterMap_cons] at hl ⊢ <;>
        exact ih _ hl
    · split_ifs with hwp <;>
        simp only [hwp, ↓reduceIte, parHist₂, List.filterMap_cons] at hl ⊢ <;>
        exact ⟨rfl, hmv₂, ih _ hl⟩

end Projection

end SafeAgents
