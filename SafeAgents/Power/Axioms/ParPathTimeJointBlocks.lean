import SafeAgents.Power.Axioms.ParPathTimePreservation

namespace SafeAgents

section SamplingWaypoint

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D]
  (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂

/-- **Whether a phase belongs to a joint event.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `φ`: the phase

The result is true for `joint₁`, `jointMid`, and `joint₂`. -/
def parIsJointPhase {S₁ S₂ : GameSig} {X₁ X₂ : Type} (φ : ParPhase S₁.E X₁ S₂.E X₂) : Bool :=
  match φ with
  | ParPhase.joint₁ _ _ => true
  | ParPhase.jointMid _ _ => true
  | ParPhase.joint₂ _ => true
  | _ => false

/-- **Remove the incomplete joint-event block at the end of a product history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result removes the longest suffix of joint-phase landings. -/
def parTrimJoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :=
  (h.reverse.dropWhile fun m => parIsJointPhase m.dst.2.2).reverse

/-- **The incomplete joint-event block at the end of a product history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result is the longest suffix of joint-phase landings. -/
def parTrailingJoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :=
  (h.reverse.takeWhile fun m => parIsJointPhase m.dst.2.2).reverse

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A history splits before its trailing joint block.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result is `parTrimJoint h ++ parTrailingJoint h = h`. -/
theorem parHistory_trailingJoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    parTrimJoint h ++ parTrailingJoint h = h := by
  apply List.reverse_injective
  simp [parTrimJoint, parTrailingJoint, List.takeWhile_append_dropWhile]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Appending a joint-phase landing extends the trailing joint block.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`, `m`: the prefix and final move
* `hw`: the landing is in a joint phase

The result appends `m` to `parTrailingJoint h`. -/
theorem parTrailingJoint_snoc_joint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hw : parIsJointPhase m.dst.2.2 = true) :
    parTrailingJoint (h ++ [m]) = parTrailingJoint h ++ [m] := by
  simp [parTrailingJoint, List.reverse_append, hw]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A history ending outside a joint event has no trailing joint block.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `x`, `h`: the start state and history
* `hx`: the final phase is not joint

The result is `parTrailingJoint h = []`. -/
theorem parTrailingJoint_of_endState {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (x : ParState S₁ S₂ X₁ X₂)
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (hx : parIsJointPhase (EventGameForm.endState x h).2.2 = false) :
    parTrailingJoint h = [] := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton l m =>
    rw [parSG_endState_snoc] at hx
    simp [parTrailingJoint, List.reverse_append, hx]

/-- **Component-1 history used for waypoint sampling.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result ignores an incomplete trailing joint event and is otherwise `parHist₁ h`. -/
def parHist₁Sample {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) : List (Move S₁ X₁) :=
  parHist₁ (parTrimJoint h)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Appending a joint-phase landing does not change the trimmed history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`, `m`: the prefix and final move
* `hw`: the landing is in a joint phase

The result is `parTrimJoint (h ++ [m]) = parTrimJoint h`. -/
theorem parTrimJoint_snoc_joint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hw : parIsJointPhase m.dst.2.2 = true) :
    parTrimJoint (h ++ [m]) = parTrimJoint h := by
  simp [parTrimJoint, List.reverse_append, hw]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Appending a non-joint landing preserves the whole history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`, `m`: the prefix and final move
* `hw`: the landing is not in a joint phase

The result is `parTrimJoint (h ++ [m]) = h ++ [m]`. -/
theorem parTrimJoint_snoc_nonjoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hw : parIsJointPhase m.dst.2.2 = false) :
    parTrimJoint (h ++ [m]) = h ++ [m] := by
  simp [parTrimJoint, List.reverse_append, hw]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A history ending outside a joint event is unchanged by trimming.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `x`: the start state
* `h`: the history
* `hx`: its end state is outside a joint phase

The result is `parTrimJoint h = h`. -/
theorem parTrimJoint_of_endState {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (x : ParState S₁ S₂ X₁ X₂)
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (hx : parIsJointPhase (EventGameForm.endState x h).2.2 = false) :
    parTrimJoint h = h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton l m =>
    rw [parSG_endState_snoc] at hx
    exact parTrimJoint_snoc_nonjoint l m hx

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **At a non-joint endpoint, sampling uses the whole component-1 history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `x`, `h`: the start state and history
* `hx`: the final phase is not joint

The result is `parHist₁Sample h = parHist₁ h`. -/
theorem parHist₁Sample_of_endState {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (x : ParState S₁ S₂ X₁ X₂)
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (hx : parIsJointPhase (EventGameForm.endState x h).2.2 = false) :
    parHist₁Sample h = parHist₁ h := by
  unfold parHist₁Sample
  rw [parTrimJoint_of_endState x h hx]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A joint landing leaves the sampled component-1 history unchanged.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`, `m`: the prefix and final move
* `hw`: the landing is in a joint phase

The result is `parHist₁Sample (h ++ [m]) = parHist₁Sample h`. -/
theorem parHist₁Sample_snoc_joint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hw : parIsJointPhase m.dst.2.2 = true) :
    parHist₁Sample (h ++ [m]) = parHist₁Sample h := by
  unfold parHist₁Sample
  rw [parTrimJoint_snoc_joint h m hw]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A non-joint landing exposes the whole extended component-1 history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`, `m`: the prefix and final move
* `hw`: the landing is not in a joint phase

The result is `parHist₁Sample (h ++ [m]) = parHist₁ (h ++ [m])`. -/
theorem parHist₁Sample_snoc_nonjoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (m : Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (hw : parIsJointPhase m.dst.2.2 = false) :
    parHist₁Sample (h ++ [m]) = parHist₁ (h ++ [m]) := by
  unfold parHist₁Sample
  rw [parTrimJoint_snoc_nonjoint h m hw]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Terminal histories have no trailing joint block to trim.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `x`, `h`: the start state and product history
* `hI`: the sampling invariant at the history's end
* `ht`: that end state is terminal

The result is `parHist₁Sample h = parHist₁ h`. -/
theorem parHist₁Sample_of_terminal {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ (EventGameForm.endState x h))
    (ht : (𝒫).isTerminal (EventGameForm.endState x h) = true) :
    parHist₁Sample h = parHist₁ h := by
  have hns : parIsJointPhase (EventGameForm.endState x h).2.2 = false := by
    generalize he : EventGameForm.endState x h = z at hI ht
    obtain ⟨ht₁, ht₂⟩ := parPathInv_terminal (G₁ := G₁) (G₂ := G₂) (μ := μ) (κ := κ)
      (fixed := fixed) (t₁ := t₁) (τ₁ := τ₁) (t₂ := t₂) (τ₂ := τ₂) hI.1 ht
    obtain ⟨a, b, φ⟩ := z
    cases φ with
    | fresh | pend₁ _ | pend₂ _ | in₁ _ | in₂ _ => rfl
    | joint₁ old p =>
      have ht : true = false := ht₁.symm.trans hI.1.1
      cases ht
    | jointMid new p =>
      have hc := hI.1.1
      have he : (G₂.pre b).entries = [] := List.isEmpty_iff.1 ht₂
      simp [FinDist.Charges, he] at hc
    | joint₂ new =>
      have hn := hI.1.1
      simp [ht₂] at hn
  unfold parHist₁Sample
  rw [parTrimJoint_of_endState x h hns]

/-- **Whether a phase follows component 1's completed part of a joint event.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `φ`: the phase

The result is true for `jointMid` and `joint₂`. -/
def parIsJointAfterPhase {S₁ S₂ : GameSig} {X₁ X₂ : Type} (φ : ParPhase S₁.E X₁ S₂.E X₂) : Bool :=
  match φ with
  | ParPhase.jointMid _ _ => true
  | ParPhase.joint₂ _ => true
  | _ => false

/-- **Whether component 1's displayed state is between events.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `φ`: the product phase

The result is true outside component 1's own in-event and joint phases. -/
def parIsRest₁ {S₁ S₂ : GameSig} {X₁ X₂ : Type} (φ : ParPhase S₁.E X₁ S₂.E X₂) : Bool :=
  match φ with
  | ParPhase.fresh | ParPhase.pend₁ _ | ParPhase.pend₂ _ | ParPhase.in₂ _ => true
  | _ => false

/-- **Whether component 2's displayed state is between events.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `φ`: the product phase

The result is true except during component 2's own in-event or second joint part. -/
def parIsRest₂ {S₁ S₂ : GameSig} {X₁ X₂ : Type} (φ : ParPhase S₁.E X₁ S₂.E X₂) : Bool :=
  match φ with
  | ParPhase.in₂ _ | ParPhase.joint₂ _ => false
  | _ => true

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A phase after component 1's joint part is a joint phase.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `φ`: the phase
* `hφ`: it follows component 1's joint part

The result is `parIsJointPhase φ = true`. -/
theorem parIsJointPhase_of_after {S₁ S₂ : GameSig} {X₁ X₂ : Type}
    {φ : ParPhase S₁.E X₁ S₂.E X₂} (hφ : parIsJointAfterPhase φ = true) :
    parIsJointPhase φ = true := by
  cases φ <;> simp [parIsJointAfterPhase, parIsJointPhase] at hφ ⊢

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The last joint-event block of a product history.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result drops the non-joint suffix, then takes the following joint block. -/
def parLastJointBlock {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :=
  ((h.reverse.dropWhile fun m => !parIsJointPhase m.dst.2.2).takeWhile fun m =>
    parIsJointPhase m.dst.2.2).reverse

/-- **The part of a history before its last joint block.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result is the prefix before `parLastJointBlock`. -/
def parBeforeLastJoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :=
  ((h.reverse.dropWhile fun m => !parIsJointPhase m.dst.2.2).dropWhile fun m =>
    parIsJointPhase m.dst.2.2).reverse

/-- **The non-joint suffix after the last joint block.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result is the suffix following `parLastJointBlock`. -/
def parAfterLastJoint {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)) :=
  (h.reverse.takeWhile fun m => !parIsJointPhase m.dst.2.2).reverse

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A history decomposes into its last joint block and the surrounding segments.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `h`: the product history

The result is `parBeforeLastJoint h ++ parLastJointBlock h ++ parAfterLastJoint h = h`. -/
theorem parHistory_joint_blocks {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    parBeforeLastJoint h ++ parLastJointBlock h ++ parAfterLastJoint h = h := by
  apply List.reverse_injective
  simp [parBeforeLastJoint, parLastJointBlock, parAfterLastJoint,
    List.takeWhile_append_dropWhile]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A history ending in a joint phase has no non-joint suffix.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `x`, `h`: the start state and history
* `hφ`: the final phase is joint

The reverse history is unchanged by dropping its non-joint prefix. -/
private lemma par_dropWhile_nonjoint_reverse_of_joint {S₁ S₂ : GameSig} {X₁ X₂ : Type}
    {κ : S₂.M → S₁.M} {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hφ : parIsJointPhase (EventGameForm.endState x h).2.2 = true) :
    (h.reverse.dropWhile fun m => !parIsJointPhase m.dst.2.2) = h.reverse := by
  induction h using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton h m ih =>
    rw [parSG_endState_snoc] at hφ
    simp [List.reverse_append, hφ]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **At a joint endpoint, the last joint block is the trailing block.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `κ`: the matching used by the product signature
* `x`, `h`: the start state and history
* `hx`: the final phase is joint

The result is `parLastJointBlock h = parTrailingJoint h`. -/
theorem parLastJointBlock_of_endState {S₁ S₂ : GameSig} {X₁ X₂ : Type} {κ : S₂.M → S₁.M}
    (x : ParState S₁ S₂ X₁ X₂)
    (h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂)))
    (hx : parIsJointPhase (EventGameForm.endState x h).2.2 = true) :
    parLastJointBlock h = parTrailingJoint h := by
  induction h using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton l m =>
    rw [parSG_endState_snoc] at hx
    simp [parLastJointBlock, parTrailingJoint, List.reverse_append, hx]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **A `joint₁` draw either continues that phase or starts it from outside.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `src`: the source product state
* `e₁`, `y₁`, `x₂`, `old`, `p₂`: the charged event and joint-phase data
* `hpre`: the charged product draw

The source is either a `joint₁` phase or a phase outside every joint event. -/
theorem parSG_pre_joint₁_source {src : ParState S₁ S₂ X₁ X₂}
    {e₁ : S₁.E} {y₁ old : X₁} {x₂ : X₂} {p₂ : S₂.E × X₂}
    (hpre : ((𝒫).pre src).Charges (Sum.inl e₁, (y₁, x₂, .joint₁ old p₂))) :
    (∃ old' p', src.2.2 = .joint₁ old' p') ∨ parIsJointPhase src.2.2 = false := by
  change (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ src).Charges
    (Sum.inl e₁, (y₁, x₂, .joint₁ old p₂)) at hpre
  obtain ⟨a, b, φ⟩ := src
  cases φ with
  | fresh | pend₁ _ | pend₂ _ | in₁ _ | in₂ _ => exact Or.inr rfl
  | joint₁ old' p' => exact Or.inl ⟨old', p', rfl⟩
  | jointMid new q =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · have he := FinDist.Charges.of_pure hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)
  | joint₂ new =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨r, hr, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Component 2 is at rest before a `joint₁` draw.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `src`: the source product state
* `e₁`, `y₁`, `x₂`, `old`, `p₂`: the charged event and joint-phase data
* `hpre`: the charged product draw

The result is `parIsRest₂ src.2.2 = true`. -/
theorem parSG_pre_joint₁_rest₂ {src : ParState S₁ S₂ X₁ X₂}
    {e₁ : S₁.E} {y₁ old : X₁} {x₂ : X₂} {p₂ : S₂.E × X₂}
    (hpre : ((𝒫).pre src).Charges (Sum.inl e₁, (y₁, x₂, .joint₁ old p₂))) :
    parIsRest₂ src.2.2 = true := by
  change (EventGameForm.parPre G₁ G₂ t₁ τ₁ τ₂ src).Charges
    (Sum.inl e₁, (y₁, x₂, .joint₁ old p₂)) at hpre
  obtain ⟨a, b, φ⟩ := src
  cases φ with
  | fresh | pend₁ _ | pend₂ _ | joint₁ _ _ => rfl
  | in₁ q =>
    obtain ⟨r, hr, he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  | in₂ q =>
    obtain ⟨r, hr, he⟩ := FinDist.charges_map_iff.1 hpre
    simp at he
  | jointMid new q =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · have he := FinDist.Charges.of_pure hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)
  | joint₂ new =>
    simp only [EventGameForm.parPre] at hpre
    split_ifs at hpre with hg
    · obtain ⟨r, hr, he⟩ := FinDist.charges_map_iff.1 hpre
      simp at he
    · exact absurd hpre (FinDist.not_charges_zero _)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **An unfinished component-1 joint part contains no waypoint.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `x`, `h`: the start state and product history
* `old`, `p`: the displayed pre-instant state and stored component-2 draw
* `hx`: the start is outside a joint phase
* `hend`: the history ends in `joint₁ old p`
* `hh`: the product history

The component-1 waypoint filter of the trailing joint block is empty. -/
theorem parHist₁_trailingJoint_wp_of_joint₁ (hmatch : EventGameForm.ParMatched G₂ μ κ)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    {old : X₁} {p : S₂.E × X₂}
    (hx : parIsJointPhase x.2.2 = false)
    (hend : (EventGameForm.endState x h).2.2 = .joint₁ old p)
    (hh : (𝒫).IsHistory x h) :
    (parHist₁ (parTrailingJoint h)).filter (fun m => G₁.wp m.e m.y) = [] := by
  induction h using List.reverseRecOn generalizing x old p with
  | nil =>
    obtain ⟨a, b, φ⟩ := x
    cases φ <;> simp [EventGameForm.endState, parIsJointPhase] at hx hend
  | append_singleton h m ih =>
    obtain ⟨hprehist, hms, hmv⟩ := parSG_isHistory_snoc (𝒫) hh
    obtain ⟨src, e, y, a, dst⟩ := m
    rw [parSG_endState_snoc] at hend
    have hpre := hmv.1
    rcases EventGameForm.parA_isMove_cases hmatch hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old', p₂, e₁, y₁, a₁, x₁', hmv₁, hsrc₁, hsrc₂, hp₂, hold, -, -,
        rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, hsrc₁, hsrc₂, hnew, -, -, rfl, rfl, rfl, rfl⟩
    · cases hwp : G₁.wp e₁ y₁ <;> cases q <;>
        simp [ParPhase.after₁, hwp] at hend
    · cases hwp : G₂.wp e₂ y₂ <;> cases q <;>
        simp [ParPhase.after₂, hwp] at hend
    · cases hwp : G₁.wp e₁ y₁ with
      | true => simp [hwp] at hend
      | false =>
        simp only [hwp, Bool.false_eq_true, ↓reduceIte] at hend
        rw [parTrailingJoint_snoc_joint _ _ (by rfl), parHist₁_snoc]
        simp [parMove₁, hwp, List.filter_append]
        have hsource := parSG_pre_joint₁_source G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hpre
        rcases hsource with ⟨old'', p', hφ⟩ | hφ
        · have hi := ih hx (show (EventGameForm.endState x h).2.2 = .joint₁ old'' p' by
            rw [← hms, hφ]) hprehist
          simpa [List.filter_eq_nil_iff] using hi
        · have he : parIsJointPhase (EventGameForm.endState x h).2.2 = false := by
            rw [← hms]
            exact hφ
          rw [parTrailingJoint_of_endState x h he]
          simp [parHist₁]
    · cases hwp : G₂.wp e₂ y₂ <;> simp [hwp] at hend

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **The last component-1 move of the last joint block is the stored waypoint.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `x`, `h`: the start state and history
* `hx`: the start is outside a joint phase
* `hxend`: the end is after component 1's joint part
* `hh`: the product history

The result identifies the final component-1 destination and waypoint flag of the last block. -/
theorem parHist₁_lastJointBlock_waypoint (hmatch : EventGameForm.ParMatched G₂ μ κ)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hx : parIsJointPhase x.2.2 = false)
    (hxend : parIsJointAfterPhase (EventGameForm.endState x h).2.2 = true)
    (hh : (𝒫).IsHistory x h) :
    ∃ m₁, (parHist₁ (parLastJointBlock h)).filter (fun m => G₁.wp m.e m.y) = [m₁] ∧
      m₁.dst = parHistSrc₁ (EventGameForm.endState x h) ∧ G₁.wp m₁.e m₁.y = true := by
  induction h using List.reverseRecOn generalizing x with
  | nil =>
    obtain ⟨a, b, φ⟩ := x
    cases φ <;> simp [EventGameForm.endState, parIsJointPhase, parIsJointAfterPhase] at hx hxend
  | append_singleton h m ih =>
    obtain ⟨hprehist, hms, hmv⟩ := parSG_isHistory_snoc (𝒫) hh
    obtain ⟨src, e, y, a, dst⟩ := m
    rw [parSG_endState_snoc] at hxend
    have hpre := hmv.1
    rcases EventGameForm.parA_isMove_cases hmatch hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, hsrc₁, hsrc₂, hp₂, hold, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, hsrc₁, hsrc₂, hnew, -, -, rfl, rfl, rfl, rfl⟩
    · cases hwp : G₁.wp e₁ y₁ <;> cases q <;>
        simp [ParPhase.after₁, parIsJointAfterPhase, hwp] at hxend
    · cases hwp : G₂.wp e₂ y₂ <;> cases q <;>
        simp [ParPhase.after₂, parIsJointAfterPhase, hwp] at hxend
    · cases hwp : G₁.wp e₁ y₁ with
      | false => simp [parIsJointAfterPhase, hwp] at hxend
      | true =>
        simp only [hwp, ↓reduceIte] at hxend ⊢
        have hsource := parSG_pre_joint₁_source G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hpre
        have hf : (parHist₁ (parTrailingJoint h)).filter (fun m => G₁.wp m.e m.y) = [] := by
          rcases hsource with ⟨old'', p', hφ⟩ | hφ
          · have hend : (EventGameForm.endState x h).2.2 = .joint₁ old'' p' := by
              rw [← hms, hφ]
            exact parHist₁_trailingJoint_wp_of_joint₁ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
              hmatch hx hend hprehist
          · have he : parIsJointPhase (EventGameForm.endState x h).2.2 = false := by
              rw [← hms]
              exact hφ
            rw [parTrailingJoint_of_endState x h he]
            simp [parHist₁]
        have hj : parIsJointPhase (EventGameForm.endState x (h ++ [
            ⟨src, Sum.inl e₁, (y₁, x₂, .joint₁ old p₂), Sum.inl a₁,
              (old, x₂, .jointMid x₁' p₂)⟩])).2.2 = true := by
          rw [parSG_endState_snoc]
          exact parIsJointPhase_of_after hxend
        rw [parLastJointBlock_of_endState _ _ hj,
          parTrailingJoint_snoc_joint _ _ (by rfl), parHist₁_snoc]
        simp [List.filter_append, hf, parMove₁, hwp, parHistSrc₁, parSG_endState_snoc]
    · cases hwp : G₂.wp e₂ y₂ with
      | false =>
        have hphase := parSG_pre_joint₂_phase hpre
        rcases hphase with ⟨p, hφ⟩ | hφ
        · have hxpre : parIsJointAfterPhase (EventGameForm.endState x h).2.2 = true := by
            rw [← hms, hφ]
            rfl
          have hi := ih hx hxpre hprehist
          rw [← hms] at hi
          have hjoint : parIsJointPhase (EventGameForm.endState x h).2.2 = true := by
            rw [← hms, hφ]
            rfl
          have hd := par_dropWhile_nonjoint_reverse_of_joint hjoint
          have hb : parLastJointBlock (h ++ [{ src := src, e := Sum.inr e₂, y := (x₁, y₂, ParPhase.joint₂ new), a := Sum.inr a₂, dst := (x₁, x₂', ParPhase.joint₂ new) }]) = parLastJointBlock h ++ [{ src := src, e := Sum.inr e₂, y := (x₁, y₂, ParPhase.joint₂ new), a := Sum.inr a₂, dst := (x₁, x₂', ParPhase.joint₂ new) }] := by
            unfold parLastJointBlock
            rw [List.reverse_append]
            have hj : parIsJointPhase (S₁ := S₁) (S₂ := S₂) (X₁ := X₁) (X₂ := X₂) (x₁, x₂', ParPhase.joint₂ new).2.2 = true := by
              rfl
            simp only [List.reverse_singleton, List.cons_append, List.nil_append,
              List.dropWhile, List.takeWhile, hj, Bool.not_true]
            rw [hd, List.reverse_cons]
          simp only [hwp, Bool.false_eq_true, ↓reduceIte] at *
          rw [hb, parHist₁_snoc]
          simpa [parMove₁, parSG_endState_snoc, parHistSrc₁, hφ] using hi
        · have hxpre : parIsJointAfterPhase (EventGameForm.endState x h).2.2 = true := by
            rw [← hms, hφ]
            rfl
          have hi := ih hx hxpre hprehist
          rw [← hms] at hi
          have hjoint : parIsJointPhase (EventGameForm.endState x h).2.2 = true := by
            rw [← hms, hφ]
            rfl
          have hd := par_dropWhile_nonjoint_reverse_of_joint hjoint
          have hb : parLastJointBlock (h ++ [{ src := src, e := Sum.inr e₂, y := (x₁, y₂, ParPhase.joint₂ new), a := Sum.inr a₂, dst := (x₁, x₂', ParPhase.joint₂ new) }]) = parLastJointBlock h ++ [{ src := src, e := Sum.inr e₂, y := (x₁, y₂, ParPhase.joint₂ new), a := Sum.inr a₂, dst := (x₁, x₂', ParPhase.joint₂ new) }] := by
            unfold parLastJointBlock
            rw [List.reverse_append]
            have hj : parIsJointPhase (S₁ := S₁) (S₂ := S₂) (X₁ := X₁) (X₂ := X₂) (x₁, x₂', ParPhase.joint₂ new).2.2 = true := by
              rfl
            simp only [List.reverse_singleton, List.cons_append, List.nil_append,
              List.dropWhile, List.takeWhile, hj, Bool.not_true]
            rw [hd, List.reverse_cons]
          simp only [hwp, Bool.false_eq_true, ↓reduceIte] at *
          rw [hb, parHist₁_snoc]
          simpa [parMove₁, parSG_endState_snoc, parHistSrc₁, hφ] using hi
      | true => simp [parIsJointAfterPhase, hwp] at hxend


end SamplingWaypoint

end SafeAgents
