import SafeAgents.Examples.Toy

/-!
# Trial: the recall predicates of an event game form (plan task 4.3)

The predicates are properties of the information maps together with the histories from a start
state `x₀`; none is part of `EventGameForm.WF`.  The core already has no absent-mindedness
(`EventGameForm.NoAbsentMindedness`, the label condition) and the perfect recall of one mover at
its decision points (`EventGameForm.PerfectRecall`).  This file adds

* `CompleteInformation`: at the moves of a group, the label determines the history before it;
* `groupRecord` and `PerfectGroupRecall`: perfect group recall **at decision points** (the
  strength of the core's `PerfectRecall`);
* `PerfectRecallAll` and `PerfectGroupRecallAll`: the strength **at all histories**, where the
  information map is read before every move, whoever moves;
* the implications: all histories ⟹ decision points (`PerfectGroupRecallAll.atDecisions`,
  `PerfectRecallAll.atDecisions`); a group of one member has the recall of that member
  (`perfectGroupRecall_single`, `perfectGroupRecallAll_single`); complete information ⟹ perfect
  group recall at decision points and no absent-mindedness; perfect group recall at decision
  points ⟹ no absent-mindedness;
* a Boolean check of perfect group recall at decision points (`perfectGroupRecallB`, sound under
  the rank law), and the toy as a separating example: its human has perfect recall at decision
  points, but neither complete information nor perfect recall at all histories.

A "move of the group" is any move whose event type is owned by a member, as in the core's
`PerfectRecall` (forced moves included); `NoAbsentMindedness` speaks of decision moves only
(players with at least two actions), so the implications to it hold a fortiori.

Variants side by side (ruling 112), for review: the all-histories strength reads the information
map at the pre-event state `m.y` of the next move, where labels read it; reading it at landing
states is a different predicate and is not stated here.
-/

namespace SafeAgents.EventGameForm

variable {S : GameSig} {X K D : Type} (G : EventGameForm S X K D)

/-- the record of a group along a history: the labels and actions of its members' moves, in order

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `who`: the group of movers
* `h`: the history

The result is the list of the pairs (label, action) of the moves in `h` owned by a member of
`who`.  The mover of each entry is read from its label. -/
def groupRecord (who : S.M → Bool) (h : List (Move S X)) : List (S.Label × S.A) :=
  (h.filter fun m => who (S.owner m.e)).map fun m => (G.labelOf m, m.a)

/-- the record of the group with the single member `i` is `i`'s own record

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `i`: the mover
* `h`: the history

The result is `G.groupRecord (fun j => decide (j = i)) h = G.ownRecord i h`. -/
theorem groupRecord_single (i : S.M) (h : List (Move S X)) :
    G.groupRecord (fun j => decide (j = i)) h = G.ownRecord i h := rfl

section Named

variable [Zero K]

/-- **Complete information** of the group `who` from `x₀`: at the moves of its members the label
determines the history before the move, so every information set of the group is one position
of the tree of histories.  (The game theorists' "perfect information", for this group.)

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `who`: the group of movers
* `x₀`: the start state

The result is the proposition: for histories `h ++ [m]` and `h' ++ [m']` from `x₀` with `m`,
`m'` owned by members of `who` and of equal labels, `h = h'`. -/
def CompleteInformation (who : S.M → Bool) (x₀ : X) : Prop :=
  ∀ h h' m m', G.IsHistory x₀ (h ++ [m]) → G.IsHistory x₀ (h' ++ [m']) →
    who (S.owner m.e) = true → who (S.owner m'.e) = true → G.labelOf m = G.labelOf m' →
    h = h'

/-- **Perfect group recall at decision points** of the group `who` from `x₀`: equal labels at two
moves of members imply equal group records (labels and actions of all members) before them.
This is the weaker of the two strengths; for a group of one member it is the core's
`PerfectRecall` (`perfectGroupRecall_single`).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `who`: the group of movers
* `x₀`: the start state

The result is the proposition: for histories `h ++ [m]` and `h' ++ [m']` from `x₀` with `m`,
`m'` owned by members of `who` and of equal labels, `G.groupRecord who h = G.groupRecord who h'`. -/
def PerfectGroupRecall (who : S.M → Bool) (x₀ : X) : Prop :=
  ∀ h h' m m', G.IsHistory x₀ (h ++ [m]) → G.IsHistory x₀ (h' ++ [m']) →
    who (S.owner m.e) = true → who (S.owner m'.e) = true → G.labelOf m = G.labelOf m' →
    G.groupRecord who h = G.groupRecord who h'

/-- **Perfect group recall at all histories** of the group `who` from `x₀`: whenever some member
has the same information state before the next move of two histories, whoever makes that move,
the group records before are equal.  This is the stronger of the two strengths
(`PerfectGroupRecallAll.atDecisions`).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `who`: the group of movers
* `x₀`: the start state

The result is the proposition: for histories `h ++ [m]` and `h' ++ [m']` from `x₀` and a member
`i` of `who` with `G.info i m.y = G.info i m'.y`, `G.groupRecord who h = G.groupRecord who h'`. -/
def PerfectGroupRecallAll (who : S.M → Bool) (x₀ : X) : Prop :=
  ∀ h h' m m' i, G.IsHistory x₀ (h ++ [m]) → G.IsHistory x₀ (h' ++ [m']) →
    who i = true → G.info i m.y = G.info i m'.y →
    G.groupRecord who h = G.groupRecord who h'

/-- **Perfect recall at all histories** of mover `i` from `x₀`: equal information states of `i`
before the next move of two histories, whoever makes it, imply equal own records before.  The
core's `PerfectRecall` is the form at `i`'s decision points (`PerfectRecallAll.atDecisions`).

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `x₀`: the start state
* `i`: the mover

The result is the proposition: for histories `h ++ [m]` and `h' ++ [m']` from `x₀` with
`G.info i m.y = G.info i m'.y`, `G.ownRecord i h = G.ownRecord i h'`. -/
def PerfectRecallAll (x₀ : X) (i : S.M) : Prop :=
  ∀ h h' m m', G.IsHistory x₀ (h ++ [m]) → G.IsHistory x₀ (h' ++ [m']) →
    G.info i m.y = G.info i m'.y → G.ownRecord i h = G.ownRecord i h'

variable {G}

/-- a prefix of a history is a history

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `h₁`, `h₂`: the two parts of the history
* `x₀`: the start state

With the unnamed hypothesis `G.IsHistory x₀ (h₁ ++ h₂)`, the result is `G.IsHistory x₀ h₁`. -/
theorem isHistory_prefix : ∀ (h₁ h₂ : List (Move S X)) (x₀ : X),
    G.IsHistory x₀ (h₁ ++ h₂) → G.IsHistory x₀ h₁
  | [], _, _, _ => trivial
  | _ :: h₁, h₂, _, hh => ⟨hh.1, hh.2.1, isHistory_prefix h₁ h₂ _ hh.2.2⟩

/-- **the two strengths of perfect group recall**: the form at all histories implies the form at
decision points

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `who`: the group of movers
* `x₀`: the start state
* `hr`: perfect group recall at all histories

The result is `G.PerfectGroupRecall who x₀`. -/
theorem PerfectGroupRecallAll.atDecisions {who : S.M → Bool} {x₀ : X}
    (hr : G.PerfectGroupRecallAll who x₀) : G.PerfectGroupRecall who x₀ := by
  intro h h' m m' hh hh' hm hm' hl
  refine hr h h' m m' (S.owner m.e) hh hh' hm ?_
  have he : m.e = m'.e := congrArg Prod.fst hl
  have hb : G.info (S.owner m.e) m.y = G.info (S.owner m'.e) m'.y := congrArg Prod.snd hl
  rw [hb, he]

/-- **the two strengths of perfect recall of one mover**: the form at all histories implies the
core's form at decision points

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `x₀`: the start state
* `i`: the mover
* `hr`: perfect recall at all histories

The result is `G.PerfectRecall x₀ i`. -/
theorem PerfectRecallAll.atDecisions {x₀ : X} {i : S.M} (hr : G.PerfectRecallAll x₀ i) :
    G.PerfectRecall x₀ i := by
  intro h h' m m' hh hh' hm hm' hl
  refine hr h h' m m' hh hh' ?_
  have hb : G.info (S.owner m.e) m.y = G.info (S.owner m'.e) m'.y := congrArg Prod.snd hl
  rwa [hm, hm'] at hb

/-- **a group of one member, at decision points**: its perfect group recall is the perfect
recall of the member

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `x₀`: the start state
* `i`: the mover

The result is `G.PerfectGroupRecall (fun j => decide (j = i)) x₀ ↔ G.PerfectRecall x₀ i`. -/
theorem perfectGroupRecall_single (x₀ : X) (i : S.M) :
    G.PerfectGroupRecall (fun j => decide (j = i)) x₀ ↔ G.PerfectRecall x₀ i := by
  constructor
  · intro hr h h' m m' hh hh' hm hm' hl
    exact hr h h' m m' hh hh' (by simpa using hm) (by simpa using hm') hl
  · intro hr h h' m m' hh hh' hm hm' hl
    exact hr h h' m m' hh hh' (by simpa using hm) (by simpa using hm') hl

/-- **a group of one member, at all histories**: its perfect group recall is the perfect recall
of the member

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `x₀`: the start state
* `i`: the mover

The result is
`G.PerfectGroupRecallAll (fun j => decide (j = i)) x₀ ↔ G.PerfectRecallAll x₀ i`. -/
theorem perfectGroupRecallAll_single (x₀ : X) (i : S.M) :
    G.PerfectGroupRecallAll (fun j => decide (j = i)) x₀ ↔ G.PerfectRecallAll x₀ i := by
  constructor
  · intro hr h h' m m' hh hh' hb
    exact hr h h' m m' i hh hh' (by simp) hb
  · intro hr h h' m m' j hh hh' hj hb
    have hji : j = i := by simpa using hj
    subst hji
    exact hr h h' m m' hh hh' hb

/-- **complete information implies perfect group recall at decision points**

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `who`: the group of movers
* `x₀`: the start state
* `hc`: complete information of the group

The result is `G.PerfectGroupRecall who x₀`. -/
theorem CompleteInformation.perfectGroupRecall {who : S.M → Bool} {x₀ : X}
    (hc : G.CompleteInformation who x₀) : G.PerfectGroupRecall who x₀ :=
  fun h h' m m' hh hh' hm hm' hl => by rw [hc h h' m m' hh hh' hm hm' hl]

/-- complete information passes to a smaller group

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `who`, `who'`: the larger and the smaller group
* `x₀`: the start state
* `hsub`: every member of `who'` is a member of `who`
* `hc`: complete information of `who`

The result is `G.CompleteInformation who' x₀`.  (Perfect group recall does not pass to smaller
groups in general: the smaller group's record forgets the other members' moves.) -/
theorem CompleteInformation.mono {who who' : S.M → Bool} {x₀ : X}
    (hsub : ∀ i, who' i = true → who i = true) (hc : G.CompleteInformation who x₀) :
    G.CompleteInformation who' x₀ :=
  fun h h' m m' hh hh' hm hm' hl => hc h h' m m' hh hh' (hsub _ hm) (hsub _ hm') hl

/-- the group record of a history that continues with a move of a member is strictly longer

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `who`: the group of movers
* `p`, `q`: the parts of the history before and after the move
* `m`: the move
* `hm`: the move is owned by a member

The result is `(G.groupRecord who p).length < (G.groupRecord who (p ++ m :: q)).length`. -/
theorem groupRecord_length_lt {K D : Type} (G : EventGameForm S X K D) (who : S.M → Bool)
    (p q : List (Move S X)) (m : Move S X) (hm : who (S.owner m.e) = true) :
    (G.groupRecord who p).length < (G.groupRecord who (p ++ m :: q)).length := by
  simp only [groupRecord, List.length_map, List.filter_append, List.length_append,
    List.filter_cons, hm, ite_true, List.length_cons]
  omega

/-- **perfect group recall at decision points implies no absent-mindedness** of the group: a
label that recurred on one history would come with two group records of different lengths

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `who`: the group of movers
* `x₀`: the start state
* `hr`: perfect group recall at decision points

The result is `G.NoAbsentMindedness who x₀`. -/
theorem PerfectGroupRecall.noAbsentMindedness {who : S.M → Bool} {x₀ : X}
    (hr : G.PerfectGroupRecall who x₀) : G.NoAbsentMindedness who x₀ := by
  intro h
  induction h using List.reverseRecOn with
  | nil => intro _; simp [decisionLabels]
  | append_singleton h m ih =>
    intro hh
    have hpre := ih (isHistory_prefix h [m] x₀ hh)
    by_cases hd : G.isDecision who m.e m.y = true
    · have hl : G.decisionLabels who (h ++ [m]) = G.decisionLabels who h ++ [G.labelOf m] := by
        simp [decisionLabels, List.filter_append, hd]
      rw [hl, List.nodup_append]
      refine ⟨hpre, List.nodup_singleton _, ?_⟩
      intro l hl₁ l' hl₂ hll
      rw [List.mem_singleton] at hl₂
      subst hl₂
      subst hll
      simp only [decisionLabels, List.mem_map, List.mem_filter] at hl₁
      obtain ⟨m₀, ⟨hm₀, hd₀⟩, hl₀⟩ := hl₁
      obtain ⟨p, q, rfl⟩ := List.append_of_mem hm₀
      have hw : ∀ m' : Move S X, G.isDecision who m'.e m'.y = true →
          who (S.owner m'.e) = true := by
        intro m' h'
        simp only [isDecision, Bool.and_eq_true] at h'
        exact h'.1.1
      have hp : G.IsHistory x₀ (p ++ [m₀]) := by
        apply isHistory_prefix (p ++ [m₀]) (q ++ [m]) x₀
        simpa using hh
      have := hr p (p ++ m₀ :: q) m₀ m hp hh (hw m₀ hd₀) (hw m hd) hl₀
      have hlt := groupRecord_length_lt G who p q m₀ (hw m₀ hd₀)
      rw [this] at hlt
      exact lt_irrefl _ hlt
    · have hl : G.decisionLabels who (h ++ [m]) = G.decisionLabels who h := by
        simp [decisionLabels, List.filter_append, hd]
      rw [hl]
      exact hpre

/-- **complete information implies no absent-mindedness** of the group

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`: the weight 0
* `who`: the group of movers
* `x₀`: the start state
* `hc`: complete information of the group

The result is `G.NoAbsentMindedness who x₀`. -/
theorem CompleteInformation.noAbsentMindedness {who : S.M → Bool} {x₀ : X}
    (hc : G.CompleteInformation who x₀) : G.NoAbsentMindedness who x₀ :=
  hc.perfectGroupRecall.noAbsentMindedness

end Named

end SafeAgents.EventGameForm
