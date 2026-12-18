import SafeAgents.Core.Fin

/-!
# Trial: the AI player's memory and the Bayes filter (plan task 2.5)

The specification is `notes/mind.md`, Sections 1.1 and 2.  The file changes nothing in the core
and nothing in the other trial files; it imports `SafeAgents.Core.Fin` only (plan Section 7.3,
row `Models/Agents`).  Filters are candidates (ruling 46): the file states what holds of the
filter, never that it is preferred.

* **The record augmentation** (Section 2.2).  `GameSig.withRecord` (reducible),
  `EventGameForm.withRecord` with `withRecord_menuAt`, `withRecord_isMove`, `withRecord_rankLaw`,
  `withRecord_wf` (L2: by transfer, no check) and `withRecord_perfectRecall` (every mover of
  `who` has perfect recall from an empty record), all proved.
* **Recall.**  `PerfectRecall.label_ne` (no label of the mover recurs on a history) and
  `PerfectRecall.noAbsentMindedness` (question D8), proved.
* **Components that follow the AI player's moves** (L2, L6).  `ComponentFollows` and
  `ComponentFollows.eq_foldl` (such a component is a fold over the own record), proved.
* **The test of L14.**  `linear_value_eq_pathLaw`: a linear recursion is the expectation, under
  the list path law, of the sum of its contributions; hence `occ_eq_labelJoint` and `occAt_eq`
  (the belief at a label, `labelJoint`, by a local recursion on states), and `labelJoint_info`
  (the belief lies within one information state), all proved.  `Ladder`: the belief after 7
  heads in 20 tosses by the table evaluator, while the path law has `2 · 2²⁰` histories.
* **Posteriors** (L9, option (c); question C34).  `IsPosterior`, `belief`, `isPosterior_smul`,
  `IsPosterior.eq_belief`, proved.
* **The filter** (Sections 2.4 and 2.5).  `nextOwn` (with `nextOwn_eq`, `nextOwn_update`),
  `fwdMass`, `bayesFilter`, `bayesFilter_update` (`r`'s own policy is not read; no hypothesis of
  recall), with the computing forms `nextOwnList`, `fwdList` and their agreement lemmas, proved.
  `recordJoint`, `ownWeight`.  The statements for task 5.2, `fwdMass_eq_recordJoint` and
  `labelJoint_eq_recordJoint`, and `bayesFilter_isPosterior` and `belief_eq_bayesFilter`, proved
  from them, are in `Open.lean` (moved at the review, so that this file has no `sorry`).
* **Reachable beliefs.**  `ownPoints`, `reachableBeliefs`, `bayesFilter_mem_reachable`, proved.
* **Hypotheses.**  `DrawsHypothesis` with `DrawsHypothesis.const`, `credence`, `credal`; the
  theorem `credal_isPosterior` is in `Open.lean`, since it rests on the statements of task 5.2.
* **Examples over ℚ**, by the kernel: `Ladder`, `Forgetful` (without recall the belief at a label
  changes with `r`'s own policy; given the record it does not), `TwoStep` (the filter, and the
  statement `fwdMass_eq_recordJoint` checked at every state of the example).
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

/-! ### The record augmentation -/

/-- **the signature whose information states carry a record** of (label, action) pairs; menus
read the first part.  Reducible, so that instances on its fields resolve (`notes/mind.md`,
Section 9, item 2). -/
@[reducible] def GameSig.withRecord (S : GameSig) : GameSig :=
  { S with
    B := S.B × List (S.Label × S.A)
    decB := inferInstance
    menu := fun e b => S.menu e b.1 }

/-- a record: (label, action) pairs, the shape of the core's `ownRecord` -/
abbrev Record (S : GameSig) : Type := List (S.Label × S.A)

/-- the move of the underlying form -/
def Move.base (m : Move S.withRecord (X × Record S)) : Move S X :=
  ⟨m.src.1, m.e, m.y.1, m.a, m.dst.1⟩

namespace EventGameForm

/-- the entries of mover `i` in a record, if `i` is in `who` (else none) -/
def recOf (who : S.M → Bool) (i : S.M) (rec : Record S) : Record S :=
  rec.filter fun q => who i && decide (S.owner q.1.1 = i)

/-- **the record augmentation** (`notes/mind.md`, Section 2.2): the state carries the record of
the moves of the movers in `who`; a draw keeps it; the landing of a move of a mover in `who`
appends the move's label in `G` and its action; the information state of mover `i` is its
information state in `G` together with its own entries (none for movers outside `who`).  Waiting
laws, waypoint flags and rank are read at the underlying state. -/
def withRecord (G : EventGameForm S X K D) (who : S.M → Bool) :
    EventGameForm S.withRecord (X × Record S) K D where
  info i z := (G.info i z.1, recOf who i z.2)
  pre z := (G.pre z.1).map fun p => (p.1, (p.2, z.2))
  land e z a := (G.land e z.1 a).map fun x' =>
    (x', if who (S.owner e) then z.2 ++ [((e, G.infoAt e z.1), a)] else z.2)
  hold m := G.hold m.base
  wp e z := G.wp e z.1
  rank z := G.rank z.1

variable (G : EventGameForm S X K D) (who : S.M → Bool)

/-- the record written by the landing of a move of type `e` at the pre-event state `z` -/
def recAfter (e : S.E) (z : X × Record S) (a : S.A) : Record S :=
  if who (S.owner e) then z.2 ++ [((e, G.infoAt e z.1), a)] else z.2

theorem withRecord_menuAt (e : S.E) (z : X × Record S) :
    (G.withRecord who).menuAt e z = G.menuAt e z.1 := rfl

theorem withRecord_infoAt (e : S.E) (z : X × Record S) :
    (G.withRecord who).infoAt e z = (G.infoAt e z.1, recOf who (S.owner e) z.2) := rfl

theorem withRecord_isTerminal (z : X × Record S) :
    (G.withRecord who).isTerminal z = G.isTerminal z.1 := by
  simp [isTerminal, withRecord, FinDist.map]

/-- the moves of the augmented form: a move of `G`, with the record kept by the draw and written
by the landing -/
theorem withRecord_isMove [Zero K] (m : Move S.withRecord (X × Record S)) :
    (G.withRecord who).IsMove m ↔
      G.IsMove m.base ∧ m.y.2 = m.src.2 ∧ m.dst.2 = G.recAfter who m.e m.y m.a := by
  obtain ⟨⟨x, μ⟩, e, ⟨y, μ'⟩, a, ⟨x', μ''⟩⟩ := m
  simp only [IsMove, withRecord, FinDist.charges_map_iff, Move.base, recAfter]
  constructor
  · rintro ⟨⟨p, hp, hpe⟩, ha, ⟨x₁, hx₁, hx₁e⟩⟩
    simp only [Prod.mk.injEq] at hpe hx₁e
    obtain ⟨rfl, rfl, rfl⟩ := hpe
    obtain ⟨rfl, rfl⟩ := hx₁e
    exact ⟨⟨hp, ha, hx₁⟩, rfl, rfl⟩
  · rintro ⟨⟨hp, ha, hx⟩, rfl, rfl⟩
    exact ⟨⟨(e, y), hp, rfl⟩, ha, ⟨x', hx, rfl⟩⟩

/-- the rank law carries over -/
theorem withRecord_rankLaw [Zero K] (hG : G.RankLaw) : (G.withRecord who).RankLaw :=
  fun m hm => hG m.base ((G.withRecord_isMove who m).1 hm).1

/-- **well-formedness carries over** (L2): no check and no enumeration of the states, which hold
lists -/
theorem withRecord_wf [Semiring K] [PartialOrder K] [WaitWF D] (hG : G.WF) :
    (G.withRecord who).WF where
  pre_nonneg z q hq := by
    obtain ⟨p, hp, rfl⟩ := FinDist.mem_entries_map.1 hq
    exact hG.pre_nonneg z.1 p hp
  pre_mass z := by
    rw [withRecord_isTerminal]
    have : ((G.withRecord who).pre z).mass = (G.pre z.1).mass := by
      simp [withRecord, FinDist.mass, FinDist.map, List.map_map, Function.comp_def]
    rw [this]
    exact hG.pre_mass z.1
  menu_ok z p hp := by
    obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 hp
    exact hG.menu_ok z.1 p' hp'
  chance_forced z p hp hk := by
    obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 hp
    exact hG.chance_forced z.1 p' hp' hk
  land_prob z p hp a ha := by
    obtain ⟨p', hp', rfl⟩ := FinDist.charges_map_iff.1 hp
    exact (hG.land_prob z.1 p' hp' a ha).map _
  rank_lt := G.withRecord_rankLaw who hG.rank_lt
  hold_wf m hm := hG.hold_wf m.base ((G.withRecord_isMove who m).1 hm).1

/-! ### Histories, own records and recall -/

section Recall

variable (G : EventGameForm S X K D)

/-- a history splits at any point -/
theorem isHistory_append [Zero K] :
    ∀ (h h' : List (Move S X)) (x : X),
      G.IsHistory x (h ++ h') ↔ G.IsHistory x h ∧ G.IsHistory (endState x h) h'
  | [], h', x => by simp [IsHistory, endState]
  | m :: t, h', x => by
    simp only [List.cons_append, IsHistory, endState_cons]
    rw [isHistory_append t h' m.dst]
    tauto

/-- a history whose last move is `m`: the moves before form a history, and `m` is a move from
its end state -/
theorem isHistory_snoc [Zero K] {h : List (Move S X)} {m : Move S X} {x : X} :
    G.IsHistory x (h ++ [m]) ↔ G.IsHistory x h ∧ m.src = endState x h ∧ G.IsMove m := by
  rw [isHistory_append]
  simp [IsHistory]

/-- the own record of a history with one more move -/
theorem ownRecord_cons (i : S.M) (m : Move S X) (h : List (Move S X)) :
    G.ownRecord i (m :: h) =
      if S.owner m.e = i then (G.labelOf m, m.a) :: G.ownRecord i h else G.ownRecord i h := by
  by_cases hm : S.owner m.e = i <;> simp [ownRecord, hm]

theorem ownRecord_append (i : S.M) (h h' : List (Move S X)) :
    G.ownRecord i (h ++ h') = G.ownRecord i h ++ G.ownRecord i h' := by
  simp [ownRecord, List.filter_append]

/-- **the core's perfect recall excludes recurring labels**: under `G.PerfectRecall x₀ i`, two
moves of `i` on one history from `x₀` have different labels.  The core's recall covers all of
`i`'s moves, forced ones included (`notes/mind.md`, Section 9, item 4). -/
theorem PerfectRecall.label_ne [Zero K] {x₀ : X} {i : S.M} (hR : G.PerfectRecall x₀ i)
    {h₁ h₂ : List (Move S X)} {m₁ m₂ : Move S X}
    (hh : G.IsHistory x₀ (h₁ ++ m₁ :: h₂ ++ [m₂])) (h1 : S.owner m₁.e = i)
    (h2 : S.owner m₂.e = i) : G.labelOf m₁ ≠ G.labelOf m₂ := by
  intro heq
  have ha : G.IsHistory x₀ (h₁ ++ [m₁]) := by
    have : h₁ ++ m₁ :: h₂ ++ [m₂] = (h₁ ++ [m₁]) ++ (h₂ ++ [m₂]) := by simp
    rw [this, isHistory_append] at hh
    exact hh.1
  have hrec := hR h₁ (h₁ ++ m₁ :: h₂) m₁ m₂ ha (by simpa using hh) h1 h2 heq
  have hl := congrArg List.length hrec
  rw [ownRecord_append, ownRecord_cons] at hl
  simp [h1] at hl

/-- auxiliary: a mapped filter has no repetitions if no two selected entries share an image -/
theorem nodup_map_filter {α β : Type} (p : α → Bool) (f : α → β) :
    ∀ l : List α, (∀ l₁ a l₂ b l₃, l = l₁ ++ a :: l₂ ++ b :: l₃ → p a = true → p b = true →
      f a ≠ f b) → ((l.filter p).map f).Nodup
  | [], _ => by simp
  | a :: t, H => by
    have Ht : ∀ l₁ a' l₂ b l₃, t = l₁ ++ a' :: l₂ ++ b :: l₃ → p a' = true → p b = true →
        f a' ≠ f b := fun l₁ a' l₂ b l₃ ht => H (a :: l₁) a' l₂ b l₃ (by simp [ht])
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, nodup_map_filter p f t Ht⟩
      obtain ⟨b, hb, hfb⟩ := List.mem_map.1 hm
      obtain ⟨hbt, hpb⟩ := List.mem_filter.1 hb
      obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hbt
      exact H [] a l₂ b l₃ (by simp) hp hpb hfb.symm
    · rw [List.filter_cons_of_neg hp]
      exact nodup_map_filter p f t Ht

/-- **perfect recall gives the label condition** of the mover at all its moves, hence at its
decision moves (`NoAbsentMindedness`, question D8) -/
theorem PerfectRecall.noAbsentMindedness [Zero K] {x₀ : X} {i : S.M} (hR : G.PerfectRecall x₀ i) :
    G.NoAbsentMindedness (fun j => decide (j = i)) x₀ := by
  intro h hh
  apply nodup_map_filter
  intro l₁ a l₂ b l₃ hl ha hb
  have hai : S.owner a.e = i := by simp only [isDecision] at ha; simp at ha; exact ha.1.1
  have hbi : S.owner b.e = i := by simp only [isDecision] at hb; simp at hb; exact hb.1.1
  subst hl
  have : l₁ ++ a :: l₂ ++ b :: l₃ = (l₁ ++ a :: l₂ ++ [b]) ++ l₃ := by simp
  rw [this, isHistory_append] at hh
  exact PerfectRecall.label_ne G hR hh.1 hai hbi

end Recall

/-! ### State components that follow the AI player's moves (L2) -/

/-- **a state component that follows mover `r`'s moves** (`notes/mind.md`, Section 2.2): draws
and the moves of the others keep it; a move of `r` updates it by `upd` from the move's label and
action.  The record, the belief and a code are instances. -/
structure ComponentFollows [Zero K] (G : EventGameForm S X K D) (r : S.M) {M : Type}
    (comp : X → M) (upd : M → S.Label × S.A → M) : Prop where
  /-- a draw keeps the component -/
  draw : ∀ x p, (G.pre x).Charges p → comp p.2 = comp x
  /-- the moves of the others keep it -/
  other : ∀ m, G.IsMove m → S.owner m.e ≠ r → comp m.dst = comp m.y
  /-- a move of `r` updates it from its label and action -/
  own : ∀ m, G.IsMove m → S.owner m.e = r → comp m.dst = upd (comp m.y) (G.labelOf m, m.a)

section Follows

variable [Zero K] {G : EventGameForm S X K D} {r : S.M} {M : Type} {comp : X → M}
  {upd : M → S.Label × S.A → M}

/-- **a following component is a fold over the own record** (L6): along a history from `x` it is
the fold of `upd` over `r`'s record, from its value at `x` -/
theorem ComponentFollows.eq_foldl (hc : G.ComponentFollows r comp upd)
    (h : List (Move S X)) : ∀ (x : X), G.IsHistory x h →
      comp (endState x h) = (G.ownRecord r h).foldl upd (comp x) := by
  induction h with
  | nil => intro x _; simp [endState, ownRecord]
  | cons m t ih =>
    rintro x ⟨hs, hm, ht⟩
    rw [endState_cons, ih m.dst ht, ownRecord_cons]
    have hy : comp m.y = comp x := hs ▸ hc.draw m.src (m.e, m.y) hm.1
    split_ifs with ho
    · rw [List.foldl_cons, hc.own m hm ho, hy]
    · rw [hc.other m hm ho, hy]

/-- at the pre-event state of a move: the fold over the record before it -/
theorem ComponentFollows.eq_foldl_at (hc : G.ComponentFollows r comp upd) {h : List (Move S X)}
    {m : Move S X} {x : X} (hh : G.IsHistory x (h ++ [m])) :
    comp m.y = (G.ownRecord r h).foldl upd (comp x) := by
  obtain ⟨hh', hs, hm⟩ := (G.isHistory_snoc).1 hh
  rw [← hc.eq_foldl h x hh', ← hs]
  exact hc.draw m.src (m.e, m.y) hm.1

end Follows

/-! ### Recall in the record augmentation -/

section RecordRecall

variable [Zero K] (G : EventGameForm S X K D) (who : S.M → Bool)

/-- a label and action of the augmented form, with the record part of the label dropped -/
def strip (q : S.withRecord.Label × S.A) : S.Label × S.A := ((q.1.1, q.1.2.1), q.2)

/-- rebuild the augmented entries from stripped ones and the record before them -/
def annot : Record S → Record S → List (S.withRecord.Label × S.A)
  | _, [] => []
  | p, q :: t => ((q.1.1, (q.1.2, p)), q.2) :: annot (p ++ [q]) t

/-- mover `i`'s entries follow `i`'s moves in the augmented form -/
theorem withRecord_follows {i : S.M} (hi : who i = true) :
    (G.withRecord who).ComponentFollows i (fun z => recOf who i z.2)
      (fun rec q => rec ++ [strip q]) where
  draw z p hp := by
    obtain ⟨p', -, rfl⟩ := FinDist.charges_map_iff.1 hp
    rfl
  other m hm ho := by
    rw [((G.withRecord_isMove who m).1 hm).2.2]
    unfold recAfter
    split_ifs
    · simp [recOf, List.filter_append, ho]
    · rfl
  own m hm ho := by
    have ho' : S.owner m.e = i := ho
    rw [((G.withRecord_isMove who m).1 hm).2.2]
    unfold recAfter
    simp [recOf, List.filter_append, hi, ho', strip, labelOf, label, withRecord_infoAt]

/-- the augmented own record is rebuilt from its stripped entries -/
theorem withRecord_ownRecord_annot {i : S.M} (hi : who i = true)
    (h : List (Move S.withRecord (X × Record S))) : ∀ (z : X × Record S),
      (G.withRecord who).IsHistory z h →
        (G.withRecord who).ownRecord i h =
          annot (recOf who i z.2) (((G.withRecord who).ownRecord i h).map strip) := by
  have hc := G.withRecord_follows who hi
  induction h with
  | nil => intro _ _; simp [ownRecord, annot]
  | cons m t ih =>
    rintro z ⟨hs, hm, ht⟩
    have hy : recOf who i m.y.2 = recOf who i z.2 := hs ▸ hc.draw m.src (m.e, m.y) hm.1
    rw [ownRecord_cons]
    split_ifs with ho
    · have ho' : S.owner m.e = i := ho
      have hd := hc.own m hm ho
      simp only at hd
      rw [List.map_cons, annot]
      conv_lhs => rw [ih m.dst ht]
      rw [hd, hy]
      congr 1
      simp [strip, labelOf, label, withRecord_infoAt, ho', hy]
    · conv_lhs => rw [ih m.dst ht]
      rw [hc.other m hm ho, hy]

/-- **every mover of `who` has perfect recall in the record augmentation**, from an empty
record -/
theorem withRecord_perfectRecall (x₀ : X) {i : S.M} (hi : who i = true) :
    (G.withRecord who).PerfectRecall (x₀, []) i := by
  intro h h' m m' hh hh' hm hm' hl
  have hc := G.withRecord_follows who hi
  have e1 := hc.eq_foldl_at hh
  have e2 := hc.eq_foldl_at hh'
  have hrec : recOf who i m.y.2 = recOf who i m'.y.2 := by
    have hm0 : S.owner m.e = i := hm
    have hm0' : S.owner m'.e = i := hm'
    have := congrArg (fun q => q.2.2) hl
    simpa [labelOf, label, withRecord_infoAt, hm0, hm0'] using this
  have hfold : ∀ (l : List (S.withRecord.Label × S.A)) (init : Record S),
      l.foldl (fun rec q => rec ++ [strip q]) init = init ++ l.map strip := by
    intro l
    induction l with
    | nil => simp
    | cons q t ih => intro init; simp [ih]
  rw [hfold] at e1 e2
  have hstrip : ((G.withRecord who).ownRecord i h).map strip =
      ((G.withRecord who).ownRecord i h').map strip := by
    have := e1.symm.trans (hrec.trans e2)
    simpa [recOf] using this
  rw [G.withRecord_ownRecord_annot who hi h _ (((G.withRecord who).isHistory_snoc).1 hh).1,
    G.withRecord_ownRecord_annot who hi h' _ (((G.withRecord who).isHistory_snoc).1 hh').1,
    hstrip]

end RecordRecall

/-! ### Auxiliary lemmas on expectations -/

section Aux

variable [Semiring K] {α V W : Type} [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]

/-- auxiliary: the expectation under the law of one move, stage by stage -/
theorem expect_moveLaw' (G : EventGameForm S X K D) (σ : StatePolicy S X K) (x : X)
    (F : Move S X → V) :
    (G.moveLaw σ x).expect F = (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
      (G.land p.1 p.2 a).expect fun x' => F ⟨x, p.1, p.2, a, x'⟩ := by
  simp only [moveLaw, FinDist.expect_bind, FinDist.expect_map]

/-- auxiliary: the expectation of a constant -/
theorem expect_const_smul (d : FinDist K α) (c : V) : (d.expect fun _ => c) = d.mass • c := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect, FinDist.mass]
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, add_smul]

/-- auxiliary: a linear map passes through an expectation -/
theorem expect_linearMap (φ : V →ₗ[K] W) (d : FinDist K α) (f : α → V) :
    φ (d.expect f) = d.expect fun a => φ (f a) := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect]
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, map_add, map_smul, ih]

/-- auxiliary: the expectation of a function that vanishes at the charged points -/
theorem expect_eq_zero_of (d : FinDist K α) (f : α → V)
    (h : ∀ p ∈ d.entries, p.2 ≠ 0 → f p.1 = 0) : d.expect f = 0 := by
  rw [FinDist.expect_congr d f (fun _ => 0) h, expect_const_smul, smul_zero]

end Aux

/-! ### Path-level quantities as linear recursions (the test of L14) -/

section PathLevel

variable [Semiring K] {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)

/-- the one-move form of a linear recursion without discount or continuation value -/
theorem linear_value_moveLaw (hG : G.RankLaw) (σ : StatePolicy S X K) (hσ : σ.OnMenu G)
    (cm : Move S X → V) (x : X) :
    (Staged.linear G σ cm (fun _ => 1) (fun _ => 0)).value 0 x
      = (G.moveLaw σ x).expect fun m =>
          cm m + (Staged.linear G σ cm (fun _ => 1) (fun _ => 0)).value 0 m.dst := by
  rw [Staged.value_eq hG (Staged.linear_local G σ hσ cm _ _), expect_moveLaw']
  simp [Staged.step, Staged.linear]

/-- **a linear recursion is the path-law expectation of the sum of the contributions** (L14): the
list path law is the reference meaning, and the local recursion on states computes it without
listing histories.  Proved by induction on the fuel, as `autoValue_eq_pathLaw` of the
steerability trial. -/
theorem linear_value_eq_pathLaw [PartialOrder K] [IsOrderedRing K] [WaitWF D] (hG : G.WF)
    (σ : StatePolicy S X K) (hσ : σ.LegalAtDraws G)
    (cm : Move S X → V) (x : X) :
    (Staged.linear G σ cm (fun _ => 1) (fun _ => 0)).value 0 x
      = (G.pathLawFrom σ x).expect fun h => (h.map cm).sum := by
  have hon := hσ.onMenu
  have hrank := hG.rank_lt
  have key : ∀ n x, G.rank x ≤ n → (Staged.linear G σ cm (fun _ => 1) (fun _ => 0)).value 0 x
      = (G.pathLaw σ n x).expect fun h => (h.map cm).sum := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [G.linear_value_moveLaw hrank σ hon cm x, expect_eq_zero_of]
      · simp [pathLaw]
      · intro p hp hw
        have h := G.moveLaw_charges hon ⟨p.2, hp, hw⟩
        have := hrank p.1 h.2.1
        rw [h.1] at this
        omega
    | succ n ih =>
      intro x hx
      rw [G.linear_value_moveLaw hrank σ hon cm x]
      unfold pathLaw
      split_ifs with ht
      · have hpre : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
        simp [moveLaw, FinDist.bind, FinDist.expect, FinDist.pure, hpre]
      · rw [FinDist.expect_bind]
        apply FinDist.expect_congr
        intro p hp hw
        have h := G.moveLaw_charges hon ⟨p.2, hp, hw⟩
        have hr : G.rank p.1.dst ≤ n := by
          have := hrank p.1 h.2.1
          rw [h.1] at this
          omega
        rw [FinDist.expect_map]
        simp only [List.map_cons, List.sum_cons]
        rw [FinDist.expect_add_fun, expect_const_smul, (G.pathLaw_isProb hG σ hσ n p.1.dst).2,
          one_smul, ih p.1.dst hr]
  exact key (G.rank x) x le_rfl

/-! #### The belief at a label: the occurrence measure -/

variable (r : S.M) (l : S.Label)

/-- the contribution of a move to the occurrence measure of `r`'s label `l`: the point mass at its
pre-event state -/
noncomputable def occCm (m : Move S X) : Meas K X :=
  if S.owner m.e = r ∧ G.labelOf m = l then Meas.pure m.y else 0

/-- **the joint law of "r is at label l" and the pre-event state** (`notes/mind.md`, Section 2.3):
the expected occurrence measure of the pre-event states of `r`'s moves with label `l`, defined
from the list path law (the reference meaning, L14) -/
noncomputable def labelJoint (σ : StatePolicy S X K) (x₀ : X) : Meas K X :=
  (G.pathLawFrom σ x₀).expect fun h => (h.map (G.occCm r l)).sum

/-- the computing form of `labelJoint`: a linear recursion with values in measures -/
noncomputable def occStaged (σ : StatePolicy S X K) : Staged G (Meas K X) (Meas K X) (Meas K X) :=
  Staged.linear G σ (G.occCm r l) (fun _ => 1) (fun _ => 0)

theorem occStaged_local (σ : StatePolicy S X K) (hσ : σ.OnMenu G) : (G.occStaged r l σ).Local :=
  Staged.linear_local G σ hσ _ _ _

/-- **the test of L14 for the belief at a label**: the local recursion computes the occurrence
measure defined on the list path law -/
theorem occ_eq_labelJoint [PartialOrder K] [IsOrderedRing K] [WaitWF D] (hG : G.WF)
    (σ : StatePolicy S X K) (hσ : σ.LegalAtDraws G) (x₀ : X) :
    (G.occStaged r l σ).value 0 x₀ = G.labelJoint r l σ x₀ :=
  G.linear_value_eq_pathLaw hG σ hσ _ x₀

/-- the scalar contribution for one target state -/
def occCmAt [DecidableEq X] (y : X) (m : Move S X) : K :=
  if S.owner m.e = r ∧ G.labelOf m = l ∧ m.y = y then 1 else 0

/-- the scalar computing form at one target state, for the kernel (L15) -/
def occAtStaged [DecidableEq X] (σ : StatePolicy S X K) (y : X) : Staged G K K K :=
  Staged.linear G σ (G.occCmAt r l y) (fun _ => 1) (fun _ => 0)

theorem occAtStaged_local [DecidableEq X] (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (y : X) :
    (G.occAtStaged r l σ y).Local :=
  Staged.linear_local G σ hσ _ _ _

theorem occCm_apply [DecidableEq X] (m : Move S X) (y : X) :
    G.occCm r l m y = G.occCmAt r l y m := by
  unfold occCm occCmAt
  by_cases h : S.owner m.e = r ∧ G.labelOf m = l
  · simp only [h, and_self, true_and, ↓reduceIte, Meas.pure, Finsupp.single_apply]
  · have h' : ¬ (S.owner m.e = r ∧ G.labelOf m = l ∧ m.y = y) := fun h' => h ⟨h'.1, h'.2.1⟩
    simp only [h, h', ↓reduceIte, Finsupp.coe_zero, Pi.zero_apply]

/-- **the scalar form computes the occurrence measure at its target** -/
theorem occAt_eq [DecidableEq X] [PartialOrder K] [IsOrderedRing K] [WaitWF D] (hG : G.WF)
    (σ : StatePolicy S X K) (hσ : σ.LegalAtDraws G)
    (x₀ y : X) : (G.occAtStaged r l σ y).value 0 x₀ = G.labelJoint r l σ x₀ y := by
  rw [occAtStaged, G.linear_value_eq_pathLaw hG σ hσ _ x₀, labelJoint]
  have := expect_linearMap (Finsupp.lapply y) (G.pathLawFrom σ x₀)
    fun h => (h.map (G.occCm r l)).sum
  simp only [Finsupp.lapply_apply] at this
  rw [this]
  congr 1
  funext h
  rw [← Finsupp.lapply_apply (R := K), map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp [G.occCm_apply]

/-- **the belief at a label lies within one information state of `r`** (ruling 23, `WithinInfo`):
the occurrence measure charges only states at which `r`'s information state is `l.2` -/
theorem labelJoint_info (σ : StatePolicy S X K) (x₀ y : X) (hy : G.labelJoint r l σ x₀ y ≠ 0) :
    G.info r y = l.2 := by
  classical
  by_contra hne
  apply hy
  have := expect_linearMap (Finsupp.lapply y) (G.pathLawFrom σ x₀)
    fun h => (h.map (G.occCm r l)).sum
  simp only [Finsupp.lapply_apply] at this
  rw [labelJoint, this]
  apply expect_eq_zero_of
  intro p _ _
  rw [← Finsupp.lapply_apply (R := K), map_list_sum, List.map_map]
  apply List.sum_eq_zero
  intro c hc
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 hc
  simp only [Function.comp_apply, Finsupp.lapply_apply]
  rw [G.occCm_apply, occCmAt]
  have hc' : ¬ (S.owner m.e = r ∧ G.labelOf m = l ∧ m.y = y) := by
    rintro ⟨h1, h2, rfl⟩
    apply hne
    rw [← h2]
    simp [labelOf, label, infoAt, h1]
  simp only [hc', ↓reduceIte]

end PathLevel

/-! ### Posteriors (L9, option (c); question C34) -/

section Posterior

variable {α : Type}

/-- **`β` is a posterior of the joint `J`**, in product form (L9, option (c)): it holds vacuously
where `J` has mass zero and determines `β` where the mass is positive -/
def IsPosterior [Semiring K] (J β : Meas K α) : Prop := ∀ y, β y * Meas.mass J = J y

/-- the normalised measure -/
noncomputable def belief [Field K] (J : Meas K α) : Meas K α := (Meas.mass J)⁻¹ • J

theorem mass_smul [Semiring K] (c : K) (J : Meas K α) : Meas.mass (c • J) = c * Meas.mass J := by
  rw [Meas.mass_eq_expect, Meas.mass_eq_expect, Meas.expect_smul, smul_eq_mul]

theorem eq_zero_of_mass_eq_zero [Semiring K] [PartialOrder K] [IsOrderedRing K] {J : Meas K α}
    (hJ : ∀ y, 0 ≤ J y) (h0 : Meas.mass J = 0) (y : α) : J y = 0 := by
  by_cases hy : y ∈ J.support
  · have h0' : ∑ a ∈ J.support, J a = 0 := h0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hJ a).1 h0' y hy
  · exact Finsupp.notMem_support_iff.1 hy

/-- **the normalised `F` is a posterior of every non-negative multiple `w • F`**: the factor
cancels (this is how `r`'s own probabilities drop out, `notes/mind.md`, Section 2.5) -/
theorem isPosterior_smul [Field K] [LinearOrder K] [IsStrictOrderedRing K] {J F : Meas K α}
    {w : K} (hJ : ∀ y, 0 ≤ J y) (hJF : J = w • F) : IsPosterior J (belief F) := by
  intro y
  by_cases hm : Meas.mass J = 0
  · rw [hm, mul_zero, eq_zero_of_mass_eq_zero hJ hm y]
  · have hmJ : Meas.mass J = w * Meas.mass F := by rw [hJF, mass_smul]
    have hF : Meas.mass F ≠ 0 := fun h => hm (by rw [hmJ, h, mul_zero])
    rw [hJF, belief, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, mass_smul]
    field_simp

/-- the normalised measure of a non-negative joint is a posterior -/
theorem isPosterior_belief [Field K] [LinearOrder K] [IsStrictOrderedRing K] {J : Meas K α}
    (hJ : ∀ y, 0 ≤ J y) : IsPosterior J (belief J) :=
  isPosterior_smul hJ (one_smul K J).symm

/-- at positive mass a posterior is the conditional probability (L9, option (a), as a
corollary) -/
theorem IsPosterior.eq_belief [Field K] {J β : Meas K α} (h : IsPosterior J β)
    (hm : Meas.mass J ≠ 0) : β = belief J := by
  ext y
  rw [belief, Finsupp.smul_apply, smul_eq_mul, ← h y]
  field_simp

end Posterior

/-! ### The next own move -/

section NextOwn

variable [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)

/-- **the law of `r`'s next move** from a state: the event type and the pre-event state, as a
measure.  The moves of `r` end the recursion, so `σ` is read only at the moves of the others
(the pattern of `nextWaypointAt`, as a generic `Staged`) -/
noncomputable def nextOwnStaged :
    Staged G (Meas K (S.E × X)) (Meas K (S.E × X)) (Meas K (S.E × X)) where
  draw x q := (G.pre x).expect fun p => if S.owner p.1 = r then Meas.pure p else q p.1 p.2
  act _ e y qa := (σ e y).expect qa
  land _ e y a v := (G.land e y a).expect v

/-- the law of `r`'s next move from each state -/
noncomputable def nextOwn : X → Meas K (S.E × X) := (G.nextOwnStaged σ r).value 0

theorem nextOwnStaged_local (hσ : σ.OnMenu G) : (G.nextOwnStaged σ r).Local where
  draw x q q' h := by
    simp only [nextOwnStaged]
    apply FinDist.expect_congr
    intro p hp hw
    rw [h p.1 ⟨p.2, hp, hw⟩]
  act x e y q q' h := by
    simp only [nextOwnStaged]
    apply FinDist.expect_congr
    intro p hp hw
    exact h p.1 (hσ e _ p.1 ⟨p.2, hp, hw⟩)
  land x e y a v v' h := by
    simp only [nextOwnStaged]
    apply FinDist.expect_congr
    intro p hp hw
    exact h p.1 ⟨p.2, hp, hw⟩

/-- the defining equation -/
theorem nextOwn_eq (hG : G.RankLaw) (hσ : σ.OnMenu G) (x : X) :
    G.nextOwn σ r x = (G.pre x).expect fun p => if S.owner p.1 = r then Meas.pure p
      else (σ p.1 p.2).expect fun a => (G.land p.1 p.2 a).expect (G.nextOwn σ r) :=
  Staged.value_eq hG (G.nextOwnStaged_local σ r hσ) 0 x

/-- `r`'s own policy is not read by one step -/
theorem nextOwnStaged_step_update (σ' : StatePolicy S X K) :
    (G.nextOwnStaged (σ.update r σ') r).step = (G.nextOwnStaged σ r).step := by
  funext x v
  simp only [Staged.step, nextOwnStaged]
  congr 1
  funext p
  split_ifs with h
  · rfl
  · simp [StatePolicy.update, h]

/-- **the law of the next own move does not depend on `r`'s own policy** (question C19) -/
theorem nextOwn_update (σ' : StatePolicy S X K) :
    G.nextOwn (σ.update r σ') r = G.nextOwn σ r := by
  unfold nextOwn Staged.value
  rw [nextOwnStaged_step_update]

/-- the computing form: weighted lists (one entry per path; `FinDist.normal` merges them) -/
def nextOwnD : Staged G (FinDist K (S.E × X)) (FinDist K (S.E × X)) (FinDist K (S.E × X)) where
  draw x q := (G.pre x).bind fun p => if S.owner p.1 = r then FinDist.pure p else q p.1 p.2
  act _ e y qa := (σ e y).bind qa
  land _ e y a v := (G.land e y a).bind v

/-- the computed law of the next own move -/
def nextOwnList : X → FinDist K (S.E × X) := (G.nextOwnD σ r).value fun _ => FinDist.zero

/-- **agreement of the computing form with the measure** (`Staged.value_map`) -/
theorem nextOwnList_toFinsupp (x : X) : (G.nextOwnList σ r x).toFinsupp = G.nextOwn σ r x :=
  Staged.value_map (G.nextOwnD σ r) (G.nextOwnStaged σ r) rfl FinDist.toFinsupp _ 0
    (fun _ => FinDist.toFinsupp_zero) (fun x v => by
      simp only [Staged.step, nextOwnD, nextOwnStaged, FinDist.toFinsupp_bind,
        Meas.bind_eq_expect, FinDist.expect_toFinsupp, apply_ite FinDist.toFinsupp,
        FinDist.toFinsupp_pure]) x

end NextOwn

/-! ### The forward measure and the Bayes filter -/

section Forward

variable [Semiring K] (G : EventGameForm S X K D)

/-- the part of a law on (event type, pre-event state) at the label `l`, as a measure on
pre-event states -/
noncomputable def atLabel (ν : Meas K (S.E × X)) (l : S.Label) : Meas K X :=
  Meas.map Prod.snd (ν.filter fun p => G.label p.1 p.2 = l)

/-- one step of the forward measure: from the measure `α` on pre-event states at the label of the
record entry `q`, the landing law of `q`'s action, then the next own move at the label `l'` -/
noncomputable def fwdStep (ν : X → Meas K (S.E × X)) (α : Meas K X) (q : S.Label × S.A)
    (l' : S.Label) : Meas K X :=
  Meas.bind α fun y => Meas.bind (G.land q.1.1 y q.2).toFinsupp fun x' => G.atLabel (ν x') l'

/-- the forward measure along a record, from the measure at each label of the first entry -/
noncomputable def fwdGo (ν : X → Meas K (S.E × X)) :
    (S.Label → Meas K X) → Record S → S.Label → Meas K X
  | start, [], l => start l
  | start, q :: rest, l => fwdGo ν (fun l' => G.fwdStep ν (start q.1) q l') rest l

/-- **the unnormalised forward measure** on the pre-event states of `r`'s move after the record
`rec`, at the label `l` (`notes/mind.md`, Section 2.4).  `r`'s actions come from the record; its
own probabilities are never read. -/
noncomputable def fwdMass (σ : StatePolicy S X K) (r : S.M) (x₀ : X) (rec : Record S)
    (l : S.Label) : Meas K X :=
  G.fwdGo (G.nextOwn σ r) (G.atLabel (G.nextOwn σ r x₀)) rec l

/-- **the forward measure does not read `r`'s own policy** -/
theorem fwdMass_update (σ σ' : StatePolicy S X K) (r : S.M) :
    G.fwdMass (σ.update r σ') r = G.fwdMass σ r := by
  funext x₀ rec l
  simp only [fwdMass, nextOwn_update]

/-! #### Computing forms -/

/-- `atLabel` on weighted lists -/
def atLabelList (ν : FinDist K (S.E × X)) (l : S.Label) : FinDist K X :=
  (ν.filter fun p => decide (G.label p.1 p.2 = l)).map Prod.snd

/-- `fwdStep` on weighted lists -/
def fwdStepList (ν : X → FinDist K (S.E × X)) (α : FinDist K X) (q : S.Label × S.A)
    (l' : S.Label) : FinDist K X :=
  α.bind fun y => (G.land q.1.1 y q.2).bind fun x' => G.atLabelList (ν x') l'

/-- `fwdGo` on weighted lists -/
def fwdGoList (ν : X → FinDist K (S.E × X)) :
    (S.Label → FinDist K X) → Record S → S.Label → FinDist K X
  | start, [], l => start l
  | start, q :: rest, l => fwdGoList ν (fun l' => G.fwdStepList ν (start q.1) q l') rest l

/-- the computed forward measure -/
def fwdList (σ : StatePolicy S X K) (r : S.M) (x₀ : X) (rec : Record S) (l : S.Label) :
    FinDist K X :=
  G.fwdGoList (G.nextOwnList σ r) (G.atLabelList (G.nextOwnList σ r x₀)) rec l

theorem atLabelList_toFinsupp (ν : FinDist K (S.E × X)) (l : S.Label) :
    (G.atLabelList ν l).toFinsupp = G.atLabel ν.toFinsupp l := by
  simp only [atLabelList, atLabel, FinDist.toFinsupp_map, FinDist.toFinsupp_filter,
    decide_eq_true_eq]

theorem fwdStepList_toFinsupp (νL : X → FinDist K (S.E × X)) (ν : X → Meas K (S.E × X))
    (hν : ∀ x, (νL x).toFinsupp = ν x) (α : FinDist K X) (q : S.Label × S.A) (l' : S.Label) :
    (G.fwdStepList νL α q l').toFinsupp = G.fwdStep ν α.toFinsupp q l' := by
  simp only [fwdStepList, fwdStep, FinDist.toFinsupp_bind, atLabelList_toFinsupp, hν]

theorem fwdGoList_toFinsupp (νL : X → FinDist K (S.E × X)) (ν : X → Meas K (S.E × X))
    (hν : ∀ x, (νL x).toFinsupp = ν x) (rec : Record S) :
    ∀ (startL : S.Label → FinDist K X) (start : S.Label → Meas K X),
      (∀ l, (startL l).toFinsupp = start l) → ∀ l,
        (G.fwdGoList νL startL rec l).toFinsupp = G.fwdGo ν start rec l := by
  induction rec with
  | nil => intro startL start h l; exact h l
  | cons q rest ih =>
    intro startL start h l
    exact ih _ _ (fun l' => by rw [G.fwdStepList_toFinsupp νL ν hν, h]) l

/-- **agreement of the computed forward measure with the measure** -/
theorem fwdList_toFinsupp (σ : StatePolicy S X K) (r : S.M) (x₀ : X) (rec : Record S)
    (l : S.Label) : (G.fwdList σ r x₀ rec l).toFinsupp = G.fwdMass σ r x₀ rec l :=
  G.fwdGoList_toFinsupp _ _ (G.nextOwnList_toFinsupp σ r) rec _ _
    (fun l' => by rw [atLabelList_toFinsupp, nextOwnList_toFinsupp]) l

end Forward

section Filter

variable [Field K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)

/-- **the Bayes filter** as a function of the record and the current label (decision 4): the
normalised forward measure -/
noncomputable def bayesFilter (x₀ : X) (rec : Record S) (l : S.Label) : Meas K X :=
  belief (G.fwdMass σ r x₀ rec l)

/-- **the filter is independent of `r`'s own policy**, with no hypothesis of recall (question
C19; `notes/mind.md`, Section 9, item 3) -/
theorem bayesFilter_update (σ' : StatePolicy S X K) :
    G.bayesFilter (σ.update r σ') r = G.bayesFilter σ r := by
  funext x₀ rec l
  simp only [bayesFilter, fwdMass_update]

/-- the filter at a point, by the computing form -/
theorem bayesFilter_apply [DecidableEq X] (x₀ : X) (rec : Record S) (l : S.Label) (y : X) :
    G.bayesFilter σ r x₀ rec l y
      = (G.fwdList σ r x₀ rec l).weight y / (G.fwdList σ r x₀ rec l).mass := by
  rw [bayesFilter, belief, ← G.fwdList_toFinsupp, Finsupp.smul_apply, smul_eq_mul,
    FinDist.mass_toFinsupp, FinDist.toFinsupp_apply, div_eq_inv_mul]

end Filter

/-! ### The joint law of a record and a label, and the filter theorem -/

section RecordJoint

variable (G : EventGameForm S X K D) (r : S.M)

/-- the pre-event state of `r`'s move on the history `h` whose own record before it is `rec` and
whose label is `l`, if there is one (there is at most one: the own records grow) -/
def hitRecord (rec : Record S) (l : S.Label) (h : List (Move S X)) : Option X :=
  match (h.filter fun m => decide (S.owner m.e = r))[rec.length]? with
  | none => none
  | some m => if (G.ownRecord r h).take rec.length = rec ∧ G.labelOf m = l then some m.y else none

/-- **the joint law of "r's record is `rec` and its next label `l`" and the pre-event state**,
defined from the list path law (the reference meaning) -/
noncomputable def recordJoint [Semiring K] (σ : StatePolicy S X K) (x₀ : X) (rec : Record S)
    (l : S.Label) : Meas K X :=
  (G.pathLawFrom σ x₀).expect fun h => (G.hitRecord r rec l h).elim 0 Meas.pure

/-- `r`'s own probabilities of its recorded actions under a profile -/
def ownWeight [Semiring K] (π : Profile S K) (rec : Record S) : K :=
  (rec.map fun q => (π q.1.1 q.1.2).weight q.2).prod

/-- auxiliary: a non-negative expectation of non-negative values -/
theorem expect_nonneg' [Semiring K] [PartialOrder K] [IsOrderedRing K] {α : Type}
    (d : FinDist K α) (hd : d.NonNeg) (f : α → K) (hf : ∀ a, 0 ≤ f a) : 0 ≤ d.expect f := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect]
  apply List.sum_nonneg
  intro c hc
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
  exact smul_nonneg (hd p hp) (hf p.1)

theorem recordJoint_nonneg [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.LegalAtDraws G) (x₀ : X) (rec : Record S)
    (l : S.Label) (y : X) : 0 ≤ G.recordJoint r σ x₀ rec l y := by
  have := expect_linearMap (Finsupp.lapply (R := K) y) (G.pathLawFrom σ x₀)
    fun h => (G.hitRecord r rec l h).elim (0 : Meas K X) Meas.pure
  simp only [Finsupp.lapply_apply] at this
  rw [recordJoint, this]
  apply expect_nonneg' _ (G.pathLaw_isProb hG σ hσ _ x₀).1
  intro h
  cases G.hitRecord r rec l h with
  | none => simp
  | some z =>
    simp only [Option.elim, Meas.pure]
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> simp

/-- the joint law of the record and the label at a point, as an expectation under the list path
law (computable) -/
theorem recordJoint_apply [Semiring K] [DecidableEq X] (σ : StatePolicy S X K) (x₀ : X)
    (rec : Record S) (l : S.Label) (y : X) :
    G.recordJoint r σ x₀ rec l y
      = (G.pathLawFrom σ x₀).expect fun h => if G.hitRecord r rec l h = some y then 1 else 0 := by
  have := expect_linearMap (Finsupp.lapply (R := K) y) (G.pathLawFrom σ x₀)
    fun h => (G.hitRecord r rec l h).elim (0 : Meas K X) Meas.pure
  simp only [Finsupp.lapply_apply] at this
  rw [recordJoint, this]
  congr 1
  funext h
  cases G.hitRecord r rec l h with
  | none => simp
  | some z => simp [Meas.pure, Finsupp.single_apply]

end RecordJoint

/-! ### The finite list of reachable beliefs -/

section Reachable

variable (G : EventGameForm S X K D) (r : S.M)

/-- the pairs (record before, label) of `r`'s moves along a history, after the record `acc` -/
def ownPointsAux : Record S → List (Move S X) → List (Record S × S.Label)
  | _, [] => []
  | acc, m :: t =>
    if S.owner m.e = r then (acc, G.labelOf m) :: ownPointsAux (acc ++ [(G.labelOf m, m.a)]) t
    else ownPointsAux acc t

theorem mem_ownPointsAux (h : List (Move S X)) :
    ∀ (acc : Record S) (m : Move S X), S.owner m.e = r →
      (acc ++ G.ownRecord r h, G.labelOf m) ∈ G.ownPointsAux r acc (h ++ [m]) := by
  induction h with
  | nil => intro acc m hm; simp [ownPointsAux, ownRecord, hm]
  | cons m' t ih =>
    intro acc m hm
    rw [List.cons_append, ownPointsAux, ownRecord_cons]
    split_ifs with h'
    · exact List.mem_cons_of_mem _ (by simpa using ih (acc ++ [(G.labelOf m', m'.a)]) m hm)
    · exact ih acc m hm

/-- **the pairs (record, label) of `r`'s moves on the histories from `x₀`**, each once -/
def ownPoints [Zero K] [DecidableEq K] (x₀ : X) : List (Record S × S.Label) :=
  ((G.histories (G.rank x₀) x₀).flatMap (G.ownPointsAux r [])).dedup

theorem mem_ownPoints [Zero K] [DecidableEq K] (hG : G.RankLaw) {x₀ : X} {h : List (Move S X)}
    {m : Move S X} (hh : G.IsHistory x₀ (h ++ [m])) (hm : S.owner m.e = r) :
    (G.ownRecord r h, G.labelOf m) ∈ G.ownPoints r x₀ :=
  List.mem_dedup.2 (List.mem_flatMap.2 ⟨h ++ [m],
    (G.mem_histories _ _ _).2 ⟨hh, G.isHistory_length_le hG _ _ hh⟩,
    by simpa using G.mem_ownPointsAux r h [] m hm⟩)

/-- **the finite list of reachable beliefs**: the filters at the points of `ownPoints` -/
noncomputable def reachableBeliefs [Field K] [DecidableEq K] (σ : StatePolicy S X K) (x₀ : X) :
    List (Meas K X) :=
  (G.ownPoints r x₀).map fun p => G.bayesFilter σ r x₀ p.1 p.2

/-- every filter reached from `x₀` is in the list -/
theorem bayesFilter_mem_reachable [Field K] [DecidableEq K] (hG : G.RankLaw)
    (σ : StatePolicy S X K) {x₀ : X} {h : List (Move S X)} {m : Move S X}
    (hh : G.IsHistory x₀ (h ++ [m])) (hm : S.owner m.e = r) :
    G.bayesFilter σ r x₀ (G.ownRecord r h) (G.labelOf m) ∈ G.reachableBeliefs r σ x₀ :=
  List.mem_map.2 ⟨_, G.mem_ownPoints r hG hh hm, rfl⟩

end Reachable

/-! ### Hypotheses drawn by an initial chance or ambiguity move -/

section Hypotheses

variable (G : EventGameForm S X K D) {Θ : Type}

/-- **a hypothesis `θ` drawn at `x₀`** (decision 4): every draw at `x₀` belongs to chance or to
the ambiguity agent, and every move from another state keeps `θ` -/
structure DrawsHypothesis [Zero K] (x₀ : X) (θ : X → Θ) : Prop where
  /-- the draws at `x₀` are chance or ambiguity moves -/
  first : ∀ p, (G.pre x₀).Charges p →
    S.kind (S.owner p.1) = Kind.chance ∨ S.kind (S.owner p.1) = Kind.ambiguity
  /-- moves from other states keep the hypothesis -/
  keep : ∀ m, G.IsMove m → m.src ≠ x₀ → θ m.y = θ m.src ∧ θ m.dst = θ m.y

/-- after the first move the hypothesis is constant (rank law) -/
theorem DrawsHypothesis.const [Zero K] {x₀ : X} {θ : X → Θ} (hθ : G.DrawsHypothesis x₀ θ)
    (hG : G.RankLaw) (h : List (Move S X)) :
    ∀ x, G.rank x < G.rank x₀ → G.IsHistory x h → θ (endState x h) = θ x := by
  induction h with
  | nil => intro x _ _; rfl
  | cons m t ih =>
    rintro x hx ⟨hs, hm, ht⟩
    have hne : m.src ≠ x₀ := fun he => by rw [← hs, he] at hx; exact lt_irrefl _ hx
    have hr : G.rank m.dst < G.rank x₀ := (hs ▸ hG m hm).trans hx
    rw [endState_cons, ih m.dst hr ht, (hθ.keep m hm hne).2, (hθ.keep m hm hne).1, hs]

/-- `r`'s credence over the hypothesis: the image of the filter (design principle 4) -/
noncomputable def credence [Field K] (σ : StatePolicy S X K) (r : S.M) (x₀ : X) (θ : X → Θ)
    (rec : Record S) (l : S.Label) : Meas K Θ :=
  Meas.map θ (G.bayesFilter σ r x₀ rec l)

/-- the state policy with the ambiguity agent `amb` resolved to the action `a` -/
def resolve [One K] (σ : StatePolicy S X K) (amb : S.M) (a : S.A) : StatePolicy S X K :=
  σ.update amb fun _ _ => FinDist.pure a

/-- **the credal filter**: the filters under the resolutions of the ambiguity agent, prior by
prior (glossary "Filter"; decision 4, amendment) -/
noncomputable def credal [Field K] (σ : StatePolicy S X K) (r amb : S.M) (acts : List S.A)
    (x₀ : X) (rec : Record S) (l : S.Label) : List (Meas K X) :=
  acts.map fun a => G.bayesFilter (resolve σ amb a) r x₀ rec l

end Hypotheses

end EventGameForm

/-! ### Examples over ℚ, by the kernel -/

namespace Mind

open EventGameForm

/-! #### The test of L14 at scale: a hidden coin with paths that meet again -/

namespace Ladder

inductive Mv | nature | r
  deriving DecidableEq

inductive Ev | draw | toss | look
  deriving DecidableEq

/-- the signature: `r` sees the number of tosses and of heads -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := ℕ × ℕ
  A := Unit
  kind := fun
    | .nature => .chance
    | .r => .player
  owner := fun
    | .look => .r
    | _ => .nature
  menu := fun _ _ => [()]

/-- states: the hypothesis (0: not yet drawn, 1: fair, 2: biased), the number of tosses (`n + 1`
once `r` has looked) and the number of heads -/
abbrev St (n : ℕ) : Type := Fin 3 × Fin (n + 2) × Fin (n + 2)

/-- the probability of heads under the hypothesis -/
def pH (θ : Fin 3) : ℚ := if θ = 2 then 3 / 4 else 1 / 2

/-- **the ladder**: chance draws the hypothesis (prior 1/2 each), then `n` tosses; then `r` looks
at the number of heads.  Paths meet again: `2 · 2ⁿ` histories reach `(n + 1)(n + 2)` states with
`n` tosses. -/
def ladder (n : ℕ) : EventGameForm sig (St n) ℚ where
  info := fun
    | .r, x => (x.2.1.val, x.2.2.val)
    | .nature, _ => (0, 0)
  pre x :=
    if x.1 = 0 then (if x.2 = (0, 0) then ⟨[((.draw, x), 1)]⟩ else ⟨[]⟩)
    else if x.2.1.val < n then ⟨[((.toss, x), 1)]⟩
    else if x.2.1.val = n then ⟨[((.look, x), 1)]⟩ else ⟨[]⟩
  land e x _ := match e with
    | .draw => ⟨[((1, 0, 0), 1 / 2), ((2, 0, 0), 1 / 2)]⟩
    | .toss => ⟨[((x.1, x.2.1 + 1, x.2.2 + 1), pH x.1), ((x.1, x.2.1 + 1, x.2.2), 1 - pH x.1)]⟩
    | .look => ⟨[((x.1, Fin.last (n + 1), x.2.2), 1)]⟩
  hold _ := WaitLaw.none
  wp _ _ := false
  rank x := if x.1 = 0 then n + 2 else n + 1 - x.2.1.val

/-- the only policy: every mover has one action -/
def pol (n : ℕ) : StatePolicy sig (St n) ℚ := fun _ _ => FinDist.pure ()

/-- a number as a count -/
def cnt (n k : ℕ) : Fin (n + 2) := ⟨k % (n + 2), Nat.mod_lt _ (by omega)⟩

/-- the states, successors after their predecessors, for the table evaluator -/
def states (n : ℕ) : List (St n) :=
  ((0 : Fin 3), (0 : Fin (n + 2)), (0 : Fin (n + 2))) ::
    ((List.range (n + 1)).flatMap fun k => (List.range (k + 1)).flatMap fun h =>
      [((1 : Fin 3), cnt n k, cnt n h), (2, cnt n k, cnt n h)]) ++
    ((List.range (n + 1)).flatMap fun h =>
      [((1 : Fin 3), Fin.last (n + 1), cnt n h), (2, Fin.last (n + 1), cnt n h)])

theorem pol_legal (n : ℕ) : (pol n).LegalAtDraws (ladder n) where
  onMenu e y a _ := by cases a; simp [menuAt]
  prob _ _ _ _ := FinDist.isProb_pure _

/-- the size of the test -/
abbrev N : ℕ := 20

theorem ladder_wf : (ladder N).WF := (ladder N).wfB_iff.1 (by decide +kernel)

theorem ladder_closed : (ladder N).closedB (states N) = true := by decide +kernel

/-- the label of `r`'s look after `k` heads out of `N` -/
abbrev lab (k : ℕ) : sig.Label := (.look, (N, k))

/-- **the belief at a label, by the local recursion and the table, with no history listed**:
after 7 heads in 20 tosses, the joint weight of the biased coin is
`1/2 · C(20, 7) · (3/4)⁷ · (1/4)¹³`, while `pathLawFrom` would list `2 · 2²⁰` histories -/
theorem ladder_biased :
    (ladder N).labelJoint .r (lab 7) (pol N) (0, 0, 0) (2, cnt N N, 7)
      = 1 / 2 * 77520 * (3 / 4) ^ 7 * (1 / 4) ^ 13 := by
  rw [← (ladder N).occAt_eq _ _ ladder_wf _ (pol_legal N), ← Staged.table_eq
    ((ladder N).occAtStaged_local _ _ _ (pol_legal N).onMenu _) 0 (states N) ladder_closed _
    (by decide +kernel)]
  decide +kernel

/-- the same for the fair coin: `1/2 · C(20, 7) · (1/2)²⁰` -/
theorem ladder_fair :
    (ladder N).labelJoint .r (lab 7) (pol N) (0, 0, 0) (1, cnt N N, 7)
      = 1 / 2 * 77520 * (1 / 2) ^ 20 := by
  rw [← (ladder N).occAt_eq _ _ ladder_wf _ (pol_legal N), ← Staged.table_eq
    ((ladder N).occAtStaged_local _ _ _ (pol_legal N).onMenu _) 0 (states N) ladder_closed _
    (by decide +kernel)]
  decide +kernel

example : Nat.choose 20 7 = 77520 := by decide +kernel

end Ladder

/-! #### Without recall the belief at a label depends on `r`'s own policy (question C19) -/

namespace Forgetful

inductive Ev | first | second
  deriving DecidableEq

/-- one mover, which chooses twice -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Ev
  B := ℕ
  A := Bool
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [true, false]

/-- `r` chooses left (`true`) or right at state 0, then moves again at state 1 or 2 without seeing
its first choice -/
def game : EventGameForm sig (Fin 4) ℚ where
  info _ x := if x = 0 then 0 else if x = 3 then 2 else 1
  pre x := if x = 0 then ⟨[((.first, 0), 1)]⟩ else if x = 3 then ⟨[]⟩ else ⟨[((.second, x), 1)]⟩
  land e _ a := match e with
    | .first => ⟨[(if a then 1 else 2, 1)]⟩
    | .second => ⟨[(3, 1)]⟩
  hold _ := WaitLaw.none
  wp _ _ := false
  rank x := if x = 0 then 2 else if x = 3 then 0 else 1

/-- two own policies: even, and always left -/
def even : StatePolicy sig (Fin 4) ℚ := fun _ _ => ⟨[(true, 1 / 2), (false, 1 / 2)]⟩
def left : StatePolicy sig (Fin 4) ℚ := fun _ _ => FinDist.pure true

theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

theorem even_legal : even.LegalAtDraws game :=
  ⟨fun _ _ a _ => by cases a <;> simp [menuAt], fun _ _ _ _ =>
    (by decide +kernel : (⟨[(true, 1 / 2), (false, 1 / 2)]⟩ : FinDist ℚ Bool).IsProb)⟩

theorem left_legal : left.LegalAtDraws game :=
  ⟨fun _ _ a _ => by cases a <;> simp [menuAt], fun _ _ _ _ => FinDist.isProb_pure _⟩

/-- the second label -/
abbrev l₂ : sig.Label := (.second, 1)

/-- under the even policy the belief at the second label is (1/2, 1/2) -/
theorem even_belief :
    game.labelJoint () l₂ even 0 1 = 1 / 2 ∧ game.labelJoint () l₂ even 0 2 = 1 / 2 := by
  rw [← game.occAt_eq _ _ game_wf _ even_legal, ← game.occAt_eq _ _ game_wf _ even_legal]
  decide +kernel

/-- under the policy "always left" it is (1, 0) -/
theorem left_belief : game.labelJoint () l₂ left 0 1 = 1 ∧ game.labelJoint () l₂ left 0 2 = 0 := by
  rw [← game.occAt_eq _ _ game_wf _ left_legal, ← game.occAt_eq _ _ game_wf _ left_legal]
  decide +kernel

/-- `r` has no perfect recall here -/
theorem not_perfectRecall : ¬ game.PerfectRecall 0 () := by
  intro hR
  have h := hR [⟨0, .first, 0, true, 1⟩] [⟨0, .first, 0, false, 2⟩] ⟨1, .second, 1, true, 3⟩
    ⟨2, .second, 2, true, 3⟩ ⟨rfl, by decide, rfl, by decide, trivial⟩
    ⟨rfl, by decide, rfl, by decide, trivial⟩ rfl rfl (by decide)
  simp [ownRecord, labelOf, label] at h

/-- **given the record the filter is the same under both policies** (`bayesFilter_update`): after
"left" `r` is at state 1 -/
theorem filter_record : game.bayesFilter even () 0 [((.first, 0), true)] l₂ 1 = 1 ∧
    game.bayesFilter left () 0 [((.first, 0), true)] l₂ 1 = 1 := by
  rw [bayesFilter_apply, bayesFilter_apply]
  decide +kernel

end Forgetful

/-! #### A filter over two own moves, against the joint law of the record -/

namespace TwoStep

inductive Mv | nature | r
  deriving DecidableEq

inductive Ev | draw | toss1 | look1 | toss2 | look2
  deriving DecidableEq

/-- the signature: chance has one action; `r` guesses 0 or 1 -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := ℕ
  A := Fin 2
  kind := fun
    | .nature => .chance
    | .r => .player
  owner := fun
    | .look1 => .r
    | .look2 => .r
    | _ => .nature
  menu := fun
    | .look1, _ => [0, 1]
    | .look2, _ => [0, 1]
    | _, _ => [0]

/-- states: the hypothesis (0: not drawn, 1: fair, 2: biased), the two tosses, the phase -/
abbrev St : Type := Fin 3 × Fin 2 × Fin 2 × Fin 6

def pH (θ : Fin 3) : ℚ := if θ = 2 then 3 / 4 else 1 / 2

/-- chance draws the hypothesis, tosses; `r` sees the toss and guesses; chance tosses again; `r`
sees only the second toss -/
def game : EventGameForm sig St ℚ where
  info := fun
    | .r, x => if x.2.2.2 = 2 then x.2.1.val else if x.2.2.2 = 4 then x.2.2.1.val else 2
    | .nature, _ => 0
  pre x :=
    if x.2.2.2 = 0 then (if x = (0, 0, 0, 0) then ⟨[((.draw, x), 1)]⟩ else ⟨[]⟩)
    else if x.2.2.2 = 1 then ⟨[((.toss1, x), 1)]⟩
    else if x.2.2.2 = 2 then ⟨[((.look1, x), 1)]⟩
    else if x.2.2.2 = 3 then ⟨[((.toss2, x), 1)]⟩
    else if x.2.2.2 = 4 then ⟨[((.look2, x), 1)]⟩ else ⟨[]⟩
  land e x _ := match e with
    | .draw => ⟨[((1, 0, 0, 1), 1 / 2), ((2, 0, 0, 1), 1 / 2)]⟩
    | .toss1 => ⟨[((x.1, 1, 0, 2), pH x.1), ((x.1, 0, 0, 2), 1 - pH x.1)]⟩
    | .look1 => ⟨[((x.1, x.2.1, 0, 3), 1)]⟩
    | .toss2 => ⟨[((x.1, x.2.1, 1, 4), pH x.1), ((x.1, x.2.1, 0, 4), 1 - pH x.1)]⟩
    | .look2 => ⟨[((x.1, x.2.1, x.2.2.1, 5), 1)]⟩
  hold _ := WaitLaw.none
  wp _ _ := false
  rank x := 5 - x.2.2.2.val

/-- `r`'s profile: it guesses 1 with probability 2/3 at its first move -/
def prof : Profile sig ℚ := fun
  | .look1, _ => ⟨[(0, 1 / 3), (1, 2 / 3)]⟩
  | .look2, _ => ⟨[(0, 1 / 2), (1, 1 / 2)]⟩
  | _, _ => FinDist.pure 0

/-- the record: heads seen, 1 guessed; the current label: tails seen -/
abbrev rec : Record sig := [((.look1, 1), 1)]
abbrev l₂ : sig.Label := (.look2, 0)

/-- **the filter**: 4/7 for the fair coin, 3/7 for the biased one -/
theorem filter_values :
    game.bayesFilter (game.lift prof) .r (0, 0, 0, 0) rec l₂ (1, 1, 0, 4) = 4 / 7 ∧
    game.bayesFilter (game.lift prof) .r (0, 0, 0, 0) rec l₂ (2, 1, 0, 4) = 3 / 7 := by
  rw [bayesFilter_apply, bayesFilter_apply]
  decide +kernel

/-- **the statement `fwdMass_eq_recordJoint` holds on this example**, at every state (checked by
the kernel against the list path law; an instance, not a proof) -/
theorem fwd_eq_recordJoint_here : ∀ y : St,
    ownWeight prof rec * (game.fwdList (game.lift prof) .r (0, 0, 0, 0) rec l₂).weight y
      = game.recordJoint .r (game.lift prof) (0, 0, 0, 0) rec l₂ y := by
  intro y
  rw [recordJoint_apply]
  revert y
  rw [← Enum.forall_mem]
  decide +kernel

end TwoStep

end Mind

end SafeAgents
