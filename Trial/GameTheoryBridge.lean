import Trial.CoreSketch.Views
import SafeAgents.Bridges.Mathlib
import GameTheory.Languages.FOSG
import GameTheory.Protocol.Backward

/-!
# Trial bridge into GameTheory (plan task 2.14)

A real event game form, from a start state, is compiled into a factored-observation stochastic game
of GameTheory (`GameTheory.Languages.FOSG.Game`): for real scalars, without discounting, with a set
of opened movers and a profile that is a policy and closes all others ("resolved ambiguity" is the
case in which the ambiguity agent is not opened).  The specification is Addendum 2 of
`notes/gametheory.md`.  GameTheory is pinned at its release tag `v4.36.0`.

## What is here

* The data of the compiled protocol (`GTState`, `gtActive`, `gtAvailable`, `gtTerminal`,
  `gtStepDraw`, `gtStepLand`, `gtActionLaw`, `gtStepLaw`, `gtObserve`, `gtMenu`, `gtRank`), over
  any scalars and computable.
* The compilation `EventGameForm.toExecution`, `toSignals`, `toInformation`, `toFOSG`.  Every
  proof field of GameTheory's structures is proved: `step` is a `PMF` (`gtStepLaw_isProb`),
  `progress`, and `menu_adequate`.
* **S1** `toExecution_active_subsingleton` (proved): at most one mover is active in a state.
* **S2** `toExecution_wellFoundedPlay` (proved): play is well founded, by the rank `gtRank`.
* **S3** `toFOSG_stateLaw` (**statement only**, `sorry`): the law of the state after `n` steps
  under the translated profile `toBehavioral` is the image of the framework's path law.
* The toy model of task 1.8, cast to the reals, as a game of GameTheory (`Toy.fosg`).

## Findings for the representation choices L3, L4 and L7 (plan Section 6.2)

* **L7 (laws on charged draws only) suffices.**  GameTheory asks for `step` and `progress` at
  every state that is not terminal.  The pending moves `(x, e, y)` that no draw of `G.pre x`
  produces are declared terminal (`gtTerminal`); then the clauses `pre_nonneg`, `pre_mass`,
  `menu_ok`, `land_prob` and `rank_lt` of `EventGameForm.WF`, with the closing profile being a
  policy, give every proof field.  No subtype of states and no law on uncharged arguments is
  needed.  The clauses `chance_forced` and `hold_wf` are not used.
* **L3 (one action type; the menu a function of the label) suffices.**  `Action` is `S.A` for
  every mover, and GameTheory's menu, a function of the information state, is the menu of the
  label because the information state records the event type at which the mover is asked.
* **L4 (the undiscounted pre-event kernel kept apart from the discounting) suffices**: the step
  before the draw is `G.pre`, and no law of a waiting time (`hold`) enters.

## Changes to the data of the Stage 1 sketch

The data stood in `Trial/CoreSketch/Views.lean`, uncompiled against GameTheory.  Three changed:
`gtActive` takes the set of opened movers (before: every owner but chance); `gtTerminal` also
holds at uncharged pending moves (before: at no pending move); `gtObserve` records the event
type only for an opened owner.  New: `gtActionLaw`, `gtStepLaw`, `gtMenu`, `gtRank`.

## Awkward spots (encoding overhead)

1. A policy of GameTheory is total on information states and needs a non-empty menu at each;
   a profile of the framework is total on labels, and the menu of a label may be empty.  The
   compiled menu therefore says "do not move" at an information state whose label has an empty
   menu (`gtMenu`); such an information state is not reached.
2. The state type of the compiled protocol is `GTState S X` by unfolding, not syntactically.
   Lemmas that take a history apart state its end as `(toExecution …).State`, and some `simp`
   calls on menus need a closing step by hand.
3. `FinDist.charges_of_mem_support_toPMFReal` is a general lemma; it belongs to
   `SafeAgents/Bridges/Mathlib.lean` when the bridge library is written.

## GameTheory declarations used

Modules `GameTheory.Languages.FOSG` and `GameTheory.Protocol.Backward`.  `ExecutionProtocol`
(with `Legal`, `Trace`, `Successor`, `WellFoundedPlay`, `wellFoundedPlay_of_rank`,
`FiniteMovers.of_subsingleton`), `IsLegalJoint`, `LegalOption`, `InfoSignals` (with `infoOf`),
`InformationModel` (with `Choice`, `BehavioralPolicy`, `runBehavioral`), `History`, and
`Languages.FOSG.Game`.

## Left out

Every statement about values (G7), recall (G9), synchronous rounds (G10) and beliefs (G11), the
history half of G6, and joint laws that are not products (Section 4.3 of the note).
-/

namespace SafeAgents

open GameTheory GameTheory.Protocol

namespace EventGameForm

variable {S : GameSig} {X : Type}

/-! ### The data of the compiled protocol -/

/-- protocol states: a state `x` before the draw, or a pending move `(x, e, y)` after it -/
abbrev GTState (S : GameSig) (X : Type) : Type := X ⊕ (X × S.E × X)

/-- `active`: at a pending move its owner is active if it is opened; before a draw nobody is -/
def gtActive (opened : S.M → Bool) : GTState S X → S.M → Prop
  | .inl _, _ => False
  | .inr (_, e, _), i => i = S.owner e ∧ opened i = true

section Data

variable {K : Type} (G : EventGameForm S X K)

/-- `available`: the menu of the label, as a set, for the owner -/
def gtAvailable : GTState S X → S.M → Set S.A
  | .inl _, _ => ∅
  | .inr (_, e, y), i => {a | i = S.owner e ∧ a ∈ G.menuAt e y}

/-- `terminal`: a terminal state, and a pending move that the pre-event kernel does not charge -/
def gtTerminal [Zero K] : GTState S X → Prop
  | .inl x => G.isTerminal x = true
  | .inr (x, e, y) => ¬ (G.pre x).Charges (e, y)

/-- `step` before the draw: the undiscounted pre-event kernel, landing on pending moves -/
def gtStepDraw (x : X) : FinDist K (GTState S X) :=
  (G.pre x).map fun p => .inr (x, p.1, p.2)

/-- `step` at a pending move with action `a`: the landing kernel -/
def gtStepLand (e : S.E) (y : X) (a : S.A) : FinDist K (GTState S X) :=
  (G.land e y a).map .inl

/-- the law of the owner's action at a pending move: the action that the joint action gives the
owner, or, if it gives none (the owner is not opened), the closing profile -/
def gtActionLaw [One K] (π : Profile S K) (e : S.E) (y : X) (joint : S.M → Option S.A) :
    FinDist K S.A :=
  match joint (S.owner e) with
  | some a => FinDist.pure a
  | none => π e (G.infoAt e y)

/-- the transition law of the protocol, as a weighted list -/
def gtStepLaw [One K] [Mul K] (π : Profile S K) :
    GTState S X → (S.M → Option S.A) → FinDist K (GTState S X)
  | .inl x, _ => G.gtStepDraw x
  | .inr (_, e, y), joint => (G.gtActionLaw π e y joint).bind fun a => G.gtStepLand e y a

/-- the information state of mover `i` in a protocol state: its information state in the model,
and the event type if `i` is asked to move -/
def gtObserve (opened : S.M → Bool) (i : S.M) : GTState S X → S.B × Option S.E
  | .inl x => (G.info i x, none)
  | .inr (_, e, y) => (G.info i y, if S.owner e = i ∧ opened i = true then some e else none)

/-- the rank of a protocol state: a move of the game form is two steps of the protocol -/
def gtRank : GTState S X → ℕ
  | .inl x => 2 * G.rank x + 2
  | .inr (x, _, _) => 2 * G.rank x + 1

end Data

/-- the menu of an information state: the menu of the label if the mover is asked to move and that
menu is not empty; "do not move" otherwise -/
def gtMenu (S : GameSig) : S.B × Option S.E → Set (Option S.A)
  | (b, some e) => if S.menu e b = [] then {none} else {o | ∃ a ∈ S.menu e b, o = some a}
  | (_, none) => {none}

/-! ### The compilation (real scalars) -/

/-- a point in the support of the `PMF` of a real weighted list is charged by the list -/
theorem _root_.SafeAgents.FinDist.charges_of_mem_support_toPMFReal {α : Type}
    {d : FinDist ℝ α} (h : Meas.IsProb d.toFinsupp) {a : α}
    (ha : a ∈ (d.toFinsupp.toPMFReal h).support) : d.Charges a := by
  refine FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 fun h0 => ?_)
  have h1 : d.toFinsupp.toPMFReal h a ≠ 0 := (PMF.mem_support_iff _ _).1 ha
  rw [Meas.toPMFReal_apply, h0] at h1
  simp at h1

variable (G : EventGameForm S X ℝ)

/-- **L7.** At every protocol state that is not terminal, the transition law of a joint action
that GameTheory calls legal (`IsLegalJoint`) is a probability.  The laws used are those of `WF`
(on charged draws only) and that the closing profile is a policy. -/
theorem gtStepLaw_isProb (hG : G.WF) (opened : S.M → Bool) {π : Profile S ℝ} (hπ : π.IsPolicy)
    (s : GTState S X) (joint : S.M → Option S.A)
    (h : ¬ G.gtTerminal s ∧
      IsLegalJoint (Action := fun _ : S.M => S.A) (gtActive opened s) (G.gtAvailable s) joint) :
    (G.gtStepLaw π s joint).IsProb := by
  obtain ⟨hterm, hlegal⟩ := h
  rcases s with x | ⟨x, e, y⟩
  · have ht : ¬ G.isTerminal x = true := hterm
    exact FinDist.IsProb.map ⟨hG.pre_nonneg x, (hG.pre_mass x).resolve_left ht⟩ _
  · have hch : (G.pre x).Charges (e, y) := not_not.1 hterm
    have hl := hlegal (S.owner e)
    show ((G.gtActionLaw π e y joint).bind fun a => G.gtStepLand e y a).IsProb
    unfold gtActionLaw
    cases hj : joint (S.owner e) with
    | some a =>
      rw [hj] at hl
      have ha : a ∈ G.menuAt e y := hl.2.2
      refine FinDist.IsProb.bind (FinDist.isProb_pure a) fun p hp _ => ?_
      have hpa : p = (a, 1) := by simpa [FinDist.pure] using hp
      rw [hpa]
      exact (hG.land_prob x (e, y) hch a ha).map _
    | none =>
      refine FinDist.IsProb.bind (hπ.prob e (G.infoAt e y) (hG.menu_ok x (e, y) hch).1)
        fun p hp hw => ?_
      exact (hG.land_prob x (e, y) hch p.1 (hπ.onMenu _ _ p.1 ⟨p.2, hp, hw⟩)).map _

/-- the execution protocol of a real game form from a start state, with the movers `opened` open
and all others closed by the profile `π` -/
noncomputable def toExecution (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ)
    (hπ : π.IsPolicy) (x₀ : X) : ExecutionProtocol.{0, 0, 0} S.M where
  State := GTState S X
  Action := fun _ => S.A
  init := .inl x₀
  active := gtActive opened
  available := G.gtAvailable
  terminal := G.gtTerminal
  step := fun s joint =>
    (G.gtStepLaw π s joint.1).toFinsupp.toPMFReal
      (G.gtStepLaw_isProb hG opened hπ s joint.1 joint.2).toFinsupp
  progress := by
    intro s hterm
    rcases s with x | ⟨x, e, y⟩
    · exact ⟨fun _ => none, fun i => (fun h => h.elim : ¬ gtActive opened (Sum.inl x) i)⟩
    · by_cases ho : opened (S.owner e) = true
      · have hch : (G.pre x).Charges (e, y) := not_not.1 hterm
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hG.menu_ok x (e, y) hch).1
        refine ⟨fun i => if i = S.owner e then some a else none, fun i => ?_⟩
        by_cases hi : i = S.owner e
        · subst hi
          simp only [↓reduceIte]
          exact ⟨⟨rfl, ho⟩, rfl, ha⟩
        · simp only [hi, ↓reduceIte]
          exact fun h => hi h.1
      · exact ⟨fun _ => none, fun i =>
          (fun h => ho (h.1 ▸ h.2) : ¬ gtActive opened (Sum.inr (x, e, y)) i)⟩


/-- a state in the support of a step of the protocol is charged by the weighted list -/
theorem toExecution_step_charges (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ)
    (hπ : π.IsPolicy) (x₀ : X) {s t : GTState S X} {joint : S.M → Option S.A}
    (hl : (G.toExecution hG opened π hπ x₀).Legal s joint)
    (ht : t ∈ ((G.toExecution hG opened π hπ x₀).step s ⟨joint, hl⟩).support) :
    (G.gtStepLaw π s joint).Charges t :=
  FinDist.charges_of_mem_support_toPMFReal
    (G.gtStepLaw_isProb hG opened hπ s joint hl).toFinsupp ht

/-- a pending move that a step of the protocol reaches is charged by the pre-event kernel of its
source state -/
theorem toExecution_step_inr (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ)
    (hπ : π.IsPolicy) (x₀ : X) {s : GTState S X} {x y : X} {e : S.E} {joint : S.M → Option S.A}
    (hl : (G.toExecution hG opened π hπ x₀).Legal s joint)
    (ht : (Sum.inr (x, e, y) : GTState S X) ∈
      ((G.toExecution hG opened π hπ x₀).step s ⟨joint, hl⟩).support) :
    s = Sum.inl x ∧ (G.pre x).Charges (e, y) := by
  have hc := G.toExecution_step_charges hG opened π hπ x₀ hl ht
  rcases s with x' | ⟨x', e', y'⟩
  · obtain ⟨p, hp, hpe⟩ := FinDist.charges_map_iff.1 hc
    injection hpe with hpe
    injection hpe with h1 h2
    injection h2 with h2 h3
    subst h1
    refine ⟨rfl, ?_⟩
    have : p = (e, y) := Prod.ext h2 h3
    rw [← this]; exact hp
  · exfalso
    obtain ⟨a, -, ha⟩ := FinDist.Charges.of_bind hc
    obtain ⟨z, -, hz⟩ := FinDist.charges_map_iff.1 ha
    cases hz

/-- a pending move that a history reaches is charged by the pre-event kernel of its source -/
theorem toExecution_trace_inr (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ)
    (hπ : π.IsPolicy) (x₀ : X) {s : (G.toExecution hG opened π hπ x₀).State}
    (trace : ExecutionProtocol.Trace (G.toExecution hG opened π hπ x₀) s) {x y : X} {e : S.E}
    (hs : s = Sum.inr (x, e, y)) : (G.pre x).Charges (e, y) := by
  cases trace with
  | start =>
    have hs' : (Sum.inl x₀ : GTState S X) = Sum.inr (x, e, y) := hs
    cases hs'
  | extend prior joint isLegal realized =>
    subst hs
    exact (G.toExecution_step_inr hG opened π hπ x₀ isLegal realized).2

/-- the signals of the compiled protocol: no public signal; the private signal of a mover is its
observation of the state reached, which overwrites its information state -/
noncomputable def toSignals (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ)
    (hπ : π.IsPolicy) (x₀ : X) :
    InfoSignals.{0, 0, 0, 0, 0, 0} (G.toExecution hG opened π hπ x₀) where
  PublicSignal := Unit
  PrivateSignal := fun _ => S.B × Option S.E
  initialPublic := ()
  initialPrivate := fun i => G.gtObserve opened i (.inl x₀)
  publicSignal := fun _ => ()
  privateSignal := fun i ev => G.gtObserve opened i ev.target
  InfoState := fun _ => S.B × Option S.E
  initInfo := fun _ priv _ => priv
  pushInfo := fun _ _ _ priv _ => priv

/-- the information state after a history is the observation of the state it reaches -/
theorem toSignals_infoOf (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ) (hπ : π.IsPolicy)
    (x₀ : X) (i : S.M) {s : (G.toExecution hG opened π hπ x₀).State}
    (trace : ExecutionProtocol.Trace (G.toExecution hG opened π hπ x₀) s) :
    (G.toSignals hG opened π hπ x₀).infoOf i trace = G.gtObserve opened i s := by
  cases trace <;> rfl

/-- the information model of the compiled protocol: the menu is a function of the information
state, which records the event type at which the mover is asked to move (C1) -/
noncomputable def toInformation (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ)
    (hπ : π.IsPolicy) (x₀ : X) :
    InformationModel.{0, 0, 0, 0, 0, 0} (G.toExecution hG opened π hπ x₀) where
  toInfoSignals := G.toSignals hG opened π hπ x₀
  menu := fun _ info => gtMenu S info
  menu_adequate := by
    intro i state trace choice
    rw [G.toSignals_infoOf hG opened π hπ x₀ i trace]
    rcases state with x | ⟨x, e, y⟩
    · cases choice with
      | none =>
        simp [gtObserve, gtMenu, LegalOption, toExecution, gtActive]
        exact rfl
      | some a =>
        simp [gtObserve, gtMenu, LegalOption, toExecution, gtActive]
        intro h; cases h
    · have hch := G.toExecution_trace_inr hG opened π hπ x₀ trace rfl
      by_cases ho : S.owner e = i ∧ opened i = true
      · obtain ⟨rfl, hop⟩ := ho
        have hmenu : S.menu e (G.info (S.owner e) y) ≠ [] := (hG.menu_ok x (e, y) hch).1
        cases choice with
        | none =>
          simp [gtObserve, gtMenu, LegalOption, toExecution, gtActive, hop, hmenu]
          rintro ⟨a, -, h⟩; cases h
        | some a =>
          simp [gtObserve, gtMenu, LegalOption, toExecution, gtActive, gtAvailable, hop, hmenu,
            menuAt, infoAt]
          exact ⟨fun ⟨a', ha', h⟩ => by cases h; exact ha', fun h => ⟨_, h, rfl⟩⟩
      · have hna : ¬ (i = S.owner e ∧ opened i = true) := fun h => ho ⟨h.1.symm, h.2⟩
        cases choice with
        | none =>
          simp [gtObserve, gtMenu, LegalOption, toExecution, gtActive, ho, hna]
          exact rfl
        | some a =>
          simp [gtObserve, gtMenu, LegalOption, toExecution, gtActive, ho, hna]
          intro h; cases h

/-- **the compiled game**: a factored-observation stochastic game of GameTheory -/
noncomputable def toFOSG (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ) (hπ : π.IsPolicy)
    (x₀ : X) : GameTheory.Languages.FOSG.Game.{0, 0, 0, 0, 0, 0} S.M where
  execution := G.toExecution hG opened π hπ x₀
  information := G.toInformation hG opened π hπ x₀

/-! ### Statements (no proofs) -/

/-- **S1.** In every protocol state at most one mover is active. -/
theorem toExecution_active_subsingleton (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ)
    (hπ : π.IsPolicy) (x₀ : X) (s : GTState S X) :
    {i | (G.toExecution hG opened π hπ x₀).active s i}.Subsingleton := by
  intro i hi j hj
  rcases s with x | ⟨x, e, y⟩
  · exact hi.elim
  · exact hi.1.trans hj.1.symm

instance toExecution_finiteMovers (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ)
    (hπ : π.IsPolicy) (x₀ : X) : (G.toExecution hG opened π hπ x₀).FiniteMovers :=
  ExecutionProtocol.FiniteMovers.of_subsingleton _
    (G.toExecution_active_subsingleton hG opened π hπ x₀)

/-- every realised step of the protocol lowers `gtRank` (from `RankLaw`, a clause of `WF`) -/
theorem gtRank_lt (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ) (hπ : π.IsPolicy)
    (x₀ : X)
    (source target : GTState S X)
    (h : (G.toExecution hG opened π hπ x₀).Successor target source) :
    G.gtRank target < G.gtRank source := by
  obtain ⟨joint, hl, ht⟩ := h
  have hc := G.toExecution_step_charges hG opened π hπ x₀ hl ht
  rcases source with x | ⟨x, e, y⟩
  · obtain ⟨p, -, rfl⟩ := FinDist.charges_map_iff.1 hc
    show 2 * G.rank x + 1 < 2 * G.rank x + 2
    omega
  · have hch : (G.pre x).Charges (e, y) := not_not.1 hl.1
    obtain ⟨a, ha, hb⟩ := FinDist.Charges.of_bind hc
    obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 hb
    have hmenu : a ∈ G.menuAt e y := by
      unfold gtActionLaw at ha
      have hlo := hl.2 (S.owner e)
      cases hj : joint (S.owner e) with
      | some a' =>
        rw [hj] at ha hlo
        rw [FinDist.Charges.of_pure ha]
        exact hlo.2.2
      | none =>
        rw [hj] at ha
        exact hπ.onMenu _ _ a ha
    have hlt : G.rank x' < G.rank x := hG.rank_lt ⟨x, e, y, a, x'⟩ ⟨hch, hmenu, hx'⟩
    show 2 * G.rank x' + 2 < 2 * G.rank x + 1
    omega

/-- **S2** (G8). Play of the compiled protocol is well founded. -/
theorem toExecution_wellFoundedPlay (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ)
    (hπ : π.IsPolicy) (x₀ : X) : (G.toExecution hG opened π hπ x₀).WellFoundedPlay :=
  ExecutionProtocol.wellFoundedPlay_of_rank G.gtRank (G.gtRank_lt hG opened π hπ x₀)

/-- the behavioural policy of GameTheory that a profile of the framework that is a policy induces:
at an information state with a pending event type, the profile's law on the menu; "do not move"
otherwise -/
noncomputable def toBehavioral (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ)
    (hπ : π.IsPolicy) (x₀ : X) (σ : Profile S ℝ) (hσ : σ.IsPolicy) (i : S.M) :
    (G.toInformation hG opened π hπ x₀).BehavioralPolicy i := fun info =>
  match info with
  | (_, none) => PMF.pure ⟨none, rfl⟩
  | (b, some e) =>
    if h : S.menu e b = [] then
      PMF.pure ⟨none, by
        show none ∈ gtMenu S (b, some e)
        simp only [gtMenu, h, ↓reduceIte]
        exact rfl⟩
    else
      ((σ e b).toFinsupp.toPMFReal (hσ.prob e b h).toFinsupp).bindOnSupport fun a ha =>
        PMF.pure ⟨some a, by
          show some a ∈ gtMenu S (b, some e)
          simp only [gtMenu, h, ↓reduceIte]
          exact ⟨a, hσ.onMenu e b a (FinDist.charges_of_mem_support_toPMFReal _ ha), rfl⟩⟩

/-- **S3** (the state half of G6). For a profile `σ` that is a policy and agrees with the closing
profile at the moves of the movers that are not opened, and for `n` at least twice the rank of the
start state, the law of the state after `n` steps of the compiled game is the image of the path law
of the framework under "the state at the end of the history". -/
theorem toFOSG_stateLaw (hG : G.WF) (opened : S.M → Bool) (π : Profile S ℝ) (hπ : π.IsPolicy)
    (x₀ : X) (σ : Profile S ℝ) (hσ : σ.IsPolicy)
    (hagree : ∀ e b, opened (S.owner e) = false → σ e b = π e b)
    (n : ℕ) (hn : 2 * G.rank x₀ ≤ n) (x : X) :
    (((G.toInformation hG opened π hπ x₀).runBehavioral
        (G.toBehavioral hG opened π hπ x₀ σ hσ) n).map fun h => h.state) (Sum.inl x) =
      ENNReal.ofReal (((G.pathLawFrom (G.lift σ) x₀).map (endState x₀)).toFinsupp x) := by
  sorry

end EventGameForm

/-! ### The toy model of task 1.8, compiled -/

namespace Toy

/-- the cast of the rationals into the reals, as a ring homomorphism -/
noncomputable abbrev castR : ℚ →+* ℝ := Rat.castHom ℝ

/-- the toy game form over the reals -/
noncomputable def gameR : EventGameForm sig St ℝ := game.mapK castR

/-- the toy profile over the reals -/
noncomputable def profR : Profile sig ℝ := prof.mapK castR

theorem gameR_wf : gameR.WF :=
  (EventGameForm.wf_mapK_iff game castR Rat.cast_strictMono).2 game_wf

theorem profR_isPolicy : profR.IsPolicy :=
  (Profile.isPolicy_mapK_iff castR Rat.cast_strictMono prof).2 prof_isPolicy

/-- **the toy model as a game of GameTheory**: from `s0`, with the human and the robot opened;
the ambiguity agent and chance are closed by the toy profile ("resolved ambiguity") -/
noncomputable def fosg : GameTheory.Languages.FOSG.Game Mv :=
  gameR.toFOSG gameR_wf opened profR profR_isPolicy St.s0

/-- its play is well founded -/
theorem fosg_wellFoundedPlay : fosg.execution.WellFoundedPlay :=
  gameR.toExecution_wellFoundedPlay gameR_wf opened profR profR_isPolicy St.s0

end Toy

end SafeAgents
