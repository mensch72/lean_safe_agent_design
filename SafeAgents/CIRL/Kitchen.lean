import SafeAgents.CIRL.Belief
import SafeAgents.Resp.Unfold

/-!
# The kitchen, an assistance game with four movers (plan task 2.4)

The specification is `notes/assistance-games.md`, Section 6.4, with the answers of ruling 86
(Section 10 there).  Labels `tea` and `coffee`; the human `h` hints, the bystander `y` passes or
blocks, the robot `r` (the AI player) may ask and then fetches; chance makes the first move.
Everyone sees the world state, nobody sees the label.  Scalars `ℚ`, the finite family of laws.

**`many n`**: the start state of `n` rounds of a hint of `h` and a move of `y`, then `r`'s query,
a last hint of `h`, and `r`'s fetch.  The world state records the phase, the rounds left, the
numbers of tea and coffee hints (not their order), whether `r` asked, the last hint after an
`ask`, and the fetched item; draws keep the state.

* **For every `n`, by hand**: `rankLaw`, `wf`, `drawKeeps`; the legality of the behaviour and of
  both rules (`cond_onMenu`, `σ_onMenu`, `tiltRule_onMenu`, `plainRule_onMenu`); the four
  statements of Section 5.2 (`cond_onMenu`, `reward_eq_zero`, `lik_eq`, `invM_step`); route A
  and route M agree at the start (`routeA_start`); every value is its table (`closed_eq`,
  `mem_eq`, `belief_eq`, `label_eq`, `routeA_eq_tab`).
* **By the kernel, for one round**: the numbers of Section 3.3 (`example_numbers`); the values of
  both rules for C0, C1a and C1b on the belief form and on the label route, route A and the
  closed model (`values_tilt`, `values_plain`, `values_routeA`, `values_closed`); instances of the
  reduction at every reachable state (`reduction_C1a_tilt`, `reduction_C1a_plain`,
  `reduction_C1b_tilt`); the counts (`counts_one`); the clamp of route A never acts
  (`clamp_inactive`); `plainRule` reads the posterior (`postOf_eq`); C1b is tilted along its
  reachable states (`jointFilter_tilted_reach`) but is not `IsTilted` and does not respect
  meanings (`jointFilter_not_isTilted`, `jointFilter_not_respectsMeaning`; rule 37).

Deviations from Section 6.4: the first move of chance (`root`, one action) is part of the world
and draws no label; the label's law is the prior, as the mean of `atBelief` (`value_atPrior`).
The world state records the last hint after an `ask` (`fin`), so that `plainRule` reads the
posterior from it.  Statement 3 of Section 5.2 is stated as "the same under each label": the
bystander's likelihood is 1/2, not 1.  The checks for `n = 4` and `n = 8` are not part of the
build (time and memory; the note, Section 4.4).
-/

namespace SafeAgents
namespace CIRL
namespace Kitchen

open EventGameForm

/-! ### The model -/

/-- the labels: the item the human wants

The result is the type of the two labels. -/
inductive Item
  /-- the human wants tea -/
  | tea
  /-- the human wants coffee -/
  | coffee
  deriving DecidableEq, Repr

/-- the movers: chance, the human, the robot, the bystander

The result is the type of the four movers. -/
inductive Who
  /-- chance, which makes the first move -/
  | chance
  /-- the human, the principal, who hints -/
  | h
  /-- the robot, the AI player, which may ask and then fetches -/
  | r
  /-- the bystander, who passes or blocks -/
  | y
  deriving DecidableEq, Repr

/-- the event types

The result is the type of the five event types. -/
inductive Ev
  /-- the first move, of chance -/
  | root
  /-- a hint of the human -/
  | hint
  /-- the move of the bystander -/
  | bys
  /-- the robot's query: ask or skip -/
  | query
  /-- the robot's fetch -/
  | fetch
  deriving DecidableEq, Repr

/-- one action type for all movers

The result is the type of the nine actions. -/
inductive Act
  /-- chance's only action at the root -/
  | go
  /-- the hint "tea" -/
  | hintT
  /-- the hint "coffee" -/
  | hintC
  /-- the robot asks for a last hint -/
  | ask
  /-- the robot does not ask -/
  | skip
  /-- the bystander lets the round pass -/
  | pass
  /-- the bystander blocks (a wait for a clock of rate 1) -/
  | block
  /-- the robot fetches tea -/
  | tea
  /-- the robot fetches coffee -/
  | coffee
  deriving DecidableEq, Repr

/-- the phases of the world

The result is the type of the seven phases. -/
inductive Phase
  /-- before chance's first move -/
  | root
  /-- before a hint of a round -/
  | hint
  /-- before the bystander's move of a round -/
  | bys
  /-- before the robot's query -/
  | query
  /-- before the last hint -/
  | last
  /-- before the robot's fetch -/
  | fetch
  /-- the end: a terminal state -/
  | done
  deriving DecidableEq, Repr

/-- the world state: the phase, the rounds left, the numbers of tea and coffee hints, whether
the robot asked, the last hint after an `ask`, and the fetched item

The result is the type of world states; `St.mk` makes one from its seven fields. -/
structure St where
  /-- the phase: which event comes next -/
  phase : Phase
  /-- the rounds of a hint and a bystander's move that are left -/
  left : ℕ
  /-- the number of tea hints so far -/
  nT : ℕ
  /-- the number of coffee hints so far -/
  nC : ℕ
  /-- whether the robot asked -/
  asked : Bool
  /-- the last hint after an `ask` (`none` before it, or without an `ask`) -/
  fin : Option Item
  /-- the item fetched (`none` before the fetch) -/
  got : Option Item
  deriving DecidableEq, Repr

/-- the owner of each event type: chance the root, the human the hints, the bystander its move,
the robot the query and the fetch

The result is the function from event types to movers. -/
def owner : Ev → Who
  | .root => .chance
  | .hint => .h
  | .bys => .y
  | .query => .r
  | .fetch => .r

/-- the menus: a function of the event type

The result is the function from event types to lists of actions. -/
def menu : Ev → List Act
  | .root => [.go]
  | .hint => [.hintT, .hintC]
  | .bys => [.pass, .block]
  | .query => [.ask, .skip]
  | .fetch => [.tea, .coffee]

/-- the signature; the information state of every mover is the world state.  Movers `Who` (chance a
chance mover, everyone else a player), event types `Ev`, information states `St`, actions
`Act`, owners `owner` and menus `menu`.

The result is a signature (`GameSig`). -/
@[reducible] def sig : GameSig where
  M := Who
  E := Ev
  B := St
  A := Act
  kind := fun
    | .chance => .chance
    | _ => .player
  owner := owner
  menu := fun e _ => menu e

/-- the event of a phase (`none` at the end; the last hint is again a `hint`)

The result is the function from phases to optional event types. -/
def evOf : Phase → Option Ev
  | .root => some .root
  | .hint => some .hint
  | .bys => some .bys
  | .query => some .query
  | .last => some .hint
  | .fetch => some .fetch
  | .done => none

/-- the item an action names (a hint or a fetch)

The result is the function from actions to optional items. -/
def itemOf : Act → Option Item
  | .hintT => some .tea
  | .hintC => some .coffee
  | .tea => some .tea
  | .coffee => some .coffee
  | _ => none

/-- one more hint of the item given among the counts (`none` adds nothing)

* `x`: the world state

The result is the function from optional items to world states: `x` with `nT` or `nC` raised
by 1. -/
def addHint (x : St) : Option Item → St
  | some .tea => { x with nT := x.nT + 1 }
  | some .coffee => { x with nC := x.nC + 1 }
  | none => x

/-- the landing state of the action `a` from `x`

* `x`: the world state, read for its phase
* `a`: the action taken

The result is the next world state. -/
def next (x : St) (a : Act) : St :=
  match x.phase with
  | .root => { x with phase := .hint }
  | .hint => { addHint x (itemOf a) with phase := .bys }
  | .bys => if x.left ≤ 1 then { x with phase := .query, left := 0 }
      else { x with phase := .hint, left := x.left - 1 }
  | .query => { x with phase := .last, asked := decide (a = .ask) }
  | .last => if x.asked then { x with phase := .fetch, fin := itemOf a }
      else { addHint x (itemOf a) with phase := .fetch }
  | .fetch => { x with phase := .done, got := itemOf a }
  | .done => x

/-- the law of the wait of an action: a block waits for a clock of rate 1, an ask for a mixture of
no wait and a clock of rate 2, everything else does not wait

The result is the function from actions to finite laws of waits (`WaitLaw ℚ`). -/
def waitOf : Act → WaitLaw ℚ
  | .block => FinDist.pure [.clock 1]
  | .ask => WaitLaw.mix ⟨[(false, 1 / 2), (true, 1 / 2)]⟩ fun b =>
      if b then FinDist.pure [.clock 2] else WaitLaw.none
  | _ => WaitLaw.none

/-- the rank: the number of moves left, with room for the rounds

* `x`: the world state

The result is a natural number that every move lowers (`rankLaw`). -/
def rank (x : St) : ℕ :=
  match x.phase with
  | .root => 2 * x.left + 6
  | .hint => 2 * x.left + 5
  | .bys => 2 * x.left + 4
  | .query => 3
  | .last => 2
  | .fetch => 1
  | .done => 0

/-- **the world**: the draw of the phase's event keeps the state, the landing is `next`.  Every
mover sees the world state; the wait of a move is `waitOf` of its action; every move is a
waypoint.

The result is an event game form over `sig`, the states `St`, the scalars `ℚ` and the finite laws
of waits. -/
def G : EventGameForm sig St ℚ where
  info := fun _ x => x
  pre := fun x => match evOf x.phase with
    | some e => FinDist.pure (e, x)
    | none => FinDist.zero
  land := fun _ x a => FinDist.pure (next x a)
  hold := fun m => waitOf m.a
  wp := fun _ _ => true
  rank := rank

/-- the start state of `n` rounds

* `n`: the number of rounds of a hint and a bystander's move before the query

The result is the world state in the phase `root` with no hint counted. -/
def many (n : ℕ) : St := ⟨.root, n, 0, 0, false, none, none⟩

/-! ### The world: rank law and well-formedness, for every `n` (by hand) -/

/-- an action charged by a listed law is among the listed points

* `α`: the points
* `d`: the weighted list
* `a`: the charged point
* `l`: the list of points
* `h`: `d` charges `a`
* `hl`: every point of an entry of `d` is in `l`

The result is `a ∈ l`. -/
theorem charges_mem_of {α : Type} {d : FinDist ℚ α} {a : α} {l : List α} (h : d.Charges a)
    (hl : ∀ b ∈ d.entries.map Prod.fst, b ∈ l) : a ∈ l := by
  obtain ⟨w, hw, -⟩ := h
  exact hl a (List.mem_map.2 ⟨(a, w), hw, rfl⟩)

/-- a hint does not change the rounds left

* `x`: the world state
* `o`: the optional item of the hint

The result is `(addHint x o).left = x.left`. -/
theorem addHint_left (x : St) (o : Option Item) : (addHint x o).left = x.left := by
  rcases o with _ | _ | _ <;> rfl

/-- a move lowers the rank, at a phase with an event

* `x`: the world state
* `a`: the action taken
* `h`: the phase of `x` has an event

The result is `rank (next x a) < rank x`. -/
theorem rank_next (x : St) (a : Act) (h : evOf x.phase ≠ none) : rank (next x a) < rank x := by
  obtain ⟨ph, l, nT, nC, as, fi, go⟩ := x
  cases ph <;> simp only [evOf, ne_eq, not_true_eq_false] at h <;> simp only [next]
  all_goals (try split_ifs) <;> simp only [rank, addHint_left] <;> omega

/-- the draws: the event of the phase, at the state itself

* `x`: the source state
* `p`: the drawn pair of an event type and a pre-event state
* `h`: the pre-event kernel at `x` charges `p`

The result is that the pre-event state is `x` and the event type is that of the phase of `x`. -/
theorem pre_charges {x : St} {p : Ev × St} (h : (G.pre x).Charges p) :
    p.2 = x ∧ evOf x.phase = some p.1 := by
  simp only [G] at h
  split at h
  · next e he => obtain rfl := FinDist.Charges.of_pure h; exact ⟨rfl, he⟩
  · obtain ⟨w, hw, -⟩ := h; exact absurd hw List.not_mem_nil

/-- the draws of the kitchen keep the state

The result is `DrawKeeps G`. -/
theorem drawKeeps : DrawKeeps G := fun _ _ hp => (pre_charges hp).1

/-- the landing is `next`

* `e`: the event type
* `y`: the pre-event state
* `x'`: the landing state
* `a`: the action
* `h`: the landing kernel charges `x'`

The result is `x' = next y a`. -/
theorem land_charges {e : Ev} {y x' : St} {a : Act} (h : (G.land e y a).Charges x') :
    x' = next y a :=
  FinDist.Charges.of_pure h

/-- the kitchen obeys the rank law: every move lowers the rank

The result is `G.RankLaw`. -/
theorem rankLaw : G.RankLaw := by
  rintro m ⟨hp, -, hl⟩
  obtain ⟨hy, he⟩ := pre_charges hp
  change rank m.dst < rank m.src
  rw [land_charges hl, show m.y = m.src from hy]
  exact rank_next _ _ (by rw [he]; exact Option.some_ne_none _)

/-- the event types, listed

The result is the list of the five event types. -/
def evs : List Ev := [.root, .hint, .bys, .query, .fetch]

/-- every event type is listed

* `e`: the event type

The result is `e ∈ evs`. -/
theorem mem_evs (e : Ev) : e ∈ evs := by cases e <;> decide

/-- the wait of every action of a menu is well formed

* `e`: the event type
* `a`: the action
* `ha`: `a` is in the menu of `e`

The result is `(waitOf a).WF`, by the kernel. -/
theorem waitOf_wf {e : Ev} {a : Act} (ha : a ∈ menu e) : (waitOf a).WF :=
  (WaitLaw.wfB_iff _).1 ((show ∀ e ∈ evs, ∀ a ∈ menu e, (waitOf a).wfB = true by decide +kernel)
    e (mem_evs e) a ha)

/-- **the world is well formed**, for every start state

The result is `G.WF`. -/
theorem wf : G.WF where
  pre_nonneg x := by
    simp only [G]; split
    · exact (FinDist.isProb_pure _).1
    · intro p hp; exact absurd hp List.not_mem_nil
  pre_mass x := by
    simp only [G, EventGameForm.isTerminal]; split
    · exact Or.inr (FinDist.mass_pure _)
    · exact Or.inl rfl
  menu_ok _ p _ :=
    (show ∀ e ∈ evs, menu e ≠ [] ∧ (menu e).Nodup by decide) p.1 (mem_evs p.1)
  chance_forced _ p _ :=
    (show ∀ e ∈ evs, sig.kind (owner e) = Kind.chance → (menu e).length = 1 by decide) p.1
      (mem_evs p.1)
  land_prob _ _ _ _ _ := FinDist.isProb_pure _
  rank_lt := rankLaw
  hold_wf _ hm := waitOf_wf hm.2.1

/-! ### Goals, behaviour, the prior -/

/-- the rates of the human's own discount: 1 for tea, 9 for coffee

The result is the function from items to rates in `ℚ`. -/
def rate : Item → ℚ
  | .tea => 1
  | .coffee => 9

/-- the meaning of `θ`: reward 1 at the fetch of `θ`, factor 1, final value 0, exponential
discount at the rate of `θ` (no fixed durations occur, so the factor function is not read)

* `θ`: the label, the item the human wants

The result is a utility meaning on the kitchen. -/
def meaning (θ : Item) : UtilMeaning sig St ℚ (WaitLaw ℚ) where
  reward m := if m.e = .fetch ∧ itemOf m.a = some θ then 1 else 0
  factor _ := 1
  final _ := 0
  disc := WaitLaw.discount (rate θ) fun _ => 1

/-- the utility goals of the human: every item is a goal, with the meaning `meaning`

The result is a utility family over the labels `Item`. -/
def goals : UtilFamily sig St ℚ (WaitLaw ℚ) Item := UtilFamily.ofMeanings (fun _ => True) meaning

/-- the discount of every meaning is exponential at the rate of its item

* `θ`: the label

The result is `ExpAt (meaning θ) (rate θ) (fun _ => 1)`, by `rfl`. -/
theorem meaning_expAt (θ : Item) : ExpAt (meaning θ) (rate θ) fun _ => 1 := rfl

/-- the hint of an item

The result is the function from items to the hint actions. -/
def hintAct : Item → Act
  | .tea => .hintT
  | .coffee => .hintC

/-- the human's hint given `θ`: it names `θ` with probability 3/4; after an `ask`, the last hint
names `θ`

* `θ`: the label
* `x`: the world state, read for whether the robot asked

The result is a weighted list of hint actions. -/
def hintLaw (θ : Item) (x : St) : FinDist ℚ Act :=
  if x.asked then FinDist.pure (hintAct θ)
  else match θ with
    | .tea => ⟨[(.hintT, 3 / 4), (.hintC, 1 / 4)]⟩
    | .coffee => ⟨[(.hintT, 1 / 4), (.hintC, 3 / 4)]⟩

/-- the bystander passes or blocks, each with probability 1/2

The result is a weighted list of actions. -/
def yLaw : FinDist ℚ Act := ⟨[(.pass, 1 / 2), (.block, 1 / 2)]⟩

/-- the believed behaviour given `θ` (of `h` and `y`), as a joint policy of the believed players

* `θ`: the label

The result is a joint policy (`InfoPolicy`): `hintLaw θ` at a hint, `yLaw` at the bystander's
move, the zero list elsewhere. -/
def cond (θ : Item) : InfoPolicy sig ℚ := fun e t =>
  match e, t (owner e) with
  | .hint, some x => hintLaw θ x
  | .bys, some _ => yLaw
  | _, _ => FinDist.zero

/-- the robot is the modeller's own mover

The result is the indicator of the robot. -/
def own : Who → Bool := fun i => decide (i = .r)

/-- the prior: tea and coffee, each with probability 1/2

The result is a weighted list on the items. -/
def prior : FinDist ℚ Item := ⟨[(.tea, 1 / 2), (.coffee, 1 / 2)]⟩

/-- the assistance game: the principal `h` and the prior

The result is an `Assist` of the kitchen. -/
def A : Assist sig ℚ Item := ⟨.h, prior⟩

/-! ### The two rules (candidates, ruling 54) -/

/-- the decision on a belief: ask if the largest weight is below 2/3; fetch the label of the
largest weight, tea on ties

* `b`: the belief about the label

The result is the function from event types to weighted lists of actions (the zero list at the
events that are not the robot's). -/
def decideOn (b : FinDist ℚ Item) : Ev → FinDist ℚ Act
  | .query => if max (b.weight .tea) (b.weight .coffee) < 2 / 3 then FinDist.pure .ask
      else FinDist.pure .skip
  | .fetch => if b.weight .coffee ≤ b.weight .tea then FinDist.pure .tea
      else FinDist.pure .coffee
  | _ => FinDist.zero

/-- the posterior from the world state: the point mass at the last hint after an `ask`, else the
normalised likelihood of the counted hints (the prior is uniform),
`(3/4)^{nT} (1/4)^{nC}` for tea and `(1/4)^{nT} (3/4)^{nC}` for coffee, normalised

* `x`: the world state

The result is a belief on the items. -/
def postOf (x : St) : FinDist ℚ Item :=
  match x.fin with
  | some .tea => ⟨[(.tea, 1), (.coffee, 0)]⟩
  | some .coffee => ⟨[(.tea, 0), (.coffee, 1)]⟩
  | none => Mind.normalise ⟨[(.tea, (3 / 4) ^ x.nT * (1 / 4) ^ x.nC),
      (.coffee, (1 / 4) ^ x.nT * (3 / 4) ^ x.nC)]⟩

/-- **`tiltRule`**: the decision on the belief it is given (the tilted belief of the carrier)

* `b`: the belief given to the rule
* `e`: the event type

The rule also takes an information state, unnamed and not read.

The result is `decideOn b e`. -/
def tiltRule (b : FinDist ℚ Item) (e : Ev) (_ : St) : FinDist ℚ Act := decideOn b e

/-- **`plainRule`**: the decision on the posterior, which in this model is a function of the world
state; it does not read the belief it is given, its first argument, which is unnamed.

As the first argument is unnamed, none of the three has a name in the type: they are the belief
given to the rule (not read), the event type `e` and the information state `x`, here the world
state.

The result is `decideOn (postOf x) e`. -/
def plainRule (_ : FinDist ℚ Item) (e : Ev) (x : St) : FinDist ℚ Act := decideOn (postOf x) e

/-- the robot's profile of `plainRule`, and chance's

The result is a profile: `go` at the root, `decideOn (postOf x) e` elsewhere. -/
def plainProfile : Profile sig ℚ := fun e x =>
  match e with
  | .root => FinDist.pure .go
  | _ => decideOn (postOf x) e

/-- the record of the kitchen: the robot is the own mover, the human `h` is the relevant human at
every state, with the goals `goals`, the believed behaviour `cond θ` while `h` aims at `θ`, the
joint policy `cond tea`, and the weight 1

The result is a record (`HumanModel`). -/
def H : HumanModel sig (UtilFamily sig St ℚ (WaitLaw ℚ) Item) Item St ℚ where
  own := own
  relevant := fun _ => [.h]
  goals := fun _ => goals
  cond := fun _ => cond
  joint := cond .tea
  weight := fun _ => 1

/-- the behaviour given `θ` with the robot's `plainRule`: the closed model of the record

* `θ`: the label

The result is the state policy `A.closed H G plainProfile θ`. -/
def σ (θ : Item) : StatePolicy sig St ℚ := A.closed H G plainProfile θ

/-- a rule on beliefs as a rule on the memories of a filter

* `Mem`: the memories
* `F`: the filter, read for the meaning of a memory
* `R`: the rule on beliefs

The result is the rule `μ ↦ R (F.bel μ)` on the memories. -/
def onMem {Mem : Type} (F : Mind.Filter (Move sig St) Mem ℚ Item)
    (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act) : Mem → Ev → St → FinDist ℚ Act :=
  fun μ e x => R (F.bel μ) e x

/-! ### Legality, for every `n` (by hand) -/

/-- **L3, statement 1: the human's and the bystander's behaviour is legal**

* `θ`: the label
* `e`: the event type
* `t`: the tuple of information states of the movers
* `a`: the action
* `h`: `cond θ e t` charges `a`

The result is `a ∈ menu e`. -/
theorem cond_onMenu (θ : Item) (e : Ev) (t : Who → Option St) (a : Act)
    (h : (cond θ e t).Charges a) : a ∈ menu e := by
  unfold cond at h
  split at h
  · unfold hintLaw at h
    split_ifs at h
    · exact charges_mem_of h (by cases θ <;> decide)
    · cases θ <;> exact charges_mem_of h (by decide)
  · exact charges_mem_of h (by decide)
  · exact charges_mem_of h (by intro b hb; exact absurd hb List.not_mem_nil)

/-- the decision charges only menu actions

* `b`: the belief
* `e`: the event type
* `a`: the action
* `h`: `decideOn b e` charges `a`

The result is `a ∈ menu e`. -/
theorem decideOn_onMenu (b : FinDist ℚ Item) (e : Ev) (a : Act) (h : (decideOn b e).Charges a) :
    a ∈ menu e := by
  cases e <;> simp only [decideOn] at h <;> (try split_ifs at h) <;>
    exact charges_mem_of h (by decide)

/-- the profile charges only menu actions

* `e`: the event type
* `x`: the information state
* `a`: the action
* `h`: `plainProfile e x` charges `a`

The result is `a ∈ menu e`. -/
theorem plainProfile_onMenu (e : Ev) (x : St) (a : Act) (h : (plainProfile e x).Charges a) :
    a ∈ menu e := by
  cases e
  · exact charges_mem_of (d := FinDist.pure .go) (by simpa only [plainProfile] using h)
      (by decide)
  all_goals exact decideOn_onMenu (postOf x) _ a h

/-- the behaviour given each label charges only menu actions

* `θ`: the label

The result is `(σ θ).OnMenu G`. -/
theorem σ_onMenu (θ : Item) : (σ θ).OnMenu G := by
  intro e y a h
  change a ∈ menu e
  simp only [σ, Assist.closed, HumanModel.aimed, EventGameForm.closeWith,
    EventGameForm.liftInfo] at h
  split_ifs at h
  · exact cond_onMenu θ e _ a h
  · exact plainProfile_onMenu e _ a h

/-- `tiltRule` charges only menu actions

* `μ`: the belief
* `e`: the event type
* `b`: the information state
* `a`: the action

The result is the implication: if `tiltRule μ e b` charges `a`, then `a ∈ sig.menu e b`. -/
theorem tiltRule_onMenu : ∀ μ e b a, (tiltRule μ e b).Charges a → a ∈ sig.menu e b :=
  fun μ e _ a h => decideOn_onMenu μ e a h

/-- `plainRule` charges only menu actions

* `μ`: the belief
* `e`: the event type
* `b`: the information state
* `a`: the action

The result is the implication: if `plainRule μ e b` charges `a`, then `a ∈ sig.menu e b`. -/
theorem plainRule_onMenu : ∀ μ e b a, (plainRule μ e b).Charges a → a ∈ sig.menu e b :=
  fun _ e b a h => decideOn_onMenu (postOf b) e a h

/-- **L3, statement 2: the reward of every move other than the robot's fetch is 0**

* `θ`: the label
* `m`: the move
* `h`: `m` is not a fetch

The result is `(meaning θ).reward m = 0`. -/
theorem reward_eq_zero (θ : Item) (m : Move sig St) (h : m.e ≠ .fetch) :
    (meaning θ).reward m = 0 := by
  simp [meaning, h]

/-- **L3, statement 3: the likelihood of every move of the robot and of the bystander is the same
under each label** (1 for the robot's, 1/2 for the bystander's; not 1, as Section 5.2 says)

* `m`: the move
* `h`: the owner of `m` is the robot or the bystander
* `θ`, `θ'`: two labels

The result is `lik own σ m θ = lik own σ m θ'`. -/
theorem lik_eq (m : Move sig St) (h : owner m.e = .r ∨ owner m.e = .y) (θ θ' : Item) :
    lik own σ m θ = lik own σ m θ' := by
  obtain ⟨x, e, y, a, x'⟩ := m
  cases e <;> simp only [owner, reduceCtorEq, or_self] at h <;>
    simp [lik, own, owner, σ, Assist.closed, HumanModel.aimed, EventGameForm.closeWith,
      EventGameForm.liftInfo, EventGameForm.infoTuple, believed, H, cond]

/-! ### The carriers -/

/-- C0: the history as the memory, from the prior

The result is `histFilter G goals own σ prior`. -/
def F0 : Mind.Filter (Move sig St) (List (Move sig St)) ℚ Item := histFilter G goals own σ prior
/-- C1a: the tilted belief as the memory

The result is `tiltFilter G goals own σ`. -/
def F1a : Mind.Filter (Move sig St) (FinDist ℚ Item) ℚ Item := tiltFilter G goals own σ
/-- C1b: the joint belief on the world and the label as the memory

The result is `jointFilter G goals own σ`. -/
def F1b : Mind.Filter (Move sig St) (FinDist ℚ (St × Item)) ℚ Item := jointFilter G goals own σ
/-- the posterior as the memory

The result is `postFilter own σ`. -/
def Fp : Mind.Filter (Move sig St) (FinDist ℚ Item) ℚ Item := postFilter own σ

/-- the start state of the belief form of C0

* `n`: the number of rounds

The result is `(many n, ([], many n))`: the empty history, the source `many n`. -/
def z0 (n : ℕ) : St × (List (Move sig St) × St) := (many n, ([], many n))
/-- the start state of the belief form of C1a

* `n`: the number of rounds

The result is `(many n, (prior, many n))`. -/
def z1a (n : ℕ) : St × (FinDist ℚ Item × St) := (many n, (prior, many n))
/-- the start state of the belief form of C1b

* `n`: the number of rounds

The result is the start with the joint belief `prior` on `(many n, θ)`. -/
def z1b (n : ℕ) : St × (FinDist ℚ (St × Item) × St) :=
  (many n, (prior.map fun θ => (many n, θ), many n))

/-! ### The tables that the kernel evaluates -/

/-- a key for the trie of the listing: the phase and the counts

* `x`: the world state

The result is the number `phase + 8 (nT + 16 nC)`. -/
def code (x : St) : ℕ :=
  (match x.phase with
    | .root => 0 | .hint => 1 | .bys => 2 | .query => 3 | .last => 4 | .fetch => 5 | .done => 6)
  + 8 * (x.nT + 16 * x.nC)

/-- the table of a linear metric at a start state, over its reachable states listed with a key

* `S`: the signature
* `Y`: the states
* `D`: the laws of waiting times
* `[DecidableEq Y]`: states are compared, for the table
* `G'`: the event game form
* `w`: the weight of each move
* `σ'`: the state policy
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `key`: the key of each state, for the trie
* `d`: the number of bits of the key read
* `y₀`: the start state

The result is the value at `y₀` read by `tableValueT`, a rational number (it is
`G'.linValue w σ' cm κ cont y₀` by `linValue_eq_tableT`). -/
def linTab {S : GameSig} {Y D : Type} [DecidableEq Y] (G' : EventGameForm S Y ℚ D)
    (w : Move S Y → ℚ) (σ' : StatePolicy S Y ℚ) (cm κ : Move S Y → ℚ) (cont : Y → ℚ)
    (key : Y → ℕ) (d : ℕ) (y₀ : Y) : ℚ :=
  tableValueT (Staged.linear G' σ' (fun m => w m • cm m) (fun m => w m * κ m) cont).step 0 key d
    (G'.reachableStates y₀ key d) y₀

/-- the table of the value of the belief form

* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared, for the table
* `F`: the filter
* `R`: the robot's rule on beliefs
* `z`: the state of the belief form

The result is the value of `z`, a rational number (`belief_eq`). -/
def beliefTab {Mem : Type} [DecidableEq Mem] (F : Mind.Filter (Move sig St) Mem ℚ Item)
    (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act) (z : St × (Mem × St)) : ℚ :=
  linTab (beliefForm G F) (fun _ => 1) (beliefPolicy G own F σ (onMem F R))
    (fun m => tiltReward G goals own σ (Mind.normalise (F.bel m.src.2.1)) m.forget)
    (fun m => tiltFactor G goals own σ (Mind.normalise (F.bel m.src.2.1)) m.forget)
    (fun z => tiltFinal goals (Mind.normalise (F.bel z.2.1)) z.1) (fun z => code z.1) 10 z

/-- the table of the value of a label on the belief form

* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `F`: the filter
* `R`: the robot's rule on beliefs
* `θ`: the label
* `z`: the state of the belief form

The result is the value of `z` for `θ`, a rational number (`mem_eq`). -/
def memTab {Mem : Type} [DecidableEq Mem] (F : Mind.Filter (Move sig St) Mem ℚ Item)
    (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act) (θ : Item) (z : St × (Mem × St)) : ℚ :=
  let u := (goals.meaning θ).pull (Mem := Mem × St)
  linTab (beliefForm G F) ((beliefForm G F).weight u.disc) (memPolicy G own σ (onMem F R) θ)
    u.reward u.factor u.final (fun z => code z.1) 10 z

/-- the table of the label route on the belief form

* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `F`: the filter
* `R`: the robot's rule on beliefs
* `θ`: the label
* `z`: the state of the belief form

The result is the value of `(z, θ)` on the belief form with the label, a rational number
(`label_eq`). -/
def labelTab {Mem : Type} [DecidableEq Mem] (F : Mind.Filter (Move sig St) Mem ℚ Item)
    (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act) (θ : Item) (z : St × (Mem × St)) : ℚ :=
  let G' := withLabel (beliefForm G F) Item
  let 𝒰' : UtilFamily sig ((St × (Mem × St)) × Item) ℚ (WaitLaw ℚ) Item := goals.pull.pull
  linTab G' (fun m => (𝒰'.meaning m.src.2).disc (G'.hold m))
    (byLabel (memPolicy G own σ (onMem F R))) (fun m => (𝒰'.meaning m.src.2).reward m)
    (fun m => (𝒰'.meaning m.src.2).factor m) (fun z => (𝒰'.meaning z.2).final z)
    (fun z => code z.1.1) 10 (z, θ)

/-- the list of beliefs that the robot writes on route A: the memories of route M (C1a) after the
robot's moves, with the prior, without repetitions

* `n`: the number of rounds

The result is a list of beliefs on the items. -/
def mems (n : ℕ) : List (FinDist ℚ Item) :=
  (prior :: ((beliefForm G F1a).reachableStates (z1a n) (fun z => code z.1) 10).filterMap fun z =>
    if z.1.phase = .last ∨ z.1.phase = .done then some z.2.1 else none).dedup

/-- the form of route A for `n` rounds

* `n`: the number of rounds

The result is the form whose robot actions write a belief of `mems n` and whose other moves
update it by `otherTilt`. -/
def formA (n : ℕ) : EventGameForm (sig.withMemoryFor own (FinDist ℚ Item) (mems n) prior)
    (St × FinDist ℚ Item) ℚ (WaitLaw ℚ) :=
  G.writeMem own (mems n) prior (otherTilt G goals own σ)

/-- the policy of route A for the label `θ`

* `n`: the number of rounds
* `R`: the robot's rule on beliefs
* `θ`: the label

The result is a state policy of `formA n`. -/
def polA (n : ℕ) (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act) (θ : Item) :
    StatePolicy (sig.withMemoryFor own (FinDist ℚ Item) (mems n) prior) (St × FinDist ℚ Item) ℚ :=
  (tiltMemRule G goals own σ (fun _ x a => next x a) (mems n) prior R).policy own (mems n) prior
    (σ θ)

/-- the table of the value of a label on route A

* `n`: the number of rounds
* `R`: the robot's rule on beliefs
* `θ`: the label

The result is the value at the start `(many n, prior)`, a rational number (`routeA_eq_tab`). -/
def routeATab (n : ℕ) (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act) (θ : Item) : ℚ :=
  let u := UtilMeaning.pullMem (who := own) (mems := mems n) (μ₀ := prior) (goals.meaning θ)
  linTab (formA n) ((formA n).weight u.disc) (polA n R θ) u.reward u.factor u.final
    (fun z => code z.1) 10 (many n, prior)

/-- the table of the value of a label in the closed model without memory (`plainRule` only)

* `n`: the number of rounds
* `θ`: the label

The result is the value at `many n`, a rational number (`closed_eq`). -/
def closedTab (n : ℕ) (θ : Item) : ℚ :=
  linTab G (G.weight (goals.meaning θ).disc) (σ θ) (goals.meaning θ).reward
    (goals.meaning θ).factor (goals.meaning θ).final code 10 (many n)

/-- the prior is listed among the written beliefs

* `n`: the number of rounds

The result is `prior ∈ mems n`. -/
theorem prior_mem (n : ℕ) : prior ∈ mems n := List.mem_dedup.2 (List.mem_cons_self ..)

/-! ### The values are the tables (every `n`) -/

/-- the value of a label in the closed model is its table

* `n`: the number of rounds
* `θ`: the label

The result is `utilValue G (goals.meaning θ) (σ θ) (many n) = closedTab n θ`. -/
theorem closed_eq (n : ℕ) (θ : Item) :
    utilValue G (goals.meaning θ) (σ θ) (many n) = closedTab n θ :=
  linValue_eq_tableT G rankLaw _ (σ θ) (σ_onMenu θ) _ _ _ code 10 (many n)

section Tables

variable {Mem : Type} [DecidableEq Mem] (F : Mind.Filter (Move sig St) Mem ℚ Item)
  (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act)
  (hR : ∀ μ e b a, (R μ e b).Charges a → a ∈ sig.menu e b)
include hR

/-- the value of a label on the belief form is its table

* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `F`: the filter
* `R`: the robot's rule on beliefs
* `hR`: `R` charges only menu actions
* `θ`: the label
* `z`: the state of the belief form

The result is `memValue G goals own F σ (onMem F R) θ z = memTab F R θ z`. -/
theorem mem_eq (θ : Item) (z : St × (Mem × St)) :
    memValue G goals own F σ (onMem F R) θ z = memTab F R θ z := by
  unfold memValue utilValue memTab linTab
  exact linValue_eq_tableT (beliefForm G F) (G.augment_rankLaw _ _ rankLaw) _ _
    (memPolicy_onMenu G own F σ_onMenu (fun μ e b a h => hR (F.bel μ) e b a h) θ) _ _ _ _ 10 z

/-- the value of the belief form is its table

* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `F`: the filter
* `R`: the robot's rule on beliefs
* `hR`: `R` charges only menu actions
* `z`: the state of the belief form

The result is `beliefValue G goals own F σ (onMem F R) z = beliefTab F R z`. -/
theorem belief_eq (z : St × (Mem × St)) :
    beliefValue G goals own F σ (onMem F R) z = beliefTab F R z := by
  unfold beliefValue beliefTab linTab
  exact linValue_eq_tableT (beliefForm G F) (G.augment_rankLaw _ _ rankLaw) _ _
    (beliefPolicy_onMenu G own F σ_onMenu (fun μ e b a h => hR (F.bel μ) e b a h)) _ _ _ _ 10 z

/-- the value of the label route is its table

* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `F`: the filter
* `R`: the robot's rule on beliefs
* `hR`: `R` charges only menu actions
* `θ`: the label
* `z`: the state of the belief form

The result is the equation of the labelled value at `(z, θ)` with `labelTab F R θ z`. -/
theorem label_eq (θ : Item) (z : St × (Mem × St)) :
    labelValue (withLabel (beliefForm G F) Item) goals.pull.pull Prod.snd
      (byLabel (memPolicy G own σ (onMem F R))) (z, θ) = labelTab F R θ z := by
  unfold labelValue labelTab linTab
  exact linValue_eq_tableT (withLabel (beliefForm G F) Item)
    ((beliefForm G F).augment_rankLaw _ _ (G.augment_rankLaw _ _ rankLaw)) _ _
    (byLabel_onMenu _ fun θ =>
      memPolicy_onMenu G own F σ_onMenu (fun μ e b a h => hR (F.bel μ) e b a h) θ) _ _ _ _ 10 _

end Tables

/-- the value of a label on route A is its table

* `n`: the number of rounds
* `R`: the robot's rule on beliefs
* `hR`: `R` charges only menu actions
* `θ`: the label

The result is `routeAValue … θ (many n, prior) = routeATab n R θ`. -/
theorem routeA_eq_tab (n : ℕ) (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act)
    (hR : ∀ μ e b a, (R μ e b).Charges a → a ∈ sig.menu e b) (θ : Item) :
    routeAValue G goals own σ (fun _ x a => next x a) (mems n) prior R θ (many n, prior)
      = routeATab n R θ := by
  unfold routeAValue utilValue routeATab linTab
  exact linValue_eq_tableT (formA n) (G.writeMem_rankLaw own (mems n) prior _ rankLaw) _ _
    (Aspiration.MemRule.policy_onMenu _ own (mems n) prior G _ (σ θ)
      (tiltMemRule_onMenu G goals own σ _ (prior_mem n) hR) (σ_onMenu θ)) _ _ _ _ 10 _

/-! ### Route A writes the belief of route M, for every `n` (L3, statement 4; by hand) -/

/-- the pairs of a world state and a belief that route M (C1a) reaches from the start

* `n`: the number of rounds
* `x`: the world state
* `μ`: the belief

The result is the proposition that some state `(x, (μ, s))` is reachable from `z1a n`. -/
def InvM (n : ℕ) (x : St) (μ : FinDist ℚ Item) : Prop :=
  ∃ s, Relation.ReflTransGen (beliefForm G F1a).Succ (z1a n) (x, (μ, s))

/-- the robot's moves land in the phases `last` and `done`

* `x`: the world state
* `e`: the event type of its phase
* `he`: the event of the phase of `x` is `e`
* `ho`: the owner of `e` is the robot
* `a`: the action

The result is that the phase of `next x a` is `last` or `done`. -/
theorem own_phase {x : St} {e : Ev} (he : evOf x.phase = some e) (ho : owner e = .r) (a : Act) :
    (next x a).phase = .last ∨ (next x a).phase = .done := by
  obtain ⟨ph, l, nT, nC, as, fi, go⟩ := x
  cases ph <;> simp only [evOf, Option.some.injEq, reduceCtorEq] at he <;> subst he <;>
    simp only [owner, reduceCtorEq] at ho <;> simp [next]

/-- **L3, statement 4: the belief that the robot writes on route A is listed**, at every pair that
route M reaches, for every `n`; and the pairs are kept along every move

* `n`: the number of rounds
* `x`: the world state
* `μ`: the belief

The result is the implication: if `InvM n x μ`, then for every move `m` of `G` from `x`,
`InvM n m.dst (tiltStep … μ m)` and, after a robot's move, the tilted belief is in `mems n`. -/
theorem invM_step (n : ℕ) : ∀ x μ, InvM n x μ → ∀ m, G.IsMove m → m.src = x →
    InvM n m.dst (tiltStep G goals own σ μ m) ∧
      (own (sig.owner m.e) = true → tiltStep G goals own σ μ m ∈ mems n) := by
  rintro x μ ⟨s, hs⟩ m hm rfl
  have hM : (beliefForm G F1a).IsMove ⟨(m.src, (μ, s)), m.e, (m.y, (μ, m.src)), m.a,
      (m.dst, (tiltStep G goals own σ μ m, m.src))⟩ :=
    (G.augment_isMove _ _ _).2 ⟨hm, rfl, rfl⟩
  have hreach : Relation.ReflTransGen (beliefForm G F1a).Succ (z1a n)
      (m.dst, (tiltStep G goals own σ μ m, m.src)) := hs.tail ⟨_, hM, rfl, rfl⟩
  refine ⟨⟨m.src, hreach⟩, fun ho => ?_⟩
  obtain ⟨hy, he⟩ := pre_charges hm.1
  have hph := own_phase he (of_decide_eq_true ho) m.a
  rw [← show m.y = m.src from hy, ← land_charges hm.2.2] at hph
  refine List.mem_dedup.2 (List.mem_cons_of_mem _ (List.mem_filterMap.2 ⟨_,
    (mem_reachableStates (G.augment_rankLaw _ _ rankLaw) _ _).2 hreach, ?_⟩))
  exact ite_eq_left_of_eq_true _ _ (eq_true hph)

/-- **route A and route M agree at the start**, for every `n` and every legal rule

* `n`: the number of rounds
* `R`: the robot's rule on beliefs
* `hR`: `R` charges only menu actions
* `θ`: the label

The result is the equation of the value on route A at `(many n, prior)` with the value of `θ` on
the belief form of C1a at `z1a n`. -/
theorem routeA_start (n : ℕ) (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act)
    (hR : ∀ μ e b a, (R μ e b).Charges a → a ∈ sig.menu e b) (θ : Item) :
    routeAValue G goals own σ (fun _ x a => next x a) (mems n) prior R θ (many n, prior)
      = memValue G goals own F1a σ (onMem F1a R) θ (z1a n) :=
  routeA_eq_routeM G rankLaw goals own σ σ_onMenu _ (mems n) prior (prior_mem n) R hR drawKeeps
    (fun _ _ _ _ _ h => land_charges h) (InvM n) (invM_step n) θ (many n) prior (many n)
    ⟨many n, .refl⟩

/-! ### The counts of Section 4.4 -/

/-- the reachable states of the belief form of a carrier, listed by rank

* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `F`: the filter
* `z`: the start state of the belief form

The result is the list of the states reachable from `z`. -/
def reach {Mem : Type} [DecidableEq Mem] (F : Mind.Filter (Move sig St) Mem ℚ Item)
    (z : St × (Mem × St)) : List (St × (Mem × St)) :=
  (beliefForm G F).reachableStates z (fun z => code z.1) 10

/-- the distinct pairs of a world state and a meaning among a list of states (meanings compared
by their denotations)

* `Mem`: the memories
* `F`: the filter, read for the meaning of a memory
* `l`: the list of states of the belief form

The result is the list of the distinct pairs. -/
def pairsOf {Mem : Type} (F : Mind.Filter (Move sig St) Mem ℚ Item) (l : List (St × (Mem × St))) :
    List (St × FinDist ℚ Item) :=
  (l.map fun z => (z.1, F.bel z.2.1)).foldl
    (fun acc p => if acc.any fun q => q.1 = p.1 && q.2.equivB p.2 then acc else p :: acc) []

/-- the number of ordered pairs of states with one world state and one meaning and unequal
memories (F4)

* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `F`: the filter
* `l`: the list of states of the belief form

The result is a natural number. -/
def dupsOf {Mem : Type} [DecidableEq Mem] (F : Mind.Filter (Move sig St) Mem ℚ Item)
    (l : List (St × (Mem × St))) : ℕ :=
  (l.flatMap fun z => l.filter fun z' =>
    z.1 = z'.1 && (F.bel z.2.1).equivB (F.bel z'.2.1) && !decide (z.2.1 = z'.2.1)).length

/-! ### Route I (place P4): the belief in the robot's information state -/

/-- the robot sees its tilted belief (C1a); the others see nothing more

The result is the function from a mover and a pair of a belief and a source to the optional
belief shown. -/
def lookR : Who → FinDist ℚ Item × St → Option (FinDist ℚ Item) :=
  fun i μs => if i = .r then some μs.1 else none

/-- the world with the memory of C1a, shown to the robot

The result is an event game form whose information states add the robot's belief. -/
def gameI : EventGameForm (sig.withInfo (Option (FinDist ℚ Item))) (St × (FinDist ℚ Item × St)) ℚ :=
  Mind.augmentInfo G lookR (fun μs x _ _ => (μs.1, x))
    (fun μs e y a x' => (F1a.upd μs.1 ⟨μs.2, e, y, a, x'⟩, μs.2))

/-- the robot, opened in the tree view

The result is the indicator of the robot. -/
def openedR : Who → Bool := fun i => decide (i = .r)

/-! ### Kernel checks for one round (Section 6.4, checks 2, 3 and 5) -/

/-- the state of the first hint (one round)

The result is a world state. -/
def xHint : St := ⟨.hint, 1, 0, 0, false, none, none⟩
/-- the state of the bystander's move after a coffee hint

The result is a world state. -/
def xBys : St := next xHint .hintC
/-- the state of the query, after the coffee hint and the block

The result is a world state. -/
def xQuery : St := next xBys .block

/-- the coffee hint of the example of Section 3.3

The result is a move of the kitchen. -/
def mC : Move sig St := ⟨xHint, .hint, xHint, .hintC, xBys⟩
/-- the block of the example of Section 3.3

The result is a move of the kitchen. -/
def mB : Move sig St := ⟨xBys, .bys, xBys, .block, xQuery⟩

/-- **check 5**: the posterior after the coffee hint is (1/4, 3/4), and stays so after the block;
the tilted belief after both is (5/8, 3/8); the contributions 1/16 and 3/80; there `tiltRule`
asks and `plainRule` skips

The result is the conjunction of these equations, by the kernel. -/
theorem example_numbers :
    cirlStep own σ prior mC = ⟨[(.tea, 1 / 4), (.coffee, 3 / 4)]⟩ ∧
    cirlStep own σ (cirlStep own σ prior mC) mB = ⟨[(.tea, 1 / 4), (.coffee, 3 / 4)]⟩ ∧
    tiltStep G goals own σ (tiltStep G goals own σ prior mC) mB =
      ⟨[(.tea, 5 / 8), (.coffee, 3 / 8)]⟩ ∧
    prior.weight .tea * (σ .tea .hint xHint).weight .hintC * (meaning .tea).disc (waitOf .block)
      = 1 / 16 ∧
    prior.weight .coffee * (σ .coffee .hint xHint).weight .hintC *
      (meaning .coffee).disc (waitOf .block) = 3 / 80 ∧
    (meaning .tea).disc (waitOf .ask) = 5 / 6 ∧ (meaning .coffee).disc (waitOf .ask) = 13 / 22 ∧
    tiltRule (tiltStep G goals own σ (tiltStep G goals own σ prior mC) mB) .query xQuery
      = FinDist.pure .ask ∧
    plainRule (cirlStep own σ (cirlStep own σ prior mC) mB) .query xQuery = FinDist.pure .skip := by
  decide +kernel

/-- the values of a carrier and a rule at a state: of the belief form, and of each label on the
belief form and on the label route

* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `F`: the filter
* `R`: the robot's rule on beliefs
* `z`: the state of the belief form
* `v`: the claimed value of the belief form
* `vθ`: the claimed value of each label

The result is the proposition that the value of the belief form at `z` is `v` and that of each
label `θ`, on the belief form and on the label route, is `vθ θ`. -/
def Values {Mem : Type} [DecidableEq Mem] (F : Mind.Filter (Move sig St) Mem ℚ Item)
    (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act) (z : St × (Mem × St)) (v : ℚ)
    (vθ : Item → ℚ) : Prop :=
  beliefValue G goals own F σ (onMem F R) z = v ∧ ∀ θ,
    memValue G goals own F σ (onMem F R) θ z = vθ θ ∧
    labelValue (withLabel (beliefForm G F) Item) goals.pull.pull Prod.snd
      (byLabel (memPolicy G own σ (onMem F R))) (z, θ) = vθ θ

/-- the values from the tables

* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `F`: the filter
* `R`: the robot's rule on beliefs
* `hR`: `R` charges only menu actions
* `z`: the state of the belief form
* `v`: the claimed value of the belief form
* `vθ`: the claimed value of each label
* `h`: the tables give `v` and `vθ`

The result is `Values F R z v vθ`. -/
theorem values_of {Mem : Type} [DecidableEq Mem] (F : Mind.Filter (Move sig St) Mem ℚ Item)
    (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act)
    (hR : ∀ μ e b a, (R μ e b).Charges a → a ∈ sig.menu e b) (z : St × (Mem × St)) (v : ℚ)
    (vθ : Item → ℚ)
    (h : beliefTab F R z = v ∧ memTab F R .tea z = vθ .tea ∧ memTab F R .coffee z = vθ .coffee ∧
      labelTab F R .tea z = vθ .tea ∧ labelTab F R .coffee z = vθ .coffee) :
    Values F R z v vθ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨(belief_eq F R hR z).trans h1, fun θ => ?_⟩
  cases θ
  · exact ⟨(mem_eq F R hR _ z).trans h2, (label_eq F R hR _ z).trans h4⟩
  · exact ⟨(mem_eq F R hR _ z).trans h3, (label_eq F R hR _ z).trans h5⟩

/-- the values of the labels for one round under `tiltRule`: 17/24 for tea, 267/880 for coffee

The result is the function from labels to values. -/
def vTilt : Item → ℚ
  | .tea => 17 / 24
  | .coffee => 267 / 880
/-- the values of the labels for one round under `plainRule`: 45/64 for tea, 99/320 for coffee

The result is the function from labels to values. -/
def vPlain : Item → ℚ
  | .tea => 45 / 64
  | .coffee => 99 / 320

/-- **check 2 (one round)**: for `tiltRule` and for each carrier, the value of the belief form,
the values of the labels on the belief form and on the label route; the value of the belief form
is the mean of the labels' values over the prior (the reduction at the start)

The result is the conjunction, by the kernel. -/
theorem values_tilt :
    Values F0 tiltRule (z0 1) (2671 / 5280) vTilt ∧
    Values F1a tiltRule (z1a 1) (2671 / 5280) vTilt ∧
    Values F1b tiltRule (z1b 1) (2671 / 5280) vTilt ∧ prior.expect vTilt = 2671 / 5280 :=
  ⟨values_of _ _ tiltRule_onMenu _ _ _ (by decide +kernel),
    values_of _ _ tiltRule_onMenu _ _ _ (by decide +kernel),
    values_of _ _ tiltRule_onMenu _ _ _ (by decide +kernel), by decide +kernel⟩

/-- **check 2 (one round)** for `plainRule`

The result is the conjunction of `Values` for C0, C1a and C1b at the start with the value 81/160
and the values `vPlain`, and the mean of `vPlain` over the prior. -/
theorem values_plain :
    Values F0 plainRule (z0 1) (81 / 160) vPlain ∧
    Values F1a plainRule (z1a 1) (81 / 160) vPlain ∧
    Values F1b plainRule (z1b 1) (81 / 160) vPlain ∧ prior.expect vPlain = 81 / 160 :=
  ⟨values_of _ _ plainRule_onMenu _ _ _ (by decide +kernel),
    values_of _ _ plainRule_onMenu _ _ _ (by decide +kernel),
    values_of _ _ plainRule_onMenu _ _ _ (by decide +kernel), by decide +kernel⟩

/-- **check 2 (one round)**: route A, from the agreement of the routes (`routeA_start`, every `n`)
and the values on route M; the kernel evaluates route A's own table too, but slowly (about 23 s a
label for one round), so it is not part of the build

The result is that the values on route A are `vTilt` under `tiltRule` and `vPlain` under
`plainRule`. -/
theorem values_routeA :
    (∀ θ, routeAValue G goals own σ (fun _ x a => next x a) (mems 1) prior tiltRule θ
      (many 1, prior) = vTilt θ) ∧
    (∀ θ, routeAValue G goals own σ (fun _ x a => next x a) (mems 1) prior plainRule θ
      (many 1, prior) = vPlain θ) :=
  ⟨fun θ => (routeA_start 1 _ tiltRule_onMenu θ).trans (values_tilt.2.1.2 θ).1,
    fun θ => (routeA_start 1 _ plainRule_onMenu θ).trans (values_plain.2.1.2 θ).1⟩

/-- **check 2 (one round)**: the closed model without memory for `plainRule`, and its
`Assist.value`

The result is that the value of each label is `vPlain` and the value of the game is 81/160. -/
theorem values_closed :
    (∀ θ, utilValue G (goals.meaning θ) (σ θ) (many 1) = vPlain θ) ∧
      A.value goals G σ (many 1) = 81 / 160 := by
  have hc : ∀ θ, utilValue G (goals.meaning θ) (σ θ) (many 1) = vPlain θ := fun θ =>
    (closed_eq 1 θ).trans (by cases θ <;> decide +kernel)
  refine ⟨hc, ?_⟩
  change prior.expect (fun θ => utilValue G (goals.meaning θ) (σ θ) (many 1)) = _
  rw [show (fun θ => utilValue G (goals.meaning θ) (σ θ) (many 1)) = vPlain from funext hc]
  decide +kernel

/-- the reduction (`beliefValue_eq_mean`) at every state listed from `z₀`

* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `F`: the filter
* `R`: the robot's rule on beliefs
* `z₀`: the start state of the belief form

The result is the proposition that at every state of `reach F z₀` the value of the belief form
is the mean of the labels' values over the normalised meaning of the memory. -/
def Reduces {Mem : Type} [DecidableEq Mem] (F : Mind.Filter (Move sig St) Mem ℚ Item)
    (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act) (z₀ : St × (Mem × St)) : Prop :=
  ∀ z ∈ reach F z₀, beliefValue G goals own F σ (onMem F R) z
    = (Mind.normalise (F.bel z.2.1)).expect fun θ => memValue G goals own F σ (onMem F R) θ z

/-- the reduction at every listed state, from a Boolean check of the tables

* `Mem`: the memories
* `[DecidableEq Mem]`: memories are compared
* `F`: the filter
* `R`: the robot's rule on beliefs
* `hR`: `R` charges only menu actions
* `z₀`: the start state of the belief form
* `hk`: the Boolean check of the tables at every listed state

The result is `Reduces F R z₀`. -/
theorem reduction_of {Mem : Type} [DecidableEq Mem] (F : Mind.Filter (Move sig St) Mem ℚ Item)
    (R : FinDist ℚ Item → Ev → St → FinDist ℚ Act)
    (hR : ∀ μ e b a, (R μ e b).Charges a → a ∈ sig.menu e b) (z₀ : St × (Mem × St))
    (hk : ((reach F z₀).all fun z => beliefTab F R z ==
      (Mind.normalise (F.bel z.2.1)).expect fun θ => memTab F R θ z) = true) :
    Reduces F R z₀ := by
  intro z hz
  rw [belief_eq F R hR, eq_of_beq (List.all_eq_true.1 hk z hz)]
  congr 1
  funext θ
  exact (mem_eq F R hR θ z).symm

/-- **instances of the reduction** (the general theorem is `beliefValue_eq_mean`, proved in
`SafeAgents/CIRL/BeliefMean.lean`): at every state that the belief form reaches in one round, for
C1a under both rules and for C1b under `tiltRule`; this one for C1a under `tiltRule`

The result is `Reduces F1a tiltRule (z1a 1)`, by the kernel. -/
theorem reduction_C1a_tilt : Reduces F1a tiltRule (z1a 1) :=
  reduction_of F1a tiltRule tiltRule_onMenu (z1a 1) (by decide +kernel)
/-- the reduction for C1a under `plainRule`, at every state reached in one round

The result is `Reduces F1a plainRule (z1a 1)`, by the kernel. -/
theorem reduction_C1a_plain : Reduces F1a plainRule (z1a 1) :=
  reduction_of F1a plainRule plainRule_onMenu (z1a 1) (by decide +kernel)
/-- the reduction for C1b under `tiltRule`, at every state reached in one round

The result is `Reduces F1b tiltRule (z1b 1)`, by the kernel. -/
theorem reduction_C1b_tilt : Reduces F1b tiltRule (z1b 1) :=
  reduction_of F1b tiltRule tiltRule_onMenu (z1b 1) (by decide +kernel)

/-- **check 4 (one round)**: per carrier, the reachable states, the distinct pairs of a world
state and a meaning, and the ordered pairs of states with one world state and one meaning and
unequal memories (F4); the world's states; the beliefs listed on route A; the robot's labels on
route I and on route M

The result is the conjunction of the counts, by the kernel. -/
theorem counts_one :
    ((reach F0 (z0 1)).length, (pairsOf F0 (reach F0 (z0 1))).length,
      dupsOf F0 (reach F0 (z0 1))) = (64, 46, 36) ∧
    ((reach F1a (z1a 1)).length, (pairsOf F1a (reach F1a (z1a 1))).length,
      dupsOf F1a (reach F1a (z1a 1))) = (48, 46, 0) ∧
    ((reach F1b (z1b 1)).length, (pairsOf F1b (reach F1b (z1b 1))).length,
      dupsOf F1b (reach F1b (z1b 1))) = (60, 46, 24) ∧
    (G.reachableStates (many 1) code 10).length = 31 ∧ (mems 1).length = 16 ∧
    (Resp.occLabels gameI openedR (z1a 1)).length = 14 ∧
    (Resp.occLabels (beliefForm G F1a) openedR (z1a 1)).length = 9 := by
  decide +kernel

/-- **check 3 (one round)**: at every state that route M (C1a) reaches, every action of the robot
writes on route A a listed belief, so the clamp never acts; `invM_step` proves it for every `n`

The result is a Boolean check, `= true`, by the kernel. -/
theorem clamp_inactive :
    (reach F1a (z1a 1)).all (fun z => match evOf z.1.phase with
      | some e => !own (owner e) || (menu e).all fun a =>
          decide (tiltStep G goals own σ z.2.1 ⟨z.1, e, z.1, a, next z.1 a⟩ ∈ mems 1)
      | none => true) = true := by
  decide +kernel

/-- the posterior of the robot is the one `postOf` reads from the world state, at every state
that the belief form with the posterior's carrier reaches

The result is a Boolean check, `= true`, by the kernel. -/
theorem postOf_eq :
    (reach Fp (many 1, (prior, many 1))).all (fun z => (postOf z.1).equivB z.2.1) = true := by
  decide +kernel

/-- **C1b is tilted along its reachable states**: at every reachable state and every move of the
world from it, the meaning after the joint step is the tilt of the meaning

The result is a Boolean check, `= true`, by the kernel. -/
theorem jointFilter_tilted_reach :
    (reach F1b (z1b 1)).all (fun z => (G.moves z.1).all fun m =>
      (F1b.bel (F1b.upd z.2.1 m)).equivB (tiltStep G goals own σ (F1b.bel z.2.1) m)) = true := by
  decide +kernel

/-- **C1b is not `IsTilted`** (rule 37; Section 6.5 expected it): from a joint belief at another
world state the joint step gives the zero measure, the tilt does not

The result is `¬ IsTilted G goals own σ F1b`. -/
theorem jointFilter_not_isTilted : ¬ IsTilted G goals own σ F1b := by
  intro h
  have h' := h (FinDist.pure (xBys, .tea)) mC
  rw [← FinDist.equivB_iff] at h'
  exact absurd h' (by decide +kernel)

/-- **C1b does not respect meanings**: two joint beliefs with the meaning `tea`, at two world
states, have unequal meanings after one move

The result is `¬ RespectsMeaning F1b`. -/
theorem jointFilter_not_respectsMeaning : ¬ RespectsMeaning F1b := by
  intro h
  have h' := h (FinDist.pure (xHint, .tea)) (FinDist.pure (xBys, .tea)) mC
    ((FinDist.equivB_iff _ _).1 (by decide +kernel))
  rw [← FinDist.equivB_iff] at h'
  exact absurd h' (by decide +kernel)

end Kitchen
end CIRL
end SafeAgents
