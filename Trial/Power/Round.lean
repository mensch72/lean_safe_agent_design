import Trial.Models.Humans
import Trial.Power.Waypoints

/-!
# Trial: the Round domain (step 7 of the batch)

The specification is `notes/model-design.md`, Sections 8.2 and 8.3, with Section 3.3 (a
simultaneous selection written move by move) and Section 2.11 (the durations of the image).  The
Round domain of the power strand is the EMPO paper's setting under its coverage condition (G1):
discrete time with rounds of equal length, a state that everyone observes at each round, many
humans and one robot, finite and acyclic, goal sets that cover the states (plan decision 16).  It
is written twice: as a type (`RoundModel`) and as a predicate on the general layer (`IsRound`).  No
metric is defined.

## What is here

* **As a type.**  `RoundForm`, the paper's stochastic game form on the core's weighted lists, with
  its laws `RoundForm.WF`.  `RoundModel`, the form with the goal sets, the two kinds of believed
  behaviour of the humans (rulings 4 and 22) and the weight on the states (ruling 25): `cond h g`
  is the joint law of the humans' joint action while `h` has the goal `g`, and `joint` is the
  joint law when no goal is conditioned on, each one law per state.  Its laws are
  `RoundModel.WF`, among them coverage (G1).
* **Joint laws.**  `RoundForm.IsJoint`, `RoundForm.stepLaw` (the paper's law of the next state under
  a robot policy and a joint law of the humans), `prodJoint` (the product of individual
  policies), `RoundForm.prodJoint_isJoint`.
* **The conditional laws of the sub-moves** (Section 3.3): `FinDist.prefixMass`,
  `FinDist.coordMass`, `FinDist.condNext`.
* **The interpretation.**  `RoundForm.sig`, `RoundForm.toGame`, `RoundForm.toProfile`,
  `RoundForm.toInfoPolicy`; `RoundModel.toWorld` and `RoundModel.toHumanModel`, whose pair is the
  image of a model in the general layer.  A round is the robot's move, each human's move in turn
  and the landing of chance; only the landing is a waypoint.  Within a round a human's
  information state records that human's own sub-move and nobody else's (`RoundState.info`), so
  that a joint law, which reads the tuple of the humans' information states, can be written move
  by move.
* **Time** (ruling 38: no model has a time unit).  The landing, which ends a round, has the fixed
  duration 1 (`WaitLaw.fixed 1`) and every sub-move before it takes no time (`WaitLaw.none`):
  the paper counts time in rounds, so every round has the duration 1.  A discount factor is a
  parameter of a metric, not of a model and not of the domain (ruling of 3 December 2026).
* **As a predicate.**  `IsRound W H r humans stage` on a world model and a record of listed
  state-set goals, for a robot `r`, the list `humans` of the players of a round and a stage map;
  `InRoundDomain W H`.
* **The two "others" properties of the Round domain**: `RoundModel.OthersIgnoreGoal`,
  `RoundModel.OthersAsJoint`, stated on the joint laws through `dropHuman`.

## Statements

* Proved: `RoundForm.okPrefix_iff`; `RoundForm.prodJoint_isJoint`; `RoundState.info_hidden`,
  `info_no_robot_action`, `info_tuple_determines`; `RoundForm.toGame_hold_waypoint`,
  `toGame_hold_sub`, `toGame_hold_wf`, `toGame_instantSubmoves` (the sub-moves of the image take
  no time, with no hypothesis); `RoundForm.toProfile_isPolicy`; `RoundForm.recorded_infoTuple`;
  `RoundForm.toInfoPolicy_onMenu`, `toInfoPolicy_isPolicyOn`; `RoundModel.toHumanModel_unweighted`;
  `RoundModel.toHumanModel_unitWeights`; `RoundModel.toHumanModel_wf` (the laws of the record, given
  `RoundForm.ProbAtDraws` for the joint laws); `RoundModel.OthersAsJoint.ignoreGoal`.
* *14 December 2026, ruling 58* (`notes/model-design.md`, Section 6.8): the Round domain stays
  unweighted.  The record `toHumanModel` gives every mover the weight 1, and `IsRound` has the new
  clause `unitWeights` (the counted players have the weight 1), a change of its scope: a record
  with other weights is not a member.  `RoundModel.toGame_isRound` keeps its form.
* Without proof (`sorry`; Stage 3, plan task 3.1): `RoundForm.toGame_wf`,
  `RoundForm.toGame_waypointBeforeEnd`, `RoundForm.probAtDraws_of_isJoint` (the one open
  obligation between `IsJoint` and the laws of the record), `RoundForm.toGame_nextWaypointAt` (the
  correspondence at the level of the waypoint chain), `RoundModel.toGame_isRound`.
  `RoundModel.toGame_inRoundDomain` follows from the last.
* Tests by evaluation (`RoundExample`): with one human and with two humans whose actions the
  transition kernel treats differently, the path law of the image under the interpreted joint
  law, read at the state in which play ends, is the image of the step law; so it is for the
  correlated law of Section 3.1 ("both choose alike"), which no product gives; and the rank of
  the image passes the check of the table evaluator.

## Readings and choices

* *Reading* (Section 11.3, question 3, not answered; Section 11.1, item 16, recommended there):
  within a round a human's information state records its own sub-move.  Only the interpretation
  reads it.  `IsRound` asks `hidden` of the movers other than the owner of the sub-move, which
  forms without the record satisfy too.  `RoundModel`, its laws, `IsJoint`, `stepLaw`,
  `prodJoint`, `dropHuman` and the "others" properties do not read it.
* *Choices of Section 11.1 followed as recommended there*: the conditional law at a prefix of mass 0
  is the law of that entry alone (item 4); being a policy at the draws (item 3); equality of laws is
  literal in `IsRound` (item 11); the "others" properties are stated on the joint laws (item 20).
* *Names.*  The specification prints `sig2 F`, `info'` and `subs`; here they are `F.sig`,
  `RoundState.info` and `RoundState.subs`.  The functions of a form that the specification prints
  with the form as first argument (`toGame F`, `IsJoint F ν`, `stepLaw F πr ν`,
  `toInfoPolicy F ν`, `recorded F t`, `ProbAtDraws F ν`) stand in the namespace `RoundForm`.
  `prefixMass`, `coordMass` and `condNext` stand in the namespace `FinDist`.

## Awkward spots

* **States inside a round that no play reaches.**  `EventGameForm.WF` speaks of every state that
  has a charged draw, and the paper's laws speak of the actions of the menus only.  A state
  inside a round therefore has a draw only if it is valid (`RoundForm.validMid`): the recorded
  actions are actions of the menus.  The check costs decidable equality on states and actions.
* **The states of the image cannot be enumerated**, because a state inside a round holds a list
  of actions.  The Boolean checker of well-formedness (`EventGameForm.wfB`) needs an enumeration,
  so the well-formedness of an image comes from `toGame_wf` and not from evaluation.
* **The signature depends on the model**, since the menus are part of the signature.
* **The predicate needs witnesses.**  The start of a round, the robot and the order of the
  sub-moves are not determined by a world model in a way a statement can name, so `IsRound` takes
  the robot, the list of the players of a round and the stage map as arguments.
* **One action type** (plan L3): the actions of the image are a sum type, and the landing kernel
  is zero at the combinations that mix the summands.
* **An interpreted joint law is not a probability at every tuple of information states**, only at
  the draws of the form (Section 3.4).  That it is one there is `ProbAtDraws`.
* **The kernel of the waypoint chain is not computable** as defined (`nextWaypointAt` is a value
  of the reference solver), so the correspondence is tested through the path law, without
  discounting.
-/

namespace SafeAgents

/-! ### Additions to the distributions -/

namespace FinDist

variable {K α : Type}

/-- **The product of a list of weighted lists**: the law of the list of independent draws, one
from each entry. -/
def sequence [One K] [Mul K] : List (FinDist K α) → FinDist K (List α)
  | [] => pure []
  | d :: ds => d.bind fun a => (sequence ds).map fun as => a :: as

/-- the product of probabilities is a probability -/
theorem sequence_isProb [Semiring K] [PartialOrder K] [IsOrderedRing K] :
    ∀ ds : List (FinDist K α), (∀ d ∈ ds, d.IsProb) → (sequence ds).IsProb
  | [], _ => isProb_pure _
  | d :: ds, h => IsProb.bind (h d (by simp)) fun _ _ _ =>
      (sequence_isProb ds fun d' hd' => h d' (by simp [hd'])).map _

/-- a list that the product charges has one entry from each factor, charged by that factor -/
theorem sequence_charges [MulZeroOneClass K] :
    ∀ (ds : List (FinDist K α)) (as : List α), (sequence ds).Charges as →
      as.length = ds.length ∧ ∀ (i : ℕ) (d : FinDist K α) (a : α),
        ds[i]? = some d → as[i]? = some a → d.Charges a
  | [], as, h => by
      obtain rfl := Charges.of_pure h
      exact ⟨rfl, fun i d a hd _ => by simp at hd⟩
  | d :: ds, as, h => by
      obtain ⟨a, ha, hab⟩ := Charges.of_bind h
      obtain ⟨t, ht, rfl⟩ := charges_map_iff.1 hab
      obtain ⟨hl, hrest⟩ := sequence_charges ds t ht
      refine ⟨by simp [hl], fun i d' a' hd' ha' => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hd' ha'
        subst hd' ha'; exact ha
      | succ i =>
        simp only [List.getElem?_cons_succ] at hd' ha'
        exact hrest i d' a' hd' ha'

/-! #### A joint law as conditional laws of its entries (Section 3.3) -/

/-- the mass that `d` gives to the lists that begin with `as` -/
def prefixMass [AddMonoid K] [DecidableEq α] (d : FinDist K (List α)) (as : List α) : K :=
  (d.filter fun l => decide (as <+: l)).mass

/-- the mass that `d` gives to the lists whose entry number `k` is `a` -/
def coordMass [AddMonoid K] [DecidableEq α] (d : FinDist K (List α)) (k : ℕ) (a : α) : K :=
  (d.filter fun l => decide (l[k]? = some a)).mass

/-- **the law of the next entry given the earlier ones**, listed over `menu`; where the earlier
ones have the mass 0, the law of that entry alone (Section 11.1, item 4) -/
def condNext [DivisionRing K] [DecidableEq K] [DecidableEq α] (d : FinDist K (List α))
    (as : List α) (menu : List α) : FinDist K α :=
  if prefixMass d as = 0 then ⟨menu.map fun a => (a, coordMass d as.length a)⟩
  else ⟨menu.map fun a => (a, prefixMass d (as ++ [a]) / prefixMass d as)⟩

/-- a conditional law charges actions of the menu only -/
theorem condNext_charges_mem [DivisionRing K] [DecidableEq K] [DecidableEq α]
    {d : FinDist K (List α)} {as menu : List α} {a : α} (h : (condNext d as menu).Charges a) :
    a ∈ menu := by
  obtain ⟨w, hw, -⟩ := h
  unfold condNext at hw
  split_ifs at hw <;>
  · obtain ⟨a', ha', he⟩ := List.mem_map.1 hw
    cases he
    exact ha'

end FinDist

/-! ### The representation as a type: the paper's stochastic game form -/

/-- **The EMPO paper's stochastic game form**, with one robot and `n` humans, on the core's
weighted lists.  All fields are data; the laws are `RoundForm.WF`.  As in the paper, the form has
no time and no discount factor: a discount factor is a parameter that may occur in a metric,
not a part of a model and not a parameter of the domain (the user's ruling, 3 December 2026). -/
structure RoundForm (n : ℕ) (St Ar Ah K : Type) where
  /-- the terminal states `𝒮^⊤` -/
  terminal : St → Bool
  /-- the robot's actions `𝒜_r(s)` -/
  robotMenu : St → List Ar
  /-- the actions `𝒜_h(s)` of each human -/
  humanMenu : Fin n → St → List Ah
  /-- the transition kernel `T(s′ | s, a)`: the robot's action, and the list of the humans'
  actions in the order of the humans -/
  trans : St → Ar → List Ah → FinDist K St
  /-- a rank that every transition lowers: it witnesses that the form is acyclic -/
  rank : St → ℕ

/-- a policy of a player with the menu `menu`, as a function of the state: only actions of the
menu are charged, and where the menu is not empty the policy is a probability -/
def IsPolicy {St A K : Type} [Semiring K] [PartialOrder K] (menu : St → List A)
    (π : St → FinDist K A) : Prop :=
  ∀ s, (∀ a, (π s).Charges a → a ∈ menu s) ∧ (menu s ≠ [] → (π s).IsProb)

/-- **the product of individual policies, as a joint law** of the humans' joint action -/
def prodJoint {n : ℕ} {St Ah K : Type} [One K] [Mul K] (πh : Fin n → St → FinDist K Ah) :
    St → FinDist K (List Ah) :=
  fun s => FinDist.sequence ((List.finRange n).map fun h => πh h s)

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type}

section Laws

variable (F : RoundForm n St Ar Ah K)

/-- the listed actions are actions of the first humans, in their order, each from its menu -/
def OkPrefix (s : St) (as : List Ah) : Prop :=
  as.length ≤ n ∧ ∀ h : Fin n, ∀ a, as[h.val]? = some a → a ∈ F.humanMenu h s

/-- a joint action of the humans at `s`: one action of each human, from that human's menu -/
def JointAction (s : St) (as : List Ah) : Prop := as.length = n ∧ F.OkPrefix s as

/-- the Boolean form of `OkPrefix`, which the interpretation evaluates -/
def okPrefix [DecidableEq Ah] (s : St) (as : List Ah) : Bool :=
  decide (as.length ≤ n) && (List.finRange n).all fun h =>
    match as[h.val]? with
    | some a => decide (a ∈ F.humanMenu h s)
    | none => true

theorem okPrefix_iff [DecidableEq Ah] (s : St) (as : List Ah) :
    F.okPrefix s as = true ↔ F.OkPrefix s as := by
  simp only [okPrefix, OkPrefix, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, true_implies]
  refine and_congr_right fun _ => forall_congr' fun h => ?_
  cases as[h.val]? with
  | none => simp
  | some a => simp

/-- **The laws of the paper's stochastic game form.** -/
structure WF [Semiring K] [PartialOrder K] : Prop where
  /-- the robot's menu at a state that is not terminal is non-empty and has no repetitions -/
  robotMenu_ok : ∀ s, F.terminal s = false → F.robotMenu s ≠ [] ∧ (F.robotMenu s).Nodup
  /-- so is every human's -/
  humanMenu_ok : ∀ s, F.terminal s = false →
    ∀ h, F.humanMenu h s ≠ [] ∧ (F.humanMenu h s).Nodup
  /-- the transition kernel is a probability at the actions of the menus -/
  trans_prob : ∀ s, F.terminal s = false → ∀ ar ∈ F.robotMenu s, ∀ as, F.JointAction s as →
    (F.trans s ar as).IsProb
  /-- every transition lowers the rank -/
  rank_lt : ∀ s, F.terminal s = false → ∀ ar ∈ F.robotMenu s, ∀ as, F.JointAction s as →
    ∀ s', (F.trans s ar as).Charges s' → F.rank s' < F.rank s

/-- **a joint law of the humans per state**: at a state that is not terminal, a probability that
charges joint actions only -/
def IsJoint [Semiring K] [PartialOrder K] (ν : St → FinDist K (List Ah)) : Prop :=
  ∀ s, F.terminal s = false →
    (ν s).IsProb ∧ ∀ as, (ν s).Charges as → F.JointAction s as

end Laws

/-- **The law of the next state** under a robot policy and a joint law of the humans: the paper's
`s′ ∼ T(s, π)`. -/
def stepLaw [Mul K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (ν : St → FinDist K (List Ah)) (s : St) : FinDist K St :=
  (πr s).bind fun ar => (ν s).bind fun as => F.trans s ar as

/-- the step law of a product of individual policies, written out (question C1) -/
theorem stepLaw_prodJoint [Semiring K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (s : St) :
    F.stepLaw πr (prodJoint πh) s = (πr s).bind fun ar =>
      (FinDist.sequence ((List.finRange n).map fun h => πh h s)).bind fun as => F.trans s ar as :=
  rfl

/-- the product of policies on the menus is a joint law -/
theorem prodJoint_isJoint [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) {πh : Fin n → St → FinDist K Ah}
    (hh : ∀ h, IsPolicy (F.humanMenu h) (πh h)) : F.IsJoint (prodJoint πh) := by
  intro s hs
  refine ⟨FinDist.sequence_isProb _ fun d hd => ?_, fun as has => ?_⟩
  · obtain ⟨h, -, rfl⟩ := List.mem_map.1 hd
    exact (hh h s).2 (hF.humanMenu_ok s hs h).1
  · obtain ⟨hl, hc⟩ := FinDist.sequence_charges _ as has
    have hl' : as.length = n := by simpa using hl
    refine ⟨hl', hl'.le, fun h a ha => ?_⟩
    refine (hh h s).1 a (hc h.val (πh h s) a ?_ ha)
    have hlt : h.val < (List.finRange n).length := by simp
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt, List.getElem_finRange]
    simp

end RoundForm

/-! ### The interpretation: movers, actions, states, information -/

/-- the movers of the interpreted game form: the robot, the humans, chance.  There is one event
type per mover, so this is also the type of event types. -/
inductive RoundMover (n : ℕ) : Type
  | robot
  | human (h : Fin n)
  | chance
  deriving DecidableEq

/-- the actions of the interpreted game form (the core has one action type for all movers, L3) -/
inductive RoundAct (Ar Ah : Type) : Type
  | r (a : Ar)
  | h (a : Ah)
  | go
  deriving DecidableEq

/-- the states of the interpreted game form: a state of the paper at the start of a round, or
inside a round, with the robot's action and the actions of the humans who have moved -/
inductive RoundState (St Ar Ah : Type) : Type
  | round (s : St)
  | mid (s : St) (ar : Ar) (as : List Ah)
  deriving DecidableEq

namespace RoundState

variable {n : ℕ} {St Ar Ah : Type}

/-- the state of the paper in which the round began -/
def base : RoundState St Ar Ah → St
  | round s => s
  | mid s _ _ => s

/-- the number of sub-moves made in the round -/
def stage : RoundState St Ar Ah → ℕ
  | round _ => 0
  | mid _ _ as => as.length + 1

/-- the humans' sub-moves recorded in a state -/
def subs : RoundState St Ar Ah → List Ah
  | round _ => []
  | mid _ _ as => as

/-- **the information map with the own sub-move** (`info'` in the specification): human `k` sees
the state in which the round began and, once it has moved, its own action; the robot and chance
see the state in which the round began -/
def info : RoundMover n → RoundState St Ar Ah → St × Option Ah
  | .human k, y => (y.base, y.subs[k.val]?)
  | _, y => (y.base, none)

/-- a sub-move of one human changes no other human's information -/
theorem info_hidden (k : Fin n) (s : St) (ar : Ar) (as : List Ah) (ah : Ah)
    (hk : k.val ≠ as.length) :
    info (.human k) (mid s ar (as ++ [ah])) = info (.human k) (mid s ar as) := by
  simp only [info, subs, base, Prod.mk.injEq, true_and]
  rcases Nat.lt_or_gt_of_ne hk with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- the robot and chance learn nothing inside a round, and nobody learns the robot's action -/
theorem info_no_robot_action (i : RoundMover n) (s : St) (ar ar' : Ar) (as : List Ah) :
    info i (mid s ar as) = info i (mid s ar' as) := by
  cases i <;> rfl

/-- the tuple of the humans' information states determines the state in which the round began and
the recorded sub-moves -/
theorem info_tuple_determines (k₀ : Fin n) (y y' : RoundState St Ar Ah)
    (hy : y.subs.length ≤ n) (hy' : y'.subs.length ≤ n)
    (h : ∀ k : Fin n, info (.human k) y = info (.human k) y') :
    y.base = y'.base ∧ y.subs = y'.subs := by
  refine ⟨(Prod.mk.inj (h k₀)).1, List.ext_getElem? fun i => ?_⟩
  by_cases hi : i < n
  · exact (Prod.mk.inj (h ⟨i, hi⟩)).2
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end RoundState

/-! ### The interpretation: the game form, profiles and joint laws -/

/-- every sub-list of the entries of `as` at the indices below `n` is `as`, if `as` is not longer
than `n` -/
theorem filterMap_range_getElem? {α : Type} : ∀ (n : ℕ) (as : List α), as.length ≤ n →
    (List.range n).filterMap (fun i => as[i]?) = as
  | 0, as, h => by
      have : as = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
      simp [this]
  | n+1, as, h => by
      rw [List.range_succ, List.filterMap_append]
      by_cases hl : as.length ≤ n
      · rw [filterMap_range_getElem? n as hl]; simp [List.getElem?_eq_none hl]
      · have hlen : as.length = n + 1 := by omega
        obtain ⟨bs, b, rfl⟩ : ∃ bs b, as = bs ++ [b] := by
          rcases List.eq_nil_or_concat as with h0 | ⟨bs, b, h1⟩
          · simp [h0] at hlen
          · exact ⟨bs, b, by simpa using h1⟩
        have hb : bs.length = n := by simpa using hlen
        have h1 : (List.range n).filterMap (fun i => (bs ++ [b])[i]?)
            = (List.range n).filterMap (fun i => bs[i]?) := by
          apply List.filterMap_congr
          intro i hi
          rw [List.getElem?_append_left (by rw [hb]; exact List.mem_range.1 hi)]
        rw [h1, filterMap_range_getElem? n bs (le_of_eq hb)]
        simp [← hb]

theorem filterMap_finRange_getElem? {α : Type} (n : ℕ) (as : List α) (h : as.length ≤ n) :
    (List.finRange n).filterMap (fun j => as[j.val]?) = as := by
  have e : (List.finRange n).filterMap (fun j => as[j.val]?)
      = ((List.finRange n).map Fin.val).filterMap (fun i => as[i]?) := by
    rw [List.filterMap_map]; rfl
  have r : (List.finRange n).map Fin.val = List.range n := by simp
  rw [e, r]
  exact filterMap_range_getElem? n as h

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **the signature of the interpreted game form** (`sig2` in the specification): an information
state is the state of the paper in which the round began and the mover's own sub-move of the
round, if it has made one; a menu reads the first component -/
@[reducible] def sig (F : RoundForm n St Ar Ah K) : GameSig where
  M := RoundMover n
  E := RoundMover n
  B := St × Option Ah
  A := RoundAct Ar Ah
  kind := fun
    | .chance => Kind.chance
    | _ => Kind.player
  owner := id
  menu := fun
    | .robot, b => (F.robotMenu b.1).map RoundAct.r
    | .human h, b => (F.humanMenu h b.1).map RoundAct.h
    | .chance, _ => [RoundAct.go]

/-- a state inside a round is *valid* if its round began in a state that is not terminal and the
recorded actions are actions of the menus.  Only valid states have a draw, so the laws of the
paper's form, which speak of the actions of the menus only, give the laws of the game form. -/
def validMid (F : RoundForm n St Ar Ah K) (s : St) (ar : Ar) (as : List Ah) : Bool :=
  !F.terminal s && decide (ar ∈ F.robotMenu s) && F.okPrefix s as

/-- **The paper's stochastic game form as an event game form** (plan Section 5.6): from the start
of a round the robot moves, then each human in turn, then chance lands by the transition kernel.
Every sub-move records its action; a human's information state records its own sub-move
(`RoundState.info`); only the landing is a waypoint.  The landing, which ends the round, has the
duration 1 and the sub-moves before it take no time (`notes/model-design.md`, Section 2.11): the
paper counts time in rounds, so every round has the duration 1. -/
def toGame [Semiring K] (F : RoundForm n St Ar Ah K) :
    EventGameForm F.sig (RoundState St Ar Ah) K where
  info := RoundState.info
  pre := fun
    | .round s =>
        if F.terminal s then FinDist.zero else FinDist.pure (RoundMover.robot, .round s)
    | .mid s ar as =>
        if F.validMid s ar as then
          if h : as.length < n then FinDist.pure (RoundMover.human ⟨as.length, h⟩, .mid s ar as)
          else FinDist.pure (RoundMover.chance, .mid s ar as)
        else FinDist.zero
  land := fun e y a =>
    match e, y, a with
    | .robot, .round s, .r ar => FinDist.pure (.mid s ar [])
    | .human _, .mid s ar as, .h ah => FinDist.pure (.mid s ar (as ++ [ah]))
    | .chance, .mid s ar as, .go => (F.trans s ar as).map RoundState.round
    | _, _, _ => FinDist.zero
  hold := fun m => if m.e = RoundMover.chance then WaitLaw.fixed 1 else WaitLaw.none
  wp := fun e _ => decide (e = RoundMover.chance)
  rank := fun
    | .round s => (n + 2) * F.rank s + (n + 1)
    | .mid s _ as => (n + 2) * F.rank s + (n - as.length)

/-- the move that ends a round has the duration 1 -/
theorem toGame_hold_waypoint [Semiring K] (F : RoundForm n St Ar Ah K)
    (m : Move F.sig (RoundState St Ar Ah)) (h : F.toGame.wp m.e m.y = true) :
    F.toGame.hold m = WaitLaw.fixed 1 := by
  have : m.e = RoundMover.chance := by simpa [toGame] using h
  simp [toGame, this]

/-- the sub-moves before it take no time -/
theorem toGame_hold_sub [Semiring K] (F : RoundForm n St Ar Ah K)
    (m : Move F.sig (RoundState St Ar Ah)) (h : F.toGame.wp m.e m.y = false) :
    F.toGame.hold m = WaitLaw.none := by
  have : m.e ≠ RoundMover.chance := by simpa [toGame] using h
  simp [toGame, this]

/-- the law of the waiting time of every move of the image is well-formed -/
theorem toGame_hold_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (m : Move F.sig (RoundState St Ar Ah)) :
    (F.toGame.hold m).WF := by
  by_cases h : m.e = RoundMover.chance
  · simp only [toGame, h, ite_true]; exact WaitLaw.fixed_wf zero_le_one
  · simp only [toGame, h, ite_false]; exact WaitLaw.none_wf

/-- **Statement 1, continued.**  The sub-moves of the image are instantaneous, with no
hypothesis. -/
theorem toGame_instantSubmoves [Semiring K] (F : RoundForm n St Ar Ah K) :
    F.toGame.InstantSubmoves := by
  intro m hm hwp
  refine ⟨toGame_hold_sub F m hwp, ?_⟩
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨-, -, hland⟩ := hm
  intro p hp
  simp only at hland hwp hp ⊢
  have hdst : ∃ s ar as, dst = RoundState.mid s ar as := by
    obtain ⟨w, hw, -⟩ := hland
    cases e with
    | chance => simp [toGame] at hwp
    | robot =>
      cases y <;> cases a <;>
        simp [toGame, FinDist.pure, FinDist.zero] at hw
      exact ⟨_, _, _, hw.1⟩
    | human h =>
      cases y <;> cases a <;>
        simp [toGame, FinDist.pure, FinDist.zero] at hw
      exact ⟨_, _, _, hw.1⟩
  obtain ⟨s, ar, as, rfl⟩ := hdst
  obtain ⟨w, hw, -⟩ := hp
  simp only [toGame] at hw
  split_ifs at hw <;> simp [FinDist.pure, FinDist.zero] at hw <;> exact hw.1 ▸ rfl

/-- **A robot policy and one policy per human, as a profile** of the interpreted game form: an
individual policy reads the first component of the information state -/
def toProfile [One K] (F : RoundForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) : Profile F.sig K := fun e b =>
  match e with
  | .robot => (πr b.1).map RoundAct.r
  | .human h => (πh h b.1).map RoundAct.h
  | .chance => FinDist.pure RoundAct.go

/-- **Statement 2.**  Policies on the menus are carried to a profile that is a policy. -/
theorem toProfile_isPolicy [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) {πr : St → FinDist K Ar} {πh : Fin n → St → FinDist K Ah}
    (hr : IsPolicy F.robotMenu πr) (hh : ∀ h, IsPolicy (F.humanMenu h) (πh h)) :
    (F.toProfile πr πh).IsPolicy := by
  refine ⟨fun e b a ha => ?_, fun e b hne => ?_⟩
  · cases e with
    | robot =>
      obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map.2 ⟨a', (hr b.1).1 a' ha', rfl⟩
    | human h =>
      obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map.2 ⟨a', (hh h b.1).1 a' ha', rfl⟩
    | chance =>
      rw [FinDist.Charges.of_pure ha]
      exact List.mem_singleton.2 rfl
  · cases e with
    | robot => exact ((hr b.1).2 fun h0 => hne (by simp [h0])).map _
    | human h => exact ((hh h b.1).2 fun h0 => hne (by simp [h0])).map _
    | chance => exact FinDist.isProb_pure _

/-! #### A joint law of the humans as a policy that reads the tuple of information states -/

/-- the sub-moves that a tuple of information states records, in the order of the humans -/
def recorded (F : RoundForm n St Ar Ah K) (t : F.sig.M → Option F.sig.B) : List Ah :=
  (List.finRange n).filterMap fun j => (t (RoundMover.human j)).bind Prod.snd

/-- **a joint law per state, as a policy of the humans**: human `k` draws from the conditional law
of entry `k` given the recorded sub-moves -/
def toInfoPolicy [DivisionRing K] [DecidableEq K] (F : RoundForm n St Ar Ah K)
    (ν : St → FinDist K (List Ah)) : InfoPolicy F.sig K := fun e t =>
  match e with
  | .human k =>
      match t (RoundMover.human k) with
      | some b => (FinDist.condNext (ν b.1) (F.recorded t) (F.humanMenu k b.1)).map RoundAct.h
      | none => FinDist.zero
  | _ => FinDist.zero

end RoundForm

/-- the believed players of the Round domain: all players but the robot -/
abbrev roundBelieved {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar]
    [DecidableEq Ah] (F : RoundForm n St Ar Ah K) : F.sig.M → Bool :=
  believed F.sig fun i => decide (i = RoundMover.robot)

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- at a state of a round with `as.length ≤ n`, the tuple of the humans' information states
records exactly the sub-moves made -/
theorem recorded_infoTuple [Semiring K] (F : RoundForm n St Ar Ah K) (s : St) (ar : Ar)
    (as : List Ah) (has : as.length ≤ n) :
    F.recorded (F.toGame.infoTuple (roundBelieved F) (RoundState.mid s ar as)) = as := by
  unfold recorded
  have hb : ∀ j : Fin n, roundBelieved F (RoundMover.human j) = true := fun j => by
    simp [believed]
  have step : ∀ j : Fin n, (F.toGame.infoTuple (roundBelieved F) (RoundState.mid s ar as)
      (RoundMover.human j)).bind Prod.snd = as[j.val]? := fun j => by
    simp [EventGameForm.infoTuple, hb j, toGame, RoundState.info, RoundState.subs]
  simp only [step]
  exact filterMap_finRange_getElem? n as has

/-- **the hypothesis of the laws of the record**: at the draws of the humans the interpreted
policy is a probability -/
def ProbAtDraws [DivisionRing K] [DecidableEq K] [PartialOrder K] (F : RoundForm n St Ar Ah K)
    (ν : St → FinDist K (List Ah)) : Prop :=
  ∀ x p, (F.toGame.pre x).Charges p → roundBelieved F p.1 = true →
    (F.toGame.liftInfo (roundBelieved F) (F.toInfoPolicy ν) p.1 p.2).IsProb

/-- the interpreted policy is on the menu at every pair of a human's event type and a state -/
theorem toInfoPolicy_onMenu [DivisionRing K] [DecidableEq K] (F : RoundForm n St Ar Ah K)
    (ν : St → FinDist K (List Ah)) (e : F.sig.E) (he : roundBelieved F e = true)
    (y : RoundState St Ar Ah) (a : F.sig.A)
    (ha : (F.toGame.liftInfo (roundBelieved F) (F.toInfoPolicy ν) e y).Charges a) :
    a ∈ F.toGame.menuAt e y := by
  cases e with
  | robot => simp [believed] at he
  | chance => simp [believed] at he
  | human k =>
    have hb : roundBelieved F (RoundMover.human k) = true := he
    simp only [EventGameForm.liftInfo, EventGameForm.infoTuple, toInfoPolicy, hb, ite_true] at ha
    obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
    exact List.mem_map.2 ⟨a', FinDist.condNext_charges_mem ha', rfl⟩

/-- given `ProbAtDraws`, the interpreted policy is a policy on the believed players -/
theorem toInfoPolicy_isPolicyOn [DivisionRing K] [DecidableEq K] [PartialOrder K]
    (F : RoundForm n St Ar Ah K) {ν : St → FinDist K (List Ah)} (h : F.ProbAtDraws ν) :
    (F.toInfoPolicy ν).IsPolicyOn F.toGame (roundBelieved F) :=
  ⟨fun e he y a ha => toInfoPolicy_onMenu F ν e he y a ha, fun x p hp hg _ => h x p hp hg⟩

end RoundForm

/-! ### The model: the form with the data that the metrics read -/

/-- **A model of the Round domain, as a type**: the paper's stochastic game form with the goal
sets, the two kinds of believed behaviour of the humans, and the weight on the states.  The
robot's policy is not part of the model; it is the parameter of decision 13. -/
structure RoundModel (n : ℕ) (St Ar Ah Γ K : Type) extends RoundForm n St Ar Ah K where
  /-- the labels of the goal set `𝒢_h` of each human -/
  goals : Fin n → List Γ
  /-- the set of states of each goal label: a reach goal -/
  target : Γ → St → Bool
  /-- `π_H(g_h)`: the joint law of the humans' joint action, per state, while `h` has the goal
  `g` (rulings 4 and 22) -/
  cond : Fin n → Γ → St → FinDist K (List Ah)
  /-- `π⁰_H`: the joint law of the humans' joint action, per state, when no goal is conditioned
  on -/
  joint : St → FinDist K (List Ah)
  /-- the model's weight on its states (ruling 25); its default is the counting measure -/
  weight : FinDist K St

/-- the counting measure on a list of states: the default weight of a model of the Round
domain -/
def countingWeight {St K : Type} [One K] (states : List St) : FinDist K St :=
  ⟨states.map fun s => (s, 1)⟩

/-- the law of the actions of the humans other than `h`: entry `h` of the joint action is left
out -/
def dropHuman {n : ℕ} {Ah K : Type} (h : Fin n) (d : FinDist K (List Ah)) :
    FinDist K (List Ah) :=
  d.map fun as => as.eraseIdx h.val

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **The laws of a model of the Round domain**, with the coverage condition (G1).  Nothing is
asked of `weight`. -/
structure WF [Semiring K] [PartialOrder K] (M : RoundModel n St Ar Ah Γ K) : Prop where
  /-- the laws of the form -/
  form : M.toRoundForm.WF
  /-- no goal label of a human is listed twice -/
  goals_nodup : ∀ h, (M.goals h).Nodup
  /-- the believed behaviour under every listed goal is a joint law -/
  cond_joint : ∀ h, ∀ g ∈ M.goals h, M.toRoundForm.IsJoint (M.cond h g)
  /-- so is the believed behaviour when no goal is conditioned on -/
  joint_joint : M.toRoundForm.IsJoint M.joint
  /-- **coverage (G1)**: every state lies in a goal of every human -/
  coverage : ∀ h s, ∃ g ∈ M.goals h, M.target g s = true

/-- **the humans other than `h` do not react to the goal of `h`** -/
def OthersIgnoreGoal [Semiring K] (M : RoundModel n St Ar Ah Γ K) (h : Fin n) : Prop :=
  ∀ g ∈ M.goals h, ∀ g' ∈ M.goals h, ∀ s, M.terminal s = false →
    (dropHuman h (M.cond h g s)).toFinsupp = (dropHuman h (M.cond h g' s)).toFinsupp

/-- **the humans other than `h` behave as under the law that is not conditioned** -/
def OthersAsJoint [Semiring K] (M : RoundModel n St Ar Ah Γ K) (h : Fin n) : Prop :=
  ∀ g ∈ M.goals h, ∀ s, M.terminal s = false →
    (dropHuman h (M.cond h g s)).toFinsupp = (dropHuman h (M.joint s)).toFinsupp

theorem OthersAsJoint.ignoreGoal [Semiring K] {M : RoundModel n St Ar Ah Γ K} {h : Fin n}
    (hM : M.OthersAsJoint h) : M.OthersIgnoreGoal h :=
  fun g hg g' hg' s hs => (hM g hg s hs).trans (hM g' hg' s hs).symm

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **the record of a model of the Round domain**: the robot is the modeller's own mover; the
relevant humans are the `n` humans at every state; every goal is a listed state-set goal with
the volume 1, attained at the start of a round, and its aim is the goal; a joint law becomes a
policy that reads the tuple of the humans' information states -/
def toHumanModel [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K) :
    HumanModel M.toRoundForm.sig (GoalSet Γ Γ (RoundState St Ar Ah) K) Γ
      (RoundState St Ar Ah) K where
  own := fun i => decide (i = RoundMover.robot)
  relevant := fun _ => (List.finRange n).map RoundMover.human
  goals := fun i =>
    match i with
    | .human h => GoalSet.listed (M.goals h)
        (fun g x => decide (x.stage = 0) && M.target g x.base) fun _ => 1
    | _ => GoalSet.listed [] (fun _ _ => false) fun _ => 1
  cond := fun i g =>
    match i with
    | .human h => M.toRoundForm.toInfoPolicy (M.cond h g)
    | _ => M.toRoundForm.toInfoPolicy M.joint
  joint := M.toRoundForm.toInfoPolicy M.joint
  weight := fun _ => 1

/-- **the world model of a model of the Round domain**: the interpreted form, and the weight of
the model on the states at which a round starts.  Every round has the duration 1, by the field
`hold` of `toGame`. -/
def toWorld [Semiring K] (M : RoundModel n St Ar Ah Γ K) :
    WorldModel M.toRoundForm.sig (RoundState St Ar Ah) K :=
  { M.toRoundForm.toGame with importance := M.weight.map RoundState.round }

example [Semiring K] (M : RoundModel n St Ar Ah Γ K) :
    M.toWorld.toEventGameForm = M.toRoundForm.toGame ∧
      M.toWorld.importance = M.weight.map RoundState.round :=
  ⟨rfl, rfl⟩

/-- **Statement 3 (the flat case).**  Every goal of the record has the volume 1. -/
theorem toHumanModel_unweighted [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K) :
    M.toHumanModel.Unweighted := by
  intro x h hh g _
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
  rfl

/-- **the Round domain is unweighted** (ruling 58): every mover of the record has the weight 1 -/
theorem toHumanModel_unitWeights [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K) :
    M.toHumanModel.UnitWeights :=
  fun _ _ _ => rfl

/-- **Statement 3 (the laws of the record)**, given that the interpreted joint laws are
probabilities at the draws of the humans (`RoundForm.ProbAtDraws`). -/
theorem toHumanModel_wf [Field K] [DecidableEq K] [PartialOrder K]
    (M : RoundModel n St Ar Ah Γ K) (hj : M.toRoundForm.ProbAtDraws M.joint)
    (hc : ∀ h, ∀ g ∈ M.goals h, M.toRoundForm.ProbAtDraws (M.cond h g)) :
    M.toHumanModel.WF M.toRoundForm.toGame GoalSet.toGoalFamily where
  own_player := fun i hi => by
    have : i = RoundMover.robot := by simpa [toHumanModel] using hi
    subst this; rfl
  relevant_nodup := fun _ =>
    (List.nodup_finRange n).map fun a b h => by cases h; rfl
  relevant_believed := fun _ h hh => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    simp [HumanModel.believed, believed, toHumanModel]
  joint_isPolicy := M.toRoundForm.toInfoPolicy_isPolicyOn hj
  cond_isPolicy := fun _ h hh g hg a ha => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    have hg' : g ∈ M.goals j := hg
    have ha' : a = g := by simpa [toHumanModel, GoalSet.listed] using ha
    subst ha'
    exact M.toRoundForm.toInfoPolicy_isPolicyOn (hc j a hg')

end RoundModel

/-! ### The representation as a predicate -/

/-- **The Round domain as a predicate** on a world model and a record of state-set goals: the
EMPO paper's setting under its coverage condition.  `r` is the robot, `humans` the list of the
players of a round in the order of their sub-moves, and `stage x` the number of sub-moves made in
the round of `x` (0 at the start of a round).  The clauses on the round speak of charged draws
and of moves only.  No clause speaks of discounting: a discount factor is a parameter of a
metric, not of the domain. -/
structure IsRound {S : GameSig} {Γ X K : Type} [Semiring K] [PartialOrder K]
    (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (r : S.M)
    (humans : List S.M) (stage : X → ℕ) : Prop where
  /-- the game form is well-formed -/
  gameWF : W.toEventGameForm.WF
  /-- the laws of the record (its joint policies are policies at the draws) and of its goal sets -/
  dataWF : H.WF W.toEventGameForm GoalSet.toGoalFamily ∧ ∀ h ∈ humans, (H.goals h).WF
  /-- the flat case: every goal has the volume 1 -/
  flat : H.Unweighted
  /-- **unweighted players**: every counted player stands for one human (ruling 58) -/
  unitWeights : H.UnitWeights
  /-- the robot is the modeller's one own mover -/
  robot : ∀ i, H.own i = true ↔ i = r
  /-- who counts: the players of a round, at every state -/
  relevant_eq : ∀ x, H.relevant x = humans
  /-- finitely many goals: the goal set of every human is listed -/
  listed : ∀ h ∈ humans, ∃ (goals : List Γ) (target : Γ → X → Bool) (volume : Γ → K),
    H.goals h = GoalSet.listed goals target volume
  /-- a draw does not change the state -/
  draw_same : ∀ x p, (W.pre x).Charges p → p.2 = x
  /-- a round has one move of the robot, one of each human and one of chance -/
  stage_le : ∀ x p, (W.pre x).Charges p → stage x ≤ humans.length + 1
  /-- the robot moves first -/
  owner_robot : ∀ x p, (W.pre x).Charges p → stage x = 0 → S.owner p.1 = r
  /-- then the humans, in the listed order -/
  owner_human : ∀ x p, (W.pre x).Charges p → ∀ k, stage x = k + 1 → k < humans.length →
    humans[k]? = some (S.owner p.1)
  /-- then chance -/
  owner_chance : ∀ x p, (W.pre x).Charges p → stage x = humans.length + 1 →
    S.kind (S.owner p.1) = Kind.chance
  /-- only the landing of chance is a waypoint -/
  wp_iff : ∀ x p, (W.pre x).Charges p → (W.wp p.1 p.2 = true ↔ stage x = humans.length + 1)
  /-- a move leads to the next stage, and the landing of chance to the start of a round -/
  stage_next : ∀ m, W.IsMove m →
    stage m.dst = if stage m.src = humans.length + 1 then 0 else stage m.src + 1
  /-- **a state that everyone observes at each round** -/
  observed : ∀ i x x', stage x = 0 → stage x' = 0 → W.info i x = W.info i x' → x = x'
  /-- **simultaneous moves**: inside a round nobody but the owner of a sub-move learns anything
  from it (this admits forms with and without the record of the own sub-move) -/
  hidden : ∀ i m, W.IsMove m → W.wp m.e m.y = false → i ≠ S.owner m.e →
    W.info i m.dst = W.info i m.src
  /-- the goals are reach goals -/
  reach : ∀ h ∈ humans, ∀ g, (H.goals h).carrier g →
    ∃ t, (H.goals h).meaning g = Meaning.reach t
  /-- **coverage (G1)**: every state at the start of a round lies in a goal of every human -/
  coverage : ∀ h ∈ humans, ∀ x, stage x = 0 →
    ∃ g, (H.goals h).carrier g ∧ ∃ t, (H.goals h).meaning g = Meaning.reach t ∧ t x = true
  /-- **time**: a move that ends a round has the duration 1, every other move takes no time -/
  time : ∀ m, W.IsMove m → W.hold m = if W.wp m.e m.y then WaitLaw.fixed 1 else WaitLaw.none

/-- **Membership in the Round domain**: the witnesses are the robot, the players of a round and
the stage map. -/
def InRoundDomain {S : GameSig} {Γ X K : Type} [Semiring K] [PartialOrder K]
    (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) : Prop :=
  ∃ r humans stage, IsRound W H r humans stage

/-! ### Statements without proof: the map into the domain, and the correspondence -/

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **Statement 1.**  The image of a well-formed form is a well-formed event game form. -/
theorem toGame_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) : F.toGame.WF := by
  sorry

/-- **Statement 1, continued.**  Every play ends with a waypoint move. -/
theorem toGame_waypointBeforeEnd [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) : F.toGame.WaypointBeforeEnd := by
  sorry

/-- **The open obligation between `IsJoint` and the laws of the record**
(`notes/model-design.md`, Sections 8.2 and 11.2): at every draw of a human's sub-move the
conditional law of a joint law is a probability. -/
theorem probAtDraws_of_isJoint [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) {ν : St → FinDist K (List Ah)}
    (hν : F.IsJoint ν) : F.ProbAtDraws ν := by
  sorry

/-- **Statement 4: the correspondence at the level of the waypoint chain** (plan task 3.1, point
(f)).  The robot follows its policy and the humans a joint law.  From the start of a round at a
state that is not terminal, the kernel of the waypoint chain of the image, with the weight of
every move given by a weight function `δ` on laws of waiting times that gives no wait the weight
1, is the weight of the duration 1 times the image of the paper's law of the next state.  The
humans' part `πh` of the profile is not read: the humans are believed players. -/
theorem toGame_nextWaypointAt [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    {πr : St → FinDist K Ar} (hr : IsPolicy F.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    {ν : St → FinDist K (List Ah)} (hν : F.IsJoint ν) (s : St) :
    F.toGame.nextWaypointAt (F.toGame.weight δ)
        (F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
          (F.toInfoPolicy ν)) (RoundState.round s)
      = if F.terminal s then 0
        else δ (WaitLaw.fixed 1) • ((F.stepLaw πr ν s).map RoundState.round).toFinsupp := by
  sorry

end RoundForm

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **Statement 3, continued: the image lies in the domain.**  The witnesses are the robot, the
humans in their order and the number of sub-moves made.  Its clause on the laws of the record
needs `RoundForm.probAtDraws_of_isJoint`. -/
theorem toGame_isRound [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : RoundModel n St Ar Ah Γ K) (hM : M.WF) :
    IsRound M.toWorld M.toHumanModel RoundMover.robot ((List.finRange n).map RoundMover.human)
      RoundState.stage := by
  sorry

/-- the image of a well-formed model is a member of the Round domain -/
theorem toGame_inRoundDomain [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : RoundModel n St Ar Ah Γ K) (hM : M.WF) : InRoundDomain M.toWorld M.toHumanModel :=
  ⟨_, _, _, M.toGame_isRound hM⟩

end RoundModel

/-! ### Examples -/

namespace RoundExample

/-- two humans who both choose `true` with probability 1/2 and both `false` with probability
1/2 (the example of Section 3.1 of the specification; `true` stands for L) -/
def bothSame : FinDist ℚ (List Bool) := ⟨[([true, true], 1/2), ([false, false], 1/2)]⟩

/-- two humans who choose unlike: (L, R) or (R, L) with probability 1/2 each -/
def bothUnlike : FinDist ℚ (List Bool) := ⟨[([true, false], 1/2), ([false, true], 1/2)]⟩

example : (FinDist.condNext bothSame [] [true, false]).entries = [(true, 1/2), (false, 1/2)] := by
  decide +kernel
example : (FinDist.condNext bothSame [true] [true, false]).entries = [(true, 1), (false, 0)] := by
  decide +kernel
example :
    (FinDist.condNext bothSame [false] [true, false]).entries = [(true, 0), (false, 1)] := by
  decide +kernel

/-- the two laws give the other human the same law: 1/2, 1/2 -/
example : (dropHuman (0 : Fin 2) bothSame).toFinsupp
    = (dropHuman (0 : Fin 2) bothUnlike).toFinsupp := by
  ext l
  simp [dropHuman, bothSame, bothUnlike, FinDist.toFinsupp, FinDist.map, FinDist.expect,
    add_comm]

example (s t : Fin 3) : (countingWeight (K := ℚ) [s, t]).entries = [(s, 1), (t, 1)] := rfl

/-- one robot and one human; from state 0 each chooses a side; state 1 is reached with
probability 2/3 if the sides agree and 1/3 otherwise, state 2 with the rest; 1 and 2 are
terminal -/
def form : RoundForm 1 (Fin 3) Bool Bool ℚ where
  terminal := fun s => decide (s ≠ 0)
  robotMenu := fun _ => [false, true]
  humanMenu := fun _ _ => [false, true]
  trans := fun _ ar as =>
    if as = [ar] then ⟨[(1, 2 / 3), (2, 1 / 3)]⟩ else ⟨[(1, 1 / 3), (2, 2 / 3)]⟩
  rank := fun s => if s = 0 then 1 else 0

/-- the image of `form` -/
def game : EventGameForm form.sig (RoundState (Fin 3) Bool Bool) ℚ :=
  form.toGame

/-- the robot mixes evenly -/
def robotPol : Fin 3 → FinDist ℚ Bool := fun _ => ⟨[(false, 1 / 2), (true, 1 / 2)]⟩

/-- the human chooses the first side with probability 2/3 -/
def humanPol : Fin 1 → Fin 3 → FinDist ℚ Bool := fun _ _ => ⟨[(false, 2 / 3), (true, 1 / 3)]⟩

/-- the paper's law of the next state from state 0: states 1 and 2 with probability 1/2 each -/
theorem stepLaw_zero : (form.stepLaw robotPol (prodJoint humanPol) 0).toFinsupp
    = (⟨[(1, 1 / 2), (2, 1 / 2)]⟩ : FinDist ℚ (Fin 3)).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

/-- **the map does what statement 4 says, in this example**: the path law of the image from the
start of the round, under the closed policy (the robot follows its policy, the human the
interpreted joint law), read at the state in which play ends, is the image of the paper's law of
the next state (the example has one round, so the play ends at the next waypoint) -/
theorem pathLaw_eq_stepLaw :
    ((game.pathLawFrom
        (game.closeWith (fun i => decide (i = RoundMover.robot))
          (form.toProfile robotPol humanPol) (form.toInfoPolicy (prodJoint humanPol)))
        (RoundState.round 0)).map (EventGameForm.endState (RoundState.round 0))).toFinsupp
      = ((form.stepLaw robotPol (prodJoint humanPol) 0).map RoundState.round).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

/-- every move from the listed states lands later in the list and lowers the rank (the check of
the table evaluator, here a test of the rank of the image) -/
theorem game_closed :
    game.closedB
      [.round 0, .mid 0 false [], .mid 0 true [], .mid 0 false [false], .mid 0 false [true],
        .mid 0 true [false], .mid 0 true [true], .round 1, .round 2] = true := by
  decide +kernel

/-- two humans, to test the order of their sub-moves: the transition kernel is not symmetric in
the two humans' actions -/
def form2 : RoundForm 2 (Fin 3) Bool Bool ℚ where
  terminal := fun s => decide (s ≠ 0)
  robotMenu := fun _ => [false, true]
  humanMenu := fun _ _ => [false, true]
  trans := fun _ ar as =>
    if as = [true, false] then ⟨[(1, 3 / 4), (2, 1 / 4)]⟩
    else if as = [ar, ar] then ⟨[(1, 1 / 2), (2, 1 / 2)]⟩
    else ⟨[(1, 1 / 5), (2, 4 / 5)]⟩
  rank := fun s => if s = 0 then 1 else 0

/-- the image of `form2` -/
def game2 : EventGameForm form2.sig (RoundState (Fin 3) Bool Bool) ℚ :=
  form2.toGame

/-- the two humans play differently -/
def humanPol2 : Fin 2 → Fin 3 → FinDist ℚ Bool := fun h _ =>
  if h = 0 then ⟨[(false, 2 / 3), (true, 1 / 3)]⟩ else ⟨[(false, 1 / 4), (true, 3 / 4)]⟩

/-- the same comparison with two humans -/
theorem pathLaw_eq_stepLaw2 :
    ((game2.pathLawFrom
        (game2.closeWith (fun i => decide (i = RoundMover.robot))
          (form2.toProfile robotPol humanPol2) (form2.toInfoPolicy (prodJoint humanPol2)))
        (RoundState.round 0)).map (EventGameForm.endState (RoundState.round 0))).toFinsupp
      = ((form2.stepLaw robotPol (prodJoint humanPol2) 0).map RoundState.round).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

/-- the law of the next state with two humans, as a number: state 1 has probability 37/120 -/
theorem stepLaw2_zero : (form2.stepLaw robotPol (prodJoint humanPol2) 0).toFinsupp
    = (⟨[(1, 37 / 120), (2, 83 / 120)]⟩ : FinDist ℚ (Fin 3)).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

/-- **a correlated joint law**: the two humans choose alike, (L, L) or (R, R) with probability
1/2 each, which no product gives; the path law of the image under the interpreted joint law is
again the image of the step law (the chain rule, in this example) -/
theorem pathLaw_eq_stepLaw_bothSame :
    ((game2.pathLawFrom
        (game2.closeWith (fun i => decide (i = RoundMover.robot))
          (form2.toProfile robotPol humanPol2) (form2.toInfoPolicy fun _ => bothSame))
        (RoundState.round 0)).map (EventGameForm.endState (RoundState.round 0))).toFinsupp
      = ((form2.stepLaw robotPol (fun _ => bothSame) 0).map RoundState.round).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

end RoundExample

end SafeAgents
