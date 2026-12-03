import Trial.Power.Data
import Trial.Power.Waypoints

/-!
# Trial: the first domain in both representations (plan task 2.1 (b))

The specification is Section 6.2 of `notes/power-axiomatics.md`, amended with part (c) (its
Section 6.3) and by the user's ruling of 3 December 2026 on the discount factor.  The first domain
of the power strand is the EMPO paper's setting under its coverage condition (G1): discrete time
with steps of equal length, a state that everyone observes at each step, many humans and one
robot, finite and acyclic, goal sets that cover the states (plan decision 16).  It is written
twice here; Checkpoint 2 chooses one writing (question 13 of plan Section 10).  No metric is
defined.

## What is here

* **As a type.**  `SyncForm`, the paper's stochastic game form on the core's weighted lists, with
  its laws `SyncForm.WF`; `SyncModel`, the form with the goal sets and the goal-conditioned
  policies of the humans, with its laws `SyncModel.WF`, among them coverage (G1);
  `SyncForm.stepLaw`, the paper's law of the next state under a robot policy and one policy per
  human.  A joint action of the humans (`SyncForm.JointAction`) is a proposition, so the laws
  need no decidable equality; the Boolean check that the interpretation evaluates agrees with it
  (`SyncForm.okPrefix_iff`, proved).
* **The interpretation map.**  `SyncForm.sig`, `SyncForm.toGame`, `SyncForm.toProfile`,
  `SyncModel.toPowerData`: a round is the robot's move, each human's move in turn and the landing
  of chance; only the landing is a waypoint (plan Section 5.6).
* **As a predicate.**  `IsSync G D r stage` on an event game form with the data of part (a), for
  a robot `r` and a stage map; `InSyncDomain G D`.
* **No discount factor in the domain** (the user's ruling, 3 December 2026).  A discount factor
  is a parameter that may or may not occur in a power metric; it is neither a datum of a model
  nor a parameter of the domain.  `SyncForm` has no rates, and `IsSync` says nothing about the
  discount weights and the occupation kernel of an event game form: these fields are data that
  the first domain does not constrain and that its axioms do not mention.  "Steps of equal
  length" says only that time is discrete and every step counts alike.  The interpretation
  `SyncForm.toGame` must still fill these fields; it takes them as two arguments, the time model
  that it gives the image (see its docstring).
* **Statements.**
  1. `SyncForm.toGame_wf`, `toGame_instantSubmoves`, `toGame_waypointBeforeEnd`: the image is
     well-formed (`sorry`).
  2. `SyncForm.toProfile_legal`: policies on the menus go to a legal profile (proved).
  3. `SyncModel.toPowerData_wf` (`sorry`), `toPowerData_flat` (proved), `toGame_isSync`
     (`sorry`), `toGame_inSyncDomain` (from `toGame_isSync`): the image lies in the domain.
  4. `SyncForm.toGame_nextWaypointAt` (`sorry`): the correspondence at the level of the waypoint
     chain (plan task 3.1, point (f)).
* **Tests by evaluation** (`SyncExample`): with one human and with two humans whose actions the
  transition kernel treats differently, the path law of the image, read at the state in which
  play ends, is the image of `stepLaw`; and the rank of the image passes the check of the table
  evaluator.  These support statements 1 and 4; they do not prove them.

The statements marked `sorry` are left for Stage 3 (plan task 3.1).

## Awkward spots

* **States inside a round that no play reaches.**  `EventGameForm.WF` speaks of every state that
  has a charged draw, and the paper's laws speak of the actions of the menus only.  A state
  inside a round therefore has a draw only if it is valid (`SyncForm.validMid`): the recorded
  actions are actions of the menus.  The check costs decidable equality on states and actions.
* **The states of the image cannot be enumerated**, because a state inside a round holds a list
  of actions.  The Boolean checker of well-formedness (`EventGameForm.wfB`) needs an enumeration,
  so the well-formedness of an image comes from statement 1 and not from evaluation.
* **The signature depends on the model**, since the menus are part of the signature.  Two models
  have game forms of different types, and in the predicate representation an axiom quantifies
  over signatures and state types as well as over game forms.
* **Time data that the domain does not constrain.**  An event game form has discount weights and
  an occupation kernel.  `IsSync` leaves both free (the ruling above), so two members of the
  domain can differ in them alone, and `InstantSubmoves`, which says that the draws inside a
  round are not discounted, does not follow from membership; the image of the interpretation
  has it (`toGame_instantSubmoves`).  `WaypointBeforeEnd` does not follow either: a state inside
  a round may have no draw.
* **The predicate needs witnesses.**  "The start of a round" and the robot are not determined by
  an event game form in a way a statement can name, so `IsSync` takes them as arguments, and an
  axiom about a member of the domain takes them too.
* **One action type** (plan L3): the actions of the image are a sum type, and the landing kernel
  is zero at the combinations that mix the summands.
* **Goal-conditioned policies as profiles** (`GoalPolicy`): `SyncModel.toPowerData` must fill the
  parts of the other movers, which nobody reads; it uses `Profile.first`.
* **A correction to part (a)**, found here: `PowerData.WF` asked that a goal-conditioned policy
  be a legal profile.  Only the part of the human who holds the goal is read, and only that part
  is a policy in the paper's data, so the law now asks legality of that part
  (`Profile.LegalFor`).
* **The kernel of the waypoint chain is not computable** as defined (`nextWaypointAt` is a value
  of the reference solver), so statement 4 is tested through the path law, without discount.
-/

namespace SafeAgents

/-! ### An addition to the distributions -/

namespace FinDist

variable {K α : Type}

/-- **The product of a list of weighted lists**: the law of the list of independent draws, one
from each entry. -/
def sequence [One K] [Mul K] : List (FinDist K α) → FinDist K (List α)
  | [] => pure []
  | d :: ds => d.bind fun a => (sequence ds).map fun as => a :: as

end FinDist

/-! ### The representation as a type: the paper's stochastic game form -/

/-- **The EMPO paper's stochastic game form**, with one robot and `n` humans, on the core's
weighted lists.  All fields are data; the laws are `SyncForm.WF`.  As in the paper, the form has
no time and no discount factor: a discount factor is a parameter that may occur in a metric,
not a part of a model and not a parameter of the domain (the user's ruling, 3 December 2026). -/
structure SyncForm (n : ℕ) (St Ar Ah K : Type) where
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

namespace SyncForm

variable {n : ℕ} {St Ar Ah K : Type}

section Laws

variable (F : SyncForm n St Ar Ah K)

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

end Laws

/-- **The law of the next state** under a robot policy and one policy per human: the paper's
`s′ ∼ T(s, π)`, for a product of per-human policies (question C1). -/
def stepLaw [Semiring K] (F : SyncForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (s : St) : FinDist K St :=
  (πr s).bind fun ar =>
    (FinDist.sequence ((List.finRange n).map fun h => πh h s)).bind fun as => F.trans s ar as

end SyncForm

/-! ### The interpretation map -/

/-- the movers of the interpreted game form: the robot, the humans, chance.  There is one event
type per mover, so this is also the type of event types. -/
inductive SyncMover (n : ℕ) : Type
  | robot
  | human (h : Fin n)
  | chance
  deriving DecidableEq

/-- the actions of the interpreted game form (the core has one action type for all movers, L3) -/
inductive SyncAct (Ar Ah : Type) : Type
  | r (a : Ar)
  | h (a : Ah)
  | go
  deriving DecidableEq

/-- the states of the interpreted game form: a state of the paper at the start of a round, or
inside a round, with the robot's action and the actions of the humans who have moved -/
inductive SyncState (St Ar Ah : Type) : Type
  | round (s : St)
  | mid (s : St) (ar : Ar) (as : List Ah)
  deriving DecidableEq

namespace SyncState

variable {St Ar Ah : Type}

/-- the state of the paper in which the round began -/
def base : SyncState St Ar Ah → St
  | round s => s
  | mid s _ _ => s

/-- the number of sub-moves made in the round -/
def stage : SyncState St Ar Ah → ℕ
  | round _ => 0
  | mid _ _ as => as.length + 1

/-- a set of states of the paper, as a set of states at the start of a round -/
def lift (t : St → Bool) : SyncState St Ar Ah → Bool
  | round s => t s
  | mid _ _ _ => false

end SyncState

namespace SyncForm

variable {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- the signature of the interpreted game form: every mover observes the state of the paper in
which the round began, and nothing else -/
@[reducible] def sig (F : SyncForm n St Ar Ah K) : GameSig where
  M := SyncMover n
  E := SyncMover n
  B := St
  A := SyncAct Ar Ah
  kind := fun
    | .chance => Kind.chance
    | _ => Kind.player
  owner := id
  menu := fun
    | .robot, s => (F.robotMenu s).map SyncAct.r
    | .human h, s => (F.humanMenu h s).map SyncAct.h
    | .chance, _ => [SyncAct.go]

/-- a state inside a round is *valid* if its round began in a state that is not terminal and the
recorded actions are actions of the menus.  Only valid states have a draw, so the laws of the
paper's form, which speak of the actions of the menus only, give the laws of the game form. -/
def validMid (F : SyncForm n St Ar Ah K) (s : St) (ar : Ar) (as : List Ah) : Bool :=
  !F.terminal s && decide (ar ∈ F.robotMenu s) && F.okPrefix s as

/-- **The paper's stochastic game form as an event game form** (plan Section 5.6): from the start
of a round the robot moves, then each human in turn, then chance lands by the transition kernel.
Every sub-move records its action; only the landing is a waypoint; the first move of the round is
discounted by `factor` and the others are not, and a round occupies the state in which it
starts with `mass`.

`factor` and `mass` are the time model that the interpretation gives the image: the discount
weight and the occupation mass of one step at each rate.  They are not a part of the model and
not a parameter of the domain (the user's ruling, 3 December 2026); an event game form has
these fields, so the map must fill them.  They matter only where a formula of the framework at
a rate reads the discount weights of the image (the embedding theorem of plan task 3.1).  With
the scalars as rates, `factor := id` and `mass := fun _ => 1` is the case "one step, one unit":
the rate is then the discount factor of one step itself.  (The image is well-formed only where
`factor` lies between 0 and 1, and `toGame_wf` asks this at every rate; a statement that needs
well-formedness in this case takes for its rates a type of scalars between 0 and 1.) -/
def toGame [Semiring K] {Rate : Type} (F : SyncForm n St Ar Ah K) (factor mass : Rate → K) :
    EventGameForm F.sig (SyncState St Ar Ah) Rate K where
  info := fun _ x => x.base
  pre := fun
    | .round s =>
        if F.terminal s then FinDist.zero else FinDist.pure (SyncMover.robot, .round s)
    | .mid s ar as =>
        if F.validMid s ar as then
          if h : as.length < n then FinDist.pure (SyncMover.human ⟨as.length, h⟩, .mid s ar as)
          else FinDist.pure (SyncMover.chance, .mid s ar as)
        else FinDist.zero
  disc := fun ω x _ _ =>
    match x with
    | .round _ => factor ω
    | .mid _ _ _ => 1
  occ := fun ω x =>
    match x with
    | .round s => if F.terminal s then FinDist.zero else ⟨[(.round s, mass ω)]⟩
    | .mid _ _ _ => FinDist.zero
  land := fun e y a =>
    match e, y, a with
    | .robot, .round s, .r ar => FinDist.pure (.mid s ar [])
    | .human _, .mid s ar as, .h ah => FinDist.pure (.mid s ar (as ++ [ah]))
    | .chance, .mid s ar as, .go => (F.trans s ar as).map SyncState.round
    | _, _, _ => FinDist.zero
  wp := fun e _ => decide (e = SyncMover.chance)
  rank := fun
    | .round s => (n + 2) * F.rank s + (n + 1)
    | .mid s _ as => (n + 2) * F.rank s + (n - as.length)

/-- **A robot policy and one policy per human, as a profile** of the interpreted game form -/
def toProfile [One K] (F : SyncForm n St Ar Ah K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) : Profile F.sig K := fun e s =>
  match e with
  | .robot => (πr s).map SyncAct.r
  | .human h => (πh h s).map SyncAct.h
  | .chance => FinDist.pure SyncAct.go

end SyncForm

/-! ### The model: the form with the data that the metrics read -/

/-- **A model of the first domain, as a type**: the paper's stochastic game form with the goal
sets and the goal-conditioned policies of the humans.  The robot's policy is not part of the
model; it is the parameter of decision 13. -/
structure SyncModel (n : ℕ) (St Ar Ah Γ K : Type) extends SyncForm n St Ar Ah K where
  /-- the labels of the goal set `𝒢_h` of each human -/
  goals : Fin n → List Γ
  /-- the set of states of each goal label: a reach goal -/
  target : Γ → St → Bool
  /-- the goal-conditioned policy `π_h(s, g_h)` of each human -/
  humanPol : Fin n → Γ → St → FinDist K Ah

namespace SyncModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **The laws of a model of the first domain**, with the coverage condition (G1). -/
structure WF [Semiring K] [PartialOrder K] (M : SyncModel n St Ar Ah Γ K) : Prop where
  /-- the laws of the form -/
  form : M.toSyncForm.WF
  /-- no goal label of a human is listed twice -/
  goals_nodup : ∀ h, (M.goals h).Nodup
  /-- the goal-conditioned policies are policies on the menus -/
  pol : ∀ h, ∀ g ∈ M.goals h, IsPolicy (M.humanMenu h) (M.humanPol h g)
  /-- **coverage (G1)**: every state lies in a goal of every human -/
  coverage : ∀ h s, ∃ g ∈ M.goals h, M.target g s = true

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The data of part (a) for the interpreted game form**: the humans, the robot as the one AI
player, reach goals, the flat case.  A goal-conditioned policy is a profile of which only the
human's part is read; the other parts are filled with the first action of each menu. -/
def toPowerData [DivisionRing K] (M : SyncModel n St Ar Ah Γ K) :
    PowerData M.toSyncForm.sig Γ (SyncState St Ar Ah) K where
  humans := (List.finRange n).map SyncMover.human
  ai := fun i => decide (i = SyncMover.robot)
  goals := fun
    | .human h => M.goals h
    | _ => []
  spec :=
    { meaning := fun g => Meaning.reach (SyncState.lift (M.target g))
      weight := fun _ => 1 }
  avg := fun i _ =>
    match i with
    | .human h => FinDist.uniformOn (M.goals h)
    | _ => FinDist.zero
  stateWeight := fun _ _ => 1
  pol := fun g e s =>
    match e with
    | .human h => (M.humanPol h g s).map SyncAct.h
    | e => (Profile.first : Profile M.toSyncForm.sig K) e s

end SyncModel

/-! ### The representation as a predicate -/

/-- **The first domain as a predicate** on an event game form with the data of part (a): the
EMPO paper's setting under its coverage condition.  `r` is the robot and `stage x` the number
of sub-moves made in the round of `x` (0 at the start of a round).  The clauses on the round
speak of charged draws and of moves only.  No clause speaks of the discount weights or of the
occupation kernel (the user's ruling, 3 December 2026): a discount factor is a parameter of a
metric, not of the domain. -/
structure IsSync {S : GameSig} {Γ X Rate K : Type} [DivisionRing K] [PartialOrder K]
    (G : EventGameForm S X Rate K) (D : PowerData S Γ X K) (r : S.M) (stage : X → ℕ) :
    Prop where
  /-- the game form is well-formed -/
  gameWF : G.WF
  /-- the data are well-formed -/
  dataWF : D.WF
  /-- the flat case -/
  flat : D.Flat
  /-- the robot is the one AI player -/
  robot : ∀ i, D.ai i = true ↔ i = r
  /-- a draw does not change the state -/
  draw_same : ∀ x p, (G.pre x).Charges p → p.2 = x
  /-- a round has one move of the robot, one of each human and one of chance -/
  stage_le : ∀ x p, (G.pre x).Charges p → stage x ≤ D.humans.length + 1
  /-- the robot moves first -/
  owner_robot : ∀ x p, (G.pre x).Charges p → stage x = 0 → S.owner p.1 = r
  /-- then the humans, in the listed order -/
  owner_human : ∀ x p, (G.pre x).Charges p → ∀ k, stage x = k + 1 → k < D.humans.length →
    D.humans[k]? = some (S.owner p.1)
  /-- then chance -/
  owner_chance : ∀ x p, (G.pre x).Charges p → stage x = D.humans.length + 1 →
    S.kind (S.owner p.1) = Kind.chance
  /-- only the landing of chance is a waypoint -/
  wp_iff : ∀ x p, (G.pre x).Charges p →
    (G.wp p.1 p.2 = true ↔ stage x = D.humans.length + 1)
  /-- a move leads to the next stage, and the landing of chance to the start of a round -/
  stage_next : ∀ m, G.IsMove m →
    stage m.dst = if stage m.src = D.humans.length + 1 then 0 else stage m.src + 1
  /-- **a state that everyone observes at each step** -/
  observed : ∀ i x x', stage x = 0 → stage x' = 0 → G.info i x = G.info i x' → x = x'
  /-- **simultaneous moves**: inside a round nobody learns anything -/
  hidden : ∀ i m, G.IsMove m → G.wp m.e m.y = false → G.info i m.dst = G.info i m.src
  /-- the goals are reach goals -/
  reach : ∀ h ∈ D.humans, ∀ g ∈ D.goals h, ∃ t, D.spec.meaning g = Meaning.reach t
  /-- **coverage (G1)**: every state at the start of a round lies in a goal of every human -/
  coverage : ∀ h ∈ D.humans, ∀ x, stage x = 0 →
    ∃ g ∈ D.goals h, ∃ t, D.spec.meaning g = Meaning.reach t ∧ t x = true

/-- **Membership in the first domain.** -/
def InSyncDomain {S : GameSig} {Γ X Rate K : Type} [DivisionRing K] [PartialOrder K]
    (G : EventGameForm S X Rate K) (D : PowerData S Γ X K) : Prop :=
  ∃ r stage, IsSync G D r stage

/-! ### Statements: the map into the domain, and the correspondence -/

namespace SyncForm

variable {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **Statement 1.**  The image of a well-formed form is a well-formed event game form. -/
theorem toGame_wf [Semiring K] [PartialOrder K] [IsOrderedRing K] {Rate : Type}
    (F : SyncForm n St Ar Ah K) (hF : F.WF) {factor mass : Rate → K}
    (hf : ∀ ω, 0 ≤ factor ω ∧ factor ω ≤ 1) (hm : ∀ ω, 0 ≤ mass ω) :
    (F.toGame factor mass).WF := by
  sorry

/-- **Statement 1, continued.**  Its sub-moves are instantaneous. -/
theorem toGame_instantSubmoves [Semiring K] [PartialOrder K] [IsOrderedRing K] {Rate : Type}
    (F : SyncForm n St Ar Ah K) (hF : F.WF) (factor mass : Rate → K) :
    (F.toGame factor mass).InstantSubmoves := by
  sorry

/-- **Statement 1, continued.**  Every play ends with a waypoint move. -/
theorem toGame_waypointBeforeEnd [Semiring K] [PartialOrder K] [IsOrderedRing K] {Rate : Type}
    (F : SyncForm n St Ar Ah K) (hF : F.WF) (factor mass : Rate → K) :
    (F.toGame factor mass).WaypointBeforeEnd := by
  sorry

/-- **Statement 2.**  Policies on the menus are carried to a legal profile. -/
theorem toProfile_legal [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : SyncForm n St Ar Ah K) {πr : St → FinDist K Ar} {πh : Fin n → St → FinDist K Ah}
    (hr : IsPolicy F.robotMenu πr) (hh : ∀ h, IsPolicy (F.humanMenu h) (πh h)) :
    (F.toProfile πr πh).Legal := by
  refine ⟨fun e s a ha => ?_, fun e s hne => ?_⟩
  · cases e with
    | robot =>
      obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map.2 ⟨a', (hr s).1 a' ha', rfl⟩
    | human h =>
      obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map.2 ⟨a', (hh h s).1 a' ha', rfl⟩
    | chance =>
      rw [FinDist.Charges.of_pure ha]
      exact List.mem_singleton.2 rfl
  · cases e with
    | robot => exact ((hr s).2 fun h0 => hne (by simp [h0])).map _
    | human h => exact ((hh h s).2 fun h0 => hne (by simp [h0])).map _
    | chance => exact FinDist.isProb_pure _

/-- **Statement 4: the correspondence at the level of the waypoint chain** (plan task 3.1, point
(f)).  From the start of a round at a state that is not terminal, the kernel of the waypoint
chain of the image, under the image of the policies, is the factor of one step times the image
of the paper's law of the next state. -/
theorem toGame_nextWaypointAt [Semiring K] [PartialOrder K] [IsOrderedRing K] {Rate : Type}
    (F : SyncForm n St Ar Ah K) (hF : F.WF) (factor mass : Rate → K) (ω : Rate)
    {πr : St → FinDist K Ar} {πh : Fin n → St → FinDist K Ah} (hr : IsPolicy F.robotMenu πr)
    (hh : ∀ h, IsPolicy (F.humanMenu h) (πh h)) (s : St) :
    (F.toGame factor mass).nextWaypointAt ω (F.toProfile πr πh) (SyncState.round s)
      = if F.terminal s then 0
        else factor ω • ((F.stepLaw πr πh s).map SyncState.round).toFinsupp := by
  sorry

end SyncForm

namespace SyncModel

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **Statement 3.**  The data of a well-formed model are well-formed. -/
theorem toPowerData_wf [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : SyncModel n St Ar Ah Γ K) (hM : M.WF) : M.toPowerData.WF := by
  sorry

/-- **Statement 3, continued.**  They are flat. -/
theorem toPowerData_flat [DivisionRing K] (M : SyncModel n St Ar Ah Γ K) :
    M.toPowerData.Flat where
  weight_one := fun _ _ _ _ => rfl
  avg_uniform := by
    intro i hi x
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hi
    rfl
  stateWeight_one := fun _ _ _ => rfl

/-- **Statement 3, continued: the image lies in the domain**, whatever time model the
interpretation is given, as long as the image is well-formed (`hf`, `hm`).  The witnesses are
the robot and the number of sub-moves made. -/
theorem toGame_isSync [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Rate : Type}
    (M : SyncModel n St Ar Ah Γ K) (hM : M.WF) {factor mass : Rate → K}
    (hf : ∀ ω, 0 ≤ factor ω ∧ factor ω ≤ 1) (hm : ∀ ω, 0 ≤ mass ω) :
    IsSync (M.toSyncForm.toGame factor mass) M.toPowerData SyncMover.robot
      SyncState.stage := by
  sorry

/-- the image of a well-formed model is a member of the first domain -/
theorem toGame_inSyncDomain [Field K] [LinearOrder K] [IsStrictOrderedRing K] {Rate : Type}
    (M : SyncModel n St Ar Ah Γ K) (hM : M.WF) {factor mass : Rate → K}
    (hf : ∀ ω, 0 ≤ factor ω ∧ factor ω ≤ 1) (hm : ∀ ω, 0 ≤ mass ω) :
    InSyncDomain (M.toSyncForm.toGame factor mass) M.toPowerData :=
  ⟨_, _, M.toGame_isSync hM hf hm⟩

end SyncModel

/-! ### An instance: one human, one round -/

namespace SyncExample

/-- one robot and one human; from state 0 each chooses a side; state 1 is reached with
probability 2/3 if the sides agree and 1/3 otherwise, state 2 with the rest; 1 and 2 are
terminal -/
def form : SyncForm 1 (Fin 3) Bool Bool ℚ where
  terminal := fun s => decide (s ≠ 0)
  robotMenu := fun _ => [false, true]
  humanMenu := fun _ _ => [false, true]
  trans := fun _ ar as =>
    if as = [ar] then ⟨[(1, 2 / 3), (2, 1 / 3)]⟩ else ⟨[(1, 1 / 3), (2, 2 / 3)]⟩
  rank := fun s => if s = 0 then 1 else 0

/-- the image of `form`, with one rate, the factor 9/10 and time aggregated per step -/
def game : EventGameForm form.sig (SyncState (Fin 3) Bool Bool) Unit ℚ :=
  form.toGame (fun _ => 9 / 10) (fun _ => 1)

/-- the robot mixes evenly -/
def robotPol : Fin 3 → FinDist ℚ Bool := fun _ => ⟨[(false, 1 / 2), (true, 1 / 2)]⟩

/-- the human chooses the first side with probability 2/3 -/
def humanPol : Fin 1 → Fin 3 → FinDist ℚ Bool := fun _ _ => ⟨[(false, 2 / 3), (true, 1 / 3)]⟩

/-- the paper's law of the next state from state 0: states 1 and 2 with probability 1/2 each -/
theorem stepLaw_zero : (form.stepLaw robotPol humanPol 0).toFinsupp
    = (⟨[(1, 1 / 2), (2, 1 / 2)]⟩ : FinDist ℚ (Fin 3)).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

/-- **the map does what statement 4 says, in this instance**: the path law of the image from the
start of the round, read at the state in which play ends, is the image of the paper's law of the
next state (the instance has one round, so the play ends at the next waypoint) -/
theorem pathLaw_eq_stepLaw :
    ((game.pathLawFrom (form.toProfile robotPol humanPol) (SyncState.round 0)).map
        (EventGameForm.endState (SyncState.round 0))).toFinsupp
      = ((form.stepLaw robotPol humanPol 0).map SyncState.round).toFinsupp :=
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
def form2 : SyncForm 2 (Fin 3) Bool Bool ℚ where
  terminal := fun s => decide (s ≠ 0)
  robotMenu := fun _ => [false, true]
  humanMenu := fun _ _ => [false, true]
  trans := fun _ ar as =>
    if as = [true, false] then ⟨[(1, 3 / 4), (2, 1 / 4)]⟩
    else if as = [ar, ar] then ⟨[(1, 1 / 2), (2, 1 / 2)]⟩
    else ⟨[(1, 1 / 5), (2, 4 / 5)]⟩
  rank := fun s => if s = 0 then 1 else 0

/-- the image of `form2` -/
def game2 : EventGameForm form2.sig (SyncState (Fin 3) Bool Bool) Unit ℚ :=
  form2.toGame (fun _ => 9 / 10) (fun _ => 1)

/-- the two humans play differently -/
def humanPol2 : Fin 2 → Fin 3 → FinDist ℚ Bool := fun h _ =>
  if h = 0 then ⟨[(false, 2 / 3), (true, 1 / 3)]⟩ else ⟨[(false, 1 / 4), (true, 3 / 4)]⟩

/-- the same comparison with two humans -/
theorem pathLaw_eq_stepLaw2 :
    ((game2.pathLawFrom (form2.toProfile robotPol humanPol2) (SyncState.round 0)).map
        (EventGameForm.endState (SyncState.round 0))).toFinsupp
      = ((form2.stepLaw robotPol humanPol2 0).map SyncState.round).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

/-- the law of the next state with two humans, as a number: state 1 has probability 37/120 -/
theorem stepLaw2_zero : (form2.stepLaw robotPol humanPol2 0).toFinsupp
    = (⟨[(1, 37 / 120), (2, 83 / 120)]⟩ : FinDist ℚ (Fin 3)).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

end SyncExample

end SafeAgents
