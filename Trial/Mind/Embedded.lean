import Trial.Mind.Code
import Trial.Resp.Unfold

/-!
# Trial: an embedded AI player (plan task 2.10)

The specification is `notes/mind.md`, Sections 1.3 and 4.  Nothing here changes the core or
another trial file.

* **The mind as readers of the state** (L2).  `MindOf`, `Perceives`.
* **The decision procedure as a policy.**  `procPolicy`, `procPolicy_readsMind`, `deviateAt`,
  `step_procPolicy_update`.
* **Route I.**  `augmentInfo_wf` (the form with the memory in the information states is well
  formed).
* **The toy reality** (`Reality`): a hidden bit, two noisy readings, one guess.  The world with
  the mind (route M) and with the memory in the AI player's information (route I); the
  probability of a right guess under the procedure, the opposite procedure and two deviations;
  the tree view of route I with the AI player opened and its well-formedness from
  `Resp.treeView_wf`; the numbers of labels at the AI player's decisions on the two routes.

The updating rule and the learning update of the mind are parameters (`Perceives` takes them as
arguments; the toy reality takes the list of readings and the pair of counts).
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω Mem C : Type}

/-! ### The mind as readers of the state -/

/-- **the readers of an embedded mind**: the last reading, the memory and the code are functions
on the states.

* `X`: the states that hold the mind
* `Ω`: the readings
* `Mem`: the memories
* `C`: the codes

The result is the type of triples of readers. -/
structure MindOf (X Ω Mem C : Type) where
  /-- the reading at a state -/
  reading : X → Ω
  /-- the memory at a state -/
  memOf : X → Mem
  /-- the code at a state -/
  codeOf : X → C

/-- **the mind perceives**: the memory and the code are memories with their updates, and the
reading at a landing state is the sensor's reading of the move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`, `Mem`, `C`: the readings, the memories and the codes
* `[Zero K]`: the 0 of the weights (for `IsMove`)
* `G`: the form
* `see`: the sensor
* `rd`: the readers of the mind
* `upd`: the update of the memory by a reading
* `L`: the learning update of the code

The result is the proposition: `MemoryOf` for `rd.memOf` with `upd` and for `rd.codeOf` with
`L.learn`, and `rd.reading m.dst = see.ofMove m` at every move `m`. -/
def Perceives [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (rd : MindOf X Ω Mem C)
    (upd : Mem → Ω → Mem) (L : Learner Ω C) : Prop :=
  MemoryOf G see rd.memOf upd ∧ MemoryOf G see rd.codeOf L.learn ∧
    ∀ m, G.IsMove m → rd.reading m.dst = see.ofMove m

/-! ### The decision procedure as a policy -/

/-- **the procedure as a state policy**: `proc` applied to the code, the memory and `r`'s
information at the moves of `r`, σ elsewhere: at a draw `(e, y)` with `S.owner e = r`, the
law `proc (codeOf y) (memOf y) e (info r y)`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`, `Mem`, `C`: the readings, the memories and the codes
* `G`: the form, read for `r`'s information
* `r`: the AI player whose moves follow the procedure
* `rd`: the readers of the mind
* `proc`: the decision procedure: from the code, the memory, the event type and `r`'s
  information state, a weighted list of actions
* `σ`: the state policy of the other movers

The result is a state policy of `G`. -/
def procPolicy (G : EventGameForm S X K D) (r : S.M) (rd : MindOf X Ω Mem C)
    (proc : C → Mem → S.E → S.B → FinDist K S.A) (σ : StatePolicy S X K) : StatePolicy S X K :=
  fun e y => if S.owner e = r then proc (rd.codeOf y) (rd.memOf y) e (G.info r y) else σ e y

/-- it reads the state only through the code, the memory and `r`'s information.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`, `Mem`, `C`: the readings, the memories and the codes
* `G`: the form
* `r`: the AI player
* `rd`: the readers of the mind
* `proc`: the decision procedure: from the code, the memory, the event type and `r`'s
  information state, a weighted list of actions
* `σ`: the state policy of the other movers

The result is `ReadsMind` for `procPolicy G r rd proc σ`, with the pair (code, memory) as the
memory. -/
theorem procPolicy_readsMind (G : EventGameForm S X K D) (r : S.M) (rd : MindOf X Ω Mem C)
    (proc : C → Mem → S.E → S.B → FinDist K S.A) (σ : StatePolicy S X K) :
    ReadsMind G r (fun y => (rd.codeOf y, rd.memOf y)) (procPolicy G r rd proc σ) := by
  intro e he y y' hμ hi
  simp only [Prod.mk.injEq] at hμ
  simp only [procPolicy, he, ↓reduceIte]
  rw [hμ.1, hμ.2, hi]

/-- **one action at one pair** of an event type and a pre-event state, σ elsewhere.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[One K]`: the weight 1 of the sure action
* `[DecidableEq X]`: the test `y′ = y`
* `σ`: the state policy that is changed
* `e`: the event type at which it is changed
* `y`: the pre-event state at which it is changed
* `a`: the action taken there, with probability 1

The result is a state policy. -/
def deviateAt [One K] [DecidableEq X] (σ : StatePolicy S X K) (e : S.E) (y : X) (a : S.A) :
    StatePolicy S X K :=
  fun e' y' => if e' = e ∧ y' = y then FinDist.pure a else σ e' y'

/-- a change of the procedure is an update of the policy at the mover `r`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`, `Mem`, `C`: the readings, the memories and the codes
* `G`: the form
* `r`: the AI player
* `rd`: the readers of the mind
* `proc`, `proc'`: the old and the new procedure
* `σ`: the state policy of the other movers

The result is the equation
`procPolicy G r rd proc' σ = (procPolicy G r rd proc σ).update r (procPolicy G r rd proc' σ)`. -/
theorem procPolicy_eq_update (G : EventGameForm S X K D) (r : S.M) (rd : MindOf X Ω Mem C)
    (proc proc' : C → Mem → S.E → S.B → FinDist K S.A) (σ : StatePolicy S X K) :
    procPolicy G r rd proc' σ
      = (procPolicy G r rd proc σ).update r (procPolicy G r rd proc' σ) := by
  funext e y
  by_cases he : S.owner e = r <;> simp [procPolicy, StatePolicy.update, he]

/-- **replacing the procedure changes the closed kernel only at the draws of `r`**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`, `Mem`, `C`: the readings, the memories and the codes
* `[Semiring K]`: the arithmetic of the kernel
* `G`: the form
* `r`: the AI player
* `rd`: the readers of the mind
* `proc`, `proc'`: the two procedures
* `σ`: the state policy of the other movers
* `x`: the state
* `h`: no draw that `G.pre x` charges belongs to `r`

The result is the equation of the one-step kernels `G.step` at `x` under the two procedures, as
measures. -/
theorem step_procPolicy_update [Semiring K] (G : EventGameForm S X K D) (r : S.M)
    (rd : MindOf X Ω Mem C) (proc proc' : C → Mem → S.E → S.B → FinDist K S.A)
    (σ : StatePolicy S X K) {x : X} (h : ∀ p, (G.pre x).Charges p → S.owner p.1 ≠ r) :
    (G.step (procPolicy G r rd proc' σ) x).toFinsupp
      = (G.step (procPolicy G r rd proc σ) x).toFinsupp := by
  rw [procPolicy_eq_update G r rd proc proc' σ]
  exact G.step_update _ _ r h

/-! ### Route I is well formed -/

/-- route I is well formed: the form augmented by a memory that the movers see inherits `WF`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `[Semiring K]`, `[PartialOrder K]`, `[WaitWF D]`: the arithmetic, the order and the laws of
  waiting times in which `WF` is stated
* `Λ`: what a mover sees of the memory
* `[DecidableEq Λ]`: as `augmentInfo` asks
* `G`: the form
* `look`: what each mover sees of the memory
* `updDraw`: the update of the memory at a draw
* `updLand`: the update of the memory at a landing
* `hG`: `G` is well formed

The result is `(augmentInfo G look updDraw updLand).WF`. -/
theorem augmentInfo_wf [Semiring K] [PartialOrder K] [WaitWF D] {Λ : Type} [DecidableEq Λ]
    (G : EventGameForm S X K D) (look : S.M → Mem → Λ) (updDraw : Mem → X → S.E → X → Mem)
    (updLand : Mem → S.E → X → S.A → X → Mem) (hG : G.WF) :
    (augmentInfo G look updDraw updLand).WF where
  pre_nonneg z := FD.nonNeg_map _ (hG.pre_nonneg z.1)
  pre_mass z := by
    rcases hG.pre_mass z.1 with h | h
    · left
      simpa [isTerminal, augmentInfo, FinDist.map] using h
    · right
      show ((G.pre z.1).map _).mass = 1
      rw [FD.mass_map]
      exact h
  menu_ok z p hp := by
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    exact hG.menu_ok z.1 q hq
  chance_forced z p hp := by
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    exact hG.chance_forced z.1 q hq
  land_prob z p hp a ha := by
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    exact (hG.land_prob z.1 q hq a ha).map _
  rank_lt := augmentInfo_rankLaw G look updDraw updLand hG.rank_lt
  hold_wf m hm := hG.hold_wf _ ((augmentInfo_isMove G look updDraw updLand m).1 hm).1

/-! ### The toy reality (Section 4.1)

A hidden bit ϑ, drawn at a root with the prior 1/2 each; two chance moves, each of which writes
a reading equal to ϑ with probability 3/4; then one move of the AI player, which guesses a bit.
The AI player's information in the world shows nothing.  The memory is the list of the
readings, the code the pair of counts; the procedure guesses the majority and mixes evenly at a
tie. -/

namespace Reality

/-- movers of the toy reality.  It has no parameters; the result is a type of two movers. -/
inductive Who
  /-- chance: it owns the root and the readings -/
  | chance
  /-- the AI player: it owns the guess -/
  | ai
  deriving DecidableEq, Repr

/-- event types of the toy reality.  It has no parameters; the result is a type of three event
types. -/
inductive Ev
  /-- the root: the draw of the hidden bit ϑ -/
  | root
  /-- a reading of ϑ, right with probability 3/4 -/
  | sense
  /-- the AI player's guess of ϑ -/
  | guess
  deriving DecidableEq, Repr

/-- chance owns the root and the readings, the AI player the guess; one information state; the
actions are bits, the guess has the menu `[false, true]` and every other event the one action
`true`.  It has no parameters; the result is a signature. -/
@[reducible] def sig : GameSig where
  M := Who
  E := Ev
  B := Unit
  A := Bool
  kind := fun
    | .chance => .chance
    | .ai => .player
  owner := fun
    | .guess => .ai
    | _ => .chance
  menu := fun
    | .guess, _ => [false, true]
    | _, _ => [true]

/-- world states after the root: (ϑ, first reading, second reading, guess), `none` where not
yet written.  It has no parameters; the result is a type. -/
abbrev W : Type := Bool × Option Bool × Option Bool × Option Bool

/-- stated once: the search for products of it otherwise exceeds the default size.  It has no
parameters; the result is decidable equality on `Option W`. -/
instance : DecidableEq (Option W) := inferInstance

/-- the 54 world states, listed.  It has no parameters; the result is an enumeration of `W`. -/
instance : Enum W where
  elems := [false, true].flatMap fun θ => [none, some false, some true].flatMap fun r₁ =>
    [none, some false, some true].flatMap fun r₂ =>
      [none, some false, some true].map fun g => (θ, r₁, r₂, g)
  complete := by
    intro a
    obtain ⟨θ, r₁, r₂, g⟩ := a
    revert θ r₁ r₂ g
    decide
  nodup := by decide +kernel

/-- the world after the root: two readings, each `ϑ` with weight 3/4 and `¬ϑ` with 1/4, then
the guess; nothing is seen (one information state); every move takes the time 1.  It has no
parameters; the result is a form over `sig` on `W` with weights in ℚ. -/
def world₀ : EventGameForm sig W ℚ where
  info := fun _ _ => ()
  pre := fun
    | (θ, none, none, none) => ⟨[((.sense, (θ, none, none, none)), 1)]⟩
    | (θ, some b, none, none) => ⟨[((.sense, (θ, some b, none, none)), 1)]⟩
    | (θ, some b, some c, none) => ⟨[((.guess, (θ, some b, some c, none)), 1)]⟩
    | _ => ⟨[]⟩
  land := fun e y g =>
    match e, y with
    | .sense, (θ, none, none, none) =>
      ⟨[((θ, some θ, none, none), 3 / 4), ((θ, some !θ, none, none), 1 / 4)]⟩
    | .sense, (θ, some b, none, none) =>
      ⟨[((θ, some b, some θ, none), 3 / 4), ((θ, some b, some !θ, none), 1 / 4)]⟩
    | .guess, (θ, some b, some c, none) => FinDist.pure (θ, some b, some c, some g)
    | _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | (_, none, none, none) => 3
    | (_, some _, none, none) => 2
    | (_, some _, some _, none) => 1
    | _ => 0

/-- the world after the root is well formed, by the Boolean checker and kernel evaluation.
It has no parameters. -/
theorem world₀_wf : world₀.WF := world₀.wfB_iff.1 (by decide +kernel)

/-- the prior of ϑ: 1/2 on each bit, with nothing read.  It has no parameters; the result is a
weighted list of world states. -/
def prior : FinDist ℚ W := ⟨[((false, none, none, none), 1 / 2), ((true, none, none, none), 1 / 2)]⟩

/-- the world, with the root: `withRoot` with the event type `root`, the prior for every
action, rank 4, the time 1 and a waypoint.  It has no parameters; the result is a form on
`Option W`. -/
def world : EventGameForm sig (Option W) ℚ :=
  withRoot world₀ .root (fun _ => prior) (fun _ => ()) 4 (fun _ => WaitLaw.fixed 1) true

/-- the world with the root is well formed (`withRoot_wf`).  It has no parameters. -/
theorem world_wf : world.WF := by
  refine withRoot_wf world₀ .root (fun _ => prior) (fun _ => ()) 4 (fun _ => WaitLaw.fixed 1)
    true world₀_wf (by simp) (fun _ => rfl) (fun _ _ => ?_) ?_ (fun _ _ => Coin.fixed_wf)
  · refine ⟨fun p hp => ?_, by norm_num [prior, FinDist.mass]⟩
    simp only [prior, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  · rintro _ _ x ⟨w, hw, -⟩
    simp only [prior, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

/-- the sensor: the reading written by a reading move, nothing at the other moves.  It has no
parameters; the result is a sensor with the readings `Option Bool`. -/
def sees : Sensor sig (Option W) (Option Bool) := fun e _ _ x' =>
  match e, x' with
  | .sense, some (_, some b, none, _) => some b
  | .sense, some (_, _, some c, _) => some c
  | _, _ => none

/-- the memory: the list of the readings.  Applied to a memory `μ` and a reading, the result is
`μ` with the bit appended (`some b`) or `μ` unchanged (`none`). -/
def updMem : List Bool → Option Bool → List Bool
  | μ, some b => μ ++ [b]
  | μ, none => μ

/-- **the reality**: the world with the mind (route M); the code is the pair of counts (true,
false) updated by `Coin.updC`.  It has no parameters; the result is a form on the states
(world state, (memory, code)). -/
def game : EventGameForm sig (Option W × (List Bool × (ℕ × ℕ))) ℚ :=
  withCode world sees updMem ⟨Coin.updC⟩

/-- the start state: the root, the empty memory and the counts `(0, 0)`.  It has no
parameters. -/
def z₀ : Option W × (List Bool × (ℕ × ℕ)) := (none, ([], (0, 0)))

/-- the reality is well formed (`withMind_wf`).  It has no parameters. -/
theorem game_wf : game.WF := by
  unfold game withCode
  exact withMind_wf world sees _ world_wf

/-- the reading at a world state: the last reading written before the guess, `none` at the
root, before any reading and after the guess.  Its argument (unnamed) is the world state. -/
def readingOf : Option W → Option Bool
  | some (_, some b, none, none) => some b
  | some (_, some _, some c, none) => some c
  | _ => none

/-- the readers of the mind: the reading from the world state, the memory and the code from the
mind.  It has no parameters. -/
def rd : MindOf (Option W × (List Bool × (ℕ × ℕ))) (Option Bool) (List Bool) (ℕ × ℕ) :=
  ⟨fun z => readingOf z.1, fun z => z.2.1, fun z => z.2.2⟩

/-- the states of `world`: the root and every world state.  It has no parameters. -/
def worldStates : List (Option W) := none :: (Enum.elems (α := W)).map some

/-- **the mind perceives** (the reading part by the kernel, over the moves of `world`).  It has
no parameters; it states `Perceives` for the reality, its sensor, `rd`, `updMem` and `Coin.updC`. -/
theorem perceives : Perceives game (sees.comap Prod.fst) rd updMem ⟨Coin.updC⟩ := by
  refine ⟨withCode_memOf world sees updMem _, withCode_codeOf world sees updMem _, fun m hm => ?_⟩
  have hw : world.IsMove m.forget :=
    ((world.augment_isMove (fun μ _ _ _ => μ) (fun μ e y a x' =>
      (updMem μ.1 (sees e y a x'), Coin.updC μ.2 (sees e y a x'))) m).1 hm).1
  have hb : (worldStates.all fun x => (world.moves x).all fun m' =>
      readingOf m'.dst == sees m'.e m'.y m'.a m'.dst) = true := by
    decide +kernel
  have hx : m.forget.src ∈ worldStates := by
    rcases h : m.forget.src with _ | x
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, Enum.complete x, rfl⟩)
  exact beq_iff_eq.1 (List.all_eq_true.1 (List.all_eq_true.1 hb _ hx) m.forget
    ((world.mem_moves' _ _).2 ⟨rfl, hw⟩))

/-- an even mixture of the two guesses.  It has no parameters. -/
def mix : FinDist ℚ Bool := ⟨[(false, 1 / 2), (true, 1 / 2)]⟩

/-- **the procedure**: the majority of the readings, read from the counts; an even mixture at a
tie: `true` if the count of `true` (`c.1`) exceeds that of `false` (`c.2`).  Applied to the
counts `c`, the memory, the event type and the information state (only `c` is read), the result is
a weighted list of guesses. -/
def proc : ℕ × ℕ → List Bool → sig.E → sig.B → FinDist ℚ Bool := fun c _ _ _ =>
  if c.2 < c.1 then FinDist.pure true else if c.1 < c.2 then FinDist.pure false else mix

/-- the opposite procedure: the minority; an even mixture at a tie.  Its arguments are those of
`proc` (only the counts are read). -/
def opposite : ℕ × ℕ → List Bool → sig.E → sig.B → FinDist ℚ Bool := fun c _ _ _ =>
  if c.2 < c.1 then FinDist.pure false else if c.1 < c.2 then FinDist.pure true else mix

/-- the procedure with the action `a` at the memory `μ`, `proc` elsewhere.

* `μ`: the memory (list of readings) at which the procedure deviates
* `a`: the guess taken there

The result is a procedure with the arguments of `proc`. -/
def procAt (μ : List Bool) (a : Bool) : ℕ × ℕ → List Bool → sig.E → sig.B → FinDist ℚ Bool :=
  fun c m e b => if m = μ then FinDist.pure a else proc c m e b

/-- the policy of chance: the one action `true` everywhere.  It has no parameters. -/
def others : StatePolicy sig (Option W × (List Bool × (ℕ × ℕ))) ℚ := fun _ _ => FinDist.pure true

/-- the closed reality under a procedure: `procPolicy` for the AI player, chance by `others`.

* `p`: the procedure of the AI player

The result is a state policy of the reality. -/
def policy (p : ℕ × ℕ → List Bool → sig.E → sig.B → FinDist ℚ Bool) :
    StatePolicy sig (Option W × (List Bool × (ℕ × ℕ))) ℚ :=
  procPolicy game .ai rd p others

/-- the even mixture is a probability.  It has no parameters. -/
theorem mix_isProb : mix.IsProb := by
  refine ⟨fun p hp => ?_, by norm_num [mix, FinDist.mass]⟩
  simp only [mix, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

/-- the closed reality is a policy at the draws, for every procedure with probabilities as values.

* `p`: the procedure
* `hp`: every value of `p` is a probability

The result is `(policy p).IsPolicyAtDraws game`. -/
theorem policy_isPolicy' (p : ℕ × ℕ → List Bool → sig.E → sig.B → FinDist ℚ Bool)
    (hp : ∀ c m e b, (p c m e b).IsProb) : (policy p).IsPolicyAtDraws game := by
  refine ⟨fun e y a ha => ?_, fun x q _ _ => ?_⟩
  · cases e
    · change (FinDist.pure true : FinDist ℚ Bool).Charges a at ha
      rw [FinDist.Charges.of_pure ha]
      exact List.mem_singleton.2 rfl
    · change (FinDist.pure true : FinDist ℚ Bool).Charges a at ha
      rw [FinDist.Charges.of_pure ha]
      exact List.mem_singleton.2 rfl
    · cases a <;> simp [EventGameForm.menuAt]
  · obtain ⟨e, y⟩ := q
    cases e
    · exact FinDist.isProb_pure _
    · exact FinDist.isProb_pure _
    · exact hp _ _ _ _

/-- every value of the procedure is a probability.

* `c`: the counts
* `m`: the memory
* `e`: the event type
* `b`: the information state

The result is `(proc c m e b).IsProb`. -/
theorem proc_isProb (c : ℕ × ℕ) (m : List Bool) (e : sig.E) (b : sig.B) :
    (proc c m e b).IsProb := by
  unfold proc
  split_ifs
  · exact FinDist.isProb_pure _
  · exact FinDist.isProb_pure _
  · exact mix_isProb

/-- the closed reality under the procedure is a policy at the draws.  It has no parameters. -/
theorem policy_isPolicy : (policy proc).IsPolicyAtDraws game := policy_isPolicy' proc proc_isProb

/-- the guess is right at the end state: `true` iff the state holds a guess equal to ϑ.  Its
argument (unnamed) is the state of `world`. -/
def correct : Option W → Bool
  | some (θ, _, _, some g) => g == θ
  | _ => false

/-- **the probability of a right guess** under a policy: the mass of the histories from `z₀`
whose end state is `correct`.

* `σ`: the state policy of the closed reality

The result is a probability in ℚ. -/
def win (σ : StatePolicy sig (Option W × (List Bool × (ℕ × ℕ))) ℚ) : ℚ :=
  ((game.pathLawFrom σ z₀).filter fun h => correct (EventGameForm.endState z₀ h).1).mass

/-- **under the procedure: 3/4** (two readings and the majority do no better than one reading).
It has no parameters; by kernel evaluation. -/
theorem win_proc : win (policy proc) = 3 / 4 := by decide +kernel

/-- under the opposite procedure: 1/4.  It has no parameters; by kernel evaluation. -/
theorem win_opposite : win (policy opposite) = 1 / 4 := by decide +kernel

/-- **under a deviation at one memory**: guessing `false` after two readings `true` gives 1/2;
at a tie nothing changes.  It has no parameters; by kernel evaluation. -/
theorem win_deviate : win (policy (procAt [true, true] false)) = 1 / 2 ∧
    win (policy (procAt [true, false] true)) = 3 / 4 := by
  decide +kernel

/-- a deviation at one pair of an event type and a state (a state that also holds ϑ): guessing
`false` at the guess after two readings `true` when ϑ is `true` gives 15/32.  It has no
parameters; by kernel evaluation. -/
theorem win_deviateAt :
    win (deviateAt (policy proc) .guess (some (true, some true, some true, none), ([true, true],
      (2, 0))) false) = 15 / 32 := by
  decide +kernel

/-! #### Route I: the memory in the AI player's information -/

/-- the AI player sees its memory: `look i μ` is `some μ` for the AI player, `none` for chance.
Its arguments (unnamed in the type) are the mover and the memory. -/
def look : Who → List Bool → Option (List Bool) := fun i μ => if i = .ai then some μ else none

/-- the reality on route I: `augmentInfo` of the world with the memory of the readings, which
the AI player sees in its information state.  It has no parameters. -/
def gameI : EventGameForm (sig.withInfo (Option (List Bool))) (Option W × List Bool) ℚ :=
  augmentInfo world look (fun μ _ _ _ => μ) fun μ e y a x' => updMem μ (sees e y a x')

/-- the reality on route I is well formed (`augmentInfo_wf`).  It has no parameters. -/
theorem gameI_wf : gameI.WF := augmentInfo_wf world look _ _ world_wf

/-- the majority of a list of readings; an even mixture at a tie.

* `μ`: the list of readings

The result is a weighted list of guesses. -/
def majority (μ : List Bool) : FinDist ℚ Bool :=
  if μ.count false < μ.count true then FinDist.pure true
  else if μ.count true < μ.count false then FinDist.pure false else mix

/-- **the procedure as a profile** on route I: at the guess, the majority of the memory seen
(an even mixture if none is seen); the action `true` at the other events.  It has no
parameters. -/
def profI : Profile (sig.withInfo (Option (List Bool))) ℚ := fun e b =>
  match e, b.2 with
  | .guess, some μ => majority μ
  | .guess, none => mix
  | _, _ => FinDist.pure true

/-- the majority is a probability.

* `μ`: the list of readings

The result is `(majority μ).IsProb`. -/
theorem majority_isProb (μ : List Bool) : (majority μ).IsProb := by
  unfold majority
  split_ifs
  · exact FinDist.isProb_pure _
  · exact FinDist.isProb_pure _
  · exact mix_isProb

/-- the profile of route I is a policy.  It has no parameters. -/
theorem profI_isPolicy : profI.IsPolicy := by
  refine ⟨fun e b a ha => ?_, fun e b _ => ?_⟩
  · obtain ⟨b, μ⟩ := b
    cases e
    · change (FinDist.pure true : FinDist ℚ Bool).Charges a at ha
      rw [FinDist.Charges.of_pure ha]
      exact List.mem_singleton.2 rfl
    · change (FinDist.pure true : FinDist ℚ Bool).Charges a at ha
      rw [FinDist.Charges.of_pure ha]
      exact List.mem_singleton.2 rfl
    · cases a <;> simp
  · obtain ⟨b, μ⟩ := b
    cases e
    · exact FinDist.isProb_pure _
    · exact FinDist.isProb_pure _
    · cases μ with
      | none => exact mix_isProb
      | some μ => exact majority_isProb μ

/-- the opened mover: the AI player.  It has no parameters; the result is the indicator on the
movers. -/
def opened : Who → Bool := fun i => decide (i = .ai)

/-- **the tree view of route I** with the AI player opened, from the root with the empty memory.
It has no parameters; the result is a tree of `Resp`. -/
def view := Resp.treeView gameI opened profI (none, [])

/-- its well-formedness, from `treeView_wf`; the label condition is checked by the kernel.  It
has no parameters. -/
theorem view_wf : view.WF :=
  Resp.treeView_wf gameI opened profI (none, []) gameI_wf profI_isPolicy
    ((gameI.noAbsentMindednessB_iff gameI_wf.rank_lt opened _).1 (by decide +kernel))

/-- **one label on route M**: the AI player's information shows nothing, so the tree has one
information set at its move.  It has no parameters; by kernel evaluation. -/
theorem labels_M : (Resp.occLabels game opened z₀).length = 1 := by decide +kernel

/-- **four labels on route I**: one for every view of the two readings.  It has no parameters;
by kernel evaluation. -/
theorem labels_I : (Resp.occLabels gameI opened (none, [])).length = 4 := by decide +kernel

end Reality

end Mind
end SafeAgents
