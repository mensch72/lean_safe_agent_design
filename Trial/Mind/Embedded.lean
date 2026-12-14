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
on the states -/
structure MindOf (X Ω Mem C : Type) where
  /-- the reading at a state -/
  reading : X → Ω
  /-- the memory at a state -/
  memOf : X → Mem
  /-- the code at a state -/
  codeOf : X → C

/-- **the mind perceives**: the memory and the code are memories with their updates, and the
reading at a landing state is the sensor's reading of the move -/
def Perceives [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (rd : MindOf X Ω Mem C)
    (upd : Mem → Ω → Mem) (L : Learner Ω C) : Prop :=
  MemoryOf G see rd.memOf upd ∧ MemoryOf G see rd.codeOf L.learn ∧
    ∀ m, G.IsMove m → rd.reading m.dst = see.ofMove m

/-! ### The decision procedure as a policy -/

/-- **the procedure as a state policy**: `proc` applied to the code, the memory and `r`'s
information at the moves of `r`, σ elsewhere -/
def procPolicy (G : EventGameForm S X K D) (r : S.M) (rd : MindOf X Ω Mem C)
    (proc : C → Mem → S.E → S.B → FinDist K S.A) (σ : StatePolicy S X K) : StatePolicy S X K :=
  fun e y => if S.owner e = r then proc (rd.codeOf y) (rd.memOf y) e (G.info r y) else σ e y

/-- it reads the state only through the code, the memory and `r`'s information -/
theorem procPolicy_readsMind (G : EventGameForm S X K D) (r : S.M) (rd : MindOf X Ω Mem C)
    (proc : C → Mem → S.E → S.B → FinDist K S.A) (σ : StatePolicy S X K) :
    ReadsMind G r (fun y => (rd.codeOf y, rd.memOf y)) (procPolicy G r rd proc σ) := by
  intro e he y y' hμ hi
  simp only [Prod.mk.injEq] at hμ
  simp only [procPolicy, he, ↓reduceIte]
  rw [hμ.1, hμ.2, hi]

/-- **one action at one pair** of an event type and a pre-event state, σ elsewhere -/
def deviateAt [One K] [DecidableEq X] (σ : StatePolicy S X K) (e : S.E) (y : X) (a : S.A) :
    StatePolicy S X K :=
  fun e' y' => if e' = e ∧ y' = y then FinDist.pure a else σ e' y'

theorem procPolicy_eq_update (G : EventGameForm S X K D) (r : S.M) (rd : MindOf X Ω Mem C)
    (proc proc' : C → Mem → S.E → S.B → FinDist K S.A) (σ : StatePolicy S X K) :
    procPolicy G r rd proc' σ
      = (procPolicy G r rd proc σ).update r (procPolicy G r rd proc' σ) := by
  funext e y
  by_cases he : S.owner e = r <;> simp [procPolicy, StatePolicy.update, he]

/-- **replacing the procedure changes the closed kernel only at the draws of `r`** -/
theorem step_procPolicy_update [Semiring K] (G : EventGameForm S X K D) (r : S.M)
    (rd : MindOf X Ω Mem C) (proc proc' : C → Mem → S.E → S.B → FinDist K S.A)
    (σ : StatePolicy S X K) {x : X} (h : ∀ p, (G.pre x).Charges p → S.owner p.1 ≠ r) :
    (G.step (procPolicy G r rd proc' σ) x).toFinsupp
      = (G.step (procPolicy G r rd proc σ) x).toFinsupp := by
  rw [procPolicy_eq_update G r rd proc proc' σ]
  exact G.step_update _ _ r h

/-! ### Route I is well formed -/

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

/-- movers -/
inductive Who | chance | ai
  deriving DecidableEq, Repr

/-- event types -/
inductive Ev | root | sense | guess
  deriving DecidableEq, Repr

/-- chance owns the root and the readings, the AI player the guess -/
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

/-- world states after the root: (ϑ, first reading, second reading, guess) -/
abbrev W : Type := Bool × Option Bool × Option Bool × Option Bool

/-- stated once: the search for products of it otherwise exceeds the default size -/
instance : DecidableEq (Option W) := inferInstance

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

/-- the world after the root -/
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

theorem world₀_wf : world₀.WF := world₀.wfB_iff.1 (by decide +kernel)

/-- the prior of ϑ -/
def prior : FinDist ℚ W := ⟨[((false, none, none, none), 1 / 2), ((true, none, none, none), 1 / 2)]⟩

/-- the world, with the root -/
def world : EventGameForm sig (Option W) ℚ :=
  withRoot world₀ .root (fun _ => prior) (fun _ => ()) 4 (fun _ => WaitLaw.fixed 1) true

theorem world_wf : world.WF := by
  refine withRoot_wf world₀ .root (fun _ => prior) (fun _ => ()) 4 (fun _ => WaitLaw.fixed 1)
    true world₀_wf (by simp) (fun _ => rfl) (fun _ _ => ?_) ?_ (fun _ _ => Coin.fixed_wf)
  · refine ⟨fun p hp => ?_, by norm_num [prior, FinDist.mass]⟩
    simp only [prior, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  · rintro _ _ x ⟨w, hw, -⟩
    simp only [prior, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
    rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

/-- the sensor: the reading written by a reading move, nothing at the other moves -/
def sees : Sensor sig (Option W) (Option Bool) := fun e _ _ x' =>
  match e, x' with
  | .sense, some (_, some b, none, _) => some b
  | .sense, some (_, _, some c, _) => some c
  | _, _ => none

/-- the memory: the list of the readings -/
def updMem : List Bool → Option Bool → List Bool
  | μ, some b => μ ++ [b]
  | μ, none => μ

/-- **the reality**: the world with the mind (route M); the code is the pair of counts -/
def game : EventGameForm sig (Option W × (List Bool × (ℕ × ℕ))) ℚ :=
  withCode world sees updMem ⟨Coin.updC⟩

/-- the start state -/
def z₀ : Option W × (List Bool × (ℕ × ℕ)) := (none, ([], (0, 0)))

theorem game_wf : game.WF := by
  unfold game withCode
  exact withMind_wf world sees _ world_wf

/-- the reading at a world state -/
def readingOf : Option W → Option Bool
  | some (_, some b, none, none) => some b
  | some (_, some _, some c, none) => some c
  | _ => none

/-- the readers of the mind -/
def rd : MindOf (Option W × (List Bool × (ℕ × ℕ))) (Option Bool) (List Bool) (ℕ × ℕ) :=
  ⟨fun z => readingOf z.1, fun z => z.2.1, fun z => z.2.2⟩

/-- the states of `world` -/
def worldStates : List (Option W) := none :: (Enum.elems (α := W)).map some

/-- **the mind perceives** (the reading part by the kernel, over the moves of `world`) -/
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

/-- an even mixture of the two guesses -/
def mix : FinDist ℚ Bool := ⟨[(false, 1 / 2), (true, 1 / 2)]⟩

/-- **the procedure**: the majority of the readings, read from the counts; an even mixture at a
tie -/
def proc : ℕ × ℕ → List Bool → sig.E → sig.B → FinDist ℚ Bool := fun c _ _ _ =>
  if c.2 < c.1 then FinDist.pure true else if c.1 < c.2 then FinDist.pure false else mix

/-- the opposite procedure: the minority -/
def opposite : ℕ × ℕ → List Bool → sig.E → sig.B → FinDist ℚ Bool := fun c _ _ _ =>
  if c.2 < c.1 then FinDist.pure false else if c.1 < c.2 then FinDist.pure true else mix

/-- the procedure with the action `a` at the memory `μ` -/
def procAt (μ : List Bool) (a : Bool) : ℕ × ℕ → List Bool → sig.E → sig.B → FinDist ℚ Bool :=
  fun c m e b => if m = μ then FinDist.pure a else proc c m e b

/-- the policy of chance -/
def others : StatePolicy sig (Option W × (List Bool × (ℕ × ℕ))) ℚ := fun _ _ => FinDist.pure true

/-- the closed reality under a procedure -/
def policy (p : ℕ × ℕ → List Bool → sig.E → sig.B → FinDist ℚ Bool) :
    StatePolicy sig (Option W × (List Bool × (ℕ × ℕ))) ℚ :=
  procPolicy game .ai rd p others

theorem mix_isProb : mix.IsProb := by
  refine ⟨fun p hp => ?_, by norm_num [mix, FinDist.mass]⟩
  simp only [mix, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

/-- the closed reality is a policy at the draws, for every procedure with probabilities as values -/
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

theorem proc_isProb (c : ℕ × ℕ) (m : List Bool) (e : sig.E) (b : sig.B) :
    (proc c m e b).IsProb := by
  unfold proc
  split_ifs
  · exact FinDist.isProb_pure _
  · exact FinDist.isProb_pure _
  · exact mix_isProb

theorem policy_isPolicy : (policy proc).IsPolicyAtDraws game := policy_isPolicy' proc proc_isProb

/-- the guess is right at the end state -/
def correct : Option W → Bool
  | some (θ, _, _, some g) => g == θ
  | _ => false

/-- **the probability of a right guess** under a policy -/
def win (σ : StatePolicy sig (Option W × (List Bool × (ℕ × ℕ))) ℚ) : ℚ :=
  ((game.pathLawFrom σ z₀).filter fun h => correct (EventGameForm.endState z₀ h).1).mass

/-- **under the procedure: 3/4** (two readings and the majority do no better than one reading) -/
theorem win_proc : win (policy proc) = 3 / 4 := by decide +kernel

/-- under the opposite procedure: 1/4 -/
theorem win_opposite : win (policy opposite) = 1 / 4 := by decide +kernel

/-- **under a deviation at one memory**: guessing `false` after two readings `true` gives 1/2;
at a tie nothing changes -/
theorem win_deviate : win (policy (procAt [true, true] false)) = 1 / 2 ∧
    win (policy (procAt [true, false] true)) = 3 / 4 := by
  decide +kernel

/-- a deviation at one pair of an event type and a state (a state that also holds ϑ) -/
theorem win_deviateAt :
    win (deviateAt (policy proc) .guess (some (true, some true, some true, none), ([true, true],
      (2, 0))) false) = 15 / 32 := by
  decide +kernel

/-! #### Route I: the memory in the AI player's information -/

/-- the AI player sees its memory -/
def look : Who → List Bool → Option (List Bool) := fun i μ => if i = .ai then some μ else none

/-- the reality on route I -/
def gameI : EventGameForm (sig.withInfo (Option (List Bool))) (Option W × List Bool) ℚ :=
  augmentInfo world look (fun μ _ _ _ => μ) fun μ e y a x' => updMem μ (sees e y a x')

theorem gameI_wf : gameI.WF := augmentInfo_wf world look _ _ world_wf

/-- the majority of a list of readings; an even mixture at a tie -/
def majority (μ : List Bool) : FinDist ℚ Bool :=
  if μ.count false < μ.count true then FinDist.pure true
  else if μ.count true < μ.count false then FinDist.pure false else mix

/-- **the procedure as a profile** on route I -/
def profI : Profile (sig.withInfo (Option (List Bool))) ℚ := fun e b =>
  match e, b.2 with
  | .guess, some μ => majority μ
  | .guess, none => mix
  | _, _ => FinDist.pure true

theorem majority_isProb (μ : List Bool) : (majority μ).IsProb := by
  unfold majority
  split_ifs
  · exact FinDist.isProb_pure _
  · exact FinDist.isProb_pure _
  · exact mix_isProb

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

/-- the opened mover: the AI player -/
def opened : Who → Bool := fun i => decide (i = .ai)

/-- **the tree view of route I** with the AI player opened -/
def view := Resp.treeView gameI opened profI (none, [])

/-- its well-formedness, from `treeView_wf`; the label condition is checked by the kernel -/
theorem view_wf : view.WF :=
  Resp.treeView_wf gameI opened profI (none, []) gameI_wf profI_isPolicy
    ((gameI.noAbsentMindednessB_iff gameI_wf.rank_lt opened _).1 (by decide +kernel))

/-- **one label on route M**: the AI player's information shows nothing, so the tree has one
information set at its move -/
theorem labels_M : (Resp.occLabels game opened z₀).length = 1 := by decide +kernel

/-- **four labels on route I**: one for every view of the two readings -/
theorem labels_I : (Resp.occLabels gameI opened (none, [])).length = 4 := by decide +kernel

end Reality

end Mind
end SafeAgents
