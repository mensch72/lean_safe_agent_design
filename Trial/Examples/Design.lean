import SafeAgents.Power.Metrics
import Trial.Models.Discount
import Trial.Power.Shape

/-!
# Trial: the design counterexamples of plan task 2.12

The specification is `notes/design-examples.md`.  Every quantity that the library does not define
(the trajectory count, the aimed hitting value, the state-wise power-law rule of decision 13) is
an object of these examples, defined here and named so, not a metric of the library.  All
statements are proved, by kernel evaluation through the table evaluators (`linTable_eq`,
`Staged.table_eq`, `gac_eq_table`) or by induction; no `sorry`, no change to the core.

* **Objects.**  `aimValue` (the aimed hitting value of a target, `Staged.linear` with
  `withChoice max` for the human), `nextLandings` (the candidates), `countKernel` (aimed values to
  the power `ζ`), `count` (`V = 1 + K V` by `linSolve`; `count_eq_table`), `returnLaw` (the joint
  law of return time and return state) with `returnLaw_eq_pure`, and `elimConst_eq_table`.
* **(a) Options do not determine counts** (`ExA`).  Both models return to `ye` after time 2 under
  every policy (`returnA`, `returnB`; `attainable_eq`), but the counts are `21/16` and
  `173/128`, the constants after elimination `5/4` and `41/32`, the kernels `1/16` and `9/128`.
* **(b) Sub-moves as waypoints** (`ExB`): the count is `5/4`, and `7/4` if every move is a waypoint.
* **(c) and (P1)** (`ExC`): the chain of `n` steps of duration `1/n` of a human who cannot act has
  the count `Σ_{i ≤ n} (g²)^i` without flags (`count_all`): `n + 1` for the factor 1, unbounded in
  `n`, and at least `(n + 1) (gⁿ)²` for a factor `g ≤ 1` per step, `gⁿ` the factor of the horizon
  (`count_all_ge`); with the flag on the last move only it is `1 + (gⁿ)²` (`count_flagged`).
* **(P2) Uniformisation** (`ExU`): the GAC of reaching `y` is `1/2` in both models (`laplace_eq`
  for every rate), the count `5/4` against `11/8`.
* **(P3) Coinciding events** (`ExS`): both orders with hidden information give the same end laws
  and GAC `1/2`; if the human sees the robot's sub-move, the GAC of the match goal is `1`.
* **(d) Tree 1** (`Tree1`, through `Shape.joint` with the local rule `minRule`): the rule takes
  `(A, A′)` with `X_h(s0) = 9/8` and `D(s0) = 47/36`; bound to `(A, B′)` the robot has
  `D(s0) = 1237/950` (`X_h(s0) = 19/16`), the least of its four pure policies
  (`rule_not_optimal`, `bound_ab_min`).
-/

namespace SafeAgents

namespace Design

open EventGameForm

variable {S : GameSig} {X : Type} [DecidableEq X]

/-- **Object of the design examples (task 2.12), not a metric of the library.**  The staged
recursion of the aimed hitting value of target `y`: a waypoint move contributes its weight if it
lands at `y` and ends the recursion; every other move passes the value on with its weight; the
human `h` takes the maximum over the menu (optimal aiming under full observation). -/
def aimStaged (G : EventGameForm S X ℚ) (w : Move S X → ℚ) (σ : StatePolicy S X ℚ) (h : S.M)
    (y : X) : Staged G ℚ ℚ ℚ :=
  (Staged.linear G σ (fun m => if G.wp m.e m.y then (if m.dst = y then w m else 0) else 0)
    (fun m => if G.wp m.e m.y then 0 else w m) (fun _ => 0)).withChoice
      (fun i => decide (i = h)) max

/-- **Object of the design examples, not a metric of the library.**  The aimed hitting value
`q(y | x)`: the weighted probability that the first waypoint move from `x` lands at `y` when `h`
aims at `y`. -/
def aimValue (G : EventGameForm S X ℚ) (w : Move S X → ℚ) (σ : StatePolicy S X ℚ) (h : S.M)
    (y : X) (x : X) : ℚ :=
  (aimStaged G w σ h y).value 0 x

/-- the staged recursion of the aimed hitting value is local (from the core's lemmas) -/
theorem aimStaged_local (G : EventGameForm S X ℚ) (w : Move S X → ℚ) (σ : StatePolicy S X ℚ)
    (hσ : σ.OnMenu G) (h : S.M) (y : X) : (aimStaged G w σ h y).Local :=
  Staged.withChoice_local (Staged.linear_local G σ hσ _ _ _) _ _

/-- auxiliary: the landing states of the first waypoint moves, with fuel -/
def nextLandingsAux (G : EventGameForm S X ℚ) : ℕ → X → List X
  | 0, _ => []
  | n + 1, x => (G.moves x).flatMap fun m =>
      if G.wp m.e m.y then [m.dst] else nextLandingsAux G n m.dst

/-- **Object of the design examples.**  The candidates of the count kernel: the landing states of
the first waypoint moves from `x`, found through the moves that are not waypoints, with the rank
of `x` as fuel, without repetitions. -/
def nextLandings (G : EventGameForm S X ℚ) (x : X) : List X :=
  (nextLandingsAux G (G.rank x) x).dedup

/-- **Object of the design examples, not a metric of the library.**  The count kernel: every
candidate `y` gets the weight `q(y | x) ^ ζ`. -/
def countKernel (G : EventGameForm S X ℚ) (w : Move S X → ℚ) (σ : StatePolicy S X ℚ) (h : S.M)
    (ζ : ℕ) : FinKernel ℚ X X := fun x =>
  ⟨(nextLandings G x).map fun y => (y, aimValue G w σ h y x ^ ζ)⟩

/-- **Object of the design examples, not a metric of the library.**  The trajectory count: the
solution of `V = 1 + K V` with the count kernel (the discrete recursion with every event a
waypoint and every sub-move not, decision 1). -/
noncomputable def count (G : EventGameForm S X ℚ) (w : Move S X → ℚ) (σ : StatePolicy S X ℚ)
    (h : S.M) (ζ : ℕ) : X → ℚ :=
  linSolve G.rank (fun _ => 1) (countKernel G w σ h ζ).toKern

/-- the table evaluator of the trajectory count on a list of states -/
def countTable (G : EventGameForm S X ℚ) (w : Move S X → ℚ) (σ : StatePolicy S X ℚ) (h : S.M)
    (ζ : ℕ) (xs : List X) (x : X) : ℚ :=
  linTable (fun _ => (1 : ℚ)) (countKernel G w σ h ζ) xs x

/-- **agreement of the table with the trajectory count**, after the Boolean check `linClosedB` -/
theorem count_eq_table (G : EventGameForm S X ℚ) (w : Move S X → ℚ) (σ : StatePolicy S X ℚ)
    (h : S.M) (ζ : ℕ) (xs : List X) (hc : linClosedB G.rank (countKernel G w σ h ζ) xs = true)
    (x : X) (hx : x ∈ xs) : count G w σ h ζ x = countTable G w σ h ζ xs x :=
  (linTable_eq _ xs hc x hx).symm

/-- **Object of the design examples, not a metric of the library.**  The return law: the law of
the pair (total duration, end state) of the complete histories from `x` under `σ`, the duration
of a move read as the mean of its law (for a law of a fixed duration, that duration). -/
def returnLaw (G : EventGameForm S X ℚ) (σ : StatePolicy S X ℚ) (x : X) : FinDist ℚ (ℚ × X) :=
  (G.pathLawFrom σ x).map fun h => ((h.map fun m => (G.hold m).mean).sum, endState x h)

/-- the Boolean check behind `returnLaw_eq_pure`: every complete history from `x` (listed by
`histories`) has the total duration and end state `c` -/
def allReturnB (G : EventGameForm S X ℚ) (x : X) (c : ℚ × X) : Bool :=
  (G.histories (G.rank x) x).all fun h =>
    !(G.isTerminal (endState x h)) ||
      decide (((h.map fun m => (G.hold m).mean).sum, endState x h) = c)

/-- **every option has the same return law**: if every complete history from `x` has the total
duration and end state `c`, then under every state policy that is a policy at the draws the return
law is the point mass at `c` -/
theorem returnLaw_eq_pure (G : EventGameForm S X ℚ) (hG : G.WF) (σ : StatePolicy S X ℚ)
    (hσ : σ.IsPolicyAtDraws G) (x : X) (c : ℚ × X) (hall : allReturnB G x c = true) :
    (returnLaw G σ x).toFinsupp = Meas.pure c := by
  rw [returnLaw, FinDist.toFinsupp_map]
  have hP := G.pathLawFrom_isProb hG σ hσ x
  have key : ∀ h ∈ (G.pathLawFrom σ x).toFinsupp.support,
      (fun h => ((h.map fun m => (G.hold m).mean).sum, endState x h)) h = (fun _ => c) h := by
    intro h hh
    have hc := FinDist.charges_of_mem_support hh
    obtain ⟨hhist, hterm, -⟩ := (G.charges_pathLawFrom_iff hG hσ x h).1 hc
    have hmem : h ∈ G.histories (G.rank x) x :=
      (G.mem_histories _ x h).2 ⟨hhist, G.isHistory_length_le hG.rank_lt h x hhist⟩
    have := List.all_eq_true.1 hall h hmem
    simpa [hterm] using this
  rw [Meas.map, Finsupp.mapDomain_congr key]
  have hm : Meas.mass (G.pathLawFrom σ x).toFinsupp = 1 := hP.2
  simp only [Meas.mass, Finsupp.sum] at hm
  simp only [Finsupp.mapDomain, Finsupp.sum, ← Finsupp.single_finsetSum, hm, Meas.pure]

/-- the first-arrival constant of the library (`elimConst`) for a kernel given by data, computed
by the table over a list (`linTable_eq`) -/
theorem elimConst_eq_table (rank : X → ℕ) (k : FinKernel ℚ X X) (keep : X → Bool) (xs : List X)
    (hc : linClosedB rank (fun x => (k x).filter fun y => !keep y) xs = true) (x : X)
    (hx : x ∈ xs) :
    elimConst rank (fun _ => (1 : ℚ)) k.toKern {y | keep y = false} x
      = linTable (fun _ => (1 : ℚ)) (fun x => (k x).filter fun y => !keep y) xs x := by
  have hk : restrictTo k.toKern {y | keep y = false}
      = FinKernel.toKern (fun x => (k x).filter fun y => !keep y) := by
    funext z
    simp only [restrictTo, FinKernel.toKern, FinDist.toFinsupp_filter, Set.mem_ofPred_eq,
      Bool.not_eq_true']
  rw [elimConst, hk, linTable_eq _ xs hc x hx]

/-- the first-arrival kernel of the library (`elimKernel`) for a kernel given by data, read at a
point through the list form `elimKernelL` -/
theorem elimKernel_apply (rank : X → ℕ) (k : FinKernel ℚ X X) (keep : X → Bool) (x y : X) :
    elimKernel rank k.toKern {y | keep y = false} x y = (elimKernelL rank k keep x).weight y := by
  rw [← elimKernelL_toFinsupp, FinDist.toFinsupp_apply]

/-! ### (a) Options do not determine counts

Two models on the same states: from `ys` one event to an eliminated state, and from there one
event to the terminal state `ye`.  Model A has one route (`z`); in model B the human aims at `z1`
or `z2` and lands at the aimed state with probability 3/4.  Retained: `ys` and `ye`. -/

namespace ExA

inductive Mv | h
  deriving DecidableEq, Repr

inductive Ev | e
  deriving DecidableEq, Repr

inductive St | ys | z | z1 | z2 | ye
  deriving DecidableEq, Repr

inductive Ac | go | aim1 | aim2
  deriving DecidableEq, Repr

instance : Enum St := ⟨[.ys, .z, .z1, .z2, .ye], fun x => by cases x <;> decide, by decide⟩

/-- model A: the human's only action at every state -/
@[reducible] def sigA : GameSig where
  M := Mv
  E := Ev
  B := St
  A := Ac
  kind := fun _ => .player
  owner := fun _ => .h
  menu := fun _ _ => [.go]

/-- model B: the human aims at `z1` or at `z2` from `ys` -/
@[reducible] def sigB : GameSig where
  M := Mv
  E := Ev
  B := St
  A := Ac
  kind := fun _ => .player
  owner := fun _ => .h
  menu := fun
    | _, .ys => [.aim1, .aim2]
    | _, _ => [.go]

def pre : St → FinDist ℚ (Ev × St)
  | .ye => ⟨[]⟩
  | x => ⟨[((.e, x), 1)]⟩

def rank : St → ℕ
  | .ys => 2
  | .ye => 0
  | _ => 1

def gameA : EventGameForm sigA St ℚ where
  info := fun _ x => x
  pre := fun
    | .ys => ⟨[((.e, .ys), 1)]⟩
    | .z => ⟨[((.e, .z), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .e, .ys, .go => FinDist.pure .z
    | .e, .z, .go => FinDist.pure .ye
    | _, _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := rank

def gameB : EventGameForm sigB St ℚ where
  info := fun _ x => x
  pre := fun
    | .ys => ⟨[((.e, .ys), 1)]⟩
    | .z1 => ⟨[((.e, .z1), 1)]⟩
    | .z2 => ⟨[((.e, .z2), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .e, .ys, .aim1 => ⟨[(.z1, 3 / 4), (.z2, 1 / 4)]⟩
    | .e, .ys, .aim2 => ⟨[(.z1, 1 / 4), (.z2, 3 / 4)]⟩
    | .e, .z1, .go => FinDist.pure .ye
    | .e, .z2, .go => FinDist.pure .ye
    | _, _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := rank

/-- the weight of a move: the factor 1/2 for the duration 1 -/
def wA : Move sigA St → ℚ := gameA.weight (WaitLaw.discount 0 fun _ => 1 / 2)
def wB : Move sigB St → ℚ := gameB.weight (WaitLaw.discount 0 fun _ => 1 / 2)

/-- a state policy of the human (its choices are replaced by the maximum in the count) -/
def polA : StatePolicy sigA St ℚ := fun _ _ => FinDist.pure .go
def polB : StatePolicy sigB St ℚ := fun _ x =>
  match x with
  | .ys => FinDist.pure .aim1
  | _ => FinDist.pure .go

/-- the retained states -/
def keep : St → Bool
  | .ys => true
  | .ye => true
  | _ => false

def states : List St := [.ys, .z, .z1, .z2, .ye]

theorem gameA_wf : gameA.WF := gameA.wfB_iff.1 (by decide +kernel)

theorem gameB_wf : gameB.WF := gameB.wfB_iff.1 (by decide +kernel)

/-- **model A: every option returns to `ye` at time 2** -/
theorem returnA (σ : StatePolicy sigA St ℚ) (hσ : σ.IsPolicyAtDraws gameA) :
    (returnLaw gameA σ .ys).toFinsupp = Meas.pure (2, .ye) :=
  returnLaw_eq_pure gameA gameA_wf σ hσ .ys _ (by decide +kernel)

/-- **model B: every option returns to `ye` at time 2** -/
theorem returnB (σ : StatePolicy sigB St ℚ) (hσ : σ.IsPolicyAtDraws gameB) :
    (returnLaw gameB σ .ys).toFinsupp = Meas.pure (2, .ye) :=
  returnLaw_eq_pure gameB gameB_wf σ hσ .ys _ (by decide +kernel)

theorem polA_isPolicy : polA.IsPolicyAtDraws gameA := by
  refine ⟨fun ev x a ha => ?_, fun x p hp hne => ?_⟩
  · simp only [polA] at ha
    rw [FinDist.Charges.of_pure ha]
    simp [EventGameForm.menuAt]
  · exact FinDist.isProb_pure _

theorem polB_isPolicy : polB.IsPolicyAtDraws gameB := by
  refine ⟨fun ev x a ha => ?_, fun x p hp hne => ?_⟩
  · cases x <;> simp only [polB] at ha <;> rw [FinDist.Charges.of_pure ha] <;>
      simp [EventGameForm.menuAt, EventGameForm.infoAt, gameB]
  · cases p.2 <;> exact FinDist.isProb_pure _

/-- **the two macro processes have the same attainable joint laws of return time and return
state** from `ys`: the point mass at `(2, ye)` -/
theorem attainable_eq :
    {d | ∃ σ : StatePolicy sigA St ℚ, σ.IsPolicyAtDraws gameA ∧
        d = (returnLaw gameA σ .ys).toFinsupp}
      = {d | ∃ σ : StatePolicy sigB St ℚ, σ.IsPolicyAtDraws gameB ∧
          d = (returnLaw gameB σ .ys).toFinsupp} := by
  ext d
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨polB, polB_isPolicy, by rw [returnA σ hσ, returnB polB polB_isPolicy]⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨polA, polA_isPolicy, by rw [returnB σ hσ, returnA polA polA_isPolicy]⟩

theorem closedA : linClosedB rank (countKernel gameA wA polA .h 2) states = true := by
  decide +kernel

theorem closedB' : linClosedB rank (countKernel gameB wB polB .h 2) states = true := by
  decide +kernel

theorem closedAZ :
    linClosedB rank (fun x => (countKernel gameA wA polA .h 2 x).filter fun x => !keep x) states
      = true := by
  decide +kernel

theorem closedBZ :
    linClosedB rank (fun x => (countKernel gameB wB polB .h 2 x).filter fun x => !keep x) states
      = true := by
  decide +kernel

/-- the counts at `ys`: 21/16 in model A and 173/128 in model B -/
theorem countA_y : count gameA wA polA .h 2 .ys = 21 / 16 := by
  rw [count_eq_table _ _ _ _ _ states closedA _ (by decide)]
  decide +kernel

theorem countB_y : count gameB wB polB .h 2 .ys = 173 / 128 := by
  rw [count_eq_table _ _ _ _ _ states closedB' _ (by decide)]
  decide +kernel

/-- **the constants after elimination differ**: `c(ys) = 5/4` in model A -/
theorem elimConstA_y :
    elimConst rank (fun _ => (1 : ℚ)) (countKernel gameA wA polA .h 2).toKern
      {x | keep x = false} .ys = 5 / 4 := by
  rw [elimConst_eq_table _ _ _ states closedAZ _ (by decide)]
  decide +kernel

/-- and `c(ys) = 41/32` in model B -/
theorem elimConstB_y :
    elimConst rank (fun _ => (1 : ℚ)) (countKernel gameB wB polB .h 2).toKern
      {x | keep x = false} .ys = 41 / 32 := by
  rw [elimConst_eq_table _ _ _ states closedBZ _ (by decide)]
  decide +kernel

/-- **the kernels after elimination differ**: `K̃(ys, ye) = 1/16` in model A -/
theorem elimKernelA_y :
    elimKernel rank (countKernel gameA wA polA .h 2).toKern {x | keep x = false} .ys .ye
      = 1 / 16 := by
  rw [elimKernel_apply]
  decide +kernel

/-- and `K̃(ys, ye) = 9/128` in model B -/
theorem elimKernelB_y :
    elimKernel rank (countKernel gameB wB polB .h 2).toKern {x | keep x = false} .ys .ye
      = 9 / 128 := by
  rw [elimKernel_apply]
  decide +kernel

end ExA

/-! ### (b) Treating sub-moves as waypoints changes counts -/

namespace ExB

inductive Mv | h | r
  deriving DecidableEq, Repr

inductive Ev | eR | eH
  deriving DecidableEq, Repr

inductive St | x0 | y1 | y2 | z11 | z12 | z21 | z22
  deriving DecidableEq, Repr

inductive Ac | a1 | a2
  deriving DecidableEq, Repr

instance : Enum St :=
  ⟨[.x0, .y1, .y2, .z11, .z12, .z21, .z22], fun x => by cases x <;> decide, by decide⟩

@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := St
  A := Ac
  kind := fun _ => .player
  owner := fun
    | .eR => .r
    | .eH => .h
  menu := fun _ _ => [.a1, .a2]

def game : EventGameForm sig St ℚ where
  info := fun _ x => x
  pre := fun
    | .x0 => ⟨[((.eR, .x0), 1)]⟩
    | .y1 => ⟨[((.eH, .y1), 1)]⟩
    | .y2 => ⟨[((.eH, .y2), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .eR, .x0, .a1 => FinDist.pure .y1
    | .eR, .x0, .a2 => FinDist.pure .y2
    | .eH, .y1, .a1 => FinDist.pure .z11
    | .eH, .y1, .a2 => FinDist.pure .z12
    | .eH, .y2, .a1 => FinDist.pure .z21
    | .eH, .y2, .a2 => FinDist.pure .z22
    | _, _, _ => ⟨[]⟩
  hold := fun m =>
    match m.e with
    | .eR => WaitLaw.none
    | .eH => WaitLaw.fixed 1
  wp := fun
    | .eR, _ => false
    | .eH, _ => true
  rank := fun
    | .x0 => 2
    | .y1 => 1
    | .y2 => 1
    | _ => 0

def gameAll : EventGameForm sig St ℚ := { game with wp := fun _ _ => true }

def w : Move sig St → ℚ := game.weight (WaitLaw.discount 0 fun _ => 1 / 2)

def pol : StatePolicy sig St ℚ := fun
  | .eR, _ => ⟨[(.a1, 1 / 2), (.a2, 1 / 2)]⟩
  | .eH, _ => FinDist.pure .a1

def states : List St := [.x0, .y1, .y2, .z11, .z12, .z21, .z22]

theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

theorem gameAll_wf : gameAll.WF := gameAll.wfB_iff.1 (by decide +kernel)

theorem closed : linClosedB game.rank (countKernel game w pol .h 2) states = true := by
  decide +kernel

theorem closedAll : linClosedB gameAll.rank (countKernel gameAll w pol .h 2) states = true := by
  decide +kernel

theorem count_x0 : count game w pol .h 2 .x0 = 5 / 4 := by
  rw [count_eq_table _ _ _ _ _ states closed _ (by decide)]
  decide +kernel

theorem countAll_x0 : count gameAll w pol .h 2 .x0 = 7 / 4 := by
  rw [count_eq_table _ _ _ _ _ states closedAll _ (by decide)]
  decide +kernel

end ExB

/-! ### (c) and (P1): the chain of a human who cannot act

`chain n wpf`: `n` moves of nature, each of duration `1/n`, along the states `0, …, n`; the moves
are waypoints where `wpf` says so.  `all`: every move is a waypoint (no waypoint flags);
`flagged`: only the move that ends the original event of duration 1 (the one landing at `n`). -/

namespace ExC

inductive Mv | h | nat
  deriving DecidableEq, Repr

inductive Ev | tick
  deriving DecidableEq, Repr

inductive Ac | go
  deriving DecidableEq, Repr

@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := Unit
  A := Ac
  kind := fun
    | .h => .player
    | .nat => .chance
  owner := fun _ => .nat
  menu := fun _ _ => [.go]

/-- the chain with `n` steps of duration `1/n`; the waypoint flag of the move from `k` is
`wpf k` -/
def chain (n : ℕ) (wpf : ℕ → Bool) : EventGameForm sig ℕ ℚ where
  info := fun _ _ => ()
  pre := fun k => if k < n then ⟨[((.tick, k), 1)]⟩ else ⟨[]⟩
  land := fun _ k _ => FinDist.pure (k + 1)
  hold := fun _ => WaitLaw.fixed (1 / n)
  wp := fun _ k => wpf k
  rank := fun k => n - k

/-- no waypoint flags: every move is a waypoint -/
def all : ℕ → Bool := fun _ => true

/-- waypoint flags: only the move that lands at `n` is a waypoint -/
def flagged (n : ℕ) : ℕ → Bool := fun k => decide (k + 1 = n)

/-- the weight of a move under the metric that gives the duration `1/n` the factor `g` (for the
rate 0, `g = 1`) -/
def wt (n : ℕ) (g : ℚ) : Move sig ℕ → ℚ := (chain n all).weight (WaitLaw.discount 0 fun _ => g)

/-- nature's only action -/
def pol : StatePolicy sig ℕ ℚ := fun _ _ => FinDist.pure .go

theorem wt_apply (n : ℕ) (g : ℚ) (m : Move sig ℕ) : wt n g m = g := by
  simp [wt, EventGameForm.weight, chain, WaitLaw.discount, WaitLaw.weightOf, WaitLaw.fixed,
    WaitPiece.discount, FinDist.expect, FinDist.pure]

theorem pol_onMenu (n : ℕ) (wpf : ℕ → Bool) : pol.OnMenu (chain n wpf) := by
  intro e y a ha
  rw [FinDist.Charges.of_pure ha]
  simp [EventGameForm.menuAt]

theorem chain_moves (n : ℕ) (wpf : ℕ → Bool) (k : ℕ) :
    (chain n wpf).moves k = if k < n then [⟨k, .tick, k, .go, k + 1⟩] else [] := by
  unfold EventGameForm.moves
  by_cases hk : k < n <;> simp [chain, hk, FinDist.support, FinDist.pure, EventGameForm.menuAt]

theorem chain_rankLaw (n : ℕ) (wpf : ℕ → Bool) : (chain n wpf).RankLaw := by
  rintro ⟨src, e, y, a, dst⟩ ⟨hpre, -, hland⟩
  simp only [chain] at hpre hland ⊢
  split_ifs at hpre with h
  · obtain ⟨w, hw, -⟩ := hpre
    obtain ⟨w', hw', -⟩ := hland
    simp only [List.mem_singleton, Prod.mk.injEq, FinDist.pure] at hw hw'
    obtain ⟨⟨-, rfl⟩, -⟩ := hw
    obtain ⟨rfl, -⟩ := hw'
    omega
  · obtain ⟨w, hw, -⟩ := hpre
    simp at hw

theorem chain_terminal (n : ℕ) (wpf : ℕ → Bool) (k : ℕ) :
    (chain n wpf).isTerminal k = !decide (k < n) := by
  by_cases hk : k < n <;> simp [EventGameForm.isTerminal, chain, hk]

/-- the aimed value of the next state, without waypoint flags -/
theorem aim_all (n : ℕ) (g : ℚ) (k : ℕ) (hk : k < n) :
    aimValue (chain n all) (wt n g) pol .h (k + 1) k = g := by
  unfold aimValue
  rw [Staged.value_eq (chain_rankLaw n all) (aimStaged_local _ _ _ (pol_onMenu n all) _ _) 0 k]
  simp [Staged.step, aimStaged, Staged.withChoice, Staged.linear, chain, hk, FinDist.expect,
    FinDist.pure, EventGameForm.isTerminal, wt_apply, all, pol]

/-- the aimed value of the end state `n` from `k < n`, with waypoint flags: `g ^ (n - k)` -/
theorem aim_flagged (n : ℕ) (g : ℚ) :
    ∀ d k, n - k = d + 1 → aimValue (chain n (flagged n)) (wt n g) pol .h n k = g ^ (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro k hd
    have hk : k < n := by omega
    have hn : k + 1 = n := by omega
    unfold aimValue
    rw [Staged.value_eq (chain_rankLaw n _) (aimStaged_local _ _ _ (pol_onMenu n _) _ _) 0 k]
    simp [Staged.step, aimStaged, Staged.withChoice, Staged.linear, chain, hk, FinDist.expect,
      FinDist.pure, EventGameForm.isTerminal, wt_apply, flagged, hn, pol]
  | succ d ih =>
    intro k hd
    have hk : k < n := by omega
    have hn : ¬ k + 1 = n := by omega
    have h1 := ih (k + 1) (by omega)
    unfold aimValue at h1 ⊢
    rw [Staged.value_eq (chain_rankLaw n _) (aimStaged_local _ _ _ (pol_onMenu n _) _ _) 0 k]
    generalize (aimStaged (chain n (flagged n)) (wt n g) pol Mv.h n).value 0 = v at h1 ⊢
    simp [Staged.step, aimStaged, Staged.withChoice, Staged.linear, chain, hk, FinDist.expect,
      FinDist.pure, EventGameForm.isTerminal, wt_apply, flagged, hn, pol, h1, pow_succ]
    ring

theorem nextLandings_all (n k : ℕ) :
    nextLandings (chain n all) k = if k < n then [k + 1] else [] := by
  unfold nextLandings
  by_cases hk : k < n
  · obtain ⟨j, hj⟩ : ∃ j, (chain n all).rank k = j + 1 := ⟨n - k - 1, by simp [chain]; omega⟩
    rw [hj, nextLandingsAux, chain_moves, ite_eq_left hk, ite_eq_left hk]
    simp [chain, all]
  · have hj : (chain n all).rank k = 0 := by simp [chain]; omega
    rw [hj, nextLandingsAux, ite_eq_right hk]
    simp

theorem nextLandingsAux_flagged (n : ℕ) :
    ∀ d k fuel, n - k = d + 1 → d + 1 ≤ fuel →
      nextLandingsAux (chain n (flagged n)) fuel k = [n] := by
  intro d
  induction d with
  | zero =>
    intro k fuel hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hk : k < n := by omega
    have hn : k + 1 = n := by omega
    rw [nextLandingsAux, chain_moves, ite_eq_left hk]
    simp [chain, flagged, hn]
  | succ d ih =>
    intro k fuel hd hf
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hk : k < n := by omega
    have hn : ¬ k + 1 = n := by omega
    rw [nextLandingsAux, chain_moves, ite_eq_left hk]
    simp only [chain, flagged, hn, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    exact ih (k + 1) f (by omega) (by omega)

theorem nextLandings_flagged (n k : ℕ) :
    nextLandings (chain n (flagged n)) k = if k < n then [n] else [] := by
  unfold nextLandings
  by_cases hk : k < n
  · rw [nextLandingsAux_flagged n (n - k - 1) k _ (by omega) (by simp [chain]; omega),
      ite_eq_left hk]
    simp
  · have hj : (chain n (flagged n)).rank k = 0 := by simp [chain]; omega
    rw [hj, nextLandingsAux, ite_eq_right hk]
    simp

theorem countKernel_all (n : ℕ) (g : ℚ) (k : ℕ) :
    (countKernel (chain n all) (wt n g) pol .h 2).toKern k
      = if k < n then Finsupp.single (k + 1) (g ^ 2) else 0 := by
  simp only [FinKernel.toKern, countKernel, nextLandings_all]
  by_cases hk : k < n
  · simp [hk, aim_all n g k hk, FinDist.toFinsupp, FinDist.expect]
  · simp [hk, FinDist.toFinsupp, FinDist.expect]

theorem countKernel_flagged (n : ℕ) (g : ℚ) (k : ℕ) :
    (countKernel (chain n (flagged n)) (wt n g) pol .h 2).toKern k
      = if k < n then Finsupp.single n ((g ^ (n - k)) ^ 2) else 0 := by
  simp only [FinKernel.toKern, countKernel, nextLandings_flagged]
  by_cases hk : k < n
  · have h := aim_flagged n g (n - k - 1) k (by omega)
    rw [show n - k - 1 + 1 = n - k by omega] at h
    simp [hk, h, FinDist.toFinsupp, FinDist.expect]
  · simp [hk, FinDist.toFinsupp, FinDist.expect]

/-- auxiliary: the solution of the linear system of a chain with the weight `a` on every step -/
theorem linSolve_chain (n : ℕ) (a : ℚ) (k : Kern ℚ ℕ ℕ)
    (hk : ∀ j, k j = if j < n then Finsupp.single (j + 1) a else 0) :
    ∀ d j, n - j = d → j ≤ n →
      linSolve (fun j => n - j) (fun _ => (1 : ℚ)) k j = ∑ i ∈ Finset.range (d + 1), a ^ i := by
  have hr : RankDecreasing (fun j => n - j) k := by
    intro x y hy
    rw [hk] at hy
    split_ifs at hy with h
    · have := Finsupp.support_single_subset hy
      simp only [Finset.mem_singleton] at this
      subst this
      dsimp only
      omega
    · simp at hy
  intro d
  induction d with
  | zero =>
    intro j hd hj
    rw [linSolve_eq hr, hk, ite_eq_right (by omega)]
    simp [Meas.expect]
  | succ d ih =>
    intro j hd hj
    rw [linSolve_eq hr, hk, ite_eq_left (by omega), Meas.expect, Finsupp.sum_single_index (by simp),
      ih (j + 1) (by omega) (by omega), Finset.sum_range_succ' _ (d + 1)]
    simp [Finset.mul_sum, pow_succ, mul_comm]
    ring

/-- **(P1) the closed form**: without waypoint flags, the count of the human who cannot act at
`j ≤ n` is `∑_{i ≤ n - j} (g²)^i` -/
theorem count_all (n : ℕ) (g : ℚ) (j : ℕ) (hj : j ≤ n) :
    count (chain n all) (wt n g) pol .h 2 j = ∑ i ∈ Finset.range (n - j + 1), (g ^ 2) ^ i :=
  linSolve_chain n (g ^ 2) _ (countKernel_all n g) (n - j) j rfl hj

/-- **(c) without waypoint flags the count at the start is `n + 1`** (rate 0, factor 1) -/
theorem count_all_one (n : ℕ) : count (chain n all) (wt n 1) pol .h 2 0 = n + 1 := by
  rw [count_all n 1 0 (Nat.zero_le n)]
  simp

/-- **(c) it grows without bound** as the step `1/n` shrinks at the fixed horizon 1 -/
theorem count_all_unbounded (M : ℚ) : ∃ n : ℕ, M < count (chain n all) (wt n 1) pol .h 2 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt M
  exact ⟨n, by rw [count_all_one]; linarith⟩

/-- **(c) with waypoint flags the count at the start is `1 + (gⁿ)²`**, the count of the model with
the step 1 whose factor is `gⁿ` -/
theorem count_flagged (n : ℕ) (hn : 0 < n) (g : ℚ) :
    count (chain n (flagged n)) (wt n g) pol .h 2 0 = 1 + (g ^ n) ^ 2 := by
  have hr : RankDecreasing (chain n (flagged n)).rank
      (countKernel (chain n (flagged n)) (wt n g) pol .h 2).toKern := by
    intro x y hy
    rw [countKernel_flagged] at hy
    split_ifs at hy with h
    · have := Finsupp.support_single_subset hy
      simp only [Finset.mem_singleton] at this
      subst this
      simp [chain]
      omega
    · simp at hy
  unfold count
  rw [linSolve_eq hr, countKernel_flagged, ite_eq_left hn, Meas.expect,
    Finsupp.sum_single_index (by simp), linSolve_eq hr, countKernel_flagged]
  simp [Meas.expect]

/-- with the rate 0: the count is 2 for every number of steps -/
theorem count_flagged_one (n : ℕ) (hn : 0 < n) :
    count (chain n (flagged n)) (wt n 1) pol .h 2 0 = 2 := by
  rw [count_flagged n hn 1]
  norm_num

/-- **(P1) the bound**: for `0 ≤ g ≤ 1` the closed form is at least `(n + 1) (gⁿ)²`; at a fixed
horizon with `gⁿ` the factor of the horizon the count grows at least linearly in `n` -/
theorem count_all_ge (n : ℕ) (g : ℚ) (h0 : 0 ≤ g) (h1 : g ≤ 1) :
    (n + 1) * (g ^ n) ^ 2 ≤ count (chain n all) (wt n g) pol .h 2 0 := by
  rw [count_all n g 0 (Nat.zero_le n), Nat.sub_zero]
  have : ∀ i ∈ Finset.range (n + 1), (g ^ n) ^ 2 ≤ (g ^ 2) ^ i := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one h0 h1 (by omega)
  have h := Finset.card_nsmul_le_sum _ _ _ this
  simpa [nsmul_eq_mul] using h

/-! Checks by kernel evaluation for `n = 1, 2, 4, 8`, through the table -/

theorem closed_all (n : ℕ) (hn : n ≤ 8) :
    linClosedB (chain n all).rank (countKernel (chain n all) (wt n 1) pol .h 2)
      (List.range (n + 1)) = true := by
  interval_cases n <;> decide +kernel

theorem check_all :
    (List.map (fun n => countTable (chain n all) (wt n 1) pol .h 2 (List.range (n + 1)) 0)
      [1, 2, 4, 8]) = [2, 3, 5, 9] := by
  decide +kernel

theorem check_flagged :
    (List.map (fun n => countTable (chain n (flagged n)) (wt n 1) pol .h 2 (List.range (n + 1)) 0)
      [1, 2, 4, 8]) = [2, 2, 2, 2] := by
  decide +kernel

end ExC

/-! ### (P2) Uniformisation preserves expected discounted values but adds waypoints

The original model: from `x` one move of nature after a clock of rate 1 to the terminal state
`y`.  The uniformised model, at rate 3 for the first event: from `x0` a clock of rate 3, landing
at `y` with probability 1/3 and with 2/3 at `x1`, a fictitious self-transition (the same world
state, a new model state, since forms are acyclic); from `x1` the clock of rate 1 to `y`.  The
metric's rate is 1, so a clock of rate `Λ` has the weight `Λ / (Λ + 1)`. -/

namespace ExU

inductive Mv | h | nat
  deriving DecidableEq, Repr

inductive Ev | ev
  deriving DecidableEq, Repr

inductive St | x | x0 | x1 | y
  deriving DecidableEq, Repr

inductive Ac | go
  deriving DecidableEq, Repr

instance : Enum St := ⟨[.x, .x0, .x1, .y], fun s => by cases s <;> decide, by decide⟩

@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := Unit
  A := Ac
  kind := fun
    | .h => .player
    | .nat => .chance
  owner := fun _ => .nat
  menu := fun _ _ => [.go]

/-- the law of a clock of rate `Λ` -/
def clock (Λ : ℚ) : WaitLaw ℚ := FinDist.pure [WaitPiece.clock Λ]

/-- the original model -/
def orig : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .x => ⟨[((.ev, .x), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .ev, .x, .go => FinDist.pure .y
    | _, _, _ => ⟨[]⟩
  hold := fun _ => clock 1
  wp := fun _ _ => true
  rank := fun
    | .x => 1
    | _ => 0

/-- the uniformised model, at rate 3 for the first event -/
def unif : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .x0 => ⟨[((.ev, .x0), 1)]⟩
    | .x1 => ⟨[((.ev, .x1), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .ev, .x0, .go => ⟨[(.y, 1 / 3), (.x1, 2 / 3)]⟩
    | .ev, .x1, .go => FinDist.pure .y
    | _, _, _ => ⟨[]⟩
  hold := fun m =>
    match m.y with
    | .x0 => clock 3
    | _ => clock 1
  wp := fun _ _ => true
  rank := fun
    | .x0 => 2
    | .x1 => 1
    | _ => 0

/-- the metric's weight at the rate 1 -/
def wO : Move sig St → ℚ := orig.weight (WaitLaw.discount 1 fun _ => 1)
def wU : Move sig St → ℚ := unif.weight (WaitLaw.discount 1 fun _ => 1)

def pol : StatePolicy sig St ℚ := fun _ _ => FinDist.pure .go

def goal : St → Bool := fun s => decide (s = St.y)

def states : List St := [.x, .x0, .x1, .y]

theorem orig_wf : orig.WF := orig.wfB_iff.1 (by decide +kernel)

theorem unif_wf : unif.WF := unif.wfB_iff.1 (by decide +kernel)

theorem pol_onMenu (G : EventGameForm sig St ℚ) : pol.OnMenu G := by
  intro e s a ha
  rw [FinDist.Charges.of_pure ha]
  simp [EventGameForm.menuAt]

theorem orig_closed : orig.closedB states = true := by decide +kernel

theorem unif_closed : unif.closedB states = true := by decide +kernel

/-- **the expected discounted value is preserved**: GAC of `{y}` is 1/2 in both models -/
theorem gac_orig : orig.gac wO pol goal (fun _ => 0) .x = 1 / 2 := by
  rw [orig.gac_eq_table wO pol (pol_onMenu _) goal _ states orig_closed .x (by decide)]
  decide +kernel

theorem gac_unif : unif.gac wU pol goal (fun _ => 0) .x0 = 1 / 2 := by
  rw [unif.gac_eq_table wU pol (pol_onMenu _) goal _ states unif_closed .x0 (by decide)]
  decide +kernel

/-- the reason, at every rate `ω ≥ 0`: the weights of the two routes to `y` in the uniformised
model sum to the weight of the original clock (memorylessness, as an identity of Laplace
transforms) -/
theorem laplace_eq (ω : ℚ) (hω : 0 ≤ ω) :
    3 / (3 + ω) * (1 / 3 + 2 / 3 * (1 / (1 + ω))) = 1 / (1 + ω) := by
  have h1 : (1 + ω) ≠ 0 := by positivity
  have h3 : (3 + ω) ≠ 0 := by positivity
  field_simp
  ring

theorem closedO : linClosedB orig.rank (countKernel orig wO pol .h 2) states = true := by
  decide +kernel

theorem closedU : linClosedB unif.rank (countKernel unif wU pol .h 2) states = true := by
  decide +kernel

/-- **the counts differ**: 5/4 in the original model, 11/8 in the uniformised one -/
theorem count_orig : count orig wO pol .h 2 .x = 5 / 4 := by
  rw [count_eq_table _ _ _ _ _ states closedO _ (by decide)]
  decide +kernel

theorem count_unif : count unif wU pol .h 2 .x0 = 11 / 8 := by
  rw [count_eq_table _ _ _ _ _ states closedU _ (by decide)]
  decide +kernel

end ExU

/-! ### (P3) Events that coincide: a fixed order plus hidden information

The robot and the human move at the same time; the landing is given by the pair of actions.
`gameRH`: the robot's sub-move first (no time, not a waypoint), then the human's move, in which
the human cannot tell `pl` from `pr`.  `gameHR`: the human's sub-move first, then the robot, who
cannot tell `qu` from `qd`.  `gameObs`: as `gameRH`, but the human sees the robot's sub-move. -/

namespace ExS

inductive Mv | h | r
  deriving DecidableEq, Repr

inductive Ev | eR | eH
  deriving DecidableEq, Repr

inductive St | s0 | pl | pr | qu | qd | lu | ld | ru | rd
  deriving DecidableEq, Repr

inductive Ac | L | R | U | D
  deriving DecidableEq, Repr

instance : Enum Ev := ⟨[.eR, .eH], fun e => by cases e <;> decide, by decide⟩
instance : Enum St :=
  ⟨[.s0, .pl, .pr, .qu, .qd, .lu, .ld, .ru, .rd], fun s => by cases s <;> decide, by decide⟩

@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := St
  A := Ac
  kind := fun _ => .player
  owner := fun
    | .eR => .r
    | .eH => .h
  menu := fun
    | .eR, _ => [.L, .R]
    | .eH, _ => [.U, .D]

/-- the landing state of a pair of actions -/
def out : Ac → Ac → St
  | .L, .U => .lu
  | .L, _ => .ld
  | _, .U => .ru
  | _, _ => .rd

/-- the form with the robot first; `hide` says whether the human cannot tell `pl` from `pr` -/
def gameRobotFirst (hide : Bool) : EventGameForm sig St ℚ where
  info := fun i s =>
    match i, s with
    | .h, .pr => if hide then .pl else .pr
    | _, s => s
  pre := fun
    | .s0 => ⟨[((.eR, .s0), 1)]⟩
    | .pl => ⟨[((.eH, .pl), 1)]⟩
    | .pr => ⟨[((.eH, .pr), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .eR, .s0, .L => FinDist.pure .pl
    | .eR, .s0, .R => FinDist.pure .pr
    | .eH, .pl, a => FinDist.pure (out .L a)
    | .eH, .pr, a => FinDist.pure (out .R a)
    | _, _, _ => ⟨[]⟩
  hold := fun m =>
    match m.e with
    | .eR => WaitLaw.none
    | .eH => WaitLaw.fixed 1
  wp := fun
    | .eR, _ => false
    | .eH, _ => true
  rank := fun
    | .s0 => 2
    | .pl => 1
    | .pr => 1
    | _ => 0

def gameRH : EventGameForm sig St ℚ := gameRobotFirst true
def gameObs : EventGameForm sig St ℚ := gameRobotFirst false

/-- the form with the human first, in which the robot cannot tell `qu` from `qd` -/
def gameHR : EventGameForm sig St ℚ where
  info := fun i s =>
    match i, s with
    | .r, .qd => .qu
    | _, s => s
  pre := fun
    | .s0 => ⟨[((.eH, .s0), 1)]⟩
    | .qu => ⟨[((.eR, .qu), 1)]⟩
    | .qd => ⟨[((.eR, .qd), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .eH, .s0, .U => FinDist.pure .qu
    | .eH, .s0, .D => FinDist.pure .qd
    | .eR, .qu, a => FinDist.pure (out a .U)
    | .eR, .qd, a => FinDist.pure (out a .D)
    | _, _, _ => ⟨[]⟩
  hold := fun m =>
    match m.e with
    | .eH => WaitLaw.none
    | .eR => WaitLaw.fixed 1
  wp := fun
    | .eH, _ => false
    | .eR, _ => true
  rank := fun
    | .s0 => 2
    | .qu => 1
    | .qd => 1
    | _ => 0

/-- the robot mixes evenly; the human plays `a` at every information state -/
def prof (a : Ac) : Profile sig ℚ := fun
  | .eR, _ => ⟨[(.L, 1 / 2), (.R, 1 / 2)]⟩
  | .eH, _ => FinDist.pure a

/-- the human matches the robot's sub-move when it sees it: `U` after `L`, `D` after `R` -/
def profMatch : Profile sig ℚ := fun
  | .eR, _ => ⟨[(.L, 1 / 2), (.R, 1 / 2)]⟩
  | .eH, .pr => FinDist.pure .D
  | .eH, _ => FinDist.pure .U

/-- the goal "match": the robot's and the human's actions agree (`L` with `U`, `R` with `D`) -/
def goal : St → Bool := fun s => decide (s = St.lu) || decide (s = St.rd)

/-- the weight of every move is 1 (no discounting), so values are probabilities -/
def w (G : EventGameForm sig St ℚ) : Move sig St → ℚ := G.weight (WaitLaw.discount 0 fun _ => 1)

def states : List St := [.s0, .pl, .pr, .qu, .qd, .lu, .ld, .ru, .rd]

/-- the law of the end state of the path law from `s0` -/
def endLaw (G : EventGameForm sig St ℚ) (π : Profile sig ℚ) : FinDist ℚ St :=
  (G.pathLawFrom (G.lift π) .s0).map (endState .s0)

theorem gameRH_wf : gameRH.WF := gameRH.wfB_iff.1 (by decide +kernel)
theorem gameHR_wf : gameHR.WF := gameHR.wfB_iff.1 (by decide +kernel)
theorem gameObs_wf : gameObs.WF := gameObs.wfB_iff.1 (by decide +kernel)

theorem prof_isPolicy (a : Ac) (ha : a = .U ∨ a = .D) : (prof a).IsPolicy := by
  rcases ha with rfl | rfl <;> exact (Profile.isPolicyB_iff (prof _)).1 (by decide +kernel)

theorem profMatch_isPolicy : profMatch.IsPolicy :=
  (Profile.isPolicyB_iff profMatch).1 (by decide +kernel)

/-- **the two orders give the same law of the end state**, for each pure action of the human -/
theorem endLaw_U : (endLaw gameRH (prof .U)).toFinsupp = (endLaw gameHR (prof .U)).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

theorem endLaw_D : (endLaw gameRH (prof .D)).toFinsupp = (endLaw gameHR (prof .D)).toFinsupp :=
  (FinDist.equivB_iff _ _).1 (by decide +kernel)

theorem closed_RH : gameRH.closedB states = true := by decide +kernel
theorem closed_HR : gameHR.closedB states = true := by decide +kernel
theorem closed_Obs : gameObs.closedB states = true := by decide +kernel

/-- **the capability of "match" is 1/2 in both orders**, under each pure action of the human -/
theorem gac_RH_U : gameRH.gac (w gameRH) (gameRH.lift (prof .U)) goal (fun _ => 0) .s0 = 1 / 2 := by
  rw [gameRH.gac_eq_table (w gameRH) (gameRH.lift (prof .U))
    (fun e _ => (prof_isPolicy .U (.inl rfl)).onMenu e _) goal _ states closed_RH .s0
    (by decide)]
  decide +kernel

theorem gac_RH_D : gameRH.gac (w gameRH) (gameRH.lift (prof .D)) goal (fun _ => 0) .s0 = 1 / 2 := by
  rw [gameRH.gac_eq_table (w gameRH) (gameRH.lift (prof .D))
    (fun e _ => (prof_isPolicy .D (.inr rfl)).onMenu e _) goal _ states closed_RH .s0
    (by decide)]
  decide +kernel

theorem gac_HR_U : gameHR.gac (w gameHR) (gameHR.lift (prof .U)) goal (fun _ => 0) .s0 = 1 / 2 := by
  rw [gameHR.gac_eq_table (w gameHR) (gameHR.lift (prof .U))
    (fun e _ => (prof_isPolicy .U (.inl rfl)).onMenu e _) goal _ states closed_HR .s0
    (by decide)]
  decide +kernel

theorem gac_HR_D : gameHR.gac (w gameHR) (gameHR.lift (prof .D)) goal (fun _ => 0) .s0 = 1 / 2 := by
  rw [gameHR.gac_eq_table (w gameHR) (gameHR.lift (prof .D))
    (fun e _ => (prof_isPolicy .D (.inr rfl)).onMenu e _) goal _ states closed_HR .s0
    (by decide)]
  decide +kernel

/-- under hidden information the matching profile reads only `pl` and gains nothing: 1/2 -/
theorem gac_RH_match :
    gameRH.gac (w gameRH) (gameRH.lift profMatch) goal (fun _ => 0) .s0 = 1 / 2 := by
  rw [gameRH.gac_eq_table (w gameRH) (gameRH.lift profMatch)
    (fun e _ => profMatch_isPolicy.onMenu e _) goal _ states closed_RH .s0 (by decide)]
  decide +kernel

/-- **without the hidden information the fixed order changes the value**: the human who sees the
robot's sub-move matches it with certainty -/
theorem gac_Obs_match :
    gameObs.gac (w gameObs) (gameObs.lift profMatch) goal (fun _ => 0) .s0 = 1 := by
  rw [gameObs.gac_eq_table (w gameObs) (gameObs.lift profMatch)
    (fun e _ => profMatch_isPolicy.onMenu e _) goal _ states closed_Obs .s0 (by decide)]
  decide +kernel

end ExS

/-! ### (d) Tree 1: the state-wise power-law rule does not maximise L

Tree 1 of the dynamic-consistency note in the exact variant of the plan: no waiting steps,
`γ_h = γ_r = 1/2`, `ζ = 2`, `ξη = 1`, `β_r = ∞` with uniform ties, `ρ = 1`.  At `s0` the human
goes `L` to `s1` or `R` to `s1p`; at `s1` the robot takes `toA` (to `A`) or `toB` (to `B`), at
`s1p` `toA` (to `Ap`) or `toB` (to `Bp`).  The quantities are components of the joint recursion
of decision 13 of the shape tests (`Shape.joint`). -/

namespace Tree1

inductive Mv | h | r
  deriving DecidableEq, Repr

inductive Ev | eH | eR
  deriving DecidableEq, Repr

inductive St | s0 | s1 | s1p | A | B | Ap | Bp
  deriving DecidableEq, Repr

inductive Ac | L | R | toA | toB
  deriving DecidableEq, Repr

/-- the human's goals: `g1 = {A, Ap}`, `g2 = {A, Ap, B}`, `g3 = {Bp}`, the trivial goal and the
impossible goal -/
inductive Goal | g1 | g2 | g3 | triv | imp
  deriving DecidableEq, Repr

instance : Enum Ev := ⟨[.eH, .eR], fun e => by cases e <;> decide, by decide⟩
instance : Enum St :=
  ⟨[.s0, .s1, .s1p, .A, .B, .Ap, .Bp], fun x => by cases x <;> decide, by decide⟩

@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := St
  A := Ac
  kind := fun _ => .player
  owner := fun
    | .eH => .h
    | .eR => .r
  menu := fun
    | .eH, _ => [.L, .R]
    | .eR, _ => [.toA, .toB]

def tree : EventGameForm sig St ℚ where
  info := fun _ x => x
  pre := fun
    | .s0 => ⟨[((.eH, .s0), 1)]⟩
    | .s1 => ⟨[((.eR, .s1), 1)]⟩
    | .s1p => ⟨[((.eR, .s1p), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .eH, .s0, .L => FinDist.pure .s1
    | .eH, .s0, .R => FinDist.pure .s1p
    | .eR, .s1, .toA => FinDist.pure .A
    | .eR, .s1, .toB => FinDist.pure .B
    | .eR, .s1p, .toA => FinDist.pure .Ap
    | .eR, .s1p, .toB => FinDist.pure .Bp
    | _, _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .s0 => 2
    | .s1 => 1
    | .s1p => 1
    | _ => 0

def goals : List Goal := [.g1, .g2, .g3, .triv, .imp]

/-- the meaning of the goals -/
def goalSet : Goal → St → Bool
  | .g1, x => decide (x = .A) || decide (x = .Ap)
  | .g2, x => decide (x = .A) || decide (x = .Ap) || decide (x = .B)
  | .g3, x => decide (x = .Bp)
  | .triv, _ => true
  | .imp, _ => false

/-- the weight of a move, `γ_h = γ_r = 1/2` for the duration 1 -/
def w : Move sig St → ℚ := tree.weight (WaitLaw.discount 0 fun _ => 1 / 2)

/-- the human's goal-conditioned behaviour: `L` for `g1` and `g2`, `R` for `g3`, a fair coin
otherwise -/
def humGoal : Goal → FinDist ℚ Ac
  | .g1 => FinDist.pure .L
  | .g2 => FinDist.pure .L
  | .g3 => FinDist.pure .R
  | _ => ⟨[(.L, 1 / 2), (.R, 1 / 2)]⟩

/-- the believed behaviour without an aim: the average over the five goals with equal weights -/
def humAvg : FinDist ℚ Ac := ⟨[(.L, 3 / 5), (.R, 2 / 5)]⟩

/-- a profile: the human's law `hum`, the robot's action `ra` at `s1` and `rb` at `s1p` -/
def prof (hum : FinDist ℚ Ac) (ra rb : Ac) : Profile sig ℚ := fun
  | .eH, _ => hum
  | .eR, .s1 => FinDist.pure ra
  | .eR, _ => FinDist.pure rb

/-- **Object of the design examples, not a metric of the library.**  The state-wise power-law rule
with `β_r = ∞`: the uniform law on the actions of the menu with the smallest value -/
def minRule (l : List Ac) (q : Ac → ℚ) : FinDist ℚ Ac :=
  ⟨(l.filter fun a => l.all fun b => decide (q a ≤ q b)).map fun a =>
    (a, 1 / ((l.filter fun a => l.all fun b => decide (q a ≤ q b)).length : ℚ))⟩

theorem minRule_onList : Shape.RuleOnList minRule := by
  rintro l q a ⟨wt, hw, -⟩
  simp only [minRule, List.mem_map, Prod.mk.injEq] at hw
  obtain ⟨a', ha', rfl, -⟩ := hw
  exact (List.mem_filter.1 ha').1

theorem minRule_menuLocal : Shape.RuleMenuLocal minRule := by
  intro l q q' h
  have hb : (l.filter fun a => l.all fun b => decide (q a ≤ q b))
      = l.filter fun a => l.all fun b => decide (q' a ≤ q' b) := by
    apply List.filter_congr
    intro a ha
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro H b hb
      have := H b hb
      rwa [h a ha, h b hb] at this
    · intro H b hb
      have := H b hb
      rwa [← h a ha, ← h b hb] at this
  simp only [minRule, hb]

/-- the data of the joint recursion: the robot is an AI player if `ai` says so; otherwise it plays
`ra` at `s1` and `rb` at `s1p`.  Capability components: those of `gacStaged`; aggregate: the
present cost `1 / Σ_g C^g(x)²` with `C^g(x) = 1` at `x ∈ g`, and the factor `γ_r`; score: the
aggregate component of a state–action pair (`γ_r` times the expected long-term cost) -/
def spec (ai : Mv → Bool) (ra rb : Ac) : Shape.JointSpec sig St ℚ Goal where
  ai := ai
  rule := minRule
  score := Prod.snd
  cm := fun g m => w m * (if tree.hit (goalSet g) m then 1 else 0)
  κ := fun g m => w m * (if tree.hit (goalSet g) m then 0 else 1)
  cont := fun _ _ => 0
  σ := fun g => tree.lift (prof (humGoal g) ra rb)
  F := fun x c => 1 / (goals.map fun g => (if goalSet g x then 1 else c g) ^ 2).sum
  κ₀ := w
  σ₀ := tree.lift (prof humAvg ra rb)

/-- the robot follows the state-wise rule -/
def ruleSpec : Shape.JointSpec sig St ℚ Goal := spec (fun i => decide (i = .r)) .toA .toA

/-- the robot is bound to `ra` at `s1` and `rb` at `s1p` -/
def boundSpec (ra rb : Ac) : Shape.JointSpec sig St ℚ Goal := spec (fun _ => false) ra rb

/-- **Object of the design examples.**  `X_h(x) = Σ_g C^g(x)²` from the joint value -/
def Xh (J : Shape.JointSpec sig St ℚ Goal) (x : St) : ℚ :=
  (goals.map fun g => (if goalSet g x then 1 else (Shape.jointValue tree J x).1 g) ^ 2).sum

/-- the long-term cost `D(x)`, the aggregate component of the joint value -/
def Dcost (J : Shape.JointSpec sig St ℚ Goal) (x : St) : ℚ := (Shape.jointValue tree J x).2

def states : List St := [.s0, .s1, .s1p, .A, .B, .Ap, .Bp]

theorem tree_wf : tree.WF := tree.wfB_iff.1 (by decide +kernel)

theorem tree_closed : tree.closedB states = true := by decide +kernel

theorem prof_onMenu (hum : FinDist ℚ Ac) (hh : hum = humAvg ∨ ∃ g, hum = humGoal g) (ra rb : Ac)
    (hra : ra = .toA ∨ ra = .toB) (hrb : rb = .toA ∨ rb = .toB) :
    (tree.lift (prof hum ra rb)).OnMenu tree := by
  have hl : (prof hum ra rb).IsPolicy := by
    rcases hra with rfl | rfl <;> rcases hrb with rfl | rfl <;>
      rcases hh with rfl | ⟨g, rfl⟩ <;> (try cases g) <;>
      exact (Profile.isPolicyB_iff (prof _ _ _)).1 (by decide +kernel)
  exact fun e _ => hl.onMenu e _

theorem spec_local (ai : Mv → Bool) (ra rb : Ac) (hra : ra = .toA ∨ ra = .toB)
    (hrb : rb = .toA ∨ rb = .toB) : (Shape.joint tree (spec ai ra rb)).Local :=
  Shape.joint_local tree (spec ai ra rb) minRule_onList minRule_menuLocal
    (fun g => prof_onMenu _ (.inr ⟨g, rfl⟩) ra rb hra hrb) (prof_onMenu _ (.inl rfl) ra rb hra hrb)

/-- the joint value through the table evaluator -/
theorem jointValue_eq_table (ai : Mv → Bool) (ra rb : Ac) (hra : ra = .toA ∨ ra = .toB)
    (hrb : rb = .toA ∨ rb = .toB) (x : St) (hx : x ∈ states) :
    Shape.jointValue tree (spec ai ra rb) x
      = tableValue (Shape.joint tree (spec ai ra rb)).step 0 states x :=
  (Staged.table_eq (spec_local ai ra rb hra hrb) 0 states tree_closed x hx).symm

/-- the present costs of the outcomes: `1/3` at `A` and `Ap`, `1/2` at `B` and `Bp` -/
theorem cost_outcomes :
    (Dcost ruleSpec .A, Dcost ruleSpec .B, Dcost ruleSpec .Ap, Dcost ruleSpec .Bp)
      = (1 / 3, 1 / 2, 1 / 3, 1 / 2) := by
  simp only [Dcost, ruleSpec]
  rw [jointValue_eq_table _ _ _ (.inl rfl) (.inl rfl) _ (by decide),
    jointValue_eq_table _ _ _ (.inl rfl) (.inl rfl) _ (by decide),
    jointValue_eq_table _ _ _ (.inl rfl) (.inl rfl) _ (by decide),
    jointValue_eq_table _ _ _ (.inl rfl) (.inl rfl) _ (by decide)]
  decide +kernel

/-- **the rule takes `toA` at `s1` and at `s1p`** (to `A` and to `Ap`): the induced rule is the
point mass there -/
theorem rule_s1 : (Shape.inducedRule tree ruleSpec .s1 .eR .s1).entries = [(.toA, 1)] := by
  decide +kernel

theorem rule_s1p : (Shape.inducedRule tree ruleSpec .s1p .eR .s1p).entries = [(.toA, 1)] := by
  decide +kernel

/-- under the rule: `X_h(s0) = 9/8` and `D(s0) = 47/36` -/
theorem Xh_rule : Xh ruleSpec .s0 = 9 / 8 := by
  simp only [Xh, ruleSpec]
  rw [jointValue_eq_table _ _ _ (.inl rfl) (.inl rfl) _ (by decide)]
  decide +kernel

theorem D_rule : Dcost ruleSpec .s0 = 47 / 36 := by
  simp only [Dcost, ruleSpec]
  rw [jointValue_eq_table _ _ _ (.inl rfl) (.inl rfl) _ (by decide)]
  decide +kernel

/-- the robot's four pure policies -/
theorem D_bound_aa : Dcost (boundSpec .toA .toA) .s0 = 47 / 36 := by
  simp only [Dcost, boundSpec]
  rw [jointValue_eq_table _ _ _ (.inl rfl) (.inl rfl) _ (by decide)]
  decide +kernel

theorem D_bound_ab : Dcost (boundSpec .toA .toB) .s0 = 1237 / 950 := by
  simp only [Dcost, boundSpec]
  rw [jointValue_eq_table _ _ _ (.inl rfl) (.inr rfl) _ (by decide)]
  decide +kernel

theorem D_bound_ba : Dcost (boundSpec .toB .toA) .s0 = 14513 / 10200 := by
  simp only [Dcost, boundSpec]
  rw [jointValue_eq_table _ _ _ (.inr rfl) (.inl rfl) _ (by decide)]
  decide +kernel

theorem D_bound_bb : Dcost (boundSpec .toB .toB) .s0 = 509 / 360 := by
  simp only [Dcost, boundSpec]
  rw [jointValue_eq_table _ _ _ (.inr rfl) (.inr rfl) _ (by decide)]
  decide +kernel

theorem Xh_bound_ab : Xh (boundSpec .toA .toB) .s0 = 19 / 16 := by
  simp only [Xh, boundSpec]
  rw [jointValue_eq_table _ _ _ (.inl rfl) (.inr rfl) _ (by decide)]
  decide +kernel

/-- **the state-wise rule does not maximise L**: bound to `(toA, toB)`, that is `(A, B′)`, the
robot has the lower long-term cost at the root, `1237/950 < 47/36` -/
theorem rule_not_optimal : Dcost (boundSpec .toA .toB) .s0 < Dcost ruleSpec .s0 := by
  rw [D_bound_ab, D_rule]
  norm_num

/-- and `(A, B′)` minimises the long-term cost at the root among the robot's four pure policies -/
theorem bound_ab_min (ra rb : Ac) (hra : ra = .toA ∨ ra = .toB) (hrb : rb = .toA ∨ rb = .toB) :
    Dcost (boundSpec .toA .toB) .s0 ≤ Dcost (boundSpec ra rb) .s0 := by
  rcases hra with rfl | rfl <;> rcases hrb with rfl | rfl <;>
    simp only [D_bound_aa, D_bound_ab, D_bound_ba, D_bound_bb] <;> norm_num

end Tree1

end Design

end SafeAgents
