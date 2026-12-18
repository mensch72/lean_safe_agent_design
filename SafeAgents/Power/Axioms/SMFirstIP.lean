import SafeAgents.Power.Axioms.SMFirstGAC
import SafeAgents.Power.Axioms.SMLevels

/-!
# The leak of the level I on the SemiMarkov domain

Counter-models of the separable and of the logarithmic form of the level I on the SemiMarkov
domain (step Y6 of `notes/phase-a-g-semimarkov.md`, Section 6; the claims `SMFirstTheoremIPSep`
and `SMFirstTheoremIP` of its Section 3.3).  The readings of the level I (`SMIPAt`) range over
every admissible situation of the SemiMarkov domain, while the axioms of the level C bind the
capability on the timed part only, except (C2a), which says where it is 0.  Where no time is in
the state (`Timeable` fails) the capability is free but for its zeros, so a realised profile can
have an entry outside `[0, 1]`.

The leak of `C₀` (`leakC`) is `C₀` on the timed part and `weird` elsewhere: 5 for a goal of the
probability 1 when every goal of the human has a positive probability, else the probability
capped at 1, and 0 where the probability is 0.  The leak of `I₀` (`leakI`) is `I₀` on the timed
part and `lam ld (inner φ m)` elsewhere, for the profile `m` of `weird`; in `inner φ m` an entry 5
weighs `card m + 1`, any other entry `y` weighs `φ y` (`psi`).

* The level C passes to the leak: (C1c), (C2a), (C3-t), and (C4-t) and (C5a) read at the end of
  the event (`axiomC1cSM_leakC` to `axiomC5aSMEnd_leakC`); so does (I7-S) (`axiomI7SSM_leakI`),
  which reads timed situations only.
* If the timed part has the logarithmic form with its entries in `[0, 1]` (`TimedShape`), every
  realised profile of the leak has the shape `Shape` (`shape_of_smIPAt`), and on such profiles
  (I1a), (I2a), (I3a) and (I4b) hold (`axiomI1aSM_of_shape` to `axiomI4bSM_of_shape`): an entry 5
  weighs more than any other entry, the entries 5 of near profiles are at the same places, and a
  profile with an entry 5 has no entry 0, so (I4b) never meets one.
* The leak gadget (`sit`: one event from `root` to `hit` or `miss`; with the exponential wait
  `clock` no time is in the state) realises every profile `5 ::ₘ replicate k p`, `p ∈ (0, 1)`
  (`realise`).  The profiles `{5, 1/2}` and `{5, z, z}` with `f z = f (1/2) / 2` refute every
  separable form (`not_smIPSeparable_of_shape`).
* `exists_not_smIPSeparable`: the leak of `levelCEndGAC 1` and of `logSumI (levelCEndGAC 1)` meets
  the hypotheses of `SMFirstTheoremIPSep` without its conclusion.  `exists_not_smIPLogForm`: from
  objects that meet the level C and have the logarithmic form, the leak meets the same hypotheses
  ((I7-S) included) without the form; the capability of the timed part lies in `[0, 1]`
  (`capv_mem_Icc_of_axioms`).
* `AxiomC01SM`: the capability lies in `[0, 1]` on the whole domain.  The leak fails it
  (`not_axiomC01SM_leakC`); the repairs of the two claims add it.
-/

namespace SafeAgents

section C01

variable {K : Type} [Field K] [LinearOrder K]

/-- **(C01), the capability lies in `[0, 1]`**, at the start states of every admissible situation
of the SemiMarkov domain, for the goals of the counted humans (the timed part and the rest).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C) that the axiom constrains

The result is the proposition that `C` meets (C01) on the SemiMarkov domain. -/
def AxiomC01SM (C : GACObject K) : Prop :=
  ∀ (σ : SemiMarkovSit K) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
    σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : K) 1

end C01

namespace SMLeak

open SMGadget (sig Mv not_charges_zero)

variable {l : WaitLaw ℝ}

/-- **The states of the leak gadget**.

The result is the type of the states; its constructors are below. -/
inductive St : Type
  /-- the state where the one event starts -/
  | root
  /-- the terminal state where the event hits -/
  | hit
  /-- the terminal state where the event misses -/
  | miss
  deriving DecidableEq

/-- **The world model of the leak gadget**: at `root` one event lands at `hit` with the
probability `p` and at `miss` with the probability `1 − p`; every move waits by the law `l`.

* `l`: the law of the wait
* `p`: the probability of `hit`

The result is the world model over ℝ. -/
noncomputable def world (l : WaitLaw ℝ) (p : ℝ) : WorldModel sig St ℝ where
  info := fun _ _ => ()
  pre := fun
    | .root => FinDist.pure ((), St.root)
    | _ => FinDist.zero
  land := fun _ y _ => match y with
    | .root => ⟨[(St.hit, p), (St.miss, 1 - p)]⟩
    | _ => FinDist.zero
  hold := fun _ => l
  wp := fun _ _ => true
  rank := fun
    | .root => 1
    | _ => 0
  importance := FinDist.zero

/-- **The goals of the leak gadget as predicates**: `none` is every state but `root`, `some i`
is the state `hit`.

* `k`: the number of goals `some i`
* `a`: the goal
* `x`: the state

The result is whether `x` lies in `a`. -/
def target {k : ℕ} (a : Option (Fin k)) (x : St) : Bool :=
  match a, x with
  | none, .root => false
  | none, _ => true
  | some _, .hit => true
  | some _, _ => false

/-- **The goals of the leak gadget**: `none`, then `some i` for `i < k`.

* `k`: the number of goals `some i`

The result is the list of the goals. -/
def goals (k : ℕ) : List (Option (Fin k)) := none :: (List.finRange k).map some

/-- **The record of the humans of the leak gadget**: the robot is `robot`, the relevant human
`human`; every mover has the listed goals `goals k` with the volume 1; every weight is 1.

* `k`: the number of goals `some i`

The result is the record over ℝ. -/
noncomputable def record (k : ℕ) :
    HumanModel sig (GoalSet (Option (Fin k)) (Option (Fin k)) St ℝ) (Option (Fin k)) St ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => [Mv.human]
  goals := fun _ => GoalSet.listed (goals k) target fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- **The leak gadget as a situation of the SemiMarkov domain**: every state is a start state;
the profile plays `()`.

* `k`: the number of goals `some i`
* `l`: the law of the wait
* `p`: the probability of `hit`

The result is the situation over ℝ. -/
@[reducible] noncomputable def sit (k : ℕ) (l : WaitLaw ℝ) (p : ℝ) : SemiMarkovSit ℝ where
  S := sig
  X := St
  Γ := Option (Fin k)
  decX := inferInstance
  W := world l p
  H := record k
  r := Mv.robot
  humans := [Mv.human]
  start := fun _ => true
  π := fun _ _ => FinDist.pure ()

/-- The move from `root` to `hit`.

It has no parameters; the result is the move. -/
def mHit : Move sig St := ⟨St.root, (), St.root, (), St.hit⟩

/-- The move from `root` to `miss`.

It has no parameters; the result is the move. -/
def mMiss : Move sig St := ⟨St.root, (), St.root, (), St.miss⟩

/-- Every move of the leak gadget is `mHit` or `mMiss`.

* `l`: the law of the wait (implicit)
* `p`: the probability of `hit` (implicit)
* `m`: the move (implicit)
* `hm`: `m` is a move of `world l p`

The result is `m = mHit ∨ m = mMiss`. -/
theorem isMove_cases {p : ℝ} {m : Move sig St} (hm : (world l p).IsMove m) :
    m = mHit ∨ m = mMiss := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, -, hland⟩ := hm
  cases e
  cases a
  cases src with
  | root =>
    have hy : y = St.root := congrArg Prod.snd (FinDist.Charges.of_pure hpre)
    subst hy
    obtain ⟨w, hw, -⟩ := hland
    simp only [world, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hw
    rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  | hit => exact (not_charges_zero hpre).elim
  | miss => exact (not_charges_zero hpre).elim

/-- Every move of the leak gadget lowers the rank.

* `l`: the law of the wait (implicit)
* `p`: the probability of `hit`

The result is `(world l p).toEventGameForm.RankLaw`. -/
theorem rankLaw (p : ℝ) : (world l p).toEventGameForm.RankLaw := by
  intro m hm
  rcases isMove_cases hm with rfl | rfl <;> simp [world, mHit, mMiss]

/-- The event game form of the leak gadget is well formed, for a probability `p`.

* `l`: the law of the wait (implicit)
* `hl`: the law of the wait is well formed
* `p`: the probability of `hit` (implicit)
* `hp`: `p ∈ [0, 1]`

The result is `(world l p).toEventGameForm.WF`. -/
theorem gameWF (hl : l.WF) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (world l p).toEventGameForm.WF where
  pre_nonneg := by
    intro x q hq
    cases x <;> simp [world, FinDist.pure, FinDist.zero] at hq
    rw [hq]
    norm_num
  pre_mass := by
    intro x
    cases x <;> simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.pure, FinDist.zero]
  menu_ok := by intro x q _; simp [EventGameForm.menuAt]
  chance_forced := by intro x q _ _; simp [EventGameForm.menuAt]
  land_prob := by
    intro x q hq a _
    obtain ⟨e, y⟩ := q
    cases x with
    | root =>
      have hy := FinDist.Charges.of_pure hq
      simp only [Prod.mk.injEq] at hy
      obtain ⟨-, rfl⟩ := hy
      refine ⟨fun q hq => ?_, ?_⟩
      · simp only [world, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact hp.1
        · exact sub_nonneg.2 hp.2
      · simp [world, FinDist.mass]
    | hit => exact (not_charges_zero hq).elim
    | miss => exact (not_charges_zero hq).elim
  rank_lt := rankLaw p
  hold_wf := fun _ _ => hl

/-- **The exponential wait of the rate 1**: the law `WaitPiece.clock 1`, which is no fixed
duration.

It has no parameters; the result is the law. -/
noncomputable def clock : WaitLaw ℝ := FinDist.pure [WaitPiece.clock 1]

/-- The exponential wait of the rate 1 is well formed.

It has no parameters; the result is `clock.WF`. -/
theorem clock_wf : clock.WF := by
  refine ⟨FinDist.isProb_pure _, fun ps hps q hq => ?_⟩
  have := FinDist.Charges.of_pure hps
  subst this
  simp only [List.mem_singleton] at hq
  subst hq
  exact one_pos

/-- A fixed wait of a duration that is not negative is well formed.

* `d`: the duration (implicit)
* `hd`: `0 ≤ d`

The result is `(WaitLaw.fixed d).WF`. -/
theorem fixed_wf {d : ℝ} (hd : 0 ≤ d) : (WaitLaw.fixed d : WaitLaw ℝ).WF := by
  refine ⟨FinDist.isProb_pure _, fun ps hps q hq => ?_⟩
  have := FinDist.Charges.of_pure hps
  subst this
  simp only [List.mem_singleton] at hq
  subst hq
  exact hd

/-- No time is in the state of the leak gadget with the wait `clock`, for `0 < p`: the move
`mHit` waits by the law `WaitPiece.clock 1`, which is no fixed duration.

* `p`: the probability of `hit` (implicit)
* `hp`: `0 < p`
* `t`, `τ`: the time and the event times

The result is `¬ (world clock p).toEventGameForm.Timed WaitLaw.fixed t τ`. -/
theorem not_timed {p : ℝ} (hp : 0 < p) (t τ : St → ℝ) :
    ¬ (world clock p).toEventGameForm.Timed WaitLaw.fixed t τ := by
  intro hT
  have hm : (world clock p).IsMove mHit := by
    refine ⟨⟨1, by simp [world, mHit, FinDist.pure], one_ne_zero⟩, ?_, ⟨p, ?_, hp.ne'⟩⟩
    · simp [EventGameForm.menuAt, mHit, sig]
    · simp [world, mHit]
  have h := (hT.time mHit hm).1 rfl
  simp [world, clock, WaitLaw.fixed, FinDist.pure] at h

/-- The record of the humans of the leak gadget is well formed.

* `l`: the law of the wait (implicit)
* `k`: the number of goals `some i`
* `p`: the probability of `hit`

The result is `(record k).WF (world l p).toEventGameForm GoalSet.toGoalFamily`. -/
theorem recordWF (k : ℕ) (p : ℝ) :
    (record k).WF (world l p).toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [record, sig]
  relevant_nodup := by intro _; simp [record]
  relevant_believed := by
    intro _ i hi
    simp [record] at hi
    subst hi
    simp [believed, record, sig]
  joint_isPolicy := by
    refine ⟨fun e he => ?_, fun s q _ hg => ?_⟩
    · simp [believed, record, sig] at he
    · simp [believed, record, sig] at hg
  cond_isPolicy := by
    intro _ _ _ _ _ _ _
    refine ⟨fun e he => ?_, fun s q _ hg => ?_⟩
    · simp [believed, record, sig] at he
    · simp [believed, record, sig] at hg

/-- The goal sets of every mover of the leak gadget are well formed.

* `k`: the number of goals `some i`
* `h`: the mover

The result is `((record k).goals h).WF`. -/
theorem goals_wf (k : ℕ) (h : Mv) : ((record k).goals h).WF where
  volume_pos := by intro _ _; simp [record, GoalSet.listed]
  aims_reach := by intro _ _ _ _; simp [record, GoalSet.listed]
  aims_waypoints := by intro _ _ _ hm; simp [record, GoalSet.listed] at hm

/-- The goals of the leak gadget are listed without repetitions.

* `k`: the number of goals `some i`

The result is `(goals k).Nodup`. -/
theorem goals_nodup (k : ℕ) : (goals k).Nodup :=
  List.nodup_cons.2 ⟨by simp, (List.nodup_finRange k).map (Option.some_injective _)⟩

/-- The leak gadget meets the clauses of the SemiMarkov domain, for a probability `p`.

* `l`: the law of the wait (implicit)
* `k`: the number of goals `some i`
* `hl`: the law of the wait is well formed
* `p`: the probability of `hit` (implicit)
* `hp`: `p ∈ [0, 1]`

The result is `IsSemiMarkov` of the world model, the record, the robot, the humans and the start
states of `sit k l p`. -/
theorem isSemiMarkov (k : ℕ) (hl : l.WF) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsSemiMarkov (sit k l p).W (sit k l p).H (sit k l p).r (sit k l p).humans
      (sit k l p).start where
  gameWF := gameWF hl hp
  dataWF := ⟨recordWF k p, fun h _ => goals_wf k h⟩
  flat := by intro _ h hh g _; simp [sit, record, GoalSet.listed]
  posWeights := by intro _ _ _; simp [sit, record]
  robot := by intro i; cases i <;> simp [sit, record]
  relevant_eq := by intro _; rfl
  listed := by intro h _; exact ⟨_, _, _, rfl⟩
  reach := by intro h _ g _; exact ⟨_, rfl⟩
  starts := ⟨fun _ _ _ => rfl, fun _ _ hw => by simp [sit, world] at hw⟩
  sub := fun _ _ hw => by simp [sit, world] at hw

/-- The policy of the leak gadget: the action `()` at every event.

It has no parameters; the result is the state policy. -/
def pol : StatePolicy sig St ℝ := fun _ _ => FinDist.pure ()

/-- The policy `pol` plays on the menu.

* `l`: the law of the wait (implicit)
* `p`: the probability of `hit`

The result is `pol.OnMenu (world l p).toEventGameForm`. -/
theorem pol_onMenu (p : ℝ) : pol.OnMenu (world l p).toEventGameForm :=
  fun _ _ _ _ => List.mem_singleton.2 rfl

/-- The capability of the record of the leak gadget is the goal-attainment capability under
`pol`.

* `l`: the law of the wait (implicit)
* `k`: the number of goals `some i`
* `p`: the probability of `hit`
* `w`: the weights of the moves
* `h`: the mover
* `cont`: the continuation values
* `g`: the goal
* `x`: the state

The result is the equality of `(sit k l p).H.cap` with `gac` of `target g` under `pol`. -/
theorem cap_eq (k : ℕ) (p : ℝ) (w : Move sig St → ℝ) (h : Mv) (cont : St → ℕ → ℝ)
    (g : Option (Fin k)) (x : St) :
    (sit k l p).H.cap (sit k l p).W.toEventGameForm w (sit k l p).π h cont g x =
      (world l p).gac w pol (target g) (fun y => cont y 0) x := rfl

/-- The expectation over the moves from `root`: `mHit` with the probability `p`, `mMiss` with
the probability `1 − p`.

* `l`: the law of the wait (implicit)
* `p`: the probability of `hit`
* `F`: the integrand on the moves

The result is `((world l p).moveLaw pol root).expect F = p * F mHit + (1 − p) * F mMiss`. -/
theorem expect_moveLaw_root (p : ℝ) (F : Move sig St → ℝ) :
    ((world l p).moveLaw pol St.root).expect F = p * F mHit + (1 - p) * F mMiss := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp only [world, pol, FinDist.expect_pure]
  simp [FinDist.expect, mHit, mMiss]

/-- The capability with the weight 1 below a terminal state is 0.

* `l`: the law of the wait (implicit)
* `p`: the probability of `hit`
* `g`: the target
* `x`: the state (implicit)
* `hx`: `x` is `hit` or `miss`

The result is `(world l p).gacBelow (fun _ => 1) pol g (fun _ => 0) x = 0`. -/
theorem gacBelow_leaf (p : ℝ) (g : St → Bool) {x : St} (hx : x ≠ St.root) :
    (world l p).gacBelow (fun _ => 1) pol g (fun _ => 0) x = 0 := by
  rw [EventGameForm.gacBelow_eq _ (rankLaw p) _ pol (pol_onMenu p)]
  have hM : (world l p).moveLaw pol x = FinDist.zero := by
    cases x
    · exact absurd rfl hx
    · rfl
    · rfl
  simp only [EventGameForm.moveLawAt, hM]
  simp [FinDist.reweight, FinDist.zero, FinDist.expect]

/-- **The capability of the goal `none` at `root`** with the weight `w` of the moves: every move
leaves `root` and hits `none`.

* `l`: the law of the wait (implicit)
* `k`: the number of goals `some i`
* `p`: the probability of `hit`
* `w`: the weight of the moves
* `h`: the mover

The result is that the capability is `p * w mHit + (1 − p) * w mMiss`. -/
theorem cap_none_weight (k : ℕ) (p : ℝ) (w : Move sig St → ℝ) (h : Mv) :
    (sit k l p).H.cap (sit k l p).W.toEventGameForm w (sit k l p).π h (fun _ _ => 0) none
      St.root = p * w mHit + (1 - p) * w mMiss := by
  rw [cap_eq, EventGameForm.gac]
  simp only [target, Bool.false_eq_true, ↓reduceIte]
  rw [EventGameForm.gacBelow_eq _ (rankLaw p) _ pol (pol_onMenu p), EventGameForm.moveLawAt,
    FinDist.expect_reweight, expect_moveLaw_root]
  have hT : (world l p).isTerminal St.root = false := rfl
  have h1 : (world l p).hit (target (none : Option (Fin k))) mHit = true := rfl
  have h2 : (world l p).hit (target (none : Option (Fin k))) mMiss = true := rfl
  simp only [hT, h1, h2, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, zero_add]

/-- **The probability of the goal `none` at `root` is 1**: every move leaves `root`.

* `l`: the law of the wait (implicit)
* `k`: the number of goals `some i`
* `p`: the probability of `hit`
* `h`: the mover

The result is that the capability with the weight 1 is 1. -/
theorem cap_none (k : ℕ) (p : ℝ) (h : Mv) :
    (sit k l p).H.cap (sit k l p).W.toEventGameForm (fun _ => 1) (sit k l p).π h
      (fun _ _ => 0) none St.root = 1 := by
  rw [cap_none_weight]
  ring

/-- **The probability of a goal `some i` at `root` is `p`**: it is hit by `mHit` only.

* `l`: the law of the wait (implicit)
* `k`: the number of goals `some i`
* `p`: the probability of `hit`
* `h`: the mover
* `i`: the index of the goal

The result is that the capability with the weight 1 is `p`. -/
theorem cap_some (k : ℕ) (p : ℝ) (h : Mv) (i : Fin k) :
    (sit k l p).H.cap (sit k l p).W.toEventGameForm (fun _ => 1) (sit k l p).π h (fun _ _ => 0)
      (some i) St.root = p := by
  rw [cap_eq, EventGameForm.gac]
  simp only [target, Bool.false_eq_true, ↓reduceIte]
  rw [EventGameForm.gacBelow_eq _ (rankLaw p) _ pol (pol_onMenu p), EventGameForm.moveLawAt,
    FinDist.expect_reweight, expect_moveLaw_root]
  have hT : (world l p).isTerminal St.root = false := rfl
  have h1 : (world l p).hit (target (some i)) mHit = true := rfl
  have h2 : (world l p).hit (target (some i)) mMiss = false := rfl
  have h3 : mMiss.dst = St.miss := rfl
  simp only [hT, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, zero_add,
    gacBelow_leaf p _ (show St.miss ≠ St.root by decide), mul_zero, add_zero]

/-- **Weak coverage in the leak gadget**: the goal `none` has the capability 1 with the weight 1
at every state: at `root` by `cap_none`, elsewhere it holds.

* `l`: the law of the wait (implicit)
* `k`: the number of goals `some i`
* `p`: the probability of `hit`

The result is `WeakCoverage` of `sit k l p` at its start states. -/
theorem weakCoverage (k : ℕ) (p : ℝ) :
    WeakCoverage (sit k l p).W (sit k l p).H (sit k l p).π (sit k l p).humans
      (sit k l p).start := by
  intro h _ x _
  refine ⟨none, List.mem_cons_self, ?_⟩
  cases x with
  | root => rw [cap_none]; exact one_pos
  | hit => rw [cap_eq, EventGameForm.gac]; simp [target]
  | miss => rw [cap_eq, EventGameForm.gac]; simp [target]

/-- **The leak gadget is admissible**, for a probability `p`.

* `l`: the law of the wait (implicit)
* `k`: the number of goals `some i`
* `hl`: the law of the wait is well formed
* `p`: the probability of `hit` (implicit)
* `hp`: `p ∈ [0, 1]`

The result is `(sit k l p).Adm`. -/
theorem sit_adm (k : ℕ) (hl : l.WF) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (sit k l p).Adm :=
  ⟨isSemiMarkov k hl hp, ⟨fun _ _ _ _ => List.mem_singleton.2 rfl,
    fun _ _ _ => FinDist.isProb_pure _⟩, weakCoverage k p⟩


/-! ### The objects of the leak -/

section Objects

variable {S : GameSig} {Γ A X : Type}

/-- **a world model with the time in the state**: some time and event times make it timed.

* `S`, `X`: the signature and the states (implicit)
* `W`: the world model over ℝ

The result is `∃ t τ, W.toEventGameForm.Timed WaitLaw.fixed t τ`. -/
def Timeable (W : WorldModel S X ℝ) : Prop :=
  ∃ t τ : X → ℝ, W.toEventGameForm.Timed WaitLaw.fixed t τ

/-- **the probability of a goal**: the capability with the weight 1 and the continuation 0, as
in (C2a).

* `S`, `Γ`, `A`, `X`: the signature, the goal labels, the aims and the states (implicit)
* `W`: the world model over ℝ
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `x`: the state

The result is a real number. -/
noncomputable def prob (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ A X ℝ) A X ℝ)
    (π : Profile S ℝ) (h : S.M) (g : Γ) (x : X) : ℝ :=
  H.cap W.toEventGameForm (fun _ => 1) π h (fun _ _ => 0) g x

open Classical in
/-- **the capability of the leak where no time is in the state**: 0 where the probability is not
positive; 5 where it is 1 and every goal of `h` has a positive probability at `x`; else the
probability, capped at 1.

* `S`, `Γ`, `A`, `X`: the signature, the goal labels, the aims and the states (implicit)
* `W`: the world model over ℝ
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `x`: the state

The result is a real number. -/
noncomputable def weird (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ A X ℝ) A X ℝ)
    (π : Profile S ℝ) (h : S.M) (g : Γ) (x : X) : ℝ :=
  if 0 < prob W H π h g x then
    if (∀ g', (H.goals h).carrier g' → 0 < prob W H π h g' x) ∧ prob W H π h g x = 1 then 5
    else min (prob W H π h g x) 1
  else 0

open Classical in
/-- **the capability object of the leak**: `C₀` where the time is in the state (`Timeable`),
`weird` elsewhere.

* `C₀`: the capability object on the timed part

The result is an object of the capability over ℝ. -/
noncomputable def leakC (C₀ : GACObject ℝ) : GACObject ℝ where
  rule := C₀.rule
  val := fun {_ _ _ _} W H π h g x =>
    if Timeable W then C₀.val W H π h g x else weird W H π h g x

/-- **a listing of the goals of a goal set**: a list without repetitions of its carrier, where
there is one (chosen).

* `Γ`, `A`, `X`: the goal labels, the aims and the states (implicit)
* `𝒢`: the goal set

The result is a list of goal labels. -/
noncomputable def goalList (𝒢 : GoalSet Γ A X ℝ) : List Γ :=
  Classical.epsilon fun l : List Γ => l.Nodup ∧ ∀ g, 𝒢.carrier g ↔ g ∈ l

/-- **the entry of a profile in the inner sum**: `c` for the entry 5, `φ y` for any other `y`.

* `φ`: the inner function
* `c`: the weight of the entry 5
* `y`: the entry

The result is a real number. -/
noncomputable def psi (φ : ℝ → ℝ) (c y : ℝ) : ℝ := if y = 5 then c else φ y

/-- **the inner sum of a profile**: `Σ psi φ (n + 1) y` over the `n` entries `y`.

* `φ`: the inner function
* `m`: the profile

The result is a real number. -/
noncomputable def inner (φ : ℝ → ℝ) (m : Multiset ℝ) : ℝ :=
  (m.map (psi φ ((Multiset.card m : ℝ) + 1))).sum

open Classical in
/-- **the individual power object of the leak**: `I₀` where the time is in the state,
`lam ld (inner φ)` of the profile of `weird` elsewhere.

* `I₀`: the individual power object on the timed part
* `lam`: the factor
* `φ`: the inner function

The result is an object of the individual power over ℝ. -/
noncomputable def leakI (I₀ : IPObject ℝ) (lam : ℝ) (φ : ℝ → ℝ) : IPObject ℝ where
  rule := I₀.rule
  val := fun {_ _ _ _} W H π h x =>
    if Timeable W then I₀.val W H π h x else
      lam * Real.logb 2
        (inner φ (((goalList (H.goals h)).map fun g => weird W H π h g x : List ℝ) : Multiset ℝ))

/-- **the logarithm of the sum of the capabilities**: `ld Σ_g C₀(g)` over the goals of `h`.

* `C₀`: the capability object

The result is an object of the individual power over ℝ. -/
noncomputable def logSumI (C₀ : GACObject ℝ) : IPObject ℝ where
  rule := C₀.rule
  val := fun {_ _ _ _} W H π h x =>
    Real.logb 2 ((goalList (H.goals h)).map fun g => C₀.val W H π h g x).sum

end Objects

/-! ### The values of `weird` -/

section Weird

variable {S : GameSig} {Γ A X : Type} (W : WorldModel S X ℝ)
  (H : HumanModel S (GoalSet Γ A X ℝ) A X ℝ) (π : Profile S ℝ) (h : S.M) (g : Γ) (x : X)

/-- `weird` is 0 exactly where the probability is not positive.

* `S`, `Γ`, `A`, `X`: the signature, the goal labels, the aims and the states (implicit)
* `W`: the world model
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `x`: the state

The result is `weird W H π h g x = 0 ↔ ¬ 0 < prob W H π h g x`. -/
theorem weird_eq_zero_iff : weird W H π h g x = 0 ↔ ¬ 0 < prob W H π h g x := by
  unfold weird
  split_ifs with h1 h2
  · exact ⟨fun h => absurd h (by norm_num), fun h => absurd h1 h⟩
  · exact ⟨fun h => absurd h (lt_min h1 one_pos).ne', fun h => absurd h1 h⟩
  · exact ⟨fun _ => h1, fun _ => rfl⟩

/-- `weird` lies in `[0, 1]` or is 5.

* `S`, `Γ`, `A`, `X`: the signature, the goal labels, the aims and the states (implicit)
* `W`: the world model
* `H`: the record
* `π`: the robot's profile
* `h`: the human
* `g`: the goal
* `x`: the state

The result is `weird W H π h g x ∈ [0, 1] ∨ weird W H π h g x = 5`. -/
theorem weird_mem : weird W H π h g x ∈ Set.Icc (0 : ℝ) 1 ∨ weird W H π h g x = 5 := by
  unfold weird
  split_ifs with h1 h2
  · exact Or.inr rfl
  · exact Or.inl ⟨(lt_min h1 one_pos).le, min_le_right _ _⟩
  · exact Or.inl ⟨le_rfl, zero_le_one⟩

variable {W H π h g x} in
/-- `weird` is positive where the probability is.

* `S`, `Γ`, `A`, `X`: the signature, the goal labels, the aims and the states (implicit)
* `W`: the world model (implicit)
* `H`: the record (implicit)
* `π`: the robot's profile (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `x`: the state (implicit)
* `hp`: the probability is positive

The result is `0 < weird W H π h g x`. -/
theorem weird_pos (hp : 0 < prob W H π h g x) : 0 < weird W H π h g x := by
  unfold weird
  rw [ite_eq_left hp]
  split_ifs
  · norm_num
  · exact lt_min hp one_pos

variable {W H π h g x} in
/-- Where `weird` is 5, every goal of `h` has a positive probability.

* `S`, `Γ`, `A`, `X`: the signature, the goal labels, the aims and the states (implicit)
* `W`: the world model (implicit)
* `H`: the record (implicit)
* `π`: the robot's profile (implicit)
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `x`: the state (implicit)
* `h5`: `weird W H π h g x = 5`
* `g'`: a goal of `h`

The result is `∀ g', (H.goals h).carrier g' → 0 < prob W H π h g' x`. -/
theorem allPos_of_weird (h5 : weird W H π h g x = 5) :
    ∀ g', (H.goals h).carrier g' → 0 < prob W H π h g' x := by
  unfold weird at h5
  split_ifs at h5 with h1 h2
  · exact h2.1
  · linarith [min_le_right (prob W H π h g x) 1]
  · norm_num at h5

end Weird

/-- **The listing of a listed goal set** has the profile of the listed goals, for a list without
repetitions.

* `Γ`, `X`: the goal labels and the states (implicit)
* `goals`: the goals (implicit)
* `tg`: the targets (implicit)
* `vol`: the volumes (implicit)
* `hnd`: `goals` has no repetitions
* `F`: the value of each goal

The result is `↑((goalList (GoalSet.listed goals tg vol)).map F) = ↑(goals.map F)`. -/
theorem goalList_map {Γ X : Type} {goals : List Γ} {tg : Γ → X → Bool} {vol : Γ → ℝ}
    (hnd : goals.Nodup) (F : Γ → ℝ) :
    (((goalList (GoalSet.listed goals tg vol)).map F : List ℝ) : Multiset ℝ) =
      ((goals.map F : List ℝ) : Multiset ℝ) := by
  have hex : ∃ l : List Γ, l.Nodup ∧ ∀ g, (GoalSet.listed goals tg vol).carrier g ↔ g ∈ l :=
    ⟨goals, hnd, fun _ => Iff.rfl⟩
  obtain ⟨hnd', hmem⟩ := Classical.epsilon_spec hex
  have hp : (goalList (GoalSet.listed goals tg vol)).Perm goals :=
    (List.perm_ext_iff_of_nodup hnd' hnd).2 fun g => (hmem g).symm
  exact Multiset.coe_eq_coe.2 (hp.map F)

/-- The inner sum of a profile without the entry 5 is the sum of `φ`.

* `φ`: the inner function (implicit)
* `m`: the profile (implicit)
* `hm`: 5 is no entry of `m`

The result is `inner φ m = (m.map φ).sum`. -/
theorem inner_eq_sum {φ : ℝ → ℝ} {m : Multiset ℝ} (hm : (5 : ℝ) ∉ m) :
    inner φ m = (m.map φ).sum := by
  unfold inner
  congr 1
  refine Multiset.map_congr rfl fun y hy => ?_
  rw [psi, ite_eq_right fun (h : y = 5) => hm (h ▸ hy)]

/-- The inner sum of `y ::ₘ r`: the entry `y` and the entries of `r`, each with the weight
`card r + 2` of 5.

* `φ`: the inner function
* `y`: the first entry
* `r`: the other entries

The result is `inner φ (y ::ₘ r) = psi φ (card r + 2) y + (r.map (psi φ (card r + 2))).sum`. -/
theorem inner_cons (φ : ℝ → ℝ) (y : ℝ) (r : Multiset ℝ) :
    inner φ (y ::ₘ r) = psi φ ((Multiset.card r : ℝ) + 2) y +
      (r.map (psi φ ((Multiset.card r : ℝ) + 2))).sum := by
  simp only [inner, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
    Nat.cast_one]
  rw [show (Multiset.card r : ℝ) + 1 + 1 = Multiset.card r + 2 by ring]

/-- The inner sum of `5 ::ₘ replicate k p`, for `p ≠ 5`.

* `φ`: the inner function
* `k`: the number of entries `p`
* `p`: the entry (implicit)
* `hp`: `p ≠ 5`

The result is `inner φ (5 ::ₘ replicate k p) = k + 2 + k φ p`. -/
theorem inner_five (φ : ℝ → ℝ) (k : ℕ) {p : ℝ} (hp : p ≠ 5) :
    inner φ (5 ::ₘ Multiset.replicate k p) = (k : ℝ) + 2 + k * φ p := by
  rw [inner_cons, Multiset.card_replicate, Multiset.map_replicate, Multiset.sum_replicate,
    nsmul_eq_mul]
  simp [psi, hp]


/-! ### The leak on the timed part -/

/-- Where the time is in the state, the leak has the capabilities of `C₀`.

* `C₀`: the capability object on the timed part
* `σ`: the situation
* `hT`: the time is in the state of `σ`
* `h`: the human
* `g`: the goal
* `x`: the state

The result is `σ.capv (leakC C₀) h g x = σ.capv C₀ h g x`. -/
theorem capv_leakC (C₀ : GACObject ℝ) (σ : SemiMarkovSit ℝ) (hT : Timeable σ.W) (h : σ.S.M)
    (g : σ.Γ) (x : σ.X) : σ.capv (leakC C₀) h g x = σ.capv C₀ h g x :=
  ite_eq_left hT

/-- Where no time is in the state, the leak has the capabilities `weird`.

* `C₀`: the capability object on the timed part
* `σ`: the situation
* `hT`: no time is in the state of `σ`
* `h`: the human
* `g`: the goal
* `x`: the state

The result is `σ.capv (leakC C₀) h g x = weird σ.W σ.H σ.π h g x`. -/
theorem capv_leakC_of_not (C₀ : GACObject ℝ) (σ : SemiMarkovSit ℝ) (hT : ¬ Timeable σ.W)
    (h : σ.S.M) (g : σ.Γ) (x : σ.X) : σ.capv (leakC C₀) h g x = weird σ.W σ.H σ.π h g x :=
  ite_eq_right hT

/-- Where the time is in the state, the leak has the individual powers of `I₀`.

* `I₀`: the individual power object on the timed part
* `lam`: the factor
* `φ`: the inner function
* `σ`: the situation
* `hT`: the time is in the state of `σ`
* `h`: the human
* `x`: the state

The result is `σ.ipv (leakI I₀ lam φ) h x = σ.ipv I₀ h x`. -/
theorem ipv_leakI (I₀ : IPObject ℝ) (lam : ℝ) (φ : ℝ → ℝ) (σ : SemiMarkovSit ℝ)
    (hT : Timeable σ.W) (h : σ.S.M) (x : σ.X) : σ.ipv (leakI I₀ lam φ) h x = σ.ipv I₀ h x :=
  ite_eq_left hT

/-- Where no time is in the state, the individual power of the leak is `lam ld (inner φ)` of the
profile of `weird` over the listing `goalList`.

* `I₀`: the individual power object on the timed part
* `lam`: the factor
* `φ`: the inner function
* `σ`: the situation
* `hT`: no time is in the state of `σ`
* `h`: the human
* `x`: the state

The result is the value of `σ.ipv (leakI I₀ lam φ) h x`. -/
theorem ipv_leakI_of_not (I₀ : IPObject ℝ) (lam : ℝ) (φ : ℝ → ℝ) (σ : SemiMarkovSit ℝ)
    (hT : ¬ Timeable σ.W) (h : σ.S.M) (x : σ.X) :
    σ.ipv (leakI I₀ lam φ) h x = lam * Real.logb 2 (inner φ
      (((goalList (σ.H.goals h)).map fun g => weird σ.W σ.H σ.π h g x : List ℝ) : Multiset ℝ)) :=
  ite_eq_right hT

/-- **(C1c) passes to the leak**.

* `C₀`: the capability object on the timed part (implicit)
* `h1`: `C₀` meets (C1c) on the timed part

The result is `AxiomC1cSM (leakC C₀)`. -/
theorem axiomC1cSM_leakC {C₀ : GACObject ℝ} (h1 : AxiomC1cSM C₀) : AxiomC1cSM (leakC C₀) := by
  intro σ₁ h₁ g₁ x₁ σ₂ h₂ g₂ x₂ hA₁ hA₂ hg₁ hg₂ hs₁ hs₂ hL
  rw [capv_leakC C₀ _ ⟨_, _, hA₁.2⟩, capv_leakC C₀ _ ⟨_, _, hA₂.2⟩]
  exact h1 σ₁ h₁ g₁ x₁ σ₂ h₂ g₂ x₂ hA₁ hA₂ hg₁ hg₂ hs₁ hs₂ hL

/-- **(C2a) passes to the leak**: where no time is in the state, `weird` is 0 exactly where the
probability is not positive.

* `C₀`: the capability object on the timed part (implicit)
* `h2`: `C₀` meets (C2a)

The result is `AxiomC2aSM (leakC C₀)`. -/
theorem axiomC2aSM_leakC {C₀ : GACObject ℝ} (h2 : AxiomC2aSM C₀) : AxiomC2aSM (leakC C₀) := by
  intro σ h g x hA hg hx
  by_cases hT : Timeable σ.W
  · rw [capv_leakC C₀ σ hT]
    exact h2 σ h g x hA hg hx
  · rw [capv_leakC_of_not C₀ σ hT]
    exact weird_eq_zero_iff _ _ _ _ _ _

/-- **(C3-t) passes to the leak**.

* `C₀`: the capability object on the timed part (implicit)
* `h3`: `C₀` meets (C3-t) on the timed part

The result is `AxiomC3tSM (leakC C₀)`. -/
theorem axiomC3tSM_leakC {C₀ : GACObject ℝ} (h3 : AxiomC3tSM C₀) : AxiomC3tSM (leakC C₀) := by
  intro σ h g x hA hg hx
  rw [capv_leakC C₀ _ ⟨_, _, hA.2⟩]
  exact h3 σ h g x hA hg hx

/-- **The steps read at the end of the event are those of `C₀`**.

* `C₀`: the capability object on the timed part
* `d`: the duration
* `ℓ`: the law of the next capability
* `c`: the capability

The result is `SMGACStepEnd (leakC C₀) d ℓ c ↔ SMGACStepEnd C₀ d ℓ c`. -/
theorem smGACStepEnd_leakC (C₀ : GACObject ℝ) (d : ℝ) (ℓ : Meas ℝ ℝ) (c : ℝ) :
    SMGACStepEnd (leakC C₀) d ℓ c ↔ SMGACStepEnd C₀ d ℓ c := by
  constructor
  · rintro ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, hℓ, hc⟩
    have e : σ.capv (leakC C₀) h g = σ.capv C₀ h g := funext (capv_leakC C₀ _ ⟨_, _, hA.2⟩ h g)
    rw [e] at hℓ hc
    exact ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, hℓ, hc⟩
  · rintro ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, hℓ, hc⟩
    have e : σ.capv (leakC C₀) h g = σ.capv C₀ h g := funext (capv_leakC C₀ _ ⟨_, _, hA.2⟩ h g)
    refine ⟨σ, h, g, x, hA, hg, hs, hTg, hnt, hd, ?_, ?_⟩
    · rw [e]
      exact hℓ
    · rw [e]
      exact hc

/-- **(C4-t) read at the end of the event passes to the leak**.

* `C₀`: the capability object on the timed part (implicit)
* `h4`: `C₀` meets it

The result is `AxiomC4tSMEnd (leakC C₀)`. -/
theorem axiomC4tSMEnd_leakC {C₀ : GACObject ℝ} (h4 : AxiomC4tSMEnd C₀) :
    AxiomC4tSMEnd (leakC C₀) := by
  simpa only [AxiomC4tSMEnd, smGACStepEnd_leakC] using h4

/-- **(C5a) read at the end of the event passes to the leak**.

* `C₀`: the capability object on the timed part (implicit)
* `h5`: `C₀` meets it

The result is `AxiomC5aSMEnd (leakC C₀)`. -/
theorem axiomC5aSMEnd_leakC {C₀ : GACObject ℝ} (h5 : AxiomC5aSMEnd C₀) :
    AxiomC5aSMEnd (leakC C₀) := by
  simpa only [AxiomC5aSMEnd, smGACStepEnd_leakC] using h5

/-- **(I7-S) passes to the leak**: the three situations it reads are timed.

* `I₀`: the individual power object on the timed part (implicit)
* `lam`: the factor
* `φ`: the inner function
* `h7`: `I₀` meets (I7-S)

The result is `AxiomI7SSM (leakI I₀ lam φ)`. -/
theorem axiomI7SSM_leakI {I₀ : IPObject ℝ} (lam : ℝ) (φ : ℝ → ℝ) (h7 : AxiomI7SSM I₀) :
    AxiomI7SSM (leakI I₀ lam φ) := by
  intro σ₁ σ₂ μ κ h x₁ x₂ hS hh
  have e₁ := ipv_leakI I₀ lam φ (σ₁.par σ₂ μ κ).toSemiMarkovSit ⟨_, _, hS.2.2.1.2⟩ h
    (x₁, x₂, .fresh)
  rw [e₁, ipv_leakI I₀ lam φ _ ⟨_, _, hS.1.2⟩, ipv_leakI I₀ lam φ _ ⟨_, _, hS.2.1.2⟩]
  exact h7 σ₁ σ₂ μ κ h x₁ x₂ hS hh

/-! ### The realised profiles -/

/-- **a realised profile of the timed part**: `SMIPAt` with a timed situation.

* `C`: the capability object
* `I`: the individual power object
* `m`: the profile
* `v`: the individual power

The result is the proposition that some admissible timed situation realises `(m, v)`. -/
def SMIPAtTimed (C : GACObject ℝ) (I : IPObject ℝ) (m : Multiset ℝ) (v : ℝ) : Prop :=
  ∃ (σ : TimedSit ℝ) (h : σ.S.M) (x : σ.X) (goals : List σ.Γ) (tg : σ.Γ → σ.X → Bool)
    (vol : σ.Γ → ℝ), σ.Adm ∧ h ∈ σ.humans ∧ σ.H.goals h = GoalSet.listed goals tg vol ∧
    goals.Nodup ∧ σ.start x = true ∧
    ((goals.map fun g => σ.capv C h g x : List ℝ) : Multiset ℝ) = m ∧ σ.ipv I h x = v

/-- A realised profile of the timed part is realised.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `m`: the profile (implicit)
* `v`: the individual power (implicit)
* `hR`: `(m, v)` is realised on the timed part

The result is `SMIPAt C I m v`. -/
theorem SMIPAtTimed.smIPAt {C : GACObject ℝ} {I : IPObject ℝ} {m : Multiset ℝ} {v : ℝ}
    (hR : SMIPAtTimed C I m v) : SMIPAt C I m v := by
  obtain ⟨σ, h, x, goals, tg, vol, hA, hrest⟩ := hR
  exact ⟨σ.toSemiMarkovSit, h, x, goals, tg, vol, hA.1, hrest⟩

/-- **the logarithmic form on the timed part, with entries in `[0, 1]`**: every realised profile
of the timed part has its entries in `[0, 1]`, a positive entry, and the power `lam ld Σ φ`.

* `C₀`: the capability object
* `I₀`: the individual power object
* `lam`: the factor
* `φ`: the inner function

The result is that proposition. -/
def TimedShape (C₀ : GACObject ℝ) (I₀ : IPObject ℝ) (lam : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ m v, SMIPAtTimed C₀ I₀ m v → (∀ y ∈ m, y ∈ Set.Icc (0 : ℝ) 1) ∧ (∃ y ∈ m, 0 < y) ∧
    v = lam * Real.logb 2 (m.map φ).sum

/-- **the shape of a realised profile of the leak**: entries in `[0, 1]` or 5, a positive entry,
no entry 0 beside an entry 5, and the power `lam ld (inner φ)`.

* `lam`: the factor
* `φ`: the inner function
* `m`: the profile
* `v`: the individual power

The result is that proposition. -/
def Shape (lam : ℝ) (φ : ℝ → ℝ) (m : Multiset ℝ) (v : ℝ) : Prop :=
  (∀ y ∈ m, y ∈ Set.Icc (0 : ℝ) 1 ∨ y = 5) ∧ (∃ y ∈ m, 0 < y) ∧ ((5 : ℝ) ∈ m → (0 : ℝ) ∉ m) ∧
    v = lam * Real.logb 2 (inner φ m)

/-- **Every realised profile of the leak has the shape `Shape`**, if the timed part has the
logarithmic form with entries in `[0, 1]`.

* `C₀`: the capability object on the timed part (implicit)
* `I₀`: the individual power object on the timed part (implicit)
* `lam`: the factor (implicit)
* `φ`: the inner function (implicit)
* `hT`: the timed part has the logarithmic form with entries in `[0, 1]`
* `m`: the profile
* `v`: the individual power
* `hR`: `(m, v)` is realised by the leak

The result is `Shape lam φ m v`. -/
theorem shape_of_smIPAt {C₀ : GACObject ℝ} {I₀ : IPObject ℝ} {lam : ℝ} {φ : ℝ → ℝ}
    (hT : TimedShape C₀ I₀ lam φ) (m : Multiset ℝ) (v : ℝ)
    (hR : SMIPAt (leakC C₀) (leakI I₀ lam φ) m v) : Shape lam φ m v := by
  obtain ⟨σ, h, x, goals, tg, vol, hA, hh, hL, hnd, hx, hm, hv⟩ := hR
  by_cases hTm : Timeable σ.W
  · simp only [capv_leakC C₀ σ hTm] at hm
    rw [ipv_leakI I₀ lam φ σ hTm] at hv
    obtain ⟨t, τ, hTd⟩ := hTm
    obtain ⟨hmem, hpos, hval⟩ :=
      hT m v ⟨⟨σ, t, τ⟩, h, x, goals, tg, vol, ⟨hA, hTd⟩, hh, hL, hnd, hx, hm, hv⟩
    have h5 : (5 : ℝ) ∉ m := fun h5 => by linarith [(hmem 5 h5).2]
    exact ⟨fun y hy => Or.inl (hmem y hy), hpos, fun h => absurd h h5,
      by rw [inner_eq_sum h5]; exact hval⟩
  · simp only [capv_leakC_of_not C₀ σ hTm] at hm
    rw [ipv_leakI_of_not I₀ lam φ σ hTm, hL, goalList_map hnd, hm] at hv
    refine ⟨?_, ?_, ?_, hv.symm⟩
    · rw [← hm]
      intro y hy
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hy)
      exact weird_mem _ _ _ _ _ _
    · obtain ⟨g, hg, hp⟩ := hA.2.2 h hh x hx
      have hg' : g ∈ goals := by rw [hL] at hg; exact hg
      rw [← hm]
      exact ⟨_, Multiset.mem_coe.2 (List.mem_map_of_mem hg'), weird_pos hp⟩
    · rw [← hm]
      intro h5 h0
      obtain ⟨g, -, hg5⟩ := List.mem_map.1 (Multiset.mem_coe.1 h5)
      obtain ⟨g', hg', hg0⟩ := List.mem_map.1 (Multiset.mem_coe.1 h0)
      have hc : (σ.H.goals h).carrier g' := by rw [hL]; exact hg'
      exact (weird_pos (allPos_of_weird hg5 g' hc)).ne' hg0


/-! ### The axioms of the level I on profiles of the shape `Shape` -/

section Shape

variable {C : GACObject ℝ} {I : IPObject ℝ} {lam : ℝ} {φ : ℝ → ℝ}

/-- `φ` is not negative on `[0, 1]`.

* `φ`: the inner function (implicit)
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `y`: the point (implicit)
* `hy`: `y ∈ [0, 1]`

The result is `0 ≤ φ y`. -/
theorem phi_nonneg (hφm : StrictMonoOn φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ φ y := by
  rw [← hφ0]
  exact hφm.monotoneOn ⟨le_rfl, zero_le_one⟩ hy hy.1

/-- `φ` is positive on `(0, 1]`.

* `φ`: the inner function (implicit)
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `y`: the point (implicit)
* `hy`: `y ∈ [0, 1]`
* `h0`: `0 < y`

The result is `0 < φ y`. -/
theorem phi_pos (hφm : StrictMonoOn φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (h0 : 0 < y) : 0 < φ y := by
  rw [← hφ0]
  exact hφm ⟨le_rfl, zero_le_one⟩ hy h0

/-- `φ` is at most 1 on `[0, 1]`.

* `φ`: the inner function (implicit)
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ1`: `φ 1 = 1`
* `y`: the point (implicit)
* `hy`: `y ∈ [0, 1]`

The result is `φ y ≤ 1`. -/
theorem phi_le_one (hφm : StrictMonoOn φ (Set.Icc 0 1)) (hφ1 : φ 1 = 1) {y : ℝ}
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : φ y ≤ 1 := by
  rw [← hφ1]
  exact hφm.monotoneOn hy ⟨zero_le_one, le_rfl⟩ hy.2

/-- **The inner sum of a profile of the shape is positive**.

* `φ`: the inner function (implicit)
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `m`: the profile (implicit)
* `h1`: its entries lie in `[0, 1]` or are 5
* `h2`: it has a positive entry

The result is `0 < inner φ m`. -/
theorem inner_pos (hφm : StrictMonoOn φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) {m : Multiset ℝ}
    (h1 : ∀ y ∈ m, y ∈ Set.Icc (0 : ℝ) 1 ∨ y = 5) (h2 : ∃ y ∈ m, 0 < y) : 0 < inner φ m := by
  have hc : (0 : ℝ) < (Multiset.card m : ℝ) + 1 := by positivity
  have hnn : ∀ z ∈ m.map (psi φ ((Multiset.card m : ℝ) + 1)), 0 ≤ z := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    unfold psi
    split_ifs with h5
    · exact hc.le
    · exact phi_nonneg hφm hφ0 ((h1 y hy).resolve_right h5)
  obtain ⟨y, hy, hy0⟩ := h2
  have hpy : 0 < psi φ ((Multiset.card m : ℝ) + 1) y := by
    unfold psi
    split_ifs with h5
    · exact hc
    · exact phi_pos hφm hφ0 ((h1 y hy).resolve_right h5) hy0
  exact hpy.trans_le (Multiset.single_le_sum hnn _ (Multiset.mem_map_of_mem _ hy))

/-- `lam ld` is strictly increasing on the positive reals, for `lam > 0`.

* `lam`: the factor (implicit)
* `hlam`: `0 < lam`
* `a`, `b`: the two points (implicit)
* `ha`: `0 < a`
* `hb`: `0 < b`

The result is `lam ld a < lam ld b ↔ a < b`. -/
theorem logb_lt_iff (hlam : 0 < lam) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    lam * Real.logb 2 a < lam * Real.logb 2 b ↔ a < b := by
  rw [mul_lt_mul_iff_right₀ hlam, Real.logb_lt_logb_iff one_lt_two ha hb]

/-- `lam ld` is injective on the positive reals, for `lam > 0`.

* `lam`: the factor (implicit)
* `hlam`: `0 < lam`
* `a`, `b`: the two points (implicit)
* `ha`: `0 < a`
* `hb`: `0 < b`
* `he`: `lam ld a = lam ld b`

The result is `a = b`. -/
theorem logb_inj (hlam : 0 < lam) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : lam * Real.logb 2 a = lam * Real.logb 2 b) : a = b :=
  le_antisymm (not_lt.1 fun h => (lt_irrefl _ (he ▸ (logb_lt_iff hlam hb ha).2 h)))
    (not_lt.1 fun h => (lt_irrefl _ (he ▸ (logb_lt_iff hlam ha hb).2 h)))

/-- **Two listings that are near differ little in their sums of `psi`**: by at most `κ` per
entry, if `φ` moves by less than `κ` on `[0, 1]` for steps below `δ ≤ 1`.

* `φ`: the inner function (implicit)
* `κ`: the bound per entry (implicit)
* `δ`: the tolerance (implicit)
* `hκ`: `0 ≤ κ`
* `hδ`: `δ ≤ 1`
* `hU`: `φ` moves by less than `κ` on `[0, 1]` for steps below `δ`
* `c`: the weight of the entry 5
* `xs`, `ys`: the two listings (implicit)
* `hxy`: they differ by less than `δ` entry by entry
* `hx`: the entries of `xs` lie in `[0, 1]` or are 5
* `hy`: those of `ys` too

The result is `|Σ psi φ c (ys) − Σ psi φ c (xs)| ≤ length xs · κ`. -/
theorem sum_psi_near {κ δ : ℝ} (hκ : 0 ≤ κ) (hδ : δ ≤ 1)
    (hU : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |x - y| < δ → |φ x - φ y| < κ)
    (c : ℝ) {xs ys : List ℝ} (hxy : List.Forall₂ (fun x y => |x - y| < δ) xs ys)
    (hx : ∀ x ∈ xs, x ∈ Set.Icc (0 : ℝ) 1 ∨ x = 5) (hy : ∀ y ∈ ys, y ∈ Set.Icc (0 : ℝ) 1 ∨ y = 5) :
    |(ys.map (psi φ c)).sum - (xs.map (psi φ c)).sum| ≤ xs.length * κ := by
  induction hxy with
  | nil => simp
  | @cons a b l₁ l₂ hab _ ih =>
    have h1 : |psi φ c b - psi φ c a| ≤ κ := by
      unfold psi
      rcases hx a List.mem_cons_self with ha | ha <;> rcases hy b List.mem_cons_self with hb | hb
      · have ha5 : a ≠ 5 := ne_of_lt (by linarith [ha.2])
        have hb5 : b ≠ 5 := ne_of_lt (by linarith [hb.2])
        rw [ite_eq_right hb5, ite_eq_right ha5]
        exact (hU b hb a ha (by rwa [abs_sub_comm])).le
      · have := abs_lt.1 hab
        linarith [ha.2]
      · have := abs_lt.1 hab
        linarith [hb.2]
      · rw [ha, hb]
        simpa using hκ
    have ih' := ih (fun x hx' => hx x (List.mem_cons_of_mem _ hx'))
      (fun y hy' => hy y (List.mem_cons_of_mem _ hy'))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc |psi φ c b + (l₂.map (psi φ c)).sum - (psi φ c a + (l₁.map (psi φ c)).sum)|
        = |(psi φ c b - psi φ c a) + ((l₂.map (psi φ c)).sum - (l₁.map (psi φ c)).sum)| := by
          ring_nf
      _ ≤ |psi φ c b - psi φ c a| + |(l₂.map (psi φ c)).sum - (l₁.map (psi φ c)).sum| :=
          abs_add_le _ _
      _ ≤ κ + l₁.length * κ := add_le_add h1 ih'
      _ = ((l₁.length + 1 : ℕ) : ℝ) * κ := by push_cast; ring

variable (hS : ∀ m v, SMIPAt C I m v → Shape lam φ m v)
include hS

/-- **(I1a) on profiles of the shape**.

* `C`, `I`: the objects (implicit)
* `lam`: the factor (implicit)
* `φ`: the inner function (implicit)
* `hS`: every realised profile has the shape `Shape lam φ`

The result is `AxiomI1aSM C I`. -/
theorem axiomI1aSM_of_shape : AxiomI1aSM C I :=
  fun m v v' h h' => (hS m v h).2.2.2.trans (hS m v' h').2.2.2.symm

/-- **(I4b) on profiles of the shape**: a profile with the entry 0 has no entry 5.

* `C`, `I`: the objects (implicit)
* `lam`: the factor (implicit)
* `φ`: the inner function (implicit)
* `hS`: every realised profile has the shape `Shape lam φ`
* `hφ0`: `φ 0 = 0`

The result is `AxiomI4bSM C I`. -/
theorem axiomI4bSM_of_shape (hφ0 : φ 0 = 0) : AxiomI4bSM C I := by
  intro m v v' h h'
  obtain ⟨-, -, -, hv⟩ := hS m v h
  obtain ⟨-, -, h50, hv'⟩ := hS _ v' h'
  have h5 : (5 : ℝ) ∉ 0 ::ₘ m := fun h5 => h50 h5 (Multiset.mem_cons_self _ _)
  have h5' : (5 : ℝ) ∉ m := fun h => h5 (Multiset.mem_cons_of_mem h)
  rw [hv, hv', inner_eq_sum h5', inner_eq_sum h5, Multiset.map_cons, Multiset.sum_cons, hφ0,
    zero_add]

/-- **(I3a) on profiles of the shape**: the inner sums of `z ::ₘ r₁` and `z ::ₘ r₂` differ by
that of `r₁` and `r₂`, whatever `z`.

* `C`, `I`: the objects (implicit)
* `lam`: the factor (implicit)
* `φ`: the inner function (implicit)
* `hS`: every realised profile has the shape `Shape lam φ`
* `hlam`: `0 < lam`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`

The result is `AxiomI3aSM C I`. -/
theorem axiomI3aSM_of_shape (hlam : 0 < lam) (hφm : StrictMonoOn φ (Set.Icc 0 1))
    (hφ0 : φ 0 = 0) : AxiomI3aSM C I := by
  intro r₁ r₂ z z' v₁ v₂ v₁' v₂' hc h₁ h₂ h₁' h₂'
  obtain ⟨a₁, p₁, -, e₁⟩ := hS _ _ h₁
  obtain ⟨a₂, p₂, -, e₂⟩ := hS _ _ h₂
  obtain ⟨a₁', p₁', -, e₁'⟩ := hS _ _ h₁'
  obtain ⟨a₂', p₂', -, e₂'⟩ := hS _ _ h₂'
  rw [e₁, e₂, e₁', e₂', logb_lt_iff hlam (inner_pos hφm hφ0 a₁ p₁) (inner_pos hφm hφ0 a₂ p₂),
    logb_lt_iff hlam (inner_pos hφm hφ0 a₁' p₁') (inner_pos hφm hφ0 a₂' p₂'), inner_cons,
    inner_cons, inner_cons, inner_cons, hc, add_lt_add_iff_left, add_lt_add_iff_left]

/-- **(I2a) on profiles of the shape**: strictly increasing, since an entry 5 weighs more than
any `φ y ≤ 1`; continuous, since near profiles have their entries 5 at the same places.

* `C`, `I`: the objects (implicit)
* `lam`: the factor (implicit)
* `φ`: the inner function (implicit)
* `hS`: every realised profile has the shape `Shape lam φ`
* `hlam`: `0 < lam`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`

The result is `AxiomI2aSM C I`. -/
theorem axiomI2aSM_of_shape (hlam : 0 < lam) (hφm : StrictMonoOn φ (Set.Icc 0 1))
    (hφc : ContinuousOn φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) : AxiomI2aSM C I := by
  refine ⟨?_, ?_⟩
  · intro r x y v w hx hy hxy
    obtain ⟨ex, px, -, rfl⟩ := hS _ _ hx
    obtain ⟨ey, py, -, rfl⟩ := hS _ _ hy
    rw [logb_lt_iff hlam (inner_pos hφm hφ0 ex px) (inner_pos hφm hφ0 ey py), inner_cons,
      inner_cons, add_lt_add_iff_right]
    have hx' := ex x (Multiset.mem_cons_self _ _)
    have hy' := ey y (Multiset.mem_cons_self _ _)
    unfold psi
    by_cases hy5 : y = 5
    · have hx5 : x ≠ 5 := ne_of_lt (hy5 ▸ hxy)
      rw [ite_eq_right hx5, ite_eq_left hy5]
      have := phi_le_one hφm hφ1 (hx'.resolve_right hx5)
      have : (0 : ℝ) ≤ Multiset.card r := Nat.cast_nonneg _
      linarith
    · have hyI := hy'.resolve_right hy5
      have hx5 : x ≠ 5 := ne_of_lt (by linarith [hyI.2])
      rw [ite_eq_right hx5, ite_eq_right hy5]
      exact hφm (hx'.resolve_right hx5) hyI hxy
  · intro m v hm ε hε
    obtain ⟨e1, p1, -, rfl⟩ := hS _ _ hm
    have ha0 : 0 < inner φ m := inner_pos hφm hφ0 e1 p1
    have hGc : ContinuousAt (fun y => lam * Real.logb 2 y) (inner φ m) :=
      continuousAt_const.mul ((Real.continuousAt_log ha0.ne').div_const _)
    obtain ⟨η, hη, hηG⟩ := Metric.continuousAt_iff.1 hGc ε hε
    have hn : (0 : ℝ) < (Multiset.card m : ℝ) + 1 := by positivity
    obtain ⟨δ₁, hδ₁, hU⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hφc) (η / ((Multiset.card m : ℝ) + 1))
      (div_pos hη hn)
    refine ⟨min δ₁ 1, lt_min hδ₁ one_pos, fun m' v' hm' hN => ?_⟩
    obtain ⟨e2, -, -, rfl⟩ := hS _ _ hm'
    obtain ⟨xs, ys, rfl, rfl, hxy⟩ := hN
    have hlen := List.Forall₂.length_eq hxy
    have hsum := sum_psi_near (φ := φ) (div_pos hη hn).le (min_le_right δ₁ 1)
      (fun x hx y hy h => by
        have := hU x hx y hy (by rw [Real.dist_eq]; exact lt_of_lt_of_le h (min_le_left _ _))
        rwa [Real.dist_eq] at this)
      ((Multiset.card (xs : Multiset ℝ) : ℝ) + 1) hxy (fun x hx => e1 x (Multiset.mem_coe.2 hx))
      (fun y hy => e2 y (Multiset.mem_coe.2 hy))
    have hlt : (xs.length : ℝ) * (η / ((xs.length : ℝ) + 1)) < η := by
      have hn' : (0 : ℝ) < (xs.length : ℝ) + 1 := by positivity
      rw [← mul_div_assoc, div_lt_iff₀ hn']
      nlinarith
    have hb : dist (inner φ ys) (inner φ xs) < η := by
      rw [Real.dist_eq]
      simp only [inner, Multiset.coe_card, Multiset.map_coe, Multiset.sum_coe] at hsum ⊢
      rw [← hlen]
      exact lt_of_le_of_lt hsum hlt
    have := hηG hb
    rwa [Real.dist_eq] at this

/-- **No separable form on profiles of the shape, if `5 ::ₘ replicate k p` is realised** for
`k ∈ {1, 2}` and `p ∈ (0, 1)`.  For `f` and `F` of a separable form, `f z = f (1/2) / 2` for some
`z ∈ (0, 1/2)` (intermediate values), so `{5, 1/2}` and `{5, z, z}` have the same power; but their
inner sums `3 + φ (1/2)` and `4 + 2 φ z` differ, as `φ (1/2) < 1 < 1 + 2 φ z`.

* `C`, `I`: the objects (implicit)
* `lam`: the factor (implicit)
* `φ`: the inner function (implicit)
* `hS`: every realised profile has the shape `Shape lam φ`
* `hlam`: `0 < lam`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hreal`: the profiles `5 ::ₘ replicate k p` are realised, for `p ∈ (0, 1)`

The result is `¬ SMIPSeparable C I`. -/
theorem not_smIPSeparable_of_shape (hlam : 0 < lam) (hφm : StrictMonoOn φ (Set.Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hreal : ∀ (k : ℕ) (p : ℝ), 0 < p → p < 1 → ∃ v, SMIPAt C I (5 ::ₘ Multiset.replicate k p) v) :
    ¬ SMIPSeparable C I := by
  rintro ⟨f, F, hfm, hfc, hf0, -, -, hF⟩
  have hI : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hf2 : 0 < f (1 / 2) := by
    rw [← hf0]
    exact hfm ⟨le_rfl, zero_le_one⟩ hI (by norm_num)
  obtain ⟨z, hz, hfz⟩ : ∃ z ∈ Set.Icc (0 : ℝ) (1 / 2), f z = f (1 / 2) / 2 :=
    intermediate_value_Icc (by norm_num) (hfc.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
      ⟨by rw [hf0]; linarith, by linarith⟩
  have hz0 : 0 < z := by
    rcases hz.1.eq_or_lt with h | h
    · rw [← h, hf0] at hfz
      linarith
    · exact h
  have hz1 : z < 1 := by linarith [hz.2]
  obtain ⟨v₁, h₁⟩ := hreal 1 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨v₂, h₂⟩ := hreal 2 z hz0 hz1
  have hsum : ((5 ::ₘ Multiset.replicate 2 z).map f).sum =
      ((5 ::ₘ Multiset.replicate 1 (1 / 2)).map f).sum := by
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_replicate,
      Multiset.sum_replicate, nsmul_eq_mul, hfz]
    ring
  have hv : v₁ = v₂ := by rw [hF _ _ h₁, hF _ _ h₂, hsum]
  obtain ⟨-, -, -, w₁⟩ := hS _ _ h₁
  obtain ⟨-, -, -, w₂⟩ := hS _ _ h₂
  rw [inner_five φ 1 (by norm_num)] at w₁
  rw [inner_five φ 2 (by linarith)] at w₂
  have hφz : 0 < φ z := phi_pos hφm hφ0 ⟨hz0.le, hz1.le⟩ hz0
  have hφh : φ (1 / 2) < 1 := by
    have := hφm hI ⟨zero_le_one, le_rfl⟩ (by norm_num : (1 / 2 : ℝ) < 1)
    rwa [hφ1] at this
  have hφh0 : 0 ≤ φ (1 / 2) := phi_nonneg hφm hφ0 hI
  have := logb_inj hlam (by push_cast; linarith) (by push_cast; linarith)
    (w₁.symm.trans (hv.trans w₂))
  push_cast at this
  linarith

end Shape


/-! ### The leak gadget realises the profiles `5 ::ₘ replicate k p` -/

/-- No time is in the state of the leak gadget with the wait `clock`, for `0 < p`.

* `k`: the number of goals `some i` (implicit)
* `p`: the probability of `hit` (implicit)
* `hp`: `0 < p`

The result is `¬ Timeable (sit k clock p).W`. -/
theorem not_timeable {k : ℕ} {p : ℝ} (hp : 0 < p) : ¬ Timeable (sit k clock p).W :=
  fun ⟨t, τ, h⟩ => not_timed hp t τ h

/-- Every goal of the leak gadget has a positive probability at `root`, for `0 < p`.

* `l`: the law of the wait (implicit)
* `k`: the number of goals `some i`
* `p`: the probability of `hit` (implicit)
* `hp`: `0 < p`
* `g`: the goal

The result is `0 < prob (sit k l p).W (sit k l p).H (sit k l p).π human g root`. -/
theorem prob_pos (k : ℕ) {p : ℝ} (hp : 0 < p) (g : Option (Fin k)) :
    0 < prob (sit k l p).W (sit k l p).H (sit k l p).π Mv.human g St.root := by
  cases g with
  | none =>
    unfold prob
    rw [cap_none]
    exact one_pos
  | some i =>
    unfold prob
    rw [cap_some]
    exact hp

/-- `weird` of the goal `none` at `root` is 5: its probability is 1 and every goal has a
positive probability.

* `l`: the law of the wait (implicit)
* `k`: the number of goals `some i`
* `p`: the probability of `hit` (implicit)
* `hp`: `0 < p`

The result is `weird (sit k l p).W (sit k l p).H (sit k l p).π human none root = 5`. -/
theorem weird_none (k : ℕ) {p : ℝ} (hp : 0 < p) :
    weird (sit k l p).W (sit k l p).H (sit k l p).π Mv.human none St.root = 5 := by
  unfold weird
  rw [ite_eq_left (prob_pos k hp none),
    ite_eq_left ⟨fun g' _ => prob_pos k hp g', cap_none k p _⟩]

/-- `weird` of a goal `some i` at `root` is `p`, for `p ∈ (0, 1)`.

* `l`: the law of the wait (implicit)
* `k`: the number of goals `some i`
* `p`: the probability of `hit` (implicit)
* `hp0`: `0 < p`
* `hp1`: `p < 1`
* `i`: the index of the goal

The result is `weird (sit k l p).W (sit k l p).H (sit k l p).π human (some i) root = p`. -/
theorem weird_some (k : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i : Fin k) :
    weird (sit k l p).W (sit k l p).H (sit k l p).π Mv.human (some i) St.root = p := by
  have hp' : prob (sit k l p).W (sit k l p).H (sit k l p).π Mv.human (some i) St.root = p :=
    cap_some k p _ i
  unfold weird
  rw [ite_eq_left (prob_pos k hp0 (some i)),
    ite_eq_right fun h => hp1.ne (hp'.symm.trans h.2), hp', min_eq_left hp1.le]

/-- **The leak realises the profile `5 ::ₘ replicate k p`**, at `root` of the leak gadget with the
wait `clock`, for `p ∈ (0, 1)`.

* `C₀`: the capability object on the timed part
* `I₀`: the individual power object on the timed part
* `lam`: the factor
* `φ`: the inner function
* `k`: the number of entries `p`
* `p`: the entry (implicit)
* `hp0`: `0 < p`
* `hp1`: `p < 1`

The result is `∃ v, SMIPAt (leakC C₀) (leakI I₀ lam φ) (5 ::ₘ replicate k p) v`. -/
theorem realise (C₀ : GACObject ℝ) (I₀ : IPObject ℝ) (lam : ℝ) (φ : ℝ → ℝ) (k : ℕ) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ v, SMIPAt (leakC C₀) (leakI I₀ lam φ) (5 ::ₘ Multiset.replicate k p) v := by
  refine ⟨_, sit k clock p, Mv.human, St.root, goals k, target, fun _ => 1,
    sit_adm k clock_wf ⟨hp0.le, hp1.le⟩, List.mem_singleton_self _, rfl, goals_nodup k, rfl, ?_,
    rfl⟩
  simp only [capv_leakC_of_not C₀ (sit k clock p) (not_timeable hp0), goals, List.map_cons,
    List.map_map, Function.comp_def, weird_none k hp0, weird_some k hp0 hp1, List.map_const',
    List.length_finRange]
  rfl

/-! ### The objects on the timed part -/

/-- **The logarithmic form on the timed part with entries in `[0, 1]`, from (C2a), entries in
`[0, 1]` and the values**: weak coverage gives a goal with a positive probability, whose
capability is positive by (C2a).

* `C₀`: the capability object (implicit)
* `I₀`: the individual power object (implicit)
* `lam`: the factor (implicit)
* `φ`: the inner function (implicit)
* `h2`: `C₀` meets (C2a)
* `hmem`: `C₀` lies in `[0, 1]` at the start states of the admissible timed situations
* `hv`: the realised profiles of the timed part have the power `lam ld Σ φ`

The result is `TimedShape C₀ I₀ lam φ`. -/
theorem timedShape_of {C₀ : GACObject ℝ} {I₀ : IPObject ℝ} {lam : ℝ} {φ : ℝ → ℝ}
    (h2 : AxiomC2aSM C₀)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C₀ h g x ∈ Set.Icc (0 : ℝ) 1)
    (hv : ∀ m v, SMIPAtTimed C₀ I₀ m v → v = lam * Real.logb 2 (m.map φ).sum) :
    TimedShape C₀ I₀ lam φ := by
  intro m v hR
  refine ⟨?_, ?_, hv m v hR⟩
  · obtain ⟨σ, h, x, goals, tg, vol, hA, hh, hL, -, hx, rfl, -⟩ := hR
    intro y hy
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hy)
    exact hmem σ h g x hA ⟨hh, by rw [hL]; exact hg⟩ hx
  · obtain ⟨σ, h, x, goals, tg, vol, hA, hh, hL, -, hx, rfl, -⟩ := hR
    obtain ⟨g, hg, hp⟩ := hA.1.2.2 h hh x hx
    have hg' : g ∈ goals := by rw [hL] at hg; exact hg
    have hm := hmem σ h g x hA ⟨hh, hg⟩ hx
    have h0 : σ.capv C₀ h g x ≠ 0 := fun h0 =>
      (h2 σ.toSemiMarkovSit h g x hA.1 ⟨hh, hg⟩ hx).1 h0 hp
    exact ⟨_, Multiset.mem_coe.2 (List.mem_map_of_mem hg'), lt_of_le_of_ne hm.1 (Ne.symm h0)⟩

/-- **`levelCEndGAC 1` lies in `[0, 1]`** at the start states of the admissible timed
situations, for the goals of the counted humans.

* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x`: the state
* `hA`: `σ` is admissible
* `hg`: `g` is a goal of the counted human `h`
* `_hx`: `x` is a start state (not used)

The result is `σ.capv (levelCEndGAC 1) h g x ∈ [0, 1]`. -/
theorem levelCEndGAC_capv_mem (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X) (hA : σ.Adm)
    (hg : σ.IsGoal h g) (_hx : σ.start x = true) :
    σ.capv (levelCEndGAC 1) h g x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hm, ha, hσ⟩ := SemiMarkovSit.levelCEnd_goal hA.1 hg x
  exact levelCEndGAC_mem σ.W σ.H σ.π h g zero_le_one hA.1.1.gameWF
    (fun m hm hwp => (hA.2.time m hm).1 hwp) hA.1.1.sub (fun m hm hwp => (hA.2.time m hm).2 hwp)
    hA.2.events hm ha hσ x

/-- **The logarithm of the sum of `levelCEndGAC 1` has the logarithmic form on the timed part**,
with `lam = 1` and `φ = id`.

It has no parameters; the result is
`TimedShape (levelCEndGAC 1) (logSumI (levelCEndGAC 1)) 1 id`. -/
theorem timedShape_logSum : TimedShape (levelCEndGAC 1) (logSumI (levelCEndGAC 1)) 1 id := by
  refine timedShape_of (levelCEndGAC_axiomC2aSM zero_le_one) levelCEndGAC_capv_mem ?_
  rintro m v ⟨σ, h, x, goals, tg, vol, hA, hh, hL, hnd, hx, rfl, rfl⟩
  show Real.logb 2
      ((goalList (σ.H.goals h)).map fun g => (levelCEndGAC 1).val σ.W σ.H σ.π h g x).sum
    = 1 * Real.logb 2 ((((goals.map fun g => σ.capv (levelCEndGAC 1) h g x : List ℝ) :
      Multiset ℝ)).map id).sum
  rw [hL, ← Multiset.sum_coe, goalList_map hnd, Multiset.map_id, one_mul]
  rfl

/-- **The objects on the timed part of the level C lie in `[0, 1]`**: by (C1c) the capability at
a start state is `lawCap C L` of its law `L` of the hitting time; by `decomp`, with an inverse
`e'` of `q ↦ lawCap C (mixLaw q 0)` that is 5 outside `[0, 1]`, `e' (lawCap C L)` is a mean of
values in `[0, 1]`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a)
* `h3`: `C` meets (C3-t) on the timed part
* `h4`: `C` meets (C4-t) read at the end of the event
* `h5`: `C` meets (C5a) read at the end of the event
* `σ`: the timed situation
* `h`: the human
* `g`: the goal
* `x`: the state
* `hA`: `σ` is admissible
* `hg`: `g` is a goal of the counted human `h`
* `hx`: `x` is a start state

The result is `σ.capv C h g x ∈ [0, 1]`. -/
theorem capv_mem_Icc_of_axioms {C : GACObject ℝ} (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C)
    (h3 : AxiomC3tSM C) (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) (σ : TimedSit ℝ)
    (h : σ.S.M) (g : σ.Γ) (x : σ.X) (hA : σ.Adm) (hg : σ.IsGoal h g) (hx : σ.start x = true) :
    σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, -, -, he0, -, hge, heg⟩ :=
    SMFirstGAC.exists_inv_Icc (g := fun q => SMFirstGAC.lawCap C (SMFirstGAC.mixLaw q 0))
      (SMFirstGAC.lawCap_continuousOn h1 h2 h3 h5)
      (fun q hq q' hq' hlt => SMFirstGAC.lawCap_lt h1 h2 h3 h5 le_rfl hq hq' hlt)
      (SMFirstGAC.lawCap_zero h1 h2 0) (SMFirstGAC.lawCap_one_zero h1 h3)
  have hK : ∀ q t, q ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ t →
      SMFirstGAC.lawCap C (SMFirstGAC.mixLaw q t) ∈ Set.Icc (0 : ℝ) 1 :=
    fun q t hq ht => SMFirstGAC.lawCap_mem_Icc h1 h2 h3 h5 hq ht
  obtain ⟨e', he'⟩ : ∃ e' : ℝ → ℝ, ∀ y, e' y = if y ∈ Set.Icc (0 : ℝ) 1 then e y else 5 :=
    ⟨_, fun _ => rfl⟩
  have he'0 : e' 0 = 0 := by rw [he', ite_eq_left h0m, he0]
  have hge' : ∀ u ∈ Set.Icc (0 : ℝ) 1, e' u ∈ Set.Icc (0 : ℝ) 1 ∧
      SMFirstGAC.lawCap C (SMFirstGAC.mixLaw (e' u) 0) = u := by
    intro u hu
    rw [he', ite_eq_left hu]
    exact hge u hu
  have heg' : ∀ y ∈ Set.Icc (0 : ℝ) 1, e' (SMFirstGAC.lawCap C (SMFirstGAC.mixLaw y 0)) = y := by
    intro y hy
    rw [he', ite_eq_left (hK y 0 hy le_rfl)]
    exact heg y hy
  obtain ⟨-, -, hσ⟩ := SemiMarkovSit.levelCEnd_goal hA.1 hg x
  have hP : Meas.IsProb (σ.hitTimeLaw h g x).toFinsupp :=
    ((EventGameForm.pathLaw_isProb _ hA.1.1.gameWF _ hσ _ x).map _).toFinsupp
  have ht : ∀ k : ℝ, some k ∈ (σ.hitTimeLaw h g x).toFinsupp.support → 0 ≤ k := by
    intro k hk
    obtain ⟨hist, hc, hhist⟩ := FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hk)
    exact levelCEnd_hitTime_nonneg σ.W (fun m hm hwp => (hA.2.time m hm).2 hwp) hA.2.events
      hσ (σ.target h g) x hc k hhist
  have hd := SMFirstGAC.decomp h1 h2 h4 he'0 hge' heg' hK hP ht
  rw [SMFirstGAC.capv_eq_lawCap h1 hA hg hx rfl]
  by_contra hn
  rw [he', ite_eq_right hn] at hd
  have hle : ((σ.hitTimeLaw h g x).toFinsupp.sum fun o w =>
      w * o.elim 0 fun k => e' (SMFirstGAC.lawCap C (SMFirstGAC.mixLaw 1 k))) ≤ 1 := by
    refine le_trans ?_ hP.2.le
    rw [Meas.mass]
    refine Finset.sum_le_sum fun o ho => ?_
    have hw : 0 ≤ (σ.hitTimeLaw h g x).toFinsupp o := Finsupp.le_def.1 hP.1 o
    refine mul_le_of_le_one_right hw ?_
    cases o with
    | none => exact zero_le_one
    | some k => exact (hge' _ (hK 1 k h1m (ht k ho))).1.2
  linarith

/-! ### The counter-models -/

/-- **The axioms of the level I hold for the leak, and the separable form fails**, if the timed
part has the logarithmic form with entries in `[0, 1]`.

* `C₀`: the capability object on the timed part
* `I₀`: the individual power object on the timed part
* `lam`: the factor
* `φ`: the inner function
* `hT`: the timed part has the logarithmic form with entries in `[0, 1]`
* `hlam`: `0 < lam`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`

The result is (I1a), (I2a), (I3a), (I4b) and `¬ SMIPSeparable` for the leak. -/
theorem leak_axioms (C₀ : GACObject ℝ) (I₀ : IPObject ℝ) (lam : ℝ) (φ : ℝ → ℝ)
    (hT : TimedShape C₀ I₀ lam φ) (hlam : 0 < lam) (hφm : StrictMonoOn φ (Set.Icc 0 1))
    (hφc : ContinuousOn φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1) :
    AxiomI1aSM (leakC C₀) (leakI I₀ lam φ) ∧ AxiomI2aSM (leakC C₀) (leakI I₀ lam φ) ∧
      AxiomI3aSM (leakC C₀) (leakI I₀ lam φ) ∧ AxiomI4bSM (leakC C₀) (leakI I₀ lam φ) ∧
      ¬ SMIPSeparable (leakC C₀) (leakI I₀ lam φ) := by
  have hS := shape_of_smIPAt hT
  exact ⟨axiomI1aSM_of_shape hS, axiomI2aSM_of_shape hS hlam hφm hφc hφ0 hφ1,
    axiomI3aSM_of_shape hS hlam hφm hφ0, axiomI4bSM_of_shape hS hφ0,
    not_smIPSeparable_of_shape hS hlam hφm hφ0 hφ1 fun k _ hp0 hp1 =>
      realise C₀ I₀ lam φ k hp0 hp1⟩

/-- **A counter-model of the separable form on the domain**: an object of the level C that meets
(C1c), (C2a), (C3-t), and (C4-t) and (C5a) read at the end of the event, and an object of the
level I that meets (I1a), (I2a), (I3a) and (I4b) with it, without the separable form.  The leak of
`levelCEndGAC 1` and of `logSumI (levelCEndGAC 1)`.

It has no parameters; the result is the existence of such objects. -/
theorem exists_not_smIPSeparable :
    ∃ (C : GACObject ℝ) (I : IPObject ℝ), AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧
      AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧ AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧
      AxiomI4bSM C I ∧ ¬ SMIPSeparable C I := by
  obtain ⟨i1, i2, i3, i4, hn⟩ := leak_axioms (levelCEndGAC 1) (logSumI (levelCEndGAC 1)) 1 id
    timedShape_logSum one_pos strictMonoOn_id continuousOn_id rfl rfl
  exact ⟨leakC (levelCEndGAC 1), leakI (logSumI (levelCEndGAC 1)) 1 id,
    axiomC1cSM_leakC (levelCEndGAC_axiomC1cSM 1),
    axiomC2aSM_leakC (levelCEndGAC_axiomC2aSM zero_le_one),
    axiomC3tSM_leakC (levelCEndGAC_axiomC3tSM one_pos),
    axiomC4tSMEnd_leakC (levelCEndGAC_axiomC4tSMEnd zero_le_one),
    axiomC5aSMEnd_leakC (levelCEndGAC_axiomC5aSMEnd zero_le_one), i1, i2, i3, i4, hn⟩

/-- **From objects with the logarithmic form, a counter-model of it**: if `C₀` meets the axioms of
the level C and `I₀` has the logarithmic form with it, the leak of `C₀` and of `I₀` (with the
`lam` and `φ` of the form) meets the same axioms of the level C, (I1a), (I2a), (I3a) and (I4b),
and (I7-S) if `I₀` does, without the logarithmic form.

* `C₀`: the capability object (implicit)
* `I₀`: the individual power object (implicit)
* `h1`: `C₀` meets (C1c) on the timed part
* `h2`: `C₀` meets (C2a)
* `h3`: `C₀` meets (C3-t) on the timed part
* `h4`: `C₀` meets (C4-t) read at the end of the event
* `h5`: `C₀` meets (C5a) read at the end of the event
* `hL`: `I₀` has the logarithmic form with `C₀`

The result is the existence of such objects. -/
theorem exists_not_smIPLogForm {C₀ : GACObject ℝ} {I₀ : IPObject ℝ} (h1 : AxiomC1cSM C₀)
    (h2 : AxiomC2aSM C₀) (h3 : AxiomC3tSM C₀) (h4 : AxiomC4tSMEnd C₀) (h5 : AxiomC5aSMEnd C₀)
    (hL : SMIPLogForm C₀ I₀) :
    ∃ (C : GACObject ℝ) (I : IPObject ℝ), AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧
      AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧ AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧
      AxiomI4bSM C I ∧ (AxiomI7SSM I₀ → AxiomI7SSM I) ∧ ¬ SMIPLogForm C I := by
  obtain ⟨lam, φ, hlam, hφm, hφ1, hφc, hφ0, -, -, hv⟩ := hL
  have hT : TimedShape C₀ I₀ lam φ :=
    timedShape_of h2 (capv_mem_Icc_of_axioms h1 h2 h3 h4 h5) fun m v hR => hv m v hR.smIPAt
  obtain ⟨i1, i2, i3, i4, hn⟩ := leak_axioms C₀ I₀ lam φ hT hlam hφm hφc hφ0 hφ1
  exact ⟨leakC C₀, leakI I₀ lam φ, axiomC1cSM_leakC h1, axiomC2aSM_leakC h2, axiomC3tSM_leakC h3,
    axiomC4tSMEnd_leakC h4, axiomC5aSMEnd_leakC h5, i1, i2, i3, i4, axiomI7SSM_leakI lam φ,
    fun ⟨_, φ', _, hm', _, hS'⟩ => hn ⟨φ', _, hm', hS'⟩⟩

/-- **The leak fails (C01)**: at `root` of the leak gadget with no goal `some i`, the goal `none`
has the capability 5.

* `C₀`: the capability object on the timed part

The result is `¬ AxiomC01SM (leakC C₀)`. -/
theorem not_axiomC01SM_leakC (C₀ : GACObject ℝ) : ¬ AxiomC01SM (leakC C₀) := by
  intro h
  have hp : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h5 := h (sit 0 clock (1 / 2)) Mv.human none St.root (sit_adm 0 clock_wf hp)
    ⟨List.mem_singleton_self _, List.mem_cons_self⟩ rfl
  rw [capv_leakC_of_not C₀ _ (not_timeable (by norm_num)), weird_none 0 (by norm_num)] at h5
  norm_num at h5

end SMLeak

end SafeAgents
