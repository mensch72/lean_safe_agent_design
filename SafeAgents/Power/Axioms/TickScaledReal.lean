import SafeAgents.Power.Axioms.SMIPC01Gadget
import SafeAgents.Power.Axioms.LevelCEndPow
import SafeAgents.Power.Axioms.SMFirstIPPow

/-!
# The scaled profiles of `levelCEndGAC 1` are realised on the Tick domain

The hypothesis `ScaledRealised (levelCEndGAC 1) I` of the conditional refutations of
`Trial/Power/I6Verdicts.lean` (`notes/phase-a-g-semimarkov.md`, Section 6, step Y6) holds, for
every individual power object `I` (`TickScaled.scaledRealised_levelCEndGAC`).  As on the
SemiMarkov domain (`SMScaledReal.lean`), the scaled profile is realised afresh: the entries of a
realised profile lie in `[0, 1]` (`TickScaled.capv_mem`), and a gadget with chains over the
coins of `SMIPC01Gadget.lean` realises every profile in `[0, 1]ⁿ` with a positive entry
(`TickScaled.realise`).  In the gadget (`TickScaled.sit`), the event at `root` lands at
`node b K` with the probability of the coins `b`; a goal `j` marked positive contains the states
`node b m` with `b j`, hit at the time 0, and the ends of the chains, hit at the time `K`; so its
capability is `q j + (1 − q j) e^{−K}` (`TickScaled.capv_root`).

* `TickScaled.record`, `TickScaled.sit`, `TickScaled.isTick`: the record with the goals `Fin n`
  over a gadget with chains, and the situation of the Tick domain.
* `TickScaled.gacBelow_node`: the capability along a chain.
* `TickScaled.spec`, `TickScaled.tgt`, `TickScaled.sit_adm`: the gadget over the coins,
  admissible.
* `TickScaled.realise`, `TickScaled.scaledRealised_levelCEndGAC`: the realisations.
* `TickScaled.not_axiomI5aTick_zeroI`: the zero power `SMLeak.zeroI` fails (I5a) for
  `levelCEndGAC 1`, since the profiles `{1/4, 1/2}` and `{1/8, 5/8}` are realised.
-/

namespace SafeAgents

namespace TickScaled

open SMGadget (sig Mv not_charges_zero)
open TickGadget (Spec world mRoot mStep mGoal mDead pol pol_onMenu rankLaw)
open Finset

/-- **`levelCEndGAC 1` lies in `[0, 1]` at the start states of the Tick domain**, for the goals
of the counted humans: it is the mean of `e^{−k}` over the hitting times `k ≥ 0`
(`levelCEnd_capv_hitTime`), under a probability.

* `σ`: the situation (implicit)
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state (implicit)
* `hx`: `x` is a start state

The result is `σ.capv (levelCEndGAC 1) h g x ∈ [0, 1]`. -/
theorem capv_mem {σ : TickSit ℝ} (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ} (hg : σ.IsGoal h g)
    {x : σ.X} (hx : σ.start x = true) : σ.capv (levelCEndGAC 1) h g x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨-, -, hσ⟩ := TickSit.levelCEnd_goal hA hg x
  have hPF : (σ.hitTimeLaw h g x).IsProb :=
    (EventGameForm.pathLaw_isProb _ hA.1.gameWF _ hσ _ x).map _
  rw [σ.levelCEnd_capv_hitTime 1 hA hg hx]
  refine ⟨levelCEnd_expect_nonneg hPF.1 fun o _ => ?_,
    (levelCEnd_expect_le_one hPF fun o ho => ?_).1⟩
  · rcases o with _ | k
    · exact le_rfl
    · exact (Real.exp_pos _).le
  · rcases o with _ | k
    · exact zero_le_one
    · have hk : (0 : ℝ) ≤ k := by exact_mod_cast LevelCEndPow.tick_hitTime_nonneg hA hg x k ho
      simp only [Option.map_some, Option.getD_some, expFactor]
      exact Real.exp_le_one_iff.2 (by linarith)

variable {ι : Type}

/-- **The record of the humans**: as `SMIPC01.record`, over the states of the gadgets with
chains: every mover has the listed goals `j : Fin n` with the targets `tgt` and the volume 1.

* `ι`: the type of the branches (implicit)
* `n`: the number of goals
* `tgt`: the target of each goal

The result is the record over ℝ. -/
noncomputable def record (n : ℕ) (tgt : Fin n → TickGadget.St ι → Bool) :
    HumanModel sig (GoalSet (Fin n) (Fin n) (TickGadget.St ι) ℝ) (Fin n) (TickGadget.St ι) ℝ where
  own := fun i => decide (i = Mv.robot)
  relevant := fun _ => [Mv.human]
  goals := fun _ => GoalSet.listed (List.finRange n) tgt fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

variable [Fintype ι] [DecidableEq ι]

/-- **The situation of the Tick domain**: the world model `world s` of a gadget with chains
(`SafeAgents/Power/Axioms/TickFirstGACGadgets.lean`), the record `record n tgt`, the robot
`robot`, the human `human`; every state is a start state; the times `s.time` and `s.etime`; the
profile plays `()`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `n`: the number of goals
* `tgt`: the targets

The result is the situation over ℝ. -/
@[reducible] noncomputable def sit (s : Spec ι) (n : ℕ) (tgt : Fin n → TickGadget.St ι → Bool) :
    TickSit ℝ where
  S := sig
  X := TickGadget.St ι
  Γ := Fin n
  decX := inferInstance
  W := world s
  H := record n tgt
  r := Mv.robot
  humans := [Mv.human]
  start := fun _ => true
  t := s.time
  τ := s.etime
  π := fun _ _ => FinDist.pure ()

omit [DecidableEq ι] in
/-- The record is well formed.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `n`: the number of goals
* `tgt`: the targets

The result is `(record n tgt).WF (world s).toEventGameForm GoalSet.toGoalFamily`. -/
theorem recordWF (s : Spec ι) (n : ℕ) (tgt : Fin n → TickGadget.St ι → Bool) :
    (record n tgt).WF (world s).toEventGameForm GoalSet.toGoalFamily where
  own_player := by intro i hi; cases i <;> simp_all [record, sig]
  relevant_nodup := by intro _; simp [record]
  relevant_believed := by
    intro _ i hi
    simp [record] at hi
    subst hi
    simp [believed, record, sig]
  joint_isPolicy := by
    refine ⟨fun e he => ?_, fun s p _ hg => ?_⟩
    · simp [believed, record, sig] at he
    · simp [believed, record, sig] at hg
  cond_isPolicy := by
    intro _ _ _ _ _ _ _
    refine ⟨fun e he => ?_, fun s p _ hg => ?_⟩
    · simp [believed, record, sig] at he
    · simp [believed, record, sig] at hg

omit [Fintype ι] [DecidableEq ι] in
/-- The goal sets of every mover are well formed.

* `ι`: the type of the branches (implicit)
* `n`: the number of goals
* `tgt`: the targets
* `h`: the mover

The result is `((record n tgt).goals h).WF`. -/
theorem goals_wf (n : ℕ) (tgt : Fin n → TickGadget.St ι → Bool) (h : Mv) :
    ((record n tgt).goals h).WF where
  volume_pos := by intro _ _; simp [record, GoalSet.listed]
  aims_reach := by intro _ _ _ _; simp [record, GoalSet.listed]
  aims_waypoints := by intro _ _ _ hm; simp [record, GoalSet.listed] at hm

/-- The situation meets the clauses of the Tick domain, for a specification that meets its laws:
the clauses on the world model, the start states and the times are those of the gadget
(`TickGadget.isTick`).

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification (implicit)
* `n`: the number of goals (implicit)
* `tgt`: the targets (implicit)
* `hs`: the laws of `s`

The result is `IsTick` of the parts of `sit s n tgt`. -/
theorem isTick {s : Spec ι} {n : ℕ} {tgt : Fin n → TickGadget.St ι → Bool} (hs : s.WF) :
    IsTick (sit s n tgt).W (sit s n tgt).H (sit s n tgt).r (sit s n tgt).humans
      (sit s n tgt).start (sit s n tgt).t (sit s n tgt).τ :=
  have h := TickGadget.isTick hs
  { gameWF := h.gameWF
    dataWF := ⟨recordWF s n tgt, fun h _ => goals_wf n tgt h⟩
    flat := by intro _ h hh g _; simp [sit, record, GoalSet.listed]
    unitWeights := by intro _ _ _; simp [sit, record]
    robot := by intro i; cases i <;> simp [sit, record]
    relevant_eq := by intro _; rfl
    listed := by intro h _; exact ⟨_, _, _, rfl⟩
    reach := by intro h _ g _; exact ⟨_, rfl⟩
    starts := h.starts
    time := h.time
    unit := h.unit
    sub := h.sub
    events := h.events }

/-- The capability of the record is the goal-attainment capability under `pol`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `n`: the number of goals
* `tgt`: the targets
* `w`: the weights of the moves
* `h`: the mover
* `cont`: the continuation values
* `g`: the goal
* `x`: the state

The result is the equality of `(sit s n tgt).H.cap` with `gac` of `tgt g` under `pol`. -/
theorem cap_eq (s : Spec ι) (n : ℕ) (tgt : Fin n → TickGadget.St ι → Bool)
    (w : Move sig (TickGadget.St ι) → ℝ) (h : Mv) (cont : TickGadget.St ι → ℕ → ℝ) (g : Fin n)
    (x : TickGadget.St ι) :
    (sit s n tgt).H.cap (sit s n tgt).W.toEventGameForm w (sit s n tgt).π h cont g x =
      (world s).gac w pol (tgt g) (fun y => cont y 0) x := rfl

omit [DecidableEq ι] in
/-- At `goal j` and `dead j` the goal-attainment capability below the target is 0, with the
continuation 0 and every weight: these states are terminal.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `w`: the weights of the moves
* `g`: the target
* `x`: the state (implicit)
* `hx`: `x` is `goal j` or `dead j` for some `j`

The result is `(world s).gacBelow w pol g (fun _ => 0) x = 0`. -/
theorem gacBelow_leaf (s : Spec ι) (w : Move sig (TickGadget.St ι) → ℝ)
    (g : TickGadget.St ι → Bool) {x : TickGadget.St ι}
    (hx : ∃ j, x = TickGadget.St.goal j ∨ x = TickGadget.St.dead j) :
    (world s).gacBelow w pol g (fun _ => 0) x = 0 := by
  obtain ⟨j, rfl | rfl⟩ := hx
  · rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s)]
    have hM : (world s).moveLaw pol (TickGadget.St.goal j) = FinDist.zero := rfl
    simp only [EventGameForm.moveLawAt, hM]
    simp [FinDist.reweight, FinDist.zero, FinDist.expect]
  · rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s)]
    have hM : (world s).moveLaw pol (TickGadget.St.dead j) = FinDist.zero := rfl
    simp only [EventGameForm.moveLawAt, hM]
    simp [FinDist.reweight, FinDist.zero, FinDist.expect]

omit [DecidableEq ι] in
/-- **The capability along a chain**: if the event at `node j 0` ends at `goal j` surely, every
step of the chain has the weight `c`, and the target contains no state `node j m` with `m < n`,
then the goal-attainment capability below the target at `node j n` is `c^n` times the weight of
`mGoal j` and the indicator of `goal j` in the target.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `w`: the weights of the moves
* `T`: the target
* `j`: the branch
* `hq`: `s.q j = 1`
* `c`: the weight of a step
* `hstep`: every step `mStep j m` has the weight `c`
* `n`: the index of the state

The result is the formula at every `node j n` whose chain avoids the target. -/
theorem gacBelow_node (s : Spec ι) (w : Move sig (TickGadget.St ι) → ℝ)
    (T : TickGadget.St ι → Bool) (j : ι) (hq : s.q j = 1) (c : ℝ)
    (hstep : ∀ m, w (mStep j m) = c) :
    ∀ n, (∀ m < n, T (TickGadget.St.node j m) = false) →
      (world s).gacBelow w pol T (fun _ => 0) (TickGadget.St.node j n) =
        c ^ n * (w (mGoal j) * if T (TickGadget.St.goal j) then 1 else 0) := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s), EventGameForm.moveLawAt,
      FinDist.expect_reweight, TickGadget.expect_moveLaw_node_zero]
    have hT : (world s).isTerminal (TickGadget.St.node j 0) = false := rfl
    have h1 : (mGoal j).dst = TickGadget.St.goal j := rfl
    have hh : (world s).hit T (mGoal j) = T (TickGadget.St.goal j) := by
      simp [EventGameForm.hit, mGoal, world]
    simp only [hT, hq, hh, h1, gacBelow_leaf s w T ⟨j, Or.inl rfl⟩, Bool.false_eq_true,
      ↓reduceIte, sub_self, zero_add, smul_eq_mul, pow_zero, one_mul]
    split_ifs <;> simp
  | succ n ih =>
    intro hn
    rw [EventGameForm.gacBelow_eq _ (rankLaw s) _ pol (pol_onMenu s), EventGameForm.moveLawAt,
      FinDist.expect_reweight, TickGadget.expect_moveLaw_node_succ]
    have hT : (world s).isTerminal (TickGadget.St.node j (n + 1)) = false := rfl
    have h1 : (mStep j n).dst = TickGadget.St.node j n := rfl
    have hh : (world s).hit T (mStep j n) = false := by
      simp [EventGameForm.hit, mStep, world, hn n (Nat.lt_succ_self n)]
    simp only [hT, hh, h1, Bool.false_eq_true, ↓reduceIte, zero_add, smul_eq_mul, hstep,
      ih fun m hm => hn m (Nat.lt_succ_of_lt hm)]
    ring

omit [DecidableEq ι] in
/-- A move of a gadget with chains hits a target where it lands in it: every move ends an event.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`: finitely many branches
* `s`: the specification
* `T`: the target
* `m`: the move

The result is `(world s).hit T m = T m.dst`. -/
theorem hit_eq (s : Spec ι) (T : TickGadget.St ι → Bool) (m : Move sig (TickGadget.St ι)) :
    (world s).hit T m = T m.dst := by
  simp [EventGameForm.hit, world]

/-! ### The gadget over the coins -/

/-- **the specification of the gadget over the coins**: the event at `root` lands at
`node b K` with the probability `SMIPC01.coins q b`; every chain has the length `K`; its end is
in `goal b` surely.

* `n`: the number of coins (implicit)
* `q`: the biases
* `K`: the length of the chains

The result is the specification over the branches `Fin n → Bool`. -/
noncomputable def spec {n : ℕ} (q : Fin n → ℝ) (K : ℕ) : Spec (Fin n → Bool) :=
  ⟨SMIPC01.coins q, fun _ => K, fun _ => 1⟩

/-- The specification meets its laws, for biases in `[0, 1]`.

* `n`: the number of coins (implicit)
* `q`: the biases (implicit)
* `hq`: every bias lies in `[0, 1]`
* `K`: the length of the chains

The result is `(spec q K).WF`. -/
theorem spec_wf {n : ℕ} {q : Fin n → ℝ} (hq : ∀ k, q k ∈ Set.Icc (0 : ℝ) 1) (K : ℕ) :
    (spec q K).WF where
  p_nonneg := SMIPC01.coins_nonneg hq
  p_sum := SMIPC01.sum_coins q
  q_nonneg := fun _ => zero_le_one
  q_le_one := fun _ => le_rfl

/-- **the targets of the gadget**: for an entry marked positive (`pos j`), the states
`node b m` with `b j` and every state `goal b` and `dead b`; for the other entries, no state.

* `n`: the number of goals (implicit)
* `pos`: which entries are positive
* `j`: the goal

The result is the target of `j`, a predicate on the states. -/
def tgt {n : ℕ} (pos : Fin n → Bool) (j : Fin n) : TickGadget.St (Fin n → Bool) → Bool
  | .root => false
  | .node b _ => pos j && b j
  | .goal _ => pos j
  | .dead _ => pos j

/-- **The capability with the weight 1 of a goal marked positive is 1 everywhere**: every
history reaches `goal b`, which it contains.

* `n`: the number of goals (implicit)
* `q`: the biases
* `hq`: every bias lies in `[0, 1]`
* `K`: the length of the chains
* `pos`: which entries are positive
* `j₀`: the goal
* `hj₀`: `pos j₀`
* `x`: the state

The result is `(world (spec q K)).gac (fun _ => 1) pol (tgt pos j₀) (fun _ => 0) x = 1`. -/
theorem gac_one {n : ℕ} (q : Fin n → ℝ) (hq : ∀ k, q k ∈ Set.Icc (0 : ℝ) 1) (K : ℕ)
    (pos : Fin n → Bool) (j₀ : Fin n) (hj₀ : pos j₀ = true) (x : TickGadget.St (Fin n → Bool)) :
    (world (spec q K)).gac (fun _ => 1) pol (tgt pos j₀) (fun _ => 0) x = 1 := by
  have hnode : ∀ b m, (world (spec q K)).gac (fun _ => 1) pol (tgt pos j₀) (fun _ => 0)
      (TickGadget.St.node b m) = 1 := by
    intro b m
    rw [EventGameForm.gac]
    by_cases hb : b j₀ = true
    · simp [tgt, hj₀, hb]
    · have hb' : b j₀ = false := by simpa using hb
      simp only [tgt, hj₀, hb', Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      rw [gacBelow_node _ _ _ b rfl 1 (fun _ => rfl) m (fun _ _ => by simp [tgt, hb'])]
      simp [tgt, hj₀]
  cases x with
  | root =>
    rw [EventGameForm.gac]
    simp only [tgt, Bool.false_eq_true, ↓reduceIte]
    rw [EventGameForm.gacBelow_eq _ (rankLaw _) _ pol (pol_onMenu _), EventGameForm.moveLawAt,
      FinDist.expect_reweight, TickGadget.expect_moveLaw_root]
    have hT : (world (spec q K)).isTerminal TickGadget.St.root = false := rfl
    have hv : ∀ b, (if (world (spec q K)).hit (tgt pos j₀) (mRoot b ((spec q K).k b)) = true
        then (1 : ℝ) else (world (spec q K)).gacBelow (fun _ => 1) pol (tgt pos j₀) (fun _ => 0)
          (mRoot b ((spec q K).k b)).dst) = 1 := by
      intro b
      have h := hnode b K
      rw [EventGameForm.gac] at h
      rw [hit_eq]
      exact h
    simp only [hT, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_one, zero_add, hv]
    exact (spec_wf hq K).p_sum
  | node b m => exact hnode b m
  | goal b => simp [EventGameForm.gac, tgt, hj₀]
  | dead b => simp [EventGameForm.gac, tgt, hj₀]

/-- **The gadget over the coins is admissible** where some entry is marked positive: its goal
covers every state (`gac_one`).

* `n`: the number of goals (implicit)
* `q`: the biases (implicit)
* `hq`: every bias lies in `[0, 1]`
* `K`: the length of the chains
* `pos`: which entries are positive (implicit)
* `j₀`: the goal
* `hj₀`: `pos j₀`

The result is `(sit (spec q K) n (tgt pos)).Adm`. -/
theorem sit_adm {n : ℕ} {q : Fin n → ℝ} (hq : ∀ k, q k ∈ Set.Icc (0 : ℝ) 1) (K : ℕ)
    {pos : Fin n → Bool} (j₀ : Fin n) (hj₀ : pos j₀ = true) :
    (sit (spec q K) n (tgt pos)).Adm := by
  refine ⟨isTick (spec_wf hq K), TickGadget.isPolicy (spec q K), ?_⟩
  intro h _ x _
  refine ⟨j₀, (List.mem_finRange j₀ : j₀ ∈ List.finRange n), ?_⟩
  rw [cap_eq, gac_one q hq K pos j₀ hj₀ x]
  exact one_pos

/-- **The capability of `levelCEndGAC 1` at `root`**: on the branch `b`, the goal `j` is hit at
the time 0 if `pos j` and `b j`, at the time `K` if `pos j` only, and never otherwise.

* `n`: the number of goals (implicit)
* `q`: the biases
* `K`: the length of the chains
* `pos`: which entries are positive
* `j`: the goal

The result is the capability as a sum over the branches. -/
theorem capv_root {n : ℕ} (q : Fin n → ℝ) (K : ℕ) (pos : Fin n → Bool) (j : Fin n) :
    (sit (spec q K) n (tgt pos)).capv (levelCEndGAC 1) Mv.human j TickGadget.St.root =
      ∑ b, SMIPC01.coins q b *
        (if pos j && b j then 1 else Real.exp (-1) ^ K * if pos j then 1 else 0) := by
  have hx : ¬ ∃ m, (world (spec q K)).IsMove m ∧ (world (spec q K)).wp m.e m.y = false ∧
      m.dst = TickGadget.St.root := by
    rintro ⟨m, -, hw, -⟩
    simp [world] at hw
  simp only [TickSit.capv, levelCEndGAC, hx, ↓reduceIte]
  rw [cap_eq, EventGameForm.gac]
  simp only [tgt, Bool.false_eq_true, ↓reduceIte]
  rw [EventGameForm.gacBelow_eq _ (rankLaw _) _ pol (pol_onMenu _), EventGameForm.moveLawAt,
    FinDist.expect_reweight, TickGadget.expect_moveLaw_root]
  have hT : (world (spec q K)).isTerminal TickGadget.St.root = false := rfl
  simp only [hT, Bool.false_eq_true, ↓reduceIte, zero_add, smul_eq_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hw : levelCEndWeight 1 (world (spec q K)) (mRoot b ((spec q K).k b)) = 1 := by
    simp [levelCEndWeight, world, mRoot, levelCEnd_discount_fixed, TickGadget.Spec.time, spec,
      expFactor]
  have hs : ∀ m, levelCEndWeight 1 (world (spec q K)) (mStep b m) = Real.exp (-1) := by
    intro m
    simp only [levelCEndWeight, world, mStep, levelCEnd_discount_fixed, TickGadget.Spec.time,
      expFactor]
    congr 1
    push_cast
    ring
  have hg : levelCEndWeight 1 (world (spec q K)) (mGoal b) = 1 := by
    simp [levelCEndWeight, world, mGoal, levelCEnd_discount_fixed, TickGadget.Spec.time,
      expFactor]
  rw [hw, hit_eq, one_mul]
  have hd : (mRoot b ((spec q K).k b)).dst = TickGadget.St.node b K := rfl
  rw [hd]
  congr 1
  by_cases hb : (pos j && b j) = true
  · simp [tgt, hb]
  · have hb' : (pos j && b j) = false := by simpa using hb
    rw [show tgt pos j (TickGadget.St.node b K) = (pos j && b j) from rfl, hb']
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [gacBelow_node _ _ _ b rfl _ hs K (fun _ _ => hb'), hg, one_mul]
    rfl

/-- **Every profile in `[0, 1]ⁿ` with a positive entry is realised for `levelCEndGAC 1` on the
Tick domain**: with `c = e^{−K}` below every positive entry and `q j = (p j − c)/(1 − c)`, the goal
`j` has the capability `q j + (1 − q j) c = p j` at `root` of the gadget over the coins.

* `I`: the individual power object
* `n`: the number of entries (implicit)
* `p`: the entries
* `hp`: every entry lies in `[0, 1]`
* `hpos`: some entry is positive

The result is `∃ v, TickIPAt (levelCEndGAC 1) I (Finset.univ.val.map p) v`. -/
theorem realise (I : IPObject ℝ) {n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∃ j, 0 < p j) : ∃ v, TickIPAt (levelCEndGAC 1) I (Finset.univ.val.map p) v := by
  classical
  obtain ⟨c₀, hc₀0, hc₀1, hc₀p⟩ := SMIPC01.exists_lower p hp hpos
  obtain ⟨K, hK⟩ :=
    exists_pow_lt_of_lt_one hc₀0 (Real.exp_lt_one_iff.2 (by norm_num : (-1 : ℝ) < 0))
  set c := Real.exp (-1) ^ K with hc
  have hc0 : 0 < c := pow_pos (Real.exp_pos _) K
  have hc1 : c < 1 := hK.trans hc₀1
  obtain ⟨j₀, hj₀⟩ := hpos
  set pos : Fin n → Bool := fun j => decide (0 < p j) with hpos_def
  set q : Fin n → ℝ := fun j => if 0 < p j then (p j - c) / (1 - c) else 0 with hq_def
  have hq : ∀ k, q k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    simp only [hq_def]
    split_ifs with hk
    · have h1 := hK.trans (hc₀p k hk)
      have h2 := (hp k).2
      exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hpj₀ : pos j₀ = true := by simp [hpos_def, hj₀]
  have hcap : ∀ j, (sit (spec q K) n (tgt pos)).capv (levelCEndGAC 1) Mv.human j
      TickGadget.St.root = p j := by
    intro j
    rw [capv_root, ← hc]
    by_cases hj : 0 < p j
    · have hpj : pos j = true := by simp [hpos_def, hj]
      have e : ∀ b : Fin n → Bool, SMIPC01.coins q b *
          (if (pos j && b j) = true then 1 else c * if pos j = true then 1 else 0) =
          c * SMIPC01.coins q b + (1 - c) * (SMIPC01.coins q b * (if b j then 1 else 0)) := by
        intro b
        simp only [hpj, Bool.true_and, ↓reduceIte, mul_one]
        split_ifs <;> ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, SMIPC01.sum_coins,
        SMIPC01.sum_coins_ind]
      rw [show q j = (p j - c) / (1 - c) from ite_eq_left hj]
      field_simp
      ring
    · have hpj : pos j = false := by simp [hpos_def, hj]
      have hp0 : p j = 0 := le_antisymm (not_lt.1 hj) (hp j).1
      rw [hp0]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [hpj]
  refine ⟨_, sit (spec q K) n (tgt pos), Mv.human, TickGadget.St.root, List.finRange n, tgt pos,
    fun _ => 1, sit_adm hq K j₀ hpj₀, List.mem_singleton.2 rfl, rfl, List.nodup_finRange n, rfl,
    ?_, rfl⟩
  rw [Fin.univ_val_map, List.ofFn_eq_map]
  exact congrArg _ (List.map_congr_left fun j _ => hcap j)

/-- **The scaled profiles of `levelCEndGAC 1` are realised on the Tick domain**, for every
individual power object: the entries of a realised profile lie in `[0, 1]` (`capv_mem`); if all
are 0 the scaled profile is the profile, otherwise `realise` realises it.

* `I`: the individual power object

The result is `ScaledRealised (levelCEndGAC 1) I`. -/
theorem scaledRealised_levelCEndGAC (I : IPObject ℝ) : ScaledRealised (levelCEndGAC 1) I := by
  rintro m v γ ⟨σ, h, x, goals, tg, vol, hA, hh, hgoals, hnd, hx, hm, hv⟩ hγ0 hγ1
  have hmem : ∀ g ∈ goals, σ.capv (levelCEndGAC 1) h g x ∈ Set.Icc (0 : ℝ) 1 := fun g hg =>
    capv_mem hA ⟨hh, by rw [hgoals]; exact hg⟩ hx
  by_cases hz : ∀ g ∈ goals, σ.capv (levelCEndGAC 1) h g x = 0
  · refine ⟨v, σ, h, x, goals, tg, vol, hA, hh, hgoals, hnd, hx, ?_, hv⟩
    rw [← hm, Multiset.map_coe, List.map_map]
    exact congrArg _ (List.map_congr_left fun g hg => by simp [hz g hg])
  · push Not at hz
    obtain ⟨g₀, hg₀, hne⟩ := hz
    obtain ⟨j₀, hj₀⟩ := List.mem_iff_get.1 hg₀
    set F : σ.Γ → ℝ := fun g => γ * σ.capv (levelCEndGAC 1) h g x with hF
    have hFm : ∀ g ∈ goals, F g ∈ Set.Icc (0 : ℝ) 1 := fun g hg =>
      ⟨mul_nonneg hγ0.le (hmem g hg).1,
        (mul_le_mul hγ1.le (hmem g hg).2 (hmem g hg).1 zero_le_one).trans_eq (one_mul 1)⟩
    obtain ⟨w, hw⟩ := realise I (fun j => F (goals.get j))
      (fun j => hFm _ (List.get_mem _ _))
      ⟨j₀, by
        rw [hj₀]
        exact mul_pos hγ0 (lt_of_le_of_ne (hmem g₀ hg₀).1 (Ne.symm hne))⟩
    refine ⟨w, ?_⟩
    have he : m.map (fun a => γ * a) = Finset.univ.val.map fun j => F (goals.get j) := by
      rw [← hm, Multiset.map_coe, List.map_map, Fin.univ_val_map]
      congr 1
      rw [show (fun j => F (goals.get j)) = F ∘ goals.get from rfl, ← List.map_ofFn,
        List.ofFn_get]
      rfl
    rw [he]
    exact hw

/-- **The zero power fails (I5a) on the Tick domain** for `levelCEndGAC 1`: the profiles
`{1/4, 1/2}` and `{1/4 − 1/8, 1/2 + 1/8}` are realised (`realise`), both with the power 0.

It has no parameters; the result is `¬ AxiomI5aTick (levelCEndGAC 1) SMLeak.zeroI`. -/
theorem not_axiomI5aTick_zeroI : ¬ AxiomI5aTick (levelCEndGAC 1) SMLeak.zeroI := by
  intro hI5
  obtain ⟨v₁, hv₁⟩ := realise SMLeak.zeroI ![(1 / 4 : ℝ), 1 / 2]
    (fun j => by fin_cases j <;> constructor <;> norm_num) ⟨0, by norm_num⟩
  obtain ⟨v₂, hv₂⟩ := realise SMLeak.zeroI ![(1 / 4 : ℝ) - 1 / 8, 1 / 2 + 1 / 8]
    (fun j => by fin_cases j <;> constructor <;> norm_num) ⟨0, by norm_num⟩
  have e : ∀ x y : ℝ, Finset.univ.val.map ![x, y] = x ::ₘ y ::ₘ 0 := fun x y => by
    rw [Fin.univ_val_map]
    simp [List.ofFn_succ]
    rfl
  rw [e] at hv₁ hv₂
  have hlt := hI5 0 (1 / 4) (1 / 2) (1 / 8) v₁ v₂ (by norm_num) (by norm_num) hv₁ hv₂
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hv₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hv₂
  exact lt_irrefl _ hlt

end TickScaled

end SafeAgents
