import Trial.Mind.HypothesesMean
import Trial.Mind.Belief
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Hidden hypotheses: exact examples over ℚ (trial, task 5.6)

* `Guess`: the person names the value of ϑ and is right or wrong.  Every behaviour that does not
  read ϑ has the capability 1/2 at the root (`gac_blind`), so the best one has 1/2, while with ϑ
  known the best capability is 1 for each hypothesis (`best_hidden`, `best_known`): the inequality
  of `hidden_best_le_mean` is strict (`strict`).
* `Landing`: the person has one action, so no behaviour can read ϑ; three hypotheses lead to
  `left`, to `right`, or to `left` with probability 1/2.  With ζ = 2 the count at the root is
  1/2 against a mean of 1 for the first pair of hypotheses and 9/16 against 5/8 for the second
  (`count_strict`); the base-2 logarithm of the count is below the mean of the logarithms for the
  first pair and above it for the second (`log_both_ways`).
-/

namespace SafeAgents
namespace Mind

open EventGameForm

/-! ### `Guess`: the best behaviour -/

namespace Guess

/-- the states: the question under the hypothesis ϑ, and the two outcomes -/
inductive St where
  /-- the person is asked for ϑ
  * `θ`: the hypothesis -/
  | ask (θ : Bool)
  /-- the answer was ϑ -/
  | right
  /-- the answer was not ϑ -/
  | wrong
  deriving DecidableEq

/-- the four states are listed. -/
instance : Enum St := ⟨[.ask false, .ask true, .right, .wrong],
  fun x => by rcases x with (_ | _) | _ | _ <;> decide, by decide⟩

/-- the signature: the movers and the event types are `false` (chance; the root draw) and `true`
(the person; the answer); the person's actions are the two answers. -/
@[reducible] def sig : GameSig where
  M := Bool
  E := Bool
  B := Unit
  A := Bool
  kind := fun m => if m then .player else .chance
  owner := fun e => e
  menu := fun e _ => if e then [false, true] else [false]

/-- the model, with ϑ in the state: at `ask ϑ` the person answers, and the answer ϑ leads to
`right`; the person's information state never shows ϑ. -/
def world : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .ask θ => FinDist.pure (true, .ask θ)
    | _ => ⟨[]⟩
  land := fun _ y a => match y with
    | .ask θ => FinDist.pure (if a = θ then .right else .wrong)
    | y => FinDist.pure y
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .ask _ => 1
    | _ => 0

/-- the credence of 1/2 on each hypothesis and the root in front, a sub-move. -/
def root : HiddenStart sig St ℚ (WaitLaw ℚ) where
  ev := false
  act := false
  prior := ⟨[(.ask false, 1 / 2), (.ask true, 1 / 2)]⟩
  info := fun _ => ()
  rank := 2
  hold := fun _ => WaitLaw.fixed 1
  wp := false

/-- the goal on the second model: the answer was right.

* `z`: a state of the second model

The result is a truth value. -/
def goal (z : Option St) : Bool := decide (z = some .right)

/-- the model is well formed. -/
theorem world_wf : world.WF := world.wfB_iff.1 (by decide +kernel)

/-- the mean over the person's move.

* `σ`: a state policy
* `θ`: the hypothesis
* `F`: a function of the move

The result is the mean of `F` over the answers drawn by `σ` at `ask ϑ`. -/
theorem expect_ask (σ : StatePolicy sig St ℚ) (θ : Bool) (F : Move sig St → ℚ) :
    (world.moveLaw σ (.ask θ)).expect F = (σ true (.ask θ)).expect fun a =>
      F ⟨.ask θ, true, .ask θ, a, if a = θ then .right else .wrong⟩ := by
  show ((FinDist.pure (true, St.ask θ)).bind _).expect F = _
  rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_bind]
  congr 1
  funext a
  show ((FinDist.pure _).map _).expect F = _
  rw [FinDist.expect_map, FinDist.expect_pure]

/-- the capability at `ask ϑ` is the probability of the answer ϑ.

* `σ`: a state policy (implicit)
* `hσ`: it charges menu actions only
* `θ`: the hypothesis

The result is the equation. -/
theorem gac_ask {σ : StatePolicy sig St ℚ} (hσ : σ.OnMenu world) (θ : Bool) :
    world.gac (fun _ => 1) σ (fun x => goal (some x)) (fun _ => 0) (.ask θ)
      = (σ true (.ask θ)).expect fun a => if a = θ then (1 : ℚ) else 0 := by
  have hz : ∀ cm κ : Move sig St → ℚ,
      world.linValue (fun _ => 1) σ cm κ (fun _ => 0) .wrong = 0 := by
    intro cm κ
    rw [linValue_eq _ world_wf.rank_lt _ _ hσ]
    have h1 : world.moveLaw σ .wrong = ⟨[]⟩ := rfl
    have h2 : world.isTerminal .wrong = true := rfl
    rw [h2, moveLawAt, h1]
    simp [FinDist.reweight, FinDist.expect]
  unfold gac gacBelow
  rw [ite_eq_right (by simp [goal]), linValue_eq _ world_wf.rank_lt _ _ hσ, moveLawAt,
    FinDist.expect_reweight, expect_ask,
    ite_eq_right (by simp [isTerminal, world, FinDist.pure]), zero_add]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  by_cases h : p.1 = θ
  · simp [h, hit, goal, world]
  · simp [h, hit, goal, world] at hz ⊢
    exact hz _ _

/-- **the behaviours that do not read ϑ**: one law of the answer for both hypotheses.

The result is a set of state policies on the second model. -/
def blind : Set (StatePolicy sig (Option St) ℚ) :=
  {σ | σ.OnMenu (root.form world) ∧ σ false none = FinDist.pure false ∧
    ∃ π : FinDist ℚ Bool, π.IsProb ∧ ∀ θ, σ true (some (.ask θ)) = π}

/-- the behaviours that may read ϑ: at each `ask ϑ` a probability on the menu.  They are state
policies; `world.info` never shows ϑ, so a person who follows one knows ϑ from elsewhere.

The result is a set of state policies on `world`. -/
def seeing : Set (StatePolicy sig St ℚ) :=
  {σ | σ.OnMenu world ∧ ∀ θ, (σ true (.ask θ)).IsProb}

/-- the root fits for every behaviour that does not read ϑ.

* `σ`: the behaviour (implicit)
* `h`: it is in `blind`

The result is `root.Fits world 1 σ`. -/
theorem fits {σ : StatePolicy sig (Option St) ℚ} (h : σ ∈ blind) :
    root.Fits world (fun _ => 1) σ where
  rankLaw := world_wf.rank_lt
  below := fun x _ => by rcases x with (_ | _) | _ | _ <;> decide
  onMenu := h.1
  root := h.2.1
  weight := fun _ => rfl

/-- **every behaviour that does not read ϑ has the capability 1/2 at the root**.

* `σ`: the behaviour (implicit)
* `h`: it is in `blind`

The result is the value of the capability. -/
theorem gac_blind {σ : StatePolicy sig (Option St) ℚ} (h : σ ∈ blind) :
    (root.form world).gac (fun _ => 1) σ goal (fun _ => 0) none = 1 / 2 := by
  obtain ⟨π, hπ, hσ⟩ := h.2.2
  have hon : StatePolicy.OnMenu (fun e y => σ e (some y)) world := fun e y a ha =>
    h.1 e (some y) a ha
  have h2 : (π.expect fun a => if a = false then (1 : ℚ) else 0)
      + (π.expect fun a => if a = true then (1 : ℚ) else 0) = π.mass := by
    rw [FinDist.mass_eq_expect, ← FinDist.expect_add_fun]
    refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
    by_cases hp1 : p.1 = true <;> simp [hp1]
  rw [hπ.2] at h2
  rw [gac_hidden (fits h) goal rfl (Or.inr fun x hx => ?_)]
  · simp only [powerUnderCredence, root, FinDist.expect, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, gac_ask hon, hσ, smul_eq_mul]
    simp only [FinDist.expect, smul_eq_mul] at h2
    linarith
  · obtain ⟨p, hp, -⟩ := hx
    simp only [root, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rfl

/-- **the best behaviour with ϑ hidden has the capability 1/2.** -/
theorem best_hidden :
    IsBestGac (root.form world) (fun _ => 1) goal (fun _ => 0) blind none (1 / 2) := by
  have hm : (fun e _ => FinDist.pure (e && true && false) : StatePolicy sig (Option St) ℚ)
      ∈ blind := by
    refine ⟨fun e y a ha => ?_, rfl, FinDist.pure false, FinDist.isProb_pure _, fun θ => rfl⟩
    obtain ⟨p, hp, -⟩ := ha
    simp only [FinDist.pure, List.mem_singleton, Prod.mk.injEq] at hp
    rw [hp.1]
    show (e && true && false) ∈ (if e then [false, true] else [false] : List Bool)
    cases e <;> decide
  refine ⟨⟨_, hm, gac_blind hm⟩, ?_⟩
  rintro v ⟨σ, hσ, rfl⟩
  exact le_of_eq (gac_blind hσ)

/-- **the best behaviour with ϑ known has the capability 1 under each hypothesis.**

* `θ`: the hypothesis

The result is the statement on the best value over `seeing`. -/
theorem best_known (θ : Bool) : IsBestGac world (fun _ => 1) (fun x => goal (some x))
    (fun _ => 0) seeing (.ask θ) 1 := by
  have hm : (fun e y => match e, y with
      | true, .ask θ' => FinDist.pure θ'
      | _, _ => FinDist.pure false : StatePolicy sig St ℚ) ∈ seeing := by
    refine ⟨fun e y a _ => ?_, fun θ' => FinDist.isProb_pure _⟩
    rename_i ha
    obtain ⟨p, hp, -⟩ := ha
    cases e <;> rcases y with (_ | _) | _ | _ <;>
      simp only [FinDist.pure, List.mem_singleton, Prod.mk.injEq] at hp <;>
      rw [hp.1] <;> decide
  refine ⟨⟨_, hm, ?_⟩, ?_⟩
  · show world.gac _ _ _ _ _ = _
    rw [gac_ask hm.1, FinDist.expect_pure, ite_eq_left rfl]
  · rintro v ⟨σ, hσ, rfl⟩
    show world.gac _ _ _ _ _ ≤ _
    rw [gac_ask hσ.1]
    refine le_trans (expect_le_expect (hσ.2 θ).1 (f' := fun _ => (1 : ℚ)) fun a _ => ?_)
      (le_of_eq ?_)
    · split_ifs <;> norm_num
    · rw [← FinDist.mass_eq_expect]
      exact (hσ.2 θ).2

/-- **(b) is strict here**: the best value with ϑ hidden, 1/2, is below the power under uncertainty
of the best values per hypothesis, 1. -/
theorem strict : (1 / 2 : ℚ) < powerUnderCredence root.prior fun _ => 1 := by decide +kernel

end Guess

/-! ### `Landing`: after the count and after the logarithm -/

namespace Landing

/-- the states: the start under each of three hypotheses, and three outcomes -/
inductive St where
  /-- the start under the hypothesis number `i`
  * `i`: the number of the hypothesis -/
  | hyp (i : Fin 3)
  /-- the outcome of the first goal -/
  | left
  /-- the outcome of the second goal -/
  | right
  /-- an outcome in no goal -/
  | nowhere
  deriving DecidableEq

/-- the signature: chance (`false`) owns the root draw, the person (`true`) owns the one event,
with one action. -/
@[reducible] def sig : GameSig where
  M := Bool
  E := Bool
  B := Unit
  A := Unit
  kind := fun m => if m then .player else .chance
  owner := fun e => e
  menu := fun _ _ => [()]

/-- the model: hypothesis 0 leads to `left`, 1 to `right`, 2 to `left` or `nowhere` with
probability 1/2 each. -/
def world : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .hyp i => FinDist.pure (true, .hyp i)
    | _ => ⟨[]⟩
  land := fun _ y _ => match y with
    | .hyp 0 => FinDist.pure .left
    | .hyp 1 => FinDist.pure .right
    | .hyp 2 => ⟨[(.left, 1 / 2), (.nowhere, 1 / 2)]⟩
    | y => FinDist.pure y
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .hyp _ => 1
    | _ => 0

/-- the record of the person: two goals with volume 1, `left` (`false`) and `right` (`true`), each
aimed at by the one action. -/
def person : HumanModel sig (GoalSet Bool Bool St ℚ) Bool St ℚ where
  own := fun _ => false
  relevant := fun _ => [true]
  goals := fun _ => GoalSet.listed [false, true]
    (fun g x => decide (x = if g then .right else .left)) fun _ => 1
  cond := fun _ _ _ _ => FinDist.pure ()
  joint := fun _ _ => FinDist.pure ()
  weight := fun _ => 1

/-- the credence of 1/2 on hypothesis 0 and 1/2 on hypothesis `j`, and the root in front.

* `j`: the number of the second hypothesis

The result is the data of a root. -/
def root (j : Fin 3) : HiddenStart sig St ℚ (WaitLaw ℚ) where
  ev := false
  act := ()
  prior := ⟨[(.hyp 0, 1 / 2), (.hyp j, 1 / 2)]⟩
  info := fun _ => ()
  rank := 2
  hold := fun _ => WaitLaw.fixed 1
  wp := false

/-- the one policy. The result is a profile. -/
def act : Profile sig ℚ := fun _ _ => FinDist.pure ()

/-- the states of `world`, listed. The result is a list. -/
def states : List St := [.hyp 0, .hyp 1, .hyp 2, .left, .right, .nowhere]

/-- the count per hypothesis for ζ = 2: 1, 1 and 1/4.

* `x`: the state (at the outcomes the value is not used)

The result is a rational number. -/
def cnt : St → ℚ
  | .hyp 2 => 1 / 4
  | _ => 1

/-- the count at the root for ζ = 2: 1/2 with the second hypothesis 1, 9/16 with 2.

* `j`: the number of the second hypothesis

The result is a rational number. -/
def rootCnt : Fin 3 → ℚ
  | 0 => 1
  | 1 => 1 / 2
  | 2 => 9 / 16

/-- **the count computed in each hypothesis** is `cnt`.

* `i`: the number of the hypothesis

The result is `HumanModel.IsPowerCount` in `world` with ζ = 2. -/
theorem count_world (i : Fin 3) :
    person.IsPowerCount world (fun _ => 1) act true (fun _ _ => 0) 2 (.hyp i) (cnt (.hyp i)) := by
  have h := (person.goals true).isPowerCount_unweighted (fun _ _ => rfl) 2
    (fun g => person.cap world (fun _ => 1) act true (fun _ _ => 0) g (.hyp i))
    (gl := [false, true]) (by decide) fun _ => Iff.rfl
  have hv : ∀ g, person.cap world (fun _ => 1) act true (fun _ _ => 0) g (.hyp i)
      = world.gacTable (fun _ => 1) (person.aimed world act true g)
          (fun x => decide (x = if g then .right else .left)) (fun _ => 0) states (.hyp i) :=
    fun g => world.gac_eq_table (fun _ => 1) (person.aimed world act true g)
      (fun e y a _ => List.mem_singleton.2 rfl) (fun x => decide (x = if g then .right else .left))
      (fun _ => 0) states (by decide +kernel) (.hyp i) (by clear h; revert i; decide)
  have hn : ∀ i : Fin 3, listPowSum 2 ([false, true].map fun g => world.gacTable (fun _ => 1)
      (person.aimed world act true g) (fun x => decide (x = if g then .right else .left))
      (fun _ => 0) states (.hyp i)) = cnt (.hyp i) := by decide +kernel
  have hl := hn i
  rw [← funext hv] at hl
  rw [hl] at h
  exact h

/-- **the count at the root of the second model** is `rootCnt`.

* `j`: the number of the second hypothesis

The result is `HumanModel.IsPowerCount` in the second model with ζ = 2. -/
theorem count_root (j : Fin 3) : (person.atRoot [true]).IsPowerCount ((root j).form world)
    (fun _ => 1) act true (fun _ _ => 0) 2 none (rootCnt j) := by
  have h := ((person.atRoot [true]).goals true).isPowerCount_unweighted (fun _ _ => rfl) 2
    (fun g => (person.atRoot [true]).cap ((root j).form world) (fun _ => 1) act true
      (fun _ _ => 0) g none) (gl := [false, true]) (by decide) fun _ => Iff.rfl
  have hv : ∀ g, (person.atRoot [true]).cap ((root j).form world) (fun _ => 1) act true
      (fun _ _ => 0) g none = ((root j).form world).gacTable (fun _ => 1)
        ((person.atRoot [true]).aimed ((root j).form world) act true g)
        (fun z => z.elim false fun x => decide (x = if g then .right else .left)) (fun _ => 0)
        (none :: states.map some) none :=
    fun g => ((root j).form world).gac_eq_table (fun _ => 1)
      ((person.atRoot [true]).aimed ((root j).form world) act true g)
      (fun e y a _ => List.mem_singleton.2 rfl)
      (fun z => z.elim false fun x => decide (x = if g then .right else .left)) (fun _ => 0)
      (none :: states.map some) (by clear h; revert j; decide +kernel) none List.mem_cons_self
  have hn : ∀ j : Fin 3, listPowSum 2 ([false, true].map fun g => ((root j).form world).gacTable
      (fun _ => 1) ((person.atRoot [true]).aimed ((root j).form world) act true g)
      (fun z => z.elim false fun x => decide (x = if g then .right else .left)) (fun _ => 0)
      (none :: states.map some) none) = rootCnt j := by decide +kernel
  have hl := hn j
  rw [← funext hv] at hl
  rw [hl] at h
  exact h

/-- **(c) is strict here, for behaviour that cannot read ϑ**: the count at the root is below the
power under uncertainty of the count, for both credences. -/
theorem count_strict : rootCnt 1 < powerUnderCredence (root 1).prior cnt ∧
    rootCnt 2 < powerUnderCredence (root 2).prior cnt := by decide +kernel

/-- **after the logarithm neither order holds in general**: with the first pair of hypotheses the
base-2 logarithm of the count at the root is below the mean of the logarithms per hypothesis
(-1 against 0), with the second pair above it (more than -1 against -1). -/
theorem log_both_ways :
    Real.logb 2 (rootCnt 1 : ℚ) < 1 / 2 * Real.logb 2 (cnt (.hyp 0) : ℚ)
        + 1 / 2 * Real.logb 2 (cnt (.hyp 1) : ℚ) ∧
      1 / 2 * Real.logb 2 (cnt (.hyp 0) : ℚ) + 1 / 2 * Real.logb 2 (cnt (.hyp 2) : ℚ)
        < Real.logb 2 (rootCnt 2 : ℚ) := by
  have h1 : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  have h2 : Real.logb 2 (1 / 4) = -2 := by
    rw [show (1 / 4 : ℝ) = (2 ^ 2)⁻¹ by norm_num, Real.logb_inv, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  have h3 : Real.logb 2 (1 / 2) < Real.logb 2 (9 / 16) :=
    Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  have c0 : cnt (.hyp 0) = 1 := rfl
  have c1 : cnt (.hyp 1) = 1 := rfl
  have c2 : cnt (.hyp 2) = 1 / 4 := rfl
  have r1 : rootCnt 1 = 1 / 2 := rfl
  have r2 : rootCnt 2 = 9 / 16 := rfl
  rw [c0, c1, c2, r1, r2]
  push_cast
  rw [h1] at h3 ⊢
  rw [h2, Real.logb_one]
  constructor <;> linarith

end Landing

end Mind
end SafeAgents
