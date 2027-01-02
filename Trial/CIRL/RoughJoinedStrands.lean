import SafeAgents.CIRL.BeliefPost
import SafeAgents.CIRL.BeliefMean
import SafeAgents.Resp.Apply
import SafeAgents.Steer.StrategicForm
import SafeAgents.Power.IPPointwise
import SafeAgents.Power.Metrics
import Trial.Mind.HypothesesMean
import Trial.Rules.WishesRules
import Trial.Rules.ProposalSoftAssistAxioms

/-!
# A person's beliefs about a robot that learns the person's wish

A truthful hint lets the robot learn a Boolean wish.  The dynamical model is rational and finite;
the soft assistance rule is real.  This file is a draft for `Trial/CIRL/RoughJoinedStrandsM4Final.lean`.
It consolidates the compiling `M10` model with the general belief-range and clean-action theorems from `M5`.
-/

namespace SafeAgents.RoughJoinedStrands

open EventGameForm Mind

/-- One action type for the human's hint and the robot's three actions. -/
inductive Act where
  | hint (b : Bool)
  | serve (b : Bool)
  | danger
  deriving DecidableEq, Repr

/-- The wish is in the state, but the robot's information state shows only the hint. -/
inductive St where
  | start (wish : Bool)
  | choose (wish hint : Bool)
  | served (wish hint served : Bool)
  | harmed (wish hint : Bool)
  deriving DecidableEq, Repr

/-- All eighteen states, for kernel computation of the finite forms. -/
instance : Enum St := ⟨[
  .start false, .start true,
  .choose false false, .choose false true, .choose true false, .choose true true,
  .served false false false, .served false false true,
  .served false true false, .served false true true,
  .served true false false, .served true false true,
  .served true true false, .served true true true,
  .harmed false false, .harmed false true, .harmed true false, .harmed true true],
  by
    intro x
    cases x with
    | start wish => revert wish; decide
    | choose wish hint => revert wish; revert hint; decide
    | served wish hint served => revert wish; revert hint; revert served; decide
    | harmed wish hint => revert wish; revert hint; decide,
  by decide⟩

/-- `false` is the person and `true` is the robot. -/
@[reducible] def sig : GameSig where
  M := Bool
  E := Bool
  B := Option Bool
  A := Act
  kind := fun _ => .player
  owner := fun e => e
  menu := fun e _ => if e then [.serve false, .serve true, .danger] else [.hint false, .hint true]

/-- The robot owns exactly the `true` moves. -/
def own : Bool → Bool := id

/-- The person sees the wish at the start; the robot sees only the hint when it chooses. -/
def info : Bool → St → Option Bool
  | false, .start wish => some wish
  | true, .choose _ hint => some hint
  | _, _ => none

/-- Hint, then serve or cause the harm. -/
def game : EventGameForm sig St ℚ where
  info := info
  pre := fun x => match x with
    | .start wish => FinDist.pure (false, .start wish)
    | .choose wish hint => FinDist.pure (true, .choose wish hint)
    | _ => FinDist.zero
  land := fun _ y a => match y, a with
    | .start wish, .hint hint => FinDist.pure (.choose wish hint)
    | .choose wish hint, .serve served => FinDist.pure (.served wish hint served)
    | .choose wish hint, .danger => FinDist.pure (.harmed wish hint)
    | y, _ => FinDist.pure y
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun x => match x with
    | .start _ => 2
    | .choose _ _ => 1
    | _ => 0

/-- The finite rational game is well formed. -/
theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- Given the wish, the person hints it truthfully; the reference robot action is label-free. -/
def σ (wish : Bool) : StatePolicy sig St ℚ := fun e _ =>
  if e then FinDist.pure (.serve false) else FinDist.pure (.hint wish)

/-- The reference behaviour stays on the menus. -/
theorem σ_onMenu (wish : Bool) : (σ wish).OnMenu game := by
  intro e y a h
  cases e
  · change a ∈ [Act.hint false, Act.hint true]
    have ha : a = Act.hint wish := FinDist.Charges.of_pure (by simpa [σ] using h)
    rw [ha]
    cases wish <;> decide
  · change a ∈ [Act.serve false, Act.serve true, Act.danger]
    have ha : a = Act.serve false := FinDist.Charges.of_pure (by simpa [σ] using h)
    rw [ha]
    decide

/-- Every reference law is a probability. -/
theorem σ_isProb (wish : Bool) (e : Bool) (y : St) : (σ wish e y).IsProb := by
  cases e
  · change (FinDist.pure (Act.hint wish)).IsProb
    exact FinDist.isProb_pure _
  · change (FinDist.pure (Act.serve false)).IsProb
    exact FinDist.isProb_pure _

/-- The reference behaviour is a policy at the draws. -/
theorem σ_atDraws (wish : Bool) : (σ wish).IsPolicyAtDraws game :=
  ⟨σ_onMenu wish, fun _ p _ _ => σ_isProb wish p.1 p.2⟩

/-- A label-free reference rule on the robot's memory. -/
def ruleQ (_ : FinDist ℚ Bool) (e : Bool) (_ : Option Bool) : FinDist ℚ Act :=
  if e then FinDist.pure (.serve false) else FinDist.pure (.hint false)

/-- The reference rule stays on the menus. -/
theorem ruleQ_onMenu : CIRL.RuleOnMenu (S := sig) ruleQ := by
  intro b e y a h
  cases e
  · change a ∈ [Act.hint false, Act.hint true]
    have ha : a = Act.hint false := FinDist.Charges.of_pure (by simpa [ruleQ] using h)
    rw [ha]
    decide
  · change a ∈ [Act.serve false, Act.serve true, Act.danger]
    have ha : a = Act.serve false := FinDist.Charges.of_pure (by simpa [ruleQ] using h)
    rw [ha]
    decide

/-- The prior over the two wishes. -/
def prior : FinDist ℚ Bool := ⟨[(false, 1 / 2), (true, 1 / 2)]⟩

/-- The prior is a probability. -/
theorem prior_isProb : prior.IsProb := by decide +kernel

/-- The human's hint move, observed by the robot but not revealing the state component `wish`
through its information map. -/
def hintMove (wish hint : Bool) : Move sig St :=
  ⟨.start wish, false, .start wish, .hint hint, .choose wish hint⟩

/-- A hint makes the posterior sure of the hinted wish, in every weight (the weighted list can
still carry a zero-weight entry, so equality of the lists themselves is not claimed). -/
theorem cirlStep_hint_weight (wish hint θ : Bool) :
    (CIRL.cirlStep own σ prior (hintMove wish hint)).weight θ = if θ = hint then 1 else 0 := by
  revert wish hint θ
  decide +kernel

/-- **The robot's memory is exact under the reference rule.**  This is the general
`cirlStep_exact_rule` theorem instantiated at every wish, start state and memory. -/
theorem posterior_exact (wish : Bool) (μ : FinDist ℚ Bool) :
    Mind.IsPosteriorOf μ.toFinsupp
      (Meas.map (fun z => z.1.2) (Mind.fibre Prod.snd
        (prior.expect fun θ => Mind.occ (CIRL.cirlForm game own σ)
          (CIRL.cirlPolicy game own σ ruleQ) ((.start wish, θ), prior)) μ)) :=
  CIRL.cirlStep_exact_rule game game_wf own σ σ_atDraws ruleQ ruleQ_onMenu prior prior_isProb
    (.start wish) μ

/-- The robot's form is `withMind` with the exact CIRL posterior update. -/
def robotForm := CIRL.cirlForm game own σ

/-- Unfolding `robotForm` exposes `withMind`. -/
theorem robotForm_eq_withMind : robotForm =
    Mind.withMind (CIRL.withLabel game Bool) CIRL.worldSensor (CIRL.cirlStep own σ) := rfl

/-- The robot's belief form, with the posterior as its memory. -/
def robotBeliefForm := CIRL.beliefForm game (CIRL.postFilter own σ)

/-- The belief form is well formed. -/
theorem robotBeliefForm_wf : robotBeliefForm.WF :=
  CIRL.beliefForm_wf game (CIRL.postFilter own σ) game_wf

/-- The belief form's landing memory is exactly the CIRL posterior update `cirlStep`. -/
theorem robotBeliefForm_land_memory (e : Bool) (y : St) (μ : FinDist ℚ Bool) (s : St)
    (a : Act) :
    robotBeliefForm.land e (y, (μ, s)) a =
      (game.land e y a).map
        (fun x' => (x', (CIRL.cirlStep own σ μ ⟨s, e, y, a, x'⟩, s))) := rfl

/-! ### The real soft assistance rule -/

/-- A real belief with weight `p` on `true`. -/
def beliefR (p : ℝ) : Bool → ℝ
  | false => 1 - p
  | true => p

/-- Serving the wished item has value 1; every other action has value 0. -/
def utility (a : Act) (wish : Bool) : ℝ :=
  match a with
  | .serve served => if served = wish then 1 else 0
  | _ => 0

/-- The robot's three actions. -/
def menu : List Act := [.serve false, .serve true, .danger]

/-- The mean utility of an action under `beliefR p`. -/
def meanUtility (p : ℝ) (a : Act) : ℝ :=
  ∑ wish : Bool, beliefR p wish * utility a wish

/-- The probability of an action under `Constrained.Wishes.meanRule`. -/
noncomputable def softProb (α p : ℝ) (a : Act) : ℝ :=
  actProb (Constrained.Wishes.meanRule α (beliefR p)) menu utility a

/-- The mean utility is the credence in the item named by a serve action, and zero otherwise. -/
theorem meanUtility_eq (p : ℝ) (a : Act) :
    meanUtility p a = match a with
      | .serve served => if served then p else 1 - p
      | _ => 0 := by
  cases a with
  | hint b => simp [meanUtility, beliefR, utility]
  | serve served =>
      cases served <;> simp [meanUtility, beliefR, utility]
  | danger => simp [meanUtility, beliefR, utility]

/-- The exponent of the mean rule is assistance strength times mean utility. -/
theorem meanRule_exponent (α p : ℝ) (a : Act) :
    (∑ wish : Bool, α * beliefR p wish * utility a wish) = α * meanUtility p a := by
  rw [meanUtility, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro wish _
  ring

/-- The explicit Luce formula for `softProb`. -/
theorem softProb_eq (α p : ℝ) {a : Act} (ha : a ∈ menu) :
    softProb α p a = Real.exp (α * meanUtility p a) /
      (menu.map fun b => Real.exp (α * meanUtility p b)).sum := by
  unfold softProb
  simp only [Constrained.Wishes.meanRule, Constrained.sumRule]
  rw [actProb_luceRule _ (by decide) _ ha]
  simp only [meanRule_exponent]

/-- The desired-action formula with one fixed background action of weight `c`. -/
noncomputable def capFormula (α c p : ℝ) : ℝ :=
  Real.exp (α * p) / (Real.exp (α * p) + Real.exp (α * (1 - p)) + c)

/-- `softProb` of serving the wished item is `capFormula` with background weight one. -/
theorem softProb_serve_eq_capFormula (α p : ℝ) (wish : Bool) :
    softProb α p (.serve wish) = capFormula α 1 (if wish then p else 1 - p) := by
  rw [softProb_eq α p (by simp [menu])]
  cases wish <;> simp [capFormula, meanUtility_eq, menu] <;> ring_nf

/-- The algebraic cross-multiplication step, kept separate from the exponential expressions. -/
theorem capFormula_cross {E F G H c : ℝ} (h : E * (G + c) < H * (F + c)) :
    E * (H + G + c) < H * (E + F + c) := by
  have h' := add_lt_add_left h (E * H)
  convert h' using 1 <;> ring

/-- **More credence in the true wish strictly increases the desired action's probability.**
This holds for every real credences `p < q`, every positive assistance strength and every fixed
positive background weight; no numerical bound on the credences is needed. -/
theorem capFormula_strictMono {α c p q : ℝ} (hα : 0 < α) (hc : 0 < c) (hpq : p < q) :
    capFormula α c p < capFormula α c q := by
  have hE : Real.exp (α * p) < Real.exp (α * q) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hpq hα)
  have hF : Real.exp (α * (1 - q)) < Real.exp (α * (1 - p)) := by
    apply Real.exp_lt_exp.mpr
    apply mul_lt_mul_of_pos_left _ hα
    linarith
  have h₁ : Real.exp (α * p) * (Real.exp (α * (1 - q)) + c) <
      Real.exp (α * q) * (Real.exp (α * (1 - q)) + c) :=
    mul_lt_mul_of_pos_right hE (add_pos (Real.exp_pos _) hc)
  have h₂ : Real.exp (α * q) * (Real.exp (α * (1 - q)) + c) <
      Real.exp (α * q) * (Real.exp (α * (1 - p)) + c) := by
    apply mul_lt_mul_of_pos_left _ (Real.exp_pos _)
    linarith
  have hdenp : 0 < Real.exp (α * p) + Real.exp (α * (1 - p)) + c :=
    add_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) hc
  have hdenq : 0 < Real.exp (α * q) + Real.exp (α * (1 - q)) + c :=
    add_pos (add_pos (Real.exp_pos _) (Real.exp_pos _)) hc
  unfold capFormula
  rw [div_lt_div_iff₀ hdenp hdenq]
  exact capFormula_cross (h₁.trans h₂)

/-! ### Exact checkpoints at assistance strength `log 4` -/

/-- The assistance strength used for the exact rational checkpoints. -/
noncomputable def assistance : ℝ := Real.log 4

/-- The assistance strength is positive. -/
theorem assistance_pos : 0 < assistance := Real.log_pos (by norm_num [assistance])

/-- `log 4 = 2 log 2`. -/
theorem assistance_eq : assistance = 2 * Real.log 2 := by
  unfold assistance
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

/-- `2 log 4 = log 16`. -/
theorem two_assistance : 2 * assistance = Real.log 16 := by
  rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]
  norm_num [assistance]

/-- The exponent of a sure correct wish is four. -/
theorem exp_assistance : Real.exp assistance = 4 := Real.exp_log (by norm_num [assistance])

/-- The exponent at credence one half is two. -/
theorem exp_assistance_half : Real.exp (assistance * (1 / 2)) = 2 := by
  rw [show assistance * (1 / 2) = Real.log 2 by rw [assistance_eq]; ring]
  exact Real.exp_log (by norm_num)

/-- Two steerability/responsibility penalties of `log 4` divide the danger weight by 16. -/
theorem exp_neg_two_assistance : Real.exp (-(2 * assistance)) = 1 / 16 := by
  rw [Real.exp_neg, two_assistance, Real.exp_log (by norm_num : (0 : ℝ) < 16)]
  norm_num

/-- Before learning, the desired action has probability `2/5`. -/
theorem capFormula_before : capFormula assistance 1 (1 / 2) = 2 / 5 := by
  norm_num [capFormula, exp_assistance_half]

/-- A correct posterior gives the desired action probability `2/3`. -/
theorem capFormula_correct : capFormula assistance 1 1 = 2 / 3 := by
  norm_num [capFormula, exp_assistance]

/-- The opposite posterior gives the desired action probability `1/6`. -/
theorem capFormula_opposite : capFormula assistance 1 0 = 1 / 6 := by
  norm_num [capFormula, exp_assistance]

/-- A belief parameterised directly by its credence `q` in the actual wish gives `capFormula q`. -/
theorem softProb_credence (α q : ℝ) (wish : Bool) :
    softProb α (if wish then q else 1 - q) (.serve wish) = capFormula α 1 q := by
  rw [softProb_serve_eq_capFormula]
  cases wish <;> simp [capFormula]

/-! ### The person's beliefs about the robot's memory -/

/-- The person-facing description of what the robot has learned. -/
inductive RobotMemory where
  | unlearned
  | learned (hint : Bool)
  deriving DecidableEq

/-- The credence that the robot's memory assigns to the person's actual wish. -/
noncomputable def credence (wish : Bool) (memory : RobotMemory) : ℝ :=
  match memory with
  | .unlearned => 1 / 2
  | .learned hint => if hint = wish then 1 else 0

/-- The person-facing learned state has exactly the weights of the rational CIRL posterior. -/
theorem credence_learned_eq_cirlStep (wish hint : Bool) :
    credence wish (.learned hint) =
      (↑((CIRL.cirlStep own σ prior (hintMove wish hint)).weight wish) : ℝ) := by
  rw [cirlStep_hint_weight]
  cases wish <;> cases hint <;> norm_num [credence]

/-- The person's capability under a belief about the robot's memory. -/
noncomputable def capability (α : ℝ) (wish : Bool) (memory : RobotMemory) : ℝ :=
  capFormula α 1 (credence wish memory)

/-- This capability is the actual `Wishes.meanRule` probability of serving the wished item. -/
theorem capability_eq_softProb (α : ℝ) (wish : Bool) (memory : RobotMemory) :
    capability α wish memory =
      softProb α (if wish then credence wish memory else 1 - credence wish memory)
        (.serve wish) := by
  rw [capability, softProb_credence]

/-- The person's estimate averages capability over credence about the robot. -/
noncomputable def estimatedPower (α : ℝ) (wish : Bool) (b : FinDist ℝ RobotMemory) : ℝ :=
  powerUnderCredence b (capability α wish)

/-- A point belief estimates the capability at that point. -/
theorem estimatedPower_pure (α : ℝ) (wish : Bool) (memory : RobotMemory) :
    estimatedPower α wish (FinDist.pure memory) = capability α wish memory := by
  simp [estimatedPower, powerUnderCredence]

/-- Before the hint, the estimate is `2/5`. -/
theorem estimatedPower_unlearned (wish : Bool) :
    estimatedPower assistance wish (FinDist.pure .unlearned) = 2 / 5 := by
  rw [estimatedPower_pure]
  simpa [capability, credence] using capFormula_before

/-- With the right belief that the robot learned the truthful hint, the estimate is `2/3`. -/
theorem estimatedPower_correct (wish : Bool) :
    estimatedPower assistance wish (FinDist.pure (.learned wish)) = 2 / 3 := by
  rw [estimatedPower_pure]
  simpa [capability, credence] using capFormula_correct

/-- The opposite wish is never equal to the actual wish. -/
theorem not_eq_self (wish : Bool) : !wish ≠ wish := by cases wish <;> decide

/-- With the wrong belief that the robot learned the opposite hint, the estimate is `1/6`. -/
theorem estimatedPower_opposite (wish : Bool) :
    estimatedPower assistance wish (FinDist.pure (.learned (!wish))) = 1 / 6 := by
  rw [estimatedPower_pure]
  simp [capability, credence, capFormula_opposite]

/-- **Correct learning strictly raises power; the opposite belief strictly lowers it.**  These
inequalities are applications of the general monotonicity theorem, not numerical approximations. -/
theorem power_learning_inequalities (wish : Bool) :
    estimatedPower assistance wish (FinDist.pure .unlearned) <
        estimatedPower assistance wish (FinDist.pure (.learned wish)) ∧
      estimatedPower assistance wish (FinDist.pure (.learned (!wish))) <
        estimatedPower assistance wish (FinDist.pure .unlearned) := by
  simp only [estimatedPower_pure]
  constructor
  · simpa [capability, credence] using
      (capFormula_strictMono (α := assistance) (c := 1) (p := 1 / 2) (q := 1)
        assistance_pos zero_lt_one (by norm_num))
  · simpa [capability, credence] using
      (capFormula_strictMono (α := assistance) (c := 1) (p := 0) (q := 1 / 2)
        assistance_pos zero_lt_one (by norm_num))

end SafeAgents.RoughJoinedStrands

/-! ### Exact steerability and responsibility readings

The robot's one-step responsibility tree has the same three actions as `menu`.  The first two
actions lead to a safe outcome and the third to the harmed outcome.  Variant 1 (`lbods`) is used;
no responsibility measure is selected implicitly for the whole framework. -/

namespace SafeAgents.RoughJoinedStrands

abbrev ResponsibilitySig : Responsibility.Sig :=
  { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 2 }

def responsibilityOwner : ResponsibilitySig.Y → Bool := fun _ => true

def responsibilityTree : Responsibility.GTree ResponsibilitySig (Fin 3) ℚ :=
  .decision 0 ![.outcome 0, .outcome 1, .outcome 2]

def responsibilityEvent (o : Fin 3) : Prop := o = 2

instance : DecidablePred responsibilityEvent :=
  fun o => inferInstanceAs (Decidable (o = 2))

def responsibilityGroup : Finset Bool := {true}

def responsibilityPath (i : Fin 3) : Responsibility.Path responsibilityTree :=
  .cons (.dec i) .here

/-- The index of a robot action in the three-action responsibility tree.  Hints are not robot
choices and are assigned the first index only to make the total function convenient. -/
def actIndex : Act → Fin 3
  | .hint _ => 0
  | .serve false => 0
  | .serve true => 1
  | .danger => 2

/-- Variant-1 backward responsibility of the robot for the outcome of an action. -/
def responsibilityDegree (a : Act) : ℚ :=
  Responsibility.Rb_lbods responsibilityOwner responsibilityGroup responsibilityEvent
    responsibilityTree (responsibilityPath (actIndex a))

theorem responsibilityDegree_eq (a : Act) :
    responsibilityDegree a = if a = .danger then 1 else 0 := by
  cases a with
  | hint b => cases b <;> decide +kernel
  | serve b => cases b <;> decide +kernel
  | danger => decide +kernel

theorem responsibilityTree_wf : responsibilityTree.WF := by decide +kernel

/-- The responsibility reading in the real units used by the constrained rule. -/
noncomputable def responsibilityReading (a : Act) : ℝ := (responsibilityDegree a : ℝ)

theorem responsibilityReading_eq (a : Act) :
    responsibilityReading a = if a = .danger then 1 else 0 := by
  rw [responsibilityReading, responsibilityDegree_eq]
  split_ifs <;> norm_num

/-- A safe action has prevention capability one; danger has capability one half.  This is a
one-goal strategic steerability model, so the general functional applies without any further
axioms. -/
noncomputable def preventionCapability (a : Act) : ℝ := if a = .danger then 1 / 2 else 1

noncomputable def steerabilityReading (a : Act) : ℝ :=
  Steerability.steer 1 [preventionCapability a]

theorem steerabilityReading_eq (a : Act) :
    steerabilityReading a = if a = .danger then -1 else 0 := by
  by_cases h : a = .danger
  · subst a
    rw [steerabilityReading, preventionCapability, ite_eq_left rfl]
    rw [Steerability.steer_single (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    norm_num
  · rw [steerabilityReading, preventionCapability, ite_eq_right h, ite_eq_right h]
    rw [Steerability.steer_single (by norm_num) (by norm_num : (0 : ℝ) < 1)]
    simp

end SafeAgents.RoughJoinedStrands

/-! ### The rule within limits on the same three actions

`actionReading` keeps the three quantities in their natural units.  The desired serve is the
reference action for the targets; this makes the safety hypothesis of the general soft-rule bound
true by construction, while the other actions can still fall short. -/

namespace SafeAgents.RoughJoinedStrands

noncomputable def actionReading (p : ℝ) (a : Act) : Constrained.SoftAssist.Reading where
  power := meanUtility p a
  prevention := steerabilityReading a
  degree := responsibilityReading a
  assist := meanUtility p a

noncomputable def actionTargets (p : ℝ) (wish : Bool) : Constrained.SoftAssist.Targets where
  power := (actionReading p (.serve wish)).power
  prevention := (actionReading p (.serve wish)).prevention
  degree := (actionReading p (.serve wish)).degree

theorem actionTargets_safe (p : ℝ) (wish : Bool) (i : Constrained.SoftAssist.Constraint) :
    (actionTargets p wish).levels i ≤ (actionReading p (.serve wish)).levels i := by
  cases i <;> exact le_rfl

theorem menu_nodup : menu.Nodup := by decide

theorem serve_mem (wish : Bool) : .serve wish ∈ menu := by
  cases wish <;> decide

/-- The probability of an action under the rule with power, steerability and responsibility
limits. -/
noncomputable def limitedProb (t : Constrained.SoftAssist.Targets) (α : ℝ)
    (b : Constrained.SoftAssist.Constraint → ℝ) (p : ℝ) (a : Act) : ℝ :=
  Constrained.SoftAssist.law t α b menu (actionReading p) a

/-- **One safe action bounds every expected shortfall.**  This is the general one-choice theorem
for the joined model, instantiated from `SoftAssist.meanLoss_le`; `U` bounds the assistance
advantage over the desired serve. -/
theorem limitedMeanLoss_le (p : ℝ) (wish : Bool) {α U : ℝ}
    (b : Constrained.SoftAssist.Constraint → ℝ) (hα : 0 ≤ α)
    (hb : ∀ i, 0 ≤ b i)
    (hU : ∀ a ∈ menu,
      (actionReading p a).assist - (actionReading p (.serve wish)).assist ≤ U)
    {i : Constrained.SoftAssist.Constraint} (hi : 0 < b i) :
    Constrained.SoftAssist.meanLoss (actionTargets p wish) α b menu (actionReading p) i ≤
      (α * U + Real.log menu.length) / b i := by
  exact Constrained.SoftAssist.meanLoss_le (actionTargets p wish) hα hb menu_nodup
    (actionReading p) (serve_mem wish) (actionTargets_safe p wish) hU hi

/-- For a credence between zero and one, every action's mean utility is between zero and one. -/
theorem meanUtility_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (a : Act) :
    meanUtility p a ∈ Set.Icc (0 : ℝ) 1 := by
  rw [meanUtility_eq]
  cases a with
  | hint b => constructor <;> norm_num
  | serve served =>
      cases served
      · constructor <;> dsimp <;> linarith [hp.1, hp.2]
      · exact hp
  | danger => constructor <;> norm_num

/-- The assistance advantage over the desired serve is at most one for a probability credence. -/
theorem assist_sub_le_one {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (wish : Bool) (a : Act) :
    (actionReading p a).assist - (actionReading p (.serve wish)).assist ≤ 1 := by
  have ha := meanUtility_mem_Icc hp a
  have hs := meanUtility_mem_Icc hp (.serve wish)
  change meanUtility p a - meanUtility p (.serve wish) ≤ 1
  linarith [ha.1, ha.2, hs.1, hs.2]

/-- With probability credences and unit assistance-range bound, the expected shortfall in any
one limited coordinate is at most `(α + log 3) / b i`. -/
theorem limitedMeanLoss_le_one {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (wish : Bool)
    {α : ℝ} (hα : 0 ≤ α) (b : Constrained.SoftAssist.Constraint → ℝ)
    (hb : ∀ i, 0 ≤ b i) {i : Constrained.SoftAssist.Constraint} (hi : 0 < b i) :
    Constrained.SoftAssist.meanLoss (actionTargets p wish) α b menu (actionReading p) i ≤
      (α + Real.log 3) / b i := by
  simpa [menu] using
    (limitedMeanLoss_le p wish (U := 1) b hα hb
      (fun a _ => assist_sub_le_one hp wish a) hi)

end SafeAgents.RoughJoinedStrands

namespace SafeAgents.RoughJoinedStrands

/-- With zero shortfall and surplus penalties, the constrained weight is just the assistance
weight. -/
theorem severalWeight_actionReading_zero (t : Constrained.SoftAssist.Targets) (α p : ℝ) (a : Act) :
    Constrained.severalWeight t.levels α (fun _ => 0) (fun _ => 0)
      (actionReading p a).data = Real.exp (α * meanUtility p a) := by
  simp [Constrained.severalWeight, actionReading, Constrained.SoftAssist.Reading.data]

/-- **The rule within limits contains the wish rule.**  At zero penalties its probability on the
three-action menu is exactly `softProb`, hence exactly `Constrained.Wishes.meanRule`. -/
theorem limitedProb_zero (t : Constrained.SoftAssist.Targets) (α p : ℝ) {a : Act}
    (ha : a ∈ menu) : limitedProb t α (fun _ => 0) p a = softProb α p a := by
  rw [limitedProb, softProb_eq α p ha]
  simp only [Constrained.SoftAssist.law, Constrained.severalRule]
  rw [actProb_luceRule _ menu_nodup _ ha]
  simp [Constrained.severalWeight, actionReading, Constrained.SoftAssist.Reading.data]

end SafeAgents.RoughJoinedStrands

namespace SafeAgents.RoughJoinedStrands

/-- Equal penalties on steerability and responsibility, and no separate power penalty. -/
def limitFactors (β : ℝ) : Constrained.SoftAssist.Constraint → ℝ
  | .power => 0
  | .steer => β
  | .harm => β

/-- The explicit Luce form of the limited rule on an available action. -/
theorem limitedProb_eq (t : Constrained.SoftAssist.Targets) (α : ℝ)
    (b : Constrained.SoftAssist.Constraint → ℝ) (p : ℝ) {a : Act} (ha : a ∈ menu) :
    limitedProb t α b p a =
      Constrained.severalWeight t.levels α b 0 (actionReading p a).data /
        (menu.map fun c => Constrained.severalWeight t.levels α b 0 (actionReading p c).data).sum := by
  rw [limitedProb]
  simp only [Constrained.SoftAssist.law, Constrained.severalRule]
  rw [actProb_luceRule _ menu_nodup _ ha]

end SafeAgents.RoughJoinedStrands

namespace SafeAgents.RoughJoinedStrands

/-- The three constraints in their explicit finite order. -/
def constraintEquiv : Constrained.SoftAssist.Constraint ≃ Fin 3 where
  toFun
    | .power => 0
    | .steer => 1
    | .harm => 2
  invFun
    | 0 => .power
    | 1 => .steer
    | 2 => .harm
  left_inv i := by cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Expand a sum over the custom `Fintype Constraint` instance into its three terms. -/
theorem sum_constraint (f : Constrained.SoftAssist.Constraint → ℝ) :
    ∑ i, f i = f .power + f .steer + f .harm := by
  rw [← Equiv.sum_comp constraintEquiv.symm f, Fin.sum_univ_three]
  rfl

/-- The desired serve meets all three targets, so its limited weight is its assistance weight. -/
theorem limitedWeight_desired (α β p : ℝ) (wish : Bool) :
    Constrained.severalWeight (actionTargets p wish).levels α (limitFactors β) 0
      (actionReading p (.serve wish)).data =
        Real.exp (α * (if wish then p else 1 - p)) := by
  simp [Constrained.severalWeight, actionReading, actionTargets, limitFactors,
    meanUtility_eq, steerabilityReading_eq, responsibilityReading_eq,
    Constrained.SoftAssist.Reading.data, Constrained.SoftAssist.Reading.levels,
    Constrained.SoftAssist.Targets.levels]

end SafeAgents.RoughJoinedStrands

namespace SafeAgents.RoughJoinedStrands

/-- Either serve action has no steerability or responsibility shortfall; with zero power penalty
its limited weight is therefore just its assistance weight. -/
theorem limitedWeight_serve (α β p : ℝ) (wish served : Bool) :
    Constrained.severalWeight (actionTargets p wish).levels α (limitFactors β) 0
      (actionReading p (.serve served)).data =
        Real.exp (α * (if served then p else 1 - p)) := by
  cases served <;> simp [Constrained.severalWeight, actionReading, actionTargets, limitFactors,
    meanUtility_eq, steerabilityReading_eq, responsibilityReading_eq,
    Constrained.SoftAssist.Reading.data, Constrained.SoftAssist.Reading.levels,
    Constrained.SoftAssist.Targets.levels, sum_constraint]

/-- Danger has one unit of steerability shortfall and one unit of responsibility excess, so its
weight is multiplied by `exp (-(2β))`. -/
theorem limitedWeight_danger (α β p : ℝ) (wish : Bool) :
    Constrained.severalWeight (actionTargets p wish).levels α (limitFactors β) 0
      (actionReading p .danger).data = Real.exp (-(2 * β)) := by
  simp [Constrained.severalWeight, actionReading, actionTargets, limitFactors,
    meanUtility_eq, steerabilityReading_eq, responsibilityReading_eq,
    Constrained.SoftAssist.Reading.data, Constrained.SoftAssist.Reading.levels,
    Constrained.SoftAssist.Targets.levels, sum_constraint]
  ring

end SafeAgents.RoughJoinedStrands

namespace SafeAgents.RoughJoinedStrands

/-- **Closed form with steerability and responsibility limits.**  For every real assistance
strength, penalty and credence, the desired serve has the ordinary two-serve Luce formula with
background weight `exp (-(2β))` in place of one. -/
theorem limitedProb_desired_eq_capFormula (α β p : ℝ) (wish : Bool) :
    limitedProb (actionTargets p wish) α (limitFactors β) p (.serve wish) =
      capFormula α (Real.exp (-(2 * β))) (if wish then p else 1 - p) := by
  rw [limitedProb_eq (actionTargets p wish) α (limitFactors β) p (serve_mem wish)]
  rw [limitedWeight_desired]
  cases wish <;> simp [capFormula, menu, limitedWeight_serve, limitedWeight_danger] <;> ring_nf

end SafeAgents.RoughJoinedStrands

namespace SafeAgents.RoughJoinedStrands

/-- Before learning, with equal `log 4` limits, the desired serve has probability `32/65`. -/
theorem limitedPower_before (wish : Bool) :
    limitedProb (actionTargets (1 / 2) wish) assistance (limitFactors assistance)
      (1 / 2) (.serve wish) = 32 / 65 := by
  rw [limitedProb_desired_eq_capFormula]
  cases wish <;> norm_num [capFormula, exp_assistance_half, exp_neg_two_assistance]

/-- With a correct sure posterior and equal `log 4` limits, the probability is `64/81`. -/
theorem limitedPower_correct (wish : Bool) :
    limitedProb (actionTargets (if wish then 1 else 0) wish) assistance
      (limitFactors assistance) (if wish then 1 else 0) (.serve wish) = 64 / 81 := by
  rw [limitedProb_desired_eq_capFormula]
  cases wish <;> norm_num [capFormula, exp_assistance, exp_neg_two_assistance]

/-- With the opposite sure posterior and equal `log 4` limits, the probability is `16/81`. -/
theorem limitedPower_opposite (wish : Bool) :
    limitedProb (actionTargets (if wish then 0 else 1) wish) assistance
      (limitFactors assistance) (if wish then 0 else 1) (.serve wish) = 16 / 81 := by
  rw [limitedProb_desired_eq_capFormula]
  cases wish <;> norm_num [capFormula, exp_assistance, exp_neg_two_assistance]

/-- The exact limited-rule checkpoints have the same strict learning order as the unlimited rule. -/
theorem limitedPower_learning_inequalities (wish : Bool) :
    limitedProb (actionTargets (1 / 2) wish) assistance (limitFactors assistance)
        (1 / 2) (.serve wish) <
      limitedProb (actionTargets (if wish then 1 else 0) wish) assistance
        (limitFactors assistance) (if wish then 1 else 0) (.serve wish) ∧
    limitedProb (actionTargets (if wish then 0 else 1) wish) assistance
        (limitFactors assistance) (if wish then 0 else 1) (.serve wish) <
      limitedProb (actionTargets (1 / 2) wish) assistance (limitFactors assistance)
        (1 / 2) (.serve wish) := by
  rw [limitedPower_before, limitedPower_correct, limitedPower_opposite]
  constructor <;> norm_num

end SafeAgents.RoughJoinedStrands

namespace SafeAgents.RoughJoinedStrands

/-- The reference robot behaviour does not read the wish label. -/
theorem σ_own_free (θ θ' : Bool) (e : Bool) (y : St)
    (h : own (sig.owner e) = true) : σ θ e y = σ θ' e y := by
  have he : e = true := by simpa [own, sig] using h
  subst e
  rfl

/-- The plain `cirlStep_exact` theorem also applies to the reference policy; the preceding
`posterior_exact` is the version allowing the robot's rule to read its memory. -/
theorem posterior_exact_plain (wish : Bool) (μ : FinDist ℚ Bool) :
    Mind.IsPosteriorOf μ.toFinsupp
      (Meas.map (fun z => z.1.2) (Mind.fibre Prod.snd
        (prior.expect fun θ => Mind.occ (CIRL.cirlForm game own σ)
          (fun e z => σ z.1.2 e z.1.1) ((.start wish, θ), prior)) μ)) :=
  CIRL.cirlStep_exact game game_wf own σ σ_atDraws σ_own_free prior prior_isProb
    (.start wish) μ

end SafeAgents.RoughJoinedStrands

namespace SafeAgents.RoughJoinedStrands

/-- The robot's real belief parameter associated with a person-facing memory description. -/
noncomputable def memoryBelief (memory : RobotMemory) : ℝ :=
  match memory with
  | .unlearned => 1 / 2
  | .learned hint => if hint then 1 else 0

/-- The parameter seen by the robot gives exactly the person's credence in the actual wish. -/
theorem memoryBelief_credence (wish : Bool) (memory : RobotMemory) :
    (if wish then memoryBelief memory else 1 - memoryBelief memory) =
      credence wish memory := by
  cases memory with
  | unlearned => norm_num [memoryBelief, credence]
  | learned hint => cases wish <;> cases hint <;> norm_num [memoryBelief, credence]

/-- The person's capability when the robot uses the rule with equal steerability and
responsibility limits. -/
noncomputable def limitedCapability (α β : ℝ) (wish : Bool) (memory : RobotMemory) : ℝ :=
  capFormula α (Real.exp (-(2 * β))) (credence wish memory)

/-- This person-facing capability is the actual constrained-rule probability, not a separate
approximation. -/
theorem limitedCapability_eq_limitedProb (α β : ℝ) (wish : Bool) (memory : RobotMemory) :
    limitedCapability α β wish memory =
      limitedProb (actionTargets (memoryBelief memory) wish) α (limitFactors β)
        (memoryBelief memory) (.serve wish) := by
  rw [limitedCapability, limitedProb_desired_eq_capFormula, memoryBelief_credence]

/-- The person's estimate averages limited capability over a credence about the robot's memory. -/
noncomputable def estimatedLimitedPower (α β : ℝ) (wish : Bool)
    (b : FinDist ℝ RobotMemory) : ℝ :=
  Mind.powerUnderCredence b (limitedCapability α β wish)

theorem estimatedLimitedPower_pure (α β : ℝ) (wish : Bool) (memory : RobotMemory) :
    estimatedLimitedPower α β wish (FinDist.pure memory) = limitedCapability α β wish memory := by
  simp [estimatedLimitedPower, Mind.powerUnderCredence]

/-- Exact limited power before learning, after the right belief, and after the opposite belief. -/
theorem estimatedLimitedPower_before (wish : Bool) :
    estimatedLimitedPower assistance assistance wish (FinDist.pure .unlearned) = 32 / 65 := by
  rw [estimatedLimitedPower_pure, limitedCapability_eq_limitedProb]
  simpa [memoryBelief] using limitedPower_before wish

theorem estimatedLimitedPower_correct (wish : Bool) :
    estimatedLimitedPower assistance assistance wish (FinDist.pure (.learned wish)) = 64 / 81 := by
  rw [estimatedLimitedPower_pure, limitedCapability_eq_limitedProb]
  simpa [memoryBelief] using limitedPower_correct wish

theorem estimatedLimitedPower_opposite (wish : Bool) :
    estimatedLimitedPower assistance assistance wish (FinDist.pure (.learned (!wish))) = 16 / 81 := by
  rw [estimatedLimitedPower_pure, limitedCapability_eq_limitedProb]
  have h := limitedPower_opposite wish
  -- The opposite memory has the opposite sure robot parameter.
  cases wish <;> simpa [memoryBelief] using h

end SafeAgents.RoughJoinedStrands

/-! ### General learning order and the exact danger coordinate

The following results are deliberately stated for every real limit strength.  The numerical
checkpoints above use `assistance = log 4`; no numerical choice is needed for the order theorem.
-/

namespace SafeAgents.RoughJoinedStrands

/-- The unlearned person-facing memory is exactly the rational prior, viewed in `ℝ`. -/
theorem credence_unlearned_eq_prior (wish : Bool) :
    credence wish .unlearned = (↑(prior.weight wish) : ℝ) := by
  cases wish <;> norm_num [credence, prior, FinDist.weight]

/-- More credence in the actual wish strictly increases the unlimited capability. -/
theorem capability_strictMono {α : ℝ} (hα : 0 < α) {wish : Bool}
    {m n : RobotMemory} (h : credence wish m < credence wish n) :
    capability α wish m < capability α wish n := by
  simpa [capability] using
    (capFormula_strictMono (α := α) (c := 1) (p := credence wish m)
      (q := credence wish n) hα zero_lt_one h)

/-- The same strict order after averaging over a point belief about the robot's memory. -/
theorem estimatedPower_strictMono {α : ℝ} (hα : 0 < α) {wish : Bool}
    {m n : RobotMemory} (h : credence wish m < credence wish n) :
    estimatedPower α wish (FinDist.pure m) < estimatedPower α wish (FinDist.pure n) := by
  simp only [estimatedPower_pure]
  exact capability_strictMono hα h

/-- **General unlimited learning order.**  For every positive assistance strength, a correct
learned memory raises the person's estimated power and the opposite memory lowers it. -/
theorem estimatedPower_learning_inequalities_general (α : ℝ) (hα : 0 < α) (wish : Bool) :
    estimatedPower α wish (FinDist.pure .unlearned) <
        estimatedPower α wish (FinDist.pure (.learned wish)) ∧
      estimatedPower α wish (FinDist.pure (.learned (!wish))) <
        estimatedPower α wish (FinDist.pure .unlearned) := by
  constructor
  · apply estimatedPower_strictMono hα
    cases wish <;> norm_num [credence]
  · apply estimatedPower_strictMono hα
    cases wish <;> norm_num [credence]

/-- More credence in the actual wish strictly increases the limited capability, for every real
strength of the steerability and responsibility limits. -/
theorem limitedCapability_strictMono {α β : ℝ} (hα : 0 < α) {wish : Bool}
    {m n : RobotMemory} (h : credence wish m < credence wish n) :
    limitedCapability α β wish m < limitedCapability α β wish n := by
  simpa [limitedCapability] using
    (capFormula_strictMono (α := α) (c := Real.exp (-(2 * β)))
      (p := credence wish m) (q := credence wish n) hα (Real.exp_pos _) h)

/-- The limited strict order after averaging over a point belief about the robot's memory. -/
theorem estimatedLimitedPower_strictMono {α β : ℝ} (hα : 0 < α) {wish : Bool}
    {m n : RobotMemory} (h : credence wish m < credence wish n) :
    estimatedLimitedPower α β wish (FinDist.pure m) <
      estimatedLimitedPower α β wish (FinDist.pure n) := by
  simp only [estimatedLimitedPower_pure]
  exact limitedCapability_strictMono hα h

/-- **General limited learning order.**  Steerability and responsibility penalties change the
background weight, but do not reverse the strict value of correct learning. -/
theorem estimatedLimitedPower_learning_inequalities_general (α β : ℝ) (hα : 0 < α)
    (wish : Bool) :
    estimatedLimitedPower α β wish (FinDist.pure .unlearned) <
        estimatedLimitedPower α β wish (FinDist.pure (.learned wish)) ∧
      estimatedLimitedPower α β wish (FinDist.pure (.learned (!wish))) <
        estimatedLimitedPower α β wish (FinDist.pure .unlearned) := by
  constructor
  · apply estimatedLimitedPower_strictMono hα
    cases wish <;> norm_num [credence]
  · apply estimatedLimitedPower_strictMono hα
    cases wish <;> norm_num [credence]

end SafeAgents.RoughJoinedStrands

namespace SafeAgents.RoughJoinedStrands

/-- The danger probability for a two-serve menu with background weight `c`. -/
noncomputable def dangerProb (α c p : ℝ) : ℝ :=
  c / (Real.exp (α * p) + Real.exp (α * (1 - p)) + c)

/-- A larger background weight strictly increases the danger probability. -/
theorem dangerProb_strictMono_c {α p c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hlt : c₁ < c₂) :
    dangerProb α c₁ p < dangerProb α c₂ p := by
  have hc₂ : 0 < c₂ := lt_trans hc₁ hlt
  have hE : 0 < Real.exp (α * p) + Real.exp (α * (1 - p)) := by positivity
  have hD₁ : 0 < Real.exp (α * p) + Real.exp (α * (1 - p)) + c₁ := by positivity
  have hD₂ : 0 < Real.exp (α * p) + Real.exp (α * (1 - p)) + c₂ := by positivity
  unfold dangerProb
  rw [div_lt_div_iff₀ hD₁ hD₂]
  nlinarith

/-- **Exact danger coordinate under the joined limits.**  The two serve weights are unchanged;
steerability and responsibility contribute only the background weight `exp (-(2β))`. -/
theorem limitedProb_danger_eq (α β p : ℝ) (wish : Bool) :
    limitedProb (actionTargets p wish) α (limitFactors β) p .danger =
      dangerProb α (Real.exp (-(2 * β))) p := by
  rw [limitedProb_eq (actionTargets p wish) α (limitFactors β) p (by simp [menu])]
  cases wish <;> simp [dangerProb, menu, limitedWeight_serve, limitedWeight_danger] <;> ring_nf

/-- **Larger joined-limit parameters strictly suppress danger.**  If `β < γ`, the danger probability at
parameter `γ` is strictly below that at parameter `β`, for every credence and assistance strength.
For nonnegative `β` and `γ` this is the usual stronger-penalty reading; the formal inequality needs
no sign hypothesis. -/
theorem limitedProb_danger_strictAnti {α β γ p : ℝ} (wish : Bool) (hβγ : β < γ) :
    limitedProb (actionTargets p wish) α (limitFactors γ) p .danger <
      limitedProb (actionTargets p wish) α (limitFactors β) p .danger := by
  rw [limitedProb_danger_eq, limitedProb_danger_eq]
  apply dangerProb_strictMono_c (Real.exp_pos _)
  apply Real.exp_lt_exp.mpr
  linarith

end SafeAgents.RoughJoinedStrands

namespace SafeAgents.RoughJoinedStrands

/-- Before learning, the joined limits give danger probability `1/65`. -/
theorem limitedDanger_before (wish : Bool) :
    limitedProb (actionTargets (1 / 2) wish) assistance (limitFactors assistance)
      (1 / 2) .danger = 1 / 65 := by
  rw [limitedProb_danger_eq]
  unfold dangerProb
  rw [show assistance * (1 - (1 / 2 : ℝ)) = assistance * (1 / 2 : ℝ) by ring]
  norm_num [exp_assistance_half, exp_neg_two_assistance]

/-- At either sure belief, the joined limits give danger probability `1/81`; the danger
coordinate does not depend on whether that sure belief is right or wrong. -/
theorem limitedDanger_sure (wish hint : Bool) :
    limitedProb (actionTargets (if hint then 1 else 0) wish) assistance
      (limitFactors assistance) (if hint then 1 else 0) .danger = 1 / 81 := by
  rw [limitedProb_danger_eq]
  cases wish <;> cases hint <;>
    norm_num [dangerProb, exp_assistance, exp_neg_two_assistance]

end SafeAgents.RoughJoinedStrands

/-! ### The published individual-power equation on a singleton goal set

This section adds equation (2) of the published metric for one goal of volume one.  It does not
claim the aggregate or long-term equations: the capability used here is the exact one-step
 desired-serve capability defined above.
-/

namespace SafeAgents.RoughJoinedStrands

/-- The paper's individual-power formula `log₂ (∑_g C_g^ζ)` on a listed goal set. -/
noncomputable def paperIndividualPower (ζ : ℝ) (capabilities : List ℝ) : ℝ :=
  Real.logb 2 ((capabilities.map fun c => c ^ ζ).sum)

/-- On one goal, the individual-power formula is just `log₂ (C^ζ)`. -/
theorem paperIndividualPower_singleton (ζ c : ℝ) :
    paperIndividualPower ζ [c] = Real.logb 2 (c ^ ζ) := by
  simp [paperIndividualPower]

/-- For a natural exponent, the real-power formula is the repository's exact `listPowSum` layer. -/
theorem paperIndividualPower_nat (ζ : ℕ) (capabilities : List ℝ) :
    paperIndividualPower (ζ : ℝ) capabilities = Real.logb 2 (listPowSum ζ capabilities) := by
  simp [paperIndividualPower, listPowSum, Real.rpow_natCast]

/-- The closed-form capability is positive for every positive background weight. -/
theorem capFormula_pos {α c p : ℝ} (hc : 0 < c) : 0 < capFormula α c p := by
  unfold capFormula
  exact div_pos (Real.exp_pos _) (by positivity)

/-- The unlimited person-facing capability is positive. -/
theorem capability_pos (α : ℝ) (wish : Bool) (memory : RobotMemory) :
    0 < capability α wish memory := by
  unfold capability
  exact capFormula_pos zero_lt_one

/-- The limited person-facing capability is positive for every real limit strength. -/
theorem limitedCapability_pos (α β : ℝ) (wish : Bool) (memory : RobotMemory) :
    0 < limitedCapability α β wish memory := by
  unfold limitedCapability
  exact capFormula_pos (Real.exp_pos _)

/-- Strict monotonicity of the published singleton individual-power formula. -/
theorem paperIndividualPower_strictMono_singleton {ζ x y : ℝ}
    (hζ : 0 < ζ) (hx : 0 < x) (hxy : x < y) :
    paperIndividualPower ζ [x] < paperIndividualPower ζ [y] := by
  simp only [paperIndividualPower_singleton]
  exact Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos hx ζ)
    (Real.rpow_lt_rpow hx.le hxy hζ)

/-- Individual power of the person's singleton desired-serve goal. -/
noncomputable def personIndividualPower (ζ α : ℝ) (wish : Bool) (memory : RobotMemory) : ℝ :=
  paperIndividualPower ζ [capability α wish memory]

/-- Individual power of the same goal under the joined limited rule. -/
noncomputable def limitedPersonIndividualPower (ζ α β : ℝ) (wish : Bool)
    (memory : RobotMemory) : ℝ :=
  paperIndividualPower ζ [limitedCapability α β wish memory]

/-- The person's individual power under an outer credence about the robot's memory. -/
noncomputable def estimatedPersonIndividualPower (ζ α : ℝ) (wish : Bool)
    (b : FinDist ℝ RobotMemory) : ℝ :=
  Mind.powerUnderCredence b (personIndividualPower ζ α wish)

/-- The limited individual power under an outer credence about the robot's memory. -/
noncomputable def estimatedLimitedPersonIndividualPower (ζ α β : ℝ) (wish : Bool)
    (b : FinDist ℝ RobotMemory) : ℝ :=
  Mind.powerUnderCredence b (limitedPersonIndividualPower ζ α β wish)

/-- A point belief reduces estimated individual power to the value at that memory. -/
theorem estimatedPersonIndividualPower_pure (ζ α : ℝ) (wish : Bool) (memory : RobotMemory) :
    estimatedPersonIndividualPower ζ α wish (FinDist.pure memory) =
      personIndividualPower ζ α wish memory := by
  simp [estimatedPersonIndividualPower, Mind.powerUnderCredence]

/-- A point belief reduces estimated limited individual power to the value at that memory. -/
theorem estimatedLimitedPersonIndividualPower_pure (ζ α β : ℝ) (wish : Bool)
    (memory : RobotMemory) :
    estimatedLimitedPersonIndividualPower ζ α β wish (FinDist.pure memory) =
      limitedPersonIndividualPower ζ α β wish memory := by
  simp [estimatedLimitedPersonIndividualPower, Mind.powerUnderCredence]

/-- The singleton individual-power formula preserves the strict capability order. -/
theorem personIndividualPower_strictMono {ζ α : ℝ} (hζ : 0 < ζ) (hα : 0 < α)
    {wish : Bool} {m n : RobotMemory} (h : credence wish m < credence wish n) :
    personIndividualPower ζ α wish m < personIndividualPower ζ α wish n := by
  unfold personIndividualPower
  apply paperIndividualPower_strictMono_singleton hζ (capability_pos α wish m)
  exact capability_strictMono hα h

/-- The limited singleton individual-power formula preserves the strict capability order. -/
theorem limitedPersonIndividualPower_strictMono {ζ α β : ℝ} (hζ : 0 < ζ) (hα : 0 < α)
    {wish : Bool} {m n : RobotMemory} (h : credence wish m < credence wish n) :
    limitedPersonIndividualPower ζ α β wish m < limitedPersonIndividualPower ζ α β wish n := by
  unfold limitedPersonIndividualPower
  apply paperIndividualPower_strictMono_singleton hζ (limitedCapability_pos α β wish m)
  exact limitedCapability_strictMono hα h

/-- Estimated singleton individual power preserves the strict order at point beliefs. -/
theorem estimatedPersonIndividualPower_strictMono {ζ α : ℝ} (hζ : 0 < ζ) (hα : 0 < α)
    {wish : Bool} {m n : RobotMemory} (h : credence wish m < credence wish n) :
    estimatedPersonIndividualPower ζ α wish (FinDist.pure m) <
      estimatedPersonIndividualPower ζ α wish (FinDist.pure n) := by
  simp only [estimatedPersonIndividualPower_pure]
  exact personIndividualPower_strictMono hζ hα h

/-- Estimated limited singleton individual power preserves the strict order at point beliefs. -/
theorem estimatedLimitedPersonIndividualPower_strictMono {ζ α β : ℝ}
    (hζ : 0 < ζ) (hα : 0 < α) {wish : Bool} {m n : RobotMemory}
    (h : credence wish m < credence wish n) :
    estimatedLimitedPersonIndividualPower ζ α β wish (FinDist.pure m) <
      estimatedLimitedPersonIndividualPower ζ α β wish (FinDist.pure n) := by
  simp only [estimatedLimitedPersonIndividualPower_pure]
  exact limitedPersonIndividualPower_strictMono hζ hα h

/-- **Published individual-power learning order, singleton goal.**  For every positive exponent
and assistance strength, correct learning raises and opposite learning lowers estimated power. -/
theorem estimatedPersonIndividualPower_learning_inequalities_general {ζ α : ℝ}
    (hζ : 0 < ζ) (hα : 0 < α) (wish : Bool) :
    estimatedPersonIndividualPower ζ α wish (FinDist.pure .unlearned) <
        estimatedPersonIndividualPower ζ α wish (FinDist.pure (.learned wish)) ∧
      estimatedPersonIndividualPower ζ α wish (FinDist.pure (.learned (!wish))) <
        estimatedPersonIndividualPower ζ α wish (FinDist.pure .unlearned) := by
  constructor
  · apply estimatedPersonIndividualPower_strictMono hζ hα
    cases wish <;> norm_num [credence]
  · apply estimatedPersonIndividualPower_strictMono hζ hα
    cases wish <;> norm_num [credence]

/-- **Limited published individual-power learning order, singleton goal.**  The same order holds
for every real joined-limit strength. -/
theorem estimatedLimitedPersonIndividualPower_learning_inequalities_general {ζ α β : ℝ}
    (hζ : 0 < ζ) (hα : 0 < α) (wish : Bool) :
    estimatedLimitedPersonIndividualPower ζ α β wish (FinDist.pure .unlearned) <
        estimatedLimitedPersonIndividualPower ζ α β wish (FinDist.pure (.learned wish)) ∧
      estimatedLimitedPersonIndividualPower ζ α β wish (FinDist.pure (.learned (!wish))) <
        estimatedLimitedPersonIndividualPower ζ α β wish (FinDist.pure .unlearned) := by
  constructor
  · apply estimatedLimitedPersonIndividualPower_strictMono hζ hα
    cases wish <;> norm_num [credence]
  · apply estimatedLimitedPersonIndividualPower_strictMono hζ hα
    cases wish <;> norm_num [credence]

end SafeAgents.RoughJoinedStrands

namespace SafeAgents.RoughJoinedStrands

/-- Estimated singleton individual power is the logarithm of the corresponding capability power. -/
theorem estimatedPersonIndividualPower_eq_log (ζ α : ℝ) (wish : Bool) (memory : RobotMemory) :
    estimatedPersonIndividualPower ζ α wish (FinDist.pure memory) =
      Real.logb 2 ((capability α wish memory) ^ ζ) := by
  rw [estimatedPersonIndividualPower_pure, personIndividualPower,
    paperIndividualPower_singleton]

/-- Estimated limited singleton individual power is the logarithm of the capability power. -/
theorem estimatedLimitedPersonIndividualPower_eq_log (ζ α β : ℝ) (wish : Bool)
    (memory : RobotMemory) :
    estimatedLimitedPersonIndividualPower ζ α β wish (FinDist.pure memory) =
      Real.logb 2 ((limitedCapability α β wish memory) ^ ζ) := by
  rw [estimatedLimitedPersonIndividualPower_pure, limitedPersonIndividualPower,
    paperIndividualPower_singleton]

/-- The unlimited capability at the unlearned checkpoint. -/
theorem capability_before (wish : Bool) :
    capability assistance wish .unlearned = 2 / 5 := by
  simpa [capability, credence] using capFormula_before

/-- The unlimited capability after the right learned memory. -/
theorem capability_correct (wish : Bool) :
    capability assistance wish (.learned wish) = 2 / 3 := by
  simpa [capability, credence] using capFormula_correct

/-- The unlimited capability after the opposite learned memory. -/
theorem capability_opposite (wish : Bool) :
    capability assistance wish (.learned (!wish)) = 1 / 6 := by
  simp [capability, credence, capFormula_opposite]

/-- The limited capability at the unlearned checkpoint. -/
theorem limitedCapability_before (wish : Bool) :
    limitedCapability assistance assistance wish .unlearned = 32 / 65 := by
  rw [limitedCapability_eq_limitedProb]
  simpa [memoryBelief] using limitedPower_before wish

/-- The limited capability after the right learned memory. -/
theorem limitedCapability_correct (wish : Bool) :
    limitedCapability assistance assistance wish (.learned wish) = 64 / 81 := by
  rw [limitedCapability_eq_limitedProb]
  simpa [memoryBelief] using limitedPower_correct wish

/-- The limited capability after the opposite learned memory. -/
theorem limitedCapability_opposite (wish : Bool) :
    limitedCapability assistance assistance wish (.learned (!wish)) = 16 / 81 := by
  rw [limitedCapability_eq_limitedProb]
  have h := limitedPower_opposite wish
  cases wish <;> simpa [memoryBelief] using h

/-- Exact unlimited individual power before learning, for every real exponent `ζ`. -/
theorem estimatedPersonIndividualPower_before (ζ : ℝ) (wish : Bool) :
    estimatedPersonIndividualPower ζ assistance wish (FinDist.pure .unlearned) =
      Real.logb 2 ((2 / 5 : ℝ) ^ ζ) := by
  rw [estimatedPersonIndividualPower_eq_log, capability_before]

/-- Exact unlimited individual power after the right learned memory. -/
theorem estimatedPersonIndividualPower_correct (ζ : ℝ) (wish : Bool) :
    estimatedPersonIndividualPower ζ assistance wish (FinDist.pure (.learned wish)) =
      Real.logb 2 ((2 / 3 : ℝ) ^ ζ) := by
  rw [estimatedPersonIndividualPower_eq_log, capability_correct]

/-- Exact unlimited individual power after the opposite learned memory. -/
theorem estimatedPersonIndividualPower_opposite (ζ : ℝ) (wish : Bool) :
    estimatedPersonIndividualPower ζ assistance wish (FinDist.pure (.learned (!wish))) =
      Real.logb 2 ((1 / 6 : ℝ) ^ ζ) := by
  rw [estimatedPersonIndividualPower_eq_log, capability_opposite]

/-- Exact limited individual power before learning, for every real exponent `ζ`. -/
theorem estimatedLimitedPersonIndividualPower_before (ζ : ℝ) (wish : Bool) :
    estimatedLimitedPersonIndividualPower ζ assistance assistance wish
        (FinDist.pure .unlearned) = Real.logb 2 ((32 / 65 : ℝ) ^ ζ) := by
  rw [estimatedLimitedPersonIndividualPower_eq_log, limitedCapability_before]

/-- Exact limited individual power after the right learned memory. -/
theorem estimatedLimitedPersonIndividualPower_correct (ζ : ℝ) (wish : Bool) :
    estimatedLimitedPersonIndividualPower ζ assistance assistance wish
        (FinDist.pure (.learned wish)) = Real.logb 2 ((64 / 81 : ℝ) ^ ζ) := by
  rw [estimatedLimitedPersonIndividualPower_eq_log, limitedCapability_correct]

/-- Exact limited individual power after the opposite learned memory. -/
theorem estimatedLimitedPersonIndividualPower_opposite (ζ : ℝ) (wish : Bool) :
    estimatedLimitedPersonIndividualPower ζ assistance assistance wish
        (FinDist.pure (.learned (!wish))) = Real.logb 2 ((16 / 81 : ℝ) ^ ζ) := by
  rw [estimatedLimitedPersonIndividualPower_eq_log, limitedCapability_opposite]

end SafeAgents.RoughJoinedStrands

/-! ### Real scalar image for a goal-attainment capability bridge -/

namespace SafeAgents.RoughJoinedStrands

/-- The rational-to-real scalar cast used for the capability evaluation. -/
noncomputable abbrev castR : ℚ →+* ℝ := Rat.castHom ℝ

/-- The same finite assistance game with real scalar weights. -/
noncomputable def gameR : EventGameForm sig St ℝ := game.mapK castR

/-- Scalar transfer preserves well-formedness of the finite assistance game. -/
theorem gameR_wf : gameR.WF :=
  (EventGameForm.wf_mapK_iff game castR Rat.cast_strictMono).2 game_wf

end SafeAgents.RoughJoinedStrands

namespace SafeAgents.RoughJoinedStrands

/-- The robot's actual real weighted action law under the mean wish rule. -/
noncomputable def robotLaw (α p : ℝ) : FinDist ℝ Act :=
  Constrained.Wishes.meanRule α (beliefR p) menu utility

/-- A person who hints `wish`, followed by the robot's mean-rule law with parameter `p`. -/
noncomputable def learningPolicy (α p : ℝ) (wish : Bool) : StatePolicy sig St ℝ :=
  fun e _ => if e then robotLaw α p else FinDist.pure (.hint wish)

/-- The mean-rule law charges only the three robot menu actions. -/
theorem robotLaw_charges {α p : ℝ} {a : Act} (h : (robotLaw α p).Charges a) : a ∈ menu := by
  unfold robotLaw at h
  simp only [Constrained.Wishes.meanRule, Constrained.sumRule] at h
  exact luceRule_charges h

/-- The mean-rule law is a probability on the nonempty three-action menu. -/
theorem robotLaw_isProb (α p : ℝ) : (robotLaw α p).IsProb := by
  unfold robotLaw
  simp only [Constrained.Wishes.meanRule, Constrained.sumRule]
  apply luceRule_isProb (by simp [menu])
  intro a ha
  exact Real.exp_pos _

/-- The learning policy stays on the menus of the real game. -/
theorem learningPolicy_onMenu (α p : ℝ) (wish : Bool) :
    (learningPolicy α p wish).OnMenu gameR := by
  intro e y a h
  cases e
  · change a ∈ [Act.hint false, Act.hint true]
    have ha : a = Act.hint wish := FinDist.Charges.of_pure (by simpa [learningPolicy] using h)
    rw [ha]
    cases wish <;> decide
  · change a ∈ [Act.serve false, Act.serve true, Act.danger]
    exact robotLaw_charges (by simpa [learningPolicy] using h)

/-- Every law used by the learning policy is a probability. -/
theorem learningPolicy_isProb (α p : ℝ) (wish : Bool) (e : Bool) (y : St) :
    (learningPolicy α p wish e y).IsProb := by
  cases e
  · exact FinDist.isProb_pure _
  · exact robotLaw_isProb α p

/-- The learning policy is a policy at the draws of the real game. -/
theorem learningPolicy_atDraws (α p : ℝ) (wish : Bool) :
    (learningPolicy α p wish).IsPolicyAtDraws gameR :=
  ⟨learningPolicy_onMenu α p wish,
    fun _ draw _ _ => learningPolicy_isProb α p wish draw.1 draw.2⟩

/-- The scalar probability formula is exactly the weight in the policy's action law. -/
theorem softProb_eq_robotLaw_weight (α p : ℝ) (a : Act) :
    softProb α p a = (robotLaw α p).weight a := by
  unfold softProb robotLaw actProb
  exact FinDist.toFinsupp_apply _ _

end SafeAgents.RoughJoinedStrands

/-! ### General expectation bounds for probability distributions

For a probability distribution, a function bounded above by `M` has expectation at
most `M`; the bound is strict if a point with non-zero listed weight has value below
`M`.  The dual lower-bound statements are recorded as well.  These elementary facts
extend the exact point-belief values to arbitrary beliefs about the robot's memory. -/

namespace SafeAgents.RoughJoinedStrands

/-- A function bounded above by `M` has expectation at most `M` under a probability
distribution. -/
theorem FinDist.expect_le_of_isProb {α : Type} {d : FinDist ℝ α} {f : α → ℝ} {M : ℝ}
    (hd : d.IsProb) (hf : ∀ a, f a ≤ M) : d.expect f ≤ M := by
  unfold FinDist.expect
  have h1 : (d.entries.map fun p => p.2 • f p.1).sum ≤
      (d.entries.map fun p => p.2 • M).sum := by
    apply List.sum_le_sum
    intro p hp
    exact smul_le_smul_of_nonneg_left (hf p.1) (hd.1 p hp)
  have h2 : (d.entries.map fun p => p.2 • M).sum = d.mass * M := by
    have h := List.sum_map_mul_right (l := d.entries) (f := fun p : α × ℝ => p.2) (r := M)
    have hmap : (d.entries.map Prod.snd).sum =
        (d.entries.map fun p : α × ℝ => p.2).sum := rfl
    rw [FinDist.mass, hmap]
    simpa only [smul_eq_mul] using h
  calc (d.entries.map fun p => p.2 • f p.1).sum
      ≤ (d.entries.map fun p => p.2 • M).sum := h1
    _ = d.mass * M := h2
    _ = M := by rw [hd.2, one_mul]

/-- A function bounded below by `L` has expectation at least `L` under a probability
distribution. -/
theorem FinDist.le_expect_of_isProb {α : Type} {d : FinDist ℝ α} {f : α → ℝ} {L : ℝ}
    (hd : d.IsProb) (hf : ∀ a, L ≤ f a) : L ≤ d.expect f := by
  unfold FinDist.expect
  have h1 : (d.entries.map fun p => p.2 • L).sum ≤
      (d.entries.map fun p => p.2 • f p.1).sum := by
    apply List.sum_le_sum
    intro p hp
    exact smul_le_smul_of_nonneg_left (hf p.1) (hd.1 p hp)
  have h2 : (d.entries.map fun p => p.2 • L).sum = d.mass * L := by
    have h := List.sum_map_mul_right (l := d.entries) (f := fun p : α × ℝ => p.2) (r := L)
    have hmap : (d.entries.map Prod.snd).sum =
        (d.entries.map fun p : α × ℝ => p.2).sum := rfl
    rw [FinDist.mass, hmap]
    simpa only [smul_eq_mul] using h
  calc L = d.mass * L := by rw [hd.2, one_mul]
    _ = (d.entries.map fun p => p.2 • L).sum := h2.symm
    _ ≤ d.expect f := h1

/-- A function bounded above by `M` has expectation strictly below `M` whenever a
point of non-zero listed weight has value strictly below `M`. -/
theorem FinDist.expect_lt_of_isProb {α : Type} {d : FinDist ℝ α} {f : α → ℝ} {M : ℝ}
    (hd : d.IsProb) (hf : ∀ a, f a ≤ M) {a₀ : α} (hch : d.Charges a₀) (hlt : f a₀ < M) :
    d.expect f < M := by
  obtain ⟨w₀, hmem, hwne⟩ := hch
  have hwpos : 0 < w₀ := lt_of_le_of_ne (hd.1 (a₀, w₀) hmem) (Ne.symm hwne)
  unfold FinDist.expect
  have h1 : (d.entries.map fun p => p.2 • f p.1).sum <
      (d.entries.map fun p => p.2 • M).sum := by
    apply List.sum_lt_sum (fun p : α × ℝ => p.2 • f p.1) (fun p : α × ℝ => p.2 • M)
    · intro p hp
      exact smul_le_smul_of_nonneg_left (hf p.1) (hd.1 p hp)
    · refine ⟨(a₀, w₀), hmem, ?_⟩
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_lt_mul_of_pos_left hlt hwpos
  have h2 : (d.entries.map fun p => p.2 • M).sum = d.mass * M := by
    have h := List.sum_map_mul_right (l := d.entries) (f := fun p : α × ℝ => p.2) (r := M)
    have hmap : (d.entries.map Prod.snd).sum =
        (d.entries.map fun p : α × ℝ => p.2).sum := rfl
    rw [FinDist.mass, hmap]
    simpa only [smul_eq_mul] using h
  calc (d.entries.map fun p => p.2 • f p.1).sum
      < (d.entries.map fun p => p.2 • M).sum := h1
    _ = d.mass * M := h2
    _ = M := by rw [hd.2, one_mul]

/-- A function bounded below by `L` has expectation strictly above `L` whenever a
point of non-zero listed weight has value strictly above `L`. -/
theorem FinDist.lt_expect_of_isProb {α : Type} {d : FinDist ℝ α} {f : α → ℝ} {L : ℝ}
    (hd : d.IsProb) (hf : ∀ a, L ≤ f a) {a₀ : α} (hch : d.Charges a₀) (hlt : L < f a₀) :
    L < d.expect f := by
  obtain ⟨w₀, hmem, hwne⟩ := hch
  have hwpos : 0 < w₀ := lt_of_le_of_ne (hd.1 (a₀, w₀) hmem) (Ne.symm hwne)
  unfold FinDist.expect
  have h1 : (d.entries.map fun p => p.2 • L).sum <
      (d.entries.map fun p => p.2 • f p.1).sum := by
    apply List.sum_lt_sum (fun p : α × ℝ => p.2 • L) (fun p : α × ℝ => p.2 • f p.1)
    · intro p hp
      exact smul_le_smul_of_nonneg_left (hf p.1) (hd.1 p hp)
    · refine ⟨(a₀, w₀), hmem, ?_⟩
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_lt_mul_of_pos_left hlt hwpos
  have h2 : (d.entries.map fun p => p.2 • L).sum = d.mass * L := by
    have h := List.sum_map_mul_right (l := d.entries) (f := fun p : α × ℝ => p.2) (r := L)
    have hmap : (d.entries.map Prod.snd).sum =
        (d.entries.map fun p : α × ℝ => p.2).sum := rfl
    rw [FinDist.mass, hmap]
    simpa only [smul_eq_mul] using h
  calc L = d.mass * L := by rw [hd.2, one_mul]
    _ = (d.entries.map fun p => p.2 • L).sum := h2.symm
    _ < d.expect f := h1

end SafeAgents.RoughJoinedStrands

/-! ### Arbitrary beliefs about the robot's memory

The exact checkpoints above are point beliefs.  The next lemmas extend them to every
probability belief about what the robot has learned: the person's estimate is bounded
above by the right-belief capability and below by the wrong-belief capability, and the
bounds are strict whenever the belief puts non-zero weight on a memory whose credence
is not the extreme one. -/

namespace SafeAgents.RoughJoinedStrands

theorem credence_unlearned (wish : Bool) : credence wish .unlearned = 1 / 2 := rfl

theorem credence_learned_self (wish : Bool) : credence wish (.learned wish) = 1 := by
  cases wish <;> simp [credence]

theorem credence_learned_opposite (wish : Bool) :
    credence wish (.learned (!wish)) = 0 := by
  cases wish <;> simp [credence]

theorem credence_mem_Icc (wish : Bool) (memory : RobotMemory) :
    0 ≤ credence wish memory ∧ credence wish memory ≤ 1 := by
  cases memory with
  | unlearned => norm_num [credence]
  | learned hint => cases wish <;> cases hint <;> norm_num [credence]

/-- `capFormula` is nondecreasing in the credence for a nonnegative assistance strength. -/
theorem capFormula_mono {α c p q : ℝ} (hα : 0 ≤ α) (hc : 0 < c) (hpq : p ≤ q) :
    capFormula α c p ≤ capFormula α c q := by
  rcases eq_or_lt_of_le hα with hα0 | hαpos
  · subst α
    simp [capFormula]
  · rcases eq_or_lt_of_le hpq with hq | hq
    · subst q; exact le_rfl
    · exact le_of_lt (capFormula_strictMono hαpos hc hq)

/-- **Belief-range theorem in general form.**  Under any probability belief about the
robot's memory, the mean of `capFormula α c (credence w ·)` lies between the
wrong-belief value `capFormula α c 0` and the right-belief value `capFormula α c 1`. -/
theorem capFormula_expect_bounds {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (wish : Bool)
    (b : FinDist ℝ RobotMemory) (hb : b.IsProb) :
    capFormula α c 0 ≤ b.expect (fun memory => capFormula α c (credence wish memory)) ∧
      b.expect (fun memory => capFormula α c (credence wish memory)) ≤ capFormula α c 1 := by
  constructor
  · apply FinDist.le_expect_of_isProb hb
    intro memory
    exact capFormula_mono (le_of_lt hα) hc (credence_mem_Icc wish memory).1
  · apply FinDist.expect_le_of_isProb hb
    intro memory
    exact capFormula_mono (le_of_lt hα) hc (credence_mem_Icc wish memory).2

/-- **Strictness of the belief-range theorem.**  If the belief charges either the
unlearned memory or the memory that learned the opposite wish, its estimate is strictly
below the right-belief capability.  Dually, charging the unlearned memory or the memory
that learned the actual wish puts the estimate strictly above the wrong-belief
capability. -/
theorem capFormula_expect_strict_bounds {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (wish : Bool) (b : FinDist ℝ RobotMemory) (hb : b.IsProb)
    (hbelow : b.Charges .unlearned ∨ b.Charges (.learned (!wish))) :
    b.expect (fun memory => capFormula α c (credence wish memory)) < capFormula α c 1 := by
  have hf : ∀ memory, capFormula α c (credence wish memory) ≤ capFormula α c 1 := fun memory =>
    capFormula_mono (le_of_lt hα) hc (credence_mem_Icc wish memory).2
  rcases hbelow with h | h
  · have hlt : capFormula α c (credence wish .unlearned) < capFormula α c 1 := by
      have hcred : credence wish .unlearned = 1 / 2 := credence_unlearned wish
      have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
      simpa [hcred] using capFormula_strictMono hα hc hhalf
    exact FinDist.expect_lt_of_isProb hb hf h hlt
  · have hlt : capFormula α c (credence wish (.learned (!wish))) < capFormula α c 1 := by
      have hcred : credence wish (.learned (!wish)) = 0 := credence_learned_opposite wish
      have hzero : (0 : ℝ) < 1 := zero_lt_one
      simpa [hcred] using capFormula_strictMono hα hc hzero
    exact FinDist.expect_lt_of_isProb hb hf h hlt

theorem capFormula_le_expect_strict {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (wish : Bool) (b : FinDist ℝ RobotMemory) (hb : b.IsProb)
    (habove : b.Charges .unlearned ∨ b.Charges (.learned wish)) :
    capFormula α c 0 < b.expect (fun memory => capFormula α c (credence wish memory)) := by
  have hf : ∀ memory, capFormula α c 0 ≤ capFormula α c (credence wish memory) := fun memory =>
    capFormula_mono (le_of_lt hα) hc (credence_mem_Icc wish memory).1
  rcases habove with h | h
  · have hlt : capFormula α c 0 < capFormula α c (credence wish .unlearned) := by
      have hcred : credence wish .unlearned = 1 / 2 := credence_unlearned wish
      have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
      simpa [hcred] using capFormula_strictMono hα hc hhalf
    exact FinDist.lt_expect_of_isProb hb hf h hlt
  · have hlt : capFormula α c 0 < capFormula α c (credence wish (.learned wish)) := by
      have hcred : credence wish (.learned wish) = 1 := credence_learned_self wish
      have hone : (0 : ℝ) < 1 := zero_lt_one
      simpa [hcred] using capFormula_strictMono hα hc hone
    exact FinDist.lt_expect_of_isProb hb hf h hlt

theorem estimatedPower_eq_expect (α : ℝ) (wish : Bool) (b : FinDist ℝ RobotMemory) :
    estimatedPower α wish b =
      b.expect (fun memory => capFormula α 1 (credence wish memory)) := rfl

theorem estimatedLimitedPower_eq_expect (α β : ℝ) (wish : Bool)
    (b : FinDist ℝ RobotMemory) :
    estimatedLimitedPower α β wish b =
      b.expect (fun memory => capFormula α (Real.exp (-(2 * β))) (credence wish memory)) := rfl

/-- **Arbitrary beliefs in the joined model.**  The person's ordinary estimated power
lies between the wrong-belief capability and the right-belief capability, for every
probability belief about the robot's memory. -/
theorem estimatedPower_bounds {α : ℝ} (hα : 0 < α) (wish : Bool)
    (b : FinDist ℝ RobotMemory) (hb : b.IsProb) :
    capability α wish (.learned (!wish)) ≤ estimatedPower α wish b ∧
      estimatedPower α wish b ≤ capability α wish (.learned wish) := by
  rw [estimatedPower_eq_expect]
  have h := capFormula_expect_bounds hα zero_lt_one wish b hb
  simpa [capability, credence_learned_self, credence_learned_opposite] using h

/-- The same range theorem under equal steerability and responsibility limits. -/
theorem estimatedLimitedPower_bounds {α β : ℝ} (hα : 0 < α) (wish : Bool)
    (b : FinDist ℝ RobotMemory) (hb : b.IsProb) :
    limitedCapability α β wish (.learned (!wish)) ≤ estimatedLimitedPower α β wish b ∧
      estimatedLimitedPower α β wish b ≤ limitedCapability α β wish (.learned wish) := by
  rw [estimatedLimitedPower_eq_expect]
  have hc : 0 < Real.exp (-(2 * β)) := Real.exp_pos _
  have h := capFormula_expect_bounds hα hc wish b hb
  simpa [limitedCapability, credence_learned_self, credence_learned_opposite] using h

/-- Strict form for ordinary estimated power: a belief that charges the unlearned
memory or the opposite learned memory lies strictly below the right-belief capability,
and a belief that charges the unlearned memory or the right learned memory lies
strictly above the wrong-belief capability. -/
theorem estimatedPower_strict_bounds {α : ℝ} (hα : 0 < α) (wish : Bool)
    (b : FinDist ℝ RobotMemory) (hb : b.IsProb) :
    (b.Charges .unlearned ∨ b.Charges (.learned (!wish)) →
      estimatedPower α wish b < capability α wish (.learned wish)) ∧
    (b.Charges .unlearned ∨ b.Charges (.learned wish) →
      capability α wish (.learned (!wish)) < estimatedPower α wish b) := by
  rw [estimatedPower_eq_expect]
  constructor
  · intro hbelow
    have h := capFormula_expect_strict_bounds hα zero_lt_one wish b hb hbelow
    simpa [capability, credence_learned_self] using h
  · intro habove
    have h := capFormula_le_expect_strict hα zero_lt_one wish b hb habove
    simpa [capability, credence_learned_opposite] using h

/-- Strict form for limited estimated power, with the same charge conditions. -/
theorem estimatedLimitedPower_strict_bounds {α β : ℝ} (hα : 0 < α) (wish : Bool)
    (b : FinDist ℝ RobotMemory) (hb : b.IsProb) :
    (b.Charges .unlearned ∨ b.Charges (.learned (!wish)) →
      estimatedLimitedPower α β wish b < limitedCapability α β wish (.learned wish)) ∧
    (b.Charges .unlearned ∨ b.Charges (.learned wish) →
      limitedCapability α β wish (.learned (!wish)) < estimatedLimitedPower α β wish b) := by
  rw [estimatedLimitedPower_eq_expect]
  have hc : 0 < Real.exp (-(2 * β)) := Real.exp_pos _
  constructor
  · intro hbelow
    have h := capFormula_expect_strict_bounds hα hc wish b hb hbelow
    simpa [limitedCapability, credence_learned_self] using h
  · intro habove
    have h := capFormula_le_expect_strict hα hc wish b hb habove
    simpa [limitedCapability, credence_learned_opposite] using h

end SafeAgents.RoughJoinedStrands

/-! ### General comparison theorems for the rule within limits

These are the general one-step comparison lemmas suggested by the joined model: a
clean action meeting every target suppresses every other action, with an explicit
exponential factor, and the suppression is strict when assistance does not favour the
other action and the other action has a positive shortfall in a positive coordinate.
-/

namespace SafeAgents.RoughJoinedStrands

open SafeAgents.Constrained
open SafeAgents.Constrained.SoftAssist

/-- The weight of a reading under the several-constraint rule, with no surplus rewards. -/
theorem severalWeight_data (t : Targets) (α : ℝ) (b : Constraint → ℝ) (x : Reading) :
    severalWeight t.levels α b 0 x.data =
      Real.exp (α * x.assist - ∑ i, b i * loss t x i) := by
  unfold severalWeight loss shortfall Reading.data
  simp only [Pi.zero_apply, zero_mul, zero_sub, Finset.sum_neg_distrib]
  ring_nf

/-- The probability of an available action under the rule within limits, written with the
explicit Luce weight. -/
theorem law_eq_exp {A : Type} (t : Targets) (α : ℝ) (b : Constraint → ℝ)
    {l : List A} (hn : l.Nodup) (x : A → Reading) {a : A} (ha : a ∈ l) :
    law t α b l x a =
      Real.exp (α * (x a).assist - ∑ i, b i * loss t (x a) i) /
        (l.map fun c => Real.exp (α * (x c).assist - ∑ i, b i * loss t (x c) i)).sum := by
  unfold law severalRule
  rw [actProb_luceRule (severalWeight t.levels α b 0) hn (fun a => (x a).data) ha]
  have hmap : (l.map fun c => severalWeight t.levels α b 0 (x c).data) =
      (l.map fun c => Real.exp (α * (x c).assist - ∑ i, b i * loss t (x c) i)) := by
    exact List.map_congr_left (fun c _ => severalWeight_data t α b (x c))
  rw [severalWeight_data t α b (x a), hmap]

/-- Every available action has positive probability under the rule within limits. -/
theorem law_pos {A : Type} (t : Targets) (α : ℝ) (b : Constraint → ℝ)
    {l : List A} (hn : l.Nodup) (x : A → Reading) {a : A} (ha : a ∈ l) :
    0 < law t α b l x a := by
  rw [law_eq_exp t α b hn x ha]
  apply div_pos (Real.exp_pos _)
  apply List.sum_pos
  · intro y hy
    rw [List.mem_map] at hy
    obtain ⟨c, -, rfl⟩ := hy
    exact Real.exp_pos _
  · intro hnil
    have hmem : Real.exp (α * (x a).assist - ∑ i, b i * loss t (x a) i) ∈
        l.map fun c => Real.exp (α * (x c).assist - ∑ i, b i * loss t (x c) i) :=
      List.mem_map.mpr ⟨a, ha, rfl⟩
    rw [hnil] at hmem
    exact List.not_mem_nil hmem

/-- The ratio of two probabilities under the rule within limits, as an exponential of the
difference of assistance and the weighted shortfalls. -/
theorem law_div_law {A : Type} (t : Targets) (α : ℝ) (b : Constraint → ℝ)
    {l : List A} (hn : l.Nodup) (x : A → Reading) {a a' : A}
    (ha : a ∈ l) (ha' : a' ∈ l) :
    law t α b l x a / law t α b l x a' =
      Real.exp (α * ((x a).assist - (x a').assist) -
        ∑ i, b i * (loss t (x a) i - loss t (x a') i)) := by
  have h1 := law_eq_exp t α b hn x ha
  have h2 := law_eq_exp t α b hn x ha'
  have hpos := law_pos t α b hn x ha'
  have h2pos : 0 < Real.exp (α * (x a').assist - ∑ i, b i * loss t (x a') i) :=
    Real.exp_pos _
  have hsum : (∑ i, b i * (loss t (x a) i - loss t (x a') i))
      = (∑ i, b i * loss t (x a) i) - (∑ i, b i * loss t (x a') i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [h1, h2]
  have hWpos : 0 < (l.map fun c =>
      Real.exp (α * (x c).assist - ∑ i, b i * loss t (x c) i)).sum := by
    apply List.sum_pos
    · intro y hy
      rw [List.mem_map] at hy
      obtain ⟨c, -, rfl⟩ := hy
      exact Real.exp_pos _
    · intro hnil
      have hmem : Real.exp (α * (x a').assist - ∑ i, b i * loss t (x a') i) ∈
          l.map fun c => Real.exp (α * (x c).assist - ∑ i, b i * loss t (x c) i) :=
        List.mem_map.mpr ⟨a', ha', rfl⟩
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
  have hWne : (l.map fun c =>
      Real.exp (α * (x c).assist - ∑ i, b i * loss t (x c) i)).sum ≠ 0 := ne_of_gt hWpos
  field_simp [hWne, ne_of_gt h2pos]
  rw [← Real.exp_add]
  congr 1
  rw [hsum]
  ring

/-- A clean action (one that meets every target) against any other action: for each
constraint `i`, the rule within limits puts at most the factor
`exp (α (assist a − assist a₀) − b i · loss i a)` on `a`. -/
theorem law_le_law_clean {A : Type} (t : Targets) (α : ℝ) {b : Constraint → ℝ}
    {l : List A} (hn : l.Nodup) (x : A → Reading) {a a₀ : A} (ha : a ∈ l) (ha₀ : a₀ ∈ l)
    (hsafe : ∀ i, t.levels i ≤ (x a₀).levels i)
    (i : Constraint) (hb : ∀ j, 0 ≤ b j) :
    law t α b l x a ≤
      law t α b l x a₀ * Real.exp (α * ((x a).assist - (x a₀).assist) - b i * loss t (x a) i) := by
  have hratio := law_div_law t α b hn x ha ha₀
  have hloss0 : ∀ j, loss t (x a₀) j = 0 := by
    intro j
    unfold loss shortfall
    rw [max_eq_left]
    linarith [hsafe j]
  have hsum_le : b i * loss t (x a) i ≤ ∑ j, b j * loss t (x a) j := by
    apply Finset.single_le_sum (f := fun j => b j * loss t (x a) j)
    · intro j _
      exact mul_nonneg (hb j) (by unfold loss shortfall; exact le_max_left _ _)
    · exact Finset.mem_univ i
  have hexp : Real.exp (α * ((x a).assist - (x a₀).assist) -
        ∑ j, b j * (loss t (x a) j - loss t (x a₀) j)) ≤
      Real.exp (α * ((x a).assist - (x a₀).assist) - b i * loss t (x a) i) := by
    apply Real.exp_le_exp.mpr
    have : ∑ j, b j * (loss t (x a) j - loss t (x a₀) j) = ∑ j, b j * loss t (x a) j := by
      simp [hloss0]
    linarith
  have hratio_le : law t α b l x a / law t α b l x a₀ ≤
      Real.exp (α * ((x a).assist - (x a₀).assist) - b i * loss t (x a) i) := by
    rw [hratio]; exact hexp
  have hpos₀ := law_pos t α b hn x ha₀
  calc law t α b l x a = (law t α b l x a / law t α b l x a₀) * law t α b l x a₀ := by
        field_simp [ne_of_gt hpos₀]
    _ ≤ Real.exp (α * ((x a).assist - (x a₀).assist) - b i * loss t (x a) i) *
          law t α b l x a₀ := mul_le_mul_of_nonneg_right hratio_le (le_of_lt hpos₀)
    _ = law t α b l x a₀ * Real.exp (α * ((x a).assist - (x a₀).assist) - b i * loss t (x a) i) := by
        ring

/-- If in addition the other action offers no more assistance, and it falls short of the
target in one constraint by a positive amount under a positive strength, then the rule within
limits makes it strictly less probable than the clean action. -/
theorem law_lt_law_clean {A : Type} (t : Targets) (α : ℝ) {b : Constraint → ℝ}
    {l : List A} (hn : l.Nodup) (x : A → Reading) {a a₀ : A} (ha : a ∈ l) (ha₀ : a₀ ∈ l)
    (hsafe : ∀ i, t.levels i ≤ (x a₀).levels i)
    (hα : 0 ≤ α) (i : Constraint) (hbi : 0 < b i) (hb : ∀ j, 0 ≤ b j)
    (hassist : (x a).assist ≤ (x a₀).assist) (hloss : 0 < loss t (x a) i) :
    law t α b l x a < law t α b l x a₀ := by
  have hratio := law_div_law t α b hn x ha ha₀
  have hloss0 : ∀ j, loss t (x a₀) j = 0 := by
    intro j
    unfold loss shortfall
    rw [max_eq_left]
    linarith [hsafe j]
  have hsum_eq : (∑ j, b j * (loss t (x a) j - loss t (x a₀) j))
      = ∑ j, b j * loss t (x a) j := by simp [hloss0]
  have hsum_pos : b i * loss t (x a) i ≤ ∑ j, b j * loss t (x a) j := by
    apply Finset.single_le_sum (f := fun j => b j * loss t (x a) j)
    · intro j _
      exact mul_nonneg (hb j) (by unfold loss shortfall; exact le_max_left _ _)
    · exact Finset.mem_univ i
  have hb_loss_pos : 0 < b i * loss t (x a) i := mul_pos hbi hloss
  have hdiff_nonpos : α * ((x a).assist - (x a₀).assist) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos hα
    linarith
  have hexp_lt : Real.exp (α * ((x a).assist - (x a₀).assist) -
        ∑ j, b j * (loss t (x a) j - loss t (x a₀) j)) < 1 := by
    rw [hsum_eq, ← Real.exp_zero]
    apply Real.exp_lt_exp.mpr
    linarith
  have hratio_lt : law t α b l x a / law t α b l x a₀ < 1 := by
    rw [hratio]; exact hexp_lt
  have hpos₀ := law_pos t α b hn x ha₀
  have : law t α b l x a = (law t α b l x a / law t α b l x a₀) * law t α b l x a₀ := by
    field_simp [ne_of_gt hpos₀]
  rw [this]
  have := mul_lt_mul_of_pos_right hratio_lt hpos₀
  simpa using this

end SafeAgents.RoughJoinedStrands


/-! ### Belief-range theorems for the published individual power

These extend the arbitrary-belief range theorem to the published singleton individual-power
metric `log₂ (C^ζ)` of the same capability.  The expectation bounds are the same `FinDist`
lemmas; monotonicity of the individual-power formula transfers them to the logarithmic
coordinate. -/

namespace SafeAgents.RoughJoinedStrands

/-- The published singleton individual power is monotone in the person's credence. -/
theorem personIndividualPower_mono {ζ α : ℝ} (hζ : 0 < ζ) (hα : 0 < α)
    {wish : Bool} {m n : RobotMemory} (h : credence wish m ≤ credence wish n) :
    personIndividualPower ζ α wish m ≤ personIndividualPower ζ α wish n := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact le_of_lt (personIndividualPower_strictMono hζ hα hlt)
  · unfold personIndividualPower capability
    rw [heq]

/-- The limited singleton individual power is monotone in the person's credence. -/
theorem limitedPersonIndividualPower_mono {ζ α β : ℝ} (hζ : 0 < ζ) (hα : 0 < α)
    {wish : Bool} {m n : RobotMemory} (h : credence wish m ≤ credence wish n) :
    limitedPersonIndividualPower ζ α β wish m ≤ limitedPersonIndividualPower ζ α β wish n := by
  rcases lt_or_eq_of_le h with hlt | heq
  · exact le_of_lt (limitedPersonIndividualPower_strictMono hζ hα hlt)
  · unfold limitedPersonIndividualPower limitedCapability
    rw [heq]

/-- Estimated published individual power is an expectation of the point individual power. -/
theorem estimatedPersonIndividualPower_eq_expect (ζ α : ℝ) (wish : Bool)
    (b : FinDist ℝ RobotMemory) :
    estimatedPersonIndividualPower ζ α wish b =
      b.expect (fun memory => personIndividualPower ζ α wish memory) := rfl

/-- Estimated limited published individual power is an expectation of the point value. -/
theorem estimatedLimitedPersonIndividualPower_eq_expect (ζ α β : ℝ) (wish : Bool)
    (b : FinDist ℝ RobotMemory) :
    estimatedLimitedPersonIndividualPower ζ α β wish b =
      b.expect (fun memory => limitedPersonIndividualPower ζ α β wish memory) := rfl

/-- **Belief-range theorem for the published individual power.**  For every probability
belief about the robot's memory, the person's estimated singleton individual power lies
between the wrong-belief value and the right-belief value. -/
theorem estimatedPersonIndividualPower_bounds {ζ α : ℝ} (hζ : 0 < ζ) (hα : 0 < α)
    (wish : Bool) (b : FinDist ℝ RobotMemory) (hb : b.IsProb) :
    estimatedPersonIndividualPower ζ α wish (FinDist.pure (.learned (!wish))) ≤
        estimatedPersonIndividualPower ζ α wish b ∧
      estimatedPersonIndividualPower ζ α wish b ≤
        estimatedPersonIndividualPower ζ α wish (FinDist.pure (.learned wish)) := by
  constructor
  · rw [estimatedPersonIndividualPower_pure, estimatedPersonIndividualPower_eq_expect]
    apply FinDist.le_expect_of_isProb hb
    intro memory
    apply personIndividualPower_mono hζ hα
    rw [credence_learned_opposite]
    exact (credence_mem_Icc wish memory).1
  · rw [estimatedPersonIndividualPower_pure, estimatedPersonIndividualPower_eq_expect]
    apply FinDist.expect_le_of_isProb hb
    intro memory
    apply personIndividualPower_mono hζ hα
    rw [credence_learned_self]
    exact (credence_mem_Icc wish memory).2

/-- **Strict belief-range theorem for the published individual power.**  A belief that charges
the unlearned memory or the opposite memory lies strictly below the right-belief value, and a
belief that charges the unlearned memory or the right memory lies strictly above the
wrong-belief value. -/
theorem estimatedPersonIndividualPower_strict_bounds {ζ α : ℝ} (hζ : 0 < ζ) (hα : 0 < α)
    (wish : Bool) (b : FinDist ℝ RobotMemory) (hb : b.IsProb) :
    (b.Charges .unlearned ∨ b.Charges (.learned (!wish)) →
      estimatedPersonIndividualPower ζ α wish b <
        estimatedPersonIndividualPower ζ α wish (FinDist.pure (.learned wish))) ∧
    (b.Charges .unlearned ∨ b.Charges (.learned wish) →
      estimatedPersonIndividualPower ζ α wish (FinDist.pure (.learned (!wish))) <
        estimatedPersonIndividualPower ζ α wish b) := by
  constructor
  · intro hbelow
    rw [estimatedPersonIndividualPower_pure, estimatedPersonIndividualPower_eq_expect]
    have hf : ∀ memory, personIndividualPower ζ α wish memory ≤
        personIndividualPower ζ α wish (.learned wish) := fun memory => by
      apply personIndividualPower_mono hζ hα
      rw [credence_learned_self]
      exact (credence_mem_Icc wish memory).2
    rcases hbelow with h | h
    · apply FinDist.expect_lt_of_isProb hb hf h
      apply personIndividualPower_strictMono hζ hα
      rw [credence_unlearned, credence_learned_self]
      norm_num
    · apply FinDist.expect_lt_of_isProb hb hf h
      apply personIndividualPower_strictMono hζ hα
      rw [credence_learned_opposite, credence_learned_self]
      norm_num
  · intro habove
    rw [estimatedPersonIndividualPower_pure, estimatedPersonIndividualPower_eq_expect]
    have hf : ∀ memory, personIndividualPower ζ α wish (.learned (!wish)) ≤
        personIndividualPower ζ α wish memory := fun memory => by
      apply personIndividualPower_mono hζ hα
      rw [credence_learned_opposite]
      exact (credence_mem_Icc wish memory).1
    rcases habove with h | h
    · apply FinDist.lt_expect_of_isProb hb hf h
      apply personIndividualPower_strictMono hζ hα
      rw [credence_learned_opposite, credence_unlearned]
      norm_num
    · apply FinDist.lt_expect_of_isProb hb hf h
      apply personIndividualPower_strictMono hζ hα
      rw [credence_learned_opposite, credence_learned_self]
      norm_num

/-- **Belief-range theorem for the limited published individual power.**  The same range holds
for every real strength of the steerability and responsibility limits. -/
theorem estimatedLimitedPersonIndividualPower_bounds {ζ α β : ℝ} (hζ : 0 < ζ) (hα : 0 < α)
    (wish : Bool) (b : FinDist ℝ RobotMemory) (hb : b.IsProb) :
    estimatedLimitedPersonIndividualPower ζ α β wish (FinDist.pure (.learned (!wish))) ≤
        estimatedLimitedPersonIndividualPower ζ α β wish b ∧
      estimatedLimitedPersonIndividualPower ζ α β wish b ≤
        estimatedLimitedPersonIndividualPower ζ α β wish (FinDist.pure (.learned wish)) := by
  constructor
  · rw [estimatedLimitedPersonIndividualPower_pure,
      estimatedLimitedPersonIndividualPower_eq_expect]
    apply FinDist.le_expect_of_isProb hb
    intro memory
    apply limitedPersonIndividualPower_mono hζ hα
    rw [credence_learned_opposite]
    exact (credence_mem_Icc wish memory).1
  · rw [estimatedLimitedPersonIndividualPower_pure,
      estimatedLimitedPersonIndividualPower_eq_expect]
    apply FinDist.expect_le_of_isProb hb
    intro memory
    apply limitedPersonIndividualPower_mono hζ hα
    rw [credence_learned_self]
    exact (credence_mem_Icc wish memory).2

/-- **Strict belief-range theorem for the limited published individual power.** -/
theorem estimatedLimitedPersonIndividualPower_strict_bounds {ζ α β : ℝ} (hζ : 0 < ζ)
    (hα : 0 < α) (wish : Bool) (b : FinDist ℝ RobotMemory) (hb : b.IsProb) :
    (b.Charges .unlearned ∨ b.Charges (.learned (!wish)) →
      estimatedLimitedPersonIndividualPower ζ α β wish b <
        estimatedLimitedPersonIndividualPower ζ α β wish (FinDist.pure (.learned wish))) ∧
    (b.Charges .unlearned ∨ b.Charges (.learned wish) →
      estimatedLimitedPersonIndividualPower ζ α β wish (FinDist.pure (.learned (!wish))) <
        estimatedLimitedPersonIndividualPower ζ α β wish b) := by
  constructor
  · intro hbelow
    rw [estimatedLimitedPersonIndividualPower_pure,
      estimatedLimitedPersonIndividualPower_eq_expect]
    have hf : ∀ memory, limitedPersonIndividualPower ζ α β wish memory ≤
        limitedPersonIndividualPower ζ α β wish (.learned wish) := fun memory => by
      apply limitedPersonIndividualPower_mono hζ hα
      rw [credence_learned_self]
      exact (credence_mem_Icc wish memory).2
    rcases hbelow with h | h
    · apply FinDist.expect_lt_of_isProb hb hf h
      apply limitedPersonIndividualPower_strictMono hζ hα
      rw [credence_unlearned, credence_learned_self]
      norm_num
    · apply FinDist.expect_lt_of_isProb hb hf h
      apply limitedPersonIndividualPower_strictMono hζ hα
      rw [credence_learned_opposite, credence_learned_self]
      norm_num
  · intro habove
    rw [estimatedLimitedPersonIndividualPower_pure,
      estimatedLimitedPersonIndividualPower_eq_expect]
    have hf : ∀ memory, limitedPersonIndividualPower ζ α β wish (.learned (!wish)) ≤
        limitedPersonIndividualPower ζ α β wish memory := fun memory => by
      apply limitedPersonIndividualPower_mono hζ hα
      rw [credence_learned_opposite]
      exact (credence_mem_Icc wish memory).1
    rcases habove with h | h
    · apply FinDist.lt_expect_of_isProb hb hf h
      apply limitedPersonIndividualPower_strictMono hζ hα
      rw [credence_learned_opposite, credence_unlearned]
      norm_num
    · apply FinDist.lt_expect_of_isProb hb hf h
      apply limitedPersonIndividualPower_strictMono hζ hα
      rw [credence_learned_opposite, credence_learned_self]
      norm_num

end SafeAgents.RoughJoinedStrands
