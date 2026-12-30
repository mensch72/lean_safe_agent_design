import RevealingGoals.Extras
import SafeAgents.Power.Axioms.PaperC
import SafeAgents.Power.Axioms.CountTree

/-!
# A deterministic play comparing the two counts

`notes/goal-free.md`, Section 18, second bullet. On the deterministic three-state chain
`0 → 1 → 2` over two rounds (`chainGame` in `RevealingGoals`, `chainModel` in the domain of the
published note), the goals are the singletons `{0}`, `{1}`, `{2}`, whose certificate times are
their hitting times `0`, `1`, `2`. Their capabilities are `1`, `γ`, `γ^2` on both sides:
`chainGame_capability` and `chain_paperC`. The published note's path count is
`1 + γ^ζ + (γ^2)^ζ` (`chain_n2Count`), which equals the sum of the `ζ`-th powers of the
capabilities (`chain_n2Count_eq_capabilitySum`), and the two powers agree:
`RevealingGoals.indPower ζ (chainGame.capability chainSat γ) = paperIP γ ζ`
(`chain_indPower_eq_paperIP`), with the numeric case `γ = 1/2`, `ζ = 2` giving `log₂ (21/16)`
(`chain_comparison_half_two`); `chain_paperIP_eq_logb_n2Count` says that `paperIP` is `log₂` of
the path count.
-/

open Finset
open scoped Classical

noncomputable section

namespace SafeAgents

namespace GoalFree

open SafeAgents RevealingGoals

/-- The deterministic successor on the chain (the value at the terminal state is immaterial). -/
def chainNext (x : Fin 3) : Fin 3 := if x = 0 then 1 else 2

/-- The RevealingGoals channel of the chain. -/
def chainκ (x : Fin 3) (_ : Unit) : FinProb (Fin 3) := pointMass (chainNext x)

/-- The unique action policy. -/
def chainπ : Fin 3 → FinProb Unit := fun _ => pointMass ()

/-- The two-round RevealingGoals game on `0 → 1 → 2`. -/
def chainGame : Game (Fin 3) Unit (Fin 3) 2 where
  κ := chainκ
  s₀ := 0
  prior := uniform (Fin 3)
  πh := fun _ => markovPolicy 0 chainπ

/-- The goal `g` is the set of courses that visit state `g`. -/
def chainSat (g : Fin 3) : Finset (Fin (2 + 1) → Fin 3) := reachSat (T := 2) {g} ∅

/-- The same play as a RoundModel, with singleton state goals. -/
def chainModel : RoundModel 1 (Fin 3) Unit Unit (Fin 3) ℝ where
  terminal x := decide (x = 2)
  robotMenu _ := [()]
  humanMenu _ _ := [()]
  trans x _ _ :=
    if x = 0 then FinDist.pure 1 else if x = 1 then FinDist.pure 2 else FinDist.zero
  rank x := if x = 0 then 2 else if x = 1 then 1 else 0
  goals _ := [0, 1, 2]
  target g x := decide (x = g)
  cond _ _ _ := FinDist.pure [()]
  joint _ := FinDist.pure [()]
  weight := countingWeight [0, 1, 2]

/-- The point mass on the unique joint action is a joint law. -/
theorem chainModel_isJoint :
    chainModel.toRoundForm.IsJoint (fun _ => FinDist.pure [()]) := by
  apply chainModel.toRoundForm.isJoint_pure_singleton (a := fun _ => ())
  intro x hx
  simp [chainModel]

/-- The chain model satisfies the RoundModel laws. -/
theorem chainModel_wf : chainModel.WF := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨by simp [chainModel], by simp [chainModel]⟩
  · intro x hx h
    exact ⟨by simp [chainModel], by simp [chainModel]⟩
  · intro x hx ar har as has
    fin_cases x <;> simp [chainModel] at hx ⊢
    all_goals exact FinDist.isProb_pure _
  · intro x hx ar har as has y hy
    fin_cases x
    · have hy' : (FinDist.pure (K := ℝ) (1 : Fin 3)).Charges y := by
        simpa [chainModel] using hy
      obtain rfl := FinDist.Charges.of_pure hy'
      decide
    · have hy' : (FinDist.pure (K := ℝ) (2 : Fin 3)).Charges y := by
        simpa [chainModel] using hy
      obtain rfl := FinDist.Charges.of_pure hy'
      decide
    · simp [chainModel] at hx
  · intro h
    simp [chainModel]
  · intro h g hg
    simpa [chainModel] using chainModel_isJoint
  · simpa [chainModel] using chainModel_isJoint
  · intro h x
    refine ⟨x, ?_, ?_⟩
    · fin_cases x <;> simp [chainModel]
    · simp [chainModel]

/-- The unique robot policy is admissible. -/
theorem chainRobot_isPolicy : IsPolicy chainModel.robotMenu (unitPolicy (K := ℝ)) := by
  apply unitPolicy_isPolicy
  intro x
  simp [chainModel]

/-- The goals are precisely the singletons of all three states. -/
theorem chainModel_singletonGoals : chainModel.SingletonGoals := by
  intro h
  constructor
  · intro g hg
    refine ⟨g, fun s => ?_⟩
    simp [chainModel]
  · intro t
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · fin_cases t <;> simp [chainModel]
    · intro s
      simp [chainModel]
    · rintro g ⟨hg, hgt⟩
      exact (hgt g).1 (by simp [chainModel])

/-- The one-step law under every goal is the deterministic successor law. -/
theorem chain_stepLaw (g x : Fin 3) (hx : x ≠ 2) :
    chainModel.stepLaw (unitPolicy (K := ℝ)) (chainModel.cond 0 g) x =
      FinDist.pure (chainNext x) := by
  fin_cases x <;> simp [RoundForm.stepLaw, chainModel, unitPolicy, FinDist.bind,
    FinDist.pure, chainNext] at hx ⊢

/-- The successor relation of the chain. -/
theorem chain_isChild {x y : Fin 3} :
    chainModel.IsChild x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := by
  constructor
  · rintro ⟨hx, ar, har, as, has, hy⟩
    fin_cases x
    · left
      have hy' : (FinDist.pure (K := ℝ) (1 : Fin 3)).Charges y := by
        simpa [chainModel] using hy
      exact ⟨rfl, FinDist.Charges.of_pure hy'⟩
    · right
      have hy' : (FinDist.pure (K := ℝ) (2 : Fin 3)).Charges y := by
        simpa [chainModel] using hy
      exact ⟨rfl, FinDist.Charges.of_pure hy'⟩
    · simp [chainModel] at hx
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨rfl, (), by simp [chainModel], [()], ?_, ?_⟩
      · exact ⟨rfl, by simp [chainModel, RoundForm.OkPrefix]⟩
      · simpa [chainModel] using FinDist.charges_pure (1 : Fin 3)
    · refine ⟨rfl, (), by simp [chainModel], [()], ?_, ?_⟩
      · exact ⟨rfl, by simp [chainModel, RoundForm.OkPrefix]⟩
      · simpa [chainModel] using FinDist.charges_pure (2 : Fin 3)

/-- The children of the three states. -/
theorem chain_children_zero : chainModel.children 0 = {1} := by
  ext y
  simp [RoundModel.mem_children, chain_isChild]

theorem chain_children_one : chainModel.children 1 = {2} := by
  ext y
  simp [RoundModel.mem_children, chain_isChild]

theorem chain_children_two : chainModel.children 2 = ∅ := by
  ext y
  simp [RoundModel.mem_children, chain_isChild]

/-- From state `1`, the only continuation is `[2]`. -/
theorem chain_restLawAux_one (g : Fin 3) :
    RoundForm.restLawAux chainModel.toRoundForm (unitPolicy (K := ℝ))
      (chainModel.cond 0 g) 1 1 = FinDist.pure [2] := by
  simp only [RoundForm.restLawAux, show chainModel.terminal 1 = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  rw [chain_stepLaw g 1 (by decide)]
  ext1
  simp [FinDist.bind, FinDist.pure, FinDist.map, chainNext]

/-- From the root, the trajectory law is the point mass on `[1, 2]`. -/
theorem chain_restLaw_root (g : Fin 3) :
    chainModel.restLaw (unitPolicy (K := ℝ)) (chainModel.cond 0 g) 0 =
      FinDist.pure [1, 2] := by
  show RoundForm.restLawAux chainModel.toRoundForm (unitPolicy (K := ℝ))
    (chainModel.cond 0 g) 2 0 = FinDist.pure [1, 2]
  rw [RoundForm.restLawAux]
  simp only [show chainModel.terminal 0 = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  rw [chain_stepLaw g 0 (by decide)]
  change (FinDist.pure (1 : Fin 3)).bind _ = _
  ext1
  simp [FinDist.bind, FinDist.pure, FinDist.map, chain_restLawAux_one]

/-- The aim probability of the first edge is one. -/
theorem chain_aimProb_zero_one :
    chainModel.aimProb (unitPolicy (K := ℝ)) 0 0 1 = 1 := by
  rw [RoundModel.aimProb_eq chainModel_singletonGoals (g := 1)
    (by simp [chainModel]) (by intro s; simp [chainModel])]
  rw [chain_stepLaw 1 0 (by decide)]
  rw [FinDist.toFinsupp_pure]
  simp [Meas.pure, chainNext]

/-- The aim probability of the second edge is one. -/
theorem chain_aimProb_one_two :
    chainModel.aimProb (unitPolicy (K := ℝ)) 0 1 2 = 1 := by
  rw [RoundModel.aimProb_eq chainModel_singletonGoals (g := 2)
    (by simp [chainModel]) (by intro s; simp [chainModel])]
  rw [chain_stepLaw 2 1 (by decide)]
  rw [FinDist.toFinsupp_pure]
  simp [Meas.pure, chainNext]

/-- Depth/probability pairs at the terminal state. -/
theorem chain_depthProbs_two :
    chainModel.depthProbs (unitPolicy (K := ℝ)) 0 2 = {(0, 1)} := by
  rw [RoundModel.depthProbs_eq chainModel_wf.form]
  simp [chain_children_two]

/-- Depth/probability pairs at state `1`: the state itself and state `2` one step later. -/
theorem chain_depthProbs_one :
    chainModel.depthProbs (unitPolicy (K := ℝ)) 0 1 = {(0, 1), (1, 1)} := by
  rw [RoundModel.depthProbs_eq chainModel_wf.form]
  simp [chain_children_one, chain_depthProbs_two, chain_aimProb_one_two]

/-- Depth/probability pairs at the root: depths `0`, `1`, and `2`, all with probability one. -/
theorem chain_depthProbs_zero :
    chainModel.depthProbs (unitPolicy (K := ℝ)) 0 0 =
      {(0, 1), (1, 1), (2, 1)} := by
  rw [RoundModel.depthProbs_eq chainModel_wf.form]
  simp [chain_children_zero, chain_depthProbs_one, chain_aimProb_zero_one]

/-- The path count on the chain is `1 + γ^ζ + (γ^2)^ζ`. -/
theorem chain_n2Count (γ ζ : ℝ) (hγ : 0 ≤ γ) :
    (n2Count γ ζ).val chainModel (unitPolicy (K := ℝ)) 0 0 =
      1 + γ ^ ζ + (γ ^ 2) ^ ζ := by
  rw [n2Count_eq_depthProbs ζ hγ chainModel_wf chainRobot_isPolicy 0 0,
    chain_depthProbs_zero]
  norm_num
  ring

/-- The Paper capability of goal `g` is the discount at its hitting depth `g.val`. -/
theorem chain_paperC (γ : ℝ) (g : Fin 3) :
    (paperC γ).val chainModel (unitPolicy (K := ℝ)) 0 g 0 = γ ^ g.val := by
  rw [paperC_val, chain_restLaw_root]
  fin_cases g <;> norm_num [FinDist.expect_pure, limitIHit, chainModel, List.findIdx?_cons]

/-- The RevealingGoals capability of goal `g` is also `γ ^ g.val`. -/
theorem chainGame_capability (γ : ℝ) (g : Fin 3) :
    chainGame.capability chainSat γ g = γ ^ g.val := by
  rw [Game.capability_eq_sum_discCert]
  change (∑ ξ, ((roll chainκ 0 (markovPolicy (T := 2) 0 chainπ)).map
    (fun ax => Game.trajOf 0 ax.2)).p ξ *
      discCert γ (reachSat (T := 2) {g} ∅) ξ) = γ ^ g.val
  rw [capability_eq_capRec chainκ 0 chainπ {g} ∅ γ]
  fin_cases g <;> norm_num [capRec, chainκ, chainπ, pointMass, chainNext, Fin.sum_univ_three]
  ring

/-- **The path count and the capabilities of the three singleton goals** on the chain: the path
count `n2Count γ ζ` equals `∑_g C_g^ζ`, where `C_g = γ^(g.val)` is the `RevealingGoals`
capability of the goal "visit `g`". -/
theorem chain_n2Count_eq_capabilitySum (γ ζ : ℝ) (hγ : 0 ≤ γ) :
    (n2Count γ ζ).val chainModel (unitPolicy (K := ℝ)) 0 0 =
      ∑ g : Fin 3, (chainGame.capability chainSat γ g) ^ ζ := by
  rw [chain_n2Count γ ζ hγ, Fin.sum_univ_three]
  rw [chainGame_capability γ 0, chainGame_capability γ 1, chainGame_capability γ 2]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]

/-- **The path count and the published note's individual power** on the chain: `paperIP γ ζ` is
`log₂ (1 + γ^ζ + (γ^2)^ζ)`. -/
theorem chain_paperIP_value (γ ζ : ℝ) :
    (paperIP γ ζ).val chainModel (unitPolicy (K := ℝ)) 0 0 =
      Real.logb 2 (1 + γ ^ ζ + (γ ^ 2) ^ ζ) := by
  show Real.logb 2 (((chainModel.goals 0).map fun g =>
    ((paperC γ).val chainModel (unitPolicy (K := ℝ)) 0 g 0) ^ ζ).sum) = _
  rw [show chainModel.goals 0 = [0, 1, 2] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [chain_paperC γ 0, chain_paperC γ 1, chain_paperC γ 2]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]
  ring_nf

/-- **`paperIP` is the logarithm of the path count on the chain**: `paperIP γ ζ` is
`log₂` of `n2Count γ ζ`. -/
theorem chain_paperIP_eq_logb_n2Count (γ ζ : ℝ) (hγ : 0 ≤ γ) :
    (paperIP γ ζ).val chainModel (unitPolicy (K := ℝ)) 0 0 =
      Real.logb 2 ((n2Count γ ζ).val chainModel (unitPolicy (K := ℝ)) 0 0) := by
  rw [chain_paperIP_value, chain_n2Count γ ζ hγ]

/-- **A comparison of the two counts on one play**: on the deterministic chain `0 → 1 → 2` the
`RevealingGoals` power `indPower ζ (chainGame.capability chainSat γ)` equals the published note's
individual power `paperIP γ ζ` (with the goals as the three singleton state goals, whose
certificate times are their hitting times). -/
theorem chain_indPower_eq_paperIP (γ ζ : ℝ) (hγ : 0 ≤ γ) :
    RevealingGoals.indPower ζ (chainGame.capability chainSat γ) =
      (paperIP γ ζ).val chainModel (unitPolicy (K := ℝ)) 0 0 := by
  unfold RevealingGoals.indPower
  rw [chain_paperIP_value γ ζ]
  congr 1
  rw [← chain_n2Count_eq_capabilitySum γ ζ hγ, chain_n2Count γ ζ hγ]

/-- **The numeric case `γ = 1/2`, `ζ = 2`** of the comparison: both powers are `log₂ (21/16)`. -/
theorem chain_comparison_half_two :
    RevealingGoals.indPower 2 (chainGame.capability chainSat (1 / 2)) =
      Real.logb 2 (21 / 16) := by
  rw [chain_indPower_eq_paperIP (1 / 2) 2 (by norm_num), chain_paperIP_value]
  norm_num [Real.rpow_two]

end GoalFree

end SafeAgents
