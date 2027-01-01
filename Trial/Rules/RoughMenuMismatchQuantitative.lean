import Trial.Rules.RoughMenuMismatch
import Trial.Rules.RoughMatchedMenus

/-!
# Quantitative consequences of different robot menus

The explicit `model c` / `world c` hierarchies have exactly the same non-menu data.
Their start menus are disjoint, so `NearOtherActions` holds with zero error, while
their one-step long-term levels can be arbitrarily far apart.
-/

namespace SafeAgents.RoughMenu

open Hierarchy Constrained Finset
open SafeAgents SafeAgents.Rough

/-- Reflexivity at zero error, without a nonnegativity assumption. -/
theorem upto_zero_refl (x : ℝ) : Upto 0 x x := by
  simp [Upto]

/-- The explicit model and world have zero non-menu error, including at their disjoint
start menus. -/
theorem model_world_nearOtherActions (c : ℝ) :
    NearOtherActions (model c) (world c) 0 0 where
  par := rfl
  humans := rfl
  hand_none _ := Iff.rfl
  hand_law s μ μ' hμ hμ' := by
    have e : (world c).base.hand s = (model c).base.hand s := rfl
    rw [e, hμ] at hμ'
    have h : μ = μ' := Option.some.inj hμ'
    subst μ'
    intro a
    simpa [model, menuHier] using (upto_zero_refl (μ a))
  terminal _ _ := rfl
  ways _ _ _ := rfl
  volume _ _ _ := rfl
  aim _ _ _ _ _ := by
    exact upto_zero_refl _
  move _ _ _ _ _ _ _ _ _ _ := by
    exact upto_zero_refl _
  land _ _ _ _ _ _ _ _ := by
    exact upto_zero_refl _
  edgeV _ _ := by
    simp [Upto, model, world, menuHier]
  edgeVL _ := by
    simp [Upto, model, world, menuHier]

/-- The deterministic policy supported on a supplied singleton menu. -/
def menuPolicy (menu : State → Finset Bool) : Situation → Bool → ℝ
  | [], _ => 0
  | ix :: _, a => if a ∈ menu ix.2 then 1 else 0

/-- The model policy chooses `false`; the world policy chooses `true` at the start. -/
def modelPolicy : Situation → Bool → ℝ := menuPolicy modelMenu

def worldPolicy : Situation → Bool → ℝ := menuPolicy worldMenu

/-- A policy supported on singleton menus is the unique soft-rule policy. -/
theorem menuPolicy_consistent (c : ℝ) (menu : State → Finset Bool)
    (hmenu : ∀ x, ∃ b, menu x = {b}) :
    (menuHier c menu).Consistent (menuPolicy menu) := by
  rw [consistent_iff_soft]
  intro s hs a
  cases s with
  | nil => exact absurd hs.2 (by simp [Hierarchy.atEdge])
  | cons ix up =>
    rcases ix with ⟨i, x⟩
    cases i
    obtain ⟨b, hb⟩ := hmenu x
    rw [show (menuHier c menu).base.menuAt ((⟨(), x⟩ : Σ _ : Unit, State) :: up) =
      menu x from rfl, hb]
    by_cases h : a = b <;>
      simp [menuPolicy, hb, softRule, h, (Real.rpow_pos_of_pos two_pos _).ne']

/-- The model and world menus are singletons. -/
theorem modelMenu_singleton (x : State) : ∃ b, modelMenu x = {b} := by
  exact ⟨false, by cases x <;> rfl⟩

theorem worldMenu_singleton (x : State) : ∃ b, worldMenu x = {b} := by
  refine ⟨if x = .start then true else false, ?_⟩
  cases x <;> rfl

/-- The canonical policies are consistent with the robot's soft rule. -/
theorem modelPolicy_consistent (c : ℝ) : (model c).Consistent modelPolicy := by
  exact menuPolicy_consistent c modelMenu modelMenu_singleton

theorem worldPolicy_consistent (c : ℝ) : (world c).Consistent worldPolicy := by
  exact menuPolicy_consistent c worldMenu worldMenu_singleton

/-- Consistent policies are lawful. -/
theorem modelPolicy_laws (c : ℝ) : (model c).Laws modelPolicy :=
  consistent_laws (model_ok c) (modelPolicy_consistent c)

theorem worldPolicy_laws (c : ℝ) : (world c).Laws worldPolicy :=
  consistent_laws (world_ok c) (worldPolicy_consistent c)

/-- The long-term count at the harmful terminal state is `c`. -/
theorem vl_bad (c : ℝ) (menu : State → Finset Bool) (p : Situation → Bool → ℝ) :
    (menuHier c menu).VL p (sit .bad) = c := by
  have he : (menuHier c menu).base.atEdge (sit .bad) = true := by
    simp [Hierarchy.atEdge, menuHier, sit, terminal]
  rw [OpenHier.VL_edge p (sit_hand c menu .bad) he]
  simp [menuHier, edgeValue, sit]

/-- The long-term count at the good terminal state is `1`. -/
theorem vl_good (c : ℝ) (menu : State → Finset Bool) (p : Situation → Bool → ℝ) :
    (menuHier c menu).VL p (sit .good) = 1 := by
  have he : (menuHier c menu).base.atEdge (sit .good) = true := by
    simp [Hierarchy.atEdge, menuHier, sit, terminal]
  rw [OpenHier.VL_edge p (sit_hand c menu .good) he]
  simp [menuHier, edgeValue, sit]

/-- One harmful move gives the model start count `c`. -/
theorem model_vl_start (c : ℝ) :
    (model c).VL modelPolicy (sit .start) = c := by
  change (model c).VL modelPolicy ((⟨(), .start⟩ : Σ _ : Unit, State) :: []) = c
  have hmenu : ((model c).base.model ()).robotMenu .start = {false} := rfl
  have hmove : ((model c).base.model ()).moveLawOf .start false =
      Meas.pure ((0 : ℝ), .bad) := rfl
  have hp : modelPolicy ((⟨(), .start⟩ : Σ _ : Unit, State) :: []) false = 1 := by
    simp [modelPolicy, menuPolicy, modelMenu]
  rw [OpenHier.VL_move (model_ok c) modelPolicy (sit_hand c modelMenu .start)
    (by simp [model, menuHier, terminal])]
  rw [hmenu, Finset.sum_singleton, hp, hmove, Meas.expect_pure]
  simp only [stayExp, expFactor, mul_zero, neg_zero, Real.exp_zero, sub_self,
    zero_div, zero_add, one_mul]
  change (model c).VL modelPolicy (sit .bad) = c
  exact vl_bad c modelMenu modelPolicy

/-- One good move gives the world start count `1`. -/
theorem world_vl_start (c : ℝ) :
    (world c).VL worldPolicy (sit .start) = 1 := by
  change (world c).VL worldPolicy ((⟨(), .start⟩ : Σ _ : Unit, State) :: []) = 1
  have hmenu : ((world c).base.model ()).robotMenu .start = {true} := rfl
  have hmove : ((world c).base.model ()).moveLawOf .start true =
      Meas.pure ((0 : ℝ), .good) := rfl
  have hp : worldPolicy ((⟨(), .start⟩ : Σ _ : Unit, State) :: []) true = 1 := by
    simp [worldPolicy, menuPolicy, worldMenu]
  rw [OpenHier.VL_move (world_ok c) worldPolicy (sit_hand c worldMenu .start)
    (by simp [world, menuHier, terminal])]
  rw [hmenu, Finset.sum_singleton, hp, hmove, Meas.expect_pure]
  simp only [stayExp, expFactor, mul_zero, neg_zero, Real.exp_zero, sub_self,
    zero_div, zero_add, one_mul]
  change (world c).VL worldPolicy (sit .good) = 1
  exact vl_good c worldMenu worldPolicy

/-- The model's start level is `-log₂ c`. -/
theorem model_L_start (c : ℝ) :
    (model c).L modelPolicy (sit .start) = -Real.logb 2 c := by
  rw [L_eq, model_vl_start]
  simp [model, menuHier, levelL]

/-- The world's start level is zero. -/
theorem world_L_start (c : ℝ) :
    (world c).L worldPolicy (sit .start) = 0 := by
  rw [L_eq, world_vl_start]
  simp [world, menuHier, levelL]

/-- The start menus are genuinely different. -/
theorem model_world_menuMismatch (c : ℝ) : MenuMismatch (model c) (world c) := by
  refine ⟨(), .start, ?_⟩
  simp [model, world, menuHier, modelMenu, worldMenu]

/-- All the quantitative hypotheses and the conclusion for one explicit witness. -/
def SeparatingWitness (c B : ℝ) : Prop :=
  0 < c ∧
    NearOtherActions (model c) (world c) 0 0 ∧
    MenuMismatch (model c) (world c) ∧
    (model c).Ok ∧ (world c).Ok ∧ (model c).Sound ∧ (world c).Sound ∧
    (model c).Consistent modelPolicy ∧ (world c).Consistent worldPolicy ∧
    (model c).Laws modelPolicy ∧ (world c).Laws worldPolicy ∧
    B < |(model c).L modelPolicy (sit .start) -
      (world c).L worldPolicy (sit .start)|

/-- **No bound depending only on the non-menu errors can bound the long-term-level error.**
Even at `ε = ε₀ = 0`, with lawful and sound hierarchies and consistent soft-rule policies,
one deterministic move can have arbitrarily large `L` error. -/
theorem menuMismatch_unbounded_L (B : ℝ) : ∃ c : ℝ, SeparatingWitness c B := by
  let c : ℝ := (2 : ℝ) ^ (|B| + 1)
  have hc : 0 < c := by
    exact Real.rpow_pos_of_pos two_pos _
  refine ⟨c, hc, model_world_nearOtherActions c, model_world_menuMismatch c,
    model_ok c, world_ok c, model_sound hc, world_sound hc,
    modelPolicy_consistent c, worldPolicy_consistent c,
    modelPolicy_laws c, worldPolicy_laws c, ?_⟩
  rw [model_L_start, world_L_start]
  simp only [sub_zero, abs_neg]
  dsimp [c]
  rw [Real.logb_rpow two_pos (by norm_num),
    abs_of_nonneg (by positivity : 0 ≤ |B| + 1)]
  linarith [le_abs_self B]

/-- In particular, no real-valued function of `ε` and `ε₀` alone is a universal bound. -/
theorem no_L_bound_from_errors_alone (F : ℝ → ℝ → ℝ) :
    ∃ c : ℝ, SeparatingWitness c (F 0 0) :=
  menuMismatch_unbounded_L (F 0 0)

end SafeAgents.RoughMenu
