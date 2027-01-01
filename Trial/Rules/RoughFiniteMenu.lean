import Trial.Rules.RoughMenuMismatch
import Trial.Rules.RoughMatchedMenus
import Trial.Rules.RoughMenuReachable

/-!
# Exact computations for the finite menu-mismatch hierarchy

This file computes the one-step `RoughMenu.model`/`RoughMenu.world` example.
It keeps the computational witnesses separate from the general interface lemmas.
-/

namespace SafeAgents.RoughMenuComputed

open Hierarchy Constrained Finset Rough RoughMenu
open SafeAgents

/-- The deterministic policy that takes action `b` with probability one. -/
def pick (b : Bool) : Situation → Bool → ℝ :=
  fun _ a => if a = b then 1 else 0

/-- The soft rule on a singleton menu is the deterministic policy. -/
theorem softRule_singleton {Ar : Type} [DecidableEq Ar] (b a : Ar) (β : ℝ) (Q : Ar → ℝ) :
    softRule ({b} : Finset Ar) β Q a = if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst a
    simp [softRule, (Real.rpow_pos_of_pos two_pos (β * Q b)).ne']
  · simp [softRule, h]

/-- At a move situation of the model hierarchy, the menu is exactly `{false}`. -/
theorem model_menuAt_of_moves {c : ℝ} {s : Situation} (hs : (model c).Moves s) :
    (model c).base.menuAt s = {false} := by
  cases s with
  | nil => exact absurd hs.2 (by simp [Hierarchy.atEdge])
  | cons ix up =>
    rcases ix with ⟨i, x⟩
    cases i
    cases x with
    | start => rfl
    | bad => exact absurd hs.2 (by simp [Hierarchy.atEdge, RoughMenu.model, menuHier, terminal])
    | good => exact absurd hs.2 (by simp [Hierarchy.atEdge, RoughMenu.model, menuHier, terminal])

/-- At a move situation of the world hierarchy, the menu is exactly `{true}`. -/
theorem world_menuAt_of_moves {c : ℝ} {s : Situation} (hs : (world c).Moves s) :
    (world c).base.menuAt s = {true} := by
  cases s with
  | nil => exact absurd hs.2 (by simp [Hierarchy.atEdge])
  | cons ix up =>
    rcases ix with ⟨i, x⟩
    cases i
    cases x with
    | start => rfl
    | bad => exact absurd hs.2 (by simp [Hierarchy.atEdge, RoughMenu.world, menuHier, terminal])
    | good => exact absurd hs.2 (by simp [Hierarchy.atEdge, RoughMenu.world, menuHier, terminal])

/-- The deterministic harmful-action policy is lawful for the model. -/
theorem model_laws (c : ℝ) : (model c).Laws (pick false) := by
  intro s hs
  rw [model_menuAt_of_moves hs]
  simp [Constrained.lawsOn, pick]

/-- The deterministic helpful-action policy is lawful for the world. -/
theorem world_laws (c : ℝ) : (world c).Laws (pick true) := by
  intro s hs
  rw [world_menuAt_of_moves hs]
  simp [Constrained.lawsOn, pick]

/-- The deterministic harmful-action policy is the unique soft rule on every model menu. -/
theorem model_consistent (c : ℝ) : (model c).Consistent (pick false) := by
  rw [consistent_iff_soft]
  intro s hs a
  rw [model_menuAt_of_moves hs, softRule_singleton]
  rfl

/-- The deterministic helpful-action policy is the unique soft rule on every world menu. -/
theorem world_consistent (c : ℝ) : (world c).Consistent (pick true) := by
  rw [consistent_iff_soft]
  intro s hs a
  rw [world_menuAt_of_moves hs, softRule_singleton]
  rfl

/-- The model and world have all non-menu comparison data equal, with zero error.
The move and landing clauses at the disjoint start menus are vacuous. -/
theorem model_world_nearOtherActions (c : ℝ) :
    NearOtherActions (model c) (world c) 0 0 := by
  refine
    { par := rfl
      humans := rfl
      hand_none := fun _ => Iff.rfl
      hand_law := ?_
      terminal := fun _ _ => rfl
      ways := fun _ _ _ => rfl
      volume := fun _ _ _ => rfl
      aim := ?_
      move := ?_
      land := ?_
      edgeV := ?_
      edgeVL := ?_ }
  · intro s μ μ' hμ hμ'
    have h : μ = μ' := Option.some.inj (hμ.symm.trans hμ')
    subst μ'
    intro a
    simp [Upto]
  · intro i h x y a
    simp [Upto, RoughMenu.model, RoughMenu.world, menuHier]
  · intro i x ht a ha ha' u v hu hv
    simp [Upto, RoughMenu.model, RoughMenu.world, menuHier]
  · intro i x ht a ha ha' v hv
    simp [Upto, RoughMenu.model, RoughMenu.world, menuHier]
  · intro h s
    simp [Upto, RoughMenu.model, RoughMenu.world, menuHier]
  · intro s
    simp [Upto, RoughMenu.model, RoughMenu.world, menuHier]

/-- The start menus are different. -/
theorem model_world_menuMismatch (c : ℝ) : MenuMismatch (model c) (world c) := by
  refine ⟨(), .start, ?_⟩
  simp [RoughMenu.model, RoughMenu.world, menuHier, modelMenu, worldMenu]

/-- The rank of the singleton start situation is one. -/
theorem start_rank (c : ℝ) (menu : State → Finset Bool) :
    (menuHier c menu).base.rank (sit .start) = 1 := by
  simp [menuHier, sit, left]

/-- At a terminal singleton situation, `VL` is the supplied edge value. -/
theorem menuHier_VL_terminal (c : ℝ) (menu : State → Finset Bool)
    (p : Situation → Bool → ℝ) {x : State} (hx : terminal x = true) :
    (menuHier c menu).VL p (sit x) = edgeValue c (sit x) := by
  rw [OpenHier.VL_edge p (sit_hand c menu x)]
  · rfl
  · simp [Hierarchy.atEdge, menuHier, sit, hx]

/-- One deterministic zero-duration step computes `VL` exactly. -/
theorem menuHier_VL_start_pick (c : ℝ) (menu : State → Finset Bool) (b : Bool)
    (hOk : (menuHier c menu).Ok) (hmenu : menu .start = {b}) :
    (menuHier c menu).VL (pick b) (sit .start) = edgeValue c (sit (next .start b)) := by
  have ht : ((menuHier c menu).base.model ()).terminal .start = false := by
    simp [menuHier, terminal]
  change (menuHier c menu).VL (pick b)
    ((⟨(), .start⟩ : Σ _ : Unit, State) :: []) = edgeValue c (sit (next .start b))
  rw [OpenHier.VL_move hOk (pick b) (sit_hand c menu .start) ht]
  rw [show ((menuHier c menu).base.model ()).robotMenu .start = {b} from hmenu]
  rw [Finset.sum_singleton]
  have hnext : terminal (next .start b) = true := by cases b <;> rfl
  have hedge : (menuHier c menu).base.atEdge (sit (next .start b)) = true := by
    simp [Hierarchy.atEdge, menuHier, sit, hnext]
  simp only [pick, if_pos, one_mul, menuHier]
  rw [Meas.expect_pure]
  simp only [stayExp, expFactor, mul_zero, neg_zero, Real.exp_zero, sub_self,
    zero_div, mul_one, zero_add, one_mul]
  change (menuHier c menu).VL (pick b) (sit (next .start b)) = _
  exact menuHier_VL_terminal c menu (pick b) hnext

/-- The model's long-term level at the start is `-log₂ c`. -/
theorem model_L_start (c : ℝ) :
    (model c).L (pick false) (sit .start) = -Real.logb 2 c := by
  change (menuHier c modelMenu).L (pick false) (sit .start) = _
  rw [show (menuHier c modelMenu).L (pick false) (sit .start) =
    levelL (menuHier c modelMenu).par.η
      ((menuHier c modelMenu).VL (pick false) (sit .start)) from rfl]
  rw [menuHier_VL_start_pick c modelMenu false (model_ok c) (by simp [modelMenu])]
  simp [next, edgeValue, sit, levelL, menuHier]

/-- The world's long-term level at the start is zero. -/
theorem world_L_start (c : ℝ) :
    (world c).L (pick true) (sit .start) = 0 := by
  change (menuHier c worldMenu).L (pick true) (sit .start) = _
  rw [show (menuHier c worldMenu).L (pick true) (sit .start) =
    levelL (menuHier c worldMenu).par.η
      ((menuHier c worldMenu).VL (pick true) (sit .start)) from rfl]
  rw [menuHier_VL_start_pick c worldMenu true (world_ok c) (by simp [worldMenu])]
  simp [next, edgeValue, sit, levelL, menuHier]

/-- With no waypoints, the individual count at the start is exactly one. -/
theorem menuHier_V_start (c : ℝ) (menu : State → Finset Bool)
    (p : Situation → Bool → ℝ) (hOk : (menuHier c menu).Ok) :
    (menuHier c menu).V p () (sit .start) = 1 := by
  have ht : ((menuHier c menu).base.model ()).terminal .start = false := by
    simp [menuHier, terminal]
  change (menuHier c menu).V p () ((⟨(), .start⟩ : Σ _ : Unit, State) :: []) = 1
  rw [OpenHier.V_move hOk p () (sit_hand c menu .start) ht]
  simp [menuHier]

/-- The individual power `I` at the start is exactly zero. -/
theorem menuHier_I_start (c : ℝ) (menu : State → Finset Bool)
    (p : Situation → Bool → ℝ) (hOk : (menuHier c menu).Ok) :
    levelI (menuHier c menu).par.ζ ((menuHier c menu).V p () (sit .start)) = 0 := by
  rw [menuHier_V_start c menu p hOk]
  simp [levelI, menuHier]

/-- The aggregate power `P` at the start is exactly zero. -/
theorem menuHier_P_start (c : ℝ) (menu : State → Finset Bool)
    (p : Situation → Bool → ℝ) (hOk : (menuHier c menu).Ok) :
    (menuHier c menu).P p (sit .start) = 0 := by
  rw [OpenHier.P_eq]
  have hV : ∀ h : Unit, (menuHier c menu).V p h (sit .start) = 1 := fun h =>
    menuHier_V_start c menu p hOk
  have hζ : (menuHier c menu).par.ζ = 1 := rfl
  have hξ : (menuHier c menu).par.ξ = 1 := rfl
  have hhum : (menuHier c menu).base.humans = fun _ : Unit => (1 : ℝ) := rfl
  rw [hζ, hξ, hhum]
  simp [levelP, levelI, hV]

/-- Every consistent model policy is the computed deterministic policy at a move. -/
theorem model_consistent_eq_pick {c : ℝ} {p : Situation → Bool → ℝ}
    (hc : (model c).Consistent p) (s : Situation) (hs : (model c).Moves s) :
    p s = pick false s := by
  funext a
  rw [consistent_soft hc hs, model_menuAt_of_moves hs, softRule_singleton]
  rfl

/-- Every consistent world policy is the computed deterministic policy at a move. -/
theorem world_consistent_eq_pick {c : ℝ} {p : Situation → Bool → ℝ}
    (hc : (world c).Consistent p) (s : Situation) (hs : (world c).Moves s) :
    p s = pick true s := by
  funext a
  rw [consistent_soft hc hs, world_menuAt_of_moves hs, softRule_singleton]
  rfl

/-- The explicit menu mismatch rules out `Near`, as the general interface predicts. -/
theorem model_world_not_near (c : ℝ) : ¬ Near (model c) (world c) 0 0 :=
  not_near_of_menuMismatch (model_world_menuMismatch c)

/-- A bound on long-term-level error that depends only on the two comparison errors. -/
def UniformLBound (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ {H A Ar ι : Type} {St : ι → Type} [Fintype H]
    (N N' : OpenHier H A Ar ι St) (ε ε₀ : ℝ),
    NearOtherActions N N' ε ε₀ → N.Ok → N'.Ok → N.Sound → N'.Sound →
    ∀ (p p' : Sit ι St → Ar → ℝ), N.Laws p → N'.Laws p' → ∀ s,
      |N.L p s - N'.L p' s| ≤ F ε ε₀

/-- A multiplicative bound on soft-rule probabilities that depends only on the comparison errors. -/
def UniformChoiceBound (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ {H A Ar ι : Type} {St : ι → Type} [Fintype H]
    (N N' : OpenHier H A Ar ι St) (ε ε₀ : ℝ),
    NearOtherActions N N' ε ε₀ → N.Ok → N'.Ok → N.Sound → N'.Sound →
    ∀ (p p' : Sit ι St → Ar → ℝ), N.Consistent p → N'.Consistent p' →
      ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, Upto (F ε ε₀) (p s a) (p' s a)

/-- For every prescribed real `B`, the zero-error menu-mismatch pair has a lawful,
sound instance whose long-term-level gap exceeds `B`. -/
theorem exists_model_world_L_gt (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      B < |(model c).L (pick false) (sit .start) -
        (world c).L (pick true) (sit .start)| := by
  let c : ℝ := (2 : ℝ) ^ (-(B + 1))
  have hc : 0 < c := Real.rpow_pos_of_pos two_pos _
  refine ⟨c, hc, ?_⟩
  have hlog : Real.logb 2 c = -(B + 1) := by
    dsimp [c]
    rw [Real.logb_rpow two_pos (by norm_num)]
  rw [model_L_start c, world_L_start c, hlog]
  have heq : -(-(B + 1)) - 0 = B + 1 := by ring
  rw [heq]
  have h := le_abs_self (B + 1)
  linarith

/-- No function of `ε` and `ε₀` alone bounds `L` under `NearOtherActions`. -/
theorem no_uniformLBound (F : ℝ → ℝ → ℝ) : ¬ UniformLBound F := by
  intro h
  obtain ⟨c, hc, hgt⟩ := exists_model_world_L_gt (F 0 0)
  have hle := h (model c) (world c) 0 0 (model_world_nearOtherActions c)
    (model_ok c) (world_ok c) (model_sound hc) (world_sound hc)
    (pick false) (pick true) (model_laws c) (world_laws c) (sit .start)
  exact (not_le_of_gt hgt) hle

/-- No function of `ε` and `ε₀` alone bounds the consistent robot's choice under
`NearOtherActions`, even in the multiplicative `Upto` sense. -/
theorem no_uniformChoiceBound (F : ℝ → ℝ → ℝ) : ¬ UniformChoiceBound F := by
  intro h
  have hmove : (model 1).Moves (sit .start) := start_moves 1 modelMenu
  have ha : false ∈ (model 1).base.menuAt (sit .start) := by
    rw [model_menuAt_of_moves hmove]
    simp
  have hup := h (model 1) (world 1) 0 0 (model_world_nearOtherActions 1)
    (model_ok 1) (world_ok 1) (model_sound (by norm_num)) (world_sound (by norm_num))
    (pick false) (pick true) (model_consistent 1) (world_consistent 1)
    (sit .start) hmove false ha
  have h1 := hup.1
  norm_num [pick] at h1

/-- The actual `ruleError` of the finite hierarchy is zero at the start when both
comparison errors are zero. -/
theorem model_world_ruleError_zero :
    ruleError (model 1).par 0 0 ((model 1).base.rank (sit .start)) = 0 := by
  change ruleError (menuHier 1 modelMenu).par 0 0
    ((menuHier 1 modelMenu).base.rank (sit .start)) = 0
  rw [start_rank 1 modelMenu]
  norm_num [ruleError, bound, swing, menuHier]

/-- Thus the zero computed `ruleError` cannot compare the two consistent choices:
the model gives `false` probability one and the world gives it probability zero. -/
theorem model_world_choice_not_upto_ruleError :
    ¬ Upto (ruleError (model 1).par 0 0 ((model 1).base.rank (sit .start)))
      (pick false (sit .start) false) (pick true (sit .start) false) := by
  rw [model_world_ruleError_zero]
  norm_num [Upto, pick]

/-- The world is exactly the model with its start menu changed. -/
theorem model_menuVariant_world (c : ℝ) :
    SafeAgents.Rough.MenuReachable.menuVariant (model c) (fun _ => worldMenu) = world c := by
  rfl

/-- Every rank-one move situation is excluded by the strict horizon `rank < 1`.
Consequently the model and world satisfy the reachable-menu agreement hypothesis at
horizon one, despite their different start menus. -/
theorem model_world_menuAgreeBelow_one {c : ℝ} (hc : 0 < c) :
    SafeAgents.Rough.MenuReachable.MenuAgreeBelow
      (model c) (world c) (model c).base.rank 1 := by
  intro s hs hrank
  have hpos := rank_moves (model_ok c) (model_sound hc) hs
  omega

/-- The strict rank horizon in `near_rule_menuVariant` cannot be relaxed to include
rank one: agreement below horizon one is compatible with an arbitrarily large `L` gap. -/
theorem menuAgreeBelow_one_does_not_bound_L (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      SafeAgents.Rough.MenuReachable.MenuAgreeBelow
        (model c) (world c) (model c).base.rank 1 ∧
      B < |(model c).L (pick false) (sit .start) -
        (world c).L (pick true) (sit .start)| := by
  obtain ⟨c, hc, hgt⟩ := exists_model_world_L_gt B
  exact ⟨c, hc, model_world_menuAgreeBelow_one hc, hgt⟩

end SafeAgents.RoughMenuComputed
