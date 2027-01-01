import Trial.Rules.RoughMenuMismatchQuantitative
import Trial.Rules.RoughMenuScaleSeparation

/-!
# One-sided menu inclusion is not menu matching

The finite `menuHier` family lets us separate inclusion of the robot's menus from
equality.  All non-menu data and all action laws remain definitionally equal; only
the start menu gains an action.  Thus `NearOtherActions` and one-sided inclusion
hold with zero error, while the `menu` field of `Near` fails for every error pair.
-/

namespace SafeAgents.RoughMenu

open Hierarchy Constrained Finset
open SafeAgents SafeAgents.Rough

/-- The start menu contains both actions; all other menus are the model menus. -/
def wideMenu : State → Finset Bool
  | .start => {false, true}
  | _ => {false}

/-- The finite hierarchy with the enlarged start menu. -/
noncomputable def wide (c : ℝ) : OpenHier Unit Unit Bool Unit St :=
  menuHier c wideMenu

/-- Two copies of `menuHier` have zero non-menu error, whatever their menus are.
Only the shared-action move and landing comparisons are required, and those laws
are definitionally identical. -/
theorem menuHier_nearOtherActions (c : ℝ) (menu₁ menu₂ : State → Finset Bool) :
    NearOtherActions (menuHier c menu₁) (menuHier c menu₂) 0 0 := by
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
    have h : (menuHier c menu₂).base.hand s = (menuHier c menu₁).base.hand s := rfl
    rw [h, hμ] at hμ'
    have hμμ : μ = μ' := Option.some.inj hμ'
    subst μ'
    intro a
    simp [Upto]
  · intro i h x y a
    simp [Upto, menuHier]
  · intro i x ht a ha ha' u v hu hv
    simp [Upto, menuHier]
  · intro i x ht a ha ha' v hv
    simp [Upto, menuHier]
  · intro h s
    simp [Upto, menuHier]
  · intro s
    simp [Upto, menuHier]

/-- Enlarging the start menu preserves all the non-menu comparison data at zero error. -/
theorem model_wide_nearOtherActions (c : ℝ) :
    NearOtherActions (model c) (wide c) 0 0 :=
  menuHier_nearOtherActions c modelMenu wideMenu

/-- The model menu is contained in the wide menu at every state. -/
theorem modelMenu_subset_wideMenu (x : State) : modelMenu x ⊆ wideMenu x := by
  cases x <;> simp [modelMenu, wideMenu]

/-- One-sided inclusion of every robot menu holds for the finite pair. -/
theorem model_wide_menuSubset (c : ℝ) (i : Unit) (x : State) :
    ((model c).base.model i).robotMenu x ⊆ ((wide c).base.model i).robotMenu x := by
  cases i
  exact modelMenu_subset_wideMenu x

/-- The enlarged hierarchy remains lawful. -/
theorem wide_ok (c : ℝ) : (wide c).Ok := by
  apply menuHier_ok
  exact ⟨false, by simp [wideMenu]⟩

/-- The enlarged hierarchy remains sound for positive edge values. -/
theorem wide_sound {c : ℝ} (hc : 0 < c) : (wide c).Sound := by
  apply menuHier_sound hc
  exact ⟨false, by simp [wideMenu]⟩

/-- The one-sided pair genuinely has different start menus. -/
theorem model_wide_menuMismatch (c : ℝ) : MenuMismatch (model c) (wide c) := by
  refine ⟨(), .start, ?_⟩
  change ({false, true} : Finset Bool) ≠ {false}
  decide

/-- If `Near` held, its menu field would identify the two different start menus. -/
theorem model_wide_start_menu_eq_of_near {c ε ε₀ : ℝ}
    (h : Near (model c) (wide c) ε ε₀) :
    ((wide c).base.model ()).robotMenu .start =
      ((model c).base.model ()).robotMenu .start :=
  h.menu () .start

/-- One-sided menu inclusion and zero `NearOtherActions` error do not imply `Near`,
for any choice of error parameters.  The failed clause is exactly `Near.menu`. -/
theorem model_wide_not_near (c : ℝ) {ε ε₀ : ℝ} :
    ¬ Near (model c) (wide c) ε ε₀ :=
  not_near_of_menuMismatch (model_wide_menuMismatch c)

/-- A deterministic available action computes the one-step long-term count, even
when the menu also contains other actions. -/
theorem VL_start_pure (c : ℝ) (menu : State → Finset Bool) (b : Bool)
    (hOk : (menuHier c menu).Ok) (hb : b ∈ menu .start) :
    (menuHier c menu).VL (purePolicy b) (sit .start) =
      edgeValue c (sit (next .start b)) := by
  have ht : ((menuHier c menu).base.model ()).terminal .start = false := by
    simp [menuHier, terminal]
  change (menuHier c menu).VL (purePolicy b)
    ((⟨(), .start⟩ : Σ _ : Unit, State) :: []) = edgeValue c (sit (next .start b))
  rw [OpenHier.VL_move hOk (purePolicy b) (sit_hand c menu .start) ht]
  rw [show ((menuHier c menu).base.model ()).robotMenu .start = menu .start from rfl]
  rw [Finset.sum_eq_single b]
  · simp only [purePolicy, eq_self_iff_true, if_true, one_mul, menuHier]
    rw [Meas.expect_pure]
    simp only [stayExp, expFactor, mul_zero, neg_zero, Real.exp_zero, sub_self,
      zero_div, zero_add, one_mul]
    change (menuHier c menu).VL (purePolicy b) (sit (next .start b)) = _
    apply VL_terminal
    cases b <;> simp [next]
  · intro a ha hba
    simp [purePolicy, hba]
  · intro h
    exact absurd hb h

/-- The harmful deterministic policy is lawful in the model. -/
theorem model_pure_laws (c : ℝ) : (model c).Laws (purePolicy false) :=
  menuHier_laws_pure c modelMenu (by simp [modelMenu])

/-- The additional good action gives a lawful deterministic policy in the wide hierarchy. -/
theorem wide_pure_laws (c : ℝ) : (wide c).Laws (purePolicy true) :=
  menuHier_laws_pure c wideMenu (by simp [wideMenu])

/-- Exact start level for the model's harmful deterministic policy. -/
theorem model_L_start_pure (c : ℝ) :
    (model c).L (purePolicy false) (sit .start) = -Real.logb 2 c := by
  change (menuHier c modelMenu).L (purePolicy false) (sit .start) = _
  rw [L_eq, VL_start_pure c modelMenu false (model_ok c) (by simp [modelMenu])]
  simp [next, edgeValue, sit, levelL, menuHier]

/-- Exact start level for the wide hierarchy's additional good action. -/
theorem wide_L_start_pure (c : ℝ) :
    (wide c).L (purePolicy true) (sit .start) = 0 := by
  change (menuHier c wideMenu).L (purePolicy true) (sit .start) = _
  rw [L_eq, VL_start_pure c wideMenu true (wide_ok c) (by simp [wideMenu])]
  simp [next, edgeValue, sit, levelL, menuHier]

/-- All hypotheses and the conclusion for a one-sided menu-inclusion witness. -/
def OneSidedSeparatingWitness (c B : ℝ) : Prop :=
  0 < c ∧
    NearOtherActions (model c) (wide c) 0 0 ∧
    MenuMismatch (model c) (wide c) ∧
    (∀ i x, ((model c).base.model i).robotMenu x ⊆
      ((wide c).base.model i).robotMenu x) ∧
    (model c).Ok ∧ (wide c).Ok ∧ (model c).Sound ∧ (wide c).Sound ∧
    (model c).Laws (purePolicy false) ∧ (wide c).Laws (purePolicy true) ∧
    B < |(model c).L (purePolicy false) (sit .start) -
      (wide c).L (purePolicy true) (sit .start)|

/-- Even with every model menu contained in the corresponding wide menu, zero
non-menu error, lawful and sound hierarchies, and lawful deterministic policies,
the long-term-level error is unbounded.  The extra action is precisely what the
one-sided comparison leaves unmatched. -/
theorem oneSided_unbounded_L (B : ℝ) : ∃ c : ℝ, OneSidedSeparatingWitness c B := by
  let c : ℝ := (2 : ℝ) ^ (|B| + 1)
  have hc : 0 < c := Real.rpow_pos_of_pos two_pos _
  refine ⟨c, hc, model_wide_nearOtherActions c, model_wide_menuMismatch c,
    model_wide_menuSubset c, model_ok c, wide_ok c, model_sound hc, wide_sound hc,
    model_pure_laws c, wide_pure_laws c, ?_⟩
  rw [model_L_start_pure, wide_L_start_pure]
  simp only [sub_zero, abs_neg]
  dsimp [c]
  rw [Real.logb_rpow two_pos (by norm_num),
    abs_of_nonneg (by positivity : 0 ≤ |B| + 1)]
  linarith [le_abs_self B]

end SafeAgents.RoughMenu
