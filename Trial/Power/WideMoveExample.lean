import Trial.Power.WideMoveStruct
import Trial.Power.WideMoveAlgebra

/-!
# A fully explicit positive-duration Move example

A checked example for the stay-inclusive rule.  There are no humans,
one nonterminal state, one terminal state, and a unit landing space.  Every move
ends at the terminal state, but durations are strictly positive and action-dependent.
-/

namespace SafeAgents.WideOpen.MoveExample

open MeasureTheory

/-- The one-step model: `false` is the unique nonterminal state and `true` is terminal. -/
noncomputable def model : WideOpen Empty Empty Bool Empty Bool Unit where
  terminal := {true}
  border := ∅
  next _ _ := true
  vol _ := Measure.dirac ()
  actW h := h.elim
  humans h := h.elim
  aimIf h := h.elim
  move _ _ _ := 1
  dur b _ _ := if b then 2 else 1
  rank x := if x then 0 else 1

/-- Concrete parameters, with positive exponents and discount rate. -/
def params : MetricPar where
  ζ := 1
  ξ := 1
  η := 1
  β := 1
  p₀ := 1
  ωH := 1
  ωr := 1

/-- Terminal long-term counts. -/
def VLbar (_ : Bool) : ℝ := 2

/-- There is no terminal human count to specify. -/
def Vbar (h : Empty) : Bool → ℝ := h.elim

/-- The explicit action value at the nonterminal state, before proving that it agrees
with `wideQMove`. -/
noncomputable def actionValue (b : Bool) : ℝ :=
  levelL params.η
    (stayExp params.ωr (model.dur b false ()) +
      expFactor params.ωr (model.dur b false ()) * VLbar true)

/-- The candidate behaviour, given directly by the soft rule of `actionValue`. -/
noncomputable def behaviour (_ : Bool) (b : Bool) : ℝ :=
  softRule Finset.univ params.β actionValue b

/-- The concrete model satisfies all the pointwise hypotheses, for every behaviour. -/
theorem model_fits : model.Fits := by
  intro φ hφ
  refine
    { vol_fin := fun x => by
        change IsFiniteMeasure (Measure.dirac (() : Unit))
        infer_instance
      actW_pos := fun h => h.elim
      humans_pos := fun h => h.elim
      aim_nonneg := fun h => h.elim
      aim_int := fun h => h.elim
      aim_le := fun h => h.elim
      aim_rank := fun h => h.elim
      move_nonneg := by
        intros
        change 0 ≤ (1 : ℝ)
        norm_num
      move_int := by
        intro b x
        change Integrable (fun _ : Unit => (1 : ℝ)) (Measure.dirac ())
        simp
      move_prob := by
        intro b x hx
        simp [model, WideOpen.under]
      move_rank := by
        intro b x hx y hrank
        simp only [model, WideOpen.under, Set.mem_singleton_iff] at hx hrank ⊢
        split at hrank <;> simp_all
      dur_nonneg := by
        intro b x y
        change 0 ≤ if b then (2 : ℝ) else 1
        split <;> norm_num
      robot_nonneg := hφ.nonneg
      robot_sum := hφ.sum_one }

/-- With no humans, aggregate present power is zero. -/
theorem movePower_eq_zero (φ : Bool → Bool → ℝ) (x : Bool) :
    model.movePower params Vbar φ x = 0 := by
  simp [WideOpen.movePower, WideModel.wideP, WideModel.wideI, levelP, Real.logb]

/-- With no humans, the present lack of power is one. -/
theorem wideLow_eq_one (φ : Bool → Bool → ℝ) (x : Bool) :
    (model.under φ).wideLow params Vbar x = 1 := by
  simp [WideModel.wideLow, WideModel.wideP, WideModel.wideI, levelP, Real.logb]

/-- At the terminal state the long-term count is the prescribed terminal value. -/
theorem wideVL_terminal (φ : Bool → Bool → ℝ) (hφ : IsBehaviour φ) :
    (model.under φ).wideVL params Vbar VLbar true = VLbar true := by
  apply WideModel.wideVL_end (model_fits φ hφ) Vbar VLbar
  simp [model, WideOpen.under]

/-- The explicit action value is the actual stay-inclusive Move value at the unique
nonterminal state. -/
theorem actionValue_eq_wideQMove (φ : Bool → Bool → ℝ) (hφ : IsBehaviour φ) (b : Bool) :
    actionValue b = (model.under φ).wideQMove params Vbar VLbar false b := by
  rw [WideModel.wideQMove, wideLow_eq_one]
  unfold actionValue WideModel.withStay
  have hnext (y : Unit) : (model.under φ).next false y = true := rfl
  have hdur (y : Unit) : (model.under φ).dur b false y = model.dur b false () := by
    cases y
    rfl
  have hmove (y : Unit) : (model.under φ).move b false y = 1 := rfl
  rw [show (model.under φ).vol false = Measure.dirac () from rfl]
  simp only [hnext, hdur, hmove]
  rw [wideVL_terminal φ hφ]
  simp [model, VLbar]

/-- The explicit behaviour is a behaviour of the robot. -/
theorem behaviour_isBehaviour : IsBehaviour behaviour :=
  ⟨fun _ b => softRule_nonneg _ _ _ b, fun _ => softRule_sum Finset.univ_nonempty _ _⟩

/-- **The explicit positive-duration example has a following behaviour** for the stay-inclusive
rule. -/
theorem followsMove_behaviour : model.FollowsMove params Vbar VLbar behaviour := by
  refine ⟨behaviour_isBehaviour, fun x hx b => ?_⟩
  have hx' : x = false := by
    cases x
    · rfl
    · exact absurd (by simp [model]) hx
  subst hx'
  have hfun : actionValue = (model.under behaviour).wideQMove params Vbar VLbar false :=
    funext fun c => actionValue_eq_wideQMove behaviour behaviour_isBehaviour c
  show softRule Finset.univ params.β actionValue b =
    (model.under behaviour).widePiMove params Vbar VLbar false b
  rw [WideModel.widePiMove, hfun]

/-- The explicit behaviour is the picked one (all present powers are equal, all zero). -/
theorem pickedMove_behaviour : model.PickedMove params Vbar VLbar behaviour := by
  classical
  rw [model.pickedMove_iff_max_movePower params Vbar VLbar]
  exact ⟨followsMove_behaviour, fun x _ q _ => by
    rw [movePower_eq_zero, movePower_eq_zero]⟩

/-- Some behaviour follows the stay-inclusive rule in the positive-duration example. -/
theorem exists_followsMove_example : ∃ φ, model.FollowsMove params Vbar VLbar φ :=
  ⟨behaviour, followsMove_behaviour⟩

/-- Some picked behaviour exists in the positive-duration example. -/
theorem exists_pickedMove_example : ∃ φ, model.PickedMove params Vbar VLbar φ :=
  ⟨behaviour, pickedMove_behaviour⟩

end SafeAgents.WideOpen.MoveExample
