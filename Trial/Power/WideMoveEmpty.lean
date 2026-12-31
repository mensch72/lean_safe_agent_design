import Trial.Power.WideMovePicked
import Trial.Power.WideMoveCongr

/-!
# The stay-inclusive Move rule with no human players

With `H = Empty`, present power and present lack are independent of the robot's
behaviour.  The Move value at a state therefore reads only lower-rank choices, so a
following (and picked) behaviour can be constructed directly by rank recursion.
-/

namespace SafeAgents.WideOpen.EmptyMove

open MeasureTheory Constrained

variable {A Ar J S Y : Type} [MeasurableSpace Y]
variable (O : WideOpen Empty A Ar J S Y) [Fintype Ar] [Fintype A]
variable {m : MetricPar} {Vbar : Empty → S → ℝ} {VLbar : S → ℝ}

/-- With no human players, aggregate present power is zero. -/
theorem wideP_eq_zero (W : WideModel Empty A Ar J S Y) [Fintype Ar] [Fintype A]
    (m : MetricPar) (Vbar : Empty → S → ℝ) (x : S) : W.wideP m Vbar x = 0 := by
  simp [WideModel.wideP, WideModel.wideI, levelP, Real.logb]

/-- With no human players, present lack is one. -/
theorem wideLow_eq_one (W : WideModel Empty A Ar J S Y) [Fintype Ar] [Fintype A]
    (m : MetricPar) (Vbar : Empty → S → ℝ) (x : S) : W.wideLow m Vbar x = 1 := by
  simp [WideModel.wideLow, WideModel.wideP, WideModel.wideI, levelP, Real.logb]

/-- A uniform reference behaviour, used only outside the strict lower-rank cut. -/
noncomputable def bot (m : MetricPar) : S → Ar → ℝ :=
  fun _ => softRule Finset.univ m.β (fun _ => 0)

/-- The reference behaviour is a behaviour. -/
theorem bot_isBehaviour [Nonempty Ar] (m : MetricPar) :
    IsBehaviour (bot (S := S) (Ar := Ar) m) := by
  exact ⟨fun _ b => softRule_nonneg _ _ _ b,
    fun _ => softRule_sum Finset.univ_nonempty _ _⟩

/-- Restrict a candidate behaviour to the strict lower ranks of `x`. -/
noncomputable def cut (m : MetricPar) (x : S) (v : S → Ar → ℝ) : S → Ar → ℝ :=
  fun y => if O.rank y < O.rank x then v y else bot m y

/-- A lower-rank cut of a behaviour is still a behaviour. -/
theorem cut_isBehaviour [Nonempty Ar] {m : MetricPar} {x : S} {v : S → Ar → ℝ}
    (hv : IsBehaviour v) : IsBehaviour (cut O m x v) := by
  constructor
  · intro y b
    unfold cut
    split_ifs
    · exact hv.nonneg y b
    · exact (bot_isBehaviour (S := S) (Ar := Ar) m).nonneg y b
  · intro y
    unfold cut
    split_ifs
    · exact hv.sum_one y
    · exact (bot_isBehaviour (S := S) (Ar := Ar) m).sum_one y

/-- One rank-recursion step: the soft Move law computed from the lower-rank cut. -/
noncomputable def step (m : MetricPar) (Vbar : Empty → S → ℝ) (VLbar : S → ℝ)
    (x : S) (v : S → Ar → ℝ) : Ar → ℝ :=
  softRule Finset.univ m.β ((O.under (cut O m x v)).wideQMove m Vbar VLbar x)

/-- The recursion step reads only strict lower ranks. -/
theorem step_local (m : MetricPar) (Vbar : Empty → S → ℝ) (VLbar : S → ℝ) :
    RankLocal O.rank (step O m Vbar VLbar) := by
  intro x v v' h
  unfold step
  have hc : cut O m x v = cut O m x v' := by
    funext y
    unfold cut
    by_cases hy : O.rank y < O.rank x
    · simp only [hy, ite_true]
      exact h y hy
    · simp only [hy, ite_false]
  rw [hc]

/-- The directly constructed behaviour, by backward induction on rank. -/
noncomputable def behaviour (m : MetricPar) (Vbar : Empty → S → ℝ) (VLbar : S → ℝ) :
    S → Ar → ℝ :=
  rankFix O.rank (step O m Vbar VLbar) (bot m)

/-- The defining equation of the directly constructed behaviour. -/
theorem behaviour_eq_step (m : MetricPar) (Vbar : Empty → S → ℝ) (VLbar : S → ℝ) (x : S) :
    behaviour O m Vbar VLbar x = step O m Vbar VLbar x (behaviour O m Vbar VLbar) := by
  exact rankFix_eq (step_local O m Vbar VLbar) (bot m) x

/-- The directly constructed behaviour is a behaviour. -/
theorem behaviour_isBehaviour [Nonempty Ar] (m : MetricPar)
    (Vbar : Empty → S → ℝ) (VLbar : S → ℝ) :
    IsBehaviour (behaviour O m Vbar VLbar) := by
  constructor
  · intro x b
    rw [behaviour_eq_step O m Vbar VLbar x]
    exact softRule_nonneg _ _ _ b
  · intro x
    rw [behaviour_eq_step O m Vbar VLbar x]
    exact softRule_sum Finset.univ_nonempty _ _

/-- The picked criterion is identically zero when there are no human players. -/
theorem movePower_eq_zero (φ : S → Ar → ℝ) (x : S) :
    O.movePower m Vbar φ x = 0 := by
  exact wideP_eq_zero (O.under φ) m Vbar x

/-- **With no human players the directly constructed behaviour follows the stay-inclusive
rule**: the present power is the same whatever the present choice. -/
theorem followsMove_behaviour [Nonempty Ar] (m : MetricPar)
    (Vbar : Empty → S → ℝ) (VLbar : S → ℝ) (hO : O.Fits) (hζ : 0 < m.ζ) :
    O.FollowsMove m Vbar VLbar (behaviour O m Vbar VLbar) := by
  have hbeh := behaviour_isBehaviour O m Vbar VLbar
  refine ⟨hbeh, fun x hx b => ?_⟩
  rw [behaviour_eq_step O m Vbar VLbar x]
  have hcutbeh : IsBehaviour (cut O m x (behaviour O m Vbar VLbar)) :=
    cut_isBehaviour (O := O) (m := m) (x := x) hbeh
  have hP : (O.under (cut O m x (behaviour O m Vbar VLbar))).wideP m Vbar x =
      (O.under (behaviour O m Vbar VLbar)).wideP m Vbar x := by
    rw [wideP_eq_zero, wideP_eq_zero]
  have hQ : (O.under (cut O m x (behaviour O m Vbar VLbar))).wideQMove m Vbar VLbar x =
      (O.under (behaviour O m Vbar VLbar)).wideQMove m Vbar VLbar x := by
    funext a
    exact wideQMove_congr_now (O := O) (m := m) (Vbar := Vbar) (VLbar := VLbar)
      (φ := cut O m x (behaviour O m Vbar VLbar)) (φ' := behaviour O m Vbar VLbar)
      hO hζ hcutbeh hbeh hx
      (fun y hy => by
        show (if O.rank y < O.rank x then behaviour O m Vbar VLbar y else bot m y) =
          behaviour O m Vbar VLbar y
        rw [if_pos hy]) hP a
  show softRule Finset.univ m.β
      ((O.under (cut O m x (behaviour O m Vbar VLbar))).wideQMove m Vbar VLbar x) b = _
  rw [hQ]
  rfl

/-- **With no human players a behaviour follows the stay-inclusive rule.** -/
theorem exists_followsMove_of_empty [Nonempty Ar] (m : MetricPar)
    (Vbar : Empty → S → ℝ) (VLbar : S → ℝ) (hO : O.Fits) (hζ : 0 < m.ζ) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ :=
  ⟨behaviour O m Vbar VLbar, followsMove_behaviour O m Vbar VLbar hO hζ⟩

end SafeAgents.WideOpen.EmptyMove
