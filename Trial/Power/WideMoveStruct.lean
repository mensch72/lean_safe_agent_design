import Trial.Power.WideLoop
import SafeAgents.Rules.StepRule

/-!
# Structural facts for the continuum Move rule

This module defines the own-rule predicates for `widePiMove` and for its grid analogue.
It also proves the zero-duration sanity check: in that case both predicates reduce to the
already-treated rules in `Trial/Power/WideLoop.lean`.
-/

namespace SafeAgents

open MeasureTheory

namespace WideModel

variable {H A Ar J S Y : Type} [MeasurableSpace Y] (W : WideModel H A Ar J S Y)
variable [Fintype H] [Fintype A] [Fintype Ar]

/-- With zero durations, the value of an action including the present stay is the usual value. -/
theorem wideQMove_eq_wideQ_of_dur_eq_zero
    (hdur : ∀ b x y, W.dur b x y = 0) (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) :
    W.wideQMove m Vbar VLbar x b = W.wideQ m Vbar VLbar x b := by
  simp [wideQMove, wideQ, withStay, after, hdur, stayExp, expFactor]

/-- With zero durations, the soft rule including the present stay is the usual soft rule. -/
theorem widePiMove_eq_widePi_of_dur_eq_zero
    (hdur : ∀ b x y, W.dur b x y = 0) (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) :
    W.widePiMove m Vbar VLbar x b = W.widePi m Vbar VLbar x b := by
  have hQ : W.wideQMove m Vbar VLbar x = W.wideQ m Vbar VLbar x :=
    funext fun b => wideQMove_eq_wideQ_of_dur_eq_zero W hdur m Vbar VLbar x b
  unfold widePiMove widePi
  rw [hQ]

section GridZero

variable [MeasurableSingletonClass Y] {r : SimpleFunc Y Y}

/-- On a grid, zero durations make the Move value equal to the usual value. -/
theorem gridMetricQMove_eq_gridMetricQ_of_dur_eq_zero
    (hW : W.Fits) (m : MetricPar) (hr : W.Keeps r)
    (hdur : ∀ b x y, W.dur b x y = 0)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) :
    (W.gridHier r).metricQMove m (gridBar Vbar) (gridBarL VLbar) (gridAt x) b =
      (W.gridHier r).metricQ m (gridBar Vbar) (gridBarL VLbar) (gridAt x) b := by
  rw [Hierarchy.metricQMove, Hierarchy.metricQ,
    gridAct_eq hW m hr Vbar VLbar b x, gridAfter_eq hW m hr Vbar VLbar b x]
  congr 1
  simp [gridStay, hdur, stayExp, expFactor]

/-- On a grid, zero durations make the Move soft rule equal to the usual soft rule. -/
theorem gridMetricPiMove_eq_gridMetricPi_of_dur_eq_zero
    (hW : W.Fits) (m : MetricPar) (hr : W.Keeps r)
    (hdur : ∀ b x y, W.dur b x y = 0)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) (b : Ar) :
    (W.gridHier r).metricPiMove m (gridBar Vbar) (gridBarL VLbar) (gridAt x) b =
      (W.gridHier r).metricPi m (gridBar Vbar) (gridBarL VLbar) (gridAt x) b := by
  have hQ : (W.gridHier r).metricQMove m (gridBar Vbar) (gridBarL VLbar) (gridAt x) =
      (W.gridHier r).metricQ m (gridBar Vbar) (gridBarL VLbar) (gridAt x) :=
    funext fun b => gridMetricQMove_eq_gridMetricQ_of_dur_eq_zero W hW m hr hdur Vbar VLbar x b
  unfold Hierarchy.metricPiMove Hierarchy.metricPi
  rw [hQ]

end GridZero

end WideModel

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] (O : WideOpen H A Ar J S Y) [Fintype Ar]
variable [Fintype H] [Fintype A] {φ : S → Ar → ℝ} {m : MetricPar}

/-- A behaviour follows its own soft Move rule on the continuum. -/
def FollowsMove (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (φ : S → Ar → ℝ) : Prop :=
  IsBehaviour φ ∧ ∀ x ∉ O.terminal, ∀ b,
    φ x b = (O.under φ).widePiMove m Vbar VLbar x b

/-- The exponential form of a soft rule is precisely a law satisfying the one-state equation. -/
theorem softRule_iff_lawsOn {t : Finset Ar} (ht : t.Nonempty) (β : ℝ) (Q q : Ar → ℝ) :
    (∀ a, q a = softRule t β Q a) ↔
      q ∈ Constrained.lawsOn t.toList ∧ ∀ a ∈ t.toList,
        q a = Real.exp (Real.log 2 * (β * Q a)) /
          ((t.toList.map fun c => Real.exp (Real.log 2 * (β * Q c))).sum) := by
  have e : ∀ a, Real.exp (Real.log 2 * (β * Q a)) = (2 : ℝ) ^ (β * Q a) := fun a =>
    (Real.rpow_def_of_pos two_pos _).symm
  have e' : ((t.toList.map fun c => Real.exp (Real.log 2 * (β * Q c))).sum) =
      ∑ c ∈ t, (2 : ℝ) ^ (β * Q c) := by
    rw [Finset.sum_map_toList]
    exact Finset.sum_congr rfl fun c _ => e c
  have h1 : ∀ a ∈ t, softRule t β Q a = Real.exp (Real.log 2 * (β * Q a)) /
      ((t.toList.map fun c => Real.exp (Real.log 2 * (β * Q c))).sum) := fun a ha => by
    rw [e', e, softRule, ite_eq_left ha]
  constructor
  · intro h
    refine ⟨⟨fun a => h a ▸ softRule_nonneg t β Q a, fun a ha => ?_, ?_⟩, fun a ha => ?_⟩
    · rw [h a, softRule, ite_eq_right fun h2 => ha (Finset.mem_toList.2 h2)]
    · rw [Finset.sum_map_toList, Finset.sum_congr rfl fun a _ => h a]
      exact softRule_sum ht β Q
    · rw [h a, h1 a (Finset.mem_toList.1 ha)]
  · rintro ⟨h2, h3⟩ a
    by_cases ha : a ∈ t
    · rw [h3 a (Finset.mem_toList.2 ha), h1 a ha]
    · rw [h2.2.1 a fun h4 => ha (Finset.mem_toList.1 h4), softRule, ite_eq_right ha]

/-- The continuum Move rule as a `StepRule`, with exponential scores. -/
noncomputable def moveStepRule (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    Constrained.StepRule S Ar where
  rank := O.rank
  moves x := x ∉ O.terminal
  menu _ := Finset.univ.toList
  score φ x b := Real.log 2 * (m.β * (O.under φ).wideQMove m Vbar VLbar x b)

/-- The power of all used as the picked-rule criterion. -/
noncomputable def movePower (m : MetricPar) (Vbar : H → S → ℝ)
    (φ : S → Ar → ℝ) (x : S) : ℝ :=
  (O.under φ).wideP m Vbar x

/-- A global behaviour that follows the Move rule and is picked by greatest present power. -/
def PickedMove (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (φ : S → Ar → ℝ) : Prop := by
  classical
  exact IsBehaviour φ ∧ (O.moveStepRule m Vbar VLbar).Picked [O.movePower m Vbar] φ

/-- The continuum predicate and the `StepRule` predicate are equivalent for global behaviours. -/
theorem followsMove_iff_stepRule [Nonempty Ar] (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    O.FollowsMove m Vbar VLbar φ ↔
      IsBehaviour φ ∧ (O.moveStepRule m Vbar VLbar).Follows φ := by
  unfold FollowsMove Constrained.StepRule.Follows
  apply and_congr_right
  intro hφ
  constructor
  · intro h x hx
    exact (softRule_iff_lawsOn (Finset.univ_nonempty) m.β
      ((O.under φ).wideQMove m Vbar VLbar x) (φ x)).1 (h x hx)
  · intro h x hx
    apply (softRule_iff_lawsOn (Finset.univ_nonempty) m.β
      ((O.under φ).wideQMove m Vbar VLbar x) (φ x)).2
    exact h x hx

/-- A picked Move behaviour follows the Move rule. -/
theorem PickedMove.followsMove [Nonempty Ar] {φ : S → Ar → ℝ}
    (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (h : O.PickedMove m Vbar VLbar φ) : O.FollowsMove m Vbar VLbar φ :=
  (O.followsMove_iff_stepRule m Vbar VLbar).2 ⟨h.1, h.2.1⟩

/-- With zero durations, `FollowsMove` is exactly the already-defined `Follows`. -/
theorem followsMove_iff_follows_of_dur_eq_zero
    (hdur : ∀ b x y, O.dur b x y = 0) (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    O.FollowsMove m Vbar VLbar φ ↔ O.Follows m Vbar VLbar φ := by
  have hdur' : ∀ b x y, (O.under φ).dur b x y = 0 := hdur
  have hπ := WideModel.widePiMove_eq_widePi_of_dur_eq_zero (O.under φ) hdur' m Vbar VLbar
  simp only [FollowsMove, Follows, hπ]

/-- The zero-duration Move rule has a solution, by the existing continuum theorem. -/
theorem exists_followsMove_of_dur_eq_zero [Nonempty Ar]
    (hO : O.Fits) (hζ : 0 < m.ζ) (hdur : ∀ b x y, O.dur b x y = 0)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  obtain ⟨φ, hφ⟩ := O.exists_follows hO hζ Vbar VLbar
  exact ⟨φ, (O.followsMove_iff_follows_of_dur_eq_zero hdur m Vbar VLbar).2 hφ⟩

variable [MeasurableSingletonClass Y] {r : SimpleFunc Y Y}

/-- A behaviour follows its own soft Move rule on a rank-keeping grid. -/
def FollowsOnMove (m : MetricPar) (r : SimpleFunc Y Y)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (φ : S → Ar → ℝ) : Prop :=
  IsBehaviour φ ∧ ∀ x ∉ O.terminal, ∀ b, φ x b =
    ((O.under φ).gridHier r).metricPiMove m (WideModel.gridBar Vbar)
      (WideModel.gridBarL VLbar) (WideModel.gridAt x) b

/-- The grid Move rule as a `StepRule`, with exponential scores. -/
noncomputable def gridMoveStepRule (m : MetricPar) (r : SimpleFunc Y Y)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) : Constrained.StepRule S Ar where
  rank := O.rank
  moves x := x ∉ O.terminal
  menu _ := Finset.univ.toList
  score φ x b := Real.log 2 * (m.β * ((O.under φ).gridHier r).metricQMove m
    (WideModel.gridBar Vbar) (WideModel.gridBarL VLbar) (WideModel.gridAt x) b)

/-- The grid power of all used as the picked-rule criterion. -/
noncomputable def gridMovePower (m : MetricPar) (r : SimpleFunc Y Y)
    (Vbar : H → S → ℝ) (φ : S → Ar → ℝ) (x : S) : ℝ :=
  ((O.under φ).gridHier r).metricP m (WideModel.gridBar Vbar) (WideModel.gridAt x)

/-- A global grid behaviour that follows the Move rule and is picked by greatest present power. -/
def PickedOnMove (m : MetricPar) (r : SimpleFunc Y Y)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) (φ : S → Ar → ℝ) : Prop := by
  classical
  exact IsBehaviour φ ∧ (O.gridMoveStepRule m r Vbar VLbar).Picked [O.gridMovePower m r Vbar] φ

/-- The grid predicate and its `StepRule` form are equivalent for global behaviours. -/
theorem followsOnMove_iff_stepRule [Nonempty Ar] (m : MetricPar) (r : SimpleFunc Y Y)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    O.FollowsOnMove m r Vbar VLbar φ ↔
      IsBehaviour φ ∧ (O.gridMoveStepRule m r Vbar VLbar).Follows φ := by
  unfold FollowsOnMove Constrained.StepRule.Follows
  apply and_congr_right
  intro hφ
  constructor
  · intro h x hx
    exact (softRule_iff_lawsOn (Finset.univ_nonempty) m.β
      (((O.under φ).gridHier r).metricQMove m (WideModel.gridBar Vbar)
        (WideModel.gridBarL VLbar) (WideModel.gridAt x)) (φ x)).1 (h x hx)
  · intro h x hx
    apply (softRule_iff_lawsOn (Finset.univ_nonempty) m.β
      (((O.under φ).gridHier r).metricQMove m (WideModel.gridBar Vbar)
        (WideModel.gridBarL VLbar) (WideModel.gridAt x)) (φ x)).2
    exact h x hx

/-- A picked grid Move behaviour follows the grid Move rule. -/
theorem PickedOnMove.followsOnMove [Nonempty Ar] {φ : S → Ar → ℝ}
    (m : MetricPar) (r : SimpleFunc Y Y) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (h : O.PickedOnMove m r Vbar VLbar φ) : O.FollowsOnMove m r Vbar VLbar φ :=
  (O.followsOnMove_iff_stepRule m r Vbar VLbar).2 ⟨h.1, h.2.1⟩

/-- With zero durations, the grid Move predicate is exactly `FollowsOn`. -/
theorem followsOnMove_iff_followsOn_of_dur_eq_zero
    (hO : O.Fits) (hr : O.Keeps r) (hdur : ∀ b x y, O.dur b x y = 0)
    (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    O.FollowsOnMove m r Vbar VLbar φ ↔ O.FollowsOn m r Vbar VLbar φ := by
  unfold FollowsOnMove FollowsOn
  apply and_congr_right
  intro hφ
  have hdur' : ∀ b x y, (O.under φ).dur b x y = 0 := hdur
  have hπ := WideModel.gridMetricPiMove_eq_gridMetricPi_of_dur_eq_zero
    (O.under φ) (hO φ hφ) m hr hdur' Vbar VLbar
  simp only [hπ]

/-- The zero-duration grid Move rule has a solution, by `exists_followsOn`. -/
theorem exists_followsOnMove_of_dur_eq_zero [Nonempty Ar]
    (hO : O.Fits) (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hr : O.Keeps r)
    (hdur : ∀ b x y, O.dur b x y = 0) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    ∃ φ, O.FollowsOnMove m r Vbar VLbar φ := by
  obtain ⟨φ, hφ⟩ := O.exists_followsOn hO hζ hp hr Vbar VLbar
  exact ⟨φ, (O.followsOnMove_iff_followsOn_of_dur_eq_zero hO hr hdur m Vbar VLbar).2 hφ⟩

end WideOpen

end SafeAgents
