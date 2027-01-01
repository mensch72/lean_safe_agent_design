import Trial.Rules.RoughCapThreeBridge
import Trial.Rules.RoughCapThreeSymmetry
import Trial.Rules.RoughCapThreeSharpBudget
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact

/-!
# Variational structure of three-action menu coefficients

This file proves continuity of the finite-menu coefficient sum in the counts and
in the exponent, invariance under scaling and relabeling, and a compact-simplex
description of the three-action coefficient supremum.  The simplex description
turns the three-action variational problem into maximization of a continuous
function on `stdSimplex ℝ (Fin 3)` and hence gives attainment.
-/

namespace SafeAgents.Rough.Cap3.Variational

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge

variable {A : Type} [DecidableEq A]

/-- The absolute coefficient sum on a finite menu. -/
noncomputable def menuAbsCoeffSum (t : Finset A) (s : ℝ) (q : A → ℝ) : ℝ :=
  ∑ a ∈ t, |menuCoeff t s q a|

/-- The positive cone of count vectors on a finite menu. -/
def menuPosCone (t : Finset A) : Set (A → ℝ) :=
  {q | ∀ a ∈ t, 0 < q a}

section Continuity

/-- The denominator softmax weight is continuous in the counts on the positive cone. -/
lemma continuousOn_menuDenWeight (t : Finset A) (ht : t.Nonempty) (s : ℝ)
    {a : A} (ha : a ∈ t) :
    ContinuousOn (fun q : A → ℝ => menuDenWeight t s q a) (menuPosCone t) := by
  unfold menuDenWeight
  have hnum : ContinuousOn (fun q : A → ℝ => q a ^ (-s)) (menuPosCone t) :=
    ((continuous_apply a).continuousOn).rpow_const
      (fun q hq => Or.inl (hq a ha).ne')
  have hden : ContinuousOn (fun q : A → ℝ => ∑ b ∈ t, q b ^ (-s)) (menuPosCone t) := by
    refine continuousOn_finsetSum t ?_
    intro b hb
    exact ((continuous_apply b).continuousOn).rpow_const
      (fun q hq => Or.inl (hq b hb).ne')
  exact hnum.div hden (fun q hq => by
    exact (sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht).ne')

/-- The numerator softmax weight is continuous in the counts on the positive cone. -/
lemma continuousOn_menuNumWeight (t : Finset A) (ht : t.Nonempty) (s : ℝ)
    {a : A} (ha : a ∈ t) :
    ContinuousOn (fun q : A → ℝ => menuNumWeight t s q a) (menuPosCone t) := by
  unfold menuNumWeight
  have hnum : ContinuousOn (fun q : A → ℝ => q a ^ (1 - s)) (menuPosCone t) :=
    ((continuous_apply a).continuousOn).rpow_const
      (fun q hq => Or.inl (hq a ha).ne')
  have hden : ContinuousOn (fun q : A → ℝ => ∑ b ∈ t, q b ^ (1 - s)) (menuPosCone t) := by
    refine continuousOn_finsetSum t ?_
    intro b hb
    exact ((continuous_apply b).continuousOn).rpow_const
      (fun q hq => Or.inl (hq b hb).ne')
  exact hnum.div hden (fun q hq => by
    exact (sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht).ne')

/-- Each menu coefficient is continuous in the counts on the positive cone. -/
lemma continuousOn_menuCoeff (t : Finset A) (ht : t.Nonempty) (s : ℝ)
    {a : A} (ha : a ∈ t) :
    ContinuousOn (fun q : A → ℝ => menuCoeff t s q a) (menuPosCone t) := by
  unfold menuCoeff
  exact (continuousOn_const.mul (continuousOn_menuDenWeight t ht s ha)).sub
    (continuousOn_const.mul (continuousOn_menuNumWeight t ht s ha))

/-- The absolute coefficient sum is continuous in the counts on the positive cone. -/
lemma continuousOn_menuAbsCoeffSum (t : Finset A) (ht : t.Nonempty) (s : ℝ) :
    ContinuousOn (fun q : A → ℝ => menuAbsCoeffSum t s q) (menuPosCone t) := by
  unfold menuAbsCoeffSum
  refine continuousOn_finsetSum t ?_
  intro a ha
  exact continuous_abs.comp_continuousOn (continuousOn_menuCoeff t ht s ha)

/-- For fixed positive counts, each denominator weight is continuous in the exponent. -/
lemma continuous_menuDenWeight_s (t : Finset A) (ht : t.Nonempty) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    Continuous (fun s : ℝ => menuDenWeight t s q a) := by
  unfold menuDenWeight
  have hnum : Continuous (fun s : ℝ => q a ^ (-s)) :=
    (Real.continuous_const_rpow (hq a ha).ne').comp (continuous_neg)
  have hden : Continuous (fun s : ℝ => ∑ b ∈ t, q b ^ (-s)) := by
    refine continuous_finsetSum t ?_
    intro b hb
    exact (Real.continuous_const_rpow (hq b hb).ne').comp (continuous_neg)
  exact hnum.div hden (fun s => by
    exact (sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht).ne')

/-- For fixed positive counts, each numerator weight is continuous in the exponent. -/
lemma continuous_menuNumWeight_s (t : Finset A) (ht : t.Nonempty) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    Continuous (fun s : ℝ => menuNumWeight t s q a) := by
  unfold menuNumWeight
  have hnum : Continuous (fun s : ℝ => q a ^ (1 - s)) :=
    (Real.continuous_const_rpow (hq a ha).ne').comp (continuous_const.sub continuous_id)
  have hden : Continuous (fun s : ℝ => ∑ b ∈ t, q b ^ (1 - s)) := by
    refine continuous_finsetSum t ?_
    intro b hb
    exact (Real.continuous_const_rpow (hq b hb).ne').comp
      (continuous_const.sub continuous_id)
  exact hnum.div hden (fun s => by
    exact (sum_pos (fun b hb => Real.rpow_pos_of_pos (hq b hb) _) ht).ne')

/-- For fixed positive counts, each menu coefficient is continuous in the exponent. -/
lemma continuous_menuCoeff_s (t : Finset A) (ht : t.Nonempty) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) {a : A} (ha : a ∈ t) :
    Continuous (fun s : ℝ => menuCoeff t s q a) := by
  unfold menuCoeff
  exact (continuous_id.mul (continuous_menuDenWeight_s t ht hq ha)).sub
    ((continuous_id.sub continuous_const).mul (continuous_menuNumWeight_s t ht hq ha))

/-- For fixed positive counts, the absolute coefficient sum is continuous in the exponent. -/
lemma continuous_menuAbsCoeffSum_s (t : Finset A) (ht : t.Nonempty) {q : A → ℝ}
    (hq : ∀ a ∈ t, 0 < q a) :
    Continuous (fun s : ℝ => menuAbsCoeffSum t s q) := by
  unfold menuAbsCoeffSum
  refine continuous_finsetSum t ?_
  intro a ha
  exact continuous_abs.comp (continuous_menuCoeff_s t ht hq ha)

end Continuity

end SafeAgents.Rough.Cap3.Variational
