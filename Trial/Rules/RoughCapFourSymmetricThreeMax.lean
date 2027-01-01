import Trial.Rules.RoughCapFourSymmetricMaxTwo

/-!
# Tighter rational bounds for the symmetric four-entry exponent-three maximum

Building on `Trial.Rules.RoughCapFourSymmetricMaxTwo`, this file sharpens the
rational interval for the unique critical maximizer of the symmetric family
`(1, r, r, r)` at exponent three using two adjacent continued-fraction
convergents of the critical root.  The root is bracketed in an interval of
width below `10⁻¹⁶`; evaluating at the upper endpoint gives a strictly better
lower witness, and the reduced critical-value function at the lower endpoint
gives a strictly better upper certificate.

Namespaces are fresh under `SafeAgents.Rough.Cap4.SymmetricThreeMax`.
-/

namespace SafeAgents.Rough.Cap4.SymmetricThreeMax

open scoped Real Topology
open Finset Set Filter
open SafeAgents SafeAgents.Rough
open SafeAgents.Rough.FiniteMenuCap
open SafeAgents.Rough.MenuNormalize
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap4.Symmetric
open SafeAgents.Rough.Cap4.SymmetricMax.M7

/-- A tighter rational lower endpoint for the unique exponent-three maximizer. -/
noncomputable def threeMaximizerTighterLower : ℝ := 224833090 / 70941667

/-- A tighter rational upper endpoint for the unique exponent-three maximizer. -/
noncomputable def threeMaximizerTighterUpper : ℝ := 451743343 / 142538742

/-- The exact coefficient sum at the tighter upper endpoint. -/
noncomputable def fourSymmetricThreeWitnessTighterValue : ℝ :=
  37513805101873548752509252365868545695864395 /
    26734604873284346140961579344916154007215211

/-- A tighter rigorous rational upper bound for the true symmetric maximum. -/
noncomputable def fourSymmetricThreeMaxTighterUpperBound : ℝ :=
  24258518938373460462042890 / 17288086795442396733201467

lemma threeMaximizerTighter_interval_width :
    threeMaximizerTighterUpper - threeMaximizerTighterLower =
      1 / 10111935969562914 := by
  norm_num [threeMaximizerTighterUpper, threeMaximizerTighterLower]

lemma critThree_tighterLower_neg : critThree threeMaximizerTighterLower < 0 := by
  norm_num [critThree, threeMaximizerTighterLower]

lemma critThree_tighterUpper_pos : 0 < critThree threeMaximizerTighterUpper := by
  norm_num [critThree, threeMaximizerTighterUpper]

lemma two_le_threeMaximizerTighterLower :
    (2 : ℝ) ≤ threeMaximizerTighterLower := by
  norm_num [threeMaximizerTighterLower]

lemma two_lt_threeMaximizerTighterLower :
    (2 : ℝ) < threeMaximizerTighterLower := by
  norm_num [threeMaximizerTighterLower]

lemma exists_critThree_root_tighter :
    ∃ r ∈ Ioo threeMaximizerTighterLower threeMaximizerTighterUpper,
      critThree r = 0 := by
  have hcont : ContinuousOn critThree
      (Icc threeMaximizerTighterLower threeMaximizerTighterUpper) := by
    unfold critThree
    fun_prop
  have hzero : (0 : ℝ) ∈ Icc (critThree threeMaximizerTighterLower)
      (critThree threeMaximizerTighterUpper) :=
    ⟨critThree_tighterLower_neg.le, critThree_tighterUpper_pos.le⟩
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc
    (by norm_num [threeMaximizerTighterLower, threeMaximizerTighterUpper] :
      threeMaximizerTighterLower ≤ threeMaximizerTighterUpper) hcont hzero
  have hlowne : critThree threeMaximizerTighterLower ≠ 0 :=
    ne_of_lt critThree_tighterLower_neg
  have hupne : critThree threeMaximizerTighterUpper ≠ 0 :=
    ne_of_gt critThree_tighterUpper_pos
  refine ⟨r, ⟨?_, ?_⟩, hreq⟩
  · exact lt_of_le_of_ne hr.1 (Ne.symm (by
      intro h; subst r; exact hlowne hreq))
  · exact lt_of_le_of_ne hr.2 (by
      intro h; subst r; exact hupne hreq)

/-- The unique maximizer of the symmetric exponent-three family lies in the
tighter interval. -/
theorem exists_fThree_unique_maximizer_tighter :
    ∃ r₀ ∈ Ioo threeMaximizerTighterLower threeMaximizerTighterUpper,
      critThree r₀ = 0 ∧
      IsMaxOn fThree (Set.Ici 2) r₀ ∧
      ∀ r ∈ Set.Ici 2, r ≠ r₀ → fThree r < fThree r₀ := by
  obtain ⟨rOld, hrOld, hrootOld, hmaxOld, huniqueOld⟩ :=
    exists_fThree_unique_maximizer
  obtain ⟨rNew, hrNew, hrootNew⟩ := exists_critThree_root_tighter
  have hrNew2 : 2 ≤ rNew := two_le_threeMaximizerTighterLower.trans hrNew.1.le
  have hrOld2 : 2 ≤ rOld := by
    have hlow : 2 ≤ threeMaximizerLower := by norm_num [threeMaximizerLower]
    exact hlow.trans hrOld.1.le
  have heq : rNew = rOld :=
    critThree_root_unique_on_Ici hrNew2 hrOld2 hrootNew hrootOld
  subst rOld
  exact ⟨rNew, hrNew, hrootNew, hmaxOld, huniqueOld⟩

lemma fThree_tighterUpper :
    fThree threeMaximizerTighterUpper =
      fourSymmetricThreeWitnessTighterValue := by
  norm_num [fThree, threeMaximizerTighterUpper,
    fourSymmetricThreeWitnessTighterValue]

lemma gThree_tighterLower :
    gThree threeMaximizerTighterLower =
      fourSymmetricThreeMaxTighterUpperBound := by
  norm_num [gThree, threeMaximizerTighterLower,
    fourSymmetricThreeMaxTighterUpperBound]

lemma fourSymmetricThreeWitnessTighterValue_lt_maxUpperBound :
    fourSymmetricThreeWitnessTighterValue <
      fourSymmetricThreeMaxTighterUpperBound := by
  norm_num [fourSymmetricThreeWitnessTighterValue,
    fourSymmetricThreeMaxTighterUpperBound]

lemma sum_abs_menuCoeff_fourQ_three_tighterUpper :
    (∑ a : Fin 4, |menuCoeff (Finset.univ : Finset (Fin 4)) 3
      (fourQ threeMaximizerTighterUpper) a|) =
        fourSymmetricThreeWitnessTighterValue := by
  rw [sum_abs_menuCoeff_fourQ_three_of_two_le
    (by norm_num [threeMaximizerTighterUpper] : (2 : ℝ) ≤ threeMaximizerTighterUpper),
    fThree_tighterUpper]

/-- Strict rational bounds for the value at the unique exponent-three maximizer,
with the improved interval and improved endpoints. -/
theorem exists_fThree_maximizer_value_bounds_tighter :
    ∃ r₀ ∈ Ioo threeMaximizerTighterLower threeMaximizerTighterUpper,
      critThree r₀ = 0 ∧
      IsMaxOn fThree (Set.Ici 2) r₀ ∧
      fourSymmetricThreeWitnessTighterValue < fThree r₀ ∧
      fThree r₀ < fourSymmetricThreeMaxTighterUpperBound := by
  obtain ⟨r₀, hr₀, hroot, hmax, hunique⟩ :=
    exists_fThree_unique_maximizer_tighter
  have hr₀2 : 2 < r₀ := two_lt_threeMaximizerTighterLower.trans hr₀.1
  refine ⟨r₀, hr₀, hroot, hmax, ?_, ?_⟩
  · have hUpperIci : threeMaximizerTighterUpper ∈ Set.Ici (2 : ℝ) := by
      change 2 ≤ threeMaximizerTighterUpper
      norm_num [threeMaximizerTighterUpper]
    have hne : threeMaximizerTighterUpper ≠ r₀ := ne_of_gt hr₀.2
    have hlt := hunique threeMaximizerTighterUpper hUpperIci hne
    rwa [fThree_tighterUpper] at hlt
  · calc
      fThree r₀ = gThree r₀ :=
        fThree_eq_gThree_of_critThree_eq_zero (by linarith) hroot
      _ < gThree threeMaximizerTighterLower :=
        strictAntiOn_gThree two_le_threeMaximizerTighterLower hr₀2.le hr₀.1
      _ = fourSymmetricThreeMaxTighterUpperBound := gThree_tighterLower

/-- The tighter witness gives a sharp-constant lower bound at every budget at
least four. -/
theorem fourSymmetricThreeWitnessTighterValue_le_sharpMenuConstant
    {K : ℕ} (hK : 4 ≤ K) :
    fourSymmetricThreeWitnessTighterValue ≤ sharpMenuConstant K 3 := by
  have h := fourQ_three_le_sharpMenuConstant hK
    (r := threeMaximizerTighterUpper)
    (by norm_num [threeMaximizerTighterUpper])
  change fThree threeMaximizerTighterUpper ≤ sharpMenuConstant K 3 at h
  rwa [fThree_tighterUpper] at h

/-- The new witness strictly improves the previous symmetric witness. -/
lemma witness_fourSymmetricThree_lt_tighterWitness :
    fourSymmetricThreeWitnessValue <
      fourSymmetricThreeWitnessTighterValue := by
  norm_num [fourSymmetricThreeWitnessValue,
    fourSymmetricThreeWitnessTighterValue]

/-- The tighter upper certificate strictly improves the previous upper bound. -/
lemma fourSymmetricThreeMaxTighterUpperBound_lt_old :
    fourSymmetricThreeMaxTighterUpperBound <
      fourSymmetricThreeMaxUpperBound := by
  norm_num [fourSymmetricThreeMaxTighterUpperBound,
    fourSymmetricThreeMaxUpperBound]

/-- The improved lower witness is strictly below the improved upper bound. -/
lemma bracket_fourSymmetricThree_tighter :
    fourSymmetricThreeWitnessTighterValue <
      fourSymmetricThreeMaxTighterUpperBound :=
  fourSymmetricThreeWitnessTighterValue_lt_maxUpperBound

/-- A clean decimal-grid sandwich for the symmetric exponent-three maximum. -/
theorem fourSymmetricThree_decimal_grid_bracket :
    (1403192801228 / 1000000000000 : ℝ) <
        fourSymmetricThreeWitnessTighterValue ∧
      fourSymmetricThreeMaxTighterUpperBound <
        (1403192801229 / 1000000000000 : ℝ) := by
  constructor <;>
    norm_num [fourSymmetricThreeWitnessTighterValue,
      fourSymmetricThreeMaxTighterUpperBound]

/-- The improved upper certificate is far below the general four-entry cap
`31 / 19`. -/
lemma fourSymmetricThreeMaxUpperBound_lt_31_19 :
    fourSymmetricThreeMaxTighterUpperBound < (31 / 19 : ℝ) := by
  norm_num [fourSymmetricThreeMaxTighterUpperBound]

/-- The improved upper certificate is also below the five-entry exponent-three
witness `6941 / 4709`. -/
lemma fourSymmetricThreeMaxUpperBound_lt_fiveWitness :
    fourSymmetricThreeMaxTighterUpperBound < (6941 / 4709 : ℝ) := by
  norm_num [fourSymmetricThreeMaxTighterUpperBound]

end SafeAgents.Rough.Cap4.SymmetricThreeMax
