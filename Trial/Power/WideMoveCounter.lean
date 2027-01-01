import Mathlib
import Trial.Power.WideMoveSound
import Trial.Power.WideGridNoZero

/-!
# A positive-duration counterexample to arbitrary-behaviour present-stay continuity

The landing measure has an atom at `1` and Lebesgue measure on `(0, 1)`. One robot
action aims only at the atom, and the other only at `(0, 1)`. The terminal player
count is `1 / z` on `(0, 1)`. Consequently the one-step count is integrable at the
face law selecting the first action, but nonintegrable at every law giving the second
action positive probability. Lean's Bochner integral of a nonintegrable function is
zero, so the present lack jumps.
-/

namespace SafeAgents.WideOpen.MoveCounter

open MeasureTheory Set Filter Constrained
open scoped Topology

noncomputable section

/-- An atom at `1` plus unit Lebesgue measure on `(0, 1)`. -/
def landingMeasure : Measure ℝ :=
  Measure.dirac 1 + volume.restrict (Ioo 0 1)

/-- The aiming density supported at the atom. -/
def atomAim (z : ℝ) : ℝ :=
  ({1} : Set ℝ).indicator (fun _ => 1) z

/-- The aiming density supported on `(0, 1)`. -/
def singularAim (z : ℝ) : ℝ :=
  (Ioo 0 1).indicator (fun _ => 1) z

/-- The terminal count, nonintegrable on the second action's support. -/
def terminalCount (z : ℝ) : ℝ :=
  if z ∈ Ioo (0 : ℝ) 1 then z⁻¹ else 1

/-- One nonterminal state and one terminal state for each real landing. -/
def model : WideOpen Unit Empty Bool Unit (Option ℝ) ℝ where
  terminal := Set.range Option.some
  border := ∅
  next
    | none, z => some z
    | some x, _ => some x
  vol _ := landingMeasure
  actW h a := a.elim
  humans _ := 1
  aimIf _ _ _ b _ z := if b then singularAim z else atomAim z
  move _ _ _ := 1 / 2
  dur _ _ _ := 1
  rank
    | none => 1
    | some _ => 0

/-- All scale exponents and rates are one. -/
def params : MetricPar where
  ζ := 1
  ξ := 1
  η := 1
  β := 1
  p₀ := 1
  ωH := 1
  ωr := 1

/-- Terminal player counts. -/
def Vbar (_ : Unit) : Option ℝ → ℝ
  | none => 1
  | some z => terminalCount z

/-- Terminal long-term counts. -/
def VLbar (_ : Option ℝ) : ℝ := 1

/-- The old behaviour is constant and measurable; only the terminal count is irregular. -/
def oldBehaviour (_ : Option ℝ) : Bool → ℝ
  | false => 1
  | true => 0

/-- The face law selecting the atom-supported action. -/
def faceLaw : Bool → ℝ
  | false => 1
  | true => 0

/-- Interior laws converging to `faceLaw`. -/
def law (n : ℕ) : Bool → ℝ
  | false => 1 - 1 / ((n : ℝ) + 1)
  | true => 1 / ((n : ℝ) + 1)

/-- The present lack after replacing the old behaviour at the nonterminal state by `q`. -/
def presentLack (q : Bool → ℝ) : ℝ :=
  model.lowFor params (fun h => model.countAt (model.densAt params) id Vbar q h none
    (model.numbers params Vbar VLbar oldBehaviour))

theorem landingMeasure_univ : landingMeasure univ = 2 := by
  simp [landingMeasure, Real.volume_Ioo]
  norm_num

/-- The landing measure is finite. -/
instance : IsFiniteMeasure landingMeasure :=
  ⟨by rw [landingMeasure_univ]; norm_num⟩

theorem landingMeasure_real_univ : landingMeasure.real univ = 2 := by
  rw [Measure.real_def, landingMeasure_univ]
  norm_num

theorem integral_atomAim : ∫ z, atomAim z ∂landingMeasure = 1 := by
  change (∫ z, ({1} : Set ℝ).indicator (fun _ => 1) z ∂landingMeasure) = 1
  rw [integral_indicator (measurableSet_singleton (1 : ℝ)), setIntegral_const]
  simp [landingMeasure, Measure.real_def, Measure.restrict_apply, Real.volume_singleton]

theorem integral_singularAim : ∫ z, singularAim z ∂landingMeasure = 1 := by
  change (∫ z, (Ioo 0 1).indicator (fun _ => 1) z ∂landingMeasure) = 1
  rw [integral_indicator measurableSet_Ioo, setIntegral_const]
  simp [landingMeasure, Measure.real_def, Measure.restrict_apply, Real.volume_Ioo]

theorem integrable_atomAim : Integrable atomAim landingMeasure := by
  change Integrable (({1} : Set ℝ).indicator (fun _ => 1)) landingMeasure
  rw [integrable_indicator_iff (measurableSet_singleton (1 : ℝ))]
  exact integrableOn_const (measure_ne_top _ _)

theorem integrable_singularAim : Integrable singularAim landingMeasure := by
  change Integrable ((Ioo 0 1).indicator (fun _ => 1)) landingMeasure
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const (measure_ne_top _ _)

theorem integral_half : ∫ _z : ℝ, (1 / 2 : ℝ) ∂landingMeasure = 1 := by
  rw [integral_const, landingMeasure_real_univ]
  norm_num

/-- The mixed aiming density in any behaviour. -/
theorem under_aim (φ : Option ℝ → Bool → ℝ) (h : Unit) (a : Option Empty) (j : Unit)
    (x : Option ℝ) (z : ℝ) :
    (model.under φ).aim h a j x z =
      φ x false * atomAim z + φ x true * singularAim z := by
  simp [model, WideOpen.under, atomAim, singularAim, Fintype.sum_bool, add_comm]

/-- The mixed aiming density is integrable. -/
theorem integrable_under_aim (φ : Option ℝ → Bool → ℝ) (x : Option ℝ) :
    Integrable (fun z => φ x false * atomAim z + φ x true * singularAim z) landingMeasure :=
  (integrable_atomAim.const_mul _).add (integrable_singularAim.const_mul _)

/-- The integral of the mixed aiming density is the sum of the two probabilities. -/
theorem integral_under_aim (φ : Option ℝ → Bool → ℝ) (x : Option ℝ) :
    (∫ z, φ x false * atomAim z + φ x true * singularAim z ∂landingMeasure) =
      φ x false + φ x true := by
  rw [integral_add (integrable_atomAim.const_mul _) (integrable_singularAim.const_mul _),
    integral_const_mul, integral_const_mul, integral_atomAim, integral_singularAim]
  norm_num

/-- The concrete open model satisfies all pointwise conditions for every behaviour. -/
theorem model_fits : model.Fits := by
  intro φ hφ
  refine
    { vol_fin := fun x => by change IsFiniteMeasure landingMeasure; infer_instance
      actW_pos := fun h a => a.elim
      humans_pos := by intros; norm_num [model, WideOpen.under]
      aim_nonneg := by
        intro h a j x z
        rw [under_aim]
        exact add_nonneg (mul_nonneg (hφ.nonneg x false) (by
          unfold atomAim
          exact Set.indicator_nonneg (s := ({1} : Set ℝ)) (f := fun _ : ℝ => (1 : ℝ)) (fun _ _ => zero_le_one) z))
          (mul_nonneg (hφ.nonneg x true) (by
            unfold singularAim
            exact Set.indicator_nonneg (s := Ioo (0 : ℝ) 1) (f := fun _ : ℝ => (1 : ℝ)) (fun _ _ => zero_le_one) z))
      aim_int := by
        intro h a j x
        change Integrable (fun z => (model.under φ).aim h a j x z) landingMeasure
        simp_rw [under_aim]
        exact integrable_under_aim φ x
      aim_le := by
        intro h a j x hx
        change (∫ z, (model.under φ).aim h a j x z ∂landingMeasure) ≤ 1
        simp_rw [under_aim]
        rw [integral_under_aim]
        have hs := hφ.sum_one x
        rw [Fintype.sum_bool] at hs
        linarith
      aim_rank := by
        intro h a j x hx z hrank
        cases x <;> simp_all [model, WideOpen.under]
      move_nonneg := by intros; norm_num [model, WideOpen.under]
      move_int := by
        intro b x
        change Integrable (fun _z : ℝ => (1 / 2 : ℝ)) landingMeasure
        exact integrable_const _
      move_prob := by
        intro b x hx
        change (∫ _z : ℝ, (1 / 2 : ℝ) ∂landingMeasure) = 1
        exact integral_half
      move_rank := by
        intro b x hx z hrank
        cases x <;> simp_all [model, WideOpen.under]
      dur_nonneg := by intros; norm_num [model, WideOpen.under]
      robot_nonneg := hφ.nonneg
      robot_sum := hφ.sum_one }

end

theorem oldBehaviour_isBehaviour : WideOpen.IsBehaviour oldBehaviour where
  nonneg := by intro x b; cases b <;> norm_num [oldBehaviour]
  sum_one := by intro x; simp [Fintype.sum_bool, oldBehaviour]

theorem none_not_terminal : (none : Option ℝ) ∉ model.terminal := by
  simp [model]

theorem some_mem_terminal (z : ℝ) : (some z : Option ℝ) ∈ model.terminal := ⟨z, rfl⟩

theorem densAt_formula (q : Bool → ℝ) (h : Unit) (x : Option ℝ) (z : ℝ) :
    model.densAt params q h x z = q false * atomAim z + q true * singularAim z := by
  rw [WideOpen.densAt]
  rw [WideModel.NoZero.countDens_eq_sum_aim (model.under (fun _ => q)) (m := params) (by simp [params]) h x z]
  simp only [WideOpen.under]
  -- sum over Option Empty and Bool
  rw [Fintype.sum_option]
  simp [model, atomAim, singularAim]
  ring

theorem numbers_terminal (z : ℝ) :
    model.numbers params Vbar VLbar oldBehaviour (some (), some z) = terminalCount z := by
  rw [WideOpen.numbers]
  have h := WideModel.wideV_end (W := model.under oldBehaviour) (m := params)
    (model_fits oldBehaviour oldBehaviour_isBehaviour) (by simp [params]) (Vbar := Vbar) (h := ())
    (x := some z) (some_mem_terminal z)
  simpa [Vbar] using h

theorem countAt_eq (q : Bool → ℝ) :
    model.countAt (model.densAt params) id Vbar q () none
        (model.numbers params Vbar VLbar oldBehaviour) =
      1 + ∫ z, (q false * atomAim z + q true * singularAim z) * terminalCount z
        ∂ landingMeasure := by
  rw [WideOpen.countAt]
  simp only [none_not_terminal, ite_false]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  rw [densAt_formula]
  simp only [id_eq]
  have hnext : model.next (none : Option ℝ) z = some z := rfl
  rw [hnext, numbers_terminal]

theorem lowFor_params (v : Unit → ℝ) (hv : 0 < v ()) :
    model.lowFor params v = (v ())⁻¹ := by
  unfold WideOpen.lowFor
  have h1 : model.humans (default : Unit) = 1 := rfl
  simp only [params, levelP, levelI, Fintype.sum_unique, h1]
  have hlg : Real.logb 2 (2 ^ (-Real.logb 2 (v ()))) = -Real.logb 2 (v ()) :=
    Real.logb_rpow (b := 2) two_pos (by norm_num)
  have hrp : (2 : ℝ) ^ (-Real.logb 2 (v ())) = (v ())⁻¹ := by
    rw [Real.rpow_neg zero_le_two, Real.rpow_logb two_pos (by norm_num) hv]
  simp only [mul_one, one_mul, div_one, neg_mul, neg_neg]
  rw [hlg, hrp]

theorem faceLaw_mem : faceLaw ∈ lawsOn (Finset.univ.toList : List Bool) := by
  rw [WideOpen.lawsOn_univ_eq_probs]
  refine ⟨?_, ?_⟩
  · intro b; cases b <;> norm_num [faceLaw]
  · simp [faceLaw, Fintype.sum_bool]

theorem law_mem (n : ℕ) : law n ∈ lawsOn (Finset.univ.toList : List Bool) := by
  rw [WideOpen.lawsOn_univ_eq_probs]
  refine ⟨?_, ?_⟩
  · intro b
    cases b
    · simp [law]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [inv_eq_one_div, div_le_one hpos]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    · simp [law]
      positivity
  · simp [law, Fintype.sum_bool]

theorem countAt_faceLaw :
    model.countAt (model.densAt params) id Vbar faceLaw () none
        (model.numbers params Vbar VLbar oldBehaviour) = 2 := by
  rw [countAt_eq]
  have h : (fun z : ℝ => (faceLaw false * atomAim z + faceLaw true * singularAim z) *
      terminalCount z) = atomAim := by
    funext z
    by_cases hz : z = 1
    · subst hz
      simp [faceLaw, atomAim, terminalCount]
    · have hmem : z ∉ ({1} : Set ℝ) := by simpa using hz
      simp [faceLaw, atomAim, Set.indicator, hmem]
  rw [h, integral_atomAim]
  norm_num

theorem law_false (n : ℕ) : law n false = 1 - 1 / ((n : ℝ) + 1) := rfl
theorem law_true (n : ℕ) : law n true = 1 / ((n : ℝ) + 1) := rfl

theorem law_integrand_not_integrable (n : ℕ) :
    ¬ Integrable (fun z : ℝ =>
      (law n false * atomAim z + law n true * singularAim z) * terminalCount z)
      landingMeasure := by
  intro hf
  let c : ℝ := 1 / ((n : ℝ) + 1)
  have hc : 0 < c := by positivity
  have hmeas : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
  have h1 : Integrable (fun z : ℝ =>
      (law n false * atomAim z + law n true * singularAim z) * terminalCount z)
      (landingMeasure.restrict (Ioo (0 : ℝ) 1)) := hf.integrableOn
  have hres : landingMeasure.restrict (Ioo (0 : ℝ) 1) = volume.restrict (Ioo (0 : ℝ) 1) := by
    have hd : (Measure.dirac (1 : ℝ)).restrict (Ioo (0 : ℝ) 1) = 0 := by
      rw [MeasureTheory.restrict_dirac' measurableSet_Ioo]
      simp
    rw [landingMeasure, MeasureTheory.Measure.restrict_add, hd, zero_add]
    rw [MeasureTheory.Measure.restrict_restrict hmeas, Set.inter_self]
  rw [hres] at h1
  have hae : (fun z : ℝ => (law n false * atomAim z + law n true * singularAim z) *
      terminalCount z) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (fun z => c * z⁻¹) := by
    filter_upwards [ae_restrict_mem hmeas] with z hz
    obtain ⟨hz0, hz1⟩ := hz
    have hz1' : z ≠ 1 := by linarith
    have ha0 : atomAim z = 0 := by simp [atomAim, Set.indicator, hz1']
    have hs1 : singularAim z = 1 := by simp [singularAim, Set.indicator, hz0, hz1]
    have ht : terminalCount z = z⁻¹ := by simp [terminalCount, hz0, hz1]
    simp [law_false, law_true, c, ha0, hs1, ht]
  have hg : Integrable (fun z : ℝ => c * z⁻¹) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    h1.congr hae
  have hzi : Integrable (fun z : ℝ => z⁻¹) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have h2 : Integrable (fun z : ℝ => c⁻¹ * (c * z⁻¹)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      hg.const_mul c⁻¹
    refine h2.congr (Eventually.of_forall fun z => ?_)
    change c⁻¹ * (c * z⁻¹) = z⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hpow : Integrable (fun z : ℝ => z ^ (-1 : ℝ)) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa only [Real.rpow_neg_one] using hzi
  have hiff := intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-1 : ℝ)) (t := 1) one_pos
  have : (-1 : ℝ) < -1 := hiff.mp hpow
  norm_num at this

theorem countAt_law (n : ℕ) :
    model.countAt (model.densAt params) id Vbar (law n) () none
        (model.numbers params Vbar VLbar oldBehaviour) = 1 := by
  rw [countAt_eq]
  rw [MeasureTheory.integral_undef (law_integrand_not_integrable n)]
  norm_num

theorem presentLack_faceLaw : presentLack faceLaw = 1 / 2 := by
  unfold presentLack
  have hpos : 0 < (fun _ : Unit => model.countAt (model.densAt params) id Vbar faceLaw () none
      (model.numbers params Vbar VLbar oldBehaviour)) () := by
    change 0 < model.countAt (model.densAt params) id Vbar faceLaw () none
      (model.numbers params Vbar VLbar oldBehaviour)
    rw [countAt_faceLaw]
    norm_num
  rw [lowFor_params _ hpos]
  change (model.countAt (model.densAt params) id Vbar faceLaw () none
      (model.numbers params Vbar VLbar oldBehaviour))⁻¹ = 1 / 2
  rw [countAt_faceLaw]
  norm_num

theorem presentLack_law (n : ℕ) : presentLack (law n) = 1 := by
  unfold presentLack
  have hpos : 0 < (fun _ : Unit => model.countAt (model.densAt params) id Vbar (law n) () none
      (model.numbers params Vbar VLbar oldBehaviour)) () := by
    change 0 < model.countAt (model.densAt params) id Vbar (law n) () none
      (model.numbers params Vbar VLbar oldBehaviour)
    rw [countAt_law n]
    norm_num
  rw [lowFor_params _ hpos]
  change (model.countAt (model.densAt params) id Vbar (law n) () none
      (model.numbers params Vbar VLbar oldBehaviour))⁻¹ = 1
  rw [countAt_law n]
  norm_num

theorem tendsto_law : Tendsto (fun n : ℕ => law n) atTop (𝓝 faceLaw) := by
  rw [tendsto_pi_nhds]
  intro b
  cases b
  · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub h0
    simpa [law, faceLaw] using h1
  · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [law, faceLaw] using h0

theorem tendsto_law_within :
    Tendsto (fun n : ℕ => law n) atTop (𝓝[lawsOn (Finset.univ.toList : List Bool)] faceLaw) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_law
    (Eventually.of_forall law_mem)

theorem presentLack_not_continuous :
    ¬ ContinuousOn presentLack (lawsOn (Finset.univ.toList : List Bool)) := by
  intro hc
  have ht : Tendsto (fun n : ℕ => presentLack (law n)) atTop (𝓝 (presentLack faceLaw)) :=
    (hc.continuousWithinAt faceLaw_mem).tendsto.comp tendsto_law_within
  have hconst : (fun n : ℕ => presentLack (law n)) = fun _ => (1 : ℝ) := by
    funext n
    rw [presentLack_law n]
  rw [hconst] at ht
  have h2 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h1 : presentLack faceLaw = 1 := tendsto_nhds_unique ht h2
  rw [presentLack_faceLaw] at h1
  norm_num at h1

theorem wideLow_update_eq_presentLack (q : Bool → ℝ)
    (hq : q ∈ lawsOn (Finset.univ.toList : List Bool)) :
    (model.under (Function.update oldBehaviour none q)).wideLow params Vbar none = presentLack q :=
  SafeAgents.WideOpen.MoveSound.wideLow_update_eq_lowFor model_fits (by simp [params])
    oldBehaviour_isBehaviour hq

theorem withStay_eval (q : Bool → ℝ)
    (hq : q ∈ lawsOn (Finset.univ.toList : List Bool)) :
    (model.under (Function.update oldBehaviour none q)).withStay params
      ((model.under (Function.update oldBehaviour none q)).wideLow params Vbar none)
      ((model.under (Function.update oldBehaviour none q)).wideVL params Vbar VLbar) false none
      = (1 - Real.exp (-1)) * presentLack q + Real.exp (-1) := by
  rw [wideLow_update_eq_presentLack q hq]
  have hp' : IsBehaviour (Function.update oldBehaviour none q) :=
    isBehaviour_update_of_lawsOn oldBehaviour_isBehaviour hq
  have hvl : ∀ y : ℝ, (model.under (Function.update oldBehaviour none q)).wideVL params
      Vbar VLbar (some y) = 1 := by
    intro y
    have h := WideModel.wideVL_end (W := model.under (Function.update oldBehaviour none q))
      (m := params) (model_fits _ hp') (Vbar := Vbar) (VLbar := VLbar) (some_mem_terminal y)
    simpa [VLbar] using h
  change ∫ y : ℝ, (1 / 2 : ℝ) * (stayExp params.ωr 1 * presentLack q +
      expFactor params.ωr 1 * (model.under (Function.update oldBehaviour none q)).wideVL params
        Vbar VLbar (some y)) ∂ landingMeasure =
    (1 - Real.exp (-1)) * presentLack q + Real.exp (-1)
  simp only [hvl]
  have hconst : (fun y : ℝ => (1 / 2 : ℝ) * (stayExp params.ωr 1 * presentLack q +
      expFactor params.ωr 1 * 1)) = fun _ => (stayExp params.ωr 1 * presentLack q +
      expFactor params.ωr 1) * (1 / 2) := by
    funext y; ring
  rw [hconst, integral_const, smul_eq_mul, landingMeasure_real_univ]
  simp only [stayExp, expFactor, params]
  norm_num
  ring

theorem wideQMove_eval (q : Bool → ℝ) (hq : q ∈ lawsOn (Finset.univ.toList : List Bool)) :
    (model.under (Function.update oldBehaviour none q)).wideQMove params Vbar VLbar none false
      = levelL 1 ((1 - Real.exp (-1)) * presentLack q + Real.exp (-1)) := by
  rw [WideModel.wideQMove, withStay_eval q hq]
  rfl

theorem wideQMove_law (n : ℕ) :
    (model.under (Function.update oldBehaviour none (law n))).wideQMove params Vbar VLbar none false = 0 := by
  rw [wideQMove_eval _ (law_mem n), presentLack_law n]
  have h1 : (1 - Real.exp (-1)) * 1 + Real.exp (-1) = 1 := by ring
  rw [h1]
  simp [levelL]

theorem wideQMove_face_ne_zero :
    (model.under (Function.update oldBehaviour none faceLaw)).wideQMove params Vbar VLbar none false ≠ 0 := by
  rw [wideQMove_eval _ faceLaw_mem, presentLack_faceLaw]
  set x : ℝ := (1 - Real.exp (-1)) * (1 / 2) + Real.exp (-1) with hx
  have he : 0 < Real.exp (-1) := Real.exp_pos _
  have hlt : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.mpr (show (-1 : ℝ) < 0 by norm_num)
    simpa using this
  have hxpos : 0 < x := by rw [hx]; nlinarith
  have hxlt : x < 1 := by rw [hx]; nlinarith
  have hlog : Real.logb 2 x < 0 := Real.logb_neg (b := 2) (by norm_num) hxpos hxlt
  intro hzero
  unfold levelL at hzero
  norm_num at hzero
  rcases hzero with h | h | h <;> linarith

theorem wideQMove_not_continuous :
    ¬ ContinuousOn (fun q => (model.under (Function.update oldBehaviour none q)).wideQMove
        params Vbar VLbar none false) (lawsOn (Finset.univ.toList : List Bool)) := by
  intro hc
  have ht : Tendsto (fun n : ℕ => (model.under (Function.update oldBehaviour none (law n))).wideQMove
      params Vbar VLbar none false) atTop
      (𝓝 ((model.under (Function.update oldBehaviour none faceLaw)).wideQMove params Vbar VLbar none false)) :=
    (hc.continuousWithinAt faceLaw_mem).tendsto.comp tendsto_law_within
  have hconst : (fun n : ℕ => (model.under (Function.update oldBehaviour none (law n))).wideQMove
      params Vbar VLbar none false) = fun _ => (0 : ℝ) := by
    funext n
    exact wideQMove_law n
  rw [hconst] at ht
  have h2 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have h1 : (model.under (Function.update oldBehaviour none faceLaw)).wideQMove params Vbar VLbar none false = 0 :=
    tendsto_nhds_unique ht h2
  exact wideQMove_face_ne_zero h1

end SafeAgents.WideOpen.MoveCounter
