import Trial.Rules.EndlessRoomUnique
import Trial.Rules.EndlessSelfReferentialLevel

/-!
# The explicit positive root in the critical one-room case

When the softmax exponent is one, the normalized room equation is
`u + A - D - C / u = 0`.  This file isolates its closed-form positive root,
its continuity, and its strict dependence on the coefficients.
-/

namespace SafeAgents.OpenHier.CoupledEdgeParameter

open Set
open SafeAgents.OpenHier.EndlessRoomDifferent

/-- The positive root of `u² + (A - D) * u - C = 0`, when `C > 0`. -/
noncomputable def quadRoot (A C D : ℝ) : ℝ :=
  (D - A + Real.sqrt ((D - A) ^ 2 + 4 * C)) / 2

/-- The discriminant of the critical room quadratic is positive. -/
theorem quadRoot_discriminant_pos {C D A : ℝ} (hC : 0 < C) :
    0 < (D - A) ^ 2 + 4 * C := by
  nlinarith [sq_nonneg (D - A)]

/-- The closed-form root is positive whenever `C` is positive. -/
theorem quadRoot_pos {A C D : ℝ} (hC : 0 < C) : 0 < quadRoot A C D := by
  have hdisc : (D - A) ^ 2 < (D - A) ^ 2 + 4 * C := by nlinarith
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg (D - A)) hdisc
  rw [Real.sqrt_sq_eq_abs] at hsqrt
  have habs := neg_abs_le (D - A)
  unfold quadRoot
  linarith

/-- The closed-form root solves the normalized room equation with exponent one. -/
theorem normalized_one_quadRoot {A C D : ℝ} (hC : 0 < C) :
    normalizedRoomEquation 1 A C D (quadRoot A C D) = 0 := by
  have hu : 0 < quadRoot A C D := quadRoot_pos hC
  have hdisc : 0 ≤ (D - A) ^ 2 + 4 * C := (quadRoot_discriminant_pos hC).le
  have hsqrt := Real.sq_sqrt hdisc
  simp only [normalizedRoomEquation, sub_self, Real.rpow_zero, mul_one,
    Real.rpow_neg_one]
  field_simp [hu.ne']
  unfold quadRoot at hu ⊢
  field_simp [hu.ne'] at hsqrt ⊢
  nlinarith

/-- The critical positive root is unique; this is the general strict-monotonicity
argument specialized to exponent one. -/
theorem normalized_one_root_unique {A C D u v : ℝ} (hA : 0 ≤ A) (hC : 0 < C)
    (hu : 0 < u) (hv : 0 < v)
    (hu0 : normalizedRoomEquation 1 A C D u = 0)
    (hv0 : normalizedRoomEquation 1 A C D v = 0) : u = v :=
  normalizedRoomEquation_root_unique (by norm_num) (by norm_num) hA hC hu hv hu0 hv0

/-- The closed-form root is continuous in all three coefficients (with no sign
restriction needed for continuity of the formula itself). -/
theorem continuous_quadRoot :
    Continuous (fun x : ℝ × ℝ × ℝ => quadRoot x.1 x.2.1 x.2.2) := by
  unfold quadRoot
  fun_prop

/-- If `C` strictly decreases and `D` does not increase, the critical positive
root strictly decreases.  The proof compares the two normalized equations at
the first root and uses strict monotonicity in `u`. -/
theorem quadRoot_strictAnti_of_coeff {A C₁ C₂ D₁ D₂ : ℝ}
    (hA : 0 ≤ A) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hC : C₂ < C₁) (hD : D₂ ≤ D₁) :
    quadRoot A C₂ D₂ < quadRoot A C₁ D₁ := by
  let u₁ := quadRoot A C₁ D₁
  let u₂ := quadRoot A C₂ D₂
  have hu₁ : 0 < u₁ := quadRoot_pos hC₁
  have hu₂ : 0 < u₂ := quadRoot_pos hC₂
  have hroot₁ : normalizedRoomEquation 1 A C₁ D₁ u₁ = 0 :=
    normalized_one_quadRoot hC₁
  have hroot₂ : normalizedRoomEquation 1 A C₂ D₂ u₂ = 0 :=
    normalized_one_quadRoot hC₂
  have hpos : 0 < normalizedRoomEquation 1 A C₂ D₂ u₁ := by
    simp only [normalizedRoomEquation, sub_self, Real.rpow_zero, mul_one,
      Real.rpow_neg_one] at hroot₁ ⊢
    have hinv : C₂ * u₁⁻¹ < C₁ * u₁⁻¹ :=
      mul_lt_mul_of_pos_right hC (inv_pos.2 hu₁)
    linarith
  change u₂ < u₁
  rcases lt_trichotomy u₂ u₁ with h | h | h
  · exact h
  · rw [← h] at hpos
    rw [hroot₂] at hpos
    exact (lt_irrefl 0 hpos).elim
  · have hmono := normalizedRoomEquation_strictMonoOn (b := (1 : ℝ))
      (A := A) (C := C₂) (D := D₂) (by norm_num) (by norm_num) hA hC₂
      hu₁ hu₂ h
    change normalizedRoomEquation 1 A C₂ D₂ u₁ <
      normalizedRoomEquation 1 A C₂ D₂ u₂ at hmono
    rw [hroot₂] at hmono
    exact (not_lt_of_ge hpos.le hmono).elim

open SafeAgents.OpenHier.EndlessRoomDifferent.RoomRoots
open SafeAgents.OpenHier.EndlessRoomDifferent.RoomUnique
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.WholeLow

/-- The explicit root for a one-room model with outside value `v`. -/
noncomputable def edgeRoot (m : MetricPar) (d : Bool → ℝ) (v : ℝ) : ℝ :=
  quadRoot (roomA m d) (roomC m d v) (roomD m d v)

/-- The long-term levels obtained from the explicit one-room values. -/
noncomputable def edgeLevel (m : MetricPar) (d : Bool → ℝ) (v : ℝ) :
    Sit Unit Room → ℝ :=
  levelValues m.η (vals v (edgeRoot m d v * v))

/-- The soft policy obtained from the explicit one-room values. -/
noncomputable def edgePolicy (m : MetricPar) (d : Bool → ℝ)
    (aim : Bool → Meas ℝ ℝ) (v : ℝ) : Sit Unit Room → Bool → ℝ :=
  (roomData m d ∅ aim 1 v).ruleOf (vals v (edgeRoot m d v * v))

/-- The discounted staying contribution is positive for a positive rate and duration. -/
theorem stayExp_pos_of_positive {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) :
    0 < stayExp ω t := by
  unfold stayExp
  apply div_pos _ hω
  apply sub_pos.2
  rw [expFactor, Real.exp_lt_one_iff]
  have hpos : 0 < ω * t := mul_pos hω ht
  linarith

/-- The explicit root is positive for every positive edge value. -/
theorem edgeRoot_pos {m : MetricPar} {d : Bool → ℝ} {v : ℝ}
    (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) (hv : 0 < v) : 0 < edgeRoot m d v := by
  apply quadRoot_pos
  exact roomC_pos_of_positive hr hd hv

/-- The explicit root solves the normalized equation with exponent one. -/
theorem edgeRoot_normalized {m : MetricPar} {d : Bool → ℝ} {v : ℝ}
    (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) (hv : 0 < v) :
    normalizedRoomEquation 1 (roomA m d) (roomC m d v) (roomD m d v)
      (edgeRoot m d v) = 0 := by
  exact normalized_one_quadRoot (roomC_pos_of_positive hr hd hv)

/-- At `β = η`, the explicit root solves the unnormalized room equation. -/
theorem edgeRoot_roomEquation {m : MetricPar} {d : Bool → ℝ} {v : ℝ}
    (hβ : m.β = m.η) (hη : m.η ≠ 0) (hr : 0 < m.ωr)
    (hd : ∀ a, 0 < d a) (hv : 0 < v) :
    roomEquation (m.β / m.η) (roomA m d) (roomC m d v) (roomD m d v)
      (edgeRoot m d v) = 0 := by
  have hu : 0 < edgeRoot m d v := edgeRoot_pos hr hd hv
  have hb : m.β / m.η = 1 := by rw [hβ]; exact div_self hη
  rw [hb, roomEquation_eq_mul_normalized hu, edgeRoot_normalized hr hd hv, mul_zero]

/-- The explicit root gives a steady one-room policy and value family. -/
theorem edgeSteady {m : MetricPar} {d : Bool → ℝ} {aim : Bool → Meas ℝ ℝ} {v : ℝ}
    (hx : m.ξ ≠ 0) (hβ : m.β = m.η) (hη : m.η ≠ 0) (hr : 0 < m.ωr)
    (hd : ∀ a, 0 < d a) (hv : 0 < v) :
    (roomData m d ∅ aim 1 v).Steady places (edgePolicy m d aim v)
      (fun _ => vals 1 1) (vals v (edgeRoot m d v * v)) := by
  simpa only [edgePolicy] using
    (steady_of_roomEquation (m := m) (d := d) (aim := aim)
      hx (edgeRoot_pos hr hd hv) hv (edgeRoot_roomEquation hβ hη hr hd hv))

/-- Converting the explicit values to levels and back gives exactly those values. -/
theorem lowValues_edgeLevel {m : MetricPar} {d : Bool → ℝ} {v : ℝ}
    (hη : m.η ≠ 0) (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) (hv : 0 < v) :
    lowValues m.η (edgeLevel m d v) = vals v (edgeRoot m d v * v) := by
  funext s
  simpa only [lowValues, edgeLevel, levelValues] using
    (lowOf_levelL hη (vals_pos hv (mul_pos (edgeRoot_pos hr hd hv) hv) s))

/-- **An explicit `Coupled` solution for every positive edge value.**  The policy reads
`edgeLevel`, not an arbitrarily chosen auxiliary powerlessness family. -/
theorem edgeCoupled {m : MetricPar} {d : Bool → ℝ} {aim : Bool → Meas ℝ ℝ} {v : ℝ}
    (hx : m.ξ ≠ 0) (hβ : m.β = m.η) (hη : m.η ≠ 0) (hr : 0 < m.ωr)
    (hd : ∀ a, 0 < d a) (hv : 0 < v) :
    Coupled (roomData m d ∅ aim 1 v) places (edgePolicy m d aim v)
      (fun _ => vals 1 1) (edgeLevel m d v) := by
  have h := edgeSteady (m := m) (d := d) (aim := aim) hx hβ hη hr hd hv
  refine ⟨h.counts, ?_, ?_⟩
  · apply levelRecursion_iff_lowsOn.2
    change (roomData m d ∅ aim 1 v).LowsOn places (edgePolicy m d aim v)
      (fun _ => vals 1 1) (lowValues m.η (edgeLevel m d v))
    rw [lowValues_edgeLevel hη hr hd hv]
    exact h.lows
  · intro s hs hm a
    change (roomData m d ∅ aim 1 v).ruleOf (vals v (edgeRoot m d v * v)) s a =
      ruleOfLevels (roomData m d ∅ aim 1 v) (edgeLevel m d v) s a
    rw [ruleOfLevels_eq_ruleOf]
    change (roomData m d ∅ aim 1 v).ruleOf (vals v (edgeRoot m d v * v)) s a =
      (roomData m d ∅ aim 1 v).ruleOf (lowValues m.η (edgeLevel m d v)) s a
    rw [lowValues_edgeLevel hη hr hd hv]

/-- The edge coefficient `C` is continuous on positive edge values. -/
theorem continuousOn_roomC (m : MetricPar) (d : Bool → ℝ) :
    ContinuousOn (roomC m d) (Ioi 0) := by
  unfold roomC
  exact continuousOn_const.div continuousOn_id (fun _ hv => ne_of_gt hv)

/-- The edge coefficient `D` is continuous on positive edge values. -/
theorem continuousOn_roomD (m : MetricPar) (d : Bool → ℝ) :
    ContinuousOn (roomD m d) (Ioi 0) := by
  unfold roomD
  exact (continuousOn_const.div continuousOn_id (fun _ hv => ne_of_gt hv)).add
    continuousOn_const

/-- The explicit positive root varies continuously with the edge value. -/
theorem continuousOn_edgeRoot (m : MetricPar) (d : Bool → ℝ) :
    ContinuousOn (edgeRoot m d) (Ioi 0) := by
  have hC : ContinuousOn (roomC m d) (Ioi 0) := continuousOn_roomC m d
  have hD : ContinuousOn (roomD m d) (Ioi 0) := continuousOn_roomD m d
  have hDA : ContinuousOn (fun v => roomD m d v - roomA m d) (Ioi 0) :=
    hD.sub continuousOn_const
  unfold edgeRoot quadRoot
  exact (hDA.add ((hDA.pow 2).add (continuousOn_const.mul hC)).sqrt).div_const 2

/-- Increasing the edge value strictly decreases the explicit home/outside ratio. -/
theorem edgeRoot_strictAntiOn {m : MetricPar} {d : Bool → ℝ}
    (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) :
    StrictAntiOn (edgeRoot m d) (Ioi 0) := by
  intro v₁ hv₁ v₂ hv₂ hvv
  have hA : 0 ≤ roomA m d := roomA_nonneg_of_positive hr hd
  have hC₁ : 0 < roomC m d v₁ := roomC_pos_of_positive hr hd hv₁
  have hC₂ : 0 < roomC m d v₂ := roomC_pos_of_positive hr hd hv₂
  change quadRoot (roomA m d) (roomC m d v₂) (roomD m d v₂) <
    quadRoot (roomA m d) (roomC m d v₁) (roomD m d v₁)
  apply quadRoot_strictAnti_of_coeff hA hC₁ hC₂
  · unfold roomC
    exact (div_lt_div_iff_of_pos_left (stayExp_pos_of_positive hr (hd true)) hv₂ hv₁).2 hvv
  · unfold roomD
    have hdiv : stayExp m.ωr (d false) / v₂ < stayExp m.ωr (d false) / v₁ :=
      (div_lt_div_iff_of_pos_left (stayExp_pos_of_positive hr (hd false)) hv₂ hv₁).2 hvv
    linarith

/-- At `β = η`, the two home action probabilities are explicit functions of the root. -/
theorem edgePolicy_home_eq {m : MetricPar} {d : Bool → ℝ} {aim : Bool → Meas ℝ ℝ} {v : ℝ}
    (hβ : m.β = m.η) (hη : m.η ≠ 0) (hr : 0 < m.ωr)
    (hd : ∀ a, 0 < d a) (hv : 0 < v) :
    edgePolicy m d aim v home true = 1 / (1 + edgeRoot m d v) ∧
      edgePolicy m d aim v home false = edgeRoot m d v / (1 + edgeRoot m d v) := by
  have h := rule_home_ratio (m := m) (d := d) (aim := aim)
    (u := edgeRoot m d v) (v := v) (edgeRoot_pos hr hd hv) hv
  have hb : m.β / m.η = 1 := by rw [hβ]; exact div_self hη
  rw [hb, Real.rpow_one] at h
  simpa only [edgePolicy] using h

/-- The home stay probability is continuous in the edge value. -/
theorem continuousOn_edgePolicy_true {m : MetricPar} {d : Bool → ℝ}
    {aim : Bool → Meas ℝ ℝ} (hβ : m.β = m.η) (hη : m.η ≠ 0)
    (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) :
    ContinuousOn (fun v => edgePolicy m d aim v home true) (Ioi 0) := by
  have hroot : ContinuousOn (edgeRoot m d) (Ioi 0) := continuousOn_edgeRoot m d
  have hden : ∀ v ∈ Ioi (0 : ℝ), (1 + edgeRoot m d v) ≠ 0 := by
    intro v hv
    have := edgeRoot_pos (m := m) (d := d) hr hd hv
    positivity
  have hcont : ContinuousOn (fun v => 1 / (1 + edgeRoot m d v)) (Ioi 0) :=
    continuousOn_const.div (continuousOn_const.add hroot) hden
  apply hcont.congr
  intro v hv
  exact (edgePolicy_home_eq hβ hη hr hd hv).1

/-- The home leave probability is continuous in the edge value. -/
theorem continuousOn_edgePolicy_false {m : MetricPar} {d : Bool → ℝ}
    {aim : Bool → Meas ℝ ℝ} (hβ : m.β = m.η) (hη : m.η ≠ 0)
    (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) :
    ContinuousOn (fun v => edgePolicy m d aim v home false) (Ioi 0) := by
  have hroot : ContinuousOn (edgeRoot m d) (Ioi 0) := continuousOn_edgeRoot m d
  have hden : ∀ v ∈ Ioi (0 : ℝ), (1 + edgeRoot m d v) ≠ 0 := by
    intro v hv
    have := edgeRoot_pos (m := m) (d := d) hr hd hv
    positivity
  have hcont : ContinuousOn (fun v => edgeRoot m d v / (1 + edgeRoot m d v)) (Ioi 0) :=
    hroot.div (continuousOn_const.add hroot) hden
  apply hcont.congr
  intro v hv
  exact (edgePolicy_home_eq hβ hη hr hd hv).2

/-- The home stay probability strictly increases with the edge value. -/
theorem edgePolicy_true_strictMonoOn {m : MetricPar} {d : Bool → ℝ}
    {aim : Bool → Meas ℝ ℝ} (hβ : m.β = m.η) (hη : m.η ≠ 0)
    (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) :
    StrictMonoOn (fun v => edgePolicy m d aim v home true) (Ioi 0) := by
  intro v₁ hv₁ v₂ hv₂ hvv
  change edgePolicy m d aim v₁ home true < edgePolicy m d aim v₂ home true
  rw [(edgePolicy_home_eq hβ hη hr hd hv₁).1,
    (edgePolicy_home_eq hβ hη hr hd hv₂).1]
  have hu : edgeRoot m d v₂ < edgeRoot m d v₁ :=
    edgeRoot_strictAntiOn hr hd hv₁ hv₂ hvv
  have hden₁ : 0 < 1 + edgeRoot m d v₁ := by
    have := edgeRoot_pos (m := m) (d := d) hr hd hv₁
    positivity
  have hden₂ : 0 < 1 + edgeRoot m d v₂ := by
    have := edgeRoot_pos (m := m) (d := d) hr hd hv₂
    positivity
  apply (div_lt_div_iff_of_pos_left zero_lt_one hden₁ hden₂).2
  linarith

/-- The home leave probability strictly decreases with the edge value. -/
theorem edgePolicy_false_strictAntiOn {m : MetricPar} {d : Bool → ℝ}
    {aim : Bool → Meas ℝ ℝ} (hβ : m.β = m.η) (hη : m.η ≠ 0)
    (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) :
    StrictAntiOn (fun v => edgePolicy m d aim v home false) (Ioi 0) := by
  intro v₁ hv₁ v₂ hv₂ hvv
  change edgePolicy m d aim v₂ home false < edgePolicy m d aim v₁ home false
  rw [(edgePolicy_home_eq hβ hη hr hd hv₁).2,
    (edgePolicy_home_eq hβ hη hr hd hv₂).2]
  have hu : edgeRoot m d v₂ < edgeRoot m d v₁ :=
    edgeRoot_strictAntiOn hr hd hv₁ hv₂ hvv
  have hden₁ : 0 < 1 + edgeRoot m d v₁ := by
    have := edgeRoot_pos (m := m) (d := d) hr hd hv₁
    positivity
  have hden₂ : 0 < 1 + edgeRoot m d v₂ := by
    have := edgeRoot_pos (m := m) (d := d) hr hd hv₂
    positivity
  apply (div_lt_div_iff₀ hden₂ hden₁).2
  nlinarith

/-- Continuity of a logarithmic level along a positive continuous real function. -/
theorem continuousOn_levelL_comp {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hpos : ∀ v ∈ Ioi (0 : ℝ), 0 < f v) (η : ℝ) :
    ContinuousOn (fun v => levelL η (f v)) (Ioi 0) := by
  unfold levelL
  exact continuousOn_const.mul (hf.logb fun v hv => (hpos v hv).ne')

/-- The explicit home long-term level is continuous in the edge value. -/
theorem continuousOn_edgeLevel_home {m : MetricPar} {d : Bool → ℝ}
    (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) :
    ContinuousOn (fun v => edgeLevel m d v home) (Ioi 0) := by
  have hprod : ContinuousOn (fun v => edgeRoot m d v * v) (Ioi 0) :=
    (continuousOn_edgeRoot m d).mul continuousOn_id
  have hcont := continuousOn_levelL_comp hprod
    (fun v hv => mul_pos (edgeRoot_pos hr hd hv) hv) m.η
  apply hcont.congr
  intro v hv
  rfl

/-- The explicit away long-term level is continuous in the edge value. -/
theorem continuousOn_edgeLevel_away (m : MetricPar) (d : Bool → ℝ) :
    ContinuousOn (fun v => edgeLevel m d v away) (Ioi 0) := by
  have hcont := continuousOn_levelL_comp (f := id) continuousOn_id
    (fun _ hv => hv) m.η
  apply hcont.congr
  intro v hv
  rfl

/-- Every coordinate of the explicit level family on the two recurrent situations
is continuous in the edge value. -/
theorem continuousOn_edgeLevel {m : MetricPar} {d : Bool → ℝ}
    (hr : 0 < m.ωr) (hd : ∀ a, 0 < d a) {s : Sit Unit Room} (hs : s ∈ places) :
    ContinuousOn (fun v => edgeLevel m d v s) (Ioi 0) := by
  rcases eq_or hs with rfl | rfl
  · exact continuousOn_edgeLevel_home hr hd
  · exact continuousOn_edgeLevel_away m d

/-- The away long-term level strictly decreases as the edge value increases. -/
theorem edgeLevel_away_strictAntiOn {m : MetricPar} {d : Bool → ℝ}
    (hη : 0 < m.η) : StrictAntiOn (fun v => edgeLevel m d v away) (Ioi 0) := by
  intro v₁ hv₁ v₂ hv₂ hvv
  change levelL m.η v₂ < levelL m.η v₁
  unfold levelL
  have hlog : Real.logb 2 v₁ < Real.logb 2 v₂ :=
    Real.logb_lt_logb one_lt_two hv₁ hvv
  exact mul_lt_mul_of_neg_left hlog (neg_lt_zero.2 (one_div_pos.2 hη))

end SafeAgents.OpenHier.CoupledEdgeParameter
