import Trial.Rules.RoughPersonLevelTables

/-!
# Strict Jensen gaps for the additive level

The count is averaged at a hand-over, but `levelI` is strictly concave.  Consequently a
nonconstant positive count on the support of a hand-over law has a strictly positive Jensen gap.
-/

namespace SafeAgents

namespace Meas

/-- Strict Jensen inequality for the natural logarithm under a finite probability law. -/
theorem expect_log_lt_log_expect {α : Type} {μ : Meas ℝ α} (hμ : Meas.IsProb μ)
    {V : α → ℝ} (hV : ∀ a ∈ μ.support, 0 < V a)
    (hnonconst : ∃ a ∈ μ.support, ∃ b ∈ μ.support, V a ≠ V b) :
    Meas.expect μ (fun a => Real.log (V a)) < Real.log (Meas.expect μ V) := by
  classical
  have hlog : (∑ a ∈ μ.support, μ a • Real.log (V a)) <
      Real.log (∑ a ∈ μ.support, μ a • V a) :=
    (StrictConcaveOn.lt_map_sum_iff_of_nonneg strictConcaveOn_log_Ioi
      (fun a _ => hμ.1 a) hμ.2 (fun a ha => Set.mem_Ioi.2 (hV a ha))).2 (by
        obtain ⟨a, ha, b, hb, hab⟩ := hnonconst
        exact ⟨a, ha, b, hb, Finsupp.mem_support_iff.1 ha,
          Finsupp.mem_support_iff.1 hb, hab⟩)
  simpa only [Meas.expect, Finsupp.sum, smul_eq_mul] using hlog

/-- `levelI` is a positive multiple of the natural logarithm. -/
theorem levelI_eq_log_mul (ζ x : ℝ) :
    levelI ζ x = (1 / ζ / Real.log 2) * Real.log x := by
  simp only [levelI, Real.logb]
  ring

/-- A nonconstant positive count has a strictly positive hand-over Jensen gap for `levelI`. -/
theorem expect_levelI_lt_levelI_expect {α : Type} {μ : Meas ℝ α} (hμ : Meas.IsProb μ)
    {ζ : ℝ} (hζ : 0 < ζ) {V : α → ℝ} (hV : ∀ a ∈ μ.support, 0 < V a)
    (hnonconst : ∃ a ∈ μ.support, ∃ b ∈ μ.support, V a ≠ V b) :
    Meas.expect μ (fun a => levelI ζ (V a)) < levelI ζ (Meas.expect μ V) := by
  have hlog := expect_log_lt_log_expect hμ hV hnonconst
  have hc : 0 < 1 / ζ / Real.log 2 :=
    div_pos (one_div_pos.2 hζ) (Real.log_pos one_lt_two)
  rw [show (fun a => levelI ζ (V a)) =
    (fun a => (1 / ζ / Real.log 2) * Real.log (V a)) from
      funext fun a => levelI_eq_log_mul ζ (V a)]
  have hscale := Meas.expect_smul_fun μ (1 / ζ / Real.log 2) (fun a => Real.log (V a))
  simp only [smul_eq_mul] at hscale
  rw [hscale]
  calc
    (1 / ζ / Real.log 2) * Meas.expect μ (fun a => Real.log (V a)) <
        (1 / ζ / Real.log 2) * Real.log (Meas.expect μ V) :=
      mul_lt_mul_of_pos_left hlog hc
    _ = levelI ζ (Meas.expect μ V) := (levelI_eq_log_mul ζ _).symm

end Meas

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- At a hand-over whose successor counts are positive and nonconstant on the support,
the additive level has a strictly positive Jensen gap. -/
theorem expect_levelI_lt_levelI_hand {p : Sit ι St → Ar → ℝ} {h : H}
    (hN : N.Ok) (hNS : N.Sound) (hp : N.Laws p) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hhand : N.base.hand s = some μ)
    (hnonconst : ∃ a ∈ μ.support, ∃ b ∈ μ.support, N.V p h a ≠ N.V p h b) :
    Meas.expect μ (fun s => levelI N.par.ζ (N.V p h s)) <
      levelI N.par.ζ (N.V p h s) := by
  rw [OpenHier.V_hand hN p h hhand]
  exact Meas.expect_levelI_lt_levelI_expect (hNS.handed s μ hhand) hNS.zeta
    (fun a _ => zero_lt_one.trans_le (OpenHier.one_le_V hN hNS hp h a)) hnonconst

/-- In particular, the zero-drift hand-over inequality for `levelI` is false whenever
the count is nonconstant on the hand-over support. -/
theorem not_levelI_hand_le_expect {p : Sit ι St → Ar → ℝ} {h : H}
    (hN : N.Ok) (hNS : N.Sound) (hp : N.Laws p) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hhand : N.base.hand s = some μ)
    (hnonconst : ∃ a ∈ μ.support, ∃ b ∈ μ.support, N.V p h a ≠ N.V p h b) :
    ¬ levelI N.par.ζ (N.V p h s) ≤
      Meas.expect μ (fun s => levelI N.par.ζ (N.V p h s)) :=
  not_le_of_gt (expect_levelI_lt_levelI_hand hN hNS hp hhand hnonconst)

/-- The hand-over Jensen gap itself is strictly positive. -/
theorem levelI_hand_jensen_gap_pos {p : Sit ι St → Ar → ℝ} {h : H}
    (hN : N.Ok) (hNS : N.Sound) (hp : N.Laws p) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hhand : N.base.hand s = some μ)
    (hnonconst : ∃ a ∈ μ.support, ∃ b ∈ μ.support, N.V p h a ≠ N.V p h b) :
    0 < levelI N.par.ζ (N.V p h s) -
      Meas.expect μ (fun s => levelI N.par.ζ (N.V p h s)) :=
  sub_pos.2 (expect_levelI_lt_levelI_hand hN hNS hp hhand hnonconst)

end OpenHier

/- A fair two-outcome law and two distinct positive counts, as a minimal finite witness. -/
namespace TwoPointWitness

/-- The fair law on `false` and `true`. -/
noncomputable def fairBool : Meas ℝ Bool :=
  (1 / 2 : ℝ) • Meas.pure false + (1 / 2 : ℝ) • Meas.pure true

/-- The two successor counts are `1` and `3`. -/
def count : Bool → ℝ
  | false => 1
  | true => 3

/-- The fair two-outcome law is a probability law. -/
theorem fairBool_isProb : Meas.IsProb fairBool := by
  constructor
  · intro a
    cases a <;> norm_num [fairBool, Meas.pure, Finsupp.single_apply]
  · rw [Meas.mass_eq_expect]
    simp [fairBool, Meas.expect_add, Meas.expect_smul, smul_eq_mul]
    norm_num

/-- Both outcomes have nonzero weight. -/
theorem false_mem_support : false ∈ fairBool.support := by
  rw [Finsupp.mem_support_iff]
  norm_num [fairBool, Meas.pure, Finsupp.single_apply]

/-- Both outcomes have nonzero weight. -/
theorem true_mem_support : true ∈ fairBool.support := by
  rw [Finsupp.mem_support_iff]
  norm_num [fairBool, Meas.pure, Finsupp.single_apply]

/-- Expectation under the fair law is the ordinary two-point average. -/
theorem expect_fairBool (f : Bool → ℝ) :
    Meas.expect fairBool f = (f false + f true) / 2 := by
  simp only [fairBool, Meas.expect_add, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
  ring

/-- The mean of the two counts is `2`. -/
theorem expect_count : Meas.expect fairBool count = 2 := by
  rw [expect_fairBool]
  norm_num [count]

/-- The expected additive level is `(log₂ 3) / 2`. -/
theorem expect_levelI_count :
    Meas.expect fairBool (fun b => levelI 1 (count b)) = Real.logb 2 3 / 2 := by
  rw [expect_fairBool]
  simp [count, levelI]

/-- The general strict Jensen theorem instantiated at the finite two-point law. -/
theorem expect_levelI_count_lt_levelI_expect_count :
    Meas.expect fairBool (fun b => levelI 1 (count b)) <
      levelI 1 (Meas.expect fairBool count) := by
  refine Meas.expect_levelI_lt_levelI_expect fairBool_isProb (ζ := 1) one_pos ?_ ?_
  · intro a _
    cases a <;> norm_num [count]
  · exact ⟨false, false_mem_support, true, true_mem_support, by norm_num [count]⟩

/-- `log₂ 3 < 2`, since `3 < 4 = 2²`. -/
theorem logb_two_three_lt_two : Real.logb 2 3 < 2 := by
  have h := Real.logb_lt_logb (b := 2) one_lt_two
    (show (0 : ℝ) < 3 by norm_num) (show (3 : ℝ) < 4 by norm_num)
  have h4 : Real.logb 2 (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
    norm_num [Real.logb_self_eq_one one_lt_two]
  rwa [h4] at h

/-- The source level at the mean count `2` is one bit. -/
theorem levelI_one_two : levelI 1 2 = 1 := by
  simp [levelI, Real.logb_self_eq_one one_lt_two]

/-- A completely numerical strict failure: `(log₂ 3) / 2 < 1`. -/
theorem numerical_strict_failure :
    Meas.expect fairBool (fun b => levelI 1 (count b)) < levelI 1 2 := by
  rw [expect_levelI_count, levelI_one_two]
  linarith [logb_two_three_lt_two]

/-- Hence the zero-drift hand-over inequality fails in this explicit finite model. -/
theorem zero_drift_hand_over_fails :
    ¬ levelI 1 2 ≤ Meas.expect fairBool (fun b => levelI 1 (count b)) := by
  rw [expect_levelI_count, levelI_one_two]
  linarith [logb_two_three_lt_two]

end TwoPointWitness

end SafeAgents
