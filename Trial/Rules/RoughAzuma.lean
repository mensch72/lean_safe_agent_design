import Trial.Rules.RoughHistoryErrors
import SafeAgents.Measurable.Embed
import Mathlib.Probability.Moments.SubGaussian

set_option linter.style.haveILetI false

/-!
# Azuma--Hoeffding for history-dependent finite errors
-/

namespace SafeAgents.Events.AzumaHistory

open SafeAgents SafeAgents.Events.HistoryErrors
open MeasureTheory ProbabilityTheory

variable {α : Type}

/-- A conditionally centred bounded finite random variable has the usual
Hoeffding exponential-moment bound.  The bound is stated entirely with the
project's finite expectation. -/
theorem expect_exp_le_of_centered_bounded {μ : Meas ℝ α} (hμ : Meas.IsProb μ)
    {X : α → ℝ} {c : ℝ} (hmean : Meas.expect μ X = 0)
    (hbound : ∀ x ∈ μ.support, |X x| ≤ c) (lam : ℝ) :
    Meas.expect μ (fun x => Real.exp (lam * X x)) ≤
      Real.exp (lam ^ 2 * c ^ 2 / 2) := by
  letI : MeasurableSpace α := ⊤
  letI : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  letI : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
  letI : IsProbabilityMeasure μ.toMeasure := Meas.isProbabilityMeasure_toMeasure hμ
  have hX : AEMeasurable X μ.toMeasure :=
    (measurable_from_top (f := X)).aemeasurable
  have hb : ∀ᵐ x ∂μ.toMeasure, X x ∈ Set.Icc (-c) c := by
    rw [Meas.ae_toMeasure_iff hμ.1]
    intro x hx
    exact abs_le.mp (hbound x hx)
  have hc : ∫ x, X x ∂μ.toMeasure = 0 := by
    rw [Meas.integral_toMeasure hμ.1, hmean]
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    hX hb hc).mgf_le lam
  rw [ProbabilityTheory.mgf, Meas.integral_toMeasure hμ.1] at h
  refine h.trans (Real.exp_le_exp.2 ?_)
  have hn : ‖c - -c‖ = 2 * |c| := by
    rw [show c - -c = 2 * c by ring]
    simp [Real.norm_eq_abs]
  have habs : 2 * |c| / 2 = |c| := by ring
  push_cast
  rw [hn, habs, sq_abs]
  ring_nf
  exact le_rfl

/-- The exponential moment of an accumulated conditionally centred bounded
error process.  No independence between successive increments is assumed. -/
theorem expect_exp_accumulated_le {k : List α → Meas ℝ α} {d : List α → α → ℝ} {c : ℝ}
    (h : ConditionalErrors k d c) (lam : ℝ) (n : ℕ) :
    Meas.expect (historyLaw k n) (fun past => Real.exp (lam * accumulated d past)) ≤
      Real.exp ((n : ℝ) * (lam ^ 2 * c ^ 2 / 2)) := by
  induction n with
  | zero => simp [historyLaw, accumulated]
  | succ n ih =>
      rw [expect_historyLaw_succ]
      have hstep : ∀ past ∈ (historyLaw k n).support,
          Meas.expect (k past) (fun x => Real.exp (lam * accumulated d (x :: past))) ≤
            Real.exp (lam ^ 2 * c ^ 2 / 2) * Real.exp (lam * accumulated d past) := by
        intro past _
        have hfactor :
            Meas.expect (k past) (fun x => Real.exp (lam * accumulated d (x :: past))) =
              Real.exp (lam * accumulated d past) *
                Meas.expect (k past) (fun x => Real.exp (lam * d past x)) := by
          calc
            _ = Meas.expect (k past) (fun x =>
                Real.exp (lam * accumulated d past) * Real.exp (lam * d past x)) := by
              apply Meas.expect_congr
              intro x _
              rw [accumulated_cons, ← Real.exp_add]
              congr 1
              ring
            _ = _ := expect_mul_left _ _ _
        rw [hfactor]
        calc
          _ ≤ Real.exp (lam * accumulated d past) * Real.exp (lam ^ 2 * c ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left
              (expect_exp_le_of_centered_bounded (h.prob past) (h.mean past)
                (h.bound past) lam) (Real.exp_pos _).le
          _ = _ := mul_comm _ _
      calc
        _ ≤ Meas.expect (historyLaw k n) (fun past =>
            Real.exp (lam ^ 2 * c ^ 2 / 2) * Real.exp (lam * accumulated d past)) :=
          Meas.expect_mono (historyLaw_isProb h n).1 hstep
        _ = Real.exp (lam ^ 2 * c ^ 2 / 2) *
            Meas.expect (historyLaw k n) (fun past =>
              Real.exp (lam * accumulated d past)) := by
          rw [expect_mul_left]
        _ ≤ Real.exp (lam ^ 2 * c ^ 2 / 2) *
            Real.exp ((n : ℝ) * (lam ^ 2 * c ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = Real.exp (((n + 1 : ℕ) : ℝ) * (lam ^ 2 * c ^ 2 / 2)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- Chernoff's bound at an arbitrary nonnegative exponential strength. -/
theorem rare_accumulated_exp_le {k : List α → Meas ℝ α} {d : List α → α → ℝ} {c : ℝ}
    (h : ConditionalErrors k d c) {a lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    Meas.expect (historyLaw k n)
        (fun past => if a ≤ accumulated d past then 1 else 0) ≤
      Real.exp ((n : ℝ) * (lam ^ 2 * c ^ 2 / 2) - lam * a) := by
  have hpoint : ∀ past ∈ (historyLaw k n).support,
      (if a ≤ accumulated d past then (1 : ℝ) else 0) ≤
        Real.exp (-(lam * a)) * Real.exp (lam * accumulated d past) := by
    intro past _
    split_ifs with hpast
    · have he : (1 : ℝ) ≤ Real.exp (lam * (accumulated d past - a)) :=
        Real.one_le_exp_iff.2 (mul_nonneg hlam (sub_nonneg.2 hpast))
      have heq : Real.exp (-(lam * a)) * Real.exp (lam * accumulated d past) =
          Real.exp (lam * (accumulated d past - a)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [heq]
      exact he
    · positivity
  calc
    _ ≤ Meas.expect (historyLaw k n) (fun past =>
        Real.exp (-(lam * a)) * Real.exp (lam * accumulated d past)) :=
      Meas.expect_mono (historyLaw_isProb h n).1 hpoint
    _ = Real.exp (-(lam * a)) *
        Meas.expect (historyLaw k n) (fun past => Real.exp (lam * accumulated d past)) := by
      rw [expect_mul_left]
    _ ≤ Real.exp (-(lam * a)) *
        Real.exp ((n : ℝ) * (lam ^ 2 * c ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (expect_exp_accumulated_le h lam n) (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * (lam ^ 2 * c ^ 2 / 2) - lam * a) := by
      rw [← Real.exp_add]
      congr 1
      ring

/-- **Azuma--Hoeffding tail bound** for conditionally centred increments bounded
by `c`.  The positive-denominator hypothesis is exactly `0 < n * c²`; in
particular it rules out the degenerate zero-length and zero-increment cases. -/
theorem rare_accumulated_azuma {k : List α → Meas ℝ α} {d : List α → α → ℝ} {c : ℝ}
    (h : ConditionalErrors k d c) {a : ℝ} (ha : 0 < a) (n : ℕ)
    (hden : 0 < (n : ℝ) * c ^ 2) :
    Meas.expect (historyLaw k n)
        (fun past => if a ≤ accumulated d past then 1 else 0) ≤
      Real.exp (-a ^ 2 / (2 * ((n : ℝ) * c ^ 2))) := by
  have hlam : 0 ≤ a / ((n : ℝ) * c ^ 2) := div_nonneg ha.le hden.le
  have htail := rare_accumulated_exp_le h (a := a)
    (lam := a / ((n : ℝ) * c ^ 2)) hlam n
  have hexp : (n : ℝ) * ((a / ((n : ℝ) * c ^ 2)) ^ 2 * c ^ 2 / 2) -
      (a / ((n : ℝ) * c ^ 2)) * a = -a ^ 2 / (2 * ((n : ℝ) * c ^ 2)) := by
    field_simp [ne_of_gt hden]
    ring
  rwa [hexp] at htail

/-- The one-step fair-sign moment generating function, written explicitly. -/
theorem fairBool_exp_signed (lam : ℝ) :
    Meas.expect fairBool (fun b => Real.exp (lam * signedBool b)) =
      (Real.exp lam + Real.exp (-lam)) / 2 := by
  simp [fairBool, signedBool, Meas.expect_add, Meas.expect_smul, smul_eq_mul]
  ring

/-- The general Azuma bound specialised to independent fair signs. -/
theorem fairSign_rare_azuma {a : ℝ} (ha : 0 < a) (n : ℕ) (hn : 0 < n) :
    Meas.expect (historyLaw (fun _ : List Bool => fairBool) n)
        (fun past => if a ≤ accumulated (fun _ => signedBool) past then 1 else 0) ≤
      Real.exp (-a ^ 2 / (2 * (n : ℝ))) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := rare_accumulated_azuma fairSignErrors ha n
    (by positivity : 0 < (n : ℝ) * (1 : ℝ) ^ 2)
  simpa using h

end SafeAgents.Events.AzumaHistory
