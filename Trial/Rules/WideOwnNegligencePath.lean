import Trial.Rules.WideOwnPathReadings

/-!
# Path sums for risk and negligence on the wide continuum

The backward harm value depends on the fixed response of the people.  This file makes the
resulting path calculation explicit: actual harm is that response's backward value plus the
expected sum of its rises, and expected negligence is expected risk minus expected least risk.
All continuation integrability hypotheses are stated separately; no measurability of an
uncountable supremum is assumed.
-/

namespace SafeAgents.WideProposal.OwnNegligencePath

open MeasureTheory WideGrid Constrained Set Filter
open Responsibility (lmin lmin_le le_lmin exists_lmin_eq lmin_nonneg)
open SafeAgents.WideProposal.OwnPathReadings

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y} [Fintype Ar]

/-- `WideOpen.along` is additive in its terminal values and step readings, provided both
continuation integrands are integrable. -/
theorem along_add {law : S → Ar → Y → ℝ}
    (hrank : ∀ x ∉ O.terminal, ∀ b z,
      O.rank x ≤ O.rank (O.next x z) → law x b z = 0)
    (φ : S → Ar → ℝ) {last₁ last₂ : S → ℝ} {add₁ add₂ : S → Ar → ℝ}
    (hint₁ : ∀ x b, Integrable (fun z => law x b z *
      O.along law φ last₁ add₁ (O.next x z)) (O.vol x))
    (hint₂ : ∀ x b, Integrable (fun z => law x b z *
      O.along law φ last₂ add₂ (O.next x z)) (O.vol x)) (x : S) :
    O.along law φ (fun x => last₁ x + last₂ x) (fun x b => add₁ x b + add₂ x b) x =
      O.along law φ last₁ add₁ x + O.along law φ last₂ add₂ x := by
  induction hn : O.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    rw [WideOpen.along_eq hrank φ (fun x => last₁ x + last₂ x)
      (fun x b => add₁ x b + add₂ x b),
      WideOpen.along_eq hrank φ last₁ add₁, WideOpen.along_eq hrank φ last₂ add₂]
    by_cases hx : x ∈ O.terminal
    · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx]
      have hInt (b : Ar) :
          (∫ z, law x b z * O.along law φ (fun x => last₁ x + last₂ x)
            (fun x b => add₁ x b + add₂ x b) (O.next x z) ∂O.vol x) =
          (∫ z, law x b z * O.along law φ last₁ add₁ (O.next x z) ∂O.vol x) +
            ∫ z, law x b z * O.along law φ last₂ add₂ (O.next x z) ∂O.vol x := by
        calc
          (∫ z, law x b z * O.along law φ (fun x => last₁ x + last₂ x)
              (fun x b => add₁ x b + add₂ x b) (O.next x z) ∂O.vol x) =
              ∫ z, (law x b z * O.along law φ last₁ add₁ (O.next x z) +
                law x b z * O.along law φ last₂ add₂ (O.next x z)) ∂O.vol x := by
            apply integral_congr_ae
            filter_upwards [] with z
            rcases lt_or_ge (O.rank (O.next x z)) (O.rank x) with hz | hz
            · rw [ih _ hz _ rfl]
              ring
            · rw [hrank x hx b z hz]
              simp
          _ = _ := integral_add (hint₁ x b) (hint₂ x b)
      calc
        (∑ b, φ x b * (add₁ x b + add₂ x b +
            ∫ z, law x b z * O.along law φ (fun x => last₁ x + last₂ x)
              (fun x b => add₁ x b + add₂ x b) (O.next x z) ∂O.vol x)) =
            ∑ b, (φ x b * (add₁ x b +
              ∫ z, law x b z * O.along law φ last₁ add₁ (O.next x z) ∂O.vol x) +
            φ x b * (add₂ x b +
              ∫ z, law x b z * O.along law φ last₂ add₂ (O.next x z) ∂O.vol x)) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [hInt b]
          ring
        _ = _ := Finset.sum_add_distrib

/-- Monotonicity of a whole-play expectation in its terminal values and step readings. -/
theorem along_mono {law : S → Ar → Y → ℝ}
    (hrank : ∀ x ∉ O.terminal, ∀ b z,
      O.rank x ≤ O.rank (O.next x z) → law x b z = 0)
    {φ : S → Ar → ℝ} (hφ : ∀ x b, 0 ≤ φ x b)
    (hlaw : ∀ x b z, 0 ≤ law x b z) {last₁ last₂ : S → ℝ} {add₁ add₂ : S → Ar → ℝ}
    (hlast : ∀ x, last₁ x ≤ last₂ x) (hadd : ∀ x b, add₁ x b ≤ add₂ x b)
    (hint₁ : ∀ x b, Integrable (fun z => law x b z *
      O.along law φ last₁ add₁ (O.next x z)) (O.vol x))
    (hint₂ : ∀ x b, Integrable (fun z => law x b z *
      O.along law φ last₂ add₂ (O.next x z)) (O.vol x)) (x : S) :
    O.along law φ last₁ add₁ x ≤ O.along law φ last₂ add₂ x := by
  induction hn : O.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    rw [WideOpen.along_eq hrank φ last₁ add₁, WideOpen.along_eq hrank φ last₂ add₂]
    by_cases hx : x ∈ O.terminal
    · rw [ite_eq_left hx, ite_eq_left hx]
      exact hlast x
    · rw [ite_eq_right hx, ite_eq_right hx]
      apply Finset.sum_le_sum
      intro b _
      apply mul_le_mul_of_nonneg_left _ (hφ x b)
      apply add_le_add (hadd x b)
      apply integral_mono (hint₁ x b) (hint₂ x b)
      intro z
      rcases lt_or_ge (O.rank (O.next x z)) (O.rank x) with hz | hz
      · exact mul_le_mul_of_nonneg_left (ih _ hz _ rfl) (hlaw x b z)
      · simp [hrank x hx b z hz]

/-- `WideOpen.along` is subtractive in its terminal values and step readings, under the same
continuation integrability hypotheses as `along_add`. -/
theorem along_sub {law : S → Ar → Y → ℝ}
    (hrank : ∀ x ∉ O.terminal, ∀ b z,
      O.rank x ≤ O.rank (O.next x z) → law x b z = 0)
    (φ : S → Ar → ℝ) {last₁ last₂ : S → ℝ} {add₁ add₂ : S → Ar → ℝ}
    (hint₁ : ∀ x b, Integrable (fun z => law x b z *
      O.along law φ last₁ add₁ (O.next x z)) (O.vol x))
    (hint₂ : ∀ x b, Integrable (fun z => law x b z *
      O.along law φ last₂ add₂ (O.next x z)) (O.vol x)) (x : S) :
    O.along law φ (fun x => last₁ x - last₂ x) (fun x b => add₁ x b - add₂ x b) x =
      O.along law φ last₁ add₁ x - O.along law φ last₂ add₂ x := by
  induction hn : O.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    rw [WideOpen.along_eq hrank φ (fun x => last₁ x - last₂ x)
      (fun x b => add₁ x b - add₂ x b),
      WideOpen.along_eq hrank φ last₁ add₁, WideOpen.along_eq hrank φ last₂ add₂]
    by_cases hx : x ∈ O.terminal
    · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx]
      have hInt (b : Ar) :
          (∫ z, law x b z * O.along law φ (fun x => last₁ x - last₂ x)
            (fun x b => add₁ x b - add₂ x b) (O.next x z) ∂O.vol x) =
          (∫ z, law x b z * O.along law φ last₁ add₁ (O.next x z) ∂O.vol x) -
            ∫ z, law x b z * O.along law φ last₂ add₂ (O.next x z) ∂O.vol x := by
        calc
          (∫ z, law x b z * O.along law φ (fun x => last₁ x - last₂ x)
              (fun x b => add₁ x b - add₂ x b) (O.next x z) ∂O.vol x) =
              ∫ z, (law x b z * O.along law φ last₁ add₁ (O.next x z) -
                law x b z * O.along law φ last₂ add₂ (O.next x z)) ∂O.vol x := by
            apply integral_congr_ae
            filter_upwards [] with z
            rcases lt_or_ge (O.rank (O.next x z)) (O.rank x) with hz | hz
            · rw [ih _ hz _ rfl]
              ring
            · simp [hrank x hx b z hz]
          _ = _ := integral_sub (hint₁ x b) (hint₂ x b)
      calc
        (∑ b, φ x b * (add₁ x b - add₂ x b +
            ∫ z, law x b z * O.along law φ (fun x => last₁ x - last₂ x)
              (fun x b => add₁ x b - add₂ x b) (O.next x z) ∂O.vol x)) =
            ∑ b, (φ x b * (add₁ x b +
              ∫ z, law x b z * O.along law φ last₁ add₁ (O.next x z) ∂O.vol x) -
            φ x b * (add₂ x b +
              ∫ z, law x b z * O.along law φ last₂ add₂ (O.next x z) ∂O.vol x)) := by
          apply Finset.sum_congr rfl
          intro b _
          rw [hInt b]
          ring
        _ = _ := by rw [Finset.sum_sub_distrib]

section FixedResponse

variable {Θ Γ B C K : Type} (D : WideProposal H A Ar J S Y Θ Γ B C K)

open Classical in
/-- The backward value for one fixed response is the play value with the negative of that
response's rises as step readings.  Only normalization of the robot's behaviour is needed. -/
theorem along_responseHarm_neg_responseRise (k : S → Ar → K) (φ : S → Ar → ℝ)
    (hφ : ∀ x, ∑ b, φ x b = 1)
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → D.may j b x z = 0) (x : S) :
    D.model.along (responseLaw D k) φ (fun x => if x ∈ D.harmful then 1 else 0)
      (fun x b => -responseRise D k x b) x = responseHarm D k x := by
  have hlawrank : ∀ x ∉ D.model.terminal, ∀ b z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → responseLaw D k x b z = 0 := by
    intro x hx b z hz
    exact hrank (k x b) b x hx z hz
  induction hn : D.model.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    subst hn
    rw [WideOpen.along_eq hlawrank]
    by_cases hx : x ∈ D.model.terminal
    · rw [ite_eq_left hx]
      exact (responseHarm_end D hrank hx).symm
    · rw [ite_eq_right hx]
      have hAfter (b : Ar) :
          (∫ z, responseLaw D k x b z * D.model.along (responseLaw D k) φ
            (fun x => if x ∈ D.harmful then 1 else 0)
            (fun x b => -responseRise D k x b) (D.model.next x z) ∂D.model.vol x) =
            responseAfter D k (responseHarm D k) x b := by
        unfold responseAfter
        apply integral_congr_ae
        filter_upwards [] with z
        rw [show responseLaw D k x b z = D.may (k x b) b x z from rfl]
        rcases lt_or_ge (D.model.rank (D.model.next x z)) (D.model.rank x) with hz | hz
        · rw [ih _ hz _ rfl]
        · rw [hrank (k x b) b x hx z hz, zero_mul, zero_mul]
      simp_rw [hAfter]
      calc
        (∑ b, φ x b * (-responseRise D k x b + responseAfter D k (responseHarm D k) x b)) =
            ∑ _b : Ar, φ x _b * responseHarm D k x := by
          apply Finset.sum_congr rfl
          intro b _
          rw [responseAfter_eq_add_responseRise D k x b]
          ring
        _ = responseHarm D k x := by rw [← Finset.sum_mul, hφ x, one_mul]

open Classical in
/-- **Fixed-response telescoping over a whole play.**  Actual terminal harm equals the backward
value for the same fixed response plus the expected sum of that response's rises. -/
theorem response_play_harm_eq_responseHarm_add_along_responseRise (k : S → Ar → K)
    (φ : S → Ar → ℝ) (hφ : ∀ x, ∑ b, φ x b = 1)
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → D.may j b x z = 0)
    (hintHarm : ∀ x b, Integrable (fun z => responseLaw D k x b z *
      responseHarm D k (D.model.next x z)) (D.model.vol x))
    (hintRise : ∀ x b, Integrable (fun z => responseLaw D k x b z *
      D.model.along (responseLaw D k) φ (fun _ => 0) (responseRise D k)
        (D.model.next x z)) (D.model.vol x)) (x : S) :
    D.model.along (responseLaw D k) φ (fun x => if x ∈ D.harmful then 1 else 0)
        (fun _ _ => 0) x = responseHarm D k x +
      D.model.along (responseLaw D k) φ (fun _ => 0) (responseRise D k) x := by
  have hlawrank : ∀ x ∉ D.model.terminal, ∀ b z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → responseLaw D k x b z = 0 := by
    intro x hx b z hz
    exact hrank (k x b) b x hx z hz
  have hbase : D.model.along (responseLaw D k) φ (fun x => if x ∈ D.harmful then 1 else 0)
      (fun x b => -responseRise D k x b) = responseHarm D k := by
    funext y
    exact along_responseHarm_neg_responseRise D k φ hφ hrank y
  have hbaseint : ∀ x b, Integrable (fun z => responseLaw D k x b z *
      D.model.along (responseLaw D k) φ (fun x => if x ∈ D.harmful then 1 else 0)
        (fun x b => -responseRise D k x b) (D.model.next x z)) (D.model.vol x) := by
    intro y b
    rw [hbase]
    exact hintHarm y b
  have h := along_add (O := D.model) (law := responseLaw D k) hlawrank φ
    (last₁ := fun x => if x ∈ D.harmful then 1 else 0) (last₂ := fun _ => 0)
    (add₁ := fun x b => -responseRise D k x b) (add₂ := responseRise D k)
    hbaseint hintRise x
  rw [hbase] at h
  simpa only [add_zero, neg_add_cancel] using h

/-- The expected rise path sum for one permitted response is at most the expected wide-risk path
sum. -/
theorem along_responseRise_le_along_harmRiskAfter (k : S → Ar → K) (φ : S → Ar → ℝ)
    (hφ : ∀ x b, 0 ≤ φ x b) (hmay : ∀ j b x z, 0 ≤ D.may j b x z)
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → D.may j b x z = 0)
    {R : Set (S → Ar → K)} (hk : k ∈ R)
    (hBdd : ∀ x b, BddAbove ((fun q => responseRise D q x b) '' R))
    (hintRise : ∀ x b, Integrable (fun z => responseLaw D k x b z *
      D.model.along (responseLaw D k) φ (fun _ => 0) (responseRise D k)
        (D.model.next x z)) (D.model.vol x))
    (hintRisk : ∀ x b, Integrable (fun z => responseLaw D k x b z *
      D.model.along (responseLaw D k) φ (fun _ => 0) (harmRiskAfter D R)
        (D.model.next x z)) (D.model.vol x)) (x : S) :
    D.model.along (responseLaw D k) φ (fun _ => 0) (responseRise D k) x ≤
      D.model.along (responseLaw D k) φ (fun _ => 0) (harmRiskAfter D R) x := by
  have hlawrank : ∀ x ∉ D.model.terminal, ∀ b z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → responseLaw D k x b z = 0 := by
    intro x hx b z hz
    exact hrank (k x b) b x hx z hz
  have hlaw : ∀ x b z, 0 ≤ responseLaw D k x b z := by
    intro x b z
    exact hmay (k x b) b x z
  refine along_mono (O := D.model) (law := responseLaw D k) hlawrank hφ hlaw
    (last₁ := fun _ => 0) (last₂ := fun _ => 0)
    (add₁ := responseRise D k) (add₂ := harmRiskAfter D R)
    (fun _ => le_rfl) (fun y b => ?_) hintRise hintRisk x
  exact responseRise_le_harmRiskAfter D (hBdd y b) hk

open Classical in
/-- **Fixed-response harm-if/risk bound.**  Terminal harm is at most the backward value for the
same response plus the expected wide-risk path sum. -/
theorem response_play_harm_le_responseHarm_add_along_harmRiskAfter (k : S → Ar → K)
    (φ : S → Ar → ℝ) (hφsum : ∀ x, ∑ b, φ x b = 1) (hφ0 : ∀ x b, 0 ≤ φ x b)
    (hmay : ∀ j b x z, 0 ≤ D.may j b x z)
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → D.may j b x z = 0)
    {R : Set (S → Ar → K)} (hk : k ∈ R)
    (hBdd : ∀ x b, BddAbove ((fun q => responseRise D q x b) '' R))
    (hintHarm : ∀ x b, Integrable (fun z => responseLaw D k x b z *
      responseHarm D k (D.model.next x z)) (D.model.vol x))
    (hintRise : ∀ x b, Integrable (fun z => responseLaw D k x b z *
      D.model.along (responseLaw D k) φ (fun _ => 0) (responseRise D k)
        (D.model.next x z)) (D.model.vol x))
    (hintRisk : ∀ x b, Integrable (fun z => responseLaw D k x b z *
      D.model.along (responseLaw D k) φ (fun _ => 0) (harmRiskAfter D R)
        (D.model.next x z)) (D.model.vol x)) (x : S) :
    D.model.along (responseLaw D k) φ (fun x => if x ∈ D.harmful then 1 else 0)
        (fun _ _ => 0) x ≤ responseHarm D k x +
      D.model.along (responseLaw D k) φ (fun _ => 0) (harmRiskAfter D R) x := by
  have htel := response_play_harm_eq_responseHarm_add_along_responseRise
    D k φ hφsum hrank hintHarm hintRise x
  have hmono := along_responseRise_le_along_harmRiskAfter
    D k φ hφ0 hmay hrank hk hBdd hintRise hintRisk x
  rw [htel]
  linarith

end FixedResponse

end SafeAgents.WideProposal.OwnNegligencePath
