import Trial.Power.Axioms.RoughSoftWaitContraction
import Mathlib

/-!
# Stationary continuation equations for the repeated soft rule

This draft isolates the horizon-first fixed-point equations of the exact
five-field recurrence.  It does not identify these equations with the
bits-first `limitE` sequence, and it does not assert convergence of the
finite-horizon recurrence.
-/

namespace SafeAgents.TwoRates.RoughSoftWaitStationary

open SafeAgents.TwoRates.RoughSoftWaitRecurrence
open SafeAgents.TwoRates.RoughSoftWaitObstruction
open SafeAgents.TwoRates.RoughSoftWaitContraction

/-- One backward update of the continuation fields, with the baseline fields
`W` and `M` held fixed.  A fixed point is the stationary horizon-first
object; the full `step` also changes `W` and `M`. -/
noncomputable def continuationStep (P : Params) (σ : State) : State :=
  { step P σ with W := σ.W, M := σ.M }

/-- The continuation fixed-point predicate. -/
def IsStationary (P : Params) (σ : State) : Prop :=
  continuationStep P σ = σ

@[simp] theorem continuationStep_W (P : Params) (σ : State) :
    (continuationStep P σ).W = σ.W := rfl

@[simp] theorem continuationStep_M (P : Params) (σ : State) :
    (continuationStep P σ).M = σ.M := rfl

@[simp] theorem continuationStep_V (P : Params) (σ : State) :
    (continuationStep P σ).V =
      (releaseProb P σ) ^ P.ζ * releaseCount P σ +
        (holdProb P σ) ^ P.ζ * holdCount P σ := rfl

@[simp] theorem continuationStep_L (P : Params) (σ : State) :
    (continuationStep P σ).L =
      releaseProb P σ * releaseLoss P σ + holdProb P σ * holdLoss P σ := rfl

@[simp] theorem continuationStep_E (P : Params) (σ : State) :
    (continuationStep P σ).E = holdProb P σ * (1 + σ.E) := rfl

/-- The anticipated count at a continuation fixed point. -/
theorem stationary_V {P : Params} {σ : State} (h : IsStationary P σ) :
    σ.V = (releaseProb P σ) ^ P.ζ * releaseCount P σ +
      (holdProb P σ) ^ P.ζ * holdCount P σ := by
  exact (congrArg State.V h).symm

/-- The mean loss at a continuation fixed point. -/
theorem stationary_L {P : Params} {σ : State} (h : IsStationary P σ) :
    σ.L = releaseProb P σ * releaseLoss P σ + holdProb P σ * holdLoss P σ := by
  exact (congrArg State.L h).symm

/-- The mean wait at a continuation fixed point. -/
theorem stationary_E {P : Params} {σ : State} (h : IsStationary P σ) :
    σ.E = holdProb P σ * (1 + σ.E) := by
  exact (congrArg State.E h).symm

/-- The holding probability raised to a positive power is below one. -/
theorem holdProb_rpow_lt_one {P : Params} {σ : State}
    (hP : P.Valid) (hσ : σ.Invariant P) :
    (holdProb P σ) ^ P.ζ < 1 := by
  exact Real.rpow_lt_one (holdProb_pos hP hσ).le (holdProb_lt_one hP hσ) hP.zeta_pos

/-- The denominator in the stationary anticipated-count formula is positive. -/
theorem stationary_denominator_pos {P : Params} {σ : State}
    (hP : P.Valid) (hσ : σ.Invariant P) :
    0 < 1 - P.a * (holdProb P σ) ^ P.ζ := by
  have ha := hP.a_lt_one
  have hh := holdProb_rpow_lt_one hP hσ
  have hmul : P.a * (holdProb P σ) ^ P.ζ < P.a := by
    simpa using mul_lt_mul_of_pos_left hh hP.a_pos
  linarith

/-- At a continuation fixed point, the hold count has the explicit scalar
formula obtained by solving `V = p^ζ Vr + h^ζ (1+aV)` for `V`. -/
theorem stationary_holdCount_eq {P : Params} {σ : State}
    (hP : P.Valid) (hσ : σ.Invariant P) (h : IsStationary P σ) :
    holdCount P σ =
      (1 + P.a * (releaseProb P σ) ^ P.ζ * releaseCount P σ) /
        (1 - P.a * (holdProb P σ) ^ P.ζ) := by
  have hV := stationary_V h
  have hden := stationary_denominator_pos hP hσ
  unfold holdCount
  rw [eq_div_iff hden.ne']
  unfold holdCount at hV
  linear_combination P.a * hV

/-- The exact mean-loss identity at a continuation fixed point. -/
theorem stationary_L_eq_releaseLoss_mul_phi {P : Params} {σ : State}
    (hP : P.Valid) (hσ : σ.Invariant P) (h : IsStationary P σ) :
    σ.L = releaseLoss P σ * phi P.s (lossRatio P σ) := by
  rw [stationary_L h]
  exact step_L_eq_releaseLoss_mul_phi hP hσ

/-- The scalar fixed-point equation for the loss ratio.  The last term is the
positive finite-bit correction which disappears in the bits-first limit. -/
theorem stationary_lossRatio_eq {P : Params} {σ : State}
    (hP : P.Valid) (hσ : σ.Invariant P) (h : IsStationary P σ) :
    lossRatio P σ = P.g * phi P.s (lossRatio P σ) +
      (holdCount P σ) ^ (-P.θ) / releaseLoss P σ := by
  have hA := releaseLoss_pos hP hσ
  have hL := stationary_L_eq_releaseLoss_mul_phi hP hσ h
  have hB : holdLoss P σ = lossRatio P σ * releaseLoss P σ := by
    dsimp [lossRatio]
    field_simp [hA.ne']
  calc
    lossRatio P σ = holdLoss P σ / releaseLoss P σ := rfl
    _ = ((holdCount P σ) ^ (-P.θ) + P.g * σ.L) / releaseLoss P σ := by
      rw [holdLoss]
    _ = P.g * phi P.s (lossRatio P σ) +
        (holdCount P σ) ^ (-P.θ) / releaseLoss P σ := by
      rw [hL]
      field_simp [hA.ne']
      ring

/-- A purely algebraic wait identity, used at a continuation fixed point. -/
theorem wait_eq_inv_lossWeight {R s E : ℝ} (hR : 0 < R)
    (hE : E = (1 / (1 + R ^ s)) * (1 + E)) :
    E = 1 / R ^ s := by
  have hu : 0 < R ^ s := Real.rpow_pos_of_pos hR s
  have hd : 1 + R ^ s ≠ 0 := by positivity
  field_simp [hd, hu.ne'] at hE ⊢
  nlinarith

/-- At a continuation fixed point the mean wait is exactly the inverse loss
weight, not merely an approximation based on a constant holding probability. -/
theorem stationary_meanWait_eq {P : Params} {σ : State}
    (hP : P.Valid) (hσ : σ.Invariant P) (h : IsStationary P σ) :
    σ.E = 1 / (lossRatio P σ) ^ P.s := by
  apply wait_eq_inv_lossWeight (lossRatio_pos hP hσ)
  simpa only [holdProb, lossWeight] using stationary_E h

/-- The immediate-release count in the scalar stationary equations. -/
noncomputable def scalarVr (a X W : ℝ) : ℝ := 1 + a * X * W

/-- The immediate-release loss in the scalar stationary equations. -/
noncomputable def scalarA (a g θ X W M : ℝ) : ℝ :=
  (scalarVr a X W) ^ (-θ) + g * M

/-- The hold count obtained by solving the stationary anticipated-count
 equation.  Here `p = softRelease s R` and `h = softHold s R`. -/
noncomputable def scalarVh (a ζ s X W R : ℝ) : ℝ :=
  (1 + a * (softRelease s R) ^ ζ * scalarVr a X W) /
    (1 - a * (softHold s R) ^ ζ)

/-- The scalar stationary equation, with its positive finite-bit correction
written explicitly. -/
def IsScalarStationary (a g θ ζ s X W M R : ℝ) : Prop :=
  0 < R ∧ R = g * phi s R + (scalarVh a ζ s X W R) ^ (-θ) /
    scalarA a g θ X W M

theorem scalarVr_pos {a X W : ℝ} (ha : 0 < a) (hX : 0 < X) (hW : 0 < W) :
    0 < scalarVr a X W := by
  unfold scalarVr
  positivity

theorem scalarA_pos {a g θ X W M : ℝ} (ha : 0 < a) (hg : 0 < g)
    (hX : 0 < X) (hW : 0 < W) (hM : 0 < M) :
    0 < scalarA a g θ X W M := by
  unfold scalarA
  exact add_pos (Real.rpow_pos_of_pos (scalarVr_pos ha hX hW) _) (mul_pos hg hM)

theorem scalar_softRelease_pos {s R : ℝ} (hR : 0 < R) :
    0 < softRelease s R := by
  exact softRelease_pos hR

theorem scalar_softHold_pos {s R : ℝ} (hR : 0 < R) :
    0 < softHold s R := by
  exact softHold_pos hR

theorem scalar_softHold_lt_one {s R : ℝ} (hR : 0 < R) :
    softHold s R < 1 := by
  have h := softRelease_add_softHold (s := s) hR
  have hp := softRelease_pos (s := s) hR
  linarith

theorem scalar_denominator_pos {a ζ s R : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hζ : 0 < ζ) (hR : 0 < R) :
    0 < 1 - a * (softHold s R) ^ ζ := by
  have hh := scalar_softHold_lt_one (s := s) hR
  have hp := Real.rpow_lt_one (scalar_softHold_pos hR).le hh hζ
  have hm : a * (softHold s R) ^ ζ < a := by
    simpa using mul_lt_mul_of_pos_left hp ha
  linarith

theorem scalarVh_pos {a ζ s X W R : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hζ : 0 < ζ) (hX : 0 < X) (hW : 0 < W) (hR : 0 < R) :
    0 < scalarVh a ζ s X W R := by
  unfold scalarVh
  have hp := scalar_softRelease_pos (s := s) hR
  have hVr := scalarVr_pos ha hX hW
  have hnum : 0 < 1 + a * (softRelease s R) ^ ζ * scalarVr a X W := by
    positivity
  exact div_pos hnum (scalar_denominator_pos ha ha1 hζ hR)

/-- For `0 < R ≤ 1`, the release probability is at least half the raw loss
weight. -/
theorem half_lossWeight_le_softRelease {s R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1)
    (hs : 0 < s) : R ^ s / 2 ≤ softRelease s R := by
  have hu : 0 < R ^ s := Real.rpow_pos_of_pos hR s
  have hu1 : R ^ s ≤ 1 := Real.rpow_le_one hR.le hR1 hs.le
  unfold softRelease
  exact div_le_div_of_nonneg_left hu.le (by positivity) (by linarith)

/-- The release probability is at most the raw loss weight. -/
theorem softRelease_le_lossWeight {s R : ℝ} (hR : 0 < R) :
    softRelease s R ≤ R ^ s := by
  exact softRelease_le_rpow hR

/-- Lower sandwich for the stationary hold count in the small-ratio regime. -/
theorem scalarVh_lower_bound {a ζ s X W R : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hζ : 0 < ζ) (hs : 0 < s)
    (hX : 0 < X) (hW : 0 < W) (hR : 0 < R) (hR1 : R ≤ 1) :
    a ^ 2 * W * ((R ^ s / 2) ^ ζ) * X ≤ scalarVh a ζ s X W R := by
  have hp := half_lossWeight_le_softRelease hR hR1 hs
  have hppow : (R ^ s / 2) ^ ζ ≤ (softRelease s R) ^ ζ :=
    Real.rpow_le_rpow (by positivity) hp hζ.le
  have hVr : a * X * W ≤ scalarVr a X W := by
    unfold scalarVr
    linarith
  have hcoef : 0 ≤ a * (softRelease s R) ^ ζ :=
    mul_nonneg ha.le (Real.rpow_nonneg (softRelease_pos hR).le _)
  have hprod : a ^ 2 * W * ((R ^ s / 2) ^ ζ) * X ≤
      a * (softRelease s R) ^ ζ * scalarVr a X W := by
    calc
      a ^ 2 * W * ((R ^ s / 2) ^ ζ) * X ≤
          a ^ 2 * W * (softRelease s R) ^ ζ * X := by gcongr
      _ = a * (softRelease s R) ^ ζ * (a * X * W) := by ring
      _ ≤ a * (softRelease s R) ^ ζ * scalarVr a X W := by gcongr
  have hD := scalar_denominator_pos (s := s) ha ha1 hζ hR
  have hDle : 1 - a * (softHold s R) ^ ζ ≤ 1 := by
    have : 0 ≤ a * (softHold s R) ^ ζ :=
      mul_nonneg ha.le (Real.rpow_nonneg (softHold_pos hR).le _)
    linarith
  unfold scalarVh
  apply (le_div_iff₀ hD).2
  calc
    a ^ 2 * W * ((R ^ s / 2) ^ ζ) * X * (1 - a * (softHold s R) ^ ζ) ≤
        a ^ 2 * W * ((R ^ s / 2) ^ ζ) * X := by
      have hnonneg : 0 ≤ a ^ 2 * W * ((R ^ s / 2) ^ ζ) * X := by positivity
      nlinarith
    _ ≤ a * (softRelease s R) ^ ζ * scalarVr a X W := hprod
    _ ≤ 1 + a * (softRelease s R) ^ ζ * scalarVr a X W := by linarith

/-- Upper sandwich for the stationary hold count when `p^ζ X ≥ 1`. -/
theorem scalarVh_upper_bound {a ζ s X W R : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hζ : 0 < ζ)
    (hX : 1 ≤ X) (hW : 0 < W) (hR : 0 < R)
    (hpX : 1 ≤ (softRelease s R) ^ ζ * X) :
    scalarVh a ζ s X W R ≤
      ((1 + a * (1 + a * W)) / (1 - a)) * ((R ^ s) ^ ζ) * X := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hp := softRelease_le_lossWeight (s := s) hR
  have hppow : (softRelease s R) ^ ζ ≤ (R ^ s) ^ ζ :=
    Real.rpow_le_rpow (softRelease_pos hR).le hp hζ.le
  have hOne : 1 ≤ (R ^ s) ^ ζ * X :=
    hpX.trans (mul_le_mul_of_nonneg_right hppow hXpos.le)
  have hVr : scalarVr a X W ≤ (1 + a * W) * X := by
    unfold scalarVr
    nlinarith [mul_nonneg ha.le (mul_nonneg hXpos.le hW.le)]
  have hcoef : 0 ≤ a * (softRelease s R) ^ ζ :=
    mul_nonneg ha.le (Real.rpow_nonneg (softRelease_pos hR).le _)
  have hN : 1 + a * (softRelease s R) ^ ζ * scalarVr a X W ≤
      (1 + a * (1 + a * W)) * ((R ^ s) ^ ζ * X) := by
    calc
      1 + a * (softRelease s R) ^ ζ * scalarVr a X W ≤
          1 + a * (softRelease s R) ^ ζ * ((1 + a * W) * X) := by gcongr
      _ ≤ 1 + a * (R ^ s) ^ ζ * ((1 + a * W) * X) := by gcongr
      _ ≤ (1 + a * (1 + a * W)) * ((R ^ s) ^ ζ * X) := by
        have hu : 0 ≤ (R ^ s) ^ ζ * X := by positivity
        nlinarith
  have hD := scalar_denominator_pos (s := s) ha ha1 hζ hR
  have hDlow : 1 - a ≤ 1 - a * (softHold s R) ^ ζ := by
    have hh : (softHold s R) ^ ζ ≤ 1 :=
      Real.rpow_le_one (softHold_pos hR).le (scalar_softHold_lt_one hR).le hζ.le
    have ha0 : 0 ≤ a := ha.le
    nlinarith [mul_le_mul_of_nonneg_left hh ha0]
  have hD0 : 0 < 1 - a := sub_pos.mpr ha1
  have hVrpos : 0 < scalarVr a X W := scalarVr_pos ha hXpos hW
  have hnum : 0 ≤ 1 + a * (softRelease s R) ^ ζ * scalarVr a X W := by
    positivity
  unfold scalarVh
  calc
    (1 + a * (softRelease s R) ^ ζ * scalarVr a X W) /
        (1 - a * (softHold s R) ^ ζ) ≤
      (1 + a * (softRelease s R) ^ ζ * scalarVr a X W) / (1 - a) :=
        div_le_div_of_nonneg_left hnum hD0 hDlow
    _ ≤ ((1 + a * (1 + a * W)) * ((R ^ s) ^ ζ * X)) / (1 - a) :=
      div_le_div_of_nonneg_right hN hD0.le
    _ = ((1 + a * (1 + a * W)) / (1 - a)) * ((R ^ s) ^ ζ) * X := by ring

/-- The upper one-sided stationary estimate, before expanding the normalized
product. -/
theorem stationary_mul_rpow_le {R y g ρ A Vh c AL θ s : ℝ}
    (hy : 0 < y) (hc : 0 < c) (hθ : 0 < θ)
    (hρ1 : ρ < 1) (hAL : 0 < AL) (hALE : AL ≤ A)
    (hVlower : c * y ≤ Vh)
    (hcontract : g * phi s R ≤ ρ * R)
    (heq : R = g * phi s R + Vh ^ (-θ) / A) :
    R * (c * y) ^ θ ≤ 1 / (AL * (1 - ρ)) := by
  have hA : 0 < A := hAL.trans_le hALE
  have hcy : 0 < c * y := mul_pos hc hy
  have hY : 0 < (c * y) ^ θ := Real.rpow_pos_of_pos hcy θ
  have hpow : Vh ^ (-θ) ≤ (c * y) ^ (-θ) :=
    Real.rpow_le_rpow_of_nonpos hcy hVlower (neg_nonpos.mpr hθ.le)
  have hfrac : Vh ^ (-θ) / A ≤ (c * y) ^ (-θ) / AL := by
    have hi : A⁻¹ ≤ AL⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hAL hALE
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul hpow hi (by positivity) (by positivity)
  have hbound : (1 - ρ) * R ≤ (c * y) ^ (-θ) / AL := by
    linarith
  have hneg : (c * y) ^ (-θ) = ((c * y) ^ θ)⁻¹ := Real.rpow_neg hcy.le θ
  rw [hneg] at hbound
  have hbound' : (1 - ρ) * R ≤ 1 / ((c * y) ^ θ * AL) := by
    convert hbound using 1 <;> field_simp [hY.ne', hAL.ne'] <;> ring
  have hmul := (le_div_iff₀ (mul_pos hY hAL)).1 hbound'
  apply (le_div_iff₀ (mul_pos hAL (sub_pos.mpr hρ1))).2
  convert hmul using 1 <;> ring

/-- The lower one-sided stationary estimate, before expanding the normalized
product. -/
theorem stationary_mul_rpow_ge {R y g A Vh c AH θ s : ℝ}
    (hy : 0 < y) (hc : 0 < c) (hθ : 0 < θ)
    (hAH : 0 < AH) (hAAH : A ≤ AH) (hA : 0 < A)
    (hVh : 0 < Vh) (hVupper : Vh ≤ c * y)
    (hphi : 0 ≤ g * phi s R)
    (heq : R = g * phi s R + Vh ^ (-θ) / A) :
    1 / AH ≤ R * (c * y) ^ θ := by
  have hcy : 0 < c * y := mul_pos hc hy
  have hY : 0 < (c * y) ^ θ := Real.rpow_pos_of_pos hcy θ
  have hpow : (c * y) ^ (-θ) ≤ Vh ^ (-θ) :=
    Real.rpow_le_rpow_of_nonpos hVh hVupper (neg_nonpos.mpr hθ.le)
  have hfrac : (c * y) ^ (-θ) / AH ≤ Vh ^ (-θ) / A := by
    have hi : AH⁻¹ ≤ A⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hA hAAH
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul hpow hi (by positivity) (by positivity)
  have hbound : (c * y) ^ (-θ) / AH ≤ R := by
    rw [heq]
    linarith
  have hneg : (c * y) ^ (-θ) = ((c * y) ^ θ)⁻¹ := Real.rpow_neg hcy.le θ
  rw [hneg] at hbound
  have hbound' : 1 / ((c * y) ^ θ * AH) ≤ R := by
    convert hbound using 1 <;> field_simp [hY.ne', hAH.ne'] <;> ring
  have hmul := (div_le_iff₀ (mul_pos hY hAH)).1 hbound'
  apply (div_le_iff₀ hAH).2
  convert hmul using 1 <;> ring

/-- The normalized product occurring in the slow stationary balance. -/
noncomputable def normalizedRatio (R X s ζ θ : ℝ) : ℝ :=
  R ^ (1 + s * ζ * θ) * X ^ θ

/-- Expand the common positive factor in the dominant-balance estimates. -/
theorem expand_stationary_factor {R X c d ζ θ : ℝ}
    (hX : 0 < X) (hc : 0 < c) (hd : 0 < d) :
    R * (c * d ^ ζ * X) ^ θ = c ^ θ * (R * d ^ (ζ * θ)) * X ^ θ := by
  have hX0 : 0 ≤ X := hX.le
  have hc0 : 0 ≤ c := hc.le
  have hd0 : 0 ≤ d := hd.le
  have hdζ : 0 ≤ d ^ ζ := Real.rpow_nonneg hd0 _
  rw [Real.mul_rpow (show 0 ≤ c * d ^ ζ by positivity) hX0]
  rw [Real.mul_rpow hc0 hdζ]
  rw [← Real.rpow_mul hd0 ζ θ]
  ring

/-- Expand the positive factor in the upper dominant-balance estimate. -/
theorem normalizedRatio_expand_upper {R X s ζ θ c : ℝ}
    (hR : 0 < R) (hX : 0 < X) (hc : 0 < c) :
    R * (c * ((R ^ s / 2) ^ ζ) * X) ^ θ =
      c ^ θ * (1 / 2) ^ (ζ * θ) * normalizedRatio R X s ζ θ := by
  rw [expand_stationary_factor hX hc (by positivity : 0 < R ^ s / 2)]
  have hpow : (R ^ s / 2) ^ (ζ * θ) =
      (1 / 2) ^ (ζ * θ) * R ^ (s * ζ * θ) := by
    rw [Real.div_rpow (Real.rpow_nonneg hR.le s) (by norm_num : (0 : ℝ) ≤ 2)]
    rw [Real.div_rpow (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_mul hR.le s (ζ * θ)]
    simp only [Real.one_rpow]
    ring
  rw [hpow]
  unfold normalizedRatio
  rw [show 1 + s * ζ * θ = 1 + (s * ζ * θ) by ring, Real.rpow_add hR, Real.rpow_one]
  ring

/-- Expand the positive factor in the lower dominant-balance estimate. -/
theorem normalizedRatio_expand_lower {R X s ζ θ c : ℝ}
    (hR : 0 < R) (hX : 0 < X) (hc : 0 < c) :
    R * (c * ((R ^ s) ^ ζ) * X) ^ θ =
      c ^ θ * normalizedRatio R X s ζ θ := by
  rw [expand_stationary_factor hX hc (Real.rpow_pos_of_pos hR s)]
  have hpow : (R ^ s) ^ (ζ * θ) = R ^ (s * ζ * θ) := by
    rw [← Real.rpow_mul hR.le s (ζ * θ)]
    congr 1
    ring
  rw [hpow]
  unfold normalizedRatio
  rw [show 1 + s * ζ * θ = 1 + (s * ζ * θ) by ring, Real.rpow_add hR, Real.rpow_one]
  ring

/-- Upper bound for the normalized stationary ratio. -/
theorem normalizedRatio_le_of_stationary {R X g ρ A Vh c AL θ s ζ : ℝ}
    (hR : 0 < R) (hX : 0 < X) (hc : 0 < c) (hθ : 0 < θ)
    (hρ1 : ρ < 1) (hAL : 0 < AL) (hALE : AL ≤ A)
    (hVlower : c * ((R ^ s / 2) ^ ζ) * X ≤ Vh)
    (hcontract : g * phi s R ≤ ρ * R)
    (heq : R = g * phi s R + Vh ^ (-θ) / A) :
    normalizedRatio R X s ζ θ ≤
      (1 / (AL * (1 - ρ))) / (c ^ θ * (1 / 2) ^ (ζ * θ)) := by
  have hy : 0 < ((R ^ s / 2) ^ ζ) * X := by positivity
  have hVlower' : c * (((R ^ s / 2) ^ ζ) * X) ≤ Vh := by
    simpa only [mul_assoc] using hVlower
  have h := stationary_mul_rpow_le (R := R) (y := ((R ^ s / 2) ^ ζ) * X)
    (g := g) (ρ := ρ) (A := A) (Vh := Vh) (c := c) (AL := AL) (θ := θ) (s := s)
    hy hc hθ hρ1 hAL hALE hVlower' hcontract heq
  have hexp := normalizedRatio_expand_upper (R := R) (X := X) (s := s) (ζ := ζ)
    (θ := θ) (c := c) hR hX hc
  have hexp' : R * (c * (((R ^ s / 2) ^ ζ) * X)) ^ θ =
      c ^ θ * (1 / 2) ^ (ζ * θ) * normalizedRatio R X s ζ θ := by
    simpa only [mul_assoc] using hexp
  have hden : 0 < c ^ θ * (1 / 2) ^ (ζ * θ) := by positivity
  apply (le_div_iff₀ hden).2
  calc
    normalizedRatio R X s ζ θ * (c ^ θ * (1 / 2) ^ (ζ * θ)) =
        c ^ θ * (1 / 2) ^ (ζ * θ) * normalizedRatio R X s ζ θ := by ring
    _ = R * (c * (((R ^ s / 2) ^ ζ) * X)) ^ θ := hexp'.symm
    _ ≤ 1 / (AL * (1 - ρ)) := h

/-- Lower bound for the normalized stationary ratio. -/
theorem normalizedRatio_ge_of_stationary {R X g A Vh c AH θ s ζ : ℝ}
    (hR : 0 < R) (hX : 0 < X) (hc : 0 < c) (hθ : 0 < θ)
    (hAH : 0 < AH) (hAAH : A ≤ AH) (hA : 0 < A)
    (hVh : 0 < Vh) (hVupper : Vh ≤ c * ((R ^ s) ^ ζ) * X)
    (hphi : 0 ≤ g * phi s R)
    (heq : R = g * phi s R + Vh ^ (-θ) / A) :
    1 / (AH * c ^ θ) ≤ normalizedRatio R X s ζ θ := by
  have hy : 0 < ((R ^ s) ^ ζ) * X := by positivity
  have hVupper' : Vh ≤ c * (((R ^ s) ^ ζ) * X) := by
    simpa only [mul_assoc] using hVupper
  have h := stationary_mul_rpow_ge (R := R) (y := ((R ^ s) ^ ζ) * X)
    (g := g) (A := A) (Vh := Vh) (c := c) (AH := AH) (θ := θ) (s := s)
    hy hc hθ hAH hAAH hA hVh hVupper' hphi heq
  have hexp := normalizedRatio_expand_lower (R := R) (X := X) (s := s) (ζ := ζ)
    (θ := θ) (c := c) hR hX hc
  have hexp' : R * (c * (((R ^ s) ^ ζ) * X)) ^ θ =
      c ^ θ * normalizedRatio R X s ζ θ := by
    simpa only [mul_assoc] using hexp
  rw [hexp'] at h
  have hmul := (div_le_iff₀ hAH).1 h
  have hden : 0 < AH * c ^ θ := mul_pos hAH (Real.rpow_pos_of_pos hc θ)
  apply (div_le_iff₀ hden).2
  convert hmul using 1 <;> ring

/-- The exponential wait scale predicted by the stationary balance. -/
noncomputable def waitScale (X s ζ θ : ℝ) : ℝ :=
  X ^ (s * θ / (1 + s * ζ * θ))

/-- The normalized ratio is exactly the wait divided by its exponential scale,
raised to the negative exponent `s/q`. -/
theorem wait_div_waitScale_eq_normalizedRatio {R X s ζ θ : ℝ}
    (hR : 0 < R) (hX : 0 < X) (hs : 0 < s) (hζ : 0 < ζ) (hθ : 0 < θ) :
    (1 / R ^ s) / waitScale X s ζ θ =
      (normalizedRatio R X s ζ θ) ^ (-s / (1 + s * ζ * θ)) := by
  have hq : 1 + s * ζ * θ ≠ 0 := by positivity
  unfold waitScale normalizedRatio
  rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) (Real.rpow_nonneg hX.le _)]
  rw [← Real.rpow_mul hR.le (1 + s * ζ * θ) (-s / (1 + s * ζ * θ))]
  rw [← Real.rpow_mul hX.le θ (-s / (1 + s * ζ * θ))]
  rw [one_div, ← Real.rpow_neg hR.le s]
  rw [div_eq_mul_inv, ← Real.rpow_neg hX.le (s * θ / (1 + s * ζ * θ))]
  have hre : (1 + s * ζ * θ) * (-s / (1 + s * ζ * θ)) = -s := by
    field_simp [hq]
  have hxe : θ * (-s / (1 + s * ζ * θ)) = -(s * θ / (1 + s * ζ * θ)) := by
    ring
  rw [hre, hxe]

/-- Translate two normalized-ratio bounds into two explicit wait-scale bounds. -/
theorem wait_bounds_of_normalizedRatio {R X L U s ζ θ : ℝ}
    (hR : 0 < R) (hX : 0 < X) (hs : 0 < s) (hζ : 0 < ζ) (hθ : 0 < θ)
    (hL : 0 < L) (hU : 0 < U)
    (hLT : L ≤ normalizedRatio R X s ζ θ)
    (hTU : normalizedRatio R X s ζ θ ≤ U) :
    waitScale X s ζ θ * U ^ (-s / (1 + s * ζ * θ)) ≤ 1 / R ^ s ∧
      1 / R ^ s ≤ waitScale X s ζ θ * L ^ (-s / (1 + s * ζ * θ)) := by
  have hq : 0 < 1 + s * ζ * θ := by positivity
  have ht : -s / (1 + s * ζ * θ) ≤ 0 := by
    rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg hs.le hq.le)
  have hT : 0 < normalizedRatio R X s ζ θ := hL.trans_le hLT
  have hUpper : U ^ (-s / (1 + s * ζ * θ)) ≤
      (normalizedRatio R X s ζ θ) ^ (-s / (1 + s * ζ * θ)) :=
    Real.rpow_le_rpow_of_nonpos hT hTU ht
  have hLower : (normalizedRatio R X s ζ θ) ^ (-s / (1 + s * ζ * θ)) ≤
      L ^ (-s / (1 + s * ζ * θ)) :=
    Real.rpow_le_rpow_of_nonpos hL hLT ht
  have hid := wait_div_waitScale_eq_normalizedRatio hR hX hs hζ hθ
  have hscale : 0 < waitScale X s ζ θ := by
    unfold waitScale
    positivity
  constructor
  · have hm := mul_le_mul_of_nonneg_left hUpper hscale.le
    rw [← hid] at hm
    calc
      waitScale X s ζ θ * U ^ (-s / (1 + s * ζ * θ)) ≤
          waitScale X s ζ θ * ((1 / R ^ s) / waitScale X s ζ θ) := hm
      _ = 1 / R ^ s := by field_simp [hscale.ne']
  · have hm := mul_le_mul_of_nonneg_left hLower hscale.le
    rw [← hid] at hm
    calc
      1 / R ^ s = waitScale X s ζ θ * ((1 / R ^ s) / waitScale X s ζ θ) := by
        field_simp [hscale.ne']
      _ ≤ waitScale X s ζ θ * L ^ (-s / (1 + s * ζ * θ)) := hm

/-- Explicit two-sided wait bounds for a scalar stationary solution in the
small-ratio, dominant-release-count regime.  The constants are independent of
`X` and `R`; no convergence assertion is included. -/
theorem exists_waitScale_bounds_of_scalarStationary {a g θ ζ s X W M R ρ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hθ : 0 < θ)
    (hζ : 0 < ζ) (hs : 1 < s) (hX : 1 ≤ X) (hW : 0 < W) (hM : 0 < M)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcontract : ∀ {Y : ℝ}, 0 < Y → g * phi s Y ≤ ρ * Y)
    (hR1 : R ≤ 1) (hpX : 1 ≤ (softRelease s R) ^ ζ * X)
    (hstat : IsScalarStationary a g θ ζ s X W M R) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      c * waitScale X s ζ θ ≤ 1 / R ^ s ∧
        1 / R ^ s ≤ C * waitScale X s ζ θ := by
  rcases hstat with ⟨hR, heq⟩
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  let AL := g * M
  let AH := 1 + g * M
  let cL := a ^ 2 * W
  let cU := (1 + a * (1 + a * W)) / (1 - a)
  have hAL : 0 < AL := mul_pos hg hM
  have hAH : 0 < AH := by dsimp [AH]; positivity
  have hcL : 0 < cL := by dsimp [cL]; positivity
  have hcU : 0 < cU := by
    dsimp [cU]
    exact div_pos (by positivity) (sub_pos.mpr ha1)
  have hVr1 : 1 ≤ scalarVr a X W := by
    unfold scalarVr
    have : 0 ≤ a * X * W := by positivity
    linarith
  have hAlow : AL ≤ scalarA a g θ X W M := by
    dsimp [AL, scalarA]
    exact le_add_of_nonneg_left (Real.rpow_nonneg (scalarVr_pos ha hXpos hW).le _)
  have hAhigh : scalarA a g θ X W M ≤ AH := by
    dsimp [AH, scalarA]
    have hpow : (scalarVr a X W) ^ (-θ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hVr1 (neg_nonpos.mpr hθ.le)
    linarith
  have hApos : 0 < scalarA a g θ X W M := scalarA_pos ha hg hXpos hW hM
  have hVhpos : 0 < scalarVh a ζ s X W R :=
    scalarVh_pos ha ha1 hζ hXpos hW hR
  have hVlower : cL * ((R ^ s / 2) ^ ζ) * X ≤ scalarVh a ζ s X W R := by
    simpa only [cL] using
      (scalarVh_lower_bound ha ha1 hζ hs0 hXpos hW hR hR1)
  have hVupper : scalarVh a ζ s X W R ≤ cU * ((R ^ s) ^ ζ) * X := by
    simpa only [cU] using
      (scalarVh_upper_bound ha ha1 hζ hX hW hR hpX)
  have hphi : 0 ≤ g * phi s R := mul_nonneg hg.le (phi_pos hR).le
  have hcontractR : g * phi s R ≤ ρ * R := hcontract hR
  have hLowNorm : 1 / (AH * cU ^ θ) ≤ normalizedRatio R X s ζ θ :=
    normalizedRatio_ge_of_stationary hR hXpos hcU hθ hAH hAhigh hApos hVhpos
      hVupper hphi heq
  have hHighNorm : normalizedRatio R X s ζ θ ≤
      (1 / (AL * (1 - ρ))) / (cL ^ θ * (1 / 2) ^ (ζ * θ)) :=
    normalizedRatio_le_of_stationary hR hXpos hcL hθ hρ1 hAL hAlow
      hVlower hcontractR heq
  let L := 1 / (AH * cU ^ θ)
  let U := (1 / (AL * (1 - ρ))) / (cL ^ θ * (1 / 2) ^ (ζ * θ))
  have hL : 0 < L := by dsimp [L]; positivity
  have hU : 0 < U := by dsimp [U]; positivity
  have hwait := wait_bounds_of_normalizedRatio hR hXpos hs0 hζ hθ hL hU
    hLowNorm hHighNorm
  refine ⟨U ^ (-s / (1 + s * ζ * θ)), L ^ (-s / (1 + s * ζ * θ)),
    by positivity, by positivity, ?_, ?_⟩
  · simpa only [mul_comm] using hwait.1
  · simpa only [mul_comm] using hwait.2

end SafeAgents.TwoRates.RoughSoftWaitStationary
