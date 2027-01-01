import Trial.Rules.RoughRecurrenceGap
import Trial.Rules.RoughUnitSoftBounds
import Trial.Rules.RoughSoftPolicyBounds

/-!
# Fixed-horizon soft missing-waypoint bounds: degenerate cases and comparative statics

This file proves the exact least bound on the one-action test class at each fixed
horizon, the resulting linear lower bound for every all-hierarchy bound, and a
sandwich between that lower bound and `wayPower`.  At horizons zero and one the
sandwich collapses, giving the exact all-hierarchy least bounds.  The horizon-one
value is independent of `β` and strictly increasing in `δ`.

The exact all-hierarchy value at horizons `n ≥ 2`, a sharper general recurrence,
and the exponential growth rate remain open here.
-/

namespace SafeAgents.Rough.SoftStructural

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough.RecurrenceGap
open SafeAgents.Rough.UnitSoft
open SafeAgents.Rough.ZeroBetaMissing
open SafeAgents.Rough.MissingSoft
open SafeAgents.Rough.TightRecurrence
open SafeAgents.Rough.SoftPolicy

variable {m : MetricPar} {δ : ℝ}

/-- A numerical bound at one fixed horizon on the one-action test class, with
independent consistent soft-rule policies. -/
def UnitSoftMissingBoundAt (m : MetricPar) (δ : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ (N N' : OpenHier Unit Bool Unit Unit fun _ => ℕ)
    (p p' : Sit Unit (fun _ => ℕ) → Unit → ℝ),
    N.par = m → N.Ok → N'.Ok → N.Sound → N'.Sound →
    N.Consistent p → N'.Consistent p' → OtherWays N N' p δ 0 0 →
    ∀ s, N'.base.rank s = n →
      |levelI m.ζ (N.V p () s) - levelI m.ζ (N'.V p' () s)| ≤ B

/-- `B` is least among fixed-horizon numerical bounds on the one-action class. -/
def LeastUnitSoftMissingBoundAt (m : MetricPar) (δ : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  UnitSoftMissingBoundAt m δ n B ∧
    ∀ C, UnitSoftMissingBoundAt m δ n C → B ≤ C

/-- On one-action hierarchies, a bound at a fixed horizon is valid exactly when
it majorises the fixed linear bound at that horizon.  Away from the selected
horizon, extend a proposed bound by the already valid linear bound. -/
theorem unitSoftMissingBoundAt_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ δ) (h1 : δ < 1) {n : ℕ} {B : ℝ} :
    UnitSoftMissingBoundAt m δ n B ↔ n * (bitsLost δ / m.ζ) ≤ B := by
  have hlinear : SoftMissingBound m δ (fun k : ℕ => k * (bitsLost δ / m.ζ)) :=
    (softMissingBound_unit_iff hζ hξ hη hp hω h0 h1).2 (fun _ => le_rfl)
  constructor
  · intro h
    let E : ℕ → ℝ := fun k => if k = n then B else k * (bitsLost δ / m.ζ)
    have hE : SoftMissingBound m δ E := by
      intro N N' p p' hm hN hN' hS hS' hc hc' hw s
      by_cases hs : N'.base.rank s = n
      · have hb := h N N' p p' hm hN hN' hS hS' hc hc' hw s hs
        simpa [E, hs] using hb
      · have hb := hlinear N N' p p' hm hN hN' hS hS' hc hc' hw s
        simpa [E, hs] using hb
    have hb := (softMissingBound_unit_iff hζ hξ hη hp hω h0 h1).1 hE n
    simpa [E] using hb
  · intro h N N' p p' hm hN hN' hS hS' hc hc' hw s hs
    have hb := hlinear N N' p p' hm hN hN' hS hS' hc hc' hw s
    rw [hs] at hb
    exact hb.trans h

/-- The exact least fixed-horizon bound on one-action hierarchies, for arbitrary
softness. -/
theorem leastUnitSoftMissingBoundAt (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    LeastUnitSoftMissingBoundAt m δ n (n * (bitsLost δ / m.ζ)) := by
  constructor
  · exact (unitSoftMissingBoundAt_iff hζ hξ hη hp hω h0 h1).2 le_rfl
  · intro C hC
    exact (unitSoftMissingBoundAt_iff hζ hξ hη hp hω h0 h1).1 hC

/-- Every all-hierarchy fixed-horizon bound majorises the one-action linear
lower bound.  In particular this lower bound is independent of `β`. -/
theorem softMissingBoundAt_linear_lower (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ δ) (h1 : δ < 1) {n : ℕ} {B : ℝ}
    (h : SoftMissingBoundAt m δ n B) : n * (bitsLost δ / m.ζ) ≤ B := by
  apply (unitSoftMissingBoundAt_iff hζ hξ hη hp hω h0 h1).1
  intro N N' p p' hm hN hN' hS hS' hc hc' hw s hs
  exact h Unit Bool Unit Unit (fun _ => ℕ) N N' p p' hm hN hN' hS hS' hc hc' hw s hs ()

/-- Any least all-hierarchy bound lies between the one-action linear lower bound
and the valid one-sided recurrence. -/
theorem leastSoftMissingBoundAt_sandwich (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1)
    {n : ℕ} {B : ℝ} (h : LeastSoftMissingBoundAt m δ n B) :
    n * (bitsLost δ / m.ζ) ≤ B ∧ B ≤ wayPower m (bitsLost δ / m.ζ) 0 n := by
  constructor
  · exact softMissingBoundAt_linear_lower hζ hξ hη hp hω h0 h1 h.1
  · exact h.2 _ (softMissingBoundAt_wayPower hζ hξ hη δ hβ h0 h1 n)

/-- Enlarging the permitted missing share enlarges the `OtherWays` class.
Nonnegativity of the count is what permits the final inequality to be relaxed. -/
theorem otherWays_mono_delta {H A Ar ι : Type} {St : ι → Type} [Fintype H]
    {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ} {δ₁ δ₂ d ε₀ : ℝ}
    (hN : N.Ok) (hS : N.Sound) (hp : N.Laws p) (h12 : δ₁ ≤ δ₂)
    (h : OtherWays N N' p δ₁ d ε₀) : OtherWays N N' p δ₂ d ε₀ := by
  refine { h with ways := ?_ }
  intro ix up hM j
  exact (h.ways ix up hM j).trans (mul_le_mul_of_nonneg_right h12
    (zero_le_one.trans (OpenHier.one_le_V hN hS hp j (ix :: up))))

/-- A numerical bound valid for a larger missing share is valid for every smaller
share, at the same fixed horizon. -/
theorem softMissingBoundAt_of_delta_le {δ₁ δ₂ : ℝ} {n : ℕ} {B : ℝ} (h12 : δ₁ ≤ δ₂)
    (h : SoftMissingBoundAt m δ₂ n B) : SoftMissingBoundAt m δ₁ n B := by
  intro H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s hs j
  have hp := consistent_laws hN hc
  exact h H A Ar ι St N N' p p' hm hN hN' hS hS' hc hc'
    (otherWays_mono_delta hN hS hp h12 hw) s hs j

/-- Least fixed-horizon all-hierarchy bounds are monotone in the missing share. -/
theorem leastSoftMissingBoundAt_mono_delta {δ₁ δ₂ : ℝ} {n : ℕ} {B₁ B₂ : ℝ}
    (h12 : δ₁ ≤ δ₂) (hB₁ : LeastSoftMissingBoundAt m δ₁ n B₁)
    (hB₂ : LeastSoftMissingBoundAt m δ₂ n B₂) : B₁ ≤ B₂ :=
  hB₁.2 _ (softMissingBoundAt_of_delta_le h12 hB₂.1)

/-- At horizon zero the exact all-hierarchy least bound is zero. -/
theorem leastSoftMissingBoundAt_zero (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    LeastSoftMissingBoundAt m δ 0 0 := by
  constructor
  · have h := softMissingBoundAt_wayPower hζ hξ hη δ hβ h0 h1 0
    rwa [wayPower_zero] at h
  · intro C hC
    have hb := softMissingBoundAt_linear_lower hζ hξ hη hp hω h0 h1 (n := 0) hC
    simpa using hb

/-- At horizon one the exact all-hierarchy least bound is the one-step loss
`bitsLost δ / ζ`, independently of `β`. -/
theorem leastSoftMissingBoundAt_one (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    LeastSoftMissingBoundAt m δ 1 (bitsLost δ / m.ζ) := by
  constructor
  · have h := softMissingBoundAt_wayPower hζ hξ hη δ hβ h0 h1 1
    rwa [wayPower_one_missing] at h
  · intro C hC
    have hb := softMissingBoundAt_linear_lower hζ hξ hη hp hω h0 h1 (n := 1) hC
    simpa using hb

/-- At zero softness both candidate power recurrences collapse to the same linear
function. -/
theorem recurrences_eq_linear_of_beta_eq_zero {m : MetricPar} (hβ : m.β = 0)
    (ε : ℝ) (n : ℕ) :
    wayPower m ε 0 n = n * ε ∧ powerRec m ε 0 0 n = n * ε := by
  constructor
  · rw [wayPower_of_beta_eq_zero hβ]
    simp
  · rw [powerRec_of_beta_eq_zero hβ]
    simp

/-- At zero softness the linear bound is the exact least all-hierarchy bound at
every fixed horizon, not only on the one-action test class. -/
theorem leastSoftMissingBoundAt_of_beta_eq_zero (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : m.β = 0)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    LeastSoftMissingBoundAt m δ n (n * (bitsLost δ / m.ζ)) := by
  constructor
  · have h := softMissingBoundAt_wayPower hζ hξ hη δ (le_of_eq hβ.symm) h0 h1 n
    rw [wayPower_of_beta_eq_zero hβ] at h
    simpa using h
  · intro C hC
    exact softMissingBoundAt_linear_lower hζ hξ hη hp hω h0 h1 hC

/-- Least numerical bounds at the same fixed horizon are unique. -/
theorem leastSoftMissingBoundAt_unique {n : ℕ} {B C : ℝ}
    (hB : LeastSoftMissingBoundAt m δ n B) (hC : LeastSoftMissingBoundAt m δ n C) : B = C :=
  le_antisymm (hB.2 _ hC.1) (hC.2 _ hB.1)

/-- Every least horizon-one bound has the explicit value `bitsLost δ / ζ`. -/
theorem eq_bitsLost_div_of_leastSoftMissingBoundAt_one (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {B : ℝ} (h : LeastSoftMissingBoundAt m δ 1 B) :
    B = bitsLost δ / m.ζ :=
  leastSoftMissingBoundAt_unique h (leastSoftMissingBoundAt_one hζ hξ hη hp hω hβ h0 h1)

/-- Changing only softness does not change any least horizon-one bound. -/
theorem leastSoftMissingBoundAt_one_beta_independent (m : MetricPar) (β : ℝ)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : 0 ≤ m.β) (hβ' : 0 ≤ β) (h0 : 0 ≤ δ) (h1 : δ < 1) {B B' : ℝ}
    (hB : LeastSoftMissingBoundAt m δ 1 B)
    (hB' : LeastSoftMissingBoundAt {m with β := β} δ 1 B') : B = B' := by
  rw [eq_bitsLost_div_of_leastSoftMissingBoundAt_one hζ hξ hη hp hω hβ h0 h1 hB,
    eq_bitsLost_div_of_leastSoftMissingBoundAt_one (m := {m with β := β})
      hζ hξ hη hp hω hβ' h0 h1 hB']

/-- The one-step bit loss is monotone on the admissible shares. -/
theorem bitsLost_mono_on_admissible {δ₁ δ₂ : ℝ} (h12 : δ₁ ≤ δ₂)
    (h2 : δ₂ < 1) : bitsLost δ₁ ≤ bitsLost δ₂ := by
  unfold bitsLost
  have hlog : Real.logb 2 (1 - δ₂) ≤ Real.logb 2 (1 - δ₁) :=
    (Real.logb_le_logb (by norm_num : 1 < (2 : ℝ)) (by linarith) (by linarith)).2 (by linarith)
  linarith

/-- The one-step bit loss is strictly monotone on the admissible shares. -/
theorem bitsLost_strictMono_on_admissible {δ₁ δ₂ : ℝ} (h12 : δ₁ < δ₂)
    (h2 : δ₂ < 1) : bitsLost δ₁ < bitsLost δ₂ := by
  unfold bitsLost
  have hlog : Real.logb 2 (1 - δ₂) < Real.logb 2 (1 - δ₁) :=
    Real.logb_lt_logb (by norm_num : 1 < (2 : ℝ)) (by linarith) (by linarith)
  linarith

/-- The exact least horizon-one bound strictly increases with the missing share. -/
theorem leastSoftMissingBoundAt_one_strictMono (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    {δ₁ δ₂ : ℝ} (h0 : 0 ≤ δ₁) (h12 : δ₁ < δ₂) (h2 : δ₂ < 1) {B₁ B₂ : ℝ}
    (hB₁ : LeastSoftMissingBoundAt m δ₁ 1 B₁)
    (hB₂ : LeastSoftMissingBoundAt m δ₂ 1 B₂) : B₁ < B₂ := by
  rw [eq_bitsLost_div_of_leastSoftMissingBoundAt_one hζ hξ hη hp hω hβ h0 (by linarith) hB₁,
    eq_bitsLost_div_of_leastSoftMissingBoundAt_one hζ hξ hη hp hω hβ (by linarith) h2 hB₂]
  exact (div_lt_div_iff_of_pos_right hζ).2 (bitsLost_strictMono_on_admissible h12 h2)

end SafeAgents.Rough.SoftStructural
