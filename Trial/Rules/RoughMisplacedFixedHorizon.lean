import Trial.Rules.RoughMisplacedCoupled

/-!
# Fixed-horizon soft bounds for misplaced chance

This file defines the fixed-horizon analogue of `SoftMissingBoundAt` for
`OtherChances`.  The coupled recurrence gives a valid upper bound at every
horizon.  One-action corridors give the matching linear lower bound on that
restricted class and a linear lower bound for every all-hierarchy bound.
Consequently the exact all-hierarchy least bound is linear at horizon zero for
every admissible `β`, and at every horizon when `β = 0`.

At horizon two we prove an exact algebraic gap between `powerRec` and
`coupledPower`.  For misplaced chance with `β > 0` and `δ > 0`, the gap is
strictly positive, so `powerRec` is valid but not least.  We do not claim that
`coupledPower` itself is the least all-hierarchy bound at horizons one or two.
-/

namespace SafeAgents.Rough.MisplacedHorizon

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough
open SafeAgents.Rough.TightRecurrence
open SafeAgents.Rough.MisplacedCoupled
open SafeAgents.Rough.ZeroBetaMissing
open SafeAgents.Rough.SoftMissingZeroBeta
open SafeAgents.Rough.UnitSoft

variable {m : MetricPar} {δ : ℝ} {εV εL ε₀ : ℝ}

/-- A numerical bound at one fixed horizon on the one-action misplaced-chance
class, with independent consistent soft-rule policies. -/
def UnitSoftMisplacedBoundAt (m : MetricPar) (δ : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ (N N' : OpenHier Unit Bool Unit Unit fun _ => ℕ)
    (p p' : Sit Unit (fun _ => ℕ) → Unit → ℝ),
    N.par = m → N.Ok → N'.Ok → N.Sound → N'.Sound →
    N.Consistent p → N'.Consistent p' → OtherChances N N' p δ 0 →
    ∀ s, N'.base.rank s = n →
      |levelI m.ζ (N.V p () s) - levelI m.ζ (N'.V p' () s)| ≤ B

/-- `B` is least among fixed-horizon bounds on the one-action class. -/
def LeastUnitSoftMisplacedBoundAt (m : MetricPar) (δ : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  UnitSoftMisplacedBoundAt m δ n B ∧
    ∀ C, UnitSoftMisplacedBoundAt m δ n C → B ≤ C

/-- A numerical bound for individual power errors at one fixed horizon under
misplaced chance, with independent consistent soft-rule policies. -/
def SoftMisplacedBoundAt (m : MetricPar) (δ : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ (H A Ar ι : Type) (St : ι → Type) [Fintype H] [Nonempty H]
    (N N' : OpenHier H A Ar ι St) (p p' : Sit ι St → Ar → ℝ),
    N.par = m → N.Ok → N'.Ok → N.Sound → N'.Sound →
    N.Consistent p → N'.Consistent p' → OtherChances N N' p δ 0 →
    ∀ s, N'.base.rank s = n → ∀ j,
      |levelI m.ζ (N.V p j s) - levelI m.ζ (N'.V p' j s)| ≤ B

/-- `B` is least among all numerical bounds at the fixed horizon `n`. -/
def LeastSoftMisplacedBoundAt (m : MetricPar) (δ : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  SoftMisplacedBoundAt m δ n B ∧ ∀ C, SoftMisplacedBoundAt m δ n C → B ≤ C

/-- On one-action hierarchies, a fixed-horizon bound is valid exactly when it
majorises the fixed linear bound.  Away from the selected horizon, extend a
proposed bound by the already valid linear bound. -/
theorem unitSoftMisplacedBoundAt_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ δ) (h1 : δ < 1) {n : ℕ} {B : ℝ} :
    UnitSoftMisplacedBoundAt m δ n B ↔ n * (bitsLost δ / min m.ζ 1) ≤ B := by
  have hlinear : SoftMisplacedBound m δ (fun k : ℕ => k * (bitsLost δ / min m.ζ 1)) :=
    (softMisplacedBound_unit_iff hζ hξ hη hp hω h0 h1).2 (fun _ => le_rfl)
  constructor
  · intro h
    let E : ℕ → ℝ := fun k => if k = n then B else k * (bitsLost δ / min m.ζ 1)
    have hE : SoftMisplacedBound m δ E := by
      intro N N' p p' hm hN hN' hS hS' hc hc' hw s
      by_cases hs : N'.base.rank s = n
      · have hb := h N N' p p' hm hN hN' hS hS' hc hc' hw s hs
        simpa [E, hs] using hb
      · have hb := hlinear N N' p p' hm hN hN' hS hS' hc hc' hw s
        simpa [E, hs] using hb
    have hb := (softMisplacedBound_unit_iff hζ hξ hη hp hω h0 h1).1 hE n
    simpa [E] using hb
  · intro h N N' p p' hm hN hN' hS hS' hc hc' hw s hs
    have hb := hlinear N N' p p' hm hN hN' hS hS' hc hc' hw s
    rw [hs] at hb
    exact hb.trans h

/-- The exact least fixed-horizon bound on one-action misplaced-chance
hierarchies, for arbitrary softness. -/
theorem leastUnitSoftMisplacedBoundAt (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    LeastUnitSoftMisplacedBoundAt m δ n (n * (bitsLost δ / min m.ζ 1)) := by
  constructor
  · exact (unitSoftMisplacedBoundAt_iff hζ hξ hη hp hω h0 h1).2 le_rfl
  · intro C hC
    exact (unitSoftMisplacedBoundAt_iff hζ hξ hη hp hω h0 h1).1 hC

/-- The coupled recurrence is a valid sequence bound for misplaced chance. -/
theorem softMisplacedBoundsAll_coupledPower (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (δ : ℝ) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    SoftMisplacedBoundsAll m δ
      (coupledPower m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0) := by
  intro H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s j
  subst m
  have hp := consistent_laws hN hc
  have hstep := hw.stepNear hN hS hS' hη hp h0 h1
  have heV : 0 ≤ bitsLost δ / min N.par.ζ 1 :=
    div_nonneg (bitsLost_nonneg h0 h1) (lt_min hζ one_pos).le
  have heL : 0 ≤ bitsLost δ / N.par.η :=
    div_nonneg (bitsLost_nonneg h0 h1) hη.le
  exact (steps_rule_coupled hstep hN hN' hS hS' hξ hη hβ heV heL le_rfl
    hc hc' s).1 j

/-- The coupled recurrence is a valid all-hierarchy bound at every fixed horizon. -/
theorem softMisplacedBoundAt_coupledPower (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (δ : ℝ) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    SoftMisplacedBoundAt m δ n
      (coupledPower m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 n) := by
  intro H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s hs j
  have hb := softMisplacedBoundsAll_coupledPower hζ hξ hη δ hβ h0 h1
    H A Ar ι St N N' p p' hm hN hN' hS hS' hc hc' hw s j
  rwa [hs] at hb

/-- The refined `powerRec` recurrence is also valid at every fixed horizon. -/
theorem softMisplacedBoundAt_powerRec (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (δ : ℝ) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    SoftMisplacedBoundAt m δ n
      (powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 n) := by
  intro H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s hs j
  subst m
  have hb := (otherChances_steps_rule_rec hw hN hN' hS hS' hξ hη hβ le_rfl
    h0 h1 hc hc' s).1 j
  rw [hs] at hb
  simpa using hb

/-- Every all-hierarchy fixed-horizon bound majorises the one-action linear
lower bound.  In particular this lower bound is independent of `β`. -/
theorem softMisplacedBoundAt_linear_lower (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ δ) (h1 : δ < 1)
    {n : ℕ} {B : ℝ} (h : SoftMisplacedBoundAt m δ n B) :
    n * (bitsLost δ / min m.ζ 1) ≤ B := by
  apply (unitSoftMisplacedBoundAt_iff hζ hξ hη hp hω h0 h1).1
  intro N N' p p' hm hN hN' hS hS' hc hc' hw s hs
  exact h Unit Bool Unit Unit (fun _ => ℕ) N N' p p' hm hN hN' hS hS' hc hc' hw s hs ()

/-- Any least all-hierarchy fixed-horizon bound lies between the one-action
linear lower bound and the valid coupled recurrence. -/
theorem leastSoftMisplacedBoundAt_sandwich (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {n : ℕ} {B : ℝ}
    (h : LeastSoftMisplacedBoundAt m δ n B) :
    n * (bitsLost δ / min m.ζ 1) ≤ B ∧
      B ≤ coupledPower m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 n := by
  constructor
  · exact softMisplacedBoundAt_linear_lower hζ hξ hη hp hω h0 h1 h.1
  · exact h.2 _ (softMisplacedBoundAt_coupledPower hζ hξ hη δ hβ h0 h1 n)

/-- At zero softness the coupled power recurrence is exactly linear. -/
theorem coupledPower_of_beta_eq_zero {m : MetricPar} (hβ : m.β = 0)
    (εV εL ε₀ : ℝ) (n : ℕ) :
    coupledPower m εV εL ε₀ n = ε₀ + n * εV := by
  induction n with
  | zero => simp [coupledPower_zero]
  | succ n ih =>
      rw [coupledPower_succ]
      have hh : coupledHalf m εV εL ε₀ (n + 1) = 0 := by simp [coupledHalf, hβ]
      rw [hh, ih]
      push_cast
      ring

/-- At zero softness the linear bound is the exact least all-hierarchy bound
at every fixed horizon. -/
theorem leastSoftMisplacedBoundAt_of_beta_eq_zero (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : m.β = 0)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    LeastSoftMisplacedBoundAt m δ n (n * (bitsLost δ / min m.ζ 1)) := by
  constructor
  · have h := softMisplacedBoundAt_coupledPower hζ hξ hη δ (le_of_eq hβ.symm) h0 h1 n
    rw [coupledPower_of_beta_eq_zero hβ] at h
    simpa using h
  · intro C hC
    exact softMisplacedBoundAt_linear_lower hζ hξ hη hp hω h0 h1 hC

/-- At horizon zero the exact all-hierarchy least bound is zero for every
admissible softness. -/
theorem leastSoftMisplacedBoundAt_zero (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) :
    LeastSoftMisplacedBoundAt m δ 0 0 := by
  constructor
  · have h := softMisplacedBoundAt_coupledPower hζ hξ hη δ hβ h0 h1 0
    rwa [coupledPower_zero] at h
  · intro C hC
    have hb := softMisplacedBoundAt_linear_lower hζ hξ hη hp hω h0 h1 (n := 0) hC
    simpa using hb

/-- The coupled and refined policy shifts agree at rank one. -/
theorem coupledHalf_one' (m : MetricPar) (εV εL ε₀ : ℝ) :
    coupledHalf m εV εL ε₀ 1 = m.β * (ε₀ + εL) := by
  simp [coupledHalf, coupledLevel_zero]

/-- The exact coupled power bound at rank one. -/
theorem coupledPower_one' (m : MetricPar) (εV εL ε₀ : ℝ) :
    coupledPower m εV εL ε₀ 1 = ε₀ + εV + 2 * m.β * (ε₀ + εL) := by
  rw [coupledPower_succ, coupledHalf_one', coupledPower_zero]
  ring

/-- The coupled and refined long-term-level bounds agree at rank one. -/
theorem coupledLevel_one_eq_longRec (m : MetricPar) (εV εL ε₀ : ℝ) :
    coupledLevel m εV εL ε₀ 1 = longRec m εV εL ε₀ 1 := by
  rw [coupledLevel_succ, longRec_one', coupledHalf_one', coupledPower_zero,
    coupledLevel_zero]
  congr 1 <;> ring

/-- Under the usual nonnegativity hypotheses, the rank-one coupled level is
the current-move branch. -/
theorem coupledLevel_one_eq (m : MetricPar) (hβ : 0 ≤ m.β)
    (hV : 0 ≤ εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) :
    coupledLevel m εV εL ε₀ 1 =
      ε₀ + εV + εL + 2 * m.β * max 1 (1 / m.η) * (ε₀ + εL) := by
  rw [coupledLevel_one_eq_longRec, longRec_one_eq m hβ hV hL h0]

/-- An explicit horizon-two coupled power formula. -/
theorem coupledPower_two_eq (m : MetricPar) (hβ : 0 ≤ m.β)
    (hV : 0 ≤ εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) :
    coupledPower m εV εL ε₀ 2 =
      ε₀ + 2 * εV + 2 * m.β * (ε₀ + εL) +
        2 * m.β * (ε₀ + εV + 2 * εL +
          2 * m.β * max 1 (1 / m.η) * (ε₀ + εL)) := by
  rw [coupledPower_succ m εV εL ε₀ 1, coupledPower_one']
  have hh : coupledHalf m εV εL ε₀ 2 =
      m.β * (coupledLevel m εV εL ε₀ 1 + εL) := rfl
  rw [hh, coupledLevel_one_eq m hβ hV hL h0]
  ring

/-- The exact horizon-two gap between the refined and coupled power bounds.
The entire gap comes from the rank-two policy shift. -/
theorem powerRec_two_sub_coupledPower_two (m : MetricPar) (εV εL ε₀ : ℝ) :
    powerRec m εV εL ε₀ 2 - coupledPower m εV εL ε₀ 2 =
      2 * m.β * (ruleBound m εV εL ε₀ 1 - coupledLevel m εV εL ε₀ 1) := by
  have hpower : coupledPower m εV εL ε₀ 1 = powerRec m εV εL ε₀ 1 := by
    rw [coupledPower_one', powerRec_one']
  have hcp : coupledPower m εV εL ε₀ 2 =
      coupledPower m εV εL ε₀ 1 + εV + 2 * coupledHalf m εV εL ε₀ 2 :=
    coupledPower_succ m εV εL ε₀ 1
  have hpr : powerRec m εV εL ε₀ 2 =
      powerRec m εV εL ε₀ 1 + (εV + 2 * ruleHalf m εV εL ε₀ 2) := rfl
  rw [hcp, hpr, hpower]
  simp only [coupledHalf, ruleHalf]
  ring

/-- For positive softness and positive power step error, the coupled bound is
strictly smaller than `powerRec` at horizon two. -/
theorem coupledPower_two_lt_powerRec_two_of_pos (m : MetricPar) (hβ : 0 < m.β)
    {εV εL : ℝ} (hV : 0 < εV) (hL : 0 ≤ εL) :
    coupledPower m εV εL 0 2 < powerRec m εV εL 0 2 := by
  have hlevel : coupledLevel m εV εL 0 1 < ruleBound m εV εL 0 1 := by
    rw [coupledLevel_one_eq_longRec]
    exact longRec_one_lt_ruleBound m hβ hV hL le_rfl
  have hgap := powerRec_two_sub_coupledPower_two m εV εL 0
  have hpos : 0 < 2 * m.β * (ruleBound m εV εL 0 1 - coupledLevel m εV εL 0 1) :=
    mul_pos (mul_pos (by norm_num) hβ) (sub_pos.mpr hlevel)
  linarith

/-- For misplaced chance with positive softness and positive misplaced share,
the coupled horizon-two bound is strictly below `powerRec`. -/
theorem misplaced_coupledPower_two_lt_powerRec_two (m : MetricPar)
    (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (δ : ℝ) (hδ : 0 < δ) (h1 : δ < 1) :
    coupledPower m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 2 <
      powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 2 := by
  apply coupledPower_two_lt_powerRec_two_of_pos m hβ
  · exact div_pos (bitsLost_pos' hδ h1) (lt_min hζ one_pos)
  · exact (div_pos (bitsLost_pos' hδ h1) hη).le

/-- **The refined `powerRec` bound is valid but not least at two moves for
misplaced chance.**  The coupled recurrence supplies a strictly smaller valid
bound when `β > 0` and `δ > 0`. -/
theorem powerRec_two_valid_but_not_least_misplaced (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (δ : ℝ) (hβ : 0 < m.β) (hδ : 0 < δ) (h1 : δ < 1) :
    SoftMisplacedBoundAt m δ 2
        (powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 2) ∧
      ¬ LeastSoftMisplacedBoundAt m δ 2
        (powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 2) := by
  constructor
  · exact softMisplacedBoundAt_powerRec hζ hξ hη δ hβ.le hδ.le h1 2
  · intro hleast
    have hle := hleast.2 _
      (softMisplacedBoundAt_coupledPower hζ hξ hη δ hβ.le hδ.le h1 2)
    exact (not_le_of_gt (misplaced_coupledPower_two_lt_powerRec_two
      m hζ hη hβ δ hδ h1)) hle

end SafeAgents.Rough.MisplacedHorizon
