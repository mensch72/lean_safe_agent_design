import Trial.Rules.RoughMisplacedFixedHorizon
import Trial.Rules.RoughSoftPolicyBounds

/-!
# The least fixed-horizon soft misplaced-chance bound as an infimum

The valid numerical bounds at a fixed horizon form a nonempty, lower-bounded,
upward-closed subset of `ℝ`.  This file gives the misplaced-chance analogue of
the existing missing-waypoint infimum construction, together with degenerate
case classifications.  It does not evaluate the infimum at horizon two for
positive `β` and `δ`.
-/

namespace SafeAgents.Rough.MisplacedInfimum

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough
open SafeAgents.Rough.TightRecurrence
open SafeAgents.Rough.MisplacedCoupled
open SafeAgents.Rough.MisplacedHorizon
open SafeAgents.Rough.SoftPolicy

variable {m : MetricPar} {δ : ℝ}

/-- The infimum of all numerical bounds valid at one fixed horizon. -/
noncomputable def softMisplacedBoundInf (m : MetricPar) (δ : ℝ) (n : ℕ) : ℝ :=
  sInf {B : ℝ | SoftMisplacedBoundAt m δ n B}

/-- A larger numerical bound remains valid. -/
theorem softMisplacedBoundAt_mono_bound {n : ℕ} {B C : ℝ} (hBC : B ≤ C)
    (h : SoftMisplacedBoundAt m δ n B) : SoftMisplacedBoundAt m δ n C := by
  intro H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s hs j
  exact (h H A Ar ι St N N' p p' hm hN hN' hS hS' hc hc' hw s hs j).trans hBC

/-- The coupled recurrence makes the set of valid bounds nonempty. -/
theorem softMisplacedBounds_nonempty (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    {B : ℝ | SoftMisplacedBoundAt m δ n B}.Nonempty := by
  refine ⟨coupledPower m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 n, ?_⟩
  exact softMisplacedBoundAt_coupledPower hζ hξ hη δ hβ h0 h1 n

/-- The one-action corridors bound every valid numerical bound from below. -/
theorem softMisplacedBounds_bddBelow (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    BddBelow {B : ℝ | SoftMisplacedBoundAt m δ n B} := by
  refine ⟨n * (bitsLost δ / min m.ζ 1), ?_⟩
  intro B hB
  exact softMisplacedBoundAt_linear_lower hζ hξ hη hp hω h0 h1 hB

/-- The infimum of all valid fixed-horizon bounds is itself valid. -/
theorem softMisplacedBoundAt_inf (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    SoftMisplacedBoundAt m δ n (softMisplacedBoundInf m δ n) := by
  have hne := softMisplacedBounds_nonempty hζ hξ hη hβ h0 h1 n
  intro H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s hs j
  unfold softMisplacedBoundInf
  apply le_csInf hne
  intro B hB
  change SoftMisplacedBoundAt m δ n B at hB
  exact hB H A Ar ι St N N' p p' hm hN hN' hS hS' hc hc' hw s hs j

/-- Every fixed horizon has an exact least numerical bound, namely the infimum
of its valid bounds. -/
theorem leastSoftMisplacedBoundAt_inf (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    LeastSoftMisplacedBoundAt m δ n (softMisplacedBoundInf m δ n) := by
  refine ⟨softMisplacedBoundAt_inf hζ hξ hη hβ h0 h1 n, ?_⟩
  intro C hC
  unfold softMisplacedBoundInf
  exact csInf_le (softMisplacedBounds_bddBelow hζ hξ hη hp hω h0 h1 n) hC

/-- Once the infimum is known, validity is exactly the upper-ray condition. -/
theorem softMisplacedBounds_eq_Ici (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    {B : ℝ | SoftMisplacedBoundAt m δ n B} = Set.Ici (softMisplacedBoundInf m δ n) := by
  ext B
  simp only [Set.mem_ofPred_eq, Set.mem_Ici]
  constructor
  · intro hB
    unfold softMisplacedBoundInf
    exact csInf_le (softMisplacedBounds_bddBelow hζ hξ hη hp hω h0 h1 n) hB
  · intro hB
    exact softMisplacedBoundAt_mono_bound hB
      (softMisplacedBoundAt_inf hζ hξ hη hβ h0 h1 n)

/-- A scalar lower-bounds the exact least value precisely when it lower-bounds
every valid numerical bound. -/
theorem le_softMisplacedBoundInf_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) {L : ℝ} :
    L ≤ softMisplacedBoundInf m δ n ↔ ∀ C, SoftMisplacedBoundAt m δ n C → L ≤ C := by
  constructor
  · intro hL C hC
    exact hL.trans ((leastSoftMisplacedBoundAt_inf hζ hξ hη hp hω hβ h0 h1 n).2 C hC)
  · intro hL
    unfold softMisplacedBoundInf
    apply le_csInf (softMisplacedBounds_nonempty hζ hξ hη hβ h0 h1 n)
    intro C hC
    exact hL C hC

/-- The exact least value satisfies the existing linear/coupled sandwich. -/
theorem softMisplacedBoundInf_sandwich (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    n * (bitsLost δ / min m.ζ 1) ≤ softMisplacedBoundInf m δ n ∧
      softMisplacedBoundInf m δ n ≤
        coupledPower m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 n :=
  leastSoftMisplacedBoundAt_sandwich hζ hξ hη hp hω hβ h0 h1
    (leastSoftMisplacedBoundAt_inf hζ hξ hη hp hω hβ h0 h1 n)

/-- Least numerical bounds at the same fixed horizon are unique. -/
theorem leastSoftMisplacedBoundAt_unique {n : ℕ} {B C : ℝ}
    (hB : LeastSoftMisplacedBoundAt m δ n B)
    (hC : LeastSoftMisplacedBoundAt m δ n C) : B = C :=
  le_antisymm (hB.2 _ hC.1) (hC.2 _ hB.1)

/-- With zero one-step and edge errors, both coupled components vanish at every
horizon, for arbitrary `β` and `η`. -/
theorem coupledPower_coupledLevel_zero_errors (m : MetricPar) (n : ℕ) :
    coupledPower m 0 0 0 n = 0 ∧ coupledLevel m 0 0 0 n = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
      have hh : coupledHalf m 0 0 0 (n + 1) = 0 := by
        change m.β * (coupledLevel m 0 0 0 n + 0) = 0
        rw [ih.2, add_zero, mul_zero]
      constructor
      · rw [coupledPower_succ, hh, ih.1]
        ring
      · rw [coupledLevel_succ, hh, ih.1, ih.2]
        simp

/-- At zero misplaced share the exact least bound is zero at every horizon and
for every nonnegative softness. -/
theorem leastSoftMisplacedBoundAt_zero_delta (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) (n : ℕ) :
    LeastSoftMisplacedBoundAt m 0 n 0 := by
  have hV : bitsLost 0 / min m.ζ 1 = 0 := by simp [bitsLost]
  have hL : bitsLost 0 / m.η = 0 := by simp [bitsLost]
  constructor
  · have h := softMisplacedBoundAt_coupledPower hζ hξ hη 0 hβ (by norm_num) (by norm_num) n
    rw [hV, hL, (coupledPower_coupledLevel_zero_errors m n).1] at h
    exact h
  · intro C hC
    have hlower := softMisplacedBoundAt_linear_lower hζ hξ hη hp hω
      (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) < 1) hC
    simpa [bitsLost] using hlower

/-- At zero misplaced share the infimum is exactly zero. -/
theorem softMisplacedBoundInf_zero_delta (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β) (n : ℕ) :
    softMisplacedBoundInf m 0 n = 0 :=
  leastSoftMisplacedBoundAt_unique
    (leastSoftMisplacedBoundAt_inf (δ := 0) hζ hξ hη hp hω hβ (by norm_num) (by norm_num) n)
    (leastSoftMisplacedBoundAt_zero_delta hζ hξ hη hp hω hβ n)

/-- Enlarging the permitted misplaced share enlarges the `OtherChances` class. -/
theorem otherChances_mono_delta {H A Ar ι : Type} {St : ι → Type} [Fintype H]
    {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ} {δ₁ δ₂ ε₀ : ℝ}
    (hN : N.Ok) (hS : N.Sound) (hp : N.Laws p) (h0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂)
    (h : OtherChances N N' p δ₁ ε₀) : OtherChances N N' p δ₂ ε₀ := by
  refine { h with
    aims := ?_
    move := ?_
    after := ?_ }
  · intro ix up hM j
    have hV : 0 ≤ N.V p j (ix :: up) :=
      zero_le_one.trans (OpenHier.one_le_V hN hS hp j (ix :: up))
    have hpow : δ₁ ^ max N.par.ζ 1 ≤ δ₂ ^ max N.par.ζ 1 :=
      Real.rpow_le_rpow h0 h12 (zero_le_one.trans (le_max_right _ _))
    exact (h.aims ix up hM j).trans (mul_le_mul_of_nonneg_right hpow hV)
  · intro ix up hM a ha
    have hnonneg : 0 ≤ Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
        (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr m.1 +
          expFactor N.par.ωr m.1 * N.VL p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by
      refine expect_nonneg (hS.move ix.1 ix.2 hM.2 a ha).1 fun m hm => ?_
      exact add_nonneg
        (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
          (OpenHier.stayExp_nonneg hS.rate (hS.dur ix.1 ix.2 hM.2 a ha m hm)))
        (mul_nonneg (Real.exp_pos _).le (OpenHier.VL_pos hN hS hp _).le)
    exact (h.move ix up hM a ha).trans (mul_le_mul_of_nonneg_right h12 hnonneg)
  · intro ix up hM a ha
    have hnonneg : 0 ≤ N.stepAfter (N.VL p) ix up a := by
      unfold OpenHier.stepAfter
      exact expect_nonneg (hS.move ix.1 ix.2 hM.2 a ha).1 fun m _ =>
        (OpenHier.VL_pos hN hS hp _).le
    exact (h.after ix up hM a ha).trans (mul_le_mul_of_nonneg_right h12 hnonneg)

/-- A numerical bound valid for a larger misplaced share is valid for every
smaller share, at the same fixed horizon. -/
theorem softMisplacedBoundAt_of_delta_le {δ₁ δ₂ : ℝ} {n : ℕ} {B : ℝ}
    (h0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂)
    (h : SoftMisplacedBoundAt m δ₂ n B) : SoftMisplacedBoundAt m δ₁ n B := by
  intro H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s hs j
  have hp := consistent_laws hN hc
  exact h H A Ar ι St N N' p p' hm hN hN' hS hS' hc hc'
    (otherChances_mono_delta hN hS hp h0 h12 hw) s hs j

/-- Least fixed-horizon all-hierarchy bounds are monotone in the misplaced share. -/
theorem leastSoftMisplacedBoundAt_mono_delta {δ₁ δ₂ : ℝ} {n : ℕ} {B₁ B₂ : ℝ}
    (h0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂)
    (hB₁ : LeastSoftMisplacedBoundAt m δ₁ n B₁)
    (hB₂ : LeastSoftMisplacedBoundAt m δ₂ n B₂) : B₁ ≤ B₂ :=
  hB₁.2 _ (softMisplacedBoundAt_of_delta_le h0 h12 hB₂.1)

/-- The exact infimum is monotone in the misplaced share. -/
theorem softMisplacedBoundInf_mono_delta (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    {δ₁ δ₂ : ℝ} (h0 : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ < 1) (n : ℕ) :
    softMisplacedBoundInf m δ₁ n ≤ softMisplacedBoundInf m δ₂ n := by
  apply (leastSoftMisplacedBoundAt_inf hζ hξ hη hp hω hβ h0 (h12.trans_lt h2) n).2
  apply softMisplacedBoundAt_of_delta_le h0 h12
  exact softMisplacedBoundAt_inf hζ hξ hη hβ (h0.trans h12) h2 n

/-- With zero one-step and edge errors, the refined power recurrence vanishes
at every horizon, for arbitrary softness. -/
theorem powerRec_zero_errors (m : MetricPar) (n : ℕ) :
    powerRec m 0 0 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [powerRec]
      have hh : ruleHalf m 0 0 0 (n + 1) = 0 := by simp [ruleHalf, ruleBound]
      rw [hh, ih]
      ring

/-- Every least bound is strictly positive at a positive horizon and positive
misplaced share. -/
theorem leastSoftMisplacedBoundAt_pos_of_pos (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) {δ : ℝ}
    (hδ : 0 < δ) (h1 : δ < 1) {n : ℕ} (hn : 0 < n) {B : ℝ}
    (hB : LeastSoftMisplacedBoundAt m δ n B) : 0 < B := by
  have hlower := softMisplacedBoundAt_linear_lower hζ hξ hη hp hω hδ.le h1 hB.1
  have hb : 0 < bitsLost δ := bitsLost_pos' hδ h1
  have hε : 0 < bitsLost δ / min m.ζ 1 := div_pos hb (lt_min hζ one_pos)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hprod : 0 < (n : ℝ) * (bitsLost δ / min m.ζ 1) := mul_pos hn' hε
  linarith

/-- A least fixed-horizon bound is zero exactly in the two degenerate cases:
there are no moves left, or no chance is misplaced. -/
theorem leastSoftMisplacedBoundAt_eq_zero_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) {n : ℕ} {B : ℝ}
    (hB : LeastSoftMisplacedBoundAt m δ n B) : B = 0 ↔ n = 0 ∨ δ = 0 := by
  constructor
  · intro hzero
    by_cases hn : n = 0
    · exact Or.inl hn
    by_cases hd : δ = 0
    · exact Or.inr hd
    exfalso
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hdpos : 0 < δ := lt_of_le_of_ne h0 (Ne.symm hd)
    have hpos := leastSoftMisplacedBoundAt_pos_of_pos hζ hξ hη hp hω hdpos h1 hnpos hB
    linarith
  · rintro (rfl | rfl)
    · exact leastSoftMisplacedBoundAt_unique hB
        (leastSoftMisplacedBoundAt_zero hζ hξ hη hp hω hβ h0 h1)
    · exact leastSoftMisplacedBoundAt_unique hB
        (leastSoftMisplacedBoundAt_zero_delta hζ hξ hη hp hω hβ n)

/-- The infimum characterisation gives an unconditional zero classification for
the exact least value. -/
theorem softMisplacedBoundInf_eq_zero_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    softMisplacedBoundInf m δ n = 0 ↔ n = 0 ∨ δ = 0 :=
  leastSoftMisplacedBoundAt_eq_zero_iff hζ hξ hη hp hω hβ h0 h1
    (leastSoftMisplacedBoundAt_inf hζ hξ hη hp hω hβ h0 h1 n)

/-- At horizon two and positive misplaced share, the exact least value is
strictly positive; at zero share it is zero. -/
theorem softMisplacedBoundInf_two_eq_zero_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (hβ : 0 ≤ m.β)
    (h0 : 0 ≤ δ) (h1 : δ < 1) :
    softMisplacedBoundInf m δ 2 = 0 ↔ δ = 0 := by
  simpa using softMisplacedBoundInf_eq_zero_iff hζ hξ hη hp hω hβ h0 h1 2

/-- At zero misplaced share the refined horizon-two candidate collapses to the
exact least bound zero, for arbitrary nonnegative softness. -/
theorem leastSoftMisplacedBoundAt_two_powerRec_zero_delta (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : 0 ≤ m.β) :
    LeastSoftMisplacedBoundAt m 0 2
      (powerRec m (bitsLost 0 / min m.ζ 1) (bitsLost 0 / m.η) 0 2) := by
  have hV : bitsLost 0 / min m.ζ 1 = 0 := by simp [bitsLost]
  have hL : bitsLost 0 / m.η = 0 := by simp [bitsLost]
  have hpow : powerRec m (bitsLost 0 / min m.ζ 1) (bitsLost 0 / m.η) 0 2 = 0 := by
    rw [hV, hL]
    exact powerRec_zero_errors m 2
  rw [hpow]
  exact leastSoftMisplacedBoundAt_zero_delta hζ hξ hη hp hω hβ 2

/-- At zero softness the refined horizon-two candidate is the exact linear
least bound. -/
theorem leastSoftMisplacedBoundAt_two_powerRec_of_beta_eq_zero (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : m.β = 0) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    LeastSoftMisplacedBoundAt m δ 2
      (powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 2) := by
  have hpow : powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 2 =
      2 * (bitsLost δ / min m.ζ 1) := by
    rw [powerRec_of_beta_eq_zero hβ]
    norm_num
  rw [hpow]
  simpa using leastSoftMisplacedBoundAt_of_beta_eq_zero hζ hξ hη hp hω hβ h0 h1 2

/-- **Classification of the older horizon-two candidate.**  `powerRec` is least
exactly in the degenerate cases `β = 0` or `δ = 0`.  The positive-case value of
the actual least bound remains open. -/
theorem leastSoftMisplacedBoundAt_two_powerRec_iff (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    LeastSoftMisplacedBoundAt m δ 2
        (powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 2) ↔
      m.β = 0 ∨ δ = 0 := by
  constructor
  · intro hleast
    by_cases hβ0 : m.β = 0
    · exact Or.inl hβ0
    by_cases hδ0 : δ = 0
    · exact Or.inr hδ0
    exfalso
    have hβpos : 0 < m.β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    have hδpos : 0 < δ := lt_of_le_of_ne h0 (Ne.symm hδ0)
    exact (powerRec_two_valid_but_not_least_misplaced hζ hξ hη δ hβpos hδpos h1).2 hleast
  · rintro (hβ0 | hδ0)
    · exact leastSoftMisplacedBoundAt_two_powerRec_of_beta_eq_zero
        hζ hξ hη hp hω hβ0 h0 h1
    · subst δ
      exact leastSoftMisplacedBoundAt_two_powerRec_zero_delta hζ hξ hη hp hω hβ

/-- At zero misplaced share the coupled horizon-two candidate is also exactly
least, for arbitrary nonnegative softness. -/
theorem leastSoftMisplacedBoundAt_two_coupledPower_zero_delta (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : 0 ≤ m.β) :
    LeastSoftMisplacedBoundAt m 0 2
      (coupledPower m (bitsLost 0 / min m.ζ 1) (bitsLost 0 / m.η) 0 2) := by
  have hV : bitsLost 0 / min m.ζ 1 = 0 := by simp [bitsLost]
  have hL : bitsLost 0 / m.η = 0 := by simp [bitsLost]
  have hpow : coupledPower m (bitsLost 0 / min m.ζ 1) (bitsLost 0 / m.η) 0 2 = 0 := by
    rw [hV, hL]
    exact (coupledPower_coupledLevel_zero_errors m 2).1
  rw [hpow]
  exact leastSoftMisplacedBoundAt_zero_delta hζ hξ hη hp hω hβ 2

/-- At zero softness the coupled horizon-two candidate is the exact linear
least bound.  Whether it is least for positive `β` and `δ` is not asserted. -/
theorem leastSoftMisplacedBoundAt_two_coupledPower_of_beta_eq_zero (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : m.β = 0) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    LeastSoftMisplacedBoundAt m δ 2
      (coupledPower m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 2) := by
  have hpow : coupledPower m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 2 =
      2 * (bitsLost δ / min m.ζ 1) := by
    rw [coupledPower_of_beta_eq_zero hβ]
    norm_num
  rw [hpow]
  simpa using leastSoftMisplacedBoundAt_of_beta_eq_zero hζ hξ hη hp hω hβ h0 h1 2

end SafeAgents.Rough.MisplacedInfimum
