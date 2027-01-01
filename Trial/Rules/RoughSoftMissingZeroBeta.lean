import Trial.Rules.RoughMissingLeast
import Trial.Rules.RoughPowerZeroBeta

/-!
# Missing waypoints and misplaced chance under the uniform soft rule

At `β = 0` the soft rule is the uniform law on the robot's menu.  Since `StepNear`,
`OtherWays` and `OtherChances` require the two menus to agree, two consistent behaviours
therefore agree wherever the robot moves.  The fixed-behaviour estimates apply unchanged.

The main results below characterise the least numerical bounds for `I_h` (and separately for
`P`) over all hierarchies when `β = 0`.  The lower-bound direction reuses the one-action
corridors of `RoughMissingLeast`: on those worlds every law is consistent at zero softness.
-/

namespace SafeAgents.Rough.SoftMissingZeroBeta

open Hierarchy Constrained Finset

variable {H A Ar ι : Type} {St : ι → Type}
variable {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ}
variable {εV εL ε₀ δ d : ℝ}

/-- At zero softness, consistent behaviours in two `StepNear` hierarchies agree at every move. -/
theorem stepNear_consistent_eq_of_beta_eq_zero [Fintype H]
    (h : StepNear N N' p εV εL ε₀) (hβ : N.par.β = 0)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p')
    {s : Sit ι St} (hs : N.Moves s) : p s = p' s := by
  funext a
  rw [consistent_soft hc hs, consistent_soft hc' ((h.moves s).2 hs),
    h.menuAt s, h.beta, hβ]
  simp [softRule]

/-- **The fixed-behaviour bounds also hold for two soft-rule behaviours when `β = 0`.** -/
theorem steps_fixed_of_beta_eq_zero [Fintype H] [Nonempty H]
    (h : StepNear N N' p εV εL ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η)
    (hβ : N.par.β = 0) (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p')
    (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        ε₀ + N'.base.rank s * εV) ∧
      |N.P p s - N'.P p' s| ≤ ε₀ + N'.base.rank s * εV ∧
        |N.L p s - N'.L p' s| ≤ longBound εV εL ε₀ (N'.base.rank s) := by
  have hp : N.Laws p := consistent_laws hN hc
  have hagree : ∀ t, N'.Moves t → N'.base.rank t < N'.base.rank s + 1 → p t = p' t := by
    intro t ht _
    exact stepNear_consistent_eq_of_beta_eq_zero h hβ hc hc' ((h.moves t).1 ht)
  have hV : ∀ j, N'.V p j s = N'.V p' j s := fun j =>
    OpenHier.V_congr hN' j hagree s (Nat.lt_succ_self _)
  have hP : N'.P p s = N'.P p' s :=
    OpenHier.P_congr hN' hagree s (Nat.lt_succ_self _)
  have hVL : N'.VL p s = N'.VL p' s :=
    OpenHier.VL_congr hN' hagree s (Nat.lt_succ_self _)
  have hL : N'.L p s = N'.L p' s := by
    rw [L_eq, L_eq, hVL]
  have hfixed := steps_fixed h hN hN' hS hS' hξ hη h1 h2 h0 hp s
  simpa only [hV, hP, hL] using hfixed

/-- **Missing waypoints and volume errors under the uniform soft rule.**  The bound is exactly
the fixed-behaviour bound, with independently consistent behaviours in the two hierarchies. -/
theorem otherWays_soft_of_beta_eq_zero [Fintype H] [Nonempty H]
    (h : OtherWays N N' p δ d ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η)
    (hβ : N.par.β = 0) {p' : Sit ι St → Ar → ℝ}
    (hc : N.Consistent p) (hc' : N'.Consistent p')
    (hd : 0 ≤ d) (he : 0 ≤ ε₀) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        ε₀ + N'.base.rank s * ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ)) ∧
      |N.P p s - N'.P p' s| ≤
        ε₀ + N'.base.rank s * ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ) ∧
      |N.L p s - N'.L p' s| ≤
        ε₀ + N'.base.rank s * ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ) := by
  have hp : N.Laws p := consistent_laws hN hc
  have e0 : 0 ≤ (bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ :=
    div_nonneg (add_nonneg (bitsLost_nonneg h0 h1) (mul_nonneg (abs_nonneg _) hd)) hS.zeta.le
  have h2 := steps_fixed_of_beta_eq_zero (h.stepNear hN hS hS' hp hd h0 h1)
    hN hN' hS hS' hξ hη hβ e0 le_rfl he hc hc' s
  rwa [longBound_zero e0] at h2

/-- **Misplaced chance under the uniform soft rule.**  The fixed-behaviour bounds for `I_h`, `P`
and `L` apply to independently consistent behaviours in the two hierarchies. -/
theorem otherChances_soft_of_beta_eq_zero [Fintype H] [Nonempty H]
    (h : OtherChances N N' p δ ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η)
    (hβ : N.par.β = 0) {p' : Sit ι St → Ar → ℝ}
    (hc : N.Consistent p) (hc' : N'.Consistent p')
    (he : 0 ≤ ε₀) (h0 : 0 ≤ δ) (h1 : δ < 1) (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        ε₀ + N'.base.rank s * (bitsLost δ / min N.par.ζ 1)) ∧
      |N.P p s - N'.P p' s| ≤
        ε₀ + N'.base.rank s * (bitsLost δ / min N.par.ζ 1) ∧
      |N.L p s - N'.L p' s| ≤
        longBound (bitsLost δ / min N.par.ζ 1) (bitsLost δ / N.par.η) ε₀ (N'.base.rank s) := by
  have hp : N.Laws p := consistent_laws hN hc
  exact steps_fixed_of_beta_eq_zero (h.stepNear hN hS hS' hη hp h0 h1)
    hN hN' hS hS' hξ hη hβ
    (div_nonneg (bitsLost_nonneg h0 h1) (lt_min hS.zeta one_pos).le)
    (div_nonneg (bitsLost_nonneg h0 h1) hη.le) he hc hc' s

end SafeAgents.Rough.SoftMissingZeroBeta

namespace SafeAgents.Rough.SoftMissingZeroBeta

open Hierarchy Constrained Finset

/-- Numerical bounds for every individual power error under missing waypoints, with independent
soft-rule behaviours in the two hierarchies. -/
def SoftMissingBoundsAll (m : MetricPar) (δ : ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ (H A Ar ι : Type) (St : ι → Type) [Fintype H] [Nonempty H]
    (N N' : OpenHier H A Ar ι St) (p p' : Sit ι St → Ar → ℝ),
    N.par = m → N.Ok → N'.Ok → N.Sound → N'.Sound →
    N.Consistent p → N'.Consistent p' → OtherWays N N' p δ 0 0 →
    ∀ s j, |levelI m.ζ (N.V p j s) - levelI m.ζ (N'.V p' j s)| ≤ E (N'.base.rank s)

/-- Numerical bounds for every individual power error under misplaced chance, with independent
soft-rule behaviours in the two hierarchies. -/
def SoftMisplacedBoundsAll (m : MetricPar) (δ : ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ (H A Ar ι : Type) (St : ι → Type) [Fintype H] [Nonempty H]
    (N N' : OpenHier H A Ar ι St) (p p' : Sit ι St → Ar → ℝ),
    N.par = m → N.Ok → N'.Ok → N.Sound → N'.Sound →
    N.Consistent p → N'.Consistent p' → OtherChances N N' p δ 0 →
    ∀ s j, |levelI m.ζ (N.V p j s) - levelI m.ζ (N'.V p' j s)| ≤ E (N'.base.rank s)

/-- **The least individual-power bounds for missing waypoints when `β = 0`.**  The upper bound
is valid for all hierarchies by `otherWays_soft_of_beta_eq_zero`.  Conversely, the one-action
corridors in `missingBound_iff` have only one consistent behaviour at zero softness, so they
supply the matching lower bound. -/
theorem softMissingBoundsAll_iff {m : MetricPar} {δ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : m.β = 0) (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ} :
    SoftMissingBoundsAll m δ E ↔ ∀ n : ℕ, n * (bitsLost δ / m.ζ) ≤ E n := by
  constructor
  · intro hF
    have hFixed : MissingBound m δ E := by
      intro N N' p hm hN hN' hS hS' hp hw s
      have hβN : N.par.β = 0 := by rw [hm]; exact hβ
      have hβN' : N'.par.β = 0 := by rw [hw.beta, hm]; exact hβ
      have hp' : N'.Laws p := (hw.stepNear hN hS hS' hp le_rfl h0 h1).laws.2 hp
      have hc : N.Consistent p :=
        SafeAgents.Rough.ZeroBeta.consistent_of_laws_unit hN hβN hp
      have hc' : N'.Consistent p :=
        SafeAgents.Rough.ZeroBeta.consistent_of_laws_unit hN' hβN' hp'
      exact hF Unit Bool Unit Unit (fun _ => ℕ) N N' p p hm hN hN' hS hS' hc hc' hw s ()
    intro n
    exact (missingBound_iff hζ hξ hη hp₀ hω h0 h1).1 hFixed n
  · intro hE H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s j
    subst m
    have hb := (otherWays_soft_of_beta_eq_zero hw hN hN' hS hS' hξ hη hβ hc hc'
      le_rfl le_rfl h0 h1 s).1 j
    simp only [mul_zero, add_zero, zero_add] at hb
    exact hb.trans (hE _)

/-- **The least individual-power bounds for misplaced chance when `β = 0`.**  As for missing
waypoints, the general upper bound and the one-action corridor lower bound coincide. -/
theorem softMisplacedBoundsAll_iff {m : MetricPar} {δ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : m.β = 0) (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ} :
    SoftMisplacedBoundsAll m δ E ↔ ∀ n : ℕ, n * (bitsLost δ / min m.ζ 1) ≤ E n := by
  constructor
  · intro hF
    have hFixed : MisplacedBound m δ E := by
      intro N N' p hm hN hN' hS hS' hp hw s
      have hβN : N.par.β = 0 := by rw [hm]; exact hβ
      have hβN' : N'.par.β = 0 := by rw [hw.beta, hm]; exact hβ
      have hηN : 0 < N.par.η := by rw [hm]; exact hη
      have hp' : N'.Laws p := (hw.stepNear hN hS hS' hηN hp h0 h1).laws.2 hp
      have hc : N.Consistent p :=
        SafeAgents.Rough.ZeroBeta.consistent_of_laws_unit hN hβN hp
      have hc' : N'.Consistent p :=
        SafeAgents.Rough.ZeroBeta.consistent_of_laws_unit hN' hβN' hp'
      exact hF Unit Bool Unit Unit (fun _ => ℕ) N N' p p hm hN hN' hS hS' hc hc' hw s ()
    intro n
    exact (misplacedBound_iff hζ hξ hη hp₀ hω h0 h1).1 hFixed n
  · intro hE H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s j
    subst m
    have hb := (otherChances_soft_of_beta_eq_zero hw hN hN' hS hS' hξ hη hβ hc hc'
      le_rfl h0 h1 s).1 j
    simp only [zero_add] at hb
    exact hb.trans (hE _)

end SafeAgents.Rough.SoftMissingZeroBeta

namespace SafeAgents.Rough.SoftMissingZeroBeta

open Hierarchy Constrained Finset

/-- Aggregation over one human is a shift of that human's level by a weight-dependent constant. -/
theorem levelP_unit {ξ w I : ℝ} (hξ : ξ ≠ 0) (hw : 0 < w) :
    levelP ξ (fun _ : Unit => w) (fun _ => I) =
      I - (1 / ξ) * Real.logb 2 w := by
  unfold levelP
  rw [Fintype.sum_unique]
  change -(1 / ξ) * Real.logb 2 (w * (2 : ℝ) ^ (-(ξ * I))) = _
  rw [Real.logb_mul hw.ne' (Real.rpow_pos_of_pos two_pos _).ne',
    Real.logb_rpow two_pos (by norm_num)]
  have e : -(1 / ξ) * (Real.logb 2 w + -(ξ * I)) =
      ξ * (1 / ξ) * I - (1 / ξ) * Real.logb 2 w := by ring
  rw [e, mul_one_div, div_self hξ, one_mul]

/-- For one human, the constant contributed by the human weight cancels from the difference of
aggregate powers in two hierarchies with the same metric exponents and weights. -/
theorem power_sub_unit {A Ar ι : Type} {St : ι → Type}
    {N N' : OpenHier Unit A Ar ι St} (h : SameWorld N N')
    (hξ : 0 < N.par.ξ) (hS : N.Sound) (hS' : N'.Sound)
    (p p' : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    N.P p s - N'.P p' s =
      levelI N.par.ζ (N.V p () s) - levelI N'.par.ζ (N'.V p' () s) := by
  have hξ' : N'.par.ξ ≠ 0 := by rw [h.xi]; exact hξ.ne'
  have hfun : N.base.humans = fun _ : Unit => N.base.humans () := by
    funext x
    cases x
    rfl
  have hfun' : N'.base.humans = fun _ : Unit => N'.base.humans () := by
    funext x
    cases x
    rfl
  have hI : (fun h => levelI N.par.ζ (N.V p h s)) =
      fun _ : Unit => levelI N.par.ζ (N.V p () s) := by
    funext x
    cases x
    rfl
  have hI' : (fun h => levelI N'.par.ζ (N'.V p' h s)) =
      fun _ : Unit => levelI N'.par.ζ (N'.V p' () s) := by
    funext x
    cases x
    rfl
  have eN : N.P p s = levelI N.par.ζ (N.V p () s) -
      (1 / N.par.ξ) * Real.logb 2 (N.base.humans ()) := by
    rw [OpenHier.P_eq, hfun, hI]
    exact levelP_unit hξ.ne' (hS.humans ())
  have eN' : N'.P p' s = levelI N'.par.ζ (N'.V p' () s) -
      (1 / N'.par.ξ) * Real.logb 2 (N'.base.humans ()) := by
    rw [OpenHier.P_eq, hfun', hI']
    exact levelP_unit hξ' (hS'.humans ())
  rw [eN, eN']
  have ho : (1 / N'.par.ξ) * Real.logb 2 (N'.base.humans ()) =
      (1 / N.par.ξ) * Real.logb 2 (N.base.humans ()) := by rw [h.xi, h.humans]
  rw [ho]
  ring

end SafeAgents.Rough.SoftMissingZeroBeta

namespace SafeAgents.Rough.SoftMissingZeroBeta

open Hierarchy Constrained Finset

/-- Numerical bounds for aggregate power error under missing waypoints and independent soft-rule
behaviours. -/
def SoftMissingPowerBoundsAll (m : MetricPar) (δ : ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ (H A Ar ι : Type) (St : ι → Type) [Fintype H] [Nonempty H]
    (N N' : OpenHier H A Ar ι St) (p p' : Sit ι St → Ar → ℝ),
    N.par = m → N.Ok → N'.Ok → N.Sound → N'.Sound →
    N.Consistent p → N'.Consistent p' → OtherWays N N' p δ 0 0 →
    ∀ s, |N.P p s - N'.P p' s| ≤ E (N'.base.rank s)

/-- Numerical bounds for aggregate power error under misplaced chance and independent soft-rule
behaviours. -/
def SoftMisplacedPowerBoundsAll (m : MetricPar) (δ : ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ (H A Ar ι : Type) (St : ι → Type) [Fintype H] [Nonempty H]
    (N N' : OpenHier H A Ar ι St) (p p' : Sit ι St → Ar → ℝ),
    N.par = m → N.Ok → N'.Ok → N.Sound → N'.Sound →
    N.Consistent p → N'.Consistent p' → OtherChances N N' p δ 0 →
    ∀ s, |N.P p s - N'.P p' s| ≤ E (N'.base.rank s)

/-- **The least aggregate-power bounds for missing waypoints when `β = 0`.**  On one-human worlds
the weight-dependent offset in `P` cancels from the error, so the corridor lower bound for `I_h`
is also a lower bound for `P`. -/
theorem softMissingPowerBoundsAll_iff {m : MetricPar} {δ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : m.β = 0) (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ} :
    SoftMissingPowerBoundsAll m δ E ↔ ∀ n : ℕ, n * (bitsLost δ / m.ζ) ≤ E n := by
  constructor
  · intro hF
    have hFixed : MissingBound m δ E := by
      intro N N' p hm hN hN' hS hS' hp hw s
      have hβN : N.par.β = 0 := by rw [hm]; exact hβ
      have hβN' : N'.par.β = 0 := by rw [hw.beta, hm]; exact hβ
      have hξN : 0 < N.par.ξ := by rw [hm]; exact hξ
      have hp' : N'.Laws p := (hw.stepNear hN hS hS' hp le_rfl h0 h1).laws.2 hp
      have hc : N.Consistent p :=
        SafeAgents.Rough.ZeroBeta.consistent_of_laws_unit hN hβN hp
      have hc' : N'.Consistent p :=
        SafeAgents.Rough.ZeroBeta.consistent_of_laws_unit hN' hβN' hp'
      have h := hF Unit Bool Unit Unit (fun _ => ℕ) N N' p p hm hN hN' hS hS' hc hc' hw s
      rw [power_sub_unit hw.toSameWorld hξN hS hS' p p s, hw.zeta, hm] at h
      exact h
    intro n
    exact (missingBound_iff hζ hξ hη hp₀ hω h0 h1).1 hFixed n
  · intro hE H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s
    subst m
    have hb := (otherWays_soft_of_beta_eq_zero hw hN hN' hS hS' hξ hη hβ hc hc'
      le_rfl le_rfl h0 h1 s).2.1
    simp only [mul_zero, add_zero, zero_add] at hb
    exact hb.trans (hE _)

/-- **The least aggregate-power bounds for misplaced chance when `β = 0`.** -/
theorem softMisplacedPowerBoundsAll_iff {m : MetricPar} {δ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : m.β = 0) (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ} :
    SoftMisplacedPowerBoundsAll m δ E ↔ ∀ n : ℕ, n * (bitsLost δ / min m.ζ 1) ≤ E n := by
  constructor
  · intro hF
    have hFixed : MisplacedBound m δ E := by
      intro N N' p hm hN hN' hS hS' hp hw s
      have hβN : N.par.β = 0 := by rw [hm]; exact hβ
      have hβN' : N'.par.β = 0 := by rw [hw.beta, hm]; exact hβ
      have hξN : 0 < N.par.ξ := by rw [hm]; exact hξ
      have hηN : 0 < N.par.η := by rw [hm]; exact hη
      have hp' : N'.Laws p := (hw.stepNear hN hS hS' hηN hp h0 h1).laws.2 hp
      have hc : N.Consistent p :=
        SafeAgents.Rough.ZeroBeta.consistent_of_laws_unit hN hβN hp
      have hc' : N'.Consistent p :=
        SafeAgents.Rough.ZeroBeta.consistent_of_laws_unit hN' hβN' hp'
      have h := hF Unit Bool Unit Unit (fun _ => ℕ) N N' p p hm hN hN' hS hS' hc hc' hw s
      rw [power_sub_unit hw.toSameWorld hξN hS hS' p p s, hw.zeta, hm] at h
      exact h
    intro n
    exact (misplacedBound_iff hζ hξ hη hp₀ hω h0 h1).1 hFixed n
  · intro hE H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s
    subst m
    have hb := (otherChances_soft_of_beta_eq_zero hw hN hN' hS hS' hξ hη hβ hc hc'
      le_rfl h0 h1 s).2.1
    simp only [zero_add] at hb
    exact hb.trans (hE _)

end SafeAgents.Rough.SoftMissingZeroBeta
