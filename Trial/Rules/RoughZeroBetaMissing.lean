import Trial.Rules.RoughMissingLeast
import Trial.Rules.RoughPowerZeroBeta

/-!
# Missing waypoints and misplaced chance under the uniform soft rule

At `β = 0`, consistent policies in two `StepNear` hierarchies agree wherever the robot moves.
Consequently the fixed-behaviour error bounds also apply when each hierarchy uses its own consistent
policy.  On the one-action corridor test worlds this gives the exact least numerical bounds for
missing waypoints and misplaced chance in the zero-softness regime.
-/

namespace SafeAgents.Rough.ZeroBetaMissing

open Hierarchy Constrained OpenHier Finset

variable {H A Ar ι : Type} {St : ι → Type}
variable {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ} {εV εL ε₀ : ℝ}

/-- At zero softness, consistent policies agree at every move across a `StepNear` pair. -/
theorem consistent_eq_of_beta_eq_zero_stepNear [Fintype H]
    (h : StepNear N N' p εV εL ε₀) (hβ : N.par.β = 0)
    {q q' : Sit ι St → Ar → ℝ} (hc : N.Consistent q) (hc' : N'.Consistent q')
    {s : Sit ι St} (hs : N.Moves s) : q s = q' s := by
  funext a
  rw [consistent_soft hc hs, consistent_soft hc' ((h.moves s).2 hs),
    h.menuAt s, h.beta, hβ]
  simp [softRule]

/-- **The fixed bounds suffice for separate soft-rule policies when `β = 0`.** -/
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
  have hfixed := steps_fixed h hN hN' hS hS' hξ hη h1 h2 h0 hp s
  have hagree : ∀ t, N'.Moves t → N'.base.rank t < N'.base.rank s + 1 → p' t = p t := by
    intro t ht _
    exact (consistent_eq_of_beta_eq_zero_stepNear h hβ hc hc' ((h.moves t).1 ht)).symm
  have hV : ∀ j, N'.V p' j s = N'.V p j s := fun j =>
    OpenHier.V_congr hN' j hagree s (Nat.lt_succ_self _)
  have hP : N'.P p' s = N'.P p s :=
    OpenHier.P_congr hN' hagree s (Nat.lt_succ_self _)
  have hVL : N'.VL p' s = N'.VL p s :=
    OpenHier.VL_congr hN' hagree s (Nat.lt_succ_self _)
  simpa only [hV, hP, L_eq, hVL] using hfixed

/-- **Missing waypoints under separate soft-rule policies when `β = 0`.** For arbitrary
hierarchies, all three fixed-behaviour bounds remain valid. -/
theorem otherWays_soft_of_beta_eq_zero [Fintype H] [Nonempty H] {δ d : ℝ}
    (h : OtherWays N N' p δ d ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η)
    (hβ : N.par.β = 0) (hd : 0 ≤ d) (he0 : 0 ≤ ε₀) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p')
    (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        ε₀ + N'.base.rank s * ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ)) ∧
      |N.P p s - N'.P p' s| ≤
        ε₀ + N'.base.rank s * ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ) ∧
      |N.L p s - N'.L p' s| ≤
        ε₀ + N'.base.rank s * ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ) := by
  have hp : N.Laws p := consistent_laws hN hc
  have he : 0 ≤ (bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ :=
    div_nonneg (add_nonneg (bitsLost_nonneg hδ0 hδ1) (mul_nonneg (abs_nonneg _) hd)) hS.zeta.le
  have hstep := h.stepNear hN hS hS' hp hd hδ0 hδ1
  have hfixed := steps_fixed_of_beta_eq_zero hstep hN hN' hS hS' hξ hη hβ he le_rfl he0
    hc hc' s
  rwa [longBound_zero he] at hfixed

/-- **Misplaced chance under separate soft-rule policies when `β = 0`.** For arbitrary
hierarchies, all three fixed-behaviour bounds remain valid. -/
theorem otherChances_soft_of_beta_eq_zero [Fintype H] [Nonempty H] {δ : ℝ}
    (h : OtherChances N N' p δ ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η)
    (hβ : N.par.β = 0) (he0 : 0 ≤ ε₀) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p')
    (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        ε₀ + N'.base.rank s * (bitsLost δ / min N.par.ζ 1)) ∧
      |N.P p s - N'.P p' s| ≤ ε₀ + N'.base.rank s * (bitsLost δ / min N.par.ζ 1) ∧
      |N.L p s - N'.L p' s| ≤ longBound (bitsLost δ / min N.par.ζ 1) (bitsLost δ / N.par.η) ε₀
        (N'.base.rank s) := by
  have hp : N.Laws p := consistent_laws hN hc
  have heV : 0 ≤ bitsLost δ / min N.par.ζ 1 :=
    div_nonneg (bitsLost_nonneg hδ0 hδ1) (lt_min hS.zeta one_pos).le
  have heL : 0 ≤ bitsLost δ / N.par.η := div_nonneg (bitsLost_nonneg hδ0 hδ1) hη.le
  exact steps_fixed_of_beta_eq_zero (h.stepNear hN hS hS' hη hp hδ0 hδ1) hN hN' hS hS' hξ hη hβ
    heV heL he0 hc hc' s

/-- A numerical bound for missing waypoints when each one-action test hierarchy uses its own
consistent policy. -/
def SoftMissingBound (m : MetricPar) (δ : ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ (N N' : OpenHier Unit Bool Unit Unit fun _ => ℕ)
    (p p' : Sit Unit (fun _ => ℕ) → Unit → ℝ),
    N.par = m → N.Ok → N'.Ok → N.Sound → N'.Sound →
    N.Consistent p → N'.Consistent p' → OtherWays N N' p δ 0 0 →
    ∀ s, |levelI m.ζ (N.V p () s) - levelI m.ζ (N'.V p' () s)| ≤ E (N'.base.rank s)

/-- A numerical bound for misplaced chance when each one-action test hierarchy uses its own
consistent policy. -/
def SoftMisplacedBound (m : MetricPar) (δ : ℝ) (E : ℕ → ℝ) : Prop :=
  ∀ (N N' : OpenHier Unit Bool Unit Unit fun _ => ℕ)
    (p p' : Sit Unit (fun _ => ℕ) → Unit → ℝ),
    N.par = m → N.Ok → N'.Ok → N.Sound → N'.Sound →
    N.Consistent p → N'.Consistent p' → OtherChances N N' p δ 0 →
    ∀ s, |levelI m.ζ (N.V p () s) - levelI m.ζ (N'.V p' () s)| ≤ E (N'.base.rank s)

/-- **The exact least missing-waypoint bound when `β = 0`.** On the corridor test worlds, a
numerical bound works for separate consistent policies exactly when it majorises the fixed bound
`n * bitsLost δ / ζ`. The general upper bound for arbitrary hierarchies is
`steps_fixed_of_beta_eq_zero`. -/
theorem softMissingBound_iff_of_beta_eq_zero {m : MetricPar} {δ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : m.β = 0) (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ} :
    SoftMissingBound m δ E ↔ ∀ n : ℕ, n * (bitsLost δ / m.ζ) ≤ E n := by
  constructor
  · intro hB
    have hFixed : MissingBound m δ E := by
      intro N N' p hm hN hN' hS hS' hp' hw s
      have hβN : N.par.β = 0 := by rw [hm]; exact hβ
      have hβN' : N'.par.β = 0 := by rw [hw.beta]; exact hβN
      have hstep := hw.stepNear hN hS hS' hp' le_rfl h0 h1
      have hp'' : N'.Laws p := hstep.laws.2 hp'
      have hc : N.Consistent p := ZeroBeta.consistent_of_laws_unit hN hβN hp'
      have hc' : N'.Consistent p := ZeroBeta.consistent_of_laws_unit hN' hβN' hp''
      exact hB N N' p p hm hN hN' hS hS' hc hc' hw s
    intro n
    exact (missingBound_iff hζ hξ hη hp hω h0 h1).1 hFixed n
  · intro hE N N' p p' hm hN hN' hS hS' hc hc' hw s
    subst m
    have hp' : N.Laws p := consistent_laws hN hc
    have hstep := hw.stepNear hN hS hS' hp' le_rfl h0 h1
    have he : 0 ≤ (bitsLost δ + |1 - N.par.ζ| * 0) / N.par.ζ := by
      rw [mul_zero, add_zero]
      exact div_nonneg (bitsLost_nonneg h0 h1) hζ.le
    have hbound := (steps_fixed_of_beta_eq_zero hstep hN hN' hS hS' hξ hη hβ he le_rfl le_rfl
      hc hc' s).1 ()
    apply hbound.trans
    simpa using hE (N'.base.rank s)

/-- **The exact least misplaced-chance bound for individual power when `β = 0`.** On the corridor
test worlds, a numerical bound works for separate consistent policies exactly when it majorises
`n * bitsLost δ / min ζ 1`. -/
theorem softMisplacedBound_iff_of_beta_eq_zero {m : MetricPar} {δ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : m.β = 0) (h0 : 0 ≤ δ) (h1 : δ < 1) {E : ℕ → ℝ} :
    SoftMisplacedBound m δ E ↔ ∀ n : ℕ, n * (bitsLost δ / min m.ζ 1) ≤ E n := by
  constructor
  · intro hB
    have hFixed : MisplacedBound m δ E := by
      intro N N' p hm hN hN' hS hS' hp' hw s
      have hβN : N.par.β = 0 := by rw [hm]; exact hβ
      have hβN' : N'.par.β = 0 := by rw [hw.beta]; exact hβN
      have hηN : 0 < N.par.η := by rw [hm]; exact hη
      have hstep := hw.stepNear hN hS hS' hηN hp' h0 h1
      have hp'' : N'.Laws p := hstep.laws.2 hp'
      have hc : N.Consistent p := ZeroBeta.consistent_of_laws_unit hN hβN hp'
      have hc' : N'.Consistent p := ZeroBeta.consistent_of_laws_unit hN' hβN' hp''
      exact hB N N' p p hm hN hN' hS hS' hc hc' hw s
    intro n
    exact (misplacedBound_iff hζ hξ hη hp hω h0 h1).1 hFixed n
  · intro hE N N' p p' hm hN hN' hS hS' hc hc' hw s
    subst m
    have hp' : N.Laws p := consistent_laws hN hc
    have hstep := hw.stepNear hN hS hS' hη hp' h0 h1
    have heV : 0 ≤ bitsLost δ / min N.par.ζ 1 :=
      div_nonneg (bitsLost_nonneg h0 h1) (lt_min hζ one_pos).le
    have heL : 0 ≤ bitsLost δ / N.par.η := div_nonneg (bitsLost_nonneg h0 h1) hη.le
    have hbound := (steps_fixed_of_beta_eq_zero hstep hN hN' hS hS' hξ hη hβ heV heL le_rfl
      hc hc' s).1 ()
    apply hbound.trans
    simpa using hE (N'.base.rank s)

/-- At zero softness the generic rule bound has no exponential amplification. -/
theorem ruleBound_of_beta_eq_zero {m : MetricPar} (hβ : m.β = 0) (εV εL ε₀ : ℝ) (n : ℕ) :
    ruleBound m εV εL ε₀ n = ε₀ + n * (εV + εL) := by
  simp [ruleBound, pace, hβ]

/-- A positive missing or misplaced share costs a positive number of bits. -/
theorem bitsLost_pos_of_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 0 < bitsLost δ := by
  rw [bitsLost, neg_pos]
  exact Real.logb_neg one_lt_two (by linarith) (by linarith)

/-- The fixed linear missing-waypoint bound is valid for separate consistent policies when
`β = 0`. -/
theorem softMissingBound_fixed_of_beta_eq_zero {m : MetricPar} {δ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : m.β = 0) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    SoftMissingBound m δ (fun n : ℕ => n * (bitsLost δ / m.ζ)) :=
  (softMissingBound_iff_of_beta_eq_zero hζ hξ hη hp hω hβ h0 h1).2 fun _ => le_rfl

/-- The fixed linear misplaced-chance bound for individual power is valid for separate consistent
policies when `β = 0`. -/
theorem softMisplacedBound_fixed_of_beta_eq_zero {m : MetricPar} {δ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : m.β = 0) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    SoftMisplacedBound m δ (fun n : ℕ => n * (bitsLost δ / min m.ζ 1)) :=
  (softMisplacedBound_iff_of_beta_eq_zero hζ hξ hη hp hω hβ h0 h1).2 fun _ => le_rfl

/-- For misplaced chance, the generic soft-rule bound is strictly improvable for individual power
when `β = 0`, `δ > 0` and at least one move remains: it unnecessarily adds the long-term one-step
error `bitsLost δ / η` to the count error. -/
theorem misplaced_ruleBound_improvable_of_beta_eq_zero {m : MetricPar} {δ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀) (hω : 0 < m.ωr)
    (hβ : m.β = 0) (h0 : 0 < δ) (h1 : δ < 1) :
    SoftMisplacedBound m δ (fun n : ℕ => n * (bitsLost δ / min m.ζ 1)) ∧
      ∀ n : ℕ, 0 < n → n * (bitsLost δ / min m.ζ 1) <
        ruleBound m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) 0 n := by
  refine ⟨softMisplacedBound_fixed_of_beta_eq_zero hζ hξ hη hp hω hβ h0.le h1, ?_⟩
  intro n hn
  rw [ruleBound_of_beta_eq_zero hβ]
  have hb : 0 < bitsLost δ := bitsLost_pos_of_pos h0 h1
  have heL : 0 < bitsLost δ / m.η := div_pos hb hη
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [zero_add]
  nlinarith [mul_pos hn' heL]

end SafeAgents.Rough.ZeroBetaMissing
