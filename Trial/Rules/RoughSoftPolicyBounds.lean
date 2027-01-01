import Trial.Rules.RoughTightRecurrence
import Trial.Rules.RoughMissingSoft
import Trial.Rules.RoughZeroBetaMissing
import Trial.Rules.RoughSoftMissingZeroBeta

/-!
# Additive policy-error bounds from the refined soft-rule recurrences

The hierarchy theorems bound policy ratios by `Upto`.  For probabilities this has a
sharp additive consequence: an `E`-bit ratio error implies absolute error at most
`1 - 2^(-E)`.  The bound is attained by the probabilities `1` and `2^(-E)`.
-/

namespace SafeAgents.Rough.SoftPolicy

open Hierarchy Constrained Finset
open SafeAgents.Rough.TightRecurrence
open SafeAgents.Rough.MissingSoft

/-- A ratio error of `E` bits between two numbers bounded above by one gives the
additive error `1 - 2^(-E)`.  Only the upper bounds are needed. -/
theorem abs_sub_le_one_sub_two_rpow_neg_of_upto {E x y : ℝ} (hE : 0 ≤ E)
    (hx : x ≤ 1) (hy : y ≤ 1) (h : Upto E x y) :
    |x - y| ≤ 1 - (2 : ℝ) ^ (-E) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  let r : ℝ := (2 : ℝ) ^ E
  let s : ℝ := (2 : ℝ) ^ (-E)
  have hr : 0 < r := Real.rpow_pos_of_pos htwo E
  have hs : 0 ≤ s := (Real.rpow_pos_of_pos htwo (-E)).le
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr hE)
  have hrs : s * r = 1 := by
    dsimp [s, r]
    rw [← Real.rpow_add htwo]
    simp
  have hxy : s * x ≤ y := by
    calc
      s * x ≤ s * (r * y) := mul_le_mul_of_nonneg_left h.1 hs
      _ = (s * r) * y := by ring
      _ = y := by rw [hrs, one_mul]
  have hyx : s * y ≤ x := by
    calc
      s * y ≤ s * (r * x) := mul_le_mul_of_nonneg_left h.2 hs
      _ = (s * r) * x := by ring
      _ = x := by rw [hrs, one_mul]
  have hxy' : x - y ≤ 1 - s := by
    have hm := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hs1)
    dsimp [s] at hxy ⊢
    nlinarith
  have hyx' : y - x ≤ 1 - s := by
    have hm := mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hs1)
    dsimp [s] at hyx ⊢
    nlinarith
  exact abs_le.mpr ⟨by dsimp [s] at hyx' ⊢; linarith, by dsimp [s] at hxy' ⊢; linarith⟩

/-- The additive bound is sharp for every nonnegative bit error. -/
theorem upto_additive_bound_sharp {E : ℝ} (hE : 0 ≤ E) :
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ Upto E x y ∧
      |x - y| = 1 - (2 : ℝ) ^ (-E) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  let r : ℝ := (2 : ℝ) ^ E
  let s : ℝ := (2 : ℝ) ^ (-E)
  have hr1 : 1 ≤ r := Real.one_le_rpow one_le_two hE
  have hs0 : 0 ≤ s := (Real.rpow_pos_of_pos htwo (-E)).le
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr hE)
  have hrs : s * r = 1 := by
    dsimp [s, r]
    rw [← Real.rpow_add htwo]
    simp
  refine ⟨1, s, zero_le_one, le_rfl, hs0, hs1, ?_, ?_⟩
  · have he : (1 : ℝ) = (2 : ℝ) ^ E * s := by
      calc
        (1 : ℝ) = s * r := hrs.symm
        _ = r * s := mul_comm _ _
        _ = (2 : ℝ) ^ E * s := by rfl
    constructor
    · exact he.le
    · simpa [r] using hs1.trans hr1
  · rw [abs_of_nonneg (sub_nonneg.mpr hs1)]

/-- Additive error of one action probability, from a ratio error and the fact that
both policies are laws on the same menu. -/
theorem policy_abs_le_of_upto {Ar : Type} {l : List Ar} {p p' : Ar → ℝ} {a : Ar} {E : ℝ}
    (hE : 0 ≤ E) (hp : p ∈ lawsOn l) (hp' : p' ∈ lawsOn l) (h : Upto E (p a) (p' a)) :
    |p a - p' a| ≤ 1 - (2 : ℝ) ^ (-E) :=
  abs_sub_le_one_sub_two_rpow_neg_of_upto hE (lawsOn_le_one hp a) (lawsOn_le_one hp' a) h

/-- Additive policy-error bound from the refined `powerRec` recurrence. -/
theorem steps_rule_rec_policy_abs {H A Ar ι : Type} {St : ι → Type}
    {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ} {εV εL ε₀ : ℝ}
    [Fintype H] [Nonempty H] (h : StepNear N N' p εV εL ε₀)
    (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p')
    (s : Sit ι St) : N.Moves s → ∀ a ∈ N.base.menuAt s,
      |p s a - p' s a| ≤
        1 - (2 : ℝ) ^ (-powerRec N.par εV εL ε₀ (N'.base.rank s)) := by
  have hp := consistent_laws hN hc
  have hp' := consistent_laws hN' hc'
  have hrec := (steps_rule_rec h hN hN' hS hS' hξ hη hβ h1 h2 h0 hc hc' s).2.2.2
  have hE : 0 ≤ powerRec N.par εV εL ε₀ (N'.base.rank s) :=
    powerRec_nonneg N.par hη hβ h1 h2 h0 _
  intro hM a ha
  have hp'' : p' s ∈ lawsOn (N.base.menuAt s).toList := by
    rw [← h.menuAt s]
    exact hp' s ((h.moves s).2 hM)
  exact policy_abs_le_of_upto hE (hp s hM) hp'' (hrec hM a ha)

/-- Additive policy-error bound from the one-sided `wayPower` recurrence. -/
theorem steps_rule_way_policy_abs {H A Ar ι : Type} {St : ι → Type}
    {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ} {ε ε₀ : ℝ}
    [Fintype H] [Nonempty H] (h : StepNear N N' p ε 0 ε₀)
    (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {p' : Sit ι St → Ar → ℝ}
    (hc : N.Consistent p) (hc' : N'.Consistent p') (s : Sit ι St) :
    N.Moves s → ∀ a ∈ N.base.menuAt s,
      |p s a - p' s a| ≤
        1 - (2 : ℝ) ^ (-wayPower N.par ε ε₀ (N'.base.rank s)) := by
  have hp := consistent_laws hN hc
  have hp' := consistent_laws hN' hc'
  have hrec := (steps_rule_way h hN hN' hS hS' hξ hη hβ hε h0 hc hc' s).2.2.2
  have hE : 0 ≤ wayPower N.par ε ε₀ (N'.base.rank s) :=
    (way_nonneg hβ hη hε h0 _).1
  intro hM a ha
  have hp'' : p' s ∈ lawsOn (N.base.menuAt s).toList := by
    rw [← h.menuAt s]
    exact hp' s ((h.moves s).2 hM)
  exact policy_abs_le_of_upto hE (hp s hM) hp'' (hrec hM a ha)

/-- Missing waypoints and volume errors: additive policy error from `wayPower`. -/
theorem otherWays_policy_abs_way {H A Ar ι : Type} {St : ι → Type}
    {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ} {δ d ε₀ : ℝ}
    [Fintype H] [Nonempty H] (h : OtherWays N N' p δ d ε₀)
    (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hd : 0 ≤ d) (he : 0 ≤ ε₀) (h0 : 0 ≤ δ) (h1 : δ < 1)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p')
    (s : Sit ι St) : N.Moves s → ∀ a ∈ N.base.menuAt s,
      |p s a - p' s a| ≤ 1 - (2 : ℝ) ^ (-wayPower N.par
        ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ) ε₀ (N'.base.rank s)) := by
  have hp := consistent_laws hN hc
  have e0 : 0 ≤ (bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ :=
    div_nonneg (add_nonneg (bitsLost_nonneg h0 h1) (mul_nonneg (abs_nonneg _) hd)) hS.zeta.le
  exact steps_rule_way_policy_abs (h.stepNear hN hS hS' hp hd h0 h1)
    hN hN' hS hS' hξ hη hβ e0 he hc hc' s

/-- Missing waypoints alone (`d = 0`): additive policy error from `wayPower`. -/
theorem otherWays_missing_policy_abs_way {H A Ar ι : Type} {St : ι → Type}
    {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ} {δ ε₀ : ℝ}
    [Fintype H] [Nonempty H] (h : OtherWays N N' p δ 0 ε₀)
    (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (he : 0 ≤ ε₀) (h0 : 0 ≤ δ) (h1 : δ < 1)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p')
    (s : Sit ι St) : N.Moves s → ∀ a ∈ N.base.menuAt s,
      |p s a - p' s a| ≤ 1 - (2 : ℝ) ^ (-wayPower N.par
        (bitsLost δ / N.par.ζ) ε₀ (N'.base.rank s)) := by
  simpa using otherWays_policy_abs_way h hN hN' hS hS' hξ hη hβ
    le_rfl he h0 h1 hc hc' s

/-- Misplaced chance alone: additive policy error from `powerRec`. -/
theorem otherChances_policy_abs_rec {H A Ar ι : Type} {St : ι → Type}
    {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ} {δ ε₀ : ℝ}
    [Fintype H] [Nonempty H] (h : OtherChances N N' p δ ε₀)
    (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (he : 0 ≤ ε₀) (h0 : 0 ≤ δ) (h1 : δ < 1)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p')
    (s : Sit ι St) : N.Moves s → ∀ a ∈ N.base.menuAt s,
      |p s a - p' s a| ≤ 1 - (2 : ℝ) ^ (-powerRec N.par
        (bitsLost δ / min N.par.ζ 1) (bitsLost δ / N.par.η) ε₀ (N'.base.rank s)) := by
  have hp := consistent_laws hN hc
  have eV : 0 ≤ bitsLost δ / min N.par.ζ 1 :=
    div_nonneg (bitsLost_nonneg h0 h1) (lt_min hS.zeta one_pos).le
  have eL : 0 ≤ bitsLost δ / N.par.η := div_nonneg (bitsLost_nonneg h0 h1) hη.le
  exact steps_rule_rec_policy_abs (h.stepNear hN hS hS' hη hp h0 h1)
    hN hN' hS hS' hξ hη hβ eV eL he hc hc' s

/-- At zero softness the refined power recurrence is exactly the fixed-policy linear bound. -/
theorem powerRec_of_beta_eq_zero {m : MetricPar} (hβ : m.β = 0)
    (εV εL ε₀ : ℝ) (n : ℕ) :
    powerRec m εV εL ε₀ n = ε₀ + n * εV := by
  induction n with
  | zero => simp [powerRec]
  | succ n ih =>
      rw [powerRec]
      have hh : ruleHalf m εV εL ε₀ (n + 1) = 0 := by simp [ruleHalf, hβ]
      rw [hh, ih]
      push_cast
      ring

/-- At zero softness the one-sided power recurrence is also exactly linear. -/
theorem wayPower_of_beta_eq_zero {m : MetricPar} (hβ : m.β = 0)
    (ε ε₀ : ℝ) (n : ℕ) : wayPower m ε ε₀ n = ε₀ + n * ε := by
  induction n with
  | zero => simpa using wayPower_zero m ε ε₀
  | succ n ih =>
      rw [wayPower_succ]
      have hh : wayHalf m ε ε₀ (n + 1) = 0 := by simp [wayHalf, hβ]
      rw [hh, ih]
      push_cast
      ring

/-- The additive probability bound is strictly increasing in the bit-error bound. -/
theorem additive_policy_bound_strictMono {E F : ℝ} (h : E < F) :
    1 - (2 : ℝ) ^ (-E) < 1 - (2 : ℝ) ^ (-F) := by
  have hh := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg h)
  linarith

/-- On the additive policy scale, the refined missing-waypoint bound is strictly
better than the generic `ruleBound` after one move. -/
theorem missing_policy_additive_one_lt_ruleBound {m : MetricPar} {δ d ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hβ : 0 < m.β) (hd : 0 ≤ d)
    (hδ : 0 < δ) (h1 : δ < 1) (h0 : 0 ≤ ε₀) :
    1 - (2 : ℝ) ^ (-powerRec m ((bitsLost δ + |1 - m.ζ| * d) / m.ζ) 0 ε₀ 1) <
      1 - (2 : ℝ) ^ (-ruleBound m ((bitsLost δ + |1 - m.ζ| * d) / m.ζ) 0 ε₀ 1) :=
  additive_policy_bound_strictMono (missing_power_one_lt_ruleBound m hζ hβ hd hδ h1 h0)

/-- On the additive policy scale, the refined misplaced-chance bound is strictly
better than the generic `ruleBound` after one move. -/
theorem misplaced_policy_additive_one_lt_ruleBound {m : MetricPar} {δ ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hδ : 0 < δ) (h1 : δ < 1) (h0 : 0 ≤ ε₀) :
    1 - (2 : ℝ) ^ (-powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) ε₀ 1) <
      1 - (2 : ℝ) ^ (-ruleBound m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) ε₀ 1) :=
  additive_policy_bound_strictMono (misplaced_power_one_lt_ruleBound m hζ hη hβ hδ h1 h0)

end SafeAgents.Rough.SoftPolicy
