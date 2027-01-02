import Trial.Power.Axioms.RoughSoftWaitRecurrence
import Mathlib

/-!
# The long-stay obstruction for the repeated soft rule

This module extends `RoughSoftWaitRecurrence` to the iterated limit in which
first the number of independent bits and then the number of stays grows.
The development is split into scalar recurrence lemmas, the bit-free baseline,
and the bit-indexed backward induction.
-/

namespace SafeAgents.TwoRates.RoughSoftWaitObstruction

open Filter Topology
open SafeAgents.TwoRates.RoughSoftWaitRecurrence

/-- A scalar recurrence with a convergent input and contraction factor below
one converges to the corresponding fixed point. -/
theorem tendsto_linear_recurrence (x u : ℕ → ℝ) (g l : ℝ)
    (hg0 : 0 ≤ g) (hg1 : g < 1)
    (hrec : ∀ n, x (n + 1) = g * x n + u n)
    (hu : Tendsto u atTop (𝓝 l)) :
    Tendsto x atTop (𝓝 (l / (1 - g))) := by
  let L := l / (1 - g)
  have hg : 0 < 1 - g := sub_pos.mpr hg1
  have hL : g * L + l = L := by
    dsimp [L]
    field_simp [hg.ne']
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε * (1 - g) / 2 := by positivity
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hu _ hδ
  have hstep : ∀ n ≥ K, dist (x (n + 1)) L ≤ g * dist (x n) L + ε * (1 - g) / 2 := by
    intro n hn
    have herr : x (n + 1) - L = g * (x n - L) + (u n - l) := by
      rw [hrec]
      linarith
    rw [Real.dist_eq, herr]
    calc
      |g * (x n - L) + (u n - l)| ≤ |g * (x n - L)| + |u n - l| := abs_add_le _ _
      _ = g * |x n - L| + |u n - l| := by rw [abs_mul, abs_of_nonneg hg0]
      _ ≤ g * |x n - L| + ε * (1 - g) / 2 := by
        apply add_le_add le_rfl
        simpa only [Real.dist_eq] using (hK n hn).le
      _ = g * dist (x n) L + ε * (1 - g) / 2 := by rw [Real.dist_eq]
  have hbound : ∀ j : ℕ, dist (x (K + j)) L ≤ g ^ j * dist (x K) L + ε / 2 := by
    intro j
    induction j with
    | zero => simp; positivity
    | succ j ih =>
        have hKj : K ≤ K + j := by omega
        have hs := hstep (K + j) hKj
        rw [show K + (j + 1) = (K + j) + 1 by omega]
        calc
          dist (x (K + j + 1)) L ≤ g * dist (x (K + j)) L + ε * (1 - g) / 2 := hs
          _ ≤ g * (g ^ j * dist (x K) L + ε / 2) + ε * (1 - g) / 2 := by gcongr
          _ = g ^ (j + 1) * dist (x K) L + ε / 2 := by ring
  have hgeom : Tendsto (fun j : ℕ => g ^ j * dist (x K) L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hg0 hg1).mul_const (dist (x K) L)
  obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.1 hgeom _ (half_pos hε)
  refine ⟨K + J, ?_⟩
  intro n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show K ≤ n by omega)
  have hJj : J ≤ j := by omega
  have hlt := hJ j hJj
  have hb := hbound j
  rw [Real.dist_eq] at hlt
  have hzero : |g ^ j * dist (x K) L - 0| < ε / 2 := by simpa using hlt
  rw [sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hg0 _) dist_nonneg)] at hzero
  have hb' : dist (x (K + j)) L < ε := by linarith
  exact hb'

/-- If holding probabilities tend to one, the first-step wait recurrence has
no finite bound.  The proof only uses boundedness to make the increments
eventually at least `1/2`. -/
theorem unbounded_wait_of_hold_tendsto_one (E h : ℕ → ℝ)
    (hrec : ∀ n, E (n + 1) = h n * (1 + E n))
    (hE : ∀ n, 0 ≤ E n) (hh1 : ∀ n, h n ≤ 1)
    (htend : Tendsto h atTop (𝓝 1)) :
    ∀ B : ℝ, ∃ n : ℕ, B < E n := by
  intro B
  by_contra! hB
  have hB0 : 0 ≤ B := (hE 0).trans (hB 0)
  let δ := 1 / (2 * (B + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hev : ∀ᶠ n in atTop, 1 - δ < h n :=
    (tendsto_order.1 htend).1 _ (sub_lt_self _ hδ)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  have hincrement : ∀ n ≥ K, (1 : ℝ) / 2 ≤ E (n + 1) - E n := by
    intro n hn
    have hh := (hK n hn).le
    have hd0 : 0 ≤ 1 - h n := sub_nonneg.mpr (hh1 n)
    have hdδ : 1 - h n ≤ δ := by linarith
    have hprod : (1 - h n) * E n ≤ δ * B := by
      calc
        (1 - h n) * E n ≤ (1 - h n) * B := mul_le_mul_of_nonneg_left (hB n) hd0
        _ ≤ δ * B := mul_le_mul_of_nonneg_right hdδ hB0
    rw [hrec]
    have hδB : δ * (B + 1) = 1 / 2 := by
      dsimp [δ]
      have hpos : B + 1 ≠ 0 := by positivity
      field_simp [hpos]
    linarith
  have hgrow : ∀ j : ℕ, (j : ℝ) / 2 ≤ E (K + j) := by
    intro j
    induction j with
    | zero => simp [hE]
    | succ j ih =>
        have hi := hincrement (K + j) (by omega)
        rw [show K + (j + 1) = (K + j) + 1 by omega]
        push_cast
        linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (2 * B)
  have hg := hgrow j
  have : B < E (K + j) := by linarith
  exact (not_lt_of_ge (hB (K + j))) this

/-- The bit-free count after `n` backward steps. -/
noncomputable def baseW (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + a * baseW a n

/-- The bit-free loss after `n` backward steps. -/
noncomputable def baseM (a g θ : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => (baseW a (n + 1)) ^ (-θ) + g * baseM a g θ n

@[simp] theorem baseW_zero (a : ℝ) : baseW a 0 = 1 := rfl
@[simp] theorem baseW_succ (a : ℝ) (n : ℕ) :
    baseW a (n + 1) = 1 + a * baseW a n := rfl
@[simp] theorem baseM_zero (a g θ : ℝ) : baseM a g θ 0 = 1 := rfl
@[simp] theorem baseM_succ (a g θ : ℝ) (n : ℕ) :
    baseM a g θ (n + 1) = (baseW a (n + 1)) ^ (-θ) + g * baseM a g θ n := rfl

theorem baseW_pos {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < baseW a n := by
  induction n with
  | zero => norm_num
  | succ n ih => exact add_pos zero_lt_one (mul_pos ha ih)

theorem one_le_baseW {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 1 ≤ baseW a n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [baseW_succ]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr ih)]

theorem baseM_pos {a g θ : ℝ} (ha : 0 < a) (hg : 0 < g) (n : ℕ) :
    0 < baseM a g θ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      exact add_pos (Real.rpow_pos_of_pos (baseW_pos ha _) _)
        (mul_pos hg ih)

/-- The baseline count converges to `1 / (1-a)`. -/
theorem tendsto_baseW {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    Tendsto (baseW a) atTop (𝓝 (1 / (1 - a))) := by
  have hrec : ∀ n, baseW a (n + 1) = a * baseW a n + (fun _ : ℕ => (1 : ℝ)) n := by
    intro n
    simp only [baseW_succ]
    ring
  simpa using tendsto_linear_recurrence (baseW a) (fun _ : ℕ => (1 : ℝ)) a 1
    ha.le ha1 hrec tendsto_const_nhds

/-- The baseline loss converges, and consequently successive loss ratios tend
to one.  This is the baseline input needed by the long-stay scalar limit. -/
theorem tendsto_baseM_ratio {a g θ : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < g) (hg1 : g < 1) :
    Tendsto (fun n => baseM a g θ n / baseM a g θ (n + 1)) atTop (𝓝 1) := by
  have hden : 0 < 1 - a := sub_pos.mpr ha1
  have hWlim : 0 < 1 / (1 - a) := div_pos zero_lt_one hden
  have hW := tendsto_baseW ha ha1
  have hWshift : Tendsto (fun n => baseW a (n + 1)) atTop (𝓝 (1 / (1 - a))) :=
    (tendsto_add_atTop_iff_nat 1).2 hW
  have hu : Tendsto (fun n => (baseW a (n + 1)) ^ (-θ)) atTop
      (𝓝 ((1 / (1 - a)) ^ (-θ))) :=
    hWshift.rpow_const (Or.inl hWlim.ne')
  have hrec : ∀ n, baseM a g θ (n + 1) =
      g * baseM a g θ n + (baseW a (n + 1)) ^ (-θ) := by
    intro n
    rw [baseM_succ]
    ring
  have hM := tendsto_linear_recurrence (baseM a g θ)
    (fun n => (baseW a (n + 1)) ^ (-θ)) g ((1 / (1 - a)) ^ (-θ))
    hg.le hg1 hrec hu
  let L := (1 / (1 - a)) ^ (-θ) / (1 - g)
  have hL : 0 < L := by
    dsimp [L]
    exact div_pos (Real.rpow_pos_of_pos hWlim _) (sub_pos.mpr hg1)
  have hMshift : Tendsto (fun n => baseM a g θ (n + 1)) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).2 hM
  have hdiv := hM.div hMshift hL.ne'
  have hdiv' : Tendsto (fun n => baseM a g θ n / baseM a g θ (n + 1)) atTop
      (𝓝 (L / L)) := hdiv
  rwa [div_self hL.ne'] at hdiv'

/-- The factor relating one mean loss to the preceding release loss. -/
noncomputable def phi (s R : ℝ) : ℝ := (R + R ^ s) / (1 + R ^ s)

theorem phi_pos {s R : ℝ} (hR : 0 < R) : 0 < phi s R := by
  unfold phi
  exact div_pos (add_pos hR (Real.rpow_pos_of_pos hR _))
    (by positivity)

/-- A positive scalar recurrence contracts to zero when its input ratio tends
to one and the nonlinear factor has a uniform contraction margin. -/
theorem tendsto_zero_of_contracting_recurrence (R q : ℕ → ℝ) (g s ρ : ℝ)
    (hR : ∀ n, 0 < R n) (hq0 : ∀ n, 0 ≤ q n)
    (hq : Tendsto q atTop (𝓝 1))
    (hrec : ∀ n, R (n + 1) = g * q n * phi s (R n))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcontract : ∀ {X : ℝ}, 0 < X → g * phi s X ≤ ρ * X) :
    Tendsto R atTop (𝓝 0) := by
  let r := (1 + ρ) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hρr : ρ < r := by dsimp [r]; linarith
  have hQ : 1 < r / ρ := (lt_div_iff₀ hρ0).2 (by linarith)
  have hev : ∀ᶠ n in atTop, q n < r / ρ := (tendsto_order.1 hq).2 _ hQ
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  have hstep : ∀ n ≥ K, R (n + 1) ≤ r * R n := by
    intro n hn
    have hc := hcontract (hR n)
    have hmul := mul_le_mul_of_nonneg_left hc (hq0 n)
    have hqle := (hK n hn).le
    rw [hrec]
    calc
      g * q n * phi s (R n) = q n * (g * phi s (R n)) := by ring
      _ ≤ q n * (ρ * R n) := hmul
      _ ≤ (r / ρ) * (ρ * R n) := by
        apply mul_le_mul_of_nonneg_right hqle
        exact mul_nonneg hρ0.le (hR n).le
      _ = r * R n := by field_simp [hρ0.ne']
  have hbound : ∀ j : ℕ, R (K + j) ≤ r ^ j * R K := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hs := hstep (K + j) (by omega)
        rw [show K + (j + 1) = (K + j) + 1 by omega]
        calc
          R (K + j + 1) ≤ r * R (K + j) := hs
          _ ≤ r * (r ^ j * R K) := by gcongr
          _ = r ^ (j + 1) * R K := by ring
  have hgeom : Tendsto (fun j : ℕ => r ^ j * R K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const (R K)
  have hshift : Tendsto (fun j => R (K + j)) atTop (𝓝 0) :=
    squeeze_zero (fun j => (hR _).le) hbound hgeom
  have hshift' : Tendsto (fun j => R (j + K)) atTop (𝓝 0) := by
    simpa [Nat.add_comm] using hshift
  exact (tendsto_add_atTop_iff_nat K).1 hshift'

/-- Release probability as a function of a loss ratio. -/
noncomputable def softRelease (s R : ℝ) : ℝ := R ^ s / (1 + R ^ s)

/-- Holding probability as a function of a loss ratio. -/
noncomputable def softHold (s R : ℝ) : ℝ := 1 / (1 + R ^ s)

/-- The loss ratio after the bit multiplier has gone to infinity. -/
noncomputable def limitR (a g θ s : ℝ) : ℕ → ℝ
  | 0 => ((1 + a) ^ (-θ) + g) / g
  | n + 1 => g * (baseM a g θ n / baseM a g θ (n + 1)) * phi s (limitR a g θ s n)

/-- The mean loss in the same iterated limit. -/
noncomputable def limitL (a g θ s : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => g * baseM a g θ n * phi s (limitR a g θ s n)

/-- The finite-horizon mean wait in the same iterated limit. -/
noncomputable def limitE (a g θ s : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => softHold s (limitR a g θ s n) * (1 + limitE a g θ s n)

@[simp] theorem limitR_zero (a g θ s : ℝ) :
    limitR a g θ s 0 = ((1 + a) ^ (-θ) + g) / g := rfl
@[simp] theorem limitR_succ (a g θ s : ℝ) (n : ℕ) :
    limitR a g θ s (n + 1) = g * (baseM a g θ n / baseM a g θ (n + 1)) *
      phi s (limitR a g θ s n) := rfl
@[simp] theorem limitL_zero (a g θ s : ℝ) : limitL a g θ s 0 = 1 := rfl
@[simp] theorem limitL_succ (a g θ s : ℝ) (n : ℕ) :
    limitL a g θ s (n + 1) = g * baseM a g θ n * phi s (limitR a g θ s n) := rfl
@[simp] theorem limitE_zero (a g θ s : ℝ) : limitE a g θ s 0 = 0 := rfl
@[simp] theorem limitE_succ (a g θ s : ℝ) (n : ℕ) :
    limitE a g θ s (n + 1) = softHold s (limitR a g θ s n) *
      (1 + limitE a g θ s n) := rfl

theorem limitR_pos {a g θ s : ℝ} (ha : 0 < a) (hg : 0 < g) (n : ℕ) :
    0 < limitR a g θ s n := by
  induction n with
  | zero =>
      rw [limitR_zero]
      exact div_pos (add_pos (Real.rpow_pos_of_pos (by linarith) _) hg) hg
  | succ n ih =>
      rw [limitR_succ]
      exact mul_pos
        (mul_pos hg (div_pos (baseM_pos ha hg n) (baseM_pos ha hg (n + 1))))
        (phi_pos ih)

theorem limitL_pos {a g θ s : ℝ} (ha : 0 < a) (hg : 0 < g) (n : ℕ) :
    0 < limitL a g θ s n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [limitL_succ]
      exact mul_pos (mul_pos hg (baseM_pos ha hg n))
        (phi_pos (limitR_pos ha hg n))

theorem softHold_pos {s R : ℝ} (hR : 0 < R) : 0 < softHold s R := by
  unfold softHold
  positivity

theorem softHold_le_one {s R : ℝ} (hR : 0 < R) : softHold s R ≤ 1 := by
  unfold softHold
  rw [div_le_one (by positivity)]
  have := Real.rpow_pos_of_pos hR s
  linarith

theorem limitE_nonneg {a g θ s : ℝ} (ha : 0 < a) (hg : 0 < g) (n : ℕ) :
    0 ≤ limitE a g θ s n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [limitE_succ]
      exact mul_nonneg (softHold_pos (limitR_pos ha hg n)).le (by linarith)

/-- Under the uniform long-stay contraction, the limiting loss ratios tend to
zero geometrically. -/
theorem tendsto_limitR_of_uniform_long {a g θ s ρ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcontract : ∀ {X : ℝ}, 0 < X → g * phi s X ≤ ρ * X) :
    Tendsto (limitR a g θ s) atTop (𝓝 0) := by
  apply tendsto_zero_of_contracting_recurrence (limitR a g θ s)
    (fun n => baseM a g θ n / baseM a g θ (n + 1)) g s ρ
  · exact limitR_pos ha hg
  · intro n
    exact (div_pos (baseM_pos ha hg n) (baseM_pos ha hg (n + 1))).le
  · exact tendsto_baseM_ratio ha ha1 hg hg1
  · intro n
    rw [limitR_succ]
  · exact hρ0
  · exact hρ1
  · exact hcontract

/-- The limiting holding probabilities tend to one when `s > 0` and `R* → 0`. -/
theorem tendsto_softHold_limitR {a g θ s : ℝ} (hs : 0 < s)
    (hR : Tendsto (limitR a g θ s) atTop (𝓝 0)) :
    Tendsto (fun n => softHold s (limitR a g θ s n)) atTop (𝓝 1) := by
  have hpow : Tendsto (fun n => (limitR a g θ s n) ^ s) atTop (𝓝 0) := by
    simpa [hs.ne'] using hR.rpow_const (Or.inr hs.le)
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hden : Tendsto (fun n => 1 + (limitR a g θ s n) ^ s) atTop (𝓝 (1 + 0)) :=
    hone.add hpow
  have hdiv := hone.div hden (by norm_num : (1 + 0 : ℝ) ≠ 0)
  rw [Pi.div_def] at hdiv
  have hdiv' : Tendsto (fun n => (1 : ℝ) / (1 + (limitR a g θ s n) ^ s)) atTop (𝓝 1) := by
    simpa only [add_zero, div_one] using hdiv
  simpa only [softHold] using hdiv'

/-- The limiting mean waits are unbounded.  This is the scalar half of the
obstruction to a bound uniform in both bits and finite horizons. -/
theorem unbounded_limitE_of_uniform_long {a g θ s ρ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hs : 0 < s) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcontract : ∀ {X : ℝ}, 0 < X → g * phi s X ≤ ρ * X) :
    ∀ B : ℝ, ∃ n : ℕ, B < limitE a g θ s n := by
  apply unbounded_wait_of_hold_tendsto_one (limitE a g θ s)
    (fun n => softHold s (limitR a g θ s n))
  · intro n
    rw [limitE_succ]
  · exact limitE_nonneg ha hg
  · intro n
    exact softHold_le_one (limitR_pos ha hg n)
  · exact tendsto_softHold_limitR hs (tendsto_limitR_of_uniform_long
      ha ha1 hg hg1 hρ0 hρ1 hcontract)

/-- Parameters with a natural number `b` of independent bits, so `X = 2^b`
is an ordinary natural power. -/
noncomputable def natParams (a g θ ζ s : ℝ) (b : ℕ) : Params where
  a := a
  g := g
  θ := θ
  ζ := ζ
  s := s
  X := (2 : ℝ) ^ b

theorem natParams_valid {a g θ ζ s : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hg : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 0 < s)
    (b : ℕ) : (natParams a g θ ζ s b).Valid := by
  refine ⟨ha, ha1, hg, hg1, hθ, hζ, hs, ?_⟩
  change 0 < (2 : ℝ) ^ b
  positivity

/-- The first two state fields are exactly the bit-free baseline. -/
theorem state_baseW (a g θ ζ s : ℝ) (b k : ℕ) :
    (state (natParams a g θ ζ s b) k).W = baseW a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [state_succ, step_W, ih, baseW_succ]
      rfl

theorem state_baseM (a g θ ζ s : ℝ) (b k : ℕ) :
    (state (natParams a g θ ζ s b) k).M = baseM a g θ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [state_succ, step_M, state_baseW, ih]
      change (1 + a * baseW a k) ^ (-θ) + g * baseM a g θ k = baseM a g θ (k + 1)
      rw [← baseW_succ, baseM_succ]

/-- For each fixed horizon, the release count tends to infinity with the bits. -/
theorem tendsto_releaseCount {a g θ ζ s : ℝ} (ha : 0 < a) (k : ℕ) :
    Tendsto (fun b : ℕ => releaseCount (natParams a g θ ζ s b)
      (state (natParams a g θ ζ s b) k)) atTop atTop := by
  have hcoef : 0 < a * baseW a k := mul_pos ha (baseW_pos ha k)
  have hpow : Tendsto (fun b : ℕ => (2 : ℝ) ^ b) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hprod := hpow.atTop_mul_const hcoef
  have hadd := tendsto_atTop_add_const_left atTop 1 hprod
  apply hadd.congr'
  filter_upwards [] with b
  simp only [releaseCount, state_baseW]
  change 1 + (2 : ℝ) ^ b * (a * baseW a k) = 1 + a * (2 : ℝ) ^ b * baseW a k
  ring

/-- For each fixed horizon, the release loss tends to `g * Mₙ`; in particular
the negative-power term vanishes. -/
theorem tendsto_releaseLoss {a g θ ζ s : ℝ} (ha : 0 < a) (hθ : 0 < θ) (k : ℕ) :
    Tendsto (fun b : ℕ => releaseLoss (natParams a g θ ζ s b)
      (state (natParams a g θ ζ s b) k)) atTop (𝓝 (g * baseM a g θ k)) := by
  have hc := tendsto_releaseCount (a := a) (g := g) (θ := θ) (ζ := ζ) (s := s) ha k
  have hpow := (tendsto_rpow_neg_atTop hθ).comp hc
  have hone : Tendsto (fun _ : ℕ => g * baseM a g θ k) atTop
      (𝓝 (g * baseM a g θ k)) := tendsto_const_nhds
  have hadd := hpow.add hone
  simp only [Function.comp_apply, zero_add] at hadd
  apply hadd.congr'
  filter_upwards [] with b
  simp only [releaseLoss, state_baseM]
  rfl

@[simp] theorem releaseProb_eq_softRelease (P : Params) (σ : State) :
    releaseProb P σ = softRelease P.s (lossRatio P σ) := rfl

@[simp] theorem holdProb_eq_softHold (P : Params) (σ : State) :
    holdProb P σ = softHold P.s (lossRatio P σ) := rfl

/-- The exact mean-loss identity behind the scalar factor `phi`. -/
theorem step_L_eq_releaseLoss_mul_phi {P : Params} (hP : P.Valid) {σ : State}
    (hσ : σ.Invariant P) :
    (step P σ).L = releaseLoss P σ * phi P.s (lossRatio P σ) := by
  have hA := releaseLoss_pos hP hσ
  have hR := lossRatio_pos hP hσ
  have hBeq : holdLoss P σ = lossRatio P σ * releaseLoss P σ := by
    dsimp [lossRatio]
    field_simp [hA.ne']
  rw [step_L, releaseProb, holdProb, lossWeight, hBeq]
  unfold phi
  have hd := probDenominator_pos hP hσ
  field_simp [hd.ne']
  ring

theorem softRelease_pos {s R : ℝ} (hR : 0 < R) : 0 < softRelease s R := by
  unfold softRelease
  exact div_pos (Real.rpow_pos_of_pos hR _) (by positivity)

/-- Continuity of the soft release probability at a positive ratio. -/
theorem tendsto_softRelease {x : ℕ → ℝ} {s l : ℝ} (hl : 0 < l)
    (h : Tendsto x atTop (𝓝 l)) :
    Tendsto (fun n => softRelease s (x n)) atTop (𝓝 (softRelease s l)) := by
  have hpow := h.rpow_const (p := s) (Or.inl hl.ne')
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hden := hone.add hpow
  have hne : 1 + l ^ s ≠ 0 := by positivity
  have hdiv := hpow.div hden hne
  rw [Pi.div_def] at hdiv
  exact hdiv

/-- Continuity of the soft holding probability at a positive ratio. -/
theorem tendsto_softHold {x : ℕ → ℝ} {s l : ℝ} (hl : 0 < l)
    (h : Tendsto x atTop (𝓝 l)) :
    Tendsto (fun n => softHold s (x n)) atTop (𝓝 (softHold s l)) := by
  have hpow := h.rpow_const (p := s) (Or.inl hl.ne')
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hden := hone.add hpow
  have hne : 1 + l ^ s ≠ 0 := by positivity
  have hdiv := hone.div hden hne
  rw [Pi.div_def] at hdiv
  exact hdiv

/-- Continuity of `phi` at a positive ratio. -/
theorem tendsto_phi {x : ℕ → ℝ} {s l : ℝ} (hl : 0 < l)
    (h : Tendsto x atTop (𝓝 l)) :
    Tendsto (fun n => phi s (x n)) atTop (𝓝 (phi s l)) := by
  have hpow := h.rpow_const (p := s) (Or.inl hl.ne')
  have hnum := h.add hpow
  have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hden := hone.add hpow
  have hne : 1 + l ^ s ≠ 0 := by positivity
  have hdiv := hnum.div hden hne
  rw [Pi.div_def] at hdiv
  exact hdiv

/-- A positive limiting release probability makes the next anticipated count
tend to infinity, since the immediate-release count already does. -/
theorem tendsto_state_V_succ {a g θ ζ s : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 0 < s) (k : ℕ)
    (hR : Tendsto (fun b : ℕ => lossRatio (natParams a g θ ζ s b)
      (state (natParams a g θ ζ s b) k)) atTop (𝓝 (limitR a g θ s k))) :
    Tendsto (fun b : ℕ => (state (natParams a g θ ζ s b) (k + 1)).V) atTop atTop := by
  have hP : ∀ b : ℕ, (natParams a g θ ζ s b).Valid :=
    fun b => natParams_valid ha ha1 hg hg1 hθ hζ hs b
  have hc := tendsto_releaseCount (a := a) (g := g) (θ := θ) (ζ := ζ) (s := s) ha k
  have hp := tendsto_softRelease (s := s) (limitR_pos ha hg k) hR
  have hppow := hp.rpow_const (p := ζ) (Or.inl (softRelease_pos (limitR_pos ha hg k)).ne')
  have hprod := hc.atTop_mul_pos
    (Real.rpow_pos_of_pos (softRelease_pos (limitR_pos ha hg k)) ζ) hppow
  have hfirst : Tendsto (fun b : ℕ =>
      (releaseProb (natParams a g θ ζ s b) (state (natParams a g θ ζ s b) k)) ^ ζ *
        releaseCount (natParams a g θ ζ s b) (state (natParams a g θ ζ s b) k))
      atTop atTop := by
    apply hprod.congr'
    filter_upwards [] with b
    rw [releaseProb_eq_softRelease]
    simp only [natParams]
    ring
  apply tendsto_atTop_mono' atTop _ hfirst
  filter_upwards [] with b
  rw [state_succ, step_V]
  have hσ := state_invariant (hP b) k
  have hsecond : 0 ≤ (holdProb (natParams a g θ ζ s b)
      (state (natParams a g θ ζ s b) k)) ^ ζ *
      holdCount (natParams a g θ ζ s b) (state (natParams a g θ ζ s b) k) :=
    mul_nonneg (Real.rpow_nonneg (holdProb_pos (hP b) hσ).le _)
      (holdCount_pos (hP b) hσ).le
  simp only [natParams] at hsecond ⊢
  linarith

/-- The mean loss at the next horizon converges to `limitL`. -/
theorem tendsto_state_L_succ {a g θ ζ s : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 0 < s) (k : ℕ)
    (hR : Tendsto (fun b : ℕ => lossRatio (natParams a g θ ζ s b)
      (state (natParams a g θ ζ s b) k)) atTop (𝓝 (limitR a g θ s k))) :
    Tendsto (fun b : ℕ => (state (natParams a g θ ζ s b) (k + 1)).L) atTop
      (𝓝 (limitL a g θ s (k + 1))) := by
  have hP : ∀ b : ℕ, (natParams a g θ ζ s b).Valid :=
    fun b => natParams_valid ha ha1 hg hg1 hθ hζ hs b
  have hLr := tendsto_releaseLoss (a := a) (g := g) (θ := θ) (ζ := ζ) (s := s) ha hθ k
  have hphi := tendsto_phi (s := s) (limitR_pos ha hg k) hR
  have hprod := hLr.mul hphi
  rw [limitL_succ]
  apply hprod.congr'
  filter_upwards [] with b
  rw [state_succ, step_L_eq_releaseLoss_mul_phi (hP b) (state_invariant (hP b) k)]
  rfl

/-- The two equivalent forms of the limiting ratio recurrence. -/
theorem limitR_succ_eq {a g θ s : ℝ} (ha : 0 < a) (hg : 0 < g) (n : ℕ) :
    (g * limitL a g θ s (n + 1)) / (g * baseM a g θ (n + 1)) =
      limitR a g θ s (n + 1) := by
  rw [limitL_succ, limitR_succ]
  have hM0 := (baseM_pos (θ := θ) ha hg n).ne'
  have hM1 := (baseM_pos (θ := θ) ha hg (n + 1)).ne'
  field_simp [hg.ne', hM0, hM1]

/-- The zeroth actual loss ratio converges to `limitR 0`. -/
theorem tendsto_state_R_zero {a g θ ζ s : ℝ}
    (ha : 0 < a) (hg : 0 < g) (hθ : 0 < θ) :
    Tendsto (fun b : ℕ => lossRatio (natParams a g θ ζ s b)
      (state (natParams a g θ ζ s b) 0)) atTop (𝓝 (limitR a g θ s 0)) := by
  have hLr := tendsto_releaseLoss (a := a) (g := g) (θ := θ) (ζ := ζ) (s := s) ha hθ 0
  have hnum : Tendsto (fun b : ℕ => holdLoss (natParams a g θ ζ s b)
      (state (natParams a g θ ζ s b) 0)) atTop (𝓝 ((1 + a) ^ (-θ) + g)) := by
    have hc : Tendsto (fun _ : ℕ => (1 + a) ^ (-θ) + g) atTop
        (𝓝 ((1 + a) ^ (-θ) + g)) := tendsto_const_nhds
    apply hc.congr'
    filter_upwards [] with b
    simp [holdLoss, holdCount, initial, natParams]
  have hden : g * baseM a g θ 0 ≠ 0 := by simp [hg.ne']
  have hdiv := hnum.div hLr hden
  rw [Pi.div_def] at hdiv
  simpa only [lossRatio, limitR_zero, baseM_zero, mul_one] using hdiv

/-- The actual loss ratio at the next horizon converges to the scalar
recurrence. -/
theorem tendsto_state_R_succ {a g θ ζ s : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 0 < s) (k : ℕ)
    (hR : Tendsto (fun b : ℕ => lossRatio (natParams a g θ ζ s b)
      (state (natParams a g θ ζ s b) k)) atTop (𝓝 (limitR a g θ s k))) :
    Tendsto (fun b : ℕ => lossRatio (natParams a g θ ζ s b)
      (state (natParams a g θ ζ s b) (k + 1))) atTop (𝓝 (limitR a g θ s (k + 1))) := by
  have hV := tendsto_state_V_succ ha ha1 hg hg1 hθ hζ hs k hR
  have hVmul := hV.const_mul_atTop ha
  have hadd := tendsto_atTop_add_const_left atTop 1 hVmul
  have hhold : Tendsto (fun b : ℕ => holdCount (natParams a g θ ζ s b)
      (state (natParams a g θ ζ s b) (k + 1))) atTop atTop := by
    apply hadd.congr'
    filter_upwards [] with b
    simp [holdCount, natParams]
  have hneg := (tendsto_rpow_neg_atTop hθ).comp hhold
  have hL := tendsto_state_L_succ ha ha1 hg hg1 hθ hζ hs k hR
  have hnum0 := hneg.add (hL.const_mul g)
  have hnum : Tendsto (fun b : ℕ => holdLoss (natParams a g θ ζ s b)
      (state (natParams a g θ ζ s b) (k + 1))) atTop
      (𝓝 (g * limitL a g θ s (k + 1))) := by
    simp only [Function.comp_apply, zero_add] at hnum0
    apply hnum0.congr'
    filter_upwards [] with b
    simp [holdLoss, natParams]
  have hLr := tendsto_releaseLoss (a := a) (g := g) (θ := θ) (ζ := ζ) (s := s)
    ha hθ (k + 1)
  have hden : g * baseM a g θ (k + 1) ≠ 0 :=
    mul_ne_zero hg.ne' (baseM_pos ha hg (k + 1)).ne'
  have hdiv := hnum.div hLr hden
  rw [Pi.div_def] at hdiv
  rw [limitR_succ_eq ha hg k] at hdiv
  simpa only [lossRatio] using hdiv

/-- For every fixed finite horizon, the actual loss ratio converges as the
number of bits grows. -/
theorem tendsto_state_R {a g θ ζ s : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 0 < s) (k : ℕ) :
    Tendsto (fun b : ℕ => lossRatio (natParams a g θ ζ s b)
      (state (natParams a g θ ζ s b) k)) atTop (𝓝 (limitR a g θ s k)) := by
  induction k with
  | zero => exact tendsto_state_R_zero ha hg hθ
  | succ k ih => exact tendsto_state_R_succ ha ha1 hg hg1 hθ hζ hs k ih

/-- The actual mean loss converges at every fixed horizon. -/
theorem tendsto_state_L {a g θ ζ s : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 0 < s) (k : ℕ) :
    Tendsto (fun b : ℕ => (state (natParams a g θ ζ s b) k).L) atTop
      (𝓝 (limitL a g θ s k)) := by
  cases k with
  | zero =>
      have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      apply hc.congr'
      filter_upwards [] with b
      simp [initial]
  | succ k =>
      exact tendsto_state_L_succ ha ha1 hg hg1 hθ hζ hs k
        (tendsto_state_R ha ha1 hg hg1 hθ hζ hs k)

/-- The actual finite-horizon mean wait converges to `limitE`. -/
theorem tendsto_state_E {a g θ ζ s : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 0 < s) (k : ℕ) :
    Tendsto (fun b : ℕ => (state (natParams a g θ ζ s b) k).E) atTop
      (𝓝 (limitE a g θ s k)) := by
  induction k with
  | zero =>
      have hc : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      apply hc.congr'
      filter_upwards [] with b
      simp [initial]
  | succ k ih =>
      have hh := tendsto_softHold (s := s) (limitR_pos ha hg k)
        (tendsto_state_R ha ha1 hg hg1 hθ hζ hs k)
      have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hprod := hh.mul (hone.add ih)
      rw [limitE_succ]
      apply hprod.congr'
      filter_upwards [] with b
      rw [state_succ, step_E, holdProb_eq_softHold]
      simp only [natParams]

/-- **No bound uniform in bits and finite horizons in the uniform long-stay
regime.**  For every real `B`, some natural bit count and some finite horizon
have mean wait strictly greater than `B`.  The proof uses the iterated limit:
first `b → ∞` at fixed horizon, then the unbounded scalar sequence `limitE`. -/
theorem exists_meanWait_gt_of_uniform_long {a g θ ζ s ρ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hs1 : 1 < s)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcontract : ∀ {X : ℝ}, 0 < X → g * phi s X ≤ ρ * X) :
    ∀ B : ℝ, ∃ (b : ℕ) (n : ℕ), B < meanWait (natParams a g θ ζ s b) n := by
  intro B
  obtain ⟨n, hn⟩ := unbounded_limitE_of_uniform_long ha ha1 hg hg1
    (zero_lt_one.trans hs1) hρ0 hρ1 hcontract B
  have hlim := tendsto_state_E ha ha1 hg hg1 hθ hζ (zero_lt_one.trans hs1) n
  have hev := (tendsto_order.1 hlim).1 B hn
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  exact ⟨K, n, hK K le_rfl⟩

end SafeAgents.TwoRates.RoughSoftWaitObstruction
