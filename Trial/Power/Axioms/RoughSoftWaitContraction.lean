import Trial.Power.Axioms.RoughSoftWaitObstruction
import Mathlib

/-!
# An explicit uniform contraction witness for the repeated soft rule

The long-stay inequality in `notes/two-rates.md` Section 8 is proved equivalent
to strict contraction of the scalar factor `phi`.  Weighted AM--GM gives the
exact minimum and an explicit factor.  Linear wait tails are proved, and
exponential lower bounds at each fixed horizon are refuted.
-/

namespace SafeAgents.TwoRates.RoughSoftWaitContraction

open Filter Topology
open scoped BigOperators
open SafeAgents.TwoRates.RoughSoftWaitRecurrence
open SafeAgents.TwoRates.RoughSoftWaitObstruction
/-- The point at which the long-stay expression attains its minimum. -/
noncomputable def longStayCritical (g s : ℝ) : ℝ := g * (s - 1) / s
/-- The subtracted minimum value in the explicit long-stay criterion. -/
noncomputable def longStayPenalty (g s : ℝ) : ℝ :=
  g ^ s * (s - 1) ^ (s - 1) / s ^ s
/-- The positive margin in the explicit long-stay criterion. -/
noncomputable def longStayMargin (g s : ℝ) : ℝ :=
  1 - g - longStayPenalty g s
/-- The explicit long-stay inequality says precisely that the margin is positive. -/
theorem longStayMargin_pos {g s : ℝ} (h : longStayPenalty g s < 1 - g) :
    0 < longStayMargin g s := by
  unfold longStayMargin
  linarith
/-- An explicit uniform contraction factor constructed from the margin. -/
noncomputable def longStayRho (g s : ℝ) : ℝ :=
  max g (1 - longStayMargin g s / 2)
/-- Weighted AM--GM in the form needed at the critical point. -/
theorem weighted_critical_inequality {r X c : ℝ} (hr : 0 < r) (hX : 0 < X) (hc : 0 < c) :
    (r + 1) * (X ^ r * c) ≤ r * X ^ (r + 1) + c ^ (r + 1) := by
  have hr1 : 0 < r + 1 := by linarith
  have h := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := r / (r + 1)) (w₂ := 1 / (r + 1))
    (p₁ := X ^ (r + 1)) (p₂ := c ^ (r + 1))
    (by positivity) (by positivity) (Real.rpow_nonneg hX.le _) (Real.rpow_nonneg hc.le _)
    (by field_simp [hr1.ne'])
  have hXpow : (X ^ (r + 1)) ^ (r / (r + 1)) = X ^ r := by
    rw [← Real.rpow_mul hX.le]
    congr 1
    field_simp [hr1.ne']
  have hcpow : (c ^ (r + 1)) ^ (1 / (r + 1)) = c := by
    rw [← Real.rpow_mul hc.le]
    have he : (r + 1) * (1 / (r + 1)) = 1 := by field_simp [hr1.ne']
    rw [he, Real.rpow_one]
  rw [hXpow, hcpow] at h
  have hmul := mul_le_mul_of_nonneg_right h hr1.le
  calc
    (r + 1) * (X ^ r * c) = (X ^ r * c) * (r + 1) := by ring
    _ ≤ (r / (r + 1) * X ^ (r + 1) + 1 / (r + 1) * c ^ (r + 1)) * (r + 1) := hmul
    _ = r * X ^ (r + 1) + c ^ (r + 1) := by field_simp [hr1.ne']
/-- The critical-point value is exactly the penalty in the note's criterion. -/
theorem critical_pow_div_eq_longStayPenalty {g s : ℝ} (hg : 0 < g) (hs : 1 < s) :
    (longStayCritical g s) ^ s / (s - 1) = longStayPenalty g s := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hr : 0 < s - 1 := sub_pos.mpr hs
  unfold longStayCritical longStayPenalty
  rw [Real.div_rpow (mul_nonneg hg.le hr.le) hs0.le]
  rw [Real.mul_rpow hg.le hr.le]
  have hpow : (s - 1) ^ s = (s - 1) ^ (s - 1) * (s - 1) := by
    calc
      (s - 1) ^ s = (s - 1) ^ ((s - 1) + 1) := by congr 1; ring
      _ = (s - 1) ^ (s - 1) * (s - 1) := by
        rw [Real.rpow_add hr, Real.rpow_one]
  rw [hpow]
  field_simp [hr.ne', (Real.rpow_pos_of_pos hs0 s).ne']
/-- Weighted AM--GM gives a global lower bound for the long-stay expression. -/
theorem longStayMargin_le_expression {g s X : ℝ} (hg : 0 < g) (hs : 1 < s) (hX : 0 < X) :
    longStayMargin g s ≤ 1 - g + X ^ s - g * X ^ (s - 1) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hr : 0 < s - 1 := sub_pos.mpr hs
  have hc : 0 < longStayCritical g s :=
    div_pos (mul_pos hg hr) hs0
  have h := weighted_critical_inequality hr hX hc
  rw [show s - 1 + 1 = s by ring] at h
  have hleft : s * (X ^ (s - 1) * longStayCritical g s) =
      g * (s - 1) * X ^ (s - 1) := by
    unfold longStayCritical
    field_simp [hs0.ne']
  rw [hleft] at h
  have hdiv : g * X ^ (s - 1) - X ^ s ≤
      (longStayCritical g s) ^ s / (s - 1) := by
    apply (le_div_iff₀ hr).2
    calc
      (g * X ^ (s - 1) - X ^ s) * (s - 1) =
          g * (s - 1) * X ^ (s - 1) - (s - 1) * X ^ s := by ring
      _ ≤ (longStayCritical g s) ^ s := by linarith
  rw [critical_pow_div_eq_longStayPenalty hg hs] at hdiv
  unfold longStayMargin
  linarith
/-- The scalar contraction ratio in a form with only nonnegative powers. -/
theorem g_phi_div_eq {g s X : ℝ} (hX : 0 < X) :
    g * phi s X / X = g * (1 + X ^ (s - 1)) / (1 + X ^ s) := by
  have hd : 0 < 1 + X ^ s := by positivity
  have hpow : X * X ^ (s - 1) = X ^ s := by
    rw [Real.rpow_sub hX, Real.rpow_one]
    field_simp [hX.ne']
  unfold phi
  field_simp [hX.ne', hd.ne']
  linear_combination -g * hpow
/-- The exact margin identity behind the uniform contraction estimate. -/
theorem one_sub_g_phi_div_eq {g s X : ℝ} (hX : 0 < X) :
    1 - g * phi s X / X =
      (1 - g + X ^ s - g * X ^ (s - 1)) / (1 + X ^ s) := by
  have hd : 0 < 1 + X ^ s := by positivity
  rw [g_phi_div_eq hX]
  field_simp [hd.ne']; ring
/-- Strict contraction at one positive point is positivity of the long-stay expression. -/
theorem strict_contraction_iff_expression_pos {g s X : ℝ} (hX : 0 < X) :
    g * phi s X < X ↔ 0 < 1 - g + X ^ s - g * X ^ (s - 1) := by
  have hd : 0 < 1 + X ^ s := by positivity
  constructor
  · intro h
    have hdiv : g * phi s X / X < 1 := (div_lt_iff₀ hX).2 (by simpa using h)
    have hpos : 0 < 1 - g * phi s X / X := sub_pos.mpr hdiv
    rw [one_sub_g_phi_div_eq hX] at hpos
    exact (div_pos_iff_of_pos_right hd).1 hpos
  · intro h
    have hpos : 0 < (1 - g + X ^ s - g * X ^ (s - 1)) / (1 + X ^ s) :=
      div_pos h hd
    rw [← one_sub_g_phi_div_eq hX] at hpos
    have hdiv : g * phi s X / X < 1 := sub_pos.mp hpos
    have h' := (div_lt_iff₀ hX).1 hdiv
    simpa using h'
/-- At the critical point, the long-stay expression equals its global minimum. -/
theorem expression_critical_eq_longStayMargin {g s : ℝ} (hg : 0 < g) (hs : 1 < s) :
    1 - g + (longStayCritical g s) ^ s - g * (longStayCritical g s) ^ (s - 1) =
      longStayMargin g s := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hr : 0 < s - 1 := sub_pos.mpr hs
  let c := longStayCritical g s
  have hc : 0 < c := div_pos (mul_pos hg hr) hs0
  have hcrel : c = (s - 1) * (g - c) := by
    dsimp [c, longStayCritical]
    field_simp [hs0.ne']; ring
  have hpow : c ^ (s - 1) * c = c ^ s := by
    calc
      c ^ (s - 1) * c = c ^ ((s - 1) + 1) := by
        rw [Real.rpow_add hc, Real.rpow_one]
      _ = c ^ s := by congr 1; ring
  have hmain : g * c ^ (s - 1) - c ^ s = c ^ s / (s - 1) := by
    apply (eq_div_iff hr.ne').2
    calc
      (g * c ^ (s - 1) - c ^ s) * (s - 1) =
          (g * c ^ (s - 1) - c ^ (s - 1) * c) * (s - 1) := by rw [hpow]
      _ = c ^ (s - 1) * ((s - 1) * (g - c)) := by ring
      _ = c ^ (s - 1) * c := by rw [← hcrel]
      _ = c ^ s := hpow
  have hcrit : c ^ s / (s - 1) = longStayPenalty g s := by
    exact critical_pow_div_eq_longStayPenalty hg hs
  change 1 - g + c ^ s - g * c ^ (s - 1) = longStayMargin g s
  unfold longStayMargin
  linarith
/-- **The explicit long-stay criterion is exactly strict scalar contraction.** -/
theorem strict_contraction_iff_longStayMargin_pos {g s : ℝ}
    (hg : 0 < g) (hs : 1 < s) :
    (∀ {X : ℝ}, 0 < X → g * phi s X < X) ↔ 0 < longStayMargin g s := by
  constructor
  · intro h
    have hc : 0 < longStayCritical g s :=
      div_pos (mul_pos hg (sub_pos.mpr hs)) (zero_lt_one.trans hs)
    have hpos := (strict_contraction_iff_expression_pos hc).1 (h hc)
    rwa [expression_critical_eq_longStayMargin hg hs] at hpos
  · intro hmargin X hX
    apply (strict_contraction_iff_expression_pos hX).2
    exact hmargin.trans_le (longStayMargin_le_expression hg hs hX)
/-- The explicit contraction factor is positive whenever `g` is positive. -/
theorem longStayRho_pos {g s : ℝ} (hg : 0 < g) : 0 < longStayRho g s := by exact hg.trans_le (le_max_left _ _)
/-- A positive long-stay margin makes the explicit contraction factor less than one. -/
theorem longStayRho_lt_one {g s : ℝ} (hg1 : g < 1)
    (hmargin : 0 < longStayMargin g s) : longStayRho g s < 1 := by
  unfold longStayRho
  exact max_lt hg1 (by linarith)
/-- **Uniform contraction with an explicit factor.**  For `X ≤ 1`, the global
minimum and `1 + X^s ≤ 2` give the margin bound; for `1 ≤ X`, monotonicity of
`rpow` gives the simpler factor `g`. -/
theorem g_phi_le_longStayRho_mul {g s X : ℝ} (hg : 0 < g) (hs : 1 < s)
    (hmargin : 0 < longStayMargin g s) (hX : 0 < X) :
    g * phi s X ≤ longStayRho g s * X := by
  apply (div_le_iff₀ hX).1
  by_cases hX1 : X ≤ 1
  · have hH := longStayMargin_le_expression hg hs hX
    have hpow : X ^ s ≤ 1 :=
      Real.rpow_le_one hX.le hX1 (zero_lt_one.trans hs).le
    have hd : 0 < 1 + X ^ s := by positivity
    have hden : 1 + X ^ s ≤ 2 := by linarith
    have hfrac : longStayMargin g s / 2 ≤
        (1 - g + X ^ s - g * X ^ (s - 1)) / (1 + X ^ s) :=
      div_le_div₀ (by linarith) hH hd hden
    rw [← one_sub_g_phi_div_eq hX] at hfrac
    have hle : g * phi s X / X ≤ 1 - longStayMargin g s / 2 := by linarith
    exact hle.trans (le_max_right _ _)
  · have h1X : 1 ≤ X := le_of_not_ge hX1
    have hpow : X ^ (s - 1) ≤ X ^ s :=
      Real.rpow_le_rpow_of_exponent_le h1X (by linarith)
    have hd : 0 < 1 + X ^ s := by positivity
    have hratio : (1 + X ^ (s - 1)) / (1 + X ^ s) ≤ 1 := by
      apply (div_le_one hd).2
      linarith
    rw [g_phi_div_eq hX]
    have hle : g * (1 + X ^ (s - 1)) / (1 + X ^ s) ≤ g := by
      calc
        g * (1 + X ^ (s - 1)) / (1 + X ^ s) =
            g * ((1 + X ^ (s - 1)) / (1 + X ^ s)) := by ring
        _ ≤ g * 1 := mul_le_mul_of_nonneg_left hratio hg.le
        _ = g := mul_one g
    exact hle.trans (le_max_left _ _)
/-- The scalar release and holding probabilities are complementary. -/
theorem softRelease_add_softHold {s R : ℝ} (hR : 0 < R) :
    softRelease s R + softHold s R = 1 := by
  have hd : 0 < 1 + R ^ s := by positivity
  unfold softRelease softHold
  field_simp [hd.ne']; ring
/-- The release probability is at most the raw loss-ratio power. -/
theorem softRelease_le_rpow {s R : ℝ} (hR : 0 < R) :
    softRelease s R ≤ R ^ s := by
  have hpow := Real.rpow_pos_of_pos hR s
  have hd : 0 < 1 + R ^ s := by positivity
  unfold softRelease
  apply (div_le_iff₀ hd).2
  nlinarith [mul_nonneg hpow.le hpow.le]
/-- A contracting scalar recurrence with input tending to one has an eventual
geometric majorant.  This exposes the quantitative bound used in the proof of
`tendsto_zero_of_contracting_recurrence`. -/
theorem exists_eventual_geometric_of_contracting_recurrence
    (R q : ℕ → ℝ) (g s ρ : ℝ)
    (hR : ∀ n, 0 < R n) (hq0 : ∀ n, 0 ≤ q n) (hq : Tendsto q atTop (𝓝 1))
    (hrec : ∀ n, R (n + 1) = g * q n * phi s (R n))
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcontract : ∀ {X : ℝ}, 0 < X → g * phi s X ≤ ρ * X) :
    ∃ (K : ℕ) (r : ℝ), 0 < r ∧ r < 1 ∧ ∀ j : ℕ, R (K + j) ≤ r ^ j * R K := by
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
  exact ⟨K, r, hr0, hr1, hbound⟩
/-- The limiting loss ratios have an eventual geometric majorant. -/
theorem exists_limitR_eventual_geometric {a g θ s ρ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcontract : ∀ {X : ℝ}, 0 < X → g * phi s X ≤ ρ * X) :
    ∃ (K : ℕ) (r : ℝ), 0 < r ∧ r < 1 ∧
      ∀ j : ℕ, limitR a g θ s (K + j) ≤ r ^ j * limitR a g θ s K := by
  apply exists_eventual_geometric_of_contracting_recurrence
    (limitR a g θ s) (fun n => baseM a g θ n / baseM a g θ (n + 1)) g s ρ
  · exact limitR_pos ha hg
  · intro n
    exact (div_pos (baseM_pos ha hg n) (baseM_pos ha hg (n + 1))).le
  · exact tendsto_baseM_ratio ha ha1 hg hg1
  · intro n
    rw [limitR_succ]
  · exact hρ0
  · exact hρ1
  · exact hcontract
/-- Real powers turn a geometric natural-power factor into a geometric sequence. -/
theorem rpow_nat_mul_geom {ρ R s : ℝ} (hρ : 0 ≤ ρ) (hR : 0 ≤ R) (n : ℕ) :
    (ρ ^ n * R) ^ s = (ρ ^ s) ^ n * R ^ s := by
  rw [Real.mul_rpow (pow_nonneg hρ n) hR]
  have h : (ρ ^ n) ^ s = (ρ ^ s) ^ n := by
    calc
      (ρ ^ n) ^ s = (ρ ^ (n : ℝ)) ^ s := by rw [Real.rpow_natCast]
      _ = ρ ^ ((n : ℝ) * s) := (Real.rpow_mul hρ (n : ℝ) s).symm
      _ = ρ ^ (s * (n : ℝ)) := by congr 1; ring
      _ = (ρ ^ s) ^ (n : ℝ) := Real.rpow_mul hρ s (n : ℝ)
      _ = (ρ ^ s) ^ n := by rw [Real.rpow_natCast]
  rw [h]
/-- On a geometrically decaying tail, release probabilities have a geometric
majorant with ratio `r^s`. -/
theorem softRelease_limitR_le_geometric {a g θ s r : ℝ} {K : ℕ}
    (ha : 0 < a) (hg : 0 < g) (hs : 0 < s) (hr0 : 0 < r)
    (hbound : ∀ j : ℕ, limitR a g θ s (K + j) ≤ r ^ j * limitR a g θ s K)
    (j : ℕ) :
    softRelease s (limitR a g θ s (K + j)) ≤
      (r ^ s) ^ j * (limitR a g θ s K) ^ s := by
  calc
    softRelease s (limitR a g θ s (K + j)) ≤ (limitR a g θ s (K + j)) ^ s :=
      softRelease_le_rpow (limitR_pos ha hg (K + j))
    _ ≤ (r ^ j * limitR a g θ s K) ^ s :=
      Real.rpow_le_rpow (limitR_pos ha hg (K + j)).le (hbound j) hs.le
    _ = (r ^ s) ^ j * (limitR a g θ s K) ^ s :=
      rpow_nat_mul_geom hr0.le (limitR_pos ha hg K).le j
/-- The finite union bound for products of complementary probabilities. -/
theorem one_sub_sum_range_le_prod_one_sub (p : ℕ → ℝ)
    (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1) (n : ℕ) :
    1 - (∑ k ∈ Finset.range n, p k) ≤ ∏ k ∈ Finset.range n, (1 - p k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hsum0 : 0 ≤ ∑ k ∈ Finset.range n, p k :=
        Finset.sum_nonneg fun k _ => hp0 k
      have hmul := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hp1 n))
      have hps : 0 ≤ p n * (∑ k ∈ Finset.range n, p k) := mul_nonneg (hp0 n) hsum0
      nlinarith
/-- A finite product of numbers in `[0,1]` stays in `[0,1]`. -/
theorem prod_range_nonneg_and_le_one (h : ℕ → ℝ)
    (hh0 : ∀ n, 0 ≤ h n) (hh1 : ∀ n, h n ≤ 1) (n : ℕ) :
    0 ≤ (∏ k ∈ Finset.range n, h k) ∧ (∏ k ∈ Finset.range n, h k) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.prod_range_succ]
      constructor
      · exact mul_nonneg ih.1 (hh0 n)
      · calc
          (∏ k ∈ Finset.range n, h k) * h n ≤ 1 * h n :=
            mul_le_mul_of_nonneg_right ih.2 (hh0 n)
          _ = h n := one_mul _
          _ ≤ 1 := hh1 n
/-- A product-form lower bound for the wait recurrence.  Only nonnegativity of
the initial value is needed, so the bound also applies to every shifted tail. -/
theorem wait_product_lower_bound (E h : ℕ → ℝ)
    (hE0 : 0 ≤ E 0) (hrec : ∀ n, E (n + 1) = h n * (1 + E n))
    (hh0 : ∀ n, 0 ≤ h n) (hh1 : ∀ n, h n ≤ 1) (n : ℕ) :
    (n : ℝ) * (∏ k ∈ Finset.range n, h k) ≤ E n := by
  induction n with
  | zero => simpa using hE0
  | succ n ih =>
      rw [Finset.prod_range_succ, hrec]
      push_cast
      have hP1 : (∏ k ∈ Finset.range n, h k) ≤ 1 :=
        (prod_range_nonneg_and_le_one h hh0 hh1 n).2
      have hmul := mul_le_mul_of_nonneg_left ih (hh0 n)
      have hfactor : 0 ≤ h n * (1 - ∏ k ∈ Finset.range n, h k) :=
        mul_nonneg (hh0 n) (sub_nonneg.mpr hP1)
      nlinarith
/-- The same wait lower bound with the holding product replaced by one minus
the sum of release probabilities. -/
theorem wait_sum_lower_bound (E h p : ℕ → ℝ)
    (hE0 : 0 ≤ E 0) (hrec : ∀ n, E (n + 1) = h n * (1 + E n))
    (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1)
    (hcomp : ∀ n, h n = 1 - p n) (n : ℕ) :
    (n : ℝ) * (1 - ∑ k ∈ Finset.range n, p k) ≤ E n := by
  have hh0 : ∀ n, 0 ≤ h n := by
    intro n
    rw [hcomp n]
    exact sub_nonneg.mpr (hp1 n)
  have hh1 : ∀ n, h n ≤ 1 := by
    intro n
    rw [hcomp n]
    linarith [hp0 n]
  have hprod : 1 - (∑ k ∈ Finset.range n, p k) ≤
      ∏ k ∈ Finset.range n, h k := by
    simpa only [hcomp] using one_sub_sum_range_le_prod_one_sub p hp0 hp1 n
  exact (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg n)).trans
    (wait_product_lower_bound E h hE0 hrec hh0 hh1 n)
/-- If release probabilities have a geometric majorant on a tail, then some
further tail has mean wait at least linear with slope `1/2`. -/
theorem exists_linear_tail_of_geometric_release
    (E h p : ℕ → ℝ) (K : ℕ) (c q : ℝ)
    (hE : ∀ n, 0 ≤ E n) (hrec : ∀ n, E (n + 1) = h n * (1 + E n))
    (hp0 : ∀ n, 0 ≤ p n) (hp1 : ∀ n, p n ≤ 1)
    (hcomp : ∀ n, h n = 1 - p n)
    (hc : 0 ≤ c) (hq0 : 0 < q) (hq1 : q < 1)
    (hbound : ∀ j, p (K + j) ≤ c * q ^ j) :
    ∃ L : ℕ, ∀ j : ℕ, (j : ℝ) / 2 ≤ E (L + j) := by
  have hgeom : Tendsto (fun n : ℕ => q ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hczero : Tendsto (fun n : ℕ => c * q ^ n) atTop (𝓝 0) := by
    simpa [mul_comm] using hgeom.mul_const c
  have hev : ∀ᶠ n in atTop, c * q ^ n < (1 - q) / 2 :=
    (tendsto_order.1 hczero).2 _ (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨K + N, ?_⟩
  intro j
  have hterm : ∀ i, p (K + N + i) ≤ c * q ^ N * q ^ i := by
    intro i
    have hbi := hbound (N + i)
    have hidx : K + (N + i) = K + N + i := by omega
    rw [hidx, pow_add] at hbi
    calc
      p (K + N + i) ≤ c * (q ^ N * q ^ i) := hbi
      _ = c * q ^ N * q ^ i := by ring
  have hsum : (∑ i ∈ Finset.range j, p (K + N + i)) ≤
      ∑ i ∈ Finset.range j, c * q ^ N * q ^ i :=
    Finset.sum_le_sum fun i _ => hterm i
  have hgs : (∑ i ∈ Finset.range j, q ^ i) ≤ (1 - q)⁻¹ := by
    have hle := (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum
      (Finset.range j) (fun i _ => pow_nonneg hq0.le i)
    rwa [tsum_geometric_of_lt_one hq0.le hq1] at hle
  have hcoef : 0 ≤ c * q ^ N := mul_nonneg hc (pow_nonneg hq0.le N)
  have hsumbound : (∑ i ∈ Finset.range j, c * q ^ N * q ^ i) ≤
      c * q ^ N / (1 - q) := by
    calc
      (∑ i ∈ Finset.range j, c * q ^ N * q ^ i) =
          c * q ^ N * (∑ i ∈ Finset.range j, q ^ i) := by
        rw [Finset.mul_sum]
      _ ≤ c * q ^ N * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hgs hcoef
      _ = c * q ^ N / (1 - q) := by rw [div_eq_mul_inv]
  have hdiv : c * q ^ N / (1 - q) ≤ 1 / 2 := by
    apply (div_le_iff₀ (sub_pos.mpr hq1)).2
    have hNc := hN N le_rfl
    nlinarith
  have hsumHalf : (∑ i ∈ Finset.range j, p (K + N + i)) ≤ 1 / 2 :=
    hsum.trans (hsumbound.trans hdiv)
  have hwait := wait_sum_lower_bound
    (fun i => E (K + N + i)) (fun i => h (K + N + i)) (fun i => p (K + N + i))
    (by simpa using hE (K + N)) (by
      intro i
      rw [show K + N + (i + 1) = (K + N + i) + 1 by omega]
      exact hrec (K + N + i))
    (fun i => hp0 (K + N + i)) (fun i => hp1 (K + N + i))
    (fun i => hcomp (K + N + i)) j
  have hfactor : (j : ℝ) / 2 ≤
      (j : ℝ) * (1 - ∑ i ∈ Finset.range j, p (K + N + i)) := by
    calc
      (j : ℝ) / 2 = (j : ℝ) * (1 / 2) := by ring
      _ ≤ (j : ℝ) * (1 - ∑ i ∈ Finset.range j, p (K + N + i)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg j)
  exact hfactor.trans hwait
/-- The scalar holding probability is one minus the release probability. -/
theorem softHold_eq_one_sub_softRelease {s R : ℝ} (hR : 0 < R) :
    softHold s R = 1 - softRelease s R := by
  have h := softRelease_add_softHold (s := s) hR
  linarith
/-- Release probabilities are nonnegative. -/
theorem softRelease_nonneg {s R : ℝ} (hR : 0 < R) : 0 ≤ softRelease s R := by unfold softRelease; positivity
/-- Release probabilities are at most one. -/
theorem softRelease_le_one {s R : ℝ} (hR : 0 < R) : softRelease s R ≤ 1 := by
  have h := softRelease_add_softHold (s := s) hR
  have hh := softHold_pos (s := s) hR
  linarith
/-- **Linear growth on a tail of the iterated large-bit limit.** -/
theorem exists_limitE_linear_tail_of_uniform_long {a g θ s ρ : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hs : 0 < s) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcontract : ∀ {X : ℝ}, 0 < X → g * phi s X ≤ ρ * X) :
    ∃ L : ℕ, ∀ j : ℕ, (j : ℝ) / 2 ≤ limitE a g θ s (L + j) := by
  obtain ⟨K, r, hr0, hr1, hRbound⟩ :=
    exists_limitR_eventual_geometric ha ha1 hg hg1 hρ0 hρ1 hcontract
  let c := (limitR a g θ s K) ^ s
  let q := r ^ s
  have hc : 0 ≤ c := Real.rpow_nonneg (limitR_pos ha hg K).le _
  have hq0 : 0 < q := Real.rpow_pos_of_pos hr0 _
  have hq1 : q < 1 := Real.rpow_lt_one hr0.le hr1 hs
  have hrelease : ∀ j, softRelease s (limitR a g θ s (K + j)) ≤ c * q ^ j := by
    intro j
    have h := softRelease_limitR_le_geometric
      (a := a) (g := g) (θ := θ) (s := s) (K := K) (r := r)
      ha hg hs hr0 hRbound j
    simpa only [c, q, mul_comm] using h
  apply exists_linear_tail_of_geometric_release
    (limitE a g θ s) (fun k => softHold s (limitR a g θ s k))
    (fun k => softRelease s (limitR a g θ s k)) K c q
  · intro n
    exact limitE_nonneg ha hg n
  · intro n
    rw [limitE_succ]
  · intro n
    exact softRelease_nonneg (limitR_pos ha hg n)
  · intro n
    exact softRelease_le_one (limitR_pos ha hg n)
  · intro n
    exact softHold_eq_one_sub_softRelease (limitR_pos ha hg n)
  · exact hc
  · exact hq0
  · exact hq1
  · exact hrelease
/-- The explicit long-stay margin gives linear growth on a tail of `limitE`. -/
theorem exists_limitE_linear_tail_of_longStayMargin_pos {a g θ s : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hs : 1 < s) (hmargin : 0 < longStayMargin g s) :
    ∃ L : ℕ, ∀ j : ℕ, (j : ℝ) / 2 ≤ limitE a g θ s (L + j) := by
  apply exists_limitE_linear_tail_of_uniform_long (ρ := longStayRho g s)
    ha ha1 hg hg1 (zero_lt_one.trans hs)
    (longStayRho_pos hg) (longStayRho_lt_one hg1 hmargin)
  intro X hX
  exact g_phi_le_longStayRho_mul hg hs hmargin hX
/-- **Quantitative finite-bit, finite-horizon lower bound.**  For each positive
`j`, some finite bit count `b` has actual mean wait greater than `j/4` at
horizon `L+j`.  The tail `L` is independent of `j` and `b`. -/
theorem exists_meanWait_gt_quarter_of_longStay {a g θ ζ s : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 1 < s)
    (hlong : longStayPenalty g s < 1 - g) :
    ∃ L : ℕ, ∀ j : ℕ, 0 < j → ∃ b : ℕ,
      (j : ℝ) / 4 < meanWait (natParams a g θ ζ s b) (L + j) := by
  have hmargin := longStayMargin_pos hlong
  obtain ⟨L, hL⟩ := exists_limitE_linear_tail_of_longStayMargin_pos
    (θ := θ) ha ha1 hg hg1 hs hmargin
  refine ⟨L, ?_⟩
  intro j hj
  have hjreal : 0 < (j : ℝ) := by exact_mod_cast hj
  have hlim := tendsto_state_E (a := a) (g := g) (θ := θ) (ζ := ζ) (s := s)
    ha ha1 hg hg1 hθ hζ (zero_lt_one.trans hs) (L + j)
  have hev : ∀ᶠ b : ℕ in atTop,
      limitE a g θ s (L + j) - (j : ℝ) / 4 <
        (state (natParams a g θ ζ s b) (L + j)).E :=
    (tendsto_order.1 hlim).1 _ (sub_lt_self _ (by positivity))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hev
  refine ⟨K, ?_⟩
  have hactual := hK K le_rfl
  have htail := hL j
  change (j : ℝ) / 4 < (state (natParams a g θ ζ s K) (L + j)).E
  linarith
/-- Existence of the uniform witness required by the earlier obstruction module. -/
theorem exists_uniform_contraction_of_longStay {g s : ℝ}
    (hg : 0 < g) (hg1 : g < 1) (hs : 1 < s)
    (hlong : longStayPenalty g s < 1 - g) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ {X : ℝ}, 0 < X → g * phi s X ≤ ρ * X := by
  have hmargin := longStayMargin_pos hlong
  refine ⟨longStayRho g s, longStayRho_pos hg,
    longStayRho_lt_one hg1 hmargin, ?_⟩
  intro X hX
  exact g_phi_le_longStayRho_mul hg hs hmargin hX
/-- **The note's explicit long-stay inequality implies unbounded mean wait.** -/
theorem exists_meanWait_gt_of_longStay {a g θ ζ s : ℝ}
    (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 1 < s)
    (hlong : longStayPenalty g s < 1 - g) :
    ∀ B : ℝ, ∃ (b n : ℕ), B < meanWait (natParams a g θ ζ s b) n := by
  have hmargin := longStayMargin_pos hlong
  apply exists_meanWait_gt_of_uniform_long (ρ := longStayRho g s)
    ha ha1 hg hg1 hθ hζ hs (longStayRho_pos hg) (longStayRho_lt_one hg1 hmargin)
  intro X hX
  exact g_phi_le_longStayRho_mul hg hs hmargin hX
/-- A convergent sequence cannot eventually dominate a sequence tending to infinity. -/
theorem not_eventually_le_of_tendsto_atTop_of_tendsto_nhds
    {x y : ℕ → ℝ} {l : ℝ} (hx : Tendsto x atTop atTop)
    (hy : Tendsto y atTop (𝓝 l)) : ¬ ∀ᶠ b in atTop, x b ≤ y b := by
  intro h
  exact not_tendsto_atTop_of_tendsto_nhds hy (tendsto_atTop_mono' atTop h hx)
/-- **No exponential lower bound holds at a fixed horizon.**  The actual waits
converge as the bit count grows, while `c * (2^k)^b` tends to infinity. -/
theorem not_eventually_exponential_lower_bound_fixed_horizon
    {a g θ ζ s k c : ℝ} (ha : 0 < a) (ha1 : a < 1) (hg : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hζ : 0 < ζ) (hs : 0 < s) (hk : 0 < k) (hc : 0 < c) (n : ℕ) :
    ¬ ∀ᶠ b : ℕ in atTop,
      c * (2 : ℝ) ^ (k * (b : ℝ)) ≤ meanWait (natParams a g θ ζ s b) n := by
  apply not_eventually_le_of_tendsto_atTop_of_tendsto_nhds
    (l := limitE a g θ s n)
  · have h := (tendsto_pow_atTop_atTop_of_one_lt
      (Real.one_lt_rpow one_lt_two hk)).const_mul_atTop hc
    apply h.congr'
    filter_upwards [] with b
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  · exact tendsto_state_E ha ha1 hg hg1 hθ hζ hs n
/-- **Rate-and-stay form of the long-stay obstruction.**  The hypothesis is
exactly `g^s (s-1)^(s-1) / s^s < 1-g`, with `g^s` written as an exponential.
No exponential growth rate in the bit count is asserted. -/
theorem exists_meanWait_rate_gt_of_longStay {β η ζ ωH ωr d : ℝ}
    (hη : 0 < η) (hζ : 0 < ζ)
    (hωH : 0 < ωH) (hωr : 0 < ωr) (hd : 0 < d) (hβη : η < β)
    (hlong : Real.exp (-(ωr * d) * (β / η)) *
        ((β / η) - 1) ^ ((β / η) - 1) / (β / η) ^ (β / η) <
      1 - Real.exp (-(ωr * d))) :
    ∀ B : ℝ, ∃ (b n : ℕ),
      B < meanWait (rateParams β η ζ ωH ωr d (b : ℝ)) n := by
  have hβ : 0 < β := hη.trans hβη
  obtain ⟨ha, ha1, hg, hg1, hθ, _, _, _⟩ :=
    rateParams_valid (b := (0 : ℝ)) hβ hη hζ hωH hωr hd
  have hs : 1 < β / η := (one_lt_div hη).2 hβη
  have hlong' : longStayPenalty (Real.exp (-(ωr * d))) (β / η) <
      1 - Real.exp (-(ωr * d)) := by
    unfold longStayPenalty
    rw [Real.exp_mul] at hlong
    exact hlong
  intro B
  obtain ⟨b, n, hn⟩ := exists_meanWait_gt_of_longStay
    ha ha1 hg hg1 hθ hζ hs hlong' B
  refine ⟨b, n, ?_⟩
  simpa [rateParams, bitParams, natParams, Real.rpow_natCast] using hn
/-- A small checked case: at `g = 1/2` and `s = 2`, the margin is `7/16`. -/
theorem longStayMargin_half_two : 0 < longStayMargin (1 / 2) 2 := by norm_num [longStayMargin, longStayPenalty, Real.rpow_natCast]
/-- The explicit contraction factor in that small case is `25/32`. -/
theorem longStayRho_half_two : longStayRho (1 / 2) 2 = 25 / 32 := by norm_num [longStayRho, longStayMargin, longStayPenalty, Real.rpow_natCast]
end SafeAgents.TwoRates.RoughSoftWaitContraction
