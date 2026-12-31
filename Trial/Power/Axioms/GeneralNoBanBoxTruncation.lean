import Trial.Power.Axioms.UniformDiscountStockTruncation

/-!
# Uniform sharp-rate truncation throughout the general strict-no-ban regime

The merged discount-stock box `UniformDiscountStockTruncation` restricts the
count discount to `a ∈ [1/2, 3/4]` and the exponent to `θ ∈ [1/2, 1]`.
Here the cap `a ≤ 3/4` and the lower bound `θ ≥ 1/2` are both dropped: on the
whole strict-no-ban region `a + g * a^(θ + 1) < 1` with arbitrary `0 < a < 1`,
`0 < g ≤ 1/16`, `0 < θ ≤ 1` and `R ≥ 1`, a single geometric bound with the
explicit constant `8 / 9` and ratio `1 / 4` holds on horizon `N + 1`.

The key observation is that at zero ban the tail multiplier is dominated by the
geometric ratio: `(1 - a) * c₀ ≤ k` (where `k = g^(1/(θ+1))`), because
`(1 - a) * c₀ = g^(1/(θ+1)) * (1 - a)^(θ/(θ+1))` and `1 - a ≤ 1`.  Hence the
argument of the `θ = 1` no-ban box carries over with exponent `θ + 1` and the
uniform Lipschitz estimate for `x ↦ x^(θ + 1)` on `[1, 4/3]`.
-/

namespace SafeAgents.TwoRates.GeneralNoBanBox

open SafeAgents.TwoRates
open SafeAgents.TwoRates.NoBanDiscountStock

/-- For exponent `α ≥ 1`, `x ↦ x^α` is Lipschitz on `[1, M]` with constant
`α * M^(α - 1)`.  This is the one-sided version of
`rpow_sub_le_of_one_le` with the additive `1` removed, which is possible
because the derivative exponent `α - 1` is nonnegative. -/
theorem rpow_sub_le_mul_rpow_of_one_le {α x y M : ℝ} (hα : 1 ≤ α) (hx : 1 ≤ x)
    (hxy : x ≤ y) (hyM : y ≤ M) :
    y ^ α - x ^ α ≤ α * M ^ (α - 1) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hMpos : 0 < M := hxpos.trans_le (hxy.trans hyM)
  let f : ℝ → ℝ := fun t => t ^ α
  have hcont : ContinuousOn f (Set.Icc x y) := by
    apply ContinuousOn.rpow_const continuousOn_id
    intro t ht
    exact Or.inl (ne_of_gt (hxpos.trans_le ht.1))
  have hderiv : ∀ t ∈ Set.Ioo x y, HasDerivAt f (α * t ^ (α - 1)) t := by
    intro t ht
    exact Real.hasDerivAt_rpow_const (Or.inl (hxpos.trans ht.1).ne')
  obtain ⟨c, hc, hcderiv⟩ := exists_hasDerivAt_eq_slope f
    (fun t => α * t ^ (α - 1)) hlt hcont hderiv
  have hc1 : 1 ≤ c := hx.trans hc.1.le
  have hcM : c ≤ M := hc.2.le.trans hyM
  have hxypos : 0 < y - x := sub_pos.2 hlt
  have hslope : y ^ α - x ^ α = α * c ^ (α - 1) * (y - x) := by
    have h := hcderiv
    rw [eq_div_iff hxypos.ne'] at h
    dsimp [f] at h
    linarith
  have hcpow : c ^ (α - 1) ≤ M ^ (α - 1) :=
    Real.rpow_le_rpow (zero_le_one.trans hc1) hcM (sub_nonneg.mpr hα)
  rw [hslope]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcpow (zero_le_one.trans hα)) hxypos.le

/-- The strict no-ban inequality implies `a < 1`. -/
theorem lt_one_of_strict_noBan_general {a g θ : ℝ} (ha0 : 0 < a) (hg0 : 0 < g)
    (hcond : a + g * a ^ (θ + 1) < 1) : a < 1 := by
  have hpos : 0 < g * a ^ (θ + 1) :=
    mul_pos hg0 (Real.rpow_pos_of_pos ha0 _)
  linarith

/-- At zero ban and positive exponent, the tail multiplier `(1 - a) * c₀` is at
most the geometric ratio `k = g^(1/(θ+1))`. -/
theorem tailMultiplier_le_roundK {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hθ : 0 < θ) :
    (1 - a) * roundC0 a g θ ≤ roundK g θ := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have he : 1 - 1 / (θ + 1) = θ / (θ + 1) := by
    field_simp
    ring
  have hpow : (1 - a) / (1 - a) ^ (1 / (θ + 1)) = (1 - a) ^ (θ / (θ + 1)) := by
    have hsub := Real.rpow_sub h1a (1 : ℝ) (1 / (θ + 1))
    rw [Real.rpow_one, he] at hsub
    exact hsub.symm
  have hle1 : (1 - a) ^ (θ / (θ + 1)) ≤ 1 := by
    apply Real.rpow_le_one h1a.le (by linarith)
    positivity
  have hmul : (1 - a) * ((g / (1 - a)) ^ (1 / (θ + 1))) =
      ((1 - a) / (1 - a) ^ (1 / (θ + 1))) * g ^ (1 / (θ + 1)) := by
    rw [Real.div_rpow hg0.le h1a.le]
    ring
  unfold roundC0 roundK
  rw [hmul, hpow]
  calc
    (1 - a) ^ (θ / (θ + 1)) * g ^ (1 / (θ + 1))
        ≤ 1 * g ^ (1 / (θ + 1)) := by
      apply mul_le_mul_of_nonneg_right hle1
      exact (Real.rpow_pos_of_pos hg0 _).le
    _ = g ^ (1 / (θ + 1)) := one_mul _

/-- On `0 < θ ≤ 1` and `g ≤ 1/16` the tail multiplier is at most one quarter. -/
theorem tailMultiplier_le_quarter_general {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g ≤ 1 / 16) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (1 - a) * roundC0 a g θ ≤ 1 / 4 := by
  exact (tailMultiplier_le_roundK ha0 ha1 hg0 hθ0).trans
    (roundK_le_quarter_of_discount_mem hg0 hg1 hθ0 hθ1)

/-- **Uniform sharp-rate truncation throughout the general strict-no-ban
regime.**  On horizon `N + 1`, the explicit bound `(14 / 9) * (1 / 4)^N` holds
for every `0 < a < 1`, `0 < g ≤ 1 / 16`, `0 < θ ≤ 1`, `R ≥ 1` with
`a + g * a^(θ + 1) < 1`. -/
theorem roundOptimalLossInf_sub_roundOptimalLoss_le_general_noBan_box
    {N : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (hg0 : 0 < g) (hg1 : g ≤ 1 / 16)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hcond : a + g * a ^ (θ + 1) < 1)
    (hR0 : 1 ≤ R) :
    roundOptimalLossInf a g θ R - roundOptimalLoss (N + 1) a g θ R ≤
      (8 / 9 : ℝ) * (1 / 4 : ℝ) ^ N := by
  have ha1 : a < 1 := lt_one_of_strict_noBan_general ha0 hg0 hcond
  have hg1' : g < 1 := by linarith
  have hR : 0 < R := by linarith
  have hθpos : 0 < θ + 1 := by linarith
  let k := roundK g θ
  let T := (1 - a) * roundC0 a g θ
  let D := roundDInf a g θ
  let E := roundD (N + 1) a g θ
  have hk0 : 0 < k := by
    dsimp [k]
    exact roundK_pos hg0
  have hk1 : k ≤ 1 / 4 := by
    dsimp [k]
    exact roundK_le_quarter_of_discount_mem hg0 hg1 hθ0 hθ1
  have hkden : 0 < 1 - k := by linarith
  have hT0 : 0 ≤ T := by
    dsimp [T]
    exact mul_nonneg (by linarith) (roundC0_pos ha1 hg0).le
  have hTlek : T ≤ k := by
    dsimp [T, k]
    exact tailMultiplier_le_roundK ha0 ha1 hg0 hθ0
  have hDform : D = 1 + T / (1 - k) := by
    dsimp [D, T, k]
    unfold roundDInf
    ring
  have hEform : E = 1 + T * geomSum k N := by
    dsimp [E, T, k]
    exact roundD_succ_eq_one_add_mul_geomSum N a g θ
  have hD0 : 1 ≤ D := by
    rw [hDform]
    have hnonneg : 0 ≤ T / (1 - k) := div_nonneg hT0 hkden.le
    linarith
  have hfrac : T / (1 - k) ≤ 1 / 3 := by
    rw [div_le_iff₀ hkden]
    nlinarith [hTlek, hk1]
  have hDle : D ≤ 4 / 3 := by
    rw [hDform]
    linarith
  have hE1 : 1 ≤ E := by
    rw [hEform]
    have hnonneg : 0 ≤ T * geomSum k N :=
      mul_nonneg hT0 (geomSum_nonneg hk0.le N)
    linarith
  have hgap : D - E = T * (k ^ N / (1 - k)) := by
    dsimp [D, E, T, k]
    exact roundDInf_sub_roundD_succ hg0 hg1' hθ0 N
  have hgap0 : 0 ≤ D - E := by
    rw [hgap]
    exact mul_nonneg hT0 (div_nonneg (pow_nonneg hk0.le N) hkden.le)
  have hED : E ≤ D := by linarith
  have hgaple : D - E ≤ (1 / 3 : ℝ) * k ^ N := by
    rw [hgap]
    calc
      T * (k ^ N / (1 - k)) = (T / (1 - k)) * k ^ N := by ring
      _ ≤ (1 / 3) * k ^ N :=
        mul_le_mul_of_nonneg_right hfrac (pow_nonneg hk0.le N)
  have hEpow : E ^ (θ + 1) ≤ D ^ (θ + 1) := by
    apply Real.rpow_le_rpow (zero_le_one.trans hE1) hED
    linarith
  have hdiff0 : 0 ≤ D ^ (θ + 1) - E ^ (θ + 1) := sub_nonneg.mpr hEpow
  have hlip := rpow_sub_le_mul_rpow_of_one_le (α := θ + 1) (x := E) (y := D)
    (M := 4 / 3) (by linarith) hE1 hED hDle
  have hlip' : D ^ (θ + 1) - E ^ (θ + 1) ≤
      (θ + 1) * (4 / 3 : ℝ) ^ θ * (D - E) := by
    simpa only [add_sub_cancel_right] using hlip
  have h43 : (4 / 3 : ℝ) ^ θ ≤ 4 / 3 := by
    have h := Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 4 / 3) hθ1
    simpa only [Real.rpow_one] using h
  have hcoef : (θ + 1) * (4 / 3 : ℝ) ^ θ ≤ 8 / 3 := by
    have h1 : θ + 1 ≤ 2 := by linarith
    have h43nonneg : 0 ≤ (4 / 3 : ℝ) ^ θ :=
      Real.rpow_nonneg (by norm_num) θ
    have := mul_le_mul h1 h43 h43nonneg (by norm_num)
    norm_num at this ⊢
    linarith
  have hpowdiff : D ^ (θ + 1) - E ^ (θ + 1) ≤
      (8 / 9 : ℝ) * k ^ N := by
    calc
      D ^ (θ + 1) - E ^ (θ + 1) ≤
          (θ + 1) * (4 / 3 : ℝ) ^ θ * (D - E) := hlip'
      _ ≤ (8 / 3) * (D - E) :=
        mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hED)
      _ ≤ (8 / 3) * ((1 / 3) * k ^ N) :=
        mul_le_mul_of_nonneg_left hgaple (by norm_num)
      _ = (8 / 9) * k ^ N := by ring
  have hRfac : R ^ (-θ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hR0 (by linarith)
  rw [roundOptimalLossInf_sub_roundOptimalLoss_eq_of_strict_noBan
    ha0 ha1 hg0 hg1' hθ0 hR (by omega) hcond]
  calc
    R ^ (-θ) * (D ^ (θ + 1) - E ^ (θ + 1))
        ≤ 1 * ((8 / 9) * k ^ N) :=
      mul_le_mul hRfac hpowdiff hdiff0 zero_le_one
    _ = (8 / 9) * k ^ N := one_mul _
    _ ≤ (8 / 9) * (1 / 4 : ℝ) ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0.le hk1 N) (by norm_num)

/-- The same bound on the absolute distance, written with the horizon `K ≥ 1`
as `(32 / 9) * (1 / 4)^K`. -/
theorem dist_roundOptimalLoss_le_general_noBan_box
    {K : ℕ} {a g θ R : ℝ}
    (ha0 : 0 < a) (hg0 : 0 < g) (hg1 : g ≤ 1 / 16)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hcond : a + g * a ^ (θ + 1) < 1)
    (hR0 : 1 ≤ R) (hK : 1 ≤ K) :
    dist (roundOptimalLoss K a g θ R) (roundOptimalLossInf a g θ R) ≤
      (32 / 9 : ℝ) * (1 / 4 : ℝ) ^ K := by
  have ha1 : a < 1 := lt_one_of_strict_noBan_general ha0 hg0 hcond
  have hg1' : g < 1 := by linarith
  have hR : 0 < R := by linarith
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hfin : roundOptimalLoss (N + 1) a g θ R ≤ roundOptimalLossInf a g θ R :=
    roundOptimalLoss_le_roundOptimalLossInf ha0 ha1 hg0 hg1' hθ0 hR (by omega)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hfin)]
  have h := roundOptimalLossInf_sub_roundOptimalLoss_le_general_noBan_box
    (N := N) ha0 hg0 hg1 hθ0 hθ1 hcond hR0
  rw [pow_succ]
  have h2 : (32 / 9 : ℝ) * ((1 / 4) ^ N * (1 / 4)) = (8 / 9 : ℝ) * (1 / 4) ^ N := by
    ring
  rw [h2]
  simpa only [neg_sub] using h

end SafeAgents.TwoRates.GeneralNoBanBox
