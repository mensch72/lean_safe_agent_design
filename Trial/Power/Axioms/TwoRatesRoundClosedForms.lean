import Trial.Power.Axioms.TwoRatesChoice

/-!
# Closed forms for the two-rates round candidates
-/

namespace SafeAgents

namespace TwoRates

open Finset

/-- `g * k^(−θ) = k` when `k^(θ+1) = g`. -/
theorem mul_roundK_neg_pow {g θ : ℝ} (hg0 : 0 < g) (hθ : 0 < θ) :
    g * roundK g θ ^ (-θ) = roundK g θ := by
  have hk : 0 < roundK g θ := roundK_pos hg0
  calc
    g * roundK g θ ^ (-θ) = roundK g θ ^ (θ + 1) * roundK g θ ^ (-θ) := by
      rw [roundK_pow hg0 hθ]
    _ = roundK g θ ^ ((θ + 1) + (-θ)) := by
      rw [← Real.rpow_add hk]
    _ = roundK g θ := by
      have h : θ + 1 + -θ = 1 := by ring
      rw [h, Real.rpow_one]

/-- The ratio of a tail term in the no-ban candidate. -/
theorem roundCandV_term_tail {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) {t : ℕ} (ht1 : 1 ≤ t) (htK : t < K) :
    g ^ t * roundCandV K a g θ R t ^ (-θ) =
      (1 - a) * roundC0 a g θ * (R / roundD K a g θ) ^ (-θ) *
        roundK g θ ^ (t - 1) := by
  set V := roundCandV K a g θ R with hV
  have hK : 0 < K := by omega
  have hC : 0 < R / roundD K a g θ :=
    div_pos hR (roundD_pos ha0 ha1 hg0)
  have hVt : 0 < V t := roundCandV_pos ha0 ha1 hg0 hR htK
  have hV0 : V 0 = R / roundD K a g θ := by
    rw [hV, roundCandV_zero_date a g θ R hK]
  have hLam := roundCandV_lambda (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hθ hR ht1 htK
  have hpow : V t ^ (-θ) = V t ^ (-(θ + 1)) * V t := by
    rw [show (-θ : ℝ) = (-(θ + 1)) + 1 by ring, Real.rpow_add hVt, Real.rpow_one]
  have hLam' : g ^ t * V t ^ (-(θ + 1)) = (1 - a) * V 0 ^ (-(θ + 1)) := by
    rw [hV]
    exact hLam
  rw [hpow, ← mul_assoc, hLam', hV0, hV]
  rw [roundCandV_of_pos (K := K) (a := a) (g := g) (θ := θ) (R := R)
    htK (by omega : t ≠ 0)]
  have hCpow : (R / roundD K a g θ) ^ (-(θ + 1)) * (R / roundD K a g θ) =
      (R / roundD K a g θ) ^ (-θ) := by
    rw [show (-θ : ℝ) = (-(θ + 1)) + 1 by ring, Real.rpow_add hC, Real.rpow_one]
  calc
    (1 - a) * (R / roundD K a g θ) ^ (-(θ + 1)) *
        (roundC0 a g θ * (R / roundD K a g θ) * roundK g θ ^ (t - 1))
        = (1 - a) * roundC0 a g θ *
            ((R / roundD K a g θ) ^ (-(θ + 1)) * (R / roundD K a g θ)) *
            roundK g θ ^ (t - 1) := by ring
    _ = (1 - a) * roundC0 a g θ * (R / roundD K a g θ) ^ (-θ) *
          roundK g θ ^ (t - 1) := by rw [hCpow]

/-- **Closed form of the no-ban candidate loss**:
`roundLoss g θ K (roundCandV K a g θ R)
 = (R / roundD K a g θ)^(−θ) * roundD K a g θ`. -/
theorem roundLoss_roundCandV {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) :
    roundLoss g θ K (roundCandV K a g θ R) =
      (R / roundD K a g θ) ^ (-θ) * roundD K a g θ := by
  set V := roundCandV K a g θ R with hV
  have hC : 0 < R / roundD K a g θ :=
    div_pos hR (roundD_pos ha0 ha1 hg0)
  have hK' : K = (K - 1) + 1 := by omega
  have hsum : roundLoss g θ K V =
      (∑ t ∈ Finset.range (K - 1), g ^ (t + 1) * V (t + 1) ^ (-θ)) +
        g ^ 0 * V 0 ^ (-θ) := by
    unfold roundLoss
    conv_lhs => rw [hK']
    exact Finset.sum_range_succ' (fun t => g ^ t * V t ^ (-θ)) (K - 1)
  have htail : (∑ t ∈ Finset.range (K - 1), g ^ (t + 1) * V (t + 1) ^ (-θ)) =
      (1 - a) * roundC0 a g θ * (R / roundD K a g θ) ^ (-θ) *
        geomSum (roundK g θ) (K - 1) := by
    have hterm : ∀ t ∈ Finset.range (K - 1),
        g ^ (t + 1) * V (t + 1) ^ (-θ) =
          (1 - a) * roundC0 a g θ * (R / roundD K a g θ) ^ (-θ) *
            roundK g θ ^ t := by
      intro t ht
      have htK : t + 1 < K := by have := Finset.mem_range.mp ht; omega
      have h := roundCandV_term_tail (K := K) (a := a) (g := g) (θ := θ) (R := R)
        ha0 ha1 hg0 hθ hR (by omega : 1 ≤ t + 1) htK
      simpa [show t + 1 - 1 = t by omega] using h
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geomSum]
  have hV0 : V 0 = R / roundD K a g θ := by
    rw [hV, roundCandV_zero_date a g θ R hK]
  rw [hsum, htail, hV0]
  simp only [pow_zero, one_mul]
  unfold roundD
  ring

/-- The no-ban closed form written with the exponent `θ + 1` on `roundD`. -/
theorem roundLoss_roundCandV_eq_rpow {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) :
    roundLoss g θ K (roundCandV K a g θ R) =
      R ^ (-θ) * roundD K a g θ ^ (θ + 1) := by
  rw [roundLoss_roundCandV ha0 ha1 hg0 hθ hR hK]
  have hD : 0 < roundD K a g θ := roundD_pos ha0 ha1 hg0
  have hRpow : 0 < R ^ θ := Real.rpow_pos_of_pos hR θ
  have hDpow : 0 < roundD K a g θ ^ θ := Real.rpow_pos_of_pos hD θ
  calc
    (R / roundD K a g θ) ^ (-θ) * roundD K a g θ =
        (R ^ (-θ) / roundD K a g θ ^ (-θ)) * roundD K a g θ := by
      rw [Real.div_rpow hR.le hD.le]
    _ = (R ^ θ)⁻¹ / (roundD K a g θ ^ θ)⁻¹ * roundD K a g θ := by
      rw [Real.rpow_neg hR.le, Real.rpow_neg hD.le]
    _ = (R ^ θ)⁻¹ * roundD K a g θ ^ θ * roundD K a g θ := by
      field_simp [hRpow.ne', hDpow.ne']
    _ = R ^ (-θ) * (roundD K a g θ ^ θ * roundD K a g θ) := by
      rw [Real.rpow_neg hR.le]
      ring
    _ = R ^ (-θ) * roundD K a g θ ^ (θ + 1) := by
      rw [Real.rpow_add_one hD.ne' θ]

/-- A finite geometric sum in quotient form, for ratio different from `1`. -/
theorem geomSum_eq_div {r : ℝ} (hr : r ≠ 1) (N : ℕ) :
    geomSum r N = (1 - r ^ N) / (1 - r) := by
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [eq_div_iff hden]
  calc
    geomSum r N * (1 - r) = (1 - r) * geomSum r N := by ring
    _ = 1 - r ^ N := geomSum_mul_one_sub r N

/-- The no-ban normalisation `roundD` in closed rational form:
`1 + (1 − a) c0 (1 − k^(K−1))/(1 − k)`. -/
theorem roundD_eq_closed {K : ℕ} {a g θ : ℝ} (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) :
    roundD K a g θ =
      1 + (1 - a) * roundC0 a g θ *
        ((1 - roundK g θ ^ (K - 1)) / (1 - roundK g θ)) := by
  unfold roundD
  have hk : roundK g θ ≠ 1 := ne_of_lt (roundK_lt_one hg0 hg1 hθ)
  rw [geomSum_eq_div hk (K - 1)]

/-- **Closed form of the no-ban candidate loss with the rational geometric sum**. -/
theorem roundLoss_roundCandV_closed {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) :
    roundLoss g θ K (roundCandV K a g θ R) =
      (R / (1 + (1 - a) * roundC0 a g θ *
          ((1 - roundK g θ ^ (K - 1)) / (1 - roundK g θ)))) ^ (-θ) *
        (1 + (1 - a) * roundC0 a g θ *
          ((1 - roundK g θ ^ (K - 1)) / (1 - roundK g θ))) := by
  rw [roundLoss_roundCandV ha0 ha1 hg0 hθ hR hK, roundD_eq_closed hg0 hg1 hθ]

/-- **Closed form of the no-ban candidate long-term power**. -/
theorem roundL_roundCandV {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) (hK : 0 < K) :
    roundL g θ K (roundCandV K a g θ R) =
      θ * Real.logb 2 R - (θ + 1) * Real.logb 2 (roundD K a g θ) := by
  rw [roundL, roundLoss_roundCandV_eq_rpow ha0 ha1 hg0 hθ hR hK]
  have hD : 0 < roundD K a g θ := roundD_pos ha0 ha1 hg0
  have hx : R ^ (-θ) ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hy : roundD K a g θ ^ (θ + 1) ≠ 0 := (Real.rpow_pos_of_pos hD _).ne'
  rw [Real.logb_mul hx hy,
    Real.logb_rpow_eq_mul_logb_of_pos hR,
    Real.logb_rpow_eq_mul_logb_of_pos hD]
  ring

/-- The no-ban candidate has positive loss. -/
theorem roundLoss_roundCandV_pos {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hR : 0 < R) (hK : 0 < K) :
    0 < roundLoss g θ K (roundCandV K a g θ R) :=
  roundLoss_pos hg0 hK (fun _ ht => roundCandV_pos ha0 ha1 hg0 hR ht)

/-- In two rounds the no-ban loss is `(R/D)^(−θ) D` with `D = 1 + (1 − a) c0`. -/
theorem roundLoss_roundCandV_two {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    roundLoss g θ 2 (roundCandV 2 a g θ R) =
      (R / (1 + (1 - a) * roundC0 a g θ)) ^ (-θ) *
        (1 + (1 - a) * roundC0 a g θ) := by
  have hD : roundD 2 a g θ = 1 + (1 - a) * roundC0 a g θ := by
    unfold roundD geomSum
    norm_num
  rw [roundLoss_roundCandV ha0 ha1 hg0 hθ hR (by norm_num), hD]

/-- In one round the no-ban power is `θ logb 2 R`. -/
theorem roundL_roundCandV_one {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    roundL g θ 1 (roundCandV 1 a g θ R) = θ * Real.logb 2 R := by
  have hD : roundD 1 a g θ = 1 := by
    unfold roundD geomSum
    simp
  rw [roundL_roundCandV ha0 ha1 hg0 hθ hR (by norm_num), hD]
  simp

/-- In two rounds the no-ban power is
`θ logb 2 R − (θ + 1) logb 2 (1 + (1 − a) c0)`. -/
theorem roundL_roundCandV_two {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) :
    roundL g θ 2 (roundCandV 2 a g θ R) =
      θ * Real.logb 2 R -
        (θ + 1) * Real.logb 2 (1 + (1 - a) * roundC0 a g θ) := by
  have hD : roundD 2 a g θ = 1 + (1 - a) * roundC0 a g θ := by
    unfold roundD geomSum
    norm_num
  rw [roundL_roundCandV ha0 ha1 hg0 hθ hR (by norm_num), hD]

/-! ### The initial-ban candidate -/

/-- A prefix term of the ban candidate is a geometric term in `g * a^θ`. -/
theorem roundBan_prefix_term_ratio {a g θ : ℝ} (ha0 : 0 < a) {s t : ℕ} (hts : t ≤ s) :
    g ^ t * (a ^ (s - t)) ^ (-θ) =
      (a ^ s) ^ (-θ) * (g * a ^ θ) ^ t := by
  have hpow1 : (a ^ (s - t)) ^ (-θ) = a ^ (((s - t : ℕ) : ℝ) * (-θ)) := by
    rw [← Real.rpow_natCast_mul ha0.le (s - t) (-θ)]
  have hpow2 : (a ^ s) ^ (-θ) = a ^ ((s : ℝ) * (-θ)) := by
    rw [← Real.rpow_natCast_mul ha0.le s (-θ)]
  have hpow3 : (a ^ θ) ^ t = a ^ (θ * (t : ℝ)) := by
    rw [← Real.rpow_mul_natCast ha0.le θ t]
  have hexp : ((s - t : ℕ) : ℝ) * (-θ) = (s : ℝ) * (-θ) + θ * (t : ℝ) := by
    rw [Nat.cast_sub hts]
    ring
  have hcomb : a ^ ((s : ℝ) * (-θ)) * a ^ (θ * (t : ℝ)) =
      a ^ (((s - t : ℕ) : ℝ) * (-θ)) := by
    rw [← Real.rpow_add ha0, ← hexp]
  rw [hpow1, hpow2, mul_pow, hpow3, ← hcomb]
  ring

/-- A prefix date `t ≤ s` of the ban candidate contributes
`C^(−θ) (a^s)^(−θ) (g a^θ)^t` to the loss. -/
theorem roundBanCandV_term_prefix {K s : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hR : 0 < R) (_hsK : s < K) {t : ℕ} (htK : t < K) (hts : t ≤ s) :
    g ^ t * roundBanCandV K a g θ R s t ^ (-θ) =
      (R / roundPeakD K a g θ s) ^ (-θ) * (a ^ s) ^ (-θ) * (g * a ^ θ) ^ t := by
  have hD := roundPeakD_pos (K := K) (θ := θ) ha0 ha1 hg0 s
  have hC : 0 < R / roundPeakD K a g θ s := div_pos hR hD
  have hV := roundBanCandV_of_ban (K := K) a g θ R s htK hts
  have hprod : (a ^ (s - t) * (R / roundPeakD K a g θ s)) ^ (-θ) =
      (a ^ (s - t)) ^ (-θ) * (R / roundPeakD K a g θ s) ^ (-θ) :=
    Real.mul_rpow (pow_pos ha0 _).le hC.le
  rw [hV, hprod]
  calc
    g ^ t * ((a ^ (s - t)) ^ (-θ) * (R / roundPeakD K a g θ s) ^ (-θ)) =
        (g ^ t * (a ^ (s - t)) ^ (-θ)) *
          (R / roundPeakD K a g θ s) ^ (-θ) := by ring
    _ = ((a ^ s) ^ (-θ) * (g * a ^ θ) ^ t) *
          (R / roundPeakD K a g θ s) ^ (-θ) := by
      rw [roundBan_prefix_term_ratio (a := a) (g := g) (θ := θ) ha0 hts]
    _ = (R / roundPeakD K a g θ s) ^ (-θ) * (a ^ s) ^ (-θ) *
          (g * a ^ θ) ^ t := by ring

/-- A tail date `s + 1 + j` (`j < K − s − 1`) of the ban candidate contributes
`C^(−θ) g^(s+1) ρ^(−θ) k^j` to the loss. -/
theorem roundBanCandV_term_tail {K s j : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) (hsK : s < K)
    (hj : j < K - s - 1) :
    g ^ (s + 1 + j) * roundBanCandV K a g θ R s (s + 1 + j) ^ (-θ) =
      (R / roundPeakD K a g θ s) ^ (-θ) * g ^ (s + 1) *
        (roundBanRho a g θ s) ^ (-θ) * roundK g θ ^ j := by
  have hD := roundPeakD_pos (K := K) (θ := θ) ha0 ha1 hg0 s
  have hC : 0 < R / roundPeakD K a g θ s := div_pos hR hD
  have hρ : 0 < roundBanRho a g θ s := roundBanRho_pos (θ := θ) ha0 ha1 hg0 s
  have hk : 0 < roundK g θ := roundK_pos hg0
  have htK : s + 1 + j < K := by omega
  have hst : s < s + 1 + j := by omega
  have hV := roundBanCandV_of_tail (K := K) a g θ R s htK hst
  have hexp : s + 1 + j - s - 1 = j := by omega
  have hprod1 : (roundBanRho a g θ s * (R / roundPeakD K a g θ s)) ^ (-θ) =
      (roundBanRho a g θ s) ^ (-θ) * (R / roundPeakD K a g θ s) ^ (-θ) :=
    Real.mul_rpow hρ.le hC.le
  have hprod2 : (roundBanRho a g θ s * (R / roundPeakD K a g θ s) *
        roundK g θ ^ j) ^ (-θ) =
      (roundBanRho a g θ s * (R / roundPeakD K a g θ s)) ^ (-θ) *
        (roundK g θ ^ j) ^ (-θ) :=
    Real.mul_rpow (mul_pos hρ hC).le (pow_pos hk j).le
  have hpk : (roundK g θ ^ j) ^ (-θ) = (roundK g θ ^ (-θ)) ^ j := by
    rw [← Real.rpow_natCast_mul hk.le j (-θ)]
    have hcomm : (j : ℝ) * (-θ) = (-θ) * (j : ℝ) := by ring
    rw [hcomm, Real.rpow_mul_natCast hk.le (-θ) j]
  have hgj : g ^ j * (roundK g θ ^ (-θ)) ^ j = roundK g θ ^ j := by
    rw [← mul_pow, mul_roundK_neg_pow hg0 hθ]
  rw [hV, hexp]
  calc
    g ^ (s + 1 + j) *
        (roundBanRho a g θ s * (R / roundPeakD K a g θ s) * roundK g θ ^ j) ^ (-θ) =
        (g ^ (s + 1) * g ^ j) *
          (((R / roundPeakD K a g θ s) ^ (-θ) *
            (roundBanRho a g θ s) ^ (-θ)) * (roundK g θ ^ (-θ)) ^ j) := by
      rw [pow_add, hprod2, hprod1, hpk]
      ring
    _ = (R / roundPeakD K a g θ s) ^ (-θ) * g ^ (s + 1) *
          (roundBanRho a g θ s) ^ (-θ) *
            (g ^ j * (roundK g θ ^ (-θ)) ^ j) := by ring
    _ = (R / roundPeakD K a g θ s) ^ (-θ) * g ^ (s + 1) *
          (roundBanRho a g θ s) ^ (-θ) * roundK g θ ^ j := by rw [hgj]

/-- **Closed form of the ban candidate loss** as two geometric blocks:
the prefix in ratio `g a^θ` and the tail in ratio `roundK g θ`. -/
theorem roundLoss_roundBanCandV {K s : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) (hsK : s < K) :
    roundLoss g θ K (roundBanCandV K a g θ R s) =
      (R / roundPeakD K a g θ s) ^ (-θ) *
        ((a ^ s) ^ (-θ) * geomSum (g * a ^ θ) (s + 1) +
          g ^ (s + 1) * (roundBanRho a g θ s) ^ (-θ) *
            geomSum (roundK g θ) (K - s - 1)) := by
  set V := roundBanCandV K a g θ R s with hV
  set C := R / roundPeakD K a g θ s with hCdef
  set ρ := roundBanRho a g θ s with hρdef
  set k := roundK g θ with hkdef
  set M := K - s - 1 with hM
  have hsplit : K = (s + 1) + M := by omega
  have hsum : roundLoss g θ K V =
      (∑ t ∈ Finset.range (s + 1), g ^ t * V t ^ (-θ)) +
        (∑ j ∈ Finset.range M, g ^ (s + 1 + j) * V (s + 1 + j) ^ (-θ)) := by
    unfold roundLoss
    conv_lhs => rw [hsplit]
    rw [Finset.sum_range_add]
  have hpre : (∑ t ∈ Finset.range (s + 1), g ^ t * V t ^ (-θ)) =
      (C ^ (-θ) * (a ^ s) ^ (-θ)) * geomSum (g * a ^ θ) (s + 1) := by
    have hterm : ∀ t ∈ Finset.range (s + 1),
        g ^ t * V t ^ (-θ) = (C ^ (-θ) * (a ^ s) ^ (-θ)) * (g * a ^ θ) ^ t := by
      intro t ht
      have hts : t ≤ s := by have := Finset.mem_range.mp ht; omega
      have htK : t < K := by omega
      have h := roundBanCandV_term_prefix (K := K) (s := s) (a := a) (g := g) (θ := θ)
        (R := R) ha0 ha1 hg0 hR hsK htK hts
      rw [hV]
      simpa [hCdef] using h
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geomSum]
  have htail : (∑ j ∈ Finset.range M, g ^ (s + 1 + j) * V (s + 1 + j) ^ (-θ)) =
      (C ^ (-θ) * g ^ (s + 1) * ρ ^ (-θ)) * geomSum k M := by
    have hterm : ∀ j ∈ Finset.range M,
        g ^ (s + 1 + j) * V (s + 1 + j) ^ (-θ) =
          (C ^ (-θ) * g ^ (s + 1) * ρ ^ (-θ)) * k ^ j := by
      intro j hj
      have hjM : j < K - s - 1 := by have := Finset.mem_range.mp hj; omega
      have h := roundBanCandV_term_tail (K := K) (s := s) (j := j) (a := a) (g := g)
        (θ := θ) (R := R) ha0 ha1 hg0 hθ hR hsK hjM
      rw [hV]
      simpa [hCdef, hρdef, hkdef] using h
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, geomSum]
  rw [hsum, hpre, htail]
  change (R / roundPeakD K a g θ s) ^ (-θ) * (a ^ s) ^ (-θ) *
      geomSum (g * a ^ θ) (s + 1) +
    (R / roundPeakD K a g θ s) ^ (-θ) * g ^ (s + 1) *
      (roundBanRho a g θ s) ^ (-θ) * geomSum (roundK g θ) (K - s - 1) = _
  ring

/-- The ban candidate has positive loss. -/
theorem roundLoss_roundBanCandV_pos {K s : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (_hθ : 0 < θ) (hR : 0 < R) (hsK : s < K) :
    0 < roundLoss g θ K (roundBanCandV K a g θ R s) :=
  roundLoss_pos hg0 (by omega) (fun t ht => roundBanCandV_pos ha0 ha1 hg0 hR s ht)

/-- **Closed form of the ban candidate long-term power**. -/
theorem roundL_roundBanCandV {K s : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hθ : 0 < θ) (hR : 0 < R) (hsK : s < K) :
    roundL g θ K (roundBanCandV K a g θ R s) =
      -Real.logb 2
        ((R / roundPeakD K a g θ s) ^ (-θ) *
          ((a ^ s) ^ (-θ) * geomSum (g * a ^ θ) (s + 1) +
            g ^ (s + 1) * (roundBanRho a g θ s) ^ (-θ) *
              geomSum (roundK g θ) (K - s - 1))) := by
  rw [roundL, roundLoss_roundBanCandV ha0 ha1 hg0 hθ hR hsK]

/-- The ban normalisation `roundPeakD` in closed rational form. -/
theorem roundPeakD_eq_closed {K : ℕ} {s : ℕ} {a g θ : ℝ} (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) :
    roundPeakD K a g θ s =
      1 + (1 - a) * roundBanRho a g θ s *
        ((1 - roundK g θ ^ (K - s - 1)) / (1 - roundK g θ)) := by
  unfold roundPeakD
  have hk : roundK g θ ≠ 1 := ne_of_lt (roundK_lt_one hg0 hg1 hθ)
  rw [geomSum_eq_div hk (K - s - 1)]

/-- `g a^θ < 1` under the discount signs `0 < g < 1`, `0 < a < 1`, `0 < θ`. -/
theorem mul_rpow_lt_one {a g θ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (_hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) : g * a ^ θ < 1 := by
  have haθ_pos : 0 < a ^ θ := Real.rpow_pos_of_pos ha0 θ
  have haθ_lt : a ^ θ < 1 := Real.rpow_lt_one ha0.le ha1 hθ
  have h1 : g * a ^ θ < 1 * a ^ θ := mul_lt_mul_of_pos_right hg1 haθ_pos
  linarith

/-- **Fully closed form of the ban candidate loss**, with the prefix ratio `g a^θ` and the
tail ratio `roundK g θ` both summed as `(1 − r^N)/(1 − r)`. -/
theorem roundLoss_roundBanCandV_closed {K s : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hsK : s < K) :
    roundLoss g θ K (roundBanCandV K a g θ R s) =
      (R / (1 + (1 - a) * roundBanRho a g θ s *
          ((1 - roundK g θ ^ (K - s - 1)) / (1 - roundK g θ)))) ^ (-θ) *
        ((a ^ s) ^ (-θ) *
            ((1 - (g * a ^ θ) ^ (s + 1)) / (1 - g * a ^ θ)) +
          g ^ (s + 1) * (roundBanRho a g θ s) ^ (-θ) *
            ((1 - roundK g θ ^ (K - s - 1)) / (1 - roundK g θ))) := by
  have hk : roundK g θ ≠ 1 := ne_of_lt (roundK_lt_one hg0 hg1 hθ)
  have hga : g * a ^ θ ≠ 1 := ne_of_lt (mul_rpow_lt_one ha0 ha1 hg0 hg1 hθ)
  rw [roundLoss_roundBanCandV ha0 ha1 hg0 hθ hR hsK,
    roundPeakD_eq_closed (K := K) (s := s) hg0 hg1 hθ,
    geomSum_eq_div hga (s + 1), geomSum_eq_div hk (K - s - 1)]

/-! ### Compatibility at `s = 0`, and the two-round ban plan -/

/-- At `s = 0` the first tail ratio is the no-ban first ratio `roundC0`. -/
theorem roundBanRho_zero {a g θ : ℝ} (_ha1 : a < 1) :
    roundBanRho a g θ 0 = roundC0 a g θ := by
  unfold roundBanRho roundC0 roundPeakH
  simp

/-- At `s = 0` the ban normalisation is the no-ban normalisation. -/
theorem roundPeakD_zero {K : ℕ} {a g θ : ℝ} (ha1 : a < 1) :
    roundPeakD K a g θ 0 = roundD K a g θ := by
  unfold roundPeakD roundD
  rw [roundBanRho_zero ha1]
  have h : K - 0 - 1 = K - 1 := by omega
  rw [h]

/-- **The ban candidate with `s = 0` is the no-ban candidate.** -/
theorem roundBanCandV_zero (K : ℕ) (a g θ R : ℝ) (ha1 : a < 1) :
    roundBanCandV K a g θ R 0 = roundCandV K a g θ R := by
  funext t
  by_cases ht : t < K
  · unfold roundBanCandV roundCandV
    rw [ite_eq_left ht, ite_eq_left ht]
    by_cases ht0 : t = 0
    · subst ht0
      simp [roundPeakD_zero ha1]
    · have hts : ¬ t ≤ 0 := by omega
      simp [ht0, hts, roundPeakD_zero ha1, roundBanRho_zero ha1]
  · unfold roundBanCandV roundCandV
    rw [ite_eq_right ht, ite_eq_right ht]

/-- **The closed forms agree at `s = 0`**: the ban loss formula reduces to the no-ban loss. -/
theorem roundLoss_roundBanCandV_zero {K : ℕ} {a g θ R : ℝ} (ha1 : a < 1) :
    roundLoss g θ K (roundBanCandV K a g θ R 0) =
      roundLoss g θ K (roundCandV K a g θ R) := by
  rw [roundBanCandV_zero K a g θ R ha1]

/-- For `K = 2`, `s = 1`, the ban normalisation is `1`. -/
theorem roundPeakD_two_one (a g θ : ℝ) : roundPeakD 2 a g θ 1 = 1 := by
  unfold roundPeakD geomSum
  norm_num

/-- For `K = 2`, `s = 1`, the ban candidate is `roundBanV2`. -/
theorem roundBanCandV_two_one (a g θ R : ℝ) :
    roundBanCandV 2 a g θ R 1 = roundBanV2 a R := by
  funext t
  by_cases h0 : t = 0
  · subst h0
    simp [roundBanCandV, roundBanV2, roundPeakD_two_one]
  · by_cases h1 : t = 1
    · subst h1
      simp [roundBanCandV, roundBanV2, roundPeakD_two_one]
    · have ht2 : ¬ t < 2 := by omega
      simp [roundBanCandV, roundBanV2, ht2, h0, h1]

/-- The two-round ban loss from the closed form: `(a R)^(−θ) + g R^(−θ)`. -/
theorem roundLoss_roundBanCandV_two_one (a g θ R : ℝ) :
    roundLoss g θ 2 (roundBanCandV 2 a g θ R 1) =
      (a * R) ^ (-θ) + g * R ^ (-θ) := by
  rw [roundBanCandV_two_one]
  norm_num [roundLoss, Finset.sum_range_succ, roundBanV2]

end TwoRates

end SafeAgents
