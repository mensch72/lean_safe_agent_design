import Trial.Power.Axioms.TwoRates

/-!
# Two rates: choices during the wait and counts that grow

`notes/two-rates.md`, Section 3 ("Choices during the wait"): with `m` choices at each stay, and
goals as courses of events, `m a` takes the place of `a` in the count. When `m a > 1` the count
grows without bound, and the loss sum is bounded exactly when `(m a)^θ g > 1`.

* **`geomSum_nonneg`**, **`geomSum_le_pow`**, **`waitCount_ge_pow`**, **`waitCount_le_pow`**:
  bounds for `waitCount A V0 j` when `A > 1`:
  `A^j V0 ≤ …` and `… ≤ A^j (V0 + 1/(A − 1))`.
* **`rpow_neg_sub_bounds_pt`**: `θ y^(−θ−1) (y − x) ≤ x^(−θ) − y^(−θ) ≤ θ x^(−θ−1) (y − x)` for
  `0 < x ≤ y`.
* **`promiseSum_waitCount_term_bounds`**, **`promiseSum_waitCount_bounds`**: the terms and the
  sum of the loss when `A = m a > 1` lie between the two multiples of `geomTail (A^(−θ)/g) K`.
* **`promiseSum_waitCount_bounded_iff`**: when `A = m a > 1`, the loss sum is bounded exactly if
  `(m a)^θ g > 1`.
* **`promiseSum_linear_iff`**: the weaker demand A′ of Section 3, that the loss sum grows at most
  linearly in `K` (bounded by `C (K + 1)`), holds exactly if `a ≤ g`.
* **`promiseSum_linear_exp_iff`**: with `a = e^(−ζ ω_H d)` and `g = e^(−ω_r d)`, this is
  `ω_r ≤ ζ ω_H`.
* **`waitAprime_and_waitB_iff`**, **`waitAprime_and_waitB_exp_iff`**: A′ and B hold together
  exactly if `a = g`, that is `ζ ω_H = ω_r`.
-/

namespace SafeAgents

namespace TwoRates

open Finset Filter

theorem geomSum_nonneg {r : ℝ} (hr : 0 ≤ r) (K : ℕ) : 0 ≤ geomSum r K :=
  Finset.sum_nonneg fun i _ => pow_nonneg hr i

/-- for `A > 1` the geometric sum is at most `A^j/(A − 1)`. -/
theorem geomSum_le_pow {A : ℝ} (hA : 1 < A) (j : ℕ) :
    geomSum A j ≤ A ^ j / (A - 1) := by
  have hpos : 0 < A - 1 := by linarith
  rw [le_div_iff₀ hpos]
  have h := geomSum_mul_one_sub A j
  nlinarith

/-- for `A ≥ 1` and `V0 ≥ 0` the wait count is at least `A^j V0`. -/
theorem waitCount_ge_pow_mul {A V0 : ℝ} (hA : 1 ≤ A) (j : ℕ) :
    A ^ j * V0 ≤ waitCount A V0 j := by
  rw [waitCount_closed]
  have hA0 : 0 < A := by linarith
  have h1 : 0 ≤ geomSum A j := geomSum_nonneg hA0.le j
  linarith

/-- for `A ≥ 1` and `V0 ≥ 1` the wait count is at least `A^j`. -/
theorem waitCount_ge_pow {A V0 : ℝ} (hA : 1 ≤ A) (hV0 : 1 ≤ V0) (j : ℕ) :
    A ^ j ≤ waitCount A V0 j := by
  have h := waitCount_ge_pow_mul (V0 := V0) hA j
  have hA0 : 0 < A := by linarith
  have hmul : A ^ j * 1 ≤ A ^ j * V0 :=
    mul_le_mul_of_nonneg_left hV0 (pow_pos hA0 j).le
  rw [mul_one] at hmul
  linarith

/-- for `A > 1` the wait count is at most `A^j (V0 + 1/(A − 1))`. -/
theorem waitCount_le_pow {A V0 : ℝ} (hA : 1 < A) (j : ℕ) :
    waitCount A V0 j ≤ A ^ j * (V0 + 1 / (A - 1)) := by
  rw [waitCount_closed]
  have h1 := geomSum_le_pow hA j
  have h2 : 0 < A ^ j := pow_pos (by linarith) j
  have h3 : A ^ j / (A - 1) = A ^ j * (1 / (A - 1)) := by ring
  nlinarith

/-- **Pointwise bounds for the drop of `t^(−θ)`**: for `0 < x ≤ y`,
`θ y^(−θ−1) (y − x) ≤ x^(−θ) − y^(−θ) ≤ θ x^(−θ−1) (y − x)`. -/
theorem rpow_neg_sub_bounds_pt {θ x y : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hxy : x ≤ y) :
    θ * y ^ (-(θ + 1)) * (y - x) ≤ x ^ (-θ) - y ^ (-θ) ∧
      x ^ (-θ) - y ^ (-θ) ≤ θ * x ^ (-(θ + 1)) * (y - x) := by
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  · let f : ℝ → ℝ := fun t => t ^ (-θ)
    have hcont : ContinuousOn f (Set.Icc x y) := by
      apply ContinuousOn.rpow_const continuousOn_id
      intro t ht
      exact Or.inl (ne_of_gt (hx.trans_le ht.1))
    have hderiv : ∀ t ∈ Set.Ioo x y,
        HasDerivAt f (-θ * t ^ (-(θ + 1))) t := by
      intro t ht
      have htpos : 0 < t := hx.trans ht.1
      have h := (Real.hasDerivAt_rpow_const (x := t) (p := -θ) (Or.inl htpos.ne'))
      refine h.congr_deriv ?_
      have hp : -θ - 1 = -(θ + 1) := by ring
      rw [hp]
    obtain ⟨c, hc, hcderiv⟩ := exists_hasDerivAt_eq_slope f
      (fun t => -θ * t ^ (-(θ + 1))) hlt hcont hderiv
    have hcpos : 0 < c := hx.trans hc.1
    have hxypos : 0 < y - x := sub_pos.2 hlt
    have hslope : x ^ (-θ) - y ^ (-θ) = θ * c ^ (-(θ + 1)) * (y - x) := by
      have h := hcderiv
      rw [eq_div_iff hxypos.ne'] at h
      dsimp [f] at h
      linarith
    have hx_le_c : c ^ (-(θ + 1)) ≤ x ^ (-(θ + 1)) :=
      Real.rpow_le_rpow_of_nonpos hx hc.1.le (by linarith : -(θ + 1) ≤ 0)
    have hy_le_c : y ^ (-(θ + 1)) ≤ c ^ (-(θ + 1)) :=
      Real.rpow_le_rpow_of_nonpos hcpos hc.2.le (by linarith : -(θ + 1) ≤ 0)
    constructor
    · rw [hslope]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le_c hθ.le) hxypos.le
    · rw [hslope]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_le_c hθ.le) hxypos.le



/-- `(x ^ z) ^ j = x ^ (z * j)` for a natural power `j`. -/
theorem rpow_pow_nat {x z : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    (x ^ z) ^ j = x ^ (z * (j : ℝ)) := by
  rw [← Real.rpow_natCast (x ^ z) j, ← Real.rpow_mul hx]

/-- **Termwise bounds for a growing wait count** (`A = m a > 1`): with `r = A^(−θ)/g` and
`Δ = Vy0 − Vx0`, each term of the loss sum lies between
`θ (Vy0 + 1/(A − 1))^(−θ−1) Δ r^(t+1)` and `θ Vx0^(−θ−1) Δ r^(t+1)`. -/
theorem promiseSum_waitCount_term_bounds {g θ A Vx0 Vy0 : ℝ}
    (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hA : 1 < A)
    (hΔ : 0 ≤ Vy0 - Vx0) (hVx : 1 ≤ Vx0) (t : ℕ) :
    θ * (Vy0 + 1 / (A - 1)) ^ (-(θ + 1)) * (Vy0 - Vx0) * ((A ^ (-θ)) / g) ^ (t + 1) ≤
      (g⁻¹) ^ (t + 1) *
        (lossAt θ (waitCount A Vx0 (t + 1)) - lossAt θ (waitCount A Vy0 (t + 1))) ∧
    (g⁻¹) ^ (t + 1) *
        (lossAt θ (waitCount A Vx0 (t + 1)) - lossAt θ (waitCount A Vy0 (t + 1))) ≤
      θ * Vx0 ^ (-(θ + 1)) * (Vy0 - Vx0) * ((A ^ (-θ)) / g) ^ (t + 1) := by
  set j := t + 1 with hj
  set x := waitCount A Vx0 j with hxdef
  set y := waitCount A Vy0 j with hydef
  set Cy := Vy0 + 1 / (A - 1) with hCydef
  have hA0 : 0 < A := by linarith
  have hApow : 0 < A ^ j := pow_pos hA0 j
  have hx0 : 0 < Vx0 := by linarith
  have hCy0 : 0 < Cy := by
    have h1 : 0 < 1 / (A - 1) := by positivity
    have h2 : 0 < Vy0 := by linarith
    rw [hCydef]; linarith
  have hxpos : 0 < x := by
    have h := waitCount_ge_pow_mul (V0 := Vx0) hA.le j
    have h2 : 0 < A ^ j * Vx0 := mul_pos hApow hx0
    rw [hxdef]; linarith
  have hxle : A ^ j * Vx0 ≤ x := waitCount_ge_pow_mul hA.le j
  have hyle : y ≤ A ^ j * Cy := waitCount_le_pow hA j
  have hsub : y - x = A ^ j * (Vy0 - Vx0) := waitCount_sub A Vx0 Vy0 j
  have hxy : x ≤ y := by
    have h2 : 0 ≤ A ^ j * (Vy0 - Vx0) := mul_nonneg hApow.le hΔ
    linarith
  have hb := rpow_neg_sub_bounds_pt hθ hxpos hxy
  have hgpos : 0 < g := hg0
  have hgp : 0 < (g⁻¹) ^ j := pow_pos (inv_pos.2 hg0) j
  have hkey : (A ^ j) ^ (-(θ + 1)) * A ^ j = (A ^ (-θ)) ^ j := by
    rw [← Real.rpow_natCast_mul hA0.le j (-(θ + 1)), ← Real.rpow_natCast A j,
      ← Real.rpow_add hA0]
    have hexp : (j : ℝ) * (-(θ + 1)) + (j : ℝ) = (j : ℝ) * (-θ) := by ring
    rw [hexp, rpow_pow_nat hA0.le j]
    congr 1
    ring
  constructor
  · -- lower bound
    have hrpow : (A ^ j * Cy) ^ (-(θ + 1)) ≤ y ^ (-(θ + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith : 0 < y) hyle (by linarith)
    have h1 : θ * (A ^ j * Cy) ^ (-(θ + 1)) * (A ^ j * (Vy0 - Vx0)) ≤
        θ * y ^ (-(θ + 1)) * (y - x) := by
      rw [hsub]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hθ.le)
        (mul_nonneg hApow.le hΔ)
    have h2 : θ * (A ^ j * Cy) ^ (-(θ + 1)) * (A ^ j * (Vy0 - Vx0)) =
        θ * Cy ^ (-(θ + 1)) * (Vy0 - Vx0) * ((A ^ (-θ)) ^ j) := by
      rw [Real.mul_rpow (by positivity) hCy0.le]
      rw [show θ * ((A ^ j) ^ (-(θ + 1)) * Cy ^ (-(θ + 1))) * (A ^ j * (Vy0 - Vx0))
          = θ * Cy ^ (-(θ + 1)) * (Vy0 - Vx0) * ((A ^ j) ^ (-(θ + 1)) * A ^ j) by ring]
      rw [hkey]
    have h3 : ((A ^ (-θ)) / g) ^ j = (g⁻¹) ^ j * (A ^ (-θ)) ^ j := by
      rw [div_eq_mul_inv, mul_pow, mul_comm, inv_pow]
    have hterm : (g⁻¹) ^ j * (lossAt θ x - lossAt θ y) =
        (g⁻¹) ^ j * (x ^ (-θ) - y ^ (-θ)) := by rfl
    rw [hterm, h3]
    calc θ * Cy ^ (-(θ + 1)) * (Vy0 - Vx0) * ((g⁻¹) ^ j * (A ^ (-θ)) ^ j)
        = (g⁻¹) ^ j * (θ * Cy ^ (-(θ + 1)) * (Vy0 - Vx0) * (A ^ (-θ)) ^ j) := by ring
      _ = (g⁻¹) ^ j * (θ * (A ^ j * Cy) ^ (-(θ + 1)) * (A ^ j * (Vy0 - Vx0))) := by
            rw [← h2]
      _ ≤ (g⁻¹) ^ j * (θ * y ^ (-(θ + 1)) * (y - x)) :=
            mul_le_mul_of_nonneg_left h1 hgp.le
      _ ≤ (g⁻¹) ^ j * (x ^ (-θ) - y ^ (-θ)) :=
            mul_le_mul_of_nonneg_left hb.1 hgp.le
  · -- upper bound
    have h1 : x ^ (-θ) - y ^ (-θ) ≤ θ * x ^ (-(θ + 1)) * (A ^ j * (Vy0 - Vx0)) := by
      rw [← hsub]; exact hb.2
    have h2 : x ^ (-(θ + 1)) ≤ (A ^ j * Vx0) ^ (-(θ + 1)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hApow hx0) hxle (by linarith)
    have h3 : (A ^ j * Vx0) ^ (-(θ + 1)) =
        (A ^ (-(θ + 1))) ^ j * Vx0 ^ (-(θ + 1)) := by
      rw [Real.mul_rpow (by positivity) hx0.le, ← Real.rpow_natCast_mul hA0.le j (-(θ + 1))]
      rw [show (j : ℝ) * (-(θ + 1)) = (-(θ + 1)) * (j : ℝ) by ring]
      rw [← rpow_pow_nat hA0.le j]
    have hAA : A ^ (-(θ + 1)) * A = A ^ (-θ) := by
      calc A ^ (-(θ + 1)) * A = A ^ (-(θ + 1)) * A ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = A ^ (-(θ + 1) + 1) := by rw [← Real.rpow_add hA0]
        _ = A ^ (-θ) := by congr 1; ring
    have h4 : ((A ^ (-(θ + 1))) * A) ^ j = (A ^ (-θ)) ^ j := by rw [hAA]
    have hmid : x ^ (-(θ + 1)) * A ^ j ≤ Vx0 ^ (-(θ + 1)) * (A ^ (-θ)) ^ j := by
      calc x ^ (-(θ + 1)) * A ^ j
          ≤ (A ^ j * Vx0) ^ (-(θ + 1)) * A ^ j :=
            mul_le_mul_of_nonneg_right h2 hApow.le
        _ = ((A ^ (-(θ + 1))) ^ j * Vx0 ^ (-(θ + 1))) * A ^ j := by rw [h3]
        _ = Vx0 ^ (-(θ + 1)) * (((A ^ (-(θ + 1))) ^ j) * A ^ j) := by ring
        _ = Vx0 ^ (-(θ + 1)) * (((A ^ (-(θ + 1))) * A) ^ j) := by rw [← mul_pow]
        _ = Vx0 ^ (-(θ + 1)) * (A ^ (-θ)) ^ j := by rw [h4]
    have hterm : (g⁻¹) ^ j * (lossAt θ x - lossAt θ y) =
        (g⁻¹) ^ j * (x ^ (-θ) - y ^ (-θ)) := by rfl
    have h3' : ((A ^ (-θ)) / g) ^ j = (g⁻¹) ^ j * (A ^ (-θ)) ^ j := by
      rw [div_eq_mul_inv, mul_pow, mul_comm, inv_pow]
    rw [hterm, h3']
    calc (g⁻¹) ^ j * (x ^ (-θ) - y ^ (-θ))
        ≤ (g⁻¹) ^ j * (θ * x ^ (-(θ + 1)) * (A ^ j * (Vy0 - Vx0))) :=
          mul_le_mul_of_nonneg_left h1 hgp.le
      _ = (g⁻¹) ^ j * (θ * (x ^ (-(θ + 1)) * A ^ j) * (Vy0 - Vx0)) := by ring
      _ ≤ (g⁻¹) ^ j * (θ * (Vx0 ^ (-(θ + 1)) * (A ^ (-θ)) ^ j) * (Vy0 - Vx0)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmid hθ.le) hΔ) hgp.le
      _ = θ * Vx0 ^ (-(θ + 1)) * (Vy0 - Vx0) * ((g⁻¹) ^ j * (A ^ (-θ)) ^ j) := by ring


/-- **Bounds for the loss sum when the count grows (`A = m a > 1`)**: with `r = A^(−θ)/g`,
`κ (1−g) θ Δ (Vy0 + 1/(A−1))^(−θ−1) geomTail r K ≤ promiseSum … ≤
κ (1−g) θ Δ Vx0^(−θ−1) geomTail r K`. -/
theorem promiseSum_waitCount_bounds {κ g θ A Vx0 Vy0 : ℝ}
    (hκ : 0 ≤ κ) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hA : 1 < A)
    (hΔ : 0 ≤ Vy0 - Vx0) (hVx : 1 ≤ Vx0) (K : ℕ) :
    κ * (1 - g) * θ * (Vy0 + 1 / (A - 1)) ^ (-(θ + 1)) * (Vy0 - Vx0) *
        geomTail (A ^ (-θ) / g) K ≤
      promiseSum κ g θ (waitCount A Vx0) (waitCount A Vy0) K ∧
    promiseSum κ g θ (waitCount A Vx0) (waitCount A Vy0) K ≤
      κ * (1 - g) * θ * Vx0 ^ (-(θ + 1)) * (Vy0 - Vx0) *
        geomTail (A ^ (-θ) / g) K := by
  have hfac : 0 ≤ κ * (1 - g) := mul_nonneg hκ (by linarith)
  have hterm : ∀ t ∈ Finset.range K,
      θ * (Vy0 + 1 / (A - 1)) ^ (-(θ + 1)) * (Vy0 - Vx0) *
          ((A ^ (-θ)) / g) ^ (t + 1) ≤
        (g⁻¹) ^ (t + 1) *
          (lossAt θ (waitCount A Vx0 (t + 1)) - lossAt θ (waitCount A Vy0 (t + 1))) ∧
      (g⁻¹) ^ (t + 1) *
          (lossAt θ (waitCount A Vx0 (t + 1)) - lossAt θ (waitCount A Vy0 (t + 1))) ≤
        θ * Vx0 ^ (-(θ + 1)) * (Vy0 - Vx0) *
          ((A ^ (-θ)) / g) ^ (t + 1) := by
    intro t _
    exact promiseSum_waitCount_term_bounds (g := g) (θ := θ) (A := A) (Vx0 := Vx0)
      (Vy0 := Vy0) hg0 hg1 hθ hA hΔ hVx t
  constructor
  · calc κ * (1 - g) * θ * (Vy0 + 1 / (A - 1)) ^ (-(θ + 1)) * (Vy0 - Vx0) *
        geomTail (A ^ (-θ) / g) K
        = κ * (1 - g) * (θ * (Vy0 + 1 / (A - 1)) ^ (-(θ + 1)) * (Vy0 - Vx0) *
            geomTail (A ^ (-θ) / g) K) := by ring
      _ = κ * (1 - g) * (∑ t ∈ Finset.range K,
            θ * (Vy0 + 1 / (A - 1)) ^ (-(θ + 1)) * (Vy0 - Vx0) *
              ((A ^ (-θ)) / g) ^ (t + 1)) := by
            congr 1
            rw [geomTail, Finset.mul_sum]
      _ ≤ κ * (1 - g) * (∑ t ∈ Finset.range K,
            (g⁻¹) ^ (t + 1) *
              (lossAt θ (waitCount A Vx0 (t + 1)) - lossAt θ (waitCount A Vy0 (t + 1)))) := by
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => (hterm t ht).1) hfac
      _ = promiseSum κ g θ (waitCount A Vx0) (waitCount A Vy0) K := by rw [promiseSum]
  · calc promiseSum κ g θ (waitCount A Vx0) (waitCount A Vy0) K
        = κ * (1 - g) * (∑ t ∈ Finset.range K,
            (g⁻¹) ^ (t + 1) *
              (lossAt θ (waitCount A Vx0 (t + 1)) - lossAt θ (waitCount A Vy0 (t + 1)))) := by
              rw [promiseSum]
      _ ≤ κ * (1 - g) * (∑ t ∈ Finset.range K,
            θ * Vx0 ^ (-(θ + 1)) * (Vy0 - Vx0) * ((A ^ (-θ)) / g) ^ (t + 1)) := by
            exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht => (hterm t ht).2) hfac
      _ = κ * (1 - g) * (θ * Vx0 ^ (-(θ + 1)) * (Vy0 - Vx0) *
            geomTail (A ^ (-θ) / g) K) := by
            congr 1
            rw [geomTail, Finset.mul_sum]
      _ = κ * (1 - g) * θ * Vx0 ^ (-(θ + 1)) * (Vy0 - Vx0) *
            geomTail (A ^ (-θ) / g) K := by ring


/-- **When the count grows (`A = m a > 1`), the loss sum is bounded exactly if `(m a)^θ g > 1`**:
`∃ C, ∀ K, promiseSum … K ≤ C ↔ 1 < A^θ g`. -/
theorem promiseSum_waitCount_bounded_iff {κ g θ A Vx0 Vy0 : ℝ}
    (hκ : 0 < κ) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (hA : 1 < A)
    (hΔ : 0 < Vy0 - Vx0) (hVx : 1 ≤ Vx0) :
    (∃ C : ℝ, ∀ K : ℕ, promiseSum κ g θ (waitCount A Vx0) (waitCount A Vy0) K ≤ C) ↔
      1 < A ^ θ * g := by
  set r : ℝ := A ^ (-θ) / g with hrdef
  have hA0 : 0 < A := by linarith
  have hAθ : 0 < A ^ θ := Real.rpow_pos_of_pos hA0 θ
  have hrpos : 0 < r := by
    rw [hrdef]; exact div_pos (Real.rpow_pos_of_pos hA0 _) hg0
  have hr_iff : r < 1 ↔ 1 < A ^ θ * g := by
    have hAneg : A ^ (-θ) = (A ^ θ)⁻¹ := Real.rpow_neg hA0.le θ
    have hr_eq : r = (A ^ θ)⁻¹ * g⁻¹ := by rw [hrdef, hAneg]; ring
    rw [hr_eq]
    constructor
    · intro h
      have hpos : 0 < A ^ θ * g := mul_pos hAθ hg0
      have h2 := mul_lt_mul_of_pos_left h hpos
      have h3 : (A ^ θ * g) * ((A ^ θ)⁻¹ * g⁻¹) = 1 := by field_simp
      rwa [h3, mul_one] at h2
    · intro h
      have hpos : 0 < A ^ θ * g := mul_pos hAθ hg0
      have h2 := mul_lt_mul_of_pos_right h (inv_pos.2 hpos)
      have h3 : A ^ θ * g * (g⁻¹ * (A ^ θ)⁻¹) = 1 := by field_simp
      have h5 : g⁻¹ * (A ^ θ)⁻¹ < 1 := by simpa [h3] using h2
      rw [mul_comm (A ^ θ)⁻¹ g⁻¹]
      exact h5
  have hCpos : 0 < κ * (1 - g) * θ * (Vy0 + 1 / (A - 1)) ^ (-(θ + 1)) * (Vy0 - Vx0) := by
    have h1 : 0 < 1 - g := by linarith
    have h2 : 0 < Vy0 + 1 / (A - 1) := by
      have h3 : 0 < 1 / (A - 1) := by positivity
      linarith
    have h3 := Real.rpow_pos_of_pos h2 (-(θ + 1))
    have h4 : 0 < Vy0 - Vx0 := hΔ
    positivity
  constructor
  · intro hbdd
    by_contra hnot
    have hr1 : 1 ≤ r := by
      by_contra hlt
      exact hnot ((hr_iff).1 (lt_of_not_ge hlt))
    obtain ⟨C, hC⟩ := hbdd
    have hlow : ∀ K : ℕ, κ * (1 - g) * θ * (Vy0 + 1 / (A - 1)) ^ (-(θ + 1)) *
        (Vy0 - Vx0) * (K : ℝ) ≤
          promiseSum κ g θ (waitCount A Vx0) (waitCount A Vy0) K := by
      intro K
      have hb := (promiseSum_waitCount_bounds (κ := κ) (g := g) (θ := θ) (A := A)
        (Vx0 := Vx0) (Vy0 := Vy0) hκ.le hg0 hg1 hθ hA hΔ.le hVx K).1
      have hg := geomTail_ge_nat hr1 K
      have hb' : κ * (1 - g) * θ * (Vy0 + 1 / (A - 1)) ^ (-(θ + 1)) * (Vy0 - Vx0) *
          geomTail r K ≤ promiseSum κ g θ (waitCount A Vx0) (waitCount A Vy0) K := by
        rwa [hrdef]
      calc κ * (1 - g) * θ * (Vy0 + 1 / (A - 1)) ^ (-(θ + 1)) * (Vy0 - Vx0) * (K : ℝ)
          ≤ κ * (1 - g) * θ * (Vy0 + 1 / (A - 1)) ^ (-(θ + 1)) * (Vy0 - Vx0) *
              geomTail r K := mul_le_mul_of_nonneg_left hg hCpos.le
        _ ≤ promiseSum κ g θ (waitCount A Vx0) (waitCount A Vy0) K := hb'
    have htend : Tendsto (fun K : ℕ => κ * (1 - g) * θ * (Vy0 + 1 / (A - 1)) ^ (-(θ + 1)) *
        (Vy0 - Vx0) * (K : ℝ)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hCpos (tendsto_natCast_atTop_atTop (R := ℝ))
    have hev : ∀ᶠ K : ℕ in atTop, C < κ * (1 - g) * θ * (Vy0 + 1 / (A - 1)) ^ (-(θ + 1)) *
        (Vy0 - Vx0) * (K : ℝ) := htend.eventually (Ioi_mem_atTop C)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K0, hK0⟩ := hev
    have h1 := hK0 K0 le_rfl
    have h2 := hlow K0
    have h3 := hC K0
    linarith
  · intro hgt
    have hr1 : r < 1 := hr_iff.2 hgt
    refine ⟨κ * (1 - g) * θ * Vx0 ^ (-(θ + 1)) * (Vy0 - Vx0) * (r / (1 - r)), fun K => ?_⟩
    have hb := (promiseSum_waitCount_bounds (κ := κ) (g := g) (θ := θ) (A := A)
      (Vx0 := Vx0) (Vy0 := Vy0) hκ.le hg0 hg1 hθ hA hΔ.le hVx K).2
    have hfac : 0 ≤ κ * (1 - g) * θ * Vx0 ^ (-(θ + 1)) * (Vy0 - Vx0) := by
      have h1 : 0 < Vx0 ^ (-(θ + 1)) := Real.rpow_pos_of_pos (by linarith) _
      have h2 : 0 < 1 - g := by linarith
      have h3 : 0 ≤ Vy0 - Vx0 := hΔ.le
      positivity
    have hb' : promiseSum κ g θ (waitCount A Vx0) (waitCount A Vy0) K ≤
        κ * (1 - g) * θ * Vx0 ^ (-(θ + 1)) * (Vy0 - Vx0) * geomTail r K := by
      rwa [hrdef]
    calc promiseSum κ g θ (waitCount A Vx0) (waitCount A Vy0) K
        ≤ κ * (1 - g) * θ * Vx0 ^ (-(θ + 1)) * (Vy0 - Vx0) * geomTail r K := hb'
      _ ≤ κ * (1 - g) * θ * Vx0 ^ (-(θ + 1)) * (Vy0 - Vx0) * (r / (1 - r)) :=
            mul_le_mul_of_nonneg_left (geomTail_le_of_lt_one hrpos.le hr1 K) hfac


/-- for `r ≥ 1` and `K ≥ 1` the geometric tail is at least `r^K`. -/
theorem pow_le_geomTail {r : ℝ} (hr : 1 ≤ r) {K : ℕ} (hK : 1 ≤ K) :
    r ^ K ≤ geomTail r K := by
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hmem : K - 1 ∈ Finset.range K := by
    rw [Finset.mem_range]; omega
  have h := Finset.single_le_sum (f := fun j : ℕ => r ^ (j + 1))
    (fun j _ => pow_nonneg hr0 (j + 1)) hmem
  simpa [geomTail, Nat.sub_add_cancel hK] using h

/-- **The weaker demand A′ of Section 3: the loss sum grows at most linearly** — bounded by
`C (K + 1)` for all `K` — exactly if `a ≤ g`. -/
theorem promiseSum_linear_iff {κ g θ M Δ a : ℝ} (hκ : 0 < κ) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hM : 1 ≤ M) (hΔ : 0 < Δ) (ha : 0 < a) {Vx Vy : ℕ → ℝ}
    (hx1 : ∀ j, 1 ≤ j → 1 ≤ Vx j)
    (hsub : ∀ j, 1 ≤ j → Vy j - Vx j = a ^ j * Δ)
    (hyM : ∀ j, 1 ≤ j → Vy j ≤ M) :
    (∃ C : ℝ, ∀ K : ℕ, promiseSum κ g θ Vx Vy K ≤ C * (K + 1)) ↔ a ≤ g := by
  constructor
  · intro ⟨C, hC⟩
    by_contra hle
    have hga : g < a := lt_of_not_ge hle
    have hr1 : 1 < a / g := (one_lt_div hg0).2 hga
    have hr0 : 0 < a / g := div_pos ha hg0
    have hclo : 0 < κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ := by
      have h1 : 0 < 1 - g := by linarith
      have h2 : 0 < M ^ (-(θ + 1)) := Real.rpow_pos_of_pos (by linarith) _
      positivity
    have hkey : ∀ K : ℕ, 1 ≤ K →
        κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ * (a / g) ^ K ≤
          promiseSum κ g θ Vx Vy K := by
      intro K hK
      have hb := (promiseSum_bounds hκ.le hg0 hg1 hθ hΔ.le ha.le
        (fun j hj _ => hx1 j hj) (fun j hj _ => hsub j hj) (fun j hj _ => hyM j hj)
        (K := K)).1
      have hg := pow_le_geomTail hr1.le hK
      calc κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ * (a / g) ^ K
          ≤ κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ * geomTail (a / g) K :=
            mul_le_mul_of_nonneg_left hg hclo.le
        _ ≤ promiseSum κ g θ Vx Vy K := by
              simpa [mul_assoc] using hb
    have htend : Tendsto (fun K : ℕ => (2 * C) * ((K : ℝ) / (a / g) ^ K)) atTop (nhds 0) := by
      have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hr1
      have h2 : Tendsto (fun K : ℕ => (2 * C) * ((K : ℝ) ^ 1 / (a / g) ^ K)) atTop
          (nhds ((2 * C) * 0)) := h.const_mul (2 * C)
      simpa using h2
    have hev : ∀ᶠ K : ℕ in atTop, (2 * C) * ((K : ℝ) / (a / g) ^ K) <
        κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ :=
      htend.eventually (Iio_mem_nhds hclo)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨K0, hK0⟩ := hev
    set K := max K0 1 with hKdef
    have hK1 : 1 ≤ K := le_max_right _ _
    have hK0' : K0 ≤ K := le_max_left _ _
    have hbound := hC K
    have hlow := hkey K hK1
    have hpos : 0 < (a / g) ^ K := pow_pos hr0 K
    have hstep : κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ ≤
        C * (K + 1) / (a / g) ^ K := by
      rw [le_div_iff₀ hpos]
      linarith
    have hC' : 0 ≤ C := by
      by_contra hneg
      push Not at hneg
      have h1 : C * ((K : ℝ) + 1) < 0 := by
        have hKpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
        nlinarith
      have h2 : 0 < κ * (1 - g) * θ * M ^ (-(θ + 1)) * Δ * (a / g) ^ K := mul_pos hclo hpos
      linarith
    have h2K : C * ((K : ℝ) + 1) / (a / g) ^ K ≤ (2 * C) * ((K : ℝ) / (a / g) ^ K) := by
      have hKle : (K : ℝ) + 1 ≤ 2 * (K : ℝ) := by
        have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
        linarith
      have h1 : C * ((K : ℝ) + 1) ≤ C * (2 * (K : ℝ)) :=
        mul_le_mul_of_nonneg_left hKle hC'
      calc C * ((K : ℝ) + 1) / (a / g) ^ K
          ≤ (C * (2 * (K : ℝ))) / (a / g) ^ K := div_le_div_of_nonneg_right h1 hpos.le
        _ = (2 * C) * ((K : ℝ) / (a / g) ^ K) := by ring
    have hlt := hK0 K hK0'
    linarith
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · refine ⟨κ * (1 - g) * θ * Δ * (a / (g - a)), fun K => ?_⟩
      have h1 := promiseSum_le_of_lt hκ.le ha hlt hg1 hθ hΔ.le
        (fun j hj _ => hx1 j hj) (fun j hj _ => hsub j hj) (fun j hj _ => hyM j hj) (K := K)
      have h2 : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) K]
      have hc : 0 ≤ κ * (1 - g) * θ * Δ * (a / (g - a)) := by
        have hpos : 0 < g - a := by linarith
        have h1 : 0 < 1 - g := by linarith
        positivity
      calc promiseSum κ g θ Vx Vy K
          ≤ κ * (1 - g) * θ * Δ * (a / (g - a)) := h1
        _ ≤ κ * (1 - g) * θ * Δ * (a / (g - a)) * ((K : ℝ) + 1) := by
              nlinarith
    · subst a
      refine ⟨κ * (1 - g) * θ * Δ, fun K => ?_⟩
      have hb := (promiseSum_at_eq_bounds hκ.le hg0 hg1 hθ hΔ.le
        (fun j hj _ => hx1 j hj) (fun j hj _ => hsub j hj) (fun j hj _ => hyM j hj) (K := K)).2
      have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hc : 0 ≤ κ * (1 - g) * θ * Δ := by
        have h1 : 0 < 1 - g := by linarith
        positivity
      nlinarith


/-- **The weaker demand A′ in terms of the rates**: with the factors `a = e^(−ζ ω_H d)` and
`g = e^(−ω_r d)`, the loss sum grows at most linearly exactly if `ω_r ≤ ζ ω_H`. -/
theorem promiseSum_linear_exp_iff {ζ ωH ωr d κ θ M Δ : ℝ} (hd : 0 < d) (hωr : 0 < ωr)
    (hκ : 0 < κ) (hθ : 0 < θ) (hM : 1 ≤ M) (hΔ : 0 < Δ)
    {Vx Vy : ℕ → ℝ}
    (hx1 : ∀ j, 1 ≤ j → 1 ≤ Vx j)
    (hsub : ∀ j, 1 ≤ j → Vy j - Vx j = (Real.exp (-(ζ * ωH * d))) ^ j * Δ)
    (hyM : ∀ j, 1 ≤ j → Vy j ≤ M) :
    (∃ C : ℝ, ∀ K : ℕ, promiseSum κ (Real.exp (-(ωr * d))) θ Vx Vy K ≤ C * (K + 1)) ↔
      ωr ≤ ζ * ωH := by
  have ha0 : 0 < Real.exp (-(ζ * ωH * d)) := Real.exp_pos _
  have hg0 : 0 < Real.exp (-(ωr * d)) := Real.exp_pos _
  have hg1 : Real.exp (-(ωr * d)) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  have h := promiseSum_linear_iff (g := Real.exp (-(ωr * d))) hκ hg0 hg1 hθ hM hΔ ha0 hx1 hsub hyM
  rw [h]
  constructor
  · intro hle
    have := (Real.exp_le_exp (x := -(ζ * ωH * d)) (y := -(ωr * d))).1 hle
    nlinarith
  · intro hle
    exact (Real.exp_le_exp (x := -(ζ * ωH * d)) (y := -(ωr * d))).2 (by nlinarith)


/-- **A′ and B hold together exactly at `a = g`**: the weaker demand A′ (at most linear growth)
and Axiom B (no waiting without end) hold simultaneously exactly when `a = g`, the case in
which all moments have the same say. -/
theorem waitAprime_and_waitB_iff {κ g θ M Δ a : ℝ} (hκ : 0 < κ) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (hM : 1 ≤ M) (hΔ : 0 < Δ) (ha : 0 < a) {Vx Vy : ℕ → ℝ}
    (hx1 : ∀ j, 1 ≤ j → 1 ≤ Vx j)
    (hsub : ∀ j, 1 ≤ j → Vy j - Vx j = a ^ j * Δ)
    (hyM : ∀ j, 1 ≤ j → Vy j ≤ M) :
    ((∃ C : ℝ, ∀ K : ℕ, promiseSum κ g θ Vx Vy K ≤ C * (K + 1)) ∧
      (∀ R : ℝ, 0 < R → a * R < 1 → ∃ K0 : ℕ, ∀ K ≥ K0,
        R ^ K * waitWeight a g K ≤ 1)) ↔ a = g := by
  rw [promiseSum_linear_iff hκ hg0 hg1 hθ hM hΔ ha hx1 hsub hyM, waitB_iff ha hg0]
  constructor
  · rintro ⟨h1, h2⟩
    linarith
  · intro h
    subst h
    exact ⟨le_rfl, le_rfl⟩

/-- **A′ and B hold together exactly at `ζ ω_H = ω_r`**, in the rates of the mere wait. -/
theorem waitAprime_and_waitB_exp_iff {ζ ωH ωr d κ θ M Δ : ℝ} (hd : 0 < d) (hωr : 0 < ωr)
    (hκ : 0 < κ) (hθ : 0 < θ) (hM : 1 ≤ M) (hΔ : 0 < Δ) {Vx Vy : ℕ → ℝ}
    (hx1 : ∀ j, 1 ≤ j → 1 ≤ Vx j)
    (hsub : ∀ j, 1 ≤ j → Vy j - Vx j = (Real.exp (-(ζ * ωH * d))) ^ j * Δ)
    (hyM : ∀ j, 1 ≤ j → Vy j ≤ M) :
    ((∃ C : ℝ, ∀ K : ℕ, promiseSum κ (Real.exp (-(ωr * d))) θ Vx Vy K ≤ C * (K + 1)) ∧
      (∀ R : ℝ, 0 < R → Real.exp (-(ζ * ωH * d)) * R < 1 → ∃ K0 : ℕ, ∀ K ≥ K0,
        R ^ K * waitWeight (Real.exp (-(ζ * ωH * d))) (Real.exp (-(ωr * d))) K ≤ 1)) ↔
      ζ * ωH = ωr := by
  have ha : 0 < Real.exp (-(ζ * ωH * d)) := Real.exp_pos _
  have hg0 : 0 < Real.exp (-(ωr * d)) := Real.exp_pos _
  have hg1 : Real.exp (-(ωr * d)) < 1 := by
    rw [Real.exp_lt_one_iff]; nlinarith
  have h := waitAprime_and_waitB_iff (a := Real.exp (-(ζ * ωH * d)))
    (g := Real.exp (-(ωr * d))) hκ hg0 hg1 hθ hM hΔ ha hx1 hsub hyM
  rw [h]
  exact exp_wait_eq hd

end TwoRates

end SafeAgents
