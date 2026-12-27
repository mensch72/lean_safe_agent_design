import Trial.GoalFree.LowPowerParts

/-!
# A mean of negative order after a seen lot: a part of a law with a bounded ratio

`exists_levels`: let `R` be a positive function on the outcomes, and for a law `W` let the sum
`∑_y W(y)^α R(y)^(ρ/(1 + ρ))` be at least `z`, where `α = (1 − b ρ)/(1 + ρ)`. Then there is a law
`V`, and for each outcome a power of 2, `2^(k(y))`, such that `V` times a constant is a part of `W`,
the smaller the larger the power of 2 is, while `V` is bounded by means of `R` and this power.
`LowPowerCore.lean` uses this for each plan of a situation.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {b s ρ : ℝ}

/-- **a law with a large sum contains a part whose ratio to `R` is bounded by powers of 2.**

* `[Fintype Ω]`: `Ω` is finite
* `h0`, `hb`, `hq`, `hW`, `hR`: `0 < ρ`; `0 ≤ b`; `b * ρ < 1`; `SafeAgents.IsLaw W`; `∀ (y : Ω), 0 <
  R y`
* `hE`, `z0`: `∀ (y : Ω), 1 ≤ 2 ^ E * R y`; `0 < z`
* `hz`: `z ≤ ∑ y, W y ^ ((1 - b * ρ) / (1 + ρ)) * R y ^ (ρ / (1 + ρ))`
* `hc`: `∀ (y : Ω), W y ≠ 0 → z ^ (1 + ρ) ≤ (2 ^ E) ^ ρ * W y`
* `b`, `ρ`: the exponent of the volumes and the number that fixes the order (implicit), with `h0`,
  `hb`: positive, not negative, `hq`: the product is less than 1
* `Ω`: the outcomes, finitely many (implicit)
* `W`: the law (implicit), with `hW`: a law
* `R`: the function on the outcomes (implicit), with `hR`: positive
* `E`: the number of doublings (implicit), with `hE`: a bound for `R` from below, `hc`: one for the
  chances that are not 0
* `z`: the bound of the sum (implicit), with `z0`: positive, `hz`: the bound

The result: the law `V` and the exponents `k`, at most `2 E`; the constant times `V` and a power of
`2^(k(y))` is at most `W`; and a power of `V` is at most `R` times a power of `2^(k(y))`, up to the
factor 2. -/
theorem exists_levels {Ω : Type} [Fintype Ω] (h0 : 0 < ρ) (hb : 0 ≤ b) (hq : b * ρ < 1)
    {W R : Ω → ℝ} (hW : IsLaw W) (hR : ∀ y, 0 < R y) {E : ℕ} (hE : ∀ y, 1 ≤ 2 ^ E * R y)
    {z : ℝ} (z0 : 0 < z) (hz : z ≤ ∑ y, W y ^ ((1 - b * ρ) / (1 + ρ)) * R y ^ (ρ / (1 + ρ)))
    (hc : ∀ y, W y ≠ 0 → z ^ (1 + ρ) ≤ (2 ^ E) ^ ρ * W y) :
    ∃ (V : Ω → ℝ) (k : Ω → ℕ), IsLaw V ∧ (∀ y, k y ≤ 2 * E) ∧
      (∀ y, z ^ (1 + ρ) * V y * ((2 : ℝ) ^ k y / 2 ^ E) ^ ρ ≤ W y) ∧
      ∀ y, V y ^ (1 + b) * (z ^ (1 + ρ)) ^ b
        ≤ 2 * R y * ((2 : ℝ) ^ k y / 2 ^ E) ^ (1 - b * ρ) := by
  have t0 : 0 < 1 + ρ := by linarith
  have q0 : 0 < 1 - b * ρ := by linarith
  have a0 : 0 < (1 - b * ρ) / (1 + ρ) := div_pos q0 t0
  obtain ⟨u, hu⟩ : ∃ u : Ω → ℝ, u = fun y => W y ^ ((1 - b * ρ) / (1 + ρ)) * R y ^ (ρ / (1 + ρ)) :=
    ⟨_, rfl⟩
  have u0 : ∀ y, 0 ≤ u y := fun y => by
    rw [hu]
    exact mul_nonneg (Real.rpow_nonneg (hW.1 y) _) (Real.rpow_nonneg (hR y).le _)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ y, u y := ⟨_, rfl⟩
  have zZ : z ≤ Z := by rw [hZ, hu]; exact hz
  have Z0 : 0 < Z := z0.trans_le zZ
  obtain ⟨c, hc'⟩ : ∃ c, c = z ^ (1 + ρ) := ⟨_, rfl⟩
  have c0 : 0 < c := hc' ▸ Real.rpow_pos_of_pos z0 _
  obtain ⟨A, hA⟩ : ∃ A, A = Z ^ (1 + ρ) := ⟨_, rfl⟩
  have cA : c ≤ A := by rw [hc', hA]; exact Real.rpow_le_rpow z0.le zZ t0.le
  have A0 : 0 < A := c0.trans_le cA
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 2 ^ E := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  have hE' : ∀ y, 1 ≤ L * R y := fun y => hL ▸ hE y
  have hc2 : ∀ y, W y ≠ 0 → c ≤ L ^ ρ * W y := fun y hy => by
    rw [hc', hL]
    exact hc y hy
  rw [← hc', ← hL]
  have V0 : ∀ y, 0 ≤ u y / Z := fun y => div_nonneg (u0 y) Z0.le
  have V1 : ∀ y, u y / Z ≤ 1 := fun y => (div_le_one Z0).2
    (hZ ▸ Finset.single_le_sum (fun y _ => u0 y) (Finset.mem_univ y))
  have ex : ∀ y, ∃ k : ℕ, k ≤ 2 * E ∧ c * (u y / Z) * ((2 : ℝ) ^ k / L) ^ ρ ≤ W y ∧
      (u y / Z) ^ (1 + b) * c ^ b ≤ 2 * R y * ((2 : ℝ) ^ k / L) ^ (1 - b * ρ) := fun y => by
    rcases (hW.1 y).eq_or_lt with hz | hw
    · have e : u y / Z = 0 := by
        rw [hu]
        show W y ^ ((1 - b * ρ) / (1 + ρ)) * R y ^ (ρ / (1 + ρ)) / Z = 0
        rw [← hz, Real.zero_rpow a0.ne', zero_mul, zero_div]
      refine ⟨0, Nat.zero_le _, ?_, ?_⟩
      · rw [e, mul_zero, zero_mul]
        exact hW.1 y
      · rw [e, Real.zero_rpow (by linarith), zero_mul]
        have := hR y
        positivity
    · have uy : 0 < u y := by
        rw [hu]
        exact mul_pos (Real.rpow_pos_of_pos hw _) (Real.rpow_pos_of_pos (hR y) _)
      obtain ⟨V, hV⟩ : ∃ V, V = u y / Z := ⟨_, rfl⟩
      have Vp : 0 < V := hV ▸ div_pos uy Z0
      have Vl : V ≤ 1 := hV ▸ V1 y
      rw [← hV]
      have W1 : W y ≤ 1 := hW.2 ▸ Finset.single_le_sum (fun y _ => hW.1 y) (Finset.mem_univ y)
      have Wb : 0 < W y ^ b := Real.rpow_pos_of_pos hw _
      obtain ⟨x, hx⟩ : ∃ x, x = V * W y ^ b / R y := ⟨_, rfl⟩
      have x0 : 0 < x := hx ▸ div_pos (mul_pos Vp Wb) (hR y)
      have xR : x * R y = V * W y ^ b := by rw [hx, div_mul_cancel₀ _ (hR y).ne']
      have xL : x ≤ L := by
        have h1 : x * R y ≤ 1 := by
          rw [xR]
          exact mul_le_one₀ Vl Wb.le (Real.rpow_le_one hw.le W1 hb)
        have h2 : 1 ≤ L * R y := hE' y
        exact le_of_mul_le_mul_right (h1.trans h2) (hR y)
      have Rρ : 0 < R y ^ ρ := Real.rpow_pos_of_pos (hR y) _
      have i1 : A * V * x ^ ρ = W y := by
        have e1 : V ^ (1 + ρ) * A = W y ^ (1 - b * ρ) * R y ^ ρ := by
          have e : V * Z = u y := by rw [hV, div_mul_cancel₀ _ Z0.ne']
          rw [hA, ← Real.mul_rpow Vp.le Z0.le, e, hu]
          show (W y ^ ((1 - b * ρ) / (1 + ρ)) * R y ^ (ρ / (1 + ρ))) ^ (1 + ρ) = _
          rw [Real.mul_rpow (Real.rpow_nonneg hw.le _) (Real.rpow_nonneg (hR y).le _),
            ← Real.rpow_mul hw.le, ← Real.rpow_mul (hR y).le, div_mul_cancel₀ _ t0.ne',
            div_mul_cancel₀ _ t0.ne']
        have e2 : x ^ ρ = V ^ ρ * W y ^ (b * ρ) / R y ^ ρ := by
          rw [hx, Real.div_rpow (mul_pos Vp Wb).le (hR y).le, Real.mul_rpow Vp.le Wb.le,
            ← Real.rpow_mul hw.le]
        have e3 : V ^ (1 + ρ) = V * V ^ ρ := by rw [Real.rpow_add Vp, Real.rpow_one]
        have e4 : W y ^ (1 - b * ρ) * W y ^ (b * ρ) = W y := by
          rw [← Real.rpow_add hw, sub_add_cancel, Real.rpow_one]
        calc A * V * x ^ ρ = (V * V ^ ρ * A) * W y ^ (b * ρ) / R y ^ ρ := by rw [e2]; ring
          _ = W y ^ (1 - b * ρ) * W y ^ (b * ρ) := by
              rw [← e3, e1]
              field_simp
          _ = W y := e4
      have i2 : V ^ (1 + b) * A ^ b = R y * x ^ (1 - b * ρ) := by
        have e1 : V * W y ^ b = V ^ (1 + b) * A ^ b * x ^ (b * ρ) := by
          rw [← i1, Real.mul_rpow (mul_pos A0 Vp).le (Real.rpow_nonneg x0.le _),
            Real.mul_rpow A0.le Vp.le, ← Real.rpow_mul x0.le, mul_comm ρ b, Real.rpow_add Vp,
            Real.rpow_one]
          ring
        have xb : 0 < x ^ (b * ρ) := Real.rpow_pos_of_pos x0 _
        rw [Real.rpow_sub x0, Real.rpow_one, mul_div_assoc', eq_div_iff xb.ne', ← e1, ← xR]
        ring
      have fin : ∀ k : ℕ, x ≤ 2 * ((2 : ℝ) ^ k / L) →
          V ^ (1 + b) * c ^ b ≤ 2 * R y * ((2 : ℝ) ^ k / L) ^ (1 - b * ρ) := fun k hk => by
        have l0 : 0 < (2 : ℝ) ^ k / L := by positivity
        calc V ^ (1 + b) * c ^ b ≤ V ^ (1 + b) * A ^ b :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow c0.le cA hb) (Real.rpow_nonneg Vp.le _)
          _ = R y * x ^ (1 - b * ρ) := i2
          _ ≤ R y * (2 * ((2 : ℝ) ^ k / L)) ^ (1 - b * ρ) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow x0.le hk q0.le) (hR y).le
          _ = R y * (2 ^ (1 - b * ρ) * ((2 : ℝ) ^ k / L) ^ (1 - b * ρ)) := by
              rw [Real.mul_rpow two_pos.le l0.le]
          _ ≤ R y * (2 * ((2 : ℝ) ^ k / L) ^ (1 - b * ρ)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
                (Real.rpow_nonneg l0.le _)) (hR y).le
              calc (2 : ℝ) ^ (1 - b * ρ) ≤ 2 ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le one_le_two
                      (by linarith [mul_nonneg hb h0.le])
                _ = 2 := Real.rpow_one 2
          _ = _ := by ring
      by_cases hY : 1 ≤ x * L
      · obtain ⟨k, k1, k2⟩ := exists_nat_pow_near hY one_lt_two
        have l1 : (2 : ℝ) ^ k / L ≤ x := (div_le_iff₀ L0).2 k1
        refine ⟨k, ?_, ?_, fin k ?_⟩
        · by_contra hcon
          push Not at hcon
          have h1 : (2 : ℝ) ^ (2 * E + 1) ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hcon
          have h2 : x * L ≤ L * L := mul_le_mul_of_nonneg_right xL L0.le
          have h3 : (2 : ℝ) ^ (2 * E + 1) = 2 * (L * L) := by rw [hL]; ring
          have h4 : 0 < L * L := mul_pos L0 L0
          linarith
        · calc c * V * ((2 : ℝ) ^ k / L) ^ ρ ≤ c * V * x ^ ρ :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) l1 h0.le)
                  (mul_pos c0 Vp).le
            _ ≤ A * V * x ^ ρ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right cA Vp.le) (Real.rpow_nonneg x0.le _)
            _ = W y := i1
        · rw [pow_succ] at k2
          rw [← mul_div_assoc, le_div_iff₀ L0]
          linarith
      · push Not at hY
        refine ⟨0, Nat.zero_le _, ?_, fin 0 ?_⟩
        · have h1 := hc2 y hw.ne'
          have Lρ : 0 < L ^ ρ := Real.rpow_pos_of_pos L0 _
          rw [pow_zero, Real.div_rpow zero_le_one L0.le, Real.one_rpow, mul_one_div,
            div_le_iff₀ Lρ]
          calc c * V ≤ c * 1 := mul_le_mul_of_nonneg_left Vl c0.le
            _ ≤ W y * L ^ ρ := by linarith
        · rw [pow_zero, ← mul_div_assoc, le_div_iff₀ L0]
          linarith
  choose k hk using ex
  refine ⟨fun y => u y / Z, k, ⟨V0, ?_⟩, fun y => (hk y).1, fun y => (hk y).2.1,
    fun y => (hk y).2.2⟩
  rw [← Finset.sum_div, ← hZ, div_self Z0.ne']

end GoalFree

end SafeAgents
