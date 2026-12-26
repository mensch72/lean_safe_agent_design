import Trial.GoalFree.MeanAbove
import Trial.GoalFree.BetweenFirst

/-!
# The mean of order β: no more options than the metric between the two (trial, for review)

Upper bound in the proof that the common axioms, together with the mean of order `β` after a seen
lot (`AxiomSeenLotMean β`), hold for no metric but `betweenPower β ζ r` (`MeanUnique.lean`).

The first-order condition at the best law on the plans (`exists_betweenFirst`) says for each plan
that a certain sum is at most the value `m` of the metric. This is the hypothesis of
`SureForm.le_of_ratioMean` for the measure `g` with
`g_y^(1+b) u_y = m^((1−β)/β) u_y^β (∑_i p_i W_i(y)^t)^(1−β)`, and then `∑_y g_y^(1+b) u_y` is
`m^(1/β)`. Outcomes that no plan can bring about get a small number, which then goes to 0
(`SureForm.le_betweenValue`).

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {X : Situation → ℝ} {β b ρ : ℝ}

/-- the weight of an outcome in the metric between the two is its number of options.

* `hb`: `0 ≤ b`
* `b`, `ρ`: the two numbers of the metric (implicit), with `hb`: `b` is not negative
* `S`: the situation
* `y`: the outcome

The result is the equation, for the exponent `ζ = 1 + b` and the rate `r = ρ log 2 / (1 + b)`. -/
theorem outWeight_eq_sureCount (hb : 0 ≤ b) (S : Situation) (y : S.Out) :
    outWeight (1 + b) (ρ * Real.log 2 / (1 + b)) S y = sureCount b ρ (S.vol y) (S.delay y) := by
  have z0 : 1 + b ≠ 0 := by positivity
  rw [outWeight, sureCount, ← Real.exp_mul, Real.rpow_def_of_pos two_pos, sub_add_cancel_left]
  congr 2
  field_simp

/-- **one term of the first-order condition**, written with the best measure.

* `β`: a number (implicit)
* `h0`, `h1`, `hb`, `hm`: `0 < β`; `β < 1`; `0 ≤ b`; `0 < m`
* `hu`, `hB`, `hW`: `0 < u`; `0 < B`; `0 < W`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `b`: a number of the metric (implicit), with `hb`: not negative
* `m`: the value of the metric (implicit), with `hm`: positive
* `u`: the weight of the outcome (implicit), with `hu`: positive
* `B`: the mean over the plans (implicit), with `hB`: positive
* `W`: the chance under one plan (implicit), with `hW`: positive

The result is the equation. -/
theorem centre_term (h0 : 0 < β) (h1 : β < 1) (hb : 0 ≤ b) {m u B W : ℝ} (hm : 0 < m) (hu : 0 < u)
    (hB : 0 < B) (hW : 0 < W) :
    W * (W / (m ^ ((1 - β) / β) * (u ^ (β - 1) * B ^ (1 - β))) ^ (1 / (1 + b)))
        ^ ((1 + b) * β / (1 - β))
      = m⁻¹ * (u ^ β * (W ^ ((1 + b * β) / (1 - β)) * B ^ (-β))) := by
  obtain ⟨m, rfl⟩ : ∃ x, m = Real.exp x := ⟨_, (Real.exp_log hm).symm⟩
  obtain ⟨u, rfl⟩ : ∃ x, u = Real.exp x := ⟨_, (Real.exp_log hu).symm⟩
  obtain ⟨B, rfl⟩ : ∃ x, B = Real.exp x := ⟨_, (Real.exp_log hB).symm⟩
  obtain ⟨W, rfl⟩ : ∃ x, W = Real.exp x := ⟨_, (Real.exp_log hW).symm⟩
  simp only [← Real.exp_mul, ← Real.exp_add, ← Real.exp_sub, ← Real.exp_neg]
  have b1 : 1 - β ≠ 0 := (sub_pos.2 h1).ne'
  have z0 : 1 + b ≠ 0 := by positivity
  have β0 := h0.ne'
  congr 1
  field_simp
  ring

/-- **no metric with the mean of order `β` has more options than the metric between the two**, where
the latter is at least 0.

* `h`, `hm`, `h0`, `h1`: `GoalFree.SureForm X b ρ`; `GoalFree.AxiomSeenLotMean β X`; `0 < β`; `β <
  1`
* `hS`: `S.Ok`
* `hv`: `1 ≤ GoalFree.betweenValue β (1 + b) (ρ * Real.log 2 / (1 + b)) S`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form, `hm`: after a seen
  lot the metric takes the mean of order `β`
* `β`: the order (implicit), with `h0`, `h1`: between 0 and 1
* `S`: the situation (implicit), with `hS`: its laws, `hv`: the greatest sum is at least 1

The result is the inequality, for the exponent `ζ = 1 + b` and the rate `r = ρ log 2 / (1 + b)`. -/
theorem SureForm.le_betweenValue (h : SureForm X b ρ) (hm : AxiomSeenLotMean β X) (h0 : 0 < β)
    (h1 : β < 1) {S : Situation} (hS : S.Ok)
    (hv : 1 ≤ betweenValue β (1 + b) (ρ * Real.log 2 / (1 + b)) S) :
    (2 : ℝ) ^ (β * X S) ≤ betweenValue β (1 + b) (ρ * Real.log 2 / (1 + b)) S := by
  have b0 := h.vol
  have b1 : 0 < 1 - β := sub_pos.2 h1
  have z0 : 0 < 1 + b := by linarith
  obtain ⟨p, hp, e, hf⟩ := exists_betweenFirst h0 h1 (le_add_of_nonneg_right b0)
    (ρ * Real.log 2 / (1 + b)) hS
  obtain ⟨m, hm'⟩ : ∃ m, betweenValue β (1 + b) (ρ * Real.log 2 / (1 + b)) S = m := ⟨_, rfl⟩
  unfold betweenSum at e
  simp only [hm', add_sub_cancel_left, outWeight_eq_sureCount b0] at e hf hv ⊢
  have m0 : 0 < m := one_pos.trans_le hv
  obtain ⟨u, hu⟩ : ∃ u : S.Out → ℝ, ∀ y, sureCount b ρ (S.vol y) (S.delay y) = u y :=
    ⟨_, fun _ => rfl⟩
  have u0 : ∀ y, 0 < u y := fun y => hu y ▸ sureCount_pos (hS.vol y) _
  obtain ⟨B, hB⟩ : ∃ B : S.Out → ℝ, ∀ y,
      ∑ j, p j * S.menu.law j y ^ ((1 + b * β) / (1 - β)) = B y := ⟨_, fun _ => rfl⟩
  have B0 : ∀ y, 0 ≤ B y := fun y => hB y ▸ Finset.sum_nonneg fun j _ =>
    mul_nonneg (hp.1 j) (Real.rpow_nonneg ((hS.menu j).1 y) _)
  simp only [hB, hu] at e hf
  have t0 : (1 + b * β) / (1 - β) ≠ 0 :=
    (div_pos (by linarith [mul_nonneg b0 h0.le]) b1).ne'
  obtain ⟨M, hM⟩ : ∃ M, m ^ ((1 - β) / β) = M := ⟨_, rfl⟩
  have M0 : 0 < M := hM ▸ Real.rpow_pos_of_pos m0 _
  have M1 : 1 ≤ M := hM ▸ Real.one_le_rpow hv (div_pos b1 h0).le
  have Mm : (M * m) ^ β = m := by
    rw [← hM, ← Real.rpow_add_one m0.ne', ← Real.rpow_mul m0.le,
      show ((1 - β) / β + 1) * β = 1 by field_simp; ring, Real.rpow_one]
  -- the best measure, with a small number where no plan leads
  have key : ∀ ε : ℝ, 0 < ε → (2 : ℝ) ^ (β * X S) ≤ (M * m + Fintype.card S.Out * ε) ^ β := by
    intro ε ε0
    classical
    obtain ⟨g, g1, g2⟩ : ∃ g : S.Out → ℝ, (∀ y, B y = 0 → g y = (ε / u y) ^ (1 / (1 + b))) ∧
        ∀ y, B y ≠ 0 → g y = (M * (u y ^ (β - 1) * B y ^ (1 - β))) ^ (1 / (1 + b)) :=
      ⟨fun y => if B y = 0 then (ε / u y) ^ (1 / (1 + b))
        else (M * (u y ^ (β - 1) * B y ^ (1 - β))) ^ (1 / (1 + b)),
        fun y hy => ite_eq_left hy, fun y hy => ite_eq_right hy⟩
    have B1 : ∀ y, B y ≠ 0 → 0 < B y := fun y hy => lt_of_le_of_ne (B0 y) (Ne.symm hy)
    have r0 : ∀ y, B y ≠ 0 → 0 < M * (u y ^ (β - 1) * B y ^ (1 - β)) := fun y hy =>
      mul_pos M0 (mul_pos (Real.rpow_pos_of_pos (u0 y) _) (Real.rpow_pos_of_pos (B1 y hy) _))
    have g0 : ∀ y, 0 < g y := fun y => by
      by_cases hy : B y = 0
      · rw [g1 y hy]
        exact Real.rpow_pos_of_pos (div_pos ε0 (u0 y)) _
      · rw [g2 y hy]
        exact Real.rpow_pos_of_pos (r0 y hy) _
    have root : ∀ x : ℝ, 0 < x → (x ^ (1 / (1 + b))) ^ (1 + b) = x := fun x hx => by
      rw [← Real.rpow_mul hx.le, one_div_mul_cancel z0.ne', Real.rpow_one]
    have gz : ∀ y, M * (u y ^ β * B y ^ (1 - β)) ≤ g y ^ (1 + b) * u y ∧
        g y ^ (1 + b) * u y ≤ M * (u y ^ β * B y ^ (1 - β)) + ε := fun y => by
      by_cases hy : B y = 0
      · rw [g1 y hy, root _ (div_pos ε0 (u0 y)), div_mul_cancel₀ _ (u0 y).ne', hy,
          Real.zero_rpow b1.ne', mul_zero, mul_zero, zero_add]
        exact ⟨ε0.le, le_rfl⟩
      · have : M * (u y ^ (β - 1) * B y ^ (1 - β)) * u y = M * (u y ^ β * B y ^ (1 - β)) := by
          rw [Real.rpow_sub_one (u0 y).ne']
          field_simp [(u0 y).ne']
        rw [g2 y hy, root _ (r0 y hy), this]
        exact ⟨le_rfl, le_add_of_nonneg_right ε0.le⟩
    have lo : M * m ≤ ∑ y, g y ^ (1 + b) * u y := by
      rw [e, Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => (gz y).1
    have up : ∑ y, g y ^ (1 + b) * u y ≤ M * m + Fintype.card S.Out * ε := by
      rw [e, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun y _ => (gz y).2
    have l := h.le_of_ratioMean hm h0 h1 hS g0 (fun i => ?_) ?_
    · simp only [hu] at l
      exact l.trans (Real.rpow_le_rpow ((mul_pos M0 m0).le.trans lo) up h0.le)
    · have q : ∀ y, S.menu.law i y * (S.menu.law i y / g y) ^ ((1 + b) * β / (1 - β))
          = m⁻¹ * (u y ^ β * (S.menu.law i y ^ ((1 + b * β) / (1 - β)) * B y ^ (-β))) := fun y => by
        rcases eq_or_ne (S.menu.law i y) 0 with hw | hw
        · rw [hw, zero_mul, Real.zero_rpow t0, zero_mul, mul_zero, mul_zero]
        · have hb : B y ≠ 0 := fun hb => hw ((hf i).1 y hb)
          rw [g2 y hb, ← hM]
          exact centre_term h0 h1 b0 m0 (u0 y) (B1 y hb)
            (lt_of_le_of_ne ((hS.menu i).1 y) (Ne.symm hw))
      unfold ratioMean
      rw [Finset.sum_congr rfl fun y _ => q y, ← Finset.mul_sum, inv_mul_le_iff₀ m0, mul_one]
      exact (hf i).2
    · simp only [hu]
      exact (one_le_mul_of_one_le_of_one_le M1 hv).trans lo
  have l : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have l2 := (l.const_mul (Fintype.card S.Out : ℝ)).const_add (M * m)
  rw [mul_zero, add_zero] at l2
  exact (ge_of_tendsto (l2.rpow_const (Or.inr h0.le))
    (eventually_mem_nhdsWithin.mono fun ε hε => key ε hε)).trans Mm.le

end GoalFree

end SafeAgents
