import Trial.Power.Axioms.TwoRatesWait

/-!
# A small later loss still makes a promise pay

The one-stay promise sum is strictly positive whenever the promised continuation
count is strictly larger.  Consequently, even without any ordering of the two
rates, a sufficiently small later loss gives a strict binding gain, both in
`V_L` and in long-term power `L`.
-/

namespace SafeAgents.TwoRates

open Finset Filter

/-- The one-stay promise sum is positive for a strictly larger continuation
count.  No comparison between `a` and `g` is needed. -/
theorem promiseSum_one_pos {κ g θ a Vx Vy : ℝ}
    (hκ : 0 < κ) (hg0 : 0 < g) (hg1 : g < 1) (hθ : 0 < θ) (ha : 0 < a)
    (hVx : 0 < Vx) (hVxy : Vx < Vy) :
    0 < promiseSum κ g θ (waitCount a Vx) (waitCount a Vy) 1 := by
  have hcount : waitCount a Vx 1 < waitCount a Vy 1 := by
    change 1 + a * Vx < 1 + a * Vy
    nlinarith [mul_lt_mul_of_pos_left hVxy ha]
  have hxpos : 0 < waitCount a Vx 1 := by
    change 0 < 1 + a * Vx
    positivity
  have hloss : lossAt θ (waitCount a Vy 1) < lossAt θ (waitCount a Vx 1) := by
    exact Real.rpow_lt_rpow_of_neg hxpos hcount (neg_lt_zero.mpr hθ)
  simp only [promiseSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_one]
  exact mul_pos (mul_pos hκ (sub_pos.mpr hg1))
    (mul_pos (inv_pos.mpr hg0) (sub_pos.mpr hloss))

/-- For constant continuations, a promise pays exactly when its later loss is
smaller than the promise sum. -/
theorem waitHier_promise_pays_iff {K : ℕ} {d : ℝ} (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : m.p₀ = 1)
    {Vx0 Vy0 Lx Ly : ℝ} (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) :
    (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] <
        (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] ↔
      Ly - Lx < promiseSum (1 / m.ωr) (expFactor m.ωr d) (m.η / m.ζ)
        (waitCount (expFactor m.ωH d ^ m.ζ) Vx0)
        (waitCount (expFactor m.ωH d ^ m.ζ) Vy0) K := by
  have hid := waitHier_metricVL_sub_const K d m hζ hξ hη hp hVx hVy
    (Lx := Lx) (Ly := Ly)
  have hg : 0 < (expFactor m.ωr d) ^ K := pow_pos (Real.exp_pos _) K
  rw [← sub_pos, hid]
  constructor
  · intro h
    have h' : (expFactor m.ωr d) ^ K * 0 <
        (expFactor m.ωr d) ^ K *
          (promiseSum (1 / m.ωr) (expFactor m.ωr d) (m.η / m.ζ)
            (waitCount (expFactor m.ωH d ^ m.ζ) Vx0)
            (waitCount (expFactor m.ωH d ^ m.ζ) Vy0) K + (Lx - Ly)) := by
      simpa using h
    have hpos := lt_of_mul_lt_mul_left h' hg.le
    linarith
  · intro h
    apply mul_pos hg
    linarith

/-- Some binding gain survives every choice of finite rates: after one stay, a
strictly larger continuation count with sufficiently small positive later loss
strictly lowers `V_L` and strictly raises long-term power. -/
theorem waitHier_exists_binding_gain_one {d : ℝ} (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hr : 0 < m.ωr)
    (hp : m.p₀ = 1) :
    ∃ (Vx0 Vy0 Lx Ly : ℝ), 1 ≤ Vx0 ∧ Vx0 < Vy0 ∧ 0 < Lx ∧ 0 < Ly ∧
      (waitHier 1 d).metricVL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] <
        (waitHier 1 d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] ∧
      (waitHier 1 d).metricL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] <
        (waitHier 1 d).metricL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] := by
  let S := promiseSum (1 / m.ωr) (expFactor m.ωr d) (m.η / m.ζ)
    (waitCount (expFactor m.ωH d ^ m.ζ) 1)
    (waitCount (expFactor m.ωH d ^ m.ζ) 2) 1
  have hS : 0 < S := by
    dsimp [S]
    exact promiseSum_one_pos (one_div_pos.mpr hr) (Real.exp_pos _)
      (expFactor_lt_one hr hd) (div_pos hη hζ)
      (Real.rpow_pos_of_pos (Real.exp_pos _) _) zero_lt_one one_lt_two
  have hVL :
      (waitHier 1 d).metricVL m (fun _ _ => (2 : ℝ)) (fun _ => 1 + S / 2) [⟨(), 0⟩] <
        (waitHier 1 d).metricVL m (fun _ _ => (1 : ℝ)) (fun _ => 1) [⟨(), 0⟩] := by
    apply (waitHier_promise_pays_iff (K := 1) m hζ hξ hη hp
      (Vx0 := 1) (Vy0 := 2) (Lx := 1) (Ly := 1 + S / 2) le_rfl (by norm_num)).2
    change 1 + S / 2 - 1 < S
    linarith
  have hL := waitHier_metricL_lt_of_metricVL_lt (K := 1) hd m hζ hξ hη hr hp
    (fun _ _ => (1 : ℝ)) (fun _ _ => (2 : ℝ))
    (fun _ _ => le_rfl) (fun _ _ => show (1 : ℝ) ≤ 2 by norm_num)
    (fun _ => 1) (fun _ => 1 + S / 2) one_pos (by positivity) hVL
  exact ⟨1, 2, 1, 1 + S / 2, le_rfl, one_lt_two, one_pos, by positivity, hVL, hL⟩

end SafeAgents.TwoRates
