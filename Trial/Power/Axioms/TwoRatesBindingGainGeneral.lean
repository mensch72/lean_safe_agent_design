import Trial.Power.Axioms.TwoRatesBindingGain

/-!
# Binding gain for a general unit volume and every positive horizon

The merged `TwoRatesBindingGain.lean` records the exact finite-horizon
criterion and the existence of a strict binding gain for unit volume
`p₀ = 1` and one stay.  The wait-model identities in `TwoRatesWait.lean`
are already stated for a general unit volume `p₀ > 0`.  This file fills
the matching general-`p₀`, arbitrary-positive-horizon versions:

* `waitHier_promise_pays_iff_gen`: for constant continuations and any
  unit volume `p₀ > 0`, a promise pays in `V_L` exactly when the later
  loss difference is below the `K`-stay promise sum.
* `promiseSum_pos_of_waitCount_lt`: every term of the promise sum is
  strictly positive whenever the promised continuation count is strictly
  larger, so the sum is positive at every positive horizon.
* `waitHier_binding_gain_of_lt_gen`: with the same later loss, raising
  the continuation count strictly lowers `V_L` and strictly raises the
  long-term power `L` at every positive horizon.
* `waitHier_binding_gain_gen` and `waitHier_exists_binding_gain_gen`:
  explicit witnesses (`Vx0 = 1`, `Vy0 = 2`, `Lx = Ly = 1`) and the
  existential form, valid for every finite-rate tuple with `p₀ > 0`.
-/

namespace SafeAgents.TwoRates

/-- Exact finite-horizon binding-gain criterion for constant continuations
and a general positive unit volume `p₀`. -/
theorem waitHier_promise_pays_iff_gen {K : ℕ} {d : ℝ} (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀)
    {Vx0 Vy0 Lx Ly : ℝ} (hVx : 1 ≤ Vx0) (hVy : 1 ≤ Vy0) :
    (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] <
        (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] ↔
      Ly - Lx < promiseSum (1 / m.ωr) (expFactor m.ωr d) (m.η / m.ζ)
        (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) Vx0)
        (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) Vy0) K := by
  have hid := waitHier_metricVL_sub_const_gen K d m hζ hξ hη hp hVx hVy
    (Lx := Lx) (Ly := Ly)
  have hg : 0 < (expFactor m.ωr d) ^ K := pow_pos (Real.exp_pos _) K
  rw [← sub_pos, hid]
  constructor
  · intro h
    have h' : (expFactor m.ωr d) ^ K * 0 <
        (expFactor m.ωr d) ^ K *
          (promiseSum (1 / m.ωr) (expFactor m.ωr d) (m.η / m.ζ)
            (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) Vx0)
            (waitCount (m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ) Vy0) K +
            (Lx - Ly)) := by
      simpa using h
    have hpos := lt_of_mul_lt_mul_left h' hg.le
    linarith
  · intro h
    apply mul_pos hg
    linarith

/-- Every term of the promise sum is positive whenever the promised
continuation count is strictly larger, so the whole sum is positive at
every positive horizon. -/
theorem promiseSum_pos_of_waitCount_lt {κ g θ a Vx0 Vy0 : ℝ} {K : ℕ}
    (hK : 0 < K) (hκ : 0 < κ) (hg0 : 0 < g) (hg1 : g < 1)
    (hθ : 0 < θ) (ha : 0 < a) (hVx : 1 ≤ Vx0) (hVxy : Vx0 < Vy0) :
    0 < promiseSum κ g θ (waitCount a Vx0) (waitCount a Vy0) K := by
  have hterm : ∀ t : ℕ,
      0 < (g⁻¹) ^ (t + 1) *
        (lossAt θ (waitCount a Vx0 (t + 1)) -
          lossAt θ (waitCount a Vy0 (t + 1))) := by
    intro t
    have hpos_coeff : 0 < (g⁻¹) ^ (t + 1) := pow_pos (inv_pos.mpr hg0) _
    have hcount_lt : waitCount a Vx0 (t + 1) < waitCount a Vy0 (t + 1) := by
      have hdiff := waitCount_sub a Vx0 Vy0 (t + 1)
      have hpow : 0 < a ^ (t + 1) := pow_pos ha _
      have hsub : 0 < Vy0 - Vx0 := sub_pos.mpr hVxy
      have hdiffpos : 0 < waitCount a Vy0 (t + 1) - waitCount a Vx0 (t + 1) := by
        rw [hdiff]
        positivity
      linarith
    have hxpos : 0 < waitCount a Vx0 (t + 1) :=
      lt_of_lt_of_le zero_lt_one (one_le_waitCount ha.le hVx (t + 1))
    have hloss : lossAt θ (waitCount a Vy0 (t + 1)) <
        lossAt θ (waitCount a Vx0 (t + 1)) := by
      unfold lossAt
      exact Real.rpow_lt_rpow_of_neg hxpos hcount_lt (neg_lt_zero.mpr hθ)
    exact mul_pos hpos_coeff (sub_pos.mpr hloss)
  unfold promiseSum
  apply mul_pos (mul_pos hκ (sub_pos.mpr hg1))
  exact Finset.sum_pos (fun t _ => hterm t) ⟨0, Finset.mem_range.mpr hK⟩

/-- With the same positive later loss, raising the continuation count
strictly lowers `V_L` at the start and strictly raises the long-term
power `L`, at every positive horizon and for every positive unit volume. -/
theorem waitHier_binding_gain_of_lt_gen {K : ℕ} {d : ℝ} (hK : 0 < K)
    (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hp : 0 < m.p₀)
    {Vx0 Vy0 L : ℝ} (hVx : 1 ≤ Vx0) (hVxy : Vx0 < Vy0) (hL : 0 < L) :
    (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => L) [⟨(), 0⟩] <
        (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => L) [⟨(), 0⟩] ∧
      (waitHier K d).metricL m (fun _ _ => Vx0) (fun _ => L) [⟨(), 0⟩] <
        (waitHier K d).metricL m (fun _ _ => Vy0) (fun _ => L) [⟨(), 0⟩] := by
  set a := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ with ha
  have hapos : 0 < a :=
    mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hg0 : 0 < expFactor m.ωr d := Real.exp_pos _
  have hg1 : expFactor m.ωr d < 1 := expFactor_lt_one hr hd
  have hθ : 0 < m.η / m.ζ := div_pos hη hζ
  have hVy : 1 ≤ Vy0 := le_trans hVx hVxy.le
  have hS : 0 < promiseSum (1 / m.ωr) (expFactor m.ωr d) (m.η / m.ζ)
      (waitCount a Vx0) (waitCount a Vy0) K :=
    promiseSum_pos_of_waitCount_lt hK (one_div_pos.mpr hr) hg0 hg1 hθ hapos hVx hVxy
  have hVL : (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => L) [⟨(), 0⟩] <
      (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => L) [⟨(), 0⟩] := by
    apply (waitHier_promise_pays_iff_gen (K := K) m hζ hξ hη hp
      (Vx0 := Vx0) (Vy0 := Vy0) (Lx := L) (Ly := L) hVx hVy).2
    simpa [ha] using hS
  refine ⟨hVL, ?_⟩
  exact waitHier_metricL_lt_of_metricVL_lt_gen (K := K) hd m hζ hξ hη hr hp
    (fun _ _ => Vx0) (fun _ _ => Vy0)
    (fun _ _ => hVx) (fun _ _ => hVy)
    (fun _ => L) (fun _ => L) hL hL hVL

/-- Explicit strict binding gain for every positive horizon and every
positive unit volume: raising the terminal count from `1` to `2` with the
same positive later loss `1` lowers `V_L` and raises `L`. -/
theorem waitHier_binding_gain_gen {K : ℕ} {d : ℝ} (hK : 0 < K)
    (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hp : 0 < m.p₀) :
    (waitHier K d).metricVL m (fun _ _ => (2 : ℝ)) (fun _ => 1) [⟨(), 0⟩] <
        (waitHier K d).metricVL m (fun _ _ => (1 : ℝ)) (fun _ => 1) [⟨(), 0⟩] ∧
      (waitHier K d).metricL m (fun _ _ => (1 : ℝ)) (fun _ => 1) [⟨(), 0⟩] <
        (waitHier K d).metricL m (fun _ _ => (2 : ℝ)) (fun _ => 1) [⟨(), 0⟩] := by
  exact waitHier_binding_gain_of_lt_gen hK hd m hζ hξ hη hr hp
    (K := K) (Vx0 := 1) (Vy0 := 2) (L := 1) le_rfl one_lt_two one_pos

/-- Existential strict binding gain at every positive horizon for a
general positive unit volume. -/
theorem waitHier_exists_binding_gain_gen {K : ℕ} {d : ℝ} (hK : 0 < K)
    (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hp : 0 < m.p₀) :
    ∃ (Vx0 Vy0 Lx Ly : ℝ), 1 ≤ Vx0 ∧ Vx0 < Vy0 ∧ 0 < Lx ∧ 0 < Ly ∧
      (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] <
        (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] ∧
      (waitHier K d).metricL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] <
        (waitHier K d).metricL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] := by
  refine ⟨1, 2, 1, 1, le_rfl, one_lt_two, one_pos, one_pos, ?_⟩
  exact waitHier_binding_gain_gen hK hd m hζ hξ hη hr hp

/-- Strict binding gain with a strictly larger later loss, arbitrarily
small: for every positive tolerance there are continuation counts and
positive later losses whose difference lies in `(0, ε)` and still a
strict `V_L` decrease and strict `L` increase, at every positive horizon
and for every positive unit volume. -/
theorem waitHier_exists_binding_gain_small_loss_gen {K : ℕ} {d : ℝ} (hK : 0 < K)
    (hd : 0 < d) (m : MetricPar)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hp : 0 < m.p₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Vx0 Vy0 Lx Ly : ℝ), 1 ≤ Vx0 ∧ Vx0 < Vy0 ∧ 0 < Lx ∧ 0 < Ly ∧
      0 < Ly - Lx ∧ Ly - Lx < ε ∧
      (waitHier K d).metricVL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] <
        (waitHier K d).metricVL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] ∧
      (waitHier K d).metricL m (fun _ _ => Vx0) (fun _ => Lx) [⟨(), 0⟩] <
        (waitHier K d).metricL m (fun _ _ => Vy0) (fun _ => Ly) [⟨(), 0⟩] := by
  set a := m.p₀ ^ (m.ζ - 1) * expFactor m.ωH d ^ m.ζ with ha
  have hapos : 0 < a :=
    mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)
  have hg0 : 0 < expFactor m.ωr d := Real.exp_pos _
  have hg1 : expFactor m.ωr d < 1 := expFactor_lt_one hr hd
  have hθ : 0 < m.η / m.ζ := div_pos hη hζ
  set S := promiseSum (1 / m.ωr) (expFactor m.ωr d) (m.η / m.ζ)
      (waitCount a 1) (waitCount a 2) K with hSdef
  have hS : 0 < S :=
    promiseSum_pos_of_waitCount_lt hK (one_div_pos.mpr hr) hg0 hg1 hθ hapos
      le_rfl one_lt_two
  let δ : ℝ := min S ε / 2
  have hδpos : 0 < δ := half_pos (lt_min hS hε)
  have hδltS : δ < S := by
    have hle : δ ≤ S / 2 := div_le_div_of_nonneg_right (min_le_left S ε) (by norm_num)
    linarith
  have hδltε : δ < ε := by
    have hle : δ ≤ ε / 2 := div_le_div_of_nonneg_right (min_le_right S ε) (by norm_num)
    linarith
  have hVL : (waitHier K d).metricVL m (fun _ _ => (2 : ℝ)) (fun _ => 1 + δ) [⟨(), 0⟩] <
      (waitHier K d).metricVL m (fun _ _ => (1 : ℝ)) (fun _ => 1) [⟨(), 0⟩] := by
    apply (waitHier_promise_pays_iff_gen (K := K) m hζ hξ hη hp
      (Vx0 := 1) (Vy0 := 2) (Lx := 1) (Ly := 1 + δ) le_rfl (by norm_num)).2
    have hsub : (1 + δ) - 1 = δ := by ring
    rw [hsub]
    simpa [ha, hSdef] using hδltS
  have hL : (waitHier K d).metricL m (fun _ _ => (1 : ℝ)) (fun _ => 1) [⟨(), 0⟩] <
      (waitHier K d).metricL m (fun _ _ => (2 : ℝ)) (fun _ => 1 + δ) [⟨(), 0⟩] := by
    exact waitHier_metricL_lt_of_metricVL_lt_gen (K := K) hd m hζ hξ hη hr hp
      (fun _ _ => (1 : ℝ)) (fun _ _ => (2 : ℝ))
      (fun _ _ => le_rfl) (fun _ _ => show (1 : ℝ) ≤ 2 by norm_num)
      (fun _ => 1) (fun _ => 1 + δ) one_pos (by linarith) hVL
  refine ⟨1, 2, 1, 1 + δ, le_rfl, one_lt_two, one_pos, by linarith, ?_, ?_, hVL, hL⟩
  · linarith
  · linarith

end SafeAgents.TwoRates
