import Trial.Rules.RoughMissing

/-!
# A tighter growth recurrence for the soft rule

The common bound `ruleBound` multiplies both the old error and the new one-step error by
`pace`.  The actual `StepGrowth` constraints only require the new error to be added.  This file
keeps the existing policy estimate `ruleHalf`, but uses the least power and long-term-level bounds
compatible with that estimate and the two one-step constraints.
-/

namespace SafeAgents.Rough.TightRecurrence

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough

variable {H A Ar ι : Type} {St : ι → Type} {εV εL ε₀ : ℝ} {δ d : ℝ}

/-- Power-error recurrence using the existing soft-policy error estimate. -/
noncomputable def powerRec (m : MetricPar) (εV εL ε₀ : ℝ) : ℕ → ℝ
  | 0 => ε₀
  | n + 1 => powerRec m εV εL ε₀ n + (εV + 2 * ruleHalf m εV εL ε₀ (n + 1))

/-- Long-term-level error recurrence: take the larger of the current-move and later-move needs. -/
noncomputable def longRec (m : MetricPar) (εV εL ε₀ : ℝ) : ℕ → ℝ
  | 0 => ε₀
  | n + 1 => max
      (2 * max 1 (1 / m.η) * ruleHalf m εV εL ε₀ (n + 1) +
        (powerRec m εV εL ε₀ n + εV + εL))
      (2 * ruleHalf m εV εL ε₀ (n + 1) / m.η + (longRec m εV εL ε₀ n + εL))

/-- The two recurrences satisfy the one-step constraints with the original policy bound. -/
theorem growthRule (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) :
    StepGrowth m εV εL ε₀ (powerRec m εV εL ε₀) (longRec m εV εL ε₀)
      (ruleHalf m εV εL ε₀) := by
  have b0 := fun n => ruleBound_nonneg (m := m) hβ h1 h2 h0 n
  have x0 : ∀ n, 0 ≤ ruleHalf m εV εL ε₀ n := fun n => by
    cases n with
    | zero => exact le_rfl
    | succ n => exact mul_nonneg hβ (add_nonneg (b0 n) h2)
  have hμ : m.η * max 1 (1 / m.η) = max 1 m.η := by
    rw [mul_max_of_nonneg _ _ hη.le, mul_one, mul_one_div_cancel hη.ne', max_comm]
  refine
    { smallV := h1
      smallL := h2
      startV := by simp [powerRec]
      startL := by simp [longRec]
      edge := h0
      rob := x0
      count := fun n => by
        simp only [powerRec]
        exact le_rfl
      now := fun n => ?_
      later := fun n => ?_ }
  · let x := ruleHalf m εV εL ε₀ (n + 1)
    let E := powerRec m εV εL ε₀ n
    have hid : m.η * (2 * max 1 (1 / m.η) * x + (E + εV + εL)) =
        2 * max 1 m.η * x + m.η * (E + εV + εL) := by
      calc
        _ = 2 * (m.η * max 1 (1 / m.η)) * x + m.η * (E + εV + εL) := by ring
        _ = _ := by rw [hμ]
    rw [← hid]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hη.le
  · let x := ruleHalf m εV εL ε₀ (n + 1)
    let F := longRec m εV εL ε₀ n
    have hid : m.η * (2 * x / m.η + (F + εL)) = 2 * x + m.η * (F + εL) := by
      field_simp [hη.ne']
    rw [← hid]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le

/-- `powerRec` is the least power sequence compatible with any growth proof using `ruleHalf`. -/
theorem powerRec_le_of_growth {E F : ℕ → ℝ} (m : MetricPar)
    (hG : StepGrowth m εV εL ε₀ E F (ruleHalf m εV εL ε₀)) (n : ℕ) :
    powerRec m εV εL ε₀ n ≤ E n := by
  induction n with
  | zero => exact hG.startV
  | succ n ih =>
      rw [powerRec]
      exact (add_le_add ih le_rfl).trans (hG.count n)

/-- `longRec` is the least long-term-level sequence compatible with any growth proof using
`ruleHalf`. -/
theorem longRec_le_of_growth {E F : ℕ → ℝ} (m : MetricPar) (hη : 0 < m.η)
    (hG : StepGrowth m εV εL ε₀ E F (ruleHalf m εV εL ε₀)) (n : ℕ) :
    longRec m εV εL ε₀ n ≤ F n := by
  have hμ : m.η * max 1 (1 / m.η) = max 1 m.η := by
    rw [mul_max_of_nonneg _ _ hη.le, mul_one, mul_one_div_cancel hη.ne', max_comm]
  induction n with
  | zero => exact hG.startL
  | succ n ih =>
      rw [longRec]
      apply max_le
      · have hp := powerRec_le_of_growth (E := E) (F := F) m hG n
        refine le_of_mul_le_mul_left ?_ hη
        calc
          m.η * (2 * max 1 (1 / m.η) * ruleHalf m εV εL ε₀ (n + 1) +
              (powerRec m εV εL ε₀ n + εV + εL)) ≤
              m.η * (2 * max 1 (1 / m.η) * ruleHalf m εV εL ε₀ (n + 1) +
                (E n + εV + εL)) := by
            apply mul_le_mul_of_nonneg_left _ hη.le
            linarith
          _ = 2 * max 1 m.η * ruleHalf m εV εL ε₀ (n + 1) +
              m.η * (E n + εV + εL) := by
            calc
              _ = 2 * (m.η * max 1 (1 / m.η)) * ruleHalf m εV εL ε₀ (n + 1) +
                  m.η * (E n + εV + εL) := by ring
              _ = _ := by rw [hμ]
          _ ≤ m.η * F (n + 1) := hG.now n
      · refine le_of_mul_le_mul_left ?_ hη
        calc
          m.η * (2 * ruleHalf m εV εL ε₀ (n + 1) / m.η +
              (longRec m εV εL ε₀ n + εL)) =
              2 * ruleHalf m εV εL ε₀ (n + 1) + m.η * (longRec m εV εL ε₀ n + εL) := by
            field_simp [hη.ne']
          _ ≤ 2 * ruleHalf m εV εL ε₀ (n + 1) + m.η * (F n + εL) := by
            have hi : longRec m εV εL ε₀ n + εL ≤ F n + εL := add_le_add ih le_rfl
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hη.le)
          _ ≤ m.η * F (n + 1) := hG.later n

/-- Both recursive bounds are nowhere above the original common closed-form bound. -/
theorem rec_le_ruleBound (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) (n : ℕ) :
    powerRec m εV εL ε₀ n ≤ ruleBound m εV εL ε₀ n ∧
      longRec m εV εL ε₀ n ≤ ruleBound m εV εL ε₀ n := by
  let G := stepGrowth_rule (εV := εV) (εL := εL) (ε₀ := ε₀) m hη hβ h1 h2 h0
  exact ⟨powerRec_le_of_growth m G n, longRec_le_of_growth m hη G n⟩

/-- The recursive power bound is nonnegative. -/
theorem powerRec_nonneg (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) (n : ℕ) :
    0 ≤ powerRec m εV εL ε₀ n := by
  let G := growthRule (εV := εV) (εL := εL) (ε₀ := ε₀) m hη hβ h1 h2 h0
  exact G.edge.trans (G.startV.trans (G.monoV (Nat.zero_le n)))

section Hierarchy

variable [Fintype H] {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ}

/-- **A tighter soft-rule bound.**  The policy estimate is unchanged, but power and long-term
level use their own least recurrences rather than the common closed-form `ruleBound`.  The robot's
probabilities are also bounded by the recursive power bound. -/
theorem steps_rule_rec [Nonempty H] (h : StepNear N N' p εV εL ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) {p' : Sit ι St → Ar → ℝ}
    (hc : N.Consistent p) (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        powerRec N.par εV εL ε₀ (N'.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤ powerRec N.par εV εL ε₀ (N'.base.rank s) ∧
        |N.L p s - N'.L p' s| ≤ longRec N.par εV εL ε₀ (N'.base.rank s) ∧
          (N.Moves s → ∀ a ∈ N.base.menuAt s,
            Upto (powerRec N.par εV εL ε₀ (N'.base.rank s)) (p s a) (p' s a)) := by
  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  have hG := growthRule (εV := εV) (εL := εL) (ε₀ := ε₀) N.par hη hβ h1 h2 h0
  have hr := steps_policies h hN hN' hS hS' hξ hη hβ h1 h2 h0 hc hc'
    (N'.base.rank s + 1)
  obtain ⟨c1, c2⟩ := steps_core h hN hN' hS hS' hξ hη hG hp hp' hr s (Nat.lt_succ_self _)
  have c3 : ∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
      powerRec N.par εV εL ε₀ (N'.base.rank s) := fun j =>
    (levelI_upto hS.zeta (zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s))
      (zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' (h.laws.2 hp') j s))).2 (c1 j)
  refine ⟨c3, ?_, ?_, fun hM a ha => ?_⟩
  · rw [OpenHier.P_eq, OpenHier.P_eq, h.xi, h.humans, h.zeta]
    exact (levelP_upto hξ hS.humans hS.humans (d := 0) c3
      fun j => upto_self (mul_zero _).ge (hS.humans j).le).trans_eq (zero_add _)
  · rw [L_eq, L_eq, h.eta]
    exact (levelL_upto hη (OpenHier.VL_pos hN hS hp s)
      (OpenHier.VL_pos hN' hS' (h.laws.2 hp') s)).2 c2
  · obtain ⟨m, hm⟩ : ∃ m, N'.base.rank s = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (rank_moves hN' hS' ((h.moves s).2 hM))).symm⟩
    obtain ⟨τ, hτ, hτ'⟩ := hr s hM (Nat.lt_succ_self _)
    have b1 : Upto (ruleHalf N.par εV εL ε₀ (N'.base.rank s)) (2 ^ (0 : ℝ)) ((2 : ℝ) ^ τ) := by
      refine upto_two_rpow ?_
      rw [zero_sub, abs_neg]
      exact hτ
    have b2 := (b1.const_mul ((hp s hM).1 a)).trans
      (by rw [mul_comm]; exact (hτ' a ha).symm : Upto _ (p s a * (2 : ℝ) ^ τ) (p' s a))
    rw [Real.rpow_zero, mul_one] at b2
    refine b2.mono ((hp s hM).1 a) ((hp' s hM).1 a) ?_
    rw [hm]
    have b3 := hG.count m
    have b4 := powerRec_nonneg (εV := εV) (εL := εL) (ε₀ := ε₀) N.par hη hβ h1 h2 h0 m
    have b5 := hG.rob (m + 1)
    linarith


/-- **Missing waypoints and volume errors under the soft rule:** the tighter recursive bounds apply
directly to `OtherWays.stepNear`. -/
theorem otherWays_steps_rule_rec [Nonempty H] (h : OtherWays N N' p δ d ε₀)
    (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hd : 0 ≤ d) (he : 0 ≤ ε₀) (h0 : 0 ≤ δ) (h1 : δ < 1)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        powerRec N.par ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ) 0 ε₀ (N'.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤
        powerRec N.par ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ) 0 ε₀ (N'.base.rank s) ∧
        |N.L p s - N'.L p' s| ≤
          longRec N.par ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ) 0 ε₀ (N'.base.rank s) ∧
          (N.Moves s → ∀ a ∈ N.base.menuAt s,
            Upto (powerRec N.par ((bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ) 0 ε₀
              (N'.base.rank s)) (p s a) (p' s a)) := by
  have hp := consistent_laws hN hc
  have e0 : 0 ≤ (bitsLost δ + |1 - N.par.ζ| * d) / N.par.ζ :=
    div_nonneg (add_nonneg (bitsLost_nonneg h0 h1) (mul_nonneg (abs_nonneg _) hd)) hS.zeta.le
  exact steps_rule_rec (h.stepNear hN hS hS' hp hd h0 h1) hN hN' hS hS' hξ hη hβ
    e0 le_rfl he hc hc' s

/-- **Misplaced chance under the soft rule:** the tighter recursive bounds apply directly to
`OtherChances.stepNear`, with its exact power and long-term one-step constants. -/
theorem otherChances_steps_rule_rec [Nonempty H] (h : OtherChances N N' p δ ε₀)
    (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (he : 0 ≤ ε₀) (h0 : 0 ≤ δ) (h1 : δ < 1)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        powerRec N.par (bitsLost δ / min N.par.ζ 1) (bitsLost δ / N.par.η) ε₀
          (N'.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤
        powerRec N.par (bitsLost δ / min N.par.ζ 1) (bitsLost δ / N.par.η) ε₀
          (N'.base.rank s) ∧
        |N.L p s - N'.L p' s| ≤
          longRec N.par (bitsLost δ / min N.par.ζ 1) (bitsLost δ / N.par.η) ε₀
            (N'.base.rank s) ∧
          (N.Moves s → ∀ a ∈ N.base.menuAt s,
            Upto (powerRec N.par (bitsLost δ / min N.par.ζ 1) (bitsLost δ / N.par.η) ε₀
              (N'.base.rank s)) (p s a) (p' s a)) := by
  have hp := consistent_laws hN hc
  have eV : 0 ≤ bitsLost δ / min N.par.ζ 1 :=
    div_nonneg (bitsLost_nonneg h0 h1) (lt_min hS.zeta one_pos).le
  have eL : 0 ≤ bitsLost δ / N.par.η := div_nonneg (bitsLost_nonneg h0 h1) hη.le
  exact steps_rule_rec (h.stepNear hN hS hS' hη hp h0 h1) hN hN' hS hS' hξ hη hβ
    eV eL he hc hc' s

end Hierarchy

/-- The policy error with one move left depends only on the edge and long-term step errors. -/
theorem ruleHalf_one' (m : MetricPar) (εV εL ε₀ : ℝ) :
    ruleHalf m εV εL ε₀ 1 = m.β * (ε₀ + εL) := by
  simp [ruleHalf, ruleBound]

/-- The exact recursive power bound with one move left. -/
theorem powerRec_one' (m : MetricPar) (εV εL ε₀ : ℝ) :
    powerRec m εV εL ε₀ 1 = ε₀ + εV + 2 * m.β * (ε₀ + εL) := by
  rw [powerRec, ruleHalf_one']
  simp only [powerRec]
  ring

/-- The exact recursive long-term-level bound with one move left, before comparing its two branches. -/
theorem longRec_one' (m : MetricPar) (εV εL ε₀ : ℝ) :
    longRec m εV εL ε₀ 1 = max
      (ε₀ + εV + εL + 2 * m.β * max 1 (1 / m.η) * (ε₀ + εL))
      (ε₀ + εL + 2 * m.β * (ε₀ + εL) / m.η) := by
  rw [longRec, ruleHalf_one']
  simp only [powerRec, longRec]
  congr 1 <;> ring

/-- With one move left, the current-move branch dominates the later-move branch. -/
theorem longLater_one_le (m : MetricPar) (hβ : 0 ≤ m.β)
    (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) :
    ε₀ + εL + 2 * m.β * (ε₀ + εL) / m.η ≤
      ε₀ + εV + εL + 2 * m.β * max 1 (1 / m.η) * (ε₀ + εL) := by
  have hμ : 1 / m.η ≤ max 1 (1 / m.η) := le_max_right _ _
  have hc : 0 ≤ 2 * m.β * (ε₀ + εL) := by positivity
  have hm := mul_le_mul_of_nonneg_left hμ hc
  have hd : 2 * m.β * (ε₀ + εL) / m.η =
      (2 * m.β * (ε₀ + εL)) * (1 / m.η) := by ring
  rw [hd]
  nlinarith

/-- With one move left, the long-term recurrence is just its current-move branch. -/
theorem longRec_one_eq (m : MetricPar) (hβ : 0 ≤ m.β)
    (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) :
    longRec m εV εL ε₀ 1 =
      ε₀ + εV + εL + 2 * m.β * max 1 (1 / m.η) * (ε₀ + εL) := by
  rw [longRec_one', max_eq_left (longLater_one_le m hβ h1 h2 h0)]

/-- The common closed-form bound with one move left. -/
theorem ruleBound_one' (m : MetricPar) (εV εL ε₀ : ℝ) :
    ruleBound m εV εL ε₀ 1 = pace m * (ε₀ + εV + εL) := by
  simp only [ruleBound, pow_one, Nat.cast_one, one_mul]
  ring

/-- **The old power bound is strictly improvable after one move** when softness and the power
step error are positive. -/
theorem powerRec_one_lt_ruleBound (m : MetricPar) (hβ : 0 < m.β)
    (h1 : 0 < εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) :
    powerRec m εV εL ε₀ 1 < ruleBound m εV εL ε₀ 1 := by
  rw [powerRec_one', ruleBound_one']
  have hμ : 0 < max 1 (1 / m.η) := zero_lt_one.trans_le (le_max_left _ _)
  have hμ1 : 1 ≤ max 1 (1 / m.η) := le_max_left _ _
  have hp : 0 < 2 * m.β * max 1 (1 / m.η) * εV := by positivity
  have hn : 0 ≤ 2 * m.β * (max 1 (1 / m.η) - 1) * (ε₀ + εL) := by positivity
  unfold pace
  nlinarith

/-- **The old long-term-level bound is strictly improvable after one move** when softness and the
power step error are positive. -/
theorem longRec_one_lt_ruleBound (m : MetricPar) (hβ : 0 < m.β)
    (h1 : 0 < εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀) :
    longRec m εV εL ε₀ 1 < ruleBound m εV εL ε₀ 1 := by
  rw [longRec_one_eq m hβ.le h1.le h2 h0, ruleBound_one']
  have hμ : 0 < max 1 (1 / m.η) := zero_lt_one.trans_le (le_max_left _ _)
  have hp : 0 < 2 * m.β * max 1 (1 / m.η) * εV := by positivity
  unfold pace
  nlinarith

/-- A positive missing share costs a positive number of bits. -/
theorem bitsLost_pos' (hδ : 0 < δ) (h1 : δ < 1) : 0 < bitsLost δ := by
  have hlog : Real.logb 2 (1 - δ) < 0 :=
    Real.logb_neg (by norm_num) (by linarith) (by linarith)
  unfold bitsLost
  linarith

/-- For missing waypoints, the old one-move power bound is strictly above the recursive bound. -/
theorem missing_power_one_lt_ruleBound (m : MetricPar) (hζ : 0 < m.ζ) (hβ : 0 < m.β)
    (hd : 0 ≤ d) (hδ : 0 < δ) (h1 : δ < 1) (h0 : 0 ≤ ε₀) :
    powerRec m ((bitsLost δ + |1 - m.ζ| * d) / m.ζ) 0 ε₀ 1 <
      ruleBound m ((bitsLost δ + |1 - m.ζ| * d) / m.ζ) 0 ε₀ 1 := by
  have hb := bitsLost_pos' hδ h1
  have hv : 0 < (bitsLost δ + |1 - m.ζ| * d) / m.ζ :=
    div_pos (add_pos_of_pos_of_nonneg hb (mul_nonneg (abs_nonneg _) hd)) hζ
  exact powerRec_one_lt_ruleBound m hβ hv le_rfl h0

/-- For missing waypoints, the old one-move long-term-level bound is strictly improvable. -/
theorem missing_long_one_lt_ruleBound (m : MetricPar) (hζ : 0 < m.ζ) (hβ : 0 < m.β)
    (hd : 0 ≤ d) (hδ : 0 < δ) (h1 : δ < 1) (h0 : 0 ≤ ε₀) :
    longRec m ((bitsLost δ + |1 - m.ζ| * d) / m.ζ) 0 ε₀ 1 <
      ruleBound m ((bitsLost δ + |1 - m.ζ| * d) / m.ζ) 0 ε₀ 1 := by
  have hb := bitsLost_pos' hδ h1
  have hv : 0 < (bitsLost δ + |1 - m.ζ| * d) / m.ζ :=
    div_pos (add_pos_of_pos_of_nonneg hb (mul_nonneg (abs_nonneg _) hd)) hζ
  exact longRec_one_lt_ruleBound m hβ hv le_rfl h0

/-- For misplaced chance, the old one-move power bound is strictly above the recursive bound. -/
theorem misplaced_power_one_lt_ruleBound (m : MetricPar) (hζ : 0 < m.ζ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hδ : 0 < δ) (h1 : δ < 1) (h0 : 0 ≤ ε₀) :
    powerRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) ε₀ 1 <
      ruleBound m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) ε₀ 1 := by
  have hb := bitsLost_pos' hδ h1
  have hm : 0 < min m.ζ 1 := lt_min hζ zero_lt_one
  have hv : 0 < bitsLost δ / min m.ζ 1 := div_pos hb hm
  have hL : 0 ≤ bitsLost δ / m.η := div_nonneg hb.le hη.le
  exact powerRec_one_lt_ruleBound m hβ hv hL h0

/-- For misplaced chance, the old one-move long-term-level bound is strictly improvable. -/
theorem misplaced_long_one_lt_ruleBound (m : MetricPar) (hζ : 0 < m.ζ) (hη : 0 < m.η)
    (hβ : 0 < m.β) (hδ : 0 < δ) (h1 : δ < 1) (h0 : 0 ≤ ε₀) :
    longRec m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) ε₀ 1 <
      ruleBound m (bitsLost δ / min m.ζ 1) (bitsLost δ / m.η) ε₀ 1 := by
  have hb := bitsLost_pos' hδ h1
  have hm : 0 < min m.ζ 1 := lt_min hζ zero_lt_one
  have hv : 0 < bitsLost δ / min m.ζ 1 := div_pos hb hm
  have hL : 0 ≤ bitsLost δ / m.η := div_nonneg hb.le hη.le
  exact longRec_one_lt_ruleBound m hβ hv hL h0

end SafeAgents.Rough.TightRecurrence
