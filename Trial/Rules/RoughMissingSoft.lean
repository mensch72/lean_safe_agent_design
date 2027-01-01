import Trial.Rules.RoughMissing

/-!
# Missing waypoints and wrong volumes under the soft rule

`OtherWays.stepNear` has no direct long-term-level error: its `εL` is zero.
The bounds below keep the power and long-term-level errors separate instead of
charging both to the common `ruleBound`. The policy shift at the next move is
`β` times the preceding long-term-level bound.
-/

namespace SafeAgents.Rough.MissingSoft

open Hierarchy Constrained Finset

/-- Separate power and long-term-level bounds when the one-step `VL` error is zero. -/
noncomputable def wayBounds (m : MetricPar) (ε ε₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (ε₀, ε₀)
  | n + 1 =>
      let E := (wayBounds m ε ε₀ n).1
      let F := (wayBounds m ε ε₀ n).2
      let x := m.β * F
      (E + ε + 2 * x,
        max (E + ε + 2 * x * max 1 (1 / m.η)) (F + 2 * x / m.η))

/-- The power component of `wayBounds`. -/
noncomputable def wayPower (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) : ℝ :=
  (wayBounds m ε ε₀ n).1

/-- The long-term-level component of `wayBounds`. -/
noncomputable def wayLevel (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) : ℝ :=
  (wayBounds m ε ε₀ n).2

/-- Half of the common shift of the soft-rule probabilities. -/
noncomputable def wayHalf (m : MetricPar) (ε ε₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => m.β * wayLevel m ε ε₀ n

theorem wayPower_zero (m : MetricPar) (ε ε₀ : ℝ) : wayPower m ε ε₀ 0 = ε₀ := rfl

theorem wayLevel_zero (m : MetricPar) (ε ε₀ : ℝ) : wayLevel m ε ε₀ 0 = ε₀ := rfl

theorem wayPower_succ (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) :
    wayPower m ε ε₀ (n + 1) =
      wayPower m ε ε₀ n + ε + 2 * wayHalf m ε ε₀ (n + 1) := rfl

theorem wayLevel_succ (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) :
    wayLevel m ε ε₀ (n + 1) =
      max (wayPower m ε ε₀ n + ε +
        2 * wayHalf m ε ε₀ (n + 1) * max 1 (1 / m.η))
        (wayLevel m ε ε₀ n + 2 * wayHalf m ε ε₀ (n + 1) / m.η) := rfl

theorem way_nonneg {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η)
    {ε ε₀ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) (n : ℕ) :
    0 ≤ wayPower m ε ε₀ n ∧ 0 ≤ wayLevel m ε ε₀ n := by
  induction n with
  | zero => exact ⟨h0, h0⟩
  | succ n ih =>
      have hx : 0 ≤ wayHalf m ε ε₀ (n + 1) := mul_nonneg hβ ih.2
      have hμ : 0 ≤ max 1 (1 / m.η) := zero_le_one.trans (le_max_left _ _)
      constructor
      · rw [wayPower_succ]
        exact add_nonneg (add_nonneg ih.1 hε) (mul_nonneg (by norm_num) hx)
      · rw [wayLevel_succ]
        have hA : 0 ≤ wayPower m ε ε₀ n + ε +
            2 * wayHalf m ε ε₀ (n + 1) * max 1 (1 / m.η) :=
          add_nonneg (add_nonneg ih.1 hε) (mul_nonneg (mul_nonneg (by norm_num) hx) hμ)
        exact hA.trans (le_max_left _ _)

theorem wayHalf_nonneg {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η)
    {ε ε₀ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) (n : ℕ) :
    0 ≤ wayHalf m ε ε₀ n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact mul_nonneg hβ (way_nonneg hβ hη hε h0 n).2

theorem wayPower_mono {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η)
    {ε ε₀ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) : Monotone (wayPower m ε ε₀) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [wayPower_succ]
  have hx := wayHalf_nonneg (m := m) hβ hη hε h0 (n + 1)
  linarith

theorem wayLevel_mono {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η)
    {ε ε₀ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) : Monotone (wayLevel m ε ε₀) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [wayLevel_succ]
  have hx := wayHalf_nonneg (m := m) hβ hη hε h0 (n + 1)
  have hd : 0 ≤ 2 * wayHalf m ε ε₀ (n + 1) / m.η := div_nonneg (by positivity) hη.le
  exact (le_add_of_nonneg_right hd).trans (le_max_right _ _)

/-- The separate bounds satisfy the repository's one-step growth interface when `εL = 0`. -/
theorem stepGrowth_way (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    {ε ε₀ : ℝ} (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) :
    StepGrowth m ε 0 ε₀ (wayPower m ε ε₀) (wayLevel m ε ε₀) (wayHalf m ε ε₀) := by
  have hμ : m.η * max 1 (1 / m.η) = max 1 m.η := by
    rw [mul_max_of_nonneg _ _ hη.le, mul_one, mul_one_div_cancel hη.ne', max_comm]
  exact
    { smallV := hε
      smallL := le_rfl
      startV := by rw [wayPower_zero]
      startL := by rw [wayLevel_zero]
      edge := h0
      rob := wayHalf_nonneg (m := m) hβ hη hε h0
      count := fun n => by rw [wayPower_succ]; linarith
      now := fun n => by
        rw [wayLevel_succ]
        calc
          2 * max 1 m.η * wayHalf m ε ε₀ (n + 1) +
              m.η * (wayPower m ε ε₀ n + ε + 0) =
              m.η * (wayPower m ε ε₀ n + ε +
                2 * wayHalf m ε ε₀ (n + 1) * max 1 (1 / m.η)) := by
                  rw [← hμ]
                  ring
          _ ≤ m.η * max (wayPower m ε ε₀ n + ε +
                2 * wayHalf m ε ε₀ (n + 1) * max 1 (1 / m.η))
              (wayLevel m ε ε₀ n + 2 * wayHalf m ε ε₀ (n + 1) / m.η) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hη.le
      later := fun n => by
        rw [wayLevel_succ]
        calc
          2 * wayHalf m ε ε₀ (n + 1) + m.η * (wayLevel m ε ε₀ n + 0) =
              m.η * (wayLevel m ε ε₀ n + 2 * wayHalf m ε ε₀ (n + 1) / m.η) := by
                field_simp
                ring
          _ ≤ m.η * max (wayPower m ε ε₀ n + ε +
                2 * wayHalf m ε ε₀ (n + 1) * max 1 (1 / m.η))
              (wayLevel m ε ε₀ n + 2 * wayHalf m ε ε₀ (n + 1) / m.η) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le }

variable {H A Ar ι : Type} {St : ι → Type}
variable {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ} {ε ε₀ : ℝ}

/-- The soft-rule policies are shifted by at most `wayHalf` when the direct `VL` error is zero. -/
theorem steps_policies_way [Fintype H] [Nonempty H]
    (h : StepNear N N' p ε 0 ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η)
    (hβ : 0 ≤ N.par.β) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p') (n : ℕ) :
    ∀ s, N.Moves s → N'.base.rank s < n → ∃ τ : ℝ,
      |τ| ≤ wayHalf N.par ε ε₀ (N'.base.rank s) ∧
        ∀ a ∈ N.base.menuAt s,
          Upto (wayHalf N.par ε ε₀ (N'.base.rank s)) (p' s a) ((2 : ℝ) ^ τ * p s a) := by
  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  have hG := stepGrowth_way N.par hη hβ hε h0
  have l1 : ∀ s, 0 < N.VL p s := fun s => OpenHier.VL_pos hN hS hp s
  have l1' : ∀ s, 0 < N'.VL p' s := fun s => OpenHier.VL_pos hN' hS' (h.laws.2 hp') s
  induction n with
  | zero => exact fun s _ hs => absurd hs (Nat.not_lt_zero _)
  | succ n ih =>
      intro s hM hs
      have hM' := (h.moves s).2 hM
      obtain ⟨m, hm⟩ : ∃ m, N'.base.rank s = m + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos (rank_moves hN' hS' hM')).symm⟩
      rw [hm]
      simp only [consistent_soft hc hM, consistent_soft hc' hM', h.menuAt s, h.beta]
      have hQ : ∀ b ∈ N.base.menuAt s,
          |N.Q p s b - N'.Q p' s b| ≤ wayLevel N.par ε ε₀ m := by
        intro b hb
        cases s with
        | nil => exact absurd hM.2 (by simp [Hierarchy.atEdge])
        | cons ix up =>
            have ht : (N.base.model ix.1).terminal ix.2 = false := hM.2
            have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
            have hb' : b ∈ (N'.base.model ix.1).robotMenu ix.2 := (h.menu _ _).symm ▸ hb
            rw [OpenHier.Q_eq hN, OpenHier.Q_eq hN', h.eta, levelL_upto hη
              (expect_pos (hS.move _ _ ht b hb) fun _ => l1 _)
              (expect_pos (hS'.move _ _ ht' b hb') fun _ => l1' _)]
            have he : Upto (N.par.η * wayLevel N.par ε ε₀ m)
                (Meas.expect ((N'.base.model ix.1).moveLawOf ix.2 b) fun y =>
                  N.VL p ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))
                (Meas.expect ((N'.base.model ix.1).moveLawOf ix.2 b) fun y =>
                  N'.VL p' ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) :=
              expect_upto (hS'.move _ _ ht' b hb').1 fun y hy => by
                have hl : N'.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < m + 1 :=
                  hm ▸ hN'.act ix.1 ix.2 up hM'.1 ht' b hb' y hy
                have hl' : N'.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < n :=
                  hl.trans_le (hm ▸ Nat.lt_succ_iff.1 hs)
                exact ((steps_core h hN hN' hS hS' hξ hη hG hp hp' ih _ hl').2).mono
                  (l1 _).le (l1' _).le
                  (mul_le_mul_of_nonneg_left
                    (hG.monoL hη (Nat.lt_succ_iff.1 hl)) hη.le)
            have ha := h.after ix up hM b hb
            rw [mul_zero] at ha
            simpa [OpenHier.stepAfter] using ha.trans he
      obtain ⟨τ, hτ, hsoft⟩ := soft_shift (hN.menu s hM.1 hM.2) hβ hQ
      refine ⟨τ, ?_, ?_⟩
      · simpa only [wayHalf] using hτ
      · intro a ha
        simpa only [wayHalf] using hsoft a ha

/-- Separate soft-rule error bounds for a `StepNear` pair with zero direct `VL` error. -/
theorem steps_rule_way [Fintype H] [Nonempty H]
    (h : StepNear N N' p ε 0 ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η)
    (hβ : 0 ≤ N.par.β) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p')
    (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        wayPower N.par ε ε₀ (N'.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤ wayPower N.par ε ε₀ (N'.base.rank s) ∧
        |N.L p s - N'.L p' s| ≤ wayLevel N.par ε ε₀ (N'.base.rank s) ∧
          (N.Moves s → ∀ a ∈ N.base.menuAt s,
            Upto (wayPower N.par ε ε₀ (N'.base.rank s)) (p s a) (p' s a)) := by
  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  have hG := stepGrowth_way N.par hη hβ hε h0
  have hr := steps_policies_way h hN hN' hS hS' hξ hη hβ hε h0 hc hc'
    (N'.base.rank s + 1)
  obtain ⟨c1, c2⟩ := steps_core h hN hN' hS hS' hξ hη hG hp hp' hr s (Nat.lt_succ_self _)
  have c3 : ∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
      wayPower N.par ε ε₀ (N'.base.rank s) := fun j =>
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
    have b1 : Upto (wayHalf N.par ε ε₀ (N'.base.rank s)) (2 ^ (0 : ℝ)) ((2 : ℝ) ^ τ) := by
      refine upto_two_rpow ?_
      rw [zero_sub, abs_neg]
      exact hτ
    have b2 := (b1.const_mul ((hp s hM).1 a)).trans
      (by rw [mul_comm]; exact (hτ' a ha).symm :
        Upto _ (p s a * (2 : ℝ) ^ τ) (p' s a))
    rw [Real.rpow_zero, mul_one] at b2
    refine b2.mono ((hp s hM).1 a) ((h.laws.2 hp' s ((h.moves s).2 hM)).1 a) ?_
    rw [hm]
    have b3 := hG.count m
    have b4 := (way_nonneg (m := N.par) hβ hη hε h0 m).1
    linarith

end SafeAgents.Rough.MissingSoft
