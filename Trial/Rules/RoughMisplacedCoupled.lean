import Trial.Rules.RoughTightRecurrence
import Trial.Rules.RoughUnitSoftBounds

/-!
# A coupled recurrence for one-step power and long-term errors

The policy shift is computed from the coupled long-term bound itself, rather than
from the older common `ruleBound`.  This file first establishes the algebraic
recurrence and its `StepGrowth` interface.  Hierarchy validity and the
misplaced-chance consequences are added below.
-/

namespace SafeAgents.Rough.MisplacedCoupled

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough
open SafeAgents.Rough.TightRecurrence

variable {εV εL ε₀ : ℝ}

/-- The coupled power/long-term-level recurrence.  At a successor, `x` is half
the soft-policy shift and is computed from the preceding coupled level bound. -/
noncomputable def coupledBounds (m : MetricPar) (εV εL ε₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (ε₀, ε₀)
  | n + 1 =>
      let E := (coupledBounds m εV εL ε₀ n).1
      let F := (coupledBounds m εV εL ε₀ n).2
      let x := m.β * (F + εL)
      (E + εV + 2 * x,
        max (2 * max 1 (1 / m.η) * x + (E + εV + εL))
          (2 * x / m.η + (F + εL)))

/-- The power component of `coupledBounds`. -/
noncomputable def coupledPower (m : MetricPar) (εV εL ε₀ : ℝ) (n : ℕ) : ℝ :=
  (coupledBounds m εV εL ε₀ n).1

/-- The long-term-level component of `coupledBounds`. -/
noncomputable def coupledLevel (m : MetricPar) (εV εL ε₀ : ℝ) (n : ℕ) : ℝ :=
  (coupledBounds m εV εL ε₀ n).2

/-- Half of the soft-policy shift associated with the coupled recurrence. -/
noncomputable def coupledHalf (m : MetricPar) (εV εL ε₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => m.β * (coupledLevel m εV εL ε₀ n + εL)

theorem coupledPower_zero (m : MetricPar) (εV εL ε₀ : ℝ) :
    coupledPower m εV εL ε₀ 0 = ε₀ := rfl

theorem coupledLevel_zero (m : MetricPar) (εV εL ε₀ : ℝ) :
    coupledLevel m εV εL ε₀ 0 = ε₀ := rfl

theorem coupledPower_succ (m : MetricPar) (εV εL ε₀ : ℝ) (n : ℕ) :
    coupledPower m εV εL ε₀ (n + 1) =
      coupledPower m εV εL ε₀ n + εV + 2 * coupledHalf m εV εL ε₀ (n + 1) := rfl

theorem coupledLevel_succ (m : MetricPar) (εV εL ε₀ : ℝ) (n : ℕ) :
    coupledLevel m εV εL ε₀ (n + 1) =
      max (2 * max 1 (1 / m.η) * coupledHalf m εV εL ε₀ (n + 1) +
        (coupledPower m εV εL ε₀ n + εV + εL))
        (2 * coupledHalf m εV εL ε₀ (n + 1) / m.η +
          (coupledLevel m εV εL ε₀ n + εL)) := rfl

/-- Both components are nonnegative under the usual error hypotheses. -/
theorem coupled_nonneg {m : MetricPar} (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hV : 0 ≤ εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) (n : ℕ) :
    0 ≤ coupledPower m εV εL ε₀ n ∧ 0 ≤ coupledLevel m εV εL ε₀ n := by
  induction n with
  | zero => exact ⟨h0, h0⟩
  | succ n ih =>
      have hx : 0 ≤ coupledHalf m εV εL ε₀ (n + 1) :=
        mul_nonneg hβ (add_nonneg ih.2 hL)
      have hμ : 0 ≤ max 1 (1 / m.η) := zero_le_one.trans (le_max_left _ _)
      constructor
      · rw [coupledPower_succ]
        exact add_nonneg (add_nonneg ih.1 hV) (mul_nonneg (by norm_num) hx)
      · rw [coupledLevel_succ]
        apply le_trans ?_ (le_max_left _ _)
        exact add_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) hμ) hx)
          (add_nonneg (add_nonneg ih.1 hV) hL)

theorem coupledHalf_nonneg {m : MetricPar} (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hV : 0 ≤ εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) (n : ℕ) :
    0 ≤ coupledHalf m εV εL ε₀ n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact mul_nonneg hβ (add_nonneg (coupled_nonneg hη hβ hV hL h0 n).2 hL)

/-- The coupled recurrence satisfies the repository's one-step growth interface. -/
theorem stepGrowth_coupled (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hV : 0 ≤ εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) :
    StepGrowth m εV εL ε₀ (coupledPower m εV εL ε₀) (coupledLevel m εV εL ε₀)
      (coupledHalf m εV εL ε₀) := by
  have hμ : m.η * max 1 (1 / m.η) = max 1 m.η := by
    rw [mul_max_of_nonneg _ _ hη.le, mul_one, mul_one_div_cancel hη.ne', max_comm]
  refine
    { smallV := hV
      smallL := hL
      startV := by rw [coupledPower_zero]
      startL := by rw [coupledLevel_zero]
      edge := h0
      rob := coupledHalf_nonneg hη hβ hV hL h0
      count := fun n => by rw [coupledPower_succ]; linarith
      now := fun n => ?_
      later := fun n => ?_ }
  · let x := coupledHalf m εV εL ε₀ (n + 1)
    let E := coupledPower m εV εL ε₀ n
    have hid : m.η * (2 * max 1 (1 / m.η) * x + (E + εV + εL)) =
        2 * max 1 m.η * x + m.η * (E + εV + εL) := by
      calc
        _ = 2 * (m.η * max 1 (1 / m.η)) * x + m.η * (E + εV + εL) := by ring
        _ = _ := by rw [hμ]
    rw [coupledLevel_succ, ← hid]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hη.le
  · let x := coupledHalf m εV εL ε₀ (n + 1)
    let F := coupledLevel m εV εL ε₀ n
    have hid : m.η * (2 * x / m.η + (F + εL)) = 2 * x + m.η * (F + εL) := by
      field_simp [hη.ne']
    rw [coupledLevel_succ, ← hid]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hη.le

end SafeAgents.Rough.MisplacedCoupled

namespace SafeAgents.Rough.MisplacedCoupled

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough
open SafeAgents.Rough.TightRecurrence

section Hierarchy

variable {H A Ar ι : Type} {St : ι → Type}
variable {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ}
variable {εV εL ε₀ : ℝ}

/-- The soft-policy shift for the coupled recurrence.  The action-value error is
the preceding coupled level error plus the direct one-step long-term error. -/
theorem steps_policies_coupled [Fintype H] [Nonempty H]
    (h : StepNear N N' p εV εL ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η)
    (hβ : 0 ≤ N.par.β) (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p') (n : ℕ) :
    ∀ s, N.Moves s → N'.base.rank s < n → ∃ τ : ℝ,
      |τ| ≤ coupledHalf N.par εV εL ε₀ (N'.base.rank s) ∧
        ∀ a ∈ N.base.menuAt s,
          Upto (coupledHalf N.par εV εL ε₀ (N'.base.rank s)) (p' s a)
            ((2 : ℝ) ^ τ * p s a) := by
  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  have hG := stepGrowth_coupled (εV := εV) (εL := εL) (ε₀ := ε₀)
    N.par hη hβ h1 h2 h0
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
      refine soft_shift (hN.menu s hM.1 hM.2) hβ fun b hb => ?_
      cases s with
      | nil => exact absurd hM.2 (by simp [Hierarchy.atEdge])
      | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := hM.2
          have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
          have hb' : b ∈ (N'.base.model ix.1).robotMenu ix.2 := (h.menu _ _).symm ▸ hb
          rw [OpenHier.Q_eq hN, OpenHier.Q_eq hN', h.eta, levelL_upto hη
            (expect_pos (hS.move _ _ ht b hb) fun _ => l1 _)
            (expect_pos (hS'.move _ _ ht' b hb') fun _ => l1' _), mul_add, add_comm]
          refine (h.after ix up hM b hb).trans
            (expect_upto (hS'.move _ _ ht' b hb').1 fun y hy => ?_)
          have hl : N'.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < m + 1 :=
            hm ▸ hN'.act ix.1 ix.2 up hM'.1 ht' b hb' y hy
          have hl' : N'.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < n :=
            hl.trans_le (hm ▸ Nat.lt_succ_iff.1 hs)
          exact ((steps_core h hN hN' hS hS' hξ hη hG hp hp' ih _ hl').2).mono
            (l1 _).le (l1' _).le
            (mul_le_mul_of_nonneg_left (hG.monoL hη (Nat.lt_succ_iff.1 hl)) hη.le)

end Hierarchy

end SafeAgents.Rough.MisplacedCoupled

namespace SafeAgents.Rough.MisplacedCoupled

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough
open SafeAgents.Rough.TightRecurrence

section Hierarchy

variable {H A Ar ι : Type} {St : ι → Type}
variable {N N' : OpenHier H A Ar ι St} {p : Sit ι St → Ar → ℝ}
variable {εV εL ε₀ : ℝ}

/-- The coupled recurrence is a valid soft-rule bound for every `StepNear` pair,
including the individual powers, aggregate power, long-term level and policies. -/
theorem steps_rule_coupled [Fintype H] [Nonempty H]
    (h : StepNear N N' p εV εL ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η)
    (hβ : 0 ≤ N.par.β) (h1 : 0 ≤ εV) (h2 : 0 ≤ εL) (h0 : 0 ≤ ε₀)
    {p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p')
    (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        coupledPower N.par εV εL ε₀ (N'.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤ coupledPower N.par εV εL ε₀ (N'.base.rank s) ∧
        |N.L p s - N'.L p' s| ≤ coupledLevel N.par εV εL ε₀ (N'.base.rank s) ∧
          (N.Moves s → ∀ a ∈ N.base.menuAt s,
            Upto (coupledPower N.par εV εL ε₀ (N'.base.rank s)) (p s a) (p' s a)) := by
  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  have hG := stepGrowth_coupled (εV := εV) (εL := εL) (ε₀ := ε₀)
    N.par hη hβ h1 h2 h0
  have hr := steps_policies_coupled h hN hN' hS hS' hξ hη hβ h1 h2 h0 hc hc'
    (N'.base.rank s + 1)
  obtain ⟨c1, c2⟩ := steps_core h hN hN' hS hS' hξ hη hG hp hp' hr s (Nat.lt_succ_self _)
  have c3 : ∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
      coupledPower N.par εV εL ε₀ (N'.base.rank s) := fun j =>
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
    have b1 : Upto (coupledHalf N.par εV εL ε₀ (N'.base.rank s))
        (2 ^ (0 : ℝ)) ((2 : ℝ) ^ τ) := by
      refine upto_two_rpow ?_
      rw [zero_sub, abs_neg]
      exact hτ
    have b2 := (b1.const_mul ((hp s hM).1 a)).trans
      (by rw [mul_comm]; exact (hτ' a ha).symm :
        Upto _ (p s a * (2 : ℝ) ^ τ) (p' s a))
    rw [Real.rpow_zero, mul_one] at b2
    refine b2.mono ((hp s hM).1 a) ((hp' s hM).1 a) ?_
    rw [hm]
    have b3 := hG.count m
    have b4 := (coupled_nonneg (εV := εV) (εL := εL) (ε₀ := ε₀)
      hη hβ h1 h2 h0 m).1
    linarith

end Hierarchy

end SafeAgents.Rough.MisplacedCoupled

namespace SafeAgents.Rough.MisplacedCoupled

open Hierarchy Constrained OpenHier Finset
open SafeAgents.Rough
open SafeAgents.Rough.TightRecurrence

variable {εV εL ε₀ : ℝ}

/-- The coupled recurrence is nowhere above the refined recurrences which still
use `ruleBound` for their policy shift. -/
theorem coupled_le_tight (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hV : 0 ≤ εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) (n : ℕ) :
    coupledPower m εV εL ε₀ n ≤ powerRec m εV εL ε₀ n ∧
      coupledLevel m εV εL ε₀ n ≤ longRec m εV εL ε₀ n := by
  induction n with
  | zero => simp [coupledPower_zero, coupledLevel_zero, powerRec, longRec]
  | succ n ih =>
      have hB : coupledLevel m εV εL ε₀ n ≤ ruleBound m εV εL ε₀ n :=
        ih.2.trans (rec_le_ruleBound (εV := εV) (εL := εL) (ε₀ := ε₀)
          m hη hβ hV hL h0 n).2
      have hH : coupledHalf m εV εL ε₀ (n + 1) ≤ ruleHalf m εV εL ε₀ (n + 1) := by
        change m.β * (coupledLevel m εV εL ε₀ n + εL) ≤
          m.β * (ruleBound m εV εL ε₀ n + εL)
        exact mul_le_mul_of_nonneg_left (add_le_add hB le_rfl) hβ
      have hμ0 : 0 ≤ max 1 (1 / m.η) := zero_le_one.trans (le_max_left _ _)
      have hinv0 : 0 ≤ 1 / m.η := by positivity
      constructor
      · rw [coupledPower_succ, powerRec]
        linarith
      · rw [coupledLevel_succ, longRec]
        apply max_le_max
        · have hmul := mul_le_mul_of_nonneg_right
            (show 2 * coupledHalf m εV εL ε₀ (n + 1) ≤
              2 * ruleHalf m εV εL ε₀ (n + 1) by linarith) hμ0
          nlinarith [ih.1]
        · have hmul := mul_le_mul_of_nonneg_right
            (show 2 * coupledHalf m εV εL ε₀ (n + 1) ≤
              2 * ruleHalf m εV εL ε₀ (n + 1) by linarith) hinv0
          have hdiv : 2 * coupledHalf m εV εL ε₀ (n + 1) / m.η ≤
              2 * ruleHalf m εV εL ε₀ (n + 1) / m.η := by
            simpa only [div_eq_mul_inv, one_div, one_mul] using hmul
          nlinarith [ih.2]

/-- The coupled policy shift is nowhere above the old `ruleHalf` shift. -/
theorem coupledHalf_le_ruleHalf (m : MetricPar) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hV : 0 ≤ εV) (hL : 0 ≤ εL) (h0 : 0 ≤ ε₀) (n : ℕ) :
    coupledHalf m εV εL ε₀ n ≤ ruleHalf m εV εL ε₀ n := by
  cases n with
  | zero => simp [coupledHalf, ruleHalf]
  | succ n =>
      change m.β * (coupledLevel m εV εL ε₀ n + εL) ≤
        m.β * (ruleBound m εV εL ε₀ n + εL)
      apply mul_le_mul_of_nonneg_left _ hβ
      have h := (coupled_le_tight (εV := εV) (εL := εL) (ε₀ := ε₀)
        m hη hβ hV hL h0 n).2.trans
        (rec_le_ruleBound (εV := εV) (εL := εL) (ε₀ := ε₀)
          m hη hβ hV hL h0 n).2
      linarith

end SafeAgents.Rough.MisplacedCoupled
