import Trial.Rules.RoughTightRecurrence
import Trial.Rules.RoughMissingSoft

/-!
# A strict two-move gap between the refined recurrences for missing waypoints
-/

namespace SafeAgents.Rough.RecurrenceGap

open Hierarchy Constrained Finset
open SafeAgents.Rough.TightRecurrence
open SafeAgents.Rough.MissingSoft

variable {m : MetricPar} {ε : ℝ}

/-- The one-move refined power bound for missing waypoints with zero edge error. -/
theorem powerRec_one_missing (m : MetricPar) (ε : ℝ) :
    powerRec m ε 0 0 1 = ε := by
  rw [powerRec_one']
  ring

/-- The one-move one-sided power bound for missing waypoints with zero edge error. -/
theorem wayPower_one_missing (m : MetricPar) (ε : ℝ) :
    wayPower m ε 0 1 = ε := by
  rw [show 1 = 0 + 1 by rfl, wayPower_succ]
  simp [wayHalf, wayLevel_zero, wayPower_zero]

/-- The one-move one-sided long-term bound is the current-move branch. -/
theorem wayLevel_one_missing (m : MetricPar) {ε : ℝ} (hε : 0 ≤ ε) :
    wayLevel m ε 0 1 = ε := by
  norm_num [wayLevel, wayBounds, wayHalf, wayPower, max_eq_left hε]

/-- The exact two-move refined power bound for missing waypoints with zero edge error. -/
theorem powerRec_two_missing (m : MetricPar) (ε : ℝ) :
    powerRec m ε 0 0 2 = 2 * ε + 2 * m.β * (pace m * ε) := by
  norm_num [powerRec, ruleHalf, ruleBound] <;> ring

/-- The exact two-move one-sided power bound for missing waypoints with zero edge error. -/
theorem wayPower_two_missing (m : MetricPar) {ε : ℝ} (hε : 0 ≤ ε) :
    wayPower m ε 0 2 = 2 * ε + 2 * m.β * ε := by
  norm_num [wayPower, wayLevel, wayBounds, wayHalf, max_eq_left hε] <;> ring

/-- The exact gap at two moves. -/
theorem powerRec_two_sub_wayPower_two (m : MetricPar) {ε : ℝ} (hε : 0 ≤ ε) :
    powerRec m ε 0 0 2 - wayPower m ε 0 2 =
      4 * m.β ^ 2 * max 1 (1 / m.η) * ε := by
  rw [powerRec_two_missing, wayPower_two_missing m hε]
  unfold pace
  ring

/-- For positive softness and positive one-step error, the one-sided recurrence is
strictly better already at two moves. -/
theorem wayPower_two_lt_powerRec_two (m : MetricPar) (hβ : 0 < m.β) {ε : ℝ} (hε : 0 < ε) :
    wayPower m ε 0 2 < powerRec m ε 0 0 2 := by
  have hμ : 0 < max 1 (1 / m.η) := zero_lt_one.trans_le (le_max_left _ _)
  have hpos : 0 < 4 * m.β ^ 2 * max 1 (1 / m.η) * ε := by positivity
  have hgap := powerRec_two_sub_wayPower_two m hε.le
  linarith

/-- A numerical bound for individual power errors at one fixed horizon, with
independent soft-rule policies in the two hierarchies. -/
def SoftMissingBoundAt (m : MetricPar) (δ : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ (H A Ar ι : Type) (St : ι → Type) [Fintype H] [Nonempty H]
    (N N' : OpenHier H A Ar ι St) (p p' : Sit ι St → Ar → ℝ),
    N.par = m → N.Ok → N'.Ok → N.Sound → N'.Sound →
    N.Consistent p → N'.Consistent p' → OtherWays N N' p δ 0 0 →
    ∀ s, N'.base.rank s = n → ∀ j,
      |levelI m.ζ (N.V p j s) - levelI m.ζ (N'.V p' j s)| ≤ B

/-- The one-sided recurrence is a valid all-hierarchy bound at every fixed horizon. -/
theorem softMissingBoundAt_wayPower (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (δ : ℝ) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    SoftMissingBoundAt m δ n (wayPower m (bitsLost δ / m.ζ) 0 n) := by
  intro H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s hs j
  subst m
  have hp := consistent_laws hN hc
  have hstep := hw.stepNear hN hS hS' hp le_rfl h0 h1
  have he : 0 ≤ (bitsLost δ + |1 - N.par.ζ| * 0) / N.par.ζ := by
    rw [mul_zero, add_zero]
    exact div_nonneg (bitsLost_nonneg h0 h1) hS.zeta.le
  have hb := (steps_rule_way hstep hN hN' hS hS' hξ hη hβ he le_rfl
    hc hc' s).1 j
  rw [hs] at hb
  simpa using hb

/-- The refined `powerRec` recurrence is also valid at every fixed horizon. -/
theorem softMissingBoundAt_powerRec (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (δ : ℝ) (hβ : 0 ≤ m.β) (h0 : 0 ≤ δ) (h1 : δ < 1) (n : ℕ) :
    SoftMissingBoundAt m δ n (powerRec m (bitsLost δ / m.ζ) 0 0 n) := by
  intro H A Ar ι St _ _ N N' p p' hm hN hN' hS hS' hc hc' hw s hs j
  subst m
  have hb := (otherWays_steps_rule_rec hw hN hN' hS hS' hξ hη hβ le_rfl le_rfl
    h0 h1 hc hc' s).1 j
  rw [hs] at hb
  simpa using hb

/-- `B` is least among all numerical bounds at the fixed horizon `n`. -/
def LeastSoftMissingBoundAt (m : MetricPar) (δ : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  SoftMissingBoundAt m δ n B ∧ ∀ C, SoftMissingBoundAt m δ n C → B ≤ C

/-- **The refined `powerRec` bound is valid but not least at two moves.**  The
one-sided `wayPower` bound is strictly smaller when `β > 0` and `δ > 0`. -/
theorem powerRec_two_valid_but_not_least (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (δ : ℝ) (hβ : 0 < m.β) (hδ : 0 < δ) (h1 : δ < 1) :
    SoftMissingBoundAt m δ 2 (powerRec m (bitsLost δ / m.ζ) 0 0 2) ∧
      ¬ LeastSoftMissingBoundAt m δ 2 (powerRec m (bitsLost δ / m.ζ) 0 0 2) := by
  have hb : 0 < bitsLost δ := bitsLost_pos' hδ h1
  have hε : 0 < bitsLost δ / m.ζ := div_pos hb hζ
  constructor
  · exact softMissingBoundAt_powerRec hζ hξ hη δ hβ.le hδ.le h1 2
  · intro hleast
    have hle := hleast.2 _ (softMissingBoundAt_wayPower hζ hξ hη δ hβ.le hδ.le h1 2)
    exact (not_le_of_gt (wayPower_two_lt_powerRec_two m hβ hε)) hle

end SafeAgents.Rough.RecurrenceGap
