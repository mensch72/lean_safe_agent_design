import Trial.Rules.EndlessPoweredUnique

/-!
# Unique steady policies need not have a common long-term value

The powered chain has policy-independent goal counts, but different counts (and hence different
powers) in its two rooms.  If every action has the same positive duration, its steady policy is
unique by backward induction.  Nevertheless no single value function solves the long-term
recursion for every lawful policy: the two deterministic policies at the two rooms force the two
different power factors to agree.
-/

namespace SafeAgents.OpenHier.PoweredChain

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessChain

variable {m : MetricPar} {d : Place → Bool → ℝ} {v : ℝ}

/-- The policy that always chooses the Boolean action `b`. -/
def deterministic (b : Bool) : Sit Unit Room → Bool → ℝ :=
  fun _ a => if a = b then 1 else 0

/-- At a move situation of the powered chain, both Boolean actions are on the menu. -/
theorem menuAt_eq_univ {s : Sit Unit Room} (hm : (poweredData m d v).Moves s) :
    (poweredData m d v).base.menuAt s = Finset.univ := by
  cases s with
  | nil => exact absurd hm.2 (by simp [Hierarchy.atEdge])
  | cons ix up => simp [Hierarchy.menuAt]

/-- Every deterministic Boolean policy is lawful on the powered chain. -/
theorem deterministic_laws (b : Bool) :
    (poweredData m d v).LawsIn places (deterministic b) := by
  intro s _ hm
  rw [menuAt_eq_univ hm]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    cases a <;> cases b <;> norm_num [deterministic]
  · intro a ha
    exact absurd (Finset.mem_toList.2 (Finset.mem_univ a)) ha
  · rw [Finset.sum_map_toList, Fintype.sum_bool]
    cases b <;> norm_num [deterministic]

/-- The upstream long-term equation for any lawful policy and any count solution. -/
theorem lows_upper_of_counts {q : Sit Unit Room → Bool → ℝ} {U : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hq : (poweredData m d v).LawsIn places q)
    (hU : (poweredData m d v).CountsOn places q U)
    (hW : (poweredData m d v).LowsOn places q U W) :
    W upHome = q upHome true *
        (upperFactor m * stayExp m.ωr (d Place.upper true) +
          expFactor m.ωr (d Place.upper true) * W upHome) +
      q upHome false *
        (upperFactor m * stayExp m.ωr (d Place.upper false) +
          expFactor m.ωr (d Place.upper false) * W downHome) := by
  have e := hW.move (⟨(), Place.upper⟩ : Σ i, Room i) [] up_mem moves_up
  refine e.trans ((Fintype.sum_bool _).trans ?_)
  rw [lowAfter_upper_of_counts hx hp₀ hq hU W true,
    lowAfter_upper_of_counts hx hp₀ hq hU W false]
  rfl

/-- The downstream long-term equation for any lawful policy and any count solution. -/
theorem lows_lower_of_counts {q : Sit Unit Room → Bool → ℝ} {U : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hq : (poweredData m d v).LawsIn places q)
    (hU : (poweredData m d v).CountsOn places q U)
    (hW : (poweredData m d v).LowsOn places q U W) :
    W downHome = q downHome true *
        (lowerFactor m * stayExp m.ωr (d Place.lower true) +
          expFactor m.ωr (d Place.lower true) * W downHome) +
      q downHome false *
        (lowerFactor m * stayExp m.ωr (d Place.lower false) +
          expFactor m.ωr (d Place.lower false) * W away) := by
  have e := hW.move (⟨(), Place.lower⟩ : Σ i, Room i) [] down_mem moves_down
  refine e.trans ((Fintype.sum_bool _).trans ?_)
  rw [lowAfter_lower_of_counts hx hp₀ hq hU W true,
    lowAfter_lower_of_counts hx hp₀ hq hU W false]
  rfl

/-- The upstream goal count gives strictly more power than the downstream one. -/
theorem lowerPower_lt_upperPower (hζ : 0 < m.ζ) : lowerPower m < upperPower m := by
  have hlog : Real.logb 2 2 < Real.logb 2 3 :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  calc
    lowerPower m = Real.logb 2 2 / m.ζ := by unfold lowerPower; ring
    _ < Real.logb 2 3 / m.ζ := (div_lt_div_iff_of_pos_right hζ).2 hlog
    _ = upperPower m := by unfold upperPower; ring

/-- The upstream present-power factor is strictly smaller than the downstream one. -/
theorem upperFactor_lt_lowerFactor (hζ : 0 < m.ζ) (hη : 0 < m.η) :
    upperFactor m < lowerFactor m := by
  unfold upperFactor lowerFactor powerFactor
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have hpow := lowerPower_lt_upperPower (m := m) hζ
  have hmul := mul_lt_mul_of_pos_left hpow hη
  linarith

/-- With one positive duration for every action, no value function is a common solution of all
policy/count long-term recursions.  The two deterministic policies give four equations.  They
first force all three values to agree with the edge value, and then force the unequal power
factors to be equal. -/
theorem no_common_low_of_constant_duration (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hζ : 0 < m.ζ) (hη : 0 < m.η) (hr : 0 < m.ωr) {t : ℝ} (ht : 0 < t)
    (hd : ∀ x a, d x a = t) :
    ¬ ∃ W₀ : Sit Unit Room → ℝ, ∀ q U, (poweredData m d v).LawsIn places q →
      (poweredData m d v).CountsOn places q U →
      (poweredData m d v).LowsOn places q U W₀ := by
  rintro ⟨W₀, hCommon⟩
  have hqT : (poweredData m d v).LawsIn places (deterministic true) :=
    deterministic_laws true
  have hqF : (poweredData m d v).LawsIn places (deterministic false) :=
    deterministic_laws false
  obtain ⟨UT, hUT⟩ := countsOn_exists hp₀ (deterministic true) hqT
  obtain ⟨UF, hUF⟩ := countsOn_exists hp₀ (deterministic false) hqF
  have hT := hCommon (deterministic true) UT hqT hUT
  have hF := hCommon (deterministic false) UF hqF hUF
  have hUpStay := lows_upper_of_counts hx hp₀ hqT hUT hT
  have hUpLeave := lows_upper_of_counts hx hp₀ hqF hUF hF
  have hDownStay := lows_lower_of_counts hx hp₀ hqT hUT hT
  have hDownLeave := lows_lower_of_counts hx hp₀ hqF hUF hF
  norm_num [deterministic] at hUpStay hUpLeave hDownStay hDownLeave
  simp only [hd] at hUpStay hUpLeave hDownStay hDownLeave
  have hEdge : W₀ away = v := hT.edge away away_mem (no_hand away_mem) edge_away
  rw [hEdge] at hDownLeave
  have hE : expFactor m.ωr t ≠ 0 := (expFactor_pos m.ωr t).ne'
  have hDown : W₀ downHome = v := by
    apply mul_left_cancel₀ hE
    linarith
  have hUp : W₀ upHome = W₀ downHome := by
    apply mul_left_cancel₀ hE
    linarith
  rw [hUp, hDown] at hUpStay
  rw [hDown] at hDownStay
  have hS : 0 < stayExp m.ωr t := by
    unfold stayExp
    apply div_pos _ hr
    have hdisc : expFactor m.ωr t < 1 := (disc_le hr ht.le).2 ht
    linarith
  have hFactors : upperFactor m = lowerFactor m := by
    apply mul_right_cancel₀ hS.ne'
    linarith
  exact (upperFactor_lt_lowerFactor hζ hη).ne hFactors

/-- **A varying-power model with a unique steady policy but no common `W₀`.**  The first
conjunct says that power really depends on the situation.  The second is the existing backward
uniqueness theorem, including existence.  The third negates exactly the `hCommon` hypothesis of
`CommonValueUnique`. -/
theorem steady_unique_varyingPower_without_common
    (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) (hζ : 0 < m.ζ) (hr : 0 < m.ωr)
    (hβ0 : 0 ≤ m.β) (hβη : m.β ≤ m.η) (hη : 0 < m.η) {t : ℝ} (ht : 0 < t)
    (hd : ∀ x a, d x a = t) (hv : 0 < v) :
    lowerPower m < upperPower m ∧
    (∃ p V W, (poweredData m d v).LawsIn places p ∧
      (poweredData m d v).Steady places p V W ∧
      ∀ p' V' W', (poweredData m d v).Steady places p' V' W' →
        ∀ s ∈ places, (poweredData m d v).Moves s → ∀ a, p' s a = p s a) ∧
    ¬ ∃ W₀ : Sit Unit Room → ℝ, ∀ q U, (poweredData m d v).LawsIn places q →
      (poweredData m d v).CountsOn places q U →
      (poweredData m d v).LowsOn places q U W₀ := by
  refine ⟨lowerPower_lt_upperPower hζ, ?_, no_common_low_of_constant_duration
    hx hp₀ hζ hη hr ht hd⟩
  exact steady_exactly_one_of_positiveDurations hx hp₀ hζ hr hβ0 hβη hη
    (fun x a => (hd x a).symm ▸ ht) hv

/-- Concrete metric parameters for the separating model. -/
def numericPar : MetricPar where
  ζ := 1
  ξ := 1
  η := 1
  β := 0
  p₀ := 1
  ωH := 1
  ωr := 1

/-- Every action in the concrete model takes one unit of time. -/
def numericDuration : Place → Bool → ℝ := fun _ _ => 1

/-- A fully explicit separating instance: situation-dependent power, exactly one steady policy,
and no common long-term value for all lawful policies and count solutions. -/
theorem numeric_steady_unique_varyingPower_without_common :
    lowerPower numericPar < upperPower numericPar ∧
    (∃ p V W, (poweredData numericPar numericDuration 1).LawsIn places p ∧
      (poweredData numericPar numericDuration 1).Steady places p V W ∧
      ∀ p' V' W', (poweredData numericPar numericDuration 1).Steady places p' V' W' →
        ∀ s ∈ places, (poweredData numericPar numericDuration 1).Moves s →
          ∀ a, p' s a = p s a) ∧
    ¬ ∃ W₀ : Sit Unit Room → ℝ, ∀ q U,
      (poweredData numericPar numericDuration 1).LawsIn places q →
      (poweredData numericPar numericDuration 1).CountsOn places q U →
      (poweredData numericPar numericDuration 1).LowsOn places q U W₀ := by
  apply steady_unique_varyingPower_without_common
    (m := numericPar) (d := numericDuration) (v := 1) (t := 1) <;>
    norm_num [numericPar, numericDuration]

end SafeAgents.OpenHier.PoweredChain
