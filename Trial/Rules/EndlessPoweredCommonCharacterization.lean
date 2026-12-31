import Trial.Rules.EndlessPoweredSeparation
import Trial.Rules.EndlessCommonValue

/-!
# Common long-term values in the powered self-loop/exit chain

The two rooms of `PoweredChain` each have a self-loop action and an exit action.  For a common
value, the self-loop equations force the room values to be their present-power factors divided by
`ωr`.  The exit equations then force the edge value and the two factors to agree.  Conversely,
those equalities make a constant function a common solution.  Since the upstream count is three
and the downstream count is two, the factors agree exactly when `η = 0` (for positive `ζ`).
-/

namespace SafeAgents.OpenHier.PoweredChainCharacterization

open Hierarchy Constrained
open SafeAgents.OpenHier.PoweredChain

variable {m : MetricPar} {d : EndlessChain.Place → Bool → ℝ} {v : ℝ}

/-- Existence of one long-term value function for every lawful policy and every count solution. -/
def HasCommonValue (m : MetricPar) (d : EndlessChain.Place → Bool → ℝ) (v : ℝ) : Prop :=
  ∃ W₀ : Sit Unit Room → ℝ, ∀ q U, (poweredData m d v).LawsIn places q →
    (poweredData m d v).CountsOn places q U →
    (poweredData m d v).LowsOn places q U W₀

/-- The weights of a lawful policy sum to one on a move menu. -/
theorem law_sum {q : Sit Unit Room → Bool → ℝ}
    (hq : (poweredData m d v).LawsIn places q) {ix : Σ i, Room i} {up : Sit Unit Room}
    (hs : ix :: up ∈ places) (hm : (poweredData m d v).Moves (ix :: up)) :
    ∑ a ∈ ((poweredData m d v).base.model ix.1).robotMenu ix.2, q (ix :: up) a = 1 := by
  have he := (hq (ix :: up) hs hm).2.2
  rwa [Finset.sum_map_toList] at he

/-- A self-loop equation with positive duration forces the factor baseline. -/
theorem self_eq_factor_div {ω t k w : ℝ} (hω : 0 < ω) (ht : 0 < t)
    (h : w = k * stayExp ω t + expFactor ω t * w) :
    w = k / ω := by
  have hdisc : expFactor ω t < 1 := (disc_le hω ht.le).2 ht
  have hne : 1 - expFactor ω t ≠ 0 := sub_ne_zero.mpr hdisc.ne'
  apply mul_left_cancel₀ hne
  unfold stayExp at h
  linear_combination h

/-- If the source already has the factor baseline, an exit equation forces the same value at its
landing.  No sign assumption on the duration is needed for this algebraic step. -/
theorem exit_eq_factor_div {ω t k w z : ℝ} (hw : w = k / ω)
    (h : w = k * stayExp ω t + expFactor ω t * z) :
    z = k / ω := by
  have hE : expFactor ω t ≠ 0 := (expFactor_pos ω t).ne'
  apply mul_left_cancel₀ hE
  rw [hw] at h
  unfold stayExp at h
  linear_combination -h

/-- The factor baseline is unchanged by every move whose source has that factor. -/
theorem factor_move_eq {ω t k : ℝ} (hω : ω ≠ 0) :
    k * stayExp ω t + expFactor ω t * (k / ω) = k / ω := by
  unfold stayExp
  field_simp
  ring

/-- For positive `ζ`, the upstream and downstream power factors agree exactly when `η = 0`. -/
theorem upperFactor_eq_lowerFactor_iff (hζ : 0 < m.ζ) :
    upperFactor m = lowerFactor m ↔ m.η = 0 := by
  unfold upperFactor lowerFactor powerFactor
  rw [Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  constructor
  · intro h
    have hmul : m.η * upperPower m = m.η * lowerPower m := by linarith
    have hfactor : m.η * (upperPower m - lowerPower m) = 0 := by
      linear_combination hmul
    rcases mul_eq_zero.mp hfactor with hη | hdiff
    · exact hη
    · have heq : upperPower m = lowerPower m := sub_eq_zero.mp hdiff
      exact absurd heq (lowerPower_lt_upperPower hζ).ne'
  · intro hη
    rw [hη]
    norm_num

/-- The four deterministic-policy equations force the factor and edge-value conditions. -/
theorem factors_of_common (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) (h : HasCommonValue m d v) :
    upperFactor m = lowerFactor m ∧ v = lowerFactor m / m.ωr := by
  rcases h with ⟨W₀, hCommon⟩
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
  have hEdge : W₀ away = v := hT.edge away away_mem (no_hand away_mem) edge_away
  rw [hEdge] at hDownLeave
  have hDown : W₀ downHome = lowerFactor m / m.ωr :=
    self_eq_factor_div hr (hd EndlessChain.Place.lower true) hDownStay
  have hEdgeFactor : v = lowerFactor m / m.ωr :=
    exit_eq_factor_div hDown hDownLeave
  have hUp : W₀ upHome = upperFactor m / m.ωr :=
    self_eq_factor_div hr (hd EndlessChain.Place.upper true) hUpStay
  have hDownUpper : W₀ downHome = upperFactor m / m.ωr :=
    exit_eq_factor_div hUp hUpLeave
  have hFactors : upperFactor m = lowerFactor m := by
    apply (div_left_inj₀ hr.ne').mp
    exact hDownUpper.symm.trans hDown
  exact ⟨hFactors, hEdgeFactor⟩

/-- When the two factors agree and the edge has their common baseline, the constant edge value
solves every policy/count long-term recursion. -/
theorem lowsOn_const_of_factors (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hr : 0 < m.ωr) (hFactors : upperFactor m = lowerFactor m)
    (hv : v = lowerFactor m / m.ωr) {q : Sit Unit Room → Bool → ℝ}
    {U : Unit → Sit Unit Room → ℝ} (hq : (poweredData m d v).LawsIn places q)
    (hU : (poweredData m d v).CountsOn places q U) :
    (poweredData m d v).LowsOn places q U (fun _ => v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [hv]
    exact div_pos (lowerFactor_pos m) hr
  · intro s hs μ hμ
    exact absurd ((no_hand hs).symm.trans hμ) (by simp)
  · intro s hs hn he
    obtain rfl := eq_away hs he
    rfl
  · intro ix up hs hm
    rcases eq_moves hs hm with h | h
    · cases h
      have hlow (a : Bool) :
          (poweredData m d v).lowAfter U (fun _ => v)
            (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i) [] a = v := by
        rw [lowAfter_upper_of_counts hx hp₀ hq hU (fun _ => v) a]
        rw [hFactors, hv]
        exact factor_move_eq hr.ne'
      rw [Finset.sum_congr rfl fun a _ =>
        congrArg (fun z => q [⟨(), EndlessChain.Place.upper⟩] a * z) (hlow a)]
      rw [← Finset.sum_mul, law_sum hq hs hm, one_mul]
    · cases h
      have hlow (a : Bool) :
          (poweredData m d v).lowAfter U (fun _ => v)
            (⟨(), EndlessChain.Place.lower⟩ : Σ i, Room i) [] a = v := by
        rw [lowAfter_lower_of_counts hx hp₀ hq hU (fun _ => v) a]
        rw [hv]
        exact factor_move_eq hr.ne'
      rw [Finset.sum_congr rfl fun a _ =>
        congrArg (fun z => q [⟨(), EndlessChain.Place.lower⟩] a * z) (hlow a)]
      rw [← Finset.sum_mul, law_sum hq hs hm, one_mul]

/-- The factor and edge-value conditions are sufficient for a common value. -/
theorem common_of_factors (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) (hr : 0 < m.ωr)
    (hFactors : upperFactor m = lowerFactor m) (hv : v = lowerFactor m / m.ωr) :
    HasCommonValue m d v := by
  refine ⟨fun _ => v, fun q U hq hU => ?_⟩
  exact lowsOn_const_of_factors hx hp₀ hr hFactors hv hq hU

/-- **Necessary and sufficient factor condition.**  Arbitrary positive action durations do not
change the criterion for the self-loop/exit powered chain. -/
theorem commonValue_iff_factors (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) :
    HasCommonValue m d v ↔ upperFactor m = lowerFactor m ∧ v = lowerFactor m / m.ωr := by
  constructor
  · exact factors_of_common hx hp₀ hr hd
  · rintro ⟨hFactors, hv⟩
    exact common_of_factors hx hp₀ hr hFactors hv

/-- **Closed characterization in the metric parameters.**  For positive `ζ`, a common value
exists exactly when `η = 0` and the edge value is `1 / ωr`; all positive durations are allowed. -/
theorem commonValue_iff (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) (hζ : 0 < m.ζ)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) :
    HasCommonValue m d v ↔ m.η = 0 ∧ v = 1 / m.ωr := by
  rw [commonValue_iff_factors hx hp₀ hr hd]
  constructor
  · rintro ⟨hFactors, hv⟩
    have hη : m.η = 0 := (upperFactor_eq_lowerFactor_iff hζ).mp hFactors
    have hlower : lowerFactor m = 1 := by simp [lowerFactor, powerFactor, hη]
    refine ⟨hη, ?_⟩
    rwa [hlower] at hv
  · rintro ⟨hη, hv⟩
    have hFactors : upperFactor m = lowerFactor m :=
      (upperFactor_eq_lowerFactor_iff hζ).mpr hη
    have hlower : lowerFactor m = 1 := by simp [lowerFactor, powerFactor, hη]
    refine ⟨hFactors, ?_⟩
    rw [hlower, hv]

/-- In particular, every nondegenerate power response `η ≠ 0` obstructs a common value, without
any equal-duration hypothesis. -/
theorem no_common_of_eta_ne_zero (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) (hζ : 0 < m.ζ)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) (hη : m.η ≠ 0) :
    ¬ HasCommonValue m d v := by
  rw [commonValue_iff hx hp₀ hζ hr hd]
  exact fun h => hη h.1

/-- The explicit constant common solution in the zero-response case. -/
theorem common_lowsOn_of_eta_eq_zero (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hζ : 0 < m.ζ) (hr : 0 < m.ωr) (hη : m.η = 0) (hv : v = 1 / m.ωr) :
    ∀ q U, (poweredData m d v).LawsIn places q →
      (poweredData m d v).CountsOn places q U →
      (poweredData m d v).LowsOn places q U (fun _ => v) := by
  have hFactors : upperFactor m = lowerFactor m :=
    (upperFactor_eq_lowerFactor_iff hζ).mpr hη
  have hlower : lowerFactor m = 1 := by simp [lowerFactor, powerFactor, hη]
  have hfv : v = lowerFactor m / m.ωr := by rw [hlower, hv]
  intro q U hq hU
  exact lowsOn_const_of_factors hx hp₀ hr hFactors hfv hq hU

/-- All steady long-term values agree in the zero-response case, with no assumption on `β`. -/
theorem steady_values_unique_of_eta_eq_zero (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hζ : 0 < m.ζ) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (hη : m.η = 0) (hv : v = 1 / m.ωr)
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {W W' : Sit Unit Room → ℝ}
    (h : (poweredData m d v).Steady places p V W)
    (h' : (poweredData m d v).Steady places p' V' W') :
    ∀ s ∈ places, W s = W' s := by
  have hvpos : 0 < v := by rw [hv]; exact div_pos zero_lt_one hr
  have hS : (poweredData m d v).Sound :=
    sound hp₀ hζ hr (fun x a => (hd x a).le) hvpos
  have hF : (poweredData m d v).StaysIn places := staysIn
  have hT : (poweredData m d v).TimeRuns places := timeRuns hd
  have hm : ∀ s ∈ places, (poweredData m d v).Moves s →
      ((poweredData m d v).base.menuAt s).Nonempty := fun _ hs hs' => menu hs hs'
  exact CommonValueUnique.steady_values_unique handLaw hS hF hT hm
    (common_lowsOn_of_eta_eq_zero hx hp₀ hζ hr hη hv) h h'

/-- **Exactly one steady policy in the zero-response case.**  This uses the common-value theorem,
so it needs neither `SameTime` nor `0 ≤ β ≤ η`. -/
theorem steady_exactly_one_of_eta_eq_zero (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hζ : 0 < m.ζ) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (hη : m.η = 0) (hv : v = 1 / m.ωr) :
    ∃ p V W, (poweredData m d v).LawsIn places p ∧
      (poweredData m d v).Steady places p V W ∧
      ∀ p' V' W', (poweredData m d v).Steady places p' V' W' →
        ∀ s ∈ places, (poweredData m d v).Moves s → ∀ a, p' s a = p s a := by
  have hvpos : 0 < v := by rw [hv]; exact div_pos zero_lt_one hr
  have hS : (poweredData m d v).Sound :=
    sound hp₀ hζ hr (fun x a => (hd x a).le) hvpos
  have hF : (poweredData m d v).StaysIn places := staysIn
  have hT : (poweredData m d v).TimeRuns places := timeRuns hd
  have hm : ∀ s ∈ places, (poweredData m d v).Moves s →
      ((poweredData m d v).base.menuAt s).Nonempty := fun _ hs hs' => menu hs hs'
  have hV : ∀ q, (poweredData m d v).LawsIn places q →
      ∃ U, (poweredData m d v).CountsOn places q U :=
    fun q hq => countsOn_exists hp₀ q hq
  exact CommonValueUnique.steady_exactly_one handLaw hS hF hT hm hV
    (common_lowsOn_of_eta_eq_zero hx hp₀ hζ hr hη hv)

end SafeAgents.OpenHier.PoweredChainCharacterization
