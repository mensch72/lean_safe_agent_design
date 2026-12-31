import Trial.Rules.EndlessCommonValue
import Trial.Rules.EndlessPoweredSeparation

/-!
# Room-wise constant durations: an exact common-value dichotomy

For the powered three-state chain, suppose the two actions in each room have the same positive
duration (the two rooms may have different durations).  A common long-term value exists exactly
when both present-power factors equal `ωr * v`.  Necessity comes from the two deterministic
policies: they force all three values to agree with the edge value.  Conversely, under the two
factor equations the constant function `v` solves every lawful policy/count recursion.

In particular, unequal situation-dependent power gives a unique steady policy but no common value
for a strictly larger family than the original constant-duration separation example.
-/

namespace SafeAgents.OpenHier.PoweredChain.RoomConstant

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.OpenHier.PoweredChain

variable {m : MetricPar} {d : Place → Bool → ℝ} {v : ℝ}

/-- The constant long-term value function. -/
def flatValue (v : ℝ) : Sit Unit Room → ℝ := fun _ => v

/-- The weights of a lawful policy sum to one on a move menu. -/
theorem law_sum {q : Sit Unit Room → Bool → ℝ}
    (hq : (poweredData m d v).LawsIn places q) {ix : Σ i, Room i} {up : Sit Unit Room}
    (hs : ix :: up ∈ places) (hm : (poweredData m d v).Moves (ix :: up)) :
    ∑ a ∈ ((poweredData m d v).base.model ix.1).robotMenu ix.2, q (ix :: up) a = 1 := by
  have he := (hq (ix :: up) hs hm).2.2
  rwa [Finset.sum_map_toList] at he

/-- The algebraic identity behind a flat common value. -/
theorem powerFactor_stayExp_add_expFactor {k t : ℝ} (hr : m.ωr ≠ 0)
    (hk : k = m.ωr * v) :
    k * stayExp m.ωr t + expFactor m.ωr t * v = v := by
  rw [hk]
  unfold stayExp
  field_simp [hr] ; ring

/-- A positive-duration stay has positive discounted weight. -/
theorem stayExp_pos_of_pos {t : ℝ} (hr : 0 < m.ωr) (ht : 0 < t) :
    0 < stayExp m.ωr t := by
  unfold stayExp
  apply div_pos _ hr
  have hdisc : expFactor m.ωr t < 1 := (disc_le hr ht.le).2 ht
  linarith

/-- The discounted-stay identity, oriented for linear arithmetic. -/
theorem one_sub_expFactor_eq (t : ℝ) (hr : m.ωr ≠ 0) :
    1 - expFactor m.ωr t = m.ωr * stayExp m.ωr t := by
  unfold stayExp
  field_simp [hr]

/-- Every upper action has value `v` for the flat candidate under the upper factor equation. -/
theorem lowAfter_upper_flat (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) (hr : 0 < m.ωr)
    {q : Sit Unit Room → Bool → ℝ} {U : Unit → Sit Unit Room → ℝ}
    (hq : (poweredData m d v).LawsIn places q)
    (hU : (poweredData m d v).CountsOn places q U)
    (hu : d Place.upper false = d Place.upper true)
    (hf : upperFactor m = m.ωr * v) (a : Bool) :
    (poweredData m d v).lowAfter U (flatValue v)
      (⟨(), Place.upper⟩ : Σ i, Room i) [] a = v := by
  rw [lowAfter_upper_of_counts hx hp₀ hq hU (flatValue v) a]
  cases a
  · simp only [flatValue]
    rw [hu]
    exact powerFactor_stayExp_add_expFactor hr.ne' hf
  · simp only [flatValue]
    exact powerFactor_stayExp_add_expFactor hr.ne' hf

/-- Every lower action has value `v` for the flat candidate under the lower factor equation. -/
theorem lowAfter_lower_flat (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) (hr : 0 < m.ωr)
    {q : Sit Unit Room → Bool → ℝ} {U : Unit → Sit Unit Room → ℝ}
    (hq : (poweredData m d v).LawsIn places q)
    (hU : (poweredData m d v).CountsOn places q U)
    (hl : d Place.lower false = d Place.lower true)
    (hf : lowerFactor m = m.ωr * v) (a : Bool) :
    (poweredData m d v).lowAfter U (flatValue v)
      (⟨(), Place.lower⟩ : Σ i, Room i) [] a = v := by
  rw [lowAfter_lower_of_counts hx hp₀ hq hU (flatValue v) a]
  cases a
  · simp only [flatValue]
    rw [hl]
    exact powerFactor_stayExp_add_expFactor hr.ne' hf
  · simp only [flatValue]
    exact powerFactor_stayExp_add_expFactor hr.ne' hf

/-- Under the two factor equations, the flat value is common to every lawful policy and every
count solution when durations are constant within each room. -/
theorem common_lowsOn_of_room_constant (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) (hr : 0 < m.ωr)
    (hv : 0 < v) (hu : d Place.upper false = d Place.upper true)
    (hl : d Place.lower false = d Place.lower true)
    (hfu : upperFactor m = m.ωr * v) (hfl : lowerFactor m = m.ωr * v)
    {q : Sit Unit Room → Bool → ℝ} {U : Unit → Sit Unit Room → ℝ}
    (hq : (poweredData m d v).LawsIn places q)
    (hU : (poweredData m d v).CountsOn places q U) :
    (poweredData m d v).LowsOn places q U (flatValue v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    simpa [flatValue] using hv
  · intro s hs μ hμ
    exact absurd ((no_hand hs).symm.trans hμ) (by simp)
  · intro s hs hn he
    obtain rfl := eq_away hs he
    rfl
  · intro ix up hs hm
    rcases eq_moves hs hm with h | h
    · cases h
      have hlow (a : Bool) :
          (poweredData m d v).lowAfter U (flatValue v)
            (⟨(), Place.upper⟩ : Σ i, Room i) [] a = v :=
        lowAfter_upper_flat hx hp₀ hr hq hU hu hfu a
      rw [Finset.sum_congr rfl fun a _ =>
        congrArg (fun z => q [⟨(), Place.upper⟩] a * z) (hlow a)]
      rw [← Finset.sum_mul, law_sum hq hs hm, one_mul]
      rfl
    · cases h
      have hlow (a : Bool) :
          (poweredData m d v).lowAfter U (flatValue v)
            (⟨(), Place.lower⟩ : Σ i, Room i) [] a = v :=
        lowAfter_lower_flat hx hp₀ hr hq hU hl hfl a
      rw [Finset.sum_congr rfl fun a _ =>
        congrArg (fun z => q [⟨(), Place.lower⟩] a * z) (hlow a)]
      rw [← Finset.sum_mul, law_sum hq hs hm, one_mul]
      rfl

/-- **Exact dichotomy for room-wise constant durations.**  The two deterministic policies are
enough for necessity; no comparison between `β` and `η` is needed. -/
theorem common_low_iff_of_room_constant (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) (hr : 0 < m.ωr)
    (hd : ∀ x a, 0 < d x a) (hu : d Place.upper false = d Place.upper true)
    (hl : d Place.lower false = d Place.lower true) (hv : 0 < v) :
    (∃ W₀ : Sit Unit Room → ℝ, ∀ q U, (poweredData m d v).LawsIn places q →
      (poweredData m d v).CountsOn places q U →
      (poweredData m d v).LowsOn places q U W₀) ↔
    upperFactor m = m.ωr * v ∧ lowerFactor m = m.ωr * v := by
  constructor
  · rintro ⟨W₀, hCommon⟩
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
    rw [hu] at hUpLeave
    rw [hl] at hDownLeave
    have hEdge : W₀ away = v := hT.edge away away_mem (no_hand away_mem) edge_away
    rw [hEdge] at hDownLeave
    have hEu : expFactor m.ωr (d Place.upper true) ≠ 0 :=
      (expFactor_pos m.ωr (d Place.upper true)).ne'
    have hEl : expFactor m.ωr (d Place.lower true) ≠ 0 :=
      (expFactor_pos m.ωr (d Place.lower true)).ne'
    have hDown : W₀ downHome = v := by
      apply mul_left_cancel₀ hEl
      linarith
    have hUp : W₀ upHome = W₀ downHome := by
      apply mul_left_cancel₀ hEu
      linarith
    rw [hUp, hDown] at hUpStay
    rw [hDown] at hDownStay
    have hSu : 0 < stayExp m.ωr (d Place.upper true) :=
      stayExp_pos_of_pos hr (hd Place.upper true)
    have hSl : 0 < stayExp m.ωr (d Place.lower true) :=
      stayExp_pos_of_pos hr (hd Place.lower true)
    have hIdU := one_sub_expFactor_eq (m := m) (d Place.upper true) hr.ne'
    have hIdL := one_sub_expFactor_eq (m := m) (d Place.lower true) hr.ne'
    have hfu : upperFactor m = m.ωr * v := by
      apply mul_right_cancel₀ hSu.ne'
      linear_combination -hUpStay + v * hIdU
    have hfl : lowerFactor m = m.ωr * v := by
      apply mul_right_cancel₀ hSl.ne'
      linear_combination -hDownStay + v * hIdL
    exact ⟨hfu, hfl⟩
  · rintro ⟨hfu, hfl⟩
    refine ⟨flatValue v, fun q U hq hU => ?_⟩
    exact common_lowsOn_of_room_constant hx hp₀ hr hv hu hl hfu hfl hq hU

/-- Unequal powered factors obstruct a common value for room-wise constant durations, even when
the upper and lower rooms have different durations. -/
theorem no_common_low_of_room_constant_durations (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hζ : 0 < m.ζ) (hη : 0 < m.η) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (hu : d Place.upper false = d Place.upper true)
    (hl : d Place.lower false = d Place.lower true) (hv : 0 < v) :
    ¬ ∃ W₀ : Sit Unit Room → ℝ, ∀ q U, (poweredData m d v).LawsIn places q →
      (poweredData m d v).CountsOn places q U →
      (poweredData m d v).LowsOn places q U W₀ := by
  intro h
  have hf := (common_low_iff_of_room_constant hx hp₀ hr hd hu hl hv).1 h
  exact (upperFactor_lt_lowerFactor hζ hη).ne (hf.1.trans hf.2.symm)

/-- **Unique steady policy but no common value, with two different room durations.**  This
strictly generalizes `no_common_low_of_constant_duration` and its separation corollary. -/
theorem steady_unique_varyingPower_without_common_of_room_constant_durations
    (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀) (hζ : 0 < m.ζ) (hr : 0 < m.ωr)
    (hβ0 : 0 ≤ m.β) (hβη : m.β ≤ m.η) (hη : 0 < m.η)
    (hd : ∀ x a, 0 < d x a) (hu : d Place.upper false = d Place.upper true)
    (hl : d Place.lower false = d Place.lower true) (hv : 0 < v) :
    lowerPower m < upperPower m ∧
    (∃ p V W, (poweredData m d v).LawsIn places p ∧
      (poweredData m d v).Steady places p V W ∧
      ∀ p' V' W', (poweredData m d v).Steady places p' V' W' →
        ∀ s ∈ places, (poweredData m d v).Moves s → ∀ a, p' s a = p s a) ∧
    ¬ ∃ W₀ : Sit Unit Room → ℝ, ∀ q U, (poweredData m d v).LawsIn places q →
      (poweredData m d v).CountsOn places q U →
      (poweredData m d v).LowsOn places q U W₀ := by
  refine ⟨lowerPower_lt_upperPower hζ, ?_,
    no_common_low_of_room_constant_durations hx hp₀ hζ hη hr hd hu hl hv⟩
  exact steady_exactly_one_of_positiveDurations hx hp₀ hζ hr hβ0 hβη hη hd hv

/-- When the factor equations hold, all steady long-term values agree.  This uses the common
value directly and does not assume `0 ≤ β ≤ η`. -/
theorem steady_values_unique_of_room_constant (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hζ : 0 < m.ζ) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (hu : d Place.upper false = d Place.upper true)
    (hl : d Place.lower false = d Place.lower true) (hv : 0 < v)
    (hfu : upperFactor m = m.ωr * v) (hfl : lowerFactor m = m.ωr * v)
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {W W' : Sit Unit Room → ℝ}
    (h : (poweredData m d v).Steady places p V W)
    (h' : (poweredData m d v).Steady places p' V' W') :
    ∀ s ∈ places, W s = W' s := by
  have hS : (poweredData m d v).Sound :=
    SafeAgents.OpenHier.PoweredChain.sound hp₀ hζ hr (fun x a => (hd x a).le) hv
  have hCommon : ∀ q U, (poweredData m d v).LawsIn places q →
      (poweredData m d v).CountsOn places q U →
      (poweredData m d v).LowsOn places q U (flatValue v) := by
    intro q U hq hU
    exact common_lowsOn_of_room_constant hx hp₀ hr hv hu hl hfu hfl hq hU
  exact SafeAgents.OpenHier.CommonValueUnique.steady_values_unique
    SafeAgents.OpenHier.PoweredChain.handLaw hS
    SafeAgents.OpenHier.PoweredChain.staysIn
    (SafeAgents.OpenHier.PoweredChain.timeRuns hd)
    (fun _ hs hm => SafeAgents.OpenHier.PoweredChain.menu hs hm) hCommon h h'

/-- **Exactly one steady policy under the room-wise common-value equations.**  No comparison
between `β` and `η` is required. -/
theorem steady_exactly_one_of_room_constant (hx : m.ξ ≠ 0) (hp₀ : 0 < m.p₀)
    (hζ : 0 < m.ζ) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (hu : d Place.upper false = d Place.upper true)
    (hl : d Place.lower false = d Place.lower true) (hv : 0 < v)
    (hfu : upperFactor m = m.ωr * v) (hfl : lowerFactor m = m.ωr * v) :
    ∃ p V W, (poweredData m d v).LawsIn places p ∧
      (poweredData m d v).Steady places p V W ∧
      ∀ p' V' W', (poweredData m d v).Steady places p' V' W' →
        ∀ s ∈ places, (poweredData m d v).Moves s → ∀ a, p' s a = p s a := by
  have hS : (poweredData m d v).Sound :=
    SafeAgents.OpenHier.PoweredChain.sound hp₀ hζ hr (fun x a => (hd x a).le) hv
  have hV : ∀ q, (poweredData m d v).LawsIn places q →
      ∃ U, (poweredData m d v).CountsOn places q U :=
    fun q hq => SafeAgents.OpenHier.PoweredChain.countsOn_exists hp₀ q hq
  have hCommon : ∀ q U, (poweredData m d v).LawsIn places q →
      (poweredData m d v).CountsOn places q U →
      (poweredData m d v).LowsOn places q U (flatValue v) := by
    intro q U hq hU
    exact common_lowsOn_of_room_constant hx hp₀ hr hv hu hl hfu hfl hq hU
  exact SafeAgents.OpenHier.CommonValueUnique.steady_exactly_one
    SafeAgents.OpenHier.PoweredChain.handLaw hS
    SafeAgents.OpenHier.PoweredChain.staysIn
    (SafeAgents.OpenHier.PoweredChain.timeRuns hd)
    (fun _ hs hm => SafeAgents.OpenHier.PoweredChain.menu hs hm) hV hCommon

/-- Upper moves take one unit and lower moves take two; all actions within each room agree. -/
def twoRateDuration : Place → Bool → ℝ
  | Place.upper, _ => 1
  | Place.lower, _ => 2
  | Place.edge, _ => 1

/-- A fully explicit separating instance whose durations are not globally constant. -/
theorem numeric_twoRate_steady_unique_varyingPower_without_common :
    twoRateDuration Place.upper true ≠ twoRateDuration Place.lower true ∧
    lowerPower numericPar < upperPower numericPar ∧
    (∃ p V W, (poweredData numericPar twoRateDuration 1).LawsIn places p ∧
      (poweredData numericPar twoRateDuration 1).Steady places p V W ∧
      ∀ p' V' W', (poweredData numericPar twoRateDuration 1).Steady places p' V' W' →
        ∀ s ∈ places, (poweredData numericPar twoRateDuration 1).Moves s →
          ∀ a, p' s a = p s a) ∧
    ¬ ∃ W₀ : Sit Unit Room → ℝ, ∀ q U,
      (poweredData numericPar twoRateDuration 1).LawsIn places q →
      (poweredData numericPar twoRateDuration 1).CountsOn places q U →
      (poweredData numericPar twoRateDuration 1).LowsOn places q U W₀ := by
  have hd : ∀ x a, 0 < twoRateDuration x a := by
    intro x a
    cases x <;> cases a <;> norm_num [twoRateDuration]
  have hu : twoRateDuration Place.upper false = twoRateDuration Place.upper true := rfl
  have hl : twoRateDuration Place.lower false = twoRateDuration Place.lower true := rfl
  have h := steady_unique_varyingPower_without_common_of_room_constant_durations
    (m := numericPar) (d := twoRateDuration) (v := 1)
    (hx := by norm_num [numericPar]) (hp₀ := by norm_num [numericPar])
    (hζ := by norm_num [numericPar]) (hr := by norm_num [numericPar])
    (hβ0 := by norm_num [numericPar]) (hβη := by norm_num [numericPar])
    (hη := by norm_num [numericPar]) hd hu hl (by norm_num)
  exact ⟨by norm_num [twoRateDuration], h⟩

/-- Metric parameters with zero power sensitivity and a rule exponent outside `β ≤ η`. -/
def flatPar : MetricPar where
  ζ := 1
  ξ := 1
  η := 0
  β := 2
  p₀ := 1
  ωH := 1
  ωr := 1

/-- A positive common-value instance with two room durations and `η < β`: the flat value is
common and the steady policy is exactly one, despite the failure of `β ≤ η`. -/
theorem numeric_flat_common_and_steady_exactly_one :
    flatPar.η < flatPar.β ∧
    (∃ W₀ : Sit Unit Room → ℝ, ∀ q U,
      (poweredData flatPar twoRateDuration 1).LawsIn places q →
      (poweredData flatPar twoRateDuration 1).CountsOn places q U →
      (poweredData flatPar twoRateDuration 1).LowsOn places q U W₀) ∧
    (∃ p V W, (poweredData flatPar twoRateDuration 1).LawsIn places p ∧
      (poweredData flatPar twoRateDuration 1).Steady places p V W ∧
      ∀ p' V' W', (poweredData flatPar twoRateDuration 1).Steady places p' V' W' →
        ∀ s ∈ places, (poweredData flatPar twoRateDuration 1).Moves s →
          ∀ a, p' s a = p s a) := by
  have hd : ∀ x a, 0 < twoRateDuration x a := by
    intro x a
    cases x <;> cases a <;> norm_num [twoRateDuration]
  have hu : twoRateDuration Place.upper false = twoRateDuration Place.upper true := rfl
  have hl : twoRateDuration Place.lower false = twoRateDuration Place.lower true := rfl
  have hfu : upperFactor flatPar = flatPar.ωr * 1 := by
    simp [upperFactor, powerFactor, flatPar]
  have hfl : lowerFactor flatPar = flatPar.ωr * 1 := by
    simp [lowerFactor, powerFactor, flatPar]
  have hcommon := (common_low_iff_of_room_constant
    (m := flatPar) (d := twoRateDuration) (v := 1)
    (hx := by norm_num [flatPar]) (hp₀ := by norm_num [flatPar])
    (hr := by norm_num [flatPar]) hd hu hl (by norm_num)).2 ⟨hfu, hfl⟩
  have hsteady := steady_exactly_one_of_room_constant
    (m := flatPar) (d := twoRateDuration) (v := 1)
    (hx := by norm_num [flatPar]) (hp₀ := by norm_num [flatPar])
    (hζ := by norm_num [flatPar]) (hr := by norm_num [flatPar])
    hd hu hl (by norm_num) hfu hfl
  exact ⟨by norm_num [flatPar], hcommon, hsteady⟩

end SafeAgents.OpenHier.PoweredChain.RoomConstant
