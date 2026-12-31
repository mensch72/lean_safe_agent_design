import Trial.Rules.EndlessVaryingPowerCommon

/-!
# An exact common-value criterion for the three-state varying-power chain

For positive `ζ` and `p₀`, the upstream count is policy-independent and equals
`1 + (1 / p₀) ^ (1 - ζ)`; the other two counts are one.  On the edge baseline
`1 / ωr`, a common long-term value exists exactly when the upstream power factor
is one or the two upstream durations agree.  In particular, for positive `η`,
equal upstream durations are necessary and sufficient.
-/

namespace SafeAgents.OpenHier.VaryingPowerCriterion

open Hierarchy Constrained
open SafeAgents.OpenHier.VaryingPowerChain
open SafeAgents.OpenHier.VaryingPowerCommon

/-- The policy-independent upstream goal count for arbitrary positive `ζ` and `p₀`. -/
noncomputable def upperCount (m : MetricPar) : ℝ :=
  1 + (1 / m.p₀) ^ (1 - m.ζ)

/-- The canonical goal counts: the generalized upstream count and one elsewhere. -/
noncomputable def canonicalCount (m : MetricPar) (s : Sit Unit Room) : ℝ :=
  match s with
  | [⟨_, EndlessChain.Place.upper⟩] => upperCount m
  | _ => 1

/-- The upstream power forced by `canonicalCount`. -/
noncomputable def canonicalUpperPower (m : MetricPar) : ℝ :=
  1 / m.ζ * Real.logb 2 (upperCount m)

/-- The upstream present-power multiplier. -/
noncomputable def canonicalUpperFactor (m : MetricPar) : ℝ :=
  (2 : ℝ) ^ (-(m.η * canonicalUpperPower m))

/-- The candidate common value on the edge baseline `1 / ωr`. -/
noncomputable def canonicalValue (m : MetricPar) (d : EndlessChain.Place → Bool → ℝ) :
    Sit Unit Room → ℝ
  | [⟨_, EndlessChain.Place.upper⟩] =>
      canonicalUpperFactor m * stayExp m.ωr (d EndlessChain.Place.upper true) +
        expFactor m.ωr (d EndlessChain.Place.upper true) * (1 / m.ωr)
  | _ => 1 / m.ωr

/-- The deterministic policy selecting `b` in every situation. -/
def boolPolicy (b : Bool) : Sit Unit Room → Bool → ℝ :=
  fun _ a => if a = b then 1 else 0

variable {m : MetricPar} {d : EndlessChain.Place → Bool → ℝ}

/-- Both Boolean actions are on the menu at every move situation. -/
theorem menuAt_eq_univ {v : ℝ} {s : Sit Unit Room}
    (hm : (chainData m d v).Moves s) :
    (chainData m d v).base.menuAt s = Finset.univ := by
  cases s with
  | nil => exact absurd hm.2 (by simp [Hierarchy.atEdge])
  | cons ix up => simp [Hierarchy.menuAt, chainData, oneModel, varyingModel]

/-- Every deterministic Boolean policy is lawful. -/
theorem boolPolicy_laws (b : Bool) :
    (commonData m d).LawsIn places (boolPolicy b) := by
  intro s _ hm
  rw [menuAt_eq_univ hm]
  refine ⟨?_, ?_, ?_⟩
  · intro a
    cases a <;> cases b <;> norm_num [boolPolicy]
  · intro a ha
    exact absurd (Finset.mem_toList.2 (Finset.mem_univ a)) ha
  · rw [Finset.sum_map_toList, Fintype.sum_bool]
    cases b <;> norm_num [boolPolicy]

/-- At the upper state, the waypoint term is the normalized volume raised to `1 - ζ`. -/
theorem wayTerm_upper {p : Sit Unit Room → Bool → ℝ}
    (hp : (commonData m d).LawsIn places p) :
    (commonData m d).wayTerm p () (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i) []
      (none, EndlessChain.Place.edge) = (1 / m.p₀) ^ (1 - m.ζ) := by
  have hsum : ∑ a ∈ ((commonData m d).base.model
      (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i).1).robotMenu EndlessChain.Place.upper,
      p [⟨(), EndlessChain.Place.upper⟩] a = 1 :=
    law_sum hp upHome_mem moves_up
  have hweight : ((commonData m d).base.model ()).wayW ()
      (none, EndlessChain.Place.edge) / m.p₀ = 1 / m.p₀ := by
    simp [commonData, chainData, oneModel, varyingModel, WayModel.wayW]
  have hq : ∑ a ∈ ((commonData m d).base.model
      (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i).1).robotMenu EndlessChain.Place.upper,
      p [⟨(), EndlessChain.Place.upper⟩] a *
        Meas.expect ((commonData m d).aimOf () ()
          EndlessChain.Place.upper (none, EndlessChain.Place.edge) a) (expFactor m.ωH) = 1 := by
    calc
      _ = ∑ a ∈ ((commonData m d).base.model
          (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i).1).robotMenu EndlessChain.Place.upper,
          p [⟨(), EndlessChain.Place.upper⟩] a * aimMass EndlessChain.Place.upper := by
        apply Finset.sum_congr rfl
        intro a _
        rw [expect_aim]
      _ = 1 := by rw [← Finset.sum_mul, hsum]; simp [aimMass]
  unfold wayTerm
  change termReal m.ζ (((commonData m d).base.model ()).wayW ()
    (none, EndlessChain.Place.edge) / m.p₀)
    (∑ a ∈ ((commonData m d).base.model
      (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i).1).robotMenu EndlessChain.Place.upper,
      p [⟨(), EndlessChain.Place.upper⟩] a *
        Meas.expect ((commonData m d).aimOf () ()
          EndlessChain.Place.upper (none, EndlessChain.Place.edge) a) (expFactor m.ωH)) = _
  rw [hweight, hq]
  simp [termReal]

/-- At the lower state, the direct-to-edge aim has mass zero, so the waypoint term vanishes. -/
theorem wayTerm_lower (hζ : 0 < m.ζ) {p : Sit Unit Room → Bool → ℝ} :
    (commonData m d).wayTerm p () (⟨(), EndlessChain.Place.lower⟩ : Σ i, Room i) []
      (none, EndlessChain.Place.edge) = 0 := by
  have hweight : ((commonData m d).base.model ()).wayW ()
      (none, EndlessChain.Place.edge) / m.p₀ = 1 / m.p₀ := by
    simp [commonData, chainData, oneModel, varyingModel, WayModel.wayW]
  have hq : ∑ a ∈ ((commonData m d).base.model
      (⟨(), EndlessChain.Place.lower⟩ : Σ i, Room i).1).robotMenu EndlessChain.Place.lower,
      p [⟨(), EndlessChain.Place.lower⟩] a *
        Meas.expect ((commonData m d).aimOf () ()
          EndlessChain.Place.lower (none, EndlessChain.Place.edge) a) (expFactor m.ωH) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    rw [expect_aim]
    simp [aimMass]
  unfold wayTerm
  change termReal m.ζ (((commonData m d).base.model ()).wayW ()
    (none, EndlessChain.Place.edge) / m.p₀)
    (∑ a ∈ ((commonData m d).base.model
      (⟨(), EndlessChain.Place.lower⟩ : Σ i, Room i).1).robotMenu EndlessChain.Place.lower,
      p [⟨(), EndlessChain.Place.lower⟩] a *
        Meas.expect ((commonData m d).aimOf () ()
          EndlessChain.Place.lower (none, EndlessChain.Place.edge) a) (expFactor m.ωH)) = 0
  rw [hweight, hq]
  simp [termReal, Real.zero_rpow hζ.ne']

/-- The generalized canonical counts solve the count recursion for every lawful policy. -/
theorem countsOn_canonical_general (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (p : Sit Unit Room → Bool → ℝ) (hp : (commonData m d).LawsIn places p) :
    (commonData m d).CountsOn places p (fun _ s => canonicalCount m s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g s hs
    rcases eq_or hs with rfl | rfl | rfl
    · change 1 ≤ upperCount m
      unfold upperCount
      have hpos : 0 < (1 / m.p₀) ^ (1 - m.ζ) :=
        Real.rpow_pos_of_pos (by positivity) _
      linarith
    · norm_num [canonicalCount, downHome]
    · norm_num [canonicalCount, away]
  · intro g s hs μ hμ
    exact absurd ((no_hand hs).symm.trans hμ) (by simp)
  · intro g s hs hn he
    obtain rfl := eq_away hs he
    rfl
  · intro g ix up hs hm
    cases g
    rcases eq_moves hs hm with h | h
    · cases h
      have hway := wayTerm_upper (m := m) (d := d) hp
      simp_all [commonData, chainData, oneModel, varyingModel, canonicalCount,
        upperCount, upHome, away]
    · cases h
      have hway := wayTerm_lower (m := m) (d := d) (p := p) hζ
      simp_all [commonData, chainData, oneModel, varyingModel, canonicalCount,
        downHome, away]

/-- Every count solution agrees with the generalized canonical counts. -/
theorem counts_eq_canonical_general (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (hS : (commonData m d).Sound) {p : Sit Unit Room → Bool → ℝ}
    (hp : (commonData m d).LawsIn places p) {V : Unit → Sit Unit Room → ℝ}
    (hV : (commonData m d).CountsOn places p V) {s : Sit Unit Room} (hs : s ∈ places) :
    V () s = canonicalCount m s :=
  CountsOn.unique handLaw hS staysIn hp hV (countsOn_canonical_general hζ hp₀ p hp) () s hs

end SafeAgents.OpenHier.VaryingPowerCriterion

namespace SafeAgents.OpenHier.VaryingPowerCriterion

open Hierarchy Constrained
open SafeAgents.OpenHier.VaryingPowerChain
open SafeAgents.OpenHier.VaryingPowerCommon

variable {m : MetricPar} {d : EndlessChain.Place → Bool → ℝ}

/-- The canonical upstream power multiplier is positive. -/
theorem canonicalUpperFactor_pos (m : MetricPar) : 0 < canonicalUpperFactor m := by
  exact Real.rpow_pos_of_pos two_pos _

/-- The generalized canonical upstream count forces the upstream power. -/
theorem powerOf_canonical_up (hξ : m.ξ ≠ 0) :
    (commonData m d).powerOf (fun _ s => canonicalCount m s) upHome =
      canonicalUpperPower m := by
  rw [powerOf_eq hξ]
  simp [canonicalCount, canonicalUpperPower, upHome]

/-- The generalized canonical downstream count has zero power. -/
theorem powerOf_canonical_down (hξ : m.ξ ≠ 0) :
    (commonData m d).powerOf (fun _ s => canonicalCount m s) downHome = 0 := by
  rw [powerOf_eq hξ]
  simp [canonicalCount, downHome]

/-- An upper action with the generalized canonical counts and an arbitrary value function. -/
theorem lowAfter_up_canonical (hξ : m.ξ ≠ 0) (W : Sit Unit Room → ℝ) (a : Bool) :
    (commonData m d).lowAfter (fun _ s => canonicalCount m s) W
      (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i) [] a =
    canonicalUpperFactor m * stayExp m.ωr (d EndlessChain.Place.upper a) +
      expFactor m.ωr (d EndlessChain.Place.upper a) * W downHome := by
  rw [lowAfter_up, powerOf_canonical_up hξ]
  rfl

/-- A lower action with the generalized canonical counts and an arbitrary value function. -/
theorem lowAfter_down_canonical (hξ : m.ξ ≠ 0) (W : Sit Unit Room → ℝ) (a : Bool) :
    (commonData m d).lowAfter (fun _ s => canonicalCount m s) W
      (⟨(), EndlessChain.Place.lower⟩ : Σ i, Room i) [] a =
    stayExp m.ωr (d EndlessChain.Place.lower a) +
      expFactor m.ωr (d EndlessChain.Place.lower a) * W away := by
  rw [lowAfter_down, powerOf_canonical_down hξ]
  simp [landing, away]

/-- The explicit upper long-term equation for the generalized canonical counts. -/
theorem lows_upper_of_canonical {q : Sit Unit Room → Bool → ℝ} {W : Sit Unit Room → ℝ}
    (hξ : m.ξ ≠ 0)
    (hW : (commonData m d).LowsOn places q (fun _ s => canonicalCount m s) W) :
    W upHome = q upHome true *
        (canonicalUpperFactor m * stayExp m.ωr (d EndlessChain.Place.upper true) +
          expFactor m.ωr (d EndlessChain.Place.upper true) * W downHome) +
      q upHome false *
        (canonicalUpperFactor m * stayExp m.ωr (d EndlessChain.Place.upper false) +
          expFactor m.ωr (d EndlessChain.Place.upper false) * W downHome) := by
  have e := hW.move (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i) [] upHome_mem moves_up
  refine e.trans ((Fintype.sum_bool _).trans ?_)
  rw [lowAfter_up_canonical hξ W true, lowAfter_up_canonical hξ W false]
  rfl

/-- The explicit lower long-term equation for the generalized canonical counts. -/
theorem lows_lower_of_canonical {q : Sit Unit Room → Bool → ℝ} {W : Sit Unit Room → ℝ}
    (hξ : m.ξ ≠ 0)
    (hW : (commonData m d).LowsOn places q (fun _ s => canonicalCount m s) W) :
    W downHome = q downHome true *
        (stayExp m.ωr (d EndlessChain.Place.lower true) +
          expFactor m.ωr (d EndlessChain.Place.lower true) * W away) +
      q downHome false *
        (stayExp m.ωr (d EndlessChain.Place.lower false) +
          expFactor m.ωr (d EndlessChain.Place.lower false) * W away) := by
  have e := hW.move (⟨(), EndlessChain.Place.lower⟩ : Σ i, Room i) [] downHome_mem moves_down
  refine e.trans ((Fintype.sum_bool _).trans ?_)
  rw [lowAfter_down_canonical hξ W true, lowAfter_down_canonical hξ W false]
  rfl

/-- The common-value chain is sound for arbitrary positive `ζ` and `p₀`. -/
theorem sound_general (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hr : 0 < m.ωr)
    (hd : ∀ x a, 0 < d x a) : (commonData m d).Sound := by
  apply sound hp₀.le hζ hr (fun x a => (hd x a).le) (div_pos zero_lt_one hr)

end SafeAgents.OpenHier.VaryingPowerCriterion

namespace SafeAgents.OpenHier.VaryingPowerCriterion

open Hierarchy Constrained
open SafeAgents.OpenHier.VaryingPowerChain
open SafeAgents.OpenHier.VaryingPowerCommon

variable {m : MetricPar} {d : EndlessChain.Place → Bool → ℝ}

/-- A common value forces either a unit upstream factor or equal upstream durations. -/
theorem upper_condition_of_common (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (hξ : m.ξ ≠ 0) (hr : 0 < m.ωr) {W : Sit Unit Room → ℝ}
    (hCommon : ∀ q U, (commonData m d).LawsIn places q →
      (commonData m d).CountsOn places q U →
      (commonData m d).LowsOn places q U W) :
    canonicalUpperFactor m = 1 ∨
      d EndlessChain.Place.upper false = d EndlessChain.Place.upper true := by
  have hqT : (commonData m d).LawsIn places (boolPolicy true) := boolPolicy_laws true
  have hqF : (commonData m d).LawsIn places (boolPolicy false) := boolPolicy_laws false
  have hCT := countsOn_canonical_general hζ hp₀ (boolPolicy true) hqT
  have hCF := countsOn_canonical_general hζ hp₀ (boolPolicy false) hqF
  have hT := hCommon (boolPolicy true) (fun _ s => canonicalCount m s) hqT hCT
  have hF := hCommon (boolPolicy false) (fun _ s => canonicalCount m s) hqF hCF
  have hUpT := lows_upper_of_canonical hξ hT
  have hUpF := lows_upper_of_canonical hξ hF
  have hDownT := lows_lower_of_canonical hξ hT
  have hEdge : W away = 1 / m.ωr :=
    hT.edge away away_mem (no_hand away_mem) edge_away
  rw [hEdge] at hDownT
  norm_num [boolPolicy] at hUpT hUpF hDownT
  have hDown : W downHome = 1 / m.ωr := by
    rw [hDownT]
    unfold stayExp
    ring
  rw [hDown] at hUpT hUpF
  by_cases hk : canonicalUpperFactor m = 1
  · exact Or.inl hk
  · right
    have hUpT' : W upHome = 1 / m.ωr +
        (canonicalUpperFactor m - 1) * stayExp m.ωr (d EndlessChain.Place.upper true) := by
      rw [hUpT]
      unfold stayExp
      ring
    have hUpF' : W upHome = 1 / m.ωr +
        (canonicalUpperFactor m - 1) * stayExp m.ωr (d EndlessChain.Place.upper false) := by
      rw [hUpF]
      unfold stayExp
      ring
    rw [hUpT'] at hUpF'
    have hmul : (canonicalUpperFactor m - 1) * stayExp m.ωr (d EndlessChain.Place.upper true) =
        (canonicalUpperFactor m - 1) * stayExp m.ωr (d EndlessChain.Place.upper false) := by
      linarith
    have hS : stayExp m.ωr (d EndlessChain.Place.upper true) =
        stayExp m.ωr (d EndlessChain.Place.upper false) :=
      mul_left_cancel₀ (sub_ne_zero.mpr hk) hmul
    have hE : expFactor m.ωr (d EndlessChain.Place.upper true) =
        expFactor m.ωr (d EndlessChain.Place.upper false) := by
      unfold stayExp at hS
      field_simp [hr.ne'] at hS
      linarith
    unfold expFactor at hE
    have harg := Real.exp_injective hE
    have hdurations : m.ωr * d EndlessChain.Place.upper true =
        m.ωr * d EndlessChain.Place.upper false := by
      linarith
    exact (mul_left_cancel₀ hr.ne' hdurations).symm

end SafeAgents.OpenHier.VaryingPowerCriterion

namespace SafeAgents.OpenHier.VaryingPowerCriterion

open Hierarchy Constrained
open SafeAgents.OpenHier.VaryingPowerChain
open SafeAgents.OpenHier.VaryingPowerCommon

variable {m : MetricPar} {d : EndlessChain.Place → Bool → ℝ}

/-- An upper action with the canonical counts and the candidate common value. -/
theorem lowAfter_up_canonicalValue (hξ : m.ξ ≠ 0) (a : Bool) :
    (commonData m d).lowAfter (fun _ s => canonicalCount m s) (canonicalValue m d)
      (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i) [] a =
    canonicalUpperFactor m * stayExp m.ωr (d EndlessChain.Place.upper a) +
      expFactor m.ωr (d EndlessChain.Place.upper a) * (1 / m.ωr) := by
  rw [lowAfter_up_canonical hξ]
  rfl

/-- Every lower action with the candidate common value contributes the edge baseline. -/
theorem lowAfter_down_canonicalValue (hξ : m.ξ ≠ 0) (a : Bool) :
    (commonData m d).lowAfter (fun _ s => canonicalCount m s) (canonicalValue m d)
      (⟨(), EndlessChain.Place.lower⟩ : Σ i, Room i) [] a = 1 / m.ωr := by
  rw [lowAfter_down_canonical hξ]
  change stayExp m.ωr (d EndlessChain.Place.lower a) +
    expFactor m.ωr (d EndlessChain.Place.lower a) * (1 / m.ωr) = 1 / m.ωr
  unfold stayExp
  ring

/-- A unit power factor makes an upper action independent of its duration. -/
theorem upper_action_eq_baseline_of_factor_one {t : ℝ}
    (hk : canonicalUpperFactor m = 1) :
    canonicalUpperFactor m * stayExp m.ωr t + expFactor m.ωr t * (1 / m.ωr) =
      1 / m.ωr := by
  rw [hk, one_mul]
  unfold stayExp
  ring

/-- With a unit factor, the candidate upper value is the edge baseline. -/
theorem canonicalValue_up_eq_baseline_of_factor_one
    (hk : canonicalUpperFactor m = 1) :
    canonicalValue m d upHome = 1 / m.ωr := by
  change canonicalUpperFactor m * stayExp m.ωr (d EndlessChain.Place.upper true) +
    expFactor m.ωr (d EndlessChain.Place.upper true) * (1 / m.ωr) = 1 / m.ωr
  exact upper_action_eq_baseline_of_factor_one hk

/-- Under the criterion, every upper action contributes the candidate upper value. -/
theorem lowAfter_up_canonicalValue_eq (hξ : m.ξ ≠ 0)
    (h : canonicalUpperFactor m = 1 ∨
      d EndlessChain.Place.upper false = d EndlessChain.Place.upper true) (a : Bool) :
    (commonData m d).lowAfter (fun _ s => canonicalCount m s) (canonicalValue m d)
      (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i) [] a = canonicalValue m d upHome := by
  rw [lowAfter_up_canonicalValue hξ]
  rcases h with hk | hupper
  · rw [upper_action_eq_baseline_of_factor_one hk]
    exact (canonicalValue_up_eq_baseline_of_factor_one hk).symm
  · have ha : d EndlessChain.Place.upper a = d EndlessChain.Place.upper true := by
      cases a
      · exact hupper
      · rfl
    rw [ha]
    rfl

/-- Every lower action contributes the candidate lower value. -/
theorem lowAfter_down_canonicalValue_eq (hξ : m.ξ ≠ 0) (a : Bool) :
    (commonData m d).lowAfter (fun _ s => canonicalCount m s) (canonicalValue m d)
      (⟨(), EndlessChain.Place.lower⟩ : Σ i, Room i) [] a = canonicalValue m d downHome := by
  rw [lowAfter_down_canonicalValue hξ]
  rfl

/-- The candidate value solves the long-term recursion for the canonical counts and every
lawful policy whenever the upper criterion holds. -/
theorem lowsOn_canonical_general (hξ : m.ξ ≠ 0) (hr : 0 < m.ωr)
    (hd : ∀ x a, 0 < d x a)
    (h : canonicalUpperFactor m = 1 ∨
      d EndlessChain.Place.upper false = d EndlessChain.Place.upper true)
    (p : Sit Unit Room → Bool → ℝ) (hp : (commonData m d).LawsIn places p) :
    (commonData m d).LowsOn places p (fun _ s => canonicalCount m s) (canonicalValue m d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases eq_or hs with rfl | rfl | rfl
    · change 0 < canonicalUpperFactor m * stayExp m.ωr (d EndlessChain.Place.upper true) +
        expFactor m.ωr (d EndlessChain.Place.upper true) * (1 / m.ωr)
      exact add_pos
        (mul_pos (canonicalUpperFactor_pos m) (stayExp_pos_of_pos hr (hd _ _)))
        (mul_pos (Real.exp_pos _) (div_pos zero_lt_one hr))
    · exact div_pos zero_lt_one hr
    · exact div_pos zero_lt_one hr
  · intro s hs μ hμ
    exact absurd ((no_hand hs).symm.trans hμ) (by simp)
  · intro s hs hn he
    obtain rfl := eq_away hs he
    rfl
  · intro ix up hs hm
    rcases eq_moves hs hm with hmove | hmove
    · cases hmove
      have hlow (a : Bool) :
          (commonData m d).lowAfter (fun _ s => canonicalCount m s) (canonicalValue m d)
            (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i) [] a = canonicalValue m d upHome :=
        lowAfter_up_canonicalValue_eq hξ h a
      rw [Finset.sum_congr rfl fun a _ =>
        congrArg (fun z => p [⟨(), EndlessChain.Place.upper⟩] a * z) (hlow a)]
      rw [← Finset.sum_mul, law_sum hp hs hm, one_mul]
      rfl
    · cases hmove
      have hlow (a : Bool) :
          (commonData m d).lowAfter (fun _ s => canonicalCount m s) (canonicalValue m d)
            (⟨(), EndlessChain.Place.lower⟩ : Σ i, Room i) [] a = canonicalValue m d downHome :=
        lowAfter_down_canonicalValue_eq hξ a
      rw [Finset.sum_congr rfl fun a _ =>
        congrArg (fun z => p [⟨(), EndlessChain.Place.lower⟩] a * z) (hlow a)]
      rw [← Finset.sum_mul, law_sum hp hs hm, one_mul]
      rfl

/-- The candidate is a common value for every lawful policy and every count solution. -/
theorem common_lowsOn_general (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hξ : m.ξ ≠ 0)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (h : canonicalUpperFactor m = 1 ∨
      d EndlessChain.Place.upper false = d EndlessChain.Place.upper true)
    {q : Sit Unit Room → Bool → ℝ} {U : Unit → Sit Unit Room → ℝ}
    (hq : (commonData m d).LawsIn places q)
    (hU : (commonData m d).CountsOn places q U) :
    (commonData m d).LowsOn places q U (canonicalValue m d) := by
  have hS : (commonData m d).Sound := sound_general hζ hp₀ hr hd
  refine LowsOn.of_counts (V := fun _ s => canonicalCount m s) (V' := U) ?_
    (lowsOn_canonical_general hξ hr hd h q hq)
  intro k s hs
  cases k
  exact (counts_eq_canonical_general hζ hp₀ hS hq hU hs).symm

/-- **Exact common-value criterion on the `1 / ωr` baseline.**  Arbitrary positive lower
durations are allowed.  The unit-factor alternative is essential when `η = 0`. -/
theorem commonValue_iff (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) (hξ : m.ξ ≠ 0)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) :
    (∃ W₀ : Sit Unit Room → ℝ, ∀ q U, (commonData m d).LawsIn places q →
      (commonData m d).CountsOn places q U →
      (commonData m d).LowsOn places q U W₀) ↔
    (canonicalUpperFactor m = 1 ∨
      d EndlessChain.Place.upper false = d EndlessChain.Place.upper true) := by
  constructor
  · rintro ⟨W, hCommon⟩
    exact upper_condition_of_common hζ hp₀ hξ hr hCommon
  · intro h
    refine ⟨canonicalValue m d, ?_⟩
    intro q U hq hU
    exact common_lowsOn_general hζ hp₀ hξ hr hd h hq hU

end SafeAgents.OpenHier.VaryingPowerCriterion

namespace SafeAgents.OpenHier.VaryingPowerCriterion

open Hierarchy Constrained
open SafeAgents.OpenHier.VaryingPowerChain
open SafeAgents.OpenHier.VaryingPowerCommon

variable {m : MetricPar} {d : EndlessChain.Place → Bool → ℝ}

/-- The generalized upstream count is strictly greater than one. -/
theorem one_lt_upperCount (hp₀ : 0 < m.p₀) : 1 < upperCount m := by
  unfold upperCount
  have hpos : 0 < (1 / m.p₀) ^ (1 - m.ζ) :=
    Real.rpow_pos_of_pos (by positivity) _
  linarith

/-- For positive `ζ`, the generalized upstream power is strictly positive. -/
theorem canonicalUpperPower_pos (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀) :
    0 < canonicalUpperPower m := by
  unfold canonicalUpperPower
  exact mul_pos (one_div_pos.mpr hζ)
    (Real.logb_pos (by norm_num) (one_lt_upperCount hp₀))

/-- Positive `η` rules out the unit-factor boundary case. -/
theorem canonicalUpperFactor_ne_one (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (hη : 0 < m.η) : canonicalUpperFactor m ≠ 1 := by
  have hP : 0 < canonicalUpperPower m := canonicalUpperPower_pos hζ hp₀
  have hexponent : -(m.η * canonicalUpperPower m) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hη.ne' hP.ne')
  intro hk
  apply hexponent
  apply (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).1
  rw [Real.rpow_zero]
  exact hk

/-- **Positive-power characterization:** for positive `η`, a common value exists exactly when
the two upper durations agree. -/
theorem commonValue_iff_upper_durations_eq (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (hξ : m.ξ ≠ 0) (hη : 0 < m.η) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) :
    (∃ W₀ : Sit Unit Room → ℝ, ∀ q U, (commonData m d).LawsIn places q →
      (commonData m d).CountsOn places q U →
      (commonData m d).LowsOn places q U W₀) ↔
    d EndlessChain.Place.upper false = d EndlessChain.Place.upper true := by
  rw [commonValue_iff hζ hp₀ hξ hr hd]
  constructor
  · intro h
    rcases h with hk | hupper
    · exact (canonicalUpperFactor_ne_one hζ hp₀ hη hk).elim
    · exact hupper
  · intro hupper
    exact Or.inr hupper

/-- At `η = 0`, the upper factor is one even though the underlying power can be nonzero. -/
theorem canonicalUpperFactor_eq_one_of_eta_eq_zero (hη : m.η = 0) :
    canonicalUpperFactor m = 1 := by
  simp [canonicalUpperFactor, hη]

/-- **Zero-`η` boundary:** a common value exists for arbitrary positive action durations. -/
theorem commonValue_of_eta_eq_zero (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (hξ : m.ξ ≠ 0) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a) (hη : m.η = 0) :
    ∃ W₀ : Sit Unit Room → ℝ, ∀ q U, (commonData m d).LawsIn places q →
      (commonData m d).CountsOn places q U →
      (commonData m d).LowsOn places q U W₀ :=
  (commonValue_iff hζ hp₀ hξ hr hd).2
    (Or.inl (canonicalUpperFactor_eq_one_of_eta_eq_zero hη))

end SafeAgents.OpenHier.VaryingPowerCriterion

namespace SafeAgents.OpenHier.VaryingPowerCriterion

open Hierarchy Constrained
open SafeAgents.OpenHier.VaryingPowerChain
open SafeAgents.OpenHier.VaryingPowerCommon

variable {m : MetricPar} {d : EndlessChain.Place → Bool → ℝ}

/-- Under the exact criterion, all steady long-term values agree. -/
theorem steady_values_unique_general (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (hξ : m.ξ ≠ 0) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (h : canonicalUpperFactor m = 1 ∨
      d EndlessChain.Place.upper false = d EndlessChain.Place.upper true)
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {W W' : Sit Unit Room → ℝ}
    (hs : (commonData m d).Steady places p V W)
    (hs' : (commonData m d).Steady places p' V' W') :
    ∀ s ∈ places, W s = W' s := by
  have hS : (commonData m d).Sound := sound_general hζ hp₀ hr hd
  have hF : (commonData m d).StaysIn places := staysIn
  have hT : (commonData m d).TimeRuns places := timeRuns hd
  have hm : ∀ s ∈ places, (commonData m d).Moves s →
      ((commonData m d).base.menuAt s).Nonempty := fun _ hs hs' => menu hs hs'
  have hCommon : ∀ (q : Sit Unit Room → Bool → ℝ) (U : Unit → Sit Unit Room → ℝ),
      (commonData m d).LawsIn places q → (commonData m d).CountsOn places q U →
      (commonData m d).LowsOn places q U (canonicalValue m d) := by
    intro q U hq hU
    exact common_lowsOn_general hζ hp₀ hξ hr hd h hq hU
  exact CommonValueUnique.steady_values_unique handLaw hS hF hT hm hCommon hs hs'

/-- **Unique steady policy under the exact common-value criterion.**  No comparison of `β`
and `η` and no `SameTime` assumption is needed. -/
theorem steady_exactly_one_general (hζ : 0 < m.ζ) (hp₀ : 0 < m.p₀)
    (hξ : m.ξ ≠ 0) (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (h : canonicalUpperFactor m = 1 ∨
      d EndlessChain.Place.upper false = d EndlessChain.Place.upper true) :
    ∃ p V W, (commonData m d).LawsIn places p ∧
      (commonData m d).Steady places p V W ∧
      ∀ p' V' W', (commonData m d).Steady places p' V' W' →
        ∀ s ∈ places, (commonData m d).Moves s → ∀ a, p' s a = p s a := by
  have hS : (commonData m d).Sound := sound_general hζ hp₀ hr hd
  have hF : (commonData m d).StaysIn places := staysIn
  have hT : (commonData m d).TimeRuns places := timeRuns hd
  have hm : ∀ s ∈ places, (commonData m d).Moves s →
      ((commonData m d).base.menuAt s).Nonempty := fun _ hs hs' => menu hs hs'
  have hV : ∀ q, (commonData m d).LawsIn places q →
      ∃ U, (commonData m d).CountsOn places q U :=
    fun q hq => ⟨fun _ s => canonicalCount m s, countsOn_canonical_general hζ hp₀ q hq⟩
  have hCommon : ∀ (q : Sit Unit Room → Bool → ℝ) (U : Unit → Sit Unit Room → ℝ),
      (commonData m d).LawsIn places q → (commonData m d).CountsOn places q U →
      (commonData m d).LowsOn places q U (canonicalValue m d) := by
    intro q U hq hU
    exact common_lowsOn_general hζ hp₀ hξ hr hd h hq hU
  exact CommonValueUnique.steady_exactly_one handLaw hS hF hT hm hV hCommon

end SafeAgents.OpenHier.VaryingPowerCriterion
