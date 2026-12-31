import Trial.Rules.EndlessCommonValue

/-!
# A varying-power chain with a common long-term value

The three-state `VaryingPowerChain` has forced counts `2, 1, 1` when `ζ = p₀ = 1`.
At edge baseline `1 / ωr`, the lower and edge contributions are independent of the policy.
If the two upper durations agree, the upper contribution is independent of the policy too.
The resulting explicit function is a common `W₀`, so `CommonValueUnique` applies without any
assumption comparing `β` and `η`.
-/

namespace SafeAgents.OpenHier.VaryingPowerCommon

open Hierarchy Constrained
open SafeAgents.OpenHier.VaryingPowerChain

/-- The forced upstream power when the upstream count is two. -/
noncomputable def upperPower (m : MetricPar) : ℝ :=
  1 / m.ζ * Real.logb 2 2

/-- The present-power multiplier upstream. -/
noncomputable def upperFactor (m : MetricPar) : ℝ :=
  (2 : ℝ) ^ (-(m.η * upperPower m))

/-- The canonical goal counts: two upstream and one downstream and at the edge. -/
def goalCount (s : Sit Unit Room) : ℝ :=
  match s with
  | [⟨_, EndlessChain.Place.upper⟩] => 2
  | _ => 1

/-- The chain at the zero-power edge baseline `1 / ωr`. -/
noncomputable abbrev commonData (m : MetricPar) (d : EndlessChain.Place → Bool → ℝ) :
    OpenHier Unit Unit Bool Unit Room :=
  chainData m d (1 / m.ωr)

/-- The explicit policy-independent long-term value. -/
noncomputable def commonValue (m : MetricPar) (d : EndlessChain.Place → Bool → ℝ) :
    Sit Unit Room → ℝ
  | [⟨_, EndlessChain.Place.upper⟩] =>
      upperFactor m * stayExp m.ωr (d EndlessChain.Place.upper true) +
        expFactor m.ωr (d EndlessChain.Place.upper true) * (1 / m.ωr)
  | _ => 1 / m.ωr

variable {m : MetricPar} {d : EndlessChain.Place → Bool → ℝ}

/-- The weights of a lawful policy sum to one on a move menu. -/
theorem law_sum {p : Sit Unit Room → Bool → ℝ}
    (hp : (commonData m d).LawsIn places p) {ix : Σ i, Room i} {up : Sit Unit Room}
    (hs : ix :: up ∈ places) (hm : (commonData m d).Moves (ix :: up)) :
    ∑ a ∈ ((commonData m d).base.model ix.1).robotMenu ix.2, p (ix :: up) a = 1 := by
  have he := (hp (ix :: up) hs hm).2.2
  rwa [Finset.sum_map_toList] at he

/-- With `ζ = p₀ = 1`, a waypoint term is exactly the source-dependent aim mass. -/
theorem wayTerm_eq_aimMass (hζ : m.ζ = 1) (hp₀ : m.p₀ = 1)
    {p : Sit Unit Room → Bool → ℝ} (hp : (commonData m d).LawsIn places p)
    {x : EndlessChain.Place} {up : Sit Unit Room}
    (hs : (⟨(), x⟩ : Σ i, Room i) :: up ∈ places)
    (hm : (commonData m d).Moves ((⟨(), x⟩ : Σ i, Room i) :: up))
    (y : Option Unit × EndlessChain.Place) :
    (commonData m d).wayTerm p () (⟨(), x⟩ : Σ i, Room i) up y = aimMass x := by
  have hsum : ∑ a ∈ ((commonData m d).base.model (⟨(), x⟩ : Σ i, Room i).1).robotMenu x,
      p ((⟨(), x⟩ : Σ i, Room i) :: up) a = 1 :=
    law_sum hp hs hm
  have hweight : ((commonData m d).base.model ()).wayW () y / m.p₀ = 1 := by
    rcases y with ⟨oa, z⟩
    cases oa <;>
      simp [commonData, chainData, oneModel, varyingModel, WayModel.wayW, hp₀]
  have hq : ∑ a ∈ ((commonData m d).base.model (⟨(), x⟩ : Σ i, Room i).1).robotMenu x,
      p ((⟨(), x⟩ : Σ i, Room i) :: up) a *
        Meas.expect ((commonData m d).aimOf () () x y a) (expFactor m.ωH) = aimMass x := by
    calc
      _ = ∑ a ∈ ((commonData m d).base.model (⟨(), x⟩ : Σ i, Room i).1).robotMenu x,
          p ((⟨(), x⟩ : Σ i, Room i) :: up) a * aimMass x := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [show Meas.expect ((commonData m d).aimOf () () x y a) (expFactor m.ωH) =
          aimMass x from expect_aim x y a]
      _ = aimMass x := by rw [← Finset.sum_mul, hsum, one_mul]
  unfold wayTerm
  change termReal m.ζ (((commonData m d).base.model ()).wayW () y / m.p₀)
    (∑ a ∈ ((commonData m d).base.model (⟨(), x⟩ : Σ i, Room i).1).robotMenu x,
      p ((⟨(), x⟩ : Σ i, Room i) :: up) a *
        Meas.expect ((commonData m d).aimOf () () x y a) (expFactor m.ωH)) = aimMass x
  rw [hweight, hq, hζ]
  simp [termReal]

/-- The canonical counts solve the count recursion for every lawful policy. -/
theorem countsOn_canonical (hζ : m.ζ = 1) (hp₀ : m.p₀ = 1)
    (p : Sit Unit Room → Bool → ℝ) (hp : (commonData m d).LawsIn places p) :
    (commonData m d).CountsOn places p (fun _ s => goalCount s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g s hs
    rcases eq_or hs with rfl | rfl | rfl <;>
      norm_num [goalCount, upHome, downHome, away]
  · intro g s hs μ hμ
    exact absurd ((no_hand hs).symm.trans hμ) (by simp)
  · intro g s hs hn he
    obtain rfl := eq_away hs he
    rfl
  · intro g ix up hs hm
    cases g
    rcases eq_moves hs hm with h | h
    · cases h
      have hway := wayTerm_eq_aimMass (m := m) (d := d) hζ hp₀ hp
        (x := EndlessChain.Place.upper) (up := []) upHome_mem moves_up
        (none, EndlessChain.Place.edge)
      simp_all [commonData, chainData, oneModel, varyingModel, goalCount, aimMass]
      norm_num
    · cases h
      have hway := wayTerm_eq_aimMass (m := m) (d := d) hζ hp₀ hp
        (x := EndlessChain.Place.lower) (up := []) downHome_mem moves_down
        (none, EndlessChain.Place.edge)
      simp_all [commonData, chainData, oneModel, varyingModel, goalCount, aimMass]

/-- Every count solution agrees with the canonical counts. -/
theorem counts_eq_goalCount (hζ : m.ζ = 1) (hp₀ : m.p₀ = 1)
    (hS : (commonData m d).Sound) {p : Sit Unit Room → Bool → ℝ}
    (hp : (commonData m d).LawsIn places p) {V : Unit → Sit Unit Room → ℝ}
    (hV : (commonData m d).CountsOn places p V) {s : Sit Unit Room} (hs : s ∈ places) :
    V () s = goalCount s :=
  CountsOn.unique handLaw hS staysIn hp hV (countsOn_canonical hζ hp₀ p hp) () s hs

/-- The canonical upstream count forces the upstream power. -/
theorem powerOf_goalCount_up (hξ : m.ξ ≠ 0) :
    (commonData m d).powerOf (fun _ s => goalCount s) upHome = upperPower m := by
  rw [powerOf_eq hξ]
  simp [goalCount, upHome, upperPower]

/-- The canonical downstream count has zero power. -/
theorem powerOf_goalCount_down (hξ : m.ξ ≠ 0) :
    (commonData m d).powerOf (fun _ s => goalCount s) downHome = 0 := by
  rw [powerOf_eq hξ]
  simp [goalCount, downHome]

/-- The upstream power multiplier is positive. -/
theorem upperFactor_pos (m : MetricPar) : 0 < upperFactor m := by
  exact Real.rpow_pos_of_pos two_pos _

/-- A positive-duration stay has positive discounted weight. -/
theorem stayExp_pos_of_pos {ω t : ℝ} (hω : 0 < ω) (ht : 0 < t) : 0 < stayExp ω t := by
  have hdisc : expFactor ω t < 1 := (disc_le hω ht.le).2 ht
  exact div_pos (sub_pos.2 hdisc) hω

/-- An upstream action with the canonical counts and the explicit common value. -/
theorem lowAfter_up_common (hξ : m.ξ ≠ 0) (a : Bool) :
    (commonData m d).lowAfter (fun _ s => goalCount s) (commonValue m d)
      (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i) [] a =
    upperFactor m * stayExp m.ωr (d EndlessChain.Place.upper a) +
      expFactor m.ωr (d EndlessChain.Place.upper a) * (1 / m.ωr) := by
  rw [lowAfter_up, powerOf_goalCount_up hξ]
  rfl

/-- A downstream action with the canonical counts and the explicit common value. -/
theorem lowAfter_down_common (hξ : m.ξ ≠ 0) (a : Bool) :
    (commonData m d).lowAfter (fun _ s => goalCount s) (commonValue m d)
      (⟨(), EndlessChain.Place.lower⟩ : Σ i, Room i) [] a =
    stayExp m.ωr (d EndlessChain.Place.lower a) +
      expFactor m.ωr (d EndlessChain.Place.lower a) * (1 / m.ωr) := by
  rw [lowAfter_down, powerOf_goalCount_down hξ]
  simp [landing, commonValue]

/-- At zero power and edge baseline `1 / ωr`, every downstream action has the same contribution. -/
theorem lowAfter_down_common_eq (hξ : m.ξ ≠ 0) (a : Bool) :
    (commonData m d).lowAfter (fun _ s => goalCount s) (commonValue m d)
      (⟨(), EndlessChain.Place.lower⟩ : Σ i, Room i) [] a = 1 / m.ωr := by
  rw [lowAfter_down_common hξ]
  unfold stayExp
  ring

/-- Equal upstream durations make both upstream contributions equal to the explicit upstream value. -/
theorem lowAfter_up_common_eq (hξ : m.ξ ≠ 0)
    (hupper : d EndlessChain.Place.upper false = d EndlessChain.Place.upper true) (a : Bool) :
    (commonData m d).lowAfter (fun _ s => goalCount s) (commonValue m d)
      (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i) [] a = commonValue m d upHome := by
  have ha : d EndlessChain.Place.upper a = d EndlessChain.Place.upper true := by
    cases a
    · exact hupper
    · rfl
  rw [lowAfter_up_common hξ, ha]
  rfl

/-- The explicit common value solves the long-term recursion for the canonical counts and every
lawful policy. -/
theorem lowsOn_canonical (hξ : m.ξ ≠ 0) (hr : 0 < m.ωr)
    (hd : ∀ x a, 0 < d x a)
    (hupper : d EndlessChain.Place.upper false = d EndlessChain.Place.upper true)
    (p : Sit Unit Room → Bool → ℝ) (hp : (commonData m d).LawsIn places p) :
    (commonData m d).LowsOn places p (fun _ s => goalCount s) (commonValue m d) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rcases eq_or hs with rfl | rfl | rfl
    · change 0 < upperFactor m * stayExp m.ωr (d EndlessChain.Place.upper true) +
        expFactor m.ωr (d EndlessChain.Place.upper true) * (1 / m.ωr)
      exact add_pos
        (mul_pos (upperFactor_pos m) (stayExp_pos_of_pos hr (hd _ _)))
        (mul_pos (Real.exp_pos _) (div_pos zero_lt_one hr))
    · exact div_pos zero_lt_one hr
    · exact div_pos zero_lt_one hr
  · intro s hs μ hμ
    exact absurd ((no_hand hs).symm.trans hμ) (by simp)
  · intro s hs hn he
    obtain rfl := eq_away hs he
    rfl
  · intro ix up hs hm
    rcases eq_moves hs hm with h | h
    · cases h
      have hlow (a : Bool) :
          (commonData m d).lowAfter (fun _ s => goalCount s) (commonValue m d)
            (⟨(), EndlessChain.Place.upper⟩ : Σ i, Room i) [] a = commonValue m d upHome :=
        lowAfter_up_common_eq hξ hupper a
      rw [Finset.sum_congr rfl fun a _ =>
        congrArg (fun z => p [⟨(), EndlessChain.Place.upper⟩] a * z) (hlow a)]
      rw [← Finset.sum_mul, law_sum hp hs hm, one_mul]
      rfl
    · cases h
      have hlow (a : Bool) :
          (commonData m d).lowAfter (fun _ s => goalCount s) (commonValue m d)
            (⟨(), EndlessChain.Place.lower⟩ : Σ i, Room i) [] a = 1 / m.ωr :=
        lowAfter_down_common_eq hξ a
      rw [Finset.sum_congr rfl fun a _ =>
        congrArg (fun z => p [⟨(), EndlessChain.Place.lower⟩] a * z) (hlow a)]
      rw [← Finset.sum_mul, law_sum hp hs hm, one_mul]
      rfl

/-- The common-value chain is sound under the hypotheses of the main theorem. -/
theorem sound_common (hζ : m.ζ = 1) (hp₀ : m.p₀ = 1) (hr : 0 < m.ωr)
    (hd : ∀ x a, 0 < d x a) : (commonData m d).Sound := by
  apply sound (by rw [hp₀]; norm_num) (by rw [hζ]; norm_num) hr
    (fun x a => (hd x a).le) (div_pos zero_lt_one hr)

/-- `commonValue` is a common `W₀` for every lawful policy and every count solution. -/
theorem common_lowsOn (hζ : m.ζ = 1) (hp₀ : m.p₀ = 1) (hξ : m.ξ ≠ 0)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (hupper : d EndlessChain.Place.upper false = d EndlessChain.Place.upper true)
    (hS : (commonData m d).Sound) {q : Sit Unit Room → Bool → ℝ}
    {U : Unit → Sit Unit Room → ℝ} (hq : (commonData m d).LawsIn places q)
    (hU : (commonData m d).CountsOn places q U) :
    (commonData m d).LowsOn places q U (commonValue m d) := by
  refine LowsOn.of_counts (V := fun _ s => goalCount s) (V' := U) ?_
    (lowsOn_canonical hξ hr hd hupper q hq)
  intro k s hs
  cases k
  exact (counts_eq_goalCount hζ hp₀ hS hq hU hs).symm

/-- The model is genuinely varying-power: its canonical upstream and downstream powers differ. -/
theorem canonical_power_varying (hξ : m.ξ ≠ 0) (hζ : m.ζ = 1) :
    (commonData m d).powerOf (fun _ s => goalCount s) upHome = 1 ∧
      (commonData m d).powerOf (fun _ s => goalCount s) downHome = 0 := by
  constructor
  · rw [powerOf_goalCount_up hξ]
    simp [upperPower, hζ]
  · exact powerOf_goalCount_down hξ

/-- All steady long-term values agree, without any assumption comparing `β` and `η`. -/
theorem steady_values_unique (hζ : m.ζ = 1) (hp₀ : m.p₀ = 1) (hξ : m.ξ ≠ 0)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (hupper : d EndlessChain.Place.upper false = d EndlessChain.Place.upper true)
    {p p' : Sit Unit Room → Bool → ℝ} {V V' : Unit → Sit Unit Room → ℝ}
    {W W' : Sit Unit Room → ℝ}
    (h : (commonData m d).Steady places p V W)
    (h' : (commonData m d).Steady places p' V' W') :
    ∀ s ∈ places, W s = W' s := by
  have hS : (commonData m d).Sound := sound_common hζ hp₀ hr hd
  have hF : (commonData m d).StaysIn places := staysIn
  have hT : (commonData m d).TimeRuns places := timeRuns hd
  have hm : ∀ s ∈ places, (commonData m d).Moves s →
      ((commonData m d).base.menuAt s).Nonempty := fun _ hs hs' => menu hs hs'
  have hCommon : ∀ (q : Sit Unit Room → Bool → ℝ) (U : Unit → Sit Unit Room → ℝ),
      (commonData m d).LawsIn places q → (commonData m d).CountsOn places q U →
      (commonData m d).LowsOn places q U (commonValue m d) := by
    intro q U hq hU
    exact common_lowsOn hζ hp₀ hξ hr hd hupper hS hq hU
  exact CommonValueUnique.steady_values_unique handLaw hS hF hT hm hCommon h h'

/-- **Exactly one steady policy in a nonconstant-power chain.**  The upper durations agree, but
the lower durations may be arbitrary positive numbers, so `SameTime` and `β ≤ η` are not needed. -/
theorem steady_exactly_one (hζ : m.ζ = 1) (hp₀ : m.p₀ = 1) (hξ : m.ξ ≠ 0)
    (hr : 0 < m.ωr) (hd : ∀ x a, 0 < d x a)
    (hupper : d EndlessChain.Place.upper false = d EndlessChain.Place.upper true) :
    ∃ p V W, (commonData m d).LawsIn places p ∧
      (commonData m d).Steady places p V W ∧
      ∀ p' V' W', (commonData m d).Steady places p' V' W' →
        ∀ s ∈ places, (commonData m d).Moves s → ∀ a, p' s a = p s a := by
  have hS : (commonData m d).Sound := sound_common hζ hp₀ hr hd
  have hF : (commonData m d).StaysIn places := staysIn
  have hT : (commonData m d).TimeRuns places := timeRuns hd
  have hm : ∀ s ∈ places, (commonData m d).Moves s →
      ((commonData m d).base.menuAt s).Nonempty := fun _ hs hs' => menu hs hs'
  have hV : ∀ q, (commonData m d).LawsIn places q →
      ∃ U, (commonData m d).CountsOn places q U :=
    fun q hq => ⟨fun _ s => goalCount s, countsOn_canonical hζ hp₀ q hq⟩
  have hCommon : ∀ (q : Sit Unit Room → Bool → ℝ) (U : Unit → Sit Unit Room → ℝ),
      (commonData m d).LawsIn places q → (commonData m d).CountsOn places q U →
      (commonData m d).LowsOn places q U (commonValue m d) := by
    intro q U hq hU
    exact common_lowsOn hζ hp₀ hξ hr hd hupper hS hq hU
  exact CommonValueUnique.steady_exactly_one handLaw hS hF hT hm hV hCommon

/-- The lower action durations may differ, so the uniqueness theorem also applies off `SameTime`. -/
theorem not_sameTime_common
    (hdiff : d EndlessChain.Place.lower true ≠ d EndlessChain.Place.lower false) :
    ¬(commonData m d).SameTime places :=
  not_sameTime hdiff

end SafeAgents.OpenHier.VaryingPowerCommon
