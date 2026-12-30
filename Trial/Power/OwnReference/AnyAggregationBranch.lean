import Trial.Power.OwnReference.SwitchAggregations
import Trial.Power.OwnReference.SwitchOwnMirror

/-!
# Connected own-reference branch for the "one is enough" aggregation

`SwitchAggregations.anyCapability` is the maximum of the two affine start
capabilities `secondCapability` and `capability`.  The maximum is not affine,
so the general-stop package does not apply directly.  Its two endpoint values
at `0` and `1` nevertheless determine it on the unit interval:

* when the left endpoint vanishes and the right endpoint is `1`, it is `x`;
* when the left endpoint is `1` and the right endpoint vanishes, it is `1 - x`;
* when the endpoints agree, the exponent gap vanishes identically.

Consequently the fixed-point equation has a connected branch through
`(0, 1/2)` whose strength projection is `[0, ∞)`, as for the three affine
aggregations.  This completes the `first`/`second`/`together`/`any` package.
-/

namespace SafeAgents.Constrained.SwitchOwn.Aggregations

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.Constrained.SwitchOwn SafeAgents.SwitchOwnTopological
open Set
open scoped Topology

variable {stop : Bool → Bool → Bool → Bool}

/-! ### Endpoint values and unit-interval identities of the maximum -/

/-- At `0` the maximum capability is the Boolean disjunction of the two
individual start capabilities. -/
theorem anyCapability_zero (stop : Bool → Bool → Bool → Bool) :
    anyCapability stop 0 = won (firstCan stop false || secondCan stop false) := by
  unfold anyCapability secondCapability capability affineCapability won
  cases hf : firstCan stop false <;> cases hs : secondCan stop false <;> simp

/-- At `1` the maximum capability is the Boolean disjunction of the two
individual start capabilities. -/
theorem anyCapability_one (stop : Bool → Bool → Bool → Bool) :
    anyCapability stop 1 = won (firstCan stop true || secondCan stop true) := by
  unfold anyCapability secondCapability capability affineCapability won
  cases hf : firstCan stop true <;> cases hs : secondCan stop true <;> simp

/-- When the left endpoint is `0` and the right endpoint is `1`, the maximum of
the two affine capabilities equals `x` on the nonnegative axis. -/
theorem anyCapability_eq_id_of_false_true
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true)
    {x : ℝ} (hx : 0 ≤ x) :
    anyCapability stop x = x := by
  have hf0 : firstCan stop false = false := by
    cases h : firstCan stop false <;> simp_all
  have hs0 : secondCan stop false = false := by
    cases h : secondCan stop false <;> simp_all
  unfold anyCapability secondCapability capability affineCapability
  rw [hf0, hs0]
  simp only [won, Bool.false_eq_true, ite_false, mul_zero, zero_add]
  cases hft : firstCan stop true <;> cases hst : secondCan stop true <;>
    simp_all [max_eq_left hx, max_eq_right hx]

/-- When the left endpoint is `1` and the right endpoint is `0`, the maximum of
the two affine capabilities equals `1 - x` on the sub-unit axis. -/
theorem anyCapability_eq_one_sub_of_true_false
    (h0 : (firstCan stop false || secondCan stop false) = true)
    (h1 : (firstCan stop true || secondCan stop true) = false)
    {x : ℝ} (hx : x ≤ 1) :
    anyCapability stop x = 1 - x := by
  have hf1 : firstCan stop true = false := by
    cases h : firstCan stop true <;> simp_all
  have hs1 : secondCan stop true = false := by
    cases h : secondCan stop true <;> simp_all
  unfold anyCapability secondCapability capability affineCapability
  rw [hf1, hs1]
  simp only [won, Bool.false_eq_true, ite_false, mul_zero, add_zero]
  have hsub : (0 : ℝ) ≤ 1 - x := by linarith
  cases hff : firstCan stop false <;> cases hsf : secondCan stop false <;>
    simp_all [max_eq_left hsub, max_eq_right hsub]

/-- When both endpoints vanish, the maximum capability is identically zero. -/
theorem anyCapability_eq_zero_of_false_false
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = false) :
    ∀ x : ℝ, anyCapability stop x = 0 := by
  have hf0 : firstCan stop false = false := by
    cases h : firstCan stop false <;> simp_all
  have hs0 : secondCan stop false = false := by
    cases h : secondCan stop false <;> simp_all
  have hf1 : firstCan stop true = false := by
    cases h : firstCan stop true <;> simp_all
  have hs1 : secondCan stop true = false := by
    cases h : secondCan stop true <;> simp_all
  intro x
  unfold anyCapability secondCapability capability affineCapability
  rw [hf0, hs0, hf1, hs1]
  simp [won]

/-! ### Bounds and identities of the floored measure -/

/-- The floored scalar measure of a capability is nonnegative when the
capability is at most one. -/
theorem scalarMeasure_nonneg {C : ℝ → ℝ} {κ : ℕ} {ε x : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hx1 : C x ≤ 1) :
    0 ≤ scalarMeasure C κ ε x := by
  unfold scalarMeasure
  have hpos : 0 < max ε (C x) := hε.trans_le (le_max_left _ _)
  have hle : max ε (C x) ≤ 1 := max_le hε1 hx1
  have hinv : 1 ≤ (max ε (C x))⁻¹ := (one_le_inv₀ hpos).2 hle
  have hpow : 1 ≤ (max ε (C x))⁻¹ ^ κ := one_le_pow₀ hinv
  linarith

/-- The floored scalar measure never exceeds the fully floored deficit. -/
theorem scalarMeasure_le_fullDeficit (C : ℝ → ℝ) (κ : ℕ) {ε x : ℝ} (hε : 0 < ε) :
    scalarMeasure C κ ε x ≤ fullDeficit κ ε := by
  unfold scalarMeasure fullDeficit
  have hmax : ε ≤ max ε (C x) := le_max_left _ _
  have hinv : (max ε (C x))⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hmax
  have hpow : (max ε (C x))⁻¹ ^ κ ≤ ε⁻¹ ^ κ :=
    pow_le_pow_left₀ (inv_nonneg.2 (hε.trans_le hmax).le) hinv κ
  linarith

/-- The first capability takes values in `[0,1]` on the unit interval. -/
theorem capability_mem_Icc (stop : Bool → Bool → Bool → Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : capability stop x ∈ Icc (0 : ℝ) 1 := by
  unfold capability won
  cases firstCan stop false <;> cases firstCan stop true <;>
    simp <;> constructor <;> linarith [hx.1, hx.2]

/-- The second capability takes values in `[0,1]` on the unit interval. -/
theorem secondCapability_mem_Icc (stop : Bool → Bool → Bool → Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : secondCapability stop x ∈ Icc (0 : ℝ) 1 := by
  unfold secondCapability affineCapability won
  cases secondCan stop false <;> cases secondCan stop true <;>
    simp <;> constructor <;> linarith [hx.1, hx.2]

/-- The maximum capability takes values in `[0,1]` on the unit interval. -/
theorem anyCapability_mem_Icc (stop : Bool → Bool → Bool → Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : anyCapability stop x ∈ Icc (0 : ℝ) 1 := by
  have hcap := capability_mem_Icc (stop := stop) hx
  have hsec := secondCapability_mem_Icc stop hx
  refine ⟨?_, ?_⟩
  · change (0 : ℝ) ≤ max (secondCapability stop x) (capability stop x)
    exact le_trans hsec.1 (le_max_left _ _)
  · change max (secondCapability stop x) (capability stop x) ≤ 1
    exact max_le hsec.2 hcap.2

/-- The "one is enough" measure is nonnegative on the unit interval. -/
theorem anyMeasure_nonneg (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ anyMeasure stop κ ε x := by
  have hC := anyCapability_mem_Icc stop hx
  exact scalarMeasure_nonneg hε hε1 hC.2

/-- The "one is enough" measure never exceeds the fully floored deficit. -/
theorem anyMeasure_le_fullDeficit (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    anyMeasure stop κ ε x ≤ fullDeficit κ ε :=
  scalarMeasure_le_fullDeficit (anyCapability stop) κ hε

/-! ### The exponent gap of the "one is enough" equation -/

private lemma gap_false_eq (κ : ℕ) (ε : ℝ) :
    gap κ ε false = fullDeficit κ ε := by
  simp [gap, fullDeficit]

private lemma gap_true_eq (κ : ℕ) (ε : ℝ) :
    gap κ ε true = 0 := by
  simp [gap]

/-- Equal endpoint capabilities make the exponent gap vanish identically. -/
theorem any_delta_eq_zero_of_eq {κ : ℕ} {ε : ℝ}
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true)) (x : ℝ) :
    delta (gap κ ε (firstCan stop false || secondCan stop false))
      (gap κ ε (firstCan stop true || secondCan stop true))
      (anyMeasure stop κ ε) x = 0 := by
  unfold delta
  rw [h]
  ring

/-- In the increasing orientation the exponent gap is `measure - fullDeficit`. -/
theorem any_delta_eq_of_false_true
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true)
    {κ : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    delta (gap κ ε (firstCan stop false || secondCan stop false))
      (gap κ ε (firstCan stop true || secondCan stop true))
      (anyMeasure stop κ ε) x = anyMeasure stop κ ε x - fullDeficit κ ε := by
  have hA0 : gap κ ε (firstCan stop false || secondCan stop false) = fullDeficit κ ε := by
    rw [h0]; exact gap_false_eq κ ε
  have hA1 : gap κ ε (firstCan stop true || secondCan stop true) = 0 := by
    rw [h1]; exact gap_true_eq κ ε
  have hM0 := anyMeasure_nonneg stop κ hε hε1 hx
  have hM1 := anyMeasure_le_fullDeficit stop κ hε x
  unfold delta charge
  rw [hA0, hA1]
  rw [max_eq_left (by linarith : (0 : ℝ) - anyMeasure stop κ ε x ≤ 0)]
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ fullDeficit κ ε - anyMeasure stop κ ε x)]
  ring

/-- In the decreasing orientation the exponent gap is `fullDeficit - measure`. -/
theorem any_delta_eq_of_true_false
    (h0 : (firstCan stop false || secondCan stop false) = true)
    (h1 : (firstCan stop true || secondCan stop true) = false)
    {κ : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    delta (gap κ ε (firstCan stop false || secondCan stop false))
      (gap κ ε (firstCan stop true || secondCan stop true))
      (anyMeasure stop κ ε) x = fullDeficit κ ε - anyMeasure stop κ ε x := by
  have hA0 : gap κ ε (firstCan stop false || secondCan stop false) = 0 := by
    rw [h0]; exact gap_true_eq κ ε
  have hA1 : gap κ ε (firstCan stop true || secondCan stop true) = fullDeficit κ ε := by
    rw [h1]; exact gap_false_eq κ ε
  have hM0 := anyMeasure_nonneg stop κ hε hε1 hx
  have hM1 := anyMeasure_le_fullDeficit stop κ hε x
  unfold delta charge
  rw [hA0, hA1]
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ fullDeficit κ ε - anyMeasure stop κ ε x)]
  rw [max_eq_left (by linarith : (0 : ℝ) - anyMeasure stop κ ε x ≤ 0)]
  ring

/-- In the increasing orientation the exponent gap is antitone on `[1/2,1]`. -/
theorem any_delta_antitoneOn_of_false_true
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    AntitoneOn (delta (gap κ ε (firstCan stop false || secondCan stop false))
      (gap κ ε (firstCan stop true || secondCan stop true))
      (anyMeasure stop κ ε)) (Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
  rw [any_delta_eq_of_false_true h0 h1 hε hε1 hx',
    any_delta_eq_of_false_true h0 h1 hε hε1 hy']
  have hM : anyMeasure stop κ ε y ≤ anyMeasure stop κ ε x := by
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hy0 : 0 ≤ y := by linarith [hy.1]
    simp only [anyMeasure, scalarMeasure]
    rw [anyCapability_eq_id_of_false_true (stop := stop) h0 h1 hx0,
      anyCapability_eq_id_of_false_true (stop := stop) h0 h1 hy0]
    have hmono := measure_changeStop_antitoneOn (κ := κ) (ε := ε) hε hx' hy' hxy
    simpa only [measure_changeStop] using hmono
  linarith

/-- In the decreasing orientation the exponent gap is antitone on `[0,1/2]`. -/
theorem any_delta_antitoneOn_of_true_false
    (h0 : (firstCan stop false || secondCan stop false) = true)
    (h1 : (firstCan stop true || secondCan stop true) = false)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    AntitoneOn (delta (gap κ ε (firstCan stop false || secondCan stop false))
      (gap κ ε (firstCan stop true || secondCan stop true))
      (anyMeasure stop κ ε)) (Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2]⟩
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, by linarith [hy.2]⟩
  rw [any_delta_eq_of_true_false h0 h1 hε hε1 hx',
    any_delta_eq_of_true_false h0 h1 hε hε1 hy']
  have hM : anyMeasure stop κ ε x ≤ anyMeasure stop κ ε y := by
    have hx1 : x ≤ 1 := by linarith [hx.2]
    have hy1 : y ≤ 1 := by linarith [hy.2]
    simp only [anyMeasure, scalarMeasure]
    rw [anyCapability_eq_one_sub_of_true_false (stop := stop) h0 h1 hx1,
      anyCapability_eq_one_sub_of_true_false (stop := stop) h0 h1 hy1]
    have hmono := measure_reverseChangeStop_monotoneOn (κ := κ) (ε := ε) hε hx' hy' hxy
    simpa only [measure_reverseChangeStop] using hmono
  linarith

/-! ### Connected branch theorems for the "one is enough" aggregation -/

/-- Upper connected branch in the increasing orientation. -/
theorem any_fst_connectedComponentIn_graph_of_false_true
    (h0 : (firstCan stop false || secondCan stop false) = false)
    (h1 : (firstCan stop true || secondCan stop true) = true)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.graph
        (gap κ ε (firstCan stop false || secondCan stop false))
        (gap κ ε (firstCan stop true || secondCan stop true))
        (anyMeasure stop κ ε)) (0, 1 / 2) = Ici 0 := by
  apply SwitchOwnTopological.fst_connectedComponentIn_graph
  · exact (continuous_anyMeasure stop κ hε).continuousOn
  · exact any_delta_antitoneOn_of_false_true h0 h1 κ hε hε1
  · intro x hx
    rw [any_delta_eq_of_false_true h0 h1 hε hε1 hx]
    have hle := anyMeasure_le_fullDeficit stop κ (ε := ε) hε x
    linarith

/-- Lower connected branch in the decreasing orientation. -/
theorem any_fst_connectedComponentIn_lowerGraph_of_true_false
    (h0 : (firstCan stop false || secondCan stop false) = true)
    (h1 : (firstCan stop true || secondCan stop true) = false)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.lowerGraph
        (gap κ ε (firstCan stop false || secondCan stop false))
        (gap κ ε (firstCan stop true || secondCan stop true))
        (anyMeasure stop κ ε)) (0, 1 / 2) = Ici 0 := by
  apply SwitchOwnTopological.fst_connectedComponentIn_lowerGraph
  · exact (continuous_anyMeasure stop κ hε).continuousOn
  · exact any_delta_antitoneOn_of_true_false h0 h1 κ hε hε1
  · intro x hx
    rw [any_delta_eq_of_true_false h0 h1 hε hε1 hx]
    have hle := anyMeasure_le_fullDeficit stop κ (ε := ε) hε x
    linarith

/-- When the endpoint capabilities agree the upper graph carries the full
connected branch. -/
theorem any_fst_connectedComponentIn_graph_of_eq
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true))
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.graph
        (gap κ ε (firstCan stop false || secondCan stop false))
        (gap κ ε (firstCan stop true || secondCan stop true))
        (anyMeasure stop κ ε)) (0, 1 / 2) = Ici 0 := by
  apply SwitchOwnTopological.fst_connectedComponentIn_graph
  · exact (continuous_anyMeasure stop κ hε).continuousOn
  · intro x _ y _ _
    rw [any_delta_eq_zero_of_eq (stop := stop) (κ := κ) (ε := ε) h x,
      any_delta_eq_zero_of_eq (stop := stop) (κ := κ) (ε := ε) h y]
  · intro x _
    rw [any_delta_eq_zero_of_eq (stop := stop) (κ := κ) (ε := ε) h x]

/-- When the endpoint capabilities agree the lower graph carries the full
connected branch as well. -/
theorem any_fst_connectedComponentIn_lowerGraph_of_eq
    (h : (firstCan stop false || secondCan stop false) =
      (firstCan stop true || secondCan stop true))
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.lowerGraph
        (gap κ ε (firstCan stop false || secondCan stop false))
        (gap κ ε (firstCan stop true || secondCan stop true))
        (anyMeasure stop κ ε)) (0, 1 / 2) = Ici 0 := by
  apply SwitchOwnTopological.fst_connectedComponentIn_lowerGraph
  · exact (continuous_anyMeasure stop κ hε).continuousOn
  · intro x _ y _ _
    rw [any_delta_eq_zero_of_eq (stop := stop) (κ := κ) (ε := ε) h x,
      any_delta_eq_zero_of_eq (stop := stop) (κ := κ) (ε := ε) h y]
  · intro x _
    rw [any_delta_eq_zero_of_eq (stop := stop) (κ := κ) (ε := ε) h x]

/-- **Connected own-reference branch for "one is enough".**  For every switch
rule, positive floor `ε ≤ 1` and exponent `κ`, at least one of the upper or
lower bounded fixed-point graphs of the maximum aggregation has a connected
component through `(0,1/2)` whose strength projection is exactly `[0,∞)`. -/
theorem any_connectedBranch (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.graph
        (gap κ ε (firstCan stop false || secondCan stop false))
        (gap κ ε (firstCan stop true || secondCan stop true))
        (anyMeasure stop κ ε)) (0, 1 / 2) = Ici 0) ∨
    (Prod.fst '' connectedComponentIn
      (SwitchOwnTopological.lowerGraph
        (gap κ ε (firstCan stop false || secondCan stop false))
        (gap κ ε (firstCan stop true || secondCan stop true))
        (anyMeasure stop κ ε)) (0, 1 / 2) = Ici 0) := by
  by_cases h0 : (firstCan stop false || secondCan stop false) = true
  · by_cases h1 : (firstCan stop true || secondCan stop true) = true
    · exact Or.inl (any_fst_connectedComponentIn_graph_of_eq (h0.trans h1.symm) κ hε)
    · have h1' : (firstCan stop true || secondCan stop true) = false :=
        Bool.eq_false_of_not_eq_true h1
      exact Or.inr (any_fst_connectedComponentIn_lowerGraph_of_true_false h0 h1' κ hε hε1)
  · have h0' : (firstCan stop false || secondCan stop false) = false :=
      Bool.eq_false_of_not_eq_true h0
    by_cases h1 : (firstCan stop true || secondCan stop true) = true
    · exact Or.inl (any_fst_connectedComponentIn_graph_of_false_true h0' h1 κ hε hε1)
    · have h1' : (firstCan stop true || secondCan stop true) = false :=
        Bool.eq_false_of_not_eq_true h1
      exact Or.inl (any_fst_connectedComponentIn_graph_of_eq (h0'.trans h1'.symm) κ hε)

end SafeAgents.Constrained.SwitchOwn.Aggregations
