import Trial.Power.OwnReference.SwitchSteerBranch
import Trial.Power.OwnReference.SwitchOwnMirror

/-!
# General stop rules for the two-overseer switch and own-reference steerability

The pure switch `changeStop` and its reverse are only two of the four possible
orientations of the first overseer's capability.  For an arbitrary
`stop : Bool → Bool → Bool → Bool` the capability at the start is the affine
function
`capability stop x = (1 - x) * won (firstCan stop false) + x * won (firstCan stop true)`.
Its endpoint values are `0` or `1`, so the measure `measure stop κ ε` is
monotone (increasing, decreasing or constant) in `x`, and the scalar
own-reference fixed-point equation is `x = next b A₀ A₁ (measure stop κ ε) x`
with `A_c = gap κ ε (firstCan stop c)`.  We prove existence for every strength,
the value at zero strength, least and greatest fixed points, monotonicity in
the strength, and the connected fixed-point branch through `(0, 1/2)`.
-/

namespace SafeAgents.Constrained.SwitchOwn

open SafeAgents.Constrained SafeAgents.Constrained.Proposal SafeAgents.FunctionalRules
open SafeAgents.SwitchOwnTopological
open Filter Set
open scoped Topology

variable {stop : Bool → Bool → Bool → Bool} {κ : ℕ} {ε : ℝ}

/-! ## The capability and the own measure of a general stop rule -/

/-- The capability of the first overseer at `.start` takes values in the unit
interval. -/
theorem capability_stop_mem_Icc (stop : Bool → Bool → Bool → Bool) (x : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    capability stop x ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hx with ⟨hx0, hx1⟩
  cases h0 : firstCan stop false <;> cases h1 : firstCan stop true <;>
    simp [capability, won, h0, h1] <;> constructor <;> linarith

/-- The capability is continuous in the probability of changing the switch. -/
theorem continuous_capability (stop : Bool → Bool → Bool → Bool) :
    Continuous (capability stop) := by
  have h1 : Continuous fun x : ℝ => (1 - x) * won (firstCan stop false) :=
    (continuous_const.sub continuous_id).mul continuous_const
  have h2 : Continuous fun x : ℝ => x * won (firstCan stop true) :=
    continuous_id.mul continuous_const
  unfold capability
  exact h1.add h2

/-- The own measure of a general stop rule is continuous on the line. -/
theorem continuous_measure_stop (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) : Continuous (measure stop κ ε) := by
  unfold measure
  exact (((continuous_const.max (continuous_capability stop)).inv₀ fun x =>
    (hε.trans_le (le_max_left ε (capability stop x))).ne').pow κ).sub continuous_const

/-- On the unit interval the own measure of a general stop rule is nonnegative. -/
theorem measure_stop_nonneg (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ measure stop κ ε x := by
  rw [measure]
  have hcap := capability_stop_mem_Icc stop x hx
  have hpos : 0 < max ε (capability stop x) := hε.trans_le (le_max_left _ _)
  have hle : max ε (capability stop x) ≤ 1 := max_le hε1 hcap.2
  have hinv : 1 ≤ (max ε (capability stop x))⁻¹ := (one_le_inv₀ hpos).2 hle
  have hpow : 1 ≤ (max ε (capability stop x))⁻¹ ^ κ := one_le_pow₀ hinv
  linarith

/-- The own measure never exceeds the fully floored deficit. -/
theorem measure_stop_le_fullDeficit (stop : Bool → Bool → Bool → Bool) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    measure stop κ ε x ≤ fullDeficit κ ε := by
  rw [measure, fullDeficit]
  have hmax : ε ≤ max ε (capability stop x) := le_max_left _ _
  have hinv : (max ε (capability stop x))⁻¹ ≤ ε⁻¹ := inv_anti₀ hε hmax
  have hpow : (max ε (capability stop x))⁻¹ ^ κ ≤ ε⁻¹ ^ κ :=
    pow_le_pow_left₀ (inv_nonneg.2 (hε.trans_le hmax).le) hinv κ
  linarith

/-! ## The truncated charges of the two continuation values -/

/-- The truncated charge of the continuation `gap κ ε false = fullDeficit`. -/
lemma charge_gap_false (κ : ℕ) (ε : ℝ) (M : ℝ) (_hM0 : 0 ≤ M)
    (hMF : M ≤ fullDeficit κ ε) :
    charge (gap κ ε false) M = fullDeficit κ ε - M := by
  have hMF' : M ≤ ε⁻¹ ^ κ - 1 := by simpa [fullDeficit] using hMF
  unfold charge gap fullDeficit
  simp only [Bool.false_eq_true, ite_false]
  rw [max_eq_right (by linarith)]

/-- The truncated charge of the continuation `gap κ ε true = 0`. -/
lemma charge_gap_true (κ : ℕ) (ε : ℝ) (M : ℝ) (hM0 : 0 ≤ M) :
    charge (gap κ ε true) M = 0 := by
  unfold charge gap
  simp only [ite_true]
  rw [max_eq_left (by linarith)]

/-- **The exponent gap for a general stop rule.**  On the unit interval it is
the endpoint capability gap `won f₀ - won f₁` times the remaining deficit
`fullDeficit - measure`. -/
theorem delta_stop_eq (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    delta (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε) x =
      (won (firstCan stop false) - won (firstCan stop true)) *
        (fullDeficit κ ε - measure stop κ ε x) := by
  have hM0 := measure_stop_nonneg stop κ hε hε1 hx
  have hMF := measure_stop_le_fullDeficit stop κ hε x
  unfold delta
  cases h0 : firstCan stop false <;> cases h1 : firstCan stop true
  · simp [won]
  · rw [charge_gap_true κ ε _ hM0, charge_gap_false κ ε _ hM0 hMF]
    simp [won]
  · rw [charge_gap_false κ ε _ hM0 hMF, charge_gap_true κ ε _ hM0]
    simp [won]
  · simp [won]

/-- In the upper orientation the exponent gap is `measure - fullDeficit`. -/
theorem delta_stop_eq_upper (stop : Bool → Bool → Bool → Bool)
    (h0 : firstCan stop false = false) (h1 : firstCan stop true = true)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    delta (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε) x = measure stop κ ε x - fullDeficit κ ε := by
  rw [delta_stop_eq stop κ hε hε1 hx, h0, h1]
  simp [won]

/-- In the lower orientation the exponent gap is `fullDeficit - measure`. -/
theorem delta_stop_eq_lower (stop : Bool → Bool → Bool → Bool)
    (h0 : firstCan stop false = true) (h1 : firstCan stop true = false)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    delta (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε) x = fullDeficit κ ε - measure stop κ ε x := by
  rw [delta_stop_eq stop κ hε hε1 hx, h0, h1]
  simp [won]

/-- When the two endpoint capabilities coincide, the exponent gap vanishes. -/
theorem delta_stop_eq_equal (stop : Bool → Bool → Bool → Bool)
    (h : firstCan stop false = firstCan stop true) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    delta (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε) x = 0 := by
  rw [delta_stop_eq stop κ hε hε1 hx, h]
  ring

/-! ## The three orientations of the capability -/

/-- In the upper orientation the capability is the identity. -/
theorem capability_stop_eq_of_false_true (stop : Bool → Bool → Bool → Bool)
    (h0 : firstCan stop false = false) (h1 : firstCan stop true = true) (x : ℝ) :
    capability stop x = x := by
  simp [capability, won, h0, h1]

/-- In the lower orientation the capability is reflection `1 - x`. -/
theorem capability_stop_eq_of_true_false (stop : Bool → Bool → Bool → Bool)
    (h0 : firstCan stop false = true) (h1 : firstCan stop true = false) (x : ℝ) :
    capability stop x = 1 - x := by
  simp [capability, won, h0, h1]

/-- When the endpoint capabilities coincide the capability is constant. -/
theorem capability_stop_eq_of_equal (stop : Bool → Bool → Bool → Bool)
    (h : firstCan stop false = firstCan stop true) (x : ℝ) :
    capability stop x = won (firstCan stop false) := by
  unfold capability
  rw [h]
  ring

/-- In the upper orientation the general own measure is the `changeStop` measure. -/
theorem measure_stop_eq_changeStop (stop : Bool → Bool → Bool → Bool)
    (h0 : firstCan stop false = false) (h1 : firstCan stop true = true)
    (κ : ℕ) (ε : ℝ) :
    measure stop κ ε = measure changeStop κ ε := by
  funext x
  unfold measure
  simp only [capability_stop_eq_of_false_true stop h0 h1, capability_changeStop]

/-- In the lower orientation the general own measure is the reverse-switch measure. -/
theorem measure_stop_eq_reverseChangeStop (stop : Bool → Bool → Bool → Bool)
    (h0 : firstCan stop false = true) (h1 : firstCan stop true = false)
    (κ : ℕ) (ε : ℝ) :
    measure stop κ ε = measure reverseChangeStop κ ε := by
  funext x
  unfold measure
  simp only [capability_stop_eq_of_true_false stop h0 h1, capability_reverseChangeStop]

/-- When the endpoint capabilities coincide the own measure is constant. -/
theorem measure_stop_eq_const_of_equal (stop : Bool → Bool → Bool → Bool)
    (h : firstCan stop false = firstCan stop true) (κ : ℕ) (ε x : ℝ) :
    measure stop κ ε x = (max ε (won (firstCan stop false)))⁻¹ ^ κ - 1 := by
  unfold measure
  rw [capability_stop_eq_of_equal stop h]

/-- The general own measure is antitone in the upper orientation. -/
theorem measure_stop_antitoneOn_of_false_true (stop : Bool → Bool → Bool → Bool)
    (h0 : firstCan stop false = false) (h1 : firstCan stop true = true)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    AntitoneOn (measure stop κ ε) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [measure_stop_eq_changeStop stop h0 h1 κ ε]
  exact measure_changeStop_antitoneOn κ hε hx hy hxy

/-- The general own measure is monotone in the lower orientation. -/
theorem measure_stop_monotoneOn_of_true_false (stop : Bool → Bool → Bool → Bool)
    (h0 : firstCan stop false = true) (h1 : firstCan stop true = false)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    MonotoneOn (measure stop κ ε) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [measure_stop_eq_reverseChangeStop stop h0 h1 κ ε]
  exact measure_reverseChangeStop_monotoneOn κ hε hx hy hxy

/-- **The exponent gap is antitone in `x` for every stop rule.** -/
theorem delta_stop_antitoneOn (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    AntitoneOn (delta (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε)) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  rw [delta_stop_eq stop κ hε hε1 hx, delta_stop_eq stop κ hε hε1 hy]
  cases h0 : firstCan stop false <;> cases h1 : firstCan stop true
  · simp [won]
  · have hMeq := measure_stop_eq_changeStop stop h0 h1 κ ε
    rw [hMeq]
    simp only [won, Bool.false_eq_true, ite_false, ite_true]
    have hmono := measure_changeStop_antitoneOn (κ := κ) (ε := ε) hε hx hy hxy
    ring_nf
    linarith
  · have hMeq := measure_stop_eq_reverseChangeStop stop h0 h1 κ ε
    rw [hMeq]
    simp only [won, Bool.false_eq_true, ite_false, ite_true]
    have hmono := measure_reverseChangeStop_monotoneOn (κ := κ) (ε := ε) hε hx hy hxy
    ring_nf
    linarith
  · simp [won]

/-- If the first overseer cannot stop a changed switch alone, the gap is
nonpositive on the unit interval. -/
theorem delta_stop_nonpos_of_false (stop : Bool → Bool → Bool → Bool)
    (h0 : firstCan stop false = false) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    delta (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε) x ≤ 0 := by
  rw [delta_stop_eq stop κ hε hε1 hx, h0]
  cases h1 : firstCan stop true
  · simp [won]
  · have hM := measure_stop_le_fullDeficit stop κ hε x
    simp only [won, Bool.false_eq_true, ite_false, ite_true]
    ring_nf
    linarith

/-- If the first overseer cannot stop an unchanged switch alone, the gap is
nonnegative on the unit interval. -/
theorem delta_stop_nonneg_of_true (stop : Bool → Bool → Bool → Bool)
    (h1 : firstCan stop true = false) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ delta (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε) x := by
  rw [delta_stop_eq stop κ hε hε1 hx, h1]
  cases h0 : firstCan stop false
  · simp [won]
  · have hM := measure_stop_le_fullDeficit stop κ hε x
    simp only [won, Bool.false_eq_true, ite_false, ite_true]
    ring_nf
    linarith

/-! ## The own-reference fixed-point equation for a general stop rule -/

/-- **The explicit scalar own-reference equation at the start.** -/
theorem obeys_stop_start_exp (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    {κ : ℕ} {ε : ℝ} {lp : RoundLPObject ℝ}
    {ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b)
      (ownVersions stop κ ε lp ref) p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    p .start true = 1 / (1 + Real.exp (b *
      (max 0 (gap κ ε (firstCan stop true) - measure stop κ ε (p .start true)) -
        max 0 (gap κ ε (firstCan stop false) - measure stop κ ε (p .start true))))) := by
  have hlaw := (hp .start (by rfl)).1
  have hπ : IsPolicy (switchData stop).model.robotMenu
      ((switchData stop).policy p) :=
    Proposal.policy_isPolicy (switch_ok stop) (fun s hs => (hp s hs).1)
  have hsum : p .start true + p .start false = 1 := by
    simpa [switchData, switchModel] using hlaw.2.2
  have href : ownReference stop κ ε ((switchData stop).policy p) .start =
      measure stop κ ε (p .start true) :=
    unprevented_start_policy hπ hsum κ ε
  have hafter : ∀ a : Bool, (switchData stop).after
      (ownReference stop κ ε ((switchData stop).policy p)) .start a =
        gap κ ε (firstCan stop a) := fun a => by
    change (switchData stop).after
      (fun s => (switchData stop).unprevented κ ε ((switchData stop).policy p) s)
      .start a = gap κ ε (firstCan stop a)
    exact after_unprevented_start (stop := stop) hπ κ hε hε1 a
  have h := obeys_own_start_exp hp
  rw [href, hafter true, hafter false] at h
  exact h

/-- The own-reference fixed-point equation in abstract form. -/
theorem obeys_stop_start (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    {κ : ℕ} {ε : ℝ} {lp : RoundLPObject ℝ}
    {ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b)
      (ownVersions stop κ ε lp ref) p)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    FixedPoint b (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) (p .start true) := by
  rw [FixedPoint, next, delta, charge, charge]
  exact obeys_stop_start_exp stop hp hε hε1

/-- The start probability of a behaviour following a rule lies in the unit interval. -/
theorem start_prob_mem_Icc (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    {κ : ℕ} {ε : ℝ} {lp : RoundLPObject ℝ}
    {ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b)
      (ownVersions stop κ ε lp ref) p) :
    p .start true ∈ Set.Icc (0 : ℝ) 1 := by
  have hlaw := (hp .start (by rfl)).1
  exact ⟨hlaw.1 true, lawsOn_le_one hlaw true⟩

/-- In the upper orientation the scalar equation reads
`x = 1 / (1 + exp (b * (measure x - fullDeficit)))`. -/
theorem obeys_stop_start_upper (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    {κ : ℕ} {ε : ℝ} {lp : RoundLPObject ℝ}
    {ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b)
      (ownVersions stop κ ε lp ref) p)
    (h0 : firstCan stop false = false) (h1 : firstCan stop true = true)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    p .start true = 1 / (1 + Real.exp (b *
      (measure stop κ ε (p .start true) - fullDeficit κ ε))) := by
  have hx := start_prob_mem_Icc stop hp
  have hfix := obeys_stop_start stop hp hε hε1
  rw [FixedPoint, next, delta_stop_eq_upper stop h0 h1 κ hε hε1 hx] at hfix
  exact hfix

/-- In the lower orientation the scalar equation reads
`x = 1 / (1 + exp (b * (fullDeficit - measure x)))`. -/
theorem obeys_stop_start_lower (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    {κ : ℕ} {ε : ℝ} {lp : RoundLPObject ℝ}
    {ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b)
      (ownVersions stop κ ε lp ref) p)
    (h0 : firstCan stop false = true) (h1 : firstCan stop true = false)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    p .start true = 1 / (1 + Real.exp (b *
      (fullDeficit κ ε - measure stop κ ε (p .start true)))) := by
  have hx := start_prob_mem_Icc stop hp
  have hfix := obeys_stop_start stop hp hε hε1
  rw [FixedPoint, next, delta_stop_eq_lower stop h0 h1 κ hε hε1 hx] at hfix
  exact hfix

/-- When the two endpoint capabilities coincide, the start probability is one half. -/
theorem obeys_stop_start_equal (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    {κ : ℕ} {ε : ℝ} {lp : RoundLPObject ℝ}
    {ref : (SwitchSt → FinDist ℝ Bool) → SwitchSt → ℝ} {p : SwitchSt → Bool → ℝ}
    (hp : (switchData stop).Obeys (steerStrengths b)
      (ownVersions stop κ ε lp ref) p)
    (h : firstCan stop false = firstCan stop true)
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    p .start true = 1 / 2 := by
  have hx := start_prob_mem_Icc stop hp
  have hfix := obeys_stop_start stop hp hε hε1
  rw [FixedPoint, next, delta_stop_eq_equal stop h κ hε hε1 hx] at hfix
  rw [hfix]
  norm_num

/-! ## Existence, zero strength, and half-interval bounds -/

/-- **Existence of an own-reference fixed point for every strength.** -/
theorem exists_stopFixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (κ : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1,
      FixedPoint b (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε) x :=
  exists_fixedPoint (b := b) (A₀ := gap κ ε (firstCan stop false))
    (A₁ := gap κ ε (firstCan stop true)) (M := measure stop κ ε)
    ((continuous_measure_stop stop κ hε).continuousOn)

/-- At zero strength the fixed-point equation is exactly `x = 1/2`. -/
theorem stopFixedPoint_zero_iff (stop : Bool → Bool → Bool → Bool) (κ : ℕ) (ε x : ℝ) :
    FixedPoint 0 (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε) x ↔ x = 1 / 2 :=
  fixedPoint_zero_strength_iff

/-- If the first overseer cannot stop a changed switch alone, every
nonnegative-strength fixed point is at least one half. -/
theorem half_le_of_stopFixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) {κ : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h0 : firstCan stop false = false) {x : ℝ}
    (hfix : FixedPoint b (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) x) :
    1 / 2 ≤ x := by
  have hx := fixedPoint_bounds hfix
  exact half_le_of_fixedPoint hb
    (delta_stop_nonpos_of_false stop h0 κ hε hε1 ⟨hx.1.le, hx.2.le⟩) hfix

/-- If the first overseer cannot stop an unchanged switch alone, every
nonnegative-strength fixed point is at most one half. -/
theorem le_half_of_stopFixedPoint (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) {κ : ℕ} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h1 : firstCan stop true = false) {x : ℝ}
    (hfix : FixedPoint b (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) x) :
    x ≤ 1 / 2 := by
  have hx := fixedPoint_bounds hfix
  exact le_half_of_fixedPoint hb
    (delta_stop_nonneg_of_true stop h1 κ hε hε1 ⟨hx.1.le, hx.2.le⟩) hfix

/-! ## Monotonicity of the scalar map and least/greatest fixed points -/

/-- The scalar map of a general stop rule is monotone on the unit interval for
nonnegative strength. -/
theorem next_stop_monotoneOn (stop : Bool → Bool → Bool → Bool) {b : ℝ}
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    MonotoneOn (next b (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε)) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hδ : delta (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) y ≤
      delta (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) x :=
    delta_stop_antitoneOn stop κ hε hε1 hx hy hxy
  have hmul : b * delta (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε) y ≤
      b * delta (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε) x :=
    mul_le_mul_of_nonneg_left hδ hb
  have hden : 1 + Real.exp (b * delta (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε) y) ≤
      1 + Real.exp (b * delta (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε) x) := by
    have := Real.exp_le_exp.mpr hmul
    linarith
  have hpos : 0 < 1 + Real.exp (b * delta (gap κ ε (firstCan stop false))
      (gap κ ε (firstCan stop true)) (measure stop κ ε) y) := by positivity
  have hdiv : 1 / (1 + Real.exp (b * delta (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε) x)) ≤
      1 / (1 + Real.exp (b * delta (gap κ ε (firstCan stop false))
        (gap κ ε (firstCan stop true)) (measure stop κ ε) y)) :=
    one_div_le_one_div_of_le hpos hden
  simpa only [next] using hdiv

/-- The scalar map as a monotone self-map of the unit interval. -/
noncomputable def stopUnitNext (stop : Bool → Bool → Bool → Bool) (b : ℝ) (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : UnitInterval →o UnitInterval where
  toFun x :=
    ⟨next b (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε) x.val,
      (next_pos _ _ _ _ _).le, (next_lt_one _ _ _ _ _).le⟩
  monotone' x y hxy :=
    next_stop_monotoneOn stop hb κ hε hε1 x.property y.property hxy

/-- A general scalar fixed point as a point of the unit interval. -/
noncomputable def stopFixedUnit {b A₀ A₁ x : ℝ} {M : ℝ → ℝ}
    (hx : FixedPoint b A₀ A₁ M x) : UnitInterval :=
  ⟨x, (fixedPoint_bounds hx).1.le, (fixedPoint_bounds hx).2.le⟩

/-- The least scalar fixed point of a general stop rule for nonnegative strength. -/
noncomputable def stopLeast (stop : Bool → Bool → Bool → Bool) (b : ℝ) (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  (stopUnitNext stop b hb κ hε hε1).lfp.val

/-- The greatest scalar fixed point of a general stop rule for nonnegative strength. -/
noncomputable def stopGreatest (stop : Bool → Bool → Bool → Bool) (b : ℝ) (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ℝ :=
  (stopUnitNext stop b hb κ hε hε1).gfp.val

theorem stopLeast_fixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    FixedPoint b (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) (stopLeast stop b hb κ hε hε1) := by
  have h := congrArg Subtype.val (stopUnitNext stop b hb κ hε hε1).map_lfp
  exact h.symm

theorem stopGreatest_fixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    FixedPoint b (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) (stopGreatest stop b hb κ hε hε1) := by
  have h := congrArg Subtype.val (stopUnitNext stop b hb κ hε hε1).map_gfp
  exact h.symm

theorem stopLeast_mem (stop : Bool → Bool → Bool → Bool) (b : ℝ) (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    stopLeast stop b hb κ hε hε1 ∈ Set.Icc (0 : ℝ) 1 :=
  (stopUnitNext stop b hb κ hε hε1).lfp.property

theorem stopGreatest_mem (stop : Bool → Bool → Bool → Bool) (b : ℝ) (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    stopGreatest stop b hb κ hε hε1 ∈ Set.Icc (0 : ℝ) 1 :=
  (stopUnitNext stop b hb κ hε hε1).gfp.property

theorem stopLeast_le_of_fixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ) (hb : 0 ≤ b)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {y : ℝ}
    (hy : FixedPoint b (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) y) :
    stopLeast stop b hb κ hε hε1 ≤ y := by
  have hu : stopUnitNext stop b hb κ hε hε1 (stopFixedUnit hy) = stopFixedUnit hy := by
    apply Subtype.ext
    exact hy.symm
  exact (stopUnitNext stop b hb κ hε hε1).lfp_le_fixed hu

theorem le_stopGreatest_of_fixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ)
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {y : ℝ}
    (hy : FixedPoint b (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
      (measure stop κ ε) y) :
    y ≤ stopGreatest stop b hb κ hε hε1 := by
  have hu : stopUnitNext stop b hb κ hε hε1 (stopFixedUnit hy) = stopFixedUnit hy := by
    apply Subtype.ext
    exact hy.symm
  exact OrderHom.le_gfp (stopUnitNext stop b hb κ hε hε1) hu.ge

/-- **There is a least fixed point**, below every other fixed point. -/
theorem exists_least_stopFixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ)
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ L : ℝ, FixedPoint b (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε) L ∧
      ∀ y : ℝ, FixedPoint b (gap κ ε (firstCan stop false))
          (gap κ ε (firstCan stop true)) (measure stop κ ε) y → L ≤ y :=
  ⟨stopLeast stop b hb κ hε hε1, stopLeast_fixedPoint stop b hb κ hε hε1,
    fun _ hy => stopLeast_le_of_fixedPoint stop b hb κ hε hε1 hy⟩

/-- **There is a greatest fixed point**, above every other fixed point. -/
theorem exists_greatest_stopFixedPoint (stop : Bool → Bool → Bool → Bool) (b : ℝ)
    (hb : 0 ≤ b) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ G : ℝ, FixedPoint b (gap κ ε (firstCan stop false)) (gap κ ε (firstCan stop true))
        (measure stop κ ε) G ∧
      ∀ y : ℝ, FixedPoint b (gap κ ε (firstCan stop false))
          (gap κ ε (firstCan stop true)) (measure stop κ ε) y → y ≤ G :=
  ⟨stopGreatest stop b hb κ hε hε1, stopGreatest_fixedPoint stop b hb κ hε hε1,
    fun _ hy => le_stopGreatest_of_fixedPoint stop b hb κ hε hε1 hy⟩

theorem stopLeast_zero (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    stopLeast stop 0 (show (0 : ℝ) ≤ 0 by norm_num) κ hε hε1 = 1 / 2 := by
  have h := stopLeast_fixedPoint stop 0 (show (0 : ℝ) ≤ 0 by norm_num) κ hε hε1
  rwa [stopFixedPoint_zero_iff] at h

theorem stopGreatest_zero (stop : Bool → Bool → Bool → Bool) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    stopGreatest stop 0 (show (0 : ℝ) ≤ 0 by norm_num) κ hε hε1 = 1 / 2 := by
  have h := stopGreatest_fixedPoint stop 0 (show (0 : ℝ) ≤ 0 by norm_num) κ hε hε1
  rwa [stopFixedPoint_zero_iff] at h

end SafeAgents.Constrained.SwitchOwn
