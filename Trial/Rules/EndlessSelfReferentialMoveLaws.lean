import Trial.Rules.EndlessSelfReferentialLevel
import Trial.Rules.EndlessRoomDifferent
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Self-referential move laws in a one-room model

The transition kernel, not only the soft rule, reads the long-term power.  In the
one-room model below the staying action mixes two duration/landing laws with weight
`φ (L home)`.  With unit discount rate and no waypoints, the coupled scalar equation
reduces to an explicit interval self-map.  We prove existence by the intermediate
value theorem and uniqueness under contraction or strict monotonicity hypotheses.
-/

namespace SafeAgents.OpenHier.SelfReferentialMoveLaws

open Hierarchy Constrained
open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.WholeLow

/-! ### The scalar equation -/

/-- The mean discount of a two-point duration mixture. -/
noncomputable def mixedDiscount (q e₁ e₂ : ℝ) : ℝ := q * e₁ + (1 - q) * e₂

/-- The one-room value map.  Here `e₀` is the discount of the leaving action, `v`
is the edge value, and `e` is the mean discount of the staying action. -/
noncomputable def roomValueMap (e₀ v e : ℝ) : ℝ :=
  1 + e₀ * (v - 1) / (2 - e)

/-- The mean discount when the mixture weight reads the long-term power belonging
to the positive powerlessness count `w`. -/
noncomputable def levelDiscount (φ : ℝ → ℝ) (e₁ e₂ w : ℝ) : ℝ :=
  mixedDiscount (φ (levelL 1 w)) e₁ e₂

/-- The scalar self-map for the self-referential move law. -/
noncomputable def selfRoomMap (φ : ℝ → ℝ) (e₀ e₁ e₂ v w : ℝ) : ℝ :=
  roomValueMap e₀ v (levelDiscount φ e₁ e₂ w)

/-- A mixture discount is positive when both component discounts are positive and
the mixture weight is a probability. -/
theorem mixedDiscount_pos {q e₁ e₂ : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (he₁ : 0 < e₁) (he₂ : 0 < e₂) : 0 < mixedDiscount q e₁ e₂ := by
  unfold mixedDiscount
  rcases eq_or_lt_of_le hq.1 with rfl | hq0
  · simpa using he₂
  rcases eq_or_lt_of_le hq.2 with h | hq1
  · have : q = 1 := h
    subst q
    simpa using he₁
  · exact add_pos (mul_pos hq0 he₁) (mul_pos (sub_pos.2 hq1) he₂)

/-- A mixture discount is at most one when both component discounts are at most one. -/
theorem mixedDiscount_le_one {q e₁ e₂ : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) : mixedDiscount q e₁ e₂ ≤ 1 := by
  unfold mixedDiscount
  have h₁ : q * e₁ ≤ q * 1 := mul_le_mul_of_nonneg_left he₁ hq.1
  have h₂ : (1 - q) * e₂ ≤ (1 - q) * 1 :=
    mul_le_mul_of_nonneg_left he₂ (sub_nonneg.2 hq.2)
  linarith

/-- The denominator in the room value map is at least one. -/
theorem one_le_two_sub {e : ℝ} (he : e ≤ 1) : 1 ≤ 2 - e := by linarith

/-- The denominator in the room value map is positive. -/
theorem two_sub_pos {e : ℝ} (he : e ≤ 1) : 0 < 2 - e :=
  zero_lt_one.trans_le (one_le_two_sub he)

/-- Multiplying a nonnegative number by `e₀ / (2 - e)` does not increase it. -/
theorem discount_div_mul_le {e₀ e c : ℝ} (_he₀0 : 0 ≤ e₀) (he₀1 : e₀ ≤ 1)
    (he : e ≤ 1) (hc : 0 ≤ c) : e₀ * c / (2 - e) ≤ c := by
  have hd : 0 < 2 - e := two_sub_pos he
  apply (div_le_iff₀ hd).2
  have h₁ : e₀ * c ≤ 1 * c := mul_le_mul_of_nonneg_right he₀1 hc
  have h₂ : 1 * c ≤ (2 - e) * c :=
    mul_le_mul_of_nonneg_right (one_le_two_sub he) hc
  nlinarith

/-- The room value map sends the closed interval between `1` and the positive edge
value `v` into itself, uniformly in the staying discount `e ∈ (0,1]`. -/
theorem roomValueMap_mem_Icc {e₀ v e : ℝ} (_hv : 0 < v)
    (he₀0 : 0 < e₀) (he₀1 : e₀ ≤ 1) (_he0 : 0 < e) (he1 : e ≤ 1) :
    roomValueMap e₀ v e ∈ Icc (min 1 v) (max 1 v) := by
  have hd : 0 < 2 - e := two_sub_pos he1
  rcases le_total 1 v with hv1 | hv1
  · rw [min_eq_left hv1, max_eq_right hv1]
    constructor
    · unfold roomValueMap
      have : 0 ≤ e₀ * (v - 1) / (2 - e) :=
        div_nonneg (mul_nonneg he₀0.le (sub_nonneg.2 hv1)) hd.le
      linarith
    · unfold roomValueMap
      have h := discount_div_mul_le (e₀ := e₀) (e := e) (c := v - 1)
        he₀0.le he₀1 he1 (sub_nonneg.2 hv1)
      linarith
  · rw [min_eq_right hv1, max_eq_left hv1]
    constructor
    · unfold roomValueMap
      have h := discount_div_mul_le (e₀ := e₀) (e := e) (c := 1 - v)
        he₀0.le he₀1 he1 (sub_nonneg.2 hv1)
      have heq : e₀ * (v - 1) / (2 - e) = -(e₀ * (1 - v) / (2 - e)) := by
        ring
      rw [heq]
      linarith
    · unfold roomValueMap
      have : 0 ≤ e₀ * (1 - v) / (2 - e) :=
        div_nonneg (mul_nonneg he₀0.le (sub_nonneg.2 hv1)) hd.le
      have heq : e₀ * (v - 1) / (2 - e) = -(e₀ * (1 - v) / (2 - e)) := by
        ring
      rw [heq]
      linarith

/-- The level discount is positive on positive powerlessness counts. -/
theorem levelDiscount_pos {φ : ℝ → ℝ} {e₁ e₂ w : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (he₁ : 0 < e₁) (he₂ : 0 < e₂) :
    0 < levelDiscount φ e₁ e₂ w := by
  exact mixedDiscount_pos (hφ _) he₁ he₂

/-- The level discount is at most one. -/
theorem levelDiscount_le_one {φ : ℝ → ℝ} {e₁ e₂ w : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) :
    levelDiscount φ e₁ e₂ w ≤ 1 := by
  exact mixedDiscount_le_one (hφ _) he₁ he₂

/-- Continuity of `L = levelL 1 w` on an interval bounded away from zero. -/
theorem continuousOn_levelL_one {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun w : ℝ => levelL 1 w) (Icc a b) := by
  have hne : ∀ w ∈ Icc a b, w ≠ 0 := fun w hw => ne_of_gt (ha.trans_le hw.1)
  have hlog : ContinuousOn (fun w : ℝ => Real.logb 2 w) (Icc a b) :=
    Real.continuousOn_logb.mono (fun w hw => hne w hw)
  simpa [levelL] using hlog.neg

/-- The self-referential scalar map is continuous on every positive closed interval. -/
theorem continuousOn_selfRoomMap {φ : ℝ → ℝ} (hφc : Continuous φ)
    {e₀ e₁ e₂ v a b : ℝ} (ha : 0 < a)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) (hmix : ∀ x, φ x ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (selfRoomMap φ e₀ e₁ e₂ v) (Icc a b) := by
  have hlevel := continuousOn_levelL_one (b := b) ha
  have hweight : ContinuousOn (fun w : ℝ => φ (levelL 1 w)) (Icc a b) :=
    hφc.comp_continuousOn hlevel
  have he : ContinuousOn (levelDiscount φ e₁ e₂) (Icc a b) := by
    unfold levelDiscount mixedDiscount
    fun_prop
  have hne : ∀ w ∈ Icc a b, 2 - levelDiscount φ e₁ e₂ w ≠ 0 := by
    intro w hw
    exact (two_sub_pos (levelDiscount_le_one (w := w) hmix he₁ he₂)).ne'
  unfold selfRoomMap roomValueMap
  fun_prop

/-- **Existence for the scalar self-referential move equation.**  The map has a fixed
point between `1` and the edge value. -/
theorem selfRoomMap_exists_fixedPoint {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {e₀ e₁ e₂ v : ℝ} (hv : 0 < v)
    (he₀0 : 0 < e₀) (he₀1 : e₀ ≤ 1) (he₁0 : 0 < e₁) (he₁1 : e₁ ≤ 1)
    (he₂0 : 0 < e₂) (he₂1 : e₂ ≤ 1) :
    ∃ w ∈ Icc (min 1 v) (max 1 v), IsFixedPt (selfRoomMap φ e₀ e₁ e₂ v) w := by
  let a := min 1 v
  let b := max 1 v
  have ha : 0 < a := lt_min zero_lt_one hv
  have hab : a ≤ b := min_le_max
  have hmaps : MapsTo (selfRoomMap φ e₀ e₁ e₂ v) (Icc a b) (Icc a b) := by
    intro w hw
    exact roomValueMap_mem_Icc hv he₀0 he₀1
      (levelDiscount_pos (w := w) hφ he₁0 he₂0)
      (levelDiscount_le_one (w := w) hφ he₁1 he₂1)
  exact exists_mem_Icc_isFixedPt_of_mapsTo
    (continuousOn_selfRoomMap hφc ha he₁1 he₂1 hφ) hab hmaps

/-- Two fixed points of a contraction on a set coincide. -/
theorem fixedPoint_unique_of_contractionOn {f : ℝ → ℝ} {s : Set ℝ} {K : ℝ}
    (_hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hfx : IsFixedPt f x) (hfy : IsFixedPt f y) : x = y := by
  have h := hcontract x hx y hy
  rw [hfx.eq, hfy.eq] at h
  by_contra hne
  have hd : 0 < dist x y := dist_pos.2 hne
  have : dist x y < dist x y := by
    calc
      dist x y ≤ K * dist x y := h
      _ < 1 * dist x y := mul_lt_mul_of_pos_right hK1 hd
      _ = dist x y := one_mul _
  exact lt_irrefl _ this

/-- Two fixed points coincide when `x - f x` is strictly monotone on their set. -/
theorem fixedPoint_unique_of_strictMono_sub {f : ℝ → ℝ} {s : Set ℝ}
    (hmono : StrictMonoOn (fun x => x - f x) s)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s)
    (hfx : IsFixedPt f x) (hfy : IsFixedPt f y) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · have h := hmono hx hy hxy
    dsimp only at h
    rw [hfx.eq, hfy.eq] at h
    linarith
  · exact hxy
  · have h := hmono hy hx hxy
    dsimp only at h
    rw [hfx.eq, hfy.eq] at h
    linarith

/-! ### The finite model with a level-reading transition kernel -/

/-- Metric parameters with unit exponents and discount rates, and zero soft-rule exponent. -/
noncomputable abbrev unitMetric : MetricPar := ⟨1, 1, 1, 0, 1, 1, 1⟩

/-- A room whose staying action mixes two duration/landing laws.  The leaving action is
the fixed point mass at `(d₀, false)`. -/
noncomputable def mixedRoom (q d₁ d₂ d₀ : ℝ) :
    WayModel ℝ ℝ Unit Unit Bool Bool where
  terminal x := !x
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf _ a :=
    if a then q • Meas.pure (d₁, true) + (1 - q) • Meas.pure (d₂, true)
    else Meas.pure (d₀, false)
  rank x := if x then 1 else 0

/-- The one-model hierarchy for `mixedRoom`. -/
noncomputable def mixedHierarchy (q d₁ d₂ d₀ : ℝ) :
    Hierarchy ℝ ℝ Unit Unit Bool Unit Room where
  model _ := mixedRoom q d₁ d₂ d₀
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- The open hierarchy data for the mixture room. -/
noncomputable def mixedData (q d₁ d₂ d₀ v : ℝ) : OpenHier Unit Unit Bool Unit Room where
  base := mixedHierarchy q d₁ d₂ d₀
  aimOf _ _ _ _ _ := Meas.pure 0
  par := unitMetric
  edgeV _ _ := 1
  edgeVL _ := v

/-- The model family in which the mixture weight reads the long-term power at home. -/
noncomputable def levelData (φ : ℝ → ℝ) (d₁ d₂ d₀ v : ℝ) (x : ℝ) : OpenHier Unit Unit Bool Unit Room :=
  mixedData (φ x) d₁ d₂ d₀ v

/-- A coupled solution whose very transition kernel is selected by `L home`. -/
def MoveCoupled (φ : ℝ → ℝ) (d₁ d₂ d₀ v : ℝ)
    (p : Sit Unit Room → Bool → ℝ) (V : Unit → Sit Unit Room → ℝ)
    (L : Sit Unit Room → ℝ) : Prop :=
  Coupled (levelData φ d₁ d₂ d₀ v (L home)) places p V L

/-- The constant uniform policy on the two-action menu. -/
noncomputable def uniformPolicy : Sit Unit Room → Bool → ℝ := fun _ _ => 1 / 2

/-- Unit goal counts in the room and at the edge. -/
def unitCounts : Unit → Sit Unit Room → ℝ := fun _ => vals 1 1

/-- No hand-over is due in either of the two situations. -/
theorem mixed_no_hand {q d₁ d₂ d₀ v : ℝ} {s : Sit Unit Room} (hs : s ∈ places) :
    (mixedData q d₁ d₂ d₀ v).base.hand s = none := by
  rcases eq_or hs with rfl | rfl
  · simp [mixedData, mixedHierarchy, mixedRoom, hand, enterStep, exitStep, home]
  · simp [mixedData, mixedHierarchy, mixedRoom, hand, enterStep, exitStep, away]

/-- The robot chooses at home. -/
theorem mixed_moves_home {q d₁ d₂ d₀ v : ℝ} :
    (mixedData q d₁ d₂ d₀ v).Moves home := by
  constructor
  · simp [mixedData, mixedHierarchy, mixedRoom, hand, enterStep, home]
  · simp [mixedData, mixedHierarchy, mixedRoom, atEdge, home]

/-- The outside situation is the edge. -/
theorem mixed_edge_away {q d₁ d₂ d₀ v : ℝ} :
    (mixedData q d₁ d₂ d₀ v).base.atEdge away = true := by
  simp [mixedData, mixedHierarchy, mixedRoom, atEdge, away]

/-- A move situation in `places` is home. -/
theorem mixed_eq_home {q d₁ d₂ d₀ v : ℝ} {s : Sit Unit Room}
    (hs : s ∈ places) (hm : (mixedData q d₁ d₂ d₀ v).Moves s) : s = home := by
  rcases eq_or hs with rfl | rfl
  · rfl
  · exact absurd (mixed_edge_away.symm.trans hm.2) (by simp)

/-- An edge situation in `places` is away. -/
theorem mixed_eq_away {q d₁ d₂ d₀ v : ℝ} {s : Sit Unit Room}
    (hs : s ∈ places) (he : (mixedData q d₁ d₂ d₀ v).base.atEdge s = true) : s = away := by
  rcases eq_or hs with rfl | rfl
  · exact absurd (mixed_moves_home.2.symm.trans he) (by simp)
  · rfl

/-- A globally positive steady value function gives a canonical coupled solution in `L`
coordinates, without changing values off the closed set. -/
theorem coupled_of_steady_of_global_pos {H A Ar ι : Type} {St : ι → Type}
    {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)} [Fintype H]
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ}
    (hη : N.par.η ≠ 0) (hW : ∀ s, 0 < W s) (h : N.Steady F p V W) :
    Coupled N F p V (levelValues N.par.η W) := by
  have hlow : lowValues N.par.η (levelValues N.par.η W) = W := by
    funext s
    exact lowOf_levelL hη (hW s)
  refine ⟨h.counts, levelRecursion_iff_lowsOn.2 ?_, ?_⟩
  · rw [hlow]
    exact h.lows
  · intro s hs hm a
    rw [h.rule s hs hm a, ruleOfLevels_eq_ruleOf, hlow]

/-- The landing expectation at home is unchanged by mixing two laws with the same landing. -/
theorem mixed_after_home {q d₁ d₂ d₀ v : ℝ} (W : Sit Unit Room → ℝ) (a : Bool) :
    (mixedData q d₁ d₂ d₀ v).after W home a = W [⟨(), a⟩] := by
  cases a <;>
    simp [OpenHier.after, OpenHier.mean, mixedData, mixedHierarchy, mixedRoom, home,
      Meas.expect_add, Meas.expect_smul, smul_eq_mul] <;> ring

/-- Unit goal counts have zero present power at home. -/
theorem mixed_powerOf_unitCounts {q d₁ d₂ d₀ v : ℝ} :
    (mixedData q d₁ d₂ d₀ v).powerOf unitCounts home = 0 := by
  rw [show (mixedData q d₁ d₂ d₀ v).powerOf unitCounts home =
    (roomData unitMetric (fun _ : Bool => (0 : ℝ)) ∅
      (fun _ => (0 : Meas ℝ ℝ)) 1 v).powerOf unitCounts home from rfl]
  rw [powerOf_eq one_ne_zero]
  norm_num [unitMetric, unitCounts, home, vals]

/-- The contribution of the staying action, including its level-selected mixture. -/
theorem mixed_lowAfter_home_true {q d₁ d₂ d₀ v : ℝ} (W : Sit Unit Room → ℝ) :
    (mixedData q d₁ d₂ d₀ v).lowAfter unitCounts W (⟨(), true⟩ : Σ i, Room i) [] true =
      q * (stayExp 1 d₁ + expFactor 1 d₁ * W home) +
        (1 - q) * (stayExp 1 d₂ + expFactor 1 d₂ * W home) := by
  unfold OpenHier.lowAfter
  rw [show (mixedData q d₁ d₂ d₀ v).powerOf unitCounts (⟨(), true⟩ :: []) = 0 from
    mixed_powerOf_unitCounts (q := q) (d₁ := d₁) (d₂ := d₂) (d₀ := d₀) (v := v)]
  simp [mixedData, mixedHierarchy, mixedRoom, unitMetric, Meas.expect_add, Meas.expect_smul,
    smul_eq_mul, home]

/-- The contribution of the fixed leaving action. -/
theorem mixed_lowAfter_home_false {q d₁ d₂ d₀ v : ℝ} (W : Sit Unit Room → ℝ) :
    (mixedData q d₁ d₂ d₀ v).lowAfter unitCounts W (⟨(), true⟩ : Σ i, Room i) [] false =
      stayExp 1 d₀ + expFactor 1 d₀ * W away := by
  unfold OpenHier.lowAfter
  rw [show (mixedData q d₁ d₂ d₀ v).powerOf unitCounts (⟨(), true⟩ :: []) = 0 from
    mixed_powerOf_unitCounts (q := q) (d₁ := d₁) (d₂ := d₂) (d₀ := d₀) (v := v)]
  simp [mixedData, mixedHierarchy, mixedRoom, unitMetric, smul_eq_mul, home, away]

/-- The one-room low-value step for the mixture kernel. -/
noncomputable def mixedLowStep (q d₁ d₂ d₀ v w : ℝ) : ℝ :=
  (1 / 2) * (q * (stayExp 1 d₁ + expFactor 1 d₁ * w) +
      (1 - q) * (stayExp 1 d₂ + expFactor 1 d₂ * w)) +
    (1 / 2) * (stayExp 1 d₀ + expFactor 1 d₀ * v)

/-- The policy-weighted move recursion at home is exactly `mixedLowStep`. -/
theorem mixed_move_eq_lowStep {q d₁ d₂ d₀ v w : ℝ} :
    (∑ a ∈ (Finset.univ : Finset Bool), uniformPolicy home a *
      (mixedData q d₁ d₂ d₀ v).lowAfter unitCounts (vals v w)
        (⟨(), true⟩ : Σ i, Room i) [] a) = mixedLowStep q d₁ d₂ d₀ v w := by
  rw [Fintype.sum_bool, mixed_lowAfter_home_false, mixed_lowAfter_home_true]
  simp only [uniformPolicy, home, away, vals]
  unfold mixedLowStep
  ring

end SafeAgents.OpenHier.SelfReferentialMoveLaws
