import Trial.Rules.EndlessLevelReadingKernel
import Trial.Rules.EndlessChain

/-!
# A continuous level reading with two fixed points

This file constructs a continuous `[0,1]`-valued level law for which the one-room
scalar map has two positive fixed points.  The discounts are strictly between zero
and one, hence are realized by positive durations.  The construction is later used
to separate existence from uniqueness in the two-room chain.
-/

namespace SafeAgents.OpenHier.ChainNonunique

open Set Function
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel

/-- The affine interpolation between two prescribed values, clamped to `[0,1]`. -/
noncomputable def clampedInterpolation (x₁ x₂ q₁ q₂ x : ℝ) : ℝ :=
  max 0 (min 1 (q₁ + (x - x₁) * (q₂ - q₁) / (x₂ - x₁)))

/-- Clamped interpolation is continuous away from a repeated interpolation abscissa. -/
theorem continuous_clampedInterpolation (x₁ x₂ q₁ q₂ : ℝ) (h : x₂ - x₁ ≠ 0) :
    Continuous (clampedInterpolation x₁ x₂ q₁ q₂) := by
  unfold clampedInterpolation
  fun_prop

/-- Clamping makes every value a probability. -/
theorem clampedInterpolation_mem_Icc (x₁ x₂ q₁ q₂ x : ℝ) :
    clampedInterpolation x₁ x₂ q₁ q₂ x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

/-- The interpolated value at the first abscissa, when the prescribed value is in `[0,1]`. -/
theorem clampedInterpolation_left {x₁ x₂ q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Icc (0 : ℝ) 1) :
    clampedInterpolation x₁ x₂ q₁ q₂ x₁ = q₁ := by
  unfold clampedInterpolation
  simp only [sub_self, zero_mul, zero_div, add_zero]
  rw [min_eq_right hq₁.2, max_eq_right hq₁.1]

/-- The interpolated value at the second abscissa, when the prescribed value is in `[0,1]`. -/
theorem clampedInterpolation_right {x₁ x₂ q₁ q₂ : ℝ} (h : x₂ - x₁ ≠ 0)
    (hq₂ : q₂ ∈ Icc (0 : ℝ) 1) :
    clampedInterpolation x₁ x₂ q₁ q₂ x₂ = q₂ := by
  have hinterp : q₁ + (x₂ - x₁) * (q₂ - q₁) / (x₂ - x₁) = q₂ := by
    field_simp [h]
    <;> ring
  unfold clampedInterpolation
  rw [hinterp, min_eq_right hq₂.2, max_eq_right hq₂.1]

/-- The smaller of the two explicit positive fixed counts. -/
noncomputable def fixedA : ℝ := 4 / 3

/-- The larger of the two explicit positive fixed counts. -/
noncomputable def fixedB : ℝ := 17 / 12

/-- A continuous level law prescribing weight `1/4` at `fixedA` and weight `1` at `fixedB`. -/
noncomputable def twoFixedΦ : ℝ → ℝ :=
  clampedInterpolation (levelL 1 fixedA) (levelL 1 fixedB) (1 / 4) 1

theorem fixedA_pos : 0 < fixedA := by norm_num [fixedA]

theorem fixedB_pos : 0 < fixedB := by norm_num [fixedB]

theorem fixedA_ne_fixedB : fixedA ≠ fixedB := by norm_num [fixedA, fixedB]

/-- The two counts have distinct levels, by injectivity of `lowOf`. -/
theorem level_fixedA_ne_level_fixedB : levelL 1 fixedA ≠ levelL 1 fixedB := by
  intro h
  have hlow := congrArg (lowOf 1) h
  rw [lowOf_levelL one_ne_zero fixedA_pos, lowOf_levelL one_ne_zero fixedB_pos] at hlow
  exact fixedA_ne_fixedB hlow

/-- The prescribed level law is continuous. -/
theorem continuous_twoFixedΦ : Continuous twoFixedΦ := by
  unfold twoFixedΦ
  exact continuous_clampedInterpolation _ _ _ _
    (sub_ne_zero.mpr (Ne.symm level_fixedA_ne_level_fixedB))

/-- The prescribed level law takes values in `[0,1]`. -/
theorem twoFixedΦ_mem_Icc (x : ℝ) : twoFixedΦ x ∈ Icc (0 : ℝ) 1 := by
  exact clampedInterpolation_mem_Icc _ _ _ _ _

/-- The level law has its first prescribed value. -/
theorem twoFixedΦ_level_fixedA : twoFixedΦ (levelL 1 fixedA) = 1 / 4 := by
  unfold twoFixedΦ
  exact clampedInterpolation_left (by norm_num)

/-- The level law has its second prescribed value. -/
theorem twoFixedΦ_level_fixedB : twoFixedΦ (levelL 1 fixedB) = 1 := by
  unfold twoFixedΦ
  exact clampedInterpolation_right
    (sub_ne_zero.mpr (Ne.symm level_fixedA_ne_level_fixedB)) (by norm_num)

/-- `fixedA` is a fixed point for discounts `1/2`, `4/5`, `2/5` and edge value `2`. -/
theorem selfRoomMap_twoFixedΦ_fixedA :
    selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (2 / 5) 2 fixedA = fixedA := by
  unfold selfRoomMap levelDiscount
  rw [twoFixedΦ_level_fixedA]
  norm_num [roomValueMap, mixedDiscount, fixedA]

/-- `fixedB` is a second fixed point for the same scalar map. -/
theorem selfRoomMap_twoFixedΦ_fixedB :
    selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (2 / 5) 2 fixedB = fixedB := by
  unfold selfRoomMap levelDiscount
  rw [twoFixedΦ_level_fixedB]
  norm_num [roomValueMap, mixedDiscount, fixedB]

/-- The scalar map has two distinct positive fixed points despite continuous probability weights. -/
theorem two_positive_fixedPoints_twoFixedΦ :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (2 / 5) 2 x = x ∧
      selfRoomMap twoFixedΦ (1 / 2) (4 / 5) (2 / 5) 2 y = y := by
  exact ⟨fixedA, fixedB, fixedA_pos, fixedB_pos, fixedA_ne_fixedB,
    selfRoomMap_twoFixedΦ_fixedA, selfRoomMap_twoFixedΦ_fixedB⟩

/-- At unit rate, duration `-log e` realizes any positive discount `e`. -/
theorem expFactor_one_neg_log {e : ℝ} (he : 0 < e) :
    SafeAgents.expFactor 1 (-Real.log e) = e := by
  unfold SafeAgents.expFactor
  norm_num only [one_mul, neg_neg]
  exact Real.exp_log he

/-- The duration realizing a discount in `(0,1)` is strictly positive. -/
theorem neg_log_pos_of_lt_one {e : ℝ} (he₀ : 0 < e) (he₁ : e < 1) :
    0 < -Real.log e :=
  neg_pos.mpr (Real.log_neg he₀ he₁)

/-- All three discounts in the scalar counterexample come from positive durations. -/
theorem twoFixedΦ_discounts_realizable :
    ∃ d₀ d₁ d₂ : ℝ, 0 < d₀ ∧ 0 < d₁ ∧ 0 < d₂ ∧
      SafeAgents.expFactor 1 d₀ = 1 / 2 ∧
      SafeAgents.expFactor 1 d₁ = 4 / 5 ∧
      SafeAgents.expFactor 1 d₂ = 2 / 5 := by
  refine ⟨-Real.log (1 / 2), -Real.log (4 / 5), -Real.log (2 / 5),
    neg_log_pos_of_lt_one (by norm_num) (by norm_num),
    neg_log_pos_of_lt_one (by norm_num) (by norm_num),
    neg_log_pos_of_lt_one (by norm_num) (by norm_num),
    expFactor_one_neg_log (by norm_num), expFactor_one_neg_log (by norm_num),
    expFactor_one_neg_log (by norm_num)⟩

/-- The first scalar root gives a canonical one-room coupled solution with positive durations. -/
theorem moveCoupled_twoFixedΦ_fixedA :
    MoveCoupled twoFixedΦ (-Real.log (4 / 5)) (-Real.log (2 / 5)) (-Real.log (1 / 2)) 2
      uniformPolicy unitCounts (canonicalLevel 2 fixedA) := by
  refine moveCoupled_of_fixedPoint twoFixedΦ_mem_Icc ?_ ?_ (by norm_num) fixedA_pos ?_
  · exact (neg_log_pos_of_lt_one (by norm_num) (by norm_num)).le
  · exact (neg_log_pos_of_lt_one (by norm_num) (by norm_num)).le
  · rw [expFactor_one_neg_log (by norm_num : (0 : ℝ) < 1 / 2),
      expFactor_one_neg_log (by norm_num : (0 : ℝ) < 4 / 5),
      expFactor_one_neg_log (by norm_num : (0 : ℝ) < 2 / 5)]
    exact selfRoomMap_twoFixedΦ_fixedA

/-- The second scalar root gives a different canonical one-room coupled solution. -/
theorem moveCoupled_twoFixedΦ_fixedB :
    MoveCoupled twoFixedΦ (-Real.log (4 / 5)) (-Real.log (2 / 5)) (-Real.log (1 / 2)) 2
      uniformPolicy unitCounts (canonicalLevel 2 fixedB) := by
  refine moveCoupled_of_fixedPoint twoFixedΦ_mem_Icc ?_ ?_ (by norm_num) fixedB_pos ?_
  · exact (neg_log_pos_of_lt_one (by norm_num) (by norm_num)).le
  · exact (neg_log_pos_of_lt_one (by norm_num) (by norm_num)).le
  · rw [expFactor_one_neg_log (by norm_num : (0 : ℝ) < 1 / 2),
      expFactor_one_neg_log (by norm_num : (0 : ℝ) < 4 / 5),
      expFactor_one_neg_log (by norm_num : (0 : ℝ) < 2 / 5)]
    exact selfRoomMap_twoFixedΦ_fixedB

/-- Continuity and positive durations do not imply uniqueness of the one-room coupled solution. -/
theorem moveCoupled_twoFixedΦ_not_unique :
    ∃ p V L p' V' L',
      MoveCoupled twoFixedΦ (-Real.log (4 / 5)) (-Real.log (2 / 5)) (-Real.log (1 / 2)) 2
        p V L ∧
      MoveCoupled twoFixedΦ (-Real.log (4 / 5)) (-Real.log (2 / 5)) (-Real.log (1 / 2)) 2
        p' V' L' ∧
      lowValues 1 L SafeAgents.OpenHier.EndlessRoomDifferent.home ≠
        lowValues 1 L' SafeAgents.OpenHier.EndlessRoomDifferent.home := by
  refine ⟨uniformPolicy, unitCounts, canonicalLevel 2 fixedA,
    uniformPolicy, unitCounts, canonicalLevel 2 fixedB,
    moveCoupled_twoFixedΦ_fixedA, moveCoupled_twoFixedΦ_fixedB, ?_⟩
  have ha : lowValues 1 (canonicalLevel 2 fixedA)
      SafeAgents.OpenHier.EndlessRoomDifferent.home = fixedA := by
    rw [lowValues_canonicalLevel (by norm_num) fixedA_pos]
    rfl
  have hb : lowValues 1 (canonicalLevel 2 fixedB)
      SafeAgents.OpenHier.EndlessRoomDifferent.home = fixedB := by
    rw [lowValues_canonicalLevel (by norm_num) fixedB_pos]
    rfl
  rw [ha, hb]
  exact fixedA_ne_fixedB

/-! ### The two-room level-reading kernel -/

open Hierarchy Constrained
open SafeAgents.OpenHier.EndlessChain

/-- A two-room model whose staying action in each room mixes two duration laws. -/
noncomputable def mixedChainModel (qU qL : ℝ) (d₁ d₂ d₀ : Place → ℝ) :
    WayModel ℝ ℝ Unit Unit Bool Place where
  terminal x := match x with
    | Place.edge => true
    | _ => false
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf x a := match x, a with
    | Place.upper, true =>
        qU • Meas.pure (d₁ Place.upper, Place.upper) +
          (1 - qU) • Meas.pure (d₂ Place.upper, Place.upper)
    | Place.upper, false => Meas.pure (d₀ Place.upper, Place.lower)
    | Place.lower, true =>
        qL • Meas.pure (d₁ Place.lower, Place.lower) +
          (1 - qL) • Meas.pure (d₂ Place.lower, Place.lower)
    | Place.lower, false => Meas.pure (d₀ Place.lower, Place.edge)
    | Place.edge, _ => Meas.pure (d₀ Place.edge, Place.edge)
  rank x := match x with
    | Place.edge => 0
    | _ => 1

/-- The one-model hierarchy for the mixed two-room model. -/
noncomputable def mixedChainHierarchy (qU qL : ℝ) (d₁ d₂ d₀ : Place → ℝ) :
    Hierarchy ℝ ℝ Unit Unit Bool Unit Room where
  model _ := mixedChainModel qU qL d₁ d₂ d₀
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- Metric and edge data for the mixed chain, with unit goal counts and zero soft exponent. -/
noncomputable def mixedChainData (qU qL : ℝ) (d₁ d₂ d₀ : Place → ℝ) (v : ℝ) :
    OpenHier Unit Unit Bool Unit Room where
  base := mixedChainHierarchy qU qL d₁ d₂ d₀
  aimOf _ _ _ _ _ := 0
  par := unitMetric
  edgeV _ _ := 1
  edgeVL _ := v

/-- The chain family whose two mixture weights read the supplied room levels. -/
noncomputable def chainLevelData (φ : ℝ → ℝ) (d₁ d₂ d₀ : Place → ℝ) (v : ℝ)
    (xU xL : ℝ) : OpenHier Unit Unit Bool Unit Room :=
  mixedChainData (φ xU) (φ xL) d₁ d₂ d₀ v

/-- A coupled chain solution whose transition kernels read the two current long-term levels. -/
def MoveCoupledChain (φ : ℝ → ℝ) (d₁ d₂ d₀ : Place → ℝ) (v : ℝ)
    (p : Sit Unit Room → Bool → ℝ) (V : Unit → Sit Unit Room → ℝ)
    (L : Sit Unit Room → ℝ) : Prop :=
  Coupled (chainLevelData φ d₁ d₂ d₀ v (L upHome) (L downHome)) places p V L

/-- Canonical low values with separate upper, lower, and edge coordinates. -/
def chainVals (v wU wL : ℝ) : Sit Unit Room → ℝ
  | [⟨_, Place.upper⟩] => wU
  | [⟨_, Place.lower⟩] => wL
  | _ => v

/-- Unit goal counts on every chain situation. -/
def chainCounts : Unit → Sit Unit Room → ℝ := fun _ _ => 1

/-- The uniform policy on both two-action menus. -/
noncomputable def chainPolicy : Sit Unit Room → Bool → ℝ := fun _ _ => 1 / 2

/-- Canonical long-term levels associated with positive chain low values. -/
noncomputable def chainCanonicalLevel (v wU wL : ℝ) : Sit Unit Room → ℝ :=
  levelValues 1 (chainVals v wU wL)

theorem chainVals_upHome (v wU wL : ℝ) : chainVals v wU wL upHome = wU := rfl

theorem chainVals_downHome (v wU wL : ℝ) : chainVals v wU wL downHome = wL := rfl

theorem chainVals_away (v wU wL : ℝ) : chainVals v wU wL away = v := rfl

/-- Canonical chain values are positive in every situation when their three coordinates are. -/
theorem chainVals_pos {v wU wL : ℝ} (hv : 0 < v) (hwU : 0 < wU) (hwL : 0 < wL)
    (s : Sit Unit Room) : 0 < chainVals v wU wL s := by
  unfold chainVals
  split <;> assumption

/-- No hand-over is due in any of the three chain situations. -/
theorem mixedChain_no_hand {qU qL : ℝ} {d₁ d₂ d₀ : Place → ℝ} {v : ℝ}
    {s : Sit Unit Room} (hs : s ∈ places) :
    (mixedChainData qU qL d₁ d₂ d₀ v).base.hand s = none := by
  rcases EndlessChain.eq_or hs with rfl | rfl | rfl <;>
    simp [mixedChainData, mixedChainHierarchy, mixedChainModel, hand, enterStep, exitStep,
      upHome, downHome, away]

/-- The robot chooses in the upper room. -/
theorem mixedChain_moves_up {qU qL : ℝ} {d₁ d₂ d₀ : Place → ℝ} {v : ℝ} :
    (mixedChainData qU qL d₁ d₂ d₀ v).Moves upHome := by
  constructor
  · simp [mixedChainData, mixedChainHierarchy, mixedChainModel, hand, enterStep, exitStep, upHome]
  · simp [mixedChainData, mixedChainHierarchy, mixedChainModel, atEdge, upHome]

/-- The robot chooses in the lower room. -/
theorem mixedChain_moves_down {qU qL : ℝ} {d₁ d₂ d₀ : Place → ℝ} {v : ℝ} :
    (mixedChainData qU qL d₁ d₂ d₀ v).Moves downHome := by
  constructor
  · simp [mixedChainData, mixedChainHierarchy, mixedChainModel, hand, enterStep, exitStep, downHome]
  · simp [mixedChainData, mixedChainHierarchy, mixedChainModel, atEdge, downHome]

/-- The outside situation is the edge. -/
theorem mixedChain_edge_away {qU qL : ℝ} {d₁ d₂ d₀ : Place → ℝ} {v : ℝ} :
    (mixedChainData qU qL d₁ d₂ d₀ v).base.atEdge away = true := by
  simp [mixedChainData, mixedChainHierarchy, mixedChainModel, atEdge, away]

/-- Only the two room situations in `places` are move situations. -/
theorem mixedChain_eq_moves {qU qL : ℝ} {d₁ d₂ d₀ : Place → ℝ} {v : ℝ}
    {s : Sit Unit Room} (hs : s ∈ places)
    (hm : (mixedChainData qU qL d₁ d₂ d₀ v).Moves s) : s = upHome ∨ s = downHome := by
  rcases EndlessChain.eq_or hs with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (mixedChain_edge_away.symm.trans hm.2) (by simp)

/-- Only `away` is at the edge in `places`. -/
theorem mixedChain_eq_away {qU qL : ℝ} {d₁ d₂ d₀ : Place → ℝ} {v : ℝ}
    {s : Sit Unit Room} (hs : s ∈ places)
    (he : (mixedChainData qU qL d₁ d₂ d₀ v).base.atEdge s = true) : s = away := by
  rcases EndlessChain.eq_or hs with rfl | rfl | rfl
  · exact absurd (mixedChain_moves_up.2.symm.trans he) (by simp)
  · exact absurd (mixedChain_moves_down.2.symm.trans he) (by simp)
  · rfl

variable {qU qL : ℝ} {d₁ d₂ d₀ : Place → ℝ} {v : ℝ}

/-- Unit goal counts solve the count recursion for every chain policy. -/
theorem mixedChain_countsOn (p : Sit Unit Room → Bool → ℝ) :
    (mixedChainData qU qL d₁ d₂ d₀ v).CountsOn places p chainCounts := by
  refine ⟨fun _ _ _ => le_rfl, ?_, ?_, ?_⟩
  · intro g s hs μ hμ
    rw [mixedChain_no_hand hs] at hμ
    simp at hμ
  · intro g s hs hn he
    obtain rfl := mixedChain_eq_away hs he
    rfl
  · intro g ix up hs hm
    rcases mixedChain_eq_moves hs hm with h | h
    · cases h
      simp [chainCounts, mixedChainData, mixedChainHierarchy, mixedChainModel, upHome,
        Meas.expect_add, Meas.expect_smul, smul_eq_mul] <;> ring
    · cases h
      simp [chainCounts, mixedChainData, mixedChainHierarchy, mixedChainModel, downHome,
        Meas.expect_add, Meas.expect_smul, smul_eq_mul] <;> ring

/-- A unit goal count at a situation makes its present power zero. -/
theorem mixedChain_powerOf_eq_zero_of_count {V : Unit → Sit Unit Room → ℝ}
    {s : Sit Unit Room} (hV : V () s = 1) :
    (mixedChainData qU qL d₁ d₂ d₀ v).powerOf V s = 0 := by
  rw [show (mixedChainData qU qL d₁ d₂ d₀ v).powerOf V s =
    (EndlessChain.chainData unitMetric (fun x _ => d₀ x) v).powerOf V s from rfl]
  rw [EndlessChain.powerOf_eq (by norm_num [unitMetric]) V s]
  norm_num [unitMetric, hV]

/-- The upper staying contribution, including its level-selected mixture. -/
theorem mixedChain_lowAfter_up_true (V : Unit → Sit Unit Room → ℝ)
    (W : Sit Unit Room → ℝ) (hV : V () upHome = 1) :
    (mixedChainData qU qL d₁ d₂ d₀ v).lowAfter V W
        (⟨(), Place.upper⟩ : Σ i, Room i) [] true =
      qU * (stayExp 1 (d₁ Place.upper) + expFactor 1 (d₁ Place.upper) * W upHome) +
        (1 - qU) * (stayExp 1 (d₂ Place.upper) +
          expFactor 1 (d₂ Place.upper) * W upHome) := by
  unfold OpenHier.lowAfter
  rw [show (mixedChainData qU qL d₁ d₂ d₀ v).powerOf V
      (⟨(), Place.upper⟩ :: []) = 0 from mixedChain_powerOf_eq_zero_of_count hV]
  simp [mixedChainData, mixedChainHierarchy, mixedChainModel, unitMetric,
    Meas.expect_add, Meas.expect_smul, smul_eq_mul, upHome]

/-- The fixed upper leaving contribution. -/
theorem mixedChain_lowAfter_up_false (V : Unit → Sit Unit Room → ℝ)
    (W : Sit Unit Room → ℝ) (hV : V () upHome = 1) :
    (mixedChainData qU qL d₁ d₂ d₀ v).lowAfter V W
        (⟨(), Place.upper⟩ : Σ i, Room i) [] false =
      stayExp 1 (d₀ Place.upper) + expFactor 1 (d₀ Place.upper) * W downHome := by
  unfold OpenHier.lowAfter
  rw [show (mixedChainData qU qL d₁ d₂ d₀ v).powerOf V
      (⟨(), Place.upper⟩ :: []) = 0 from mixedChain_powerOf_eq_zero_of_count hV]
  simp [mixedChainData, mixedChainHierarchy, mixedChainModel, unitMetric,
    Meas.expect_add, Meas.expect_smul, smul_eq_mul, upHome, downHome]

/-- The lower staying contribution, including its level-selected mixture. -/
theorem mixedChain_lowAfter_down_true (V : Unit → Sit Unit Room → ℝ)
    (W : Sit Unit Room → ℝ) (hV : V () downHome = 1) :
    (mixedChainData qU qL d₁ d₂ d₀ v).lowAfter V W
        (⟨(), Place.lower⟩ : Σ i, Room i) [] true =
      qL * (stayExp 1 (d₁ Place.lower) + expFactor 1 (d₁ Place.lower) * W downHome) +
        (1 - qL) * (stayExp 1 (d₂ Place.lower) +
          expFactor 1 (d₂ Place.lower) * W downHome) := by
  unfold OpenHier.lowAfter
  rw [show (mixedChainData qU qL d₁ d₂ d₀ v).powerOf V
      (⟨(), Place.lower⟩ :: []) = 0 from mixedChain_powerOf_eq_zero_of_count hV]
  simp [mixedChainData, mixedChainHierarchy, mixedChainModel, unitMetric,
    Meas.expect_add, Meas.expect_smul, smul_eq_mul, downHome]

/-- The fixed lower leaving contribution. -/
theorem mixedChain_lowAfter_down_false (V : Unit → Sit Unit Room → ℝ)
    (W : Sit Unit Room → ℝ) (hV : V () downHome = 1) :
    (mixedChainData qU qL d₁ d₂ d₀ v).lowAfter V W
        (⟨(), Place.lower⟩ : Σ i, Room i) [] false =
      stayExp 1 (d₀ Place.lower) + expFactor 1 (d₀ Place.lower) * W away := by
  unfold OpenHier.lowAfter
  rw [show (mixedChainData qU qL d₁ d₂ d₀ v).powerOf V
      (⟨(), Place.lower⟩ :: []) = 0 from mixedChain_powerOf_eq_zero_of_count hV]
  simp [mixedChainData, mixedChainHierarchy, mixedChainModel, unitMetric,
    Meas.expect_add, Meas.expect_smul, smul_eq_mul, downHome, away]

/-- At zero soft exponent the upper rule is uniform. -/
theorem mixedChain_ruleOfLevels_up (L : Sit Unit Room → ℝ) (a : Bool) :
    ruleOfLevels (mixedChainData qU qL d₁ d₂ d₀ v) L upHome a = 1 / 2 := by
  simp [ruleOfLevels, Hierarchy.menuAt, mixedChainData, mixedChainHierarchy, mixedChainModel,
    unitMetric, softRule, upHome, Meas.expect_add, Meas.expect_smul, smul_eq_mul]

/-- At zero soft exponent the lower rule is uniform. -/
theorem mixedChain_ruleOfLevels_down (L : Sit Unit Room → ℝ) (a : Bool) :
    ruleOfLevels (mixedChainData qU qL d₁ d₂ d₀ v) L downHome a = 1 / 2 := by
  simp [ruleOfLevels, Hierarchy.menuAt, mixedChainData, mixedChainHierarchy, mixedChainModel,
    unitMetric, softRule, downHome, Meas.expect_add, Meas.expect_smul, smul_eq_mul]

/-- The old-form upper rule is also uniform. -/
theorem mixedChain_ruleOf_up (W : Sit Unit Room → ℝ) (a : Bool) :
    (mixedChainData qU qL d₁ d₂ d₀ v).ruleOf W upHome a = 1 / 2 := by
  simp [OpenHier.ruleOf, Hierarchy.menuAt, mixedChainData, mixedChainHierarchy, mixedChainModel,
    unitMetric, softRule, upHome, Meas.expect_add, Meas.expect_smul, smul_eq_mul]

/-- The old-form lower rule is also uniform. -/
theorem mixedChain_ruleOf_down (W : Sit Unit Room → ℝ) (a : Bool) :
    (mixedChainData qU qL d₁ d₂ d₀ v).ruleOf W downHome a = 1 / 2 := by
  simp [OpenHier.ruleOf, Hierarchy.menuAt, mixedChainData, mixedChainHierarchy, mixedChainModel,
    unitMetric, softRule, downHome, Meas.expect_add, Meas.expect_smul, smul_eq_mul]

end SafeAgents.OpenHier.ChainNonunique
