import Trial.Rules.EndlessLevelReadingKernel
import Trial.Rules.EndlessChain

/-!
# A two-room chain whose transition kernels read long-term levels

The lower room is a one-room level-reading kernel with edge value `v`. Once its
value is known, the upper room is the same scalar kernel with that value as its
outside value. This file makes that nesting exact for the finite `OpenHier`
model and transfers existence and uniqueness from the scalar maps.
-/

namespace SafeAgents.OpenHier.ChainLevelReadingKernel

open Hierarchy Constrained
open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.WholeLow

/-! ### The finite two-room model -/

/-- A chain model whose two staying actions are two-point mixtures. The Boolean
action `true` stays and `false` leaves, as in `EndlessChain`. -/
noncomputable def mixedChainModel (qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ : ℝ) :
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
  moveLawOf x a :=
    match x, a with
    | Place.upper, true =>
        qU • Meas.pure (dU₁, Place.upper) + (1 - qU) • Meas.pure (dU₂, Place.upper)
    | Place.upper, false => Meas.pure (dU₀, Place.lower)
    | Place.lower, true =>
        qL • Meas.pure (dL₁, Place.lower) + (1 - qL) • Meas.pure (dL₂, Place.lower)
    | Place.lower, false => Meas.pure (dL₀, Place.edge)
    | Place.edge, _ => Meas.pure (0, Place.edge)
  rank x := match x with
    | Place.edge => 0
    | _ => 1

/-- The one-model hierarchy for the mixed chain. -/
noncomputable def mixedChainHierarchy (qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ : ℝ) :
    Hierarchy ℝ ℝ Unit Unit Bool Unit Room where
  model _ := mixedChainModel qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- Open-hierarchy data with unit metric, unit goal counts and edge value `v`. -/
noncomputable def mixedChainData (qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ) :
    OpenHier Unit Unit Bool Unit Room where
  base := mixedChainHierarchy qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀
  aimOf _ _ _ _ _ := 0
  par := unitMetric
  edgeV _ _ := 1
  edgeVL _ := v

/-- The family in which each mixture weight reads a supplied long-term level. -/
noncomputable def chainLevelData (φ : ℝ → ℝ) (dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ)
    (xU xL : ℝ) : OpenHier Unit Unit Bool Unit Room :=
  mixedChainData (φ xU) (φ xL) dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v

/-- A coupled solution whose two transition kernels read the levels at their own rooms. -/
def MoveCoupledChain (φ : ℝ → ℝ) (dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ)
    (p : Sit Unit Room → Bool → ℝ) (V : Unit → Sit Unit Room → ℝ)
    (L : Sit Unit Room → ℝ) : Prop :=
  Coupled (chainLevelData φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v (L upHome) (L downHome))
    places p V L

/-- The uniform policy on every two-action menu. -/
noncomputable def chainUniformPolicy : Sit Unit Room → Bool → ℝ := fun _ _ => 1 / 2

/-- Unit goal counts in all three situations. -/
def chainUnitCounts : Unit → Sit Unit Room → ℝ := fun _ _ => 1

/-- Positive values on the three situations, and one elsewhere. -/
noncomputable def chainVals (v wL wU : ℝ) : Sit Unit Room → ℝ := fun s =>
  if s = upHome then wU else if s = downHome then wL else if s = away then v else 1

/-- The canonical levels associated with explicit positive chain values. -/
noncomputable def canonicalChainLevel (v wL wU : ℝ) : Sit Unit Room → ℝ :=
  levelValues 1 (chainVals v wL wU)

/-! ### Basic finite-model equations -/

theorem mixedChain_no_hand {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {s : Sit Unit Room} (hs : s ∈ places) :
    (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).base.hand s = none := by
  rcases eq_or hs with rfl | rfl | rfl <;>
    simp [mixedChainData, mixedChainHierarchy, mixedChainModel, hand, enterStep, exitStep,
      upHome, downHome, away]

theorem mixedChain_moves_up {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ} :
    (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).Moves upHome := by
  constructor
  · exact mixedChain_no_hand upHome_mem
  · simp [mixedChainData, mixedChainHierarchy, mixedChainModel, atEdge, upHome]

theorem mixedChain_moves_down {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ} :
    (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).Moves downHome := by
  constructor
  · exact mixedChain_no_hand downHome_mem
  · simp [mixedChainData, mixedChainHierarchy, mixedChainModel, atEdge, downHome]

theorem mixedChain_edge_away {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ} :
    (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).base.atEdge away = true := by
  simp [mixedChainData, mixedChainHierarchy, mixedChainModel, atEdge, away]

theorem mixedChain_eq_moves {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {s : Sit Unit Room} (hs : s ∈ places)
    (hm : (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).Moves s) :
    s = upHome ∨ s = downHome := by
  rcases eq_or hs with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (mixedChain_edge_away.symm.trans hm.2) (by simp)

theorem mixedChain_eq_away {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {s : Sit Unit Room} (hs : s ∈ places)
    (he : (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).base.atEdge s = true) :
    s = away := by
  rcases eq_or hs with rfl | rfl | rfl
  · exact absurd (mixedChain_moves_up.2.symm.trans he) (by simp)
  · exact absurd (mixedChain_moves_down.2.symm.trans he) (by simp)
  · rfl

/-! ### Explicit values and uniform rules -/

theorem chainVals_up (v wL wU : ℝ) : chainVals v wL wU upHome = wU := by
  simp [chainVals, upHome, downHome, away]

theorem chainVals_down (v wL wU : ℝ) : chainVals v wL wU downHome = wL := by
  simp [chainVals, upHome, downHome, away]

theorem chainVals_away (v wL wU : ℝ) : chainVals v wL wU away = v := by
  simp [chainVals, upHome, downHome, away]

theorem chainVals_pos {v wL wU : ℝ} (hv : 0 < v) (hwL : 0 < wL) (hwU : 0 < wU)
    (s : Sit Unit Room) : 0 < chainVals v wL wU s := by
  unfold chainVals
  split
  · exact hwU
  · split
    · exact hwL
    · split
      · exact hv
      · exact zero_lt_one

theorem canonicalChainLevel_up (v wL wU : ℝ) :
    canonicalChainLevel v wL wU upHome = levelL 1 wU := by
  simp [canonicalChainLevel, levelValues, chainVals_up]

theorem canonicalChainLevel_down (v wL wU : ℝ) :
    canonicalChainLevel v wL wU downHome = levelL 1 wL := by
  simp [canonicalChainLevel, levelValues, chainVals_down]

theorem lowValues_canonicalChainLevel {v wL wU : ℝ}
    (hv : 0 < v) (hwL : 0 < wL) (hwU : 0 < wU) :
    lowValues 1 (canonicalChainLevel v wL wU) = chainVals v wL wU := by
  funext s
  exact lowOf_levelL one_ne_zero (chainVals_pos hv hwL hwU s)

theorem mixedChain_ruleOfLevels_eq_half {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {s : Sit Unit Room} (hs : s = upHome ∨ s = downHome)
    (L : Sit Unit Room → ℝ) (a : Bool) :
    ruleOfLevels (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v) L s a = 1 / 2 := by
  rcases hs with rfl | rfl <;>
    simp [ruleOfLevels, Hierarchy.menuAt, mixedChainData, mixedChainHierarchy, mixedChainModel,
      unitMetric, softRule, upHome, downHome]

theorem mixedChain_ruleOf_eq_half {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {s : Sit Unit Room} (hs : s = upHome ∨ s = downHome)
    (W : Sit Unit Room → ℝ) (a : Bool) :
    (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).ruleOf W s a = 1 / 2 := by
  rcases hs with rfl | rfl <;>
    simp [OpenHier.ruleOf, Hierarchy.menuAt, mixedChainData, mixedChainHierarchy, mixedChainModel,
      unitMetric, softRule, upHome, downHome]

/-! ### The two move contributions -/

theorem mixedChain_powerOf_up_eq_zero {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {V : Unit → Sit Unit Room → ℝ} (hV : V () upHome = 1) :
    (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).powerOf V upHome = 0 := by
  rw [show (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).powerOf V upHome =
    (chainData unitMetric (fun _ _ => (0 : ℝ)) v).powerOf V upHome from rfl]
  rw [SafeAgents.OpenHier.EndlessChain.powerOf_eq one_ne_zero]
  norm_num [unitMetric, hV]

theorem mixedChain_powerOf_down_eq_zero {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {V : Unit → Sit Unit Room → ℝ} (hV : V () downHome = 1) :
    (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).powerOf V downHome = 0 := by
  rw [show (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).powerOf V downHome =
    (chainData unitMetric (fun _ _ => (0 : ℝ)) v).powerOf V downHome from rfl]
  rw [SafeAgents.OpenHier.EndlessChain.powerOf_eq one_ne_zero]
  norm_num [unitMetric, hV]

theorem mixedChain_lowAfter_up_true {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v wU : ℝ}
    (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ)
    (hV : V () upHome = 1) (hW : W upHome = wU) :
    (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).lowAfter V W
      (⟨(), Place.upper⟩ : Σ i, Room i) [] true =
        qU * (stayExp 1 dU₁ + expFactor 1 dU₁ * wU) +
          (1 - qU) * (stayExp 1 dU₂ + expFactor 1 dU₂ * wU) := by
  unfold OpenHier.lowAfter
  rw [show (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).powerOf V
    (⟨(), Place.upper⟩ :: []) = 0 from mixedChain_powerOf_up_eq_zero hV]
  have hW' : W [⟨(), Place.upper⟩] = wU := hW
  simp [mixedChainData, mixedChainHierarchy, mixedChainModel, unitMetric,
    Meas.expect_add, Meas.expect_smul, smul_eq_mul, upHome, hW']

theorem mixedChain_lowAfter_up_false {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v wL : ℝ}
    (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ)
    (hV : V () upHome = 1) (hW : W downHome = wL) :
    (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).lowAfter V W
      (⟨(), Place.upper⟩ : Σ i, Room i) [] false =
        stayExp 1 dU₀ + expFactor 1 dU₀ * wL := by
  unfold OpenHier.lowAfter
  rw [show (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).powerOf V
    (⟨(), Place.upper⟩ :: []) = 0 from mixedChain_powerOf_up_eq_zero hV]
  have hW' : W [⟨(), Place.lower⟩] = wL := hW
  simp [mixedChainData, mixedChainHierarchy, mixedChainModel, unitMetric,
    smul_eq_mul, upHome, downHome, hW']

theorem mixedChain_lowAfter_down_true {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v wL : ℝ}
    (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ)
    (hV : V () downHome = 1) (hW : W downHome = wL) :
    (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).lowAfter V W
      (⟨(), Place.lower⟩ : Σ i, Room i) [] true =
        qL * (stayExp 1 dL₁ + expFactor 1 dL₁ * wL) +
          (1 - qL) * (stayExp 1 dL₂ + expFactor 1 dL₂ * wL) := by
  unfold OpenHier.lowAfter
  rw [show (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).powerOf V
    (⟨(), Place.lower⟩ :: []) = 0 from mixedChain_powerOf_down_eq_zero hV]
  have hW' : W [⟨(), Place.lower⟩] = wL := hW
  simp [mixedChainData, mixedChainHierarchy, mixedChainModel, unitMetric,
    Meas.expect_add, Meas.expect_smul, smul_eq_mul, downHome, hW']

theorem mixedChain_lowAfter_down_false {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v w : ℝ}
    (V : Unit → Sit Unit Room → ℝ) (W : Sit Unit Room → ℝ)
    (hV : V () downHome = 1) (hW : W away = w) :
    (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).lowAfter V W
      (⟨(), Place.lower⟩ : Σ i, Room i) [] false =
        stayExp 1 dL₀ + expFactor 1 dL₀ * w := by
  unfold OpenHier.lowAfter
  rw [show (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).powerOf V
    (⟨(), Place.lower⟩ :: []) = 0 from mixedChain_powerOf_down_eq_zero hV]
  have hW' : W [⟨(), Place.edge⟩] = w := hW
  simp [mixedChainData, mixedChainHierarchy, mixedChainModel, unitMetric,
    smul_eq_mul, downHome, away, hW']

/-! ### From a coupled chain to the nested scalar equations -/

theorem moveCoupledChain_lowValues_away {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ} {p : Sit Unit Room → Bool → ℝ}
    {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    lowValues 1 L away = v := by
  unfold MoveCoupledChain chainLevelData at hc
  have h := hc.levels.edge away away_mem (mixedChain_no_hand away_mem) mixedChain_edge_away
  simpa [lowValues, mixedChainData] using h

/-- Every coupled chain gives positive lower and upper fixed points.  The lower
map has edge value `v`; the upper map has the lower fixed point as outside value. -/
theorem moveCoupledChain_fixedPoints {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    0 < lowValues 1 L upHome ∧ 0 < lowValues 1 L downHome ∧
      selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v
        (lowValues 1 L downHome) = lowValues 1 L downHome ∧
      selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂)
        (lowValues 1 L downHome) (lowValues 1 L upHome) = lowValues 1 L upHome := by
  unfold MoveCoupledChain chainLevelData at hc
  let wU := lowValues 1 L upHome
  let wL := lowValues 1 L downHome
  change 0 < wU ∧ 0 < wL ∧
    selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v wL = wL ∧
    selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) wL wU = wU
  have hwU : 0 < wU := lowOf_pos 1 (L upHome)
  have hwL : 0 < wL := lowOf_pos 1 (L downHome)
  have hlevelU : levelL 1 wU = L upHome := by
    dsimp [wU, lowValues]
    exact levelL_lowOf one_ne_zero _
  have hlevelL : levelL 1 wL = L downHome := by
    dsimp [wL, lowValues]
    exact levelL_lowOf one_ne_zero _
  have hc' : Coupled
      (mixedChainData (φ (levelL 1 wU)) (φ (levelL 1 wL)) dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v)
      places p V L := by
    simpa only [hlevelU, hlevelL] using hc
  have hVup : V () upHome = 1 := by
    have h := hc'.counts.move () (⟨(), Place.upper⟩ : Σ i, Room i) [] upHome_mem
      mixedChain_moves_up
    simpa [mixedChainData, mixedChainHierarchy, mixedChainModel, upHome] using h
  have hVdown : V () downHome = 1 := by
    have h := hc'.counts.move () (⟨(), Place.lower⟩ : Σ i, Room i) [] downHome_mem
      mixedChain_moves_down
    simpa [mixedChainData, mixedChainHierarchy, mixedChainModel, downHome] using h
  have hWaway : lowValues 1 L away = v := by
    have h := hc'.levels.edge away away_mem (mixedChain_no_hand away_mem) mixedChain_edge_away
    simpa [lowValues, mixedChainData] using h
  have hpU (a : Bool) : p upHome a = 1 / 2 :=
    (hc'.rule upHome upHome_mem mixedChain_moves_up a).trans
      (mixedChain_ruleOfLevels_eq_half (Or.inl rfl) L a)
  have hpL (a : Bool) : p downHome a = 1 / 2 :=
    (hc'.rule downHome downHome_mem mixedChain_moves_down a).trans
      (mixedChain_ruleOfLevels_eq_half (Or.inr rfl) L a)
  have hmoveU := hc'.levels.move (⟨(), Place.upper⟩ : Σ i, Room i) [] upHome_mem
    mixedChain_moves_up
  change wU = ∑ a ∈ (Finset.univ : Finset Bool), p upHome a *
    (mixedChainData (φ (levelL 1 wU)) (φ (levelL 1 wL)) dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).lowAfter
      V (lowValues 1 L) (⟨(), Place.upper⟩ : Σ i, Room i) [] a at hmoveU
  rw [Fintype.sum_bool, hpU false, hpU true,
    mixedChain_lowAfter_up_false V (lowValues 1 L) hVup rfl,
    mixedChain_lowAfter_up_true V (lowValues 1 L) hVup rfl] at hmoveU
  have hstepU : wU = mixedLowStep (φ (levelL 1 wU)) dU₁ dU₂ dU₀ wL wU := by
    unfold mixedLowStep
    linear_combination hmoveU
  have hmoveL := hc'.levels.move (⟨(), Place.lower⟩ : Σ i, Room i) [] downHome_mem
    mixedChain_moves_down
  change wL = ∑ a ∈ (Finset.univ : Finset Bool), p downHome a *
    (mixedChainData (φ (levelL 1 wU)) (φ (levelL 1 wL)) dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).lowAfter
      V (lowValues 1 L) (⟨(), Place.lower⟩ : Σ i, Room i) [] a at hmoveL
  rw [Fintype.sum_bool, hpL false, hpL true,
    mixedChain_lowAfter_down_false V (lowValues 1 L) hVdown hWaway,
    mixedChain_lowAfter_down_true V (lowValues 1 L) hVdown rfl] at hmoveL
  have hstepL : wL = mixedLowStep (φ (levelL 1 wL)) dL₁ dL₂ dL₀ v wL := by
    unfold mixedLowStep
    linear_combination hmoveL
  have hdiscU : levelDiscount φ (expFactor 1 dU₁) (expFactor 1 dU₂) wU ≤ 1 :=
    levelDiscount_le_one hφ (expFactor_one_le_one hdU₁) (expFactor_one_le_one hdU₂)
  have hdiscL : levelDiscount φ (expFactor 1 dL₁) (expFactor 1 dL₂) wL ≤ 1 :=
    levelDiscount_le_one hφ (expFactor_one_le_one hdL₁) (expFactor_one_le_one hdL₂)
  have hdenU : 2 - levelDiscount φ (expFactor 1 dU₁) (expFactor 1 dU₂) wU ≠ 0 :=
    (two_sub_pos hdiscU).ne'
  have hdenL : 2 - levelDiscount φ (expFactor 1 dL₁) (expFactor 1 dL₂) wL ≠ 0 :=
    (two_sub_pos hdiscL).ne'
  exact ⟨hwU, hwL, (selfRoomMap_expFactor_eq_iff_mixedLowStep hdenL).2 hstepL,
    (selfRoomMap_expFactor_eq_iff_mixedLowStep hdenU).2 hstepU⟩

/-! ### From nested scalar fixed points to a coupled chain -/

theorem mixedChain_up_move_eq {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v wL wU : ℝ}
    (hstep : wU = mixedLowStep qU dU₁ dU₂ dU₀ wL wU) :
    chainVals v wL wU upHome = ∑ a ∈ (Finset.univ : Finset Bool),
      chainUniformPolicy upHome a *
        (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).lowAfter chainUnitCounts
          (chainVals v wL wU) (⟨(), Place.upper⟩ : Σ i, Room i) [] a := by
  rw [chainVals_up, Fintype.sum_bool,
    mixedChain_lowAfter_up_false chainUnitCounts (chainVals v wL wU) (by rfl)
      (chainVals_down v wL wU),
    mixedChain_lowAfter_up_true chainUnitCounts (chainVals v wL wU) (by rfl)
      (chainVals_up v wL wU)]
  unfold mixedLowStep at hstep
  simp only [chainUniformPolicy]
  linear_combination hstep

theorem mixedChain_down_move_eq {qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v wL wU : ℝ}
    (hstep : wL = mixedLowStep qL dL₁ dL₂ dL₀ v wL) :
    chainVals v wL wU downHome = ∑ a ∈ (Finset.univ : Finset Bool),
      chainUniformPolicy downHome a *
        (mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).lowAfter chainUnitCounts
          (chainVals v wL wU) (⟨(), Place.lower⟩ : Σ i, Room i) [] a := by
  rw [chainVals_down, Fintype.sum_bool,
    mixedChain_lowAfter_down_false chainUnitCounts (chainVals v wL wU) (by rfl)
      (chainVals_away v wL wU),
    mixedChain_lowAfter_down_true chainUnitCounts (chainVals v wL wU) (by rfl)
      (chainVals_down v wL wU)]
  unfold mixedLowStep at hstep
  simp only [chainUniformPolicy]
  linear_combination hstep

/-- Two positive scalar fixed points give a steady solution of the finite chain. -/
theorem mixedChain_steady_of_fixedPoints {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v wL wU : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂) (hv : 0 < v) (hwL : 0 < wL) (hwU : 0 < wU)
    (hfixedL : selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v wL = wL)
    (hfixedU : selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) wL wU = wU) :
    (mixedChainData (φ (levelL 1 wU)) (φ (levelL 1 wL)) dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).Steady
      places chainUniformPolicy chainUnitCounts (chainVals v wL wU) := by
  have hdiscU : levelDiscount φ (expFactor 1 dU₁) (expFactor 1 dU₂) wU ≤ 1 :=
    levelDiscount_le_one hφ (expFactor_one_le_one hdU₁) (expFactor_one_le_one hdU₂)
  have hdiscL : levelDiscount φ (expFactor 1 dL₁) (expFactor 1 dL₂) wL ≤ 1 :=
    levelDiscount_le_one hφ (expFactor_one_le_one hdL₁) (expFactor_one_le_one hdL₂)
  have hdenU : 2 - levelDiscount φ (expFactor 1 dU₁) (expFactor 1 dU₂) wU ≠ 0 :=
    (two_sub_pos hdiscU).ne'
  have hdenL : 2 - levelDiscount φ (expFactor 1 dL₁) (expFactor 1 dL₂) wL ≠ 0 :=
    (two_sub_pos hdiscL).ne'
  have hstepU : wU = mixedLowStep (φ (levelL 1 wU)) dU₁ dU₂ dU₀ wL wU :=
    (selfRoomMap_expFactor_eq_iff_mixedLowStep hdenU).1 hfixedU
  have hstepL : wL = mixedLowStep (φ (levelL 1 wL)) dL₁ dL₂ dL₀ v wL :=
    (selfRoomMap_expFactor_eq_iff_mixedLowStep hdenL).1 hfixedL
  refine { counts := ?_, lows := ?_, rule := ?_ }
  · refine { one_le := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro g s hs
      exact le_rfl
    · intro g s hs μ hμ
      rw [mixedChain_no_hand hs] at hμ
      simp at hμ
    · intro g s hs hn he
      cases mixedChain_eq_away hs he
      rfl
    · intro g ix up hs hm
      rcases mixedChain_eq_moves hs hm with h | h <;> cases h <;>
        simp [chainUnitCounts, mixedChainData, mixedChainHierarchy, mixedChainModel, upHome, downHome]
  · refine { pos := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro s hs
      exact chainVals_pos hv hwL hwU s
    · intro s hs μ hμ
      rw [mixedChain_no_hand hs] at hμ
      simp at hμ
    · intro s hs hn he
      cases mixedChain_eq_away hs he
      exact chainVals_away v wL wU
    · intro ix up hs hm
      rcases mixedChain_eq_moves hs hm with h | h
      · cases h
        exact mixedChain_up_move_eq hstepU
      · cases h
        exact mixedChain_down_move_eq hstepL
  · intro s hs hm a
    rcases mixedChain_eq_moves hs hm with h | h
    · cases h
      change 1 / 2 = (mixedChainData (φ (levelL 1 wU)) (φ (levelL 1 wL))
        dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).ruleOf (chainVals v wL wU) upHome a
      exact (mixedChain_ruleOf_eq_half (Or.inl rfl) (chainVals v wL wU) a).symm
    · cases h
      change 1 / 2 = (mixedChainData (φ (levelL 1 wU)) (φ (levelL 1 wL))
        dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).ruleOf (chainVals v wL wU) downHome a
      exact (mixedChain_ruleOf_eq_half (Or.inr rfl) (chainVals v wL wU) a).symm

/-- The explicit canonical coupled chain associated with two positive scalar fixed points. -/
theorem moveCoupledChain_of_fixedPoints {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v wL wU : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂) (hv : 0 < v) (hwL : 0 < wL) (hwU : 0 < wU)
    (hfixedL : selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v wL = wL)
    (hfixedU : selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) wL wU = wU) :
    MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v chainUniformPolicy chainUnitCounts
      (canonicalChainLevel v wL wU) := by
  have hs := mixedChain_steady_of_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hv hwL hwU hfixedL hfixedU
  have hc := coupled_of_steady_of_global_pos
    (N := mixedChainData (φ (levelL 1 wU)) (φ (levelL 1 wL)) dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v)
    (by norm_num [mixedChainData, unitMetric]) (chainVals_pos hv hwL hwU) hs
  unfold MoveCoupledChain chainLevelData
  rw [canonicalChainLevel_up, canonicalChainLevel_down]
  exact hc

/-- For canonical values, coupling is exactly the pair of nested scalar equations. -/
theorem moveCoupledChain_canonical_iff_fixedPoints {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v wL wU : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂) (hv : 0 < v) (hwL : 0 < wL) (hwU : 0 < wU) :
    MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v chainUniformPolicy chainUnitCounts
      (canonicalChainLevel v wL wU) ↔
    selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v wL = wL ∧
      selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) wL wU = wU := by
  constructor
  · intro hc
    have h := moveCoupledChain_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hc
    rw [lowValues_canonicalChainLevel hv hwL hwU] at h
    simp only [chainVals_up, chainVals_down] at h
    exact ⟨h.2.2.1, h.2.2.2⟩
  · rintro ⟨hfixedL, hfixedU⟩
    exact moveCoupledChain_of_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hv hwL hwU hfixedL hfixedU

/-- **Existence for the two-room level-reading kernel.**  Apply the one-room
scalar fixed-point theorem first downstream and then upstream. -/
theorem moveCoupledChain_exists_canonical {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    (hv : 0 < v) (hdU₀ : 0 < dU₀) (hdU₁ : 0 < dU₁) (hdU₂ : 0 < dU₂)
    (hdL₀ : 0 < dL₀) (hdL₁ : 0 < dL₁) (hdL₂ : 0 < dL₂) :
    ∃ wL wU : ℝ, 0 < wL ∧ 0 < wU ∧
      MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v chainUniformPolicy chainUnitCounts
        (canonicalChainLevel v wL wU) ∧
      selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v wL = wL ∧
      selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) wL wU = wU := by
  obtain ⟨wL, hwLmem, hfixedL⟩ := selfRoomMap_exists_fixedPoint
    (e₀ := expFactor 1 dL₀) (e₁ := expFactor 1 dL₁) (e₂ := expFactor 1 dL₂)
    hφc hφ hv (expFactor_pos _ _) (expFactor_one_le_one hdL₀.le)
    (expFactor_pos _ _) (expFactor_one_le_one hdL₁.le)
    (expFactor_pos _ _) (expFactor_one_le_one hdL₂.le)
  have hwL : 0 < wL := (lt_min zero_lt_one hv).trans_le hwLmem.1
  obtain ⟨wU, hwUmem, hfixedU⟩ := selfRoomMap_exists_fixedPoint
    (e₀ := expFactor 1 dU₀) (e₁ := expFactor 1 dU₁) (e₂ := expFactor 1 dU₂) (v := wL)
    hφc hφ hwL (expFactor_pos _ _) (expFactor_one_le_one hdU₀.le)
    (expFactor_pos _ _) (expFactor_one_le_one hdU₁.le)
    (expFactor_pos _ _) (expFactor_one_le_one hdU₂.le)
  have hwU : 0 < wU := (lt_min zero_lt_one hwL).trans_le hwUmem.1
  exact ⟨wL, wU, hwL, hwU,
    moveCoupledChain_of_fixedPoints hφ hdU₁.le hdU₂.le hdL₁.le hdL₂.le hv hwL hwU hfixedL hfixedU,
    hfixedL, hfixedU⟩

/-- Existence of some coupled policy, counts and levels for the mixed chain. -/
theorem moveCoupledChain_exists {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    (hv : 0 < v) (hdU₀ : 0 < dU₀) (hdU₁ : 0 < dU₁) (hdU₂ : 0 < dU₂)
    (hdL₀ : 0 < dL₀) (hdL₁ : 0 < dL₁) (hdL₂ : 0 < dL₂) :
    ∃ p V L, MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L := by
  obtain ⟨wL, wU, hwL, hwU, hc, hfixedL, hfixedU⟩ :=
    moveCoupledChain_exists_canonical hφc hφ hv hdU₀ hdU₁ hdU₂ hdL₀ hdL₁ hdL₂
  exact ⟨chainUniformPolicy, chainUnitCounts, canonicalChainLevel v wL wU, hc⟩

/-- At unit metric and zero soft-rule exponent, coupled existence is equivalent
to existence of a positive nested pair of scalar fixed points. -/
theorem moveCoupledChain_exists_iff_positive_fixedPoints {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂) (hv : 0 < v) :
    (∃ p V L, MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) ↔
      ∃ wL wU : ℝ, 0 < wL ∧ 0 < wU ∧
        selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v wL = wL ∧
        selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) wL wU = wU := by
  constructor
  · rintro ⟨p, V, L, hc⟩
    obtain ⟨hwU, hwL, hfixedL, hfixedU⟩ :=
      moveCoupledChain_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hc
    exact ⟨lowValues 1 L downHome, lowValues 1 L upHome, hwL, hwU, hfixedL, hfixedU⟩
  · rintro ⟨wL, wU, hwL, hwU, hfixedL, hfixedU⟩
    exact ⟨chainUniformPolicy, chainUnitCounts, canonicalChainLevel v wL wU,
      moveCoupledChain_of_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hv hwL hwU hfixedL hfixedU⟩

/-! ### Uniqueness transferred from the two scalar maps -/

/-- Any scalar uniqueness principles for the lower map and for the upper map at
every positive outside value give uniqueness of both coupled low values. -/
theorem moveCoupledChain_unique_values_of_scalar_unique {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ} {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (huniqueL : ∀ x y : ℝ, 0 < x → 0 < y →
      selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v x = x →
      selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v y = y → x = y)
    (huniqueU : ∀ z x y : ℝ, 0 < z → 0 < x → 0 < y →
      selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) z x = x →
      selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) z y = y → x = y)
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L)
    (hc' : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p' V' L') :
    lowValues 1 L downHome = lowValues 1 L' downHome ∧
      lowValues 1 L upHome = lowValues 1 L' upHome := by
  obtain ⟨hwU, hwL, hfixedL, hfixedU⟩ :=
    moveCoupledChain_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hc
  obtain ⟨hwU', hwL', hfixedL', hfixedU'⟩ :=
    moveCoupledChain_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hc'
  have hdown : lowValues 1 L downHome = lowValues 1 L' downHome :=
    huniqueL _ _ hwL hwL' hfixedL hfixedL'
  rw [← hdown] at hfixedU'
  have hup : lowValues 1 L upHome = lowValues 1 L' upHome :=
    huniqueU _ _ _ hwL hwU hwU' hfixedU hfixedU'
  exact ⟨hdown, hup⟩

theorem moveCoupledChain_policy_up_eq_half {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) (a : Bool) :
    p upHome a = 1 / 2 := by
  unfold MoveCoupledChain chainLevelData at hc
  exact (hc.rule upHome upHome_mem mixedChain_moves_up a).trans
    (mixedChain_ruleOfLevels_eq_half (Or.inl rfl) L a)

theorem moveCoupledChain_policy_down_eq_half {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) (a : Bool) :
    p downHome a = 1 / 2 := by
  unfold MoveCoupledChain chainLevelData at hc
  exact (hc.rule downHome downHome_mem mixedChain_moves_down a).trans
    (mixedChain_ruleOfLevels_eq_half (Or.inr rfl) L a)

/-- Scalar uniqueness gives level uniqueness on all three situations and policy
uniqueness at both move situations. -/
theorem moveCoupledChain_unique_on_places_of_scalar_unique {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ} {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (huniqueL : ∀ x y : ℝ, 0 < x → 0 < y →
      selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v x = x →
      selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v y = y → x = y)
    (huniqueU : ∀ z x y : ℝ, 0 < z → 0 < x → 0 < y →
      selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) z x = x →
      selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) z y = y → x = y)
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L)
    (hc' : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p' V' L') :
    (∀ s ∈ places, L s = L' s) ∧
      (∀ a, p upHome a = p' upHome a) ∧ (∀ a, p downHome a = p' downHome a) := by
  obtain ⟨hdown, hup⟩ := moveCoupledChain_unique_values_of_scalar_unique
    hφ hdU₁ hdU₂ hdL₁ hdL₂ huniqueL huniqueU hc hc'
  have hlevelU : L upHome = L' upHome := lowOf_inj one_ne_zero hup
  have hlevelL : L downHome = L' downHome := lowOf_inj one_ne_zero hdown
  have hlevelA : L away = L' away := lowOf_inj one_ne_zero
    ((moveCoupledChain_lowValues_away hc).trans (moveCoupledChain_lowValues_away hc').symm)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases eq_or hs with rfl | rfl | rfl
    · exact hlevelU
    · exact hlevelL
    · exact hlevelA
  · intro a
    exact (moveCoupledChain_policy_up_eq_half hc a).trans
      (moveCoupledChain_policy_up_eq_half hc' a).symm
  · intro a
    exact (moveCoupledChain_policy_down_eq_half hc a).trans
      (moveCoupledChain_policy_down_eq_half hc' a).symm

/-- Contraction of each scalar map on the positive half-line gives uniqueness
of the coupled levels and of both move policies.  The upper contraction is
uniform in its positive outside value. -/
theorem moveCoupledChain_unique_on_places_of_contractionOn {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v KL KU : ℝ} {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hKL0 : 0 ≤ KL) (hKL1 : KL < 1) (hKU0 : 0 ≤ KU) (hKU1 : KU < 1)
    (hcontractL : ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v x)
        (selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v y) ≤
        KL * dist x y)
    (hcontractU : ∀ z ∈ Ioi (0 : ℝ), ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) z x)
        (selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) z y) ≤
        KU * dist x y)
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L)
    (hc' : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p' V' L') :
    (∀ s ∈ places, L s = L' s) ∧
      (∀ a, p upHome a = p' upHome a) ∧ (∀ a, p downHome a = p' downHome a) := by
  apply moveCoupledChain_unique_on_places_of_scalar_unique hφ hdU₁ hdU₂ hdL₁ hdL₂ ?_ ?_ hc hc'
  · intro x y hx hy hfixed hfixed'
    exact fixedPoint_unique_of_contractionOn hKL0 hKL1 hcontractL hx hy hfixed hfixed'
  · intro z x y hz hx hy hfixed hfixed'
    exact fixedPoint_unique_of_contractionOn hKU0 hKU1 (hcontractU z hz) hx hy hfixed hfixed'

/-- Strict monotonicity of `w - F w` in each room gives the same uniqueness
conclusion, again with the upper hypothesis uniform in the outside value. -/
theorem moveCoupledChain_unique_on_places_of_strictMono_sub {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ} {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hmonoL : StrictMonoOn (fun x => x -
      selfRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v x) (Ioi 0))
    (hmonoU : ∀ z ∈ Ioi (0 : ℝ), StrictMonoOn (fun x => x -
      selfRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) z x) (Ioi 0))
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L)
    (hc' : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p' V' L') :
    (∀ s ∈ places, L s = L' s) ∧
      (∀ a, p upHome a = p' upHome a) ∧ (∀ a, p downHome a = p' downHome a) := by
  apply moveCoupledChain_unique_on_places_of_scalar_unique hφ hdU₁ hdU₂ hdL₁ hdL₂ ?_ ?_ hc hc'
  · intro x y hx hy hfixed hfixed'
    exact fixedPoint_unique_of_strictMono_sub hmonoL hx hy hfixed hfixed'
  · intro z x y hz hx hy hfixed hfixed'
    exact fixedPoint_unique_of_strictMono_sub (hmonoU z hz) hx hy hfixed hfixed'

/-! ### The explicit constant-half chain -/

/-- The common one-step discount when every duration is one. -/
noncomputable def halfChainDiscount : ℝ := expFactor 1 1

/-- The explicit lower value for constant-half reading, unit durations and edge value two. -/
noncomputable def halfChainLowerValue : ℝ := 2 / (2 - halfChainDiscount)

/-- The explicit upper value, using the lower value as its outside value. -/
noncomputable def halfChainUpperValue : ℝ :=
  1 + (halfChainDiscount / (2 - halfChainDiscount)) ^ 2

theorem halfChainDiscount_pos : 0 < halfChainDiscount := by
  exact expFactor_pos _ _

theorem halfChainDiscount_le_one : halfChainDiscount ≤ 1 := by
  exact expFactor_one_le_one (by norm_num)

theorem two_sub_halfChainDiscount_pos : 0 < 2 - halfChainDiscount :=
  two_sub_pos halfChainDiscount_le_one

theorem halfChainLowerValue_pos : 0 < halfChainLowerValue := by
  exact div_pos (by norm_num) two_sub_halfChainDiscount_pos

theorem halfChainUpperValue_pos : 0 < halfChainUpperValue := by
  have h := sq_nonneg (halfChainDiscount / (2 - halfChainDiscount))
  unfold halfChainUpperValue
  linarith

/-- For constant-half reading and three equal discounts, the scalar map is
independent of its argument and has a simple fractional form. -/
theorem selfRoomMap_constantHalf_unit (v w : ℝ) :
    selfRoomMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount v w =
      1 + halfChainDiscount * (v - 1) / (2 - halfChainDiscount) := by
  unfold selfRoomMap roomValueMap levelDiscount mixedDiscount constantHalf halfChainDiscount
  rw [show (1 / 2) * expFactor 1 1 + (1 - 1 / 2) * expFactor 1 1 = expFactor 1 1 by ring]

theorem halfChainLowerValue_sub_one :
    halfChainLowerValue - 1 = halfChainDiscount / (2 - halfChainDiscount) := by
  unfold halfChainLowerValue
  field_simp [two_sub_halfChainDiscount_pos.ne']
  <;> ring

theorem halfChainLowerValue_fixed :
    selfRoomMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount 2
      halfChainLowerValue = halfChainLowerValue := by
  rw [selfRoomMap_constantHalf_unit]
  unfold halfChainLowerValue
  field_simp [two_sub_halfChainDiscount_pos.ne']
  <;> ring

theorem halfChainUpperValue_fixed :
    selfRoomMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount
      halfChainLowerValue halfChainUpperValue = halfChainUpperValue := by
  rw [selfRoomMap_constantHalf_unit, halfChainLowerValue_sub_one]
  unfold halfChainUpperValue
  field_simp [two_sub_halfChainDiscount_pos.ne']
  <;> ring

/-- A constant scalar map has at most one fixed point, for every outside value. -/
theorem selfRoomMap_constantHalf_unit_unique {v x y : ℝ}
    (hx : selfRoomMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount v x = x)
    (hy : selfRoomMap constantHalf halfChainDiscount halfChainDiscount halfChainDiscount v y = y) :
    x = y := by
  rw [selfRoomMap_constantHalf_unit] at hx hy
  exact hx.symm.trans hy

end SafeAgents.OpenHier.ChainLevelReadingKernel
