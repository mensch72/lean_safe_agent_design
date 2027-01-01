import Trial.Rules.EndlessChainLevelReadingKernel
import Trial.Rules.EndlessChainNonunique

/-!
# Target-reading two-room chain

In the self-reading chain of `EndlessChainLevelReadingKernel` the staying weight
of each room reads the long-term level of that same room.  Here we study the
variant in which each room reads the long-term level of its *target*: the
upper room reads the lower room's level, while the lower room reads the edge
level.  Both scalar equations then become explicit constant equations, so
existence and uniqueness need no continuity or contraction hypothesis.
-/

namespace SafeAgents.OpenHier.TargetReadingChain

open Set Function
open SafeAgents.WholeLow
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.OpenHier.ChainLevelReadingKernel

/-! ### Target-reading scalar maps and explicit values -/

/-- The one-room map when the staying weight reads the level of a target count
`t`, while the room's leaving action has value `v`.  The map is independent of
the room's own count. -/
noncomputable def targetRoomMap (φ : ℝ → ℝ) (e₀ e₁ e₂ t v : ℝ) : ℝ :=
  roomValueMap e₀ v (levelDiscount φ e₁ e₂ t)

/-- The target-reading counterpart of `mixedLowStep`: the weight `q` is the
target level's weight, not a function of the room's own count. -/
theorem roomValueMap_expFactor_eq_iff_mixedLowStep {q d₁ d₂ d₀ v w : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    roomValueMap (expFactor 1 d₀) v
        (mixedDiscount q (expFactor 1 d₁) (expFactor 1 d₂)) = w ↔
      w = mixedLowStep q d₁ d₂ d₀ v w := by
  have hdisc : mixedDiscount q (expFactor 1 d₁) (expFactor 1 d₂) ≤ 1 :=
    mixedDiscount_le_one hq (expFactor_one_le_one hd₁) (expFactor_one_le_one hd₂)
  have hden : 2 - mixedDiscount q (expFactor 1 d₁) (expFactor 1 d₂) ≠ 0 :=
    (two_sub_pos hdisc).ne'
  have hstep : mixedLowStep q d₁ d₂ d₀ v w =
      1 + mixedDiscount q (expFactor 1 d₁) (expFactor 1 d₂) * (w - 1) / 2 +
        expFactor 1 d₀ * (v - 1) / 2 := by
    unfold mixedLowStep
    rw [stayExp_one, stayExp_one, stayExp_one]
    unfold mixedDiscount
    ring
  rw [hstep]
  unfold roomValueMap
  field_simp [hden]
  constructor <;> intro h <;> linear_combination -h

/-- The explicit value of a target-reading room.  It lies between `1` and the
outside value whenever the level law is probability-valued and durations are
nonnegative. -/
theorem targetRoomMap_mem_Icc {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {d₀ d₁ d₂ t v : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hv : 0 < v) :
    targetRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) t v ∈
      Icc (min 1 v) (max 1 v) := by
  unfold targetRoomMap
  exact roomValueMap_mem_Icc hv (expFactor_pos _ _) (expFactor_one_le_one hd₀)
    (levelDiscount_pos (w := t) hφ (expFactor_pos _ _) (expFactor_pos _ _))
    (levelDiscount_le_one (w := t) hφ (expFactor_one_le_one hd₁)
      (expFactor_one_le_one hd₂))

/-- Every target-reading room value is positive when the outside value is. -/
theorem targetRoomMap_pos {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {d₀ d₁ d₂ t v : ℝ} (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hv : 0 < v) :
    0 < targetRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) t v :=
  (lt_min zero_lt_one hv).trans_le
    (targetRoomMap_mem_Icc hφ hd₀ hd₁ hd₂ hv).1

/-- The explicit lower-room value when the lower room reads the edge level. -/
noncomputable def targetLowerValue (φ : ℝ → ℝ) (dL₀ dL₁ dL₂ v : ℝ) : ℝ :=
  targetRoomMap φ (expFactor 1 dL₀) (expFactor 1 dL₁) (expFactor 1 dL₂) v v

/-- The explicit upper-room value when the upper room reads the lower room's
level `wL`. -/
noncomputable def targetUpperValue (φ : ℝ → ℝ) (dU₀ dU₁ dU₂ wL : ℝ) : ℝ :=
  targetRoomMap φ (expFactor 1 dU₀) (expFactor 1 dU₁) (expFactor 1 dU₂) wL wL

theorem targetLowerValue_pos {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {dL₀ dL₁ dL₂ v : ℝ} (hdL₀ : 0 ≤ dL₀) (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hv : 0 < v) : 0 < targetLowerValue φ dL₀ dL₁ dL₂ v :=
  targetRoomMap_pos hφ hdL₀ hdL₁ hdL₂ hv

theorem targetUpperValue_pos {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {dU₀ dU₁ dU₂ wL : ℝ} (hdU₀ : 0 ≤ dU₀) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hwL : 0 < wL) : 0 < targetUpperValue φ dU₀ dU₁ dU₂ wL :=
  targetRoomMap_pos hφ hdU₀ hdU₁ hdU₂ hwL

/-! ### The target-reading finite chain -/

/-- Level data in which the upper staying weight reads the lower level `xL`
and the lower staying weight reads the edge level `xE`. -/
noncomputable def targetLevelData (φ : ℝ → ℝ)
    (dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v xL xE : ℝ) : OpenHier Unit Unit Bool Unit Room :=
  mixedChainData (φ xL) (φ xE) dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v

/-- A coupled solution of the target-reading chain. -/
def TargetCoupledChain (φ : ℝ → ℝ) (dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ)
    (p : Sit Unit Room → Bool → ℝ) (V : Unit → Sit Unit Room → ℝ)
    (L : Sit Unit Room → ℝ) : Prop :=
  Coupled (targetLevelData φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v (L downHome) (L away))
    places p V L

theorem canonicalChainLevel_away (v wL wU : ℝ) :
    canonicalChainLevel v wL wU away = levelL 1 v := by
  simp [canonicalChainLevel, levelValues, chainVals, upHome, downHome, away]

/-- The edge equation for every target-reading coupled chain. -/
theorem targetCoupledChain_lowValues_away {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ} {p : Sit Unit Room → Bool → ℝ}
    {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hc : TargetCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    lowValues 1 L away = v := by
  unfold TargetCoupledChain targetLevelData at hc
  have h := hc.levels.edge away away_mem (mixedChain_no_hand away_mem) mixedChain_edge_away
  simpa [lowValues, mixedChainData] using h

/-- Any target-reading coupled chain is forced to have the explicit target
values in both rooms. -/
theorem targetCoupledChain_fixedPoints {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ} {p : Sit Unit Room → Bool → ℝ}
    {V : Unit → Sit Unit Room → ℝ} {L : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂) (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hc : TargetCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    0 < lowValues 1 L upHome ∧ 0 < lowValues 1 L downHome ∧
      targetLowerValue φ dL₀ dL₁ dL₂ v = lowValues 1 L downHome ∧
      targetUpperValue φ dU₀ dU₁ dU₂ (lowValues 1 L downHome) =
        lowValues 1 L upHome := by
  unfold TargetCoupledChain targetLevelData at hc
  let wU := lowValues 1 L upHome
  let wL := lowValues 1 L downHome
  change 0 < wU ∧ 0 < wL ∧
    targetLowerValue φ dL₀ dL₁ dL₂ v = wL ∧
    targetUpperValue φ dU₀ dU₁ dU₂ wL = wU
  have hwU : 0 < wU := lowOf_pos 1 (L upHome)
  have hwL : 0 < wL := lowOf_pos 1 (L downHome)
  have hlevelU : levelL 1 wU = L upHome := by
    dsimp [wU, lowValues]
    exact levelL_lowOf one_ne_zero _
  have hlevelL : levelL 1 wL = L downHome := by
    dsimp [wL, lowValues]
    exact levelL_lowOf one_ne_zero _
  have hWaway : lowValues 1 L away = v := by
    have h := hc.levels.edge away away_mem (mixedChain_no_hand away_mem) mixedChain_edge_away
    simpa [lowValues, mixedChainData] using h
  dsimp [lowValues] at hWaway
  have hlevelE : levelL 1 v = L away := by
    rw [← hWaway]
    exact levelL_lowOf one_ne_zero (L away)
  have hc' : Coupled
      (mixedChainData (φ (levelL 1 wL)) (φ (levelL 1 v))
        dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v) places p V L := by
    simpa only [hlevelL, hlevelE] using hc
  have hVup : V () upHome = 1 := by
    have h := hc'.counts.move () (⟨(), Place.upper⟩ : Σ i, Room i) [] upHome_mem
      mixedChain_moves_up
    simpa [mixedChainData, mixedChainHierarchy, mixedChainModel, upHome] using h
  have hVdown : V () downHome = 1 := by
    have h := hc'.counts.move () (⟨(), Place.lower⟩ : Σ i, Room i) [] downHome_mem
      mixedChain_moves_down
    simpa [mixedChainData, mixedChainHierarchy, mixedChainModel, downHome] using h
  have hpU (a : Bool) : p upHome a = 1 / 2 :=
    (hc'.rule upHome upHome_mem mixedChain_moves_up a).trans
      (mixedChain_ruleOfLevels_eq_half (Or.inl rfl) L a)
  have hpL (a : Bool) : p downHome a = 1 / 2 :=
    (hc'.rule downHome downHome_mem mixedChain_moves_down a).trans
      (mixedChain_ruleOfLevels_eq_half (Or.inr rfl) L a)
  have hmoveU := hc'.levels.move (⟨(), Place.upper⟩ : Σ i, Room i) [] upHome_mem
    mixedChain_moves_up
  change wU = ∑ a ∈ (Finset.univ : Finset Bool), p upHome a *
    (mixedChainData (φ (levelL 1 wL)) (φ (levelL 1 v))
      dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).lowAfter
        V (lowValues 1 L) (⟨(), Place.upper⟩ : Σ i, Room i) [] a at hmoveU
  rw [Fintype.sum_bool, hpU false, hpU true,
    mixedChain_lowAfter_up_false V (lowValues 1 L) hVup rfl,
    mixedChain_lowAfter_up_true V (lowValues 1 L) hVup rfl] at hmoveU
  have hstepU : wU = mixedLowStep (φ (levelL 1 wL)) dU₁ dU₂ dU₀ wL wU := by
    unfold mixedLowStep
    linear_combination hmoveU
  have hmoveL := hc'.levels.move (⟨(), Place.lower⟩ : Σ i, Room i) [] downHome_mem
    mixedChain_moves_down
  change wL = ∑ a ∈ (Finset.univ : Finset Bool), p downHome a *
    (mixedChainData (φ (levelL 1 wL)) (φ (levelL 1 v))
      dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v).lowAfter
        V (lowValues 1 L) (⟨(), Place.lower⟩ : Σ i, Room i) [] a at hmoveL
  rw [Fintype.sum_bool, hpL false, hpL true,
    mixedChain_lowAfter_down_false V (lowValues 1 L) hVdown hWaway,
    mixedChain_lowAfter_down_true V (lowValues 1 L) hVdown rfl] at hmoveL
  have hstepL : wL = mixedLowStep (φ (levelL 1 v)) dL₁ dL₂ dL₀ v wL := by
    unfold mixedLowStep
    linear_combination hmoveL
  have htargetL : targetLowerValue φ dL₀ dL₁ dL₂ v = wL := by
    have h := (roomValueMap_expFactor_eq_iff_mixedLowStep
      (q := φ (levelL 1 v)) (d₁ := dL₁) (d₂ := dL₂) (d₀ := dL₀) (v := v) (w := wL)
      (hφ _) hdL₁ hdL₂).2 hstepL
    simpa [targetLowerValue, targetRoomMap, levelDiscount] using h
  have htargetU : targetUpperValue φ dU₀ dU₁ dU₂ wL = wU := by
    have h := (roomValueMap_expFactor_eq_iff_mixedLowStep
      (q := φ (levelL 1 wL)) (d₁ := dU₁) (d₂ := dU₂) (d₀ := dU₀)
      (v := wL) (w := wU) (hφ _) hdU₁ hdU₂).2 hstepU
    simpa [targetUpperValue, targetRoomMap, levelDiscount] using h
  exact ⟨hwU, hwL, htargetL, htargetU⟩

/-- The upper and lower explicit values give a canonical target-reading chain
solution. -/
theorem targetCoupledChain_of_values {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v wL wU : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂) (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hv : 0 < v) (hwL : 0 < wL) (hwU : 0 < wU)
    (hfixedL : targetLowerValue φ dL₀ dL₁ dL₂ v = wL)
    (hfixedU : targetUpperValue φ dU₀ dU₁ dU₂ wL = wU) :
    TargetCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v chainUniformPolicy chainUnitCounts
      (canonicalChainLevel v wL wU) := by
  let qU := φ (levelL 1 wL)
  let qL := φ (levelL 1 v)
  let N := mixedChainData qU qL dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v
  have hstepL : wL = mixedLowStep qL dL₁ dL₂ dL₀ v wL := by
    have hroom : roomValueMap (expFactor 1 dL₀) v
        (mixedDiscount qL (expFactor 1 dL₁) (expFactor 1 dL₂)) = wL := by
      simpa [qL, targetLowerValue, targetRoomMap, levelDiscount] using hfixedL
    exact (roomValueMap_expFactor_eq_iff_mixedLowStep (q := qL)
      (d₁ := dL₁) (d₂ := dL₂) (d₀ := dL₀) (v := v) (w := wL)
      (hφ _) hdL₁ hdL₂).1 hroom
  have hstepU : wU = mixedLowStep qU dU₁ dU₂ dU₀ wL wU := by
    have hroom : roomValueMap (expFactor 1 dU₀) wL
        (mixedDiscount qU (expFactor 1 dU₁) (expFactor 1 dU₂)) = wU := by
      simpa [qU, targetUpperValue, targetRoomMap, levelDiscount] using hfixedU
    exact (roomValueMap_expFactor_eq_iff_mixedLowStep (q := qU)
      (d₁ := dU₁) (d₂ := dU₂) (d₀ := dU₀) (v := wL) (w := wU)
      (hφ _) hdU₁ hdU₂).1 hroom
  have hs : N.Steady places chainUniformPolicy chainUnitCounts (chainVals v wL wU) := by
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
          simp [N, chainUnitCounts, mixedChainData, mixedChainHierarchy, mixedChainModel,
            upHome, downHome]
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
          exact mixedChain_up_move_eq (qU := qU) (qL := qL) hstepU
        · cases h
          exact mixedChain_down_move_eq (qU := qU) (qL := qL) hstepL
    · intro s hs hm a
      rcases mixedChain_eq_moves hs hm with h | h
      · cases h
        change 1 / 2 = N.ruleOf (chainVals v wL wU) upHome a
        exact (mixedChain_ruleOf_eq_half (Or.inl rfl) (chainVals v wL wU) a).symm
      · cases h
        change 1 / 2 = N.ruleOf (chainVals v wL wU) downHome a
        exact (mixedChain_ruleOf_eq_half (Or.inr rfl) (chainVals v wL wU) a).symm
  have hc := coupled_of_steady_of_global_pos (N := N)
    (by norm_num [N, mixedChainData, unitMetric]) (chainVals_pos hv hwL hwU) hs
  unfold TargetCoupledChain targetLevelData
  rw [canonicalChainLevel_down, canonicalChainLevel_away]
  exact hc

/-- **Existence for the target-reading chain**, with explicit positive values. -/
theorem targetCoupledChain_exists_canonical {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hdU₁ : 0 < dU₁) (hdU₂ : 0 < dU₂) (hdU₀ : 0 < dU₀)
    (hdL₁ : 0 < dL₁) (hdL₂ : 0 < dL₂) (hdL₀ : 0 < dL₀) :
    ∃ wL wU : ℝ, 0 < wL ∧ 0 < wU ∧
      wL = targetLowerValue φ dL₀ dL₁ dL₂ v ∧
      wU = targetUpperValue φ dU₀ dU₁ dU₂ wL ∧
      TargetCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v chainUniformPolicy chainUnitCounts
        (canonicalChainLevel v wL wU) := by
  let wL := targetLowerValue φ dL₀ dL₁ dL₂ v
  let wU := targetUpperValue φ dU₀ dU₁ dU₂ wL
  have hwL : 0 < wL :=
    targetLowerValue_pos hφ hdL₀.le hdL₁.le hdL₂.le hv
  have hwU : 0 < wU :=
    targetUpperValue_pos hφ hdU₀.le hdU₁.le hdU₂.le hwL
  refine ⟨wL, wU, hwL, hwU, rfl, rfl, ?_⟩
  exact targetCoupledChain_of_values hφ hdU₁.le hdU₂.le hdL₁.le hdL₂.le
    hv hwL hwU rfl rfl

/-- Existence of a target-reading coupled policy, counts and levels for every
probability-valued (not necessarily continuous) level law. -/
theorem targetCoupledChain_exists {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    (hv : 0 < v) (hdU₁ : 0 < dU₁) (hdU₂ : 0 < dU₂) (hdU₀ : 0 < dU₀)
    (hdL₁ : 0 < dL₁) (hdL₂ : 0 < dL₂) (hdL₀ : 0 < dL₀) :
    ∃ p V L, TargetCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L := by
  obtain ⟨wL, wU, _hwL, _hwU, _hL, _hU, hc⟩ :=
    targetCoupledChain_exists_canonical hφ hv hdU₁ hdU₂ hdU₀ hdL₁ hdL₂ hdL₀
  exact ⟨chainUniformPolicy, chainUnitCounts, canonicalChainLevel v wL wU, hc⟩

/-- For canonical values, being a target-reading chain solution is exactly the
pair of explicit target-value equations. -/
theorem targetCoupledChain_canonical_iff {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v wL wU : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂) (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hv : 0 < v) (hwL : 0 < wL) (hwU : 0 < wU) :
    TargetCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v chainUniformPolicy chainUnitCounts
        (canonicalChainLevel v wL wU) ↔
      wL = targetLowerValue φ dL₀ dL₁ dL₂ v ∧
        wU = targetUpperValue φ dU₀ dU₁ dU₂ wL := by
  constructor
  · intro hc
    obtain ⟨_hwU, _hwL, hL, hU⟩ :=
      targetCoupledChain_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hc
    rw [lowValues_canonicalChainLevel hv hwL hwU] at hL hU
    simp only [chainVals_down, chainVals_up] at hL hU
    exact ⟨hL.symm, hU.symm⟩
  · rintro ⟨hL, hU⟩
    exact targetCoupledChain_of_values hφ hdU₁ hdU₂ hdL₁ hdL₂ hv hwL hwU
      hL.symm hU.symm

/-- The target-reading chain has a unique coupled level on every place and
unique uniform move policies, with no continuity or contraction assumptions. -/
theorem targetCoupledChain_unique_on_places {φ : ℝ → ℝ}
    {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ} {p p' : Sit Unit Room → Bool → ℝ}
    {V V' : Unit → Sit Unit Room → ℝ} {L L' : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂) (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hc : TargetCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L)
    (hc' : TargetCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p' V' L') :
    (∀ s ∈ places, L s = L' s) ∧
      (∀ a, p upHome a = p' upHome a) ∧ (∀ a, p downHome a = p' downHome a) := by
  obtain ⟨_hwU, _hwL, hL, hU⟩ :=
    targetCoupledChain_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hc
  obtain ⟨_hwU', _hwL', hL', hU'⟩ :=
    targetCoupledChain_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hc'
  have hdown : lowValues 1 L downHome = lowValues 1 L' downHome :=
    hL.symm.trans hL'
  have hup : lowValues 1 L upHome = lowValues 1 L' upHome := by
    rw [← hdown] at hU'
    exact hU.symm.trans hU'
  have hlevelU : L upHome = L' upHome := lowOf_inj one_ne_zero hup
  have hlevelL : L downHome = L' downHome := lowOf_inj one_ne_zero hdown
  have hlevelA : L away = L' away := lowOf_inj one_ne_zero
    ((targetCoupledChain_lowValues_away hc).trans
      (targetCoupledChain_lowValues_away hc').symm)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases eq_or hs with rfl | rfl | rfl
    · exact hlevelU
    · exact hlevelL
    · exact hlevelA
  · intro a
    have hp : p upHome a = 1 / 2 := by
      unfold TargetCoupledChain targetLevelData at hc
      exact (hc.rule upHome upHome_mem mixedChain_moves_up a).trans
        (mixedChain_ruleOfLevels_eq_half (Or.inl rfl) L a)
    have hp' : p' upHome a = 1 / 2 := by
      unfold TargetCoupledChain targetLevelData at hc'
      exact (hc'.rule upHome upHome_mem mixedChain_moves_up a).trans
        (mixedChain_ruleOfLevels_eq_half (Or.inl rfl) L' a)
    exact hp.trans hp'.symm
  · intro a
    have hp : p downHome a = 1 / 2 := by
      unfold TargetCoupledChain targetLevelData at hc
      exact (hc.rule downHome downHome_mem mixedChain_moves_down a).trans
        (mixedChain_ruleOfLevels_eq_half (Or.inr rfl) L a)
    have hp' : p' downHome a = 1 / 2 := by
      unfold TargetCoupledChain targetLevelData at hc'
      exact (hc'.rule downHome downHome_mem mixedChain_moves_down a).trans
        (mixedChain_ruleOfLevels_eq_half (Or.inr rfl) L' a)
    exact hp.trans hp'.symm

/-! ### Relation to the self-reading chain -/

/-- If the level law is constant, target reading and self reading select the
same kernel, so the two coupled predicates coincide. -/
theorem targetCoupledChain_iff_moveCoupledChain_of_constant {φ : ℝ → ℝ} {c : ℝ}
    (hφ : ∀ x, φ x = c) {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    (p : Sit Unit Room → Bool → ℝ) (V : Unit → Sit Unit Room → ℝ)
    (L : Sit Unit Room → ℝ) :
    TargetCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L ↔
      MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L := by
  unfold TargetCoupledChain targetLevelData MoveCoupledChain chainLevelData
  simp only [hφ]


/-! ### Strict comparison with self reading via `twoFixedΦ` -/

section NonuniqueComparison

/-- Positive duration realizing discount `1/2`. -/
noncomputable def dHalf : ℝ := -Real.log (1 / 2)

/-- Positive duration realizing discount `4/5`. -/
noncomputable def dFourFifths : ℝ := -Real.log (4 / 5)

/-- Positive duration realizing discount `2/5`. -/
noncomputable def dTwoFifths : ℝ := -Real.log (2 / 5)

theorem dHalf_pos : 0 < dHalf := by
  unfold dHalf
  exact SafeAgents.OpenHier.ChainNonunique.neg_log_pos_of_lt_one
    (by norm_num) (by norm_num)

theorem dFourFifths_pos : 0 < dFourFifths := by
  unfold dFourFifths
  exact SafeAgents.OpenHier.ChainNonunique.neg_log_pos_of_lt_one
    (by norm_num) (by norm_num)

theorem dTwoFifths_pos : 0 < dTwoFifths := by
  unfold dTwoFifths
  exact SafeAgents.OpenHier.ChainNonunique.neg_log_pos_of_lt_one
    (by norm_num) (by norm_num)

theorem expFactor_dHalf : expFactor 1 dHalf = 1 / 2 := by
  unfold dHalf
  exact SafeAgents.OpenHier.ChainNonunique.expFactor_one_neg_log (by norm_num)

theorem expFactor_dFourFifths : expFactor 1 dFourFifths = 4 / 5 := by
  unfold dFourFifths
  exact SafeAgents.OpenHier.ChainNonunique.expFactor_one_neg_log (by norm_num)

theorem expFactor_dTwoFifths : expFactor 1 dTwoFifths = 2 / 5 := by
  unfold dTwoFifths
  exact SafeAgents.OpenHier.ChainNonunique.expFactor_one_neg_log (by norm_num)

theorem levelL_one_two : levelL 1 2 = -1 := by
  unfold levelL
  rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num

theorem levelL_fixedB_lt_levelL_fixedA :
    levelL 1 SafeAgents.OpenHier.ChainNonunique.fixedB <
      levelL 1 SafeAgents.OpenHier.ChainNonunique.fixedA := by
  unfold levelL
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog : Real.logb 2 SafeAgents.OpenHier.ChainNonunique.fixedA <
      Real.logb 2 SafeAgents.OpenHier.ChainNonunique.fixedB :=
    Real.logb_lt_logb hb (by norm_num [SafeAgents.OpenHier.ChainNonunique.fixedA])
      (by norm_num [SafeAgents.OpenHier.ChainNonunique.fixedA,
        SafeAgents.OpenHier.ChainNonunique.fixedB])
  norm_num only [one_div, one_mul]
  linarith

theorem levelL_one_two_lt_levelL_fixedB :
    levelL 1 2 < levelL 1 SafeAgents.OpenHier.ChainNonunique.fixedB := by
  rw [levelL_one_two]
  unfold levelL
  have hb : (1 : ℝ) < 2 := by norm_num
  have hlog_lt : Real.logb 2 SafeAgents.OpenHier.ChainNonunique.fixedB <
      Real.logb 2 2 :=
    Real.logb_lt_logb hb (by norm_num [SafeAgents.OpenHier.ChainNonunique.fixedB])
      (by norm_num [SafeAgents.OpenHier.ChainNonunique.fixedB])
  rw [Real.logb_self_eq_one hb] at hlog_lt
  norm_num only [one_div, one_mul]
  linarith

/-- On the decreasing side of `clampedInterpolation`, a point at or left of the
second abscissa is clamped to the prescribed value `q₂ = 1`. -/
theorem clampedInterpolation_eq_one_of_le_right
    {x₁ x₂ q₁ q₂ x : ℝ}
    (hx21 : x₂ < x₁) (hq₁ : q₁ ≤ 1) (hq₂ : q₂ = 1) (hx : x ≤ x₂) :
    SafeAgents.OpenHier.ChainNonunique.clampedInterpolation x₁ x₂ q₁ q₂ x = 1 := by
  have hden_neg : x₂ - x₁ < 0 := by linarith
  have hratio : 1 ≤ (x - x₁) / (x₂ - x₁) := by
    rw [le_div_iff_of_neg hden_neg]
    linarith
  have hnonneg : 0 ≤ 1 - q₁ := sub_nonneg.2 hq₁
  have hraw : 1 ≤ q₁ + (x - x₁) * (q₂ - q₁) / (x₂ - x₁) := by
    rw [hq₂]
    have hmul : (x - x₁) * (1 - q₁) / (x₂ - x₁) =
        ((x - x₁) / (x₂ - x₁)) * (1 - q₁) := by ring
    rw [hmul]
    have hprod : 1 * (1 - q₁) ≤ ((x - x₁) / (x₂ - x₁)) * (1 - q₁) :=
      mul_le_mul_of_nonneg_right hratio hnonneg
    linarith
  unfold SafeAgents.OpenHier.ChainNonunique.clampedInterpolation
  rw [min_eq_left hraw]
  norm_num

/-- At edge count `2` the prescribed two-fixed law reads the top weight `1`. -/
theorem twoFixedΦ_at_level_two :
    SafeAgents.OpenHier.ChainNonunique.twoFixedΦ (levelL 1 2) = 1 := by
  unfold SafeAgents.OpenHier.ChainNonunique.twoFixedΦ
  exact clampedInterpolation_eq_one_of_le_right
    levelL_fixedB_lt_levelL_fixedA (by norm_num) (by norm_num)
    (le_of_lt levelL_one_two_lt_levelL_fixedB)

/-- For the two-fixed law and edge value `2`, the target-reading lower room
value is exactly `fixedB = 17/12`. -/
theorem targetLowerValue_twoFixedΦ :
    targetLowerValue SafeAgents.OpenHier.ChainNonunique.twoFixedΦ
        dHalf dFourFifths dTwoFifths 2 =
      SafeAgents.OpenHier.ChainNonunique.fixedB := by
  unfold targetLowerValue targetRoomMap levelDiscount roomValueMap
  rw [expFactor_dHalf, expFactor_dFourFifths, expFactor_dTwoFifths,
    twoFixedΦ_at_level_two]
  unfold mixedDiscount SafeAgents.OpenHier.ChainNonunique.fixedB
  norm_num

/-- For the same data, with lower room value `fixedB`, the target-reading upper
room value is `169/144`. -/
theorem targetUpperValue_twoFixedΦ :
    targetUpperValue SafeAgents.OpenHier.ChainNonunique.twoFixedΦ
        dHalf dFourFifths dTwoFifths SafeAgents.OpenHier.ChainNonunique.fixedB =
      169 / 144 := by
  unfold targetUpperValue targetRoomMap levelDiscount roomValueMap
  rw [expFactor_dHalf, expFactor_dFourFifths, expFactor_dTwoFifths,
    SafeAgents.OpenHier.ChainNonunique.twoFixedΦ_level_fixedB]
  unfold mixedDiscount SafeAgents.OpenHier.ChainNonunique.fixedB
  norm_num

/-- Target reading and self reading differ strictly for the same continuous
level law and positive durations: the target-reading coupled solution has lower
value `fixedB`, while a self-reading coupled solution has lower value `fixedA`. -/
theorem targetReading_and_selfReading_values_differ :
    ∃ p V L p' V' L',
      TargetCoupledChain SafeAgents.OpenHier.ChainNonunique.twoFixedΦ
          dFourFifths dTwoFifths dHalf dFourFifths dTwoFifths dHalf 2 p V L ∧
        MoveCoupledChain SafeAgents.OpenHier.ChainNonunique.twoFixedΦ
          dFourFifths dTwoFifths dHalf dFourFifths dTwoFifths dHalf 2 p' V' L' ∧
        lowValues 1 L downHome = SafeAgents.OpenHier.ChainNonunique.fixedB ∧
        lowValues 1 L' downHome = SafeAgents.OpenHier.ChainNonunique.fixedA := by
  have hφ : ∀ x, SafeAgents.OpenHier.ChainNonunique.twoFixedΦ x ∈ Icc (0 : ℝ) 1 :=
    SafeAgents.OpenHier.ChainNonunique.twoFixedΦ_mem_Icc
  have hd0 : 0 ≤ dHalf := dHalf_pos.le
  have hd1 : 0 ≤ dFourFifths := dFourFifths_pos.le
  have hd2 : 0 ≤ dTwoFifths := dTwoFifths_pos.le
  have hv : (0 : ℝ) < 2 := by norm_num
  -- Target-reading solution, using the explicit lower value `fixedB`.
  let wLT : ℝ := targetLowerValue SafeAgents.OpenHier.ChainNonunique.twoFixedΦ
    dHalf dFourFifths dTwoFifths 2
  let wUT : ℝ := targetUpperValue SafeAgents.OpenHier.ChainNonunique.twoFixedΦ
    dHalf dFourFifths dTwoFifths wLT
  have hwLT : 0 < wLT := by
    dsimp [wLT]
    exact targetLowerValue_pos hφ hd0 hd1 hd2 hv
  have hwUT : 0 < wUT := by
    dsimp [wUT]
    exact targetUpperValue_pos hφ hd0 hd1 hd2 hwLT
  have hcT : TargetCoupledChain SafeAgents.OpenHier.ChainNonunique.twoFixedΦ
      dFourFifths dTwoFifths dHalf dFourFifths dTwoFifths dHalf 2
      chainUniformPolicy chainUnitCounts (canonicalChainLevel 2 wLT wUT) :=
    targetCoupledChain_of_values hφ hd1 hd2 hd1 hd2 hv hwLT hwUT rfl rfl
  have hTdown : lowValues 1 (canonicalChainLevel 2 wLT wUT) downHome =
      SafeAgents.OpenHier.ChainNonunique.fixedB := by
    rw [lowValues_canonicalChainLevel hv hwLT hwUT, chainVals_down]
    dsimp [wLT]
    exact targetLowerValue_twoFixedΦ
  -- Self-reading solution with lower value `fixedA`, and any positive upper
  -- fixed point supplied by the one-room existence theorem.
  have hfixL : selfRoomMap SafeAgents.OpenHier.ChainNonunique.twoFixedΦ
      (expFactor 1 dHalf) (expFactor 1 dFourFifths) (expFactor 1 dTwoFifths)
      2 SafeAgents.OpenHier.ChainNonunique.fixedA =
        SafeAgents.OpenHier.ChainNonunique.fixedA := by
    rw [expFactor_dHalf, expFactor_dFourFifths, expFactor_dTwoFifths]
    exact SafeAgents.OpenHier.ChainNonunique.selfRoomMap_twoFixedΦ_fixedA
  obtain ⟨wU, hwUmem, hfixU⟩ := selfRoomMap_exists_fixedPoint
    (φ := SafeAgents.OpenHier.ChainNonunique.twoFixedΦ)
    (e₀ := expFactor 1 dHalf) (e₁ := expFactor 1 dFourFifths)
    (e₂ := expFactor 1 dTwoFifths) (v := SafeAgents.OpenHier.ChainNonunique.fixedA)
    SafeAgents.OpenHier.ChainNonunique.continuous_twoFixedΦ hφ
    SafeAgents.OpenHier.ChainNonunique.fixedA_pos
    (expFactor_pos _ _) (expFactor_one_le_one hd0)
    (expFactor_pos _ _) (expFactor_one_le_one hd1)
    (expFactor_pos _ _) (expFactor_one_le_one hd2)
  have hwU : 0 < wU :=
    (lt_min zero_lt_one SafeAgents.OpenHier.ChainNonunique.fixedA_pos).trans_le hwUmem.1
  have hcS : MoveCoupledChain SafeAgents.OpenHier.ChainNonunique.twoFixedΦ
      dFourFifths dTwoFifths dHalf dFourFifths dTwoFifths dHalf 2
      chainUniformPolicy chainUnitCounts
        (canonicalChainLevel 2 SafeAgents.OpenHier.ChainNonunique.fixedA wU) :=
    moveCoupledChain_of_fixedPoints (φ := SafeAgents.OpenHier.ChainNonunique.twoFixedΦ)
      hφ hd1 hd2 hd1 hd2 hv SafeAgents.OpenHier.ChainNonunique.fixedA_pos hwU
      hfixL hfixU
  have hSdown : lowValues 1
      (canonicalChainLevel 2 SafeAgents.OpenHier.ChainNonunique.fixedA wU) downHome =
      SafeAgents.OpenHier.ChainNonunique.fixedA := by
    rw [lowValues_canonicalChainLevel hv SafeAgents.OpenHier.ChainNonunique.fixedA_pos hwU,
      chainVals_down]
  exact ⟨chainUniformPolicy, chainUnitCounts, canonicalChainLevel 2 wLT wUT,
    chainUniformPolicy, chainUnitCounts,
    canonicalChainLevel 2 SafeAgents.OpenHier.ChainNonunique.fixedA wU,
    hcT, hcS, hTdown, hSdown⟩

/-- Corollary: the two readings admit solutions with strictly different lower
home values for the same continuous level law and positive durations. -/
theorem targetReading_selfReading_downHome_ne :
    ∃ p V L p' V' L',
      TargetCoupledChain SafeAgents.OpenHier.ChainNonunique.twoFixedΦ
          dFourFifths dTwoFifths dHalf dFourFifths dTwoFifths dHalf 2 p V L ∧
        MoveCoupledChain SafeAgents.OpenHier.ChainNonunique.twoFixedΦ
          dFourFifths dTwoFifths dHalf dFourFifths dTwoFifths dHalf 2 p' V' L' ∧
        lowValues 1 L downHome ≠ lowValues 1 L' downHome := by
  obtain ⟨p, V, L, p', V', L', hcT, hcS, hT, hS⟩ :=
    targetReading_and_selfReading_values_differ
  refine ⟨p, V, L, p', V', L', hcT, hcS, ?_⟩
  rw [hT, hS]
  exact Ne.symm SafeAgents.OpenHier.ChainNonunique.fixedA_ne_fixedB

end NonuniqueComparison

end SafeAgents.OpenHier.TargetReadingChain
