import Trial.Rules.EndlessChainReconstruction
import Mathlib

/-!
# Reconstruction and comparative statics for an arbitrary finite room chain

A chain is a list of rooms ordered from the edge outwards.  If the list is
`[r₀, r₁, ...]`, the outside value for `r₀` is the edge value, and the outside
value for each later room is the preceding room's low value.  Thus the two-room
list `[lower, upper]` is exactly Main's `MoveCoupledChain` orientation.
-/

namespace SafeAgents.OpenHier.GeneralChainStatics

open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.OpenHier.ChainLevelReadingKernel
open SafeAgents.WholeLow

/-- The three durations attached to one room of a finite chain. -/
structure GeneralRoom where
  d₀ : ℝ
  d₁ : ℝ
  d₂ : ℝ

/-- The self-reading scalar map of one general chain room. -/
noncomputable def generalRoomMap (φ : ℝ → ℝ) (r : GeneralRoom) (outside w : ℝ) : ℝ :=
  selfRoomMap φ (expFactor 1 r.d₀) (expFactor 1 r.d₁) (expFactor 1 r.d₂) outside w

/-- Nested scalar fixed-point equations for a finite list of rooms.  The first
argument after `φ` is the value outside the first room; it is the edge value at
the outermost call and becomes the preceding room value at each recursive call. -/
inductive GeneralChainFixedPoints (φ : ℝ → ℝ) : ℝ → List GeneralRoom → List ℝ → Prop where
  | edge (v : ℝ) : GeneralChainFixedPoints φ v [] []
  | room {v : ℝ} {r : GeneralRoom} {rs : List GeneralRoom} {w : ℝ} {ws : List ℝ} :
      generalRoomMap φ r v w = w →
      GeneralChainFixedPoints φ w rs ws →
      GeneralChainFixedPoints φ v (r :: rs) (w :: ws)

/-- Low values of a list of long-term levels. -/
noncomputable def generalChainLowValues (L : List ℝ) : List ℝ :=
  L.map (lowOf 1)

/-- Canonical long-term levels reconstructed from a list of positive low values. -/
noncomputable def reconstructedGeneralChainLevel (w : List ℝ) : List ℝ :=
  w.map (levelL 1)

/-- Levels are recovered exactly from their low values, without a positivity
assumption on the levels themselves. -/
theorem reconstructedGeneralChainLevel_lowValues (L : List ℝ) :
    reconstructedGeneralChainLevel (generalChainLowValues L) = L := by
  simp [reconstructedGeneralChainLevel, generalChainLowValues, List.map_map,
    Function.comp_def, levelL_lowOf one_ne_zero]

/-- Low values are recovered exactly from canonical levels when all the low
values are positive. -/
theorem generalChainLowValues_reconstructed {w : List ℝ}
    (hw : w.Forall fun x => 0 < x) :
    generalChainLowValues (reconstructedGeneralChainLevel w) = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
      rw [List.forall_cons] at hw
      simp only [reconstructedGeneralChainLevel, generalChainLowValues, List.map_cons]
      rw [lowOf_levelL one_ne_zero hw.1]
      congr 1
      simpa only [reconstructedGeneralChainLevel, generalChainLowValues, List.map_map,
        Function.comp_def] using ih hw.2

/-- A list of levels is determined by its list of low values. -/
theorem generalChainLevels_eq_iff_lowValues_eq {L L' : List ℝ} :
    L = L' ↔ generalChainLowValues L = generalChainLowValues L' := by
  constructor
  · rintro rfl
    rfl
  · intro h
    have h' := congrArg reconstructedGeneralChainLevel h
    rwa [reconstructedGeneralChainLevel_lowValues,
      reconstructedGeneralChainLevel_lowValues] at h'

/-- The general predicate on two rooms is precisely the nested pair of scalar
equations used by Main's two-room kernel. -/
theorem generalChainFixedPoints_two_rooms {φ : ℝ → ℝ} {v wL wU : ℝ}
    {rL rU : GeneralRoom} :
    GeneralChainFixedPoints φ v [rL, rU] [wL, wU] ↔
      generalRoomMap φ rL v wL = wL ∧ generalRoomMap φ rU wL wU = wU := by
  constructor
  · intro h
    cases h with
    | room hL htail =>
        cases htail with
        | room hU htail =>
            cases htail
            exact ⟨hL, hU⟩
  · rintro ⟨hL, hU⟩
    exact .room hL (.room hU (.edge wU))

/-- Every coupled solution of Main's two-room kernel gives a solution of the
general finite-list recursion, in the orientation `[lower, upper]`. -/
theorem moveCoupledChain_generalChainFixedPoints
    {φ : ℝ → ℝ} {dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v : ℝ}
    {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {L : Sit Unit Room → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hdU₁ : 0 ≤ dU₁) (hdU₂ : 0 ≤ dU₂)
    (hdL₁ : 0 ≤ dL₁) (hdL₂ : 0 ≤ dL₂)
    (hc : MoveCoupledChain φ dU₁ dU₂ dU₀ dL₁ dL₂ dL₀ v p V L) :
    GeneralChainFixedPoints φ v
      [⟨dL₀, dL₁, dL₂⟩, ⟨dU₀, dU₁, dU₂⟩]
      [lowValues 1 L downHome, lowValues 1 L upHome] := by
  obtain ⟨hwU, hwL, hfixedL, hfixedU⟩ :=
    moveCoupledChain_fixedPoints hφ hdU₁ hdU₂ hdL₁ hdL₂ hc
  apply GeneralChainFixedPoints.room
  · simpa only [generalRoomMap] using hfixedL
  apply GeneralChainFixedPoints.room
  · simpa only [generalRoomMap] using hfixedU
  exact .edge (lowValues 1 L upHome)

/-- The general reconstruction on two low values agrees with Main's canonical
chain levels at the lower and upper home situations. -/
theorem reconstructedGeneralChainLevel_two_rooms (v wL wU : ℝ) :
    reconstructedGeneralChainLevel [wL, wU] =
      [canonicalChainLevel v wL wU downHome, canonicalChainLevel v wL wU upHome] := by
  change [levelL 1 wL, levelL 1 wU] = _
  rw [canonicalChainLevel_down, canonicalChainLevel_up]

/-- The two home levels of any level function are reconstructed from their low
values; no coupled-solution hypothesis is needed for this coordinate identity. -/
theorem home_levels_eq_reconstructedGeneralChainLevel (L : Sit Unit Room → ℝ) :
    [L downHome, L upHome] =
      reconstructedGeneralChainLevel
        [lowValues 1 L downHome, lowValues 1 L upHome] := by
  simp [reconstructedGeneralChainLevel, lowValues, levelL_lowOf one_ne_zero]

/-! ### Constant reading with room-dependent durations -/

/-- A reading law that uses the same probability in every room and at every level. -/
noncomputable def constantGeneralReading (q : ℝ) : ℝ → ℝ := fun _ => q

/-- The explicit value map of a room when its reading probability is constant. -/
noncomputable def constantGeneralRoomValue (q : ℝ) (r : GeneralRoom) (outside : ℝ) : ℝ :=
  roomValueMap (expFactor 1 r.d₀) outside
    (mixedDiscount q (expFactor 1 r.d₁) (expFactor 1 r.d₂))

/-- A constant-reading room map does not depend on its own value argument. -/
theorem generalRoomMap_constantGeneralReading (q : ℝ) (r : GeneralRoom) (outside w : ℝ) :
    generalRoomMap (constantGeneralReading q) r outside w =
      constantGeneralRoomValue q r outside := by
  rfl

/-- Backward values for a constant-reading finite chain.  The edge/outside value
is supplied separately and is not included in the returned room-value list. -/
noncomputable def constantGeneralChainValues (q : ℝ) : ℝ → List GeneralRoom → List ℝ
  | _, [] => []
  | outside, r :: rs =>
      constantGeneralRoomValue q r outside ::
        constantGeneralChainValues q (constantGeneralRoomValue q r outside) rs

/-- The backward constant-reading values solve every nested scalar equation. -/
theorem constantGeneralChainValues_fixed (q : ℝ) (outside : ℝ) (rooms : List GeneralRoom) :
    GeneralChainFixedPoints (constantGeneralReading q) outside rooms
      (constantGeneralChainValues q outside rooms) := by
  induction rooms generalizing outside with
  | nil => exact .edge outside
  | cons r rs ih =>
      rw [constantGeneralChainValues]
      apply GeneralChainFixedPoints.room
      · rw [generalRoomMap_constantGeneralReading]
      · exact ih _

/-- The head value of any constant-reading fixed point is forced explicitly. -/
theorem head_eq_constantGeneralRoomValue_of_fixed
    {q outside : ℝ} {r : GeneralRoom} {rs : List GeneralRoom} {w : ℝ} {ws : List ℝ}
    (h : GeneralChainFixedPoints (constantGeneralReading q) outside (r :: rs) (w :: ws)) :
    w = constantGeneralRoomValue q r outside := by
  cases h with
  | room hfixed htail =>
      exact hfixed.symm.trans (generalRoomMap_constantGeneralReading q r outside w)

/-- Every constant-reading fixed point is the explicit backward value list. -/
theorem fixed_eq_constantGeneralChainValues
    {q outside : ℝ} {rooms : List GeneralRoom} {values : List ℝ}
    (h : GeneralChainFixedPoints (constantGeneralReading q) outside rooms values) :
    values = constantGeneralChainValues q outside rooms := by
  induction h with
  | edge outside => rfl
  | room hfixed htail ih =>
      rw [constantGeneralChainValues]
      have hhead := head_eq_constantGeneralRoomValue_of_fixed
        (GeneralChainFixedPoints.room hfixed htail)
      rw [hhead] at ih ⊢
      rw [ih]

/-- Constant reading gives uniqueness of the whole finite room-value list,
without any additional contraction hypothesis. -/
theorem generalChainFixedPoints_unique_constant
    {q outside : ℝ} {rooms : List GeneralRoom} {values values' : List ℝ}
    (h : GeneralChainFixedPoints (constantGeneralReading q) outside rooms values)
    (h' : GeneralChainFixedPoints (constantGeneralReading q) outside rooms values') :
    values = values' :=
  (fixed_eq_constantGeneralChainValues h).trans
    (fixed_eq_constantGeneralChainValues h').symm

/-! ### Edge-value comparative statics -/

/-- The staying discount of a constant-reading room is positive. -/
theorem constantGeneralDiscount_pos {q : ℝ} {r : GeneralRoom}
    (hq : q ∈ Icc (0 : ℝ) 1) :
    0 < mixedDiscount q (expFactor 1 r.d₁) (expFactor 1 r.d₂) :=
  mixedDiscount_pos hq (expFactor_pos _ _) (expFactor_pos _ _)

/-- The staying discount is at most one for nonnegative staying durations. -/
theorem constantGeneralDiscount_le_one {q : ℝ} {r : GeneralRoom}
    (hq : q ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ r.d₁) (hd₂ : 0 ≤ r.d₂) :
    mixedDiscount q (expFactor 1 r.d₁) (expFactor 1 r.d₂) ≤ 1 :=
  mixedDiscount_le_one hq (expFactor_one_le_one hd₁) (expFactor_one_le_one hd₂)

/-- A constant-reading room value is monotone in its outside value. -/
theorem constantGeneralRoomValue_mono {q outside outside' : ℝ} {r : GeneralRoom}
    (hq : q ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ r.d₁) (hd₂ : 0 ≤ r.d₂)
    (h : outside ≤ outside') :
    constantGeneralRoomValue q r outside ≤ constantGeneralRoomValue q r outside' := by
  have hden : 0 < 2 - mixedDiscount q (expFactor 1 r.d₁) (expFactor 1 r.d₂) :=
    two_sub_pos (constantGeneralDiscount_le_one hq hd₁ hd₂)
  have hnum : expFactor 1 r.d₀ * (outside - 1) ≤
      expFactor 1 r.d₀ * (outside' - 1) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right h 1) (expFactor_pos _ _).le
  have hdiv := (div_le_div_iff_of_pos_right hden).2 hnum
  unfold constantGeneralRoomValue roomValueMap
  linarith

/-- A constant-reading room value is strictly monotone in its outside value. -/
theorem constantGeneralRoomValue_strictMono {q outside outside' : ℝ} {r : GeneralRoom}
    (hq : q ∈ Icc (0 : ℝ) 1) (hd₁ : 0 ≤ r.d₁) (hd₂ : 0 ≤ r.d₂)
    (h : outside < outside') :
    constantGeneralRoomValue q r outside < constantGeneralRoomValue q r outside' := by
  have hden : 0 < 2 - mixedDiscount q (expFactor 1 r.d₁) (expFactor 1 r.d₂) :=
    two_sub_pos (constantGeneralDiscount_le_one hq hd₁ hd₂)
  have hnum : expFactor 1 r.d₀ * (outside - 1) <
      expFactor 1 r.d₀ * (outside' - 1) :=
    mul_lt_mul_of_pos_left (sub_lt_sub_right h 1) (expFactor_pos _ _)
  have hdiv := (div_lt_div_iff_of_pos_right hden).2 hnum
  unfold constantGeneralRoomValue roomValueMap
  linarith

/-- Backward values are componentwise monotone in the edge value. -/
theorem constantGeneralChainValues_mono {q outside outside' : ℝ} {rooms : List GeneralRoom}
    (hq : q ∈ Icc (0 : ℝ) 1)
    (hd : rooms.Forall fun r => 0 ≤ r.d₀ ∧ 0 ≤ r.d₁ ∧ 0 ≤ r.d₂)
    (h : outside ≤ outside') :
    (constantGeneralChainValues q outside rooms).Forall₂ (· ≤ ·)
      (constantGeneralChainValues q outside' rooms) := by
  induction rooms generalizing outside outside' with
  | nil => exact .nil
  | cons r rs ih =>
      rw [List.forall_cons] at hd
      simp only [constantGeneralChainValues]
      have hhead : constantGeneralRoomValue q r outside ≤
          constantGeneralRoomValue q r outside' :=
        constantGeneralRoomValue_mono hq hd.1.2.1 hd.1.2.2 h
      exact .cons hhead (ih hd.2 hhead)

/-- Backward values are componentwise strictly monotone in the edge value. -/
theorem constantGeneralChainValues_strictMono {q outside outside' : ℝ}
    {rooms : List GeneralRoom} (hq : q ∈ Icc (0 : ℝ) 1)
    (hd : rooms.Forall fun r => 0 ≤ r.d₀ ∧ 0 ≤ r.d₁ ∧ 0 ≤ r.d₂)
    (h : outside < outside') :
    (constantGeneralChainValues q outside rooms).Forall₂ (· < ·)
      (constantGeneralChainValues q outside' rooms) := by
  induction rooms generalizing outside outside' with
  | nil => exact .nil
  | cons r rs ih =>
      rw [List.forall_cons] at hd
      simp only [constantGeneralChainValues]
      have hhead : constantGeneralRoomValue q r outside <
          constantGeneralRoomValue q r outside' :=
        constantGeneralRoomValue_strictMono hq hd.1.2.1 hd.1.2.2 h
      exact .cons hhead (ih hd.2 hhead)

/-- Comparative statics for arbitrary constant-reading fixed points, not just
for the canonical backward construction. -/
theorem generalChainFixedPoints_mono_constant
    {q outside outside' : ℝ} {rooms : List GeneralRoom} {values values' : List ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1)
    (hd : rooms.Forall fun r => 0 ≤ r.d₀ ∧ 0 ≤ r.d₁ ∧ 0 ≤ r.d₂)
    (h : outside ≤ outside')
    (hfixed : GeneralChainFixedPoints (constantGeneralReading q) outside rooms values)
    (hfixed' : GeneralChainFixedPoints (constantGeneralReading q) outside' rooms values') :
    values.Forall₂ (· ≤ ·) values' := by
  rw [fixed_eq_constantGeneralChainValues hfixed, fixed_eq_constantGeneralChainValues hfixed']
  exact constantGeneralChainValues_mono hq hd h

/-- Strict edge-value comparative statics for arbitrary constant-reading fixed
points. -/
theorem generalChainFixedPoints_strictMono_constant
    {q outside outside' : ℝ} {rooms : List GeneralRoom} {values values' : List ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1)
    (hd : rooms.Forall fun r => 0 ≤ r.d₀ ∧ 0 ≤ r.d₁ ∧ 0 ≤ r.d₂)
    (h : outside < outside')
    (hfixed : GeneralChainFixedPoints (constantGeneralReading q) outside rooms values)
    (hfixed' : GeneralChainFixedPoints (constantGeneralReading q) outside' rooms values') :
    values.Forall₂ (· < ·) values' := by
  rw [fixed_eq_constantGeneralChainValues hfixed, fixed_eq_constantGeneralChainValues hfixed']
  exact constantGeneralChainValues_strictMono hq hd h

/-! ### Positivity of the backward values -/

/-- One explicit constant-reading room value is positive. -/
theorem constantGeneralRoomValue_pos {q outside : ℝ} {r : GeneralRoom}
    (hq : q ∈ Icc (0 : ℝ) 1) (hd₀ : 0 ≤ r.d₀) (hd₁ : 0 ≤ r.d₁) (hd₂ : 0 ≤ r.d₂)
    (houtside : 0 < outside) : 0 < constantGeneralRoomValue q r outside := by
  have hmem := roomValueMap_mem_Icc (e₀ := expFactor 1 r.d₀) (v := outside)
    (e := mixedDiscount q (expFactor 1 r.d₁) (expFactor 1 r.d₂)) houtside
    (expFactor_pos _ _) (expFactor_one_le_one hd₀)
    (constantGeneralDiscount_pos hq) (constantGeneralDiscount_le_one hq hd₁ hd₂)
  have hmem' : constantGeneralRoomValue q r outside ∈ Icc (min 1 outside) (max 1 outside) := by
    simpa only [constantGeneralRoomValue] using hmem
  exact (lt_min zero_lt_one houtside).trans_le hmem'.1

/-- Every backward room value is positive when the edge value is positive. -/
theorem constantGeneralChainValues_pos {q outside : ℝ} {rooms : List GeneralRoom}
    (hq : q ∈ Icc (0 : ℝ) 1)
    (hd : rooms.Forall fun r => 0 ≤ r.d₀ ∧ 0 ≤ r.d₁ ∧ 0 ≤ r.d₂)
    (houtside : 0 < outside) :
    (constantGeneralChainValues q outside rooms).Forall fun x => 0 < x := by
  induction rooms generalizing outside with
  | nil => simp [constantGeneralChainValues, List.Forall]
  | cons r rs ih =>
      rw [List.forall_cons] at hd
      simp only [constantGeneralChainValues, List.forall_cons]
      have hhead : 0 < constantGeneralRoomValue q r outside :=
        constantGeneralRoomValue_pos hq hd.1.1 hd.1.2.1 hd.1.2.2 houtside
      exact ⟨hhead, ih hd.2 hhead⟩

end SafeAgents.OpenHier.GeneralChainStatics
