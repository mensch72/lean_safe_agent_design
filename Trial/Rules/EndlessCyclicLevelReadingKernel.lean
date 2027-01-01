import Trial.Rules.EndlessLevelReadingKernel
import Trial.Rules.EndlessChainProductContraction
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A finite cyclic arrangement of level-reading rooms

There are `n` rooms and no edge state.  In room `i`, action `true` stays in
room `i` with the level-dependent duration mixture, while action `false` moves
to `finRotate n i`.  Thus the last room wraps to room zero.  The file reduces
`Coupled` solutions to the cyclic scalar system and back.
-/

namespace SafeAgents.OpenHier.CyclicLevelReadingKernel

open Hierarchy Constrained
open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.WholeLow

/-! ### States, situations, and the cyclic model -/

/-- The state type of an `n`-room cycle. -/
abbrev CyclicRoom (n : ℕ) : Unit → Type := fun _ => Fin n

/-- The cyclic successor; in particular, the last room wraps to zero. -/
def cyclicSuccessor (n : ℕ) (i : Fin n) : Fin n := finRotate n i

@[simp] theorem cyclicSuccessor_apply (n : ℕ) [NeZero n] (i : Fin n) :
    cyclicSuccessor n i = i + 1 := by
  exact finRotate_apply i

/-- The singleton situation at room `i`. -/
def cyclicSit (n : ℕ) (i : Fin n) : Sit Unit (CyclicRoom n) := [⟨(), i⟩]

/-- All singleton room situations. -/
noncomputable def cyclicPlaces (n : ℕ) : Finset (Sit Unit (CyclicRoom n)) :=
  Finset.univ.image (cyclicSit n)

theorem cyclicSit_mem (n : ℕ) (i : Fin n) : cyclicSit n i ∈ cyclicPlaces n := by
  unfold cyclicPlaces
  exact Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩

theorem eq_cyclicSit_of_mem {n : ℕ} {s : Sit Unit (CyclicRoom n)}
    (hs : s ∈ cyclicPlaces n) : ∃ i : Fin n, s = cyclicSit n i := by
  unfold cyclicPlaces at hs
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hs
  exact ⟨i, rfl⟩

theorem cyclicSit_inj {n : ℕ} {i j : Fin n}
    (h : cyclicSit n i = cyclicSit n j) : i = j := by
  simpa [cyclicSit] using h

/-- The two-action model on one room of the cycle. -/
noncomputable def cyclicModel (n : ℕ) (q d₁ d₂ d₀ : Fin n → ℝ) :
    WayModel ℝ ℝ Unit Unit Bool (Fin n) where
  terminal _ := false
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf i a :=
    match a with
    | true => q i • Meas.pure (d₁ i, i) + (1 - q i) • Meas.pure (d₂ i, i)
    | false => Meas.pure (d₀ i, cyclicSuccessor n i)
  rank _ := 1

/-- The one-model hierarchy of the cycle. -/
noncomputable def cyclicHierarchy (n : ℕ) (q d₁ d₂ d₀ : Fin n → ℝ) :
    Hierarchy ℝ ℝ Unit Unit Bool Unit (CyclicRoom n) where
  model _ := cyclicModel n q d₁ d₂ d₀
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- Open-hierarchy data with unit metric and unit counts.  The parameter `v`
is retained only for uniformity with the chain API; there is no edge state. -/
noncomputable def cyclicData (n : ℕ) (q d₁ d₂ d₀ : Fin n → ℝ) (v : ℝ) :
    OpenHier Unit Unit Bool Unit (CyclicRoom n) where
  base := cyclicHierarchy n q d₁ d₂ d₀
  aimOf _ _ _ _ _ := 0
  par := unitMetric
  edgeV _ _ := 1
  edgeVL _ := v

/-- Self-reading data: room `i` reads the supplied level at room `i`. -/
noncomputable def cyclicLevelData (n : ℕ) (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (v : ℝ) (x : Fin n → ℝ) :
    OpenHier Unit Unit Bool Unit (CyclicRoom n) :=
  cyclicData n (fun i => φ (x i)) d₁ d₂ d₀ v

/-- A coupled solution whose transition kernels read the actual room levels. -/
def CyclicCoupled (n : ℕ) (φ : ℝ → ℝ) (d₁ d₂ d₀ : Fin n → ℝ) (v : ℝ)
    (p : Sit Unit (CyclicRoom n) → Bool → ℝ)
    (V : Unit → Sit Unit (CyclicRoom n) → ℝ)
    (L : Sit Unit (CyclicRoom n) → ℝ) : Prop :=
  Coupled (cyclicLevelData n φ d₁ d₂ d₀ v (fun i => L (cyclicSit n i)))
    (cyclicPlaces n) p V L

/-- The uniform policy on every two-action menu. -/
noncomputable def cyclicUniformPolicy {n : ℕ} :
    Sit Unit (CyclicRoom n) → Bool → ℝ := fun _ _ => 1 / 2

/-- Unit goal counts on all situations. -/
def cyclicUnitCounts {n : ℕ} : Unit → Sit Unit (CyclicRoom n) → ℝ := fun _ _ => 1

/-- Values on singleton situations determined by a family on rooms. -/
def cyclicVals {n : ℕ} (w : Fin n → ℝ) : Sit Unit (CyclicRoom n) → ℝ
  | [⟨(), i⟩] => w i
  | _ => 1

@[simp] theorem cyclicVals_sit {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    cyclicVals w (cyclicSit n i) = w i := rfl

theorem cyclicVals_pos {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) :
    ∀ s, 0 < cyclicVals w s := by
  intro s
  match s with
  | [⟨(), i⟩] => exact hw i
  | [] => exact zero_lt_one
  | _ :: _ :: _ => exact zero_lt_one

/-- Canonical long-term levels associated with positive room values. -/
noncomputable def canonicalCyclicLevel {n : ℕ} (w : Fin n → ℝ) :
    Sit Unit (CyclicRoom n) → ℝ :=
  levelValues 1 (cyclicVals w)

@[simp] theorem canonicalCyclicLevel_sit {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    canonicalCyclicLevel w (cyclicSit n i) = levelL 1 (w i) := rfl

/-- Low values of an arbitrary level family, regarded as a family on rooms. -/
noncomputable def cyclicLowVals {n : ℕ} (L : Sit Unit (CyclicRoom n) → ℝ) :
    Fin n → ℝ := fun i => lowValues 1 L (cyclicSit n i)

@[simp] theorem cyclicLowVals_apply {n : ℕ} (L : Sit Unit (CyclicRoom n) → ℝ)
    (i : Fin n) : cyclicLowVals L i = lowValues 1 L (cyclicSit n i) := rfl

theorem lowValues_canonicalCyclicLevel {n : ℕ} {w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) : lowValues 1 (canonicalCyclicLevel w) = cyclicVals w := by
  funext s
  exact lowOf_levelL one_ne_zero (cyclicVals_pos hw s)

/-! ### Finite-model equations -/

section FiniteModelLemmas

variable {n : ℕ} {q d₁ d₂ d₀ : Fin n → ℝ} {v : ℝ}

theorem cyclic_no_hand {s : Sit Unit (CyclicRoom n)} (hs : s ∈ cyclicPlaces n) :
    (cyclicData n q d₁ d₂ d₀ v).base.hand s = none := by
  obtain ⟨i, rfl⟩ := eq_cyclicSit_of_mem hs
  simp [cyclicData, cyclicHierarchy, cyclicModel, hand, enterStep, exitStep, cyclicSit]

theorem cyclic_moves_room (i : Fin n) :
    (cyclicData n q d₁ d₂ d₀ v).Moves (cyclicSit n i) := by
  constructor
  · exact cyclic_no_hand (cyclicSit_mem n i)
  · simp [cyclicData, cyclicHierarchy, cyclicModel, atEdge, cyclicSit]

theorem cyclic_eq_moves {s : Sit Unit (CyclicRoom n)} (hs : s ∈ cyclicPlaces n)
    (hm : (cyclicData n q d₁ d₂ d₀ v).Moves s) : ∃ i : Fin n, s = cyclicSit n i :=
  eq_cyclicSit_of_mem hs

theorem cyclic_no_edge {s : Sit Unit (CyclicRoom n)} (hs : s ∈ cyclicPlaces n) :
    (cyclicData n q d₁ d₂ d₀ v).base.atEdge s = false := by
  obtain ⟨i, rfl⟩ := eq_cyclicSit_of_mem hs
  simp [cyclicData, cyclicHierarchy, cyclicModel, atEdge, cyclicSit]

/-- The count recursion forces unit count at every room. -/
theorem cyclic_counts_room {p : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V : Unit → Sit Unit (CyclicRoom n) → ℝ} {L : Sit Unit (CyclicRoom n) → ℝ}
    (hc : Coupled (cyclicData n q d₁ d₂ d₀ v) (cyclicPlaces n) p V L) (i : Fin n) :
    V () (cyclicSit n i) = 1 := by
  have h := hc.counts.move () (⟨(), i⟩ : Σ _ : Unit, CyclicRoom n ()) []
    (cyclicSit_mem n i) (cyclic_moves_room i)
  simpa [cyclicData, cyclicHierarchy, cyclicModel, cyclicSit] using h

/-- Unit count at a room makes the present power zero there. -/
theorem cyclic_powerOf_eq_zero {V : Unit → Sit Unit (CyclicRoom n) → ℝ}
    {i : Fin n} (hV : V () (cyclicSit n i) = 1) :
    (cyclicData n q d₁ d₂ d₀ v).powerOf V (cyclicSit n i) = 0 := by
  show -(1 / (1 : ℝ)) * Real.logb 2 (∑ h : Unit, (1 : ℝ) *
    (2 : ℝ) ^ (-(1 * levelI 1 (V h (cyclicSit n i))))) = 0
  rw [Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  norm_num [levelI, hV]

/-- The zero-soft-exponent rule is uniform at every room. -/
theorem cyclic_ruleOfLevels_eq_half (i : Fin n)
    (L : Sit Unit (CyclicRoom n) → ℝ) (a : Bool) :
    ruleOfLevels (cyclicData n q d₁ d₂ d₀ v) L (cyclicSit n i) a = 1 / 2 := by
  simp [ruleOfLevels, Hierarchy.menuAt, cyclicData, cyclicHierarchy,
    cyclicModel, unitMetric, softRule, cyclicSit]

theorem cyclic_ruleOf_eq_half (i : Fin n) (W : Sit Unit (CyclicRoom n) → ℝ) (a : Bool) :
    (cyclicData n q d₁ d₂ d₀ v).ruleOf W (cyclicSit n i) a = 1 / 2 := by
  simp [OpenHier.ruleOf, Hierarchy.menuAt, cyclicData, cyclicHierarchy,
    cyclicModel, unitMetric, softRule, cyclicSit]

/-- The staying action contributes the level-selected two-point mixture. -/
theorem cyclic_lowAfter_room_true {V : Unit → Sit Unit (CyclicRoom n) → ℝ}
    {W : Sit Unit (CyclicRoom n) → ℝ} {w : ℝ} (i : Fin n)
    (hV : V () (cyclicSit n i) = 1) (hW : W (cyclicSit n i) = w) :
    (cyclicData n q d₁ d₂ d₀ v).lowAfter V W
      (⟨(), i⟩ : Σ _ : Unit, CyclicRoom n ()) [] true =
        q i * (stayExp 1 (d₁ i) + expFactor 1 (d₁ i) * w) +
          (1 - q i) * (stayExp 1 (d₂ i) + expFactor 1 (d₂ i) * w) := by
  unfold OpenHier.lowAfter
  rw [show (cyclicData n q d₁ d₂ d₀ v).powerOf V (⟨(), i⟩ :: []) = 0 from
    cyclic_powerOf_eq_zero hV]
  have hW' : W [⟨(), i⟩] = w := hW
  simp [cyclicData, cyclicHierarchy, cyclicModel, unitMetric,
    Meas.expect_add, Meas.expect_smul, smul_eq_mul, cyclicSit, hW']

/-- The leaving action contributes duration `d₀ i` and the cyclic successor's value. -/
theorem cyclic_lowAfter_room_false {V : Unit → Sit Unit (CyclicRoom n) → ℝ}
    {W : Sit Unit (CyclicRoom n) → ℝ} {w : ℝ} (i : Fin n)
    (hV : V () (cyclicSit n i) = 1)
    (hW : W (cyclicSit n (cyclicSuccessor n i)) = w) :
    (cyclicData n q d₁ d₂ d₀ v).lowAfter V W
      (⟨(), i⟩ : Σ _ : Unit, CyclicRoom n ()) [] false =
        stayExp 1 (d₀ i) + expFactor 1 (d₀ i) * w := by
  unfold OpenHier.lowAfter
  rw [show (cyclicData n q d₁ d₂ d₀ v).powerOf V (⟨(), i⟩ :: []) = 0 from
    cyclic_powerOf_eq_zero hV]
  have hW' : W [⟨(), cyclicSuccessor n i⟩] = w := hW
  simp [cyclicData, cyclicHierarchy, cyclicModel, unitMetric,
    smul_eq_mul, cyclicSit, hW']

end FiniteModelLemmas

/-! ### The cyclic scalar system -/

/-- Positive values at all rooms. -/
def CyclicPositiveValues {n : ℕ} (w : Fin n → ℝ) : Prop := ∀ i, 0 < w i

/-- The room-local scalar map, with the successor value and own value explicit. -/
noncomputable def cyclicRoomMap {n : ℕ} (φ : ℝ → ℝ) (d₁ d₂ d₀ : Fin n → ℝ)
    (i : Fin n) (outside own : ℝ) : ℝ :=
  selfRoomMap φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
    (expFactor 1 (d₂ i)) outside own

/-- All room-local self-reading equations around the cycle. -/
def CyclicFixedPoints {n : ℕ} (φ : ℝ → ℝ) (d₁ d₂ d₀ : Fin n → ℝ)
    (w : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, cyclicRoomMap φ d₁ d₂ d₀ i
    (w (cyclicSuccessor n i)) (w i) = w i

/-- The simultaneous cyclic product map. -/
noncomputable def cyclicProductMap {n : ℕ} (φ : ℝ → ℝ) (d₁ d₂ d₀ : Fin n → ℝ)
    (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => cyclicRoomMap φ d₁ d₂ d₀ i (w (cyclicSuccessor n i)) (w i)

theorem cyclicFixedPoints_iff_isFixedPt {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {w : Fin n → ℝ} :
    CyclicFixedPoints φ d₁ d₂ d₀ w ↔ IsFixedPt (cyclicProductMap φ d₁ d₂ d₀) w := by
  rw [IsFixedPt, funext_iff]
  rfl

/-- The all-ones vector is always a cyclic fixed point: every leaving value is one. -/
theorem cyclicFixedPoints_one {n : ℕ} (φ : ℝ → ℝ) (d₁ d₂ d₀ : Fin n → ℝ) :
    CyclicFixedPoints φ d₁ d₂ d₀ (fun _ => 1) := by
  intro i
  simp [CyclicFixedPoints, cyclicRoomMap, selfRoomMap, roomValueMap]

theorem cyclicPositiveValues_one {n : ℕ} :
    CyclicPositiveValues (fun _ : Fin n => (1 : ℝ)) := fun _ => zero_lt_one

/-! ### From coupled solutions to scalar fixed points -/

section ScalarBridge

variable {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {v : ℝ}

/-- A scalar room equation is exactly the uniform-policy move recursion. -/
theorem cyclic_room_move_eq {q : Fin n → ℝ} {w : Fin n → ℝ} (i : Fin n)
    (hstep : w i = mixedLowStep (q i) (d₁ i) (d₂ i) (d₀ i)
      (w (cyclicSuccessor n i)) (w i)) :
    cyclicVals w (cyclicSit n i) = ∑ a ∈ (Finset.univ : Finset Bool),
      cyclicUniformPolicy (cyclicSit n i) a *
        (cyclicData n q d₁ d₂ d₀ v).lowAfter cyclicUnitCounts (cyclicVals w)
          (⟨(), i⟩ : Σ _ : Unit, CyclicRoom n ()) [] a := by
  rw [cyclicVals_sit, Fintype.sum_bool,
    cyclic_lowAfter_room_false i (by rfl)
      (cyclicVals_sit w (cyclicSuccessor n i)),
    cyclic_lowAfter_room_true i (by rfl) (cyclicVals_sit w i)]
  simp only [cyclicUniformPolicy]
  unfold mixedLowStep at hstep
  linear_combination hstep

/-- Every coupled cycle gives positive low values satisfying all cyclic scalar equations. -/
theorem cyclicCoupled_fixedPoints {p : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V : Unit → Sit Unit (CyclicRoom n) → ℝ} {L : Sit Unit (CyclicRoom n) → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hc : CyclicCoupled n φ d₁ d₂ d₀ v p V L) :
    CyclicPositiveValues (cyclicLowVals L) ∧
      CyclicFixedPoints φ d₁ d₂ d₀ (cyclicLowVals L) := by
  let w := cyclicLowVals L
  have hw : CyclicPositiveValues w := fun i => lowOf_pos 1 _
  have hlevel (i : Fin n) : levelL 1 (w i) = L (cyclicSit n i) := by
    dsimp [w, cyclicLowVals, lowValues]
    exact levelL_lowOf one_ne_zero _
  unfold CyclicCoupled cyclicLevelData at hc
  have hc' : Coupled
      (cyclicData n (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ v)
      (cyclicPlaces n) p V L := by
    simpa only [hlevel] using hc
  have hfixed : CyclicFixedPoints φ d₁ d₂ d₀ w := by
    intro i
    have hV : V () (cyclicSit n i) = 1 := cyclic_counts_room hc' i
    have hp (a : Bool) : p (cyclicSit n i) a = 1 / 2 :=
      (hc'.rule (cyclicSit n i) (cyclicSit_mem n i)
        (cyclic_moves_room i) a).trans (cyclic_ruleOfLevels_eq_half i L a)
    have hmove := hc'.levels.move (⟨(), i⟩ : Σ _ : Unit, CyclicRoom n ()) []
      (cyclicSit_mem n i) (cyclic_moves_room i)
    change w i = ∑ a ∈ (Finset.univ : Finset Bool), p (cyclicSit n i) a *
      (cyclicData n (fun j => φ (levelL 1 (w j))) d₁ d₂ d₀ v).lowAfter
        V (lowValues 1 L) (⟨(), i⟩ : Σ _ : Unit, CyclicRoom n ()) [] a at hmove
    rw [Fintype.sum_bool, hp false, hp true,
      cyclic_lowAfter_room_false i hV
        (show lowValues 1 L (cyclicSit n (cyclicSuccessor n i)) =
          w (cyclicSuccessor n i) from rfl),
      cyclic_lowAfter_room_true i hV
        (show lowValues 1 L (cyclicSit n i) = w i from rfl)] at hmove
    have hstep : w i = mixedLowStep (φ (levelL 1 (w i)))
        (d₁ i) (d₂ i) (d₀ i) (w (cyclicSuccessor n i)) (w i) := by
      unfold mixedLowStep
      linear_combination hmove
    have hdisc : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≤ 1 :=
      levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i)) (expFactor_one_le_one (hd₂ i))
    have hden : 2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≠ 0 := (two_sub_pos hdisc).ne'
    have hroom := (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).2 hstep
    simpa only [CyclicFixedPoints, cyclicRoomMap, w] using hroom
  exact ⟨hw, hfixed⟩

/-- The policy at every room of a coupled cycle is uniform. -/
theorem cyclicCoupled_policy_room {p : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V : Unit → Sit Unit (CyclicRoom n) → ℝ} {L : Sit Unit (CyclicRoom n) → ℝ}
    (hc : CyclicCoupled n φ d₁ d₂ d₀ v p V L) (i : Fin n) (a : Bool) :
    p (cyclicSit n i) a = cyclicUniformPolicy (cyclicSit n i) a := by
  unfold CyclicCoupled cyclicLevelData at hc
  simpa only [cyclicUniformPolicy] using
    (hc.rule (cyclicSit n i) (cyclicSit_mem n i) (cyclic_moves_room i) a).trans
      (cyclic_ruleOfLevels_eq_half i L a)

end ScalarBridge

/-! ### From positive scalar fixed points to a coupled cycle -/

section CoupledConstruction

variable {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {v : ℝ}

/-- Positive cyclic scalar fixed points give a steady uniform-policy cycle. -/
theorem cyclic_steady_of_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    {w : Fin n → ℝ} (hw : CyclicPositiveValues w)
    (hfixed : CyclicFixedPoints φ d₁ d₂ d₀ w) :
    (cyclicData n (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ v).Steady
      (cyclicPlaces n) cyclicUniformPolicy cyclicUnitCounts (cyclicVals w) := by
  have hstep (i : Fin n) : w i = mixedLowStep (φ (levelL 1 (w i)))
      (d₁ i) (d₂ i) (d₀ i) (w (cyclicSuccessor n i)) (w i) := by
    have hdisc : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≤ 1 :=
      levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i)) (expFactor_one_le_one (hd₂ i))
    have hden : 2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i) ≠ 0 := (two_sub_pos hdisc).ne'
    apply (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).1
    simpa only [cyclicRoomMap] using hfixed i
  refine { counts := ?_, lows := ?_, rule := ?_ }
  · refine { one_le := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro g s hs
      exact le_rfl
    · intro g s hs μ hμ
      rw [cyclic_no_hand hs] at hμ
      simp at hμ
    · intro g s hs hn he
      rw [cyclic_no_edge hs] at he
      simp at he
    · intro g ix up hs hm
      obtain ⟨i, h⟩ := cyclic_eq_moves hs hm
      cases h
      simp [cyclicUnitCounts, cyclicData, cyclicHierarchy, cyclicModel]
  · refine { pos := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro s hs
      obtain ⟨i, rfl⟩ := eq_cyclicSit_of_mem hs
      rw [cyclicVals_sit]
      exact hw i
    · intro s hs μ hμ
      rw [cyclic_no_hand hs] at hμ
      simp at hμ
    · intro s hs hn he
      rw [cyclic_no_edge hs] at he
      simp at he
    · intro ix up hs hm
      obtain ⟨i, h⟩ := cyclic_eq_moves hs hm
      cases h
      exact cyclic_room_move_eq i (hstep i)
  · intro s hs hm a
    obtain ⟨i, h⟩ := cyclic_eq_moves hs hm
    cases h
    change 1 / 2 = (cyclicData n (fun j => φ (levelL 1 (w j)))
      d₁ d₂ d₀ v).ruleOf (cyclicVals w) (cyclicSit n i) a
    exact (cyclic_ruleOf_eq_half i (cyclicVals w) a).symm

/-- The explicit canonical coupled cycle associated with positive scalar fixed points. -/
theorem cyclicCoupled_of_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    {w : Fin n → ℝ} (hw : CyclicPositiveValues w)
    (hfixed : CyclicFixedPoints φ d₁ d₂ d₀ w) :
    CyclicCoupled n φ d₁ d₂ d₀ v cyclicUniformPolicy cyclicUnitCounts
      (canonicalCyclicLevel w) := by
  have hs := cyclic_steady_of_fixedPoints (v := v) hφ hd₁ hd₂ hw hfixed
  have hc := coupled_of_steady_of_global_pos
    (N := cyclicData n (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ v)
    (by norm_num [cyclicData, unitMetric]) (cyclicVals_pos hw) hs
  change Coupled (cyclicData n (fun i => φ (levelL 1 (w i))) d₁ d₂ d₀ v)
    (cyclicPlaces n) cyclicUniformPolicy cyclicUnitCounts
      (levelValues 1 (cyclicVals w)) at hc
  exact hc

/-- Low values recover the room family used to build canonical levels. -/
theorem cyclicLowVals_canonicalCyclicLevel {n : ℕ} {w : Fin n → ℝ}
    (hw : CyclicPositiveValues w) : cyclicLowVals (canonicalCyclicLevel w) = w := by
  funext i
  exact (congrFun (lowValues_canonicalCyclicLevel hw) (cyclicSit n i)).trans
    (cyclicVals_sit w i)

/-- For canonical values, coupling is exactly the cyclic scalar system. -/
theorem cyclicCoupled_canonical_iff
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    {w : Fin n → ℝ} (hw : CyclicPositiveValues w) :
    CyclicCoupled n φ d₁ d₂ d₀ v cyclicUniformPolicy cyclicUnitCounts
      (canonicalCyclicLevel w) ↔ CyclicFixedPoints φ d₁ d₂ d₀ w := by
  constructor
  · intro hc
    have h := cyclicCoupled_fixedPoints hφ hd₁ hd₂ hc
    rw [cyclicLowVals_canonicalCyclicLevel hw] at h
    exact h.2
  · intro hfixed
    exact cyclicCoupled_of_fixedPoints hφ hd₁ hd₂ hw hfixed

/-- Explicit existence, with no continuity or Brouwer argument needed: use the all-ones vector. -/
theorem cyclicCoupled_exists_canonical
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i) :
    ∃ w : Fin n → ℝ, CyclicPositiveValues w ∧
      CyclicFixedPoints φ d₁ d₂ d₀ w ∧
      CyclicCoupled n φ d₁ d₂ d₀ v cyclicUniformPolicy cyclicUnitCounts
        (canonicalCyclicLevel w) := by
  exact ⟨fun _ => 1, cyclicPositiveValues_one, cyclicFixedPoints_one φ d₁ d₂ d₀,
    cyclicCoupled_of_fixedPoints hφ hd₁ hd₂ cyclicPositiveValues_one
      (cyclicFixedPoints_one φ d₁ d₂ d₀)⟩

/-- Existence of some coupled policy, counts and levels for the cyclic model. -/
theorem cyclicCoupled_exists
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i) :
    ∃ p V L, CyclicCoupled n φ d₁ d₂ d₀ v p V L := by
  obtain ⟨w, hw, hfixed, hc⟩ := cyclicCoupled_exists_canonical hφ hd₁ hd₂
  exact ⟨cyclicUniformPolicy, cyclicUnitCounts, canonicalCyclicLevel w, hc⟩

/-- Coupled existence is equivalent to existence of a positive cyclic scalar solution. -/
theorem cyclicCoupled_exists_iff_positive_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i) :
    (∃ p V L, CyclicCoupled n φ d₁ d₂ d₀ v p V L) ↔
      ∃ w : Fin n → ℝ, CyclicPositiveValues w ∧ CyclicFixedPoints φ d₁ d₂ d₀ w := by
  constructor
  · rintro ⟨p, V, L, hc⟩
    obtain ⟨hw, hfixed⟩ := cyclicCoupled_fixedPoints hφ hd₁ hd₂ hc
    exact ⟨cyclicLowVals L, hw, hfixed⟩
  · rintro ⟨w, hw, hfixed⟩
    exact ⟨cyclicUniformPolicy, cyclicUnitCounts, canonicalCyclicLevel w,
      cyclicCoupled_of_fixedPoints hφ hd₁ hd₂ hw hfixed⟩

end CoupledConstruction

/-! ### Invariant boxes and sup-norm contractions -/

/-- The common closed product interval requested for the cyclic product map. -/
def cyclicDomain {n : ℕ} (v : ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ => Icc (min 1 v) (max 1 v)

/-- The positive vectors, used for global coupled uniqueness. -/
def cyclicPositiveDomain (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ => Ioi (0 : ℝ)

theorem mem_cyclicDomain {n : ℕ} {v : ℝ} {z : Fin n → ℝ} :
    z ∈ cyclicDomain v ↔ ∀ i, z i ∈ Icc (min 1 v) (max 1 v) := by
  simp only [cyclicDomain, Set.mem_pi, Set.mem_univ, forall_const]

theorem mem_cyclicPositiveDomain {n : ℕ} {z : Fin n → ℝ} :
    z ∈ cyclicPositiveDomain n ↔ CyclicPositiveValues z := by
  simp only [cyclicPositiveDomain, Set.mem_pi, Set.mem_univ, forall_const,
    CyclicPositiveValues, Set.mem_Ioi]

theorem one_mem_cyclicDomain {n : ℕ} (v : ℝ) :
    (fun _ : Fin n => (1 : ℝ)) ∈ cyclicDomain v := by
  rw [mem_cyclicDomain]
  intro i
  exact ⟨min_le_left _ _, le_max_left _ _⟩

theorem cyclicDomain_nonempty {n : ℕ} (v : ℝ) : (cyclicDomain (n := n) v).Nonempty :=
  ⟨fun _ => 1, one_mem_cyclicDomain v⟩

theorem cyclicDomain_closed {n : ℕ} (v : ℝ) : IsClosed (cyclicDomain (n := n) v) := by
  unfold cyclicDomain
  exact isClosed_set_pi fun _ _ => isClosed_Icc

theorem cyclicDomain_compact {n : ℕ} (v : ℝ) : IsCompact (cyclicDomain (n := n) v) := by
  unfold cyclicDomain
  exact isCompact_univ_pi fun _ => isCompact_Icc

/-- The interval between `1` and a member of the common box lies in that box. -/
theorem cyclic_Icc_min_max_subset {v x : ℝ}
    (hx : x ∈ Icc (min 1 v) (max 1 v)) :
    Icc (min 1 x) (max 1 x) ⊆ Icc (min 1 v) (max 1 v) := by
  intro y hy
  constructor
  · exact (le_min (min_le_left 1 v) hx.1).trans hy.1
  · exact hy.2.trans (max_le (le_max_left 1 v) hx.2)

/-- The cyclic product map preserves every common box around a positive `v`. -/
theorem mapsTo_cyclicProductMap {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {v : ℝ} (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i) :
    MapsTo (cyclicProductMap φ d₁ d₂ d₀) (cyclicDomain v) (cyclicDomain v) := by
  intro z hz
  rw [mem_cyclicDomain] at hz
  rw [mem_cyclicDomain]
  intro i
  have hout : z (cyclicSuccessor n i) ∈ Icc (min 1 v) (max 1 v) :=
    hz (cyclicSuccessor n i)
  have houtpos : 0 < z (cyclicSuccessor n i) :=
    (lt_min zero_lt_one hv).trans_le hout.1
  have hroom : roomValueMap (expFactor 1 (d₀ i)) (z (cyclicSuccessor n i))
      (levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i)) (z i)) ∈
        Icc (min 1 (z (cyclicSuccessor n i))) (max 1 (z (cyclicSuccessor n i))) :=
    roomValueMap_mem_Icc houtpos
      (expFactor_pos 1 (d₀ i)) (expFactor_one_le_one (hd₀ i))
      (levelDiscount_pos (w := z i) hφ
        (expFactor_pos 1 (d₁ i)) (expFactor_pos 1 (d₂ i)))
      (levelDiscount_le_one hφ
        (expFactor_one_le_one (hd₁ i)) (expFactor_one_le_one (hd₂ i)))
  exact cyclic_Icc_min_max_subset hout hroom

/-- Explicit scalar existence in every common box, again using the all-ones vector. -/
theorem cyclicProductMap_exists {n : ℕ} (φ : ℝ → ℝ) (d₁ d₂ d₀ : Fin n → ℝ) (v : ℝ) :
    ∃ z ∈ cyclicDomain (n := n) v, IsFixedPt (cyclicProductMap φ d₁ d₂ d₀) z := by
  exact ⟨fun _ => 1, one_mem_cyclicDomain v,
    cyclicFixedPoints_iff_isFixedPt.1 (cyclicFixedPoints_one φ d₁ d₂ d₀)⟩

/-- A coordinatewise contraction bound on an arbitrary set of vectors.  The
finite-product metric is the sup metric, so these bounds contract the whole map. -/
def CyclicProductContractionOn {n : ℕ} (S : Set (Fin n → ℝ))
    (φ : ℝ → ℝ) (d₁ d₂ d₀ : Fin n → ℝ) (K : ℝ) : Prop :=
  0 ≤ K ∧ K < 1 ∧
    ∀ z ∈ S, ∀ z' ∈ S, ∀ i,
      dist (cyclicProductMap φ d₁ d₂ d₀ z i) (cyclicProductMap φ d₁ d₂ d₀ z' i) ≤
        K * dist z z'

theorem dist_cyclicProductMap_le {n : ℕ} {S : Set (Fin n → ℝ)}
    {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {K : ℝ}
    (hcont : CyclicProductContractionOn S φ d₁ d₂ d₀ K)
    {z z' : Fin n → ℝ} (hz : z ∈ S) (hz' : z' ∈ S) :
    dist (cyclicProductMap φ d₁ d₂ d₀ z) (cyclicProductMap φ d₁ d₂ d₀ z') ≤
      K * dist z z' :=
  (dist_pi_le_iff (mul_nonneg hcont.1 dist_nonneg)).2 (hcont.2.2 z hz z' hz')

/-- A product contraction has at most one fixed point in its underlying set. -/
theorem cyclicProductMap_fixedPoint_unique {n : ℕ} {S : Set (Fin n → ℝ)}
    {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {K : ℝ}
    (hcont : CyclicProductContractionOn S φ d₁ d₂ d₀ K)
    {z z' : Fin n → ℝ} (hz : z ∈ S) (hz' : z' ∈ S)
    (hfix : IsFixedPt (cyclicProductMap φ d₁ d₂ d₀) z)
    (hfix' : IsFixedPt (cyclicProductMap φ d₁ d₂ d₀) z') : z = z' := by
  have h := dist_cyclicProductMap_le hcont hz hz'
  rw [hfix.eq, hfix'.eq] at h
  by_contra hne
  have hdpos : 0 < dist z z' := dist_pos.2 hne
  have hlt : K * dist z z' < dist z z' := by
    calc
      K * dist z z' < 1 * dist z z' := mul_lt_mul_of_pos_right hcont.2.1 hdpos
      _ = dist z z' := one_mul _
  exact lt_irrefl _ (h.trans_lt hlt)

/-- Banach Picard iteration on any closed invariant set, with both standard
error bounds and uniqueness in that set. -/
theorem cyclicProductMap_picard_on {n : ℕ} {S : Set (Fin n → ℝ)}
    {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {K : ℝ}
    (hS : IsClosed S) (hmaps : MapsTo (cyclicProductMap φ d₁ d₂ d₀) S S)
    (hcont : CyclicProductContractionOn S φ d₁ d₂ d₀ K)
    (z0 : Fin n → ℝ) (hz0 : z0 ∈ S) :
    ∃ z ∈ S, IsFixedPt (cyclicProductMap φ d₁ d₂ d₀) z ∧
      Tendsto (fun k : ℕ => (cyclicProductMap φ d₁ d₂ d₀)^[k] z0) atTop (𝓝 z) ∧
      (∀ k : ℕ, dist ((cyclicProductMap φ d₁ d₂ d₀)^[k] z0) z ≤
        dist z0 (cyclicProductMap φ d₁ d₂ d₀ z0) * K ^ k / (1 - K)) ∧
      (∀ k : ℕ, dist ((cyclicProductMap φ d₁ d₂ d₀)^[k] z0) z ≤
        dist ((cyclicProductMap φ d₁ d₂ d₀)^[k] z0)
          ((cyclicProductMap φ d₁ d₂ d₀)^[k + 1] z0) / (1 - K)) ∧
      (∀ z' ∈ S, IsFixedPt (cyclicProductMap φ d₁ d₂ d₀) z' → z' = z) := by
  let F := cyclicProductMap φ d₁ d₂ d₀
  have hK0 := hcont.1
  have hK1 := hcont.2.1
  have hlip : ∀ x ∈ S, ∀ y ∈ S, dist (F x) (F y) ≤ K * dist x y := by
    intro x hx y hy
    exact dist_cyclicProductMap_le hcont hx hy
  have hcontractRestr : ContractingWith ⟨K, hK0⟩ (hmaps.restrict F S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · exact_mod_cast hK1
    · intro x y
      change dist (F x.1) (F y.1) ≤ K * dist x.1 y.1
      exact hlip x.1 x.2 y.1 y.2
  obtain ⟨z, hzS, hzfix, htend, _⟩ :=
    ContractingWith.exists_fixedPoint' (f := F) (K := ⟨K, hK0⟩)
      hS.isComplete hmaps hcontractRestr hz0 (edist_ne_top _ _)
  refine ⟨z, hzS, hzfix, htend, ?_, ?_, ?_⟩
  · intro k
    have hiter := SafeAgents.OpenHier.ChainProductContraction.iterate_dist_fixedPoint_le
      hK0 hlip hmaps hz0 hzS hzfix k
    have hinit := SafeAgents.OpenHier.ChainProductContraction.dist_fixedPoint_le_of_contraction
      hK0 hK1 hlip hz0 hzS hzfix
    have hpow : 0 ≤ K ^ k := pow_nonneg hK0 k
    calc
      dist (F^[k] z0) z ≤ K ^ k * dist z0 z := hiter
      _ ≤ K ^ k * (dist z0 (F z0) / (1 - K)) :=
        mul_le_mul_of_nonneg_left hinit hpow
      _ = dist z0 (F z0) * K ^ k / (1 - K) := by ring
  · intro k
    have hxmem : F^[k] z0 ∈ S := hmaps.iterate k hz0
    have h := SafeAgents.OpenHier.ChainProductContraction.dist_fixedPoint_le_of_contraction
      hK0 hK1 hlip hxmem hzS hzfix
    rw [Function.iterate_succ_apply']
    exact h
  · intro z' hz'S hz'fix
    exact cyclicProductMap_fixedPoint_unique hcont hz'S hzS hz'fix hzfix

/-- Picard iteration on the common compact box. -/
theorem cyclicProductMap_picard {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ}
    {v K : ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hcont : CyclicProductContractionOn (cyclicDomain (n := n) v) φ d₁ d₂ d₀ K)
    (z0 : Fin n → ℝ) (hz0 : z0 ∈ cyclicDomain v) :
    ∃ z ∈ cyclicDomain (n := n) v, IsFixedPt (cyclicProductMap φ d₁ d₂ d₀) z ∧
      Tendsto (fun k : ℕ => (cyclicProductMap φ d₁ d₂ d₀)^[k] z0) atTop (𝓝 z) ∧
      (∀ k : ℕ, dist ((cyclicProductMap φ d₁ d₂ d₀)^[k] z0) z ≤
        dist z0 (cyclicProductMap φ d₁ d₂ d₀ z0) * K ^ k / (1 - K)) ∧
      (∀ k : ℕ, dist ((cyclicProductMap φ d₁ d₂ d₀)^[k] z0) z ≤
        dist ((cyclicProductMap φ d₁ d₂ d₀)^[k] z0)
          ((cyclicProductMap φ d₁ d₂ d₀)^[k + 1] z0) / (1 - K)) ∧
      (∀ z' ∈ cyclicDomain (n := n) v,
        IsFixedPt (cyclicProductMap φ d₁ d₂ d₀) z' → z' = z) :=
  cyclicProductMap_picard_on (cyclicDomain_closed v)
    (mapsTo_cyclicProductMap hφ hv hd₀ hd₁ hd₂) hcont z0 hz0

/-- Since all ones is fixed, every contracting box Picard iteration converges to it. -/
theorem cyclicProductMap_picard_tendsto_one {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ}
    {v K : ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hd₀ : ∀ i, 0 ≤ d₀ i) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hcont : CyclicProductContractionOn (cyclicDomain (n := n) v) φ d₁ d₂ d₀ K)
    (z0 : Fin n → ℝ) (hz0 : z0 ∈ cyclicDomain v) :
    Tendsto (fun k : ℕ => (cyclicProductMap φ d₁ d₂ d₀)^[k] z0) atTop
      (𝓝 (fun _ : Fin n => (1 : ℝ))) := by
  obtain ⟨z, hzS, hzfix, htend, _⟩ :=
    cyclicProductMap_picard hφ hv hd₀ hd₁ hd₂ hcont z0 hz0
  have hone : IsFixedPt (cyclicProductMap φ d₁ d₂ d₀) (fun _ : Fin n => (1 : ℝ)) :=
    cyclicFixedPoints_iff_isFixedPt.1 (cyclicFixedPoints_one φ d₁ d₂ d₀)
  have hz : z = (fun _ : Fin n => (1 : ℝ)) :=
    cyclicProductMap_fixedPoint_unique hcont hzS (one_mem_cyclicDomain v) hzfix hone
  rwa [hz] at htend

/-! ### Uniqueness of coupled solutions under positive sup-norm contraction -/

section CoupledUniqueness

variable {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {v : ℝ}

/-- Every coupled cycle has unit goal count on all its places. -/
theorem cyclicCoupled_counts_eq_one {p : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V : Unit → Sit Unit (CyclicRoom n) → ℝ} {L : Sit Unit (CyclicRoom n) → ℝ}
    (hc : CyclicCoupled n φ d₁ d₂ d₀ v p V L) {s : Sit Unit (CyclicRoom n)}
    (hs : s ∈ cyclicPlaces n) : V () s = 1 := by
  unfold CyclicCoupled cyclicLevelData at hc
  obtain ⟨i, rfl⟩ := eq_cyclicSit_of_mem hs
  exact cyclic_counts_room hc i

/-- Positive-product contraction gives uniqueness of all coupled low values. -/
theorem cyclicCoupled_unique_values
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    {K : ℝ} (hcont : CyclicProductContractionOn (cyclicPositiveDomain n) φ d₁ d₂ d₀ K)
    {p p' : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V V' : Unit → Sit Unit (CyclicRoom n) → ℝ} {L L' : Sit Unit (CyclicRoom n) → ℝ}
    (hc : CyclicCoupled n φ d₁ d₂ d₀ v p V L)
    (hc' : CyclicCoupled n φ d₁ d₂ d₀ v p' V' L') :
    cyclicLowVals L = cyclicLowVals L' := by
  obtain ⟨hw, hfixed⟩ := cyclicCoupled_fixedPoints hφ hd₁ hd₂ hc
  obtain ⟨hw', hfixed'⟩ := cyclicCoupled_fixedPoints hφ hd₁ hd₂ hc'
  exact cyclicProductMap_fixedPoint_unique hcont
    (mem_cyclicPositiveDomain.2 hw) (mem_cyclicPositiveDomain.2 hw')
    (cyclicFixedPoints_iff_isFixedPt.1 hfixed) (cyclicFixedPoints_iff_isFixedPt.1 hfixed')

/-- Positive-product contraction gives uniqueness of levels and counts on all
places and of the policy at every room. -/
theorem cyclicCoupled_unique_on_places
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    {K : ℝ} (hcont : CyclicProductContractionOn (cyclicPositiveDomain n) φ d₁ d₂ d₀ K)
    {p p' : Sit Unit (CyclicRoom n) → Bool → ℝ}
    {V V' : Unit → Sit Unit (CyclicRoom n) → ℝ} {L L' : Sit Unit (CyclicRoom n) → ℝ}
    (hc : CyclicCoupled n φ d₁ d₂ d₀ v p V L)
    (hc' : CyclicCoupled n φ d₁ d₂ d₀ v p' V' L') :
    (∀ s ∈ cyclicPlaces n, L s = L' s) ∧
      (∀ s ∈ cyclicPlaces n, V () s = V' () s) ∧
      (∀ i : Fin n, ∀ a, p (cyclicSit n i) a = p' (cyclicSit n i) a) := by
  have hlow := cyclicCoupled_unique_values hφ hd₁ hd₂ hcont hc hc'
  have hlevel (i : Fin n) : L (cyclicSit n i) = L' (cyclicSit n i) := by
    exact lowOf_inj one_ne_zero (congrFun hlow i)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, rfl⟩ := eq_cyclicSit_of_mem hs
    exact hlevel i
  · intro s hs
    rw [cyclicCoupled_counts_eq_one hc hs, cyclicCoupled_counts_eq_one hc' hs]
  · intro i a
    exact (cyclicCoupled_policy_room hc i a).trans
      (cyclicCoupled_policy_room hc' i a).symm

end CoupledUniqueness

/-! ### Constant solutions and the zero-duration non-uniqueness example -/

/-- A constant cyclic fixed point is one whenever the leaving duration at even
one room is positive.  In particular, the chain formula `1 + a * (v - 1)` does
not generally solve the cyclic equation, where the outside value is the same
constant rather than an independent edge value. -/
theorem eq_one_of_constant_cyclicFixedPoints {n : ℕ} {φ : ℝ → ℝ}
    {d₁ d₂ d₀ : Fin n → ℝ} {c : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (i : Fin n)
    (hd₀ : 0 < d₀ i) (hd₁ : 0 ≤ d₁ i) (hd₂ : 0 ≤ d₂ i)
    (hfix : CyclicFixedPoints φ d₁ d₂ d₀ (fun _ => c)) : c = 1 := by
  have hi : selfRoomMap φ (expFactor 1 (d₀ i)) (expFactor 1 (d₁ i))
      (expFactor 1 (d₂ i)) c c = c := by
    simpa only [cyclicRoomMap] using hfix i
  have he₀ : expFactor 1 (d₀ i) < 1 := by
    rw [expFactor, Real.exp_lt_one_iff]
    simpa using hd₀
  have he : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i)) c ≤ 1 :=
    levelDiscount_le_one hφ (expFactor_one_le_one hd₁) (expFactor_one_le_one hd₂)
  have hsum : expFactor 1 (d₀ i) +
      levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i)) c < 2 := by
    linarith
  have hden : 2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i)) c ≠ 0 :=
    (two_sub_pos he).ne'
  unfold selfRoomMap roomValueMap at hi
  have hfactor : (c - 1) * (2 -
      levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i)) c -
      expFactor 1 (d₀ i)) = 0 := by
    field_simp [hden] at hi
    nlinarith [hi]
  rcases mul_eq_zero.1 hfactor with hc | hs
  · linarith
  · linarith

/-- With zero durations the room map simply returns the successor value. -/
theorem cyclicRoomMap_zero_durations {n : ℕ} (φ : ℝ → ℝ) (i : Fin n)
    (outside own : ℝ) :
    cyclicRoomMap φ (fun _ => 0) (fun _ => 0) (fun _ => 0) i outside own = outside := by
  simp [cyclicRoomMap, selfRoomMap, roomValueMap, levelDiscount, mixedDiscount, expFactor]
  ring

/-- Every constant vector is fixed when all durations vanish. -/
theorem cyclicFixedPoints_const_zero {n : ℕ} (φ : ℝ → ℝ) (c : ℝ) :
    CyclicFixedPoints (n := n) φ (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => c) := by
  intro i
  simpa using cyclicRoomMap_zero_durations (n := n) φ i c c

/-- Explicit positive non-uniqueness in every nonempty cycle when contraction
fails in the extreme zero-duration case. -/
theorem cyclicFixedPoints_zero_nonunique {n : ℕ} [NeZero n] (φ : ℝ → ℝ) :
    ∃ w w' : Fin n → ℝ, CyclicPositiveValues w ∧ CyclicPositiveValues w' ∧
      CyclicFixedPoints φ (fun _ => 0) (fun _ => 0) (fun _ => 0) w ∧
      CyclicFixedPoints φ (fun _ => 0) (fun _ => 0) (fun _ => 0) w' ∧ w ≠ w' := by
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨fun _ => 1, fun _ => 2,
    by norm_num [CyclicPositiveValues], by norm_num [CyclicPositiveValues],
    cyclicFixedPoints_const_zero φ 1, cyclicFixedPoints_const_zero φ 2, ?_⟩
  intro h
  have hi := congrFun h i
  norm_num at hi

end SafeAgents.OpenHier.CyclicLevelReadingKernel
