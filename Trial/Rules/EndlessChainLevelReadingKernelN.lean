import Trial.Rules.EndlessChainComparativeStatics
import Trial.Rules.EndlessChainGeneralRecursion
import Trial.Rules.EndlessChainGeneralLadder

/-!
# An arbitrary finite one-way chain with a level-reading transition kernel

This file generalizes the one-room and two-room level-reading kernels to an
arbitrary finite chain of rooms `0, 1, ..., n-1` followed by an edge `n`.
The state type is `Fin (n+1)`, and at a room `i` the robot has the staying
action `true` (a mixture of two duration laws with weight `q i`) and the
leaving action `false` (duration `d₀ i` and landing at the next state).
In the self-reading data the weight `q i` is `φ` applied to the long-term
level at room `i`.
-/

namespace SafeAgents.OpenHier.GeneralChainLevelReadingKernel

open Hierarchy Constrained
open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel
open SafeAgents.OpenHier.EndlessChain
open SafeAgents.OpenHier.ChainLevelReadingKernel
open SafeAgents.OpenHier.GeneralChainRecursion
open SafeAgents.OpenHier.GeneralChainLadder
open SafeAgents.WholeLow

/-! ### States and situations -/

/-- The state type of the chain with `n` rooms and one edge: states `Fin (n+1)`. -/
abbrev Room (n : ℕ) : Unit → Type := fun _ => Fin (n + 1)

/-- The edge state `n` of the chain with `n` rooms. -/
def edge (n : ℕ) : Fin (n + 1) := Fin.last n

/-- The singleton situation at state `x`. -/
def sit (n : ℕ) (x : Fin (n + 1)) : Sit Unit (Room n) := [⟨(), x⟩]

/-- The states of a chain are either rooms (`x.val < n`) or the edge. -/
def chainTerminal (n : ℕ) (x : Fin (n + 1)) : Bool := decide (x.val = n)

/-- The next state of a room: the next room, or the edge for the last room. -/
def nextRoom (n : ℕ) (x : Fin (n + 1)) : Fin (n + 1) :=
  if h : x.val < n then ⟨x.val + 1, by omega⟩ else x

/-- The `n+1` situations of the chain. -/
noncomputable def places (n : ℕ) : Finset (Sit Unit (Room n)) :=
  Finset.univ.image (sit n)

/-! ### Basic state lemmas -/

theorem chainTerminal_edge (n : ℕ) : chainTerminal n (edge n) = true := by
  simp [chainTerminal, edge]

theorem chainTerminal_eq_false_iff {n : ℕ} {x : Fin (n + 1)} :
    chainTerminal n x = false ↔ x.val < n := by
  unfold chainTerminal
  have hx := x.isLt
  by_cases h : x.val = n
  · simp [h]
  · have : x.val < n := by omega
    simp [h, this]

theorem chainTerminal_eq_true_iff {n : ℕ} {x : Fin (n + 1)} :
    chainTerminal n x = true ↔ x = edge n := by
  unfold chainTerminal
  constructor
  · intro h
    have hx : x.val = n := of_decide_eq_true h
    exact Fin.ext (by simpa [edge] using hx)
  · intro h
    subst h
    simp [edge]

theorem chainTerminal_castSucc (n : ℕ) (i : Fin n) :
    chainTerminal n i.castSucc = false := by
  rw [chainTerminal_eq_false_iff]
  exact i.isLt

theorem sit_mem (n : ℕ) (x : Fin (n + 1)) : sit n x ∈ places n := by
  unfold places
  exact Finset.mem_image.2 ⟨x, Finset.mem_univ x, rfl⟩

theorem eq_sit_of_mem {n : ℕ} {s : Sit Unit (Room n)} (hs : s ∈ places n) :
    ∃ x : Fin (n + 1), s = sit n x := by
  unfold places at hs
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hs
  exact ⟨x, rfl⟩

theorem sit_inj (n : ℕ) {x y : Fin (n + 1)} (h : sit n x = sit n y) : x = y := by
  simpa [sit] using h

theorem nextRoom_castSucc (n : ℕ) (i : Fin n) :
    nextRoom n i.castSucc = i.succ := by
  ext
  simp [nextRoom, Fin.castSucc, Fin.succ, i.isLt]

theorem nextRoom_edge (n : ℕ) : nextRoom n (edge n) = edge n := by
  unfold nextRoom
  have : ¬ (edge n).val < n := by simp [edge]
  simp [this]

/-! ### The general chain model -/

/-- The chain model with room weights `q` and durations `d₁ d₂ d₀`. -/
noncomputable def generalChainModel (n : ℕ) (q d₁ d₂ d₀ : Fin n → ℝ) :
    WayModel ℝ ℝ Unit Unit Bool (Fin (n + 1)) where
  terminal := chainTerminal n
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf x a :=
    if h : x.val < n then
      let i : Fin n := ⟨x.val, h⟩
      match a with
      | true => q i • Meas.pure (d₁ i, x) + (1 - q i) • Meas.pure (d₂ i, x)
      | false => Meas.pure (d₀ i, nextRoom n x)
    else Meas.pure (0, x)
  rank x := if x.val < n then 1 else 0

/-- The one-model hierarchy of the chain. -/
noncomputable def generalChainHierarchy (n : ℕ) (q d₁ d₂ d₀ : Fin n → ℝ) :
    Hierarchy ℝ ℝ Unit Unit Bool Unit (Room n) where
  model _ := generalChainModel n q d₁ d₂ d₀
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- Open-hierarchy data with unit metric, unit counts and edge value `v`. -/
noncomputable def generalChainData (n : ℕ) (q d₁ d₂ d₀ : Fin n → ℝ) (v : ℝ) :
    OpenHier Unit Unit Bool Unit (Room n) where
  base := generalChainHierarchy n q d₁ d₂ d₀
  aimOf _ _ _ _ _ := 0
  par := unitMetric
  edgeV _ _ := 1
  edgeVL _ := v

/-- Self-reading data: each room's staying mixture weight reads the supplied level at that state. -/
noncomputable def generalChainLevelData (n : ℕ) (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (v : ℝ) (x : Fin (n + 1) → ℝ) :
    OpenHier Unit Unit Bool Unit (Room n) :=
  generalChainData n (fun i => φ (x i.castSucc)) d₁ d₂ d₀ v

/-- A coupled solution whose room kernels read the levels at their own rooms. -/
def MoveCoupledChainN (n : ℕ) (φ : ℝ → ℝ)
    (d₁ d₂ d₀ : Fin n → ℝ) (v : ℝ)
    (p : Sit Unit (Room n) → Bool → ℝ)
    (V : Unit → Sit Unit (Room n) → ℝ)
    (L : Sit Unit (Room n) → ℝ) : Prop :=
  Coupled (generalChainLevelData n φ d₁ d₂ d₀ v (fun x => L (sit n x)))
    (places n) p V L

/-- The uniform policy on every two-action menu. -/
noncomputable def uniformPolicyN {n : ℕ} : Sit Unit (Room n) → Bool → ℝ := fun _ _ => 1 / 2

/-- Unit goal counts on all situations. -/
def unitCountsN {n : ℕ} : Unit → Sit Unit (Room n) → ℝ := fun _ _ => 1

/-- The values at the singletons determined by a family on states. -/
def chainValsN {n : ℕ} (w : Fin (n + 1) → ℝ) : Sit Unit (Room n) → ℝ
  | [⟨(), x⟩] => w x
  | _ => 1

theorem chainValsN_sit {n : ℕ} (w : Fin (n + 1) → ℝ) (x : Fin (n + 1)) :
    chainValsN w (sit n x) = w x := rfl

theorem chainValsN_pos {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ x, 0 < w x) :
    ∀ s, 0 < chainValsN w s := by
  intro s
  match s with
  | [⟨(), x⟩] => exact hw x
  | [] => exact zero_lt_one
  | _ :: _ :: _ => exact zero_lt_one

/-! ### Canonical levels and low values on states -/

/-- The canonical long-term levels associated with positive state values. -/
noncomputable def canonicalChainLevelN {n : ℕ} (w : Fin (n + 1) → ℝ) :
    Sit Unit (Room n) → ℝ :=
  levelValues 1 (chainValsN w)

@[simp] theorem canonicalChainLevelN_sit {n : ℕ} (w : Fin (n + 1) → ℝ)
    (x : Fin (n + 1)) : canonicalChainLevelN w (sit n x) = levelL 1 (w x) := rfl

/-- Low values of an arbitrary level family, regarded as a family on states. -/
noncomputable def chainLowValsN {n : ℕ} (L : Sit Unit (Room n) → ℝ) :
    Fin (n + 1) → ℝ :=
  fun x => lowValues 1 L (sit n x)

@[simp] theorem chainLowValsN_apply {n : ℕ} (L : Sit Unit (Room n) → ℝ)
    (x : Fin (n + 1)) : chainLowValsN L x = lowValues 1 L (sit n x) := rfl

theorem lowValues_canonicalChainLevelN {n : ℕ} {w : Fin (n + 1) → ℝ}
    (hw : ∀ x, 0 < w x) : lowValues 1 (canonicalChainLevelN w) = chainValsN w := by
  funext s
  exact lowOf_levelL one_ne_zero (chainValsN_pos hw s)

/-! ### Finite-model equations -/

section FiniteModelLemmas

variable {n : ℕ} {q d₁ d₂ d₀ : Fin n → ℝ} {v : ℝ}

/-- No hand-over is due in any singleton situation of the chain. -/
theorem generalChain_no_hand {s : Sit Unit (Room n)} (hs : s ∈ places n) :
    (generalChainData n q d₁ d₂ d₀ v).base.hand s = none := by
  obtain ⟨x, rfl⟩ := eq_sit_of_mem hs
  simp [generalChainData, generalChainHierarchy, generalChainModel, hand, enterStep,
    exitStep, sit]

/-- Every room is a move situation. -/
theorem generalChain_moves_room (i : Fin n) :
    (generalChainData n q d₁ d₂ d₀ v).Moves (sit n i.castSucc) := by
  constructor
  · exact generalChain_no_hand (sit_mem n i.castSucc)
  · simp [generalChainData, generalChainHierarchy, generalChainModel, atEdge, sit,
      chainTerminal] <;> omega

/-- The last state is the edge. -/
theorem generalChain_edge_away :
    (generalChainData n q d₁ d₂ d₀ v).base.atEdge (sit n (edge n)) = true := by
  simp [generalChainData, generalChainHierarchy, generalChainModel, atEdge, sit,
    chainTerminal, edge]

/-- Only room situations in `places n` are move situations. -/
theorem generalChain_eq_moves {s : Sit Unit (Room n)} (hs : s ∈ places n)
    (hm : (generalChainData n q d₁ d₂ d₀ v).Moves s) :
    ∃ i : Fin n, s = sit n i.castSucc := by
  obtain ⟨x, rfl⟩ := eq_sit_of_mem hs
  by_cases hx : x.val < n
  · let i : Fin n := ⟨x.val, hx⟩
    have hxi : x = i.castSucc := by
      apply Fin.ext
      rfl
    exact ⟨i, by rw [hxi]⟩
  · have hxn : x.val = n := by
      have := x.isLt
      omega
    have hxedge : x = edge n := by
      apply Fin.ext
      simpa [edge] using hxn
    subst x
    have he : (generalChainData n q d₁ d₂ d₀ v).base.atEdge (sit n (edge n)) = true :=
      generalChain_edge_away
    exact absurd (he.symm.trans hm.2) (by simp)

/-- Only the last situation in `places n` is at the edge. -/
theorem generalChain_eq_edge {s : Sit Unit (Room n)} (hs : s ∈ places n)
    (he : (generalChainData n q d₁ d₂ d₀ v).base.atEdge s = true) :
    s = sit n (edge n) := by
  obtain ⟨x, rfl⟩ := eq_sit_of_mem hs
  by_cases hx : x.val < n
  · let i : Fin n := ⟨x.val, hx⟩
    have hxi : x = i.castSucc := by
      apply Fin.ext
      rfl
    rw [hxi] at he
    have hm : (generalChainData n q d₁ d₂ d₀ v).Moves (sit n i.castSucc) :=
      generalChain_moves_room i
    exact absurd (hm.2.symm.trans he) (by simp)
  · have hxn : x.val = n := by
      have := x.isLt
      omega
    apply congrArg (sit n)
    apply Fin.ext
    simpa [edge] using hxn

/-- The count recursion forces unit count at every room. -/
theorem generalChain_counts_room {p : Sit Unit (Room n) → Bool → ℝ}
    {V : Unit → Sit Unit (Room n) → ℝ} {L : Sit Unit (Room n) → ℝ}
    (hc : Coupled (generalChainData n q d₁ d₂ d₀ v) (places n) p V L) (i : Fin n) :
    V () (sit n i.castSucc) = 1 := by
  have h := hc.counts.move () (⟨(), i.castSucc⟩ : Σ _ : Unit, Room n ()) [] 
    (sit_mem n i.castSucc) (generalChain_moves_room i)
  simpa [generalChainData, generalChainHierarchy, generalChainModel, sit] using h

/-- Unit count at a state makes the present power zero there. -/
theorem generalChain_powerOf_eq_zero {V : Unit → Sit Unit (Room n) → ℝ}
    {x : Fin (n + 1)} (hV : V () (sit n x) = 1) :
    (generalChainData n q d₁ d₂ d₀ v).powerOf V (sit n x) = 0 := by
  show -(1 / (1 : ℝ)) * Real.logb 2 (∑ h : Unit, (1 : ℝ) *
    (2 : ℝ) ^ (-(1 * levelI 1 (V h (sit n x))))) = 0
  rw [Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  norm_num [levelI, hV]

/-- The zero-soft-exponent rule is uniform at every room. -/
theorem generalChain_ruleOfLevels_eq_half (i : Fin n)
    (L : Sit Unit (Room n) → ℝ) (a : Bool) :
    ruleOfLevels (generalChainData n q d₁ d₂ d₀ v) L (sit n i.castSucc) a = 1 / 2 := by
  simp [ruleOfLevels, Hierarchy.menuAt, generalChainData, generalChainHierarchy,
    generalChainModel, unitMetric, softRule, sit, i.isLt]

/-- The old form of the zero-soft-exponent rule is also uniform. -/
theorem generalChain_ruleOf_eq_half (i : Fin n) (W : Sit Unit (Room n) → ℝ) (a : Bool) :
    (generalChainData n q d₁ d₂ d₀ v).ruleOf W (sit n i.castSucc) a = 1 / 2 := by
  simp [OpenHier.ruleOf, Hierarchy.menuAt, generalChainData, generalChainHierarchy,
    generalChainModel, unitMetric, softRule, sit, i.isLt]

/-- The staying action contributes the level-selected two-point mixture. -/
theorem generalChain_lowAfter_room_true {V : Unit → Sit Unit (Room n) → ℝ}
    {W : Sit Unit (Room n) → ℝ} {w : ℝ} (i : Fin n)
    (hV : V () (sit n i.castSucc) = 1) (hW : W (sit n i.castSucc) = w) :
    (generalChainData n q d₁ d₂ d₀ v).lowAfter V W
      (⟨(), i.castSucc⟩ : Σ _ : Unit, Room n ()) [] true =
        q i * (stayExp 1 (d₁ i) + expFactor 1 (d₁ i) * w) +
          (1 - q i) * (stayExp 1 (d₂ i) + expFactor 1 (d₂ i) * w) := by
  unfold OpenHier.lowAfter
  rw [show (generalChainData n q d₁ d₂ d₀ v).powerOf V
    (⟨(), i.castSucc⟩ :: []) = 0 from generalChain_powerOf_eq_zero hV]
  have hW' : W [⟨(), i.castSucc⟩] = w := hW
  simp [generalChainData, generalChainHierarchy, generalChainModel, unitMetric,
    Meas.expect_add, Meas.expect_smul, smul_eq_mul, sit, hW', i.isLt]

/-- The leaving action contributes the duration `d₀ i` and the next state's value. -/
theorem generalChain_lowAfter_room_false {V : Unit → Sit Unit (Room n) → ℝ}
    {W : Sit Unit (Room n) → ℝ} {w : ℝ} (i : Fin n)
    (hV : V () (sit n i.castSucc) = 1) (hW : W (sit n i.succ) = w) :
    (generalChainData n q d₁ d₂ d₀ v).lowAfter V W
      (⟨(), i.castSucc⟩ : Σ _ : Unit, Room n ()) [] false =
        stayExp 1 (d₀ i) + expFactor 1 (d₀ i) * w := by
  unfold OpenHier.lowAfter
  rw [show (generalChainData n q d₁ d₂ d₀ v).powerOf V
    (⟨(), i.castSucc⟩ :: []) = 0 from generalChain_powerOf_eq_zero hV]
  have hW' : W [⟨(), i.succ⟩] = w := hW
  simp [generalChainData, generalChainHierarchy, generalChainModel, unitMetric,
    smul_eq_mul, sit, hW', i.isLt, nextRoom_castSucc]

end FiniteModelLemmas

/-! ### The scalar data and one generic room equation -/

/-- Duration data in the format used by the scalar backward recursion. -/
def scalarChainDataN (n : ℕ) (d₁ d₂ d₀ : Fin n → ℝ) : GeneralChainData n where
  d₀ := d₀
  d₁ := d₁
  d₂ := d₂

section ScalarBridge

variable {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {v : ℝ}

/-- A scalar room equation is exactly the uniform-policy move recursion. -/
theorem generalChain_room_move_eq {q : Fin n → ℝ} {w : Fin (n + 1) → ℝ} (i : Fin n)
    (hstep : w i.castSucc = mixedLowStep (q i) (d₁ i) (d₂ i) (d₀ i)
      (w i.succ) (w i.castSucc)) :
    chainValsN w (sit n i.castSucc) = ∑ a ∈ (Finset.univ : Finset Bool),
      uniformPolicyN (sit n i.castSucc) a *
        (generalChainData n q d₁ d₂ d₀ v).lowAfter unitCountsN (chainValsN w)
          (⟨(), i.castSucc⟩ : Σ _ : Unit, Room n ()) [] a := by
  rw [chainValsN_sit, Fintype.sum_bool,
    generalChain_lowAfter_room_false i (by rfl) (chainValsN_sit w i.succ),
    generalChain_lowAfter_room_true i (by rfl) (chainValsN_sit w i.castSucc)]
  simp only [uniformPolicyN]
  unfold mixedLowStep at hstep
  linear_combination hstep

/-- The edge low value of every coupled chain is the prescribed edge value. -/
theorem moveCoupledChainN_lowValues_edge {p : Sit Unit (Room n) → Bool → ℝ}
    {V : Unit → Sit Unit (Room n) → ℝ} {L : Sit Unit (Room n) → ℝ}
    (hc : MoveCoupledChainN n φ d₁ d₂ d₀ v p V L) :
    chainLowValsN L (edgeIndex n) = v := by
  unfold MoveCoupledChainN generalChainLevelData at hc
  have h := hc.levels.edge (sit n (edge n)) (sit_mem n (edge n))
    (generalChain_no_hand (sit_mem n (edge n))) generalChain_edge_away
  simpa [chainLowValsN, lowValues, generalChainData, edgeIndex, edge] using h

/-- Every coupled chain gives positive low values satisfying all nested scalar equations. -/
theorem moveCoupledChainN_fixedPoints {p : Sit Unit (Room n) → Bool → ℝ}
    {V : Unit → Sit Unit (Room n) → ℝ} {L : Sit Unit (Room n) → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hc : MoveCoupledChainN n φ d₁ d₂ d₀ v p V L) :
    PositiveValues (chainLowValsN L) ∧
      NestedFixedPoints φ (scalarChainDataN n d₁ d₂ d₀) v (chainLowValsN L) := by
  let w := chainLowValsN L
  have hw : PositiveValues w := fun x => lowOf_pos 1 _
  have hlevel (x : Fin (n + 1)) : levelL 1 (w x) = L (sit n x) := by
    dsimp [w, chainLowValsN, lowValues]
    exact levelL_lowOf one_ne_zero _
  unfold MoveCoupledChainN generalChainLevelData at hc
  have hc' : Coupled
      (generalChainData n (fun i => φ (levelL 1 (w i.castSucc))) d₁ d₂ d₀ v)
      (places n) p V L := by
    simpa only [hlevel] using hc
  have hwedge : w (edgeIndex n) = v := by
    have h := hc'.levels.edge (sit n (edge n)) (sit_mem n (edge n))
      (generalChain_no_hand (sit_mem n (edge n))) generalChain_edge_away
    simpa [w, chainLowValsN, lowValues, generalChainData, edgeIndex, edge] using h
  have hfixed : NestedFixedPoints φ (scalarChainDataN n d₁ d₂ d₀) v w := by
    refine ⟨hwedge, ?_⟩
    intro i
    have hV : V () (sit n i.castSucc) = 1 := generalChain_counts_room hc' i
    have hp (a : Bool) : p (sit n i.castSucc) a = 1 / 2 :=
      (hc'.rule (sit n i.castSucc) (sit_mem n i.castSucc)
        (generalChain_moves_room i) a).trans (generalChain_ruleOfLevels_eq_half i L a)
    have hmove := hc'.levels.move (⟨(), i.castSucc⟩ : Σ _ : Unit, Room n ()) []
      (sit_mem n i.castSucc) (generalChain_moves_room i)
    change w i.castSucc = ∑ a ∈ (Finset.univ : Finset Bool), p (sit n i.castSucc) a *
      (generalChainData n (fun j => φ (levelL 1 (w j.castSucc))) d₁ d₂ d₀ v).lowAfter
        V (lowValues 1 L) (⟨(), i.castSucc⟩ : Σ _ : Unit, Room n ()) [] a at hmove
    rw [Fintype.sum_bool, hp false, hp true,
      generalChain_lowAfter_room_false i hV
        (show lowValues 1 L (sit n i.succ) = w i.succ from rfl),
      generalChain_lowAfter_room_true i hV
        (show lowValues 1 L (sit n i.castSucc) = w i.castSucc from rfl)] at hmove
    have hstep : w i.castSucc = mixedLowStep (φ (levelL 1 (w i.castSucc)))
        (d₁ i) (d₂ i) (d₀ i) (w i.succ) (w i.castSucc) := by
      unfold mixedLowStep
      linear_combination hmove
    have hdisc : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i.castSucc) ≤ 1 :=
      levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i)) (expFactor_one_le_one (hd₂ i))
    have hden : 2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i.castSucc) ≠ 0 := (two_sub_pos hdisc).ne'
    have hroom := (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).2 hstep
    simpa only [scalarChainDataN, roomMap, roomIndex, nextIndex] using hroom
  exact ⟨hw, hfixed⟩

/-- The policy at every room of a coupled chain is uniform. -/
theorem moveCoupledChainN_policy_room {p : Sit Unit (Room n) → Bool → ℝ}
    {V : Unit → Sit Unit (Room n) → ℝ} {L : Sit Unit (Room n) → ℝ}
    (hc : MoveCoupledChainN n φ d₁ d₂ d₀ v p V L) (i : Fin n) (a : Bool) :
    p (sit n i.castSucc) a = uniformPolicyN (sit n i.castSucc) a := by
  unfold MoveCoupledChainN generalChainLevelData at hc
  simpa only [uniformPolicyN] using
    (hc.rule (sit n i.castSucc) (sit_mem n i.castSucc) (generalChain_moves_room i) a).trans
      (generalChain_ruleOfLevels_eq_half i L a)

/-- The policy is uniform at every move situation in `places n`. -/
theorem moveCoupledChainN_policy {p : Sit Unit (Room n) → Bool → ℝ}
    {V : Unit → Sit Unit (Room n) → ℝ} {L : Sit Unit (Room n) → ℝ}
    (hc : MoveCoupledChainN n φ d₁ d₂ d₀ v p V L) :
    ∀ s ∈ places n, (generalChainLevelData n φ d₁ d₂ d₀ v (fun x => L (sit n x))).Moves s →
      ∀ a, p s a = uniformPolicyN s a := by
  intro s hs hm a
  obtain ⟨i, rfl⟩ := generalChain_eq_moves hs hm
  exact moveCoupledChainN_policy_room hc i a

end ScalarBridge

/-! ### From nested scalar fixed points to a coupled chain -/

section CoupledConstruction

variable {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {v : ℝ}

/-- Positive nested scalar fixed points give a steady uniform-policy chain. -/
theorem generalChain_steady_of_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    {w : Fin (n + 1) → ℝ} (hw : PositiveValues w)
    (hfixed : NestedFixedPoints φ (scalarChainDataN n d₁ d₂ d₀) v w) :
    (generalChainData n (fun i => φ (levelL 1 (w i.castSucc))) d₁ d₂ d₀ v).Steady
      (places n) uniformPolicyN unitCountsN (chainValsN w) := by
  have hstep (i : Fin n) : w i.castSucc = mixedLowStep (φ (levelL 1 (w i.castSucc)))
      (d₁ i) (d₂ i) (d₀ i) (w i.succ) (w i.castSucc) := by
    have hdisc : levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i.castSucc) ≤ 1 :=
      levelDiscount_le_one hφ (expFactor_one_le_one (hd₁ i)) (expFactor_one_le_one (hd₂ i))
    have hden : 2 - levelDiscount φ (expFactor 1 (d₁ i)) (expFactor 1 (d₂ i))
        (w i.castSucc) ≠ 0 := (two_sub_pos hdisc).ne'
    apply (selfRoomMap_expFactor_eq_iff_mixedLowStep hden).1
    simpa only [scalarChainDataN, roomMap, roomIndex, nextIndex] using hfixed.2 i
  refine { counts := ?_, lows := ?_, rule := ?_ }
  · refine { one_le := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro g s hs
      exact le_rfl
    · intro g s hs μ hμ
      rw [generalChain_no_hand hs] at hμ
      simp at hμ
    · intro g s hs hn he
      rw [generalChain_eq_edge hs he]
      rfl
    · intro g ix up hs hm
      obtain ⟨i, h⟩ := generalChain_eq_moves hs hm
      cases h
      simp [unitCountsN, generalChainData, generalChainHierarchy, generalChainModel]
  · refine { pos := ?_, hand := ?_, edge := ?_, move := ?_ }
    · intro s hs
      obtain ⟨x, rfl⟩ := eq_sit_of_mem hs
      rw [chainValsN_sit]
      exact hw x
    · intro s hs μ hμ
      rw [generalChain_no_hand hs] at hμ
      simp at hμ
    · intro s hs hn he
      rw [generalChain_eq_edge hs he, chainValsN_sit]
      simpa [edgeIndex, edge, generalChainData] using hfixed.1
    · intro ix up hs hm
      obtain ⟨i, h⟩ := generalChain_eq_moves hs hm
      cases h
      exact generalChain_room_move_eq i (hstep i)
  · intro s hs hm a
    obtain ⟨i, h⟩ := generalChain_eq_moves hs hm
    cases h
    change 1 / 2 = (generalChainData n (fun j => φ (levelL 1 (w j.castSucc)))
      d₁ d₂ d₀ v).ruleOf (chainValsN w) (sit n i.castSucc) a
    exact (generalChain_ruleOf_eq_half i (chainValsN w) a).symm

/-- The explicit canonical coupled chain associated with positive nested fixed points. -/
theorem moveCoupledChainN_of_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    {w : Fin (n + 1) → ℝ} (hw : PositiveValues w)
    (hfixed : NestedFixedPoints φ (scalarChainDataN n d₁ d₂ d₀) v w) :
    MoveCoupledChainN n φ d₁ d₂ d₀ v uniformPolicyN unitCountsN (canonicalChainLevelN w) := by
  have hs := generalChain_steady_of_fixedPoints hφ hd₁ hd₂ hw hfixed
  have hc := coupled_of_steady_of_global_pos
    (N := generalChainData n (fun i => φ (levelL 1 (w i.castSucc))) d₁ d₂ d₀ v)
    (by norm_num [generalChainData, unitMetric]) (chainValsN_pos hw) hs
  change Coupled (generalChainData n (fun i => φ (levelL 1 (w i.castSucc))) d₁ d₂ d₀ v)
    (places n) uniformPolicyN unitCountsN (levelValues 1 (chainValsN w)) at hc
  exact hc

/-- Low values recover the state family used to build canonical levels. -/
theorem chainLowValsN_canonicalChainLevelN {w : Fin (n + 1) → ℝ}
    (hw : PositiveValues w) : chainLowValsN (canonicalChainLevelN w) = w := by
  funext x
  exact (congrFun (lowValues_canonicalChainLevelN hw) (sit n x)).trans (chainValsN_sit w x)

/-- For canonical values, coupling is exactly the nested scalar system. -/
theorem moveCoupledChainN_canonical_iff_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    {w : Fin (n + 1) → ℝ} (hw : PositiveValues w) :
    MoveCoupledChainN n φ d₁ d₂ d₀ v uniformPolicyN unitCountsN (canonicalChainLevelN w) ↔
      NestedFixedPoints φ (scalarChainDataN n d₁ d₂ d₀) v w := by
  constructor
  · intro hc
    have h := moveCoupledChainN_fixedPoints hφ hd₁ hd₂ hc
    rw [chainLowValsN_canonicalChainLevelN hw] at h
    exact h.2
  · intro hfixed
    exact moveCoupledChainN_of_fixedPoints hφ hd₁ hd₂ hw hfixed

/-- Existence of a positive canonical coupled chain from backward scalar existence. -/
theorem moveCoupledChainN_exists_canonical {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hD : (scalarChainDataN n d₁ d₂ d₀).Positive) :
    ∃ w : Fin (n + 1) → ℝ, PositiveValues w ∧
      NestedFixedPoints φ (scalarChainDataN n d₁ d₂ d₀) v w ∧
      MoveCoupledChainN n φ d₁ d₂ d₀ v uniformPolicyN unitCountsN (canonicalChainLevelN w) := by
  obtain ⟨w, hw, hfixed⟩ :=
    exists_nestedFixedPoints hφc hφ n (scalarChainDataN n d₁ d₂ d₀) v hv hD
  have hd₁ : ∀ i, 0 ≤ d₁ i := fun i => (hD i).2.1.le
  have hd₂ : ∀ i, 0 ≤ d₂ i := fun i => (hD i).2.2.le
  exact ⟨w, hw, hfixed, moveCoupledChainN_of_fixedPoints hφ hd₁ hd₂ hw hfixed⟩

/-- Existence of some coupled policy, counts and levels for the arbitrary finite chain. -/
theorem moveCoupledChainN_exists {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hv : 0 < v)
    (hD : (scalarChainDataN n d₁ d₂ d₀).Positive) :
    ∃ p V L, MoveCoupledChainN n φ d₁ d₂ d₀ v p V L := by
  obtain ⟨w, hw, hfixed, hc⟩ := moveCoupledChainN_exists_canonical hφc hφ hv hD
  exact ⟨uniformPolicyN, unitCountsN, canonicalChainLevelN w, hc⟩

/-- Coupled existence is equivalent to existence of a positive nested scalar solution. -/
theorem moveCoupledChainN_exists_iff_positive_fixedPoints
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i) :
    (∃ p V L, MoveCoupledChainN n φ d₁ d₂ d₀ v p V L) ↔
      ∃ w : Fin (n + 1) → ℝ, PositiveValues w ∧
        NestedFixedPoints φ (scalarChainDataN n d₁ d₂ d₀) v w := by
  constructor
  · rintro ⟨p, V, L, hc⟩
    obtain ⟨hw, hfixed⟩ := moveCoupledChainN_fixedPoints hφ hd₁ hd₂ hc
    exact ⟨chainLowValsN L, hw, hfixed⟩
  · rintro ⟨w, hw, hfixed⟩
    have hv : 0 < v := by
      rw [← hfixed.1]
      exact hw _
    exact ⟨uniformPolicyN, unitCountsN, canonicalChainLevelN w,
      moveCoupledChainN_of_fixedPoints hφ hd₁ hd₂ hw hfixed⟩

end CoupledConstruction

/-! ### Uniqueness transferred from the scalar recursion -/

section CoupledUniqueness

variable {n : ℕ} {φ : ℝ → ℝ} {d₁ d₂ d₀ : Fin n → ℝ} {v : ℝ}

/-- Every coupled chain has unit goal count on all its places. -/
theorem moveCoupledChainN_counts_eq_one {p : Sit Unit (Room n) → Bool → ℝ}
    {V : Unit → Sit Unit (Room n) → ℝ} {L : Sit Unit (Room n) → ℝ}
    (hc : MoveCoupledChainN n φ d₁ d₂ d₀ v p V L) {s : Sit Unit (Room n)}
    (hs : s ∈ places n) : V () s = 1 := by
  unfold MoveCoupledChainN generalChainLevelData at hc
  obtain ⟨x, rfl⟩ := eq_sit_of_mem hs
  by_cases hx : x.val < n
  · let i : Fin n := ⟨x.val, hx⟩
    have hxi : x = i.castSucc := by
      apply Fin.ext
      rfl
    rw [hxi]
    exact generalChain_counts_room hc i
  · have hxn : x.val = n := by
      have := x.isLt
      omega
    have hxedge : x = edge n := by
      apply Fin.ext
      simpa [edge] using hxn
    subst x
    have h := hc.counts.edge () (sit n (edge n)) (sit_mem n (edge n))
      (generalChain_no_hand (sit_mem n (edge n))) generalChain_edge_away
    simpa [generalChainData] using h

/-- Room-wise scalar uniqueness gives uniqueness of the whole low-value family. -/
theorem moveCoupledChainN_unique_values
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hunique : RoomUnique φ (scalarChainDataN n d₁ d₂ d₀))
    {p p' : Sit Unit (Room n) → Bool → ℝ}
    {V V' : Unit → Sit Unit (Room n) → ℝ} {L L' : Sit Unit (Room n) → ℝ}
    (hc : MoveCoupledChainN n φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupledChainN n φ d₁ d₂ d₀ v p' V' L') :
    chainLowValsN L = chainLowValsN L' := by
  obtain ⟨hw, hfixed⟩ := moveCoupledChainN_fixedPoints hφ hd₁ hd₂ hc
  obtain ⟨hw', hfixed'⟩ := moveCoupledChainN_fixedPoints hφ hd₁ hd₂ hc'
  exact nestedFixedPoints_unique hunique hw hw' hfixed hfixed'

/-- Scalar uniqueness gives levels and counts on `places n` and policies at every room. -/
theorem moveCoupledChainN_unique_on_places
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hunique : RoomUnique φ (scalarChainDataN n d₁ d₂ d₀))
    {p p' : Sit Unit (Room n) → Bool → ℝ}
    {V V' : Unit → Sit Unit (Room n) → ℝ} {L L' : Sit Unit (Room n) → ℝ}
    (hc : MoveCoupledChainN n φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupledChainN n φ d₁ d₂ d₀ v p' V' L') :
    (∀ s ∈ places n, L s = L' s) ∧
      (∀ s ∈ places n, V () s = V' () s) ∧
      (∀ i : Fin n, ∀ a, p (sit n i.castSucc) a = p' (sit n i.castSucc) a) := by
  have hlow := moveCoupledChainN_unique_values hφ hd₁ hd₂ hunique hc hc'
  have hlevel (x : Fin (n + 1)) : L (sit n x) = L' (sit n x) := by
    exact lowOf_inj one_ne_zero (congrFun hlow x)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨x, rfl⟩ := eq_sit_of_mem hs
    exact hlevel x
  · intro s hs
    rw [moveCoupledChainN_counts_eq_one hc hs, moveCoupledChainN_counts_eq_one hc' hs]
  · intro i a
    exact (moveCoupledChainN_policy_room hc i a).trans
      (moveCoupledChainN_policy_room hc' i a).symm

/-- A common room-wise contraction bound gives uniqueness on all coupled places. -/
theorem moveCoupledChainN_unique_on_places_of_contractionOn
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ (i : Fin n) (z : ℝ), ∀ x ∈ Ioi (0 : ℝ), ∀ y ∈ Ioi (0 : ℝ),
      dist (roomMap φ (scalarChainDataN n d₁ d₂ d₀) i z x)
        (roomMap φ (scalarChainDataN n d₁ d₂ d₀) i z y) ≤ K * dist x y)
    {p p' : Sit Unit (Room n) → Bool → ℝ}
    {V V' : Unit → Sit Unit (Room n) → ℝ} {L L' : Sit Unit (Room n) → ℝ}
    (hc : MoveCoupledChainN n φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupledChainN n φ d₁ d₂ d₀ v p' V' L') :
    (∀ s ∈ places n, L s = L' s) ∧
      (∀ s ∈ places n, V () s = V' () s) ∧
      (∀ i : Fin n, ∀ a, p (sit n i.castSucc) a = p' (sit n i.castSucc) a) := by
  exact moveCoupledChainN_unique_on_places hφ hd₁ hd₂
    (roomUnique_of_contractionOn hK0 hK1 hcontract) hc hc'

/-- Room-wise strict monotonicity of `x - roomMap … x` gives the same uniqueness. -/
theorem moveCoupledChainN_unique_on_places_of_strictMono_sub
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hd₁ : ∀ i, 0 ≤ d₁ i) (hd₂ : ∀ i, 0 ≤ d₂ i)
    (hmono : ∀ (i : Fin n) (z : ℝ),
      StrictMonoOn (fun x => x - roomMap φ (scalarChainDataN n d₁ d₂ d₀) i z x) (Ioi 0))
    {p p' : Sit Unit (Room n) → Bool → ℝ}
    {V V' : Unit → Sit Unit (Room n) → ℝ} {L L' : Sit Unit (Room n) → ℝ}
    (hc : MoveCoupledChainN n φ d₁ d₂ d₀ v p V L)
    (hc' : MoveCoupledChainN n φ d₁ d₂ d₀ v p' V' L') :
    (∀ s ∈ places n, L s = L' s) ∧
      (∀ s ∈ places n, V () s = V' () s) ∧
      (∀ i : Fin n, ∀ a, p (sit n i.castSucc) a = p' (sit n i.castSucc) a) := by
  exact moveCoupledChainN_unique_on_places hφ hd₁ hd₂
    (roomUnique_of_strictMono_sub hmono) hc hc'

end CoupledUniqueness

end SafeAgents.OpenHier.GeneralChainLevelReadingKernel
