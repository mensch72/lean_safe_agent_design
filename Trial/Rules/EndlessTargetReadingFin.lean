import Trial.Rules.EndlessTargetReadingLadder

/-!
# Finite-function interface for target-reading chains

The list ladder in `EndlessTargetReadingLadder` is convenient for backward
computation.  This file gives the same system on `Fin (n + 1)`, with the edge at
`Fin.last n`, and proves that the two presentations are exactly equivalent.
-/

namespace SafeAgents.OpenHier.TargetReadingFin

open Set Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.TargetReadingChain
open SafeAgents.OpenHier.TargetReadingChainNLadder

/-- Duration triples for `n` rooms, ordered from upstream to downstream. -/
abbrev TargetDurations (n : ℕ) := Fin n → RoomDurations

/-- Target-reading equations on `Fin (n + 1)`.  At room `i`, both the leaving
value and the level read by the staying mixture are taken at `i.succ`; the last
coordinate is the edge. -/
def TargetNestedFixedPoints {n : ℕ} (φ : ℝ → ℝ) (v : ℝ)
    (d : TargetDurations n) (w : Fin (n + 1) → ℝ) : Prop :=
  w (Fin.last n) = v ∧
    ∀ i : Fin n, targetStep φ (d i) (w i.succ) = w i.castSucc

/-- The head and downstream tail of a finite target-reading system. -/
theorem targetNestedFixedPoints_succ_iff {n : ℕ} (φ : ℝ → ℝ) (v : ℝ)
    (d : TargetDurations (n + 1)) (w : Fin (n + 2) → ℝ) :
    TargetNestedFixedPoints φ v d w ↔
      targetStep φ (d 0) ((Fin.tail w) 0) = w 0 ∧
        TargetNestedFixedPoints φ v (Fin.tail d) (Fin.tail w) := by
  constructor
  · intro hw
    constructor
    · simpa [Fin.tail] using hw.2 0
    · constructor
      · simpa [Fin.tail] using hw.1
      · intro i
        simpa only [Fin.tail, Fin.castSucc_succ] using hw.2 i.succ
  · rintro ⟨hhead, htail⟩
    constructor
    · simpa [Fin.tail] using htail.1
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [Fin.tail] using hhead
      · simpa only [Fin.tail, Fin.castSucc_succ] using htail.2 j

/-- Head of a nonempty `List.ofFn`, independently of the fallback. -/
theorem headD_ofFn_succ {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (fallback : α) :
    (List.ofFn f).headD fallback = f 0 := by
  rw [List.ofFn_succ, List.headD_cons]

/-- The finite-function and list presentations of target reading coincide. -/
theorem targetNestedFixedPoints_iff_ladder {n : ℕ} (φ : ℝ → ℝ) (v : ℝ)
    (d : TargetDurations n) (w : Fin (n + 1) → ℝ) :
    TargetNestedFixedPoints φ v d w ↔
      TargetLadder φ v (List.ofFn d) (List.ofFn w) := by
  induction n with
  | zero =>
      simp [TargetNestedFixedPoints, targetLadder_edge_iff, List.ofFn_succ]
  | succ n ih =>
      rw [targetNestedFixedPoints_succ_iff]
      have hd : List.ofFn d = d 0 :: List.ofFn (Fin.tail d) := List.ofFn_succ
      have hw : List.ofFn w = w 0 :: List.ofFn (Fin.tail w) := List.ofFn_succ
      rw [hd, hw, targetLadder_cons_iff, ih, headD_ofFn_succ]
      exact and_congr eq_comm Iff.rfl

/-- The explicit list computation has one entry per room plus the edge. -/
theorem targetValues_length (φ : ℝ → ℝ) (ds : List RoomDurations) (v : ℝ) :
    (targetValues φ ds v).length = ds.length + 1 :=
  (targetValues_ladder φ ds v).length_eq

/-- Canonical target values as a function on rooms and the edge.  The fallback
is irrelevant at every index in `Fin (n + 1)`. -/
noncomputable def targetValuesN {n : ℕ} (φ : ℝ → ℝ)
    (d : TargetDurations n) (v : ℝ) : Fin (n + 1) → ℝ :=
  fun i => (targetValues φ (List.ofFn d) v).getD i.val v

/-- Indexing the explicit list and applying `List.ofFn` are inverse operations
for the canonical finite values. -/
theorem ofFn_targetValuesN {n : ℕ} (φ : ℝ → ℝ)
    (d : TargetDurations n) (v : ℝ) :
    List.ofFn (targetValuesN φ d v) = targetValues φ (List.ofFn d) v := by
  have hlen : (targetValues φ (List.ofFn d) v).length = n + 1 := by
    rw [targetValues_length, List.length_ofFn]
  apply List.ext_getElem
  · simpa using hlen.symm
  · intro i _hi hi'
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hi'

/-- The canonical finite values solve the list ladder. -/
theorem targetValuesN_ladder {n : ℕ} (φ : ℝ → ℝ)
    (d : TargetDurations n) (v : ℝ) :
    TargetLadder φ v (List.ofFn d) (List.ofFn (targetValuesN φ d v)) := by
  rw [ofFn_targetValuesN]
  exact targetValues_ladder φ (List.ofFn d) v

/-- The canonical finite values solve every finite-function room equation. -/
theorem targetValuesN_fixed {n : ℕ} (φ : ℝ → ℝ)
    (d : TargetDurations n) (v : ℝ) :
    TargetNestedFixedPoints φ v d (targetValuesN φ d v) :=
  (targetNestedFixedPoints_iff_ladder φ v d _).2 (targetValuesN_ladder φ d v)

/-- Existence for an arbitrary finite target-reading chain, without continuity,
positivity, or contraction hypotheses. -/
theorem targetNestedFixedPoints_exists {n : ℕ} (φ : ℝ → ℝ)
    (d : TargetDurations n) (v : ℝ) :
    ∃ w : Fin (n + 1) → ℝ, TargetNestedFixedPoints φ v d w :=
  ⟨targetValuesN φ d v, targetValuesN_fixed φ d v⟩

/-- The backward target-reading equations determine all room and edge values. -/
theorem targetNestedFixedPoints_unique {n : ℕ} {φ : ℝ → ℝ} {v : ℝ}
    {d : TargetDurations n} {w w' : Fin (n + 1) → ℝ}
    (hw : TargetNestedFixedPoints φ v d w)
    (hw' : TargetNestedFixedPoints φ v d w') : w = w' := by
  apply List.ofFn_injective (n := n + 1)
  exact targetLadder_unique
    ((targetNestedFixedPoints_iff_ladder φ v d w).1 hw)
    ((targetNestedFixedPoints_iff_ladder φ v d w').1 hw')

/-- Probability-valued reading laws, nonnegative durations, and a positive edge
value make every value in a finite target-reading solution positive. -/
theorem TargetNestedFixedPoints.pos {n : ℕ} {φ : ℝ → ℝ} {v : ℝ}
    {d : TargetDurations n} {w : Fin (n + 1) → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hd : ∀ i, 0 ≤ (d i).d₀ ∧ 0 ≤ (d i).d₁ ∧ 0 ≤ (d i).d₂)
    (hv : 0 < v) (h : TargetNestedFixedPoints φ v d w) : ∀ i, 0 < w i := by
  have hdlist : ∀ r ∈ List.ofFn d,
      0 ≤ r.d₀ ∧ 0 ≤ r.d₁ ∧ 0 ≤ r.d₂ :=
    List.forall_mem_ofFn_iff.2 hd
  have hpos := ((targetNestedFixedPoints_iff_ladder φ v d w).1 h).pos hφ hdlist hv
  exact List.forall_mem_ofFn_iff.1 hpos

/-- Positive canonical values exist for every finite target-reading chain under
the standard probability and duration hypotheses. -/
theorem targetNestedFixedPoints_exists_positive {n : ℕ} {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (d : TargetDurations n)
    (hd : ∀ i, 0 ≤ (d i).d₀ ∧ 0 ≤ (d i).d₁ ∧ 0 ≤ (d i).d₂)
    {v : ℝ} (hv : 0 < v) :
    ∃ w : Fin (n + 1) → ℝ, TargetNestedFixedPoints φ v d w ∧ ∀ i, 0 < w i := by
  refine ⟨targetValuesN φ d v, targetValuesN_fixed φ d v, ?_⟩
  exact (targetValuesN_fixed φ d v).pos hφ hd hv

/-- All three duration discounts at every room equal `δ`. -/
def HasConstantDiscountsN (δ : ℝ) {n : ℕ} (d : TargetDurations n) : Prop :=
  ∀ i, expFactor 1 (d i).d₀ = δ ∧
    expFactor 1 (d i).d₁ = δ ∧ expFactor 1 (d i).d₂ = δ

/-- Closed form at every coordinate of a constant-law, constant-discount
solution.  Coordinate `i` has `n - i` rooms downstream, including the edge at
`i = n`. -/
theorem TargetNestedFixedPoints.eq_constant {n : ℕ} {φ : ℝ → ℝ} {q δ v : ℝ}
    {d : TargetDurations n} {w : Fin (n + 1) → ℝ}
    (hφ : ∀ x, φ x = q) (hd : HasConstantDiscountsN δ d)
    (hw : TargetNestedFixedPoints φ v d w) (i : Fin (n + 1)) :
    w i = 1 + (δ / (2 - δ)) ^ (n - i.val) * (v - 1) := by
  induction i using Fin.reverseInduction with
  | last =>
      rw [hw.1]
      change v = 1 + (δ / (2 - δ)) ^ (n - n) * (v - 1)
      rw [Nat.sub_self, pow_zero, one_mul]
      ring
  | cast i ih =>
      rw [← hw.2 i, targetStep_constant hφ (hd i)]
      have hi := i.isLt
      have hexp : n - i.val = (n - (i.val + 1)) + 1 := by omega
      simp only [Fin.val_succ] at ih
      rw [ih]
      simp only [Fin.val_castSucc]
      rw [hexp, pow_succ]
      ring

/-- The canonical finite values have the same closed form. -/
theorem targetValuesN_constant {n : ℕ} {φ : ℝ → ℝ} {q δ v : ℝ}
    (hφ : ∀ x, φ x = q) (d : TargetDurations n)
    (hd : HasConstantDiscountsN δ d) (i : Fin (n + 1)) :
    targetValuesN φ d v i = 1 + (δ / (2 - δ)) ^ (n - i.val) * (v - 1) :=
  (targetValuesN_fixed φ d v).eq_constant hφ hd i

/-- At two rooms, the finite-function computation is exactly the existing
upper-room/lower-room/edge target-value list. -/
theorem ofFn_targetValuesN_two (φ : ℝ → ℝ) (dU dL : RoomDurations) (v : ℝ) :
    List.ofFn (targetValuesN φ ![dU, dL] v) =
      [targetUpperValue φ dU.d₀ dU.d₁ dU.d₂
          (targetLowerValue φ dL.d₀ dL.d₁ dL.d₂ v),
        targetLowerValue φ dL.d₀ dL.d₁ dL.d₂ v, v] := by
  rw [ofFn_targetValuesN]
  simpa [List.ofFn_succ] using
    (targetValues_two φ dU.d₀ dU.d₁ dU.d₂ dL.d₀ dL.d₁ dL.d₂ v)

/-- The two-coordinate finite predicate is exactly the pair of explicit target
value equations used by the existing coupled two-room model. -/
theorem targetNestedFixedPoints_two_iff (φ : ℝ → ℝ) (v wU wL : ℝ)
    (dU dL : RoomDurations) :
    TargetNestedFixedPoints φ v ![dU, dL] ![wU, wL, v] ↔
      wL = targetLowerValue φ dL.d₀ dL.d₁ dL.d₂ v ∧
        wU = targetUpperValue φ dU.d₀ dU.d₁ dU.d₂ wL := by
  simp [TargetNestedFixedPoints, targetStep, targetLowerValue, targetUpperValue,
    Fin.forall_fin_succ, eq_comm]
  constructor <;> intro h <;> exact ⟨h.2, h.1⟩

end SafeAgents.OpenHier.TargetReadingFin
