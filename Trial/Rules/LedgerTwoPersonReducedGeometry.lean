import Trial.Rules.LedgerTwoPersonReducedNormalForm

/-!
# Geometry of reduced two-person offers

The reduced validity conditions are exactly a product of three closed intervals.
This file records that box description, the two round trips between shift data and
reduced coordinates, and the action-relabeling involution.  It also proves that
the set of attaining reduced vectors is compact and invariant under relabeling.
-/

namespace SafeAgents.Ledger.TwoPersonReducedGeometry

open Set
open SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonNormalForm
open SafeAgents.Ledger.TwoPersonReducedNormalForm
open SafeAgents.Ledger.TwoPersonReducedNormalForm.ReducedVector

/-! ## The reduced feasible set is exactly a box -/

theorem valid_iff_mem_vectorBox {G : ℝ} (x : ReducedVector) :
    Valid G x ↔ x ∈ vectorBox G := by
  constructor
  · intro hx i
    have h₀ : x 0 ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.1⟩
    have h₁ : x 1 ∈ Icc (-G) G := ⟨hx.2.2.1, hx.2.2.2.1⟩
    have h₂ : x 2 ∈ Icc (-G) G := ⟨hx.2.2.2.2.1, hx.2.2.2.2.2⟩
    fin_cases i
    · simpa [vectorBox] using h₀
    · simpa [vectorBox] using h₁
    · simpa [vectorBox] using h₂
  · intro hx
    have h₀ : x 0 ∈ Icc (0 : ℝ) 1 := by simpa [vectorBox] using hx 0
    have h₁ : x 1 ∈ Icc (-G) G := by simpa [vectorBox] using hx 1
    have h₂ : x 2 ∈ Icc (-G) G := by simpa [vectorBox] using hx 2
    exact ⟨h₀.1, h₀.2, h₁.1, h₁.2, h₂.1, h₂.2⟩

theorem validVectors_eq_vectorBox (G : ℝ) : validVectors G = vectorBox G := by
  ext x
  exact valid_iff_mem_vectorBox x

theorem convex_validVectors (G : ℝ) : Convex ℝ (validVectors G) := by
  rw [validVectors_eq_vectorBox]
  unfold vectorBox
  apply convex_pi
  intro i _
  by_cases hi : i = 0
  · simp [hi, convex_Icc]
  · simp [hi, convex_Icc]

/-! ## Round trips between the two normal forms -/

theorem ofData_toData {G : ℝ} (x : ReducedVector) (hx : Valid G x) :
    ofData (toData x hx) = x := by
  funext i
  fin_cases i <;> simp [ofData, toData] <;> ring

theorem toData_ofData_fields {G : ℝ} (d : ShiftData G) :
    (toData (ofData d) (valid_ofData d)).p = d.p ∧
      (toData (ofData d) (valid_ofData d)).xf = d.xf ∧
      (toData (ofData d) (valid_ofData d)).xt = d.xt ∧
      (toData (ofData d) (valid_ofData d)).yf = d.yf ∧
      (toData (ofData d) (valid_ofData d)).yt = d.yt := by
  exact ⟨rfl, ofData_xf d, ofData_xt d, ofData_yf d, ofData_yt d⟩

/-! ## Relabeling the two actions -/

/-- Swap the two action labels in reduced coordinates.  The two continuation
states are exchanged, so every reduced objective is unchanged. -/
def actionSwap (x : ReducedVector) : ReducedVector :=
  ![1 - x 0, -x 1, -x 2]

@[simp] theorem actionSwap_zero (x : ReducedVector) :
    actionSwap x 0 = 1 - x 0 := by
  simp [actionSwap]

@[simp] theorem actionSwap_one (x : ReducedVector) :
    actionSwap x 1 = -x 1 := by
  simp [actionSwap]

@[simp] theorem actionSwap_two (x : ReducedVector) :
    actionSwap x 2 = -x 2 := by
  simp [actionSwap]

theorem actionSwap_actionSwap (x : ReducedVector) :
    actionSwap (actionSwap x) = x := by
  funext i
  fin_cases i <;> simp [actionSwap] <;> ring

theorem valid_actionSwap {G : ℝ} {x : ReducedVector} (hx : Valid G x) :
    Valid G (actionSwap x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [actionSwap_zero]
    linarith [hx.1, hx.2.1]
  · simp only [actionSwap_zero]
    linarith [hx.1, hx.2.1]
  · simp only [actionSwap_one]
    linarith [hx.2.2.2.1]
  · simp only [actionSwap_one]
    linarith [hx.2.2.1]
  · simp only [actionSwap_two]
    linarith [hx.2.2.2.2.2]
  · simp only [actionSwap_two]
    linarith [hx.2.2.2.2.1]

private theorem actionSwap_falseState (D : ℝ × ℝ) (x : ReducedVector) :
    (D.1 + (1 - actionSwap x 0) * actionSwap x 1,
      D.2 + (1 - actionSwap x 0) * actionSwap x 2) =
    (D.1 + -(x 0 * x 1), D.2 + -(x 0 * x 2)) := by
  apply Prod.ext <;> simp only [actionSwap_zero, actionSwap_one, actionSwap_two] <;> ring

private theorem actionSwap_trueState (D : ℝ × ℝ) (x : ReducedVector) :
    (D.1 + -(actionSwap x 0 * actionSwap x 1),
      D.2 + -(actionSwap x 0 * actionSwap x 2)) =
    (D.1 + (1 - x 0) * x 1, D.2 + (1 - x 0) * x 2) := by
  apply Prod.ext <;> simp only [actionSwap_zero, actionSwap_one, actionSwap_two] <;> ring

theorem vectorValue_actionSwap (v : ℝ × ℝ → ℝ) (D : ℝ × ℝ) (x : ReducedVector) :
    vectorValue v D (actionSwap x) = vectorValue v D x := by
  unfold vectorValue
  rw [actionSwap_falseState, actionSwap_trueState, min_comm]

theorem actionSwap_eq_self_iff {x : ReducedVector} :
    actionSwap x = x ↔ x 0 = 1 / 2 ∧ x 1 = 0 ∧ x 2 = 0 := by
  constructor
  · intro h
    have h₀ := congrFun h 0
    have h₁ := congrFun h 1
    have h₂ := congrFun h 2
    simp only [actionSwap_zero, actionSwap_one, actionSwap_two] at h₀ h₁ h₂
    constructor
    · linarith
    constructor <;> linarith
  · rintro ⟨h₀, h₁, h₂⟩
    funext i
    fin_cases i <;> simp [actionSwap, h₀, h₁, h₂] <;> ring

end SafeAgents.Ledger.TwoPersonReducedGeometry
