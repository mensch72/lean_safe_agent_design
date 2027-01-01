import Mathlib
import Trial.Rules.LedgerTwoPersonHorizonTwoGeneral

/-!
# A three-coordinate normal form for two-action offers

The five coordinates in `ShiftVector` satisfy two weighted-mean equations.
Writing `a = xf - xt` and `b = yf - yt` eliminates those equations:
`xf = (1 - p) * a`, `xt = -p * a`, and similarly for the second coordinate.
The remaining validity conditions are just a three-dimensional box.
-/

namespace SafeAgents.Ledger.TwoPersonReducedNormalForm

open SafeAgents.Ledger.TwoPersonValue
open SafeAgents.Ledger.TwoPersonValue.SqrtHalf
open SafeAgents.Ledger.TwoPersonMetric
open SafeAgents.Ledger.TwoPersonNormalForm
open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral

/-- The three independent coordinates `(p, a, b)` of a two-action offer. -/
abbrev ReducedVector := Fin 3 → ℝ

namespace ReducedVector

/-- Validity after eliminating the two weighted-mean equations. -/
def Valid (G : ℝ) (x : ReducedVector) : Prop :=
  0 ≤ x 0 ∧ x 0 ≤ 1 ∧
    -G ≤ x 1 ∧ x 1 ≤ G ∧ -G ≤ x 2 ∧ x 2 ≤ G

/-- Reconstruct the five shift coordinates from `(p, a, b)`. -/
def toData {G : ℝ} (x : ReducedVector) (h : Valid G x) : ShiftData G where
  p := x 0
  xf := (1 - x 0) * x 1
  xt := -(x 0 * x 1)
  yf := (1 - x 0) * x 2
  yt := -(x 0 * x 2)
  hp0 := h.1
  hp1 := h.2.1
  hx := by ring
  hy := by ring
  hxf := by
    change (1 - x 0) * x 1 - -(x 0 * x 1) ≤ G
    rw [show (1 - x 0) * x 1 - -(x 0 * x 1) = x 1 by ring]
    exact h.2.2.2.1
  hxt := by
    change -(x 0 * x 1) - (1 - x 0) * x 1 ≤ G
    rw [show -(x 0 * x 1) - (1 - x 0) * x 1 = -x 1 by ring]
    linarith [h.2.2.1]
  hyf := by
    change (1 - x 0) * x 2 - -(x 0 * x 2) ≤ G
    rw [show (1 - x 0) * x 2 - -(x 0 * x 2) = x 2 by ring]
    exact h.2.2.2.2.2
  hyt := by
    change -(x 0 * x 2) - (1 - x 0) * x 2 ≤ G
    rw [show -(x 0 * x 2) - (1 - x 0) * x 2 = -x 2 by ring]
    linarith [h.2.2.2.2.1]

/-- Eliminate the weighted-mean equations in structured shift data. -/
def ofData {G : ℝ} (d : ShiftData G) : ReducedVector :=
  ![d.p, d.xf - d.xt, d.yf - d.yt]

theorem valid_ofData {G : ℝ} (d : ShiftData G) : Valid G (ofData d) := by
  refine ⟨d.hp0, d.hp1, ?_, d.hxf, ?_, d.hyf⟩
  · change -G ≤ d.xf - d.xt
    linarith [d.hxt]
  · change -G ≤ d.yf - d.yt
    linarith [d.hyt]

/-- The first eliminated coordinate reconstructs `xf`. -/
theorem ofData_xf {G : ℝ} (d : ShiftData G) :
    (1 - d.p) * (d.xf - d.xt) = d.xf := by
  linear_combination -d.hx

/-- The first eliminated coordinate reconstructs `xt`. -/
theorem ofData_xt {G : ℝ} (d : ShiftData G) :
    -(d.p * (d.xf - d.xt)) = d.xt := by
  linear_combination -d.hx

/-- The second eliminated coordinate reconstructs `yf`. -/
theorem ofData_yf {G : ℝ} (d : ShiftData G) :
    (1 - d.p) * (d.yf - d.yt) = d.yf := by
  linear_combination -d.hy

/-- The second eliminated coordinate reconstructs `yt`. -/
theorem ofData_yt {G : ℝ} (d : ShiftData G) :
    -(d.p * (d.yf - d.yt)) = d.yt := by
  linear_combination -d.hy

/-- The two-action continuation value in reduced coordinates. -/
def vectorValue (v : ℝ × ℝ → ℝ) (D : ℝ × ℝ) (x : ReducedVector) : ℝ :=
  min (v (D.1 + (1 - x 0) * x 1, D.2 + (1 - x 0) * x 2))
    (v (D.1 + -(x 0 * x 1), D.2 + -(x 0 * x 2)))

/-- The set of valid reduced vectors. -/
def validVectors (G : ℝ) : Set ReducedVector := {x | Valid G x}

/-- A compact product box containing all valid reduced vectors. -/
def vectorBox (G : ℝ) : Set ReducedVector :=
  Set.univ.pi fun i => if i = 0 then Set.Icc 0 1 else Set.Icc (-G) G

theorem validVectors_nonempty {G : ℝ} (hG : 0 ≤ G) : (validVectors G).Nonempty := by
  refine ⟨fun _ => 0, ?_⟩
  simp [validVectors, Valid, hG]

theorem isClosed_validVectors (G : ℝ) : IsClosed (validVectors G) := by
  simp only [validVectors, Valid, Set.ofPred_and]
  repeat' apply IsClosed.inter
  all_goals apply isClosed_le <;> fun_prop

theorem isCompact_vectorBox (G : ℝ) : IsCompact (vectorBox G) := by
  unfold vectorBox
  apply isCompact_univ_pi
  intro i
  by_cases hi : i = 0
  · simp [hi]
    exact isCompact_Icc
  · simp [hi]
    exact isCompact_Icc

theorem validVectors_subset_vectorBox {G : ℝ} (hG : 0 ≤ G) :
    validVectors G ⊆ vectorBox G := by
  intro x hx i
  have h := hx
  change 0 ≤ x 0 ∧ x 0 ≤ 1 ∧
    -G ≤ x 1 ∧ x 1 ≤ G ∧ -G ≤ x 2 ∧ x 2 ≤ G at h
  have h₀ : x 0 ∈ Set.Icc 0 1 := ⟨h.1, h.2.1⟩
  have h₁ : x 1 ∈ Set.Icc (-G) G := ⟨h.2.2.1, h.2.2.2.1⟩
  have h₂ : x 2 ∈ Set.Icc (-G) G := ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩
  fin_cases i
  · simpa [vectorBox] using h₀
  · simpa [vectorBox] using h₁
  · simpa [vectorBox] using h₂

theorem isCompact_validVectors {G : ℝ} (hG : 0 ≤ G) : IsCompact (validVectors G) :=
  (isCompact_vectorBox G).of_isClosed_subset (isClosed_validVectors G)
    (validVectors_subset_vectorBox hG)

theorem vectorValue_ofData {G : ℝ} (v : ℝ × ℝ → ℝ) (D : ℝ × ℝ) (d : ShiftData G) :
    vectorValue v D (ofData d) =
      min (v (D.1 + d.xf, D.2 + d.yf)) (v (D.1 + d.xt, D.2 + d.yt)) := by
  change min (v (D.1 + (1 - d.p) * (d.xf - d.xt),
      D.2 + (1 - d.p) * (d.yf - d.yt)))
    (v (D.1 + -(d.p * (d.xf - d.xt)), D.2 + -(d.p * (d.yf - d.yt)))) = _
  rw [ofData_xf, ofData_xt, ofData_yf, ofData_yt]

theorem vectorValue_toData {G : ℝ} (v : ℝ × ℝ → ℝ) (D : ℝ × ℝ)
    (x : ReducedVector) (h : Valid G x) :
    vectorValue v D x =
      min (v (D.1 + (toData x h).xf, D.2 + (toData x h).yf))
        (v (D.1 + (toData x h).xt, D.2 + (toData x h).yt)) := by
  rfl

/-- The reduced three-coordinate image is exactly the original shift image. -/
theorem shiftValues_eq_image_vectorValue (G : ℝ) (v : ℝ × ℝ → ℝ) (D : ℝ × ℝ) :
    shiftValues G v D = vectorValue v D '' validVectors G := by
  ext z
  constructor
  · rintro ⟨d, rfl⟩
    refine ⟨ofData d, valid_ofData d, ?_⟩
    exact vectorValue_ofData v D d
  · rintro ⟨x, hx, rfl⟩
    refine ⟨toData x hx, ?_⟩
    exact vectorValue_toData v D x hx

theorem continuous_vectorValue {v : ℝ × ℝ → ℝ} (hv : Continuous v) (D : ℝ × ℝ) :
    Continuous (vectorValue v D) := by
  unfold vectorValue
  apply Continuous.min
  · exact hv.comp (by fun_prop)
  · exact hv.comp (by fun_prop)

/-- A continuous continuation value has an attaining reduced vector. -/
theorem exists_sSup_shiftValues_eq {G : ℝ} (hG : 0 ≤ G)
    {v : ℝ × ℝ → ℝ} (hv : Continuous v) (D : ℝ × ℝ) :
    ∃ x : ReducedVector, Valid G x ∧
      sSup (shiftValues G v D) = vectorValue v D x := by
  obtain ⟨x, hx, hmax, _hge⟩ :=
    (isCompact_validVectors hG).exists_sSup_image_eq_and_ge
      (validVectors_nonempty hG) (continuous_vectorValue hv D).continuousOn
  refine ⟨x, hx, ?_⟩
  rwa [← shiftValues_eq_image_vectorValue G v D] at hmax

/-- Every finite-horizon Bellman supremum is attained in three coordinates. -/
theorem exists_optimal_reducedVector {G : ℝ} (hG : 0 ≤ G) (n : ℕ) (D : ℝ × ℝ) :
    ∃ x : ReducedVector, Valid G x ∧ value G (n + 1) D = vectorValue (value G n) D x := by
  rw [value_succ_eq_sSup_shiftValues G hG]
  exact exists_sSup_shiftValues_eq hG (continuous_value hG n) D

/-- The horizon-three radial value is attained on the compact three-coordinate box. -/
theorem exists_optimal_reduced_three (h : ℝ) :
    ∃ x : ReducedVector, Valid 1 x ∧
      radialValue 1 3 h = vectorValue (value 1 2) (h, -h) x := by
  simpa only [radialValue, Nat.reduceAdd] using
    (exists_optimal_reducedVector (G := 1) (by norm_num) 2 (h, -h))

/-- Compactness gives a global maximality certificate, not only attainment. -/
theorem exists_maximal_reducedVector {G : ℝ} (hG : 0 ≤ G)
    {v : ℝ × ℝ → ℝ} (hv : Continuous v) (D : ℝ × ℝ) :
    ∃ x : ReducedVector, Valid G x ∧
      sSup (shiftValues G v D) = vectorValue v D x ∧
      ∀ y : ReducedVector, Valid G y → vectorValue v D y ≤ vectorValue v D x := by
  obtain ⟨x, hx, hmax, hge⟩ :=
    (isCompact_validVectors hG).exists_sSup_image_eq_and_ge
      (validVectors_nonempty hG) (continuous_vectorValue hv D).continuousOn
  refine ⟨x, hx, ?_, ?_⟩
  · rwa [← shiftValues_eq_image_vectorValue G v D] at hmax
  · intro y hy
    exact hge y hy

/-- The explicit algebraic horizon-three objective in reduced coordinates.
Here `radialTwoFormula 1` is the exact horizon-two continuation value. -/
noncomputable def radialThreeFormula (h : ℝ) (x : ReducedVector) : ℝ :=
  min ((1 - x 0) * (x 1 + x 2) / 2 +
      radialTwoFormula 1 (h + (1 - x 0) * (x 1 - x 2) / 2))
    (-(x 0 * (x 1 + x 2) / 2) +
      radialTwoFormula 1 (h - x 0 * (x 1 - x 2) / 2))

/-- The reduced objective is exactly the minimum of the two horizon-two values. -/
theorem vectorValue_two_eq_radialThreeFormula (h : ℝ) (x : ReducedVector) :
    vectorValue (value 1 2) (h, -h) x = radialThreeFormula h x := by
  unfold vectorValue radialThreeFormula
  rw [value_two_eq (by norm_num : (0 : ℝ) < 1),
    value_two_eq (by norm_num : (0 : ℝ) < 1)]
  congr 2 <;> simp only [mid, halfDiff] <;> ring

/-- An extremal horizon-three offer in the explicit three-coordinate formula,
with the global inequality certifying its maximality. -/
theorem exists_maximal_radialThreeFormula (h : ℝ) :
    ∃ x : ReducedVector, Valid 1 x ∧
      radialValue 1 3 h = radialThreeFormula h x ∧
      ∀ y : ReducedVector, Valid 1 y → radialThreeFormula h y ≤ radialThreeFormula h x := by
  obtain ⟨x, hx, hmax, hge⟩ :=
    (isCompact_validVectors (G := 1) (by norm_num)).exists_sSup_image_eq_and_ge
      (validVectors_nonempty (by norm_num))
      (continuous_vectorValue (continuous_value (G := 1) (by norm_num) 2) (h, -h)).continuousOn
  have hvalue : value 1 (2 + 1) (h, -h) = vectorValue (value 1 2) (h, -h) x := by
    rw [value_succ_eq_sSup_shiftValues 1 (by norm_num) 2]
    rwa [← shiftValues_eq_image_vectorValue 1 (value 1 2) (h, -h)] at hmax
  have hradial : radialValue 1 3 h = vectorValue (value 1 2) (h, -h) x := by
    simpa only [radialValue, Nat.reduceAdd] using hvalue
  refine ⟨x, hx, hradial.trans (vectorValue_two_eq_radialThreeFormula h x), ?_⟩
  intro y hy
  have hle := hge y hy
  rwa [vectorValue_two_eq_radialThreeFormula h y,
    vectorValue_two_eq_radialThreeFormula h x] at hle

end ReducedVector

end SafeAgents.Ledger.TwoPersonReducedNormalForm
