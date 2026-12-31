import Trial.Power.OwnReference.ParPenaltyBranchFineStructure

/-!
# Inflection structure of the explicit `Par` reference branches

The merged fine-structure file proves strict convexity and concavity of the
raw logistic sigmoid.  This file transports those results through the positive
affine changes of variable and value occurring in the five explicit reference
branches.  The unpenalised and middle branches have their inflection at zero;
the two penalised branches have theirs at `-1`.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open Set Filter Topology
open SafeAgents.Constrained

private theorem strictConvexOn_affine_sigmoid
    {s t : Set ℝ} (hs : StrictConvexOn ℝ s Real.sigmoid)
    (ht : Convex ℝ t) (c d A B : ℝ) (hd : 0 < d) (hB : 0 < B)
    (hst : ∀ x ∈ t, c + d * x ∈ s) :
    StrictConvexOn ℝ t (fun x => A + B * Real.sigmoid (c + d * x)) := by
  refine ⟨ht, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx' : c + d * x ∈ s := hst x hx
  have hy' : c + d * y ∈ s := hst y hy
  have hxy' : c + d * x ≠ c + d * y := by
    intro heq
    apply hxy
    exact mul_left_cancel₀ hd.ne' (add_left_cancel heq)
  have hcomb : c + d * (a * x + b * y) =
      a * (c + d * x) + b * (c + d * y) := by
    linear_combination -c * hab
  have h := hs.2 hx' hy' hxy' ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [hcomb]
  calc
    A + B * Real.sigmoid (a * (c + d * x) + b * (c + d * y))
        < A + B * (a * Real.sigmoid (c + d * x) +
          b * Real.sigmoid (c + d * y)) := by
      linarith [mul_lt_mul_of_pos_left h hB]
    _ = a * (A + B * Real.sigmoid (c + d * x)) +
          b * (A + B * Real.sigmoid (c + d * y)) := by
      linear_combination -A * hab

private theorem strictConcaveOn_affine_sigmoid
    {s t : Set ℝ} (hs : StrictConcaveOn ℝ s Real.sigmoid)
    (ht : Convex ℝ t) (c d A B : ℝ) (hd : 0 < d) (hB : 0 < B)
    (hst : ∀ x ∈ t, c + d * x ∈ s) :
    StrictConcaveOn ℝ t (fun x => A + B * Real.sigmoid (c + d * x)) := by
  refine ⟨ht, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hx' : c + d * x ∈ s := hst x hx
  have hy' : c + d * y ∈ s := hst y hy
  have hxy' : c + d * x ≠ c + d * y := by
    intro heq
    apply hxy
    exact mul_left_cancel₀ hd.ne' (add_left_cancel heq)
  have hcomb : c + d * (a * x + b * y) =
      a * (c + d * x) + b * (c + d * y) := by
    linear_combination -c * hab
  have h := hs.2 hx' hy' hxy' ha hb hab
  simp only [smul_eq_mul] at h ⊢
  rw [hcomb]
  calc
    a * (A + B * Real.sigmoid (c + d * x)) +
          b * (A + B * Real.sigmoid (c + d * y))
        = A + B * (a * Real.sigmoid (c + d * x) +
          b * Real.sigmoid (c + d * y)) := by
      linear_combination A * hab
    _ < A + B * Real.sigmoid (a * (c + d * x) + b * (c + d * y)) := by
      linarith [mul_lt_mul_of_pos_left h hB]

/-- The high reference is strictly convex on the negative strength half-line. -/
theorem strictConvexOn_highRef_Iic_zero :
    StrictConvexOn ℝ (Iic (0 : ℝ)) highRef := by
  change StrictConvexOn ℝ (Iic (0 : ℝ))
    (fun x : ℝ => 1 + Real.sigmoid x / 2)
  simpa [div_eq_mul_inv, mul_comm] using
    (strictConvexOn_affine_sigmoid
      (s := Iic (0 : ℝ)) (t := Iic (0 : ℝ))
      strictConvexOn_sigmoid_Iic_zero (convex_Iic 0)
      0 1 1 (1 / 2) (by norm_num) (by norm_num) (by
        intro x hx
        simpa using hx))

/-- The high reference is strictly concave on the positive strength half-line. -/
theorem strictConcaveOn_highRef_Ici_zero :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) highRef := by
  change StrictConcaveOn ℝ (Ici (0 : ℝ))
    (fun x : ℝ => 1 + Real.sigmoid x / 2)
  simpa [div_eq_mul_inv, mul_comm] using
    (strictConcaveOn_affine_sigmoid
      (s := Ici (0 : ℝ)) (t := Ici (0 : ℝ))
      strictConcaveOn_sigmoid_Ici_zero (convex_Ici 0)
      0 1 1 (1 / 2) (by norm_num) (by norm_num) (by
        intro x hx
        simpa using hx))

/-- The low reference is strictly convex on the negative strength half-line. -/
theorem strictConvexOn_lowRef_Iic_zero :
    StrictConvexOn ℝ (Iic (0 : ℝ)) lowRef := by
  change StrictConvexOn ℝ (Iic (0 : ℝ))
    (fun x : ℝ => -1 + Real.sigmoid x / 2)
  simpa [div_eq_mul_inv, mul_comm] using
    (strictConvexOn_affine_sigmoid
      (s := Iic (0 : ℝ)) (t := Iic (0 : ℝ))
      strictConvexOn_sigmoid_Iic_zero (convex_Iic 0)
      0 1 (-1) (1 / 2) (by norm_num) (by norm_num) (by
        intro x hx
        simpa using hx))

/-- The low reference is strictly concave on the positive strength half-line. -/
theorem strictConcaveOn_lowRef_Ici_zero :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) lowRef := by
  change StrictConcaveOn ℝ (Ici (0 : ℝ))
    (fun x : ℝ => -1 + Real.sigmoid x / 2)
  simpa [div_eq_mul_inv, mul_comm] using
    (strictConcaveOn_affine_sigmoid
      (s := Ici (0 : ℝ)) (t := Ici (0 : ℝ))
      strictConcaveOn_sigmoid_Ici_zero (convex_Ici 0)
      0 1 (-1) (1 / 2) (by norm_num) (by norm_num) (by
        intro x hx
        simpa using hx))

/-- The middle reference is strictly convex on the negative parameter half-line. -/
theorem strictConvexOn_midRef_Iic_zero :
    StrictConvexOn ℝ (Iic (0 : ℝ)) midRef := by
  change StrictConvexOn ℝ (Iic (0 : ℝ))
    (fun x : ℝ => Real.sigmoid (2 * x) / 2)
  simpa [div_eq_mul_inv, mul_comm] using
    (strictConvexOn_affine_sigmoid
      (s := Iic (0 : ℝ)) (t := Iic (0 : ℝ))
      strictConvexOn_sigmoid_Iic_zero (convex_Iic 0)
      0 2 0 (1 / 2) (by norm_num) (by norm_num) (by
        intro x hx
        simp only [mem_Iic, zero_add] at hx ⊢
        nlinarith))

/-- The middle reference is strictly concave on the positive parameter half-line. -/
theorem strictConcaveOn_midRef_Ici_zero :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) midRef := by
  change StrictConcaveOn ℝ (Ici (0 : ℝ))
    (fun x : ℝ => Real.sigmoid (2 * x) / 2)
  simpa [div_eq_mul_inv, mul_comm] using
    (strictConcaveOn_affine_sigmoid
      (s := Ici (0 : ℝ)) (t := Ici (0 : ℝ))
      strictConcaveOn_sigmoid_Ici_zero (convex_Ici 0)
      0 2 0 (1 / 2) (by norm_num) (by norm_num) (by
        intro x hx
        simp only [mem_Ici, zero_add] at hx ⊢
        nlinarith))

/-- The penalised high reference is strictly convex below its inflection at `-1`. -/
theorem strictConvexOn_penaltyHighRef_Iic_neg_one :
    StrictConvexOn ℝ (Iic (-1 : ℝ)) penaltyHighRef := by
  change StrictConvexOn ℝ (Iic (-1 : ℝ))
    (fun x : ℝ => 1 + Real.sigmoid (x + 1) / 2)
  simpa [div_eq_mul_inv, mul_comm, add_comm] using
    (strictConvexOn_affine_sigmoid
      (s := Iic (0 : ℝ)) (t := Iic (-1 : ℝ))
      strictConvexOn_sigmoid_Iic_zero (convex_Iic (-1))
      1 1 1 (1 / 2) (by norm_num) (by norm_num) (by
        intro x hx
        simp only [mem_Iic, one_mul] at hx ⊢
        linarith))

/-- The penalised high reference is strictly concave above its inflection at `-1`. -/
theorem strictConcaveOn_penaltyHighRef_Ici_neg_one :
    StrictConcaveOn ℝ (Ici (-1 : ℝ)) penaltyHighRef := by
  change StrictConcaveOn ℝ (Ici (-1 : ℝ))
    (fun x : ℝ => 1 + Real.sigmoid (x + 1) / 2)
  simpa [div_eq_mul_inv, mul_comm, add_comm] using
    (strictConcaveOn_affine_sigmoid
      (s := Ici (0 : ℝ)) (t := Ici (-1 : ℝ))
      strictConcaveOn_sigmoid_Ici_zero (convex_Ici (-1))
      1 1 1 (1 / 2) (by norm_num) (by norm_num) (by
        intro x hx
        simp only [mem_Ici, one_mul] at hx ⊢
        linarith))

/-- The penalised low reference is strictly convex below its inflection at `-1`. -/
theorem strictConvexOn_penaltyLowRef_Iic_neg_one :
    StrictConvexOn ℝ (Iic (-1 : ℝ)) penaltyLowRef := by
  change StrictConvexOn ℝ (Iic (-1 : ℝ))
    (fun x : ℝ => -1 + Real.sigmoid (1 + x) / 2)
  simpa [div_eq_mul_inv, mul_comm] using
    (strictConvexOn_affine_sigmoid
      (s := Iic (0 : ℝ)) (t := Iic (-1 : ℝ))
      strictConvexOn_sigmoid_Iic_zero (convex_Iic (-1))
      1 1 (-1) (1 / 2) (by norm_num) (by norm_num) (by
        intro x hx
        simp only [mem_Iic, one_mul] at hx ⊢
        linarith))

/-- The penalised low reference is strictly concave above its inflection at `-1`. -/
theorem strictConcaveOn_penaltyLowRef_Ici_neg_one :
    StrictConcaveOn ℝ (Ici (-1 : ℝ)) penaltyLowRef := by
  change StrictConcaveOn ℝ (Ici (-1 : ℝ))
    (fun x : ℝ => -1 + Real.sigmoid (1 + x) / 2)
  simpa [div_eq_mul_inv, mul_comm] using
    (strictConcaveOn_affine_sigmoid
      (s := Ici (0 : ℝ)) (t := Ici (-1 : ℝ))
      strictConcaveOn_sigmoid_Ici_zero (convex_Ici (-1))
      1 1 (-1) (1 / 2) (by norm_num) (by norm_num) (by
        intro x hx
        simp only [mem_Ici, one_mul] at hx ⊢
        linarith))

end SafeAgents.Constrained.ParOwnBranch
