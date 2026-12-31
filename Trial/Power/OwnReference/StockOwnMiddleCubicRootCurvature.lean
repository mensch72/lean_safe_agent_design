import Trial.Power.OwnReference.StockOwnMiddleCubicRootSecondOrder

/-!
# Curvature of ordered monic-cubic roots in the constant term

This file proves the strict chord inequalities for all three ordered roots.
The outer-root arguments use interlacing with the critical points.  For the
middle root, the sign changes at the inflection point `-A / 3`.  The explicit
chord inequalities are then packaged as strict convexity or concavity on any
convex parameter set on which ordered root branches are given.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootCurvature

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicVieta
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicLocalisation
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootRegimes
open SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootSecondOrder

/-- Three ordered real roots of `t ^ 3 + A * t ^ 2 + B * t + C`. -/
def IsOrderedRootTriple (A B C u v w : ℝ) : Prop :=
  monicCubicEval A B C u = 0 ∧
    monicCubicEval A B C v = 0 ∧
    monicCubicEval A B C w = 0 ∧ u < v ∧ v < w

/-- Critical-point interlacing for a packaged ordered root triple. -/
theorem IsOrderedRootTriple.criticalPoints_interlace {A B C u v w : ℝ}
    (h : IsOrderedRootTriple A B C u v w) :
    0 < A ^ 2 - 3 * B ∧
      u < monicCubicLowerCriticalPoint A B ∧
      monicCubicLowerCriticalPoint A B < v ∧
      v < monicCubicUpperCriticalPoint A B ∧
      monicCubicUpperCriticalPoint A B < w := by
  rcases h with ⟨hu, hv, hw, huv, hvw⟩
  exact monicCubic_criticalPoints_interlace_of_three_ordered_roots
    (by simpa [monicCubicEval] using hu)
    (by simpa [monicCubicEval] using hv)
    (by simpa [monicCubicEval] using hw) huv hvw

/-- At distinct constant terms, the same real number cannot be a root of both
cubics when all other coefficients agree. -/
theorem root_ne_of_constantTerm_ne {A B C₁ C₂ a b : ℝ}
    (hC : C₁ ≠ C₂)
    (ha : monicCubicEval A B C₁ a = 0)
    (hb : monicCubicEval A B C₂ b = 0) : a ≠ b := by
  intro hab
  subst b
  apply hC
  unfold monicCubicEval at ha hb
  linarith

/-- The chord bracket is strictly negative when both endpoints lie on the
nonpositive side of the inflection point and are distinct. -/
theorem chordBracket_neg_of_nonpos {A a b t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (ha : 3 * a + A ≤ 0) (hb : 3 * b + A ≤ 0) (hab : a ≠ b) :
    (2 - t) * a + (1 + t) * b + A < 0 := by
  have hleft : 0 < 2 - t := by linarith
  have hright : 0 < 1 + t := by linarith
  have hEq : 3 * ((2 - t) * a + (1 + t) * b + A) =
      (2 - t) * (3 * a + A) + (1 + t) * (3 * b + A) := by ring
  by_cases ha0 : 3 * a + A = 0
  · have hb0 : 3 * b + A ≠ 0 := by
      intro hb0
      apply hab
      linarith
    have hbneg : 3 * b + A < 0 := lt_of_le_of_ne hb hb0
    have hterm : (1 + t) * (3 * b + A) < 0 :=
      mul_neg_of_pos_of_neg hright hbneg
    have hterm' : (2 - t) * (3 * a + A) = 0 := by rw [ha0, mul_zero]
    linarith
  · have haneg : 3 * a + A < 0 := lt_of_le_of_ne ha ha0
    have hterm : (2 - t) * (3 * a + A) < 0 :=
      mul_neg_of_pos_of_neg hleft haneg
    have hterm' : (1 + t) * (3 * b + A) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hright.le hb
    linarith

/-- The chord bracket is strictly positive when both endpoints lie on the
nonnegative side of the inflection point and are distinct. -/
theorem chordBracket_pos_of_nonneg {A a b t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1)
    (ha : 0 ≤ 3 * a + A) (hb : 0 ≤ 3 * b + A) (hab : a ≠ b) :
    0 < (2 - t) * a + (1 + t) * b + A := by
  have hleft : 0 < 2 - t := by linarith
  have hright : 0 < 1 + t := by linarith
  have hEq : 3 * ((2 - t) * a + (1 + t) * b + A) =
      (2 - t) * (3 * a + A) + (1 + t) * (3 * b + A) := by ring
  by_cases ha0 : 3 * a + A = 0
  · have hb0 : 3 * b + A ≠ 0 := by
      intro hb0
      apply hab
      linarith
    have hbpos : 0 < 3 * b + A := lt_of_le_of_ne hb (Ne.symm hb0)
    have hterm : 0 < (1 + t) * (3 * b + A) :=
      mul_pos hright hbpos
    have hterm' : (2 - t) * (3 * a + A) = 0 := by rw [ha0, mul_zero]
    linarith
  · have hapos : 0 < 3 * a + A := lt_of_le_of_ne ha (Ne.symm ha0)
    have hterm : 0 < (2 - t) * (3 * a + A) :=
      mul_pos hleft hapos
    have hterm' : 0 ≤ (1 + t) * (3 * b + A) :=
      mul_nonneg hright.le hb
    linarith

/-- A negative chord bracket makes the interpolated cubic strictly positive. -/
theorem monicCubicEval_chord_pos_of_bracket_neg {A B C C₁ C₂ a b t : ℝ}
    (hC : C = (1 - t) * C₁ + t * C₂)
    (ha : monicCubicEval A B C₁ a = 0)
    (hb : monicCubicEval A B C₂ b = 0)
    (hab : a ≠ b) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hbracket : (2 - t) * a + (1 + t) * b + A < 0) :
    0 < monicCubicEval A B C ((1 - t) * a + t * b) := by
  rw [monicCubicEval_chord hC ha hb]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hK : 0 < t * (1 - t) * (b - a) ^ 2 :=
    mul_pos (mul_pos ht₀ (sub_pos.mpr ht₁)) (sq_pos_of_ne_zero hba)
  have hprod : t * (1 - t) * (b - a) ^ 2 *
      ((2 - t) * a + (1 + t) * b + A) < 0 :=
    mul_neg_of_pos_of_neg hK hbracket
  calc
    0 < -(t * (1 - t) * (b - a) ^ 2 *
      ((2 - t) * a + (1 + t) * b + A)) := neg_pos.mpr hprod
    _ = -t * (1 - t) * (b - a) ^ 2 *
      ((2 - t) * a + (1 + t) * b + A) := by ring

/-- A positive chord bracket makes the interpolated cubic strictly negative. -/
theorem monicCubicEval_chord_neg_of_bracket_pos {A B C C₁ C₂ a b t : ℝ}
    (hC : C = (1 - t) * C₁ + t * C₂)
    (ha : monicCubicEval A B C₁ a = 0)
    (hb : monicCubicEval A B C₂ b = 0)
    (hab : a ≠ b) (ht₀ : 0 < t) (ht₁ : t < 1)
    (hbracket : 0 < (2 - t) * a + (1 + t) * b + A) :
    monicCubicEval A B C ((1 - t) * a + t * b) < 0 := by
  rw [monicCubicEval_chord hC ha hb]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hK : 0 < t * (1 - t) * (b - a) ^ 2 :=
    mul_pos (mul_pos ht₀ (sub_pos.mpr ht₁)) (sq_pos_of_ne_zero hba)
  have hprod : 0 < t * (1 - t) * (b - a) ^ 2 *
      ((2 - t) * a + (1 + t) * b + A) :=
    mul_pos hK hbracket
  calc
    -t * (1 - t) * (b - a) ^ 2 * ((2 - t) * a + (1 + t) * b + A) =
        -(t * (1 - t) * (b - a) ^ 2 *
          ((2 - t) * a + (1 + t) * b + A)) := by ring
    _ < 0 := neg_lt_zero.mpr hprod

/-- A strict convex combination of two numbers below `c` is below `c`. -/
theorem chord_lt_of_lt_of_lt {a b c t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (ha : a < c) (hb : b < c) :
    (1 - t) * a + t * b < c := by
  have h₁ : (1 - t) * a < (1 - t) * c :=
    mul_lt_mul_of_pos_left ha (sub_pos.mpr ht₁)
  have h₂ : t * b < t * c := mul_lt_mul_of_pos_left hb ht₀
  have hsum : (1 - t) * c + t * c = c := by ring
  linarith

/-- A strict convex combination of two numbers above `c` is above `c`. -/
theorem lt_chord_of_lt_of_lt {a b c t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (ha : c < a) (hb : c < b) :
    c < (1 - t) * a + t * b := by
  have h₁ : (1 - t) * c < (1 - t) * a :=
    mul_lt_mul_of_pos_left ha (sub_pos.mpr ht₁)
  have h₂ : t * c < t * b := mul_lt_mul_of_pos_left hb ht₀
  have hsum : (1 - t) * c + t * c = c := by ring
  linarith

/-- **Strict convexity of the smallest root.**  Its value at a convex
combination of two constant terms is strictly below the same combination of
the two smallest roots. -/
theorem leastRoot_lt_chord {A B C C₁ C₂ u v w u₁ v₁ w₁ u₂ v₂ w₂ a b : ℝ}
    (h : IsOrderedRootTriple A B C u v w)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂)
    (hC : C = a * C₁ + b * C₂) (hCne : C₁ ≠ C₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    u < a * u₁ + b * u₂ := by
  have ha' : a = 1 - b := by linarith
  subst a
  have hb1 : b < 1 := by linarith
  have hi := h.criticalPoints_interlace
  have hi₁ := h₁.criticalPoints_interlace
  have hi₂ := h₂.criticalPoints_interlace
  have huwne : u₁ ≠ u₂ := root_ne_of_constantTerm_ne hCne h₁.1 h₂.1
  have hu₁neg : 3 * u₁ + A ≤ 0 := by
    have hcrit := three_mul_monicCubicLowerCriticalPoint_add A B
    have hs := Real.sqrt_pos.mpr hi₁.1
    linarith [hi₁.2.1]
  have hu₂neg : 3 * u₂ + A ≤ 0 := by
    have hcrit := three_mul_monicCubicLowerCriticalPoint_add A B
    have hs := Real.sqrt_pos.mpr hi₂.1
    linarith [hi₂.2.1]
  have hbracket : (2 - b) * u₁ + (1 + b) * u₂ + A < 0 :=
    chordBracket_neg_of_nonpos hb hb1 hu₁neg hu₂neg huwne
  have hpos : 0 < monicCubicEval A B C ((1 - b) * u₁ + b * u₂) :=
    monicCubicEval_chord_pos_of_bracket_neg hC h₁.1 h₂.1 huwne hb hb1 hbracket
  have hx_l : (1 - b) * u₁ + b * u₂ < monicCubicLowerCriticalPoint A B :=
    chord_lt_of_lt_of_lt hb hb1 hi₁.2.1 hi₂.2.1
  rcases h with ⟨hu, hv, hw, huv, hvw⟩
  exact leastRoot_lt_of_eval_pos hu hv hw huv hvw (hx_l.trans hi.2.2.1) hpos

/-- **Strict concavity of the largest root.**  Its value at a convex
combination of two constant terms is strictly above the same combination of
the two largest roots. -/
theorem chord_lt_greatestRoot {A B C C₁ C₂ u v w u₁ v₁ w₁ u₂ v₂ w₂ a b : ℝ}
    (h : IsOrderedRootTriple A B C u v w)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂)
    (hC : C = a * C₁ + b * C₂) (hCne : C₁ ≠ C₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * w₁ + b * w₂ < w := by
  have ha' : a = 1 - b := by linarith
  subst a
  have hb1 : b < 1 := by linarith
  have hi := h.criticalPoints_interlace
  have hi₁ := h₁.criticalPoints_interlace
  have hi₂ := h₂.criticalPoints_interlace
  have hwne : w₁ ≠ w₂ := root_ne_of_constantTerm_ne hCne h₁.2.2.1 h₂.2.2.1
  have hw₁pos : 0 ≤ 3 * w₁ + A := by
    have hcrit := three_mul_monicCubicUpperCriticalPoint_add A B
    have hs := Real.sqrt_pos.mpr hi₁.1
    linarith [hi₁.2.2.2.2]
  have hw₂pos : 0 ≤ 3 * w₂ + A := by
    have hcrit := three_mul_monicCubicUpperCriticalPoint_add A B
    have hs := Real.sqrt_pos.mpr hi₂.1
    linarith [hi₂.2.2.2.2]
  have hbracket : 0 < (2 - b) * w₁ + (1 + b) * w₂ + A :=
    chordBracket_pos_of_nonneg hb hb1 hw₁pos hw₂pos hwne
  have hneg : monicCubicEval A B C ((1 - b) * w₁ + b * w₂) < 0 :=
    monicCubicEval_chord_neg_of_bracket_pos hC h₁.2.2.1 h₂.2.2.1 hwne hb hb1 hbracket
  have hrx : monicCubicUpperCriticalPoint A B < (1 - b) * w₁ + b * w₂ :=
    lt_chord_of_lt_of_lt hb hb1 hi₁.2.2.2.2 hi₂.2.2.2.2
  rcases h with ⟨hu, hv, hw, huv, hvw⟩
  exact greatestRoot_gt_of_eval_neg hu hv hw huv hvw (hi.2.2.2.1.trans hrx) hneg

/-- **Concavity of the middle root below the inflection point.** -/
theorem chord_lt_middleRoot_of_le {A B C C₁ C₂ u v w u₁ v₁ w₁ u₂ v₂ w₂ a b : ℝ}
    (h : IsOrderedRootTriple A B C u v w)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂)
    (hC : C = a * C₁ + b * C₂) (hCne : C₁ ≠ C₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hv₁ : v₁ ≤ -A / 3) (hv₂ : v₂ ≤ -A / 3) :
    a * v₁ + b * v₂ < v := by
  have ha' : a = 1 - b := by linarith
  subst a
  have hb1 : b < 1 := by linarith
  have hi := h.criticalPoints_interlace
  have hi₁ := h₁.criticalPoints_interlace
  have hi₂ := h₂.criticalPoints_interlace
  have hvne : v₁ ≠ v₂ := root_ne_of_constantTerm_ne hCne h₁.2.1 h₂.2.1
  have hbracket : (2 - b) * v₁ + (1 + b) * v₂ + A < 0 :=
    chordBracket_neg_of_nonpos hb hb1 (by linarith) (by linarith) hvne
  have hpos : 0 < monicCubicEval A B C ((1 - b) * v₁ + b * v₂) :=
    monicCubicEval_chord_pos_of_bracket_neg hC h₁.2.1 h₂.2.1 hvne hb hb1 hbracket
  have hlx : monicCubicLowerCriticalPoint A B < (1 - b) * v₁ + b * v₂ :=
    lt_chord_of_lt_of_lt hb hb1 hi₁.2.2.1 hi₂.2.2.1
  have hxr : (1 - b) * v₁ + b * v₂ < monicCubicUpperCriticalPoint A B :=
    chord_lt_of_lt_of_lt hb hb1 hi₁.2.2.2.1 hi₂.2.2.2.1
  rcases h with ⟨hu, hv, hw, huv, hvw⟩
  exact middleRoot_gt_of_eval_pos hu hv hw huv hvw
    (hi.2.1.trans hlx) (hxr.trans hi.2.2.2.2) hpos

/-- **Convexity of the middle root above the inflection point.** -/
theorem middleRoot_lt_chord_of_ge {A B C C₁ C₂ u v w u₁ v₁ w₁ u₂ v₂ w₂ a b : ℝ}
    (h : IsOrderedRootTriple A B C u v w)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂)
    (hC : C = a * C₁ + b * C₂) (hCne : C₁ ≠ C₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hv₁ : -A / 3 ≤ v₁) (hv₂ : -A / 3 ≤ v₂) :
    v < a * v₁ + b * v₂ := by
  have ha' : a = 1 - b := by linarith
  subst a
  have hb1 : b < 1 := by linarith
  have hi := h.criticalPoints_interlace
  have hi₁ := h₁.criticalPoints_interlace
  have hi₂ := h₂.criticalPoints_interlace
  have hvne : v₁ ≠ v₂ := root_ne_of_constantTerm_ne hCne h₁.2.1 h₂.2.1
  have hbracket : 0 < (2 - b) * v₁ + (1 + b) * v₂ + A :=
    chordBracket_pos_of_nonneg hb hb1 (by linarith) (by linarith) hvne
  have hneg : monicCubicEval A B C ((1 - b) * v₁ + b * v₂) < 0 :=
    monicCubicEval_chord_neg_of_bracket_pos hC h₁.2.1 h₂.2.1 hvne hb hb1 hbracket
  have hlx : monicCubicLowerCriticalPoint A B < (1 - b) * v₁ + b * v₂ :=
    lt_chord_of_lt_of_lt hb hb1 hi₁.2.2.1 hi₂.2.2.1
  have hxr : (1 - b) * v₁ + b * v₂ < monicCubicUpperCriticalPoint A B :=
    chord_lt_of_lt_of_lt hb hb1 hi₁.2.2.2.1 hi₂.2.2.2.1
  rcases h with ⟨hu, hv, hw, huv, hvw⟩
  exact middleRoot_lt_of_eval_neg hu hv hw huv hvw
    (hi.2.1.trans hlx) (hxr.trans hi.2.2.2.2) hneg

/-- The smallest-root branch is strictly convex on every convex parameter set
on which a full ordered root triple is specified. -/
theorem strictConvexOn_leastRoot {A B : ℝ} {s : Set ℝ} {u v w : ℝ → ℝ}
    (hs : Convex ℝ s)
    (hroots : ∀ C ∈ s, IsOrderedRootTriple A B C (u C) (v C) (w C)) :
    StrictConvexOn ℝ s u := by
  refine ⟨hs, ?_⟩
  intro C₁ hC₁ C₂ hC₂ hne a b ha hb hab
  simp only [smul_eq_mul]
  have hmem : a * C₁ + b * C₂ ∈ s := by
    simpa only [smul_eq_mul] using hs hC₁ hC₂ ha.le hb.le hab
  exact leastRoot_lt_chord (hroots _ hmem) (hroots _ hC₁) (hroots _ hC₂)
    rfl hne ha hb hab

/-- The largest-root branch is strictly concave on every convex parameter set
on which a full ordered root triple is specified. -/
theorem strictConcaveOn_greatestRoot {A B : ℝ} {s : Set ℝ} {u v w : ℝ → ℝ}
    (hs : Convex ℝ s)
    (hroots : ∀ C ∈ s, IsOrderedRootTriple A B C (u C) (v C) (w C)) :
    StrictConcaveOn ℝ s w := by
  refine ⟨hs, ?_⟩
  intro C₁ hC₁ C₂ hC₂ hne a b ha hb hab
  simp only [smul_eq_mul]
  have hmem : a * C₁ + b * C₂ ∈ s := by
    simpa only [smul_eq_mul] using hs hC₁ hC₂ ha.le hb.le hab
  exact chord_lt_greatestRoot (hroots _ hmem) (hroots _ hC₁) (hroots _ hC₂)
    rfl hne ha hb hab

/-- The middle-root branch is strictly concave on a convex parameter set where
all its values lie below the inflection point. -/
theorem strictConcaveOn_middleRoot_of_le {A B : ℝ} {s : Set ℝ} {u v w : ℝ → ℝ}
    (hs : Convex ℝ s)
    (hroots : ∀ C ∈ s, IsOrderedRootTriple A B C (u C) (v C) (w C))
    (hcurv : ∀ C ∈ s, v C ≤ -A / 3) :
    StrictConcaveOn ℝ s v := by
  refine ⟨hs, ?_⟩
  intro C₁ hC₁ C₂ hC₂ hne a b ha hb hab
  simp only [smul_eq_mul]
  have hmem : a * C₁ + b * C₂ ∈ s := by
    simpa only [smul_eq_mul] using hs hC₁ hC₂ ha.le hb.le hab
  exact chord_lt_middleRoot_of_le (hroots _ hmem) (hroots _ hC₁) (hroots _ hC₂)
    rfl hne ha hb hab (hcurv _ hC₁) (hcurv _ hC₂)

/-- The middle-root branch is strictly convex on a convex parameter set where
all its values lie above the inflection point. -/
theorem strictConvexOn_middleRoot_of_ge {A B : ℝ} {s : Set ℝ} {u v w : ℝ → ℝ}
    (hs : Convex ℝ s)
    (hroots : ∀ C ∈ s, IsOrderedRootTriple A B C (u C) (v C) (w C))
    (hcurv : ∀ C ∈ s, -A / 3 ≤ v C) :
    StrictConvexOn ℝ s v := by
  refine ⟨hs, ?_⟩
  intro C₁ hC₁ C₂ hC₂ hne a b ha hb hab
  simp only [smul_eq_mul]
  have hmem : a * C₁ + b * C₂ ∈ s := by
    simpa only [smul_eq_mul] using hs hC₁ hC₂ ha.le hb.le hab
  exact middleRoot_lt_chord_of_ge (hroots _ hmem) (hroots _ hC₁) (hroots _ hC₂)
    rfl hne ha hb hab (hcurv _ hC₁) (hcurv _ hC₂)

/-- Midpoint second-difference form of strict convexity of the smallest root. -/
theorem leastRoot_midpoint_second_order_lt
    {A B C₁ C₂ u v w u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (h : IsOrderedRootTriple A B ((C₁ + C₂) / 2) u v w)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂) (hCne : C₁ ≠ C₂) :
    u < (u₁ + u₂) / 2 := by
  have h' := leastRoot_lt_chord h h₁ h₂
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by ring) hCne
    (by norm_num) (by norm_num) (by norm_num)
  convert h' using 1; ring

/-- Midpoint second-difference form of strict concavity of the largest root. -/
theorem greatestRoot_midpoint_second_order_lt
    {A B C₁ C₂ u v w u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (h : IsOrderedRootTriple A B ((C₁ + C₂) / 2) u v w)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂) (hCne : C₁ ≠ C₂) :
    (w₁ + w₂) / 2 < w := by
  have h' := chord_lt_greatestRoot h h₁ h₂
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by ring) hCne
    (by norm_num) (by norm_num) (by norm_num)
  convert h' using 1; ring

/-- Midpoint second-difference form of middle-root concavity below the
inflection point. -/
theorem middleRoot_midpoint_second_order_lt_of_le
    {A B C₁ C₂ u v w u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (h : IsOrderedRootTriple A B ((C₁ + C₂) / 2) u v w)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂) (hCne : C₁ ≠ C₂)
    (hv₁ : v₁ ≤ -A / 3) (hv₂ : v₂ ≤ -A / 3) :
    (v₁ + v₂) / 2 < v := by
  have h' := chord_lt_middleRoot_of_le h h₁ h₂
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by ring) hCne
    (by norm_num) (by norm_num) (by norm_num) hv₁ hv₂
  convert h' using 1; ring

/-- Midpoint second-difference form of middle-root convexity above the
inflection point. -/
theorem middleRoot_midpoint_second_order_lt_of_ge
    {A B C₁ C₂ u v w u₁ v₁ w₁ u₂ v₂ w₂ : ℝ}
    (h : IsOrderedRootTriple A B ((C₁ + C₂) / 2) u v w)
    (h₁ : IsOrderedRootTriple A B C₁ u₁ v₁ w₁)
    (h₂ : IsOrderedRootTriple A B C₂ u₂ v₂ w₂) (hCne : C₁ ≠ C₂)
    (hv₁ : -A / 3 ≤ v₁) (hv₂ : -A / 3 ≤ v₂) :
    v < (v₁ + v₂) / 2 := by
  have h' := middleRoot_lt_chord_of_ge h h₁ h₂
    (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (by ring) hCne
    (by norm_num) (by norm_num) (by norm_num) hv₁ hv₂
  convert h' using 1; ring

end SafeAgents.StockChain.OwnFixedPoint.MiddleCubicRootCurvature
