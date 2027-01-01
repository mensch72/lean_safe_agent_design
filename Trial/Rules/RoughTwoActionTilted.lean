import Trial.Rules.RoughEven
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace SafeAgents.Rough

open scoped Real
open Set

/-- The two coefficients in the derivative of the logarithm of a two-point tilted mean.
The second coefficient is written using the complementary weights. -/
lemma abs_pair_coeff_le_of_ordered {s d n : ℝ} (hs : 1 ≤ s)
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hn : 1 / 2 ≤ n) (hdn : n ≤ d) :
    |s * d - (s - 1) * n| + |s * (1 - d) - (s - 1) * (1 - n)| ≤ s := by
  have hs0 : 0 ≤ s - 1 := sub_nonneg.2 hs
  have hc0 : 0 ≤ s * d - (s - 1) * n := by
    have h : s * d - (s - 1) * n = d + (s - 1) * (d - n) := by ring
    rw [h]
    exact add_nonneg hd0 (mul_nonneg hs0 (sub_nonneg.2 hdn))
  have hc1 : s * d - (s - 1) * n ≤ (s + 1) / 2 := by
    have h1 : s * d ≤ s * 1 := mul_le_mul_of_nonneg_left hd1 (zero_le_one.trans hs)
    have h2 : (s - 1) * (1 / 2) ≤ (s - 1) * n :=
      mul_le_mul_of_nonneg_left hn hs0
    linarith
  have hsum : (s * d - (s - 1) * n) + (s * (1 - d) - (s - 1) * (1 - n)) = 1 := by
    ring
  by_cases hsecond : 0 ≤ s * (1 - d) - (s - 1) * (1 - n)
  · rw [abs_of_nonneg hc0, abs_of_nonneg hsecond]
    linarith
  · rw [abs_of_nonneg hc0, abs_of_neg (lt_of_not_ge hsecond)]
    linarith

/-- The order of the two numerator and denominator weights when the first point is smaller. -/
lemma pair_weights_ordered {A B C D : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hD : 0 < D) (hBA : B ≤ A)
    (hcross : A * D ≤ C * B) :
    0 ≤ C / (C + D) ∧ C / (C + D) ≤ 1 ∧
      1 / 2 ≤ A / (A + B) ∧ A / (A + B) ≤ C / (C + D) := by
  have hAB : 0 < A + B := add_pos hA hB
  have hCD : 0 < C + D := add_pos hC hD
  refine ⟨div_nonneg hC.le hCD.le, (div_le_one hCD).2 (by linarith), ?_, ?_⟩
  · apply (le_div_iff₀ hAB).2
    linarith
  · apply (div_le_div_iff₀ hAB hCD).2
    nlinarith

lemma pair_weights_rpow_ordered {s x y : ℝ} (hs : 1 ≤ s) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ y) :
    0 ≤ x ^ (-s) / (x ^ (-s) + y ^ (-s)) ∧
      x ^ (-s) / (x ^ (-s) + y ^ (-s)) ≤ 1 ∧
      1 / 2 ≤ x ^ (1 - s) / (x ^ (1 - s) + y ^ (1 - s)) ∧
      x ^ (1 - s) / (x ^ (1 - s) + y ^ (1 - s)) ≤
        x ^ (-s) / (x ^ (-s) + y ^ (-s)) := by
  have hA : 0 < x ^ (1 - s) := Real.rpow_pos_of_pos hx _
  have hB : 0 < y ^ (1 - s) := Real.rpow_pos_of_pos hy _
  have hC : 0 < x ^ (-s) := Real.rpow_pos_of_pos hx _
  have hD : 0 < y ^ (-s) := Real.rpow_pos_of_pos hy _
  have hBA : y ^ (1 - s) ≤ x ^ (1 - s) :=
    Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)
  have hxx : x ^ (1 - s) = x * x ^ (-s) := by
    rw [show 1 - s = 1 + (-s) by ring, Real.rpow_add hx, Real.rpow_one]
  have hyy : y ^ (1 - s) = y * y ^ (-s) := by
    rw [show 1 - s = 1 + (-s) by ring, Real.rpow_add hy, Real.rpow_one]
  have hcross : x ^ (1 - s) * y ^ (-s) ≤ x ^ (-s) * y ^ (1 - s) := by
    rw [hxx, hyy]
    have hp : 0 ≤ x ^ (-s) * y ^ (-s) :=
      (mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)).le
    calc
      (x * x ^ (-s)) * y ^ (-s) = (x ^ (-s) * y ^ (-s)) * x := by ring
      _ ≤ (x ^ (-s) * y ^ (-s)) * y := mul_le_mul_of_nonneg_left hxy hp
      _ = x ^ (-s) * (y * y ^ (-s)) := by ring
  exact pair_weights_ordered hA hB hC hD hBA hcross

/-- The denominator weight of the first of two points. -/
noncomputable def twoDenWeight (s x y : ℝ) : ℝ := x ^ (-s) / (x ^ (-s) + y ^ (-s))

/-- The numerator weight of the first of two points. -/
noncomputable def twoNumWeight (s x y : ℝ) : ℝ :=
  x ^ (1 - s) / (x ^ (1 - s) + y ^ (1 - s))

/-- The coefficient of the first point in the logarithmic derivative. -/
noncomputable def twoCoeff (s x y : ℝ) : ℝ :=
  s * twoDenWeight s x y - (s - 1) * twoNumWeight s x y

lemma twoDenWeight_swap {s x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    twoDenWeight s y x = 1 - twoDenWeight s x y := by
  unfold twoDenWeight
  have h₁ : x ^ (-s) + y ^ (-s) ≠ 0 := by positivity
  have h₂ : y ^ (-s) + x ^ (-s) ≠ 0 := by positivity
  field_simp
  ring

lemma twoNumWeight_swap {s x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    twoNumWeight s y x = 1 - twoNumWeight s x y := by
  unfold twoNumWeight
  have h₁ : x ^ (1 - s) + y ^ (1 - s) ≠ 0 := by positivity
  have h₂ : y ^ (1 - s) + x ^ (1 - s) ≠ 0 := by positivity
  field_simp
  ring

lemma twoCoeff_bound_ordered {s x y : ℝ} (hs : 1 ≤ s) (hx : 0 < x) (hy : 0 < y)
    (hxy : x ≤ y) : |twoCoeff s x y| + |twoCoeff s y x| ≤ s := by
  have h := pair_weights_rpow_ordered hs hx hy hxy
  unfold twoCoeff
  rw [twoDenWeight_swap hx hy, twoNumWeight_swap hx hy]
  exact abs_pair_coeff_le_of_ordered hs h.1 h.2.1 h.2.2.1 h.2.2.2

lemma twoCoeff_bound {s x y : ℝ} (hs : 1 ≤ s) (hx : 0 < x) (hy : 0 < y) :
    |twoCoeff s x y| + |twoCoeff s y x| ≤ s := by
  rcases le_total x y with hxy | hyx
  · exact twoCoeff_bound_ordered hs hx hy hxy
  · rw [add_comm]
    exact twoCoeff_bound_ordered hs hy hx hyx

/-- The tilted mean of two positive numbers. -/
noncomputable def pairTilted (s x y : ℝ) : ℝ :=
  (x ^ (1 - s) + y ^ (1 - s)) / (x ^ (-s) + y ^ (-s))

/-- The logarithm of a two-point tilted mean, with the points written as exponentials. -/
noncomputable def pairLogTilted (s x y : ℝ) : ℝ :=
  Real.log (Real.exp ((1 - s) * x) + Real.exp ((1 - s) * y)) -
    Real.log (Real.exp (-s * x) + Real.exp (-s * y))

lemma pairLogTilted_log {s x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    pairLogTilted s (Real.log x) (Real.log y) = Real.log (pairTilted s x y) := by
  rw [pairLogTilted, pairTilted, Real.rpow_def_of_pos hx (1 - s),
    Real.rpow_def_of_pos hy (1 - s), Real.rpow_def_of_pos hx (-s),
    Real.rpow_def_of_pos hy (-s), Real.log_div (by positivity) (by positivity)]
  congr 2 <;> ring_nf

/-- The logarithmic tilted mean along an affine path in the two log-coordinates. -/
noncomputable def pairLogPath (s x y u v l : ℝ) : ℝ :=
  pairLogTilted s (x + l * u) (y + l * v)

/-- The quotient form of the derivative of `pairLogPath`. -/
noncomputable def pairLogPathDerivRaw (s x y u v l : ℝ) : ℝ :=
  let X := x + l * u
  let Y := y + l * v
  (Real.exp ((1 - s) * X) * ((1 - s) * u) + Real.exp ((1 - s) * Y) * ((1 - s) * v)) /
      (Real.exp ((1 - s) * X) + Real.exp ((1 - s) * Y)) -
    (Real.exp (-s * X) * (-s * u) + Real.exp (-s * Y) * (-s * v)) /
      (Real.exp (-s * X) + Real.exp (-s * Y))

/-- The derivative of `pairLogPath`, written with the two logarithmic coefficients. -/
noncomputable def pairLogPathDeriv (s x y u v l : ℝ) : ℝ :=
  u * twoCoeff s (Real.exp (x + l * u)) (Real.exp (y + l * v)) +
    v * twoCoeff s (Real.exp (y + l * v)) (Real.exp (x + l * u))

lemma hasDerivAt_pairLogPath_raw (s x y u v l : ℝ) :
    HasDerivAt (pairLogPath s x y u v) (pairLogPathDerivRaw s x y u v l) l := by
  have hX : HasDerivAt (fun l : ℝ => x + l * u) u l := by
    simpa using ((hasDerivAt_id l).mul_const u).const_add x
  have hY : HasDerivAt (fun l : ℝ => y + l * v) v l := by
    simpa using ((hasDerivAt_id l).mul_const v).const_add y
  have hN := ((hX.const_mul (1 - s)).exp.add (hY.const_mul (1 - s)).exp).log (by
    simp only [Pi.add_apply]
    positivity)
  have hD := ((hX.const_mul (-s)).exp.add (hY.const_mul (-s)).exp).log (by
    simp only [Pi.add_apply]
    positivity)
  unfold pairLogPath pairLogPathDerivRaw pairLogTilted
  dsimp only
  convert hN.sub hD using 1 <;> ring

end SafeAgents.Rough
