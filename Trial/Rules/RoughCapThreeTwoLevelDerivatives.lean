import Trial.Rules.RoughCapThreeTwoLevelExact
import Trial.Rules.RoughCapThreeTwoLevelBest
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Complete two-level calculus classification

We classify the two-level coefficient sum `F(r)` on `(1,r,r)` in the proved
sign regimes `r ≥ 2` (exponent three) and `r ≥ 3` (exponent two).
-/

namespace SafeAgents.Rough.Cap3.TwoLevelClass

open scoped Real Topology
open Set Filter
open SafeAgents.Rough
open SafeAgents.Rough.Cap3.TwoLevelOptM9

/-- The exponent-three two-level rational function. -/
noncomputable def fThree (r : ℝ) : ℝ :=
  (r ^ 5 + 10 * r ^ 3 - 10 * r ^ 2 - 4) / ((r ^ 2 + 2) * (r ^ 3 + 2))

/-- The exponent-two two-level rational function. -/
noncomputable def fTwo (r : ℝ) : ℝ :=
  (r ^ 3 + 6 * r ^ 2 - 6 * r - 4) / ((r ^ 2 + 2) * (r + 2))

/-- The critical polynomial at exponent three. -/
noncomputable def critThree (r : ℝ) : ℝ :=
  4 * r ^ 6 - 9 * r ^ 5 - 20 * r ^ 3 - 36 * r + 16

/-- The critical polynomial at exponent two. -/
noncomputable def critTwo (r : ℝ) : ℝ :=
  r ^ 4 - 4 * r ^ 3 - 12 * r ^ 2 - 16 * r + 4

/-- The derivative numerator at exponent three. -/
noncomputable def critThreeDeriv (r : ℝ) : ℝ :=
  24 * r ^ 5 - 45 * r ^ 4 - 60 * r ^ 2 - 36

/-- The derivative numerator at exponent two. -/
noncomputable def critTwoDeriv (r : ℝ) : ℝ :=
  4 * r ^ 3 - 12 * r ^ 2 - 24 * r - 16

/-- The reduced critical-value function at exponent three. -/
noncomputable def gThree (r : ℝ) : ℝ :=
  (5 * r ^ 3 + 30 * r - 20) / (5 * r ^ 3 + 6 * r + 4)

/-- The reduced critical-value function at exponent two. -/
noncomputable def gTwo (r : ℝ) : ℝ :=
  (3 * r ^ 2 + 12 * r - 6) / (3 * r ^ 2 + 4 * r + 2)

lemma hasDerivAt_fThree (r : ℝ) (hr : 0 < r) :
    HasDerivAt fThree
      (-4 * r * critThree r / ((r ^ 2 + 2) ^ 2 * (r ^ 3 + 2) ^ 2)) r := by
  have hN : HasDerivAt (fun x : ℝ => x ^ 5 + 10 * x ^ 3 - 10 * x ^ 2 - 4)
      (5 * r ^ 4 + 30 * r ^ 2 - 20 * r) r := by
    have h := ((hasDerivAt_pow 5 r).add ((hasDerivAt_pow 3 r).const_mul (10 : ℝ))).sub
      ((hasDerivAt_pow 2 r).const_mul (10 : ℝ)) |>.sub (hasDerivAt_const r (4 : ℝ))
    convert h using 1
    all_goals first | (norm_num; ring) | (ext x; simp [Pi.add_apply, Pi.sub_apply]; ring)
  have hD : HasDerivAt (fun x : ℝ => (x ^ 2 + 2) * (x ^ 3 + 2))
      ((2 * r) * (r ^ 3 + 2) + (r ^ 2 + 2) * (3 * r ^ 2)) r := by
    have hA : HasDerivAt (fun x : ℝ => x ^ 2 + 2) (2 * r) r := by
      have h := (hasDerivAt_pow 2 r).add (hasDerivAt_const r (2 : ℝ))
      convert h using 1
      all_goals first | norm_num | (ext x; simp [Pi.add_apply])
    have hB : HasDerivAt (fun x : ℝ => x ^ 3 + 2) (3 * r ^ 2) r := by
      have h := (hasDerivAt_pow 3 r).add (hasDerivAt_const r (2 : ℝ))
      convert h using 1
      all_goals first | norm_num | (ext x; simp [Pi.add_apply])
    exact hA.mul hB
  have hDne : (r ^ 2 + 2) * (r ^ 3 + 2) ≠ 0 := by positivity
  have h := hN.div hD hDne
  convert h using 1
  all_goals first | (ext x; rfl) | (unfold critThree; field_simp [hDne]; ring)

lemma hasDerivAt_fTwo (r : ℝ) (hr : 0 < r) :
    HasDerivAt fTwo
      (-4 * critTwo r / ((r ^ 2 + 2) ^ 2 * (r + 2) ^ 2)) r := by
  have hN : HasDerivAt (fun x : ℝ => x ^ 3 + 6 * x ^ 2 - 6 * x - 4)
      (3 * r ^ 2 + 12 * r - 6) r := by
    have h := ((hasDerivAt_pow 3 r).add ((hasDerivAt_pow 2 r).const_mul (6 : ℝ))).sub
      ((hasDerivAt_id r).const_mul (6 : ℝ)) |>.sub (hasDerivAt_const r (4 : ℝ))
    convert h using 1
    · ext x
      simp only [Pi.add_apply, Pi.sub_apply]
      simp
    · norm_num
      ring
  have hD : HasDerivAt (fun x : ℝ => (x ^ 2 + 2) * (x + 2))
      ((2 * r) * (r + 2) + (r ^ 2 + 2) * 1) r := by
    have hA : HasDerivAt (fun x : ℝ => x ^ 2 + 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (2 : ℝ)
    have hB : HasDerivAt (fun x : ℝ => x + 2) 1 r := by
      simpa using (hasDerivAt_id r).add_const (2 : ℝ)
    exact hA.mul hB
  have hDne : (r ^ 2 + 2) * (r + 2) ≠ 0 := by positivity
  have h := hN.div hD hDne
  convert h using 1
  all_goals first | (ext x; rfl) | (unfold critTwo; field_simp [hDne]; ring)

lemma coeffSum_eq_fThree {r : ℝ} (hr : 2 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      (twoLevelQ r) a|) = fThree r := by
  rw [sum_abs_menuCoeff_twoLevel_three_of_two_le hr]
  rfl

lemma coeffSum_eq_fTwo {r : ℝ} (hr : 3 ≤ r) :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (twoLevelQ r) a|) = fTwo r := by
  rw [sum_abs_menuCoeff_twoLevel_two_of_three_le hr]
  rfl

end SafeAgents.Rough.Cap3.TwoLevelClass
