import Trial.Rules.RoughCapThreeBridge
import Trial.Rules.RoughCapThreeSharpBudget

/-!
# Exponent bounds for the three-action sharp menu constant

This module records rational witnesses for the sharp universal menu constant
`sharpMenuConstant K s` at exponents `s = 2, 3, 4, 5, 6`.  A general
coefficient-sum bridge turns any exact rational evaluation of
`∑ |menuCoeff univ s q|` into a lower bound for the sharp constant.  The
explicit two-level witnesses yield a strictly increasing chain of rational
lower bounds in the exponent, with the new exponent-four value
`297219203 / 225089047` obtained at `q = (1, 15/7, 15/7)`.
-/

namespace SafeAgents.Rough.Cap3.ExponentBounds

open scoped Real
open Finset
open SafeAgents.Rough
open SafeAgents.Rough.Cap3.Bridge
open SafeAgents.Rough.Cap3.SharpBudget
open SafeAgents.Rough.MenuNormalize

/-- **Exponent-general coefficient-sum bridge.**  An exact coefficient-sum
evaluation at any exponent `s ≥ 1` on a three-action positive vector forces
that value as a lower bound for the sharp universal menu constant. -/
theorem coeffSum_le_sharpMenuConstant {K : ℕ} (hK : 3 ≤ K) {s c : ℝ}
    (hs : 1 ≤ s) {q : Fin 3 → ℝ} (hq : ∀ i, 0 < q i)
    (hc : (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) s q a|) = c) :
    c ≤ sharpMenuConstant K s := by
  apply le_sharpMenuConstant_of_lowerBound hs
  intro d hd
  have h3 : MenuMeanBound (Fin 3) 3 s d :=
    menuMeanBound_of_embedding (Fin.castLEEmb hK)
      (menuMeanBound_mono_budget hK (hd (Fin K)))
  have hle := coeffSum_le_of_menuMeanBound
    (t := (Finset.univ : Finset (Fin 3))) (by exact ⟨0, by simp⟩) (by simp)
    (q := q) (fun a _ => hq a) h3
  rwa [hc] at hle

/-- A two-level vector `(1, r, r)` on `Fin 3`. -/
def twoLevelQ (r : ℝ) : Fin 3 → ℝ := fun i => if i = 0 then 1 else r

lemma twoLevelQ_pos {r : ℝ} (hr : 0 < r) (i : Fin 3) : 0 < twoLevelQ r i := by
  fin_cases i <;> simp [twoLevelQ, hr]

/-! ## Exact rational witnesses at exponents two through six -/

/-- Exponent two: the witness `(1, 6, 6)` has coefficient sum `49 / 38`. -/
lemma coeffSum_two :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 2
      (twoLevelQ 6) a|) = 49 / 38 := by
  norm_num [twoLevelQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- Exponent three: the witness `(1, 3, 3)` has coefficient sum `419 / 319`. -/
lemma coeffSum_three :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 3
      (twoLevelQ 3) a|) = 419 / 319 := by
  norm_num [twoLevelQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- Exponent four: the witness `(1, 15/7, 15/7)` has coefficient sum
`297219203 / 225089047`. -/
lemma coeffSum_four :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 4
      (twoLevelQ (15 / 7)) a|) = 297219203 / 225089047 := by
  norm_num [twoLevelQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- Exponent five: the witness `(1, 9/5, 9/5)` has coefficient sum
`674852989 / 510050489`. -/
lemma coeffSum_five :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 5
      (twoLevelQ (9 / 5)) a|) = 674852989 / 510050489 := by
  norm_num [twoLevelQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- Exponent six: the witness `(1, 13/8, 13/8)` has coefficient sum
`1032039616103 / 779171450471`. -/
lemma coeffSum_six :
    (∑ a : Fin 3, |menuCoeff (Finset.univ : Finset (Fin 3)) 6
      (twoLevelQ (13 / 8)) a|) = 1032039616103 / 779171450471 := by
  norm_num [twoLevelQ, menuCoeff, menuDenWeight, menuNumWeight, Fin.sum_univ_three,
    Real.rpow_neg, Real.rpow_natCast]

/-- The exact rational lower bounds form a strictly increasing chain. -/
lemma lowerBound_chain :
    (49 / 38 : ℝ) < 419 / 319 ∧
      (419 / 319 : ℝ) < 297219203 / 225089047 ∧
      (297219203 / 225089047 : ℝ) < 674852989 / 510050489 ∧
      (674852989 / 510050489 : ℝ) < 1032039616103 / 779171450471 := by
  norm_num

/-- Exponent-two sharp lower bound for every budget at least three. -/
theorem lowerBound_two {K : ℕ} (hK : 3 ≤ K) :
    (49 / 38 : ℝ) ≤ sharpMenuConstant K 2 :=
  coeffSum_le_sharpMenuConstant hK (by norm_num) (twoLevelQ_pos (by norm_num))
    coeffSum_two

/-- Exponent-three sharp lower bound for every budget at least three. -/
theorem lowerBound_three {K : ℕ} (hK : 3 ≤ K) :
    (419 / 319 : ℝ) ≤ sharpMenuConstant K 3 :=
  coeffSum_le_sharpMenuConstant hK (by norm_num) (twoLevelQ_pos (by norm_num))
    coeffSum_three

/-- **New exponent-four lower bound.**  For every budget at least three,
`sharpMenuConstant K 4 ≥ 297219203 / 225089047`. -/
theorem lowerBound_four {K : ℕ} (hK : 3 ≤ K) :
    (297219203 / 225089047 : ℝ) ≤ sharpMenuConstant K 4 :=
  coeffSum_le_sharpMenuConstant hK (by norm_num) (twoLevelQ_pos (by norm_num))
    coeffSum_four

/-- Exponent-five sharp lower bound for every budget at least three. -/
theorem lowerBound_five {K : ℕ} (hK : 3 ≤ K) :
    (674852989 / 510050489 : ℝ) ≤ sharpMenuConstant K 5 :=
  coeffSum_le_sharpMenuConstant hK (by norm_num) (twoLevelQ_pos (by norm_num))
    coeffSum_five

/-- Exponent-six sharp lower bound for every budget at least three. -/
theorem lowerBound_six {K : ℕ} (hK : 3 ≤ K) :
    (1032039616103 / 779171450471 : ℝ) ≤ sharpMenuConstant K 6 :=
  coeffSum_le_sharpMenuConstant hK (by norm_num) (twoLevelQ_pos (by norm_num))
    coeffSum_six

/-- A clean rational separation at exponent four: `5/4` is strictly below the
sharp universal constant for every budget at least three. -/
theorem five_div_four_lt_sharpMenuConstant_four {K : ℕ} (hK : 3 ≤ K) :
    (5 / 4 : ℝ) < sharpMenuConstant K 4 :=
  (by norm_num : (5 / 4 : ℝ) < 297219203 / 225089047) |>.trans_le (lowerBound_four hK)

/-- The exponent-four witness strictly improves the exponent-three witness
value `419 / 319`. -/
theorem exponentThree_witness_lt_exponentFour_witness :
    (419 / 319 : ℝ) < 297219203 / 225089047 :=
  lowerBound_chain.2.1

/-- The exponent-five witness strictly improves the exponent-four witness
value. -/
theorem exponentFour_witness_lt_exponentFive_witness :
    (297219203 / 225089047 : ℝ) < 674852989 / 510050489 :=
  lowerBound_chain.2.2.1

/-- The exponent-six witness strictly improves the exponent-five witness
value. -/
theorem exponentFive_witness_lt_exponentSix_witness :
    (674852989 / 510050489 : ℝ) < 1032039616103 / 779171450471 :=
  lowerBound_chain.2.2.2

end SafeAgents.Rough.Cap3.ExponentBounds
