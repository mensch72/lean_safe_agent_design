import Trial.Rules.LedgerTwoPersonReducedNormalForm
import Trial.Rules.LedgerTwoPersonCenteredThree

/-!
# Oriented reduction of the horizon-three objective at `h = 1/2`

The reduced objective `radialThreeFormula (1/2)` is written as `obj p a b` with
`p = x 0`, `a = x 1`, `b = x 2` (`obj_eq_radialThreeFormula`), with the
symmetry `obj (1 - p) (-a) (-b) = obj p a b` (`obj_symm`).  In the coordinates
`s = (a + b) / 2` and `Δ = (b - a) / 2` a valid offer has `|s| + |Δ| <= 1`
(`diamond_of_valid`), and for `Δ >= 0` the inner variable `s` can be eliminated:
`obj p (s - Δ) (s + Δ)` is at most
`ψ (1 / 2 - (1 - p) * Δ) + (1 - p) * min (ψ (1 / 2 + p * Δ) - ψ (1 / 2 - (1 - p) * Δ)) 1 - 1 / 2`
(`obj_oriented_bound`), where `ψ h = h + radialTwoFormula 1 h`.  This reduces
the sharp upper bound `(7 - sqrt 31) / 2` at `h = 1 / 2` to a two-variable
inequality in `(p, Δ)`; that last inequality is not proved in this file.
-/

namespace SafeAgents.Ledger.TwoPersonCenteredThreeUpper

open SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
open SafeAgents.Ledger.TwoPersonReducedNormalForm
open SafeAgents.Ledger.TwoPersonReducedNormalForm.ReducedVector
open SafeAgents.Ledger.TwoPersonCenteredThree

noncomputable section

/-- The unit-gain horizon-two radial formula, abbreviated for the algebraic proof. -/
def r (h : ℝ) : ℝ := radialTwoFormula 1 h

/-- The auxiliary function `h + r h`. -/
def ψ (h : ℝ) : ℝ := h + r h

/-- The horizon-three objective in explicit reduced coordinates. -/
def obj (p a b : ℝ) : ℝ :=
  min ((1 - p) * (a + b) / 2 + r (1 / 2 + (1 - p) * (a - b) / 2))
    (-(p * (a + b) / 2) + r (1 / 2 - p * (a - b) / 2))

lemma r_neg (h : ℝ) : r (-h) = r h := by
  exact radialTwoFormula_neg 1 h

lemma r_eq_of_nonneg_of_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    r h = 4 - h - 2 * Real.sqrt (3 - 2 * h) := by
  unfold r radialTwoFormula
  rw [abs_of_nonneg h0, if_pos h1]
  norm_num

lemma r_eq_of_abs_le {h : ℝ} (hh : |h| ≤ 1) :
    r h = 4 - |h| - 2 * Real.sqrt (3 - 2 * |h|) := by
  unfold r radialTwoFormula
  rw [if_pos hh]
  norm_num

lemma r_eq_of_one_le_abs {h : ℝ} (hh : 1 ≤ |h|) : r h = |h| := by
  unfold r radialTwoFormula
  by_cases hle : |h| ≤ 1
  · have heq : |h| = 1 := le_antisymm hle hh
    rw [if_pos hle, heq]
    norm_num
  · rw [if_neg hle]

lemma r_mono_abs {x y : ℝ} (hxy : |x| ≤ |y|) : r x ≤ r y := by
  exact radialTwoFormula_abs_mono (by norm_num) hxy

lemma ψ_eq_of_nonneg_of_le {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    ψ h = 4 - 2 * Real.sqrt (3 - 2 * h) := by
  unfold ψ
  rw [r_eq_of_nonneg_of_le h0 h1]
  ring

lemma ψ_eq_of_nonpos_of_ge {h : ℝ} (h0 : h ≤ 0) (h1 : -1 ≤ h) :
    ψ h = (Real.sqrt (3 + 2 * h) - 1) ^ 2 := by
  have ht0 : 0 ≤ -h := by linarith
  have ht1 : -h ≤ 1 := by linarith
  have hsq : (Real.sqrt (3 + 2 * h)) ^ 2 = 3 + 2 * h := by
    apply Real.sq_sqrt
    linarith
  have hr : r h = r (-h) := by simpa using r_neg (-h)
  unfold ψ
  rw [hr, r_eq_of_nonneg_of_le ht0 ht1]
  rw [show 3 - 2 * (-h) = 3 + 2 * h by ring]
  nlinarith

lemma ψ_eq_of_one_le {h : ℝ} (hh : 1 ≤ h) : ψ h = 2 * h := by
  have habs : |h| = h := abs_of_nonneg (by linarith)
  unfold ψ
  rw [r_eq_of_one_le_abs (by rwa [habs]), habs]
  ring

lemma obj_eq_radialThreeFormula (x : ReducedVector) :
    obj (x 0) (x 1) (x 2) = radialThreeFormula (1 / 2) x := by
  unfold obj radialThreeFormula
  congr 2 <;> ring

lemma obj_symm (p a b : ℝ) : obj (1 - p) (-a) (-b) = obj p a b := by
  unfold obj
  have h₁ : (1 - (1 - p)) * (-a + -b) / 2 +
      r (1 / 2 + (1 - (1 - p)) * (-a - -b) / 2) =
      -(p * (a + b) / 2) + r (1 / 2 - p * (a - b) / 2) := by
    rw [show 1 / 2 + (1 - (1 - p)) * (-a - -b) / 2 =
      1 / 2 - p * (a - b) / 2 by ring]
    ring
  have h₂ : -((1 - p) * (-a + -b) / 2) +
      r (1 / 2 - (1 - p) * (-a - -b) / 2) =
      (1 - p) * (a + b) / 2 + r (1 / 2 + (1 - p) * (a - b) / 2) := by
    rw [show 1 / 2 - (1 - p) * (-a - -b) / 2 =
      1 / 2 + (1 - p) * (a - b) / 2 by ring]
    ring
  rw [h₁, h₂, min_comm]

lemma diamond_of_valid {p a b : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : -1 ≤ a) (ha1 : a ≤ 1)
    (hb0 : -1 ≤ b) (hb1 : b ≤ 1) :
    |(a + b) / 2| + |(a - b) / 2| ≤ 1 := by
  rcases le_total 0 ((a + b) / 2) with hs | hs
  · rw [abs_of_nonneg hs]
    rcases le_total 0 ((a - b) / 2) with hd | hd
    · rw [abs_of_nonneg hd]
      linarith
    · rw [abs_of_nonpos hd]
      linarith
  · rw [abs_of_nonpos hs]
    rcases le_total 0 ((a - b) / 2) with hd | hd
    · rw [abs_of_nonneg hd]
      linarith
    · rw [abs_of_nonpos hd]
      linarith

lemma min_le_weighted {u v p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    min u v ≤ p * u + (1 - p) * v := by
  rcases le_total u v with h | h
  · rw [min_eq_left h]
    have hh : 0 ≤ (1 - p) * (v - u) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  · rw [min_eq_right h]
    have hh : 0 ≤ p * (u - v) := mul_nonneg hp0 (by linarith)
    nlinarith

lemma abs_oriented_args {p Δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    |1 / 2 - (1 - p) * Δ| ≤ |1 / 2 + p * Δ| := by
  have hq0 : 0 ≤ 1 - p := by linarith
  have hB0 : 0 ≤ 1 / 2 + p * Δ := by
    have := mul_nonneg hp0 hΔ0
    linarith
  rw [abs_of_nonneg hB0]
  by_cases hA : 0 ≤ 1 / 2 - (1 - p) * Δ
  · rw [abs_of_nonneg hA]
    have := mul_nonneg hq0 hΔ0
    linarith
  · rw [abs_of_nonpos (le_of_not_ge hA)]
    have hsum : 0 ≤ (1 / 2 - (1 - p) * Δ) + (1 / 2 + p * Δ) := by
      by_cases hpq : p ≤ 1 - p
      · have hh : 0 ≤ (1 - Δ) * ((1 - p) - p) :=
          mul_nonneg (by linarith) (by linarith)
        nlinarith
      · have hh : 0 ≤ (p - (1 - p)) * Δ :=
          mul_nonneg (by linarith) hΔ0
        nlinarith
    linarith

lemma obj_oriented_bound {p s Δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hs : |s| ≤ 1 - Δ) :
    obj p (s - Δ) (s + Δ) ≤
      ψ (1 / 2 - (1 - p) * Δ) +
        (1 - p) * min (ψ (1 / 2 + p * Δ) - ψ (1 / 2 - (1 - p) * Δ)) 1 - 1 / 2 := by
  let A := 1 / 2 - (1 - p) * Δ
  let B := 1 / 2 + p * Δ
  have hq0 : 0 ≤ 1 - p := by linarith
  have harg₁ : 1 / 2 + (1 - p) * ((s - Δ) - (s + Δ)) / 2 = A := by
    dsimp [A]
    ring
  have harg₂ : 1 / 2 - p * ((s - Δ) - (s + Δ)) / 2 = B := by
    dsimp [B]
    ring
  have hbranch₁ : (1 - p) * ((s - Δ) + (s + Δ)) / 2 +
      r (1 / 2 + (1 - p) * ((s - Δ) - (s + Δ)) / 2) = (1 - p) * s + r A := by
    rw [harg₁]
    ring
  have hbranch₂ : -(p * ((s - Δ) + (s + Δ)) / 2) +
      r (1 / 2 - p * ((s - Δ) - (s + Δ)) / 2) = -(p * s) + r B := by
    rw [harg₂]
    ring
  have hBA : B - A = Δ := by
    dsimp [A, B]
    ring
  have hEexp : ψ B - ψ A = Δ + (r B - r A) := by
    unfold ψ
    linarith
  have hweighted : p * ((1 - p) * s + r A) + (1 - p) * (-(p * s) + r B) =
      ψ A + (1 - p) * (ψ B - ψ A) - 1 / 2 := by
    have hrel : p * A + (1 - p) * B = 1 / 2 := by
      dsimp [A, B]
      ring
    unfold ψ
    linear_combination hrel
  have hV : (1 - p) * (1 - Δ) + r A = ψ A + (1 - p) - 1 / 2 := by
    unfold ψ
    dsimp [A]
    ring
  unfold obj
  rw [hbranch₁, hbranch₂]
  change min ((1 - p) * s + r A) (-(p * s) + r B) ≤
    ψ A + (1 - p) * min (ψ B - ψ A) 1 - 1 / 2
  by_cases hE : ψ B - ψ A ≤ 1
  · rw [min_eq_left hE]
    calc
      min ((1 - p) * s + r A) (-(p * s) + r B) ≤
          p * ((1 - p) * s + r A) + (1 - p) * (-(p * s) + r B) :=
        min_le_weighted hp0 hp1
      _ = ψ A + (1 - p) * (ψ B - ψ A) - 1 / 2 := hweighted
  · have hE1 : 1 ≤ ψ B - ψ A := le_of_lt (lt_of_not_ge hE)
    rw [min_eq_right hE1]
    have hs' : s ≤ 1 - Δ := (abs_le.mp hs).2
    have hs0 : s ≤ r B - r A := by linarith [hEexp]
    have hT : (1 - p) * s + r A ≤ -(p * s) + r B := by
      have hid : (-(p * s) + r B) - ((1 - p) * s + r A) = (r B - r A) - s := by
        ring
      linarith
    rw [min_eq_left hT]
    calc
      (1 - p) * s + r A ≤ (1 - p) * (1 - Δ) + r A := by
        exact add_le_add (mul_le_mul_of_nonneg_left hs' hq0) le_rfl
      _ = ψ A + (1 - p) - 1 / 2 := hV
      _ = ψ A + (1 - p) * 1 - 1 / 2 := by ring

end

end SafeAgents.Ledger.TwoPersonCenteredThreeUpper
