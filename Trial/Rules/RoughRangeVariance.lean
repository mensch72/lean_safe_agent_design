import Trial.Rules.RoughCommonShock
import Trial.Rules.RoughHistoryErrors

/-!
# A dependence-robust bounded-differences range bound

This file proves a bound which does **not** assume independence.  If a random
value lies in an interval of length `D`, its variance is at most `D² / 4`.
For a function of finitely many coordinates, one-coordinate influences `c j`
bound the total diameter by `∑ j, c j`, giving variance at most
`(∑ j, c j)² / 4`.  This is deliberately weaker than the independent-product
Efron–Stein bound `(1 / 4) * ∑ j, (c j)²`; it applies to arbitrary finite laws.

The finite-product expectation is represented explicitly by `drawLaw`, and
`expect_drawLaw` verifies that its `Meas.expect` is exactly `drawMean` from
`Trial/Rules/RoughApart.lean`.
-/

namespace SafeAgents.Events.RangeBounds

open SafeAgents SafeAgents.Constrained Finset

variable {Ω : Type}

/-- **Popoviciu's range bound for a finite probability law.**  No independence
or finiteness of the outcome type is needed: `Meas` already has finite support. -/
theorem expect_variance_le_range {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ)
    {f : Ω → ℝ} {lo hi : ℝ}
    (hlo : ∀ ω ∈ μ.support, lo ≤ f ω) (hhi : ∀ ω ∈ μ.support, f ω ≤ hi) :
    Meas.expect μ (fun ω => (f ω - Meas.expect μ f) ^ 2) ≤ (hi - lo) ^ 2 / 4 := by
  let a := (lo + hi) / 2
  let m := Meas.expect μ f
  have hcenter : Meas.expect μ (fun ω => f ω - a) = m - a := by
    dsimp [m]
    rw [expect_sub_fun, compound_expect_const, hμ.2, mul_one]
  have hidentity : Meas.expect μ (fun ω => (f ω - m) ^ 2) =
      Meas.expect μ (fun ω => (f ω - a) ^ 2) - (m - a) ^ 2 := by
    calc
      Meas.expect μ (fun ω => (f ω - m) ^ 2) =
          Meas.expect μ (fun ω => (f ω - a) ^ 2 +
            (-2 * (m - a)) * (f ω - a) + (m - a) ^ 2) := by
        apply Meas.expect_congr
        intro ω _
        ring
      _ = Meas.expect μ (fun ω => (f ω - a) ^ 2) - (m - a) ^ 2 := by
        rw [Meas.expect_add_fun, Meas.expect_add_fun, expect_mul_left,
          compound_expect_const, hμ.2, mul_one, hcenter]
        ring
  have hpoint : ∀ ω ∈ μ.support, (f ω - a) ^ 2 ≤ ((hi - lo) / 2) ^ 2 := by
    intro ω hω
    apply sq_le_sq'
    · have h₁ := hlo ω hω
      have h₂ := hhi ω hω
      dsimp [a]
      linarith
    · have h₁ := hlo ω hω
      have h₂ := hhi ω hω
      dsimp [a]
      linarith
  have hmean := Meas.expect_mono hμ.1 hpoint
  rw [compound_expect_const, hμ.2, mul_one] at hmean
  have hring : ((hi - lo) / 2) ^ 2 = (hi - lo) ^ 2 / 4 := by ring
  rw [hring] at hmean
  change Meas.expect μ (fun ω => (f ω - m) ^ 2) ≤ (hi - lo) ^ 2 / 4
  rw [hidentity]
  have hnonneg : 0 ≤ (m - a) ^ 2 := sq_nonneg _
  linarith

variable {J Ξ : Type} [Fintype J] [DecidableEq J]
  {t : J → Finset Ξ} {w : J → Ξ → ℝ}

/-- The finite product law as a finitely supported measure.  Its weight at a
possible draw `θ` is `joint w θ = ∏ j, w j (θ j)`. -/
noncomputable def drawLaw (t : J → Finset Ξ) (w : J → Ξ → ℝ) (hw : w ∈ lawsOf t) :
    Meas ℝ (J → Ξ) :=
  Finsupp.onFinset (Fintype.piFinset t) (joint w) fun θ hθ => by
    by_contra hπ
    exact hθ ((joint_mem hw).2.1 θ (by simpa using hπ))

/-- **The finite-product expectation is `drawMean`.**  This is the explicit
bridge between the measure-theoretic range lemma and `RoughApart.lean`. -/
theorem expect_drawLaw (hw : w ∈ lawsOf t) (f : (J → Ξ) → ℝ) :
    Meas.expect (drawLaw t w hw) f = drawMean t w f := by
  classical
  unfold Meas.expect drawLaw drawMean
  rw [Finsupp.sum_onFinset]
  · simp only [smul_eq_mul]
  · intro θ _
    simp

/-- The explicit finite product law is a probability law. -/
theorem drawLaw_isProb (hw : w ∈ lawsOf t) : Meas.IsProb (drawLaw t w hw) := by
  constructor
  · intro θ
    rw [drawLaw, Finsupp.onFinset_apply]
    exact (joint_mem hw).1 θ
  · rw [Meas.mass_eq_expect, expect_drawLaw hw]
    exact drawMean_const hw 1

/-- **Range bound expressed directly with `drawMean`.** -/
theorem drawMean_variance_le_range (hw : w ∈ lawsOf t)
    {f : (J → Ξ) → ℝ} {lo hi : ℝ}
    (hlo : ∀ θ ∈ Fintype.piFinset t, lo ≤ f θ)
    (hhi : ∀ θ ∈ Fintype.piFinset t, f θ ≤ hi) :
    drawMean t w (fun θ => (f θ - drawMean t w f) ^ 2) ≤ (hi - lo) ^ 2 / 4 := by
  have h := expect_variance_le_range (drawLaw_isProb hw) (f := f) (lo := lo) (hi := hi)
    (fun θ hθ => hlo θ (Finsupp.support_onFinset_subset hθ))
    (fun θ hθ => hhi θ (Finsupp.support_onFinset_subset hθ))
  simpa only [expect_drawLaw hw] using h

/-- A one-coordinate influence bound.  The two draws may differ only at `j`;
no restriction to possible draws is needed. -/
def CoordinateInfluence (f : (J → Ξ) → ℝ) (c : J → ℝ) : Prop :=
  ∀ j θ θ', (∀ k, k ≠ j → θ k = θ' k) → |f θ - f θ'| ≤ c j

/-- The draw obtained by replacing the coordinates in `s` in `θ` by those in `θ'`. -/
def changeCoords (s : Finset J) (θ θ' : J → Ξ) : J → Ξ :=
  fun j => if j ∈ s then θ' j else θ j

@[simp] theorem changeCoords_empty (θ θ' : J → Ξ) :
    changeCoords ∅ θ θ' = θ := by
  funext j
  simp [changeCoords]

@[simp] theorem changeCoords_univ (θ θ' : J → Ξ) :
    changeCoords Finset.univ θ θ' = θ' := by
  funext j
  simp [changeCoords]

/-- Inserting one coordinate into the replacement path is a single `Function.update`. -/
theorem changeCoords_insert {j : J} {s : Finset J} (hj : j ∉ s) (θ θ' : J → Ξ) :
    changeCoords (insert j s) θ θ' =
      Function.update (changeCoords s θ θ') j (θ' j) := by
  funext k
  by_cases hk : k = j
  · subst k
    simp [changeCoords]
  · rw [Function.update_of_ne hk]
    simp [changeCoords, hk]

/-- The replacement path moves by at most the sum of the influences on `s`. -/
theorem abs_changeCoords_sub_le {f : (J → Ξ) → ℝ} {c : J → ℝ}
    (hInf : CoordinateInfluence f c) (θ θ' : J → Ξ) (s : Finset J) :
    |f (changeCoords s θ θ') - f θ| ≤ ∑ j ∈ s, c j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      have hstep : |f (changeCoords (insert j s) θ θ') - f (changeCoords s θ θ')| ≤ c j := by
        rw [changeCoords_insert hj]
        apply hInf j
        intro k hk
        exact Function.update_of_ne hk _ _
      calc
        |f (changeCoords (insert j s) θ θ') - f θ| ≤
            |f (changeCoords (insert j s) θ θ') - f (changeCoords s θ θ')| +
              |f (changeCoords s θ θ') - f θ| := abs_sub_le _ _ _
        _ ≤ c j + ∑ k ∈ s, c k := add_le_add hstep ih

/-- **One-coordinate influences bound the total diameter.**  This telescope uses
no probability and no independence. -/
theorem abs_sub_le_sum_coordinateInfluence {f : (J → Ξ) → ℝ} {c : J → ℝ}
    (hInf : CoordinateInfluence f c) (θ θ' : J → Ξ) :
    |f θ - f θ'| ≤ ∑ j, c j := by
  rw [abs_sub_comm]
  simpa using abs_changeCoords_sub_le hInf θ θ' Finset.univ

/-- **Dependence-robust bounded-differences variance bound.**  The constant is
`(∑ c_j)² / 4`, not the independent-product Efron–Stein constant
`(∑ c_j²) / 4`. -/
theorem drawMean_variance_le_sum_coordinateInfluence (hw : w ∈ lawsOf t)
    {f : (J → Ξ) → ℝ} {c : J → ℝ} (hInf : CoordinateInfluence f c) :
    drawMean t w (fun θ => (f θ - drawMean t w f) ^ 2) ≤ (∑ j, c j) ^ 2 / 4 := by
  have hπ : (Fintype.piFinset t).Nonempty := laws_nonempty (joint_mem hw)
  obtain ⟨θmin, hθmin, hmin⟩ := Finset.exists_min_image (Fintype.piFinset t) f hπ
  obtain ⟨θmax, hθmax, hmax⟩ := Finset.exists_max_image (Fintype.piFinset t) f hπ
  refine (drawMean_variance_le_range hw (lo := f θmin) (hi := f θmax)
    (fun θ hθ => hmin θ hθ) (fun θ hθ => hmax θ hθ)).trans ?_
  have hdiam := abs_sub_le_sum_coordinateInfluence hInf θmax θmin
  have hsq : (f θmax - f θmin) ^ 2 ≤ (∑ j, c j) ^ 2 :=
    sq_le_sq' (abs_le.mp hdiam).1 (abs_le.mp hdiam).2
  linarith

variable {H A Ar ι : Type} {St : ι → Type} [Preorder J]
  {N : OpenHier H A Ar ι St} {part : Sit ι St → J}
  {L : Ξ → Events ι St} {E₀ : Events ι St} {n : Sit ι St → ℕ}

/-- **Application to a single world.**  The hypothesis is precisely a bound on
the influence of each part's error on the terminal value.  It is an additional
assumption: it does not follow from `Apart` alone.  No independence beyond the
product law already in `Apart` is used by this dependence-robust estimate. -/
theorem apart_square_drawn_range [DecidableEq Ξ]
    (h : Apart N t w part L E₀ n) (e : Sit ι St → ℝ)
    (s : Sit ι St) (past : List (Sit ι St)) {c : J → ℝ}
    (hInf : CoordinateInfluence
      (fun θ => N.endIn (drawn part L θ) n e s past) c) :
    drawMean t w (fun θ =>
      (N.endIn (drawn part L θ) n e s past - N.endIn E₀ n e s past) ^ 2) ≤
        (∑ j, c j) ^ 2 / 4 := by
  have hvar := drawMean_variance_le_sum_coordinateInfluence h.laws hInf
  rwa [h.mean_drawn e s past] at hvar

/-- **Rare-event consequence for a single world.**  This is Chebyshev applied to
`apart_square_drawn_range`; it has the squared total influence, rather than the
sum of squared influences, in the numerator. -/
theorem apart_rare_drawn_range [DecidableEq Ξ]
    (h : Apart N t w part L E₀ n) (e : Sit ι St → ℝ)
    (s : Sit ι St) (past : List (Sit ι St)) {c : J → ℝ}
    (hInf : CoordinateInfluence
      (fun θ => N.endIn (drawn part L θ) n e s past) c)
    {a : ℝ} (ha : 0 < a) :
    drawMean t w (fun θ => if N.endIn E₀ n e s past + a ≤
      N.endIn (drawn part L θ) n e s past then 1 else 0) ≤
        ((∑ j, c j) ^ 2 / 4) / a ^ 2 := by
  have hsquare := apart_square_drawn_range h e s past hInf
  have hpoint : drawMean t w (fun θ => if N.endIn E₀ n e s past + a ≤
      N.endIn (drawn part L θ) n e s past then 1 else 0) ≤
      drawMean t w fun θ => (a ^ 2)⁻¹ *
        (N.endIn (drawn part L θ) n e s past - N.endIn E₀ n e s past) ^ 2 := by
    refine drawMean_mono h.laws fun θ _ => ?_
    split_ifs with hθ
    · rw [← div_eq_inv_mul, one_le_div (by positivity)]
      exact pow_le_pow_left₀ ha.le (by linarith) 2
    · positivity
  rw [drawMean_mul] at hpoint
  refine hpoint.trans ?_
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsquare (by positivity)

end SafeAgents.Events.RangeBounds
