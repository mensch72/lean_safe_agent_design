import Trial.Rules.RoughBoundaryProfile
import Trial.Rules.RoughLogMeanBound
import Trial.Rules.RoughBoundaryLayer
import Trial.Rules.RoughExactCollapse
import Trial.Rules.RoughStrictCap

/-!
# The exact two-action scalar upper bound

The strip certificate gives `pairValue ≤ 6/5`.  Here the sharp two-variable
certificate is proved: `pairValue t w ≤ yStar / 2`, and hence the exact
supremum is `yStar / 2`.
-/

namespace SafeAgents.Rough.ExactCap

open scoped Real
open SafeAgents.Rough SafeAgents.Rough.CoordinateBridge
open SafeAgents.Rough.ExactSupremum SafeAgents.Rough.BoundaryLayer
open SafeAgents.Rough.BoundaryProfile SafeAgents.Rough.RootArithmetic
open SafeAgents.Rough.LogMeanBound
open Filter
open scoped Topology

lemma exp_ge_quadratic {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

/-- A function with nonnegative derivative and nonnegative value at zero is
nonnegative on `[0, ∞)`. -/
private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hder : ∀ y, HasDerivAt f (f' y) y)
    (hpos : ∀ y, 0 ≤ y → 0 ≤ f' y) (h0 : 0 ≤ f 0) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hcont : Continuous f :=
    continuous_iff_continuousAt.mpr (fun y => (hder y).continuousAt)
  have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
    · intro y _
      exact (hder y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hder y).deriv]
      exact hpos y (interior_subset hy)
  have h := hmono (by simp : (0 : ℝ) ∈ Set.Ici (0 : ℝ))
    (by simpa using hx) hx
  linarith

private lemma hasDerivAt_one_sub_exp_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) (Real.exp (-x)) x := by
  have h := (hasDerivAt_const x (1 : ℝ)).sub
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg)
  convert h using 1
  · funext z
    simp
  · ring

private lemma hasDerivAt_neg_one_add_id_add_exp_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ => -1 + y + Real.exp (-y)) (1 - Real.exp (-x)) x := by
  have h := ((hasDerivAt_const x (-1 : ℝ)).add (hasDerivAt_id x)).add
    ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg)
  convert h using 1
  · funext z
    simp
  · ring

private lemma hasDerivAt_one_sub_id_add_sq_sub_exp_neg (x : ℝ) :
    HasDerivAt (fun y : ℝ => 1 - y + y ^ 2 / 2 - Real.exp (-y))
      (-1 + x + Real.exp (-x)) x := by
  have h1 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (x) x := by
    have := (hasDerivAt_pow 2 x).div_const 2
    convert this using 1
    ring
  have h3 := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  have h := (h1.add h2).sub h3
  have heq : (fun y : ℝ => 1 - y + y ^ 2 / 2 - Real.exp (-y)) =ᶠ[𝓝 x]
      ((fun y : ℝ => 1 - y) + (fun y : ℝ => y ^ 2 / 2) -
        fun y : ℝ => Real.exp (-y)) := by
    filter_upwards with z
    simp
  have h' := h.congr_of_eventuallyEq heq
  convert h' using 1
  ring

private lemma hasDerivAt_exp_neg_sub_cubic (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6))
      (1 - x + x ^ 2 / 2 - Real.exp (-x)) x := by
  have h1 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (x) x := by
    have := (hasDerivAt_pow 2 x).div_const 2
    convert this using 1
    ring
  have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
    have := (hasDerivAt_pow 3 x).div_const 6
    convert this using 1
    ring
  have hpoly := (h1.add h2).sub h3
  have hexp := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  have h := hexp.sub hpoly
  have heq : (fun y : ℝ => Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6)) =ᶠ[𝓝 x]
      ((fun y : ℝ => Real.exp (-y)) -
        (((fun y : ℝ => 1 - y) + (fun y : ℝ => y ^ 2 / 2)) -
          fun y : ℝ => y ^ 3 / 6)) := by
    filter_upwards with z
    simp
  have h' := h.congr_of_eventuallyEq heq
  convert h' using 1
  ring

lemma exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  have h3 := nonneg_of_hasDerivAt_nonneg
    (f := fun y : ℝ => 1 - Real.exp (-y))
    (f' := fun y => Real.exp (-y))
    hasDerivAt_one_sub_exp_neg (fun y _ => (Real.exp_pos (-y)).le)
    (by norm_num)
  have h2 := nonneg_of_hasDerivAt_nonneg
    (f := fun y : ℝ => -1 + y + Real.exp (-y))
    (f' := fun y => 1 - Real.exp (-y))
    hasDerivAt_neg_one_add_id_add_exp_neg (fun y hy => h3 y hy)
    (by norm_num)
  have h1 := nonneg_of_hasDerivAt_nonneg
    (f := fun y : ℝ => 1 - y + y ^ 2 / 2 - Real.exp (-y))
    (f' := fun y => -1 + y + Real.exp (-y))
    hasDerivAt_one_sub_id_add_sq_sub_exp_neg (fun y hy => h2 y hy)
    (by norm_num)
  have h0 := nonneg_of_hasDerivAt_nonneg
    (f := fun y : ℝ => Real.exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6))
    (f' := fun y => 1 - y + y ^ 2 / 2 - Real.exp (-y))
    hasDerivAt_exp_neg_sub_cubic (fun y hy => h1 y hy)
    (by norm_num)
  have h := h0 x hx
  linarith


/-! ### The sharp two-variable certificate -/

noncomputable def d6 : ℝ := (3 / 2) * (yStar - 2)
noncomputable def e6 : ℝ := (3 / 2) * (yStar + 2)

lemma d6_eq : d6 = 6 * ((yStar - 2) / 4) := by unfold d6; ring
lemma e6_eq : e6 = 6 * (1 + (yStar - 2) / 4) := by unfold e6; ring

lemma d6_pos : 0 < d6 := by
  unfold d6
  linarith [two_lt_yStar]
lemma e6_pos : 0 < e6 := by
  unfold e6
  linarith [two_lt_yStar]
lemma d6_add_e6 : d6 + e6 = 3 * yStar := by unfold d6 e6; ring

lemma exp_yStar_eq : Real.exp yStar = (yStar + 2) / (yStar - 2) := by
  have hmul : Real.exp yStar * (yStar - 2) = yStar + 2 := by
    have h := rootEq_yStar
    unfold rootEq at h
    linarith
  have hden : yStar - 2 ≠ 0 := by linarith [two_lt_yStar]
  rw [eq_div_iff hden]
  exact hmul

lemma d6_mul_exp_yStar : d6 * Real.exp yStar = e6 := by
  rw [exp_yStar_eq]
  unfold d6 e6
  have hden : yStar - 2 ≠ 0 := by linarith [two_lt_yStar]
  field_simp [hden]

lemma e6_mul_exp_neg_yStar : e6 * Real.exp (-yStar) = d6 := by
  rw [exp_neg_yStar_eq]
  have hp : 0 < yStar + 2 := by linarith [two_lt_yStar]
  have hm : 0 < yStar - 2 := by linarith [two_lt_yStar]
  unfold d6 e6
  field_simp [hp.ne', hm.ne']

/-- The boundary endpoint certificate follows from the sharp boundary maximum. -/
lemma endpoint_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ d6 * (Real.exp x + 1) + e6 * (1 + Real.exp (-x)) - 6 * x := by
  have hB := boundaryU_le_max (y := x) hx
  unfold ExactSupremum.boundaryU at hB
  have hF : 0 < Real.exp (-x) := Real.exp_pos _
  have hden : 0 < (1 + Real.exp (-x)) ^ 2 := by positivity
  rw [div_le_iff₀ hden] at hB
  have hB' : Real.exp (-x) * x ≤ (yStar + 2) / 4 * (1 + Real.exp (-x)) ^ 2
      - 1 - Real.exp (-x) := by
    nlinarith [hB]
  have hFexp : Real.exp x = (Real.exp (-x))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  have htarget : 0 ≤ (d6 * (Real.exp x + 1) + e6 * (1 + Real.exp (-x)) - 6 * x) *
      Real.exp (-x) := by
    have hy : (yStar + 2) / 4 = 1 + (yStar - 2) / 4 := by ring
    rw [hy] at hB'
    rw [hFexp]
    unfold d6 e6
    -- clear inverse
    have hFinv : (Real.exp (-x))⁻¹ * Real.exp (-x) = 1 := by field_simp
    have hExpand : ((3 / 2) * (yStar - 2) * ((Real.exp (-x))⁻¹ + 1) +
        (3 / 2) * (yStar + 2) * (1 + Real.exp (-x)) - 6 * x) * Real.exp (-x) =
        (3 / 2) * (yStar - 2) * (1 + Real.exp (-x)) +
        (3 / 2) * (yStar + 2) * (Real.exp (-x) + Real.exp (-x) ^ 2) - 6 * x * Real.exp (-x) := by
      field_simp [hF.ne']
    rw [hExpand]
    nlinarith [hB']
  rw [mul_comm] at htarget
  exact nonneg_of_mul_nonneg_right htarget hF

/-- The constant-in-`u` part `F(x)` is nonnegative on `[0, ∞)`. -/
lemma F_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ d6 * (Real.exp x + 1) - x := by
  have hd : 0 < d6 := d6_pos
  have hdgt : (1 / 3 : ℝ) < d6 := by
    unfold d6
    linarith [two399_div_1000_lt_yStar]
  have hsq : 0 ≤ (d6 / 2) * (x + (d6 - 1) / d6) ^ 2 := by positivity
  have hres : 0 < (3 * d6 - 1) * (d6 + 1) / (2 * d6) := by
    apply div_pos
    · apply mul_pos (by linarith) (by linarith)
    · positivity
  have hquad : 0 ≤ d6 * (2 + x + x ^ 2 / 2) - x := by
    have hid : d6 * (2 + x + x ^ 2 / 2) - x =
        (d6 / 2) * (x + (d6 - 1) / d6) ^ 2 +
          (3 * d6 - 1) * (d6 + 1) / (2 * d6) := by
      field_simp [hd.ne']
      ring
    rw [hid]
    linarith [hsq, hres]
  have hexp := exp_ge_quadratic hx
  have hmul := mul_le_mul_of_nonneg_left hexp hd.le
  nlinarith [hmul, hquad]

lemma a_ge_two_x {x : ℝ} (hx0 : 0 ≤ x) (hxt : x ≤ yStar) :
    2 * x ≤ e6 * (1 + Real.exp (-x)) - x := by
  have hle : Real.exp (-yStar) ≤ Real.exp (-x) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hle e6_pos.le
  rw [e6_mul_exp_neg_yStar] at hmul
  have hsum : d6 + e6 = 3 * yStar := d6_add_e6
  nlinarith [hmul, hsum]

lemma a_le_two_x {x : ℝ} (hxt : yStar ≤ x) :
    e6 * (1 + Real.exp (-x)) - x ≤ 2 * x := by
  have hle : Real.exp (-x) ≤ Real.exp (-yStar) :=
    Real.exp_le_exp.mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hle e6_pos.le
  rw [e6_mul_exp_neg_yStar] at hmul
  have hsum : d6 + e6 = 3 * yStar := d6_add_e6
  nlinarith [hmul, hsum]


/-- The constant-in-`u` part. -/
noncomputable def pF (x : ℝ) : ℝ := d6 * (Real.exp x + 1) - x
/-- The quadratic coefficient in `u`. -/
noncomputable def pA (x : ℝ) : ℝ := e6 * (1 + Real.exp (-x)) - x
/-- The discriminant numerator `F * A - 4 x^2`. -/
noncomputable def pP (x : ℝ) : ℝ := pF x * pA x - 4 * x ^ 2
/-- First derivative of `pP`. -/
noncomputable def pP1 (x : ℝ) : ℝ :=
  (d6 * Real.exp x - 1) * pA x + pF x * (-e6 * Real.exp (-x) - 1) - 8 * x
/-- Second derivative of `pP`. -/
noncomputable def pP2 (x : ℝ) : ℝ :=
  d6 * Real.exp x * (e6 - 2 - x) + e6 * Real.exp (-x) * (d6 + 2 - x) - 6

private lemma hasDerivAt_pF (x : ℝ) :
    HasDerivAt pF (d6 * Real.exp x - 1) x := by
  have h := (((Real.hasDerivAt_exp x).add (hasDerivAt_const x (1 : ℝ))).const_mul d6).sub
    (hasDerivAt_id x)
  convert h using 1
  · funext z
    simp [pF]
  · ring

private lemma hasDerivAt_pA (x : ℝ) :
    HasDerivAt pA (-e6 * Real.exp (-x) - 1) x := by
  have h := ((((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).const_add 1).const_mul e6).sub
    (hasDerivAt_id x)
  convert h using 1
  · funext z
    simp [pA]
  · ring

private lemma hasDerivAt_pP (x : ℝ) :
    HasDerivAt pP (pP1 x) x := by
  have h := ((hasDerivAt_pF x).mul (hasDerivAt_pA x)).sub
    (((hasDerivAt_pow 2 x).const_mul 4))
  convert h using 1
  · funext z
    simp [pP]
  · simp [pP1]
    ring

private lemma hasDerivAt_pP1 (x : ℝ) :
    HasDerivAt pP1 (pP2 x) x := by
  have hF' : HasDerivAt (fun y : ℝ => d6 * Real.exp y - 1) (d6 * Real.exp x) x := by
    have h := ((Real.hasDerivAt_exp x).const_mul d6).sub (hasDerivAt_const x (1 : ℝ))
    have heq : (fun y : ℝ => d6 * Real.exp y - 1) =ᶠ[𝓝 x]
        ((fun y : ℝ => d6 * Real.exp y) - fun _ => (1 : ℝ)) := by
      filter_upwards with z
      simp
    have h1 := h.congr_of_eventuallyEq heq
    convert h1 using 1
    ring
  have hA' : HasDerivAt (fun y : ℝ => -e6 * Real.exp (-y) - 1) (e6 * Real.exp (-x)) x := by
    have h := ((((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).const_mul (-e6)).sub
      (hasDerivAt_const x (1 : ℝ)))
    have heq : (fun y : ℝ => -e6 * Real.exp (-y) - 1) =ᶠ[𝓝 x]
        ((fun y : ℝ => -e6 * Real.exp (-y)) - fun _ => (1 : ℝ)) := by
      filter_upwards with z
      simp
    have h1 := h.congr_of_eventuallyEq heq
    convert h1 using 1
    ring
  have h := ((hF'.mul (hasDerivAt_pA x)).add ((hasDerivAt_pF x).mul hA')).sub
    ((hasDerivAt_id x).const_mul 8)
  have h2 : HasDerivAt pP1
      ((d6 * Real.exp x) * pA x + (d6 * Real.exp x - 1) * (-e6 * Real.exp (-x) - 1) +
        ((d6 * Real.exp x - 1) * (-e6 * Real.exp (-x) - 1) + pF x * (e6 * Real.exp (-x))) - 8) x := by
    convert h using 1
    · funext z
      simp [pP1]
    · ring
  convert h2 using 1
  simp [pP2, pF, pA]
  ring


/-- The polynomial lower bound for `pP2`. -/
noncomputable def qStar (x : ℝ) : ℝ :=
  d6 * (1 + x + x ^ 2 / 2) * (e6 - x - 2) +
    e6 * (1 - x + x ^ 2 / 2 - x ^ 3 / 6) * (d6 + 2 - x) - 6

lemma qStar_le_pP2 {x : ℝ} (hx0 : 0 ≤ x) (hxt : x ≤ yStar) :
    qStar x ≤ pP2 x := by
  have hc1 : 0 < e6 - x - 2 := by
    have hy : e6 - yStar - 2 = yStar / 2 + 1 := by unfold e6; ring
    linarith [two_lt_yStar]
  have hc2 : 0 < d6 + 2 - x := by
    have hy : d6 + 2 - yStar = yStar / 2 - 1 := by unfold d6; ring
    linarith [two_lt_yStar]
  have h1 := exp_ge_quadratic hx0
  have h2 := exp_neg_ge_cubic hx0
  have hm1 := mul_le_mul_of_nonneg_left h1 hc1.le
  have hm2 := mul_le_mul_of_nonneg_left h2 hc2.le
  have hd := mul_le_mul_of_nonneg_left hm1 d6_pos.le
  have he := mul_le_mul_of_nonneg_left hm2 e6_pos.le
  unfold pP2 qStar
  nlinarith [hd, he]

/-- A generic polynomial form of the Taylor lower bound, as a function of `t`. -/
noncomputable def qT (x t : ℝ) : ℝ :=
  (3 / 2) * (t - 2) * (1 + x + x ^ 2 / 2) * ((3 / 2) * (t + 2) - x - 2) +
    (3 / 2) * (t + 2) * (1 - x + x ^ 2 / 2 - x ^ 3 / 6) *
      ((3 / 2) * (t - 2) + 2 - x) - 6

lemma qStar_eq_qT (x : ℝ) : qStar x = qT x yStar := by
  unfold qStar qT d6 e6
  ring

noncomputable def qA (x : ℝ) : ℝ := 9 + 9 * x ^ 2 / 2 - 3 * x ^ 3 / 4
noncomputable def qR (x : ℝ) : ℝ :=
  x ^ 4 / 4 - 1517 * x ^ 3 / 400 + 2151 * x ^ 2 / 200 - 9 * x + 2151 / 100

lemma qT_sub_qT0 (x t : ℝ) :
    qT x t - qT x (239 / 100) =
      (t - 239 / 100) * (qR x + (qA x / 2) * (t - 239 / 100)) := by
  unfold qT qA qR
  ring

lemma qA_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 12 / 5) : 0 ≤ qA x := by
  unfold qA
  nlinarith [sq_nonneg x]

lemma qR_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 12 / 5) : 0 ≤ qR x := by
  have hX0 : 0 ≤ 5 * x / 12 := by positivity
  have hX1 : 5 * x / 12 ≤ 1 := by linarith
  have hid : qR x =
      (2151 / 100 : ℝ) * (1 - 5 * x / 12) ^ 4 +
      (4 * (1611 / 100 : ℝ)) * (5 * x / 12) * (1 - 5 * x / 12) ^ 3 +
      (6 * (52587 / 2500 : ℝ)) * (5 * x / 12) ^ 2 * (1 - 5 * x / 12) ^ 2 +
      (4 * (289719 / 12500 : ℝ)) * (5 * x / 12) ^ 3 * (1 - 5 * x / 12) +
      (221571 / 12500 : ℝ) * (5 * x / 12) ^ 4 := by
    unfold qR
    field_simp
    ring
  rw [hid]
  have h1 : 0 ≤ 1 - 5 * x / 12 := by linarith
  positivity

lemma q0_nonneg (x : ℝ) : 0 ≤ qT x (239 / 100) := by
  have hA : (0 : ℝ) < 439 / 400 := by norm_num
  have hsq : 0 ≤ (x ^ 2 + (-513763 / 175600 : ℝ) * x + 3 / 2) ^ 2 := sq_nonneg _
  have hcoef : (0 : ℝ) < 88925613431 / 28096000000 := by norm_num
  have hdisc : (0 : ℝ) < 165358068109359 / 140480000000000 := by norm_num
  have hres : 0 ≤ (1 / (4 * (88925613431 / 28096000000 : ℝ))) *
      ((2 * (88925613431 / 28096000000 : ℝ) * x + (-1900311 / 160000 : ℝ)) ^ 2 +
        165358068109359 / 140480000000000) := by positivity
  have hid : qT x (239 / 100) =
      (439 / 400 : ℝ) * (x ^ 2 + (-513763 / 175600 : ℝ) * x + 3 / 2) ^ 2 +
        (1 / (4 * (88925613431 / 28096000000 : ℝ))) *
          ((2 * (88925613431 / 28096000000 : ℝ) * x + (-1900311 / 160000 : ℝ)) ^ 2 +
            165358068109359 / 140480000000000) := by
    unfold qT
    field_simp
    ring
  rw [hid]
  nlinarith [mul_nonneg hA.le hsq, hres]


lemma qStar_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hxt : x ≤ yStar) : 0 ≤ qStar x := by
  have hx12 : x ≤ 12 / 5 := by linarith [yStar_lt_twelve_div_five]
  have htpos : (239 / 100 : ℝ) < yStar := by
    linarith [two399_div_1000_lt_yStar]
  have hdiff := qT_sub_qT0 x yStar
  have hq := qStar_eq_qT x
  have hR := qR_nonneg hx0 hx12
  have hA := qA_nonneg hx0 hx12
  have hd : 0 ≤ yStar - 239 / 100 := by linarith
  have hinside : 0 ≤ qR x + (qA x / 2) * (yStar - 239 / 100) := by
    apply add_nonneg hR
    exact mul_nonneg (div_nonneg hA (by norm_num)) hd
  have hdiffnonneg : 0 ≤ qT x yStar - qT x (239 / 100) := by
    rw [hdiff]
    exact mul_nonneg hd hinside
  have h0 := q0_nonneg x
  have hq' : qT x (239 / 100) ≤ qT x yStar := by linarith
  linarith [hq, hq', h0]

lemma pP2_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hxt : x ≤ yStar) : 0 ≤ pP2 x := by
  have h1 := qStar_le_pP2 hx0 hxt
  have h2 := qStar_nonneg hx0 hxt
  linarith

lemma pF_yStar : pF yStar = 2 * yStar := by
  unfold pF
  have h := d6_mul_exp_yStar
  have hsum := d6_add_e6
  nlinarith [h, hsum]

lemma pA_yStar : pA yStar = 2 * yStar := by
  unfold pA
  have h := e6_mul_exp_neg_yStar
  have hsum := d6_add_e6
  nlinarith [h, hsum]

lemma pP_yStar : pP yStar = 0 := by
  unfold pP
  rw [pF_yStar, pA_yStar]
  ring

lemma pP1_yStar : pP1 yStar = 0 := by
  unfold pP1
  have hneg : -e6 * Real.exp (-yStar) = -d6 := by
    calc -e6 * Real.exp (-yStar) = -(e6 * Real.exp (-yStar)) := by ring
      _ = -d6 := by rw [e6_mul_exp_neg_yStar]
  rw [d6_mul_exp_yStar, hneg, pF_yStar, pA_yStar]
  have hse : e6 - d6 = 6 := by unfold d6 e6; ring
  have hreshape : (e6 - 1) * (2 * yStar) + 2 * yStar * (-d6 - 1) - 8 * yStar =
      2 * yStar * (e6 - d6 - 6) := by ring
  rw [hreshape, hse]
  ring

lemma pP1_nonpos {x : ℝ} (hx0 : 0 ≤ x) (hxt : x ≤ yStar) : pP1 x ≤ 0 := by
  have hcont : Continuous pP1 :=
    continuous_iff_continuousAt.mpr (fun y => (hasDerivAt_pP1 y).continuousAt)
  have hmono : MonotoneOn pP1 (Set.Icc 0 yStar) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 yStar)
    · exact hcont.continuousOn
    · intro y _
      exact (hasDerivAt_pP1 y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hasDerivAt_pP1 y).deriv]
      rw [interior_Icc] at hy
      exact pP2_nonneg hy.1.le hy.2.le
  have hxmem : x ∈ Set.Icc (0 : ℝ) yStar := ⟨hx0, hxt⟩
  have htmem : yStar ∈ Set.Icc (0 : ℝ) yStar :=
    ⟨by linarith [two_lt_yStar], le_rfl⟩
  have h := hmono hxmem htmem hxt
  rwa [pP1_yStar] at h

lemma pP_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hxt : x ≤ yStar) : 0 ≤ pP x := by
  have hcont : Continuous pP :=
    continuous_iff_continuousAt.mpr (fun y => (hasDerivAt_pP y).continuousAt)
  have hanti : AntitoneOn pP (Set.Icc 0 yStar) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 yStar)
    · exact hcont.continuousOn
    · intro y _
      exact (hasDerivAt_pP y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hasDerivAt_pP y).deriv]
      rw [interior_Icc] at hy
      exact pP1_nonpos hy.1.le hy.2.le
  have hxmem : x ∈ Set.Icc (0 : ℝ) yStar := ⟨hx0, hxt⟩
  have htmem : yStar ∈ Set.Icc (0 : ℝ) yStar :=
    ⟨by linarith [two_lt_yStar], le_rfl⟩
  have h := hanti hxmem htmem hxt
  rwa [pP_yStar] at h


/-- The sharp two-variable certificate. -/
noncomputable def cert (x u : ℝ) : ℝ :=
  d6 * (Real.exp x + 1) + e6 * u ^ 2 * (1 + Real.exp (-x)) -
    x * (1 + u ^ 2 + 4 * u)

lemma cert_eq_quad (x u : ℝ) :
    cert x u = pF x + pA x * u ^ 2 - 4 * x * u := by
  unfold cert pF pA
  ring

lemma cert_nonneg {x u : ℝ} (hx0 : 0 ≤ x) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ cert x u := by
  by_cases hxt : x ≤ yStar
  · have hpa : 2 * x ≤ pA x := a_ge_two_x hx0 hxt
    have hpa_pos : 0 < pA x := by
      by_cases hxeq : x = 0
      · subst x
        have he := e6_pos
        simp [pA]
        linarith
      · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxeq)
        linarith
    have hP : 0 ≤ pP x := pP_nonneg hx0 hxt
    have hsq : 0 ≤ pA x * (u - 2 * x / pA x) ^ 2 := by
      apply mul_nonneg hpa_pos.le
      positivity
    have hid : cert x u = pA x * (u - 2 * x / pA x) ^ 2 + pP x / pA x := by
      rw [cert_eq_quad]
      unfold pP
      field_simp [hpa_pos.ne']
      ring
    rw [hid]
    exact add_nonneg hsq (div_nonneg hP hpa_pos.le)
  · have hxge : yStar ≤ x := le_of_not_ge hxt
    have hpa_le : pA x ≤ 2 * x := a_le_two_x hxge
    have hc1 : 0 ≤ cert x 1 := by
      have h := endpoint_nonneg hx0
      rw [cert_eq_quad]
      unfold pF pA
      linarith
    have hcmp : cert x 1 ≤ cert x u := by
      rw [cert_eq_quad, cert_eq_quad]
      have hdiff : (pF x + pA x * 1 ^ 2 - 4 * x * 1) - (pF x + pA x * u ^ 2 - 4 * x * u) =
          (1 - u) * (pA x * (1 + u) - 4 * x) := by ring
      have hbracket : pA x * (1 + u) - 4 * x ≤ 0 := by
        have h1u : 0 ≤ 1 + u := by linarith
        have hmul := mul_le_mul_of_nonneg_right hpa_le h1u
        have hux : 1 + u ≤ 2 := by linarith
        have hmul2 := mul_le_mul_of_nonneg_left hux hx0
        nlinarith [hmul, hmul2]
      have hfac : 0 ≤ 1 - u := by linarith
      have : 0 ≤ (pF x + pA x * u ^ 2 - 4 * x * u) - (pF x + pA x * 1 ^ 2 - 4 * x * 1) := by
        have := mul_nonneg hfac (neg_nonneg.mpr hbracket)
        nlinarith [hdiff]
      linarith
    linarith


lemma pairU_sub_one_le_starDelta {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) :
    pairU t w - 1 ≤ (yStar - 2) / 4 := by
  let x : ℝ := -t * Real.log w
  let u : ℝ := Real.sqrt w
  have hlog : Real.log w ≤ 0 := Real.log_nonpos hw.le hw1
  have hx : 0 ≤ x := by
    dsimp [x]
    nlinarith [mul_nonneg ht.le (neg_nonneg.2 hlog)]
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := by
    have hn := Real.sqrt_nonneg w
    dsimp [u] at hn ⊢
    nlinarith [Real.sq_sqrt hw.le]
  have husq : u ^ 2 = w := Real.sq_sqrt hw.le
  have hpow : w ^ t = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos hw]
    dsimp [x]
    congr 1
    ring
  have hmean := three_mul_one_sub_le_logMeanUpper_mul_neg_log hw hw1
  have hmulmean := mul_le_mul_of_nonneg_left hmean (show 0 ≤ t / 3 by positivity)
  have hyx : t * (1 - w) ≤ logMeanUpper w * x := by
    calc
      t * (1 - w) = t / 3 * (3 * (1 - w)) := by ring
      _ ≤ t / 3 * (3 * logMeanUpper w * (-Real.log w)) := hmulmean
      _ = logMeanUpper w * x := by dsimp [x]; ring
  have hq : logMeanUpper w = (1 + u ^ 2 + 4 * u) / 6 := by
    dsimp [logMeanUpper, u]
    rw [Real.sq_sqrt hw.le]
    ring
  rw [hq] at hyx
  have hyx' : 6 * (t * (1 - w)) ≤ (1 + u ^ 2 + 4 * u) * x := by
    nlinarith [hyx]
  have hcert := cert_nonneg hx hu hu1
  have hcert' : (1 + u ^ 2 + 4 * u) * x ≤
      d6 * (Real.exp x + 1) + e6 * u ^ 2 * (1 + Real.exp (-x)) := by
    unfold cert at hcert
    nlinarith [hcert]
  let A := w ^ t
  have hApos : 0 < A := Real.rpow_pos_of_pos hw t
  have hAexpneg : A = Real.exp (-x) := hpow
  have hAx : A * Real.exp x = 1 := by
    rw [hAexpneg, ← Real.exp_add]
    have : -x + x = 0 := by ring
    rw [this, Real.exp_zero]
  have hAne : A ≠ 0 := hApos.ne'
  have hRHS : A * (d6 * (Real.exp x + 1) + e6 * u ^ 2 * (1 + Real.exp (-x))) =
      6 * ((1 + A) * (1 + w * A) * ((yStar - 2) / 4) + A * w * (1 + A)) := by
    have hex : Real.exp (-x) = A := hAexpneg.symm
    have hinv : Real.exp x = A⁻¹ := eq_inv_of_mul_eq_one_right hAx
    rw [hex, hinv]
    have hwA : w = u ^ 2 := husq.symm
    unfold d6 e6
    rw [hwA]
    field_simp [hAne]
    ring
  have key6 : 6 * A * (t * (1 - w)) ≤
      6 * ((1 + A) * (1 + w * A) * ((yStar - 2) / 4) + A * w * (1 + A)) := by
    calc
      6 * A * (t * (1 - w)) = A * (6 * (t * (1 - w))) := by ring
      _ ≤ A * ((1 + u ^ 2 + 4 * u) * x) := mul_le_mul_of_nonneg_left hyx' hApos.le
      _ ≤ A * (d6 * (Real.exp x + 1) + e6 * u ^ 2 * (1 + Real.exp (-x))) :=
        mul_le_mul_of_nonneg_left hcert' hApos.le
      _ = 6 * ((1 + A) * (1 + w * A) * ((yStar - 2) / 4) + A * w * (1 + A)) := hRHS
  have key : A * (t * (1 - w)) ≤
      (1 + A) * (1 + w * A) * ((yStar - 2) / 4) + A * w * (1 + A) := by
    linarith [key6]
  have hD : 0 < (1 + A) * (1 + w * A) := by positivity
  rw [RationalCap.pairU_sub_one_eq_quotient hw]
  change A * (t * (1 - w) - w * (1 + A)) / ((1 + A) * (1 + w * A)) ≤ (yStar - 2) / 4
  rw [div_le_iff₀ hD]
  have hnum : A * (t * (1 - w) - w * (1 + A)) ≤
      (yStar - 2) / 4 * ((1 + A) * (1 + w * A)) := by
    have h' := key
    nlinarith [h']
  linarith [hnum]

lemma pairU_sub_one_lt_starDelta {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hwlt : w < 1) :
    pairU t w - 1 < (yStar - 2) / 4 := by
  let x : ℝ := -t * Real.log w
  let u : ℝ := Real.sqrt w
  have hlog : Real.log w ≤ 0 := Real.log_nonpos hw.le hwlt.le
  have hx : 0 ≤ x := by
    dsimp [x]
    nlinarith [mul_nonneg ht.le (neg_nonneg.2 hlog)]
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hu1 : u ≤ 1 := by
    have hn := Real.sqrt_nonneg w
    dsimp [u] at hn ⊢
    nlinarith [Real.sq_sqrt hw.le]
  have husq : u ^ 2 = w := Real.sq_sqrt hw.le
  have hpow : w ^ t = Real.exp (-x) := by
    rw [Real.rpow_def_of_pos hw]
    dsimp [x]
    congr 1
    ring
  have hmean := SafeAgents.Rough.StrictCap.three_mul_one_sub_lt_logMeanUpper_mul_neg_log hw hwlt
  have hmulmean := mul_lt_mul_of_pos_left hmean (show 0 < t / 3 by positivity)
  have hyx : t * (1 - w) < logMeanUpper w * x := by
    calc
      t * (1 - w) = t / 3 * (3 * (1 - w)) := by ring
      _ < t / 3 * (3 * logMeanUpper w * (-Real.log w)) := hmulmean
      _ = logMeanUpper w * x := by dsimp [x]; ring
  have hq : logMeanUpper w = (1 + u ^ 2 + 4 * u) / 6 := by
    dsimp [logMeanUpper, u]
    rw [Real.sq_sqrt hw.le]
    ring
  rw [hq] at hyx
  have hyx' : 6 * (t * (1 - w)) < (1 + u ^ 2 + 4 * u) * x := by
    nlinarith [hyx]
  have hcert := cert_nonneg hx hu hu1
  have hcert' : (1 + u ^ 2 + 4 * u) * x ≤
      d6 * (Real.exp x + 1) + e6 * u ^ 2 * (1 + Real.exp (-x)) := by
    unfold cert at hcert
    nlinarith [hcert]
  let A := w ^ t
  have hApos : 0 < A := Real.rpow_pos_of_pos hw t
  have hAexpneg : A = Real.exp (-x) := hpow
  have hAx : A * Real.exp x = 1 := by
    rw [hAexpneg, ← Real.exp_add]
    have : -x + x = 0 := by ring
    rw [this, Real.exp_zero]
  have hAne : A ≠ 0 := hApos.ne'
  have hRHS : A * (d6 * (Real.exp x + 1) + e6 * u ^ 2 * (1 + Real.exp (-x))) =
      6 * ((1 + A) * (1 + w * A) * ((yStar - 2) / 4) + A * w * (1 + A)) := by
    have hex : Real.exp (-x) = A := hAexpneg.symm
    have hinv : Real.exp x = A⁻¹ := eq_inv_of_mul_eq_one_right hAx
    rw [hex, hinv]
    have hwA : w = u ^ 2 := husq.symm
    unfold d6 e6
    rw [hwA]
    field_simp [hAne]
    ring
  have key6 : 6 * A * (t * (1 - w)) <
      6 * ((1 + A) * (1 + w * A) * ((yStar - 2) / 4) + A * w * (1 + A)) := by
    calc
      6 * A * (t * (1 - w)) = A * (6 * (t * (1 - w))) := by ring
      _ < A * ((1 + u ^ 2 + 4 * u) * x) := mul_lt_mul_of_pos_left hyx' hApos
      _ ≤ A * (d6 * (Real.exp x + 1) + e6 * u ^ 2 * (1 + Real.exp (-x))) :=
        mul_le_mul_of_nonneg_left hcert' hApos.le
      _ = 6 * ((1 + A) * (1 + w * A) * ((yStar - 2) / 4) + A * w * (1 + A)) := hRHS
  have key : A * (t * (1 - w)) <
      (1 + A) * (1 + w * A) * ((yStar - 2) / 4) + A * w * (1 + A) := by
    linarith [key6]
  have hD : 0 < (1 + A) * (1 + w * A) := by positivity
  rw [RationalCap.pairU_sub_one_eq_quotient hw]
  change A * (t * (1 - w) - w * (1 + A)) / ((1 + A) * (1 + w * A)) < (yStar - 2) / 4
  rw [div_lt_iff₀ hD]
  have hnum : A * (t * (1 - w) - w * (1 + A)) <
      (yStar - 2) / 4 * ((1 + A) * (1 + w * A)) := by
    nlinarith [key]
  linarith [hnum]

/-- Strict exact cap away from the degenerate boundary `w = 1`. -/
theorem pairValue_lt_yStar_half_exact {t w : ℝ} (ht : 0 < t) (hw : 0 < w)
    (hw1 : w ≤ 1) : pairValue t w < yStar / 2 := by
  by_cases hweq : w = 1
  · subst w
    rw [pairValue_one]
    linarith [two_lt_yStar]
  · have hwlt : w < 1 := lt_of_le_of_ne hw1 hweq
    rw [BoundaryLayer.pairValue_lt_yStar_half_iff ht hw hw1]
    have h := pairU_sub_one_lt_starDelta ht hw hwlt
    linarith

/-- The sharp value is not attained by any admissible pair. -/
theorem yStar_half_notMem_pairValueSet : yStar / 2 ∉ PairValueSet := by
  rintro ⟨t, w, ht, hw, hw1, hval⟩
  exact (lt_irrefl _) (hval ▸ pairValue_lt_yStar_half_exact ht hw hw1)

/-- The sharp one-sided cap `pairU t w ≤ (yStar + 2) / 4`. -/
theorem pairU_le_sharp {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairU t w ≤ (yStar + 2) / 4 := by
  have h := pairU_sub_one_le_starDelta ht hw hw1
  linarith

/-- **The exact two-action scalar cap** `pairValue t w ≤ yStar / 2`. -/
theorem pairValue_le_yStar_half {t w : ℝ} (ht : 0 < t) (hw : 0 < w) (hw1 : w ≤ 1) :
    pairValue t w ≤ yStar / 2 := by
  rw [BoundaryLayer.pairValue_le_yStar_half_iff ht hw hw1]
  exact pairU_le_sharp ht hw hw1

/-- **The exact scalar supremum** `sSup PairValueSet = yStar / 2`. -/
theorem sSup_pairValueSet_eq : sSup PairValueSet = yStar / 2 := by
  apply le_antisymm
  · apply csSup_le (s := PairValueSet) ⟨pairValue (tSeq 0) (wSeq 0), pairValueSeq_mem 0⟩
    rintro v ⟨t, w, ht, hw, hw1, rfl⟩
    exact pairValue_le_yStar_half ht hw hw1
  · exact yStar_half_le_sSup_pairValueSet

/-- The exact supremum in the two-coefficient coordinates. -/
theorem sSup_twoCoeffValueSet_eq : sSup TwoCoeffValueSet = yStar / 2 := by
  rw [← sSup_pairValueSet_eq_sSup_twoCoeffValueSet]
  exact sSup_pairValueSet_eq


/-- The unconditional exact scalar cap hypothesis of `RoughExactCollapse`. -/
theorem exactCap : SafeAgents.Rough.ExactCollapse.ExactCap := by
  intro t w ht hw hw1
  exact pairValue_le_yStar_half ht hw hw1

/-- **Unconditional exact least two-action bounds for `β ≥ (yStar - 2)/4`.** -/
theorem leastInf_two_eq_selfPace_of_high_of_root_threshold_le
    {m : MetricPar} {ε₀ : ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr)
    (hregime : m.η * (1 + m.β) ≤ m.β) (h0 : 0 ≤ ε₀)
    (hβlarge : (yStar - 2) / 4 ≤ m.β) :
    SafeAgents.Rough.LeastInfimum.leastLevelBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) ∧
      SafeAgents.Rough.LeastInfimum.leastPowerBound m 2 ε₀ =
        (fun n => (1 + 2 * m.β) ^ n * ε₀) :=
  SafeAgents.Rough.ExactCollapse.leastInf_two_eq_selfPace_of_high_of_root_threshold_le
    hζ hξ hη hβ hp₀ hω hregime h0 hβlarge exactCap


/-- The exact cap in the ordered two-coefficient coordinates. -/
theorem twoCoeffValue_le_yStar_half {s x y : ℝ} (hs : 1 ≤ s) (hx : 0 < x) (hy : 0 < y) :
    twoCoeffValue s x y ≤ yStar / 2 :=
  (pairValue_upper_bound_iff_twoCoeffValue_upper_bound (yStar / 2)).mp
    (fun t w ht hw hw1 => pairValue_le_yStar_half ht hw hw1) s x y hs hx hy

/-- The sharp value is not attained in the two-coefficient coordinates either. -/
theorem yStar_half_notMem_twoCoeffValueSet : yStar / 2 ∉ TwoCoeffValueSet := by
  rw [← pairValueSet_eq_twoCoeffValueSet]
  exact yStar_half_notMem_pairValueSet

end SafeAgents.Rough.ExactCap


