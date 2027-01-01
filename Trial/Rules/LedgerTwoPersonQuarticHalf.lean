import Trial.Rules.LedgerTwoPersonQuadraticThree

/-!
# Quartic horizon-three certificate at the centred half-state

This file has two parts.

* A parameter-independent reduction layer: for any majorant `M` and any baseline
  mean `μ`, the lottery average of `M` applied to the two continuation
  half-differences is the shifted two-point average
  `p * M (μ + (1 - p) * d) + (1 - p) * M (μ - p * d)`.  A uniform bound on
  this action average of the exact horizon-two formula gives the horizon-three
  value bound.
* The instantiation at `(1/2, -1/2)`: the quartic majorant is valid on
  every reachable continuation, its shifted two-point average is at most
  `47 / 60`, and therefore `value 1 3 (1/2, -1/2) ≤ 47 / 60` and
  `radialValue 1 3 (1/2) ≤ 47 / 60`.

The final section records that the quartic-average bound `47 / 60` is attained
by a valid offer, so that this certificate cannot be improved without changing
the pointwise majorant.
-/

namespace SafeAgents.Ledger.TwoPersonQuarticHalf

open Finset SafeAgents.Ledger SafeAgents.Ledger.TwoPersonOffers
  SafeAgents.Ledger.TwoPersonValue SafeAgents.Ledger.TwoPersonValue.SqrtHalf
  SafeAgents.Ledger.TwoPersonMetric SafeAgents.Ledger.TwoPersonHorizonTwoGeneral
  SafeAgents.Ledger.TwoPersonDeficitBound

/-! ## The quartic majorant and its offer average -/

/-- The polynomial majorant used for the unit-gain horizon-two formula. -/
noncomputable def quarticMajorant (x : ℝ) : ℝ :=
  11 / 20 + 7 / 15 * x ^ 2 * (x ^ 2 - 2 * x + 2)

/-- The linear expression remaining after moving the square root to one side. -/
noncomputable def quarticRemainder (x : ℝ) : ℝ :=
  4 - x - quarticMajorant x

/-- Nonnegativity of `quarticRemainder` on `[0,1]`, in Bernstein form. -/
lemma quarticRemainder_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ quarticRemainder x := by
  have hx1' : 0 ≤ 1 - x := by linarith
  rw [show quarticRemainder x =
      69 / 20 * (1 - x) ^ 4 + 64 / 5 * x * (1 - x) ^ 3 +
      503 / 30 * x ^ 2 * (1 - x) ^ 2 + 148 / 15 * x ^ 3 * (1 - x) +
      119 / 60 * x ^ 4 by
    dsimp only [quarticRemainder, quarticMajorant]
    ring]
  positivity

/-- The squared square-root comparison on `[0,1]`. -/
lemma quartic_sqrt_sq_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ 4 * (3 - 2 * x) - (quarticRemainder x) ^ 2 := by
  have hx1' : 0 ≤ 1 - x := by linarith
  rw [show 4 * (3 - 2 * x) - (quarticRemainder x) ^ 2 =
      39 / 400 * (1 - x) ^ 14 + 53 / 200 * x * (1 - x) ^ 13 +
      1 / 80 * x ^ 2 * (1 - x) ^ 12 + 1999 / 300 * x ^ 3 * (1 - x) ^ 11 +
      197567 / 3600 * x ^ 4 * (1 - x) ^ 10 +
      344867 / 1800 * x ^ 5 * (1 - x) ^ 9 +
      1420309 / 3600 * x ^ 6 * (1 - x) ^ 8 +
      26811 / 50 * x ^ 7 * (1 - x) ^ 7 +
      1815781 / 3600 * x ^ 8 * (1 - x) ^ 6 +
      601123 / 1800 * x ^ 9 * (1 - x) ^ 5 +
      186181 / 1200 * x ^ 10 * (1 - x) ^ 4 +
      1781 / 36 * x ^ 11 * (1 - x) ^ 3 +
      37117 / 3600 * x ^ 12 * (1 - x) ^ 2 +
      2269 / 1800 * x ^ 13 * (1 - x) + 239 / 3600 * x ^ 14 by
    dsimp only [quarticRemainder, quarticMajorant]
    ring]
  positivity

/-- The saturated branch is below the quartic; indeed this holds for every `x`. -/
lemma self_le_quarticMajorant (x : ℝ) : x ≤ quarticMajorant x := by
  have h₁ : 0 ≤ 7 / 15 * x ^ 2 * (x - 1) ^ 2 := by positivity
  have h₂ : 0 ≤ 7 / 15 * (x - 15 / 14) ^ 2 := by positivity
  dsimp only [quarticMajorant]
  nlinarith

/-- On the nonnegative nonsaturated branch, the quartic majorizes the exact
horizon-two formula. -/
lemma unitTwo_le_quarticMajorant {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    4 - x - 2 * Real.sqrt (3 - 2 * x) ≤ quarticMajorant x := by
  have hR := quarticRemainder_nonneg hx0 hx1
  have hD := quartic_sqrt_sq_nonneg hx0 hx1
  have hs0 : 0 ≤ 3 - 2 * x := by linarith
  have hsqrt : quarticRemainder x / 2 ≤ Real.sqrt (3 - 2 * x) := by
    apply (Real.le_sqrt (by linarith) hs0).2
    dsimp only [quarticRemainder] at hD ⊢
    nlinarith
  dsimp only [quarticRemainder] at hsqrt
  linarith

/-- The quartic is larger at a nonnegative number than at its negative. -/
lemma quarticMajorant_neg_le {x : ℝ} (hx : 0 ≤ x) :
    quarticMajorant x ≤ quarticMajorant (-x) := by
  have h : 0 ≤ 28 / 15 * x ^ 3 := by positivity
  dsimp only [quarticMajorant]
  nlinarith

/-- The exact unit-gain horizon-two formula is below the quartic throughout the
interval containing both continuations at `h = 1/2`. -/
lemma radialTwoFormula_le_quarticMajorant {x : ℝ}
    (hxlo : -1 / 2 ≤ x) (hxhi : x ≤ 3 / 2) :
    radialTwoFormula 1 x ≤ quarticMajorant x := by
  have hu0 : 0 ≤ |x| := abs_nonneg x
  have huhi : |x| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, hxhi⟩
  have hmajor : radialTwoFormula 1 |x| ≤ quarticMajorant |x| := by
    unfold radialTwoFormula
    rw [abs_abs]
    split_ifs with hu
    · norm_num only [mul_one, div_one]
      exact unitTwo_le_quarticMajorant hu0 hu
    · exact self_le_quarticMajorant |x|
  by_cases hx : 0 ≤ x
  · rwa [abs_of_nonneg hx] at hmajor
  · have hx' : x ≤ 0 := le_of_not_ge hx
    rw [abs_of_nonpos hx'] at hmajor
    calc
      radialTwoFormula 1 x = radialTwoFormula 1 (-x) := (radialTwoFormula_neg 1 x).symm
      _ ≤ quarticMajorant (-x) := hmajor
      _ ≤ quarticMajorant x := by
        simpa using quarticMajorant_neg_le (x := -x) (neg_nonneg.mpr hx')

/-- The quartic average over the two continuations, parameterized by the
probability of `true` and their half-difference increment. -/
noncomputable def quarticOfferAvg (p d : ℝ) : ℝ :=
  p * quarticMajorant (1 / 2 + (1 - p) * d) +
    (1 - p) * quarticMajorant (1 / 2 - p * d)

/-- In terms of `u = p(1-p)` and `r = d²`, the quartic average is only
quadratic in each of those variables. -/
lemma quarticOfferAvg_eq (p d : ℝ) :
    quarticOfferAvg p d =
      167 / 240 + 7 / 30 * (p * (1 - p)) * d ^ 2 +
        (7 / 15 * (p * (1 - p)) - 7 / 5 * (p * (1 - p)) ^ 2) * (d ^ 2) ^ 2 := by
  dsimp only [quarticOfferAvg, quarticMajorant]
  ring

/-- The exact quartic offer average is at most `47/60`. -/
lemma quarticOfferAvg_le {p d : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hd : |d| ≤ 1) : quarticOfferAvg p d ≤ 47 / 60 := by
  let u := p * (1 - p)
  let r := d ^ 2
  have hu0 : 0 ≤ u := mul_nonneg hp0 (by linarith)
  have hu1 : u ≤ 1 / 4 := by
    dsimp only [u]
    nlinarith [sq_nonneg (p - 1 / 2)]
  have hr0 : 0 ≤ r := by dsimp only [r]; positivity
  have hr1 : r ≤ 1 := by
    have hd' := abs_le.mp hd
    dsimp only [r]
    nlinarith [mul_nonneg (show 0 ≤ 1 - d by linarith)
      (show 0 ≤ 1 + d by linarith)]
  have hbracket : 0 ≤ 3 + 2 * r - 6 * u * (1 + r) := by
    have hprod : 0 ≤ (1 - 4 * u) * (1 + r) :=
      mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hfirst : 0 ≤ 7 / 80 * (1 - 4 * u) ^ 2 := by positivity
  have hsecond : 0 ≤ 7 / 30 * u * (1 - r) * (3 + 2 * r - 6 * u * (1 + r)) := by
    apply mul_nonneg _ hbracket
    exact mul_nonneg (mul_nonneg (by norm_num) hu0) (sub_nonneg.mpr hr1)
  have hid : 47 / 60 - quarticOfferAvg p d =
      7 / 80 * (1 - 4 * u) ^ 2 +
        7 / 30 * u * (1 - r) * (3 + 2 * r - 6 * u * (1 + r)) := by
    rw [quarticOfferAvg_eq]
    dsimp only [u, r]
    ring
  have hnon : 0 ≤ 47 / 60 - quarticOfferAvg p d := by
    rw [hid]
    exact add_nonneg hfirst hsecond
  linarith

/-! ## Parameter-independent reduction layer -/

/-- Pointwise domination passes to lot averages. -/
lemma actionAvg_le_of_forall {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G)
    (f g : Bool → ℝ) (h : ∀ a, f a ≤ g a) :
    actionAvg o f ≤ actionAvg o g := by
  unfold actionAvg
  exact add_le_add
    (mul_le_mul_of_nonneg_left (h true) (ho.law.1 true))
    (mul_le_mul_of_nonneg_left (h false) (ho.law.1 false))

/-- The two-point average of an arbitrary majorant `M` around a baseline mean
`μ`, with action probability `p` and half-difference increment `d`. -/
noncomputable def shiftedMajorantAvg (M : ℝ → ℝ) (μ p d : ℝ) : ℝ :=
  p * M (μ + (1 - p) * d) + (1 - p) * M (μ - p * d)

/-- For every state and every valid offer, the lot average of any function of
the continuation half-difference is a mean-preserving two-point average. -/
lemma actionAvg_majorant_eq_shiftedMajorantAvg (M : ℝ → ℝ)
    {G : ℝ} {o : Offer Bool Bool} (ho : o.Within G) (D : ℝ × ℝ) :
    actionAvg o (fun a => M (halfDiff (move D o a))) =
      shiftedMajorantAvg M (halfDiff D) (o.lot true)
        (halfDiff (move D o true) - halfDiff (move D o false)) := by
  let p := o.lot true
  let q := o.lot false
  let xt := halfDiff (move D o true)
  let xf := halfDiff (move D o false)
  let μ := halfDiff D
  let d := xt - xf
  have hpq : p + q = 1 := by
    dsimp only [p, q]
    simpa only [Fintype.sum_bool] using ho.law.2
  have havg := actionAvg_halfDiff_move (G := G) ho D
  have hmean : p * xt + q * xf = μ := by
    simpa only [actionAvg, p, q, xt, xf, μ] using havg
  have hq : q = 1 - p := by linarith
  have hxt : xt = μ + (1 - p) * d := by
    rw [hq] at hmean
    linear_combination hmean
  have hxf : xf = μ - p * d := by
    rw [hq] at hmean
    linear_combination hmean
  unfold actionAvg shiftedMajorantAvg
  change p * M xt + q * M xf = p * M (μ + (1 - p) * d) + (1 - p) * M (μ - p * d)
  rw [hxt, hxf, hq]

/-- Instantiating the shifted average at mean `1/2` recovers the quartic offer
average. -/
lemma shiftedMajorantAvg_half_quartic (p d : ℝ) :
    shiftedMajorantAvg quarticMajorant (1 / 2) p d = quarticOfferAvg p d := by
  simp only [shiftedMajorantAvg, quarticOfferAvg]

/-- A uniform action-average bound on valid offers gives a horizon-three value
bound with the baseline midpoint added. -/
lemma value_three_le_of_actionAvg_radialTwo {G C : ℝ} (hG : 0 < G)
    (D : ℝ × ℝ)
    (h : ∀ o : Offer Bool Bool, o.Within G →
      actionAvg o (fun a => radialTwoFormula G (halfDiff (move D o a))) ≤ C) :
    value G 3 D ≤ mid D + C := by
  change sSup (nextValues G (value G 2) D) ≤ mid D + C
  apply csSup_le (nextValues_nonempty hG.le _ _)
  rintro x ⟨o, ho, rfl⟩
  have hmin : min (value G 2 (move D o false)) (value G 2 (move D o true)) ≤
      actionAvg o (fun a => value G 2 (move D o a)) := by
    simpa only [actionAvg, min_comm] using
      (min_le_actionAvg ho (fun a => value G 2 (move D o a)))
  refine hmin.trans ?_
  simp_rw [value_two_eq hG]
  rw [actionAvg_add, actionAvg_mid_move ho]
  exact add_le_add le_rfl (h o ho)

/-- The same reduction on the centred line. -/
lemma radialValue_three_le_of_actionAvg_radialTwo {G C : ℝ} (hG : 0 < G)
    (h : ℝ)
    (H : ∀ o : Offer Bool Bool, o.Within G →
      actionAvg o (fun a => radialTwoFormula G (halfDiff (move (h, -h) o a))) ≤ C) :
    radialValue G 3 h ≤ C := by
  have H' := value_three_le_of_actionAvg_radialTwo hG (h, -h) H
  simpa [radialValue, mid] using H'

/-! ## Instantiation at `(1 / 2, -1 / 2)` -/

/-- Both continuation half-differences at the centred half-state lie in
`[-1/2, 3/2]`, the interval on which the quartic majorizes the exact
horizon-two formula. -/
lemma radialTwo_half_le_quarticMajorant {o : Offer Bool Bool} (ho : o.Within 1)
    (a : Bool) :
    radialTwoFormula 1 (halfDiff (move (1 / 2, -1 / 2) o a)) ≤
      quarticMajorant (halfDiff (move (1 / 2, -1 / 2) o a)) := by
  have h := abs_halfDiff_move_sub_le (o := o) ho ((1 / 2, -1 / 2) : ℝ × ℝ) a
  have hD : halfDiff ((1 / 2, -1 / 2) : ℝ × ℝ) = 1 / 2 := by
    norm_num [halfDiff]
  rw [hD, abs_le] at h
  exact radialTwoFormula_le_quarticMajorant (by linarith [h.1]) (by linarith [h.2])

/-- At the centred half-state, the lot average of the quartic majorant is
exactly `quarticOfferAvg` for the lottery probability of `true` and the
half-difference increment. -/
lemma actionAvg_quarticMajorant_half_eq_quarticOfferAvg
    {o : Offer Bool Bool} (ho : o.Within 1) :
    actionAvg o
        (fun a => quarticMajorant (halfDiff (move (1 / 2, -1 / 2) o a))) =
      quarticOfferAvg (o.lot true)
        (halfDiff (move (1 / 2, -1 / 2) o true) -
          halfDiff (move (1 / 2, -1 / 2) o false)) := by
  rw [actionAvg_majorant_eq_shiftedMajorantAvg quarticMajorant ho]
  have hD : halfDiff ((1 / 2, -1 / 2) : ℝ × ℝ) = 1 / 2 := by
    norm_num [halfDiff]
  rw [hD, shiftedMajorantAvg_half_quartic]

/-- Every valid offer has horizon-two action average at most `47 / 60` at the
centred half-state. -/
lemma actionAvg_radialTwo_half_le_47_60 {o : Offer Bool Bool} (ho : o.Within 1) :
    actionAvg o
        (fun a => radialTwoFormula 1 (halfDiff (move (1 / 2, -1 / 2) o a))) ≤
      47 / 60 := by
  have hpoint := radialTwo_half_le_quarticMajorant ho
  have havg := actionAvg_le_of_forall (G := 1) ho
    (fun a => radialTwoFormula 1 (halfDiff (move (1 / 2, -1 / 2) o a)))
    (fun a => quarticMajorant (halfDiff (move (1 / 2, -1 / 2) o a))) hpoint
  refine havg.trans ?_
  rw [actionAvg_quarticMajorant_half_eq_quarticOfferAvg ho]
  apply quarticOfferAvg_le
  · exact ho.law.1 true
  · linarith [ho.law.1 false, lot_sum ho]
  · exact halfDiff_move_range (G := 1) ho ((1 / 2, -1 / 2) : ℝ × ℝ)

/-- The actual horizon-three value at `(1 / 2, -1 / 2)` is at most `47 / 60`. -/
theorem value_three_half_le_47_60 :
    value 1 3 ((1 / 2, -1 / 2) : ℝ × ℝ) ≤ 47 / 60 := by
  have H := value_three_le_of_actionAvg_radialTwo
    (G := 1) (C := 47 / 60) (by norm_num) ((1 / 2, -1 / 2) : ℝ × ℝ)
    (fun o ho => actionAvg_radialTwo_half_le_47_60 ho)
  have hmid : mid ((1 / 2, -1 / 2) : ℝ × ℝ) = 0 := by
    norm_num [mid]
  rw [hmid, zero_add] at H
  exact H

/-- The horizon-three radial value at `h = 1 / 2` is at most `47 / 60`. -/
theorem radialValue_three_half_le_47_60 :
    radialValue 1 3 (1 / 2) ≤ 47 / 60 := by
  simpa only [radialValue, neg_div] using value_three_half_le_47_60

/-- This strictly improves the repository's `113 / 144` upper bound. -/
theorem radialValue_three_half_lt_113_144 :
    radialValue 1 3 (1 / 2) < 113 / 144 :=
  lt_of_le_of_lt radialValue_three_half_le_47_60 (by norm_num)

/-! ## Sharpness of the quartic-average constant `47 / 60` -/

/-- The fair cross offer: action `true` gives person `false` the unit gain and
action `false` gives person `true` the unit gain. -/
noncomputable def crossOffer : Offer Bool Bool where
  lot _ := 1 / 2
  gain a j := if a = j then 0 else 1

lemma crossOffer_within : crossOffer.Within 1 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro a
    norm_num [crossOffer]
  · simp [crossOffer]
  · intro a j
    by_cases h : a = j <;> simp [crossOffer, h]
  · intro a j
    by_cases h : a = j <;> simp [crossOffer, h]

lemma crossOffer_halfDiff_true :
    halfDiff (move ((1 / 2, -1 / 2) : ℝ × ℝ) crossOffer true) = 1 := by
  norm_num [halfDiff, move, shiftMean, crossOffer, Offer.mean, Fintype.sum_bool]

lemma crossOffer_halfDiff_false :
    halfDiff (move ((1 / 2, -1 / 2) : ℝ × ℝ) crossOffer false) = 0 := by
  norm_num [halfDiff, move, shiftMean, crossOffer, Offer.mean, Fintype.sum_bool]

/-- The quartic-average bound `47 / 60` is attained by a valid offer. -/
theorem quarticOfferAvg_bound_sharp :
    ∃ o : Offer Bool Bool, o.Within 1 ∧
      actionAvg o
          (fun a => quarticMajorant (halfDiff (move (1 / 2, -1 / 2) o a))) =
        47 / 60 := by
  refine ⟨crossOffer, crossOffer_within, ?_⟩
  rw [actionAvg_quarticMajorant_half_eq_quarticOfferAvg crossOffer_within]
  have hlot : crossOffer.lot true = 1 / 2 := rfl
  rw [hlot, crossOffer_halfDiff_true, crossOffer_halfDiff_false]
  norm_num [quarticOfferAvg, quarticMajorant]

end SafeAgents.Ledger.TwoPersonQuarticHalf
