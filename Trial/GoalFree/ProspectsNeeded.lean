import Trial.GoalFree.Needed
import Trial.GoalFree.ProspectsBits

/-!
# Power without goals, with random times: three axioms that cannot be left out (trial, for review)

The list `ProspectAxioms` has five axioms on the power of one human, where the time to an outcome
may have any law and a plan may come to nothing. For three of them this file gives a metric on
prospects that meets the other four and not this one:

| Left out | A metric that meets the other four | Theorem |
|---|---|---|
| `AxiomUnsteered` | the note's metric with `0 < ζ < 1` | `unsteered_needed` |
| `AxiomSeenLot` | the mean of the note's metrics with `ζ = 1` and `ζ = 2` | `seenLot_needed` |
| `AxiomLotForChoice` | twice the note's metric, so a lot costs two bits | `lotForChoice_needed` |

All names are in the namespace `Prospect`; the note's metric is `prospectPower ζ r`.
`AxiomMorePlans` is treated in `ProspectsNeededPlans.lean`. The fifth axiom, `AxiomOneAfterOther`,
follows from an axiom on several persons (`oneAfterOther_of_alike`), so a list that has that axiom
can do without it.

For situations, where all times are fixed, `Needed.lean` has other examples for the last two
axioms: `greatestRate` and Klyubin's empowerment.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. A definition for
review: `Prospect.twoExponents`.
-/

namespace SafeAgents

open Pool MeasureTheory Set

open scoped ENNReal

namespace GoalFree

namespace Prospect

/-! ### The note's metric with an exponent below 1 -/

/-- **For every exponent `ζ > 0` the note's metric meets all axioms but the one on changes that
nobody steers.**

* `h0`, `hr`: `0 < ζ`; `0 ≤ r`
* `ζ`, `r`: the exponent and the rate (implicit), with `h0`: `0 < ζ`, `hr`: `0 ≤ r`

The result is the conjunction of the four axioms. -/
theorem prospectPower_rest {ζ r : ℝ} (h0 : 0 < ζ) (hr : 0 ≤ r) :
    AxiomMorePlans (prospectPower ζ r) ∧ AxiomOneAfterOther (prospectPower ζ r) ∧
      AxiomSeenLot (prospectPower ζ r) ∧ AxiomLotForChoice (prospectPower ζ r) := by
  refine ⟨fun Ω _ v A B _ _ P Q hP hQ h => ?_, fun S T hS hT => ?_,
    ⟨fun x => 2 ^ (ζ * x), fun x y h => ?_, fun C _ γ S h1 h2 hS => ?_⟩, fun S T hS hT => ?_⟩
  · refine (prospectPower_le_iff h0 hr hP hQ).2 (Finset.sum_le_sum fun y _ => ?_)
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (best_nonneg _ _ _) ?_ h0.le)
      (Real.rpow_nonneg (hP.vol y).le _)
    exact ENNReal.toReal_mono ((hQ.iSup_le_one hr y).trans_lt ENNReal.one_lt_top).ne
      (iSup_meanDisc_le hr h y)
  · unfold prospectPower
    rw [prospectValue_andThen ζ r hS hT, Real.logb_mul (prospectValue_pos ζ hr hS).ne'
      (prospectValue_pos ζ hr hT).ne', mul_add]
  · exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left h h0)
  · simp only [two_rpow_prospectPower h0 hr (ok_lot h1 h2 hS), two_rpow_prospectPower h0 hr (hS _)]
    exact prospectValue_lot ζ r h1 hS
  · unfold prospectPower
    rw [prospectValue_coin, Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
      (prospectValue_pos ζ hr (hS.choice hT)).ne', Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
      one_div 2, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    field_simp
    ring

/-- **`AxiomUnsteered` cannot be left out**: the note's metric with `ζ < 1` meets the other four
axioms and not this one. With such an exponent a sure outcome is worth more after it has been merged
with one that is out of reach.

* `h0`, `h1`, `hr`: `0 < ζ`; `ζ < 1`; `0 ≤ r`
* `ζ`: the exponent (implicit), with `h0`, `h1`: it lies strictly between 0 and 1
* `r`: the rate (implicit), with `hr`: `0 ≤ r`

The result is the negation of the axiom and the conjunction of the other four. -/
theorem unsteered_needed {ζ r : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1) (hr : 0 ≤ r) :
    ¬ AxiomUnsteered (prospectPower ζ r) ∧ AxiomMorePlans (prospectPower ζ r) ∧
      AxiomOneAfterOther (prospectPower ζ r) ∧ AxiomSeenLot (prospectPower ζ r) ∧
        AxiomLotForChoice (prospectPower ζ r) := by
  obtain ⟨h2, h3, h4, h5⟩ := prospectPower_rest h0 hr
  refine ⟨fun h => ?_, h2, h3, h4, h5⟩
  -- read on fixed times it would hold there
  have hf := (ProspectShared.fixed ⟨h, h2, h3, h4⟩).unsteered
  refine absurd ((unsteered_iff h0 r).1 fun S Ω _ κ d hS hκ hz hd => ?_).1 (not_le.2 h1)
  have e : prospectPower ζ r (S.noise κ d).toProspect ≤ prospectPower ζ r S.toProspect :=
    hf S Ω κ d hS hκ hz hd
  rwa [prospectPower_toProspect ζ r (hS.noise hκ hz hd), prospectPower_toProspect ζ r hS] at e

/-! ### Twice the note's metric -/

/-- **`AxiomLotForChoice` cannot be left out**: twice the note's metric meets the other four axioms,
and a fair lot in the place of a choice costs two bits. So this axiom fixes the unit of power.

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`, `r`: the exponent and the rate (implicit), with `hζ`: `1 ≤ ζ`, `hr`: `0 ≤ r`

The result is the negation of the axiom and the list of the other four. -/
theorem lotForChoice_needed {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    ¬ AxiomLotForChoice (fun S => 2 * prospectPower ζ r S) ∧
      ProspectShared fun S => 2 * prospectPower ζ r S := by
  have h := prospect_axioms hζ hr
  refine ⟨fun h' => ?_, h.toProspectShared.smul two_pos⟩
  have o : (point 1 1 0).Ok := ok_point one_pos le_rfl one_pos le_rfl
  have e := h.lotForChoice _ _ o o
  have e' : 2 * prospectPower ζ r ((point 1 1 0).coin (point 1 1 0)) =
      2 * prospectPower ζ r ((point 1 1 0).choice (point 1 1 0)) - 1 := h' _ _ o o
  linarith

/-! ### The mean of two metrics of the note -/

/-- **The mean of the note's metrics with the exponents 1 and 2** (for review). An example only: it
shows what the axiom on seen lots adds, namely that there is one exponent.

* `r`: the rate
* `S`: the prospect

The result is a real, in bits. -/
noncomputable def twoExponents (r : ℝ) (S : Prospect) : ℝ :=
  1 / 2 * (prospectPower 1 r S + prospectPower 2 r S)

/-- **After a seen lot this mean is the mean of the powers on no scale.** One outcome of volume 1/8
and the choice between two doors have the same value, 3/4 bits. If each of them comes with the
chance 1/2, and one sure outcome of volume 1 otherwise, then the values differ.

* `r`: the rate (implicit)

The result is the negation of the axiom. -/
theorem not_seenLot_twoExponents (r : ℝ) : ¬ AxiomSeenLot (twoExponents r) := by
  rintro ⟨φ, hφ, H⟩
  -- four times the metric, in counts
  have X4 : ∀ S : Prospect, 4 * twoExponents r S =
      2 * Real.logb 2 (prospectValue 1 r S) + Real.logb 2 (prospectValue 2 r S) := fun S => by
    unfold twoExponents prospectPower
    ring
  have pt : ∀ (ζ : ℝ) {a : ℝ}, 0 < a → prospectValue ζ r (point 1 a 0) = a ^ (1 - ζ) :=
    fun ζ a ha => by
      have h : prospectValue ζ r (sure a 0).toProspect = value ζ r (sure a 0) :=
        Finset.sum_congr rfl fun y _ => congrArg (fun b => a ^ (1 - ζ) * b ^ ζ)
          (best_toProspect (ok_sure ha le_rfl) r y)
      rw [← toProspect_sure, h, value_sure, mul_zero, neg_zero, Real.exp_zero, Real.one_rpow,
        mul_one]
  have oT : (point 1 1 0).Ok := ok_point one_pos le_rfl one_pos le_rfl
  have oS : (point 1 (1 / 8) 0).Ok := ok_point one_pos le_rfl (by norm_num) le_rfl
  have h0 : ∀ _ : Bool, (0 : ℝ) < 1 / 2 := fun _ => one_half_pos
  have h1 : ∑ _ : Bool, (1 / 2 : ℝ) = 1 := by norm_num
  have ok : ∀ {S : Prospect}, S.Ok → ∀ b : Bool, (cond b S (point 1 1 0)).Ok := fun {S} hS b => by
    cases b
    exacts [oT, hS]
  -- the counts of the four prospects
  have t1 : ∀ ζ, prospectValue ζ r (point 1 1 0) = 1 := fun ζ => by rw [pt ζ one_pos, Real.one_rpow]
  have a1 : prospectValue 1 r (point 1 (1 / 8) 0) = 1 := by
    rw [pt 1 (by norm_num), sub_self, Real.rpow_zero]
  have a2 : prospectValue 2 r (point 1 (1 / 8) 0) = 8 := by
    rw [pt 2 (by norm_num), show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have b : ∀ ζ, prospectValue ζ r twoDoors = 2 := fun ζ => by
    rw [twoDoors, prospectValue_choice, t1]
    norm_num
  have v : ∀ (ζ : ℝ) {S : Prospect}, S.Ok → prospectValue ζ r
      (lot (fun _ : Bool => (1 / 2 : ℝ)) fun b => cond b S (point 1 1 0)) =
        1 / 2 * prospectValue ζ r S + 1 / 2 := fun ζ S hS => by
    rw [prospectValue_lot ζ r h0 (ok hS), Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false, t1, mul_one]
  have l2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have l8 : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow, l2]
    norm_num
  -- the two prospects have the same value, so the two lots have it, too
  have e : twoExponents r (point 1 (1 / 8) 0) = twoExponents r twoDoors := by
    have e1 := X4 (point 1 (1 / 8) 0)
    have e2 := X4 twoDoors
    rw [a1, a2, Real.logb_one, l8] at e1
    rw [b, b, l2] at e2
    linarith
  have c := H Bool _ _ h0 h1 (ok oS)
  have c' := H Bool _ _ h0 h1 (ok ok_twoDoors)
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false] at c c'
  rw [e, ← c'] at c
  have k := X4 (lot (fun _ : Bool => (1 / 2 : ℝ)) fun b => cond b (point 1 (1 / 8) 0) (point 1 1 0))
  rw [hφ.injective c, X4, v 1 ok_twoDoors, v 2 ok_twoDoors, v 1 oS, v 2 oS, b, b, a1, a2] at k
  have k1 : Real.logb 2 ((3 / 2) ^ 3) = Real.logb 2 (9 / 2) := by
    rw [Real.logb_pow]
    norm_num at k ⊢
    linarith
  have k2 : ((3 : ℝ) / 2) ^ 3 = 9 / 2 := Real.logb_injOn_pos one_lt_two
    (mem_Ioi.2 (by norm_num)) (mem_Ioi.2 (by norm_num)) k1
  norm_num at k2

/-- **`AxiomSeenLot` cannot be left out**: the mean of the note's metrics with the exponents 1 and 2
meets the other four axioms and not this one.

* `hr`: `0 ≤ r`
* `r`: the rate (implicit), with `hr`: `0 ≤ r`

The result is the negation of the axiom and the conjunction of the other four. -/
theorem seenLot_needed {r : ℝ} (hr : 0 ≤ r) : ¬ AxiomSeenLot (twoExponents r) ∧
    AxiomUnsteered (twoExponents r) ∧ AxiomMorePlans (twoExponents r) ∧
      AxiomOneAfterOther (twoExponents r) ∧ AxiomLotForChoice (twoExponents r) := by
  have h1 := prospect_axioms (le_refl (1 : ℝ)) hr
  have h2 := prospect_axioms (one_le_two (α := ℝ)) hr
  refine ⟨not_seenLot_twoExponents r, fun S Ω _ κ hS hκ hz => ?_,
    fun Ω _ v A B _ _ P Q hP hQ h => ?_, fun S T hS hT => ?_, fun S T hS hT => ?_⟩
  · have a := h1.unsteered S Ω κ hS hκ hz
    have b := h2.unsteered S Ω κ hS hκ hz
    unfold twoExponents
    linarith
  · have a := h1.morePlans Ω v A B P Q hP hQ h
    have b := h2.morePlans Ω v A B P Q hP hQ h
    unfold twoExponents
    linarith
  · have a := h1.oneAfterOther S T hS hT
    have b := h2.oneAfterOther S T hS hT
    unfold twoExponents
    linarith
  · have a := h1.lotForChoice S T hS hT
    have b := h2.lotForChoice S T hS hT
    unfold twoExponents
    linarith

end Prospect

end GoalFree

end SafeAgents
