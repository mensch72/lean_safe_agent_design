import Trial.GoalFree.RoughLeast

/-!
# Errors in the chances of a seen lot

`AxiomRough` speaks about all chances. The axiom `AxiomLotRough K` of this file speaks only about
the chances of a lot that the person sees before the plan is chosen: if these are right up to the
factor `2^ε`, the power is wrong by at most `K ε` bits. The volumes of the outcomes keep their
shares in the cases of the lot, as in the axiom on seen lots.

* `lotRough_iff`: for the mean of order `β ≠ 0` the least constant is `1/|β|`.
* `not_lotRough_of_bits`: with the mean in bits there is none.
* `lotRough_family_iff`: **one more list for the individual power.** The axioms on options and on
  seen lots, that to draw such a lot does not raise power on average, and that errors of `ε` bits in
  its chances cost at most `ε` bits, are met by `ζ` times the individual power, for `ζ ≥ 1`, and by
  no other metric. So among the metrics that this lot does not favour, the individual power is the
  one that reacts least to errors in its chances.
-/

namespace SafeAgents
namespace GoalFree

open Finset Pool Rough Filter
open scoped Topology

variable {X : Situation → ℝ} {K β ζ r b s ε : ℝ}

/-- **Small errors in the chances of a seen lot have a small effect.** If the chances of the cases
are right up to the factor `2^ε`, the powers differ by at most `K ε` bits.

* `K`: the constant: the error of the power for each bit of error in the chances
* `X`: the metric

The result is the statement about the metric. -/
def AxiomLotRough (K : ℝ) (X : Situation → ℝ) : Prop :=
  ∀ (C : Type) [Fintype C] (γ γ' : C → ℝ) (S : C → Situation) (ε : ℝ), (∀ c, 0 < γ c) →
    ∑ c, γ c = 1 → (∀ c, 0 < γ' c) → ∑ c, γ' c = 1 → (∀ c, (S c).Ok) → 0 ≤ ε →
      (∀ c, Upto ε (γ c) (γ' c)) → |X (lot γ S) - X (lot γ' S)| ≤ K * ε

/-- **with the mean of order `β ≠ 0` an error of `ε` bits in the chances of a seen lot costs at most
`ε/|β|` bits.**

* `X`: the metric (implicit)
* `β`: the order of the mean after a seen lot (implicit)
* `h0`: `β ≠ 0`
* `hm`: `AxiomSeenLotMean β X`

The result: the axiom holds with `K = 1/|β|`. -/
theorem lotRough_of_mean (h0 : β ≠ 0) (hm : AxiomSeenLotMean β X) :
    AxiomLotRough (1 / |β|) X := by
  intro C _ γ γ' S ε hγ hγ1 hγ' hγ1' hS _ hu
  have nb := abs_pos.2 h0
  have key : Upto ε ((2 : ℝ) ^ (β * X (lot γ S))) (2 ^ (β * X (lot γ' S))) := by
    rw [hm C γ S hγ hγ1 hS, hm C γ' S hγ' hγ1' hS]
    refine upto_sum _ fun c _ => ?_
    rw [mul_comm (γ c), mul_comm (γ' c)]
    exact (hu c).const_mul (Real.rpow_pos_of_pos two_pos _).le
  have := (upto_iff (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos two_pos _)).1 key
  rw [Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num), ← mul_sub,
    abs_mul] at this
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ nb, mul_comm]
  exact this

/-- a seen lot between a free choice between `n + 1` things and one sure outcome of volume 1.

* `n`: the free choice is between `n + 1` things
* `c`: the chance of the free choice

The result is the situation. -/
noncomputable def openLot (n : ℕ) (c : ℝ) : Situation :=
  lot (fun b : Bool => cond b c (1 - c)) fun b => cond b (freeChoice (Fin (n + 1))) (sure 1 0)

/-- the two chances of the lot are positive and have the sum 1.

* `c`: the chance of the free choice (implicit)
* `c0`: `0 < c`
* `c1`: `c < 1`

The result: both statements. -/
theorem lot_law {c : ℝ} (c0 : 0 < c) (c1 : c < 1) :
    (∀ b : Bool, 0 < cond b c (1 - c)) ∧ ∑ b : Bool, cond b c (1 - c) = 1 := by
  refine ⟨?_, ?_⟩
  · rintro (_ | _)
    exacts [sub_pos.2 c1, c0]
  · rw [Fintype.sum_bool]
    show c + (1 - c) = 1
    ring

/-- both cases are situations with their laws.

* `n`: the free choice is between `n + 1` things
* `b`: which of the two cases

The result: the case is sound. -/
theorem ok_cases (n : ℕ) : ∀ b : Bool, (cond b (freeChoice (Fin (n + 1))) (sure 1 0)).Ok :=
  ok_cond (ok_freeChoice _) (ok_sure one_pos le_rfl)

/-- the free choice between `n + 1` things gives `log₂(n+1)` bits.

* `X`: the metric (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `h`: `SureForm X b s`
* `n`: the free choice is between `n + 1` things

The result is the equation. -/
theorem SureForm.freeChoice_fin (h : SureForm X b s) (n : ℕ) :
    X (freeChoice (Fin (n + 1))) = Real.logb 2 ((n : ℝ) + 1) := by
  rw [h.freeChoice_eq, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

/-- one sure outcome of volume 1 at once gives no power.

* `X`: the metric (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `h`: `SureForm X b s`

The result: the power is 0. -/
theorem SureForm.sure_one (h : SureForm X b s) : X (GoalFree.sure 1 0) = 0 := by
  rw [h.sure one_pos le_rfl, Real.logb_one, mul_zero, mul_zero, neg_zero, sub_zero]

/-- the power of the lot under the mean of order `β`.

* `X`: the metric (implicit)
* `β`: the order of the mean after a seen lot (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `h`: `SureForm X b s`
* `hm`: `AxiomSeenLotMean β X`
* `n`: the free choice is between `n + 1` things
* `c`: the chance of the free choice (implicit)
* `c0`: `0 < c`
* `c1`: `c < 1`

The result is the equation. -/
theorem SureForm.openLot_mean (h : SureForm X b s) (hm : AxiomSeenLotMean β X) (n : ℕ) {c : ℝ}
    (c0 : 0 < c) (c1 : c < 1) :
    β * X (openLot n c) = Real.logb 2 (((n : ℝ) + 1) ^ β * c ^ (1 : ℝ) + (1 - c) ^ (1 : ℝ)) := by
  have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  obtain ⟨g0, g1⟩ := lot_law c0 c1
  have e := hm Bool _ _ g0 g1 (ok_cases n)
  rw [Fintype.sum_bool] at e
  have e2 : (2 : ℝ) ^ (β * X (openLot n c)) = ((n : ℝ) + 1) ^ β * c + (1 - c) := by
    refine e.trans ?_
    show c * 2 ^ (β * X (freeChoice (Fin (n + 1)))) + (1 - c) * 2 ^ (β * X (GoalFree.sure 1 0)) = _
    rw [h.freeChoice_fin, h.sure_one, mul_zero, Real.rpow_zero, mul_one, mul_comm β,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) n0, mul_comm c]
  rw [Real.rpow_one, Real.rpow_one, ← e2, Real.logb_rpow two_pos (by norm_num)]

/-- the power of the lot under the mean in bits.

* `X`: the metric (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `h`: `SureForm X b s`
* `hb`: `AxiomSeenLotBits X`
* `n`: the free choice is between `n + 1` things
* `c`: the chance of the free choice (implicit)
* `c0`: `0 < c`
* `c1`: `c < 1`

The result is the equation. -/
theorem SureForm.openLot_bits (h : SureForm X b s) (hb : AxiomSeenLotBits X) (n : ℕ) {c : ℝ}
    (c0 : 0 < c) (c1 : c < 1) : X (openLot n c) = c * Real.logb 2 ((n : ℝ) + 1) := by
  obtain ⟨g0, g1⟩ := lot_law c0 c1
  refine (hb Bool _ _ g0 g1 (ok_cases n)).trans ?_
  rw [Fintype.sum_bool]
  show c * X (freeChoice (Fin (n + 1))) + (1 - c) * X (GoalFree.sure 1 0) = _
  rw [h.freeChoice_fin, h.sure_one, mul_zero, add_zero]

/-- the axiom for two such lots.

* `X`: the metric (implicit)
* `K`: the constant: the error of the power for each bit of error in the chances (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `hK`: `AxiomLotRough K X`
* `n`: the free choice is between `n + 1` things
* `c`: the chance of the free choice (implicit)
* `c'`: the second chance of the free choice (implicit)
* `c0`: `0 < c`
* `c1`: `c < 1`
* `c0'`: `0 < c'`
* `c1'`: `c' < 1`
* `hε`: `0 ≤ ε`
* `hu`: `Upto ε c c'`
* `hu'`: `Upto ε (1 - c) (1 - c')`

The result is the inequality. -/
theorem AxiomLotRough.openLot (hK : AxiomLotRough K X) (n : ℕ) {c c' : ℝ} (c0 : 0 < c) (c1 : c < 1)
    (c0' : 0 < c') (c1' : c' < 1) (hε : 0 ≤ ε) (hu : Upto ε c c') (hu' : Upto ε (1 - c) (1 - c')) :
    |X (openLot n c) - X (openLot n c')| ≤ K * ε := by
  obtain ⟨g0, g1⟩ := lot_law c0 c1
  obtain ⟨g0', g1'⟩ := lot_law c0' c1'
  refine hK Bool _ _ _ ε g0 g1 g0' g1' (ok_cases n) hε ?_
  rintro (_ | _)
  exacts [hu', hu]

/-- **the least constant for errors in a seen lot is `1/|β|`.**

* `X`: the metric (implicit)
* `K`: the constant: the error of the power for each bit of error in the chances (implicit)
* `β`: the order of the mean after a seen lot (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `h`: `SureForm X b s`
* `hm`: `AxiomSeenLotMean β X`
* `h0`: `β ≠ 0`

The result is the equivalence. -/
theorem lotRough_iff (h : SureForm X b s) (hm : AxiomSeenLotMean β X) (h0 : β ≠ 0) :
    AxiomLotRough K X ↔ 1 / |β| ≤ K := by
  constructor
  · intro hK
    obtain ⟨c, c', c0, c1, c0', c1', hu, hu', ht⟩ := exists_gap_of h0 1 zero_le_one
      (Y := fun n c => X (openLot n c)) fun n {c} c0 c1 => h.openLot_mean hm n c0 c1
    have := le_of_tendsto' ht fun n => hK.openLot n c0 c1 c0' c1' zero_le_one hu hu'
    rwa [abs_one, one_mul, mul_one] at this
  · intro hK C _ γ γ' S ε h1 h2 h3 h4 h5 h6 h7
    exact (lotRough_of_mean h0 hm C γ γ' S ε h1 h2 h3 h4 h5 h6 h7).trans
      (mul_le_mul_of_nonneg_right hK h6)

/-- **with the mean in bits there is no constant.**

* `X`: the metric (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `h`: `SureForm X b s`
* `hb`: `AxiomSeenLotBits X`
* `K`: the constant: the error of the power for each bit of error in the chances

The result is the negation. -/
theorem not_lotRough_of_bits (h : SureForm X b s) (hb : AxiomSeenLotBits X) (K : ℝ) :
    ¬ AxiomLotRough K X := by
  intro hK
  obtain ⟨u0, u1⟩ := half_mem zero_le_one
  obtain ⟨hu, hu'⟩ := upto_half zero_le_one
  have e : (2 : ℝ) ^ (-1 : ℝ) / 2 = 1 / 4 := by
    rw [Real.rpow_neg_one]
    norm_num
  rw [e] at u0 u1 hu hu'
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ (4 * K))
  have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hl : 4 * K < Real.logb 2 ((n : ℝ) + 1) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two n0]
    linarith
  have := (le_abs_self _).trans
    (hK.openLot n one_half_pos one_half_lt_one u0 u1 zero_le_one hu hu')
  rw [h.openLot_bits hb n one_half_pos one_half_lt_one, h.openLot_bits hb n u0 u1] at this
  linarith

/-- **The individual power from the effect of errors in a seen lot.** The metrics with the axioms on
options and on seen lots, to which such a lot gives no gain on average, and which lose at most `ε`
bits if its chances are right up to `2^ε`, are exactly `ζ` times the individual power, for `ζ ≥ 1`
and a rate `r ≥ 0`.

* `X`: the metric

The result is the equivalence. -/
theorem lotRough_family_iff (X : Situation → ℝ) :
    (OptionAxioms X ∧ AxiomSeenLot X ∧ AxiomLotNoGain X ∧ AxiomLotRough 1 X) ↔
      ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : Situation, S.Ok → X S = ζ * power ζ r S := by
  constructor
  · rintro ⟨hX, hs, hg, hK⟩
    obtain ⟨b, s, h⟩ := hX.exists_form hs
    rcases bits_or_mean hX hs hg with hb | ⟨β, h0, h1, hm⟩
    · exact absurd hK (not_lotRough_of_bits h hb 1)
    · have := (lotRough_iff h hm h0.ne').1 hK
      rw [abs_of_pos h0, div_le_one h0] at this
      obtain rfl : β = 1 := le_antisymm h1 this
      refine (options_noGain_iff X).1 ⟨hX, hs, fun C _ γ S hγ hγ1 hS => ?_⟩
      have := hm C γ S hγ hγ1 hS
      simp only [one_mul] at this
      exact this.ge
  · rintro ⟨ζ, r, hζ, hr, e⟩
    obtain ⟨hX, hs, hg⟩ := (options_noGain_iff X).2 ⟨ζ, r, hζ, hr, e⟩
    have hm : AxiomSeenLotMean 1 X := by
      have := (familyPower_mean zero_lt_one le_rfl hζ hr).2
      rw [familyPower_one] at this
      exact this.congr e
    refine ⟨hX, hs, lotNoGain_of_mean zero_lt_one hm, ?_⟩
    have := lotRough_of_mean one_ne_zero hm
    rwa [abs_one, div_one] at this

end GoalFree
end SafeAgents
