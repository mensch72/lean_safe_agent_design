import SafeAgents.GoalFree.MeanBelow

/-!
# The axioms with the mean of order β single out one family

**Main result.** `betweenPower_unique`: let `0 < β < 1`. The metrics that meet the common axioms
`OptionAxioms` and take the mean of order `β` of the numbers of options after a seen lot
(`AxiomSeenLotMean β`) are the metrics `betweenPower β ζ r` of `Between.lean`, with an exponent
`ζ ≥ 1` and a rate `r ≥ 0`. That these meet the axioms is `betweenPower_axioms`.
`SureForm.eq_betweenPower` is the same for a metric of which nothing is known about choices but the
numbers of options of free choices among sure outcomes.

**Way of the proof.** The numbers `b, ρ ≥ 0` of the sure outcomes (`exists_sureForm`) give
`ζ = 1 + b` and `r = ρ log 2 / (1 + b)`.

* Not more: `SureForm.le_betweenValue` (`MeanLots.lean`, `MeanAbove.lean`, `MeanCentre.lean`), where
  the metric of the family is at least 0. For any other situation, first add a free choice among
  sufficiently many outcomes: this adds the same number of bits to both metrics.
* Not less: `SureForm.betweenValue_le` (`MeanCover.lean`, `MeanWords.lean`, `MeanTypes.lean`,
  `MeanBelow.lean`).
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {β : ℝ}

/-- **the numbers of the sure outcomes and the order of the mean fix the metric.** Nothing is asked
about choices but the numbers of options of free choices among sure outcomes, a field of
`SureForm`.

* `h`, `hm`, `h0`, `h1`, `hS`: `GoalFree.SureForm X b ρ`; `GoalFree.AxiomSeenLotMean β X`;
  `0 < β`; `β < 1`; `S.Ok`
* `X`: the metric (implicit), with `h`: its sure outcomes and free choices, `hm`: after a seen lot
  it takes the mean of order `β`
* `b`, `ρ`: the two numbers of its sure outcomes (implicit)
* `β`: the order (implicit), with `h0`, `h1`: between 0 and 1
* `S`: the situation (implicit), with `hS`: its laws

The result is the equation, with the exponent `1 + b` and the rate `ρ log 2 / (1 + b)`. -/
theorem SureForm.eq_betweenPower {b ρ : ℝ} (h : SureForm X b ρ) (hm : AxiomSeenLotMean β X)
    (h0 : 0 < β) (h1 : β < 1) {S : Situation} (hS : S.Ok) :
    X S = betweenPower β (1 + b) (ρ * Real.log 2 / (1 + b)) S := by
  have sX := h.shared
  have hζ : 1 ≤ 1 + b := le_add_of_nonneg_right h.vol
  have hr : 0 ≤ ρ * Real.log 2 / (1 + b) :=
    div_nonneg (mul_nonneg h.rate log_two_pos.le) (by linarith)
  have low := @SureForm.betweenValue_le X β b ρ h hm h0 h1
  have upp := @SureForm.le_betweenValue X β b ρ h hm h0 h1
  obtain ⟨r, hr'⟩ : ∃ r, ρ * Real.log 2 / (1 + b) = r := ⟨_, rfl⟩
  rw [hr'] at hr low upp ⊢
  have two := @two_rpow_betweenPower β (1 + b) h0 h1 hζ r
  have cmp : ∀ x y : ℝ, (2 : ℝ) ^ (β * x) ≤ 2 ^ (β * y) → x ≤ y := fun x y hxy =>
    le_of_mul_le_mul_left ((Real.rpow_le_rpow_left_iff one_lt_two).1 hxy) h0
  refine le_antisymm ?_ (cmp _ _ ((two hS).trans_le (low hS)))
  -- a free choice that makes the metric of the family at least 0
  have aP := (betweenPower_axioms h0 h1 hζ hr).1
  have sP := betweenPower_shared h0 h1 hζ hr
  obtain ⟨_, _, hP⟩ := exists_sureForm sP aP.optionsAdd (aP.sure_two_le sP)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ⌈(2 : ℝ) ^ (-betweenPower β (1 + b) r S)⌉₊ = K := ⟨_, rfl⟩
  have K0 : 0 < K := hK ▸ Nat.ceil_pos.2 (Real.rpow_pos_of_pos two_pos _)
  have K1 : -betweenPower β (1 + b) r S ≤ Real.logb 2 K :=
    (Real.le_logb_iff_rpow_le one_lt_two (Nat.cast_pos.2 K0)).2 (hK ▸ Nat.le_ceil _)
  have : Nonempty (Fin K) := ⟨⟨0, K0⟩⟩
  have ok := hS.andThen (ok_freeChoice (Fin K))
  have eX := sX.oneAfterOther S _ hS (ok_freeChoice (Fin K))
  have eP := sP.oneAfterOther S _ hS (ok_freeChoice (Fin K))
  rw [h.freeChoice_eq, Fintype.card_fin] at eX
  rw [hP.freeChoice_eq, Fintype.card_fin] at eP
  have le := cmp _ _ ((upp ok ((two ok).symm ▸ Real.one_le_rpow one_le_two
    (mul_nonneg h0.le (by rw [eP]; linarith)))).trans_eq (two ok).symm)
  rw [eX, eP] at le
  linarith

/-- **For each order `β` between 0 and 1 no metric but `betweenPower β ζ r` meets the common axioms
and takes the mean of order `β` of the numbers of options after a lot that is seen.**

* `h0`, `h1`, `hX`, `hm`: `0 < β`; `β < 1`; `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLotMean β
  X`
* `X`: the metric (implicit), with `hX`: it meets the common axioms, `hm`: after a seen lot it takes
  the mean of order `β`
* `β`: the order (implicit), with `h0`, `h1`: between 0 and 1

The result: there are an exponent `ζ ≥ 1` and a rate `r ≥ 0`, such that `X` agrees with
`betweenPower β ζ r` on all situations with their laws. -/
theorem betweenPower_unique (h0 : 0 < β) (h1 : β < 1) (hX : OptionAxioms X)
    (hm : AxiomSeenLotMean β X) :
    ∃ ζ r, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : Situation, S.Ok → X S = betweenPower β ζ r S := by
  have sX : AxiomsShared X := ⟨hX.unsteered, hX.morePlans, hX.oneAfterOther,
    fun x => (2 : ℝ) ^ (β * x), fun x y hxy =>
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left hxy h0), hm⟩
  obtain ⟨b, ρ, h⟩ := exists_sureForm sX hX.optionsAdd (hX.sure_two_le sX)
  have hζ : 1 ≤ 1 + b := le_add_of_nonneg_right h.vol
  have hr : 0 ≤ ρ * Real.log 2 / (1 + b) :=
    div_nonneg (mul_nonneg h.rate log_two_pos.le) (by linarith)
  refine ⟨1 + b, ρ * Real.log 2 / (1 + b), hζ, hr, fun S hS => ?_⟩
  exact h.eq_betweenPower hm h0 h1 hS

end GoalFree

end SafeAgents
