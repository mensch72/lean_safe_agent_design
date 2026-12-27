import Trial.GoalFree.RoughCases

/-!
# Which metrics have a bound for small errors in the chances, and the least bound

The family of `everyOrder_iff` has the metrics `powerOfOrder β ζ r` with an order `β ≤ 1`. Their
members are `ζ` times the individual power (`β = 1`), the regularised versions of Klyubin's
empowerment (`β = 0`) and what lies between and below them.

* `errors_isLUB`: if each chance is right up to the factor `2^ε`, the least bound for the error of
  the metric of order `β ≠ 0` is exactly `((1 + (ζ−1)β)/|β|) ε` bits. It is the least one for every
  single `ε`, not only in the limit.
* `errors_not_bdd`: for the order 0 there is no bound for any `ε > 0`.
* `rough_iff`: under the axioms on options and on seen lots, a metric has a bound just if it does
  not take the mean in bits after a seen lot.
* `roughOrder_iff`: the metrics with the axioms on options and on seen lots that have such a bound
  and for which not only what is possible counts are exactly those of an order `β ≠ 0`.

The least bounds come from the situations of `RoughCases.lean`, with more and more things to choose
from.
-/

namespace SafeAgents
namespace GoalFree

open Finset Pool Rough Filter
open scoped Topology

variable {X : Situation → ℝ} {K β ζ r b s ε : ℝ}

/-- the limit that gives the least bound: for `t → 0` the difference of the two logarithms goes to
`z ε`.

* `z`: an exponent
* `ε`: the error of the chances, in bits

The result is the limit. -/
theorem gap_tendsto (z ε : ℝ) : Tendsto (fun t : ℝ => Real.logb 2 ((1 / 2) ^ z + t * (1 / 2) ^ z) -
    Real.logb 2 ((2 ^ (-ε) / 2) ^ z + t * (1 - 2 ^ (-ε) / 2) ^ z)) (𝓝 0) (𝓝 (z * ε)) := by
  have p : (0 : ℝ) < 2 ^ (-ε) / 2 := div_pos (Real.rpow_pos_of_pos two_pos _) two_pos
  have lim : ∀ (x y : ℝ), 0 < x → Tendsto (fun t : ℝ => Real.logb 2 (x ^ z + t * y)) (𝓝 0)
      (𝓝 (z * Real.logb 2 x)) := fun x y hx => by
    have hp : 0 < x ^ z := Real.rpow_pos_of_pos hx _
    have h1 : Tendsto (fun t : ℝ => x ^ z + t * y) (𝓝 0) (𝓝 (x ^ z)) := by
      have : Continuous fun t : ℝ => x ^ z + t * y := by fun_prop
      have := this.tendsto 0
      rwa [zero_mul, add_zero] at this
    rw [← Real.logb_rpow_eq_mul_logb_of_pos hx]
    exact (h1.log hp.ne').div_const _
  have e : z * ε = z * Real.logb 2 (1 / 2) - z * Real.logb 2 (2 ^ (-ε) / 2) := by
    rw [Real.logb_div (Real.rpow_pos_of_pos two_pos _).ne' two_ne_zero, one_div, Real.logb_inv,
      Real.logb_rpow two_pos (by norm_num), Real.logb_self_eq_one one_lt_two]
    ring
  rw [e]
  exact (lim (1 / 2) ((1 / 2) ^ z) one_half_pos).sub (lim _ ((1 - 2 ^ (-ε) / 2) ^ z) p)

/-- a negative power of `n + 1` goes to 0.

* `β`: the exponent (implicit)
* `h0`: `0 < β`

The result is the limit. -/
theorem grow_tendsto (h0 : 0 < β) : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-β)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop h0).comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **two chances, right up to the factor `2^ε`, for which the errors go to `|z| ε/|β|` bits**, if
`β` times the power is `log₂((n+1)^β c^z + (1−c)^z)`. For `β > 0` it is the chance of the free
choice that differs by the full factor, for `β < 0` that of the other case.

* `β`: the order of the mean after a seen lot (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `h0`: `β ≠ 0`
* `z`: an exponent
* `hε`: `0 ≤ ε`
* `Y`: the power for each `n` and each chance (implicit)
* `hY`: `∀ (n : ℕ) {c : ℝ}, 0 < c → c < 1 → β * Y n c = Real.logb 2 ((↑n + 1) ^ β * c ^ z + (1 - c)
  ^ z)`

The result: the two chances and the limit. -/
theorem exists_gap_of (h0 : β ≠ 0) (z : ℝ) (hε : 0 ≤ ε) {Y : ℕ → ℝ → ℝ}
    (hY : ∀ (n : ℕ) {c : ℝ}, 0 < c → c < 1 →
      β * Y n c = Real.logb 2 (((n : ℝ) + 1) ^ β * c ^ z + (1 - c) ^ z)) :
    ∃ c c' : ℝ, 0 < c ∧ c < 1 ∧ 0 < c' ∧ c' < 1 ∧ Upto ε c c' ∧ Upto ε (1 - c) (1 - c') ∧
      Tendsto (fun n : ℕ => |Y n c - Y n c'|) atTop (𝓝 (|z| * ε / |β|)) := by
  obtain ⟨u0, u1⟩ := half_mem hε
  obtain ⟨hu, hu'⟩ := upto_half hε
  have h2 : (0 : ℝ) < 1 / 2 := one_half_pos
  have h3 : (1 : ℝ) / 2 < 1 := one_half_lt_one
  have e3 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have np : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n => by positivity
  have nb := abs_pos.2 h0
  have pp : ∀ {x : ℝ}, 0 < x → 0 < x ^ z := fun hx => Real.rpow_pos_of_pos hx _
  have lim := gap_tendsto z ε
  have eabs : |z| * ε / |β| = |z * ε| / |β| := by
    rw [abs_mul, abs_of_nonneg hε]
  rw [eabs]
  rcases lt_or_gt_of_ne h0 with hn | hp
  · have l1 : 0 < 1 - (2 : ℝ) ^ (-ε) / 2 := sub_pos.2 u1
    refine ⟨1 / 2, 1 - 2 ^ (-ε) / 2, h2, h3, l1, by linarith, ?_, ?_, ?_⟩
    · rwa [e3] at hu'
    · rwa [e3, sub_sub_cancel]
    · have t := ((lim.comp (grow_tendsto (neg_pos.2 hn))).abs).div_const |β|
      refine t.congr fun n => ?_
      show |_ - _| / |β| = _
      rw [div_eq_iff nb.ne', ← abs_mul, sub_mul, mul_comm (Y _ _), mul_comm (Y _ _), hY n h2 h3,
        hY n l1 (by linarith), neg_neg, e3, sub_sub_cancel, add_comm ((1 / 2 : ℝ) ^ z),
        add_comm ((2 ^ (-ε) / 2 : ℝ) ^ z)]
  · refine ⟨1 / 2, 2 ^ (-ε) / 2, h2, h3, u0, u1, hu, hu', ?_⟩
    have t := ((lim.comp (grow_tendsto hp)).abs).div_const |β|
    refine t.congr fun n => ?_
    have q : ((n : ℝ) + 1) ^ β * ((n : ℝ) + 1) ^ (-β) = 1 := by
      rw [← Real.rpow_add (np n), add_neg_cancel, Real.rpow_zero]
    have fact : ∀ {c : ℝ}, 0 < c → c < 1 → Real.logb 2 (((n : ℝ) + 1) ^ β * c ^ z + (1 - c) ^ z) =
        Real.logb 2 (((n : ℝ) + 1) ^ β) +
          Real.logb 2 (c ^ z + ((n : ℝ) + 1) ^ (-β) * (1 - c) ^ z) := fun {c} c0 c1 => by
      have g : 0 < ((n : ℝ) + 1) ^ (-β) := Real.rpow_pos_of_pos (np n) _
      rw [← Real.logb_mul (Real.rpow_pos_of_pos (np n) _).ne'
        (add_pos (pp c0) (mul_pos g (pp (sub_pos.2 c1)))).ne', mul_add, ← mul_assoc, q, one_mul]
    show |_ - _| / |β| = _
    rw [div_eq_iff nb.ne', ← abs_mul, sub_mul, mul_comm (Y _ _), mul_comm (Y _ _), hY n h2 h3,
      hY n u0 u1, fact h2 h3, fact u0 u1, add_sub_add_left_eq_sub, e3]

/-- the same for a metric with the mean of order `β` in the situations `manyCases`.

* `X`: the metric (implicit)
* `β`: the order of the mean after a seen lot (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `h`: `SureForm X b s`
* `hm`: `AxiomSeenLotMean β X`
* `h0`: `β ≠ 0`
* `hε`: `0 ≤ ε`

The result: the two chances and the limit. -/
theorem SureForm.exists_gap (h : SureForm X b s) (hm : AxiomSeenLotMean β X) (h0 : β ≠ 0)
    (hε : 0 ≤ ε) : ∃ c c' : ℝ, 0 < c ∧ c < 1 ∧ 0 < c' ∧ c' < 1 ∧ Upto ε c c' ∧
      Upto ε (1 - c) (1 - c') ∧
        Tendsto (fun n : ℕ => |X (manyCases n c) - X (manyCases n c')|) atTop
          (𝓝 (|1 + b * β| * ε / |β|)) :=
  exists_gap_of h0 (1 + b * β) hε (Y := fun n c => X (manyCases n c)) fun n {c} c0 c1 => by
    rw [← h.manyCases_mean hm n c0 c1, Real.logb_rpow two_pos (by norm_num)]

/-- **the errors that wrong chances can cause**: all differences in power between two situations
that differ only in the chances, each of them right up to the factor `2^ε`.

* `X`: the metric
* `ε`: the error of the chances, in bits

The result is the set of these numbers. -/
def chanceErrors (X : Situation → ℝ) (ε : ℝ) : Set ℝ :=
  {d | ∃ (S : Situation) (L : S.menu.Opt → S.Out → ℝ), S.Ok ∧ (∀ i, IsLaw (L i)) ∧
    (∀ i y, Upto ε (S.menu.law i y) (L i y)) ∧
      d = |X S - X ⟨S.Out, ⟨S.menu.Opt, L⟩, S.vol, S.delay⟩|}

/-- no bound for these errors is below `|1 + bβ| ε/|β|`.

* `X`: the metric (implicit)
* `β`: the order of the mean after a seen lot (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `h`: `SureForm X b s`
* `hm`: `AxiomSeenLotMean β X`
* `h0`: `β ≠ 0`
* `hε`: `0 ≤ ε`
* `B`: a bound for the errors (implicit)
* `hB`: `B ∈ upperBounds (chanceErrors X ε)`

The result is the inequality. -/
theorem SureForm.le_of_upper (h : SureForm X b s) (hm : AxiomSeenLotMean β X) (h0 : β ≠ 0)
    (hε : 0 ≤ ε) {B : ℝ} (hB : B ∈ upperBounds (chanceErrors X ε)) :
    |1 + b * β| * ε / |β| ≤ B := by
  obtain ⟨c, c', c0, c1, c0', c1', hu, hu', ht⟩ := h.exists_gap hm h0 hε
  exact le_of_tendsto' ht fun n => hB ⟨manyCases n c, (manyCases n c').menu.law,
    ok_manyCases n c0 c1, (ok_manyCases n c0' c1').menu, manyCases_upto n hu hu', rfl⟩

/-- **with the mean in bits after a seen lot the errors have no bound**, for any `ε > 0`.

* `X`: the metric (implicit)
* `b`: the exponent of the volume of a sure outcome (implicit)
* `s`: the discount rate of a sure outcome (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `h`: `SureForm X b s`
* `hb`: `AxiomSeenLotBits X`
* `hε`: `0 < ε`

The result is the negation. -/
theorem errors_not_bdd (h : SureForm X b s) (hb : AxiomSeenLotBits X) (hε : 0 < ε) :
    ¬ BddAbove (chanceErrors X ε) := by
  rintro ⟨B, hB⟩
  obtain ⟨S, L, hS, hL, hu, hlt⟩ := bits_unbounded h hb hε B
  have := hB ⟨S, L, hS, hL, hu, rfl⟩
  rw [abs_sub_comm] at this
  exact absurd ((le_abs_self _).trans this) (not_le.2 hlt)

/-- the power of sure outcomes under the metric of order `β`: the volume counts with the exponent `ζ
− 1`.

* `β`: the order of the mean after a seen lot (implicit)
* `ζ`: how much certainty counts (implicit)
* `r`: the discount rate (implicit)
* `h0`: `β ≠ 0`
* `h1`: `β ≤ 1`
* `hζ`: `1 ≤ ζ`
* `hz`: `0 < 1 + (ζ - 1) * β`
* `hr`: `0 ≤ r`

The result: the metric has this form for some rate `s`. -/
theorem powerOfOrder_form (h0 : β ≠ 0) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hz : 0 < 1 + (ζ - 1) * β)
    (hr : 0 ≤ r) : ∃ s, SureForm (powerOfOrder β ζ r) (ζ - 1) s := by
  obtain ⟨b, s, h⟩ := (powerOfOrder_options h1 hζ hz hr).exists_form
    (seenLot_of_order h0 (powerOfOrder_mean h0 h1 hζ hz hr))
  have e := h.sure two_pos le_rfl
  rw [powerOfOrder_sure hζ β r two_pos 0, Real.logb_self_eq_one one_lt_two] at e
  have : b = ζ - 1 := by linarith
  exact ⟨s, this ▸ h⟩

/-- **the least bound for the metric of order `β ≠ 0` is `((1 + (ζ−1)β)/|β|) ε` bits**, for every `ε
≥ 0`.

* `β`: the order of the mean after a seen lot (implicit)
* `ζ`: how much certainty counts (implicit)
* `r`: the discount rate (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `h0`: `β ≠ 0`
* `h1`: `β ≤ 1`
* `hζ`: `1 ≤ ζ`
* `hz`: `0 < 1 + (ζ - 1) * β`
* `hr`: `0 ≤ r`
* `hε`: `0 ≤ ε`

The result: this number is the least upper bound of the errors. -/
theorem errors_isLUB (h0 : β ≠ 0) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hz : 0 < 1 + (ζ - 1) * β)
    (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    IsLUB (chanceErrors (powerOfOrder β ζ r) ε) (orderPrice β ζ * ε) := by
  constructor
  · rintro _ ⟨S, L, hS, hL, hu, rfl⟩
    exact rough_order h0 h1 hζ hz r S L ε hS hL hε hu
  · intro B hB
    obtain ⟨s, h⟩ := powerOfOrder_form h0 h1 hζ hz hr
    have := h.le_of_upper (powerOfOrder_mean h0 h1 hζ hz hr) h0 hε hB
    rwa [abs_of_pos hz, mul_div_right_comm] at this

/-- so the axiom holds for this metric just from the constant `orderPrice β ζ` on.

* `K`: the constant: the error of the power for each bit of error in the chances (implicit)
* `β`: the order of the mean after a seen lot (implicit)
* `ζ`: how much certainty counts (implicit)
* `r`: the discount rate (implicit)
* `h0`: `β ≠ 0`
* `h1`: `β ≤ 1`
* `hζ`: `1 ≤ ζ`
* `hz`: `0 < 1 + (ζ - 1) * β`
* `hr`: `0 ≤ r`

The result is the equivalence. -/
theorem rough_order_iff (h0 : β ≠ 0) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hz : 0 < 1 + (ζ - 1) * β)
    (hr : 0 ≤ r) : AxiomRough K (powerOfOrder β ζ r) ↔ orderPrice β ζ ≤ K := by
  constructor
  · intro hK
    have up : K * 1 ∈ upperBounds (chanceErrors (powerOfOrder β ζ r) 1) := by
      rintro _ ⟨S, L, hS, hL, hu, rfl⟩
      exact hK S L 1 hS hL zero_le_one hu
    have := (errors_isLUB h0 h1 hζ hz hr zero_le_one).2 up
    rwa [mul_one, mul_one] at this
  · intro hK S L ε hS hL he hu
    exact (rough_order h0 h1 hζ hz r S L ε hS hL he hu).trans (mul_le_mul_of_nonneg_right hK he)

/-- **among the metrics with the axioms on options and on seen lots, those with a bound for small
errors are exactly those that do not take the mean in bits after a seen lot.**

* `X`: the metric (implicit)
* `hX`: `OptionAxioms X`
* `hs`: `AxiomSeenLot X`

The result is the equivalence. -/
theorem rough_iff (hX : OptionAxioms X) (hs : AxiomSeenLot X) :
    (∃ K, AxiomRough K X) ↔ ¬ AxiomSeenLotBits X := by
  constructor
  · rintro ⟨K, hK⟩ hb
    obtain ⟨b, s, h⟩ := hX.exists_form hs
    exact not_rough_of_bits h hb K hK
  · intro hb
    by_cases hp : AxiomOnlyPossible X
    · exact ⟨0, rough_of_onlyPossible hp⟩
    · obtain ⟨β, ζ, r, h1, hζ, hz, hr, e⟩ := (everyOrder_iff X).1 ⟨hX, hs, hp⟩
      rcases eq_or_ne β 0 with rfl | h0
      · exact absurd ((powerOfOrder_bits hζ hr).congr e) hb
      · exact ⟨_, (rough_order h0 h1 hζ hz r).congr e⟩

/-- **The metrics without goals that have a bound for small errors in the chances.** With the axioms
on options and on seen lots, and if not only what is possible counts, they are exactly the metrics
of an order `β ≤ 1` other than 0. Klyubin's empowerment and its regularised versions are the ones
that are left out.

* `X`: the metric

The result is the equivalence. -/
theorem roughOrder_iff (X : Situation → ℝ) :
    (OptionAxioms X ∧ AxiomSeenLot X ∧ ¬ AxiomOnlyPossible X ∧ ∃ K, AxiomRough K X) ↔
      ∃ β ζ r : ℝ, β ≤ 1 ∧ β ≠ 0 ∧ 1 ≤ ζ ∧ 0 < 1 + (ζ - 1) * β ∧ 0 ≤ r ∧
        ∀ S : Situation, S.Ok → X S = powerOfOrder β ζ r S := by
  constructor
  · rintro ⟨hX, hs, hp, hK⟩
    obtain ⟨β, ζ, r, h1, hζ, hz, hr, e⟩ := (everyOrder_iff X).1 ⟨hX, hs, hp⟩
    refine ⟨β, ζ, r, h1, ?_, hζ, hz, hr, e⟩
    rintro rfl
    exact (rough_iff hX hs).1 hK ((powerOfOrder_bits hζ hr).congr e)
  · rintro ⟨β, ζ, r, h1, h0, hζ, hz, hr, e⟩
    obtain ⟨hX, hs, hp⟩ := (everyOrder_iff X).2 ⟨β, ζ, r, h1, hζ, hz, hr, e⟩
    exact ⟨hX, hs, hp, _, (rough_order h0 h1 hζ hz r).congr e⟩

end GoalFree
end SafeAgents
