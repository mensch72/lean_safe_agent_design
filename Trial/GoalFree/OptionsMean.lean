import Trial.GoalFree.RegularisedLots
import Trial.GoalFree.Unique

/-!
# Counting options in the arithmetic mean: the individual power (trial, for review)

`OptionAxioms` (`Options.lean`) are five axioms without goals that `ζ · power ζ r` and
`regKlyubin ζ r` share, for all `ζ ≥ 1` and `r ≥ 0`. What is left open is how a lot is counted that
the human sees before the choice.

* **`optionsMean_iff`**: with the **arithmetic** mean of the numbers of options `2^X`
  (`AxiomSeenLotOptions`) the axioms hold exactly for the metrics `ζ · power ζ r`.
* `RegUnique.lean`: with the **geometric** mean, that is, with the mean of the bits
  (`AxiomSeenLotBits`), exactly for the metrics `regKlyubin ζ r`.
* `not_seenLotOptions_regKlyubin`, `not_seenLotBits_options`: no metric does both.
* What cannot be left out of the lists: `optionsAdd_needed`, `regUnsteered_needed` (for the one with
  the geometric mean), `outOfReach_needed` (for the one with the arithmetic mean).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. No new definitions.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ}

/-- two equal powers of 2 have equal exponents.

* `h`: `2 ^ a = 2 ^ b`
* `a`, `b`: the exponents (implicit), with `h`: the powers are equal

The result is the equation. -/
theorem eq_of_two_rpow {a b : ℝ} (h : (2 : ℝ) ^ a = 2 ^ b) : a = b := by
  have h1 := congrArg (Real.logb 2) h
  rwa [Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num)] at h1

/-- the axioms with the arithmetic mean contain the four shared axioms; the scale of the lot is
`2^x`.

* `hX`, `hl`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLotOptions X`
* `X`: the metric (implicit), with `hX`: the shared list, `hl`: the arithmetic mean

The result is the list of the four. -/
theorem OptionAxioms.shared_of_mean (hX : OptionAxioms X) (hl : AxiomSeenLotOptions X) :
    AxiomsShared X where
  unsteered := hX.unsteered
  morePlans := hX.morePlans
  oneAfterOther := hX.oneAfterOther
  seenLot := ⟨fun x => (2 : ℝ) ^ x, fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt one_lt_two h, hl⟩

/-- **a larger target gives no more power**: a sure outcome of volume 2 has at most the power 0. For
it arises from an outcome of volume 1 and one that is out of reach, if they are no longer told
apart.

* `hX`, `hS`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomsShared X`
* `X`: the metric (implicit), with `hX`: the shared list, `hS`: the four shared axioms

The result is the inequality. -/
theorem OptionAxioms.sure_two_le (hX : OptionAxioms X) (hS : AxiomsShared X) :
    X (sure 2 0) ≤ 0 := by
  have h1 : (0 : ℝ) < 1 := one_pos
  have hok := ok_sure h1 le_rfl
  have h2 := hX.outOfReach (sure 1 0) Unit (fun _ => 1) (fun _ => 0) hok (fun _ => h1)
    fun _ => le_rfl
  rw [sureWorld_of hS] at h2
  refine (le_of_simulated hS (hok.idle (fun _ => h1) fun _ => le_rfl) (ok_sure two_pos le_rfl)
    (fun _ _ => 1) ⟨fun _ _ => zero_le_one, fun _ => ?_⟩ (fun _ => ?_)
    (fun y _ _ => ?_) fun i => ⟨i, fun _ => ?_⟩).trans h2.le
  · show ∑ _ : Unit, (1 : ℝ) = 1
    norm_num
  · refine ((Fintype.sum_sum_type _).trans ?_).symm
    show ∑ _ : Unit, (1 : ℝ) * 1 + ∑ _ : Unit, (1 : ℝ) * 1 = 2
    norm_num
  · rcases y with y | y <;> exact le_rfl
  · refine ((Fintype.sum_sum_type _).trans ?_).symm
    show ∑ _ : Unit, (1 : ℝ) * 1 + ∑ _ : Unit, (0 : ℝ) * 1 = 1
    norm_num

/-- **with the arithmetic mean a fair lot in the place of a choice costs a fixed amount**: it is
`1 − x`, with `x ≤ 0` the power of a sure outcome of volume 2.

* `hX`, `hl`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLotOptions X`
* `X`: the metric (implicit), with `hX`: the shared list, `hl`: the arithmetic mean

The result is the axiom `AxiomLotLoss`. -/
theorem OptionAxioms.lotLoss_of_mean (hX : OptionAxioms X) (hl : AxiomSeenLotOptions X) :
    AxiomLotLoss X := by
  have hS := hX.shared_of_mean hl
  have hx := hX.sure_two_le hS
  refine ⟨1 - X (sure 2 0), by linarith, fun S T h1 h2 => ?_⟩
  have h3 := hl Bool (fun _ => 1 / 2) (fun b => (cond b S T).andThen (sure 2 0)) half_pos_lot
    half_sum_lot fun b => (ok_cond h1 h2 b).andThen (ok_sure two_pos le_rfl)
  rw [← coin_eq_lot hS h1 h2, Fintype.sum_bool] at h3
  have h4 : ∀ U : Situation, U.Ok → X (U.andThen (sure 2 0)) = X U + X (sure 2 0) :=
    fun U hU => hX.oneAfterOther U _ hU (ok_sure two_pos le_rfl)
  simp only [Bool.cond_true, Bool.cond_false] at h3
  rw [h4 S h1, h4 T h2, Real.rpow_add two_pos, Real.rpow_add two_pos] at h3
  have h5 := hX.optionsAdd S T h1 h2
  have h6 : (2 : ℝ) ^ X (S.coin T) = 2 ^ (X (S.choice T) - (1 - X (sure 2 0))) := by
    rw [h3, show X (S.choice T) - (1 - X (sure 2 0)) = X (S.choice T) + X (sure 2 0) - 1 by ring,
      Real.rpow_sub two_pos, Real.rpow_add two_pos, h5, Real.rpow_one]
    ring
  exact eq_of_two_rpow h6

/-- `ζ` times the individual power counts options: `2^X` is the count `value ζ r`.

* `hζ`, `hS`: `0 < ζ`; `S.Ok`
* `h`: `∀ (S : GoalFree.Situation), S.Ok → X S = ζ * GoalFree.power ζ r S`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate of time (implicit)
* `X`: the metric (implicit), with `h`: it is `ζ · power ζ r` on all situations with their laws
* `S`: the situation (implicit), with `hS`: its laws

The result is the equation. -/
theorem two_rpow_of_eq {ζ r : ℝ} (hζ : 0 < ζ) (h : ∀ S : Situation, S.Ok → X S = ζ * power ζ r S)
    {S : Situation} (hS : S.Ok) : (2 : ℝ) ^ X S = value ζ r S := by
  rw [h S hS, two_rpow_power hζ r hS]

/-- **Five axioms and the arithmetic mean of the numbers of options after a lot that is seen hold
exactly for `ζ · power ζ r`, with `ζ ≥ 1` and `r ≥ 0`.**

* `X`: the metric, in bits

The result is the equivalence. -/
theorem optionsMean_iff (X : Situation → ℝ) : (OptionAxioms X ∧ AxiomSeenLotOptions X) ↔
    ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : Situation, S.Ok → X S = ζ * power ζ r S := by
  constructor
  · rintro ⟨hX, hl⟩
    obtain ⟨c, ζ, r, hc, hζ, hr, h⟩ :=
      (lotLoss_iff X).1 ⟨hX.shared_of_mean hl, hX.lotLoss_of_mean hl⟩
    have ζ0 : 0 < ζ := zero_lt_one.trans_le hζ
    have hok := ok_sure (one_pos : (0 : ℝ) < 1) (le_refl (0 : ℝ))
    have h1 := hX.optionsAdd (sure 1 0) (sure 1 0) hok hok
    have h2 : X (sure 1 0) = 0 := sureWorld_of (hX.shared_of_mean hl)
    rw [h2, Real.rpow_zero, one_add_one_eq_two] at h1
    have h3 : X ((sure 1 0).choice (sure 1 0)) = 1 :=
      eq_of_two_rpow (h1.trans (Real.rpow_one 2).symm)
    have h4 : value ζ r ((sure 1 0).choice (sure 1 0)) = 2 := by
      rw [value_choice ζ r hok hok, value_sure]
      norm_num
    rw [h _ (hok.choice hok), power, h4, Real.logb_self_eq_one one_lt_two, mul_one,
      mul_one_div, div_eq_one_iff_eq ζ0.ne'] at h3
    exact ⟨ζ, r, hζ, hr, fun S hS => by rw [h S hS, h3]⟩
  · rintro ⟨ζ, r, hζ, hr, h⟩
    have ζ0 : 0 < ζ := zero_lt_one.trans_le hζ
    have hS := ((lotLoss_iff X).2 ⟨ζ, ζ, r, ζ0, hζ, hr, h⟩).1
    have e := fun {S : Situation} (hS : S.Ok) => two_rpow_of_eq ζ0 h hS
    refine ⟨⟨hS.unsteered, hS.morePlans, fun S Ω _ v d h1 hv hd => ?_, hS.oneAfterOther,
      fun S T h1 h2 => ?_⟩, fun C _ γ S h0 h1 h2 => ?_⟩
    · rw [h _ (h1.idle hv hd), h _ h1, power_outOfReach ζ0 r S Ω v d h1 hv hd]
    · rw [e (h1.choice h2), e h1, e h2, value_choice ζ r h1 h2]
    · rw [e (ok_lot h0 h1 h2), value_lot ζ r h0 h2]
      exact Finset.sum_congr rfl fun c _ => by rw [e (h2 c)]

/-! ### No metric does both -/

/-- a metric for which options add up over a choice cannot take both means after a lot that is
seen: a fair lot between one sure outcome and the free choice of two has `3/2` options in the
arithmetic mean and `√2` in the geometric one.

* `hX`, `h0`, `hb`: `GoalFree.AxiomOptionsAdd X`; `GoalFree.AxiomSureWorld X`;
  `GoalFree.AxiomSeenLotBits X`
* `X`: the metric (implicit), with `hX`: options add up over a choice, `h0`: a sure outcome has the
  power 0
* `hl`: the arithmetic mean, `hb`: the mean in bits

The result is a contradiction. -/
theorem not_both_means (hX : AxiomOptionsAdd X) (h0 : AxiomSureWorld X)
    (hl : AxiomSeenLotOptions X) (hb : AxiomSeenLotBits X) : False := by
  have hok := ok_sure (one_pos : (0 : ℝ) < 1) (le_refl (0 : ℝ))
  have h1 := hX (sure 1 0) (sure 1 0) hok hok
  have h2 : X (sure 1 0) = 0 := h0
  rw [h2, Real.rpow_zero, one_add_one_eq_two] at h1
  have h3 : X ((sure 1 0).choice (sure 1 0)) = 1 :=
    eq_of_two_rpow (h1.trans (Real.rpow_one 2).symm)
  have hS : ∀ b : Bool, (cond b ((sure 1 0).choice (sure 1 0)) (sure 1 0)).Ok :=
    ok_cond (hok.choice hok) hok
  have a1 := hl Bool (fun _ => 1 / 2) (fun b => cond b ((sure 1 0).choice (sure 1 0)) (sure 1 0))
    half_pos_lot half_sum_lot hS
  have a2 := hb Bool (fun _ => 1 / 2) (fun b => cond b ((sure 1 0).choice (sure 1 0)) (sure 1 0))
    half_pos_lot half_sum_lot hS
  rw [Fintype.sum_bool] at a1 a2
  simp only [Bool.cond_true, Bool.cond_false, h3, h2, Real.rpow_one, Real.rpow_zero] at a1 a2
  rw [a2] at a1
  have a3 : ((2 : ℝ) ^ (1 / 2 * 1 + 1 / 2 * 0 : ℝ)) * 2 ^ (1 / 2 * 1 + 1 / 2 * 0 : ℝ) = 2 := by
    rw [← Real.rpow_add two_pos]
    norm_num
  rw [a1] at a3
  norm_num at a3

/-- **the entropy-regularised version of Klyubin's empowerment fails the axiom on the arithmetic
mean.**

* `ζ`, `r`: the two numbers of the metric, any reals

The result is the negation of the axiom for this metric. -/
theorem not_seenLotOptions_regKlyubin (ζ r : ℝ) : ¬ AxiomSeenLotOptions (regKlyubin ζ r) :=
  fun h => not_both_means (regKlyubin_choice ζ r) (regKlyubin_sureWorld ζ r) h
    (regKlyubin_lot ζ r)

/-- **the individual power, times `ζ`, fails the axiom on the mean in bits.**

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the rate of time (implicit), with `hr`: not negative

The result is the negation of the axiom for this metric. -/
theorem not_seenLotBits_options {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    ¬ AxiomSeenLotBits fun S => ζ * power ζ r S := fun h => by
  have h1 := (optionsMean_iff fun S => ζ * power ζ r S).2 ⟨ζ, r, hζ, hr, fun _ _ => rfl⟩
  exact not_both_means h1.1.optionsAdd (sureWorld_of (h1.1.shared_of_mean h1.2)) h1.2 h

/-- **the axiom on choices cannot be left out of the list for the regularised version**: twice
Klyubin's empowerment meets the other four and is none of the metrics `regKlyubin ζ r`.

The result: the four axioms hold for `2 * klyubin`, and options do not add up. -/
theorem optionsAdd_needed : (AxiomUnsteered fun S => 2 * klyubin S) ∧
    (AxiomMorePlans fun S => 2 * klyubin S) ∧ (AxiomOneAfterOther fun S => 2 * klyubin S) ∧
    (AxiomSeenLotBits fun S => 2 * klyubin S) ∧ ¬ AxiomOptionsAdd fun S => 2 * klyubin S := by
  have hS := klyubin_shared.scale two_pos
  refine ⟨hS.unsteered, hS.morePlans, hS.oneAfterOther, fun C _ γ S h0 h1 h2 => ?_, fun h => ?_⟩
  · show 2 * klyubin (lot γ S) = ∑ c, γ c * (2 * klyubin (S c))
    rw [klyubin_lot h0 h1 h2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  · have hok := ok_sure (one_pos : (0 : ℝ) < 1) (le_refl (0 : ℝ))
    have h1 : (2 : ℝ) ^ (2 * klyubin ((sure 1 0).choice (sure 1 0)))
        = 2 ^ (2 * klyubin (sure 1 0)) + 2 ^ (2 * klyubin (sure 1 0)) :=
      h (sure 1 0) (sure 1 0) hok hok
    have h2 : klyubin (sure 1 0) = 0 := sureWorld_of klyubin_shared
    have h3 : klyubin ((sure 1 0).choice (sure 1 0)) = 1 := by
      have h4 := klyubin_choice hok hok
      rw [h2, Real.rpow_zero, one_add_one_eq_two] at h4
      exact h4.trans (Real.logb_self_eq_one one_lt_two)
    rw [h2, h3, mul_zero, mul_one, Real.rpow_zero, Real.rpow_two] at h1
    norm_num at h1

/-- **the axiom on changes that nobody steers cannot be left out of the list for the regularised
version**: `regKlyubin ζ r` with `0 ≤ ζ < 1` meets the other four. With `ζ = 0` and `r = 0` it is
the greatest entropy of the outcome, relative to the volumes.

* `h0`, `h1`: `0 ≤ ζ`; `ζ < 1`
* `ζ`: the exponent (implicit), with `h0`: not negative, `h1`: less than 1
* `r`: the rate of time, any real

The result: the axiom fails, and the other four hold. -/
theorem regUnsteered_needed {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ < 1) (r : ℝ) :
    ¬ AxiomUnsteered (regKlyubin ζ r) ∧ AxiomMorePlans (regKlyubin ζ r) ∧
      AxiomOneAfterOther (regKlyubin ζ r) ∧ AxiomSeenLotBits (regKlyubin ζ r) ∧
        AxiomOptionsAdd (regKlyubin ζ r) := by
  refine ⟨fun h => ?_, regKlyubin_morePlans h0 r, regKlyubin_andThen ζ r, regKlyubin_lot ζ r,
    regKlyubin_choice ζ r⟩
  have hR : RegAxioms (regKlyubin ζ r) := ⟨h, regKlyubin_morePlans h0 r, regKlyubin_andThen ζ r,
    regKlyubin_lot ζ r, regKlyubin_choice ζ r⟩
  have hO : OptionAxioms (regKlyubin ζ r) := ⟨h, regKlyubin_morePlans h0 r, regKlyubin_idle ζ r,
    regKlyubin_andThen ζ r, regKlyubin_choice ζ r⟩
  have h2 := hO.sure_two_le hR.shared
  rw [regKlyubin_sure, Real.logb_self_eq_one one_lt_two] at h2
  linarith

/-- **the axiom on outcomes out of reach cannot be left out of the list with the arithmetic mean**:
the logarithm of the total volume of all outcomes meets the other five. It does not read what the
person can do.

The result: the axiom fails for this metric, and the other five hold. -/
theorem outOfReach_needed : (¬ AxiomOutOfReach fun S => Real.logb 2 (∑ y, S.vol y)) ∧
    (AxiomUnsteered fun S => Real.logb 2 (∑ y, S.vol y)) ∧
    (AxiomMorePlans fun S => Real.logb 2 (∑ y, S.vol y)) ∧
    (AxiomOneAfterOther fun S => Real.logb 2 (∑ y, S.vol y)) ∧
    (AxiomOptionsAdd fun S => Real.logb 2 (∑ y, S.vol y)) ∧
    AxiomSeenLotOptions fun S => Real.logb 2 (∑ y, S.vol y) := by
  have pos : ∀ S : Situation, S.Ok → 0 < ∑ y, S.vol y := fun S hS => by
    obtain ⟨i, y, hy⟩ := exists_reached hS.menu
    exact Finset.sum_pos (fun y _ => hS.vol y) ⟨y, Finset.mem_univ y⟩
  have e : ∀ S : Situation, S.Ok → (2 : ℝ) ^ Real.logb 2 (∑ y, S.vol y) = ∑ y, S.vol y :=
    fun S hS => Real.rpow_logb two_pos (by norm_num) (pos S hS)
  refine ⟨fun h => ?_, fun S Ω _ κ d hS hκ _ _ => le_of_eq ?_, fun Ω _ v d M L _ _ _ _ _ => le_rfl,
    fun S T hS hT => ?_, fun S T hS hT => ?_, fun C _ γ S h0 h1 hS => ?_⟩
  · have hok := ok_sure (one_pos : (0 : ℝ) < 1) (le_refl (0 : ℝ))
    have h1 := h (sure 1 0) Unit (fun _ => 1) (fun _ => 0) hok (fun _ => one_pos) fun _ => le_rfl
    have h2 : ∑ y, ((sure 1 0).idle (Ω := Unit) (fun _ => 1) fun _ => 0).vol y = 2 := by
      refine (Fintype.sum_sum_type _).trans ?_
      show ∑ _ : Unit, (1 : ℝ) + ∑ _ : Unit, (1 : ℝ) = 2
      norm_num
    have h3 : ∑ y, (sure 1 0).vol y = 1 := by
      show ∑ _ : Unit, (1 : ℝ) = 1
      norm_num
    have h4 : Real.logb 2 (∑ y, ((sure 1 0).idle (Ω := Unit) (fun _ => 1) fun _ => 0).vol y)
        = Real.logb 2 (∑ y, (sure 1 0).vol y) := h1
    rw [h2, h3, Real.logb_one, Real.logb_self_eq_one one_lt_two] at h4
    exact one_ne_zero h4
  · refine congrArg (Real.logb 2) ?_
    show ∑ z, ∑ y, S.vol y * κ y z = ∑ y, S.vol y
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by rw [← Finset.mul_sum, hκ.2, mul_one]
  · have h : ∑ z, (S.andThen T).vol z = (∑ y, S.vol y) * ∑ z, T.vol z := by
      rw [Finset.sum_mul_sum]
      exact Fintype.sum_prod_type _
    show Real.logb 2 (∑ z, (S.andThen T).vol z) = _
    rw [h, Real.logb_mul (pos S hS).ne' (pos T hT).ne']
  · refine (e _ (hS.choice hT)).trans ?_
    rw [e S hS, e T hT]
    exact Fintype.sum_sum_type _
  · refine (e _ (ok_lot h0 h1 hS)).trans ((Fintype.sum_sigma _).trans ?_)
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [e _ (hS c), Finset.mul_sum]
    rfl

end GoalFree

end SafeAgents
