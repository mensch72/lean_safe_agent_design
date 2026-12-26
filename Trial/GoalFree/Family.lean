import Trial.GoalFree.MeanOrder
import Trial.GoalFree.MeanUnique

/-!
# One list of axioms for the whole family (trial, for review)

`familyPower β ζ r` joins three metrics in one with the number `β` between 0 and 1: the regularised
version of Klyubin's empowerment (`β = 0`), `ζ` times the individual power (`β = 1`), and
`betweenPower β ζ r` in between. `β` is the order of the mean of the numbers of options that the
metric takes after a lot that is seen.

**Main results.**

* `familyPower_axioms`: these metrics meet the five axioms of `OptionAxioms`, take some mean after a
  lot that is seen (`AxiomSeenLot`), and do not rise on average, in bits, when such a lot is drawn
  (`AxiomLotNoGain`).
* `bits_or_mean`: under these axioms the mean is the one in bits, or that of an order between 0 and
  1.
* `family_iff`: the axioms hold exactly for the metrics of the family.
* `family_numbers`: the metric fixes all three numbers.
* `options_noGain_iff`: if the *number of options* does not rise on average when a lot is drawn,
  only `ζ` times the individual power is left.

**Status**: proved with the standard axioms only; no `sorry`. The definitions `AxiomLotNoGain`,
`AxiomLotNoGainOptions` and `familyPower` are for review.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {β ζ r : ℝ}

/-- **To draw a lot that is seen does not raise the metric on average.** Before the lot the metric
is at least the mean, in bits, of its values after the results.

* `X`: the metric

The result is a proposition. -/
def AxiomLotNoGain (X : Situation → ℝ) : Prop := ∀ (C : Type) [Fintype C] (γ : C → ℝ)
  (S : C → Situation), (∀ c, 0 < γ c) → ∑ c, γ c = 1 → (∀ c, (S c).Ok) →
    ∑ c, γ c * X (S c) ≤ X (lot γ S)

/-- **To draw a lot that is seen does not raise the number of options on average.** The same with
the numbers of options `2^X` in the place of the bits `X`.

* `X`: the metric

The result is a proposition. -/
def AxiomLotNoGainOptions (X : Situation → ℝ) : Prop := ∀ (C : Type) [Fintype C] (γ : C → ℝ)
  (S : C → Situation), (∀ c, 0 < γ c) → ∑ c, γ c = 1 → (∀ c, (S c).Ok) →
    ∑ c, γ c * 2 ^ X (S c) ≤ (2 : ℝ) ^ X (lot γ S)

/-- **The metrics from `regKlyubin ζ r` to `ζ` times the individual power.**

* `β`: the order of the mean after a lot that is seen, between 0 and 1: with 0 it is
  `regKlyubin ζ r`, with 1 it is `ζ * power ζ r`
* `ζ`: the exponent of the matching individual power
* `r`: its rate of time
* `S`: the situation

The result is a real, in bits. -/
noncomputable def familyPower (β ζ r : ℝ) (S : Situation) : ℝ :=
  if β = 0 then regKlyubin ζ r S else if β = 1 then ζ * power ζ r S else betweenPower β ζ r S

/-- the family at `β = 0`.

* `ζ`, `r`: the two other numbers

The result is the equation. -/
theorem familyPower_zero (ζ r : ℝ) : familyPower 0 ζ r = regKlyubin ζ r :=
  funext fun _ => ite_eq_left rfl

/-- the family at `β = 1`.

* `ζ`, `r`: the two other numbers

The result is the equation. -/
theorem familyPower_one (ζ r : ℝ) : familyPower 1 ζ r = fun S => ζ * power ζ r S :=
  funext fun _ => (ite_eq_right one_ne_zero).trans (ite_eq_left rfl)

/-- the family between its ends.

* `β`: a number (implicit)
* `h0`, `h1`: `0 < β`; `β < 1`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ`, `r`: the two other numbers

The result is the equation. -/
theorem familyPower_between (h0 : 0 < β) (h1 : β < 1) (ζ r : ℝ) :
    familyPower β ζ r = betweenPower β ζ r :=
  funext fun _ => (ite_eq_right h0.ne').trans (ite_eq_right h1.ne)

/-! ### The metrics of the family meet the axioms -/

/-- a metric that takes a mean of positive order does not rise on average, in bits, when a lot is
drawn.

* `β`: a number (implicit)
* `h0`, `hm`: `0 < β`; `GoalFree.AxiomSeenLotMean β X`
* `X`: the metric (implicit), `β`: the order (implicit), with `h0`: positive, `hm`: the metric takes
  this mean

The result is the axiom for `X`. -/
theorem lotNoGain_of_mean (h0 : 0 < β) (hm : AxiomSeenLotMean β X) : AxiomLotNoGain X := by
  intro C _ γ S hγ hγ1 hS
  have h := (convexOn_rpow_left (b := 2) two_pos).map_sum_le (t := Finset.univ) (w := γ)
    (p := fun c => β * X (S c)) (fun c _ => (hγ c).le) hγ1 fun c _ => Set.mem_univ _
  simp only [smul_eq_mul] at h
  rw [← hm C γ S hγ hγ1 hS, Real.rpow_le_rpow_left_iff one_lt_two] at h
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h) h0
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _

/-- a metric that takes a mean of positive order meets `AxiomSeenLot`.

* `β`: a number (implicit)
* `h0`, `hm`: `0 < β`; `GoalFree.AxiomSeenLotMean β X`
* `X`: the metric (implicit), `β`: the order (implicit), with `h0`: positive, `hm`: the metric takes
  this mean

The result is the axiom for `X`. -/
theorem seenLot_of_mean (h0 : 0 < β) (hm : AxiomSeenLotMean β X) : AxiomSeenLot X :=
  ⟨fun x => 2 ^ (β * x), fun _ _ h =>
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left h h0), hm⟩

/-- the metrics of the family with `β > 0` take the mean of order `β` after a lot that is seen.

* `β`: a number (implicit)
* `ζ`: the exponent of the matching individual power (implicit)
* `r`: the discount rate (implicit)
* `h0`, `h1`, `hζ`, `hr`: `0 < β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `β` (implicit), with `h0`, `h1`: positive and at most 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0

The result is the conjunction of the option axioms and this mean. -/
theorem familyPower_mean (h0 : 0 < β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    OptionAxioms (familyPower β ζ r) ∧ AxiomSeenLotMean β (familyPower β ζ r) := by
  rcases h1.eq_or_lt with rfl | h1
  · rw [familyPower_one]
    obtain ⟨h, h2⟩ := (optionsMean_iff _).2 ⟨ζ, r, hζ, hr, fun _ _ => rfl⟩
    exact ⟨h, fun C _ γ S hγ hγ1 hS => by simpa only [one_mul] using h2 C γ S hγ hγ1 hS⟩
  · rw [familyPower_between h0 h1]
    exact betweenPower_axioms h0 h1 hζ hr

/-- **the metrics of the family meet all axioms of the list.**

* `β`: a number (implicit)
* `ζ`: the exponent of the matching individual power (implicit)
* `r`: the discount rate (implicit)
* `h0`, `h1`, `hζ`, `hr`: `0 ≤ β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `β` (implicit), with `h0`, `h1`: at least 0 and at most 1
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: at least 0

The result is the conjunction of the axioms. -/
theorem familyPower_axioms (h0 : 0 ≤ β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    OptionAxioms (familyPower β ζ r) ∧ AxiomSeenLot (familyPower β ζ r) ∧
      AxiomLotNoGain (familyPower β ζ r) := by
  rcases h0.eq_or_lt with rfl | h0
  · rw [familyPower_zero]
    have h := (regAxioms_iff (regKlyubin ζ r)).2 ⟨ζ, r, hζ, hr, fun _ _ => rfl⟩
    exact ⟨optionAxioms_regKlyubin hζ hr, h.shared.seenLot, fun C _ γ S hγ hγ1 hS =>
      (h.seenLotBits C γ S hγ hγ1 hS).ge⟩
  · have key := familyPower_mean h0 h1 hζ hr
    exact ⟨key.1, seenLot_of_mean h0 key.2, lotNoGain_of_mean h0 key.2⟩

/-- **a sure outcome has the same value for all orders.**

* `ζ`: the exponent of the matching individual power (implicit)
* `β`: a number
* `a`: a number (implicit)
* `hζ`, `ha`: `1 ≤ ζ`; `0 < a`
* `β` (implicit), with `h0`, `h1`: at least 0 and at most 1
* `ζ` (implicit), with `hζ`: at least 1
* `r`: any real
* `a` (implicit), with `ha`: the volume, positive
* `δ`: the delay

The result is the value. -/
theorem familyPower_sure (hζ : 1 ≤ ζ) (β r : ℝ) {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    familyPower β ζ r (sure a δ) = -((ζ - 1) * Real.logb 2 a) - ζ * r / Real.log 2 * δ := by
  have z0 : 0 < ζ := one_pos.trans_le hζ
  unfold familyPower
  split_ifs with h0 h1
  · exact regKlyubin_sure ζ r a δ
  · rw [power_sure z0 r ha δ]
    field_simp
    ring
  · exact betweenPower_sure h0 ζ r ha δ

/-! ### No other metric meets them -/

/-- the option axioms and a mean after a lot that is seen contain the four shared axioms.

* `hX`, `hs`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLot X`
* `X`: the metric (implicit), with `hX`: the option axioms, `hs`: some mean

The result is the list of the four. -/
theorem OptionAxioms.shared (hX : OptionAxioms X) (hs : AxiomSeenLot X) : AxiomsShared X :=
  ⟨hX.unsteered, hX.morePlans, hX.oneAfterOther, hs⟩

/-- **the mean after a lot that is seen is the one in bits, or that of an order between 0 and 1.**

* `hX`, `hs`, `hg`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLot X`; `GoalFree.AxiomLotNoGain
  X`
* `X`: the metric (implicit), with `hX`: the option axioms, `hs`: some mean, `hg`: a lot that is
  drawn does not raise the metric on average

The result is the alternative. -/
theorem bits_or_mean (hX : OptionAxioms X) (hs : AxiomSeenLot X) (hg : AxiomLotNoGain X) :
    AxiomSeenLotBits X ∨ ∃ β, 0 < β ∧ β ≤ 1 ∧ AxiomSeenLotMean β X := by
  have h := hX.shared hs
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  rcases seenLot_form h ⟨_, ok_freeChoice Bool, freeChoice_bool h hX.optionsAdd⟩ with
    hb | ⟨l, l0, hm⟩
  · exact Or.inl hb
  · have hm' : AxiomSeenLotMean l X := hm
    refine Or.inr ⟨l, ?_, order_le_one h hX.optionsAdd hm', hm'⟩
    by_contra hl
    have lneg : l < 0 := lt_of_le_of_ne (not_lt.1 hl) l0
    have x := hg Bool (fun _ => 1 / 2) (fun b => cond b (freeChoice Bool) (sure 1 0))
      (fun _ => one_half_pos) (by rw [Fintype.sum_bool]; norm_num) (ok_cond (ok_freeChoice Bool) o1)
    rw [Fintype.sum_bool] at x
    have x' : 1 / 2 * X (freeChoice Bool) + 1 / 2 * X (sure 1 0)
      ≤ X (lot (fun _ : Bool => 1 / 2) fun b => cond b (freeChoice Bool) (sure 1 0)) := x
    rw [freeChoice_bool h hX.optionsAdd, sureWorld_of h, mul_one, mul_zero, add_zero] at x'
    have e := fairLot_mean h hX.optionsAdd hm'
    have le := Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonpos_left x' lneg.le)
    rw [e] at le
    exact absurd (fairMean_bits_lt l0) le.not_gt

/-- the number of options of a fair lot between 1 and 2 options is less than 3/2, unless the metric
takes the arithmetic mean.

* `hX`, `hs`, `ho`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLot X`;
  `GoalFree.AxiomLotNoGainOptions X`
* `X`: the metric (implicit), with `hX`: the option axioms, `hs`: some mean, `ho`: a lot that is
  drawn does not raise the number of options on average

The result is the arithmetic mean after a lot that is seen. -/
theorem optionsMean_of_noGain (hX : OptionAxioms X) (hs : AxiomSeenLot X)
    (ho : AxiomLotNoGainOptions X) : AxiomSeenLotOptions X := by
  have h := hX.shared hs
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  have x := ho Bool (fun _ => 1 / 2) (fun b => cond b (freeChoice Bool) (sure 1 0))
    (fun _ => one_half_pos) (by rw [Fintype.sum_bool]; norm_num) (ok_cond (ok_freeChoice Bool) o1)
  rw [Fintype.sum_bool] at x
  have x' : 1 / 2 * (2 : ℝ) ^ X (freeChoice Bool) + 1 / 2 * 2 ^ X (sure 1 0)
    ≤ 2 ^ X (lot (fun _ : Bool => 1 / 2) fun b => cond b (freeChoice Bool) (sure 1 0)) := x
  rw [freeChoice_bool h hX.optionsAdd, sureWorld_of h, Real.rpow_one, Real.rpow_zero] at x'
  have bits : ∀ {t : ℝ}, t ≤ 1 / 2 → (2 : ℝ) ^ t < 1 / 2 * 2 + 1 / 2 * 1 := fun {t} ht => by
    have a := Real.rpow_le_rpow_of_exponent_le one_le_two ht
    have b := fairMean_bits_lt one_ne_zero
    rw [one_mul, Real.rpow_one] at b
    linarith
  rcases seenLot_form h ⟨_, ok_freeChoice Bool, freeChoice_bool h hX.optionsAdd⟩ with
    hb | ⟨l, l0, hm⟩
  · exact absurd (bits (fairLot_bits h hX.optionsAdd hb).le) x'.not_gt
  · have hm' : AxiomSeenLotMean l X := hm
    have e := fairLot_mean h hX.optionsAdd hm'
    rcases (order_le_one h hX.optionsAdd hm').eq_or_lt with rfl | l1
    · exact fun C _ γ S hγ hγ1 hS => by simpa only [one_mul] using hm C γ S hγ hγ1 hS
    · exfalso
      rcases l0.lt_or_gt with lneg | lpos
      · refine absurd (bits ?_) x'.not_gt
        have lt := fairMean_bits_lt l0
        rw [← e, Real.rpow_lt_rpow_left_iff one_lt_two] at lt
        by_contra hx
        have := mul_lt_mul_of_neg_left (not_le.1 hx) lneg
        linarith
      · have lt := fairMean_lt lpos l1 e
        rw [one_mul, Real.rpow_one] at lt
        linarith

/-- the option axioms depend only on the values for situations with their laws.

* `hY`, `h`: `GoalFree.OptionAxioms Y`; `∀ (S : GoalFree.Situation), S.Ok → X S = Y S`
* `X`, `Y`: the two metrics (implicit), with `hY`: the axioms for the second, `h`: they agree on all
  situations with their laws

The result is the list for the first. -/
theorem OptionAxioms.congr {Y : Situation → ℝ} (hY : OptionAxioms Y)
    (h : ∀ S : Situation, S.Ok → X S = Y S) : OptionAxioms X := by
  refine ⟨fun S Ω _ κ d hS hκ hs hd => ?_, fun Ω _ v d M L hv hd hM hL hw => ?_,
    fun S Ω _ v d hS hv hd => ?_, fun S T hS hT => ?_, fun S T hS hT => ?_⟩
  · rw [h _ (hS.noise hκ hs hd), h _ hS]
    exact hY.unsteered S Ω κ d hS hκ hs hd
  · rw [h _ ⟨hM, hv, hd⟩, h _ ⟨hL, hv, hd⟩]
    exact hY.morePlans Ω v d M L hv hd hM hL hw
  · rw [h _ (hS.idle hv hd), h _ hS]
    exact hY.outOfReach S Ω v d hS hv hd
  · rw [h _ (hS.andThen hT), h _ hS, h _ hT]
    exact hY.oneAfterOther S T hS hT
  · rw [h _ (hS.choice hT), h _ hS, h _ hT]
    exact hY.optionsAdd S T hS hT

/-- **The list holds exactly for the family.** A metric meets the five option axioms, takes some
mean after a lot that is seen, and does not rise on average when such a lot is drawn, if and only if
it is a metric of the family, for some `β` between 0 and 1, `ζ ≥ 1` and `r ≥ 0`.

* `X`: the metric

The result is the equivalence. -/
theorem family_iff (X : Situation → ℝ) :
    (OptionAxioms X ∧ AxiomSeenLot X ∧ AxiomLotNoGain X) ↔
      ∃ β ζ r : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
        ∀ S : Situation, S.Ok → X S = familyPower β ζ r S := by
  constructor
  · rintro ⟨hX, hs, hg⟩
    rcases bits_or_mean hX hs hg with hb | ⟨β, h0, h1, hm⟩
    · obtain ⟨ζ, r, hζ, hr, e⟩ := regKlyubin_unique
        ⟨hX.unsteered, hX.morePlans, hX.oneAfterOther, hb, hX.optionsAdd⟩
      exact ⟨0, ζ, r, le_rfl, zero_le_one, hζ, hr, by rwa [familyPower_zero]⟩
    · rcases h1.eq_or_lt with rfl | h1
      · obtain ⟨ζ, r, hζ, hr, e⟩ := (optionsMean_iff X).1 ⟨hX, fun C _ γ S hγ hγ1 hS => by
          simpa only [one_mul] using hm C γ S hγ hγ1 hS⟩
        exact ⟨1, ζ, r, zero_le_one, le_rfl, hζ, hr, by rwa [familyPower_one]⟩
      · obtain ⟨ζ, r, hζ, hr, e⟩ := betweenPower_unique h0 h1 hX hm
        exact ⟨β, ζ, r, h0.le, h1.le, hζ, hr, by rwa [familyPower_between h0 h1]⟩
  · rintro ⟨β, ζ, r, h0, h1, hζ, hr, e⟩
    obtain ⟨hY, ⟨φ, hφ, hl⟩, hg⟩ := familyPower_axioms h0 h1 hζ hr
    refine ⟨hY.congr e, ⟨φ, hφ, fun C _ γ S hγ hγ1 hS => ?_⟩, fun C _ γ S hγ hγ1 hS => ?_⟩
    · rw [e _ (ok_lot hγ hγ1 hS), hl C γ S hγ hγ1 hS]
      exact Finset.sum_congr rfl fun c _ => by rw [e _ (hS c)]
    · rw [e _ (ok_lot hγ hγ1 hS)]
      refine le_trans (le_of_eq ?_) (hg C γ S hγ hγ1 hS)
      exact Finset.sum_congr rfl fun c _ => by rw [e _ (hS c)]

/-- **the metric fixes all three numbers.**

* `h0`, `h1`, `hζ`, `hr`: `0 ≤ β`; `β ≤ 1`; `1 ≤ ζ`; `0 ≤ r`
* `h0'`, `h1'`, `hζ'`, `hr'`: `0 ≤ β'`; `β' ≤ 1`; `1 ≤ ζ'`; `0 ≤ r'`
* `β`, `ζ`, `r` and `β'`, `ζ'`, `r'`: two triples (implicit), with `h0` to `hr'`: in their ranges
* `h`: the two metrics agree on all situations with their laws

The result is the conjunction of the three equations. -/
theorem family_numbers {β' ζ' r' : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hr : 0 ≤ r)
    (h0' : 0 ≤ β') (h1' : β' ≤ 1) (hζ' : 1 ≤ ζ') (hr' : 0 ≤ r')
    (h : ∀ S : Situation, S.Ok → familyPower β ζ r S = familyPower β' ζ' r' S) :
    β = β' ∧ ζ = ζ' ∧ r = r' := by
  obtain ⟨hX, hs, -⟩ := familyPower_axioms h0 h1 hζ hr
  have hS := hX.shared hs
  have mean : ∀ {β' ζ' r' : ℝ}, 0 < β' → β' ≤ 1 → 1 ≤ ζ' → 0 ≤ r' →
      (∀ S : Situation, S.Ok → familyPower β ζ r S = familyPower β' ζ' r' S) →
        AxiomSeenLotMean β' (familyPower β ζ r) := fun h0 h1 hζ hr h C _ γ S hγ hγ1 hS => by
    rw [h _ (ok_lot hγ hγ1 hS), (familyPower_mean h0 h1 hζ hr).2 C γ S hγ hγ1 hS]
    exact Finset.sum_congr rfl fun c _ => by rw [h _ (hS c)]
  have bits : ∀ {ζ' r' : ℝ}, 1 ≤ ζ' → 0 ≤ r' →
      (∀ S : Situation, S.Ok → familyPower β ζ r S = familyPower 0 ζ' r' S) →
        AxiomSeenLotBits (familyPower β ζ r) := fun {ζ' r'} hζ hr h C _ γ S hγ hγ1 hS => by
    have hb := ((regAxioms_iff (regKlyubin ζ' r')).2 ⟨ζ', r', hζ, hr, fun _ _ => rfl⟩).seenLotBits
    rw [familyPower_zero] at h
    rw [h _ (ok_lot hγ hγ1 hS), hb C γ S hγ hγ1 hS]
    exact Finset.sum_congr rfl fun c _ => by rw [h _ (hS c)]
  refine ⟨?_, regKlyubin_numbers (one_pos.trans_le hζ).ne' fun a δ ha hδ => ?_⟩
  · rcases h0.eq_or_lt with rfl | b0
    · rcases h0'.eq_or_lt with e | b0'
      · exact e
      · exact (not_mean_of_bits hS hX.optionsAdd b0'.ne' (mean b0' h1' hζ' hr' h)
          (bits hζ hr fun _ _ => rfl)).elim
    · rcases h0'.eq_or_lt with rfl | b0'
      · exact (not_mean_of_bits hS hX.optionsAdd b0.ne' (mean b0 h1 hζ hr fun _ _ => rfl)
          (bits hζ' hr' h)).elim
      · exact order_unique hS hX.optionsAdd b0 b0' (mean b0 h1 hζ hr fun _ _ => rfl)
          (mean b0' h1' hζ' hr' h)
  · have e := h _ (ok_sure ha hδ)
    rwa [familyPower_sure hζ β r ha δ, familyPower_sure hζ' β' r' ha δ, ← regKlyubin_sure,
      ← regKlyubin_sure] at e

/-- **If the number of options does not rise on average when a lot is drawn, only `ζ` times the
individual power is left.** In place of a mean this asks for an inequality only.

* `X`: the metric

The result is the equivalence. -/
theorem options_noGain_iff (X : Situation → ℝ) :
    (OptionAxioms X ∧ AxiomSeenLot X ∧ AxiomLotNoGainOptions X) ↔
      ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : Situation, S.Ok → X S = ζ * power ζ r S := by
  rw [← optionsMean_iff]
  refine ⟨fun ⟨hX, hs, ho⟩ => ⟨hX, optionsMean_of_noGain hX hs ho⟩, fun ⟨hX, hm⟩ =>
    ⟨hX, (hX.shared_of_mean hm).seenLot, fun C _ γ S hγ hγ1 hS => (hm C γ S hγ hγ1 hS).ge⟩⟩

end GoalFree

end SafeAgents
