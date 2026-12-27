import SafeAgents.GoalFree.Veil
import Trial.GoalFree.EveryOrder

/-!
# The five axioms on options with any scale after a seen lot: one metric for every order up to 1

**Main theorem.** `everyOrder_iff`: a metric `X` on situations meets

* the five axioms on options (`OptionAxioms`: what nobody steers adds no power; further plans do not
  lower it; outcomes out of reach do not matter; for unrelated situations, one after the other,
  power adds up; over a choice the numbers of options `2^X` add up),
* the axiom that after a lot that is seen it is the mean on *some* increasing scale
  (`AxiomSeenLot`),
* and the chances of the outcomes matter (`¬ AxiomOnlyPossible X`),

if and only if it is `powerOfOrder β ζ r` for numbers `β ≤ 1`, `ζ ≥ 1`, `r ≥ 0` with
`1 + (ζ − 1) β > 0`. The three numbers are unique (`everyOrder_numbers`).

| Order `β` of the mean after a seen lot | Metric |
|---|---|
| 1 | `ζ` times individual power, `ζ * power ζ r` |
| between 0 and 1 | `betweenPower β ζ r` |
| 0, the plain mean in bits | the regularised version of Klyubin's empowerment, `regKlyubin ζ r` |
| below 0 | `lowPower β ζ r` |

`family_iff` is the statement for the orders from 0 to 1 only; there a further axiom
(`AxiomLotNoGain`) bounds the power before a seen lot from below by the mean of the powers after it,
in bits.

**What the last condition leaves out.** `onlyPossible_iff`: among the metrics that meet the other
axioms, only what is possible counts exactly for those with an order `β < 0` for which one sure
outcome with the volume 2 gives `1/β` bits, that is with `1 + (ζ − 1) β = 0`.

Definition: `powerOfOrder`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {β ζ r β' ζ' r' : ℝ}

/-- a mean of an order other than 0 is a mean on an increasing scale.

* `h0`, `hm`: `β ≠ 0`; `GoalFree.AxiomSeenLotMean β X`
* `X`: the metric (implicit), with `hm`: after a seen lot it takes the mean of order `β`
* `β`: the order (implicit), with `h0`: not 0

The result is the axiom, with the scale `β 2^(β x)`. -/
theorem seenLot_of_order (h0 : β ≠ 0) (hm : AxiomSeenLotMean β X) : AxiomSeenLot X := by
  refine ⟨fun x => β * 2 ^ (β * x), fun x y hxy => ?_, fun C _ γ S hγ hγ1 hS => ?_⟩
  · rcases h0.lt_or_gt with n | n
    · exact mul_lt_mul_of_neg_left (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (mul_lt_mul_of_neg_left hxy n)) n
    · exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (mul_lt_mul_of_pos_left hxy n)) n
  · show β * 2 ^ (β * X (lot γ S)) = ∑ c, γ c * (β * 2 ^ (β * X (S c)))
    rw [hm C γ S hγ hγ1 hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring

/-- a metric takes the mean of at most one order other than 0.

* `hX`, `ho`, `h0`, `h0'`, `h`, `h'`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomOptionsAdd X`; `β ≠
  0`; `β' ≠ 0`; `GoalFree.AxiomSeenLotMean β X`; `GoalFree.AxiomSeenLotMean β' X`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms, `ho`: over a choice the options
  add up
* `β`, `β'`: two orders (implicit), with `h0`, `h0'`: not 0, `h`, `h'`: the metric takes both means

The result is the equation. -/
theorem same_order (hX : AxiomsShared X) (ho : AxiomOptionsAdd X) (h0 : β ≠ 0) (h0' : β' ≠ 0)
    (h : AxiomSeenLotMean β X) (h' : AxiomSeenLotMean β' X) : β = β' := by
  obtain ⟨φ, hφ, e⟩ := hX.seenLot
  exact mean_scale_unique hX hX ho ho h0 h0' h h' hφ (fun C _ γ S => e C γ S)
    fun C _ γ S => e C γ S

/-- sure outcomes have a number of options that depends on the volume and the delay by two numbers.

* `hX`, `hs`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLot X`
* `X`: the metric (implicit), with `hX`: it meets the axioms on options, `hs`: after a seen lot it
  is a mean on an increasing scale

The result: the exponent of the volumes and the rate of the delays. -/
theorem OptionAxioms.exists_form (hX : OptionAxioms X) (hs : AxiomSeenLot X) :
    ∃ b s : ℝ, SureForm X b s :=
  exists_sureForm (hX.shared hs) hX.optionsAdd (hX.sure_two_le (hX.shared hs))

/-- **the scale after a seen lot is that of the bits, or that of the numbers of options to one power
`β`, at most 1.**

* `hX`, `hs`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLot X`
* `X`: the metric (implicit), with `hX`: it meets the axioms on options, `hs`: after a seen lot it
  is a mean on an increasing scale

The result: one of the two cases, the second with its order. -/
theorem OptionAxioms.bits_or_order (hX : OptionAxioms X) (hs : AxiomSeenLot X) :
    AxiomSeenLotBits X ∨ ∃ β, β ≠ 0 ∧ β ≤ 1 ∧ AxiomSeenLotMean β X := by
  rcases seenLot_form (hX.shared hs) ⟨_, ok_freeChoice Bool,
    freeChoice_bool (hX.shared hs) hX.optionsAdd⟩ with hb | ⟨β, b0, hm⟩
  · exact Or.inl hb
  · obtain ⟨b, s, h⟩ := hX.exists_form hs
    exact Or.inr ⟨β, b0, h.order_le_one hm, hm⟩

/-- **when only what is possible counts**: exactly for an order `β < 0` and a sure outcome of the
volume 2 with the power `1/β`.

* `hX`, `hs`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLot X`
* `X`: the metric (implicit), with `hX`: it meets the axioms on options, `hs`: after a seen lot it
  is a mean on an increasing scale

The result is the equivalence. -/
theorem onlyPossible_iff (hX : OptionAxioms X) (hs : AxiomSeenLot X) :
    AxiomOnlyPossible X ↔ ∃ β < 0, AxiomSeenLotMean β X ∧ X (sure 2 0) = 1 / β := by
  obtain ⟨b, s, h⟩ := hX.exists_form hs
  have e2 : X (sure 2 0) = -b := by
    rw [h.sure two_pos le_rfl, Real.logb_self_eq_one one_lt_two]
    ring
  constructor
  · intro hp
    rcases hX.bits_or_order hs with hb | ⟨β, b0, -, hm⟩
    · exact (h.not_onlyPossible_of_bits hb hp).elim
    · have z := h.order_of_onlyPossible b0 hm hp
      have n : β < 0 := by
        by_contra hn
        have := mul_nonneg h.vol (not_lt.1 hn)
        linarith
      refine ⟨β, n, hm, ?_⟩
      rw [e2, eq_div_iff b0]
      linarith
  · rintro ⟨β, n, hm, e⟩
    rw [e2, eq_div_iff n.ne] at e
    exact h.onlyPossible (ρ := -β) (neg_pos.2 n) (by rwa [neg_neg]) (by linarith)

/-- **The metric of order `β`**, for any order up to 1.

* `β`: the order of the mean of the numbers of options after a seen lot, at most 1
* `ζ`, `r`: the exponent of the chances and the rate of time, as in `power ζ r`
* `S`: the situation

The result is in bits: `lowPower β ζ r S` for `β < 0`, and `familyPower β ζ r S` from 0 on. -/
noncomputable def powerOfOrder (β ζ r : ℝ) (S : Situation) : ℝ :=
  if β < 0 then lowPower β ζ r S else familyPower β ζ r S

/-- for a negative order it is `lowPower`.

* `h0`: `β < 0`
* `β`: the order (implicit), with `h0`: negative
* `ζ`, `r`: the two other numbers

The result is the equation of the metrics. -/
theorem powerOfOrder_neg (h0 : β < 0) (ζ r : ℝ) : powerOfOrder β ζ r = lowPower β ζ r :=
  funext fun _ => ite_eq_left h0

/-- from the order 0 on it is `familyPower`.

* `h0`: `0 ≤ β`
* `β`: the order (implicit), with `h0`: not negative
* `ζ`, `r`: the two other numbers

The result is the equation of the metrics. -/
theorem powerOfOrder_nonneg (h0 : 0 ≤ β) (ζ r : ℝ) : powerOfOrder β ζ r = familyPower β ζ r :=
  funext fun _ => ite_eq_right h0.not_gt

/-- the power of one sure outcome for a negative order.

* `h0`, `ha`: `β ≠ 0`; `0 < a`
* `β`: the order (implicit), with `h0`: not 0
* `ζ`, `r`: the two other numbers
* `a`: the volume of the outcome (implicit), with `ha`: positive
* `δ`: its delay

The result is the equation; the order does not matter here. -/
theorem lowPower_sure (h0 : β ≠ 0) (ζ r : ℝ) {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    lowPower β ζ r (sure a δ) = -((ζ - 1) * Real.logb 2 a) - ζ * r / Real.log 2 * δ := by
  have same : ∀ p q : {p : (sure a δ).menu.Opt → ℝ // IsLaw p},
      betweenSum β ζ r (sure a δ) p.1 = betweenSum β ζ r (sure a δ) q.1 := fun p q => by
    have e : ∀ p : {p : (sure a δ).menu.Opt → ℝ // IsLaw p}, ∑ i : (sure a δ).menu.Opt,
        p.1 i * (1 : ℝ) ^ ((1 + (ζ - 1) * β) / (1 - β)) = 1 := fun p => by
      simp only [Real.one_rpow, mul_one]
      exact p.2.2
    show ∑ y : Unit, outWeight ζ r (sure a δ) y ^ β * (∑ i : (sure a δ).menu.Opt,
        p.1 i * (1 : ℝ) ^ ((1 + (ζ - 1) * β) / (1 - β))) ^ (1 - β)
      = ∑ y : Unit, outWeight ζ r (sure a δ) y ^ β * (∑ i : (sure a δ).menu.Opt,
        q.1 i * (1 : ℝ) ^ ((1 + (ζ - 1) * β) / (1 - β))) ^ (1 - β)
    rw [e p, e q]
  have ne : Nonempty {p : (sure a δ).menu.Opt → ℝ // IsLaw p} := exists_law (sure a δ).menu
  have p := ne.some
  have hinf : ⨅ q : {p : (sure a δ).menu.Opt → ℝ // IsLaw p}, betweenSum β ζ r (sure a δ) q.1
      = betweenSum β ζ r (sure a δ) p.1 := by
    rw [iInf_congr fun q => same q p, ciInf_const]
  have hsup : ⨆ q : {p : (sure a δ).menu.Opt → ℝ // IsLaw p}, betweenSum β ζ r (sure a δ) q.1
      = betweenSum β ζ r (sure a δ) p.1 := by
    rw [iSup_congr fun q => same q p, ciSup_const]
  rw [← betweenPower_sure h0 ζ r ha δ]
  unfold lowPower betweenPower betweenValue
  rw [hinf, hsup]

/-- the power of one sure outcome, for each order.

* `hζ`, `ha`: `1 ≤ ζ`; `0 < a`
* `ζ`: the exponent of the chances (implicit), with `hζ`: at least 1
* `β`, `r`: the order and the rate of time
* `a`: the volume of the outcome (implicit), with `ha`: positive
* `δ`: its delay

The result is the equation; the order does not matter here. -/
theorem powerOfOrder_sure (hζ : 1 ≤ ζ) (β r : ℝ) {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    powerOfOrder β ζ r (sure a δ) = -((ζ - 1) * Real.logb 2 a) - ζ * r / Real.log 2 * δ := by
  rcases lt_or_ge β 0 with h | h
  · rw [powerOfOrder_neg h, lowPower_sure h.ne ζ r ha δ]
  · rw [powerOfOrder_nonneg h, familyPower_sure hζ β r ha δ]

/-- **the metric of each order meets the axioms on options.**

* `h1`, `hζ`, `hz`, `hr`: `β ≤ 1`; `1 ≤ ζ`; `0 < 1 + (ζ - 1) * β`; `0 ≤ r`
* `β`, `ζ`, `r`: the three numbers (implicit), with `h1`, `hζ`, `hz`, `hr`: their bounds

The result is the list of axioms. -/
theorem powerOfOrder_options (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hz : 0 < 1 + (ζ - 1) * β) (hr : 0 ≤ r) :
    OptionAxioms (powerOfOrder β ζ r) := by
  rcases lt_or_ge β 0 with h | h
  · rw [powerOfOrder_neg h]
    exact (lowPower_axioms h hζ hz hr).1
  · rw [powerOfOrder_nonneg h]
    exact (familyPower_axioms h h1 hζ hr).1

/-- after a seen lot it takes the mean of order `β`.

* `h0`, `h1`, `hζ`, `hz`, `hr`: `β ≠ 0`; `β ≤ 1`; `1 ≤ ζ`; `0 < 1 + (ζ - 1) * β`; `0 ≤ r`
* `β`, `ζ`, `r`: the three numbers (implicit), with `h0`: the order is not 0, `h1`, `hζ`, `hz`,
  `hr`: the bounds

The result is the axiom for this order. -/
theorem powerOfOrder_mean (h0 : β ≠ 0) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hz : 0 < 1 + (ζ - 1) * β)
    (hr : 0 ≤ r) : AxiomSeenLotMean β (powerOfOrder β ζ r) := by
  rcases h0.lt_or_gt with h | h
  · rw [powerOfOrder_neg h]
    exact (lowPower_axioms h hζ hz hr).2
  · rw [powerOfOrder_nonneg h.le]
    exact (familyPower_mean h h1 hζ hr).2

/-- for the order 0 it is the mean in bits.

* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ`, `r`: the two other numbers (implicit), with `hζ`, `hr`: their bounds

The result is the axiom. -/
theorem powerOfOrder_bits (hζ : 1 ≤ ζ) (hr : 0 ≤ r) : AxiomSeenLotBits (powerOfOrder 0 ζ r) := by
  rw [powerOfOrder_nonneg le_rfl, familyPower_zero]
  exact ((regAxioms_iff (regKlyubin ζ r)).2 ⟨ζ, r, hζ, hr, fun _ _ => rfl⟩).seenLotBits

/-- the axiom on seen lots speaks of situations with their laws only.

* `hY`: `GoalFree.AxiomSeenLot Y`
* `h`: `∀ (S : GoalFree.Situation), S.Ok → X S = Y S`
* `X`, `Y`: two metrics (implicit), with `hY`: the second meets the axiom, `h`: they agree on all
  situations with their laws

The result: the first meets the axiom. -/
theorem AxiomSeenLot.congr {Y : Situation → ℝ} (hY : AxiomSeenLot Y)
    (h : ∀ S : Situation, S.Ok → X S = Y S) : AxiomSeenLot X := by
  obtain ⟨φ, hφ, hl⟩ := hY
  refine ⟨φ, hφ, fun C _ γ S hγ hγ1 hS => ?_⟩
  rw [h _ (ok_lot hγ hγ1 hS), hl C γ S hγ hγ1 hS]
  exact Finset.sum_congr rfl fun c _ => by rw [h _ (hS c)]

/-- so does the axiom on the mean in bits.

* `hY`: `GoalFree.AxiomSeenLotBits Y`
* `h`: `∀ (S : GoalFree.Situation), S.Ok → X S = Y S`
* `X`, `Y`: two metrics (implicit), with `hY`: the second meets the axiom, `h`: they agree on all
  situations with their laws

The result: the first meets the axiom. -/
theorem AxiomSeenLotBits.congr {Y : Situation → ℝ} (hY : AxiomSeenLotBits Y)
    (h : ∀ S : Situation, S.Ok → X S = Y S) : AxiomSeenLotBits X := fun C _ γ S hγ hγ1 hS => by
  rw [h _ (ok_lot hγ hγ1 hS), hY C γ S hγ hγ1 hS]
  exact Finset.sum_congr rfl fun c _ => by rw [h _ (hS c)]

/-- **The five axioms on options with any increasing scale after a seen lot, where the chances
matter, leave one metric for each order up to 1 and each admissible pair of the two other numbers.**

* `X`: the metric

The result is the equivalence. -/
theorem everyOrder_iff (X : Situation → ℝ) :
    (OptionAxioms X ∧ AxiomSeenLot X ∧ ¬ AxiomOnlyPossible X) ↔
      ∃ β ζ r : ℝ, β ≤ 1 ∧ 1 ≤ ζ ∧ 0 < 1 + (ζ - 1) * β ∧ 0 ≤ r ∧
        ∀ S : Situation, S.Ok → X S = powerOfOrder β ζ r S := by
  constructor
  · rintro ⟨hX, hs, hp⟩
    have pos : AxiomLotNoGain X → ∃ β ζ r : ℝ, β ≤ 1 ∧ 1 ≤ ζ ∧ 0 < 1 + (ζ - 1) * β ∧ 0 ≤ r ∧
        ∀ S : Situation, S.Ok → X S = powerOfOrder β ζ r S := fun hg => by
      obtain ⟨β, ζ, r, h0, h1, hζ, hr, e⟩ := (family_iff X).1 ⟨hX, hs, hg⟩
      refine ⟨β, ζ, r, h1, hζ, ?_, hr, by rwa [powerOfOrder_nonneg h0]⟩
      linarith [mul_nonneg (sub_nonneg.2 hζ) h0]
    rcases hX.bits_or_order hs with hb | ⟨β, b0, -, hm⟩
    · exact pos fun C _ γ S hγ hγ1 hS => (hb C γ S hγ hγ1 hS).ge
    · rcases b0.lt_or_gt with n | n
      · obtain ⟨b, s, h⟩ := hX.exists_form hs
        have hm' : AxiomSeenLotMean (- -β) X := by rwa [neg_neg]
        have hρ : 0 < -β := neg_pos.2 n
        have le := h.mul_order_le_one hm' hρ
        have ne : b * -β ≠ 1 := fun e => hp (h.onlyPossible hρ hm' e)
        have lt := lt_of_le_of_ne le ne
        refine ⟨β, 1 + b, s * Real.log 2 / (1 + b), n.le.trans zero_le_one,
          le_add_of_nonneg_right h.vol, by linarith, ?_, fun S hS => ?_⟩
        · exact div_nonneg (mul_nonneg h.rate (Real.log_pos one_lt_two).le) (by linarith [h.vol])
        · rw [powerOfOrder_neg n]
          exact h.eq_lowPower hm n (by linarith) hS
      · exact pos (lotNoGain_of_mean n hm)
  · rintro ⟨β, ζ, r, h1, hζ, hz, hr, e⟩
    have hX := (powerOfOrder_options h1 hζ hz hr).congr e
    have hs : AxiomSeenLot X := by
      rcases eq_or_ne β 0 with rfl | b0
      · have hs0 : AxiomSeenLot (powerOfOrder 0 ζ r) :=
          ⟨id, strictMono_id, fun C _ γ S => powerOfOrder_bits hζ hr C γ S⟩
        exact hs0.congr e
      · exact seenLot_of_order b0 ((powerOfOrder_mean b0 h1 hζ hz hr).congr e)
    refine ⟨hX, hs, fun hp => ?_⟩
    obtain ⟨b, s, h⟩ := hX.exists_form hs
    rcases eq_or_ne β 0 with rfl | b0
    · exact h.not_onlyPossible_of_bits ((powerOfOrder_bits hζ hr).congr e) hp
    · have z := h.order_of_onlyPossible b0 ((powerOfOrder_mean b0 h1 hζ hz hr).congr e) hp
      have e2 := e _ (ok_sure two_pos le_rfl)
      rw [h.sure two_pos le_rfl, powerOfOrder_sure hζ β r two_pos 0,
        Real.logb_self_eq_one one_lt_two] at e2
      have : b = ζ - 1 := by linarith
      rw [this] at z
      exact hz.ne' z

/-- **The three numbers are unique.**

* `h1`, `hζ`, `hz`, `hr`: `β ≤ 1`; `1 ≤ ζ`; `0 < 1 + (ζ - 1) * β`; `0 ≤ r`
* `h1'`, `hζ'`, `hz'`, `hr'`: `β' ≤ 1`; `1 ≤ ζ'`; `0 < 1 + (ζ' - 1) * β'`; `0 ≤ r'`
* `h`: `∀ S, S.Ok → GoalFree.powerOfOrder β ζ r S = GoalFree.powerOfOrder β' ζ' r' S`
* `β`, `ζ`, `r`: the numbers of the first metric (implicit), with `h1`, `hζ`, `hz`, `hr`: their
  bounds
* `β'`, `ζ'`, `r'`: the numbers of the second (implicit), with `h1'`, `hζ'`, `hz'`, `hr'`: their
  bounds, `h`: the two metrics agree on all situations with their laws

The result: the three equations. -/
theorem everyOrder_numbers (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (hz : 0 < 1 + (ζ - 1) * β) (hr : 0 ≤ r)
    (h1' : β' ≤ 1) (hζ' : 1 ≤ ζ') (hz' : 0 < 1 + (ζ' - 1) * β') (hr' : 0 ≤ r')
    (h : ∀ S : Situation, S.Ok → powerOfOrder β ζ r S = powerOfOrder β' ζ' r' S) :
    β = β' ∧ ζ = ζ' ∧ r = r' := by
  have hX := powerOfOrder_options h1 hζ hz hr
  have hs := ((everyOrder_iff _).2 ⟨β, ζ, r, h1, hζ, hz, hr, fun _ _ => rfl⟩).2.1
  have hS := hX.shared hs
  refine ⟨?_, regKlyubin_numbers (one_pos.trans_le hζ).ne' fun a δ ha hδ => ?_⟩
  · rcases eq_or_ne β 0 with rfl | b0 <;> rcases eq_or_ne β' 0 with rfl | b0'
    · rfl
    · exact (not_mean_of_bits hS hX.optionsAdd b0' ((powerOfOrder_mean b0' h1' hζ' hz' hr').congr h)
        (powerOfOrder_bits hζ hr)).elim
    · exact (not_mean_of_bits hS hX.optionsAdd b0 (powerOfOrder_mean b0 h1 hζ hz hr)
        ((powerOfOrder_bits hζ' hr').congr h)).elim
    · exact same_order hS hX.optionsAdd b0 b0' (powerOfOrder_mean b0 h1 hζ hz hr)
        ((powerOfOrder_mean b0' h1' hζ' hz' hr').congr h)
  · have e := h _ (ok_sure ha hδ)
    rwa [powerOfOrder_sure hζ β r ha δ, powerOfOrder_sure hζ' β' r' ha δ, ← regKlyubin_sure,
      ← regKlyubin_sure] at e

end GoalFree

end SafeAgents
