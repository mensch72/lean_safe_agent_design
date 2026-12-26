import Trial.GoalFree.VersionsMeanTimeSteps

/-!
# Average times when outcomes blur

If chance turns the outcomes of a situation into others, each new outcome may get the average of the
times of the outcomes from which it comes, weighted by the volumes that they bring. The present
axioms ask for a time that is not earlier than any of these. This file says which metrics meet the
list with average times, `MeanTimeAxioms`.

* **`meanTime_iff`**: They are exactly the present metrics without discounting: the individual power
  `power ζ 0` with an exponent `ζ ≥ 1`.
* `MeanTimeAxioms.retime_eq`: So time does not count. The reason: a rare case with great volumes and
  other times moves the average times at next to no cost.
* `power_unsteeredMean_iff`: Among the metrics `power ζ r`, the axiom on unsteered changes with
  average times holds exactly for `ζ ≥ 1` and `r = 0`.
* `blur_example`: With discounting, a blur can raise power: a late outcome is merged with one that
  no plan can bring about, but that would come at once.
-/

namespace SafeAgents.GoalFree

open Pool

variable {X : Situation → ℝ}

namespace MeanTimeAxioms

variable (hX : MeanTimeAxioms X)

include hX

omit hX in
/-- an inequality with a loss that vanishes with the share `θ` holds without the loss.

* `a`, `b`, `c`: the two sides and the factor of the loss (implicit)
* `h`: the inequality with the loss, for every share between 0 and 1

The result is the inequality without it. -/
theorem le_of_shares {a b c : ℝ}
    (h : ∀ θ : ℝ, 0 < θ → θ < 1 → a ≤ b + c * Real.logb 2 (1 - θ)) : a ≤ b := by
  have lim : Filter.Tendsto (fun θ : ℝ => b + c * Real.logb 2 (1 - θ)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds b) := by
    have h1 : ContinuousAt (fun θ : ℝ => b + c * Real.logb 2 (1 - θ)) 0 := by
      refine continuousAt_const.add (continuousAt_const.mul ?_)
      exact (continuousAt_const.sub continuousAt_id).logb
        (by show (1 : ℝ) - 0 ≠ 0; norm_num)
    have h2 := h1.tendsto
    simp only [sub_zero, Real.logb_one, mul_zero, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
    fun θ hθ => h θ hθ.1 hθ.2)

/-- **everything comes later by the same time**: this adds what one sure outcome of volume 1 and
this delay is worth.

* `X`: the metric (implicit)
* `hX`: it meets the axioms with average delays
* `S`: the situation (implicit)
* `hS`: its laws hold
* `d`: the delays before (implicit)
* `hd`: it is not negative
* `δ`: the further delay (implicit)
* `hδ`: it is not negative

The result is the equation. -/
theorem later_eq {S : Situation} (hS : S.Ok) {d : S.Out → ℝ} (hd : ∀ y, 0 ≤ d y) {δ : ℝ}
    (hδ : 0 ≤ δ) : X (S.retime fun y => d y + δ) = X (S.retime d) + X (sure 1 δ) := by
  have h0 := hX.rescale_now (ok_sure one_pos (le_refl 0)) one_pos fun _ => le_refl 0
  have h1 : (sure 1 0).rescale 1 (fun _ => 0) = sure 1 0 := by
    unfold Situation.rescale sure
    congr 1
    exact funext fun _ => mul_one 1
  have h2 : X (sure 1 0) = 0 := by
    rw [h1] at h0
    exact left_eq_add.1 h0
  rw [← hX.rescale_eq hS one_pos hδ hd, hX.rescale_now hS one_pos fun y => add_nonneg (hd y) hδ,
    h2, add_zero]

/-- **a sure time costs nothing.**

* `X`: the metric (implicit)
* `hX`: it meets the axioms with average delays
* `ζ`: the exponent (implicit)
* `hζ`: it is at least 1
* `hs`: one sure outcome that takes no time is worth what the metric with exponent `ζ` says
* `δ`: a delay (implicit)
* `hδ`: it is not negative

The result says that one sure outcome of volume 1 with this delay is worth 0. -/
theorem sure_later {ζ : ℝ} (hζ : 1 ≤ ζ)
    (hs : ∀ w : ℝ, 0 < w → X (sure w 0) = (1 - ζ) / ζ * Real.logb 2 w) {δ : ℝ} (hδ : 0 ≤ δ) :
    X (sure 1 δ) = 0 := by
  have o1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
  have f0 : X (sure 1 0) = 0 := by rw [hs 1 one_pos, Real.logb_one, mul_zero]
  have add : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → X (sure 1 (a + b)) = X (sure 1 a) + X (sure 1 b) :=
    fun a b ha hb => hX.later_eq o1 (fun _ => ha) hb
  have half : Real.logb 2 (1 - 1 / 2) = -1 := by
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  have up : ∀ a : ℝ, 0 ≤ a → X (sure 1 a) ≤ (ζ - 1) / ζ := fun a ha => by
    have h := hX.between_le hζ hs o1 (d := fun _ => 0) (t := fun _ => 2 * a) (fun _ => le_rfl)
      (fun _ => by positivity) one_half_pos one_half_lt_one
    have e : (sure 1 0).retime (fun _ => (1 - 1 / 2) * 0 + 1 / 2 * (2 * a)) = sure 1 a := by
      unfold Situation.retime sure
      congr 1
      exact funext fun _ => by ring
    rw [e, half] at h
    have h' : X (sure 1 a) ≤ X (sure 1 0) + (1 - ζ) / ζ * -1 := h
    rw [f0] at h'
    refine h'.trans (le_of_eq ?_)
    ring
  have low : ∀ a : ℝ, 0 ≤ a → -((ζ - 1) / ζ) ≤ X (sure 1 a) := fun a ha => by
    have h := hX.between_le hζ hs o1 (d := fun _ => a + a) (t := fun _ => 0)
      (fun _ => add_nonneg ha ha) (fun _ => le_rfl) one_half_pos one_half_lt_one
    have e : (sure 1 0).retime (fun _ => (1 - 1 / 2) * (a + a) + 1 / 2 * 0) = sure 1 a := by
      unfold Situation.retime sure
      congr 1
      exact funext fun _ => by ring
    rw [e, half] at h
    have h' : X (sure 1 a) ≤ X (sure 1 (a + a)) + (1 - ζ) / ζ * -1 := h
    rw [add a a ha ha] at h'
    have : (1 - ζ) / ζ * -1 = (ζ - 1) / ζ := by ring
    linarith
  have many : ∀ n : ℕ, X (sure 1 (n * δ)) = n * X (sure 1 δ) := fun n => by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul, zero_mul, f0]
    | succ n ih =>
      have h := add (n * δ) δ (by positivity) hδ
      rw [ih] at h
      push_cast
      rw [add_mul, add_mul, one_mul, one_mul, h]
  by_contra hne
  obtain ⟨n, hn⟩ := exists_lt_nsmul (abs_pos.2 hne) ((ζ - 1) / ζ)
  have h1 : |(n : ℝ) * X (sure 1 δ)| ≤ (ζ - 1) / ζ := by
    rw [← many]
    exact abs_le.2 ⟨low _ (by positivity), up _ (by positivity)⟩
  rw [abs_mul, Nat.abs_cast] at h1
  rw [nsmul_eq_mul] at hn
  exact absurd (hn.trans_le h1) (lt_irrefl _)

/-- **time does not count.**

* `X`: the metric (implicit)
* `hX`: it meets the axioms with average delays
* `S`: the situation (implicit)
* `hS`: its laws hold

The result says that `S` has the same power as if nothing took time. -/
theorem retime_eq {S : Situation} (hS : S.Ok) : X S = X (S.retime fun _ => 0) := by
  obtain ⟨ζ, r, hζ, -, h⟩ := goalFree_unique hX.goalFree_now
  have ζ0 : 0 < ζ := zero_lt_one.trans_le hζ
  have hs : ∀ w : ℝ, 0 < w → X (sure w 0) = (1 - ζ) / ζ * Real.logb 2 w := fun w hw => by
    refine (h (sure w 0) (ok_sure hw le_rfl)).trans ?_
    rw [power_sure ζ0 r hw, mul_zero, zero_div, sub_zero]
  have D0 : 0 ≤ ∑ y, S.delay y := Finset.sum_nonneg fun y _ => hS.delay y
  refine le_antisymm (le_of_shares (c := (1 - ζ) / ζ) fun θ h0 h1 => ?_)
    (le_of_shares (c := (1 - ζ) / ζ) fun θ h0 h1 => ?_)
  · have h2 := hX.between_le hζ hs hS (d := fun _ => 0) (t := fun y => S.delay y / θ)
      (fun _ => le_rfl) (fun y => div_nonneg (hS.delay y) h0.le) h0 h1
    have e : (fun y => (1 - θ) * 0 + θ * (S.delay y / θ)) = S.delay :=
      funext fun y => by rw [mul_zero, zero_add, mul_div_cancel₀ _ h0.ne']
    rw [e] at h2
    exact h2
  · have ht : ∀ y, 0 ≤ (∑ x, S.delay x - (1 - θ) * S.delay y) / θ := fun y => by
      have h3 := Finset.single_le_sum (fun x _ => hS.delay x) (Finset.mem_univ y)
      have h4 := mul_nonneg h0.le (hS.delay y)
      exact div_nonneg (by linarith) h0.le
    have h2 := hX.between_le hζ hs hS (d := S.delay) hS.delay ht h0 h1
    have e : (fun y => (1 - θ) * S.delay y + θ * ((∑ x, S.delay x - (1 - θ) * S.delay y) / θ))
        = fun _ => 0 + ∑ x, S.delay x :=
      funext fun y => by rw [mul_div_cancel₀ _ h0.ne']; ring
    rw [e, hX.later_eq hS (fun _ => le_rfl) D0, hX.sure_later hζ hs D0, add_zero] at h2
    exact h2

end MeanTimeAxioms

/-! ### The metrics that meet the axioms -/

/-- the count without discounting does not read the delays.

* `ζ`: the exponent
* `S`: the situation
* `d`: other delays for its outcomes

The result is the equation of the two powers. -/
theorem power_retime (ζ : ℝ) (S : Situation) (d : S.Out → ℝ) :
    power ζ 0 (S.retime d) = power ζ 0 S := by
  unfold power value Situation.retime
  simp only [zero_mul]

/-- **among the present metrics, the axiom holds without discounting and for `ζ ≥ 1`.**

* `ζ`: the exponent (implicit)
* `hζ`: it is at least 1

The result is the axiom on unsteered changes with average delays. -/
theorem power_unsteeredMean {ζ : ℝ} (hζ : 1 ≤ ζ) : AxiomUnsteeredMean (power ζ 0) :=
  fun S Ω _ κ hS hκ hr => by
    have h := power_unsteered hζ le_rfl (S.retime fun _ => 0) Ω κ (fun _ => 0)
      (hS.retime fun _ => le_rfl) hκ hr fun _ _ _ => le_rfl
    rw [power_retime] at h
    have e := power_retime ζ ((S.retime fun _ => 0).noise κ fun _ => 0) (S.meanDelay κ)
    exact e.le.trans h

/-- **the list with average delays singles out the metric without discounting.**

* `X`: a metric

The result says that `X` meets the axioms exactly if it is `power ζ 0` with some `ζ ≥ 1`, on all
situations with their laws. -/
theorem meanTime_iff (X : Situation → ℝ) : MeanTimeAxioms X ↔ ∃ ζ : ℝ, 1 ≤ ζ ∧
    ∀ S : Situation, S.Ok → X S = power ζ 0 S := by
  constructor
  · intro hX
    obtain ⟨ζ, r, hζ, -, h⟩ := goalFree_unique hX.goalFree_now
    refine ⟨ζ, hζ, fun S hS => ?_⟩
    rw [hX.retime_eq hS]
    refine (h (S.retime fun _ => 0) (hS.retime fun _ => le_rfl)).trans ?_
    unfold power value Situation.retime
    simp only [mul_zero, zero_mul]
  · rintro ⟨ζ, hζ, h⟩
    have A := (power_axioms hζ le_rfl).congr h
    refine ⟨fun S Ω _ κ hS hκ hr => ?_, A.morePlans, A.oneAfterOther, A.seenLot, A.lotForChoice⟩
    have h0 := (hS.retime (d := fun _ => 0) fun _ => le_rfl).noise hκ hr
      (d := fun _ => 0) fun _ _ _ => le_rfl
    have h1 : (S.noise κ (S.meanDelay κ)).Ok := h0.retime (d := S.meanDelay κ) fun z =>
      div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg (hS.vol y).le (hκ.1 y z))
        (hS.delay y)) (Finset.sum_nonneg fun y _ => mul_nonneg (hS.vol y).le (hκ.1 y z))
    rw [h _ hS, h _ h1]
    exact power_unsteeredMean hζ S Ω κ hS hκ hr

/-- **the axiom alone, for the present metrics.**

* `ζ`: the exponent (implicit)
* `hζ`: it is positive
* `r`: the rate, any real number

The result says that `power ζ r` meets the axiom with average delays exactly if `ζ ≥ 1` and nothing
is discounted. -/
theorem power_unsteeredMean_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomUnsteeredMean (power ζ r) ↔ 1 ≤ ζ ∧ r = 0 := by
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => h2 ▸ power_unsteeredMean h1⟩
  obtain ⟨h2, h3, h4, h5⟩ := power_rest hζ r
  obtain ⟨ζ', h1, h'⟩ := (meanTime_iff _).1 ⟨h, h2, h3, h4, h5⟩
  obtain ⟨e, e'⟩ := numbers_unique hζ (zero_lt_one.trans_le h1) h'
  exact ⟨e ▸ h1, e'⟩

/-- **with discounting, a blur can raise power.** One sure outcome comes after the time `δ`. A
second one, of the same volume, is out of reach and would come at once. If nobody tells the two
apart any longer, there is one outcome, of volume 2, and its average delay is `δ / 2`.

* `ζ`, `r`: the exponent and the rate (implicit)
* `hζ`: it is positive
* `δ`: the delay (implicit)
* `hδ`: it is not negative

The result is the pair of values, before and after: power rises by `r δ / (2 ln 2) − (ζ − 1) / ζ`,
which is positive if `r > 0` and the delay is long. -/
theorem blur_example {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    power ζ r ((sure 1 δ).idle (fun _ : Unit => 1) fun _ => 0) = -(r * δ / Real.log 2) ∧
      power ζ r (((sure 1 δ).idle (fun _ : Unit => 1) fun _ => 0).noise (fun _ (_ : Unit) => 1)
        (((sure 1 δ).idle (fun _ : Unit => 1) fun _ => 0).meanDelay fun _ (_ : Unit) => 1)) =
        (1 - ζ) / ζ - r * δ / (2 * Real.log 2) := by
  constructor
  · rw [power_outOfReach hζ r _ _ _ _ (ok_sure one_pos hδ) (fun _ => one_pos) fun _ => le_rfl,
      power_sure hζ r one_pos, Real.logb_one, mul_zero, zero_sub]
  · have e : ((sure 1 δ).idle (fun _ : Unit => 1) fun _ => 0).noise (fun _ (_ : Unit) => 1)
        (((sure 1 δ).idle (fun _ : Unit => 1) fun _ => 0).meanDelay fun _ (_ : Unit) => 1)
        = sure 2 (δ / 2) := by
      unfold Situation.noise sure
      congr 1
      · unfold Situation.idle Menu.garble Menu.single
        congr 1
        funext i z
        simp
      · funext z
        show ∑ y : Unit ⊕ Unit, Sum.elim (fun _ => (1 : ℝ)) (fun _ => 1) y * 1 = 2
        rw [Fintype.sum_sum_type]
        norm_num
      · funext z
        show (∑ y : Unit ⊕ Unit, Sum.elim (fun _ => (1 : ℝ)) (fun _ => 1) y * 1 *
          Sum.elim (fun _ => δ) (fun _ => 0) y) /
            (∑ y : Unit ⊕ Unit, Sum.elim (fun _ => (1 : ℝ)) (fun _ => 1) y * 1) = δ / 2
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
        norm_num
    rw [e, power_sure hζ r two_pos, Real.logb_self_eq_one one_lt_two, mul_one]
    ring

end SafeAgents.GoalFree
