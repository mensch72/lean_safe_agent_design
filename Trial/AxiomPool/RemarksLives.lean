import Trial.AxiomPool.Compare
import Trial.AxiomPool.OthersAtOnce
import Trial.AxiomPool.OthersBelief
import Trial.Power.RemarksLevels

/-!
# Small facts about lives, about what the others do, and about a large exponent

* **`change_places`**: two persons live through two moments of equal weight, one with the power 0
  and the other one with the power 2. If power is first added up over the persons and then over
  time, the result is the same whether the two change places after the first moment or not. If it is
  first added up over the life of each person, the change raises the result from `−0.04` to `0.18`
  (`change_places_bits`).
* `pennies_belief`: heads or tails. A person who believes that the others show heads with the
  probability `β` has the best mean chance `max β (1 − β)`. The three sure chances of the same
  example are in `pennies_values`.
* **`long_tendsto`**: if the exponent over time and over chance grows without bound, the long-term
  power goes to the lowest power that can occur: the lowest one in a situation in which some time is
  spent with a positive chance.
-/

namespace SafeAgents.Pool

open Finset Filter Topology WholeAgg WholeLow Lives Births

open Others (bestMean otherMix pennies)

/-! ### Two persons who change places -/

/-- Two moments of equal weight, for the rate 1 and the unit 1: the situation `false` for the time
`ln 2`, and then the situation `true` for ever.

The result is a course of events. -/
noncomputable def twoMoments : Course Bool := .move (Real.log 2) false (.stay true)

/-- The step over time for two moments of equal weight.

* `x`: the power at each moment

The result is the power in bits, for the exponent 1. -/
theorem overTime_twoMoments (x : Bool → ℝ) :
    overTime 1 1 1 x twoMoments = levelL 1 ((lowOf 1 (x false) + lowOf 1 (x true)) / 2) := by
  have e : expFactor 1 (Real.log 2) = 1 / 2 := by
    rw [expFactor, one_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [overTime, twoMoments, Course.total, Course.total, e]
  congr 1
  ring

/-- The numbers of the example: the exponent 2 over the persons, 1 over time and over chance, and
the rate and the unit 1.

The result is a list of these numbers. -/
def placeExps : Exps where
  ξ := 2
  η := 1
  θ := 1
  r := 1
  κ := 1
  ξ_pos := two_pos
  η_pos := one_pos
  θ_pos := one_pos
  r_pos := one_pos
  κ_pos := one_pos

/-- Two persons who keep their places: one has the power 0 at both moments, the other one 2.

The result is a population of lives. -/
def keepPlaces : Population (Bool → ℝ) := {(1, fun _ => 0), (1, fun _ => 2)}

/-- Two persons who change places after the first moment: each of them has the power 0 at one moment
and 2 at the other one.

The result is a population of lives. -/
def changePlaces : Population (Bool → ℝ) :=
  {(1, fun s => if s then 2 else 0), (1, fun s => if s then 0 else 2)}

/-- The power of two persons with the powers `a` and `b`, for the exponent 2.

* `a`, `b`: the two powers

The result is the formula. -/
theorem overHumans_pair (a b : ℝ) : overHumans 2 {(1, a), (1, b)} =
    -(1 / 2) * Real.logb 2 ((2 : ℝ) ^ (-(2 * a)) + (2 : ℝ) ^ (-(2 * b))) := by
  simp [overHumans, aggOf, aggLow, levelL, lowOf]

/-- **Two persons who change places.** One has the power 0 and the other one the power 2, at two
moments of equal weight, for the exponent 2 over persons and 1 over time.

The result: first over the persons and then over time, the long-term power is `−½ log₂ (17/16)`
whether they change places after the first moment or not. First over time and then over the persons,
it is the same number if they do not, and `−log₂ (5/8) − ½` if they do. -/
theorem change_places :
    humansTimeChance placeExps Bool (Meas.pure twoMoments) keepPlaces =
        -(1 / 2) * Real.logb 2 (17 / 16) ∧
      humansTimeChance placeExps Bool (Meas.pure twoMoments) changePlaces =
        -(1 / 2) * Real.logb 2 (17 / 16) ∧
      timeChanceHumans placeExps Bool (Meas.pure twoMoments) keepPlaces =
        -(1 / 2) * Real.logb 2 (17 / 16) ∧
      timeChanceHumans placeExps Bool (Meas.pure twoMoments) changePlaces =
        -Real.logb 2 (5 / 8) - 1 / 2 := by
  have p4 : (2 : ℝ) ^ (-(2 * 2) : ℝ) = 1 / 16 := by
    rw [show (-(2 * 2) : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have a1 : overHumans 2 {((1 : ℝ), (0 : ℝ)), (1, 2)} = -(1 / 2) * Real.logb 2 (17 / 16) := by
    rw [overHumans_pair, p4]
    norm_num
  have a2 : overHumans 2 {((1 : ℝ), (2 : ℝ)), (1, 0)} = -(1 / 2) * Real.logb 2 (17 / 16) := by
    rw [overHumans_pair, p4]
    norm_num
  have t : ∀ x : Bool → ℝ, overTime 1 1 1 x twoMoments =
      levelL 1 ((lowOf 1 (x false) + lowOf 1 (x true)) / 2) := overTime_twoMoments
  have c : ∀ a : ℝ, levelL 1 ((lowOf 1 a + lowOf 1 a) / 2) = a := fun a => by
    rw [add_self_div_two, levelL_lowOf one_ne_zero]
  have l0 : lowOf 1 0 = 1 := by simp [lowOf]
  have l2 : lowOf 1 2 = 1 / 4 := by
    rw [lowOf, show (-(1 * 2) : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    norm_num
  have b1 : levelL 1 ((1 + 1 / 4) / 2) = -Real.logb 2 (5 / 8) := by
    rw [levelL]
    norm_num
  have b2 : levelL 1 ((1 / 4 + 1) / 2) = -Real.logb 2 (5 / 8) := by
    rw [levelL]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · show overChance 1 _ (overTime 1 1 1 fun s => overHumans 2 (profile keepPlaces s)) = _
    rw [overChance_pure one_ne_zero, t]
    have h : ∀ s, overHumans 2 (profile keepPlaces s) = -(1 / 2) * Real.logb 2 (17 / 16) :=
      fun s => by simpa [profile, keepPlaces] using a1
    simp only [h, c]
  · show overChance 1 _ (overTime 1 1 1 fun s => overHumans 2 (profile changePlaces s)) = _
    rw [overChance_pure one_ne_zero, t]
    have h1 : overHumans 2 (profile changePlaces false) = -(1 / 2) * Real.logb 2 (17 / 16) := by
      simpa [profile, changePlaces] using a1
    have h2 : overHumans 2 (profile changePlaces true) = -(1 / 2) * Real.logb 2 (17 / 16) := by
      simpa [profile, changePlaces] using a2
    simp only [h1, h2, c]
  · show overHumans 2 (keepPlaces.map fun q => (q.1, overChance 1 _ (overTime 1 1 1 q.2))) = _
    simp only [overChance_pure one_ne_zero, t, keepPlaces, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, c]
    exact a1
  · show overHumans 2 (changePlaces.map fun q => (q.1, overChance 1 _ (overTime 1 1 1 q.2))) = _
    simp only [overChance_pure one_ne_zero, t, changePlaces, Multiset.insert_eq_cons,
      Multiset.map_cons, Multiset.map_singleton, ite_true, Bool.false_eq_true, ite_false, l0, l2,
      b1, b2]
    rw [← Multiset.insert_eq_cons, overHumans_pair]
    have h : (2 : ℝ) ^ (-(2 * -Real.logb 2 (5 / 8))) = (5 / 8) ^ 2 := by
      rw [show -(2 * -Real.logb 2 (5 / 8 : ℝ)) = Real.logb 2 (5 / 8) * (2 : ℕ) by push_cast; ring,
        Real.rpow_mul_natCast two_pos.le, Real.rpow_logb two_pos (by norm_num) (by norm_num)]
    have h8 : (5 / 8 : ℝ) ^ 2 ≠ 0 := by norm_num
    rw [h, ← two_mul, Real.logb_mul two_ne_zero h8, Real.logb_self_eq_one one_lt_two,
      Real.logb_pow]
    push_cast
    ring

/-- The numbers of `change_places` in bits.

The result: `−0.044` and `0.178`, up to 0.0005. -/
theorem change_places_bits : |-(1 / 2) * Real.logb 2 (17 / 16) - -0.044| ≤ 0.0005 ∧
    |-Real.logb 2 (5 / 8) - 1 / 2 - 0.178| ≤ 0.0005 := by
  have h1 := (Remarks.logb_between (x := 17 / 16) (n := 103) (p := 9) (q := 10) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1
  have h2 := (Remarks.logb_between (x := 17 / 16) (n := 34) (p := 2) (q := 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2
  have h3 := (Remarks.logb_between (x := 8 / 5) (n := 59) (p := 40) (q := 41) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1
  have h4 := (Remarks.logb_between (x := 8 / 5) (n := 87) (p := 58) (q := 59) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2
  have e : -Real.logb 2 (5 / 8) = Real.logb 2 (8 / 5) := by rw [← Real.logb_inv]; norm_num
  rw [e]
  norm_num at h1 h2 h3 h4 ⊢
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-! ### Heads or tails -/

/-- **Heads or tails with a belief**: both sides show heads or tails, and the goal is that both show
the same. The person believes that the others show heads with the probability `β`.

* `β`: the probability

The result: the best mean chance is the greater one of `β` and `1 − β`. -/
theorem pennies_belief (β : ℝ) :
    bestMean (fun b : Bool => if b then β else 1 - β) pennies = max β (1 - β) := by
  have h : ∀ a : Bool, otherMix (fun b : Bool => if b then β else 1 - β) pennies a =
      if a then β else 1 - β := fun a => by
    cases a <;> simp [otherMix, pennies]
  refine le_antisymm (sup'_le _ _ fun a _ => ?_) (max_le ?_ ?_)
  · rw [h]
    cases a
    · exact le_max_right _ _
    · exact le_max_left _ _
  · exact (h true).ge.trans (le_sup' _ (mem_univ true))
  · exact (h false).ge.trans (le_sup' _ (mem_univ false))

/-! ### A large exponent over time and chance -/

variable {S : Type}

/-- The discounted total is at most the unit times a bound for the numbers in the situations in
which time is spent.

* `S`: the situations (implicit)
* `r`, `hr`: the rate of discounting, not negative
* `κ`, `hκ`: the unit, not negative
* `y`: a number for each situation (implicit)
* `a`: the bound (implicit)
* `c`: the course (implicit)
* `hc`: no time is negative
* `h`: the bound holds in each situation in which the course spends time

The result is the inequality. -/
theorem total_le_of_spends {r κ : ℝ} (hr : 0 ≤ r) (hκ : 0 ≤ κ) {y : S → ℝ} {a : ℝ} {c : Course S}
    (hc : c.Ok) (h : ∀ s, c.Spends s → y s ≤ a) : c.total r κ y ≤ κ * a := by
  induction c with
  | stay s => exact mul_le_mul_of_nonneg_left (h s rfl) hκ
  | move d s c ih =>
    have h2 := mul_le_mul_of_nonneg_left (ih hc.2 fun s' hs' => h s' (Or.inr hs'))
      (show 0 ≤ expFactor r d from (Real.exp_pos _).le)
    have h1 : κ * (1 - expFactor r d) * y s ≤ κ * (1 - expFactor r d) * a := by
      rcases hc.1.eq_or_lt with h0 | h0
      · have e : expFactor r d = 1 := by simp [expFactor, ← h0]
        rw [e]
        simp
      · exact mul_le_mul_of_nonneg_left (h s (Or.inl ⟨rfl, h0⟩))
          (mul_nonneg hκ (sub_nonneg.2 (expFactor_le_one hr hc.1)))
    simp only [Course.total]
    linarith

/-- A situation in which time is spent has a weight in the discounted total.

* `S`: the situations (implicit)
* `r`, `hr`: the rate of discounting, positive
* `κ`, `hκ`: the unit, positive
* `c`: the course (implicit)
* `hc`: no time is negative
* `s`: the situation (implicit)
* `hs`: the course spends time there

The result: there is a positive weight such that the total of numbers that are not negative is at
least this weight times the number of the situation. -/
theorem exists_weight {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) {c : Course S} (hc : c.Ok) {s : S}
    (hs : c.Spends s) : ∃ w, 0 < w ∧ ∀ y : S → ℝ, (∀ s', 0 ≤ y s') → w * y s ≤ c.total r κ y := by
  induction c with
  | stay u =>
    have hu : u = s := hs
    exact ⟨κ, hκ, fun y _ => by rw [Course.total, hu]⟩
  | move d u c ih =>
    have e0 : 0 < expFactor r d := Real.exp_pos _
    rcases hs with ⟨rfl, hd⟩ | hs
    · have e1 : expFactor r d < 1 := by
        rw [expFactor, ← Real.exp_zero]
        exact Real.exp_lt_exp.2 (neg_neg_of_pos (mul_pos hr hd))
      refine ⟨κ * (1 - expFactor r d), mul_pos hκ (sub_pos.2 e1), fun y hy => ?_⟩
      have h2 : 0 ≤ c.total r κ y := by
        have := total_mono (S := S) hr.le hκ.le (y := fun _ => 0) (z := y) hc.2 fun s' _ => hy s'
        rwa [total_const, mul_zero] at this
      exact le_add_of_nonneg_right (mul_nonneg e0.le h2)
    · obtain ⟨w, hw, h⟩ := ih hc.2 hs
      refine ⟨expFactor r d * w, mul_pos e0 hw, fun y hy => ?_⟩
      have h1 : 0 ≤ κ * (1 - expFactor r d) * y u :=
        mul_nonneg (mul_nonneg hκ.le (sub_nonneg.2 (expFactor_le_one hr.le hc.1))) (hy u)
      have h2 := mul_le_mul_of_nonneg_left (h y hy) e0.le
      simp only [Course.total]
      linarith [mul_assoc (expFactor r d) w (y s)]

/-- **With a growing exponent over time and over chance only the lowest power that can occur
matters.**

* `S`: the situations (implicit)
* `μ`, `hμ`: the prospect, a probability law on courses without negative times
* `r`, `hr`: the rate of discounting, positive
* `κ`, `hκ`: the unit, positive
* `x`: the power in each situation (implicit)
* `s`: a situation (implicit)
* `hs`: with a positive chance some time is spent in it
* `hm`: no situation in which time is spent with a positive chance has a lower power

The result: the long-term power goes to the power in this situation if the exponent, which is the
same over time and over chance, grows without bound. -/
theorem long_tendsto {μ : Prospect S} (hμ : μ.Ok) {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ) {x : S → ℝ}
    {s : S} (hs : μ.Meets s) (hm : ∀ s', μ.Meets s' → x s ≤ x s') :
    Tendsto (fun η => overChance η μ (overTime η r κ x)) atTop (𝓝 (x s)) := by
  obtain ⟨c₀, hc₀, hs₀⟩ := hs
  obtain ⟨w, hw, hwy⟩ := exists_weight hr hκ (hμ.timed c₀ hc₀) hs₀
  have p0 : 0 < μ c₀ := lt_of_le_of_ne (hμ.prob.1 c₀) (Finsupp.mem_support_iff.1 hc₀).symm
  -- the numbers behind the metric
  have form : ∀ η : ℝ, 0 < η → overChance η μ (overTime η r κ x) =
      levelL η (Meas.expect μ fun c => c.total r κ fun s => lowOf η (x s)) := fun η hη =>
    congrArg (levelL η) (Meas.expect_congr fun c hc =>
      lowOf_levelL hη.ne' (total_pos hr.le hκ (hμ.timed c hc) fun _ _ => lowOf_pos _ _))
  have up : ∀ η : ℝ, 0 < η →
      (Meas.expect μ fun c => c.total r κ fun s => lowOf η (x s)) ≤ κ * lowOf η (x s) := by
    intro η hη
    have h1 : (∑ c ∈ μ.support, μ c * (c.total r κ fun s => lowOf η (x s))) ≤
        ∑ c ∈ μ.support, μ c * (κ * lowOf η (x s)) := sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_left (total_le_of_spends hr.le hκ.le (hμ.timed c hc) fun s' hs' =>
        (lowOf_le hη).2 (hm s' ⟨c, hc, hs'⟩)) (hμ.prob.1 c)
    have h2 : ∑ c ∈ μ.support, μ c = 1 := hμ.prob.2
    rw [← sum_mul, h2, one_mul] at h1
    exact h1
  have low : ∀ η : ℝ, 0 < η → μ c₀ * w * lowOf η (x s) ≤
      Meas.expect μ fun c => c.total r κ fun s => lowOf η (x s) := by
    intro η hη
    have h1 := single_le_sum (s := μ.support)
      (f := fun c => μ c * (c.total r κ fun s => lowOf η (x s)))
      (fun c hc => mul_nonneg (hμ.prob.1 c)
        (total_pos hr.le hκ (hμ.timed c hc) fun _ _ => lowOf_pos _ _).le) hc₀
    refine le_trans ?_ h1
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hwy _ fun _ => (lowOf_pos _ _).le) p0.le
  have lim : ∀ a : ℝ, Tendsto (fun η : ℝ => levelL η a + x s) atTop (𝓝 (x s)) := fun a => by
    have := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (-Real.logb 2 a)).add_const (x s)
    simpa [levelL, one_div] using this
  have pos : ∀ η : ℝ, 0 < η →
      0 < Meas.expect μ fun c => c.total r κ fun s => lowOf η (x s) := fun η hη =>
    (mul_pos (mul_pos p0 hw) (lowOf_pos _ _)).trans_le (low η hη)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim κ) (lim (μ c₀ * w)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with η hη
    rw [form η hη, ← levelL_lowOf hη.ne' (x s), ← levelL_mul η hκ (lowOf_pos _ _),
      levelL_le_iff hη (mul_pos hκ (lowOf_pos _ _)) (pos η hη)]
    exact up η hη
  · filter_upwards [eventually_gt_atTop 0] with η hη
    rw [form η hη, ← levelL_lowOf hη.ne' (x s), ← levelL_mul η (mul_pos p0 hw) (lowOf_pos _ _),
      levelL_le_iff hη (pos η hη) (mul_pos (mul_pos p0 hw) (lowOf_pos _ _))]
    exact low η hη

end SafeAgents.Pool
