import Trial.Steer.StrategicPower
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Power without goals: the scale of a seen lot is linear or exponential (trial, for review)

`ScaleData R ψ` collects what the axioms on seen lots and on one situation after the other say about
the scale `ψ` of the mean (normalised: 0 at 0 and 1 at 1) on the set `R` of the values of a metric:
for any two values their mean on this scale is a value too, and it goes along with adding the same
value to both. `ScaleData.linear_or_exp`: then `ψ x = x` on `R`, or `a ψ x = 2^(l x) − 1` on `R`
with `l ≠ 0`. This is the classical result on means that go along with a shift, here for values that
need not fill an interval.

**Status**: proved with the standard axioms only; no `sorry`. New definition: `ScaleData`, a device
of the proof.
-/

namespace SafeAgents

namespace GoalFree

/-- **What the axioms say about the scale of a seen lot.**

* `R`: the values of the metric; the sum of two values is a value
* `ψ`: the scale

The result is a proposition, the conjunction of the fields. -/
structure ScaleData (R : AddSubsemigroup ℝ) (ψ : ℝ → ℝ) : Prop where
  /-- 0 is a value -/
  zero_mem : (0 : ℝ) ∈ R
  /-- 1 is a value -/
  one_mem : (1 : ℝ) ∈ R
  /-- the scale is strictly increasing -/
  mono : StrictMono ψ
  /-- it is 0 at 0 -/
  zero : ψ 0 = 0
  /-- it is 1 at 1 -/
  one : ψ 1 = 1
  /-- the mean of two values, with the weights `c` and `1 − c`, is a value, also after the same
  value `k`
has been added to both -/
  mean : ∀ x ∈ R, ∀ y ∈ R, ∀ c : ℝ, 0 < c → c < 1 →
    ∃ z ∈ R, ∀ k ∈ R, ψ (z + k) = c * ψ (x + k) + (1 - c) * ψ (y + k)

variable {R : AddSubsemigroup ℝ} {ψ : ℝ → ℝ}

/-- adding a value acts on the scale as an affine map.

* `h`, `hx`, `hk`: `GoalFree.ScaleData R ψ`; `x ∈ R`; `k ∈ R`
* `R`, `ψ`: the values and the scale (implicit), with `h`: their laws
* `x`, `k`: two values (implicit), with `hx`, `hk`: they are in `R`

The result is the equation: `x + k` in terms of `ψ x`, `ψ k` and `ψ (1 + k)`. -/
theorem ScaleData.shift (h : ScaleData R ψ) {x k : ℝ} (hx : x ∈ R) (hk : k ∈ R) :
    ψ (x + k) = (ψ (1 + k) - ψ k) * ψ x + ψ k := by
  have h0 := h.zero_mem
  have h1 := h.one_mem
  have inj := h.mono.injective
  rcases lt_trichotomy (ψ x) 0 with hneg | hz | hpos
  · obtain ⟨z, hz, H⟩ := h.mean 1 h1 x hx (-ψ x / (1 - ψ x))
      (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
    have hd : (1 : ℝ) - ψ x ≠ 0 := by linarith
    have e := H 0 h0
    simp only [add_zero, h.one, mul_one] at e
    have e0 : ψ z = 0 := by rw [e]; field_simp; ring
    have z0 : z = 0 := inj (by rw [e0, h.zero])
    have e2 := H k hk
    rw [z0, zero_add] at e2
    field_simp at e2
    linarith
  · have : x = 0 := inj (by rw [hz, h.zero])
    rw [this, zero_add, h.zero, mul_zero, zero_add]
  · rcases lt_trichotomy (ψ x) 1 with hlt | he | hgt
    · obtain ⟨z, hz, H⟩ := h.mean 1 h1 0 h0 (ψ x) hpos hlt
      have e := H 0 h0
      simp only [add_zero, h.one, h.zero, mul_one, mul_zero] at e
      have zx : z = x := inj e
      have e2 := H k hk
      rw [zx, zero_add] at e2
      linarith
    · have : x = 1 := inj (by rw [he, h.one])
      rw [this, h.one, mul_one, sub_add_cancel]
    · obtain ⟨z, hz, H⟩ := h.mean x hx 0 h0 (1 / ψ x) (by positivity)
        ((div_lt_one (by linarith)).2 hgt)
      have e := H 0 h0
      have hd : ψ x ≠ 0 := by linarith
      simp only [add_zero, h.zero, mul_zero] at e
      have z1 : z = 1 := inj (by rw [e, h.one]; field_simp)
      have e2 := H k hk
      rw [z1, zero_add] at e2
      field_simp at e2
      linarith

/-- the equation of the scale: `ψ(x + k) = ψ x + ψ k + θ ψ x ψ k` with `θ = ψ 2 − 2`.

* `h`, `hx`, `hk`: `GoalFree.ScaleData R ψ`; `x ∈ R`; `k ∈ R`
* `R`, `ψ`: the values and the scale (implicit), with `h`: their laws
* `x`, `k`: two values (implicit), with `hx`, `hk`: they are in `R`

The result is the equation. -/
theorem ScaleData.law (h : ScaleData R ψ) {x k : ℝ} (hx : x ∈ R) (hk : k ∈ R) :
    ψ (x + k) = ψ x + ψ k + (ψ (1 + 1) - 2) * ψ x * ψ k := by
  have a := h.shift hx hk
  have b := h.shift hk hx
  have c := h.shift hk h.one_mem
  have d := h.shift h.one_mem hk
  rw [h.one] at c d
  rw [add_comm k x] at b
  rw [add_comm k 1] at c
  have e : ψ (1 + k) - ψ k = 1 + (ψ (1 + 1) - 2) * ψ k := by rw [c]; ring
  rw [a, e]; ring

/-- an additive, nondecreasing function on the values that is 1 at 1 is the identity.

* `hR`, `hm`, `ha`, `h1`: `1 ∈ R`; `MonotoneOn χ ↑R`; `∀ x ∈ R, ∀ y ∈ R, χ (x + y) = χ x + χ y`; `χ
  1 = 1`
* `hx`: `x ∈ R`
* `R`: the values (implicit), with `hR`: 1 is one of them
* `χ`: the function (implicit), with `hm`: nondecreasing on `R`, `ha`: additive on `R`, `h1`: 1 at 1
* `x`: a value (implicit), with `hx`: it is in `R`

The result is `χ x = x`. -/
theorem eq_id_of_add {χ : ℝ → ℝ} (hR : (1 : ℝ) ∈ R) (hm : MonotoneOn χ R)
    (ha : ∀ x ∈ R, ∀ y ∈ R, χ (x + y) = χ x + χ y) (h1 : χ 1 = 1) {x : ℝ} (hx : x ∈ R) :
    χ x = x := by
  obtain ⟨k, _, hk⟩ := Steerability.monotone_additive_linear R (ω := fun x => χ x)
    (fun x y hxy => hm x.2 y.2 hxy) (fun x y => ha x x.2 y y.2)
  have e := hk ⟨1, hR⟩
  simp only [h1, mul_one] at e
  have := hk ⟨x, hx⟩
  simp only [← e, one_mul] at this
  exact this

/-- **the scale is linear or exponential.**

* `h`: `GoalFree.ScaleData R ψ`
* `R`, `ψ`: the values and the scale (implicit), with `h`: their laws

The result: `ψ x = x` for all values `x`, or there are `l ≠ 0` and `a ≠ 0` with
`a ψ x = 2^(l x) − 1` for all values `x`. -/
theorem ScaleData.linear_or_exp (h : ScaleData R ψ) : (∀ x ∈ R, ψ x = x) ∨
    ∃ l a : ℝ, l ≠ 0 ∧ a ≠ 0 ∧ ∀ x ∈ R, a * ψ x = 2 ^ (l * x) - 1 := by
  set θ := ψ (1 + 1) - 2 with hθ
  have law : ∀ x ∈ R, ∀ k ∈ R, ψ (x + k) = ψ x + ψ k + θ * ψ x * ψ k := fun x hx k hk =>
    h.law hx hk
  by_cases h0 : θ = 0
  · left
    intro x hx
    refine eq_id_of_add h.one_mem (h.mono.monotone.monotoneOn _) (fun x hx y hy => ?_) h.one hx
    rw [law x hx y hy, h0]; ring
  right
  set w : ℝ → ℝ := fun x => 1 + θ * ψ x with hw
  have mul : ∀ x ∈ R, ∀ k ∈ R, w (x + k) = w x * w k := fun x hx k hk => by
    simp only [hw]; rw [law x hx k hk]; ring
  have w0 : w 0 = 1 := by simp [hw, h.zero]
  have pos : ∀ x ∈ R, 0 < w x := by
    intro x hx
    by_contra hn
    push Not at hn
    have h2 := mul x hx x hx
    have h3 : w x ≤ w (x + x) := hn.trans (by rw [h2]; exact mul_self_nonneg _)
    have h4 : w x < w 0 := by rw [w0]; linarith
    rcases lt_or_gt_of_ne h0 with ht | ht
    · have a1 : ψ (x + x) ≤ ψ x := by
        by_contra hc; push Not at hc
        have := mul_lt_mul_of_neg_left hc ht
        simp only [hw] at h3; linarith
      have a2 : ψ 0 < ψ x := by
        by_contra hc; push Not at hc
        have := mul_le_mul_of_nonpos_left hc ht.le
        simp only [hw] at h4; linarith
      have b1 := h.mono.le_iff_le.1 a1
      have b2 := h.mono.lt_iff_lt.1 a2
      linarith
    · have a1 : ψ x ≤ ψ (x + x) := by
        by_contra hc; push Not at hc
        have := mul_lt_mul_of_pos_left hc ht
        simp only [hw] at h3; linarith
      have a2 : ψ x < ψ 0 := by
        by_contra hc; push Not at hc
        have := mul_le_mul_of_nonneg_left hc ht.le
        simp only [hw] at h4; linarith
      have b1 := h.mono.le_iff_le.1 a1
      have b2 := h.mono.lt_iff_lt.1 a2
      linarith
  have w1 : w 1 = 1 + θ := by simp [hw, h.one]
  have p1 := pos 1 h.one_mem
  set l := Real.logb 2 (w 1) with hl
  have l0 : l ≠ 0 := by
    rw [hl]
    refine Real.logb_ne_zero_of_pos_of_ne_one one_lt_two p1 ?_
    rw [w1]; intro h'; exact h0 (by linarith)
  refine ⟨l, θ, l0, h0, fun x hx => ?_⟩
  have key : Real.logb 2 (w x) / l = x := by
    refine eq_id_of_add (χ := fun x => Real.logb 2 (w x) / l) h.one_mem ?_ ?_ (div_self l0) hx
    · intro x hx y hy hxy
      have m : ψ x ≤ ψ y := h.mono.monotone hxy
      rcases lt_or_gt_of_ne h0 with ht | ht
      · have hl0 : l < 0 := Real.logb_neg one_lt_two p1 (by rw [w1]; linarith)
        have : w y ≤ w x := by
          have := mul_le_mul_of_nonpos_left m ht.le
          simp only [hw]; linarith
        exact div_le_div_of_nonpos_of_le hl0.le
          ((Real.logb_le_logb one_lt_two (pos y hy) (pos x hx)).2 this)
      · have hl0 : 0 < l := Real.logb_pos one_lt_two (by rw [w1]; linarith)
        have : w x ≤ w y := by
          have := mul_le_mul_of_nonneg_left m ht.le
          simp only [hw]; linarith
        exact div_le_div_of_nonneg_right
          ((Real.logb_le_logb one_lt_two (pos x hx) (pos y hy)).2 this) hl0.le
    · intro x hx y hy
      show Real.logb 2 (w (x + y)) / l = _
      rw [mul x hx y hy, Real.logb_mul (pos x hx).ne' (pos y hy).ne', add_div]
  have e : Real.logb 2 (w x) = l * x := by
    have := (div_eq_iff l0).1 key
    rw [this, mul_comm]
  have e2 : w x = 2 ^ (l * x) := by
    rw [← e, Real.rpow_logb two_pos (by norm_num) (pos x hx)]
  rw [← e2]
  simp only [hw]; ring

end GoalFree

end SafeAgents
