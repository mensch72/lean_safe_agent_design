import SafeAgents.Power.CompoundMetric

/-!
# Numbers that are right up to a factor

A model of the world is never quite right. This file has the small calculus that is needed to say
how much that costs. `Upto e x y` means that `x` and `y` differ by at most the factor `2^e`, in
either direction. So `e` is an error in bits: for positive numbers it says that the logarithms to
base 2 differ by at most `e` (`upto_iff`).

* Sums, products and powers of such numbers are again right up to a factor (`Upto.add`, `Upto.mul`,
  `Upto.rpow`), and so are expected values, if either the values or the chances are (`expect_upto`,
  `LawUpto.expect`).
* An error of `ζ e` bits in the count `V_h` is an error of `e` bits in the individual power `I_h =
  (1/ζ) log₂ V_h` (`levelI_upto`). The power of all inherits the greatest error of the individual
  powers and, if the numbers of humans are wrong as well, the error of these (`levelP_upto`).
* If the values of all actions are wrong by at most `e` bits, the soft rule `π(a) ∝ 2^{β Q(a)}`
  gives each action the right probability up to the factor `2^{2βe}` (`softRule_upto`).
* If only the durations are wrong, each by a factor between 1 and `1 + τ`, the discounted chances
  are right up to a factor as well (`stretched`).

`Trial/Rules/RoughHier.lean` and `RoughRule.lean` use this for the complete metric on a hierarchy,
`Trial/GoalFree/Rough.lean` for the metrics without goals.
-/

namespace SafeAgents
namespace Rough

open Finset

/-- **Right up to the factor `2^e`**: neither of the two numbers is more than `2^e` times the other
one.

* `e`: the error in bits
* `x`: a number
* `y`: a number that is nearly the same

The result is the statement about `x` and `y`. -/
def Upto (e x y : ℝ) : Prop := x ≤ 2 ^ e * y ∧ y ≤ 2 ^ e * x

variable {e d x y x' y' : ℝ}

/-- it does not matter which of the two numbers is the right one.

* `e`: the error in bits (implicit)
* `x`: a number (implicit)
* `y`: a number that is nearly the same (implicit)
* `h`: `Upto e x y`

The result: `y` and `x` are right up to the same factor. -/
theorem Upto.symm (h : Upto e x y) : Upto e y x := ⟨h.2, h.1⟩

/-- a number is right up to every factor that is at least 1.

* `e`: the error in bits (implicit)
* `x`: a number (implicit)
* `he`: `0 ≤ e`
* `hx`: `0 ≤ x`

The result: `x` is right up to `2^e`. -/
theorem upto_self (he : 0 ≤ e) (hx : 0 ≤ x) : Upto e x x :=
  have h : x ≤ 2 ^ e * x := le_mul_of_one_le_left hx (Real.one_le_rpow one_le_two he)
  ⟨h, h⟩

/-- a greater error is allowed as well.

* `e`: the error in bits (implicit)
* `d`: a second error in bits (implicit)
* `x`: a number (implicit)
* `y`: a number that is nearly the same (implicit)
* `h`: `Upto e x y`
* `hx`: `0 ≤ x`
* `hy`: `0 ≤ y`
* `he`: `e ≤ d`

The result: the numbers are right up to `2^d`. -/
theorem Upto.mono (h : Upto e x y) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : e ≤ d) : Upto d x y :=
  have h2 : (2 : ℝ) ^ e ≤ 2 ^ d := Real.rpow_le_rpow_of_exponent_le one_le_two he
  ⟨h.1.trans (mul_le_mul_of_nonneg_right h2 hy), h.2.trans (mul_le_mul_of_nonneg_right h2 hx)⟩

/-- errors in bits add up along a chain.

* `e`: the error in bits (implicit)
* `d`: a second error in bits (implicit)
* `x`: a number (implicit)
* `y`: a number that is nearly the same (implicit)
* `z`: a third number (implicit)
* `h`: `Upto e x y`
* `h'`: `Upto d y z`

The result: `x` and `z` are right up to `2^(e+d)`. -/
theorem Upto.trans {z : ℝ} (h : Upto e x y) (h' : Upto d y z) : Upto (e + d) x z := by
  have p1 : (0 : ℝ) ≤ 2 ^ e := (Real.rpow_pos_of_pos two_pos _).le
  have p2 : (0 : ℝ) ≤ 2 ^ d := (Real.rpow_pos_of_pos two_pos _).le
  constructor
  · calc x ≤ 2 ^ e * y := h.1
      _ ≤ 2 ^ e * (2 ^ d * z) := mul_le_mul_of_nonneg_left h'.1 p1
      _ = 2 ^ (e + d) * z := by rw [Real.rpow_add two_pos]; ring
  · calc z ≤ 2 ^ d * y := h'.2
      _ ≤ 2 ^ d * (2 ^ e * x) := mul_le_mul_of_nonneg_left h.2 p2
      _ = 2 ^ (e + d) * x := by rw [Real.rpow_add two_pos]; ring

/-- **the errors in bits of two factors add up in the product.**

* `e`: the error in bits (implicit)
* `d`: a second error in bits (implicit)
* `x`: a number (implicit)
* `y`: a number that is nearly the same (implicit)
* `x'`: a second number (implicit)
* `y'`: a number that is nearly the same as the second one (implicit)
* `h`: `Upto e x y`
* `h'`: `Upto d x' y'`
* `hx`: `0 ≤ x`
* `hy`: `0 ≤ y`
* `hx'`: `0 ≤ x'`
* `hy'`: `0 ≤ y'`

The result: the products are right up to `2^(e+d)`. -/
theorem Upto.mul (h : Upto e x y) (h' : Upto d x' y') (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : 0 ≤ x')
    (hy' : 0 ≤ y') : Upto (e + d) (x * x') (y * y') := by
  have p1 : (0 : ℝ) ≤ 2 ^ e := (Real.rpow_pos_of_pos two_pos _).le
  constructor
  · calc x * x' ≤ (2 ^ e * y) * (2 ^ d * y') := mul_le_mul h.1 h'.1 hx' (mul_nonneg p1 hy)
      _ = 2 ^ (e + d) * (y * y') := by rw [Real.rpow_add two_pos]; ring
  · calc y * y' ≤ (2 ^ e * x) * (2 ^ d * x') := mul_le_mul h.2 h'.2 hy' (mul_nonneg p1 hx)
      _ = 2 ^ (e + d) * (x * x') := by rw [Real.rpow_add two_pos]; ring

/-- a common factor changes nothing.

* `e`: the error in bits (implicit)
* `x`: a number (implicit)
* `y`: a number that is nearly the same (implicit)
* `h`: `Upto e x y`
* `c`: the common factor (implicit)
* `hc`: `0 ≤ c`

The result: the products are right up to `2^e`. -/
theorem Upto.const_mul (h : Upto e x y) {c : ℝ} (hc : 0 ≤ c) : Upto e (c * x) (c * y) := by
  constructor
  · calc c * x ≤ c * (2 ^ e * y) := mul_le_mul_of_nonneg_left h.1 hc
      _ = _ := by ring
  · calc c * y ≤ c * (2 ^ e * x) := mul_le_mul_of_nonneg_left h.2 hc
      _ = _ := by ring

/-- **in a sum of numbers with the same error the error stays the same.**

* `e`: the error in bits (implicit)
* `x`: a number (implicit)
* `y`: a number that is nearly the same (implicit)
* `x'`: a second number (implicit)
* `y'`: a number that is nearly the same as the second one (implicit)
* `h`: `Upto e x y`
* `h'`: `Upto e x' y'`

The result: the sums are right up to `2^e`. -/
theorem Upto.add (h : Upto e x y) (h' : Upto e x' y') : Upto e (x + x') (y + y') := by
  constructor
  · rw [mul_add]
    exact add_le_add h.1 h'.1
  · rw [mul_add]
    exact add_le_add h.2 h'.2

/-- the same for a finite sum.

* `e`: the error in bits (implicit)
* `ι`: the names of the summands (implicit)
* `s`: the set of summands
* `f`: a number for each entry (implicit)
* `g`: a second number for each entry (implicit)
* `h`: `∀ i ∈ s, Upto e (f i) (g i)`

The result: the sums are right up to `2^e`. -/
theorem upto_sum {ι : Type} (s : Finset ι) {f g : ι → ℝ} (h : ∀ i ∈ s, Upto e (f i) (g i)) :
    Upto e (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  constructor
  · rw [mul_sum]
    exact sum_le_sum fun i hi => (h i hi).1
  · rw [mul_sum]
    exact sum_le_sum fun i hi => (h i hi).2

/-- **a power multiplies the error in bits by the exponent.**

* `e`: the error in bits (implicit)
* `x`: a number (implicit)
* `y`: a number that is nearly the same (implicit)
* `h`: `Upto e x y`
* `hx`: `0 ≤ x`
* `hy`: `0 ≤ y`
* `ζ`: the exponent (implicit)
* `hζ`: `0 ≤ ζ`

The result: the powers are right up to `2^(ζe)`. -/
theorem Upto.rpow (h : Upto e x y) (hx : 0 ≤ x) (hy : 0 ≤ y) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    Upto (ζ * e) (x ^ ζ) (y ^ ζ) := by
  have p : (0 : ℝ) ≤ 2 ^ e := (Real.rpow_pos_of_pos two_pos _).le
  have q : (2 : ℝ) ^ (ζ * e) = (2 ^ e) ^ ζ := by rw [← Real.rpow_mul two_pos.le, mul_comm]
  constructor
  · rw [q, ← Real.mul_rpow p hy]
    exact Real.rpow_le_rpow hx h.1 hζ
  · rw [q, ← Real.mul_rpow p hx]
    exact Real.rpow_le_rpow hy h.2 hζ

/-- **right up to `2^e` means that the two logarithms to base 2 differ by at most `e`.**

* `e`: the error in bits (implicit)
* `x`: a number (implicit)
* `y`: a number that is nearly the same (implicit)
* `hx`: `0 < x`
* `hy`: `0 < y`

The result is the equivalence. -/
theorem upto_iff (hx : 0 < x) (hy : 0 < y) :
    Upto e x y ↔ |Real.logb 2 x - Real.logb 2 y| ≤ e := by
  have key : ∀ {a b : ℝ}, 0 < a → 0 < b →
      (a ≤ 2 ^ e * b ↔ Real.logb 2 a - Real.logb 2 b ≤ e) := by
    intro a b ha hb
    have p : (0 : ℝ) < 2 ^ e := Real.rpow_pos_of_pos two_pos _
    rw [← Real.logb_le_logb one_lt_two ha (mul_pos p hb), Real.logb_mul p.ne' hb.ne',
      Real.logb_rpow two_pos (by norm_num), sub_le_iff_le_add]
  rw [Upto, key hx hy, key hy hx, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by linarith⟩

/-- if two exponents differ by at most `e`, the powers of 2 are right up to `2^e`.

* `e`: the error in bits (implicit)
* `a`: the first exponent (implicit)
* `b`: the second exponent (implicit)
* `h`: `|a - b| ≤ e`

The result: the powers are right up to `2^e`. -/
theorem upto_two_rpow {a b : ℝ} (h : |a - b| ≤ e) : Upto e ((2 : ℝ) ^ a) (2 ^ b) := by
  rw [upto_iff (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos two_pos _),
    Real.logb_rpow two_pos (by norm_num), Real.logb_rpow two_pos (by norm_num)]
  exact h

/-- **the individual power is right up to `e` bits just if the count is right up to the factor
`2^(ζe)`.**

* `e`: the error in bits (implicit)
* `x`: a number (implicit)
* `y`: a number that is nearly the same (implicit)
* `ζ`: the exponent (implicit)
* `hζ`: `0 < ζ`
* `hx`: `0 < x`
* `hy`: `0 < y`

The result is the equivalence. -/
theorem levelI_upto {ζ : ℝ} (hζ : 0 < ζ) (hx : 0 < x) (hy : 0 < y) :
    |levelI ζ x - levelI ζ y| ≤ e ↔ Upto (ζ * e) x y := by
  rw [upto_iff hx hy, levelI, levelI, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.2 hζ),
    one_div, inv_mul_le_iff₀ hζ]

/-- the same for the long-term level `−(1/η) log₂ V_L`.

* `e`: the error in bits (implicit)
* `x`: a number (implicit)
* `y`: a number that is nearly the same (implicit)
* `η`: how much more a fall of power counts than a rise, over time (implicit)
* `hη`: `0 < η`
* `hx`: `0 < x`
* `hy`: `0 < y`

The result is the equivalence. -/
theorem levelL_upto {η : ℝ} (hη : 0 < η) (hx : 0 < x) (hy : 0 < y) :
    |levelL η x - levelL η y| ≤ e ↔ Upto (η * e) x y := by
  rw [upto_iff hx hy, levelL, levelL, ← mul_sub, abs_mul, abs_neg,
    abs_of_pos (one_div_pos.2 hη), one_div, inv_mul_le_iff₀ hη]

/-- **the power of all is not further off than the powers of the persons, plus the error in the
numbers of humans.**

* `e`: the error in bits (implicit)
* `d`: a second error in bits (implicit)
* `H`: the human players (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is at least one player
* `ξ`: how much more the power of the weaker persons counts (implicit)
* `hξ`: `0 < ξ`
* `ω`: the numbers of humans (implicit)
* `ω'`: other numbers of humans (implicit)
* `hω`: `∀ (h : H), 0 < ω h`
* `hω'`: `∀ (h : H), 0 < ω' h`
* `I`: the individual powers (implicit)
* `I'`: other individual powers (implicit)
* `h`: `∀ (h : H), |I h - I' h| ≤ e`
* `h'`: `∀ (h : H), Upto (ξ * d) (ω h) (ω' h)`

The result: the two levels differ by at most `d + e` bits. -/
theorem levelP_upto {H : Type} [Fintype H] [Nonempty H] {ξ : ℝ} (hξ : 0 < ξ) {ω ω' : H → ℝ}
    (hω : ∀ h, 0 < ω h) (hω' : ∀ h, 0 < ω' h) {I I' : H → ℝ} (h : ∀ h, |I h - I' h| ≤ e)
    (h' : ∀ h, Upto (ξ * d) (ω h) (ω' h)) :
    |levelP ξ ω I - levelP ξ ω' I'| ≤ d + e := by
  have p : ∀ {ω I : H → ℝ}, (∀ h, 0 < ω h) → 0 < ∑ h, ω h * (2 : ℝ) ^ (-(ξ * I h)) :=
    fun hω => sum_pos (fun h _ => mul_pos (hω h) (Real.rpow_pos_of_pos two_pos _)) univ_nonempty
  have u : Upto (ξ * (d + e)) (∑ h, ω h * (2 : ℝ) ^ (-(ξ * I h)))
      (∑ h, ω' h * (2 : ℝ) ^ (-(ξ * I' h))) := by
    refine upto_sum _ fun i _ => ?_
    rw [mul_add]
    refine (h' i).mul (upto_two_rpow ?_) (hω i).le (hω' i).le (Real.rpow_pos_of_pos two_pos _).le
      (Real.rpow_pos_of_pos two_pos _).le
    have : -(ξ * I i) - -(ξ * I' i) = -(ξ * (I i - I' i)) := by ring
    rw [this, abs_neg, abs_mul, abs_of_pos hξ]
    exact mul_le_mul_of_nonneg_left (h i) hξ.le
  rw [upto_iff (p hω) (p hω')] at u
  rw [levelP, levelP, ← mul_sub, abs_mul, abs_neg, abs_of_pos (one_div_pos.2 hξ), one_div,
    inv_mul_le_iff₀ hξ]
  exact u

/-- if every weight is right up to the factor `2^e`, every share is right up to its square.

* `e`: the error in bits (implicit)
* `A`: the entries (implicit)
* `t`: the entries that count (implicit)
* `f`: a weight for each entry (implicit)
* `g`: other weights (implicit)
* `hf`: `∀ a ∈ t, 0 < f a`
* `hg`: `∀ a ∈ t, 0 < g a`
* `h`: `∀ a ∈ t, Upto e (f a) (g a)`
* `a`: an entry (implicit)
* `ha`: `a ∈ t`

The result: the shares of `a` are right up to `2^(2e)`. -/
theorem share_upto {A : Type} {t : Finset A} {f g : A → ℝ} (hf : ∀ a ∈ t, 0 < f a)
    (hg : ∀ a ∈ t, 0 < g a) (h : ∀ a ∈ t, Upto e (f a) (g a)) {a : A} (ha : a ∈ t) :
    Upto (e + e) (f a / ∑ b ∈ t, f b) (g a / ∑ b ∈ t, g b) := by
  have pf : 0 < ∑ b ∈ t, f b := sum_pos hf ⟨a, ha⟩
  have pg : 0 < ∑ b ∈ t, g b := sum_pos hg ⟨a, ha⟩
  have s := upto_sum t h
  have inv : Upto e (∑ b ∈ t, f b)⁻¹ (∑ b ∈ t, g b)⁻¹ := by
    constructor
    · rw [← div_eq_mul_inv, le_div_iff₀ pg, inv_mul_le_iff₀ pf, mul_comm]
      exact s.2
    · rw [← div_eq_mul_inv, le_div_iff₀ pf, inv_mul_le_iff₀ pg, mul_comm]
      exact s.1
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact (h a ha).mul inv (hf a ha).le (hg a ha).le (inv_pos.2 pf).le (inv_pos.2 pg).le

/-- **the soft rule reacts to errors in the values by a bounded factor**: errors of `e` bits in the
values change each probability at most by the factor `2^(2βe)`.

* `e`: the error in bits (implicit)
* `A`: the actions (implicit)
* `t`: the actions at hand (implicit)
* `β`: how decidedly the robot acts (implicit)
* `hβ`: `0 ≤ β`
* `Q`: the values of the actions (implicit)
* `Q'`: other values of the actions (implicit)
* `h`: `∀ a ∈ t, |Q a - Q' a| ≤ e`
* `a`: an entry (implicit)
* `ha`: `a ∈ t`

The result: the two probabilities of `a` are right up to this factor. -/
theorem softRule_upto {A : Type} {t : Finset A} {β : ℝ} (hβ : 0 ≤ β) {Q Q' : A → ℝ}
    (h : ∀ a ∈ t, |Q a - Q' a| ≤ e) {a : A} (ha : a ∈ t) :
    Upto (2 * (β * e)) (softRule t β Q a) (softRule t β Q' a) := by
  rw [softRule, softRule, ite_eq_left ha, ite_eq_left ha, two_mul]
  refine share_upto (f := fun a => (2 : ℝ) ^ (β * Q a)) (g := fun a => (2 : ℝ) ^ (β * Q' a))
    (fun a _ => Real.rpow_pos_of_pos two_pos _) (fun a _ => Real.rpow_pos_of_pos two_pos _)
    (fun b hb => upto_two_rpow ?_) ha
  rw [← mul_sub, abs_mul, abs_of_nonneg hβ]
  exact mul_le_mul_of_nonneg_left (h b hb) hβ

/-- **every chance of a law is right up to the factor `2^e`.** What is possible is then the same
under both laws.

* `α`: the possible results (implicit)
* `e`: the error in bits
* `μ`: the law
* `μ'`: the second law

The result is the statement about the two laws. -/
def LawUpto {α : Type} (e : ℝ) (μ μ' : Meas ℝ α) : Prop := ∀ a, Upto e (μ a) (μ' a)

/-- an expected value as a sum over any finite set that contains all possible results.

* `α`: the possible results (implicit)
* `μ`: the law
* `f`: a number for each entry
* `t`: a finite set of results (implicit)
* `ht`: `μ.support ⊆ t`

The result is the equation. -/
theorem expect_eq_sum {α : Type} (μ : Meas ℝ α) (f : α → ℝ) {t : Finset α}
    (ht : μ.support ⊆ t) : Meas.expect μ f = ∑ a ∈ t, μ a * f a :=
  Finsupp.sum_of_support_subset μ ht _ fun _ _ => zero_smul ℝ _

/-- an expected value inherits the error of the values.

* `e`: the error in bits (implicit)
* `α`: the possible results (implicit)
* `μ`: the law (implicit)
* `hμ`: `μ.NonNeg`
* `f`: a number for each entry (implicit)
* `g`: a second number for each entry (implicit)
* `h`: `∀ a ∈ μ.support, Upto e (f a) (g a)`

The result: the two expected values are right up to `2^e`. -/
theorem expect_upto {α : Type} {μ : Meas ℝ α} (hμ : Meas.NonNeg μ) {f g : α → ℝ}
    (h : ∀ a ∈ μ.support, Upto e (f a) (g a)) :
    Upto e (Meas.expect μ f) (Meas.expect μ g) := by
  rw [expect_eq_sum μ f subset_rfl, expect_eq_sum μ g subset_rfl]
  exact upto_sum _ fun a ha => (h a ha).const_mul (hμ a)

/-- **an expected value of something that is not negative inherits the error of the chances.**

* `e`: the error in bits (implicit)
* `α`: the possible results (implicit)
* `μ`: the law (implicit)
* `μ'`: the second law (implicit)
* `h`: `LawUpto e μ μ'`
* `f`: a number for each entry (implicit)
* `hf`: `∀ (a : α), 0 ≤ f a`

The result: the two expected values are right up to `2^e`. -/
theorem LawUpto.expect {α : Type} {μ μ' : Meas ℝ α} (h : LawUpto e μ μ') {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : Upto e (Meas.expect μ f) (Meas.expect μ' f) := by
  classical
  rw [expect_eq_sum μ f subset_union_left (t := μ.support ∪ μ'.support),
    expect_eq_sum μ' f subset_union_right (t := μ.support ∪ μ'.support)]
  refine upto_sum _ fun a _ => ?_
  rw [mul_comm (μ a), mul_comm (μ' a)]
  exact (h a).const_mul (hf a)

/-- the same if the values are known to be nonnegative only where something can happen.

* `e`: the error in bits (implicit)
* `α`: the possible results (implicit)
* `μ`: the law (implicit)
* `μ'`: the second law (implicit)
* `h`: `LawUpto e μ μ'`
* `f`: a number for each entry (implicit)
* `hf`: `∀ a ∈ μ.support, 0 ≤ f a`
* `hf'`: `∀ a ∈ μ'.support, 0 ≤ f a`

The result: the two expected values are right up to `2^e`. -/
theorem LawUpto.expect_on {α : Type} {μ μ' : Meas ℝ α} (h : LawUpto e μ μ') {f : α → ℝ}
    (hf : ∀ a ∈ μ.support, 0 ≤ f a) (hf' : ∀ a ∈ μ'.support, 0 ≤ f a) :
    Upto e (Meas.expect μ f) (Meas.expect μ' f) := by
  have key : ∀ (ν : Meas ℝ α), (∀ a ∈ ν.support, 0 ≤ f a) →
      Meas.expect ν f = Meas.expect ν fun a => max (f a) 0 := fun ν hν => by
    rw [expect_eq_sum ν f subset_rfl, expect_eq_sum ν _ subset_rfl]
    exact sum_congr rfl fun a ha => by rw [max_eq_left (hν a ha)]
  rw [key μ hf, key μ' hf']
  exact h.expect fun a => le_max_right _ _

/-- **if only the durations of a move are wrong, the discounted chances are right up to a factor.**
The true duration of each result is longer by a factor between 1 and `1 + τ`. The statement is about
the sum of a rate `u` that is paid during the move and of a value `v` afterwards, both discounted at
the rate `ω`.

* `e`: the error in bits (implicit)
* `α`: the possible results (implicit)
* `μ`: the law of the duration and of the result (implicit)
* `hμ`: `μ.NonNeg`
* `ω`: the discount rate (implicit)
* `τ`: the greatest relative error of a duration (implicit)
* `D`: the greatest duration (implicit)
* `hω`: `0 < ω`
* `g`: the true duration (implicit)
* `hg`: `∀ m ∈ μ.support, m.1 ≤ g m ∧ g m ≤ (1 + τ) * m.1`
* `hD`: `∀ m ∈ μ.support, 0 ≤ m.1 ∧ m.1 ≤ D`
* `hτ`: `0 ≤ τ`
* `he`: `1 + τ ≤ 2 ^ e`
* `he'`: `ω * (τ * D) ≤ e * Real.log 2`
* `u`: the rate that is paid during the move (implicit)
* `v`: the value after the move (implicit)
* `hu`: `0 ≤ u`
* `hv`: `∀ (x : α), 0 ≤ v x`

The result: the two expected values are right up to `2^e`, if `1 + τ ≤ 2^e` and `ω τ D ≤ e ln 2`. -/
theorem stretched {α : Type} {μ : Meas ℝ (ℝ × α)} (hμ : Meas.NonNeg μ) {ω τ D : ℝ} (hω : 0 < ω)
    {g : ℝ × α → ℝ} (hg : ∀ m ∈ μ.support, m.1 ≤ g m ∧ g m ≤ (1 + τ) * m.1)
    (hD : ∀ m ∈ μ.support, 0 ≤ m.1 ∧ m.1 ≤ D) (hτ : 0 ≤ τ) (he : 1 + τ ≤ 2 ^ e)
    (he' : ω * (τ * D) ≤ e * Real.log 2) {u : ℝ} {v : α → ℝ} (hu : 0 ≤ u) (hv : ∀ x, 0 ≤ v x) :
    Upto e (Meas.expect μ fun m => u * stayExp ω m.1 + expFactor ω m.1 * v m.2)
      (Meas.expect (Meas.map (fun m => (g m, m.2)) μ) fun m =>
        u * stayExp ω m.1 + expFactor ω m.1 * v m.2) := by
  have h1 : (1 : ℝ) ≤ 2 ^ e := (le_add_of_nonneg_right hτ).trans he
  rw [Meas.expect_map]
  refine expect_upto hμ fun m hm => ?_
  obtain ⟨g1, g2⟩ := hg m hm
  obtain ⟨d0, d1⟩ := hD m hm
  have x1 : expFactor ω (g m) ≤ expFactor ω m.1 :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left g1 hω.le))
  have x2 : expFactor ω m.1 ≤ 2 ^ e * expFactor ω (g m) := by
    rw [expFactor, expFactor, Real.rpow_def_of_pos two_pos, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : ω * (τ * m.1) ≤ ω * (τ * D) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d1 hτ) hω.le
    nlinarith [mul_le_mul_of_nonneg_left g2 hω.le]
  have p1 : ∀ d, 0 < expFactor ω d := fun d => Real.exp_pos _
  have s0 : 0 ≤ stayExp ω m.1 := by
    refine div_nonneg (sub_nonneg.2 ?_) hω.le
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hω.le d0))
  have s1 : stayExp ω m.1 ≤ stayExp ω (g m) :=
    div_le_div_of_nonneg_right (sub_le_sub_left x1 _) hω.le
  have s2 : stayExp ω (g m) ≤ (1 + τ) * stayExp ω m.1 := by
    have b := one_add_mul_self_le_rpow_one_add (s := expFactor ω m.1 - 1) (p := 1 + τ)
      (by linarith [p1 m.1]) (by linarith)
    have b' : expFactor ω m.1 ^ (1 + τ) ≤ expFactor ω (g m) := by
      rw [expFactor, expFactor, ← Real.exp_mul]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left g2 hω.le]
    rw [add_sub_cancel] at b
    rw [stayExp, stayExp, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hω.le
    linarith
  have s3 := s2.trans (mul_le_mul_of_nonneg_right he s0)
  have b1 : Upto e (stayExp ω m.1) (stayExp ω (g m)) :=
    ⟨s1.trans (le_mul_of_one_le_left (s0.trans s1) h1), s3⟩
  have b2 : Upto e (expFactor ω m.1) (expFactor ω (g m)) :=
    ⟨x2, x1.trans (le_mul_of_one_le_left (p1 _).le h1)⟩
  refine (b1.const_mul hu).add ?_
  rw [mul_comm _ (v m.2), mul_comm _ (v m.2)]
  exact b2.const_mul (hv _)

end Rough
end SafeAgents
