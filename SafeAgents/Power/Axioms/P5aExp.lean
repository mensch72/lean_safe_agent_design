import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Sums whose order is kept by common shifts: the pure step behind (P5a) with (A-P)

(P5a) with the additive form (A-P), `P = F (∑ f(I_h))`, says that the order of the sums `∑ f(I_h)`
of two situations is kept when every individual power is shifted by one `δ < 0`
(`SafeAgents/Power/Axioms/P5aExpSM.lean`, `SafeAgents/Power/Axioms/P5aExpTick.lean`).  This file
has the step on real functions, for a continuous `f` on the line; no statement here speaks of
models, capabilities or axioms.

* `P5aExp.cross_eq`: two linear forms on `ℤ²`, the second positive wherever the first is, are
  proportional.
* `P5aExp.exp_of_shiftKeeps`: if the order is kept for the sums over all nonempty profiles, of
  equal or different sizes (`P5aExp.ShiftKeeps`), then `f x = a e^(r x)`: exponential without an
  additive constant, or constant (`r = 0`).
* `P5aExp.affine_or_exp_of_shiftKeepsEq`: if it is kept for profiles of equal sizes
  (`P5aExp.ShiftKeepsEq`), then `f` is affine, `a x + b`, or exponential, `a e^(r x) + b`, with
  `a ≠ 0` (constants by `r = 0`).
* `P5aExp.exists_split`, `P5aExp.logPow_eq`: every power is `λ ld ∑ C^ζ` of equal capabilities in
  `(0, 1]`, and the scaling of the capabilities by `2^(δ/(λζ))` shifts it by `δ`.

**Proofs.**  For integers `p`, `q` the difference of two sums of `f` can be made
`p · f x + q · f y`, so its sign decides that of `p · f (x + δ) + q · f (y + δ)`; by `cross_eq`,
`f (x + δ) · f y = f (y + δ) · f x` for all `x`, `y` and `δ < 0`.  The rest is Cauchy's equation for
the logarithm of `f / f 0` (`map_real_smul`).  With equal sizes the same holds for the differences
`f x − f y`, and `f − f 0` plus a constant is multiplicative or `f − f 0` is additive.

**Status**: every result is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace P5aExp

/-! ### Two linear forms on the integer plane -/

/-- The product of a number of the unit interval and `u` is at most `|u|` in absolute value.

* `ε`: the factor (implicit)
* `u`: the real number
* `h0`: `0 ≤ ε`
* `h1`: `ε ≤ 1`

The result is `|ε * u| ≤ |u|`. -/
theorem abs_mul_le {ε : ℝ} (u : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : |ε * u| ≤ |u| := by
  rw [abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_left (abs_nonneg u) h1

/-- **Two linear forms on `ℤ²`, the second positive wherever the first is, are proportional**: a
real direction with the values `1` and `−1` would have integer points nearby with a positive and
a negative value.

* `u`, `w`: the coefficients of the first form (implicit)
* `u'`, `w'`: the coefficients of the second form (implicit)
* `h`: for all integers `p`, `q`, `0 < p u + q w` implies `0 < p u' + q w'`

The result is `u' * w = w' * u`. -/
theorem cross_eq {u w u' w' : ℝ}
    (h : ∀ p q : ℤ, 0 < (p : ℝ) * u + q * w → 0 < (p : ℝ) * u' + q * w') : u' * w = w' * u := by
  by_contra hne
  have hD : u * w' - u' * w ≠ 0 := fun h0 => hne (by linarith)
  obtain ⟨a, b, h1, h2⟩ : ∃ a b : ℝ, a * u + b * w = 1 ∧ a * u' + b * w' = -1 := by
    refine ⟨(w + w') / (u * w' - u' * w), -(u + u') / (u * w' - u' * w), ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
      ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hD]
      ring
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = |u| + |w| + |u'| + |w'| + 1 := ⟨_, rfl⟩
  have ea : (⌊t * a⌋ : ℝ) = t * a - Int.fract (t * a) := by
    linarith [Int.floor_add_fract (t * a)]
  have eb : (⌊t * b⌋ : ℝ) = t * b - Int.fract (t * b) := by
    linarith [Int.floor_add_fract (t * b)]
  have ba := abs_mul_le u (Int.fract_nonneg (t * a)) (Int.fract_lt_one (t * a)).le
  have bb := abs_mul_le w (Int.fract_nonneg (t * b)) (Int.fract_lt_one (t * b)).le
  have ba' := abs_mul_le u' (Int.fract_nonneg (t * a)) (Int.fract_lt_one (t * a)).le
  have bb' := abs_mul_le w' (Int.fract_nonneg (t * b)) (Int.fract_lt_one (t * b)).le
  have e1 : (⌊t * a⌋ : ℝ) * u + ⌊t * b⌋ * w =
      t - Int.fract (t * a) * u - Int.fract (t * b) * w := by
    rw [ea, eb]
    linear_combination t * h1
  have e2 : (⌊t * a⌋ : ℝ) * u' + ⌊t * b⌋ * w' =
      -t - Int.fract (t * a) * u' - Int.fract (t * b) * w' := by
    rw [ea, eb]
    linear_combination t * h2
  have hpos := h ⌊t * a⌋ ⌊t * b⌋ (by
    rw [e1]
    linarith [(abs_le.1 ba).2, (abs_le.1 bb).2, abs_nonneg u', abs_nonneg w'])
  rw [e2] at hpos
  linarith [(abs_le.1 ba').1, (abs_le.1 bb').1, abs_nonneg u, abs_nonneg w]

/-! ### Multiplicative functions -/

/-- **A continuous function that is multiplicative up to its value at 0 is exponential.**

* `f`: the function (implicit)
* `hf`: `f` is continuous
* `h0`: `f 0 ≠ 0`
* `hE`: `f (x + y) * f 0 = f x * f y` for all `x`, `y`

The result is some `r` with `f x = f 0 * e^(r x)` for every `x`. -/
theorem exp_of_mul {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 ≠ 0)
    (hE : ∀ x y, f (x + y) * f 0 = f x * f y) : ∃ r : ℝ, ∀ x, f x = f 0 * Real.exp (r * x) := by
  have hne : ∀ x, f x ≠ 0 := by
    intro x hx
    have e := hE x (-x)
    rw [add_neg_cancel, hx, zero_mul] at e
    exact h0 (mul_self_eq_zero.1 e)
  have hpos : ∀ x, 0 < f x / f 0 := by
    intro x
    have e := hE (x / 2) (x / 2)
    rw [add_halves] at e
    have h2 : 0 < f x * f 0 := by
      rw [e]
      exact mul_self_pos.2 (hne _)
    exact div_pos_iff.2 ((mul_pos_iff.1 h2))
  have hadd : ∀ x y, Real.log (f (x + y) / f 0) = Real.log (f x / f 0) + Real.log (f y / f 0) := by
    intro x y
    rw [← Real.log_mul (hpos x).ne' (hpos y).ne']
    congr 1
    rw [div_mul_div_comm, ← hE x y, mul_div_mul_right _ _ h0]
  have hc : Continuous fun x => Real.log (f x / f 0) :=
    (hf.div_const _).log fun x => (hpos x).ne'
  refine ⟨Real.log (f 1 / f 0), fun x => ?_⟩
  have hx := map_real_smul (AddMonoidHom.mk' (fun x => Real.log (f x / f 0)) hadd) hc x 1
  simp only [AddMonoidHom.mk'_apply, smul_eq_mul, mul_one] at hx
  rw [mul_comm (Real.log _), ← hx, Real.exp_log (hpos x), mul_div_cancel₀ _ h0]

/-- **The equation of the shifts without constants**: a continuous `f` with
`f (x + δ) f y = f (y + δ) f x` for all `x`, `y` and `δ < 0` is `a e^(r x)`.

* `f`: the function (implicit)
* `hf`: `f` is continuous
* `h`: the equation

The result is some `a` and `r` with `f x = a * e^(r x)` for every `x`. -/
theorem exp_of_cross {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x y δ : ℝ, δ < 0 → f (x + δ) * f y = f (y + δ) * f x) :
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x) := by
  by_cases h0 : f 0 = 0
  · -- `f` vanishes
    have hz : ∀ z, f z = 0 := by
      intro z
      by_contra hz
      have hneg : ∀ δ < 0, f δ = 0 := fun δ hδ => by
        have e := h 0 z δ hδ
        rw [zero_add, h0, mul_zero] at e
        exact (mul_eq_zero.1 e).resolve_right hz
      have hz0 : 0 < z := by
        rcases lt_trichotomy z 0 with h1 | h1 | h1
        · exact absurd (hneg z h1) hz
        · exact absurd (h1 ▸ h0) hz
        · exact h1
      have e := h z (2 * z + 1) (-(z + 1)) (by linarith)
      rw [show z + -(z + 1) = -1 by ring, show 2 * z + 1 + -(z + 1) = z by ring,
        hneg (-1) (by norm_num), zero_mul] at e
      exact hz (mul_self_eq_zero.1 e.symm)
    exact ⟨0, 0, fun x => by rw [hz x, zero_mul]⟩
  · have hE : ∀ x y, f (x + y) * f 0 = f x * f y := by
      intro x y
      rcases lt_trichotomy y 0 with hy | rfl | hy
      · have e := h x 0 y hy
        rw [zero_add] at e
        rw [e, mul_comm]
      · rw [add_zero]
      · have e := h (x + y) y (-y) (neg_lt_zero.2 hy)
        rw [add_neg_cancel_right, add_neg_cancel] at e
        rw [e, mul_comm]
    obtain ⟨r, hr⟩ := exp_of_mul hf h0 hE
    exact ⟨f 0, r, hr⟩

/-! ### All sizes -/

/-- **Common shifts keep the order of the sums**, for nonempty profiles of all sizes: if the sum of
`f` over `m` is below the sum over `m'`, it stays so when every entry of both is shifted by one
`δ < 0`.  A device of the proofs on (P5a) with (A-P).

* `f`: the summand

The result is a proposition. -/
def ShiftKeeps (f : ℝ → ℝ) : Prop :=
  ∀ (m m' : Multiset ℝ) (δ : ℝ), m ≠ 0 → m' ≠ 0 → δ < 0 → (m.map f).sum < (m'.map f).sum →
    ((m.map fun x => x + δ).map f).sum < ((m'.map fun x => x + δ).map f).sum

/-- The equation of the shifts from the order of the sums over all sizes: the profiles with `x`
taken `p⁺ + 1` and `y` taken `q⁺` times, and with `x` taken `p⁻ + 1` and `y` taken `q⁻` times,
have sums that differ by `p · f x + q · f y`.

* `f`: the summand (implicit)
* `h`: common shifts keep the order of the sums
* `x`, `y`: the two arguments
* `δ`: the shift (implicit)
* `hδ`: `δ < 0`

The result is `f (x + δ) * f y = f (y + δ) * f x`. -/
theorem cross_of_shiftKeeps {f : ℝ → ℝ} (h : ShiftKeeps f) (x y : ℝ) {δ : ℝ} (hδ : δ < 0) :
    f (x + δ) * f y = f (y + δ) * f x := by
  refine cross_eq fun p q hpq => ?_
  have hp : ((p.toNat : ℕ) : ℝ) - (((-p).toNat : ℕ) : ℝ) = p := by
    exact_mod_cast Int.toNat_sub_toNat_neg p
  have hq : ((q.toNat : ℕ) : ℝ) - (((-q).toNat : ℕ) : ℝ) = q := by
    exact_mod_cast Int.toNat_sub_toNat_neg q
  have hne : ∀ i j : ℕ, i • ({x} : Multiset ℝ) + j • {y} + {x} ≠ 0 := by
    intro i j h0
    have := congrArg Multiset.card h0
    simp at this
  have key := h ((-p).toNat • {x} + (-q).toNat • {y} + {x}) (p.toNat • {x} + q.toNat • {y} + {x})
    δ (hne _ _) (hne _ _) hδ
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_nsmul, Multiset.sum_singleton, nsmul_eq_mul] at key
  rw [← hp, ← hq] at hpq ⊢
  have := key (by linarith)
  linarith

/-- **The step behind (P5a) with (A-P), all sizes**: a continuous `f` whose sums over nonempty
profiles of all sizes keep their order under common shifts is `a e^(r x)`, without an additive
constant; `a = 0` and `r = 0` are possible.

* `f`: the summand (implicit)
* `hf`: `f` is continuous
* `h`: common shifts keep the order of the sums

The result is some `a` and `r` with `f x = a * e^(r x)` for every `x`. -/
theorem exp_of_shiftKeeps {f : ℝ → ℝ} (hf : Continuous f) (h : ShiftKeeps f) :
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x) :=
  exp_of_cross hf fun x y _ hδ => cross_of_shiftKeeps h x y hδ

/-- **`a e^(r x)` in the shape of the claims on (P5a)**, with a factor that is not 0: for `a = 0`
the constant function 0 is `1 · e^(0 x) − 1`.

* `f`: the function (implicit)
* `h`: `f x = a * e^(r x)` for some `a` and `r`

The result is some `a ≠ 0`, `b` and `r` such that `f` is `a x + b` or `a e^(r x) + b` (the second
holds). -/
theorem shape_of_exp {f : ℝ → ℝ} (h : ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x)) :
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b) := by
  obtain ⟨a, r, h⟩ := h
  by_cases ha : a = 0
  · refine ⟨1, -1, 0, one_ne_zero, Or.inr fun x => ?_⟩
    rw [h x, ha]
    simp
  · exact ⟨a, 0, r, ha, Or.inr fun x => by rw [h x, add_zero]⟩

/-! ### Equal sizes -/

/-- **Common shifts keep the order of the sums**, for nonempty profiles of equal sizes: as
`ShiftKeeps`, with `card m = card m'`.  A device of the proofs on (P5a) with (A-P).

* `f`: the summand

The result is a proposition. -/
def ShiftKeepsEq (f : ℝ → ℝ) : Prop :=
  ∀ (m m' : Multiset ℝ) (δ : ℝ), m ≠ 0 → Multiset.card m = Multiset.card m' → δ < 0 →
    (m.map f).sum < (m'.map f).sum →
    ((m.map fun x => x + δ).map f).sum < ((m'.map fun x => x + δ).map f).sum

/-- The equation of the shifts for the differences of `f`, from the order of the sums over equal
sizes: the profiles `p⁺ x, p⁻ y, q⁺ z, q⁻ w, x` and `p⁻ x, p⁺ y, q⁻ z, q⁺ w, x` have equal sizes
and sums that differ by `p (f x − f y) + q (f z − f w)`.

* `f`: the summand (implicit)
* `h`: common shifts keep the order of the sums over equal sizes
* `x`, `y`, `z`, `w`: the four arguments
* `δ`: the shift (implicit)
* `hδ`: `δ < 0`

The result is `(f (x + δ) − f (y + δ)) (f z − f w) = (f (z + δ) − f (w + δ)) (f x − f y)`. -/
theorem cross_of_shiftKeepsEq {f : ℝ → ℝ} (h : ShiftKeepsEq f) (x y z w : ℝ) {δ : ℝ}
    (hδ : δ < 0) :
    (f (x + δ) - f (y + δ)) * (f z - f w) = (f (z + δ) - f (w + δ)) * (f x - f y) := by
  refine cross_eq fun p q hpq => ?_
  have hp : ((p.toNat : ℕ) : ℝ) - (((-p).toNat : ℕ) : ℝ) = p := by
    exact_mod_cast Int.toNat_sub_toNat_neg p
  have hq : ((q.toNat : ℕ) : ℝ) - (((-q).toNat : ℕ) : ℝ) = q := by
    exact_mod_cast Int.toNat_sub_toNat_neg q
  have key := h
    ((-p).toNat • {x} + p.toNat • {y} + (-q).toNat • {z} + q.toNat • {w} + {x})
    (p.toNat • {x} + (-p).toNat • {y} + q.toNat • {z} + (-q).toNat • {w} + {x}) δ
    (by
      intro h0
      have := congrArg Multiset.card h0
      simp at this)
    (by
      simp only [Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton]
      ring) hδ
  simp only [Multiset.map_add, Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_add,
    Multiset.sum_nsmul, Multiset.sum_singleton, nsmul_eq_mul] at key
  rw [← hp, ← hq] at hpq ⊢
  have := key (by linarith)
  linarith

/-- **The step behind (P5a) with (A-P), equal sizes**: a continuous `f` whose sums over nonempty
profiles of equal sizes keep their order under common shifts is affine, `a x + b`, or exponential,
`a e^(r x) + b`, with `a ≠ 0`; the constants are the case `r = 0`.

* `f`: the summand (implicit)
* `hf`: `f` is continuous
* `h`: common shifts keep the order of the sums over equal sizes

The result is some `a ≠ 0`, `b` and `r` such that `f` is `a x + b` or `a e^(r x) + b`. -/
theorem affine_or_exp_of_shiftKeepsEq {f : ℝ → ℝ} (hf : Continuous f) (h : ShiftKeepsEq f) :
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b) := by
  by_cases hconst : ∀ x, f x = f 0
  · exact ⟨1, f 0 - 1, 0, one_ne_zero, Or.inr fun x => by rw [hconst x]; simp⟩
  obtain ⟨z, hz⟩ := not_forall.1 hconst
  have hz0 : f z - f 0 ≠ 0 := sub_ne_zero.2 hz
  -- a shift by `δ < 0` multiplies the differences to the value at 0 by one factor
  have hneg : ∀ δ < 0, ∃ A : ℝ, A ≠ 0 ∧ ∀ x, f (x + δ) - f δ = A * (f x - f 0) := by
    intro δ hδ
    have e : ∀ x, f (x + δ) - f δ = (f (z + δ) - f δ) / (f z - f 0) * (f x - f 0) := by
      intro x
      have e := cross_of_shiftKeepsEq h x 0 z 0 hδ
      rw [zero_add] at e
      rw [div_mul_eq_mul_div, eq_div_iff hz0, e]
    refine ⟨_, fun h0 => ?_, e⟩
    rw [h0] at e
    have e1 := e (z - δ)
    have e2 := e (0 - δ)
    rw [sub_add_cancel, zero_mul] at e1 e2
    exact hz (by linarith)
  -- so does every shift
  have hall : ∀ δ, ∃ A : ℝ, ∀ x, f (x + δ) - f δ = A * (f x - f 0) := by
    intro δ
    rcases lt_trichotomy δ 0 with hδ | rfl | hδ
    · obtain ⟨A, -, hA⟩ := hneg δ hδ
      exact ⟨A, hA⟩
    · exact ⟨1, fun x => by rw [add_zero, one_mul]⟩
    · obtain ⟨A, hA0, hA⟩ := hneg (-δ) (neg_lt_zero.2 hδ)
      refine ⟨A⁻¹, fun x => ?_⟩
      have e1 := hA (x + δ)
      have e2 := hA δ
      rw [add_neg_cancel_right] at e1
      rw [add_neg_cancel] at e2
      rw [eq_inv_mul_iff_mul_eq₀ hA0]
      linear_combination e2 - e1
  choose A hA using hall
  by_cases h1 : ∀ δ, A δ = 1
  · -- `f − f 0` is additive
    have hadd : ∀ x y, f (x + y) - f 0 = (f x - f 0) + (f y - f 0) := by
      intro x y
      have e := hA y x
      rw [h1 y] at e
      linear_combination e
    have hL := map_real_smul (AddMonoidHom.mk' (fun x => f x - f 0) hadd)
      (hf.sub continuous_const)
    simp only [AddMonoidHom.mk'_apply, smul_eq_mul] at hL
    have hx : ∀ x, f x = (f 1 - f 0) * x + f 0 := by
      intro x
      have e := hL x 1
      rw [mul_one] at e
      linear_combination e
    refine ⟨f 1 - f 0, f 0, 0, fun h0 => hz ?_, Or.inl hx⟩
    rw [hx z, h0, zero_mul, zero_add]
  · -- `f − f 0` plus a constant is multiplicative
    obtain ⟨d, hd⟩ := not_forall.1 h1
    have hd1 : A d - 1 ≠ 0 := sub_ne_zero.2 hd
    obtain ⟨c, hc⟩ : ∃ c, c * (A d - 1) = f d - f 0 := ⟨(f d - f 0) / (A d - 1),
      div_mul_cancel₀ _ hd1⟩
    have hAc : ∀ x, f x - f 0 = (A x - 1) * c := by
      intro x
      have e1 := hA d x
      have e2 := hA x d
      rw [add_comm d x] at e2
      have : (A d - 1) * (f x - f 0 - (A x - 1) * c) = 0 := by
        linear_combination e2 - e1 - (A x - 1) * hc
      linarith [(mul_eq_zero.1 this).resolve_left hd1]
    have hc0 : c ≠ 0 := by
      intro h0
      apply hz0
      rw [hAc z, h0, mul_zero]
    obtain ⟨r, hr⟩ := exp_of_mul (f := fun x => f x - f 0 + c)
      ((hf.sub continuous_const).add continuous_const) (by simpa using hc0) fun x y => by
        have e := hA y x
        have ey := hAc y
        simp only [sub_self, zero_add]
        linear_combination c * e - (f x - f 0) * ey
    refine ⟨c, f 0 - c, r, hc0, Or.inr fun x => ?_⟩
    have e := hr x
    simp only [sub_self, zero_add] at e
    linear_combination e

/-! ### Profiles of capabilities with a given logarithm of the sum of powers -/

/-- A profile is the image of the list of `Fin (card m)` under some vector.

* `m`: the profile, a multiset

The result is some `a : Fin (card m) → ℝ` with `↑((List.finRange (card m)).map a) = m`. -/
theorem exists_vec (m : Multiset ℝ) :
    ∃ a : Fin (Multiset.card m) → ℝ,
      (((List.finRange (Multiset.card m)).map a : List ℝ) : Multiset ℝ) = m := by
  induction m using Quotient.inductionOn with
  | _ l => exact ⟨l.get, congrArg _ (List.map_get_finRange l)⟩

/-- **Equal shares**: finitely many positive numbers `y i` are `n (c i)^ζ` for one number `n ≥ 1`
of shares and constants `c i ∈ (0, 1]`.

* `ι`: the index type (implicit)
* `[Fintype ι]`: finitely many numbers
* `ζ`: the exponent (implicit)
* `hζ`: `0 < ζ`
* `y`: the numbers
* `hy`: they are positive

The result is some `n > 0` and `c` with `0 < c i ≤ 1` and `n * c i ^ ζ = y i`. -/
theorem exists_split {ι : Type} [Fintype ι] {ζ : ℝ} (hζ : 0 < ζ) (y : ι → ℝ)
    (hy : ∀ i, 0 < y i) :
    ∃ (n : ℕ) (c : ι → ℝ), 0 < n ∧ (∀ i, 0 < c i) ∧ (∀ i, c i ≤ 1) ∧
      ∀ i, (n : ℝ) * c i ^ ζ = y i := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 + ∑ i, y i)
  have hs : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => (hy i).le
  have hn0 : (0 : ℝ) < n := by linarith
  have hyn : ∀ i, y i / n ≤ 1 := fun i => by
    have := Finset.single_le_sum (fun j _ => (hy j).le) (Finset.mem_univ i)
    exact (div_le_one hn0).2 (by linarith)
  have hd : ∀ i, 0 < y i / n := fun i => div_pos (hy i) hn0
  refine ⟨n, fun i => (y i / n) ^ ζ⁻¹, by exact_mod_cast hn0,
    fun i => Real.rpow_pos_of_pos (hd i) _,
    fun i => Real.rpow_le_one (hd i).le (hyn i) (inv_nonneg.2 hζ.le), fun i => ?_⟩
  rw [Real.rpow_inv_rpow (hd i).le hζ.ne', mul_div_cancel₀ _ hn0.ne']

/-- **The scaling of the capabilities shifts the power**: with `n c^ζ = 2^(a/λ)`, the profile of
`n` entries `2^(δ/(λζ)) c` has the power `λ ld ∑ (·)^ζ = a + δ`.

* `lam`: the factor `λ` (implicit)
* `ζ`: the exponent (implicit)
* `hlam`: `λ ≠ 0`
* `hζ`: `ζ ≠ 0`
* `n`: the number of entries (implicit)
* `c`: the capability before the scaling (implicit)
* `a`: the power before the scaling (implicit)
* `hc`: `0 ≤ c`
* `hnc`: `n * c ^ ζ = 2 ^ (a / λ)`
* `δ`: the shift

The result is that equality. -/
theorem logPow_eq {lam ζ : ℝ} (hlam : lam ≠ 0) (hζ : ζ ≠ 0) {n : ℕ} {c a : ℝ} (hc : 0 ≤ c)
    (hnc : (n : ℝ) * c ^ ζ = 2 ^ (a / lam)) (δ : ℝ) :
    lam * Real.logb 2
      ((Multiset.replicate n (2 ^ (δ / (lam * ζ)) * c)).map fun x => x ^ ζ).sum = a + δ := by
  rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
    Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hc, ← Real.rpow_mul two_pos.le, mul_left_comm,
    hnc, ← Real.rpow_add two_pos, Real.logb_rpow two_pos (by norm_num)]
  field_simp
  ring

end P5aExp

end SafeAgents
