import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import SafeAgents.Axiomatics.Steps

/-!
# The translation step on a half-line: X2

Step X2 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Sections 6.1 and 6.2, step (5)):
a function `f` that is continuous and strictly increasing on `[0, ∞)`, and whose shifts are affine
images of `f` itself, `f (x + t) = A f x + B`, is affine or exponential there. It serves the first
theorems of the level P (step (5) of the sum form: the order on the profiles is invariant under
the shifts `λ_I ld k` of a static component, `ld = log₂`) and of the level T (step (4)). On real
functions, with Mathlib only, over ℝ (decision 15), as the steps of `Axiomatics/Steps`; no
statement here speaks of models, capabilities or axioms.

* `translation_affine_or_exp` (the note's Section 6.1): if `f (y + t) = A t * f y + B t` for all
  `y, t ≥ 0`, then `f y = a y + b` with `a > 0`, or `f y = a e^(r y) + b` with `a r > 0`, on
  `[0, ∞)`.
* `translation_affine_or_exp_of_dense` (Section 6.2, step (5)): the same conclusion where the
  relation is known only for the shifts `c` of a set that meets every open interval of `[0, ∞)`,
  with constants `A`, `B` for each `c`.
* `translation_affine_or_exp_of_ld`: the case that step (5) meets, the shifts `c ld k` for the
  integers `k ≥ 1`; their differences `c ld (k / j)` are dense in `(0, ∞)`.

The values lie in a half-line, as the precedent of `FindingP5aExpWC` asks: no named hypothesis is
taken (the form on the whole line is `InvariantGeneratorShift`, `Axiomatics/Classical`).

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`).

**Mathlib and what is new.** Mathlib has no result on this functional equation; its Cauchy
equation (`map_real_smul`) asks additivity on the whole line. All statements here are new. The
proofs use F3 (`halfLine_affine`), the logarithm and the exponential (`Real.log_mul`,
`Real.exp_log`), the density of the rationals (`exists_rat_btwn`) and continuity in the
`ε`-`δ` form (`Metric.continuousOn_iff`).

**Proofs.** The note's sketch, with one change: the exponential is found from the multiplier, not
from `ln |g|`. If `A t = 1` for every `t > 0`, F3 gives `f` affine. Otherwise `A t₀ ≠ 1` for some
`t₀ > 0`; with `p = B t₀ / (1 − A t₀)` the function `g = f − p` has `g (y + t₀) = A t₀ g y`;
commuting the shifts `t` and `t₀` gives `g (y + t) = A t g y`. A zero of `g` at `y₀` would give one
at `y₀ + t₀`, against strict monotonicity, so `E t = g t / g 0` is defined, multiplicative on
`[0, ∞)` and positive (`E t = E (t / 2)²`), and F3 applied to `log E` gives `E t = e^(r t)`.
For a dense set of shifts, the constants of a shift `c` are those read from `f` at `0` and `1`,
`A c = (f (1 + c) − f c) / (f 1 − f 0)`, continuous in `c`; so the relation holds for every shift
by continuity. For the shifts `c ld k`, the relations at `j` and at `k` give the relation at
`c ld (k / j)`, as in the shift lemma X1 (`shift_linear`, `Axiomatics/Steps`).
-/

namespace SafeAgents

open Set

/-- **X2: the translation step**: if `f` is continuous and strictly increasing on `[0, ∞)` and
`f (y + t) = A t * f y + B t` for all `y, t ≥ 0`, then `f` is affine, `a y + b` with `a > 0`, or
exponential, `a e^(r y) + b` with `a r > 0`, on `[0, ∞)`.

Step X2 of `notes/phase-a-ptl-findings.md`, Section 7, as stated in its Section 6.1. Not in
Mathlib. New here: the statement and the proof (the module's docstring): F3 (`halfLine_affine`)
if `A ≡ 1` on `(0, ∞)`, else F3 applied to the logarithm of the multiplier of `f − p`.

* `f`: the real function
* `A`: the multiplier of each shift `t`
* `B`: the constant term of each shift `t`
* `hf`: `f` is continuous on `[0, ∞)`
* `hfm`: `f` is strictly increasing on `[0, ∞)`
* `htr`: for `y, t ≥ 0`, `f (y + t) = A t * f y + B t`

The result is the disjunction: there are `a > 0` and `b` with `f y = a y + b` for every `y ≥ 0`,
or there are `a`, `r`, `b` with `a r > 0` and `f y = a e^(r y) + b` for every `y ≥ 0`. -/
theorem translation_affine_or_exp {f A B : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hfm : StrictMonoOn f (Ici 0))
    (htr : ∀ y, 0 ≤ y → ∀ t, 0 ≤ t → f (y + t) = A t * f y + B t) :
    (∃ a b : ℝ, 0 < a ∧ ∀ y, 0 ≤ y → f y = a * y + b) ∨
      ∃ a r b : ℝ, 0 < a * r ∧ ∀ y, 0 ≤ y → f y = a * Real.exp (r * y) + b := by
  have hf01 : f 0 < f 1 := hfm (le_refl (0 : ℝ)) (mem_Ici.2 zero_le_one) zero_lt_one
  by_cases hA : ∀ t, 0 < t → A t = 1
  · -- every shift adds a constant: F3
    left
    obtain ⟨a, b, hab⟩ := halfLine_affine (s₀ := 0) hf fun t ht u hu v hv => by
      have e1 := htr u hu t ht.le
      have e2 := htr v hv t ht.le
      rw [hA t ht] at e1 e2
      linarith
    refine ⟨a, b, ?_, hab⟩
    have e0 := hab 0 le_rfl
    have e1 := hab 1 zero_le_one
    linarith
  right
  obtain ⟨t₀, ht₀, hA₀⟩ : ∃ t, 0 < t ∧ A t ≠ 1 := by
    by_contra hc
    exact hA fun t ht => by_contra fun h => hc ⟨t, ht, h⟩
  have h1A : 1 - A t₀ ≠ 0 := sub_ne_zero.2 (Ne.symm hA₀)
  obtain ⟨p, hp⟩ : ∃ p, p * (1 - A t₀) = B t₀ := ⟨B t₀ / (1 - A t₀), div_mul_cancel₀ _ h1A⟩
  -- the shift by `t₀` multiplies `f − p` by `A t₀`
  have hg₀ : ∀ y, 0 ≤ y → f (y + t₀) - p = A t₀ * (f y - p) := by
    intro y hy
    rw [htr y hy t₀ ht₀.le]
    linear_combination (-1 : ℝ) * hp
  -- commuting the shifts `t` and `t₀`: every shift has no constant term for `f − p`
  have hβ : ∀ t, 0 ≤ t → A t * p + B t - p = 0 := by
    intro t ht
    have e1 := hg₀ t ht
    have e2 := htr t₀ ht₀.le t ht
    have e3 := htr 0 le_rfl t ht
    have e4 := hg₀ 0 le_rfl
    rw [zero_add] at e3 e4
    rw [add_comm t₀ t] at e2
    have hprod : (1 - A t₀) * (A t * p + B t - p) = 0 := by
      linear_combination e1 - e2 + A t₀ * e3 - A t * e4
    exact (mul_eq_zero.1 hprod).resolve_left h1A
  have hmul : ∀ y, 0 ≤ y → ∀ t, 0 ≤ t → f (y + t) - p = A t * (f y - p) := by
    intro y hy t ht
    rw [htr y hy t ht]
    linear_combination hβ t ht
  -- `f − p` has no zero on `[0, ∞)`
  have hne : ∀ y, 0 ≤ y → f y - p ≠ 0 := by
    intro y hy h
    have e := hg₀ y hy
    rw [h, mul_zero] at e
    have hlt : f y < f (y + t₀) :=
      hfm hy (show (0 : ℝ) ≤ y + t₀ by linarith) (by linarith)
    linarith
  have hc₀ : f 0 - p ≠ 0 := hne 0 le_rfl
  -- the multiplier `E t = (f t − p) / (f 0 − p)` is multiplicative and positive
  have hE : ∀ u, 0 ≤ u → ∀ v, 0 ≤ v →
      (f (u + v) - p) / (f 0 - p) = (f u - p) / (f 0 - p) * ((f v - p) / (f 0 - p)) := by
    intro u hu v hv
    have e1 := hmul u hu v hv
    have e2 := hmul 0 le_rfl v hv
    rw [zero_add] at e2
    rw [e1, e2]
    field_simp
  have hEpos : ∀ u, 0 ≤ u → 0 < (f u - p) / (f 0 - p) := by
    intro u hu
    have hu2 : 0 ≤ u / 2 := by positivity
    have e := hE (u / 2) hu2 (u / 2) hu2
    rw [add_halves] at e
    rw [e]
    exact mul_self_pos.2 (div_ne_zero (hne _ hu2) hc₀)
  -- F3 for the logarithm of the multiplier
  have hcont : ContinuousOn (fun u => Real.log ((f u - p) / (f 0 - p))) (Ici 0) :=
    ((hf.sub continuousOn_const).div_const _).log fun u hu => (hEpos u hu).ne'
  obtain ⟨r, c, hrc⟩ := halfLine_affine (s₀ := 0) hcont fun t ht u hu v hv => by
    rw [hE u hu t ht.le, hE v hv t ht.le,
      Real.log_mul (hEpos u hu).ne' (hEpos t ht.le).ne',
      Real.log_mul (hEpos v hv).ne' (hEpos t ht.le).ne']
    ring
  have hc0 : c = 0 := by
    have e := hrc 0 le_rfl
    rw [div_self hc₀, Real.log_one, mul_zero, zero_add] at e
    exact e.symm
  have hform : ∀ y, 0 ≤ y → f y = (f 0 - p) * Real.exp (r * y) + p := by
    intro y hy
    have e := hrc y hy
    rw [hc0, add_zero] at e
    have hexp : (f y - p) / (f 0 - p) = Real.exp (r * y) := by
      rw [← e, Real.exp_log (hEpos y hy)]
    rw [div_eq_iff hc₀] at hexp
    linarith
  refine ⟨f 0 - p, r, p, ?_, hform⟩
  -- the sign of `a r`: `f 0 < f 1` gives `a (e^r − 1) > 0`
  have e1 := hform 1 zero_le_one
  rw [mul_one] at e1
  have hpos : 0 < (f 0 - p) * (Real.exp r - 1) := by nlinarith
  rcases lt_trichotomy r 0 with hr | hr | hr
  · have hexp : Real.exp r - 1 < 0 := by
      have := Real.exp_lt_exp.2 hr
      rw [Real.exp_zero] at this
      linarith
    have ha : f 0 - p < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg ha hr
  · rw [hr, Real.exp_zero, sub_self, mul_zero] at hpos
    exact absurd hpos (lt_irrefl 0)
  · have hexp : 0 < Real.exp r - 1 := by
      have := Real.exp_lt_exp.2 hr
      rw [Real.exp_zero] at this
      linarith
    have ha : 0 < f 0 - p := by nlinarith
    exact mul_pos ha hr

/-- **X2 for a dense set of shifts** (the note's Section 6.2, step (5)): if `f` is continuous and
strictly increasing on `[0, ∞)`, `D` meets every open interval `(a, b)` with `0 ≤ a`, and for every
`c ∈ D` with `c > 0` there are constants `A`, `B` with `f (x + c) = A * f x + B` for all `x ≥ 0`,
then `f` is affine, `a y + b` with `a > 0`, or exponential, `a e^(r y) + b` with `a r > 0`, on
`[0, ∞)`.

Step X2 of `notes/phase-a-ptl-findings.md`, Section 7. Not in Mathlib. New here: the statement
and the proof: the constants of a shift `c` in `D` are `A c = (f (1 + c) − f c) / (f 1 − f 0)` and
`B c = f c − A c * f 0`, which are continuous in `c`; by continuity and density the relation
holds for every shift `t ≥ 0`, and `translation_affine_or_exp` applies.

* `f`: the real function
* `D`: the set of the shifts for which the relation is known
* `hf`: `f` is continuous on `[0, ∞)`
* `hfm`: `f` is strictly increasing on `[0, ∞)`
* `hD`: for `0 ≤ a < b` there is `c ∈ D` with `a < c < b`
* `hshift`: for `c ∈ D` with `c > 0` there are `A`, `B` with `f (x + c) = A * f x + B` for
  every `x ≥ 0`

The result is the disjunction of `translation_affine_or_exp`: `f y = a y + b` with `a > 0` on
`[0, ∞)`, or `f y = a e^(r y) + b` with `a r > 0` on `[0, ∞)`. -/
theorem translation_affine_or_exp_of_dense {f : ℝ → ℝ} {D : Set ℝ} (hf : ContinuousOn f (Ici 0))
    (hfm : StrictMonoOn f (Ici 0)) (hD : ∀ a b, 0 ≤ a → a < b → ∃ c ∈ D, a < c ∧ c < b)
    (hshift : ∀ c ∈ D, 0 < c → ∃ A B : ℝ, ∀ x, 0 ≤ x → f (x + c) = A * f x + B) :
    (∃ a b : ℝ, 0 < a ∧ ∀ y, 0 ≤ y → f y = a * y + b) ∨
      ∃ a r b : ℝ, 0 < a * r ∧ ∀ y, 0 ≤ y → f y = a * Real.exp (r * y) + b := by
  have hf01 : f 0 < f 1 := hfm (le_refl (0 : ℝ)) (mem_Ici.2 zero_le_one) zero_lt_one
  have hd : f 1 - f 0 ≠ 0 := (sub_pos.2 hf01).ne'
  -- the relation on `D`, with the constants read from `f` at `0` and `1`
  have hon : ∀ c ∈ D, 0 < c → ∀ x, 0 ≤ x →
      f (x + c) = (f (1 + c) - f c) / (f 1 - f 0) * f x
        + (f c - (f (1 + c) - f c) / (f 1 - f 0) * f 0) := by
    intro c hc hc0 x hx
    obtain ⟨A, B, hAB⟩ := hshift c hc hc0
    have e1 := hAB 1 zero_le_one
    have e0 := hAB 0 le_rfl
    rw [zero_add] at e0
    have hA : (f (1 + c) - f c) / (f 1 - f 0) = A := by
      rw [div_eq_iff hd, e1, e0]
      ring
    rw [hA, hAB x hx, e0]
    ring
  -- continuity of the shifted function
  have hsh : ∀ w, 0 ≤ w → ContinuousOn (fun s => f (w + s)) (Ici 0) := fun w hw =>
    hf.comp (continuousOn_const.add continuousOn_id) fun s hs => by
      simp only [mem_Ici] at hs ⊢
      linarith
  refine translation_affine_or_exp (A := fun t => (f (1 + t) - f t) / (f 1 - f 0))
    (B := fun t => f t - (f (1 + t) - f t) / (f 1 - f 0) * f 0) hf hfm fun y hy t ht => ?_
  rcases ht.eq_or_lt with rfl | ht
  · rw [add_zero, add_zero, div_self hd]
    ring
  by_contra hne
  set G : ℝ → ℝ := fun s => f (y + s) - (f (1 + s) - f s) / (f 1 - f 0) * f y
    - (f s - (f (1 + s) - f s) / (f 1 - f 0) * f 0) with hG
  have hGt : G t ≠ 0 := by
    simp only [hG]
    intro h
    exact hne (by linarith)
  have hAc : ContinuousOn (fun s => (f (1 + s) - f s) / (f 1 - f 0)) (Ici 0) :=
    ((hsh 1 zero_le_one).sub hf).div_const _
  have hGc : ContinuousOn G (Ici 0) :=
    ((hsh y hy).sub (hAc.mul continuousOn_const)).sub (hf.sub (hAc.mul continuousOn_const))
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousOn_iff.1 hGc t (mem_Ici.2 ht.le) |G t|
    (abs_pos.2 hGt)
  obtain ⟨c, hcD, hc1, hc2⟩ := hD (max 0 (t - δ)) (t + δ) (le_max_left _ _)
    (max_lt (by linarith) (by linarith))
  have hc0 : 0 < c := lt_of_le_of_lt (le_max_left _ _) hc1
  have hct : t - δ < c := lt_of_le_of_lt (le_max_right _ _) hc1
  have hGc0 : G c = 0 := by
    simp only [hG]
    rw [hon c hcD hc0 y hy]
    ring
  have hdist : dist c t < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have := hδG c (mem_Ici.2 hc0.le) hdist
  rw [hGc0, Real.dist_eq, zero_sub, abs_neg] at this
  exact lt_irrefl _ this

/-- the shifts `c ld (k / j)`, `k > j ≥ 1`, are dense in `(0, ∞)`: between `a > 0` and `b > a`
lies one of them (a rational strictly between `2^(a / c)` and `2^(b / c)`, `exists_rat_btwn`; the
argument of the private helper of X1 in `Axiomatics/Steps`).

* `c`: the factor of the shifts
* `a`, `b`: the ends of the interval
* `hc`: `0 < c`
* `ha`: `0 < a`
* `hab`: `a < b`

The result is the existence of integers `k > j ≥ 1` with `a < c (ld k − ld j) < b`. -/
private theorem transl_dense {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hab : a < b) :
    ∃ k j : ℕ, 1 ≤ j ∧ j < k ∧ a < c * (Real.logb 2 k - Real.logb 2 j) ∧
      c * (Real.logb 2 k - Real.logb 2 j) < b := by
  have hlo : (1 : ℝ) < 2 ^ (a / c) := Real.one_lt_rpow one_lt_two (div_pos ha hc)
  have hlohi : (2 : ℝ) ^ (a / c) < 2 ^ (b / c) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (div_lt_div_of_pos_right hab hc)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlohi
  have hq0 : (0 : ℝ) < q := by linarith
  have hqn : 0 < q.num := Rat.num_pos.2 (by exact_mod_cast hq0)
  have hk : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hqn.le]
  have hj : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hqkj : (q : ℝ) = (q.num.toNat : ℝ) / (q.den : ℝ) := by rw [hk, Rat.cast_def]
  have hkpos : (0 : ℝ) < (q.num.toNat : ℝ) := by rw [hk]; exact_mod_cast hqn
  have hld : Real.logb 2 (q.num.toNat : ℝ) - Real.logb 2 (q.den : ℝ) = Real.logb 2 q := by
    rw [hqkj, Real.logb_div hkpos.ne' hj.ne']
  have hlq1 : a / c < Real.logb 2 q := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two hq0]; exact hq1
  have hlq2 : Real.logb 2 q < b / c := by
    rw [Real.logb_lt_iff_lt_rpow one_lt_two hq0]; exact hq2
  refine ⟨q.num.toNat, q.den, q.den_pos, ?_, ?_, ?_⟩
  · have h1 : (1 : ℝ) < (q.num.toNat : ℝ) / (q.den : ℝ) := hqkj ▸ (hlo.trans hq1)
    rw [one_lt_div hj] at h1
    exact_mod_cast h1
  · rw [hld]; rw [div_lt_iff₀ hc] at hlq1; linarith
  · rw [hld]; rw [lt_div_iff₀ hc] at hlq2; linarith

/-- **X2 for the shifts `c ld k`** (the case of the note's Section 6.2, step (5), where (P5-SC)
with static components in `k` goals gives the shifts `λ_I ld k`): if `f` is continuous and
strictly increasing on `[0, ∞)`, `c > 0`, and for every integer `k ≥ 1` there are constants `A`,
`B` with `f (x + c ld k) = A * f x + B` for all `x ≥ 0` (`ld = log₂`), then `f` is affine, `a y + b`
with `a > 0`, or exponential, `a e^(r y) + b` with `a r > 0`, on `[0, ∞)`.

Step X2 of `notes/phase-a-ptl-findings.md`, Section 7. Not in Mathlib. New here: the statement
and the proof: the relations at `j` and at `k > j` give one at `c ld (k / j)` (the multiplier at
`j` is not 0, as `f` is not constant), these shifts are dense in `(0, ∞)`, and
`translation_affine_or_exp_of_dense` applies.

* `f`: the real function
* `c`: the factor of the shifts `c ld k`
* `hf`: `f` is continuous on `[0, ∞)`
* `hfm`: `f` is strictly increasing on `[0, ∞)`
* `hc`: `0 < c`
* `hshift`: for every integer `k ≥ 1` there are `A`, `B` with `f (x + c ld k) = A * f x + B` for
  every `x ≥ 0`

The result is the disjunction of `translation_affine_or_exp`: `f y = a y + b` with `a > 0` on
`[0, ∞)`, or `f y = a e^(r y) + b` with `a r > 0` on `[0, ∞)`. -/
theorem translation_affine_or_exp_of_ld {f : ℝ → ℝ} {c : ℝ} (hf : ContinuousOn f (Ici 0))
    (hfm : StrictMonoOn f (Ici 0)) (hc : 0 < c)
    (hshift : ∀ k : ℕ, 1 ≤ k →
      ∃ A B : ℝ, ∀ x, 0 ≤ x → f (x + c * Real.logb 2 k) = A * f x + B) :
    (∃ a b : ℝ, 0 < a ∧ ∀ y, 0 ≤ y → f y = a * y + b) ∨
      ∃ a r b : ℝ, 0 < a * r ∧ ∀ y, 0 ≤ y → f y = a * Real.exp (r * y) + b := by
  refine translation_affine_or_exp_of_dense
    (D := {t | ∃ k j : ℕ, 1 ≤ j ∧ j < k ∧ t = c * (Real.logb 2 k - Real.logb 2 j)}) hf hfm
    (fun a b ha hab => ?_) ?_
  · obtain ⟨k, j, hj, hjk, h1, h2⟩ :=
      transl_dense hc (show 0 < (a + b) / 2 by linarith) (show (a + b) / 2 < b by linarith)
    exact ⟨_, ⟨k, j, hj, hjk, rfl⟩, by linarith, h2⟩
  rintro _ ⟨k, j, hj, hjk, rfl⟩ -
  obtain ⟨Ak, Bk, hAk⟩ := hshift k (by omega)
  obtain ⟨Aj, Bj, hAj⟩ := hshift j hj
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hlj : 0 ≤ c * Real.logb 2 j := mul_nonneg hc.le (Real.logb_nonneg one_lt_two hj0)
  have hAj0 : Aj ≠ 0 := by
    intro h0
    have e0 := hAj 0 le_rfl
    have e1 := hAj 1 zero_le_one
    simp only [h0, zero_mul, zero_add] at e0 e1
    have := hfm (show (0 : ℝ) ≤ c * Real.logb 2 j by linarith)
      (show (0 : ℝ) ≤ 1 + c * Real.logb 2 j by linarith) (by linarith)
    linarith
  refine ⟨Ak / Aj, (Bk - Bj) / Aj, fun x hx => ?_⟩
  have hlk : Real.logb 2 j < Real.logb 2 k :=
    Real.logb_lt_logb one_lt_two (by linarith) (by exact_mod_cast hjk)
  have ht : 0 ≤ x + c * (Real.logb 2 k - Real.logb 2 j) := by
    have := mul_pos hc (sub_pos.2 hlk)
    linarith
  have e1 := hAj _ ht
  rw [show x + c * (Real.logb 2 k - Real.logb 2 j) + c * Real.logb 2 j
    = x + c * Real.logb 2 k by ring, hAk x hx] at e1
  rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hAj0]
  linarith

end SafeAgents
