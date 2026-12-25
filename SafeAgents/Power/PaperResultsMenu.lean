import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The optimal size of a menu: the function of the menu size

Plan task 3.7 (b), Proposition 7 of the EMPO paper (`notes/phase-b-paper-results.md`).  A human
who weighs the option that serves the goal with `b` and every other option with 1 (`b = e^(β_h)`
for a Boltzmann-rational human) picks the right one of `t` options with probability
`b / (b + t − 1)`.  With the discount factor `γ` per round and the exponent `ζ`, the `t` goals of a
menu, one per option, have the sum of powers

  `menuSum b γ ζ t = t (γ b / (b + t − 1))^ζ`.

This file studies that function: first for real `t`, then for the sizes `1, 2, …` of real menus.

* **The peak.** `menuPeak b ζ = (b − 1)/(ζ − 1)`, written `t*`.  For `ζ > 1` the function is
  strictly increasing on `[0, t*]` (`menuSum_strictMonoOn`) and strictly decreasing on `[t*, ∞)`
  (`menuSum_strictAntiOn`, for `b > 1`), so `t*` is its only maximiser (`menuSum_lt_peak`).  For
  `b ≤ 1`, a human no better than chance, it is strictly decreasing (`menuSum_strictAntiOn_one`).
  All four follow from one comparison of two points, `menuSum_lt_of_mul_nonneg`, by the strict
  inequality of Bernoulli.
* **The exponent matters.** For `0 ≤ ζ ≤ 1` and `b > 1` the function is strictly increasing: no
  menu is too large (`menuSum_strictMonoOn_of_le_one`).
* **Menus of whole sizes.** `MenuOptimal b γ ζ S k`: `k` is an optimal size among the sizes `S`.
  Every optimal size among `1, …, N` is at distance less than 1 from `t*` moved into `[1, N]`
  (`MenuOptimal.abs_sub_lt_one`), so it is `t*` rounded down or up
  (`MenuOptimal.eq_floor_or_ceil`).  An optimal size among all sizes exists
  (`exists_menuOptimal`), and it is the optimal size among `1, …, N` for every
  `N ≥ max 1 t*` (`menuOptimal_Ici_iff`): the bound `N` plays no role once it is large enough.
* **The exact rule for `ζ = 2`.** One more option helps exactly if `k (k + 1) < (b − 1)²`
  (`menuSum_two_lt_iff`), that is, if `t* = b − 1` is above the geometric mean of `k` and `k + 1`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **The sum over the goals of a menu, as a function of its size**: `t` goals, one per option,
each with the capability `γ b / (b + t − 1)`, summed after raising to the power `ζ`.
In a formula: `menuSum b γ ζ t = t (γ b / (b + t − 1))^ζ`.

* `b`: the human's weight on the option that serves the goal, against 1 on every other option
  (`b = e^(β_h)` for a Boltzmann-rational human whose options are worth 1 and 0)
* `γ`: the human's discount factor `γ_h` per round
* `ζ`: the exponent of the capability in individual power
* `t`: the size of the menu, here a real number

The result is that real number. -/
noncomputable def menuSum (b γ ζ t : ℝ) : ℝ := t * (γ * b / (b + t - 1)) ^ ζ

/-- **The real size at which the sum is largest**: `t* = (b − 1)/(ζ − 1)`, the value named in
Proposition 7 of the EMPO paper with `b = e^(β_h)`.  It does not depend on the discount factor.

* `b`: the human's weight on the option that serves the goal
* `ζ`: the exponent of the capability in individual power

The result is that real number. -/
noncomputable def menuPeak (b ζ : ℝ) : ℝ := (b - 1) / (ζ - 1)

/-! ### Real sizes -/

section Real

variable {b γ ζ s t : ℝ}

/-- `t` is at most the peak exactly if `(ζ − 1) t ≤ b − 1`.

* `b`, `ζ`, `t`: the weight, the exponent and the size (implicit)
* `hζ`: `1 < ζ`

The result is that equivalence. -/
theorem le_menuPeak_iff (hζ : 1 < ζ) : t ≤ menuPeak b ζ ↔ (ζ - 1) * t ≤ b - 1 := by
  rw [menuPeak, le_div_iff₀ (sub_pos.2 hζ), mul_comm]

/-- `t` is at least the peak exactly if `b − 1 ≤ (ζ − 1) t`.

* `b`, `ζ`, `t`: the weight, the exponent and the size (implicit)
* `hζ`: `1 < ζ`

The result is that equivalence. -/
theorem menuPeak_le_iff (hζ : 1 < ζ) : menuPeak b ζ ≤ t ↔ b - 1 ≤ (ζ - 1) * t := by
  rw [menuPeak, div_le_iff₀ (sub_pos.2 hζ), mul_comm]

/-- the sum is positive at a positive size.

* `b`, `γ`, `ζ`, `t`: the weight, the discount factor, the exponent and the size (implicit)
* `hb`, `hγ`, `ht`: `b`, `γ` and `t` are positive
* `hbt`: `0 < b + t − 1`

The result is `0 < menuSum b γ ζ t`. -/
theorem menuSum_pos (hb : 0 < b) (hγ : 0 < γ) (ht : 0 < t) (hbt : 0 < b + t - 1) :
    0 < menuSum b γ ζ t :=
  mul_pos ht (Real.rpow_pos_of_pos (div_pos (mul_pos hγ hb) hbt) ζ)

/-- the sum at the size `s`, written with the capability of the size `t`.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `s`, `t`: the two sizes (implicit)
* `hb`, `hγ`: `b` and `γ` are positive
* `hs`, `ht`: `0 < b + s − 1` and `0 < b + t − 1`

The result is `menuSum b γ ζ s = s ((b + t − 1)/(b + s − 1))^ζ (γ b/(b + t − 1))^ζ`. -/
theorem menuSum_eq_mul (hb : 0 < b) (hγ : 0 < γ) (hs : 0 < b + s - 1) (ht : 0 < b + t - 1) :
    menuSum b γ ζ s =
      s * ((b + t - 1) / (b + s - 1)) ^ ζ * (γ * b / (b + t - 1)) ^ ζ := by
  have h1 : γ * b / (b + s - 1) = (b + t - 1) / (b + s - 1) * (γ * b / (b + t - 1)) := by
    have h2 := hs.ne'
    have h3 := ht.ne'
    field_simp
  rw [menuSum, h1, Real.mul_rpow (div_pos ht hs).le (div_pos (mul_pos hγ hb) ht).le, mul_assoc]

/-- the comparison of two sizes, without the discount factor: `t` is worse than `s`.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `s`, `t`: the two sizes (implicit)
* `hb`, `hγ`: `b` and `γ` are positive
* `hs`, `ht`: `0 < b + s − 1` and `0 < b + t − 1`

The result is `menuSum b γ ζ t < menuSum b γ ζ s ↔ t < s ((b + t − 1)/(b + s − 1))^ζ`. -/
theorem menuSum_lt_iff (hb : 0 < b) (hγ : 0 < γ) (hs : 0 < b + s - 1) (ht : 0 < b + t - 1) :
    menuSum b γ ζ t < menuSum b γ ζ s ↔ t < s * ((b + t - 1) / (b + s - 1)) ^ ζ := by
  rw [menuSum_eq_mul (s := s) (t := t) hb hγ hs ht, menuSum]
  exact mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos (div_pos (mul_pos hγ hb) ht) ζ)

/-- the same comparison in the other direction: `s` is worse than `t`.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `s`, `t`: the two sizes (implicit)
* `hb`, `hγ`: `b` and `γ` are positive
* `hs`, `ht`: `0 < b + s − 1` and `0 < b + t − 1`

The result is `menuSum b γ ζ s < menuSum b γ ζ t ↔ s ((b + t − 1)/(b + s − 1))^ζ < t`. -/
theorem menuSum_lt_iff' (hb : 0 < b) (hγ : 0 < γ) (hs : 0 < b + s - 1) (ht : 0 < b + t - 1) :
    menuSum b γ ζ s < menuSum b γ ζ t ↔ s * ((b + t - 1) / (b + s - 1)) ^ ζ < t := by
  rw [menuSum_eq_mul (s := s) (t := t) hb hγ hs ht, menuSum]
  exact mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos (div_pos (mul_pos hγ hb) ht) ζ)

/-- a quotient of the two denominators, written as one plus a step.

* `b`, `s`, `t`: the weight and the two sizes (implicit)
* `hs`: `0 < b + s − 1`

The result is `(b + t − 1)/(b + s − 1) = 1 + (t − s)/(b + s − 1)`. -/
theorem menuDenom_div (hs : 0 < b + s - 1) :
    (b + t - 1) / (b + s - 1) = 1 + (t - s) / (b + s - 1) := by
  have h := hs.ne'
  field_simp
  ring

/-- the step of `menuDenom_div` is at least `−1`.

* `b`, `s`, `t`: the weight and the two sizes (implicit)
* `hs`, `ht`: `0 < b + s − 1` and `0 < b + t − 1`

The result is `−1 ≤ (t − s)/(b + s − 1)`. -/
theorem neg_one_le_menuStep (hs : 0 < b + s - 1) (ht : 0 < b + t - 1) :
    -1 ≤ (t - s) / (b + s - 1) := by
  rw [le_div_iff₀ hs]
  linarith

/-- **The comparison of two sizes on one side of the peak**: `t` is strictly worse than `s ≠ t` if
`s` lies between the peak and `t` (the peak included).  "Between" is the hypothesis `h`:
`t − s` and `(ζ − 1) s − (b − 1)`, which has the sign of `s − t*`, do not have opposite signs.
Proof by the strict inequality of Bernoulli `1 + ζ x < (1 + x)^ζ` at `x = (t − s)/(b + s − 1)`.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `s`, `t`: the better and the worse size (implicit)
* `hb`, `hγ`, `hζ`: `0 < b`, `0 < γ` and `1 < ζ`
* `hs`: `0 < s`
* `hbs`, `hbt`: `0 < b + s − 1` and `0 < b + t − 1`
* `hne`: `t ≠ s`
* `h`: `0 ≤ (t − s) ((ζ − 1) s − (b − 1))`

The result is `menuSum b γ ζ t < menuSum b γ ζ s`. -/
theorem menuSum_lt_of_mul_nonneg (hb : 0 < b) (hγ : 0 < γ) (hζ : 1 < ζ) (hs : 0 < s)
    (hbs : 0 < b + s - 1) (hbt : 0 < b + t - 1) (hne : t ≠ s)
    (h : 0 ≤ (t - s) * ((ζ - 1) * s - (b - 1))) : menuSum b γ ζ t < menuSum b γ ζ s := by
  rw [menuSum_lt_iff hb hγ hbs hbt, menuDenom_div hbs]
  have h1 : 1 + ζ * ((t - s) / (b + s - 1)) < (1 + (t - s) / (b + s - 1)) ^ ζ :=
    one_add_mul_self_lt_rpow_one_add (neg_one_le_menuStep hbs hbt)
      (div_ne_zero (sub_ne_zero.2 hne) hbs.ne') hζ
  have h2 : s * (1 + ζ * ((t - s) / (b + s - 1))) - t =
      (t - s) * ((ζ - 1) * s - (b - 1)) / (b + s - 1) := by
    have h3 := hbs.ne'
    field_simp
    ring
  have h4 : 0 ≤ s * (1 + ζ * ((t - s) / (b + s - 1))) - t := by
    rw [h2]
    exact div_nonneg h hbs.le
  exact (sub_nonneg.1 h4).trans_lt (mul_lt_mul_of_pos_left h1 hs)

/-- **Before the peak the sum is strictly increasing.**

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `hb`, `hγ`, `hζ`: `0 < b`, `0 < γ` and `1 < ζ`

The result is that `menuSum b γ ζ` is strictly increasing on `[0, t*]`, `t* = menuPeak b ζ`
(empty for `b < 1`). -/
theorem menuSum_strictMonoOn (hb : 0 < b) (hγ : 0 < γ) (hζ : 1 < ζ) :
    StrictMonoOn (menuSum b γ ζ) (Set.Icc 0 (menuPeak b ζ)) := by
  intro s hs t ht hst
  have ht0 : 0 < t := hs.1.trans_lt hst
  have h1 : (ζ - 1) * t ≤ b - 1 := (le_menuPeak_iff hζ).1 ht.2
  have h2 : 0 < b - 1 := (mul_pos (sub_pos.2 hζ) ht0).trans_le h1
  have hs0 : 0 ≤ s := hs.1
  exact menuSum_lt_of_mul_nonneg hb hγ hζ ht0 (by linarith) (by linarith) hst.ne
    (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))

/-- **After the peak the sum is strictly decreasing**, for a human better than chance.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `hb`, `hγ`, `hζ`: `1 < b`, `0 < γ` and `1 < ζ`

The result is that `menuSum b γ ζ` is strictly decreasing on `[t*, ∞)`, `t* = menuPeak b ζ`. -/
theorem menuSum_strictAntiOn (hb : 1 < b) (hγ : 0 < γ) (hζ : 1 < ζ) :
    StrictAntiOn (menuSum b γ ζ) (Set.Ici (menuPeak b ζ)) := by
  intro s hs t _ hst
  have hs' : menuPeak b ζ ≤ s := hs
  have hs0 : 0 < s := (div_pos (sub_pos.2 hb) (sub_pos.2 hζ)).trans_le hs'
  have h1 : b - 1 ≤ (ζ - 1) * s := (menuPeak_le_iff hζ).1 hs'
  exact menuSum_lt_of_mul_nonneg (by linarith) hγ hζ hs0 (by linarith) (by linarith) hst.ne'
    (mul_nonneg (by linarith) (by linarith))

/-- **For a human no better than chance the sum is strictly decreasing**: for `b ≤ 1` the peak is
at most 0, and among the menus of at least one option the smallest is the best.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `hb`, `hb1`: `0 < b ≤ 1`
* `hγ`, `hζ`: `0 < γ` and `1 < ζ`

The result is that `menuSum b γ ζ` is strictly decreasing on `(1 − b, ∞)`. -/
theorem menuSum_strictAntiOn_one (hb : 0 < b) (hb1 : b ≤ 1) (hγ : 0 < γ) (hζ : 1 < ζ) :
    StrictAntiOn (menuSum b γ ζ) (Set.Ioi (1 - b)) := by
  intro s hs t _ hst
  have hs' : 1 - b < s := hs
  have h1 : 0 < (ζ - 1) * s := mul_pos (sub_pos.2 hζ) (by linarith)
  exact menuSum_lt_of_mul_nonneg hb hγ hζ (by linarith) (by linarith) (by linarith) hst.ne'
    (mul_nonneg (by linarith) (by linarith))

/-- **The peak is the only maximiser** among the real sizes `t ≥ 0`.

* `b`, `γ`, `ζ`, `t`: the weight, the discount factor, the exponent and the size (implicit)
* `hb`, `hγ`, `hζ`: `1 < b`, `0 < γ` and `1 < ζ`
* `ht`: `0 ≤ t`
* `hne`: `t` is not the peak

The result is `menuSum b γ ζ t < menuSum b γ ζ (menuPeak b ζ)`. -/
theorem menuSum_lt_peak (hb : 1 < b) (hγ : 0 < γ) (hζ : 1 < ζ) (ht : 0 ≤ t)
    (hne : t ≠ menuPeak b ζ) : menuSum b γ ζ t < menuSum b γ ζ (menuPeak b ζ) := by
  have h0 : 0 < menuPeak b ζ := div_pos (sub_pos.2 hb) (sub_pos.2 hζ)
  rcases lt_or_gt_of_ne hne with h | h
  · exact menuSum_strictMonoOn (by linarith) hγ hζ ⟨ht, h.le⟩ ⟨h0.le, le_rfl⟩ h
  · exact menuSum_strictAntiOn hb hγ hζ (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h

/-- **Without an exponent above 1 no menu is too large**: for `0 ≤ ζ ≤ 1` and a human better than
chance the sum is strictly increasing in the size.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `hb`, `hγ`: `1 < b` and `0 < γ`
* `hζ0`, `hζ1`: `0 ≤ ζ ≤ 1`

The result is that `menuSum b γ ζ` is strictly increasing on `[0, ∞)`. -/
theorem menuSum_strictMonoOn_of_le_one (hb : 1 < b) (hγ : 0 < γ) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    StrictMonoOn (menuSum b γ ζ) (Set.Ici 0) := by
  intro s hs t _ hst
  have hs0 : 0 ≤ s := hs
  have hA : 0 < b + s - 1 := by linarith
  have hB : 0 < b + t - 1 := by linarith
  rw [menuSum_lt_iff' (by linarith) hγ hA hB, menuDenom_div hA]
  have h1 : (1 + (t - s) / (b + s - 1)) ^ ζ ≤ 1 + ζ * ((t - s) / (b + s - 1)) :=
    rpow_one_add_le_one_add_mul_self (neg_one_le_menuStep hA hB) hζ0 hζ1
  have h2 : t - s * (1 + ζ * ((t - s) / (b + s - 1))) =
      (t - s) * ((1 - ζ) * s + (b - 1)) / (b + s - 1) := by
    have h3 := hA.ne'
    field_simp
    ring
  have h4 : 0 < t - s * (1 + ζ * ((t - s) / (b + s - 1))) := by
    rw [h2]
    have h5 : 0 ≤ (1 - ζ) * s := mul_nonneg (sub_nonneg.2 hζ1) hs0
    exact div_pos (mul_pos (sub_pos.2 hst) (by linarith)) hA
  exact (mul_le_mul_of_nonneg_left h1 hs0).trans_lt (sub_pos.1 h4)

/-- **The exact rule for `ζ = 2`**: one more option raises the sum exactly if `t (t + 1)` is below
`(b − 1)²`, the square of the peak `t* = b − 1`.

* `b`, `γ`, `t`: the weight, the discount factor and the size (implicit)
* `hb`, `hγ`: `b` and `γ` are positive
* `hbt`: `0 < b + t − 1`

The result is `menuSum b γ 2 t < menuSum b γ 2 (t + 1) ↔ t (t + 1) < (b − 1)²`. -/
theorem menuSum_two_lt_iff (hb : 0 < b) (hγ : 0 < γ) (hbt : 0 < b + t - 1) :
    menuSum b γ 2 t < menuSum b γ 2 (t + 1) ↔ t * (t + 1) < (b - 1) ^ 2 := by
  have h1 : 0 < b + (t + 1) - 1 := by linarith
  rw [menuSum_lt_iff hb hγ h1 hbt, Real.rpow_two, div_pow, mul_div_assoc',
    lt_div_iff₀ (pow_pos h1 2)]
  have h2 : (t + 1) * (b + t - 1) ^ 2 - t * (b + (t + 1) - 1) ^ 2 =
      (b - 1) ^ 2 - t * (t + 1) := by ring
  constructor <;> intro h <;> linarith

end Real

/-! ### Menus of whole sizes -/

/-- **An optimal menu size** among the sizes `S`: `k` is in `S`, and no size of `S` has a larger
sum.  With `S = {1, …, N}` this is the robot's best choice in the model with at most `N`
options; with `S = {1, 2, …}` it is the choice without a bound.

* `b`: the human's weight on the option that serves the goal
* `γ`: the human's discount factor
* `ζ`: the exponent of the capability
* `S`: the sizes the robot can choose
* `k`: the size

The result is that proposition. -/
def MenuOptimal (b γ ζ : ℝ) (S : Set ℕ) (k : ℕ) : Prop :=
  k ∈ S ∧ ∀ j ∈ S, menuSum b γ ζ j ≤ menuSum b γ ζ k

section Whole

variable {b γ ζ : ℝ} {S T : Set ℕ} {N j k : ℕ}

/-- an optimal size stays optimal among fewer sizes that still contain it.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `S`, `T`: the fewer and the more sizes (implicit)
* `k`: the size (implicit)
* `h`: `k` is optimal among `T`
* `hST`: `S ⊆ T`
* `hk`: `k ∈ S`

The result is that `k` is optimal among `S`. -/
theorem MenuOptimal.mono (h : MenuOptimal b γ ζ T k) (hST : S ⊆ T) (hk : k ∈ S) :
    MenuOptimal b γ ζ S k :=
  ⟨hk, fun j hj => h.2 j (hST hj)⟩

/-- if one more option was possible, the peak is below the size plus one.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `S`, `k`: the possible sizes and the optimal size (implicit)
* `h`: `k` is optimal among `S`
* `hb`, `hγ`, `hζ`: `0 < b`, `0 < γ` and `1 < ζ`
* `hk`: `1 ≤ k`
* `hk'`: `k + 1 ∈ S`

The result is `menuPeak b ζ < k + 1`. -/
theorem MenuOptimal.peak_lt_add_one (h : MenuOptimal b γ ζ S k) (hb : 0 < b) (hγ : 0 < γ)
    (hζ : 1 < ζ) (hk : 1 ≤ k) (hk' : k + 1 ∈ S) : menuPeak b ζ < k + 1 := by
  by_contra hcon
  have h1 : (ζ - 1) * ((k : ℝ) + 1) ≤ b - 1 := (le_menuPeak_iff hζ).1 (not_lt.1 hcon)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 := h.2 (k + 1) hk'
  push_cast at h2
  exact absurd h2 (not_le.2 (menuSum_lt_of_mul_nonneg hb hγ hζ (by linarith) (by linarith)
    (by linarith) (lt_add_one _).ne (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith))))

/-- if one option less was possible, the size is below the peak plus one.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `S`: the possible sizes (implicit)
* `j`, `k`: the size with one option less, and the optimal size (implicit)
* `h`: `k` is optimal among `S`
* `hb`, `hγ`, `hζ`: `0 < b`, `0 < γ` and `1 < ζ`
* `hj`, `hjS`: `1 ≤ j` and `j ∈ S`
* `hjk`: `j + 1 = k`

The result is `k < menuPeak b ζ + 1`. -/
theorem MenuOptimal.lt_peak_add_one (h : MenuOptimal b γ ζ S k) (hb : 0 < b) (hγ : 0 < γ)
    (hζ : 1 < ζ) (hj : 1 ≤ j) (hjS : j ∈ S) (hjk : j + 1 = k) : (k : ℝ) < menuPeak b ζ + 1 := by
  subst hjk
  by_contra hcon
  push_cast at hcon
  have h1 : b - 1 ≤ (ζ - 1) * (j : ℝ) := (menuPeak_le_iff hζ).1 (by linarith)
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h2 := h.2 j hjS
  push_cast at h2
  exact absurd h2 (not_le.2 (menuSum_lt_of_mul_nonneg hb hγ hζ (by linarith) (by linarith)
    (by linarith) (lt_add_one _).ne' (mul_nonneg (by linarith) (by linarith))))

/-- **Every optimal menu size is at distance less than 1 from the peak**, moved into the range
`[1, N]` of the possible sizes.  This is Proposition 7 of the EMPO paper for the function of the
menu size, with an exact meaning for its "approximately".

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `N`: the largest possible size (implicit)
* `k`: the size (implicit)
* `h`: `k` is optimal among `1, …, N`
* `hb`, `hγ`, `hζ`: `0 < b`, `0 < γ` and `1 < ζ`

The result is `|k − max 1 (min N t*)| < 1` with `t* = menuPeak b ζ`. -/
theorem MenuOptimal.abs_sub_lt_one (h : MenuOptimal b γ ζ (Set.Icc 1 N) k) (hb : 0 < b)
    (hγ : 0 < γ) (hζ : 1 < ζ) : |(k : ℝ) - max 1 (min (N : ℝ) (menuPeak b ζ))| < 1 := by
  obtain ⟨hk1, hkN⟩ := h.1
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  rw [abs_sub_lt_iff]
  constructor
  · rcases hk1.eq_or_lt with h1 | h1
    · have h2 : (k : ℝ) = 1 := by exact_mod_cast h1.symm
      linarith [le_max_left (1 : ℝ) (min (N : ℝ) (menuPeak b ζ))]
    · have h2 := h.lt_peak_add_one (j := k - 1) hb hγ hζ (by omega) ⟨by omega, by omega⟩
        (by omega)
      have h3 : (k : ℝ) - 1 < min (N : ℝ) (menuPeak b ζ) := lt_min (by linarith) (by linarith)
      linarith [le_max_right (1 : ℝ) (min (N : ℝ) (menuPeak b ζ))]
  · have h1 : max 1 (min (N : ℝ) (menuPeak b ζ)) < k + 1 := by
      refine max_lt (by linarith) ?_
      rcases hkN.eq_or_lt with h2 | h2
      · exact min_lt_of_left_lt (by rw [← h2]; exact lt_add_one _)
      · exact min_lt_of_right_lt (h.peak_lt_add_one hb hγ hζ hk1 ⟨by omega, h2⟩)
    linarith

/-- the same for a peak inside the range of the possible sizes.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `N`, `k`: the largest possible size and the optimal size (implicit)
* `h`: `k` is optimal among `1, …, N`
* `hb`, `hγ`, `hζ`: `0 < b`, `0 < γ` and `1 < ζ`
* `h1`, `hN`: `1 ≤ t* ≤ N`

The result is `|k − t*| < 1` with `t* = menuPeak b ζ`. -/
theorem MenuOptimal.abs_sub_peak_lt_one (h : MenuOptimal b γ ζ (Set.Icc 1 N) k) (hb : 0 < b)
    (hγ : 0 < γ) (hζ : 1 < ζ) (h1 : 1 ≤ menuPeak b ζ) (hN : menuPeak b ζ ≤ N) :
    |(k : ℝ) - menuPeak b ζ| < 1 := by
  have h2 := h.abs_sub_lt_one hb hγ hζ
  rwa [min_eq_right hN, max_eq_right h1] at h2

/-- **An optimal menu size is the peak rounded down or up**, for a peak inside the range of the
possible sizes.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `N`, `k`: the largest possible size and the optimal size (implicit)
* `h`: `k` is optimal among `1, …, N`
* `hb`, `hγ`, `hζ`: `0 < b`, `0 < γ` and `1 < ζ`
* `h1`, `hN`: `1 ≤ t* ≤ N`

The result is `k = ⌊t*⌋` or `k = ⌈t*⌉` with `t* = menuPeak b ζ`. -/
theorem MenuOptimal.eq_floor_or_ceil (h : MenuOptimal b γ ζ (Set.Icc 1 N) k) (hb : 0 < b)
    (hγ : 0 < γ) (hζ : 1 < ζ) (h1 : 1 ≤ menuPeak b ζ) (hN : menuPeak b ζ ≤ N) :
    k = ⌊menuPeak b ζ⌋₊ ∨ k = ⌈menuPeak b ζ⌉₊ := by
  have h2 := abs_sub_lt_iff.1 (h.abs_sub_peak_lt_one hb hγ hζ h1 hN)
  have hk1 : 1 ≤ k := h.1.1
  rcases le_or_gt (k : ℝ) (menuPeak b ζ) with h3 | h3
  · exact Or.inl ((Nat.floor_eq_iff (by linarith)).2 ⟨h3, by linarith⟩).symm
  · refine Or.inr ((Nat.ceil_eq_iff (by omega)).2 ⟨?_, h3.le⟩).symm
    rw [Nat.cast_sub hk1, Nat.cast_one]
    linarith

/-- sizes above a bound `N ≥ max 1 t*` are worse than `N`.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `N`, `j`: the bound and the size (implicit)
* `hb`, `hγ`, `hζ`: `0 < b`, `0 < γ` and `1 < ζ`
* `hN`: `max 1 t* ≤ N`
* `hj`: `N < j`

The result is `menuSum b γ ζ j < menuSum b γ ζ N`. -/
theorem menuSum_lt_of_peak_le_of_lt (hb : 0 < b) (hγ : 0 < γ) (hζ : 1 < ζ)
    (hN : max 1 (menuPeak b ζ) ≤ N) (hj : N < j) : menuSum b γ ζ j < menuSum b γ ζ N := by
  have h1 : (1 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have h2 : b - 1 ≤ (ζ - 1) * (N : ℝ) := (menuPeak_le_iff hζ).1 ((le_max_right _ _).trans hN)
  have h3 : (N : ℝ) < j := by exact_mod_cast hj
  exact menuSum_lt_of_mul_nonneg hb hγ hζ (by linarith) (by linarith) (by linarith) h3.ne'
    (mul_nonneg (by linarith) (by linarith))

/-- **A large enough bound plays no role**: for `N ≥ max 1 t*` the optimal sizes among all sizes
`1, 2, …` are the optimal sizes among `1, …, N`.  So the model with a bounded choice of the size
gives the answer of the choice of any size.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `N`, `k`: the bound and the size (implicit)
* `hb`, `hγ`, `hζ`: `0 < b`, `0 < γ` and `1 < ζ`
* `hN`: `max 1 t* ≤ N` with `t* = menuPeak b ζ`

The result is that equivalence. -/
theorem menuOptimal_Ici_iff (hb : 0 < b) (hγ : 0 < γ) (hζ : 1 < ζ)
    (hN : max 1 (menuPeak b ζ) ≤ N) :
    MenuOptimal b γ ζ (Set.Ici 1) k ↔ MenuOptimal b γ ζ (Set.Icc 1 N) k := by
  have h1 : 1 ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  constructor
  · intro h
    refine h.mono (fun _ hj => hj.1) ⟨h.1, ?_⟩
    by_contra hk
    exact absurd (h.2 N h1) (not_le.2 (menuSum_lt_of_peak_le_of_lt hb hγ hζ hN (not_le.1 hk)))
  · intro h
    refine ⟨h.1.1, fun j hj => ?_⟩
    rcases le_or_gt j N with h2 | h2
    · exact h.2 j ⟨hj, h2⟩
    · exact (menuSum_lt_of_peak_le_of_lt hb hγ hζ hN h2).le.trans (h.2 N ⟨h1, le_rfl⟩)

/-- an optimal size among `1, …, N` exists.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent
* `N`: the largest possible size (implicit)
* `hN`: `1 ≤ N`

The result is the existence of such a size. -/
theorem exists_menuOptimal_Icc (b γ ζ : ℝ) (hN : 1 ≤ N) :
    ∃ k, MenuOptimal b γ ζ (Set.Icc 1 N) k :=
  Set.exists_max_image (Set.Icc 1 N) (fun j : ℕ => menuSum b γ ζ j) (Set.finite_Icc 1 N)
    ⟨1, le_rfl, hN⟩

/-- **An optimal menu size exists among all sizes** `1, 2, …`, although there are infinitely many.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `hb`, `hγ`, `hζ`: `0 < b`, `0 < γ` and `1 < ζ`

The result is the existence of such a size. -/
theorem exists_menuOptimal (hb : 0 < b) (hγ : 0 < γ) (hζ : 1 < ζ) :
    ∃ k, MenuOptimal b γ ζ (Set.Ici 1) k := by
  have h1 : max 1 (menuPeak b ζ) ≤ (⌈max 1 (menuPeak b ζ)⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : 1 ≤ ⌈max 1 (menuPeak b ζ)⌉₊ := by exact_mod_cast (le_max_left _ _).trans h1
  obtain ⟨k, hk⟩ := exists_menuOptimal_Icc b γ ζ h2
  exact ⟨k, (menuOptimal_Ici_iff hb hγ hζ h1).2 hk⟩

/-- **Every optimal menu size among all sizes is at distance less than 1 from the peak**, or from
1 if the peak is below 1.

* `b`, `γ`, `ζ`: the weight, the discount factor and the exponent (implicit)
* `k`: the size (implicit)
* `h`: `k` is optimal among `1, 2, …`
* `hb`, `hγ`, `hζ`: `0 < b`, `0 < γ` and `1 < ζ`

The result is `|k − max 1 t*| < 1` with `t* = menuPeak b ζ`. -/
theorem MenuOptimal.abs_sub_lt_one_of_Ici (h : MenuOptimal b γ ζ (Set.Ici 1) k) (hb : 0 < b)
    (hγ : 0 < γ) (hζ : 1 < ζ) : |(k : ℝ) - max 1 (menuPeak b ζ)| < 1 := by
  have h1 : max 1 (menuPeak b ζ) ≤ (⌈max 1 (menuPeak b ζ)⌉₊ : ℝ) := Nat.le_ceil _
  have h2 := ((menuOptimal_Ici_iff hb hγ hζ h1).1 h).abs_sub_lt_one hb hγ hζ
  rwa [min_eq_right ((le_max_right _ _).trans h1)] at h2

end Whole

end SafeAgents
