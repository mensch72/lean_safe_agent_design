import Trial.GoalFree.ProspectsSandwich

/-!
# A prospect again and again: factors that do not matter

Let `X` meet the five axioms on prospects, with its two numbers `ζ` and `r` (`HasNumbers`). If all
outcomes of a prospect come up to the time `N`, its count `2^(ζ X)` agrees with that of the note's
metric up to a factor of the order `N^ζ` (`ProspectsSandwich.lean`). For `n` copies of the prospect,
one after the other, both counts are the `n`-th powers, and the outcomes come up to the time `n N`:
the factor grows as a power of `n` only. So the two counts are equal (`HasNumbers.eq_of_bounded`).

**Status**: trial, all proved, no `sorry`. New definition: `Prospect.again`, a device of the proof.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

variable {X : Prospect → ℝ} {ζ r : ℝ}

/-! ### The same prospect again and again -/

namespace Prospect

/-- **The same prospect several times, one after the other.**

* `S`: the prospect
* `n`: how often it comes again after the first time

The result is a prospect, `S` for `n = 0`. -/
noncomputable def again (S : Prospect) : ℕ → Prospect
  | 0 => S
  | n + 1 => (S.again n).andThen S

/-- the laws of the repeated prospect.

* `hS`: `S.Ok`
* `S`: the prospect (implicit), with `hS`: its laws
* `n`: how often it comes again

The result is `Prospect.Ok`. -/
theorem Ok.again {S : Prospect} (hS : S.Ok) : ∀ n, (S.again n).Ok
  | 0 => hS
  | n + 1 => (Ok.again hS n).andThen hS

/-- a sum of two times that are bounded is bounded.

* `[MeasureTheory.SFinite μ]`, `[MeasureTheory.SFinite ν]`: the measure is a sum of finite ones; the
  measure is a sum of finite ones
* `hA`, `hB`: `μ (Set.Ioi A) = 0`; `ν (Set.Ioi B) = 0`
* `μ`, `ν`: the laws of the two times (implicit)
* `A`, `B`: the bounds (implicit), with `hA`, `hB`: nothing comes after them

The result is the equation. -/
theorem conv_Ioi {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {A B : ℝ} (hA : μ (Ioi A) = 0)
    (hB : ν (Ioi B) = 0) : (μ ∗ ν) (Ioi (A + B)) = 0 := by
  rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Ioi]
  refine measure_mono_null (t := (Ioi A ×ˢ univ) ∪ (univ ×ˢ Ioi B)) (fun x hx => ?_) ?_
  · have hx' : A + B < x.1 + x.2 := hx
    rcases lt_or_ge A x.1 with h | h
    · exact Or.inl ⟨h, trivial⟩
    · exact Or.inr ⟨trivial, mem_Ioi.2 (by linarith)⟩
  · refine measure_union_null ?_ ?_
    · rw [Measure.prod_prod, hA, zero_mul]
    · rw [Measure.prod_prod, hB, mul_zero]

/-- the bound of the times of the repeated prospect.

* `a`: an element of `(S.again n).Opt`
* `y`: an element of `(S.again n).Out`
* `hS`, `hN`: `S.Ok`; `∀ (a : S.Opt) (y : S.Out), (S.law a y) (Set.Ioi ↑N) = 0`
* `S`: the prospect (implicit), with `hS`: its laws
* `N`: the last time (implicit), with `hN`: no outcome of `S` comes after it
* `n`: how often it comes again

The result is that no outcome comes after the time `(n + 1) N`. -/
theorem again_Ioi {S : Prospect} (hS : S.Ok) {N : ℕ} (hN : ∀ a y, S.law a y (Ioi (N : ℝ)) = 0) :
    ∀ (n : ℕ) (a : (S.again n).Opt) (y : (S.again n).Out),
      (S.again n).law a y (Ioi (((n + 1) * N : ℕ) : ℝ)) = 0
  | 0, a, y => by
      rw [zero_add, one_mul]
      exact hN a y
  | n + 1, a, y => by
      have := (hS.again n).finite a.1 y.1
      have := hS.finite (a.2 y.1) y.2
      have e : (((n + 1 + 1) * N : ℕ) : ℝ) = (((n + 1) * N : ℕ) : ℝ) + (N : ℝ) := by
        push_cast
        ring
      rw [e]
      exact conv_Ioi (again_Ioi hS hN n a.1 y.1) (hN _ _)

end Prospect

/-- the powers of a repeated prospect add up.

* `hX`, `hS`: `GoalFree.ProspectShared X`; `S.Ok`
* `X`: the metric (implicit), with `hX`: the axioms
* `S`: the prospect (implicit), with `hS`: its laws
* `n`: how often it comes again

The result is the equation. -/
theorem ProspectShared.again (hX : ProspectShared X) {S : Prospect} (hS : S.Ok) :
    ∀ n : ℕ, X (S.again n) = (n + 1) * X S
  | 0 => by simp [Prospect.again]
  | n + 1 => by
      have e : X (S.again (n + 1)) = X (S.again n) + X S := hX.oneAfterOther _ _ (hS.again n) hS
      rw [e, ProspectShared.again hX hS n]
      push_cast
      ring

/-- the note's counts of a repeated prospect multiply.

* `hS`: `S.Ok`
* `ζ`, `r`: the exponent and the rate
* `S`: the prospect (implicit), with `hS`: its laws
* `n`: how often it comes again

The result is the equation. -/
theorem prospectValue_again (ζ r : ℝ) {S : Prospect} (hS : S.Ok) :
    ∀ n : ℕ, prospectValue ζ r (S.again n) = prospectValue ζ r S ^ (n + 1)
  | 0 => by simp [Prospect.again]
  | n + 1 => by
      have e : prospectValue ζ r (S.again (n + 1)) =
          prospectValue ζ r (S.again n) * prospectValue ζ r S :=
        prospectValue_andThen ζ r (hS.again n) hS
      rw [e, prospectValue_again ζ r hS n, ← pow_succ]

/-- **A factor that grows as a power of `n` does not matter for `n`-th powers.**

* `hy`, `hK`, `hm`, `hζ`: `0 < y`; `0 ≤ K`; `0 ≤ m`; `0 ≤ ζ`
* `x`, `y`: the two numbers (implicit), with `hy`: `0 < y`
* `K`, `m`, `ζ`: the constants of the factor (implicit), with `hK`, `hm`, `hζ`: not negative
* `h`: the bound for every `n`

The result is the inequality without the factor. -/
theorem le_of_pow_growth {x y K m ζ : ℝ} (hy : 0 < y) (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hζ : 0 ≤ ζ) (h : ∀ n : ℕ, x ^ (n + 1) ≤ K * ((n + 1) * m + 1) ^ ζ * y ^ (n + 1)) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  have q1 : 1 < x / y := (one_lt_div hy).2 hlt
  have hb : ∀ n : ℕ, (x / y) ^ (n + 1) ≤
      K * (m + 1) ^ ⌈ζ⌉₊ * ((n + 1 : ℕ) : ℝ) ^ ⌈ζ⌉₊ := fun n => by
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : ((n : ℝ) + 1) * m + 1 ≤ (m + 1) * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have h2 : (1 : ℝ) ≤ (m + 1) * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    rw [div_pow, div_le_iff₀ (pow_pos hy _)]
    refine (h n).trans (mul_le_mul_of_nonneg_right ?_ (pow_pos hy _).le)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hK
    calc (((n : ℝ) + 1) * m + 1) ^ ζ ≤ ((m + 1) * ((n + 1 : ℕ) : ℝ)) ^ ζ :=
          Real.rpow_le_rpow (by positivity) h1 hζ
      _ ≤ ((m + 1) * ((n + 1 : ℕ) : ℝ)) ^ ((⌈ζ⌉₊ : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2 (Nat.le_ceil ζ)
      _ = (m + 1) ^ ⌈ζ⌉₊ * ((n + 1 : ℕ) : ℝ) ^ ⌈ζ⌉₊ := by rw [Real.rpow_natCast, mul_pow]
  have lim := ((tendsto_add_atTop_iff_nat 1).2
    (tendsto_pow_const_div_const_pow_of_one_lt ⌈ζ⌉₊ q1)).const_mul (K * (m + 1) ^ ⌈ζ⌉₊)
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds one_pos)).exists
  have q0 : 0 < (x / y) ^ (n + 1) := pow_pos (one_pos.trans q1) _
  have h3 := hb n
  rw [← mul_div_assoc, div_lt_one q0] at hn
  linarith

/-- **For prospects all of whose outcomes come within some time the metric is the note's.**

* `h`, `hS`, `hN`: `GoalFree.HasNumbers X ζ r`; `S.Ok`; `∀ (a : S.Opt) (y : S.Out), (S.law a y)
  (Set.Ioi ↑N) = 0`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `S`: the prospect (implicit), with `hS`: its laws
* `N`: the last time (implicit), with `hN`: no outcome comes after it

The result is the equation of the counts. -/
theorem HasNumbers.eq_of_bounded (h : HasNumbers X ζ r) {S : Prospect} (hS : S.Ok) {N : ℕ}
    (hN : ∀ a y, S.law a y (Ioi (N : ℝ)) = 0) :
    (2 : ℝ) ^ (ζ * X S) = prospectValue ζ r S := by
  have hz := h.pos
  have v0 : (0 : ℝ) < 2 ^ (ζ * X S) := Real.rpow_pos_of_pos two_pos _
  have f0 := prospectValue_pos ζ h.rate hS
  have e : ∀ n : ℕ, (2 : ℝ) ^ (ζ * X (S.again n)) = (2 ^ (ζ * X S)) ^ (n + 1) := fun n => by
    rw [h.ax.again hS n, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    congr 1
    push_cast
    ring
  have hE : (0 : ℝ) ≤ Real.exp r := (Real.exp_pos r).le
  refine le_antisymm ?_ ?_
  · refine le_of_pow_growth (K := Real.exp r ^ ζ) (m := N) (ζ := ζ) f0
      (Real.rpow_nonneg hE _) (Nat.cast_nonneg N) hz.le fun n => ?_
    have l := h.count_le (hS.again n) (Prospect.again_Ioi hS hN n)
    rw [e, prospectValue_again ζ r hS] at l
    refine l.trans (le_of_eq ?_)
    push_cast
    rw [Real.mul_rpow (by positivity) hE]
    ring
  · refine le_of_pow_growth (K := 2 * (2 * Real.exp r) ^ ζ) (m := N) (ζ := ζ) v0
      (by positivity) (Nat.cast_nonneg N) hz.le fun n => ?_
    have l := h.le_count (hS.again n) (Prospect.again_Ioi hS hN n)
    rw [e, prospectValue_again ζ r hS] at l
    refine l.trans (le_of_eq ?_)
    push_cast
    rw [show 2 * (((n : ℝ) + 1) * N + 1) * Real.exp r = 2 * Real.exp r * (((n : ℝ) + 1) * N + 1) by
      ring, Real.mul_rpow (by positivity) (by positivity)]
    ring

end GoalFree

end SafeAgents
