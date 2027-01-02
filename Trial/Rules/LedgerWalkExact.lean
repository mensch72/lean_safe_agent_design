import Trial.Rules.LedgerMany
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum

/-!
# Exact mean absolute distance of the fair ledger walk
-/

namespace SafeAgents.Ledger.RoughWalkExact

open Finset

/-- The unnormalised binomial sum for the walk, with `k` counting upward steps.

* `n`: the number of steps
* `d`: the starting point

The result is the sum weighted by `Nat.choose n k`, before division by `2 ^ n`. -/
noncomputable def walkTotal (n : ℕ) (d : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (Nat.choose n k : ℝ) * |d + 2 * (k : ℝ) - (n : ℝ)|

/-- Reflection symmetry of the fair walk.

* `n`: the number of steps
* `d`: the starting point

The result is `walk n (-d) = walk n d`. -/
theorem walk_neg (n : ℕ) (d : ℝ) : walk n (-d) = walk n d := by
  induction n generalizing d with
  | zero => simp [walk]
  | succ n ih =>
      simp only [walk]
      rw [show -d + 1 = -(d - 1) by ring, show -d - 1 = -(d + 1) by ring, ih, ih]
      ring

/-- Pascal's recurrence for the unnormalised binomial sum.

* `n`: the current number of steps
* `d`: the starting point

The result splits row `n + 1` into the two row-`n` sums at `d + 1` and `d - 1`. -/
theorem walkTotal_succ (n : ℕ) (d : ℝ) :
    walkTotal (n + 1) d = walkTotal n (d + 1) + walkTotal n (d - 1) := by
  classical
  conv_lhs => rw [walkTotal, Finset.sum_range_succ']
  simp only [walkTotal]
  simp_rw [Nat.choose_succ_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_mul, Finset.sum_add_distrib]
  have h₁ :
      (∑ x ∈ range (n + 1), (Nat.choose n x : ℝ) *
        |d + 2 * ((x : ℝ) + 1) - ((n : ℝ) + 1)|) =
      ∑ x ∈ range (n + 1), (Nat.choose n x : ℝ) *
        |d + 1 + 2 * (x : ℝ) - (n : ℝ)| := by
    apply Finset.sum_congr rfl
    intro x hx
    have h : d + 2 * ((x : ℝ) + 1) - ((n : ℝ) + 1) =
        d + 1 + 2 * (x : ℝ) - (n : ℝ) := by ring
    rw [h]
  rw [h₁]
  have h₂ :
      (∑ x ∈ range (n + 1), (Nat.choose n (x + 1) : ℝ) *
        |d + 2 * ((x : ℝ) + 1) - ((n : ℝ) + 1)|) +
        ((Nat.choose (n + 1) 0 : ℕ) : ℝ) * |d + 2 * (0 : ℝ) - ((n : ℝ) + 1)| =
      ∑ x ∈ range (n + 1), (Nat.choose n x : ℝ) *
        |d - 1 + 2 * (x : ℝ) - (n : ℝ)| := by
    rw [Finset.sum_range_succ]
    simp only [Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero]
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro x hx
      have h : d + 2 * ((x : ℝ) + 1) - ((n : ℝ) + 1) =
          d - 1 + 2 * ((x + 1 : ℕ) : ℝ) - (n : ℝ) := by
        push_cast
        ring
      rw [h]
    · congr 1; ring
  linarith [h₂]

/-- The binomial-sum representation of `SafeAgents.Ledger.walk`.

* `n`: the number of steps
* `d`: the starting point

The result is `walk n d = walkTotal n d / 2 ^ n`. -/
theorem walk_eq_total (n : ℕ) (d : ℝ) :
    walk n d = walkTotal n d / (2 : ℝ) ^ n := by
  induction n generalizing d with
  | zero => simp [walk, walkTotal]
  | succ n ih =>
      rw [walk, walkTotal_succ, ih, ih, pow_succ]
      ring

/-- The second finite difference of the absolute value away from and at zero.

* `x`: the real endpoint
* `h`: the endpoint is at most `-1`, zero, or at least `1`

The result is zero in the two nonzero cases and two at zero. -/
theorem abs_second_difference {x : ℝ} (h : x ≤ -1 ∨ x = 0 ∨ 1 ≤ x) :
    |x + 1| + |x - 1| - 2 * |x| = if x = 0 then 2 else 0 := by
  rcases h with h | h | h
  · have h₁ : x + 1 ≤ 0 := by linarith
    have h₂ : x - 1 ≤ 0 := by linarith
    have h₃ : x ≤ 0 := by linarith
    rw [abs_of_nonpos h₁, abs_of_nonpos h₂, abs_of_nonpos h₃]
    have hx : x ≠ 0 := by linarith
    simp [hx]
    ring
  · subst x
    norm_num
  · have h₁ : 0 ≤ x + 1 := by linarith
    have h₂ : 0 ≤ x - 1 := by linarith
    have h₃ : 0 ≤ x := by linarith
    rw [abs_of_nonneg h₁, abs_of_nonneg h₂, abs_of_nonneg h₃]
    have hx : x ≠ 0 := by linarith
    simp [hx]
    ring

/-- The binomial coefficients selected by a zero endpoint.

* `n`: the number of steps

The result is the sum of `Nat.choose n k` over indices with `2 * k = n`. -/
noncomputable def centralSum (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), if 2 * k = n then (Nat.choose n k : ℝ) else 0

/-- Evaluation of the zero-endpoint binomial sum.

* `n`: the number of steps

The result is `Nat.choose n (n / 2)` for even `n` and zero for odd `n`. -/
theorem centralSum_eq (n : ℕ) :
    centralSum n = if n % 2 = 0 then (Nat.choose n (n / 2) : ℝ) else 0 := by
  classical
  by_cases h : n % 2 = 0
  · have he : Even n := Nat.even_iff.mpr h
    have hn : 2 * (n / 2) = n := Nat.two_mul_div_two_of_even he
    rw [centralSum, ite_eq_left h]
    calc
      _ = (if 2 * (n / 2) = n then (Nat.choose n (n / 2) : ℝ) else 0) := by
        apply Finset.sum_eq_single_of_mem (n / 2)
        · simp only [Finset.mem_range]
          omega
        · intro b hb hne
          have hba : 2 * b ≠ n := by omega
          rw [ite_eq_right hba]
      _ = _ := by rw [ite_eq_left hn]
  · rw [centralSum, ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b hb
    have hba : 2 * b ≠ n := by omega
    rw [ite_eq_right hba]

/-- The second difference of the binomial sum selects the central mass.

* `n`: the number of steps

The result equates the second difference at zero with `2 * centralSum n`. -/
theorem walkTotal_second_difference (n : ℕ) :
    walkTotal n 1 + walkTotal n (-1) - 2 * walkTotal n 0 = 2 * centralSum n := by
  classical
  simp only [walkTotal, centralSum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hkn : 2 * k = n
  · have hn : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hkn.symm
    have h₁ : 1 + 2 * (k : ℝ) - (n : ℝ) = 1 := by linarith
    have h₂ : -1 + 2 * (k : ℝ) - (n : ℝ) = -1 := by linarith
    have h₃ : 0 + 2 * (k : ℝ) - (n : ℝ) = 0 := by linarith
    rw [h₁, h₂, h₃, ite_eq_left hkn]
    norm_num
    ring
  · have hiZ : 2 * (k : ℤ) - (n : ℤ) ≤ -1 ∨ 1 ≤ 2 * (k : ℤ) - (n : ℤ) := by
      omega
    have hi : 2 * (k : ℝ) - (n : ℝ) ≤ -1 ∨ 1 ≤ 2 * (k : ℝ) - (n : ℝ) := by
      exact_mod_cast hiZ
    have hx : 2 * (k : ℝ) - (n : ℝ) ≠ 0 := by
      intro hx
      apply hkn
      have hn : 2 * (k : ℝ) = (n : ℝ) := by linarith
      exact_mod_cast hn
    have hp := abs_second_difference
      (x := 2 * (k : ℝ) - (n : ℝ)) (by
        rcases hi with hi | hi
        · exact Or.inl hi
        · exact Or.inr (Or.inr hi))
    have h₁ : 1 + 2 * (k : ℝ) - (n : ℝ) =
        (2 * (k : ℝ) - (n : ℝ)) + 1 := by ring
    have h₂ : -1 + 2 * (k : ℝ) - (n : ℝ) =
        (2 * (k : ℝ) - (n : ℝ)) - 1 := by ring
    have h₃ : 0 + 2 * (k : ℝ) - (n : ℝ) =
        2 * (k : ℝ) - (n : ℝ) := by ring
    rw [h₁, h₂, h₃, ite_eq_right hkn, ite_eq_right hx] at *
    linear_combination (Nat.choose n k : ℝ) * hp

/-- One-step recurrence of the mean absolute walk from zero.

* `n`: the current number of steps

The result adds `centralSum n / 2 ^ n` to `walk n 0`. -/
theorem walk_succ_zero (n : ℕ) :
    walk (n + 1) 0 = walk n 0 + centralSum n / (2 : ℝ) ^ n := by
  have hnext : walk (n + 1) 0 = walk n 1 := by
    simp only [walk]
    rw [show (0 : ℝ) + 1 = 1 by norm_num, show (0 : ℝ) - 1 = -1 by norm_num,
      walk_neg]
    ring
  rw [hnext]
  have hsecond := congrArg (fun x : ℝ => x / (2 : ℝ) ^ n)
    (walkTotal_second_difference n)
  simp only [sub_div, add_div, mul_div_assoc] at hsecond
  rw [← walk_eq_total n 1, ← walk_eq_total n (-1), ← walk_eq_total n 0,
    walk_neg] at hsecond
  linarith

/-- The central sum at an even horizon.

* `m`: half the number of steps

The result is `centralSum (2 * m) = Nat.choose (2 * m) m`. -/
theorem centralSum_even (m : ℕ) :
    centralSum (2 * m) = (Nat.choose (2 * m) m : ℝ) := by
  have hdiv : 2 * m / 2 = m := by omega
  simp [centralSum_eq, hdiv]

/-- The central sum at an odd horizon.

* `m`: the index for which the horizon is `2 * m + 1`

The result is `centralSum (2 * m + 1) = 0`. -/
theorem centralSum_odd (m : ℕ) : centralSum (2 * m + 1) = 0 := by
  rw [centralSum_eq, ite_eq_right (by omega)]

/-- The closed form at the paired horizons `2m−1` and `2m`.

* `m`: the ceiling of half the horizon

The result is `2 * m * Nat.choose (2 * m) m / 4 ^ m`. -/
noncomputable def walkClosed (m : ℕ) : ℝ :=
  2 * (m : ℝ) * (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m

/-- The recurrence of the closed form.

* `m`: the current central-binomial index

The result adds `Nat.choose (2 * m) m / 4 ^ m` to `walkClosed m`. -/
theorem walkClosed_succ (m : ℕ) :
    walkClosed (m + 1) = walkClosed m + (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := by
  have h := Nat.succ_mul_centralBinom_succ m
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have hr : ((m + 1 : ℕ) : ℝ) * (Nat.choose (2 * (m + 1)) (m + 1) : ℝ) =
      2 * (2 * (m : ℝ) + 1) * (Nat.choose (2 * m) m : ℝ) := by
    exact_mod_cast h
  simp only [walkClosed, pow_succ]
  have h4 : (4 : ℝ) ^ m ≠ 0 := by positivity
  field_simp [h4]
  linear_combination 2 * hr

/-- Two-step recurrence of the walk from zero.

* `m`: the index for which the horizons are `2 * m` and `2 * m + 2`

The result adds `Nat.choose (2 * m) m / 4 ^ m`; the odd intermediate step adds zero. -/
theorem walk_two_step (m : ℕ) :
    walk (2 * m + 2) 0 = walk (2 * m) 0 +
      (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m := by
  have h₁ := walk_succ_zero (2 * m + 1)
  have h₂ := walk_succ_zero (2 * m)
  rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega] at h₁
  rw [h₁, h₂, centralSum_odd, centralSum_even]
  simp only [zero_div, add_zero]
  rw [show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by rw [pow_mul]; norm_num]

/-- The exact walk value at an even horizon.

* `m`: half the horizon

The result is `walk (2 * m) 0 = walkClosed m`. -/
theorem walk_even (m : ℕ) : walk (2 * m) 0 = walkClosed m := by
  induction m with
  | zero => simp [walk, walkClosed]
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, walk_two_step, ih,
        walkClosed_succ]

/-- The exact walk value at an odd horizon.

* `m`: the index for which the horizon is `2 * m + 1`

The result is `walk (2 * m + 1) 0 = walkClosed (m + 1)`. -/
theorem walk_odd (m : ℕ) : walk (2 * m + 1) 0 = walkClosed (m + 1) := by
  have h := walk_succ_zero (2 * m)
  rw [walk_even, centralSum_even] at h
  rw [show (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m by rw [pow_mul]; norm_num] at h
  rw [walkClosed_succ]
  exact h

/-- The exact walk value using the ceiling of half the horizon.

* `n`: the number of steps

The result is `walk n 0 = walkClosed ((n + 1) / 2)`. -/
theorem walk_exact_closed (n : ℕ) : walk n 0 = walkClosed ((n + 1) / 2) := by
  rcases Nat.even_or_odd n with he | ho
  · rcases he with ⟨m, rfl⟩
    have h₁ : m + m = 2 * m := by omega
    have h₂ : (2 * m + 1) / 2 = m := by omega
    simpa only [h₁, h₂] using walk_even m
  · rcases ho with ⟨m, rfl⟩
    have h₂ : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    rw [h₂]
    exact walk_odd m

/-- **Exact mean absolute distance after `n` fair steps.**

* `n`: the number of steps

With `m = (n + 1) / 2`, the result is
`walk n 0 = 2 * m * Nat.choose (2 * m) m / 4 ^ m`. -/
theorem walk_exact (n : ℕ) :
    walk n 0 = 2 * (((n + 1) / 2 : ℕ) : ℝ) *
      (Nat.choose (2 * ((n + 1) / 2)) ((n + 1) / 2) : ℝ) /
        (4 : ℝ) ^ ((n + 1) / 2) := by
  simpa only [walkClosed] using walk_exact_closed n

/-- The squared lower bound for the closed form.

* `m`: the central-binomial index

The result is `(m : ℝ) ≤ (walkClosed m) ^ 2`, proved by induction. -/
theorem walkClosed_sq_lower (m : ℕ) : (m : ℝ) ≤ (walkClosed m) ^ 2 := by
  induction m with
  | zero => simp [walkClosed]
  | succ m ih =>
      by_cases hm0 : m = 0
      · subst m
        norm_num [walkClosed, Nat.choose]
      · have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
        let c : ℝ := (Nat.choose (2 * m) m : ℝ) / (4 : ℝ) ^ m
        have hrec : walkClosed (m + 1) = walkClosed m + c := by
          simpa only [c] using walkClosed_succ m
        have hca : 2 * (m : ℝ) * c = walkClosed m := by
          dsimp [c, walkClosed]
          ring
        rw [← hca] at ih
        have hmc : 1 ≤ 4 * (m : ℝ) * c ^ 2 := by
          refine le_of_mul_le_mul_left (a := (m : ℝ)) ?_ hm
          nlinarith [ih]
        have hmc' := mul_le_mul_of_nonneg_left hmc hm.le
        rw [hrec, ← hca]
        push_cast
        nlinarith [hmc, hmc', sq_nonneg c]

/-- Nonnegativity of the closed form.

* `m`: the central-binomial index

The result is `0 ≤ walkClosed m`. -/
theorem walkClosed_nonneg (m : ℕ) : 0 ≤ walkClosed m := by
  unfold walkClosed
  positivity

/-- The square-root lower bound for the closed form.

* `m`: the central-binomial index

The result is `Real.sqrt m ≤ walkClosed m`. -/
theorem walkClosed_sqrt (m : ℕ) : Real.sqrt (m : ℝ) ≤ walkClosed m := by
  rw [Real.sqrt_le_iff]
  exact ⟨walkClosed_nonneg m, walkClosed_sq_lower m⟩

/-- **The fair-walk lower bound with the exact constant `1/√2`.**

* `n`: the number of steps

The result is `Real.sqrt (n / 2) ≤ walk n 0`; it also holds at `n = 0`. -/
theorem walk_sqrt_two (n : ℕ) : Real.sqrt ((n : ℝ) / 2) ≤ walk n 0 := by
  rw [walk_exact_closed]
  let m := (n + 1) / 2
  have hnat : n ≤ 2 * m := by
    dsimp [m]
    omega
  have hnr' : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnat
  have hnr : (n : ℝ) / 2 ≤ (m : ℝ) := by linarith
  exact (Real.sqrt_le_sqrt hnr).trans (walkClosed_sqrt m)

/-- **The two-person no-lot lower bound with constant `1/(4√2)`.**

* `G`: the common upper bound for the gains
* `hG`: positivity of `G`
* `w`: the no-lot policy, choosing an action from the record
* `n`: the exact number of choices

The result is a valid play of length `n` and a person whose shortfall is at least
`(1 / (4 * Real.sqrt 2)) * G * Real.sqrt n`. -/
theorem two_person_no_lot_lower_bound_sqrt_two {G : ℝ} (hG : 0 < G)
    (w : List (Offer Bool Bool) → Bool) (n : ℕ) :
    ∃ l : List (Offer Bool Bool), (∀ o ∈ l, o.Within G) ∧ l.length = n ∧
      ∃ j, got w l j ≤ due l j - (1 / (4 * Real.sqrt 2) : ℝ) * G * Real.sqrt n := by
  obtain ⟨l, hl, hlen, j, hj⟩ := owed_play hG w n [] (by simp)
  refine ⟨l, hl, by simpa using hlen, j, ?_⟩
  have howed : owed G w n [] = G / 4 * walk n 0 := by simp [owed, due, got]
  rw [howed] at hj
  have hwalk := mul_le_mul_of_nonneg_left (walk_sqrt_two n)
    (show 0 ≤ G / 4 by positivity)
  have hsqrt : Real.sqrt ((n : ℝ) / 2) = Real.sqrt n / Real.sqrt 2 :=
    Real.sqrt_div (Nat.cast_nonneg n) 2
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have heq : (1 / (4 * Real.sqrt 2) : ℝ) * G * Real.sqrt n =
      (G / 4) * Real.sqrt ((n : ℝ) / 2) := by
    rw [hsqrt]
    field_simp [h2pos.ne']
  rw [heq]
  exact hj.trans (sub_le_sub_left hwalk _)

/-- The new two-person constant is strictly larger than the previous `1/(4√3)`. -/
theorem two_person_sqrt_three_constant_lt_sqrt_two :
    (1 / (4 * Real.sqrt 3) : ℝ) < 1 / (4 * Real.sqrt 2) := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 3)
  rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * Real.sqrt 3)
    (by positivity : (0 : ℝ) < 4 * Real.sqrt 2)]
  nlinarith

end SafeAgents.Ledger.RoughWalkExact
