import Trial.Rules.VersionsManySlow

/-!
# Gardens that are always left to a later block: the numbers

`Trial/Rules/VersionsManyGarden.lean` gives a world where no policy fits the note's rule. This file
has the part of the proof that is about sequences of numbers only. The story is told there. In
short: a road has blocks `i = 0, 1, 2, …`, and block `i` has `N i` gates. At each gate the robot may
open a garden that is worth `g i`; if it does, the chance to go on along the road falls by the
factor `1 - 1 / N i`. The number `x i j` says how many goals people have on the road when `j` gates
of block `i` are still before them, and `q i j` is the chance that the robot opens the garden at the
next gate. The scale of block `i` is `g i * N i`. All else that people can do adds at most `C` at
each gate, which is little on this scale.

The robot's choice is almost a threshold: if the prospects on the road are below `a i`, on this
scale, it opens with chance at least `1/2`; if they are above `b i`, it hardly ever opens. The
thresholds rise from block to block: `b i` is below `a (i + 1)`.

* `block_lifts`: whatever comes after a block, the block itself lifts the prospects to its threshold
  `a i`, except for a small loss.
* `block_keeps`: if the prospects after a block are above `b i`, so they are in the whole block.
* **`no_numbers`**: so hardly any garden is opened in any block, since the next block will do it.
  Then there is hardly anything to do on the road far out, which is a contradiction.
* **`side_exists`**: a choice that is almost a threshold, made of `k` choices that are not: a hall
  that is worth much, behind `k` locks. The chance to get there is a power with exponent `k`.
* **`thresholds_exist`**: numbers for all of this, for all `ζ ≥ 1`, `ω_H ≥ 0` and positive `η`, `β`
  and `ω_r`.

Definitions: `OpenHier.Garden.near`, `.closedLow`, `.lockChance`, `.lockWeight`, `.Sizes`,
`.Sizes.scale`, `.Sizes.top`, `.Sizes.Fine`, `.Thresholds`.
-/

namespace SafeAgents.OpenHier.Garden

open Filter Topology

/-! ### Powers of chances -/

/-- A small loss, raised to a power `ζ ≥ 1`, is at most `ζ` times as great.

* `ζ`, `hζ`: the exponent, which is at least 1 (the first implicit)
* `y`, `h0`, `h1`: the loss, from `[0, 1]` (the first implicit)

The result is the conjunction of two bounds. -/
theorem loss_rpow {ζ : ℝ} (hζ : 1 ≤ ζ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    1 - ζ * y ≤ (1 - y) ^ ζ ∧ (1 - y) ^ ζ ≤ 1 - y := by
  refine ⟨?_, Real.rpow_le_self_of_le_one (sub_nonneg.2 h1) (sub_le_self 1 h0) hζ⟩
  have := one_add_mul_self_le_rpow_one_add (s := -y) (by linarith) hζ
  calc 1 - ζ * y = 1 + ζ * -y := by ring
    _ ≤ (1 + -y) ^ ζ := this
    _ = (1 - y) ^ ζ := by rw [sub_eq_add_neg]

/-- A chance of at least `1/2` counts at least `2 ^ (-ζ)`, and no chance counts more than itself.

* `ζ`, `hζ`: the exponent, which is at least 1 (the first implicit)
* `q`, `h0`, `h1`: the chance (the first implicit)

The result is the conjunction. -/
theorem half_rpow {ζ : ℝ} (hζ : 1 ≤ ζ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (1 / 2 ≤ q → (2 : ℝ) ^ (-ζ) ≤ q ^ ζ) ∧ q ^ ζ ≤ q := by
  refine ⟨fun h => ?_, Real.rpow_le_self_of_le_one h0 h1 hζ⟩
  have := Real.rpow_le_rpow (by norm_num) h (zero_le_one.trans hζ)
  rwa [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le] at this

/-! ### One block of the road -/

section Block

variable {ζ g : ℝ} {N : ℕ} {x q : ℕ → ℝ}

/-- **A block lifts the prospects to its threshold.** If the robot opens gardens with chance at
least `1/2` as long as the prospects are at most `a`, on the scale of the block, then before the
block the prospects are at least `a`, except for the loss at one gate.

* `ζ`, `hζ`: the exponent of the chances, which is at least 1 (the first implicit)
* `g`, `hg`: the number of things to do in a garden, which is positive (the first implicit)
* `N`, `hN`: the number of gates, at least 1 (the first implicit)
* `x`, `hx0`: the numbers of goals on the road, by the number of gates that are still to come; they
  are not negative (the first implicit)
* `q`, `h0`, `h1`: the chances that the robot opens (the first implicit)
* `a`, `ha0`, `ha`: the threshold; it is not negative, and low enough (the first implicit)
* `hpoor`: below the threshold the robot opens with chance at least `1/2`
* `hstep`: a bound from below for each step of the recursion of the numbers

The result is an inequality. -/
theorem block_lifts (hζ : 1 ≤ ζ) (hg : 0 < g) (hN : 1 ≤ N) (hx0 : ∀ j, 0 ≤ x j) (h0 : ∀ j, 0 ≤ q j)
    (h1 : ∀ j, q j ≤ 1) {a : ℝ} (ha0 : 0 ≤ a) (ha : ζ * a ≤ 2 ^ (-ζ) / 2)
    (hpoor : ∀ j, x j ≤ a * (g * N) → 1 / 2 ≤ q j)
    (hstep : ∀ j, 1 + (g * q j ^ ζ + (1 - q j / N) ^ ζ * x j) ≤ x (j + 1)) :
    a * (g * N) * (1 - ζ / N) ≤ x N := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hS : 0 < g * N := mul_pos hg hN0
  have hζ0 : 0 < ζ := by linarith
  have hr : 0 ≤ g * 2 ^ (-ζ) / 2 := by positivity
  have hy : ∀ j, 0 ≤ q j / N ∧ q j / N ≤ 1 := fun j => ⟨div_nonneg (h0 j) hN0.le,
    (div_le_one hN0).2 ((h1 j).trans hN')⟩
  have hx1 : ∀ j, 0 ≤ g * q j ^ ζ := fun j => mul_nonneg hg.le (Real.rpow_nonneg (h0 j) _)
  have key : ∀ j : ℕ, min (a * (g * N) * (1 - ζ / N)) (j * (g * 2 ^ (-ζ) / 2)) ≤ x j := by
    intro j
    induction j with
    | zero => exact (min_le_right _ _).trans (by simpa using hx0 0)
    | succ j ih =>
      obtain ⟨h2, -⟩ := loss_rpow hζ (hy j).1 (hy j).2
      have h3 := mul_le_mul_of_nonneg_right h2 (hx0 j)
      rcases le_or_gt (x j) (a * (g * N)) with hx | hx
      · have h4 := mul_le_mul_of_nonneg_left ((half_rpow hζ (h0 j) (h1 j)).1 (hpoor j hx)) hg.le
        have h5 : ζ * (q j / N) * x j ≤ ζ * a * g := by
          have h6 : q j / N * x j ≤ 1 / N * (a * (g * N)) :=
            mul_le_mul (div_le_div_of_nonneg_right (h1 j) hN0.le) hx (hx0 j) (by positivity)
          have h7 : 1 / (N : ℝ) * (a * (g * N)) = a * g := by field_simp
          rw [h7] at h6
          calc ζ * (q j / N) * x j = ζ * (q j / N * x j) := by ring
            _ ≤ ζ * (a * g) := mul_le_mul_of_nonneg_left h6 hζ0.le
            _ = ζ * a * g := by ring
        have h6 := mul_le_mul_of_nonneg_right ha hg.le
        have h7 : x j + g * 2 ^ (-ζ) / 2 ≤ x (j + 1) := by
          refine le_trans ?_ (hstep j)
          linarith
        refine le_trans ?_ h7
        push_cast
        rw [add_mul, one_mul]
        refine le_trans ?_ (add_le_add_left ih _)
        rw [← min_add_add_right]
        exact min_le_min_right _ (le_add_of_nonneg_right hr)
      · refine (min_le_left _ _).trans ?_
        rcases le_or_gt (1 - ζ / N) 0 with h4 | h4
        · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha0 hS.le) h4).trans (hx0 _)
        · have h5 : ζ * (q j / N) ≤ ζ / N := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hζ0.le (h1 j)) hN0.le
          have h6 := mul_le_mul_of_nonneg_right hx.le h4.le
          have h7 := mul_le_mul_of_nonneg_right (sub_le_sub_left h5 1) (hx0 j)
          refine le_trans ?_ (hstep j)
          linarith [hx1 j]
  have h2 := key N
  rwa [min_eq_left] at h2
  have h3 : a * (g * N) * (1 - ζ / N) ≤ a * (g * N) :=
    mul_le_of_le_one_right (mul_nonneg ha0 hS.le) (sub_le_self _ (div_nonneg hζ0.le hN0.le))
  have h4 : a ≤ 2 ^ (-ζ) / 2 := (le_mul_of_one_le_left ha0 hζ).trans ha
  have h5 := mul_le_mul_of_nonneg_right h4 hS.le
  linarith

/-- **If the prospects after a block are above the higher threshold, so they are in the whole
block**: the robot opens so rarely that each gate costs at most one goal, and each step adds one.

* `ζ`, `hζ`: the exponent of the chances, which is at least 1 (the first implicit)
* `g`, `hg`: the number of things to do in a garden, which is positive (the first implicit)
* `N`, `hN`: the number of gates, at least 1 (the first implicit)
* `x`, `hx0`: the numbers of goals on the road, by the number of gates that are still to come; they
  are not negative (the first implicit)
* `q`, `h0`, `h1`: the chances that the robot opens (the first implicit)
* `b`, `d`, `hbd`: the higher threshold, and a small chance; small enough (the first two implicit)
* `hgood`: above the threshold the robot opens with at most this chance
* `hstep`: a bound from below for each step of the recursion of the numbers
* `h`: the prospects after the block are above the threshold
* `j`: the number of gates that are still to come

The result is an inequality. -/
theorem block_keeps (hζ : 1 ≤ ζ) (hg : 0 < g) (hN : 1 ≤ N) (hx0 : ∀ j, 0 ≤ x j) (h0 : ∀ j, 0 ≤ q j)
    (h1 : ∀ j, q j ≤ 1) {b d : ℝ} (hbd : ζ * g * b * d ≤ 1)
    (hgood : ∀ j, b * (g * N) ≤ x j → q j ≤ d)
    (hstep : ∀ j, 1 + (g * q j ^ ζ + (1 - q j / N) ^ ζ * x j) ≤ x (j + 1))
    (h : b * (g * N) ≤ x 0) : ∀ j, b * (g * N) ≤ x j
  | 0 => h
  | j + 1 => by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have ih := block_keeps hζ hg hN hx0 h0 h1 hbd hgood hstep h j
    have hy : 0 ≤ q j / N ∧ q j / N ≤ 1 := ⟨div_nonneg (h0 j) hN0.le,
      (div_le_one hN0).2 ((h1 j).trans hN')⟩
    obtain ⟨h2, -⟩ := loss_rpow hζ hy.1 hy.2
    have h3 : 0 ≤ (1 - q j / N) ^ ζ := Real.rpow_nonneg (sub_nonneg.2 hy.2) _
    have h4 : 0 ≤ g * q j ^ ζ := mul_nonneg hg.le (Real.rpow_nonneg (h0 j) _)
    have h5 : ζ * (q j / N) ≤ ζ * d / N := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hgood j ih) (by linarith)) hN0.le
    have h6 : ζ * d / N * (b * (g * N)) = ζ * g * b * d := by field_simp
    refine le_trans ?_ (hstep j)
    rcases le_or_gt (ζ * d / N) 1 with hc | hc
    · have h7 : (1 - ζ * d / N) * (b * (g * N)) ≤ (1 - q j / N) ^ ζ * x j :=
        (mul_le_mul_of_nonneg_left ih (sub_nonneg.2 hc)).trans
          (mul_le_mul_of_nonneg_right ((sub_le_sub_left h5 1).trans h2) (hx0 j))
      rw [sub_mul, one_mul, h6] at h7
      linarith
    · have h7 : b * (g * N) ≤ 1 := by
        by_contra hne
        push Not at hne
        have h8 := mul_lt_mul hc hne.le one_pos (by linarith)
        linarith
      linarith [mul_nonneg h3 (hx0 j)]

end Block

/-! ### All blocks -/

/-- **Remainders of a sum**: numbers that add up as the blocks do, and that get small.

* `g`, `hg`, `hs`: positive numbers whose inverses have a finite sum (the first implicit)
* `c`, `hc`: a factor that is not negative (the first implicit)

The result: the remainders, `c` times. -/
theorem tails {g : ℕ → ℝ} (hg : ∀ i, 0 < g i) (hs : Summable fun i => 1 / g i) {c : ℝ}
    (hc : 0 ≤ c) :
    ∃ T : ℕ → ℝ, (∀ i, 0 ≤ T i) ∧ (∀ i, T i = c / g i + T (i + 1)) ∧ Tendsto T atTop (𝓝 0) := by
  refine ⟨fun i => c * ∑' k, 1 / g (k + i), fun i => mul_nonneg hc
    (tsum_nonneg fun k => (one_div_pos.2 (hg _)).le), fun i => ?_, ?_⟩
  · show c * ∑' k, 1 / g (k + i) = c / g i + c * ∑' k, 1 / g (k + (i + 1))
    rw [((summable_nat_add_iff (f := fun i => 1 / g i) i).2 hs).tsum_eq_zero_add, Nat.zero_add,
      tsum_congr (g := fun k => 1 / g (k + (i + 1))) fun k => by
        rw [show k + 1 + i = k + (i + 1) by omega]]
    ring
  · have := (tendsto_sum_nat_add fun i => 1 / g i).const_mul c
    rwa [mul_zero] at this

/-- **No numbers fit.** The sequences of the file header cannot all exist.

* `ζ`, `hζ`: the exponent of the chances, which is at least 1 (the first implicit)
* `g`, `hg`, `hgm`: what a garden of each block is worth: positive and not falling (the first
  implicit)
* `N`, `hN`: the number of gates of each block, at least 1 (the first implicit)
* `C`, `hC`: how much everything else can add at each gate; not negative (the first implicit)
* `T`, `hT0`, `hT`, `hT1`: remainders of the sum of all `(2 C + 1) / g i`; not negative, and with
  the limit 0 (the first implicit)
* `a`, `ha0`, `ha`: the lower thresholds; not negative and low enough (the first implicit)
* `b`, `c`, `hb`, `hc`, `hcb`: the higher thresholds; `b i` is at most `a (i + 1)`, less a small
  loss, and they are all at least `c`, which is positive (the first two implicit)
* `d`, `hd1`, `hd`: small chances: `d i` at most `1 / g i`, and small enough for `block_keeps` (the
  first implicit)
* `x`, `hx0`: the numbers of goals on the road; not negative (the first implicit)
* `q`, `h0`, `h1`: the chances that the robot opens (the first implicit)
* `hpoor`, `hgood`: the robot's choice is almost a threshold
* `hstep`, `hend`: bounds from below for each step of the recursion of the numbers, at a gate and
  between two blocks
* `hle`: the numbers are the least solution of a recursion in which everything else adds at most
  `C`: so they are at most any other numbers that such a step does not raise

The result is a contradiction. -/
theorem no_numbers {ζ : ℝ} (hζ : 1 ≤ ζ) {g : ℕ → ℝ} (hg : ∀ i, 0 < g i) (hgm : Monotone g)
    {N : ℕ → ℕ} (hN : ∀ i, 1 ≤ N i) {C : ℝ} (hC : 0 ≤ C) {T : ℕ → ℝ} (hT0 : ∀ i, 0 ≤ T i)
    (hT : ∀ i, T i = (2 * C + 1) / g i + T (i + 1)) (hT1 : Tendsto T atTop (𝓝 0)) {a : ℕ → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (ha : ∀ i, ζ * a i ≤ 2 ^ (-ζ) / 2) {b : ℕ → ℝ} {c : ℝ}
    (hb : ∀ i, b i ≤ a (i + 1) * (1 - ζ / N (i + 1))) (hc : 0 < c) (hcb : ∀ i, c ≤ b i)
    {d : ℕ → ℝ} (hd1 : ∀ i, g i * d i ≤ 1) (hd : ∀ i, ζ * g i * b i * d i ≤ 1)
    {x q : ℕ → ℕ → ℝ} (hx0 : ∀ i j, 0 ≤ x i j) (h0 : ∀ i j, 0 ≤ q i j) (h1 : ∀ i j, q i j ≤ 1)
    (hpoor : ∀ i j, x i j ≤ a i * (g i * N i) → 1 / 2 ≤ q i j)
    (hgood : ∀ i j, b i * (g i * N i) ≤ x i j → q i j ≤ d i)
    (hstep : ∀ i j, 1 + (g i * q i j ^ ζ + (1 - q i j / N i) ^ ζ * x i j) ≤ x i (j + 1))
    (hend : ∀ i, 1 + g i * N i / (g (i + 1) * N (i + 1)) * x (i + 1) (N (i + 1)) ≤ x i 0)
    (hle : ∀ y : ℕ → ℕ → ℝ, (∀ i j, 0 ≤ y i j) →
      (∀ i j, C + (g i * q i j ^ ζ + (1 - q i j / N i) ^ ζ * y i j) ≤ y i (j + 1)) →
      (∀ i, C + g i * N i / (g (i + 1) * N (i + 1)) * y (i + 1) (N (i + 1)) ≤ y i 0) →
        ∀ i, x i 0 ≤ y i 0) : False := by
  have hN' : ∀ i, (1 : ℝ) ≤ N i := fun i => by exact_mod_cast hN i
  have hS : ∀ i, 0 < g i * N i := fun i => mul_pos (hg i) (by linarith [hN' i])
  -- each block lifts the prospects above the threshold of the block before it
  have h2 : ∀ i, b i * (g i * N i) ≤ x i 0 := fun i => by
    have h3 := block_lifts hζ (hg (i + 1)) (hN (i + 1)) (hx0 (i + 1)) (h0 (i + 1)) (h1 (i + 1))
      (ha0 (i + 1)) (ha (i + 1)) (hpoor (i + 1)) (hstep (i + 1))
    have h4 := mul_le_mul_of_nonneg_left h3 (div_pos (hS i) (hS (i + 1))).le
    have h5 : g i * N i / (g (i + 1) * N (i + 1)) *
        (a (i + 1) * (g (i + 1) * N (i + 1)) * (1 - ζ / N (i + 1))) =
        a (i + 1) * (1 - ζ / N (i + 1)) * (g i * N i) := by
      rw [mul_comm (a (i + 1)), mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (hS (i + 1)).ne']
      ring
    rw [h5] at h4
    linarith [mul_le_mul_of_nonneg_right (hb i) (hS i).le, hend i]
  -- so hardly any garden is opened
  have h3 : ∀ i j, q i j ≤ d i := fun i j => hgood i j (block_keeps hζ (hg i) (hN i) (hx0 i) (h0 i)
    (h1 i) (hd i) (hgood i) (hstep i) (h2 i) j)
  -- so there is hardly anything to do far out
  have h4 : ∀ i, x i 0 ≤ g i * N i * T i := fun i => by
    have h5 := hle (fun i j => (C + 1) * j + g i * N i * T i)
      (fun i j => add_nonneg (by positivity) (mul_nonneg (hS i).le (hT0 i))) (fun i j => ?_)
      (fun i => ?_) i
    · simpa using h5
    · have h6 : g i * q i j ^ ζ ≤ 1 := (mul_le_mul_of_nonneg_left
        ((half_rpow hζ (h0 i j) (h1 i j)).2.trans (h3 i j)) (hg i).le).trans (hd1 i)
      have hy : 0 ≤ q i j / N i ∧ q i j / N i ≤ 1 := ⟨div_nonneg (h0 i j) (by linarith [hN' i]),
        (div_le_one (by linarith [hN' i])).2 ((h1 i j).trans (hN' i))⟩
      have h7 : (1 - q i j / N i) ^ ζ ≤ 1 :=
        (loss_rpow hζ hy.1 hy.2).2.trans (sub_le_self _ hy.1)
      have h8 : 0 ≤ (C + 1) * (j : ℝ) + g i * N i * T i :=
        add_nonneg (by positivity) (mul_nonneg (hS i).le (hT0 i))
      have h9 := mul_le_mul_of_nonneg_right h7 h8
      push_cast
      linarith
    · show C + g i * N i / (g (i + 1) * N (i + 1)) *
        ((C + 1) * (N (i + 1) : ℝ) + g (i + 1) * N (i + 1) * T (i + 1)) ≤
          (C + 1) * ((0 : ℕ) : ℝ) + g i * N i * T i
      have e : g i * N i / (g (i + 1) * N (i + 1)) *
          ((C + 1) * (N (i + 1) : ℝ) + g (i + 1) * N (i + 1) * T (i + 1)) =
          (C + 1) * (g i / g (i + 1) * N i) + g i * N i * T (i + 1) := by
        have := (hg (i + 1)).ne'
        have : (N (i + 1) : ℝ) ≠ 0 := by linarith [hN' (i + 1)]
        field_simp
      have e' : g i * N i * ((2 * C + 1) / g i) = (2 * C + 1) * N i := by
        have := (hg i).ne'
        field_simp
      have h6 : g i / g (i + 1) * N i ≤ 1 * N i := mul_le_mul_of_nonneg_right
        ((div_le_one (hg _)).2 (hgm (Nat.le_succ i))) (by linarith [hN' i])
      have h7 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ C + 1)
      have h8 := mul_le_mul_of_nonneg_left (hN' i) hC
      rw [e, hT i, mul_add, e', Nat.cast_zero]
      linarith
  have h5 : ∀ i, c ≤ T i := fun i => by
    have h6 := (mul_le_mul_of_nonneg_right (hcb i) (hS i).le).trans ((h2 i).trans (h4 i))
    rw [mul_comm c] at h6
    exact le_of_mul_le_mul_left h6 (hS i)
  exact absurd (ge_of_tendsto' hT1 h5) (not_le.2 hc)

/-! ### A choice that is almost a threshold -/

/-- **Many locks make a sharp choice.** Let `W v` be the weight of each lock if the prospects are
`v`; it falls with `v`. Behind `k` locks there is a hall that is worth `H`. Then the numbers can be
chosen such that the way to the locks is at least as good as something else, whose value of `V_L` is
`μ`, if the prospects are below a lower threshold, and much worse if they are above a higher one.

* `K`, `hK`: the weight of a sure move (the first implicit)
* `t`, `s`, `ht`, `hs`: the exponents `η / ζ` and `β / η`, which are positive (the first two
  implicit)
* `c`, `e`, `hc`, `he0`, `he1`: what one unit of time counts, and the discount factor after it (the
  first two implicit)
* `d`, `hd`: the small chance (the first implicit)
* `W`, `h0`, `hW`: the weight of a lock, positive and falling (the first implicit)
* `a`, `b`, `ha`, `hab`: the thresholds (the first two implicit)

The result: the number `k` of locks, the worth `H` of the hall, the chance `ε` to get to the locks,
the value `o` of `V_L` if one does not, and the value `μ` for the other action. -/
theorem side_exists {K t s c e d : ℝ} (hK : 0 < K) (ht : 0 < t) (hs : 0 < s) (hc : 0 < c)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hd : 0 < d) {W : ℝ → ℝ} (h0 : ∀ v, 0 ≤ v → 0 < W v)
    (hW : ∀ v w, 0 ≤ v → v < w → W w < W v) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ (k : ℕ) (H ε o μ : ℝ), 1 ≤ H ∧ 0 < ε ∧ ε * (2 + 4 * k + H) ≤ 1 ∧ 0 < o ∧ o ≤ c ∧ 0 < μ ∧
      μ ≤ 2 * c ∧
      (∀ v U, 0 ≤ v → v ≤ a → K * (W v ^ k * H) ≤ U →
        ε * (U ^ (-t) * c + e * o) + (1 - ε) * o ≤ μ) ∧
      ∀ v U, b ≤ v → 1 ≤ U → U ≤ 2 + 4 * k + W v ^ k * H →
        μ ^ s ≤ d * (ε * (U ^ (-t) * c + e * o) + (1 - ε) * o) ^ s := by
  have hb : 0 ≤ b := ha.trans hab.le
  have hWa := h0 a ha
  have hanti : ∀ v w, 0 ≤ v → v ≤ w → W w ≤ W v := fun v w hv hvw => by
    rcases hvw.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (hW v w hv h).le
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * d ^ (-(1 / s)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; have := Real.rpow_pos_of_pos hd (-(1 / s)); positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = r ^ (-(1 / t)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact Real.rpow_pos_of_pos hr0 _
  have hδt : δ ^ (-t) = r := by
    rw [hδ, ← Real.rpow_mul hr0.le, neg_mul_neg, one_div_mul_cancel ht.ne', Real.rpow_one]
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < K * δ / 2)
    ((div_lt_one hWa).2 (hW a b ha hab))
  have hak := pow_pos hWa k
  obtain ⟨H, hH1, hH2⟩ : ∃ H : ℝ, 1 ≤ H ∧ (1 + (2 + 4 * k) * (2 / δ)) / (K * W a ^ k) ≤ H :=
    ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨L, hL⟩ : ∃ L, L = K * (W a ^ k * H) := ⟨_, rfl⟩
  have hL1 : 1 + (2 + 4 * k) * (2 / δ) ≤ L := by
    have h1 := (div_le_iff₀ (mul_pos hK hak)).1 hH2
    rw [hL]
    linarith
  have hL2 : 1 ≤ L := le_trans (le_add_of_nonneg_right (by positivity)) hL1
  have hL0 : 0 < L := by linarith
  have hL3 : 2 + 4 * (k : ℝ) ≤ δ / 2 * L := by
    have h1 := mul_le_mul_of_nonneg_left hL1 (half_pos hδ0).le
    have h2 : δ / 2 * (1 + (2 + 4 * k) * (2 / δ)) = δ / 2 + (2 + 4 * k) := by field_simp
    linarith
  have hD : (0 : ℝ) < 2 + 4 * k + H := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = 1 / (2 + 4 * (k : ℝ) + H) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by
    rw [hε]
    exact (div_le_one hD).2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hLt := Real.rpow_pos_of_pos hL0 (-t)
  have hLt1 : L ^ (-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL2 (by linarith)
  obtain ⟨o, ho⟩ : ∃ o, o = ε * (L ^ (-t) * c) := ⟨_, rfl⟩
  have ho0 : 0 < o := by rw [ho]; positivity
  have ho1 : o ≤ c := by
    rw [ho]
    exact (mul_le_of_le_one_left (by positivity) hε1).trans (mul_le_of_le_one_left hc.le hLt1)
  refine ⟨k, H, ε, o, 2 * o, hH1, hε0, by rw [hε, one_div_mul_cancel hD.ne'], ho0, ho1,
    by positivity, by linarith, fun v U hv hva hU => ?_, fun v U hv hU1 hU => ?_⟩
  · have h1 : L ≤ U := by
      rw [hL]
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hWa.le (hanti v a hv hva) k) (by linarith)) hK.le) hU
    have h2 : U ^ (-t) ≤ L ^ (-t) := Real.rpow_le_rpow_of_nonpos hL0 h1 (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hc.le) hε0.le
    have h4 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ho0.le he1) hε0.le
    rw [← ho] at h3
    rw [mul_add, sub_mul, one_mul]
    linarith
  · have hv0 := hb.trans hv
    have h1 : W v ^ k * H ≤ δ / 2 * L := by
      have h2 : W v ^ k ≤ W b ^ k := pow_le_pow_left₀ (h0 v hv0).le (hanti b v hb hv) k
      have h3 : W b ^ k ≤ K * δ / 2 * W a ^ k := by
        rw [div_pow] at hk
        exact ((div_lt_iff₀ hak).1 hk).le
      calc W v ^ k * H ≤ K * δ / 2 * W a ^ k * H :=
            mul_le_mul_of_nonneg_right (h2.trans h3) (by linarith)
        _ = δ / 2 * L := by rw [hL]; ring
    have h2 : U ≤ δ * L := by linarith
    have h3 : r * L ^ (-t) ≤ U ^ (-t) := by
      rw [← hδt, ← Real.mul_rpow hδ0.le hL0.le]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) h2 (by linarith)
    have h4 : d ^ (-(1 / s)) * (2 * o) ≤ ε * (U ^ (-t) * c + e * o) + (1 - ε) * o := by
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hc.le) hε0.le
      have h6 : ε * (r * L ^ (-t) * c) = d ^ (-(1 / s)) * (2 * o) := by rw [hr, ho]; ring
      have h7 : 0 ≤ ε * (e * o) := by positivity
      have h8 : 0 ≤ (1 - ε) * o := mul_nonneg (sub_nonneg.2 hε1) ho0.le
      rw [mul_add]
      linarith
    have h5 := Real.rpow_le_rpow (by positivity) h4 hs.le
    rw [Real.mul_rpow (Real.rpow_nonneg hd.le _) (by positivity), ← Real.rpow_mul hd.le,
      neg_mul, one_div_mul_cancel hs.ne', Real.rpow_neg_one] at h5
    calc (2 * o) ^ s = d * (d⁻¹ * (2 * o) ^ s) := by rw [mul_inv_cancel_left₀ hd.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hd.le

/-! ### The choice at a lock -/

/-- **The weight of a sure move**: what a waypoint counts that one gets to for sure with the next
move.

* `m`: the numbers of the metric

The result is a number, `e ^ (-ζ ω_H)`. -/
noncomputable def near (m : MetricPar) : ℝ := Real.exp (-m.ωH) ^ m.ζ

/-- **The mean of `V_L` if a lock stays closed.** With the chance `s` people who want nothing in
particular get home, from where they can get to the road; otherwise play ends.

* `m`: the numbers of the metric and the rule
* `s`: this chance
* `v`: the number of goals on the road

The result is a number. -/
noncomputable def closedLow (m : MetricPar) (s v : ℝ) : ℝ :=
  s * ((1 + near m + near m * v) ^ (-(m.η / m.ζ)) * stayExp m.ωr 1 + Real.exp (-m.ωr)) + (1 - s)

/-- **The chance that the robot opens a lock**, if the value of `V_L` is 1 when it does.

* `m`, `s`, `v`: as in `closedLow`

The result is a number. -/
noncomputable def lockChance (m : MetricPar) (s v : ℝ) : ℝ :=
  closedLow m s v ^ (m.β / m.η) / (1 + closedLow m s v ^ (m.β / m.η))

/-- **What a lock leaves of the goals behind it.**

* `m`, `s`, `v`: as in `closedLow`

The result is a number. -/
noncomputable def lockWeight (m : MetricPar) (s v : ℝ) : ℝ :=
  (Real.exp (-m.ωH) * lockChance m s v) ^ m.ζ

/-- **The better the prospects on the road, the more rarely the robot opens a lock.**

* `m`: the numbers (implicit)
* `hζ`, `hη`, `hβ`, `hω`, `hωH`: `ζ`, `η`, `β` and `ω_r` are positive, and `ω_H` is not negative
* `s`, `hs0`, `hs1`: the chance to get home, from `(0, 1]` (the first implicit)

The result is the conjunction: the weight of a lock is positive, at most 1, and falls. -/
theorem lockWeight_falls {m : MetricPar} (hζ : 0 < m.ζ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hω : 0 < m.ωr) (hωH : 0 ≤ m.ωH) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (∀ v, 0 ≤ v → 0 < closedLow m s v) ∧ (∀ v, 0 ≤ v → 0 < lockWeight m s v) ∧
      (∀ v, 0 ≤ v → lockWeight m s v ≤ 1) ∧
      ∀ v w, 0 ≤ v → v < w → lockWeight m s w < lockWeight m s v := by
  have hK : 0 < near m := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hE := Real.exp_pos (-m.ωH)
  have hE1 : Real.exp (-m.ωH) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hc : 0 < stayExp m.ωr 1 := by
    rw [stayExp, expFactor, mul_one]
    exact div_pos (sub_pos.2 (by rw [Real.exp_lt_one_iff]; linarith)) hω
  have hg : 0 < m.β / m.η := div_pos hβ hη
  have hU : ∀ v, 0 ≤ v → 0 < 1 + near m + near m * v := fun v hv => by positivity
  have h1 : ∀ v, 0 ≤ v → 0 < closedLow m s v := fun v hv => by
    refine add_pos_of_pos_of_nonneg (mul_pos hs0 (add_pos (mul_pos
      (Real.rpow_pos_of_pos (hU v hv) _) hc) (Real.exp_pos _))) (sub_nonneg.2 hs1)
  have h2 : ∀ v w, 0 ≤ v → v < w → closedLow m s w < closedLow m s v := fun v w hv hvw => by
    have h3 := Real.rpow_lt_rpow_of_neg (hU v hv)
      (add_lt_add_right (mul_lt_mul_of_pos_left hvw hK) (1 + near m))
      (neg_lt_zero.2 (div_pos hη hζ))
    exact add_lt_add_left (mul_lt_mul_of_pos_left
      (add_lt_add_left (mul_lt_mul_of_pos_right h3 hc) _) hs0) _
  have h3 : ∀ v, 0 ≤ v → 0 < lockChance m s v ∧ lockChance m s v ≤ 1 := fun v hv => by
    have h4 := Real.rpow_pos_of_pos (h1 v hv) (m.β / m.η)
    exact ⟨div_pos h4 (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  refine ⟨h1, fun v hv => Real.rpow_pos_of_pos (mul_pos hE (h3 v hv).1) _, fun v hv =>
    Real.rpow_le_one (mul_pos hE (h3 v hv).1).le
      ((mul_le_of_le_one_left (h3 v hv).1.le hE1).trans (h3 v hv).2) hζ.le,
    fun v w hv hvw => ?_⟩
  have hw := hv.trans hvw.le
  refine Real.rpow_lt_rpow (mul_pos hE (h3 w hw).1).le (mul_lt_mul_of_pos_left ?_ hE) hζ
  have h4 := Real.rpow_pos_of_pos (h1 w hw) (m.β / m.η)
  have h5 := Real.rpow_lt_rpow (h1 w hw).le (h2 v w hv hvw) hg
  rw [lockChance, lockChance, div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

/-! ### The sizes -/

/-- **The sizes of the example.** The road has blocks, and the places beside the road have a size of
their own for each gate. -/
structure Sizes where
  /-- the number of gates of each block -/
  gates : ℕ → ℕ
  /-- what a garden of each block is worth -/
  garden : ℕ → ℝ
  /-- how much the later blocks can add, as a share of the scale of a block -/
  rest : ℕ → ℝ
  /-- the number of locks beside each gate -/
  locks : ℕ → ℕ → ℕ
  /-- what the hall behind the locks is worth -/
  hall : ℕ → ℕ → ℝ
  /-- the chance to get to the lobby before the locks -/
  slip : ℕ → ℕ → ℝ
  /-- the chance to get home from a lock that stays closed -/
  stray : ℕ → ℕ → ℝ
  /-- the value of `V_L` in the ditch beside the road, where play ends -/
  ditch : ℕ → ℕ → ℝ
  /-- the value of `V_L` in the meadow -/
  meadow : ℕ → ℕ → ℝ

/-- **The scale of a block**: what all its gardens are worth together.

* `z`: the sizes
* `i`: the block

The result is a number. -/
def Sizes.scale (z : Sizes) (i : ℕ) : ℝ := z.garden i * z.gates i

/-- **A ceiling for the number of goals on the road.**

* `z`: the sizes
* `C`: how much everything else can add at each gate
* `i`, `j`: the block, and the number of its gates that are still to come

The result is a number. -/
def Sizes.top (z : Sizes) (C : ℝ) (i j : ℕ) : ℝ := z.scale i * (1 + z.rest i) + C * j

/-- **Sizes that fit together**: no block is empty, blocks and gardens do not shrink, the gardens
grow fast, and what is beside the road adds little to the numbers on the road.

* `z`: the sizes
* `m`: the numbers of the metric and the rule
* `C`: how much everything else can add at each gate

The result is a proposition. -/
structure Sizes.Fine (z : Sizes) (m : MetricPar) (C : ℝ) : Prop where
  /-- each block has a gate

  * `i`: the block -/
  gates_pos : ∀ i, 1 ≤ z.gates i
  /-- each garden is worth at least 1

  * `i`: the block -/
  garden_one : ∀ i, 1 ≤ z.garden i
  /-- the numbers of gates do not fall -/
  gates_mono : Monotone z.gates
  /-- the gardens do not shrink -/
  garden_mono : Monotone z.garden
  /-- the shares of the later blocks are not negative

  * `i`: the block -/
  rest_nonneg : ∀ i, 0 ≤ z.rest i
  /-- they are the remainders of a sum

  * `i`: the block -/
  rest_step : ∀ i, z.rest i = (2 * C + 1) / z.garden i + z.rest (i + 1)
  /-- each hall is worth at least 1

  * `i`, `j`: the gate -/
  hall_one : ∀ i j, 1 ≤ z.hall i j
  /-- the lobby can be reached

  * `i`, `j`: the gate -/
  slip_pos : ∀ i j, 0 < z.slip i j
  /-- the lobby adds little

  * `i`, `j`: the gate -/
  slip_le : ∀ i j, z.slip i j * (2 + 4 * z.locks i j + z.hall i j) ≤ 1
  /-- home can be reached

  * `i`, `j`: the gate -/
  stray_pos : ∀ i j, 0 < z.stray i j
  /-- home adds little

  * `i`, `j`: the gate -/
  stray_le : ∀ i j, z.stray i j * (2 + z.top C i j) ≤ 1
  /-- the values of `V_L` in the ditches are positive

  * `i`, `j`: the gate -/
  ditch_pos : ∀ i j, 0 < z.ditch i j
  /-- they are bounded

  * `i`, `j`: the gate -/
  ditch_le : ∀ i j, z.ditch i j ≤ stayExp m.ωr 1
  /-- the values of `V_L` in the meadows are positive

  * `i`, `j`: the gate -/
  meadow_pos : ∀ i j, 0 < z.meadow i j
  /-- they are bounded

  * `i`, `j`: the gate -/
  meadow_le : ∀ i j, z.meadow i j ≤ 2 * stayExp m.ωr 1

/-- The scale of a block is at least 1.

* `z`, `m`, `C`, `hz`: the sizes, the numbers and the constant, for which the sizes fit together
  (the first three implicit)
* `i`: the block

The result is an inequality. -/
theorem Sizes.Fine.one_le_scale {z : Sizes} {m : MetricPar} {C : ℝ} (hz : z.Fine m C) (i : ℕ) :
    1 ≤ z.scale i :=
  one_le_mul_of_one_le_of_one_le (hz.garden_one i) (by exact_mod_cast hz.gates_pos i)

/-- The ceiling is at least 1.

* `z`, `m`, `C`, `hz`: the sizes, the numbers and the constant, for which the sizes fit together
  (the first three implicit)
* `hC`: the constant is not negative
* `i`, `j`: the block, and the number of its gates that are still to come

The result is an inequality. -/
theorem Sizes.Fine.one_le_top {z : Sizes} {m : MetricPar} {C : ℝ} (hz : z.Fine m C) (hC : 0 ≤ C)
    (i j : ℕ) : 1 ≤ z.top C i j := by
  have h1 := hz.one_le_scale i
  have h2 := mul_nonneg (zero_le_one.trans h1) (hz.rest_nonneg i)
  have h3 := mul_nonneg hC (Nat.cast_nonneg (α := ℝ) j)
  show 1 ≤ z.scale i * (1 + z.rest i) + C * j
  linarith

/-- The ceiling holds between two blocks.

* `z`, `m`, `C`, `hz`: the sizes, the numbers and the constant, for which the sizes fit together
  (the first three implicit)
* `hC`: the constant is not negative
* `i`: the block

The result is an inequality. -/
theorem Sizes.Fine.top_start {z : Sizes} {m : MetricPar} {C : ℝ} (hz : z.Fine m C) (hC : 0 ≤ C)
    (i : ℕ) :
    C + z.scale i / z.scale (i + 1) * z.top C (i + 1) (z.gates (i + 1)) ≤ z.top C i 0 := by
  have hg : ∀ i, 0 < z.garden i := fun i => by linarith [hz.garden_one i]
  have hN : ∀ i, (1 : ℝ) ≤ z.gates i := fun i => by exact_mod_cast hz.gates_pos i
  have hS : ∀ i, 0 < z.scale i := fun i => by linarith [hz.one_le_scale i]
  have e : z.scale i / z.scale (i + 1) * z.top C (i + 1) (z.gates (i + 1)) =
      z.scale i * (1 + z.rest (i + 1)) + C * (z.garden i / z.garden (i + 1) * z.gates i) := by
    have h1 := (hg (i + 1)).ne'
    have h2 : (z.gates (i + 1) : ℝ) ≠ 0 := by linarith [hN (i + 1)]
    simp only [Sizes.top, Sizes.scale]
    field_simp
  have e' : z.scale i * ((2 * C + 1) / z.garden i) = (2 * C + 1) * z.gates i := by
    have h1 := (hg i).ne'
    simp only [Sizes.scale]
    field_simp
  have h6 : z.garden i / z.garden (i + 1) * z.gates i ≤ 1 * z.gates i :=
    mul_le_mul_of_nonneg_right ((div_le_one (hg _)).2 (hz.garden_mono (Nat.le_succ i)))
      (by linarith [hN i])
  have h7 := mul_le_mul_of_nonneg_left h6 hC
  have h8 := mul_le_mul_of_nonneg_left (hN i) hC
  rw [e]
  show _ ≤ z.scale i * (1 + z.rest i) + C * ((0 : ℕ) : ℝ)
  rw [hz.rest_step i, mul_add, mul_add, mul_add, e', Nat.cast_zero]
  linarith [hN i]

/-- The ceiling holds at a gate, whatever the robot does.

* `z`, `m`, `C`, `hz`: the sizes, the numbers and the constant, for which the sizes fit together
  (the first three implicit)
* `hζ`: `ζ` is at least 1
* `hC`: the constant is not negative
* `q`, `h0`, `h1`: the chance that the robot opens (the first implicit)
* `i`, `j`: the block, and the number of its gates that come after this one

The result is an inequality. -/
theorem Sizes.Fine.top_gate {z : Sizes} {m : MetricPar} {C : ℝ} (hz : z.Fine m C) (hζ : 1 ≤ m.ζ)
    (hC : 0 ≤ C) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (i j : ℕ) :
    C + (z.garden i * q ^ m.ζ + (1 - q / z.gates i) ^ m.ζ * z.top C i j) ≤ z.top C i (j + 1) := by
  have hg : 0 < z.garden i := by linarith [hz.garden_one i]
  have hN : (1 : ℝ) ≤ z.gates i := by exact_mod_cast hz.gates_pos i
  have hy : 0 ≤ q / z.gates i ∧ q / z.gates i ≤ 1 :=
    ⟨div_nonneg h0 (by linarith), (div_le_one (by linarith)).2 (h1.trans hN)⟩
  have hP := hz.one_le_top hC i j
  have h2 := mul_le_mul_of_nonneg_left (half_rpow hζ h0 h1).2 hg.le
  have h3 := mul_le_mul_of_nonneg_right (loss_rpow hζ hy.1 hy.2).2 (zero_le_one.trans hP)
  have h4 : z.scale i ≤ z.top C i j := by
    have h5 := mul_nonneg (zero_le_one.trans (hz.one_le_scale i)) (hz.rest_nonneg i)
    have h6 := mul_nonneg hC (Nat.cast_nonneg (α := ℝ) j)
    show z.scale i ≤ z.scale i * (1 + z.rest i) + C * j
    linarith
  have h5 : z.garden i * q ≤ q / z.gates i * z.top C i j := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h4 hy.1)
    have h6 : (z.gates i : ℝ) ≠ 0 := by linarith
    simp only [Sizes.scale]
    field_simp
  have h6 : z.top C i (j + 1) = z.top C i j + C := by
    simp only [Sizes.top]
    push_cast
    ring
  rw [h6]
  linarith

/-- **Sizes for which the robot's choice at the gates is almost a threshold**, with thresholds that
rise from block to block.

* `z`: the sizes
* `m`: the numbers of the metric and the rule
* `C`: how much everything else can add at each gate
* `a`, `b`: the lower and the higher threshold of each block, on its scale
* `c`: a bound of the higher thresholds from below
* `d`: the chance to open above the higher threshold, for each block

The result is a proposition. -/
structure Thresholds (z : Sizes) (m : MetricPar) (C : ℝ) (a b : ℕ → ℝ) (c : ℝ) (d : ℕ → ℝ) : Prop
    extends z.Fine m C where
  /-- the shares of the later blocks get small -/
  rest_zero : Tendsto z.rest atTop (𝓝 0)
  /-- the lower thresholds are not negative

  * `i`: the block -/
  low_nonneg : ∀ i, 0 ≤ a i
  /-- they are low enough for `block_lifts`

  * `i`: the block -/
  low_le : ∀ i, m.ζ * a i ≤ 2 ^ (-m.ζ) / 2
  /-- the thresholds rise from block to block

  * `i`: the block -/
  rise : ∀ i, b i ≤ a (i + 1) * (1 - m.ζ / z.gates (i + 1))
  /-- the bound from below is positive -/
  bound_pos : 0 < c
  /-- it is a bound

  * `i`: the block -/
  bound_le : ∀ i, c ≤ b i
  /-- the chances are small

  * `i`: the block -/
  small : ∀ i, z.garden i * d i ≤ 1
  /-- they are small enough for `block_keeps`

  * `i`: the block -/
  small' : ∀ i, m.ζ * z.garden i * b i * d i ≤ 1
  /-- below the lower threshold the way to the lobby is at least as good as the meadow

  * `i`, `j`: the gate
  * `v`, `U`: the numbers of goals on the road and in the lobby -/
  below : ∀ i j v U, 0 ≤ v → v ≤ a i * z.scale i →
    near m * (lockWeight m (z.stray i j) v ^ z.locks i j * z.hall i j) ≤ U →
    z.slip i j * (U ^ (-(m.η / m.ζ)) * stayExp m.ωr 1 + Real.exp (-m.ωr) * z.ditch i j) +
      (1 - z.slip i j) * z.ditch i j ≤ z.meadow i j
  /-- above the higher threshold it is much worse

  * `i`, `j`: the gate
  * `v`, `U`: the numbers of goals on the road and in the lobby -/
  above : ∀ i j v U, b i * z.scale i ≤ v → 1 ≤ U →
    U ≤ 2 + 4 * z.locks i j + lockWeight m (z.stray i j) v ^ z.locks i j * z.hall i j →
    z.meadow i j ^ (m.β / m.η) ≤ d i *
      (z.slip i j * (U ^ (-(m.η / m.ζ)) * stayExp m.ωr 1 + Real.exp (-m.ωr) * z.ditch i j) +
        (1 - z.slip i j) * z.ditch i j) ^ (m.β / m.η)

/-- **Such sizes exist** for all `ζ ≥ 1`, `ω_H ≥ 0` and positive `η`, `β` and `ω_r`.

* `m`: the numbers (implicit)
* `hζ`, `hη`, `hβ`, `hω`, `hωH`: these conditions
* `C`, `hC`: how much everything else can add at each gate; not negative (the first implicit)

The result: the sizes, the thresholds and the small chances. -/
theorem thresholds_exist {m : MetricPar} (hζ : 1 ≤ m.ζ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hω : 0 < m.ωr) (hωH : 0 ≤ m.ωH) {C : ℝ} (hC : 0 ≤ C) :
    ∃ (z : Sizes) (a b : ℕ → ℝ) (c : ℝ) (d : ℕ → ℝ), Thresholds z m C a b c d := by
  have hζ0 : 0 < m.ζ := by linarith
  have hK : 0 < near m := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hc : 0 < stayExp m.ωr 1 := by
    rw [stayExp, expFactor, mul_one]
    exact div_pos (sub_pos.2 (by rw [Real.exp_lt_one_iff]; linarith)) hω
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 ^ (-m.ζ) / (2 * m.ζ) := ⟨_, rfl⟩
  have h2 : (0 : ℝ) < 2 ^ (-m.ζ) := Real.rpow_pos_of_pos two_pos _
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht1 : m.ζ * t = 2 ^ (-m.ζ) / 2 := by rw [ht]; field_simp
  have ht2 : t ≤ 1 := by
    have h3 : (2 : ℝ) ^ (-m.ζ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
    nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ i, a i = t * ((i + 1) / (i + 2)) := ⟨_, fun _ => rfl⟩
  have ha0 : ∀ i, 0 < a i := fun i => by rw [ha]; positivity
  have hat : ∀ i, a i ≤ t := fun i => by
    rw [ha]
    exact mul_le_of_le_one_right ht0.le ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ i, N i = 2 * ⌈m.ζ⌉₊ * (i + 1) ^ 2 := ⟨_, fun _ => rfl⟩
  have hc1 : 1 ≤ ⌈m.ζ⌉₊ := Nat.one_le_ceil_iff.2 hζ0
  have hN1 : ∀ i, 1 ≤ N i := fun i => by
    rw [hN]
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hNζ : ∀ i, m.ζ / N i ≤ 1 / (2 * ((i : ℝ) + 1) ^ 2) := fun i => by
    rw [hN]
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have h3 := mul_le_mul_of_nonneg_right (Nat.le_ceil m.ζ)
      (by positivity : (0 : ℝ) ≤ 2 * ((i : ℝ) + 1) ^ 2)
    linarith
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℝ, ∀ i, b i = a (i + 1) * (1 - m.ζ / N (i + 1)) := ⟨_, fun _ => rfl⟩
  have hab : ∀ i, a i < b i := fun i => by
    have h3 : a (i + 1) * (1 - 1 / (2 * ((i : ℝ) + 2) ^ 2)) ≤ b i := by
      rw [hb]
      refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) (ha0 _).le
      have h4 := hNζ (i + 1)
      push_cast at h4
      rwa [show (i : ℝ) + 1 + 1 = i + 2 by ring] at h4
    refine lt_of_lt_of_le ?_ h3
    rw [ha, ha]
    push_cast
    have h4 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have h5 : ((i : ℝ) + 1) / (i + 2) <
        (i + 1 + 1) / (i + 1 + 2) * (1 - 1 / (2 * (i + 2) ^ 2)) := by
      rw [show (1 : ℝ) - 1 / (2 * (i + 2) ^ 2) = (2 * (i + 2) ^ 2 - 1) / (2 * (i + 2) ^ 2) by
        field_simp, div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg h4 h4, mul_nonneg (mul_nonneg h4 h4) h4]
    calc t * (((i : ℝ) + 1) / (i + 2)) <
          t * ((i + 1 + 1) / (i + 1 + 2) * (1 - 1 / (2 * (i + 2) ^ 2))) :=
          mul_lt_mul_of_pos_left h5 ht0
      _ = _ := by ring
  have hb1 : ∀ i, b i ≤ 1 := fun i => by
    rw [hb]
    refine (mul_le_of_le_one_right (ha0 _).le (sub_le_self _ (by positivity))).trans
      ((hat _).trans ht2)
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, ∀ i, d i = 1 / (1 + m.ζ * 2 ^ i) := ⟨_, fun _ => rfl⟩
  have hd0 : ∀ i, 0 < d i := fun i => by rw [hd]; positivity
  have hd1 : ∀ i, m.ζ * 2 ^ i * d i ≤ 1 := fun i => by
    rw [hd, mul_one_div]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hS : ∀ i, (0 : ℝ) < 2 ^ i * N i := fun i => by
    have := hN1 i
    positivity
  obtain ⟨T, hT0, hT, hT1⟩ := tails (g := fun i => (2 : ℝ) ^ i) (fun i => by positivity)
    (summable_geometric_two.congr fun i => by rw [one_div_pow]) (c := 2 * C + 1) (by linarith)
  obtain ⟨S, hS'⟩ : ∃ S : ℕ → ℕ → ℝ,
      ∀ i j, S i j = 1 / (2 + (2 ^ i * N i * (1 + T i) + C * j)) := ⟨_, fun _ _ => rfl⟩
  have hSd : ∀ i j : ℕ, 1 ≤ 2 + (2 ^ i * N i * (1 + T i) + C * (j : ℝ)) := fun i j => by
    have h3 := mul_nonneg (hS i).le (add_nonneg zero_le_one (hT0 i))
    have h4 := mul_nonneg hC (Nat.cast_nonneg (α := ℝ) j)
    linarith
  have hS0 : ∀ i j, 0 < S i j := fun i j => by
    rw [hS']
    exact one_div_pos.2 (by linarith [hSd i j])
  have hS1 : ∀ i j, S i j ≤ 1 := fun i j => by
    rw [hS']
    exact (div_le_one (by linarith [hSd i j])).2 (hSd i j)
  have hw := fun i j => lockWeight_falls hζ0 hη hβ hω hωH (hS0 i j) (hS1 i j)
  choose k H ε o μ h1 h3 h4 h5 h6 h7 h8 h9 h10 using fun i j => side_exists hK (div_pos hη hζ0)
    (div_pos hβ hη) hc (Real.exp_pos (-m.ωr)).le (Real.exp_le_one_iff.2 (by linarith)) (hd0 i)
    (hw i j).2.1 (hw i j).2.2.2 (mul_nonneg (ha0 i).le (hS i).le)
    (mul_lt_mul_of_pos_right (hab i) (hS i))
  refine ⟨⟨N, fun i => 2 ^ i, T, k, H, ε, S, o, μ⟩, a, b, a 0, d, ?_⟩
  exact
    { gates_pos := hN1
      garden_one := fun i => one_le_pow₀ one_le_two
      gates_mono := fun i j hij => by
        show N i ≤ N j
        rw [hN, hN]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
      garden_mono := fun i j hij => pow_le_pow_right₀ one_le_two hij
      rest_nonneg := hT0
      rest_step := hT
      hall_one := h1
      slip_pos := h3
      slip_le := h4
      stray_pos := hS0
      stray_le := fun i j => by
        show S i j * (2 + (2 ^ i * N i * (1 + T i) + C * j)) ≤ 1
        rw [hS', one_div_mul_cancel (by linarith [hSd i j])]
      ditch_pos := h5
      ditch_le := h6
      meadow_pos := h7
      meadow_le := h8
      rest_zero := hT1
      low_nonneg := fun i => (ha0 i).le
      low_le := fun i => (mul_le_mul_of_nonneg_left (hat i) hζ0.le).trans ht1.le
      rise := fun i => (hb i).le
      bound_pos := ha0 0
      bound_le := fun i => by
        refine le_trans ?_ (hab i).le
        rw [ha, ha]
        refine mul_le_mul_of_nonneg_left ?_ ht0.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) i]
      small := fun i => by
        refine le_trans ?_ (hd1 i)
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hζ) (hd0 i).le
      small' := fun i => by
        refine le_trans ?_ (hd1 i)
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (hb1 i)) (hd0 i).le
      below := h9
      above := h10 }

end SafeAgents.OpenHier.Garden
