import Trial.GoalFree.MeanLots
import Trial.GoalFree.RegCopies

/-!
# The mean of order β: a bound from one comparison measure (trial, for review)

First half of the upper bound in the proof that the common axioms, together with the mean of order
`β` after a seen lot (`AxiomSeenLotMean β`), hold for no metric but `betweenPower β ζ r`
(`MeanUnique.lean`). Let `θ = (1 + b) β / (1 − β)`, let `u_y` be the number of options of each
outcome as a sure outcome, and let `g` be a measure on the outcomes with
`∑_y W_i(y) (W_i(y) / g_y)^θ ≤ 1` for the laws `W_i` of all plans. Then
`2^X ≤ ∑_y g_y^(1+b) u_y`, if the right side is at least 1 (`SureForm.le_of_ratioMean`).

1. **One situation.** The outcome `y` has the level `k` under a plan if `W_i(y)` lies between
   `2^(k−1) g_y` and `2^k g_y`. The level `k` has a chance of at most `2^(θ (1−k))`, and given the
   level the plan stays below a multiple of `g`. With `mean_levels` and `SureForm.mean_below` this
   gives the bound up to a constant and a power of the number of levels (`SureForm.exists_poly`).
2. **Copies.** For `n` copies in a row both sides are `n`-th powers, and the number of levels grows
   only in proportion to `n`. So the factors disappear.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {X : Situation → ℝ} {β b ρ : ℝ}

/-- the number of options of a sure outcome that has a share of a volume.

* `ha`, `hm`: `0 < a`; `0 < m`
* `b`, `ρ`: the two numbers of the metric (implicit)
* `a`: the volume (implicit), with `ha`: positive
* `m`: the number by which it is divided (implicit), with `hm`: positive
* `δ`: the delay

The result is the equation. -/
theorem sureCount_over {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (δ : ℝ) :
    sureCount b ρ (a / m) δ = m ^ b * sureCount b ρ a δ := by
  have p := Real.rpow_pos_of_pos hm b
  rw [sureCount, sureCount, Real.div_rpow ha.le hm.le, Real.rpow_neg hm.le]
  field_simp

/-- the sure outcome of volume 1 at once is one option.

* `b`, `ρ`: the two numbers of the metric (implicit)

The result is the equation. -/
theorem sureCount_one : sureCount b ρ 1 0 = 1 := by
  rw [sureCount, Real.one_rpow, mul_zero, neg_zero, Real.rpow_zero, one_mul]

/-- **the sum for one level**, in closed form: the plans of the part stay below `2^e g` with
`e = k − θ (1 − k)`, and the outcomes have the share `1 / (M 2^(θ (1 − k)))` of their volumes.

* `[Fintype Ω]`: `Ω` is finite
* `g0`, `v0`, `M0`: `∀ (y : Ω), 0 < g y`; `∀ (y : Ω), 0 < v y`; `0 < M`
* `Ω`: the outcomes, finitely many (implicit)
* `b`, `ρ`: the two numbers of the metric (implicit)
* `g`, `v`: the measure and the volumes (implicit), with `g0`, `v0`: positive
* `d`: the delays
* `M`: the number of the levels (implicit), with `M0`: positive
* `x`: the number `θ (1 − k)`
* `k`: the level

The result is the equation. -/
theorem level_sum {Ω : Type} [Fintype Ω] {g v : Ω → ℝ} (g0 : ∀ y, 0 < g y) (v0 : ∀ y, 0 < v y)
    (d : Ω → ℝ) {M : ℝ} (M0 : 0 < M) (x k : ℝ) :
    ∑ y, (3 * ((2 : ℝ) ^ (k - x) * g y)) ^ (1 + b) * sureCount b ρ (v y / (M * 2 ^ x)) (d y)
      = 3 ^ (1 + b) * (2 ^ ((1 + b) * k - x)
        * (M ^ b * ∑ y, g y ^ (1 + b) * sureCount b ρ (v y) (d y))) := by
  have p : ∀ z : ℝ, 0 < (2 : ℝ) ^ z := fun z => Real.rpow_pos_of_pos two_pos z
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [sureCount_over (v0 y) (mul_pos M0 (p x)), Real.mul_rpow three_pos.le
    (mul_pos (p _) (g0 y)).le, Real.mul_rpow (p _).le (g0 y).le, Real.mul_rpow M0.le (p _).le,
    ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
    show (1 + b) * k - x = (k - x) * (1 + b) + x * b by ring, Real.rpow_add two_pos]
  ring

/-- **the bound for one level does not depend on the level.**

* `β`: a number (implicit)
* `h0`, `h1`, `hb`, `θ0`: `0 < β`; `β < 1`; `0 ≤ b`; `0 < θ`
* `hθ`, `C0`, `hQ`, `hk`: `θ * (1 - β) = (1 + b) * β`; `0 ≤ C`; `1 ≤ Q`; `0 ≤ k`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `b`: a number of the metric (implicit), with `hb`: not negative
* `θ`: the exponent (implicit), with `θ0`: positive, `hθ`: `θ (1 − β) = (1 + b) β`
* `C`: a factor (implicit), with `C0`: not negative
* `Q`: the sum over the outcomes (implicit), with `hQ`: at least 1
* `k`: the level (implicit), with `hk`: not negative

The result is the inequality. -/
theorem level_term (h0 : 0 < β) (h1 : β < 1) (hb : 0 ≤ b) {θ : ℝ} (θ0 : 0 < θ)
    (hθ : θ * (1 - β) = (1 + b) * β) {C : ℝ} (C0 : 0 ≤ C) {Q : ℝ} (hQ : 1 ≤ Q) {k : ℝ}
    (hk : 0 ≤ k) :
    (2 : ℝ) ^ (θ * (1 - k)) * (2 * (1 + C * (2 ^ ((1 + b) * k - θ * (1 - k)) * Q + 1)) ^ β)
      ≤ 2 * ((1 + 2 * C) * 2 ^ θ) ^ β * 2 ^ ((1 + b) * β) * Q ^ β := by
  have p : ∀ z : ℝ, 0 < (2 : ℝ) ^ z := fun z => Real.rpow_pos_of_pos two_pos z
  have Q0 : 0 < Q := one_pos.trans_le hQ
  obtain ⟨Z, hZ⟩ : ∃ Z, (2 : ℝ) ^ ((1 + b) * k - θ * (1 - k)) * Q = Z := ⟨_, rfl⟩
  have Z0 : 0 < Z := hZ ▸ mul_pos (p _) Q0
  have Z1 : 1 ≤ 2 ^ θ * Z := by
    rw [← hZ, ← mul_assoc, ← Real.rpow_add two_pos]
    refine one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two ?_) hQ
    nlinarith [mul_nonneg hb hk, mul_nonneg θ0.le hk]
  have T1 : (1 : ℝ) ≤ 2 ^ θ := Real.one_le_rpow one_le_two θ0.le
  have le : 1 + C * (Z + 1) ≤ (1 + 2 * C) * 2 ^ θ * Z := by
    nlinarith [mul_nonneg C0 (sub_nonneg.2 Z1), mul_nonneg (mul_nonneg C0 (sub_nonneg.2 T1)) Z0.le]
  rw [hZ]
  have le2 : (1 + C * (Z + 1)) ^ β ≤ ((1 + 2 * C) * 2 ^ θ) ^ β * Z ^ β := by
    rw [← Real.mul_rpow (mul_nonneg (by linarith) (p _).le) Z0.le]
    exact Real.rpow_le_rpow (by nlinarith [mul_nonneg C0 Z0.le]) le h0.le
  have e : (2 : ℝ) ^ (θ * (1 - k)) * Z ^ β = 2 ^ ((1 + b) * β) * Q ^ β := by
    rw [← hZ, Real.mul_rpow (p _).le Q0.le, ← Real.rpow_mul two_pos.le, ← mul_assoc,
      ← Real.rpow_add two_pos]
    congr 2
    linear_combination (1 - k) * hθ
  calc (2 : ℝ) ^ (θ * (1 - k)) * (2 * (1 + C * (Z + 1)) ^ β)
      ≤ (2 : ℝ) ^ (θ * (1 - k)) * (2 * (((1 + 2 * C) * 2 ^ θ) ^ β * Z ^ β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le2 two_pos.le) (p _).le
    _ = 2 * ((1 + 2 * C) * 2 ^ θ) ^ β * (2 ^ (θ * (1 - k)) * Z ^ β) := by ring
    _ = _ := by rw [e]; ring

/-- **one comparison measure bounds the power, up to a constant and a power of the number of
levels.**

* `h`, `hm`, `h0`, `h1`: `GoalFree.SureForm X b ρ`; `GoalFree.AxiomSeenLotMean β X`; `0 < β`; `β <
  1`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form, `hm`: after a seen
  lot the metric takes the mean of order `β`
* `β`: the order (implicit), with `h0`, `h1`: between 0 and 1

The result: there are a factor `A` and an exponent `L`, such that `2^(β X S) ≤ A (J + 1)^L Q^β` for
each situation `S`, each measure `g` on its outcomes with `∑_y W_i(y) (W_i(y) / g_y)^θ ≤ 1` for all
plans, and each `J` with `1 ≤ 2^J g_y`, provided that `Q ≥ 1`. Here `θ = (1 + b) β / (1 − β)`, and
`Q = ∑_y g_y^(1+b) u_y` with the number of options `u_y` of each outcome as a sure outcome. -/
theorem SureForm.exists_poly (h : SureForm X b ρ) (hm : AxiomSeenLotMean β X) (h0 : 0 < β)
    (h1 : β < 1) : ∃ (A : ℝ) (L : ℕ), 0 < A ∧ ∀ (S : Situation) (g : S.Out → ℝ) (J : ℕ), S.Ok →
      (∀ y, 0 < g y) → (∀ i, ratioMean ((1 + b) * β / (1 - β)) (S.menu.law i) g ≤ 1) →
        (∀ y, 1 ≤ 2 ^ J * g y) → 1 ≤ ∑ y, g y ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y) →
          (2 : ℝ) ^ (β * X S) ≤ A * ((J : ℝ) + 1) ^ L
            * (∑ y, g y ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y)) ^ β := by
  have b1 : 0 < 1 - β := sub_pos.2 h1
  have b0 := h.vol
  have p : ∀ z : ℝ, 0 < (2 : ℝ) ^ z := fun z => Real.rpow_pos_of_pos two_pos z
  obtain ⟨θ, hθ⟩ : ∃ θ, (1 + b) * β / (1 - β) = θ := ⟨_, rfl⟩
  have θ0 : 0 < θ := hθ ▸ div_pos (mul_pos (by linarith) h0) b1
  have θβ : θ * (1 - β) = (1 + b) * β := by rw [← hθ, div_mul_cancel₀ _ b1.ne']
  obtain ⟨C, hC⟩ : ∃ C, (2 : ℝ) ^ b * 3 ^ (1 + b) = C := ⟨_, rfl⟩
  have C0 : 0 < C := hC ▸ mul_pos (p _) (Real.rpow_pos_of_pos three_pos _)
  obtain ⟨A, hA⟩ : ∃ A, 2 * ((1 + 2 * C) * 2 ^ θ) ^ β * 2 ^ ((1 + b) * β) = A := ⟨_, rfl⟩
  have A0 : 0 < A := hA ▸ mul_pos (mul_pos two_pos (Real.rpow_pos_of_pos
    (mul_pos (by linarith) (p _)) _)) (p _)
  refine ⟨A, ⌈b⌉₊ + 1, A0, fun S g J hS g0 hr hJ hQ => ?_⟩
  obtain ⟨Q, hQ'⟩ : ∃ Q, ∑ y, g y ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y) = Q := ⟨_, rfl⟩
  rw [hQ'] at hQ ⊢
  rw [hθ] at hr
  have le1 : ∀ i y, S.menu.law i y ≤ 1 := fun i y => (hS.menu i).2 ▸
    Finset.single_le_sum (fun y _ => (hS.menu i).1 y) (Finset.mem_univ y)
  -- the least level at which the chance stays below the multiple of `g`
  have ex : ∀ i y, ∃ k : Fin (J + 1), S.menu.law i y ≤ 2 ^ (k : ℕ) * g y ∧
      ∀ j : ℕ, (k : ℕ) = j + 1 → 2 ^ j * g y < S.menu.law i y := fun i y => by
    classical
    have e : ∃ k : ℕ, S.menu.law i y ≤ 2 ^ k * g y := ⟨J, (le1 i y).trans (hJ y)⟩
    refine ⟨⟨Nat.find e, Nat.lt_succ_of_le (Nat.find_min' e ((le1 i y).trans (hJ y)))⟩,
      Nat.find_spec e, fun j hj => not_le.1 (Nat.find_min e ?_)⟩
    have hj' : Nat.find e = j + 1 := hj
    omega
  choose l hl hl' using ex
  have c0 : ∀ k : Fin (J + 1), (0 : ℝ) < 2 ^ (θ * (1 - (k : ℕ))) := fun k => p _
  have hc : ∀ i k, ∑ y, (if l i y = k then S.menu.law i y else 0)
      ≤ (2 : ℝ) ^ (θ * (1 - ((k : ℕ) : ℝ))) := fun i k => by
    rcases Nat.eq_zero_or_eq_succ_pred (k : ℕ) with hk | hk
    · refine le_trans ?_ (Real.one_le_rpow one_le_two (x := (2 : ℝ)) (z := θ * (1 - ((k : ℕ) : ℝ)))
        (by rw [hk]; push_cast; linarith))
      rw [← (hS.menu i).2]
      refine Finset.sum_le_sum fun y _ => ?_
      split_ifs
      exacts [le_rfl, (hS.menu i).1 y]
    · obtain ⟨j, hj⟩ : ∃ j, (k : ℕ).pred = j := ⟨_, rfl⟩
      rw [hj] at hk
      refine (Finset.sum_le_sum fun y _ => ?_).trans (tail_le (hS.menu i).1 g0 θ0
        (t := (2 : ℝ) ^ j) (ε := 2 ^ (θ * (1 - ((k : ℕ) : ℝ)))) (by positivity) ?_)
      · by_cases hy : l i y = k
        · rw [ite_eq_left hy, ite_eq_left (hl' i y j (hy ▸ hk))]
        · rw [ite_eq_right hy]
          split_ifs
          exacts [(hS.menu i).1 y, le_rfl]
      · refine (hr i).trans (le_of_eq ?_)
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, hk]
        push_cast
        rw [show (j : ℝ) * θ + θ * (1 - (j + 1)) = 0 by ring, Real.rpow_zero]
  have c1 : 1 < ∑ k : Fin (J + 1), (2 : ℝ) ^ (θ * (1 - ((k : ℕ) : ℝ))) := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun k _ => (c0 k).le)
      (Finset.mem_univ (0 : Fin (J + 1))))
    simp only [Fin.val_zero, Nat.cast_zero, sub_zero, mul_one]
    exact Real.one_lt_rpow one_lt_two θ0
  refine (mean_levels h.shared hm h0 hS c0 c1 hc).trans ?_
  have M0 : (0 : ℝ) < J + 1 := by positivity
  have M1 : (1 : ℝ) ≤ J + 1 := le_add_of_nonneg_left J.cast_nonneg
  have Q0 : 0 < Q := one_pos.trans_le hQ
  -- one level
  have term : ∀ k : Fin (J + 1), (2 : ℝ) ^ (θ * (1 - ((k : ℕ) : ℝ)))
      * 2 ^ (β * X (levelPart S l (fun k => 2 ^ (θ * (1 - ((k : ℕ) : ℝ)))) k))
        ≤ A * (((J : ℝ) + 1) ^ b * Q) ^ β := fun k => by
    have below := h.mean_below hm h0 h1.le (ok_levelPart hS c0 hc k)
      (g := Sum.elim (fun y => 2 ^ (((k : ℕ) : ℝ) - θ * (1 - ((k : ℕ) : ℝ))) * g y) fun _ => 1)
      (by
        rintro (y | _)
        exacts [mul_pos (p _) (g0 y), one_pos]) (fun (i : S.menu.Opt) => by
        rintro (y | _)
        · show (if l i y = k then S.menu.law i y / 2 ^ (θ * (1 - ((k : ℕ) : ℝ))) else 0)
            ≤ 2 ^ (((k : ℕ) : ℝ) - θ * (1 - ((k : ℕ) : ℝ))) * g y
          split_ifs with hy
          · rw [Real.rpow_sub two_pos, Real.rpow_natCast, div_mul_eq_mul_div]
            exact div_le_div_of_nonneg_right (hy ▸ hl i y) (p _).le
          · exact (mul_pos (p _) (g0 y)).le
        · show 1 - ∑ y, (if l i y = k then S.menu.law i y / 2 ^ (θ * (1 - ((k : ℕ) : ℝ))) else 0)
            ≤ 1
          refine sub_le_self _ (Finset.sum_nonneg fun y _ => ?_)
          split_ifs
          exacts [div_nonneg ((hS.menu i).1 y) (p _).le, le_rfl])
    have e : ∑ y : S.Out ⊕ Unit, (3 * Sum.elim (fun y => 2 ^ (((k : ℕ) : ℝ)
        - θ * (1 - ((k : ℕ) : ℝ))) * g y) (fun _ => (1 : ℝ)) y) ^ (1 + b) * sureCount b ρ
          ((levelPart S l (fun k => 2 ^ (θ * (1 - ((k : ℕ) : ℝ)))) k).vol y)
          ((levelPart S l (fun k => 2 ^ (θ * (1 - ((k : ℕ) : ℝ)))) k).delay y)
        = 3 ^ (1 + b) * (2 ^ ((1 + b) * ((k : ℕ) : ℝ) - θ * (1 - ((k : ℕ) : ℝ)))
          * (((J : ℝ) + 1) ^ b * Q) + 1) := by
      have s1 := level_sum (b := b) (ρ := ρ) g0 hS.vol S.delay M0 (θ * (1 - ((k : ℕ) : ℝ)))
        ((k : ℕ) : ℝ)
      rw [hQ'] at s1
      rw [mul_add, ← s1]
      refine (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun y _ => ?_) ((Fintype.sum_unique _).trans ?_))
      · show _ * sureCount b ρ (S.vol y / ((Fintype.card (Fin (J + 1)) : ℕ) * _)) (S.delay y) = _
        rw [Fintype.card_fin, Nat.cast_add_one]
        rfl
      · show (3 * (1 : ℝ)) ^ (1 + b) * sureCount b ρ 1 0 = _
        simp only [sureCount_one, mul_one]
    have t := level_term h0 h1 b0 θ0 θβ C0.le (Q := ((J : ℝ) + 1) ^ b * Q)
      (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow M1 b0) hQ) (k := ((k : ℕ) : ℝ))
      (Nat.cast_nonneg _)
    rw [hA] at t
    refine (mul_le_mul_of_nonneg_left (below.trans (le_of_eq ?_)) (p _).le).trans t
    rw [← hC, mul_assoc]
    exact congrArg (fun x : ℝ => 2 * (1 + 2 ^ b * x) ^ β) e
  refine (Finset.sum_le_sum fun k _ => term k).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add_one,
    Real.mul_rpow (Real.rpow_nonneg M0.le _) Q0.le]
  have x : (((J : ℝ) + 1) ^ b) ^ β ≤ ((J : ℝ) + 1) ^ ⌈b⌉₊ := by
    rw [← Real.rpow_mul M0.le, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le M1
      ((mul_le_of_le_one_right b0 h1.le).trans (Nat.le_ceil b))
  have q0 : 0 < Q ^ β := Real.rpow_pos_of_pos Q0 _
  calc ((J : ℝ) + 1) * (A * ((((J : ℝ) + 1) ^ b) ^ β * Q ^ β))
      ≤ ((J : ℝ) + 1) * (A * (((J : ℝ) + 1) ^ ⌈b⌉₊ * Q ^ β)) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-! ### Copies -/

/-- a lower bound for a product over the rounds of `n` copies.

* `h`: `∀ (y : S.Out), 1 ≤ a * g y`
* `S`: the situation (implicit)
* `a`: a number (implicit)
* `g`: the factor of each outcome (implicit), with `h`: it is at least 1 after multiplication by `a`
* `n`: how many rounds
* `z`: the course

The result is the inequality. -/
theorem one_le_copiesProd {S : Situation} {a : ℝ} {g : S.Out → ℝ} (h : ∀ y, 1 ≤ a * g y)
    (n : ℕ) : ∀ z, 1 ≤ a ^ n * copiesProd S g n z := by
  induction n with
  | zero =>
    intro z
    show (1 : ℝ) ≤ a ^ 0 * 1
    rw [pow_zero, mul_one]
  | succ n ih =>
    intro (z : (copies S n).Out × S.Out)
    refine (one_le_mul_of_one_le_of_one_le (ih z.1) (h z.2)).trans (le_of_eq ?_)
    show _ = a ^ (n + 1) * (copiesProd S g n z.1 * g z.2)
    rw [pow_succ]
    ring

/-- **one comparison measure bounds the power**: `2^X ≤ Q`, stated for the `β`-th powers.

* `h`, `hm`, `h0`, `h1`: `GoalFree.SureForm X b ρ`; `GoalFree.AxiomSeenLotMean β X`; `0 < β`; `β <
  1`
* `hS`, `g0`: `S.Ok`; `∀ (y : S.Out), 0 < g y`
* `hr`: `∀ (i : S.menu.Opt), GoalFree.ratioMean ((1 + b) * β / (1 - β)) (S.menu.law i) g ≤ 1`
* `hQ`: `1 ≤ ∑ y, g y ^ (1 + b) * GoalFree.sureCount b ρ (S.vol y) (S.delay y)`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form, `hm`: after a seen
  lot the metric takes the mean of order `β`
* `β`: the order (implicit), with `h0`, `h1`: between 0 and 1
* `S`: the situation (implicit), with `hS`: its laws
* `g`: the measure (implicit), with `g0`: nowhere 0, `hr`: under each plan the mean of the power
  `(1 + b) β / (1 − β)` of the ratio of the chance and `g` is at most 1, `hQ`: the sum
  `Q = ∑_y g_y^(1+b) u_y` is at least 1

The result is the inequality. -/
theorem SureForm.le_of_ratioMean (h : SureForm X b ρ) (hm : AxiomSeenLotMean β X) (h0 : 0 < β)
    (h1 : β < 1) {S : Situation} (hS : S.Ok) {g : S.Out → ℝ} (g0 : ∀ y, 0 < g y)
    (hr : ∀ i, ratioMean ((1 + b) * β / (1 - β)) (S.menu.law i) g ≤ 1)
    (hQ : 1 ≤ ∑ y, g y ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y)) :
    (2 : ℝ) ^ (β * X S) ≤ (∑ y, g y ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y)) ^ β := by
  obtain ⟨A, L, A0, hA⟩ := h.exists_poly hm h0 h1
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ y, 1 ≤ 2 ^ J * g y :=
    (eventually_all.2 fun y => ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const
      (g0 y)).eventually_ge_atTop 1).exists
  obtain ⟨Q, hQ'⟩ : ∃ Q, ∑ y, g y ^ (1 + b) * sureCount b ρ (S.vol y) (S.delay y) = Q := ⟨_, rfl⟩
  rw [hQ'] at hQ ⊢
  have Q0 : 0 < Q := one_pos.trans_le hQ
  refine le_of_pow_le_poly (c := A) (J := J) (L := L) (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_pos_of_pos Q0 _) fun n => ?_
  have s : ∑ z, copiesProd S g n z ^ (1 + b)
      * sureCount b ρ ((copies S n).vol z) ((copies S n).delay z) = Q ^ n := by
    rw [← hQ', ← sum_copiesProd]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [copiesProd_rpow g0, sureCount_copies hS, copiesProd_mul]
  have l := hA (copies S n) (copiesProd S g n) (n * J) (ok_copies hS n) (copiesProd_pos g0 n)
    (fun i => (ratioMean_copies hS g0 zero_le_one hr n i).trans (one_pow n).le)
    (fun z => by
      rw [pow_mul']
      exact one_le_copiesProd hJ n z) (s.symm ▸ one_le_pow₀ hQ)
  rwa [s, two_rpow_copies h.shared hS, ← Real.rpow_pow_comm Q0.le] at l

end GoalFree

end SafeAgents
