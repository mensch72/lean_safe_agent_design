import Trial.GoalFree.AllOrdersTilt
import Trial.GoalFree.OrdersBelow
import SafeAgents.GoalFree.RegCopies

/-!
# With a mean of negative order after a seen lot, power is at most the capacity of an order below 1

`X` meets the list `MenuAxioms`, with the mean of the order `−ρ < 0` after a seen lot, and
`α = 1/(1 + ρ)`. The theorem of this file is the converse of the one in `AllOrdersBelow.lean`: the
least sum `∑_y (∑_i p_i W_i(y)^α)^(1/α)` over all ways `p` to draw the plan is at most `2^(−ρ X(S))`
(`MenuAxioms.leastValue_le_two_rpow`).

**The proof.** `MenuAxioms.core_le` gives a bound with factors that grow like powers of the number
of doublings. For the situation `n` times in a row the number of doublings is proportional to `n`,
so the factors do not matter in the end; this gives `z^(1 + ρ) ≤ 2^(−ρ X S)` for each law `Q` on the
outcomes that is nowhere 0 and has a sum of at least `z` with every plan (`MenuAxioms.rpow_le`). At
the least sum no plan can lower it further, and this first-order condition says that a certain law
`Q` has such sums (`exists_leastFirst`); where it is 0, a little of the even law is mixed in.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {X : Situation → ℝ} {ρ : ℝ}

/-! ### The situation several times in a row -/

/-- the bound of the sums for several times in a row is the power of the bound.

* `hS`, `hQ`, `z0`: `S.Ok`; `∀ (y : S.Out), 0 < Q y`; `0 ≤ z`
* `S`: the situation (implicit), with `hS`: its laws
* `Q`: a number for each outcome (implicit), with `hQ`: positive
* `a`, `b`: the two exponents (implicit)
* `z`: the bound (implicit), with `z0`: not negative
* `hz`: `∀ (i : S.menu.Opt), z ≤ ∑ y, S.menu.law i y ^ a * Q y ^ b`
* `n`: the number of times
* `i`: the plan for them

The result is the bound for this plan. -/
theorem pow_le_sum_copies {S : Situation} (hS : S.Ok) {Q : S.Out → ℝ} (hQ : ∀ y, 0 < Q y)
    {a b z : ℝ} (z0 : 0 ≤ z) (hz : ∀ i, z ≤ ∑ y, S.menu.law i y ^ a * Q y ^ b) (n : ℕ) :
    ∀ i, z ^ n ≤ ∑ ω, (copies S n).menu.law i ω ^ a * copiesProd S Q n ω ^ b := by
  induction n with
  | zero =>
    intro i
    show z ^ 0 ≤ ∑ _ : Unit, (1 : ℝ) ^ a * (1 : ℝ) ^ b
    simp
  | succ n ih =>
    intro (i : (copies S n).menu.Opt × ((copies S n).Out → S.menu.Opt))
    have w0 : ∀ y, 0 ≤ (copies S n).menu.law i.1 y := ((ok_copies hS n).menu i.1).1
    have Q0 := copiesProd_pos hQ n
    show z ^ (n + 1) ≤ ∑ ω : (copies S n).Out × S.Out, ((copies S n).menu.law i.1 ω.1
      * S.menu.law (i.2 ω.1) ω.2) ^ a * (copiesProd S Q n ω.1 * Q ω.2) ^ b
    rw [Fintype.sum_prod_type]
    calc z ^ (n + 1) = z ^ n * z := pow_succ z n
      _ ≤ (∑ y, (copies S n).menu.law i.1 y ^ a * copiesProd S Q n y ^ b) * z :=
          mul_le_mul_of_nonneg_right (ih i.1) z0
      _ = ∑ y, (copies S n).menu.law i.1 y ^ a * copiesProd S Q n y ^ b * z := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun y _ => by
          have p0 : 0 ≤ (copies S n).menu.law i.1 y ^ a * copiesProd S Q n y ^ b :=
            mul_nonneg (Real.rpow_nonneg (w0 y) _) (Real.rpow_nonneg (Q0 y).le _)
          refine (mul_le_mul_of_nonneg_left (hz (i.2 y)) p0).trans (le_of_eq ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [Real.mul_rpow (w0 y) ((hS.menu _).1 _), Real.mul_rpow (Q0 y).le (hQ y').le]
          ring

/-- the sum of the weights of the sizes is at most their number times the greatest one.

* `h0`: `0 < ρ`
* `ρ`: the number that fixes the order (implicit), with `h0`: positive
* `E`: the number that bounds the sizes

The result is the inequality. -/
theorem sum_sizes_le (h0 : 0 < ρ) (E : ℕ) :
    ∑ j : Fin (2 * E + 1), ((2 : ℝ) ^ (j : ℕ)) ^ ρ ≤ (2 * E + 1) * ((2 : ℝ) ^ (2 * E)) ^ ρ := by
  have h := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin (2 * E + 1)))
    (fun j => ((2 : ℝ) ^ (j : ℕ)) ^ ρ) (((2 : ℝ) ^ (2 * E)) ^ ρ) fun j _ =>
      Real.rpow_le_rpow (by positivity) (pow_le_pow_right₀ one_le_two (by omega)) h0.le
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h
  exact h

/-- **no factor is lost in the end.** If every plan of `S` has a sum of at least `z` with the law
`Q` on the outcomes, which is nowhere 0, then `z^(1 + ρ) ≤ 2^(−ρ X S)`.

* `hX`, `h0`, `hr`, `hS`, `hQ`, `Q1`: `GoalFree.MenuAxioms X`; `0 < ρ`; `GoalFree.AxiomSeenLotMean
  (-ρ) X`; `S.Ok`; `∀ (y : S.Out), 0 < Q y`; `∑ y, Q y = 1`
* `z0`: `0 < z`
* `hz`: `∀ (i : S.menu.Opt), z ≤ ∑ y, S.menu.law i y ^ (1 / (1 + ρ)) * Q y ^ (ρ / (1 + ρ))`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `hr`: after a seen lot it
  takes the mean of order `−ρ`
* `ρ`: the number (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `Q`: a law on the outcomes (implicit), with `hQ`: nowhere 0, `Q1`: of sum 1
* `z`: the bound of the sums (implicit), with `z0`: positive, `hz`: the bound for each plan

The result is the inequality. -/
theorem MenuAxioms.rpow_le (hX : MenuAxioms X) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    {S : Situation} (hS : S.Ok) {Q : S.Out → ℝ} (hQ : ∀ y, 0 < Q y) (Q1 : ∑ y, Q y = 1) {z : ℝ}
    (z0 : 0 < z)
    (hz : ∀ i, z ≤ ∑ y, S.menu.law i y ^ (1 / (1 + ρ)) * Q y ^ (ρ / (1 + ρ))) :
    z ^ (1 + ρ) ≤ 2 ^ (-ρ * X S) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = z ^ (1 + ρ) := ⟨_, rfl⟩
  have w0 : 0 < w := hw ▸ Real.rpow_pos_of_pos z0 _
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 ^ (-ρ * X S) := ⟨_, rfl⟩
  have x0 : 0 < x := hx ▸ Real.rpow_pos_of_pos two_pos _
  rw [← hw, ← hx]
  have t : Tendsto (fun J : ℕ => (2 : ℝ) ^ J) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  -- the number of doublings
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ∀ y, 1 ≤ (2 : ℝ) ^ J * Q y :=
    (eventually_all.2 fun y => (t.atTop_mul_const (hQ y)).eventually_ge_atTop 1).exists
  -- the number of bits of the chance of a failure
  obtain ⟨M, M1, M0⟩ : ∃ M : ℕ, 2 * ((2 : ℝ) ^ (2 * J)) ^ ρ ≤ 2 ^ M * w ∧ 0 < M :=
    (((t.atTop_mul_const w0).eventually_ge_atTop _).and (eventually_gt_atTop 0)).exists
  obtain ⟨b, hb⟩ : ∃ b, b = max x (w / 2) := ⟨_, rfl⟩
  have b0 : 0 < b := hb ▸ lt_max_of_lt_left x0
  have wb : w ≤ b := by
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 ^ (1 + ρ) * 2 ^ ρ * 4 := ⟨_, rfl⟩
    have K0 : 0 < K := by rw [hK]; positivity
    have M0' : (0 : ℝ) < M := Nat.cast_pos.2 M0
    refine le_of_pow_le_poly (c := K * (6 * M) ^ ρ * (1 + 3 * 4 ^ ρ)) (J := J + 1)
      (L := 2 * ⌈ρ⌉₊ + 1) w0 b0 fun n => ?_
    have h := hX.core_le h0 hr (ok_copies hS n) (copiesProd_pos hQ n)
      ((sum_copiesProd Q n).trans (by rw [Q1, one_pow])) (J := n * J)
      (fun ω => by
        rw [mul_comm n J, pow_mul]
        exact one_le_copiesProd hJ n ω) (pow_pos z0 n)
      (pow_le_sum_copies hS hQ z0.le hz n) (F := M * (n + 1)) (Nat.mul_pos M0 n.succ_pos)
      (E := n * J + 1) rfl
    rw [two_rpow_copies hX.toAxiomsShared hS, ← hx] at h
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((n * (J + 1) : ℕ) : ℝ) + 1 := ⟨_, rfl⟩
    have nJ : (0 : ℝ) ≤ n * J := by positivity
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have eN : N = n * J + n + 1 := by rw [hN]; push_cast; ring
    have N1 : 1 ≤ N := by linarith
    have N0 : 0 < N := one_pos.trans_le N1
    rw [← hN]
    -- the left side
    obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2 * (M * (n + 1) : ℕ) * (2 * (n * J + 1 : ℕ) + 1) := ⟨_, rfl⟩
    have U0 : 0 < U := by rw [hU]; positivity
    have U1 : U ≤ 6 * M * N ^ 2 := by
      have e1 : U = 2 * M * ((n + 1) * (2 * (n * J) + 3)) := by rw [hU]; push_cast; ring
      have e2 : ((n : ℝ) + 1) * (2 * (n * J) + 3) ≤ N * (3 * N) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) N0.le
      calc U ≤ 2 * M * (N * (3 * N)) := e1 ▸ mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = _ := by ring
    have U2 : U ^ ρ ≤ (6 * M) ^ ρ * N ^ (2 * ⌈ρ⌉₊) := by
      calc U ^ ρ ≤ (6 * M * N ^ 2) ^ ρ := Real.rpow_le_rpow U0.le U1 h0.le
        _ = (6 * M) ^ ρ * (N ^ 2) ^ ρ := Real.mul_rpow (by positivity) (by positivity)
        _ ≤ (6 * M) ^ ρ * (N ^ 2) ^ ⌈ρ⌉₊ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Real.rpow_natCast (N ^ 2)]
            exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ N1) (Nat.le_ceil ρ)
        _ = _ := by rw [← pow_mul]
    have l : (z ^ n / 2) ^ (1 + ρ) / 2 ^ ρ / 4 = w ^ n / K := by
      rw [Real.div_rpow (pow_pos z0 n).le two_pos.le, ← Real.rpow_pow_comm z0.le, ← hw, hK]
      field_simp
    rw [← hU, l] at h
    -- the right side
    obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((2 : ℝ) ^ (2 * J)) ^ ρ := ⟨_, rfl⟩
    rw [← hA] at M1
    have A0 : 0 < A := by rw [hA]; positivity
    have half : (1 / 2 : ℝ) ^ M * A ≤ w / 2 := by
      have h1 := mul_le_mul_of_nonneg_left M1 (by positivity : (0 : ℝ) ≤ (1 / 2) ^ M)
      have h2 : (1 / 2 : ℝ) ^ M * (2 ^ M * w) = w := by
        rw [← mul_assoc, ← mul_pow, one_div_mul_cancel two_ne_zero, one_pow, one_mul]
      rw [h2] at h1
      linarith
    have eA : ((2 : ℝ) ^ (2 * (n * J + 1))) ^ ρ = A ^ n * 4 ^ ρ := by
      have e1 : (2 : ℝ) ^ (2 * (n * J + 1)) = (2 ^ (2 * J)) ^ n * 4 := by
        rw [← pow_mul, show 2 * (n * J + 1) = 2 * J * n + 2 by ring, pow_add]
        norm_num
      rw [e1, Real.mul_rpow (by positivity) (by norm_num), hA, Real.rpow_pow_comm (by positivity)]
    have s := sum_sizes_le h0 (n * J + 1)
    rw [eA] at s
    have two : (1 / 2 : ℝ) ^ (M * (n + 1)) * ∑ j : Fin (2 * (n * J + 1) + 1),
        ((2 : ℝ) ^ (j : ℕ)) ^ ρ ≤ b ^ n * (3 * N * 4 ^ ρ) := by
      have E1 : 2 * ((n * J + 1 : ℕ) : ℝ) + 1 ≤ 3 * N := by push_cast; linarith
      have f1 : (1 / 2 : ℝ) ^ (M * (n + 1)) ≤ ((1 / 2) ^ M) ^ n := by
        rw [← pow_mul]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left M n.le_succ)
      calc _ ≤ ((1 / 2 : ℝ) ^ M) ^ n * ((2 * ((n * J + 1 : ℕ) : ℝ) + 1) * (A ^ n * 4 ^ ρ)) :=
            mul_le_mul f1 s (Finset.sum_nonneg fun j _ => by positivity) (by positivity)
        _ = ((1 / 2 : ℝ) ^ M * A) ^ n * ((2 * ((n * J + 1 : ℕ) : ℝ) + 1) * 4 ^ ρ) := by
            rw [mul_pow]
            ring
        _ ≤ b ^ n * (3 * N * 4 ^ ρ) := by
            refine mul_le_mul (pow_le_pow_left₀ (by positivity) (half.trans ?_) n)
              (mul_le_mul_of_nonneg_right E1 (by positivity)) (by positivity) (by positivity)
            exact hb ▸ le_max_right _ _
    have xb : x ^ n ≤ b ^ n * N :=
      (pow_le_pow_left₀ x0.le (hb ▸ le_max_left _ _) n).trans
        (le_mul_of_one_le_right (by positivity) N1)
    have R : w ^ n / K * U ^ (-ρ) ≤ (1 + 3 * 4 ^ ρ) * N * b ^ n := by
      refine (h.trans (add_le_add xb two)).trans (le_of_eq ?_)
      ring
    have Uρ : 0 < U ^ ρ := Real.rpow_pos_of_pos U0 _
    calc w ^ n = w ^ n / K * U ^ (-ρ) * (K * U ^ ρ) := by
          rw [Real.rpow_neg U0.le]
          field_simp
      _ ≤ (1 + 3 * 4 ^ ρ) * N * b ^ n * (K * ((6 * M) ^ ρ * N ^ (2 * ⌈ρ⌉₊))) :=
          mul_le_mul R (mul_le_mul_of_nonneg_left U2 K0.le) (by positivity) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  rw [hb] at wb
  rcases le_max_iff.1 wb with h | h
  · exact h
  · linarith

/-! ### The least sum -/

/-- the sum of an order below 1, written out.

* `ρ`: the number that fixes the order `1/(1 + ρ)`
* `S`: the situation
* `p`: the chance of each plan

The result is the equation. -/
theorem orderSum_eq (ρ : ℝ) (S : Situation) (p : S.menu.Opt → ℝ) :
    orderSum (1 / (1 + ρ)) 1 0 S p
      = ∑ y, (∑ i, p i * S.menu.law i y ^ (1 / (1 + ρ))) ^ (1 + ρ) := by
  unfold orderSum meanOrder
  simp only [sub_self, Real.rpow_zero, zero_mul, neg_zero, Real.exp_zero, one_mul, Real.rpow_one,
    one_div_one_div]

/-- a function that is smallest at the left end of an interval has a derivative there that is not
negative.

* `hd`: `HasDerivAt G d 0`
* `G`: the function (implicit)
* `d`: its derivative at 0 (implicit), with `hd`: this property
* `h`: `∀ (t : ℝ), 0 < t → t ≤ 1 → G 0 ≤ G t`

The result is the inequality. -/
theorem deriv_nonneg_of_least {G : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt G d 0)
    (h : ∀ t, 0 < t → t ≤ 1 → G 0 ≤ G t) : 0 ≤ d := by
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
  rw [zero_add, smul_eq_mul]
  exact mul_nonneg (inv_pos.2 ht.1).le (sub_nonneg.2 (h t ht.1 ht.2))

/-- **the first-order condition at the least sum**: there is a way `p` to draw the plan with the
least sum, and with `B_y = ∑_i p_i W_i(y)^α` the sum `∑_y B_y^ρ W_i(y)^α` is at least the least sum
for every plan `i`.

* `h0`, `hS`: `0 < ρ`; `S.Ok`
* `ρ`: the number that fixes the order `α = 1/(1 + ρ)` (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws

The result: the numbers `B`, not negative, the sum of their powers, which is the least sum, and the
condition for each plan. -/
theorem exists_leastFirst (h0 : 0 < ρ) {S : Situation} (hS : S.Ok) :
    ∃ B : S.Out → ℝ, (∀ y, 0 ≤ B y) ∧ ∑ y, B y ^ (1 + ρ) = leastValue (1 / (1 + ρ)) 1 0 S ∧
      ∀ i, leastValue (1 / (1 + ρ)) 1 0 S
        ≤ ∑ y, B y ^ ρ * S.menu.law i y ^ (1 / (1 + ρ)) := by
  classical
  have t0 : 0 < 1 + ρ := by linarith
  obtain ⟨p, hp, e⟩ := exists_leastValue (one_div_pos.2 t0) zero_le_one 0 hS
  have w0 : ∀ i y, 0 ≤ S.menu.law i y ^ (1 / (1 + ρ)) := fun i y =>
    Real.rpow_nonneg ((hS.menu i).1 y) _
  obtain ⟨B, hB⟩ : ∃ B : S.Out → ℝ, B = fun y => ∑ i, p i * S.menu.law i y ^ (1 / (1 + ρ)) :=
    ⟨_, rfl⟩
  have B0 : ∀ y, 0 ≤ B y := fun y => by
    rw [hB]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (w0 i y)
  have eB : ∑ y, B y ^ (1 + ρ) = leastValue (1 / (1 + ρ)) 1 0 S := by
    rw [e, orderSum_eq, hB]
  refine ⟨B, B0, eB, fun i => ?_⟩
  -- a little of the plan `i` is mixed in
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, G = fun t => ∑ y,
    (B y + t * (S.menu.law i y ^ (1 / (1 + ρ)) - B y)) ^ (1 + ρ) := ⟨_, rfl⟩
  have hd : HasDerivAt G (∑ y, (1 * (S.menu.law i y ^ (1 / (1 + ρ)) - B y)) * (1 + ρ)
      * (B y + 0 * (S.menu.law i y ^ (1 / (1 + ρ)) - B y)) ^ (1 + ρ - 1)) 0 := by
    rw [hG]
    exact HasDerivAt.fun_sum fun y _ => (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add
      (B y)).rpow_const (Or.inr (by linarith))
  have least : ∀ t, 0 < t → t ≤ 1 → G 0 ≤ G t := fun t t0 t1 => by
    have hq : IsLaw fun k => (1 - t) * p k + t * if k = i then 1 else 0 := by
      refine ⟨fun k => add_nonneg (mul_nonneg (by linarith) (hp.1 k))
        (mul_nonneg t0.le (by split_ifs <;> norm_num)), ?_⟩
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.2]
      simp
    have h := leastValue_le (1 / (1 + ρ)) 1 0 hS hq
    rw [← eB, orderSum_eq] at h
    rw [hG]
    refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
    · simp
    · refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      have e1 : ∀ k, ((1 - t) * p k + t * if k = i then 1 else 0) * S.menu.law k y ^ (1 / (1 + ρ))
          = (1 - t) * (p k * S.menu.law k y ^ (1 / (1 + ρ)))
            + if k = i then t * S.menu.law i y ^ (1 / (1 + ρ)) else 0 := fun k => by
        by_cases hk : k = i
        · simp only [hk, ite_true]
          ring
        · simp only [hk, ite_false]
          ring
      simp only [e1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        ← Finset.mul_sum]
      rw [hB]
      ring
  have h := deriv_nonneg_of_least hd least
  have e2 : ∀ y, 1 * (S.menu.law i y ^ (1 / (1 + ρ)) - B y) * (1 + ρ)
      * (B y + 0 * (S.menu.law i y ^ (1 / (1 + ρ)) - B y)) ^ (1 + ρ - 1)
        = (1 + ρ) * (B y ^ ρ * S.menu.law i y ^ (1 / (1 + ρ)) - B y ^ (1 + ρ)) := fun y => by
    rw [zero_mul, add_zero, add_sub_cancel_left, Real.rpow_add_of_nonneg (B0 y) zero_le_one h0.le,
      Real.rpow_one]
    ring
  simp only [e2, ← Finset.mul_sum, Finset.sum_sub_distrib] at h
  rw [← eB]
  linarith [nonneg_of_mul_nonneg_right h t0]

/-- **the least sum over the outcomes is at most `2^(−ρ X)`**, so power is at most the capacity of
the order `1/(1 + ρ)`.

* `hX`, `h0`, `hr`, `hS`: `GoalFree.MenuAxioms X`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ) X`;
  `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `hr`: after a seen lot it
  takes the mean of order `−ρ`
* `ρ`: the number (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem MenuAxioms.leastValue_le_two_rpow (hX : MenuAxioms X) (h0 : 0 < ρ)
    (hr : AxiomSeenLotMean (-ρ) X) {S : Situation} (hS : S.Ok) :
    leastValue (1 / (1 + ρ)) 1 0 S ≤ (2 : ℝ) ^ (-ρ * X S) := by
  have t0 : 0 < 1 + ρ := by linarith
  obtain ⟨F, hF⟩ : ∃ F, F = leastValue (1 / (1 + ρ)) 1 0 S := ⟨_, rfl⟩
  have F0 : 0 < F := hF ▸ leastValue_pos (one_div_pos.2 t0) zero_le_one 0 hS
  obtain ⟨B, B0, eB, first⟩ := exists_leastFirst h0 hS
  simp only [← hF] at eB first ⊢
  have := nonempty_out hS.menu
  have n0 : (0 : ℝ) < Fintype.card S.Out := Nat.cast_pos.2 Fintype.card_pos
  have main : ∀ s : ℝ, 0 < s → s < 1 → s ^ ρ * F ≤ 2 ^ (-ρ * X S) := fun s s0 s1 => by
    have q0 : ∀ y, 0 ≤ s * (B y ^ (1 + ρ) / F) := fun y =>
      mul_nonneg s0.le (div_nonneg (Real.rpow_nonneg (B0 y) _) F0.le)
    have ε0 : 0 < (1 - s) / Fintype.card S.Out := div_pos (sub_pos.2 s1) n0
    have hQ : ∀ y, 0 < s * (B y ^ (1 + ρ) / F) + (1 - s) / Fintype.card S.Out := fun y =>
      add_pos_of_nonneg_of_pos (q0 y) ε0
    have Q1 : ∑ y, (s * (B y ^ (1 + ρ) / F) + (1 - s) / Fintype.card S.Out) = 1 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, eB, div_self F0.ne',
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ n0.ne']
      ring
    have Fa : 0 < F ^ (ρ / (1 + ρ)) := Real.rpow_pos_of_pos F0 _
    have sa : 0 < s ^ (ρ / (1 + ρ)) := Real.rpow_pos_of_pos s0 _
    have hz : ∀ i, s ^ (ρ / (1 + ρ)) * F ^ (1 / (1 + ρ)) ≤ ∑ y, S.menu.law i y ^ (1 / (1 + ρ))
        * (s * (B y ^ (1 + ρ) / F) + (1 - s) / Fintype.card S.Out) ^ (ρ / (1 + ρ)) := fun i => by
      have e1 : F ^ (1 / (1 + ρ)) = F / F ^ (ρ / (1 + ρ)) := by
        rw [eq_div_iff Fa.ne', ← Real.rpow_add F0, ← add_div, div_self t0.ne', Real.rpow_one]
      have e2 : ∀ y, (s * (B y ^ (1 + ρ) / F)) ^ (ρ / (1 + ρ))
          = s ^ (ρ / (1 + ρ)) * (B y ^ ρ / F ^ (ρ / (1 + ρ))) := fun y => by
        rw [Real.mul_rpow s0.le (div_nonneg (Real.rpow_nonneg (B0 y) _) F0.le),
          Real.div_rpow (Real.rpow_nonneg (B0 y) _) F0.le, ← Real.rpow_mul (B0 y),
          mul_div_cancel₀ _ t0.ne']
      calc s ^ (ρ / (1 + ρ)) * F ^ (1 / (1 + ρ))
          = s ^ (ρ / (1 + ρ)) / F ^ (ρ / (1 + ρ)) * F := by rw [e1]; ring
        _ ≤ s ^ (ρ / (1 + ρ)) / F ^ (ρ / (1 + ρ))
            * ∑ y, B y ^ ρ * S.menu.law i y ^ (1 / (1 + ρ)) :=
            mul_le_mul_of_nonneg_left (first i) (div_pos sa Fa).le
        _ = ∑ y, S.menu.law i y ^ (1 / (1 + ρ)) * (s * (B y ^ (1 + ρ) / F)) ^ (ρ / (1 + ρ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [e2]
            ring
        _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (q0 y) (le_add_of_nonneg_right ε0.le) (div_pos h0 t0).le)
            (Real.rpow_nonneg ((hS.menu i).1 y) _)
    have h := hX.rpow_le h0 hr hS hQ Q1 (mul_pos sa (Real.rpow_pos_of_pos F0 _)) hz
    rwa [Real.mul_rpow sa.le (Real.rpow_nonneg F0.le _), ← Real.rpow_mul s0.le,
      ← Real.rpow_mul F0.le, div_mul_cancel₀ _ t0.ne', one_div_mul_cancel t0.ne',
      Real.rpow_one] at h
  have lim : Tendsto (fun s : ℝ => s ^ ρ * F) (𝓝[<] 1) (𝓝 (1 ^ ρ * F)) :=
    ((Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)).tendsto.mono_left
      nhdsWithin_le_nhds).mul_const F
  rw [Real.one_rpow, one_mul] at lim
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  exact main s hs.1 hs.2

end GoalFree

end SafeAgents
