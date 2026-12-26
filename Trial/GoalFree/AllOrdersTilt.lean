import Trial.GoalFree.AllOrdersParts

/-!
# From a bound on the sums of an order to a bound on power, up to factors

`X` meets the list `MenuAxioms`, with the mean of the order `−ρ < 0` after a seen lot. Let `Q` be a
law on the outcomes of `S` that is nowhere 0, with
`z ≤ ∑_y W_i(y)^(1/(1 + ρ)) Q(y)^(ρ/(1 + ρ))` for every plan `i`.

* `exists_tilt`: each law `W` with this property contains a part, a law `V` times a constant, whose
  ratio to `Q` is bounded by powers of 2, and where the ratio is large, `V` is only a small part of
  `W`.
* `MenuAxioms.core_le`: a bound for `2^(−ρ X S)` from below, with factors that will not matter in
  the end. After `S` a seen lot decides that the human can say one of `2^j` things, more often so
  for larger `j`. In one part of what then happens the outcome `y` comes together with the number
  `j` that makes the ratio `2^(e(y))` up: `j + e(y)` is constant. Such parts can be told in few
  words, so `MenuAxioms.parts_le` applies.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {ρ : ℝ}

/-- **a part of a law with bounded ratios.**

* `[Fintype Ω]`: `Ω` is finite
* `h0`, `hW`, `hQ`, `Q1`: `0 < ρ`; `∀ (y : Ω), 0 ≤ W y`; `∀ (y : Ω), 0 < Q y`; `∑ y, Q y = 1`
* `hJ`: `∀ (y : Ω), 1 ≤ 2 ^ J * Q y`
* `z0`: `0 < z`
* `hz`: `z ≤ ∑ y, W y ^ (1 / (1 + ρ)) * Q y ^ (ρ / (1 + ρ))`
* `Ω`: the outcomes, finitely many (implicit)
* `ρ`: the number that fixes the order (implicit), with `h0`: positive
* `W`: the law, or part of one (implicit), with `hW`: not negative
* `Q`: the law to compare with (implicit), with `hQ`: nowhere 0, `Q1`: of sum 1, `hJ`: at least
  `2^(−J)`
* `J`: the number of doublings (implicit)
* `z`: the bound of the sum (implicit), with `z0`: positive, `hz`: the bound

The result: a law `V` and for each outcome a number `e ≤ J + 1` of doublings, such that `V` is at
most `2^e Q`, and `V` times a constant times `2^(ρ e)` is at most `W`. -/
theorem exists_tilt {Ω : Type} [Fintype Ω] (h0 : 0 < ρ) {W Q : Ω → ℝ} (hW : ∀ y, 0 ≤ W y)
    (hQ : ∀ y, 0 < Q y) (Q1 : ∑ y, Q y = 1) {J : ℕ} (hJ : ∀ y, 1 ≤ 2 ^ J * Q y) {z : ℝ}
    (z0 : 0 < z) (hz : z ≤ ∑ y, W y ^ (1 / (1 + ρ)) * Q y ^ (ρ / (1 + ρ))) :
    ∃ (V : Ω → ℝ) (e : Ω → ℕ), IsLaw V ∧ (∀ y, e y ≤ J + 1) ∧ (∀ y, V y ≤ 2 ^ e y * Q y) ∧
      ∀ y, (z / 2) ^ (1 + ρ) / 2 ^ ρ * V y * ((2 : ℝ) ^ e y) ^ ρ ≤ W y := by
  classical
  have t0 : 0 < 1 + ρ := by linarith
  obtain ⟨u, hu⟩ : ∃ u : Ω → ℝ, u = fun y => W y ^ (1 / (1 + ρ)) * Q y ^ (ρ / (1 + ρ)) := ⟨_, rfl⟩
  have u0 : ∀ y, 0 ≤ u y := fun y => by
    rw [hu]
    exact mul_nonneg (Real.rpow_nonneg (hW y) _) (Real.rpow_nonneg (hQ y).le _)
  have hz' : z ≤ ∑ y, u y := by rw [hu]; exact hz
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ y, u y := ⟨_, rfl⟩
  rw [← hZ] at hz'
  have Z0 : 0 < Z := z0.trans_le hz'
  obtain ⟨G, hG⟩ : ∃ G : Finset Ω, G = Finset.univ.filter fun y => Z * Q y / 2 ≤ u y := ⟨_, rfl⟩
  have mG : ∀ y, y ∈ G ↔ Z * Q y / 2 ≤ u y := fun y => by rw [hG]; simp
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ y ∈ G, u y := ⟨_, rfl⟩
  have T1 : T ≤ Z := by
    rw [hT, hZ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => u0 y
  have T2 : Z / 2 ≤ T := by
    have h1 : ∑ y ∈ Finset.univ.filter (fun y => ¬ Z * Q y / 2 ≤ u y), u y ≤ Z / 2 := by
      calc _ ≤ ∑ y ∈ Finset.univ.filter (fun y => ¬ Z * Q y / 2 ≤ u y), Z / 2 * Q y :=
            Finset.sum_le_sum fun y hy => by
              have := (Finset.mem_filter.1 hy).2
              linarith
        _ ≤ ∑ y, Z / 2 * Q y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ => mul_nonneg (half_pos Z0).le (hQ y).le
        _ = Z / 2 := by rw [← Finset.mul_sum, Q1, mul_one]
    have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun y => Z * Q y / 2 ≤ u y) u
    rw [← hG, ← hT, ← hZ] at h2
    linarith
  have T0 : 0 < T := (half_pos Z0).trans_le T2
  have ex : ∀ y, ∃ e : ℕ, e ≤ J + 1 ∧ (if y ∈ G then u y / T else 0) ≤ 2 ^ e * Q y ∧
      (z / 2) ^ (1 + ρ) / 2 ^ ρ * (if y ∈ G then u y / T else 0) * ((2 : ℝ) ^ e) ^ ρ ≤ W y :=
    fun y => by
      by_cases hy : y ∈ G
      · simp only [hy, ite_true]
        have g := (mG y).1 hy
        have uy : 0 < u y :=
          (by have := mul_pos Z0 (hQ y); linarith : (0 : ℝ) < Z * Q y / 2).trans_le g
        have V0 : 0 < u y / T := div_pos uy T0
        have V1 : u y / T ≤ 1 := (div_le_one T0).2
          (hT ▸ Finset.single_le_sum (fun y _ => u0 y) hy)
        have lo : Q y / 2 ≤ u y / T := by
          rw [le_div_iff₀ T0]
          have := mul_le_mul_of_nonneg_left T1 (hQ y).le
          linarith
        have x1 : 1 ≤ 2 * (u y / T) / Q y := by
          rw [le_div_iff₀ (hQ y)]
          linarith
        obtain ⟨e, e1, e2⟩ := exists_nat_pow_near x1 one_lt_two
        rw [le_div_iff₀ (hQ y)] at e1
        rw [div_lt_iff₀ (hQ y), pow_succ] at e2
        refine ⟨e, ?_, by linarith, ?_⟩
        · by_contra hc
          push Not at hc
          have h1 : (2 : ℝ) ^ (J + 1) ≤ 2 ^ e * 1 := by
            rw [mul_one]
            exact pow_le_pow_right₀ one_le_two hc.le
          have h2 : (2 : ℝ) ^ (J + 1 + 1) ≤ 2 ^ e := pow_le_pow_right₀ one_le_two hc
          have h3 : (2 : ℝ) ^ (J + 1 + 1) * Q y ≤ 2 := by
            have := mul_le_mul_of_nonneg_right h2 (hQ y).le
            linarith
          have h4 : (2 : ℝ) ^ (J + 1 + 1) * Q y = 4 * (2 ^ J * Q y) := by ring
          have := hJ y
          linarith
        · -- the powers
          have e3 : ((2 : ℝ) ^ e) ^ ρ ≤ (2 * (u y / T) / Q y) ^ ρ :=
            Real.rpow_le_rpow (by positivity) ((le_div_iff₀ (hQ y)).2 e1) h0.le
          have c0 : 0 ≤ (z / 2) ^ (1 + ρ) / 2 ^ ρ * (u y / T) := by positivity
          refine (mul_le_mul_of_nonneg_left e3 c0).trans ?_
          have up : u y ^ (1 + ρ) = W y * Q y ^ ρ := by
            rw [hu]
            show (W y ^ (1 / (1 + ρ)) * Q y ^ (ρ / (1 + ρ))) ^ (1 + ρ) = _
            rw [Real.mul_rpow (Real.rpow_nonneg (hW y) _) (Real.rpow_nonneg (hQ y).le _),
              ← Real.rpow_mul (hW y), ← Real.rpow_mul (hQ y).le, one_div_mul_cancel t0.ne',
              div_mul_cancel₀ _ t0.ne', Real.rpow_one]
          have Tp : (z / 2) ^ (1 + ρ) ≤ T ^ (1 + ρ) :=
            Real.rpow_le_rpow (half_pos z0).le (by linarith) t0.le
          have Qρ : 0 < Q y ^ ρ := Real.rpow_pos_of_pos (hQ y) _
          have Tρ : 0 < T ^ (1 + ρ) := Real.rpow_pos_of_pos T0 _
          have e4 : (2 * (u y / T) / Q y) ^ ρ = 2 ^ ρ * (u y / T) ^ ρ / Q y ^ ρ := by
            rw [Real.div_rpow (by positivity) (hQ y).le, Real.mul_rpow two_pos.le V0.le]
          have e5 : (u y / T) * (u y / T) ^ ρ = W y * Q y ^ ρ / T ^ (1 + ρ) := by
            rw [← up, ← Real.div_rpow uy.le T0.le, Real.rpow_add V0, Real.rpow_one]
          have two : (0 : ℝ) < 2 ^ ρ := Real.rpow_pos_of_pos two_pos _
          calc (z / 2) ^ (1 + ρ) / 2 ^ ρ * (u y / T) * (2 * (u y / T) / Q y) ^ ρ
              = (z / 2) ^ (1 + ρ) * ((u y / T) * (u y / T) ^ ρ) / Q y ^ ρ := by
                rw [e4]
                field_simp
            _ = (z / 2) ^ (1 + ρ) / T ^ (1 + ρ) * W y := by
                rw [e5]
                field_simp
            _ ≤ 1 * W y := mul_le_mul_of_nonneg_right ((div_le_one Tρ).2 Tp) (hW y)
            _ = W y := one_mul _
      · simp only [hy, ite_false]
        exact ⟨0, Nat.zero_le _, by simpa using (hQ y).le, by simpa using hW y⟩
  choose e he using ex
  refine ⟨fun y => if y ∈ G then u y / T else 0, e, ⟨fun y => ?_, ?_⟩, fun y => (he y).1,
    fun y => (he y).2.1, fun y => (he y).2.2⟩
  · show 0 ≤ if y ∈ G then u y / T else 0
    split_ifs
    · exact div_nonneg (u0 y) T0.le
    · exact le_rfl
  · show ∑ y, (if y ∈ G then u y / T else 0) = 1
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, ← hT, div_self T0.ne']

/-! ### Parts in which the ratio and a later free choice add up -/

/-- in the part `m` the outcome `y` with the ratio `2^(e(y))` comes together with a free choice
among `2^(E + m − e(y))` things, and there the plan says what it wants to say.

* `Ω`: the outcomes (implicit)
* `E`: a bound of the numbers `e(y)`
* `e`: the number of doublings of the ratio for each outcome
* `g`: what the plan says for each outcome and each size of the free choice
* `m`: the part
* `y`: the outcome

The result is the size of the free choice, as a power of 2, with what is said. -/
def partAt {Ω : Type} (E : ℕ) (e : Ω → ℕ) (g : Ω → ∀ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ)))
    (m : Fin (E + 1)) (y : Ω) : Σ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ)) :=
  ⟨⟨E + m - e y, by omega⟩, g y ⟨E + m - e y, by omega⟩⟩

/-- the parts are different.

* `hy`: `e y ≤ E`
* `h`: `GoalFree.partAt E e g m y = GoalFree.partAt E e g m' y`
* `Ω`: the outcomes (implicit)
* `E`: the bound (implicit)
* `e`: the number of doublings for each outcome (implicit)
* `g`: what the plan says (implicit)
* `y`: the outcome (implicit), with `hy`: its number of doublings is within the bound
* `m`, `m'`: two parts (implicit), with `h`: they agree at `y`

The result is the equation. -/
theorem partAt_inj {Ω : Type} {E : ℕ} {e : Ω → ℕ}
    {g : Ω → ∀ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ))} {y : Ω} (hy : e y ≤ E) {m m' : Fin (E + 1)}
    (h : partAt E e g m y = partAt E e g m' y) : m = m' := by
  have h1 := congrArg (fun w : Σ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ)) => (w.1 : ℕ)) h
  have h2 : E + m - e y = E + m' - e y := h1
  exact Fin.ext (by omega)

open Classical in
/-- **the parts together are a part of the law** of the outcome and what follows it.

* `hy`, `hW`, `hΓ`: `e y ≤ E`; `0 ≤ W y`; `0 < Γ`
* `h`: `c * V y * (2 ^ e y) ^ ρ ≤ W y`
* `ρ`: the number that fixes the order (implicit)
* `Ω`: the outcomes (implicit)
* `W`, `V`: the law and its part (implicit), with `hW`: not negative
* `E`: the bound (implicit)
* `e`: the number of doublings for each outcome (implicit)
* `c`: the constant (implicit)
* `Γ`: the sum of the weights of the sizes (implicit), with `hΓ`: positive
* `g`: what the plan says
* `y`: the outcome (implicit), with `hy`: `e y` is in the bound, `h`: the part of the law
* `w`: the size of the free choice, with what is said

The result is the inequality. -/
theorem sum_parts_le {Ω : Type} {W V : Ω → ℝ} {E : ℕ} {e : Ω → ℕ} {c Γ : ℝ}
    (hΓ : 0 < Γ) (g : Ω → ∀ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ))) {y : Ω}
    (hy : e y ≤ E) (hW : 0 ≤ W y) (h : c * V y * ((2 : ℝ) ^ e y) ^ ρ ≤ W y)
    (w : Σ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ))) :
    ∑ m : Fin (E + 1), c * ((2 : ℝ) ^ (E + m : ℕ)) ^ ρ / Γ
        * (V y * if w = partAt E e g m y then 1 else 0)
      ≤ W y * (((2 : ℝ) ^ (w.1 : ℕ)) ^ ρ / Γ * if w.2 = g y w.1 then 1 else 0) := by
  have r0 : 0 ≤ W y * (((2 : ℝ) ^ (w.1 : ℕ)) ^ ρ / Γ * if w.2 = g y w.1 then 1 else 0) := by
    refine mul_nonneg hW (mul_nonneg (by positivity) ?_)
    split_ifs <;> norm_num
  by_cases hm : ∃ m, w = partAt E e g m y
  · obtain ⟨m, rfl⟩ := hm
    rw [Finset.sum_eq_single m (fun m' _ hn => by
      rw [ite_eq_right fun hc => hn (partAt_inj hy hc).symm, mul_zero, mul_zero]) (by simp),
      ite_eq_left rfl]
    have e1 : (partAt E e g m y).2 = g y (partAt E e g m y).1 := rfl
    rw [ite_eq_left e1, mul_one, mul_one]
    have e2 : ((partAt E e g m y).1 : ℕ) + e y = E + m := by
      show E + m - e y + e y = E + m
      omega
    rw [← e2, pow_add, Real.mul_rpow (by positivity) (by positivity)]
    have p0 : 0 ≤ ((2 : ℝ) ^ ((partAt E e g m y).1 : ℕ)) ^ ρ / Γ := by positivity
    calc _ = c * V y * ((2 : ℝ) ^ e y) ^ ρ
          * (((2 : ℝ) ^ ((partAt E e g m y).1 : ℕ)) ^ ρ / Γ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h p0
  · push Not at hm
    simp only [hm, ite_false, mul_zero, Finset.sum_const_zero]
    exact r0

/-- a small chance of an accepted draw.

* `hx`: `0 ≤ x`
* `x`: the exponent (implicit), with `hx`: not negative

The result is the conjunction of the two bounds. -/
theorem one_sub_half_rpow {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - (1 / 2 : ℝ) ^ x ∧ 1 - (1 / 2 : ℝ) ^ x ≤ x := by
  refine ⟨sub_nonneg.2 (Real.rpow_le_one (by norm_num) (by norm_num) hx), ?_⟩
  have h := Real.add_one_le_exp (Real.log (1 / 2) * x)
  rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div, Real.log_inv] at h
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have := mul_le_mul_of_nonneg_right l hx
  rw [one_div]
  linarith

/-- the reference law for an outcome and what follows it: the size `2^j` of the later choice is
drawn evenly, and then what is said.

* `[Fintype Ω]`: `Ω` is finite
* `Q1`: `∑ y, Q y = 1`
* `Ω`: the outcomes, finitely many (implicit)
* `Q`: the law of the outcome (implicit), with `Q1`: of sum 1
* `E`: the number that bounds the sizes

The result is the equation: it adds up to 1. -/
theorem sum_reference {Ω : Type} [Fintype Ω] {Q : Ω → ℝ} (Q1 : ∑ y, Q y = 1) (E : ℕ) :
    ∑ ω : Ω × (Σ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ))),
      Q ω.1 * ((1 / 2 : ℝ) ^ (ω.2.1 : ℕ) / (2 * E + 1)) = 1 := by
  have n0 : (0 : ℝ) < 2 * E + 1 := by positivity
  have h : ∑ w : (Σ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ))),
      (1 / 2 : ℝ) ^ (w.1 : ℕ) / (2 * E + 1) = 1 := by
    rw [Fintype.sum_sigma]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e : ∀ j : Fin (2 * E + 1), ((2 ^ (j : ℕ) : ℕ) : ℝ) * ((1 / 2 : ℝ) ^ (j : ℕ) / (2 * E + 1))
        = 1 / (2 * E + 1) := fun j => by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, ← mul_pow, mul_one_div_cancel two_ne_zero,
        one_pow]
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel n0.ne'
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, h, mul_one, Q1]

/-- **the core bound.** If every plan of `S` has a sum of at least `z` with the law `Q`, then
`2^(−ρ X S)` is at least a constant times `z^(1 + ρ)`, up to factors that grow like powers of the
number `J` of doublings, and up to the chance `2^(−F)` of a failure.

* `hX`, `h0`, `hr`, `hS`, `hQ`, `Q1`: `GoalFree.MenuAxioms X`; `0 < ρ`; `GoalFree.AxiomSeenLotMean
  (-ρ) X`; `S.Ok`; `∀ (y : S.Out), 0 < Q y`; `∑ y, Q y = 1`
* `hJ`: `∀ (y : S.Out), 1 ≤ 2 ^ J * Q y`
* `z0`: `0 < z`
* `hz`: `∀ (i : S.menu.Opt), z ≤ ∑ y, S.menu.law i y ^ (1 / (1 + ρ)) * Q y ^ (ρ / (1 + ρ))`
* `hF`, `hE`: `0 < F`; `E = J + 1`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `hr`: after a seen lot it
  takes the mean of order `−ρ`
* `ρ`: the number (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `Q`: a law on the outcomes (implicit), with `hQ`: nowhere 0, `Q1`: of sum 1, `hJ`: at least
  `2^(−J)`
* `J`: the number of doublings (implicit)
* `z`: the bound of the sums (implicit), with `z0`: positive, `hz`: the bound for each plan
* `F`: the number of bits of the chance of a failure (implicit), with `hF`: at least 1
* `E`: the bound for the ratios in bits (implicit), with `hE`: what it is

The result is the inequality. -/
theorem MenuAxioms.core_le (hX : MenuAxioms X) (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X)
    {S : Situation} (hS : S.Ok) {Q : S.Out → ℝ} (hQ : ∀ y, 0 < Q y) (Q1 : ∑ y, Q y = 1) {J : ℕ}
    (hJ : ∀ y, 1 ≤ 2 ^ J * Q y) {z : ℝ} (z0 : 0 < z)
    (hz : ∀ i, z ≤ ∑ y, S.menu.law i y ^ (1 / (1 + ρ)) * Q y ^ (ρ / (1 + ρ))) {F : ℕ}
    (hF : 0 < F) {E : ℕ} (hE : E = J + 1) :
    (z / 2) ^ (1 + ρ) / 2 ^ ρ / 4 * (2 * F * (2 * E + 1)) ^ (-ρ)
      ≤ 2 ^ (-ρ * X S) + (1 / 2) ^ F * ∑ j : Fin (2 * E + 1), ((2 : ℝ) ^ (j : ℕ)) ^ ρ := by
  classical
  choose V e hV he hle hcl using fun i => exists_tilt h0 (hS.menu i).1 hQ Q1 hJ z0 (hz i)
  obtain ⟨c, hc⟩ : ∃ c, c = (z / 2) ^ (1 + ρ) / 2 ^ ρ := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = ∑ j : Fin (2 * E + 1), ((2 : ℝ) ^ (j : ℕ)) ^ ρ := ⟨_, rfl⟩
  have Γ0 : 0 < Γ := by
    rw [hΓ]
    exact Finset.sum_pos (fun j _ => by positivity) Finset.univ_nonempty
  simp only [← hc] at hcl
  simp only [← hE] at he
  rw [← hc, ← hΓ]
  have n0 : (0 : ℝ) < 2 * E + 1 := by positivity
  -- the free choice after the situation
  have ne : ∀ j : Fin (2 * E + 1), Nonempty (Fin (2 ^ (j : ℕ))) := fun j => ⟨⟨0, by positivity⟩⟩
  have t0 : ∀ j : Fin (2 * E + 1), 0 < ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ := fun j => by positivity
  have t1 : ∑ j : Fin (2 * E + 1), ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ = 1 := by
    rw [← Finset.sum_div, ← hΓ, div_self Γ0.ne']
  obtain ⟨T, hT⟩ : ∃ T : Situation, T = lot (fun j : Fin (2 * E + 1) =>
    ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ) fun j => freeChoice (Fin (2 ^ (j : ℕ))) := ⟨_, rfl⟩
  have okT : T.Ok := hT ▸ ok_lot t0 t1 fun j => ok_freeChoice (Fin (2 ^ (j : ℕ)))
  have pT : (2 : ℝ) ^ (-ρ * X T) = (2 * E + 1) / Γ := by
    rw [hT, hr _ _ _ t0 t1 fun j => ok_freeChoice (Fin (2 ^ (j : ℕ)))]
    have e1 : ∀ j : Fin (2 * E + 1), ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ
        * 2 ^ (-ρ * X (freeChoice (Fin (2 ^ (j : ℕ))))) = 1 / Γ := fun j => by
      have p0 : (0 : ℝ) < 2 ^ (j : ℕ) := by positivity
      rw [hX.freeChoice_eq, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, two_rpow_mul_logb p0,
        Real.rpow_neg p0.le, div_mul_eq_mul_div, mul_inv_cancel₀ (Real.rpow_pos_of_pos p0 _).ne']
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  subst hT
  -- the parts
  obtain ⟨P, hP⟩ : ∃ P : S.menu.Opt × (S.Out → ∀ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ))) →
      Fin (E + 1) → S.Out × (Σ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ))) → ℝ, P = fun i m ω =>
        V i.1 ω.1 * if ω.2 = partAt E (e i.1) i.2 m ω.1 then 1 else 0 := ⟨_, rfl⟩
  have lawP : ∀ i m, IsLaw (P i m) := fun i m => by
    rw [hP]
    refine ⟨fun ω => mul_nonneg ((hV i.1).1 _) (by split_ifs <;> norm_num), ?_⟩
    rw [Fintype.sum_prod_type]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (hV i.1).2
  have le2 : ∀ (i : S.menu.Opt × (S.Out → ∀ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ))))
      (ω : S.Out × (Σ j : Fin (2 * E + 1), Fin (2 ^ (j : ℕ)))),
      ∑ m : Fin (E + 1), c * ((2 : ℝ) ^ (E + m : ℕ)) ^ ρ / Γ * P i m ω
        ≤ (S.andThen (lot (fun j : Fin (2 * E + 1) => ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ)
          fun j => freeChoice (Fin (2 ^ (j : ℕ))))).menu.law i ω := fun i ω => by
    rw [hP]
    refine (sum_parts_le Γ0 i.2 (he i.1 ω.1) ((hS.menu i.1).1 _) (hcl i.1 ω.1) ω.2).trans
      (le_of_eq ?_)
    show _ = S.menu.law i.1 ω.1 * (((2 : ℝ) ^ (ω.2.1 : ℕ)) ^ ρ / Γ
      * (pickOne (Fin (2 ^ (ω.2.1 : ℕ)))).law (i.2 ω.1 ω.2.1) ω.2.2)
    by_cases h : ω.2.2 = i.2 ω.1 ω.2.1
    · rw [ite_eq_left h, h, pickOne_law_self]
    · rw [ite_eq_right h, pickOne_law_ne h]
  have okA := hS.andThen okT
  -- their chances add up to at most one half
  obtain ⟨q, hq⟩ : ∃ q : Fin (E + 1) → ℝ,
      q = fun m : Fin (E + 1) => c * ((2 : ℝ) ^ (E + (m : ℕ))) ^ ρ / Γ := ⟨_, rfl⟩
  have q0 : ∀ m, 0 < q m := fun m => by
    rw [hq]
    show 0 < c * ((2 : ℝ) ^ (E + m : ℕ)) ^ ρ / Γ
    positivity
  have q1 : ∑ m, q m ≤ 1 := by
    obtain ⟨i⟩ := (S.andThen (lot (fun j : Fin (2 * E + 1) => ((2 : ℝ) ^ (j : ℕ)) ^ ρ / Γ)
      fun j => freeChoice (Fin (2 ^ (j : ℕ))))).menu.ne
    have h : ∑ ω, ∑ m : Fin (E + 1), c * ((2 : ℝ) ^ (E + m : ℕ)) ^ ρ / Γ * P i m ω ≤ 1 :=
      (Finset.sum_le_sum fun ω _ => le2 i ω).trans (le_of_eq (okA.menu i).2)
    rw [Finset.sum_comm] at h
    simp only [← Finset.mul_sum, (lawP i _).2, mul_one] at h
    rw [hq]
    exact h
  -- the draws
  obtain ⟨D, hD⟩ : ∃ D : Fin (E + 1) → ℕ,
      D = fun m : Fin (E + 1) => 2 ^ (E + (m : ℕ)) * (2 * E + 1) := ⟨_, rfl⟩
  have D0 : ∀ m, 0 < D m := fun m => by
    rw [hD]
    show 0 < 2 ^ (E + m : ℕ) * (2 * E + 1)
    positivity
  have D0' : ∀ m, (0 : ℝ) < D m := fun m => Nat.cast_pos.2 (D0 m)
  have eD : ∀ m, (D m : ℝ) = 2 ^ (E + m : ℕ) * (2 * E + 1) := fun m => by
    rw [hD]
    push_cast
    ring
  have fail : ∀ m, (1 - (1 - (1 / 2 : ℝ) ^ (1 / (D m : ℝ)))) ^ (F * D m) = (1 / 2) ^ F :=
      fun m => by
    rw [sub_sub_cancel, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Nat.cast_mul,
      ← Real.rpow_natCast (1 / 2) F]
    congr 1
    field_simp [(D0' m).ne']
  have hR : ∀ i m ω, (1 - (1 / 2 : ℝ) ^ (1 / (D m : ℝ))) * P i m ω
      ≤ Q ω.1 * ((1 / 2 : ℝ) ^ (ω.2.1 : ℕ) / (2 * E + 1)) := fun i m ω => by
    obtain ⟨r0, r1⟩ := one_sub_half_rpow (one_div_pos.2 (D0' m)).le
    rw [hP]
    show _ * (V i.1 ω.1 * if ω.2 = partAt E (e i.1) i.2 m ω.1 then 1 else 0) ≤ _
    by_cases h : ω.2 = partAt E (e i.1) i.2 m ω.1
    · rw [ite_eq_left h, mul_one, h]
      have e2 : ((partAt E (e i.1) i.2 m ω.1).1 : ℕ) + e i.1 ω.1 = E + m := by
        have := he i.1 ω.1
        show E + m - e i.1 ω.1 + e i.1 ω.1 = E + m
        omega
      obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ((partAt E (e i.1) i.2 m ω.1).1 : ℕ) := ⟨_, rfl⟩
      rw [← hj] at e2 ⊢
      calc _ ≤ 1 / (D m : ℝ) * (2 ^ e i.1 ω.1 * Q ω.1) :=
            mul_le_mul r1 (hle i.1 ω.1) ((hV i.1).1 _) (one_div_pos.2 (D0' m)).le
        _ = _ := by
            rw [eD, ← e2, pow_add, one_div_pow]
            field_simp
    · rw [ite_eq_right h, mul_zero, mul_zero]
      have := hQ ω.1
      positivity
  have half : ∑ m, q m / 2 < 1 := by
    rw [← Finset.sum_div]
    linarith
  have f0 : (0 : ℝ) < (1 / 2) ^ F := by positivity
  have f1 : ((1 : ℝ) / 2) ^ F < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hF.ne'
  have key := hX.parts_le h0 hr okA f0 f1 (fun m => half_pos (q0 m)) half lawP (fun i ω => ?_)
    (R := fun ω => Q ω.1 * ((1 / 2 : ℝ) ^ (ω.2.1 : ℕ) / (2 * E + 1))) (fun ω => ?_)
    (sum_reference Q1 E) (fun m => (one_sub_half_rpow (one_div_pos.2 (D0' m)).le).1) hR
    (N := fun m => F * D m) (fun m => Nat.mul_pos hF (D0 m)) fail
  · rw [hX.oneAfterOther _ _ hS okT, mul_add, Real.rpow_add two_pos, pT] at key
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 ^ (-ρ * X S) := ⟨_, rfl⟩
    have x0 : 0 < x := hx ▸ Real.rpow_pos_of_pos two_pos _
    have F0 : (0 : ℝ) < F := Nat.cast_pos.2 hF
    have u0 : (0 : ℝ) < 2 * F * (2 * E + 1) := by positivity
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (2 * F * (2 * E + 1)) ^ (-ρ) := ⟨_, rfl⟩
    have B0 : 0 < B := hB ▸ Real.rpow_pos_of_pos u0 _
    rw [← hx] at key ⊢
    rw [← hB]
    -- one part
    have one : ∀ m, c / 2 / Γ * B ≤ q m / 2 * (((F * D m : ℕ) : ℝ) + 1) ^ (-ρ) := fun m => by
      have p0 : (0 : ℝ) < 2 ^ (E + (m : ℕ)) := by positivity
      have FD : (1 : ℝ) ≤ ((F * D m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hF (D0 m)
      have le : ((F * D m : ℕ) : ℝ) + 1 ≤ 2 * F * (2 * E + 1) * 2 ^ (E + (m : ℕ)) := by
        have e1 : 2 * F * (2 * E + 1) * 2 ^ (E + (m : ℕ)) = 2 * ((F * D m : ℕ) : ℝ) := by
          rw [Nat.cast_mul, eD]
          ring
        rw [e1]
        linarith
      have h := Real.rpow_le_rpow_of_nonpos (by linarith) le (neg_nonpos.2 h0.le)
      rw [Real.mul_rpow u0.le p0.le, ← hB, Real.rpow_neg p0.le] at h
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (half_pos (q0 m)).le)
      have pρ := (Real.rpow_pos_of_pos p0 ρ).ne'
      rw [hq]
      show c / 2 / Γ * B = c * ((2 : ℝ) ^ (E + (m : ℕ))) ^ ρ / Γ / 2
        * (B * (((2 : ℝ) ^ (E + (m : ℕ))) ^ ρ)⁻¹)
      field_simp
    have h := (Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => one m).trans key
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    push_cast at h
    obtain ⟨f, hf⟩ : ∃ f : ℝ, f = (1 / 2) ^ F := ⟨_, rfl⟩
    rw [← hf] at h f0 f1 ⊢
    have h2 : ((E : ℝ) + 1) * (c * B) / 2 ≤ (2 * E + 1) * x + f * Γ := by
      have h3 := mul_le_mul_of_nonneg_right h Γ0.le
      have e1 : ((E : ℝ) + 1) * (c / 2 / Γ * B) * Γ = ((E : ℝ) + 1) * (c * B) / 2 := by field_simp
      have e2 : ((1 - f) * (x * ((2 * E + 1) / Γ)) + f) * Γ
          = (1 - f) * (x * (2 * E + 1)) + f * Γ := by field_simp
      rw [e1, e2] at h3
      have : 0 ≤ f * (x * (2 * E + 1)) := by positivity
      linarith
    have h4 : (2 * (E : ℝ) + 1) * (c / 4 * B) ≤ (2 * E + 1) * (x + f * Γ) := by
      have a1 : 0 ≤ c * B := (mul_pos c0 B0).le
      have a2 : 0 ≤ (E : ℝ) * (f * Γ) := by positivity
      linarith
    exact le_of_mul_le_mul_left h4 n0
  · refine (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right (half_le_self (q0 m).le)
      ((lawP i m).1 ω)).trans ?_
    rw [hq]
    exact le2 i ω
  · exact mul_pos (hQ ω.1) (by positivity)

end GoalFree

end SafeAgents
