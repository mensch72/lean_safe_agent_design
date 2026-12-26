import Trial.GoalFree.Capacity
import Trial.GoalFree.UniqueBelow

/-!
# Power without goals, in bits: means of powers of a ratio of laws (trial, for review)

Klyubin's empowerment is a mean of logarithms of ratios `p_y / q_y`. The coding theorem needs bounds
on the chance that such a ratio is large or small, for many copies of a situation. They come from
means of powers of the ratio, `ratioMean θ p q = ∑_y p_y (p_y / q_y)^θ`, which multiply over copies.
This file has the general part and the bound for large ratios, `BitsSpread.lean` the one for small
ratios. Neither uses an axiom on power.

* `exists_moment`: if the mean of `x` is below `m`, the mean of `2^(θ x)` is at most `2^(θ m)` for
  small `θ > 0`.
* `exists_reference`: for each `τ > 0` there are a law `q`, nowhere 0, and `θ > 0` with
  `ratioMean θ (W_i) q ≤ 2^(θ (E + τ))` for every plan `i`, where `W_i` is its law and `E` Klyubin's
  empowerment. `copies_reference`: for the situation `n` times the same holds with the `n`-th power.
* `tail_le`: the bound on the chance of a large ratio (Markov's inequality).

**Status**: proved with the standard axioms only; no `sorry`. New definition: `ratioMean`, a device
of the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω Ω' ι : Type} [Fintype Ω] [Fintype Ω'] [Fintype ι]

/-! ### Means of powers -/

/-- **a bound on the mean of `x` bounds the mean of `2^(θ x)` for small `θ`.**

* `[Fintype ι]`: `ι` is finite
* `hw`, `h`: `GoalFree.IsLaw w`; `∑ i, w i * x i < m`
* `ι`: the cases, finitely many (implicit)
* `w`: their chances (implicit), with `hw`: a probability law
* `x`: the numbers (implicit)
* `m`: the bound (implicit), with `h`: the mean of `x` is below it

The result is a positive `θ₀` such that the inequality holds for all positive `θ ≤ θ₀`. -/
theorem exists_moment {w x : ι → ℝ} (hw : IsLaw w) {m : ℝ} (h : ∑ i, w i * x i < m) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ →
      ∑ i, w i * (2 : ℝ) ^ (θ * x i) ≤ 2 ^ (θ * m) := by
  have l2 := log_two_pos
  obtain ⟨L, hL⟩ : ∃ L, 1 + ∑ i, |x i| * Real.log 2 = L := ⟨_, rfl⟩
  have pos : ∀ i, 0 ≤ |x i| * Real.log 2 := fun i => mul_nonneg (abs_nonneg _) l2.le
  have L1 : 1 ≤ L := hL ▸ le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => pos i)
  have L0 : 0 < L := one_pos.trans_le L1
  have hx : ∀ i, |x i * Real.log 2| ≤ L := fun i => by
    have := Finset.single_le_sum (f := fun i => |x i| * Real.log 2) (fun i _ => pos i)
      (Finset.mem_univ i)
    rw [abs_mul, abs_of_pos l2]
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, (m - ∑ i, w i * x i) * Real.log 2 = δ := ⟨_, rfl⟩
  have δ0 : 0 < δ := hδ ▸ mul_pos (sub_pos.2 h) l2
  refine ⟨min (1 / L) (δ / L ^ 2), lt_min (by positivity) (by positivity), fun θ t0 ht => ?_⟩
  have t1 : θ * L ≤ 1 := (le_div_iff₀ L0).1 (ht.trans (min_le_left _ _))
  have t2 : θ * L ^ 2 ≤ δ := (le_div_iff₀ (by positivity)).1 (ht.trans (min_le_right _ _))
  have term : ∀ i, (2 : ℝ) ^ (θ * x i) ≤ 1 + θ * Real.log 2 * x i + θ * δ := fun i => by
    have a : |θ * (x i * Real.log 2)| ≤ θ * L := by
      rw [abs_mul, abs_of_pos t0]
      exact mul_le_mul_of_nonneg_left (hx i) t0.le
    have b := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (a.trans t1))).2
    have c : (θ * (x i * Real.log 2)) ^ 2 ≤ θ * δ := by
      rw [← sq_abs]
      calc _ ≤ (θ * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) a 2
        _ = θ * (θ * L ^ 2) := by ring
        _ ≤ θ * δ := mul_le_mul_of_nonneg_left t2 t0.le
    rw [Real.rpow_def_of_pos two_pos, show Real.log 2 * (θ * x i) = θ * (x i * Real.log 2) by ring]
    linarith
  calc ∑ i, w i * (2 : ℝ) ^ (θ * x i) ≤ ∑ i, w i * (1 + θ * Real.log 2 * x i + θ * δ) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (term i) (hw.1 i)
    _ = (∑ i, w i) * (1 + θ * δ) + θ * Real.log 2 * ∑ i, w i * x i := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = Real.log 2 * (θ * m) + 1 := by
        rw [hw.2, ← hδ]
        ring
    _ ≤ 2 ^ (θ * m) := by
        rw [Real.rpow_def_of_pos two_pos]
        exact Real.add_one_le_exp _

/-- **The mean of a power of the ratio of two laws**, under the first law: `∑_y p_y (p_y / q_y)^θ`.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `θ`: the exponent, of either sign
* `p`: the law under which the mean is taken
* `q`: the law that it is compared with

The result is a real. -/
noncomputable def ratioMean (θ : ℝ) (p q : Ω → ℝ) : ℝ := ∑ y, p y * (p y / q y) ^ θ

/-- it is not negative.

* `[Fintype Ω]`: `Ω` is finite
* `hp`, `hq`: `∀ (y : Ω), 0 ≤ p y`; `∀ (y : Ω), 0 ≤ q y`
* `Ω`: the outcomes, finitely many (implicit)
* `θ`: the exponent
* `p`, `q`: the laws (implicit), with `hp`, `hq`: not negative

The result is the inequality. -/
theorem ratioMean_nonneg (θ : ℝ) {p q : Ω → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) :
    0 ≤ ratioMean θ p q :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hp y) (Real.rpow_nonneg (div_nonneg (hp y) (hq y)) θ)

/-- the mean for an outcome followed by another one, whose law may depend on the first.

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hp`, `hq`, `hp'`, `hq'`: `∀ (y : Ω), 0 ≤ p y`; `∀ (y : Ω), 0 ≤ q y`; `∀ (y : Ω) (z : Ω'), 0 ≤ p'
  y z`; `∀ (z : Ω'), 0 ≤ q' z`
* `Ω`, `Ω'`: the outcomes, finitely many (implicit)
* `θ`: the exponent
* `p`, `q`: the laws of the first outcome (implicit), with `hp`, `hq`: not negative
* `p'`: the law of the second one after each first one (implicit), with `hp'`: not negative
* `q'`: the law that it is compared with (implicit), with `hq'`: not negative

The result is the equation. -/
theorem ratioMean_prod (θ : ℝ) {p q : Ω → ℝ} {p' : Ω → Ω' → ℝ} {q' : Ω' → ℝ}
    (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) (hp' : ∀ y z, 0 ≤ p' y z) (hq' : ∀ z, 0 ≤ q' z) :
    ratioMean θ (fun z : Ω × Ω' => p z.1 * p' z.1 z.2) (fun z => q z.1 * q' z.2)
      = ∑ y, p y * (p y / q y) ^ θ * ratioMean θ (p' y) q' := by
  unfold ratioMean
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_div_mul_comm, Real.mul_rpow (div_nonneg (hp y) (hq y)) (div_nonneg (hp' y z) (hq' z))]
  ring

/-- the power of a ratio as a power of 2.

* `hr`: `0 < r`
* `r`: the ratio (implicit), with `hr`: positive
* `θ`: the exponent

The result is the equation. -/
theorem two_rpow_mul_logb {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (2 : ℝ) ^ (θ * Real.logb 2 r) = r ^ θ := by
  rw [mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hr]

/-- a natural power of a power of 2.

* `a`: the exponent
* `n`: the natural power

The result is the equation. -/
theorem two_rpow_pow (a : ℝ) (n : ℕ) : ((2 : ℝ) ^ a) ^ n = 2 ^ (a * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]

/-! ### A reference that no plan exceeds by much -/

/-- if the relative entropy is below `m`, the mean of the `θ`-th power of the ratio is at most
`2^(θ m)` for small `θ`.

* `[Fintype Ω]`: `Ω` is finite
* `hp`, `hq`, `h`: `GoalFree.IsLaw p`; `∀ (y : Ω), 0 < q y`; `GoalFree.relEnt p q < m`
* `Ω`: the outcomes, finitely many (implicit)
* `p`, `q`: the laws (implicit), with `hp`: `p` is a probability law, `hq`: `q` is positive
* `m`: the bound (implicit), with `h`: the relative entropy is below it

The result is a positive `θ₀` such that the inequality holds for all positive `θ ≤ θ₀`. -/
theorem exists_ratioMean {p q : Ω → ℝ} (hp : IsLaw p) (hq : ∀ y, 0 < q y) {m : ℝ}
    (h : relEnt p q < m) :
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ, 0 < θ → θ ≤ θ₀ → ratioMean θ p q ≤ 2 ^ (θ * m) := by
  obtain ⟨θ₀, h0, h1⟩ := exists_moment hp (x := fun y => Real.logb 2 (p y / q y)) h
  refine ⟨θ₀, h0, fun θ t0 t1 => le_trans (le_of_eq ?_) (h1 θ t0 t1)⟩
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases (hp.1 y).eq_or_lt with e | e
  · rw [← e, zero_mul, zero_mul]
  · rw [two_rpow_mul_logb (div_pos e (hq y))]

/-- relative entropy to a larger measure is smaller.

* `[Fintype Ω]`: `Ω` is finite
* `hp`, `hq`, `hc`, `h`: `∀ (y : Ω), 0 ≤ p y`; `∀ (y : Ω), 0 ≤ q y`; `GoalFree.Covers q p`; `∀ (y :
  Ω), q y ≤ q' y`
* `Ω`: the outcomes, finitely many (implicit)
* `p`: the law (implicit), with `hp`: not negative
* `q`, `q'`: the measures (implicit), with `hq`: not negative, `hc`: `q` covers `p`, `h`: `q'` is
  nowhere smaller

The result is the inequality. -/
theorem relEnt_anti {p q q' : Ω → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) (hc : Covers q p)
    (h : ∀ y, q y ≤ q' y) : relEnt p q' ≤ relEnt p q := by
  refine Finset.sum_le_sum fun y _ => ?_
  rcases (hp y).eq_or_lt with e | e
  · rw [← e, zero_mul, zero_mul]
  · have h1 : 0 < q y := (hq y).lt_of_ne fun h' => e.ne' (hc y h'.symm)
    have h2 := h1.trans_le (h y)
    exact mul_le_mul_of_nonneg_left ((Real.logb_le_logb one_lt_two (div_pos e h2)
      (div_pos e h1)).2 (div_le_div_of_nonneg_left e.le h1 (h y))) e.le

/-- **a reference that no plan exceeds by much more than Klyubin's empowerment.** It is the centre
of the menu (`exists_center`), mixed with a small part of the uniform law.

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hτ`: `M.Ok`; `0 < τ`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws
* `τ`: how much more (implicit), with `hτ`: positive

The result is a law `q`, nowhere 0, and an exponent `θ > 0`, such that the mean of the `θ`-th power
of the ratio is at most `2^(θ (E + τ))` for every plan, with `E` Klyubin's empowerment. -/
theorem exists_reference {M : Menu Ω} (hM : M.Ok) {τ : ℝ} (hτ : 0 < τ) :
    ∃ q : Ω → ℝ, (∀ y, 0 < q y) ∧ ∑ y, q y = 1 ∧ ∃ θ : ℝ, 0 < θ ∧
      ∀ i, ratioMean θ (M.law i) q ≤ 2 ^ (θ * (klyubinEmpowerment M + τ)) := by
  obtain ⟨q, hq, hc, hb⟩ := exists_center hM
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, (2 : ℝ) ^ (-(τ / 2)) = c := ⟨_, rfl⟩
  have c0 : 0 < c := hcd ▸ Real.rpow_pos_of_pos two_pos _
  have c1 : c < 1 := hcd ▸ Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have n0 : (0 : ℝ) < Fintype.card Ω := by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => ?_)
    rw [Fintype.card_eq_zero_iff] at h
    have := hq.2
    rw [Finset.univ_eq_empty, Finset.sum_empty] at this
    exact zero_ne_one this
  have u0 : 0 < (1 - c) / Fintype.card Ω := div_pos (sub_pos.2 c1) n0
  have q0 : ∀ y, 0 < c * q y + (1 - c) / Fintype.card Ω := fun y =>
    add_pos_of_nonneg_of_pos (mul_nonneg c0.le (hq.1 y)) u0
  have lt : ∀ i, relEnt (M.law i) (fun y => c * q y + (1 - c) / Fintype.card Ω)
      < klyubinEmpowerment M + τ := fun i => by
    have h1 := relEnt_anti (q := fun y => c * q y) (hM i).1 (fun y => mul_nonneg c0.le (hq.1 y))
      (fun y h => hc i y ((mul_eq_zero.1 h).resolve_left c0.ne'))
      fun y => (le_add_of_nonneg_right u0.le : _ ≤ c * q y + (1 - c) / Fintype.card Ω)
    rw [relEnt_share (hM i).2 (hc i) c0.ne', ← hcd, Real.logb_rpow two_pos (by norm_num)] at h1
    rw [← hcd]
    linarith [hb i]
  choose θ θ0 hθ using fun i => exists_ratioMean (hM i) q0 (lt i)
  obtain ⟨i, hi⟩ := Finite.exists_min θ
  refine ⟨_, q0, ?_, θ i, θ0 i, fun j => hθ j (θ i) (θ0 i) (hi j)⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq.2, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_div_cancel₀ _ n0.ne']
  ring

/-- **the same for the situation `n` times**, one after the other; the plans may look at the earlier
outcomes.

* `hS`, `q0`, `q1`, `b0`: `S.Ok`; `∀ (y : S.Out), 0 < q y`; `∑ y, q y = 1`; `0 ≤ b`
* `h`: `∀ (i : S.menu.Opt), GoalFree.ratioMean θ (S.menu.law i) q ≤ b`
* `S`: the situation (implicit), with `hS`: its laws
* `q`: the reference (implicit), with `q0`: nowhere 0, `q1`: of sum 1
* `θ`: the exponent (implicit)
* `b`: the bound (implicit), with `b0`: not negative, `h`: it holds for every plan
* `n`: how often

The result is a reference for the situation `n` times, with the bound `b^n`. -/
theorem copies_reference {S : Situation} (hS : S.Ok) {q : S.Out → ℝ} (q0 : ∀ y, 0 < q y)
    (q1 : ∑ y, q y = 1) {θ b : ℝ} (b0 : 0 ≤ b) (h : ∀ i, ratioMean θ (S.menu.law i) q ≤ b)
    (n : ℕ) : ∃ Q : (copies S n).Out → ℝ, (∀ z, 0 < Q z) ∧ ∑ z, Q z = 1 ∧
      ∀ i, ratioMean θ ((copies S n).menu.law i) Q ≤ b ^ n := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, fun _ => one_pos, ?_, fun i => ?_⟩
    · show ∑ _ : Unit, (1 : ℝ) = 1
      simp
    · show ∑ _ : Unit, (1 : ℝ) * (1 / 1) ^ θ ≤ b ^ 0
      simp
  | succ n ih =>
    obtain ⟨Q, Q0, Q1, hQ⟩ := ih
    have o := (ok_copies hS n).menu
    refine ⟨fun z : (copies S n).Out × S.Out => Q z.1 * q z.2, fun z => mul_pos (Q0 _) (q0 _), ?_,
      fun (i : (copies S n).menu.Opt × ((copies S n).Out → S.menu.Opt)) => ?_⟩
    · refine (Fintype.sum_prod_type _).trans ?_
      simp only [← Finset.mul_sum, q1, mul_one, Q1]
    · refine (ratioMean_prod θ (p := (copies S n).menu.law i.1) (q := Q)
        (p' := fun z => S.menu.law (i.2 z)) (q' := q) (o i.1).1 (fun z => (Q0 z).le)
        (fun z => (hS.menu (i.2 z)).1) fun y => (q0 y).le).le.trans ?_
      rw [pow_succ]
      refine le_trans (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h (i.2 z))
        (mul_nonneg ((o i.1).1 z) (Real.rpow_nonneg (div_nonneg ((o i.1).1 z) (Q0 z).le) θ))) ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hQ i.1) b0

/-- **the chance that a law exceeds a multiple of the reference** (Markov's inequality).

* `[Fintype Ω]`: `Ω` is finite
* `hp`, `hq`, `hθ`, `ht`: `∀ (y : Ω), 0 ≤ p y`; `∀ (y : Ω), 0 < q y`; `0 < θ`; `0 < t`
* `h`: `GoalFree.ratioMean θ p q ≤ t ^ θ * ε`
* `Ω`: the outcomes, finitely many (implicit)
* `p`: the law (implicit), with `hp`: not negative
* `q`: the reference (implicit), with `hq`: positive
* `θ`: the exponent (implicit), with `hθ`: positive
* `t`: the multiple (implicit), with `ht`: positive
* `ε`: the bound (implicit), with `h`: the mean of the `θ`-th power of the ratio is at most `t^θ ε`

The result is the inequality; the sum runs over the outcomes where `p` exceeds `t q`. -/
theorem tail_le {p q : Ω → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 < q y) {θ : ℝ} (hθ : 0 < θ)
    {t ε : ℝ} (ht : 0 < t) (h : ratioMean θ p q ≤ t ^ θ * ε) :
    ∑ y, (if t * q y < p y then p y else 0) ≤ ε := by
  refine le_of_mul_le_mul_left (le_trans ?_ h) (Real.rpow_pos_of_pos ht θ)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  split_ifs with hy
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ht.le ((le_div_iff₀ (hq y)).2 hy.le) hθ.le) (hp y)
  · rw [mul_zero]
    exact mul_nonneg (hp y) (Real.rpow_nonneg (div_nonneg (hp y) (hq y).le) θ)

end GoalFree

end SafeAgents
