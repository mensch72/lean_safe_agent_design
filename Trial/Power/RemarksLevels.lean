import Trial.Power.WholeCountMean
import Trial.Power.Axioms.Counters

/-!
# Small facts about the closed formulas

This file has no new notion except `evenGain`. It proves short remarks on the formulas for
individual power, for the power of all, and for power over time: numbers of examples, limits, and
changes of units.

* `halls_one`, `halls_two`: the numbers of an example with a hall and its doors.
* `lexPower_ones`, `lexPower_two`, `lexPower_jump`, `lexPower_ten`: the reading that counts goals
  with the capability 1 first. A further goal of this kind outweighs all others, and the metric
  jumps where a capability below 1 goes to 1.
* `levelP_units`: if the individual power is measured in another unit, the exponent over persons
  changes by the inverse factor.
* `capRead_le_meanRead`: for `ζ ≥ 1` the count of a waypoint that averages the wait first is at most
  the count that averages last.
* `levelL_between`, `levelL_tendsto`: with a growing exponent over time only the lowest power that
  can occur matters.
* `evenGain`, `evenGain_iff`, `evenGain_anti`, `evenGain_tendsto`, `evenGain_one`: how much more
  power for each of two persons is worth as much as one bit more for one of them. It is almost half
  a bit for an exponent near 0, about 0.415 bits for the exponent 1, and less for a larger one.
* `levelP_atkinson`: in terms of the numbers `2^I` the power of all is Atkinson's mean with the
  parameter `1 + ξ`.
* `printed_order`: a formula with the exponent `ρ` for chance on top of the exponent `η` for time is
  the one that takes power over time with `η` and then over chance with `ρ η`, up to a factor and a
  constant.
* `cut_example`: means of the order 2 do not commute with a shift.
-/

namespace SafeAgents.Remarks

open Finset Filter Topology WholeCount

/-- **Bounds for a logarithm from whole powers**: if `2^p ≤ x^n ≤ 2^q`, the logarithm of `x` with
the base 2 lies between `p/n` and `q/n`.

* `x`, `hx`: the number, positive
* `n`, `hn`: the exponent of `x`, positive
* `p`, `h1`: the lower exponent of 2
* `q`, `h2`: the upper exponent of 2

The result: both bounds. -/
theorem logb_between {x : ℝ} (hx : 0 < x) {n p q : ℕ} (hn : 0 < n) (h1 : (2 : ℝ) ^ p ≤ x ^ n)
    (h2 : x ^ n ≤ 2 ^ q) : (p : ℝ) / n ≤ Real.logb 2 x ∧ Real.logb 2 x ≤ q / n := by
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have e : Real.logb 2 (x ^ n) = n * Real.logb 2 x := Real.logb_pow 2 x n
  have e2 : ∀ m : ℕ, Real.logb 2 ((2 : ℝ) ^ m) = m := fun m => by
    rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  constructor
  · rw [div_le_iff₀ n0, mul_comm, ← e, ← e2 p]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) h1
  · rw [le_div_iff₀ n0, mul_comm, ← e, ← e2 q]
    exact Real.logb_le_logb_of_le one_lt_two (by positivity) h2

/-- The same for a number that is only known up to bounds.

* `x`: the number (implicit)
* `a`, `ha`, `h1`: the lower bound of `x`, positive
* `b`, `h2`: the upper bound of `x`
* `n`, `hn`: the exponent, positive
* `p`, `h3`: the lower exponent of 2
* `q`, `h4`: the upper exponent of 2

The result: both bounds for the logarithm of `x`. -/
theorem logb_within {x a b : ℝ} (ha : 0 < a) (h1 : a ≤ x) (h2 : x ≤ b) {n p q : ℕ} (hn : 0 < n)
    (h3 : (2 : ℝ) ^ p ≤ a ^ n) (h4 : b ^ n ≤ 2 ^ q) :
    (p : ℝ) / n ≤ Real.logb 2 x ∧ Real.logb 2 x ≤ q / n :=
  logb_between (ha.trans_le h1) hn (h3.trans (pow_le_pow_left₀ ha.le h1 n))
    ((pow_le_pow_left₀ (ha.le.trans h1) h2 n).trans h4)

/-- **The numbers of a hall with two doors**, for `ζ = 2`. A door is passed with the chance 0.9, so
the count is `1 + 0.81 + 0.81`. With one locked door that is passed with the chance 0.1 it is `1 +
0.81 + 0.01`. With a second hall like the first behind one of the doors it is `1 + 0.81 · 2.62 +
0.81`.

The result: the individual power in the three cases is 0.69, 0.43 and 0.99 bits, up to 0.005. -/
theorem halls_one : |levelI 2 2.62 - 0.69| ≤ 0.005 ∧ |levelI 2 1.82 - 0.43| ≤ 0.005 ∧
    |levelI 2 (1 + 0.81 * 2.62 + 0.81) - 0.99| ≤ 0.005 := by
  obtain ⟨a1, a2⟩ := logb_between (x := 2.62) (n := 100) (p := 137) (q := 139) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := logb_between (x := 1.82) (n := 100) (p := 85) (q := 87) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c1, c2⟩ := logb_between (x := 1 + 0.81 * 2.62 + 0.81) (n := 100) (p := 197) (q := 199)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at a1 a2 b1 b2 c1 c2
  unfold levelI
  refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> norm_num <;> linarith

/-- **The numbers of two persons in two such halls**, for the exponent `ξ = 1` over persons.

The result: together they have `−0.31` bits, and `−0.44` bits if one of them has a locked door, up
to 0.005. Two persons who can reach nothing have exactly `−1`. -/
theorem halls_two :
    |levelP 1 (fun _ : Fin 2 => 1) (fun _ => levelI 2 2.62) - -0.31| ≤ 0.005 ∧
    |levelP 1 (fun _ : Fin 2 => 1) (fun h => levelI 2 (![2.62, 1.82] h)) - -0.44| ≤ 0.005 ∧
    levelP 1 (fun _ : Fin 2 => 1) (fun _ => levelI 2 1) = -1 := by
  have hr : ∀ x : ℝ, 0 < x → ∀ a b : ℝ, 0 < a → 0 < b → a ^ 2 * x ≤ 1 → 1 ≤ b ^ 2 * x →
      a ≤ x ^ (-(1 / 2) : ℝ) ∧ x ^ (-(1 / 2) : ℝ) ≤ b := fun x hx a b ha hb h1 h2 => by
    have h3 : 0 < x ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hx _
    have h4 : (x ^ (-(1 / 2) : ℝ)) ^ 2 * x = 1 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
      rw [Real.rpow_neg_one, inv_mul_cancel₀ hx.ne']
    constructor
    · refine le_of_sq_le_sq ?_ h3.le
      exact le_of_mul_le_mul_right (h1.trans_eq h4.symm) hx
    · refine le_of_sq_le_sq ?_ hb.le
      exact le_of_mul_le_mul_right (h4.trans_le h2) hx
  have h1 := hr 2.62 (by norm_num) 0.6178 0.6179 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 := hr 1.82 (by norm_num) 0.7412 0.7413 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [levelP_levelI 2 1 _ (fun _ => 2.62) (by norm_num)]
    obtain ⟨h3, h4⟩ := logb_within (x := lowAgg 2 1 (fun _ : Fin 2 => 1) fun _ => 2.62)
      (a := 1.2356) (b := 1.2358) (n := 200) (p := 61) (q := 63) (by norm_num)
      (by simp only [lowAgg, Fin.sum_univ_two, one_mul]; linarith [h1.1])
      (by simp only [lowAgg, Fin.sum_univ_two, one_mul]; linarith [h1.2])
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at h3 h4
    refine abs_le.2 ⟨?_, ?_⟩ <;> norm_num <;> linarith
  · rw [levelP_levelI 2 1 _ (![2.62, 1.82]) (by intro h; fin_cases h <;> norm_num)]
    obtain ⟨h3, h4⟩ := logb_within (x := lowAgg 2 1 (fun _ : Fin 2 => 1) ![2.62, 1.82])
      (a := 1.3590) (b := 1.3592) (n := 200) (p := 87) (q := 89) (by norm_num)
      (by simp only [lowAgg, Fin.sum_univ_two, one_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]; linarith [h1.1, h2.1])
      (by simp only [lowAgg, Fin.sum_univ_two, one_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]; linarith [h1.2, h2.2])
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at h3 h4
    refine abs_le.2 ⟨?_, ?_⟩ <;> norm_num <;> linarith
  · rw [levelP_levelI 2 1 _ (fun _ => 1) (by norm_num)]
    simp only [lowAgg, Fin.sum_univ_two, one_mul, Real.one_rpow]
    norm_num

/-- The metric `lexPower` lies between the number of goals with the capability 1 and the next
number.

* `m`: the capabilities

The result: both bounds. -/
theorem lexPower_between (m : Multiset ℝ) :
    (lexOnes m : ℝ) ≤ lexPower m ∧ lexPower m < lexOnes m + 1 := by
  have h : 0 ≤ lexSquares m := Multiset.sum_nonneg fun y hy => by
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hy
    exact sq_nonneg x
  have h1 : 0 < 1 + lexSquares m := by linarith
  have h2 : 0 ≤ lexSquares m / (1 + lexSquares m) := div_nonneg h h1.le
  have h3 : lexSquares m / (1 + lexSquares m) < 1 := by rw [div_lt_one h1]; linarith
  constructor <;> unfold lexPower <;> linarith

/-- **One more goal with the capability 1 outweighs all others** for `lexPower`.

* `m`, `m'`: two profiles of capabilities
* `h`: the second one has more goals with the capability 1

The result: the second one has more power. -/
theorem lexPower_ones {m m' : Multiset ℝ} (h : lexOnes m < lexOnes m') :
    lexPower m < lexPower m' := by
  have h1 := (lexPower_between m).2
  have h2 := (lexPower_between m').1
  have h3 : (lexOnes m : ℝ) + 1 ≤ lexOnes m' := by exact_mod_cast h
  linarith

/-- A goal with the capability 1 does not count among the others.

* `s`: the other capabilities

The result is the equation of the two filtered profiles. -/
theorem filter_one (s : Multiset ℝ) : ((1 : ℝ) ::ₘ s).filter (fun x => x ≠ 1) =
    s.filter fun x => x ≠ 1 :=
  Multiset.filter_cons_of_neg s (by simp)

/-- The metric `lexPower` for two goals, one of them with the capability 1.

* `c`: the capability of the other goal

The result is the formula. -/
theorem lexPower_two (c : ℝ) : lexPower {1, c} =
    if c = 1 then 2 else 1 + c ^ 2 / (1 + c ^ 2) := by
  classical
  have h1 : ({1, c} : Multiset ℝ).filter (fun x => x ≠ 1) =
      ({c} : Multiset ℝ).filter fun x => x ≠ 1 := by
    rw [Multiset.insert_eq_cons, filter_one]
  have h2 : ({1, c} : Multiset ℝ).count 1 = ({c} : Multiset ℝ).count 1 + 1 := by
    rw [Multiset.insert_eq_cons, Multiset.count_cons_self]
  unfold lexPower lexSquares lexOnes
  rw [h1, h2, Multiset.filter_singleton, Multiset.count_singleton]
  by_cases h : c = 1
  · simp [h]
  · simp [h, Ne.symm h]

/-- **The metric `lexPower` jumps**: with one goal that holds now and one with a capability that
goes to 1 from below, the metric goes to `3/2`. At 1 it is 2.

The result: the limit and the value. -/
theorem lexPower_jump : Tendsto (fun c : ℝ => lexPower {1, c}) (𝓝[<] 1) (𝓝 (3 / 2)) ∧
    lexPower {1, 1} = 2 := by
  refine ⟨?_, by rw [lexPower_two, ite_eq_left rfl]⟩
  have h0 : Continuous fun c : ℝ => c ^ 2 := continuous_pow 2
  have hc : Continuous fun c : ℝ => 1 + c ^ 2 / (1 + c ^ 2) :=
    continuous_const.add (h0.div (continuous_const.add h0) fun x =>
      (by positivity : (1 : ℝ) + x ^ 2 ≠ 0))
  have h : Tendsto (fun c : ℝ => 1 + c ^ 2 / (1 + c ^ 2)) (𝓝[<] 1) (𝓝 (1 + 1 ^ 2 / (1 + 1 ^ 2))) :=
    (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have e : (1 : ℝ) + 1 ^ 2 / (1 + 1 ^ 2) = 3 / 2 := by norm_num
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [lexPower_two, ite_eq_right (ne_of_lt hc)]

/-- One goal with the capability 1 and ten goals with the capability 0.9.

The result: `1 + 8.1/9.1`. -/
theorem lexPower_ten : lexPower (1 ::ₘ Multiset.replicate 10 0.9) = 1 + 8.1 / 9.1 := by
  classical
  have h1 : (1 ::ₘ Multiset.replicate 10 (0.9 : ℝ)).filter (fun x => x ≠ 1) =
      Multiset.replicate 10 (0.9 : ℝ) := by
    rw [filter_one, Multiset.filter_eq_self]
    intro x hx
    rw [Multiset.eq_of_mem_replicate hx]
    norm_num
  have h2 : (1 ::ₘ Multiset.replicate 10 (0.9 : ℝ)).count 1 = 1 := by
    rw [Multiset.count_cons_self, Multiset.count_replicate, ite_eq_right (by norm_num)]
  unfold lexPower lexSquares lexOnes
  rw [h1, h2, Multiset.map_replicate, Multiset.sum_replicate]
  norm_num

/-- **A change of the unit**: if the individual powers are measured in a unit that is smaller by the
factor `ζ`, the exponent over persons is divided by `ζ`.

* `H`: the persons (implicit)
* `[Fintype H]`: there are finitely many persons
* `ζ`, `hζ`: the factor, not 0
* `ξ`: the exponent over persons
* `ω`: the weight of each person
* `I`: the individual power of each person

The result is the equation of the two powers of all, both in the new unit. -/
theorem levelP_units {H : Type} [Fintype H] {ζ : ℝ} (hζ : ζ ≠ 0) (ξ : ℝ) (ω I : H → ℝ) :
    ζ * levelP ξ ω I = levelP (ξ / ζ) ω fun h => ζ * I h := by
  have h : ∀ h, ξ / ζ * (ζ * I h) = ξ * I h := fun h => by field_simp
  simp only [levelP, h, one_div_div]
  ring

/-- **For `ζ ≥ 1` a waypoint counts at most as much if the wait is averaged before the exponent is
applied** as if it is averaged after it.

* `ζ`, `hζ`: the exponent, at least 1
* `ω`: the rate of discounting (implicit)
* `μ`, `hμ`: the law of the wait

The result is the inequality. -/
theorem capRead_le_meanRead {ζ ω : ℝ} (hζ : 1 ≤ ζ) {μ : Meas ℝ ℝ} (hμ : IsWaitLaw μ) :
    capRead ζ ω μ ≤ meanRead ζ ω μ := by
  have h0 : ∀ d ∈ μ.support, 0 ≤ μ d := fun d _ => hμ.sub.1 d
  have hm : Meas.mass μ = ∑ d ∈ μ.support, μ d := rfl
  have hX : ∀ f : ℝ → ℝ, Meas.expect μ f = ∑ d ∈ μ.support, μ d * f d := fun f => rfl
  have hx : ∀ d, 0 < expFactor ω d := fun d => Real.exp_pos _
  rcases eq_or_lt_of_le (sum_nonneg h0) with h | h
  · have h1 : ∀ d ∈ μ.support, μ d = 0 := (sum_eq_zero_iff_of_nonneg h0).1 h.symm
    have h2 : ∀ f : ℝ → ℝ, Meas.expect μ f = 0 := fun f => by
      rw [hX]; exact sum_eq_zero fun d hd => by rw [h1 d hd, zero_mul]
    rw [capRead, meanRead, h2, h2, mul_zero, Real.zero_rpow (by linarith)]
  · rw [← hm] at h
    have h1 := Real.rpow_arith_mean_le_arith_mean_rpow μ.support (fun d => μ d / Meas.mass μ)
      (expFactor ω) (fun d hd => div_nonneg (h0 d hd) h.le)
      (by rw [← sum_div, ← hm, div_self h.ne']) (fun d _ => (hx d).le) hζ
    have h2 : ∀ f : ℝ → ℝ, ∑ d ∈ μ.support, μ d / Meas.mass μ * f d =
        Meas.expect μ f / Meas.mass μ := fun f => by
      rw [hX, sum_div]; exact sum_congr rfl fun d _ => by ring
    rw [h2, h2 fun d => expFactor ω d ^ ζ, Real.div_rpow (by
      rw [hX]; exact sum_nonneg fun d hd => mul_nonneg (h0 d hd) (hx d).le) h.le,
      div_le_div_iff₀ (Real.rpow_pos_of_pos h _) h] at h1
    rw [capRead, meanRead, Real.rpow_sub_one h.ne', div_mul_eq_mul_div, le_div_iff₀ h]
    linarith

/-- **Power over time and chance is near the lowest power that can occur** if the exponent is large.

* `K`: the cases that can occur (implicit)
* `[Fintype K]`: there are finitely many cases
* `η`, `hη`: the exponent, positive
* `u`, `hu`, `h1`: the weight of each case, positive, and all of them add up to 1
* `p`: the power in each case (implicit)
* `m`, `hm`: a number that is at most the power in each case
* `k`: one of the cases

The result: it is at least `m`, and it exceeds the power in the case `k` by at most `1/η · log₂
(1/u_k)`. -/
theorem levelL_between {K : Type} [Fintype K] {η : ℝ} (hη : 0 < η) {u p : K → ℝ}
    (hu : ∀ k, 0 < u k) (h1 : ∑ k, u k = 1) {m : ℝ} (hm : ∀ k, m ≤ p k) (k : K) :
    m ≤ levelL η (∑ j, u j * (2 : ℝ) ^ (-(η * p j))) ∧
      levelL η (∑ j, u j * (2 : ℝ) ^ (-(η * p j))) ≤ p k + 1 / η * Real.logb 2 (1 / u k) := by
  have hp : ∀ j, 0 < u j * (2 : ℝ) ^ (-(η * p j)) := fun j =>
    mul_pos (hu j) (Real.rpow_pos_of_pos two_pos _)
  have hS : 0 < ∑ j, u j * (2 : ℝ) ^ (-(η * p j)) := sum_pos (fun j _ => hp j) ⟨k, mem_univ k⟩
  have e : ∀ x : ℝ, Real.logb 2 ((2 : ℝ) ^ x) = x := fun x => Real.logb_rpow two_pos (by norm_num)
  have i0 : 0 < 1 / η := one_div_pos.2 hη
  constructor
  · have h2 : ∑ j, u j * (2 : ℝ) ^ (-(η * p j)) ≤ 2 ^ (-(η * m)) := by
      calc _ ≤ ∑ j, u j * (2 : ℝ) ^ (-(η * m)) := sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
              (neg_le_neg (mul_le_mul_of_nonneg_left (hm j) hη.le))) (hu j).le
        _ = _ := by rw [← sum_mul, h1, one_mul]
    have h3 := Real.logb_le_logb_of_le one_lt_two hS h2
    rw [e] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 i0.le
    have h5 : 1 / η * -(η * m) = -m := by field_simp
    unfold levelL
    linarith
  · have h2 := Real.logb_le_logb_of_le one_lt_two (hp k)
      (single_le_sum (f := fun j => u j * (2 : ℝ) ^ (-(η * p j))) (fun j _ => (hp j).le)
        (mem_univ k))
    rw [Real.logb_mul (hu k).ne' (Real.rpow_pos_of_pos two_pos _).ne', e] at h2
    have h4 := mul_le_mul_of_nonneg_left h2 i0.le
    have h5 : 1 / η * (Real.logb 2 (u k) + -(η * p k)) = 1 / η * Real.logb 2 (u k) - p k := by
      field_simp
      ring
    rw [one_div (u k), Real.logb_inv]
    unfold levelL
    linarith

/-- **With a growing exponent only the lowest power that can occur matters.**

* `K`: the cases that can occur (implicit)
* `[Fintype K]`: there are finitely many cases
* `u`, `hu`, `h1`: the weight of each case, positive, and all of them add up to 1
* `p`: the power in each case (implicit)
* `k`, `hk`: a case with the lowest power

The result: the power over time and chance goes to the power in this case if the exponent grows
without bound. -/
theorem levelL_tendsto {K : Type} [Fintype K] {u p : K → ℝ} (hu : ∀ k, 0 < u k)
    (h1 : ∑ k, u k = 1) {k : K} (hk : ∀ j, p k ≤ p j) :
    Tendsto (fun η => levelL η (∑ j, u j * (2 : ℝ) ^ (-(η * p j)))) atTop (𝓝 (p k)) := by
  have h2 : Tendsto (fun η : ℝ => p k + 1 / η * Real.logb 2 (1 / u k)) atTop (𝓝 (p k)) := by
    have := (tendsto_const_nhds (x := p k)).add
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (Real.logb 2 (1 / u k)))
    simpa [one_div] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with η hη using (levelL_between hη hu h1 hk k).1
  · filter_upwards [eventually_gt_atTop 0] with η hη using (levelL_between hη hu h1 hk k).2

/-- **How much more power for each of two persons is worth as much as one bit more for one of
them**, if both have the same power before.

* `ξ`: the exponent over persons

The result is a number of bits. -/
noncomputable def evenGain (ξ : ℝ) : ℝ := -(1 / ξ) * Real.logb 2 ((1 + (2 : ℝ) ^ (-ξ)) / 2)

/-- This is what `evenGain` says.

* `ξ`, `hξ`: the exponent over persons, not 0
* `p`: the power that both have before
* `c`: what each of them gets in addition

The result: the two gains are worth the same if and only if `c` is `evenGain ξ`. -/
theorem evenGain_iff {ξ : ℝ} (hξ : ξ ≠ 0) (p c : ℝ) :
    levelP ξ (fun _ : Fin 2 => 1) (fun _ => p + c) = levelP ξ (fun _ => 1) ![p + 1, p] ↔
      c = evenGain ξ := by
  have h1 : (0 : ℝ) < 1 + 2 ^ (-ξ) := by positivity
  have h2 : ∀ x : ℝ, (0 : ℝ) < 2 ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have e : ∀ x : ℝ, Real.logb 2 ((2 : ℝ) ^ x) = x := fun x => Real.logb_rpow two_pos (by norm_num)
  have l : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one one_lt_two
  have e1 : levelP ξ (fun _ : Fin 2 => 1) (fun _ => p + c) = p + c - 1 / ξ := by
    simp only [levelP, Fin.sum_univ_two, one_mul]
    rw [← two_mul, Real.logb_mul two_ne_zero (h2 _).ne', e, l]
    field_simp
    ring
  have e2 : levelP ξ (fun _ : Fin 2 => 1) ![p + 1, p] =
      p - 1 / ξ * Real.logb 2 (1 + (2 : ℝ) ^ (-ξ)) := by
    simp only [levelP, Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (2 : ℝ) ^ (-(ξ * (p + 1))) + 2 ^ (-(ξ * p)) = 2 ^ (-(ξ * p)) * (1 + 2 ^ (-ξ)) := by
      rw [show -(ξ * (p + 1)) = -(ξ * p) + -ξ by ring, Real.rpow_add two_pos]
      ring
    rw [this, Real.logb_mul (h2 _).ne' h1.ne', e]
    field_simp
    ring
  have e3 : evenGain ξ = 1 / ξ - 1 / ξ * Real.logb 2 (1 + (2 : ℝ) ^ (-ξ)) := by
    rw [evenGain, Real.logb_div h1.ne' two_ne_zero, l]
    ring
  rw [e1, e2, e3]
  constructor <;> intro h <;> linarith

/-- **The larger the exponent, the smaller this gain**: a gain of one person alone is worth less.

* `ξ`, `h`: the smaller exponent, positive
* `ξ'`, `h'`: the larger exponent

The result is the inequality. -/
theorem evenGain_anti {ξ ξ' : ℝ} (h : 0 < ξ) (h' : ξ < ξ') : evenGain ξ' < evenGain ξ := by
  have h2 : ∀ x : ℝ, (0 : ℝ) < 2 ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have k0 : 0 < ξ' := h.trans h'
  have hs : 1 < ξ' / ξ := (one_lt_div h).2 h'
  have hne : (1 : ℝ) ≠ 2 ^ (-ξ) := by
    have := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 h)
    exact this.ne'
  have h3 := (strictConvexOn_rpow hs).2 (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 (h2 (-ξ)).le)
    hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Real.one_rpow] at h3
  have h4 : ((2 : ℝ) ^ (-ξ)) ^ (ξ' / ξ) = 2 ^ (-ξ') := by
    rw [← Real.rpow_mul two_pos.le]
    congr 1
    field_simp
  rw [h4, show 1 / 2 * 1 + 1 / 2 * (2 : ℝ) ^ (-ξ) = (1 + 2 ^ (-ξ)) / 2 by ring,
    show 1 / 2 * 1 + 1 / 2 * (2 : ℝ) ^ (-ξ') = (1 + 2 ^ (-ξ')) / 2 by ring] at h3
  have p1 : 0 < (1 + (2 : ℝ) ^ (-ξ)) / 2 := by have := h2 (-ξ); linarith
  have h5 := Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos p1 _) h3
  rw [Real.logb_rpow_eq_mul_logb_of_pos p1] at h5
  have h6 := mul_lt_mul_of_pos_left h5 (one_div_pos.2 k0)
  have h7 : 1 / ξ' * (ξ' / ξ * Real.logb 2 ((1 + (2 : ℝ) ^ (-ξ)) / 2)) =
      1 / ξ * Real.logb 2 ((1 + (2 : ℝ) ^ (-ξ)) / 2) := by field_simp
  rw [h7] at h6
  unfold evenGain
  linarith

/-- For an exponent that goes to 0 this gain goes to half a bit.

The result is the limit. -/
theorem evenGain_tendsto : Tendsto evenGain (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h1 : HasDerivAt (fun ξ : ℝ => (2 : ℝ) ^ (-ξ)) (-Real.log 2) 0 := by
    have := (hasDerivAt_neg (0 : ℝ)).const_rpow two_pos (a := (2 : ℝ))
    simpa using this
  have h2 : HasDerivAt (fun ξ : ℝ => (1 + (2 : ℝ) ^ (-ξ)) / 2) (-Real.log 2 / 2) 0 := by
    simpa using (h1.const_add 1).div_const 2
  have e0 : (1 + (2 : ℝ) ^ (-(0 : ℝ))) / 2 = 1 := by norm_num
  have h3 : HasDerivAt (fun ξ : ℝ => -Real.logb 2 ((1 + (2 : ℝ) ^ (-ξ)) / 2)) (1 / 2) 0 := by
    have h4 := (h2.log (by rw [e0]; exact one_ne_zero)).div_const (Real.log 2)
    rw [e0] at h4
    have h5 := h4.neg
    have e : -(-Real.log 2 / 2 / 1 / Real.log 2) = 1 / 2 := by field_simp
    rw [e] at h5
    exact h5
  have h4 := (hasDerivAt_iff_tendsto_slope.1 h3).mono_left
    (nhdsWithin_mono 0 fun x hx => Set.mem_compl_singleton_iff.2 (Set.mem_Ioi.1 hx).ne')
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ξ hξ
  rw [slope_def_field, e0, Real.logb_one, evenGain]
  ring

/-- For the exponent 1 this gain is about 0.415 bits.

The result: the bound for the difference. -/
theorem evenGain_one : |evenGain 1 - 0.415| ≤ 0.0005 := by
  have e : evenGain 1 = Real.logb 2 (4 / 3) := by
    rw [evenGain, Real.rpow_neg_one, show (1 + (2 : ℝ)⁻¹) / 2 = (4 / 3)⁻¹ by norm_num,
      Real.logb_inv]
    ring
  have h1 := (logb_between (x := 4 / 3) (n := 200) (p := 83) (q := 84) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).1
  have h2 := (logb_between (x := 4 / 3) (n := 65) (p := 26) (q := 27) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)).2
  norm_num at h1 h2
  rw [e]
  refine abs_le.2 ⟨?_, ?_⟩ <;> norm_num <;> linarith

/-- **The power of all is Atkinson's mean of the numbers `2^I`**, with the parameter `1 + ξ`, if the
weights add up to 1.

* `H`: the persons (implicit)
* `[Fintype H]`: there are finitely many persons
* `ξ`: the exponent over persons
* `ω`, `hω`, `h1`: the weight of each person, not negative, and all of them add up to 1
* `I`: the individual power of each person

The result is the equation. -/
theorem levelP_atkinson {H : Type} [Fintype H] (ξ : ℝ) {ω : H → ℝ} (hω : ∀ h, 0 ≤ ω h)
    (h1 : ∑ h, ω h = 1) (I : H → ℝ) : (2 : ℝ) ^ levelP ξ ω I =
      (∑ h, ω h * ((2 : ℝ) ^ I h) ^ (1 - (1 + ξ))) ^ (1 / (1 - (1 + ξ))) := by
  have h2 : ∀ x : ℝ, (0 : ℝ) < 2 ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have e : ∀ h, ((2 : ℝ) ^ I h) ^ (1 - (1 + ξ)) = 2 ^ (-(ξ * I h)) := fun h => by
    rw [← Real.rpow_mul two_pos.le]
    congr 1
    ring
  have hS : 0 < ∑ h, ω h * (2 : ℝ) ^ (-(ξ * I h)) := by
    obtain ⟨h, -, hh⟩ : ∃ h ∈ univ, ω h ≠ 0 := by
      by_contra hc
      push Not at hc
      rw [sum_eq_zero hc] at h1
      exact zero_ne_one h1
    exact sum_pos' (fun h _ => mul_nonneg (hω h) (h2 _).le)
      ⟨h, mem_univ h, mul_pos (lt_of_le_of_ne (hω h) (Ne.symm hh)) (h2 _)⟩
  simp only [e]
  rw [levelP, mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hS]
  congr 1
  rw [show 1 - (1 + ξ) = -ξ by ring, one_div, one_div, inv_neg]

/-- **An exponent `ρ` on the sums `T_k` is the exponent `ρ η` on the powers.** In each case `k` a
power over time is formed with the exponent `η`, from the number `(1 − g) 2^(−T_k)`. Over the cases
it is then formed with the exponent `ρ η`.

* `K`: the cases that can occur (implicit)
* `[Fintype K]`: there are finitely many cases
* `ρ`, `hρ`: the exponent over chance, not 0
* `η`, `hη`: the exponent over time, not 0
* `g`, `hg`: the discount factor, below 1
* `u`, `hu`: the weight of each case, positive
* `[Nonempty K]`: there is a case
* `T`: the number of each case

The result: up to the factor `1/(ρ η)` and a constant it is `−log₂` of the mean of `2^(−ρ T_k)`. -/
theorem printed_order {K : Type} [Fintype K] {ρ η g : ℝ} (hρ : ρ ≠ 0) (hη : η ≠ 0) (hg : g < 1)
    {u : K → ℝ} (hu : ∀ k, 0 < u k) [Nonempty K] (T : K → ℝ) :
    levelL (ρ * η) (∑ k, u k * (2 : ℝ) ^ (-(ρ * η * levelL η ((1 - g) * 2 ^ (-T k))))) =
      1 / (ρ * η) * -Real.logb 2 (∑ k, u k * (2 : ℝ) ^ (-(ρ * T k))) -
        1 / η * Real.logb 2 (1 - g) := by
  have h2 : ∀ x : ℝ, (0 : ℝ) < 2 ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have g0 : 0 < 1 - g := sub_pos.2 hg
  have e : ∀ k, (2 : ℝ) ^ (-(ρ * η * levelL η ((1 - g) * 2 ^ (-T k)))) =
      2 ^ (ρ * Real.logb 2 (1 - g)) * 2 ^ (-(ρ * T k)) := fun k => by
    rw [levelL, Real.logb_mul g0.ne' (h2 _).ne', Real.logb_rpow two_pos (by norm_num),
      ← Real.rpow_add two_pos]
    congr 1
    field_simp
  have hS : 0 < ∑ k, u k * (2 : ℝ) ^ (-(ρ * T k)) :=
    sum_pos (fun k _ => mul_pos (hu k) (h2 _)) univ_nonempty
  simp only [e, mul_left_comm (u _)]
  rw [← mul_sum, levelL, Real.logb_mul (h2 _).ne' hS.ne', Real.logb_rpow two_pos (by norm_num)]
  field_simp
  ring

/-- **Means of the order 2 do not commute with a shift**: 5 is the mean of the order 2 of 1 and 7.
After a discount by `g` and a shift by `x` this holds only if one of them is 0.

* `x`: the shift
* `g`: the factor

The result: the mean, and the equivalence. -/
theorem cut_example (x g : ℝ) : (1 / 2 : ℝ) * 1 ^ 2 + 1 / 2 * 7 ^ 2 = 5 ^ 2 ∧
    ((1 / 2 : ℝ) * (x + g * 1) ^ 2 + 1 / 2 * (x + g * 7) ^ 2 = (x + g * 5) ^ 2 ↔ x * g = 0) := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> intro h <;> nlinarith

end SafeAgents.Remarks
