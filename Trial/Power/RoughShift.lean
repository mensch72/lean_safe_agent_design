import Mathlib.Analysis.MeanInequalities
import Trial.Power.RoughNumbers

/-!
# Chance that the model puts in the wrong place

`RoughNumbers.lean` treats chances that are wrong by a small factor. This file treats a model that
puts some chance in the wrong place, for example because it misses an outcome altogether. It looks
at the last choice of a play: the person has one own action, and each waypoint `y` has the volume `w
y` and is reached with the chance `q y`. Then the count is `V = 1 + ∑_y w_y^(1−ζ) q_y^ζ`
(`lastCount`) and the individual power is `(1/ζ) log₂ V`. The amount of misplaced chance is `shift q
q' = ∑_y |q_y − q'_y|`.

Is the error in the power bounded by a function of the misplaced chance alone, however many
waypoints there are and whatever their volumes are? This depends on `ζ` and on the volumes that can
occur:

| volumes | such a bound exists just for | theorem |
|---|---|---|
| any positive volumes | `ζ = 1` | `steady_any` |
| every volume is at least 1 | `ζ ≥ 1` | `steady_large` |
| the total volume is at most 1 | `0 < ζ ≤ 1` | `steady_total` |

* The bounds: `shift / ln 2` bits for `ζ ≥ 1` and volumes of at least 1 (`bits_above`), and `W^(1−ζ)
  shift^ζ / (ζ ln 2)` bits for `ζ ≤ 1` and the total volume `W` (`bits_below`).
* The counterexamples: for `ζ < 1` a little chance that is spread over very many waypoints adds as
  much power as one likes (`many_unbounded`); for `ζ > 1` so does a little chance of one waypoint
  with a tiny volume (`tiny_unbounded`).
-/

namespace SafeAgents
namespace Rough

open Finset

variable {Y : Type} [Fintype Y] {ζ : ℝ}

/-- **the count at the last choice of a play**, for one own action: `1 + ∑_y w_y^(1−ζ) q_y^ζ`. The 1
is for the goals that end where the person already is.

* `Y`: the waypoints (implicit)
* `[Fintype Y]`: finitely many waypoints
* `ζ`: how much certainty counts
* `w`: the volumes of the waypoints
* `q`: the chance of each waypoint

The result is a number. -/
noncomputable def lastCount (ζ : ℝ) (w q : Y → ℝ) : ℝ := 1 + ∑ y, termReal ζ (w y) (q y)

/-- **the misplaced chance**: how far two lists of chances are apart in total, `∑_y |q_y − q'_y|`.

* `Y`: the waypoints (implicit)
* `[Fintype Y]`: finitely many waypoints
* `q`: the chance of each waypoint
* `q'`: the chance of each waypoint in the second model

The result is a number between 0 and 2, if both lists have at most the sum 1. -/
noncomputable def shift (q q' : Y → ℝ) : ℝ := ∑ y, |q y - q' y|

/-- the count is at least 1.

* `Y`: the waypoints (implicit)
* `[Fintype Y]`: finitely many waypoints
* `ζ`: how much certainty counts (implicit)
* `w`: the volumes of the waypoints (implicit)
* `q`: the chance of each waypoint (implicit)
* `hw`: `∀ (y : Y), 0 ≤ w y`
* `hq`: `∀ (y : Y), 0 ≤ q y`

The result is the inequality. -/
theorem one_le_lastCount {w q : Y → ℝ} (hw : ∀ y, 0 ≤ w y) (hq : ∀ y, 0 ≤ q y) :
    1 ≤ lastCount ζ w q :=
  le_add_of_nonneg_right (sum_nonneg fun y _ =>
    mul_nonneg (Real.rpow_nonneg (hw y) _) (Real.rpow_nonneg (hq y) _))

/-- the counts differ by no more than the terms do in total.

* `Y`: the waypoints (implicit)
* `[Fintype Y]`: finitely many waypoints
* `ζ`: how much certainty counts (implicit)
* `w`: the volumes of the waypoints (implicit)
* `q`: the chance of each waypoint (implicit)
* `q'`: the chance of each waypoint in the second model (implicit)
* `b`: a bound for each term (implicit)
* `h`: `∀ (y : Y), |termReal ζ (w y) (q y) - termReal ζ (w y) (q' y)| ≤ b y`

The result is the inequality. -/
theorem lastCount_sub_le {w q q' : Y → ℝ} {b : Y → ℝ}
    (h : ∀ y, |termReal ζ (w y) (q y) - termReal ζ (w y) (q' y)| ≤ b y) :
    |lastCount ζ w q - lastCount ζ w q'| ≤ ∑ y, b y := by
  rw [lastCount, lastCount, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => h y)

/-- between 0 and 1 the power with an exponent of at least 1 grows at most `ζ` times as fast as the
number.

* `ζ`: how much certainty counts (implicit)
* `hζ`: `1 ≤ ζ`
* `a`: a number between 0 and 1 (implicit)
* `b`: a second number between 0 and 1 (implicit)
* `ha`: `0 ≤ a`
* `ha'`: `a ≤ 1`
* `hb`: `0 ≤ b`
* `hb'`: `b ≤ 1`

The result is the inequality. -/
theorem rpow_sub_le_above (hζ : 1 ≤ ζ) {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hb' : b ≤ 1) : |a ^ ζ - b ^ ζ| ≤ ζ * |a - b| := by
  have key : ∀ {a b : ℝ}, 0 ≤ b → b ≤ a → a ≤ 1 → a ^ ζ - b ^ ζ ≤ ζ * (a - b) := by
    intro a b hb hab ha
    rcases hb.eq_or_lt with rfl | hb0
    · rw [Real.zero_rpow (by linarith), sub_zero, sub_zero]
      calc a ^ ζ ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge' hab ha zero_le_one hζ
        _ = a := Real.rpow_one a
        _ ≤ ζ * a := le_mul_of_one_le_left hab hζ
    · have ha0 : 0 < a := hb0.trans_le hab
      have h1 := one_add_mul_self_le_rpow_one_add (s := b / a - 1) (p := ζ)
        (by have := div_nonneg hb ha0.le; linarith) hζ
      rw [add_sub_cancel, Real.div_rpow hb ha0.le, le_div_iff₀ (Real.rpow_pos_of_pos ha0 _)] at h1
      have h2 : a ^ ζ = a ^ (ζ - 1) * a := by
        rw [← Real.rpow_add_one ha0.ne', sub_add_cancel]
      have h3 : a ^ (ζ - 1) ≤ 1 := Real.rpow_le_one ha0.le ha (by linarith)
      have h4 : (1 + ζ * (b / a - 1)) * a ^ ζ = a ^ ζ - ζ * (a ^ (ζ - 1) * (a - b)) := by
        rw [h2]
        field_simp
        ring
      have h5 : a ^ (ζ - 1) * (a - b) ≤ 1 * (a - b) :=
        mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 hab)
      rw [h4] at h1
      nlinarith
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h),
      abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb h (by linarith)))]
    exact key hb h ha'
  · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 h),
      abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow ha h (by linarith)))]
    exact key ha h hb'

/-- the power with an exponent of at most 1 of two numbers differs by no more than the power of
their distance.

* `ζ`: how much certainty counts (implicit)
* `h0`: `0 ≤ ζ`
* `h1`: `ζ ≤ 1`
* `a`: a number that is not negative (implicit)
* `b`: a second number that is not negative (implicit)
* `ha`: `0 ≤ a`
* `hb`: `0 ≤ b`

The result is the inequality. -/
theorem rpow_sub_le_below (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ ζ - b ^ ζ| ≤ |a - b| ^ ζ := by
  have key : ∀ {a b : ℝ}, 0 ≤ b → b ≤ a → a ^ ζ - b ^ ζ ≤ (a - b) ^ ζ := by
    intro a b hb hab
    have := Real.rpow_add_le_add_rpow (sub_nonneg.2 hab) hb h0 h1
    rw [sub_add_cancel] at this
    linarith
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hb h h0))]
    exact key hb h
  · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 h),
      abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow ha h h0))]
    exact key ha h

/-- **for `ζ ≥ 1` and volumes of at least 1 the count changes by at most `ζ` times the misplaced
chance.** For `ζ = 1` the volumes do not matter.

* `Y`: the waypoints (implicit)
* `[Fintype Y]`: finitely many waypoints
* `ζ`: how much certainty counts (implicit)
* `hζ`: `1 ≤ ζ`
* `w`: the volumes of the waypoints (implicit)
* `q`: the chance of each waypoint (implicit)
* `q'`: the chance of each waypoint in the second model (implicit)
* `hw`: `∀ (y : Y), 1 ≤ w y ∨ ζ = 1`
* `hw0`: `∀ (y : Y), 0 ≤ w y`
* `hq`: `∀ (y : Y), 0 ≤ q y ∧ q y ≤ 1`
* `hq'`: `∀ (y : Y), 0 ≤ q' y ∧ q' y ≤ 1`

The result is the inequality. -/
theorem shift_above (hζ : 1 ≤ ζ) {w q q' : Y → ℝ} (hw : ∀ y, 1 ≤ w y ∨ ζ = 1)
    (hw0 : ∀ y, 0 ≤ w y) (hq : ∀ y, 0 ≤ q y ∧ q y ≤ 1) (hq' : ∀ y, 0 ≤ q' y ∧ q' y ≤ 1) :
    |lastCount ζ w q - lastCount ζ w q'| ≤ ζ * shift q q' := by
  rw [shift, mul_sum]
  refine lastCount_sub_le fun y => ?_
  have h1 : w y ^ (1 - ζ) ≤ 1 := by
    rcases hw y with h | h
    · exact Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)
    · rw [h, sub_self, Real.rpow_zero]
  rw [termReal, termReal, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hw0 y) _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans
    (rpow_sub_le_above hζ (hq y).1 (hq y).2 (hq' y).1 (hq' y).2)

/-- Hölder's inequality for the count: many waypoints with little volume in total cannot make much
of little chance.

* `Y`: the waypoints (implicit)
* `[Fintype Y]`: finitely many waypoints
* `ζ`: how much certainty counts (implicit)
* `h0`: `0 < ζ`
* `h1`: `ζ ≤ 1`
* `w`: the volumes of the waypoints (implicit)
* `d`: a chance for each waypoint (implicit)
* `hw`: `∀ (y : Y), 0 ≤ w y`
* `hd`: `∀ (y : Y), 0 ≤ d y`

The result is the inequality. -/
theorem sum_term_le (h0 : 0 < ζ) (h1 : ζ ≤ 1) {w d : Y → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hd : ∀ y, 0 ≤ d y) : ∑ y, termReal ζ (w y) (d y) ≤ (∑ y, w y) ^ (1 - ζ) * (∑ y, d y) ^ ζ := by
  rcases h1.eq_or_lt with rfl | h1
  · simp [termReal]
  · have hpq : (1 / (1 - ζ)).HolderConjugate (1 / ζ) := by
      rw [Real.holderConjugate_iff]
      refine ⟨by rw [lt_div_iff₀ (by linarith)]; linarith, ?_⟩
      rw [one_div, one_div, inv_inv, inv_inv]
      ring
    have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ hpq
      (f := fun y => w y ^ (1 - ζ)) (g := fun y => d y ^ ζ)
      (fun y _ => Real.rpow_nonneg (hw y) _) (fun y _ => Real.rpow_nonneg (hd y) _)
    have e1 : ∀ y, (w y ^ (1 - ζ)) ^ (1 / (1 - ζ)) = w y := fun y => by
      rw [← Real.rpow_mul (hw y), mul_one_div_cancel (by linarith), Real.rpow_one]
    have e2 : ∀ y, (d y ^ ζ) ^ (1 / ζ) = d y := fun y => by
      rw [← Real.rpow_mul (hd y), mul_one_div_cancel h0.ne', Real.rpow_one]
    simp only [e1, e2, one_div_one_div] at h
    exact h

/-- **for `ζ ≤ 1` the count changes by at most `W^(1−ζ) shift^ζ`, where `W` is the total volume.**

* `Y`: the waypoints (implicit)
* `[Fintype Y]`: finitely many waypoints
* `ζ`: how much certainty counts (implicit)
* `h0`: `0 < ζ`
* `h1`: `ζ ≤ 1`
* `w`: the volumes of the waypoints (implicit)
* `q`: the chance of each waypoint (implicit)
* `q'`: the chance of each waypoint in the second model (implicit)
* `hw`: `∀ (y : Y), 0 ≤ w y`
* `hq`: `∀ (y : Y), 0 ≤ q y`
* `hq'`: `∀ (y : Y), 0 ≤ q' y`

The result is the inequality. -/
theorem shift_below (h0 : 0 < ζ) (h1 : ζ ≤ 1) {w q q' : Y → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hq : ∀ y, 0 ≤ q y) (hq' : ∀ y, 0 ≤ q' y) :
    |lastCount ζ w q - lastCount ζ w q'| ≤ (∑ y, w y) ^ (1 - ζ) * shift q q' ^ ζ := by
  refine (lastCount_sub_le (b := fun y => termReal ζ (w y) |q y - q' y|) fun y => ?_).trans
    (sum_term_le h0 h1 hw fun y => abs_nonneg _)
  rw [termReal, termReal, ← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hw y) _)]
  exact mul_le_mul_of_nonneg_left (rpow_sub_le_below h0.le h1 (hq y) (hq' y))
    (Real.rpow_nonneg (hw y) _)

/-- two counts of at least 1 that differ by `t` give powers that differ by at most `t / (ζ ln 2)`
bits.

* `ζ`: how much certainty counts (implicit)
* `h0`: `0 < ζ`
* `v`: a count (implicit)
* `v'`: a second count (implicit)
* `hv`: `1 ≤ v`
* `hv'`: `1 ≤ v'`

The result is the inequality. -/
theorem bits_sub_le (h0 : 0 < ζ) {v v' : ℝ} (hv : 1 ≤ v) (hv' : 1 ≤ v') :
    |levelI ζ v - levelI ζ v'| ≤ |v - v'| / (ζ * Real.log 2) := by
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have key : ∀ {v v' : ℝ}, 1 ≤ v' → v' ≤ v → Real.log v - Real.log v' ≤ v - v' := by
    intro v v' hv' h
    have p' : 0 < v' := zero_lt_one.trans_le hv'
    have p : 0 < v := p'.trans_le h
    rw [← Real.log_div p.ne' p'.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos p p')).trans ?_
    rw [div_sub_one p'.ne', div_le_iff₀ p']
    exact le_mul_of_one_le_right (sub_nonneg.2 h) hv'
  have e : levelI ζ v - levelI ζ v' = (Real.log v - Real.log v') / (ζ * Real.log 2) := by
    rw [levelI, levelI, Real.logb, Real.logb]
    field_simp
  rw [e, abs_div, abs_of_pos (mul_pos h0 l2)]
  refine div_le_div_of_nonneg_right ?_ (mul_pos h0 l2).le
  rcases le_total v' v with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2
      (Real.log_le_log (zero_lt_one.trans_le hv') h))]
    exact key hv' h
  · rw [abs_sub_comm, abs_sub_comm v, abs_of_nonneg (sub_nonneg.2 h), abs_of_nonneg (sub_nonneg.2
      (Real.log_le_log (zero_lt_one.trans_le hv) h))]
    exact key hv h

/-- a count above `2^(ζB)` gives more than `B` bits.

* `ζ`: how much certainty counts (implicit)
* `h0`: `0 < ζ`
* `v`: a count (implicit)
* `B`: a number of bits (implicit)
* `hv`: `2 ^ (ζ * B) < v`

The result is the inequality. -/
theorem lt_levelI (h0 : 0 < ζ) {v B : ℝ} (hv : (2 : ℝ) ^ (ζ * B) < v) : B < levelI ζ v := by
  rw [levelI, one_div, lt_inv_mul_iff₀ h0, Real.lt_logb_iff_rpow_lt one_lt_two
    ((Real.rpow_pos_of_pos two_pos _).trans hv)]
  exact hv

/-- **for `ζ < 1` a little chance that is spread evenly over many waypoints gives as much power as
one likes.**

* `ζ`: how much certainty counts (implicit)
* `h0`: `0 < ζ`
* `h1`: `ζ < 1`
* `d`: the amount of chance (implicit)
* `hd`: `0 < d`
* `B`: a number of bits

The result: some number `n` of waypoints of volume 1, each with the chance `d/n`, gives more than
`B` bits. -/
theorem many_unbounded (h0 : 0 < ζ) (h1 : ζ < 1) {d : ℝ} (hd : 0 < d) (B : ℝ) :
    ∃ n : ℕ, 0 < n ∧ B < levelI ζ (lastCount ζ (fun _ : Fin n => 1) fun _ => d / n) := by
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - ζ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hn0⟩ := ((ht.eventually_gt_atTop ((2 : ℝ) ^ (ζ * B) / d ^ ζ)).and
    (Filter.eventually_gt_atTop 0)).exists
  refine ⟨n, hn0, lt_levelI h0 ?_⟩
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have e : lastCount ζ (fun _ : Fin n => (1 : ℝ)) (fun _ => d / n) =
      1 + d ^ ζ * (n : ℝ) ^ (1 - ζ) := by
    rw [lastCount, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, termReal, Real.one_rpow,
      one_mul, Real.div_rpow hd.le n0.le, Real.rpow_sub n0, Real.rpow_one]
    ring
  rw [e]
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos hd _)] at hn
  linarith

/-- **for `ζ > 1` a little chance of one waypoint with a tiny volume gives as much power as one
likes.**

* `ζ`: how much certainty counts (implicit)
* `h1`: `1 < ζ`
* `d`: the amount of chance (implicit)
* `hd`: `0 < d`
* `B`: a number of bits

The result: some volume `t` of at most 1 gives more than `B` bits. -/
theorem tiny_unbounded (h1 : 1 < ζ) {d : ℝ} (hd : 0 < d) (B : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ B < levelI ζ (lastCount ζ (fun _ : Unit => t) fun _ => d) := by
  have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (ζ - 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hn0⟩ := ((ht.eventually_gt_atTop ((2 : ℝ) ^ (ζ * B) / d ^ ζ)).and
    (Filter.eventually_gt_atTop 0)).exists
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  refine ⟨(n : ℝ)⁻¹, inv_pos.2 n0, inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hn0),
    lt_levelI (by linarith) ?_⟩
  have e : lastCount ζ (fun _ : Unit => (n : ℝ)⁻¹) (fun _ => d) =
      1 + (n : ℝ) ^ (ζ - 1) * d ^ ζ := by
    rw [lastCount, Fintype.sum_unique, termReal, Real.inv_rpow n0.le, ← Real.rpow_neg n0.le,
      neg_sub]
  rw [e]
  rw [div_lt_iff₀ (Real.rpow_pos_of_pos hd _)] at hn
  linarith

/-- **The error of the power is bounded by a function of the misplaced chance alone**, for all lists
of waypoints whose volumes are in a class `C`.

* `ζ`: how much certainty counts
* `C`: the class of volumes: a condition on finite lists of volumes

The result is the statement: there is a function `g` such that two models of the last choice, with
the same volumes and with chances of at most 1 in total, give powers that differ by at most
`g(shift)`. -/
def Steady (ζ : ℝ) (C : (Y : Type) → [Fintype Y] → (Y → ℝ) → Prop) : Prop :=
  ∃ g : ℝ → ℝ, ∀ (Y : Type) [Fintype Y] (w q q' : Y → ℝ), C Y w → (∀ y, 0 < w y) →
    (∀ y, 0 ≤ q y) → (∀ y, 0 ≤ q' y) → ∑ y, q y ≤ 1 → ∑ y, q' y ≤ 1 →
      |levelI ζ (lastCount ζ w q) - levelI ζ (lastCount ζ w q')| ≤ g (shift q q')

/-- without any chance to reach a waypoint the count is 1.

* `Y`: the waypoints (implicit)
* `[Fintype Y]`: finitely many waypoints
* `ζ`: how much certainty counts (implicit)
* `h0`: `0 < ζ`
* `w`: the volumes of the waypoints

The result is the equation. -/
theorem lastCount_zero (h0 : 0 < ζ) (w : Y → ℝ) : lastCount ζ w (fun _ => 0) = 1 := by
  simp [lastCount, termReal, Real.zero_rpow h0.ne']

/-- the count 1 is no power at all.

* `ζ`: how much certainty counts

The result: the level is 0. -/
theorem levelI_one (ζ : ℝ) : levelI ζ 1 = 0 := by
  rw [levelI, Real.logb_one, mul_zero]

/-- if the class contains every number of waypoints of volume 1, there is a bound for `ζ ≥ 1` only.

* `ζ`: how much certainty counts (implicit)
* `h0`: `0 < ζ`
* `C`: the class of volumes: a condition on finite lists of volumes (implicit)
* `hC`: `∀ (n : ℕ), 0 < n → C (Fin n) fun x ↦ 1`
* `h`: `Steady ζ C`

The result: `1 ≤ ζ`. -/
theorem steady_above (h0 : 0 < ζ) {C : (Y : Type) → [Fintype Y] → (Y → ℝ) → Prop}
    (hC : ∀ n : ℕ, 0 < n → C (Fin n) fun _ => 1) (h : Steady ζ C) : 1 ≤ ζ := by
  by_contra hlt
  obtain ⟨g, hg⟩ := h
  obtain ⟨n, hn, hB⟩ := many_unbounded h0 (not_le.1 hlt) one_pos (g 1)
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have s1 : ∑ _y : Fin n, (1 : ℝ) / n = 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel n0.ne']
  have hd : shift (fun _ : Fin n => (1 : ℝ) / n) (fun _ => 0) = 1 :=
    (sum_congr rfl fun y _ => by rw [sub_zero, abs_of_pos (one_div_pos.2 n0)]).trans s1
  have := hg (Fin n) (fun _ => 1) (fun _ => 1 / n) (fun _ => 0) (hC n hn) (fun _ => one_pos)
    (fun _ => (one_div_pos.2 n0).le) (fun _ => le_rfl) s1.le (by simp)
  rw [hd, lastCount_zero h0, levelI_one, sub_zero] at this
  exact absurd ((le_abs_self _).trans this) (not_le.2 hB)

/-- if the class contains a single waypoint of any volume up to 1, there is a bound for `ζ ≤ 1`
only.

* `ζ`: how much certainty counts (implicit)
* `C`: the class of volumes: a condition on finite lists of volumes (implicit)
* `hC`: `∀ (t : ℝ), 0 < t → t ≤ 1 → C Unit fun x ↦ t`
* `h`: `Steady ζ C`

The result: `ζ ≤ 1`. -/
theorem steady_below {C : (Y : Type) → [Fintype Y] → (Y → ℝ) → Prop}
    (hC : ∀ t : ℝ, 0 < t → t ≤ 1 → C Unit fun _ => t) (h : Steady ζ C) : ζ ≤ 1 := by
  by_contra hlt
  obtain ⟨g, hg⟩ := h
  obtain ⟨t, h0, h1, hB⟩ := tiny_unbounded (not_le.1 hlt) one_pos (g 1)
  have hd : shift (fun _ : Unit => (1 : ℝ)) (fun _ => 0) = 1 := by simp [shift]
  have := hg Unit (fun _ => t) (fun _ => 1) (fun _ => 0) (hC t h0 h1) (fun _ => h0)
    (fun _ => zero_le_one) (fun _ => le_rfl) (by simp) (by simp)
  rw [hd, lastCount_zero (by linarith), levelI_one, sub_zero] at this
  exact absurd ((le_abs_self _).trans this) (not_le.2 hB)

/-- each of several chances is at most 1.

* `Y`: the waypoints (implicit)
* `[Fintype Y]`: finitely many waypoints
* `q`: the chance of each waypoint (implicit)
* `h0`: `∀ (y : Y), 0 ≤ q y`
* `h1`: `∑ y, q y ≤ 1`
* `y`: a waypoint

The result is the inequality. -/
theorem le_one_of_sum {q : Y → ℝ} (h0 : ∀ y, 0 ≤ q y) (h1 : ∑ y, q y ≤ 1) (y : Y) : q y ≤ 1 :=
  (single_le_sum (fun y _ => h0 y) (mem_univ y)).trans h1

/-- **for `ζ ≥ 1` and volumes of at least 1 the power is wrong by at most `shift / ln 2` bits.** For
`ζ = 1` this holds whatever the volumes are.

* `Y`: the waypoints (implicit)
* `[Fintype Y]`: finitely many waypoints
* `ζ`: how much certainty counts (implicit)
* `hζ`: `1 ≤ ζ`
* `w`: the volumes of the waypoints (implicit)
* `q`: the chance of each waypoint (implicit)
* `q'`: the chance of each waypoint in the second model (implicit)
* `hw`: `∀ (y : Y), 1 ≤ w y ∨ ζ = 1`
* `hw0`: `∀ (y : Y), 0 ≤ w y`
* `hq`: `∀ (y : Y), 0 ≤ q y ∧ q y ≤ 1`
* `hq'`: `∀ (y : Y), 0 ≤ q' y ∧ q' y ≤ 1`

The result is the inequality. -/
theorem bits_above (hζ : 1 ≤ ζ) {w q q' : Y → ℝ} (hw : ∀ y, 1 ≤ w y ∨ ζ = 1)
    (hw0 : ∀ y, 0 ≤ w y) (hq : ∀ y, 0 ≤ q y ∧ q y ≤ 1) (hq' : ∀ y, 0 ≤ q' y ∧ q' y ≤ 1) :
    |levelI ζ (lastCount ζ w q) - levelI ζ (lastCount ζ w q')| ≤ shift q q' / Real.log 2 := by
  have h0 : 0 < ζ := zero_lt_one.trans_le hζ
  refine (bits_sub_le h0 (one_le_lastCount hw0 fun y => (hq y).1)
    (one_le_lastCount hw0 fun y => (hq' y).1)).trans ?_
  rw [← mul_div_mul_left (shift q q') (Real.log 2) h0.ne']
  exact div_le_div_of_nonneg_right (shift_above hζ hw hw0 hq hq')
    (mul_pos h0 (Real.log_pos one_lt_two)).le

/-- **for `ζ ≤ 1` the power is wrong by at most `W^(1−ζ) shift^ζ / (ζ ln 2)` bits, where `W` is the
total volume.**

* `Y`: the waypoints (implicit)
* `[Fintype Y]`: finitely many waypoints
* `ζ`: how much certainty counts (implicit)
* `h0`: `0 < ζ`
* `h1`: `ζ ≤ 1`
* `w`: the volumes of the waypoints (implicit)
* `q`: the chance of each waypoint (implicit)
* `q'`: the chance of each waypoint in the second model (implicit)
* `hw`: `∀ (y : Y), 0 ≤ w y`
* `hq`: `∀ (y : Y), 0 ≤ q y`
* `hq'`: `∀ (y : Y), 0 ≤ q' y`

The result is the inequality. -/
theorem bits_below (h0 : 0 < ζ) (h1 : ζ ≤ 1) {w q q' : Y → ℝ} (hw : ∀ y, 0 ≤ w y)
    (hq : ∀ y, 0 ≤ q y) (hq' : ∀ y, 0 ≤ q' y) :
    |levelI ζ (lastCount ζ w q) - levelI ζ (lastCount ζ w q')| ≤
      (∑ y, w y) ^ (1 - ζ) * shift q q' ^ ζ / (ζ * Real.log 2) :=
  (bits_sub_le h0 (one_le_lastCount hw hq) (one_le_lastCount hw hq')).trans
    (div_le_div_of_nonneg_right (shift_below h0 h1 hw hq hq')
      (mul_pos h0 (Real.log_pos one_lt_two)).le)

/-- **if every volume is at least 1, misplaced chance has a bounded effect just if `ζ ≥ 1`.**

* `ζ`: how much certainty counts (implicit)
* `h0`: `0 < ζ`

The result is the equivalence. -/
theorem steady_large (h0 : 0 < ζ) : Steady ζ (fun Y _ w => ∀ y : Y, 1 ≤ w y) ↔ 1 ≤ ζ := by
  refine ⟨steady_above h0 fun n _ y => le_rfl, fun h => ⟨fun d => d / Real.log 2, ?_⟩⟩
  intro Y _ w q q' hC hw hq hq' s s'
  exact bits_above h (fun y => .inl (hC y)) (fun y => (hw y).le)
    (fun y => ⟨hq y, le_one_of_sum hq s y⟩) fun y => ⟨hq' y, le_one_of_sum hq' s' y⟩

/-- **if the volumes are at most 1 in total, misplaced chance has a bounded effect just if `ζ ≤
1`.**

* `ζ`: how much certainty counts (implicit)
* `h0`: `0 < ζ`

The result is the equivalence. -/
theorem steady_total (h0 : 0 < ζ) : Steady ζ (fun _ _ w => ∑ y, w y ≤ 1) ↔ ζ ≤ 1 := by
  refine ⟨steady_below fun t _ h => by simpa using h,
    fun h => ⟨fun d => d ^ ζ / (ζ * Real.log 2), ?_⟩⟩
  intro Y _ w q q' hC hw hq hq' s s'
  refine (bits_below h0 h (fun y => (hw y).le) hq hq').trans
    (div_le_div_of_nonneg_right ?_ (mul_pos h0 (Real.log_pos one_lt_two)).le)
  exact mul_le_of_le_one_left (Real.rpow_nonneg (sum_nonneg fun y _ => abs_nonneg _) _)
    (Real.rpow_le_one (sum_nonneg fun y _ => (hw y).le) hC (by linarith))

/-- **if all volumes can occur, misplaced chance has a bounded effect just if `ζ = 1`.**

* `ζ`: how much certainty counts (implicit)
* `h0`: `0 < ζ`

The result is the equivalence. -/
theorem steady_any (h0 : 0 < ζ) : Steady ζ (fun _ _ _ => True) ↔ ζ = 1 := by
  refine ⟨fun h => le_antisymm (steady_below (fun _ _ _ => trivial) h)
    (steady_above h0 (fun _ _ => trivial) h), ?_⟩
  rintro rfl
  refine ⟨fun d => d / Real.log 2, ?_⟩
  intro Y _ w q q' _ hw hq hq' s s'
  exact bits_above le_rfl (fun y => .inr rfl) (fun y => (hw y).le)
    (fun y => ⟨hq y, le_one_of_sum hq s y⟩) fun y => ⟨hq' y, le_one_of_sum hq' s' y⟩

end Rough
end SafeAgents
