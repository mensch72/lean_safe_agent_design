import Trial.Power.WideError
import Trial.Power.WideOwnRule
import Trial.Rules.RoughSharp

/-!
# How near the robot's own rule on a grid is to that on a continuum

`WideError.lean` bounds the error of a grid for a given behaviour of the robot. Here the robot
follows the soft rule of its own metric, on the grid with the numbers of the grid and on the
continuum with those of the continuum (`WideLoop.lean`). Then errors in later values change the
behaviour, and the behaviour changes the values before it.

Let the data vary within the cells and between near states by `a`, `s`, `v`, `b` and `t` bits as in
`WideError.lean`, now for each action of the robot (`WideOpen.Varies`), and the values at the end by
`e` bits of power. Let `λ = 1 + 2β max(1, 1/η)`, which is `Rough.pace`, and
`S = a + s + v/ζ + (λ (b + v) + 2t)/η`. If at most `n` moves are left, each person's power, the
power of all and long-term power are off by at most `S (1 + λ + … + λⁿ⁻¹) + λⁿ e` bits
(`MetricPar.gap`; `follows_I_error`, `follows_P_error`, `follows_L_error`), and each probability of
the robot by a factor of at most `2β` times as many bits (`follows_error`).

* The gap is proportional to the size of the cells (`varies_of_dist`, `MetricPar.gap_mul`).
* For `β = 0` it is `n (a + s + v/ζ + (b + v + 2t)/η) + e`, as for a given behaviour
  (`MetricPar.gap_of_beta`).
* For `β > 0` it grows by the factor `λ` with each move. Two hierarchies with slightly different
  data have the same factor (`near_rule_sharp`), and there it cannot be avoided (`bothBounds_iff`).
  Whether the errors of a grid can be as bad is open.

*Why the factor is not larger.* If later values are off by at most `g` bits, the probabilities of
the robot are off by nearly the same factor `2 ^ τ` for all actions, with `|τ| ≤ β g`, and besides
by at most `β g` bits. If all chances rise by the same factor, people have more power, so there is
less powerlessness at present, while the chances of the later powerlessness rise. The two changes
do not add up (`stay_shift`).
-/

namespace SafeAgents

open MeasureTheory Filter Set WideGrid Rough

namespace Rough

/-- A number that agrees with a positive one up to a factor is positive.

* `e`: the error in bits (implicit)
* `x`, `y`: the two numbers (implicit)
* `h`, `hy`: they agree up to a factor, and the second one is positive

The result is an inequality. -/
theorem Upto.pos {e x y : ℝ} (h : Upto e x y) (hy : 0 < y) : 0 < x :=
  pos_of_mul_pos_right (hy.trans_le h.2) (Real.rpow_nonneg zero_le_two _)

/-- The factor `2 ^ τ` changes a number by `|τ|` bits.

* `τ`: the shift in bits
* `x`, `hx`: the number; it is not negative

The result is an equality up to a factor. -/
theorem upto_shift (τ : ℝ) {x : ℝ} (hx : 0 ≤ x) : Upto |τ| (2 ^ τ * x) x := by
  have h := (upto_two_rpow (a := τ) (b := 0) (e := |τ|) (by rw [sub_zero])).const_mul hx
  rwa [Real.rpow_zero, mul_one, mul_comm] at h

/-- A count `1 + ∫ f` if what is added is shifted by the factor `2 ^ c` and the volumes are nearly
the same.

* `Y`, `[MeasurableSpace Y]`: the space
* `μ`, `ν`, `v`, `hv`: the two measures; they agree up to `v` bits
* `f`, `g`: what is added per volume, in the two cases (implicit)
* `c`, `hc`: the shift in bits; it is at most as large as the errors
* `e`: the error in bits (implicit)
* `hf`, `hg`: both are integrable
* `h0`: the second one is not negative
* `h`: what is added is nearly shifted by the factor `2 ^ c`

The result is an equality up to a factor. -/
theorem count_shift {Y : Type*} [MeasurableSpace Y] {μ ν : Measure Y} {f g : Y → ℝ} {c e v : ℝ}
    (hv : NearVol v μ ν) (hf : Integrable f μ) (hg : Integrable g ν) (h0 : ∀ z, 0 ≤ g z)
    (hc : |c| ≤ e + v) (h : ∀ᵐ z ∂μ, Upto e (f z) (2 ^ c * g z)) :
    Upto (e + v) (1 + ∫ z, f z ∂μ) (2 ^ c * (1 + ∫ z, g z ∂ν)) := by
  rw [mul_add, mul_one, ← integral_const_mul]
  refine Upto.add ?_ (upto_integral_vol hv hf (hg.const_mul _)
    (fun z => mul_nonneg (Real.rpow_nonneg zero_le_two _) (h0 z)) h)
  have h2 := upto_two_rpow (a := 0) (b := c) (e := e + v) (by rwa [zero_sub, abs_neg])
  rwa [Real.rpow_zero] at h2

/-- A product if the first factor is shifted by `2 ^ τ` and the second one the other way.

* `p`, `p'`, `j`, `j'`: the factors of the two products (implicit)
* `τ`: the shift in bits (implicit)
* `x`, `k`: the errors of the two factors in bits (implicit)
* `hp`, `hj`: two of the factors are not negative
* `h`, `h2`: the first factor is nearly shifted by `2 ^ τ`, and the second one by `2 ^ (−τ)`

The result is an equality up to a factor. -/
theorem upto_shift_mul {p p' j j' τ x k : ℝ} (hp : 0 ≤ p) (hj : 0 ≤ j')
    (h : Upto x p' (2 ^ τ * p)) (h2 : Upto k (2 ^ τ * j') j) : Upto (x + k) (p' * j') (p * j) := by
  have h3 := h.const_mul hj
  rw [show j' * (2 ^ τ * p) = p * (2 ^ τ * j') by ring, mul_comm j'] at h3
  exact h3.trans (h2.const_mul hp)

/-- **The present and the later powerlessness if all chances are shifted by the factor `2 ^ τ`.**
The present powerlessness `l` is shifted by `2 ^ (−η τ)`, since more chances mean more power; the
later one, `w`, is not shifted. So the two together differ by `|1 − η| |τ|` bits at the present and
by `|τ|` bits later, besides their own errors.

* `ω`: the discount rate (implicit)
* `t`: the error of the durations in bits (implicit)
* `d`, `d'`: the two durations (implicit)
* `η`: the exponent for long-term power (implicit)
* `l`, `l'`: the present powerlessness in the two cases (implicit)
* `w`, `w'`: the later powerlessness in the two cases (implicit)
* `τ`: the shift of the chances in bits (implicit)
* `e`: the error in bits (implicit)
* `f`: the error of the later powerlessness in bits (implicit)
* `k`, `h3`, `h4`: a bound of the errors of the two parts in bits
* `hd`, `h0`: the durations are nearly the same, and the second one is not negative
* `hω`: the discount rate is positive
* `hl`, `hl'`, `hw`, `hw'`: the numbers are not negative
* `h1`, `h2`: the present powerlessness is nearly shifted by `2 ^ (−η τ)`, and the later one is
  nearly the same

The result is an equality up to a factor. -/
theorem stay_shift {ω t d d' η l l' w w' τ e f k : ℝ} (hd : NearDur ω t d' d) (hω : 0 < ω)
    (h0 : 0 ≤ d) (hl : 0 ≤ l) (hl' : 0 ≤ l') (hw : 0 ≤ w) (hw' : 0 ≤ w')
    (h1 : Upto e l' (2 ^ (-(η * τ)) * l)) (h2 : Upto f w' w) (h3 : e + |1 - η| * |τ| ≤ k)
    (h4 : f + |τ| ≤ k) : Upto (t + k) (2 ^ τ * (stayExp ω d' * l' + expFactor ω d' * w'))
      (stayExp ω d * l + expFactor ω d * w) := by
  have p := Real.rpow_pos_of_pos (two_pos (α := ℝ)) τ
  refine ((hd.stay hω hl' hw').const_mul p.le).trans ?_
  rw [show 2 ^ τ * (stayExp ω d * l' + expFactor ω d * w') =
    stayExp ω d * (2 ^ τ * l') + expFactor ω d * (2 ^ τ * w') by ring]
  have h5 : Upto (|1 - η| * |τ|) (2 ^ τ * (2 ^ (-(η * τ)) * l)) l := by
    rw [← mul_assoc, ← Real.rpow_add two_pos, show τ + -(η * τ) = (1 - η) * τ by ring, ← abs_mul]
    exact upto_shift _ hl
  exact ((((h1.const_mul p.le).trans h5).mono (mul_nonneg p.le hl') hl h3).const_mul
    (stayExp_nonneg hω h0)).add ((((upto_shift τ hw').trans h2).mono (mul_nonneg p.le hw') hw
      (by linarith)).const_mul (expFactor_pos _ _).le)

/-- What errors grow to over `n` moves if they feed back: `S (1 + θ + … + θⁿ⁻¹) + θⁿ e`, for an
error `S` of each move and an error `e` at the end.

* `θ`: the factor per move
* `S`: the error that each move adds
* `e`: the error in bits
* `n`: the number of moves

The result is a real. -/
def feed (θ S e : ℝ) (n : ℕ) : ℝ := S * ∑ i ∈ Finset.range n, θ ^ i + θ ^ n * e

/-- Without a move there is only the error at the end.

* `θ`: the factor per move
* `S`: the error that each move adds
* `e`: the error in bits

The result is an equality. -/
theorem feed_zero (θ S e : ℝ) : feed θ S e 0 = e := by
  simp [feed]

/-- One more move multiplies the error so far and adds its own.

* `θ`, `S`, `e`, `n`: as in `feed`

The result is an equality. -/
theorem feed_succ (θ S e : ℝ) (n : ℕ) : feed θ S e (n + 1) = θ * feed θ S e n + S := by
  rw [feed, feed, geom_sum_succ]
  ring

/-- Without feedback the errors add up.

* `S`: the error that each move adds
* `e`: the error in bits
* `n`: the number of moves

The result is an equality. -/
theorem feed_one (S e : ℝ) (n : ℕ) : feed 1 S e n = n * S + e := by
  simp [feed, mul_comm]

/-- The errors are not negative.

* `θ`, `S`, `e`, `n`: as in `feed`
* `hθ`, `hS`: both are not negative
* `he`: where the model ends, the powers at near states differ by at most `e` bits

The result is an inequality. -/
theorem feed_nonneg {θ S e : ℝ} (hθ : 0 ≤ θ) (hS : 0 ≤ S) (he : 0 ≤ e) (n : ℕ) :
    0 ≤ feed θ S e n :=
  add_nonneg (mul_nonneg hS (Finset.sum_nonneg fun _ _ => pow_nonneg hθ _))
    (mul_nonneg (pow_nonneg hθ _) he)

/-- The errors grow with the number of moves.

* `θ`: the factor per move (implicit)
* `S`: the error that each move adds (implicit)
* `e`: the error in bits (implicit)
* `hθ`: the factor is at least 1
* `hS`: the error of a move is not negative
* `he`: where the model ends, the powers at near states differ by at most `e` bits

The result is a monotonicity. -/
theorem feed_mono {θ S e : ℝ} (hθ : 1 ≤ θ) (hS : 0 ≤ S) (he : 0 ≤ e) : Monotone (feed θ S e) :=
  monotone_nat_of_le_succ fun n => by
    rw [feed_succ]
    exact (le_mul_of_one_le_left (feed_nonneg (zero_le_one.trans hθ) hS he n) hθ).trans
      (le_add_of_nonneg_right hS)

/-- The two parts of a shift add up to `2 max(η, 1)` times its size.

* `η`: the exponent for long-term power (implicit)
* `x`, `y`, `hx`, `hy`: a bound of the shift, and its size; the bound is not negative
* `g`: the error of the later numbers in bits (implicit)

The result is a pair of inequalities. -/
theorem shift_parts {η x g y : ℝ} (hx : 0 ≤ x) (hy : y ≤ x) :
    η * (x + g) + |1 - η| * y ≤ η * g + (2 * max η 1 - 1) * x ∧
      η * g + y ≤ η * g + (2 * max η 1 - 1) * x := by
  have h1 := mul_le_mul_of_nonneg_left hy (abs_nonneg (1 - η))
  rcases le_total η 1 with h | h
  · rw [max_eq_right h]
    rw [abs_of_nonneg (sub_nonneg.2 h)] at h1 ⊢
    constructor <;> nlinarith
  · rw [max_eq_left h]
    rw [abs_of_nonpos (sub_nonpos.2 h)] at h1 ⊢
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h) hx]

/-- The factor per move of `near_rule_sharp`, times `η`.

* `m`: the parameters of the metric (implicit)
* `hη`: `η` is positive

The result is an equality. -/
theorem mul_pace {m : MetricPar} (hη : 0 < m.η) :
    m.η * pace m = m.η + 2 * max m.η 1 * m.β := by
  have h : m.η * max 1 (1 / m.η) = max m.η 1 := by
    rw [mul_max_of_nonneg _ _ hη.le, mul_one, mul_one_div_cancel hη.ne']
  rw [pace, mul_add, mul_one, ← h]
  ring

end Rough

namespace MetricPar

/-- **The gap in bits** between a grid and the continuum if at most `n` moves are left and the robot
follows its own rule: `S (1 + θ + … + θⁿ⁻¹) + θⁿ e` with `θ = 1 + 2β max(1, 1/η)` and
`S = a + s + v/ζ + (θ (b + v) + 2t)/η`.

* `m`: the parameters of the metric
* `a`, `s`, `v`, `b`, `t`: how many bits the data vary by, as in `WideOpen.Varies`
* `e`: by how many bits the values at the end differ
* `n`: the number of moves that are left

The result is a real. -/
noncomputable def gap (m : MetricPar) (a s v b t e : ℝ) (n : ℕ) : ℝ :=
  feed (pace m) (a + s + v / m.ζ + (pace m * (b + v) + 2 * t) / m.η) e n

/-- If the robot's rule does not react (`β = 0`), the gap is the one of a given forecast:
`a + s + v/ζ + (b + v + 2t)/η` bits for each move.

* `m`, `a`, `s`, `v`, `b`, `t`, `e`, `n`: as in `gap`
* `h`: the robot's rule does not react to values

The result is an equality. -/
theorem gap_of_beta {m : MetricPar} (h : m.β = 0) (a s v b t e : ℝ) (n : ℕ) :
    m.gap a s v b t e n = n * (a + s + v / m.ζ + (b + v + 2 * t) / m.η) + e := by
  have h2 : pace m = 1 := by rw [pace, h, mul_zero, zero_mul, add_zero]
  rw [MetricPar.gap, h2, feed_one, one_mul]

/-- **The gap is proportional to the variation of the data within the cells.**

* `m`, `a`, `s`, `v`, `b`, `t`, `e`, `n`: as in `gap`
* `δ`: the factor

The result is an equality. -/
theorem gap_mul (m : MetricPar) (δ a s v b t e : ℝ) (n : ℕ) :
    m.gap (a * δ) (s * δ) (v * δ) (b * δ) (t * δ) (e * δ) n = m.gap a s v b t e n * δ := by
  rw [MetricPar.gap, MetricPar.gap, feed, feed]
  ring

end MetricPar

namespace WideOpen

variable {H A Ar J S Y : Type} [MeasurableSpace Y] {O : WideOpen H A Ar J S Y} [Fintype Ar]

/-- **How much the data vary within the cells of a grid and between near states**, in bits, for each
action of the robot. In `near x' x` the state `x'` is the one on the grid and `x` the one on the
continuum.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot
* `r`: the grid: each landing is replaced by the point of its cell
* `near`: which states of the grid are near to which states of the continuum
* `ω`: the discount rate for which the durations are compared
* `a`, `s`, `v`, `b`, `t`: how many bits the data vary by: the densities for people with the landing
  and with the start, the volumes and the densities for the robot with the start, and the durations

The result is a proposition, the conjunction of the fields. -/
structure Varies (O : WideOpen H A Ar J S Y) (r : SimpleFunc Y Y) (near : S → S → Prop)
    (ω a s v b t : ℝ) : Prop where
  /-- the bounds are not negative -/
  land_nonneg : 0 ≤ a
  /-- the bounds are not negative -/
  start_nonneg : 0 ≤ s
  /-- the bounds are not negative -/
  vol_nonneg : 0 ≤ v
  /-- the bounds are not negative -/
  act_nonneg : 0 ≤ b
  /-- the bounds are not negative -/
  dur_nonneg : 0 ≤ t
  /-- each state is near itself -/
  refl : ∀ x, near x x
  /-- near states lead to near states if the grid lands at the point of the cell -/
  step : ∀ {x' x}, near x' x → ∀ z, near (O.next x' (r z)) (O.next x z)
  /-- near states have the same rank -/
  rank_eq : ∀ {x' x}, near x' x → O.rank x' = O.rank x
  /-- the model ends at both of two near states or at none -/
  end_iff : ∀ {x' x}, near x' x → (x' ∈ O.terminal ↔ x ∈ O.terminal)
  /-- the density of what people can reach varies by at most `a` bits with the landing -/
  land : ∀ h o j c x z z', r z = r z' → O.aimIf h o j c x z ≤ 2 ^ a * O.aimIf h o j c x z'
  /-- and by at most `s` bits with the start -/
  start : ∀ {x' x}, near x' x → x ∉ O.terminal → ∀ h o j c y,
    Upto s (O.aimIf h o j c x' y) (O.aimIf h o j c x y)
  /-- the volumes vary by at most `v` bits with the start -/
  vol : ∀ {x' x}, near x' x → x ∉ O.terminal → NearVol v (O.vol x') (O.vol x)
  /-- the density of where the robot's actions lead varies by at most `b` bits with the start -/
  act : ∀ {x' x}, near x' x → x ∉ O.terminal → ∀ c y, Upto b (O.move c x' y) (O.move c x y)
  /-- the durations vary by at most `t` bits with the landing -/
  dur_land : ∀ c x y, NearDur ω t (O.dur c x (r y)) (O.dur c x y)
  /-- the durations vary by at most `t` bits with the start -/
  dur_start : ∀ {x' x}, near x' x → ∀ c y, NearDur ω t (O.dur c x' y) (O.dur c x y)

variable {r : SimpleFunc Y Y} {near : S → S → Prop} {ω a s v b t : ℝ} {m : MetricPar} {x' x : S}

omit [Fintype Ar] in
/-- The grid keeps the rank.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `r`, `near`, `ω`, `a`, `s`, `v`, `b`,
  `t`: as in `Varies`
* `hv`: how much the data vary

The result is that the grid keeps the rank. -/
theorem Varies.keeps (hv : O.Varies r near ω a s v b t) : O.Keeps r :=
  fun x z => hv.rank_eq (hv.step (hv.refl x) z)

omit [Fintype Ar] in
/-- The rank after a landing is the same from near states.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot (implicit)
* `r`: the grid (implicit)
* `near`: which states are near to each other (implicit)
* `ω`, `a`, `s`, `v`, `b`, `t`, `hv`: the data vary by at most as many bits as in `Varies`
* `x'`, `hn`: the state of the grid; it is near to `x`
* `x`: the state (implicit)
* `z`: the landing

The result is an equality. -/
theorem Varies.rank_next (hv : O.Varies r near ω a s v b t) (hn : near x' x) (z : Y) :
    O.rank (O.next x' (r z)) = O.rank (O.next x z) := hv.rank_eq (hv.step hn z)

variable [Fintype A]

/-- What a landing adds per volume if the robot's probabilities are nearly shifted by the factor
`2 ^ τ` and the densities are nearly the same.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `m`: the parameters of the metric (implicit)
* `x'`, `x`, `y`: the two starts and the landing (implicit)
* `[Fintype A]`: finitely many own actions
* `hO`: the conditions at each state, whatever the robot does
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `haim`: the densities are not negative
* `q`, `q'`, `h0`, `h1`, `h0'`, `h1'`: the probabilities of the robot's actions in the two cases
* `d`, `hx`: the densities at the two starts agree up to `d` bits
* `e`, `τ`, `hq`: they are nearly shifted by `2 ^ τ`, up to `e` bits
* `h`: the player

The result is an equality up to a factor. -/
theorem densAt_shift (hO : O.Fits) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (haim : ∀ h o j c x y, 0 ≤ O.aimIf h o j c x y) {q q' : Ar → ℝ} (h0 : ∀ c, 0 ≤ q c)
    (h1 : ∑ c, q c = 1) (h0' : ∀ c, 0 ≤ q' c) (h1' : ∑ c, q' c = 1) {d e τ : ℝ}
    (hq : ∀ c, Upto e (q' c) (2 ^ τ * q c)) (h : H) {y : Y}
    (hx : ∀ o j c, Upto d (O.aimIf h o j c x' y) (O.aimIf h o j c x y)) :
    Upto (m.ζ * (e + d)) (O.densAt m q' h x' y) (2 ^ (m.ζ * τ) * O.densAt m q h x y) := by
  have hq1 := hO (fun _ => q) ⟨fun _ => h0, fun _ => h1⟩
  have hq2 := hO (fun _ => q') ⟨fun _ => h0', fun _ => h1'⟩
  have p := (Real.rpow_pos_of_pos (two_pos (α := ℝ)) τ).le
  show Upto _ (∑ o : Option A, _) (_ * ∑ o : Option A, _)
  rw [Finset.mul_sum]
  refine upto_sum _ fun o _ => ?_
  rw [mul_left_comm]
  refine Upto.const_mul ?_ (WideModel.weight_nonneg hq1 hp h o)
  rw [mul_comm m.ζ τ, Real.rpow_mul zero_le_two,
    ← Real.mul_rpow p (WideModel.reach_nonneg hq1 h o x y)]
  refine Upto.rpow ?_ (WideModel.reach_nonneg hq2 h o x' y)
    (mul_nonneg p (WideModel.reach_nonneg hq1 h o x y)) hζ.le
  show Upto _ (⨆ j, _) (_ * ⨆ j, _)
  rw [Real.mul_iSup_of_nonneg p]
  refine upto_iSup (fun j => hq2.aim_nonneg h o j x' y)
    (fun j => mul_nonneg p (hq1.aim_nonneg h o j x y)) fun j => ?_
  show Upto _ (∑ c, _) (_ * ∑ c, _)
  rw [Finset.mul_sum]
  refine upto_sum _ fun c _ => ?_
  rw [← mul_assoc]
  exact (hq c).mul (hx o j c) (h0' c) (mul_nonneg p (h0 c)) (haim h o j c x' y) (haim h o j c x y)

/-- What a cell adds per volume at a state of the grid is nearly what its points add at a near state
of the continuum, if the robot's probabilities on the grid are nearly shifted by the factor `2 ^ τ`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `r`: the grid (implicit)
* `near`: which states are near to each other (implicit)
* `ω`, `a`, `s`, `v`, `b`, `t`, `hv`: the data vary by at most as many bits as in `Varies`
* `m`: the parameters of the metric (implicit)
* `x'`, `hn`: the state of the grid; it is near to `x`
* `x`: the state (implicit)
* `[Fintype A]`: finitely many own actions
* `[MeasurableSingletonClass Y]`: single landings are measurable
* `hO`: the conditions at each state, whatever the robot does
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `haim`: the densities are not negative
* `q`, `q'`, `h0`, `h1`, `h0'`, `h1'`: the probabilities of the robot's actions in the two cases
* `e`, `τ`, `hq`: they are nearly shifted by `2 ^ τ`, up to `e` bits
* `h`: the player
* `hx`: the model goes on there
* `z`, `hz`: the landing; its cell has a volume

The result is an equality up to a factor. -/
theorem densOn_shift [MeasurableSingletonClass Y] (hO : O.Fits) (hv : O.Varies r near ω a s v b t)
    (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (haim : ∀ h o j c x y, 0 ≤ O.aimIf h o j c x y)
    {q q' : Ar → ℝ} (h0 : ∀ c, 0 ≤ q c) (h1 : ∑ c, q c = 1) (h0' : ∀ c, 0 ≤ q' c)
    (h1' : ∑ c, q' c = 1) {e τ : ℝ} (hq : ∀ c, Upto e (q' c) (2 ^ τ * q c)) (h : H)
    (hn : near x' x) (hx : x ∉ O.terminal) {z : Y} (hz : (O.vol x').real (r ⁻¹' {r z}) ≠ 0) :
    Upto (m.ζ * (a + s + e)) (O.densOn m r q' h x' z) (2 ^ (m.ζ * τ) * O.densAt m q h x z) := by
  have hq2 := hO (fun _ => q') ⟨fun _ => h0', fun _ => h1'⟩
  have h2 := WideModel.gridDens_upto (m := m) (a := a) hq2 (r := r) (fun h o j x z z' hz => by
    show ∑ c, _ ≤ 2 ^ a * ∑ c, _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv.land h o j c x z z' hz) (h0' c)) hζ hp h x' hz
  have h3 := densAt_shift (m := m) hO hζ hp haim h0 h1 h0' h1' hq h
    fun o j c => hv.start hn hx h o j c z
  have h4 := h2.trans h3
  rwa [← mul_add, show a + (e + s) = a + s + e by ring] at h4

omit [Fintype Ar] [Fintype A] in
/-- The lack of power if the counts are nearly shifted by the factor `2 ^ (ζ τ)`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `m`, `hζ`, `e`, `τ`: as in
  `densAt_shift`
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `hw`: each player stands for a positive number of persons
* `hξ`: `ξ` is positive
* `hη`: `η` is positive
* `v`, `v'`, `hv`, `hv'`: the counts of the players in the two cases; they are positive
* `h`: the counts are nearly shifted by `2 ^ (ζ τ)`, up to `ζ e` bits

The result is an equality up to a factor. -/
theorem lowFor_shift [Fintype H] [Nonempty H] (hw : ∀ h, 0 < O.humans h) (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) {v v' : H → ℝ} (hv : ∀ h, 0 < v h) (hv' : ∀ h, 0 < v' h)
    {e τ : ℝ} (h : ∀ h, Upto (m.ζ * e) (v' h) (2 ^ (m.ζ * τ) * v h)) :
    Upto (m.η * e) (O.lowFor m v') (2 ^ (-(m.η * τ)) * O.lowFor m v) := by
  have p := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (m.ζ * τ)
  have hI : ∀ i, levelI m.ζ (2 ^ (m.ζ * τ) * v i) = τ + levelI m.ζ (v i) := fun i => by
    rw [levelI, levelI, Real.logb_mul p.ne' (hv i).ne', Real.logb_rpow two_pos one_lt_two.ne',
      mul_add, ← mul_assoc, one_div_mul_cancel hζ.ne', one_mul]
  have h2 := levelP_upto (d := 0) hξ hw hw
    (fun i => (levelI_upto hζ (hv' i) (mul_pos p (hv i))).2 (h i))
      fun i => upto_self (mul_zero _).ge (hw i).le
  simp only [hI] at h2
  rw [zero_add, levelP_add hξ.ne' hw] at h2
  rw [lowFor, lowFor, ← Real.rpow_add two_pos]
  refine upto_two_rpow ?_
  rw [show ∀ x y : ℝ, -(m.η * x) - (-(m.η * τ) + -(m.η * y)) = m.η * (τ + y - x) from
    fun x y => by ring, abs_mul, abs_of_pos hη, abs_sub_comm]
  exact mul_le_mul_of_nonneg_left h2 hη.le

section Loop

variable [TopologicalSpace J] [CompactSpace J] [TopologicalSpace S] [CompactSpace S]
  [FirstCountableTopology S] [MeasurableSpace S] [OpensMeasurableSpace S] [PseudoMetricSpace Y]
  [CompactSpace Y] [BorelSpace Y] {Vbar : H → S → ℝ} {VLbar : S → ℝ} {u : Option H × S → ℝ}
  {e : ℝ}

omit [FirstCountableTopology S] [OpensMeasurableSpace S] in
/-- What the landings add to a count is integrable.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `[Fintype Ar]`, `m`, `[Fintype A]`,
  `hζ`, `h`, `q`, `h0`, `h1`, `x`: as in `densAt_shift`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`: the states form a compact space
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[MeasurableSpace S]`: the sets that have a measure
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `u`, `hg`: the numbers of all states; they are tame and stay away from 0
* `hO`: the conditions on the data

The result is an integrability. -/
theorem integrable_loop (hO : O.Ok) (hζ : 0 < m.ζ) (hg : O.Good u) (h : H) {q : Ar → ℝ}
    (h0 : ∀ c, 0 ≤ q c) (h1 : ∑ c, q c = 1) (x : S) :
    Integrable (fun z => O.densAt m q h x z * u (some h, O.next x z)) (O.vol x) := by
  have := hO.lands.steady.finite x
  obtain ⟨M, hM⟩ := (hg.tame (some h)).bdd
  obtain ⟨B, hB⟩ := exists_densAt_le (m := m) hO hζ h
  refine Integrable.of_bound ((measurable_densAt hO hζ h ⟨q, h0, h1⟩ x).mul
    ((hg.tame (some h)).meas.comp (hO.lands.next_meas x))).aestronglyMeasurable (|B| * |M|)
      (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hB ⟨q, h0, h1⟩ x z).trans (le_abs_self B)) ((hM _).trans (le_abs_self M))
    (abs_nonneg _) (abs_nonneg _)

variable [Fintype H] [Nonempty H] [Nonempty Ar] [MeasurableSingletonClass Y]

omit [Fintype A] [CompactSpace J] [FirstCountableTopology S] [OpensMeasurableSpace S] [Fintype H]
  [Nonempty H] [MeasurableSingletonClass Y] in
/-- The mean of the counts of powerlessness after an action is positive.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`: the states form a compact space
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `O`: the model without a behaviour of the robot (implicit)
* `x`: the state (implicit)
* `[TopologicalSpace J]`: nearness of ways to aim
* `[MeasurableSpace S]`: the sets that have a measure
* `[BorelSpace Y]`: the measurable sets of landings are the Borel sets
* `u`, `hg`: the numbers of all states; they are tame and stay away from 0
* `hO`: the conditions on the data
* `c`: the robot's action
* `hx`: the model goes on there

The result is an integrability and an inequality. -/
theorem after_pos (hO : O.Ok) (hg : O.Good u) (c : Ar) (hx : x ∉ O.terminal) :
    Integrable (fun z => O.move c x z * u (none, O.next x z)) (O.vol x) ∧
      0 < ∫ z, O.move c x z * u (none, O.next x z) ∂O.vol x := by
  classical
  have hW := hO.under_one (Classical.arbitrary Ar)
  obtain ⟨d, hd, hdu⟩ := hg.away
  obtain ⟨M, hM⟩ := (hg.tame none).bdd
  have hm := (hg.tame none).meas.comp (hO.lands.next_meas x)
  exact ⟨WideModel.integrable_move_mul hW c x hm fun z => hM _,
    hd.trans_le (WideModel.le_mean_move hW c hx hm (fun z => hM _) fun z _ => hdu _)⟩

variable {φ φ' : S → Ar → ℝ}

omit [FirstCountableTopology S] [OpensMeasurableSpace S] in
/-- **How the errors of a grid feed back through the robot's own rule.** Let
`λ = 1 + 2β max(1, 1/η)` and `S = a + s + v/ζ + (λ (b + v) + 2t)/η`. If at most `n` moves are left,
the numbers on the grid differ from those on the continuum at a near state by at most
`S (1 + λ + … + λⁿ⁻¹) + λⁿ e` bits, and the robot's probabilities by a factor of at most `2β` times
as many bits.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`: the states form a compact space
* `[TopologicalSpace J]`, `[CompactSpace J]`: the ways to aim form a compact space
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `O`: the model without a behaviour of the robot (implicit)
* `r`: the grid (implicit)
* `near`: which states are near to each other (implicit)
* `a`, `s`, `v`, `b`, `t`, `hv`: the data vary by at most as many bits as in `Varies`
* `m`: the parameters of the metric (implicit)
* `x'`, `hn`: the state of the grid; it is near to `x`
* `x`: the state (implicit)
* `[Fintype A]`: finitely many own actions
* `[MeasurableSpace S]`: the sets that have a measure
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `u`, `hu`, `hg`, `hu1`: its metric; the numbers are tame and stay away from 0
* `e`, `he`, `hVb`: where the model ends, the powers at near states differ by at most `e` bits
* `φ`, `hφ`: the robot's behaviour on the continuum: probabilities of its actions at each state
* `φ'`, `u'`, `hφ'`, `hu'`, `hφu'`: the same on the grid: the behaviour, its metric there, and the
  soft rule for it
* `hO`: the conditions on the data
* `hζ`: `ζ` is positive
* `hξ`: `ξ` is positive
* `hη`: `η` is positive
* `hβ`: `β` is not negative
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `h1`: the counts where the model ends are at least 1
* `h0`: the numbers of long-term power where the model ends are positive
* `hVLb`: so do the numbers of long-term power
* `hφu`: the behaviour is the soft rule for these numbers where the model goes on

The result has three parts, each an equality up to a factor: for the counts of the persons, for the
count of powerlessness, and for the probabilities. -/
theorem loop_upto {u' : Option H × S → ℝ} (hO : O.Ok) (hv : O.Varies r near m.ωr a s v b t)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x' x, near x' x → x ∈ O.terminal → Upto (m.η * e) (VLbar x') (VLbar x))
    (hφ : IsBehaviour φ) (hu : O.IsMetric m (O.densAt m) id Vbar VLbar φ u)
    (hφu : ∀ x ∉ O.terminal, φ x = O.ruleFor m id u x) (hg : O.Good u)
    (hu1 : ∀ h x, 1 ≤ u (some h, x)) (hφ' : IsBehaviour φ')
    (hu' : O.IsMetric m (O.densOn m r) r Vbar VLbar φ' u')
    (hφu' : ∀ x ∉ O.terminal, φ' x = O.ruleFor m r u' x) (hn : near x' x) :
    (∀ h, Upto (m.ζ * m.gap a s v b t e (O.rank x)) (u' (some h, x')) (u (some h, x))) ∧
    Upto (m.η * m.gap a s v b t e (O.rank x)) (u' (none, x')) (u (none, x)) ∧
    (x ∉ O.terminal → ∀ c, Upto (2 * (m.β * m.gap a s v b t e (O.rank x))) (φ' x' c) (φ x c)) := by
  classical
  have hW := hO.under_one (Classical.arbitrary Ar)
  obtain ⟨M, hM⟩ := (hg.tame none).bdd
  obtain ⟨d, hd, hdu⟩ := hg.away
  have hvζ : 0 ≤ v / m.ζ := div_nonneg hv.vol_nonneg hζ.le
  have hbv : 0 ≤ (b + v) / m.η := div_nonneg (add_nonneg hv.act_nonneg hv.vol_nonneg) hη.le
  have htη : 0 ≤ 2 * t / m.η := div_nonneg (mul_nonneg zero_le_two hv.dur_nonneg) hη.le
  have hθβ : 1 + 2 * m.β ≤ pace m := by
    have := mul_le_mul_of_nonneg_left (le_max_left 1 (1 / m.η)) (mul_nonneg zero_le_two hβ)
    rw [pace]
    linarith
  have hθ1 : 1 ≤ pace m := one_le_pace hβ
  have hθ0 : 0 < pace m := zero_lt_one.trans_le hθ1
  have hθη := mul_pace (m := m) hη
  unfold MetricPar.gap
  set θ := pace m
  have hDV : 0 ≤ a + s + v / m.ζ := add_nonneg (add_nonneg hv.land_nonneg hv.start_nonneg) hvζ
  have hζD : m.ζ * (a + s + v / m.ζ) = m.ζ * (a + s) + v := by
    rw [mul_add, mul_div_cancel₀ _ hζ.ne']
  have hD : a + s + v / m.ζ + (θ * (b + v) + 2 * t) / m.η =
      a + s + v / m.ζ + (θ * ((b + v) / m.η) + 2 * t / m.η) := by rw [add_div, mul_div_assoc]
  set D := a + s + v / m.ζ + (θ * (b + v) + 2 * t) / m.η
  set DV := a + s + v / m.ζ
  have hD0 : 0 ≤ D := hD ▸ add_nonneg hDV (add_nonneg (mul_nonneg hθ0.le hbv) htη)
  induction hk : O.rank x using Nat.strong_induction_on generalizing x' x with
  | _ n ih =>
    have hF := feed_nonneg hθ0.le hD0 he n
    by_cases hx : x ∈ O.terminal
    · have hx' := (hv.end_iff hn).2 hx
      have heF : e ≤ feed θ D e n :=
        (feed_zero θ D e).ge.trans (feed_mono hθ1 hD0 he (Nat.zero_le n))
      refine ⟨fun h => ?_, ?_, fun h => absurd hx h⟩
      · rw [(hu' x').1 h, (hu x).1 h, countAt, countAt, ite_eq_left hx, ite_eq_left hx']
        exact (hVb h x' x hn hx).mono (zero_le_one.trans (h1 h _)) (zero_le_one.trans (h1 h _))
          (mul_le_mul_of_nonneg_left heF hζ.le)
      · rw [(hu' x').2, (hu x).2, lowAt, lowAt, ite_eq_left hx, ite_eq_left hx']
        exact (hVLb x' x hn hx).mono (h0 _).le (h0 _).le (mul_le_mul_of_nonneg_left heF hη.le)
    · have hx' : x' ∉ O.terminal := fun h' => hx ((hv.end_iff hn).1 h')
      have := hO.lands.steady.finite x'
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := by
        obtain ⟨z, hz⟩ := WideModel.exists_lower hW (Classical.arbitrary Ar) hx
        exact ⟨n - 1, by have : O.rank (O.next x z) < O.rank x := hz; omega⟩
      rw [feed_succ]
      set g := feed θ D e k with hgk
      have hg0 : 0 ≤ g := feed_nonneg hθ0.le hD0 he k
      have hle : ∀ z, O.rank (O.next x z) < O.rank x → feed θ D e (O.rank (O.next x z)) ≤ g :=
        fun z hz => feed_mono hθ1 hD0 he (by omega)
      have hih := fun z (hz : O.rank (O.next x z) < O.rank x) =>
        ih (O.rank (O.next x z)) (by rw [← hk]; exact hz) (hv.step hn z) rfl
      have hL : ∀ z, O.rank (O.next x z) < O.rank x →
          Upto (m.η * g) (u' (none, O.next x' (r z))) (u (none, O.next x z)) := fun z hz =>
        (hih z hz).2.1.mono ((hih z hz).2.1.pos (hd.trans_le (hdu _))).le (hd.le.trans (hdu _))
          (mul_le_mul_of_nonneg_left (hle z hz) hη.le)
      have hV : ∀ z, O.rank (O.next x z) < O.rank x → ∀ h,
          Upto (m.ζ * g) (u' (some h, O.next x' (r z))) (u (some h, O.next x z)) := fun z hz h =>
        ((hih z hz).1 h).mono (((hih z hz).1 h).pos (zero_lt_one.trans_le (hu1 h _))).le
          (zero_le_one.trans (hu1 h _)) (mul_le_mul_of_nonneg_left (hle z hz) hζ.le)
      have hzero : ∀ c z, O.rank x ≤ O.rank (O.next x z) →
          O.move c x z = 0 ∧ O.move c x' z = 0 := fun c z hz =>
        ⟨hO.move_rank c x hx z hz, hO.move_rank c x' hx' z (by
          rw [hv.rank_eq hn, ← hv.keeps x' z, hv.rank_next hn z]
          exact hz)⟩
      obtain ⟨M', hM'⟩ := (r.map fun y => u' (none, O.next x' y)).exists_forall_norm_le
      have hint' := fun c => WideModel.integrable_move_mul hW c x'
        (r.map fun y => u' (none, O.next x' y)).measurable hM'
      have hval : ∀ c, Upto (b + m.η * g + v)
          (∫ z, O.move c x' z * u' (none, O.next x' (r z)) ∂O.vol x')
            (∫ z, O.move c x z * u (none, O.next x z) ∂O.vol x) := fun c => by
        refine upto_integral_vol (hv.vol hn hx) (hint' c) (after_pos hO hg c hx).1
          (fun z => mul_nonneg (hO.move_nonneg c x z) (hd.le.trans (hdu _)))
            (Eventually.of_forall fun z => ?_)
        rcases lt_or_ge (O.rank (O.next x z)) (O.rank x) with hzx | hzx
        · exact (hv.act hn hx c z).mul (hL z hzx) (hO.move_nonneg c x' z) (hO.move_nonneg c x z)
            ((hL z hzx).pos (hd.trans_le (hdu _))).le (hd.le.trans (hdu _))
        · rw [(hzero c z hzx).1, (hzero c z hzx).2, zero_mul, zero_mul]
          exact upto_zero_zero _
      set q := g + (b + v) / m.η with hq
      have hq0 : 0 ≤ q := add_nonneg hg0 hbv
      have hηq : b + m.η * g + v = m.η * q := by
        rw [hq, mul_add, mul_div_cancel₀ _ hη.ne']
        ring
      obtain ⟨τ, hτ, hrule⟩ : ∃ τ : ℝ, |τ| ≤ m.β * q ∧
          ∀ c, Upto (m.β * q) (φ' x' c) (2 ^ τ * φ x c) := by
        obtain ⟨τ, h2, h3⟩ := soft_shift (t := Finset.univ) (β := m.β) (b := q)
          Finset.univ_nonempty hβ
          (Q := fun c => levelL m.η
            (if x ∈ O.terminal then 1 else ∫ z, O.move c x z * u (none, O.next x (id z)) ∂O.vol x))
          (Q' := fun c => levelL m.η (if x' ∈ O.terminal then 1 else
            ∫ z, O.move c x' z * u' (none, O.next x' (r z)) ∂O.vol x'))
          fun o _ => by
            simp only [hx, hx', ite_false, id]
            rw [abs_sub_comm]
            have h2 := (after_pos hO hg o hx).2
            have h3 := hval o
            rw [hηq] at h3
            exact (levelL_upto hη (h3.pos h2) h2).2 h3
        refine ⟨τ, h2, fun c => ?_⟩
        rw [hφu x hx, hφu' x' hx']
        exact h3 c (Finset.mem_univ c)
      have hx0 : 0 ≤ m.β * q := mul_nonneg hβ hq0
      have hcount : ∀ h, Upto (m.ζ * (m.β * q + (DV + g))) (u' (some h, x'))
          (2 ^ (m.ζ * τ) * u (some h, x)) := fun h => by
        rw [(hu' x').1 h, (hu x).1 h, countAt, countAt, ite_eq_right hx, ite_eq_right hx',
          show m.ζ * (m.β * q + (DV + g)) = m.ζ * (a + s + m.β * q) + m.ζ * g + v by
            rw [mul_add, mul_add m.ζ DV, hζD]; ring]
        refine count_shift (hv.vol hn hx) ?_
          (integrable_loop hO hζ hg h (hφ.nonneg _) (hφ.sum_one _) _) (fun z => mul_nonneg
            (densAt_nonneg hO hp h ⟨φ x, hφ.nonneg x, hφ.sum_one x⟩ x z)
            (zero_le_one.trans (hg.one_le h _))) ?_ ?_
        · exact integrable_cell r fun y => (∑ o : Option A,
            (o.elim 1 (O.actW h) / m.p₀) ^ (1 - m.ζ) *
              ((O.under fun _ => φ' x').cellChance r h o x' y / (O.vol x').real (r ⁻¹' {y})) ^
                m.ζ) * u' (some h, O.next x' y)
        · rw [abs_mul, abs_of_pos hζ]
          have h2 := mul_le_mul_of_nonneg_left hτ hζ.le
          have h3 := mul_nonneg hζ.le (add_nonneg hv.land_nonneg hv.start_nonneg)
          have h4 := mul_nonneg hζ.le hg0
          rw [mul_add m.ζ (a + s)]
          linarith [hv.vol_nonneg]
        · filter_upwards [ae_cell_ne_zero (O.vol x') r] with z hz
          rcases lt_or_ge (O.rank (O.next x z)) (O.rank x) with hzx | hzx
          · have h2 := densOn_shift hO.fits hv hζ hp hO.aim_nonneg (hφ.nonneg x) (hφ.sum_one x)
              (hφ'.nonneg x') (hφ'.sum_one x') hrule h hn hx hz
            have h3 := hV z hzx h
            have hd1 : 0 ≤ 2 ^ (m.ζ * τ) * O.densAt m (φ x) h x z :=
              mul_nonneg (Real.rpow_nonneg zero_le_two _)
                (densAt_nonneg hO hp h ⟨φ x, hφ.nonneg x, hφ.sum_one x⟩ x z)
            have hu3 := zero_lt_one.trans_le (hu1 h (O.next x z))
            have h4 := h2.mul h3 (nonneg_of_mul_nonneg_right (hd1.trans h2.2)
              (Real.rpow_pos_of_pos two_pos _)) hd1 (h3.pos hu3).le hu3.le
            rwa [mul_assoc] at h4
          · rw [(lowersOn hO.fits hζ hv.keeps).dens_zero _ (hφ'.nonneg x') (hφ'.sum_one x') h x'
              hx' z ((hv.rank_eq hn).trans_le (hzx.trans_eq (hv.rank_next hn z).symm)),
                (lowers hO.fits hζ).dens_zero _ (hφ.nonneg x) (hφ.sum_one x) h x hx z hzx, zero_mul,
                  zero_mul, mul_zero]
            exact upto_zero_zero _
      have hupos := fun h => zero_lt_one.trans_le (hu1 h x)
      have hupos' : ∀ h, 0 < u' (some h, x') := fun h =>
        (hcount h).pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (hupos h))
      have hqθ : (1 + 2 * m.β) * q ≤ θ * g + θ * ((b + v) / m.η) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_right hθβ hq0
      have hall : 2 * (m.β * q) + (DV + g) ≤ θ * g + D := by
        rw [hD]
        linarith
      refine ⟨fun h => ((hcount h).trans (upto_shift _ (hupos h).le)).mono (hupos' h).le
        (hupos h).le ?_, ?_, fun _ c => ((hrule c).trans (upto_shift _ (hφ.nonneg x c))).mono
          (hφ'.nonneg x' c) (hφ.nonneg x c) ?_⟩
      · rw [abs_mul, abs_of_pos hζ, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) hζ.le
      · obtain ⟨h5, h6⟩ := shift_parts (g := DV + g) (η := m.η) hx0 hτ
        have hl := lowFor_shift (O := O) (m := m) hO.humans_pos hζ hξ hη hupos hupos' hcount
        have hl0 : ∀ v : H → ℝ, 0 ≤ O.lowFor m v := fun v => Real.rpow_nonneg zero_le_two _
        have hst : ∀ c x y, 0 ≤ stayExp m.ωr (O.dur c x y) := fun c x y =>
          stayExp_nonneg hωr (hO.dur_nonneg c x y)
        have h7 : m.η * g + |τ| ≤ m.η * (DV + g) + (2 * max m.η 1 - 1) * (m.β * q) :=
          le_trans (by linarith [mul_nonneg hη.le hDV, mul_add m.η DV g]) h6
        have hin : ∀ c z, Upto (b + (t + t + (m.η * (DV + g) + (2 * max m.η 1 - 1) * (m.β * q))))
            (2 ^ τ * (O.move c x' z * (stayExp m.ωr (O.dur c x' (r z)) *
              O.lowFor m (fun h => u' (some h, x')) +
                expFactor m.ωr (O.dur c x' (r z)) * u' (none, O.next x' (r z)))))
            (O.move c x z * (stayExp m.ωr (O.dur c x z) * O.lowFor m (fun h => u (some h, x)) +
              expFactor m.ωr (O.dur c x z) * u (none, O.next x z))) := fun c z => by
          rw [mul_left_comm ((2 : ℝ) ^ τ)]
          rcases lt_or_ge (O.rank (O.next x z)) (O.rank x) with hzx | hzx
          · have hu3 := hd.trans_le (hdu (O.next x z))
            have hu4 := ((hL z hzx).pos hu3).le
            exact (hv.act hn hx c z).mul (stay_shift ((hv.dur_land c x' z).trans hωr.le
              (hv.dur_start hn c z)) hωr (hO.dur_nonneg c x z) (hl0 _) (hl0 _) hu3.le hu4 hl
                (hL z hzx) h5 h7) (hO.move_nonneg c x' z) (hO.move_nonneg c x z)
                  (mul_nonneg (Real.rpow_nonneg zero_le_two _) (add_nonneg (mul_nonneg (hst c x' _)
                    (hl0 _)) (mul_nonneg (expFactor_pos _ _).le hu4)))
                      (add_nonneg (mul_nonneg (hst c x z) (hl0 _))
                        (mul_nonneg (expFactor_pos _ _).le hu3.le))
          · rw [(hzero c z hzx).1, (hzero c z hzx).2, zero_mul, zero_mul]
            exact upto_zero_zero _
        have hnn : ∀ c z, 0 ≤ O.move c x z * (stayExp m.ωr (O.dur c x z) *
            O.lowFor m (fun h => u (some h, x)) +
              expFactor m.ωr (O.dur c x z) * u (none, O.next x z)) := fun c z =>
          mul_nonneg (hO.move_nonneg c x z) (add_nonneg (mul_nonneg (hst c x z) (hl0 _))
            (mul_nonneg (expFactor_pos _ _).le (hd.le.trans (hdu _))))
        have p := Real.rpow_pos_of_pos (two_pos (α := ℝ)) τ
        have hnn' : ∀ c z, 0 ≤ O.move c x' z * (stayExp m.ωr (O.dur c x' (r z)) *
            O.lowFor m (fun h => u' (some h, x')) +
              expFactor m.ωr (O.dur c x' (r z)) * u' (none, O.next x' (r z))) := fun c z =>
          nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right ((hnn c z).trans (hin c z).2)
            (Real.rpow_pos_of_pos two_pos _)) p
        have hsum : m.η * (θ * g + D) = m.β * q +
            (b + (t + t + (m.η * (DV + g) + (2 * max m.η 1 - 1) * (m.β * q))) + v) := by
          have e1 : m.η * (θ * g + D) = m.η * DV + m.η * θ * g + m.η * θ * ((b + v) / m.η) +
              2 * t := by
            have e3 : m.η * (2 * t / m.η) = 2 * t := mul_div_cancel₀ _ hη.ne'
            rw [hD]
            linear_combination e3
          have e2 : m.η * ((b + v) / m.η) = b + v := mul_div_cancel₀ _ hη.ne'
          rw [e1, hθη, hq]
          linear_combination e2
        rw [(hu' x').2, (hu x).2, lowAt, lowAt, ite_eq_right hx, ite_eq_right hx', hsum]
        refine upto_sum _ fun c _ => upto_shift_mul (hφ.nonneg x c)
          (integral_nonneg (hnn' c)) (hrule c) ?_
        rw [← integral_const_mul]
        exact upto_integral_vol (hv.vol hn hx) ((WideModel.integrable_stay hW m c x' _ r.measurable
          (r.map fun y => u' (none, O.next x' y)).measurable hM').const_mul _)
            (WideModel.integrable_stay hW m c x _ measurable_id
              ((hg.tame none).meas.comp (hO.lands.next_meas x)) fun z => hM _) (hnn c)
                (Eventually.of_forall (hin c))
      · have h2 : m.β * q + m.β * q ≤ m.β * (2 * (θ * g + D)) := by
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ hβ
          have := mul_le_mul_of_nonneg_right hθ1 hq0
          linarith
        linarith

/-- **How far the numbers of a robot that follows its own rule are off on a grid**: each count by a
factor of at most the gap in bits, times `ζ` or `η`.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `O`: the model without a behaviour of the robot (implicit)
* `r`: the grid (implicit)
* `near`: which states are near to each other (implicit)
* `a`, `s`, `v`, `b`, `t`, `hv`: the data vary by at most as many bits as in `Varies`
* `m`: the parameters of the metric (implicit)
* `x'`, `hn`: the state of the grid; it is near to `x`
* `x`: the state (implicit)
* `[Fintype A]`: finitely many own actions
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `e`, `he`, `hVb`: where the model ends, the powers at near states differ by at most `e` bits
* `φ`, `hφ`: the robot's behaviour; it follows the soft rule of its own metric on the continuum
* `φ'`, `hφ'`: a behaviour that follows the soft rule of its own metric on the grid
* `hO`: the conditions on the data
* `hζ`: `ζ` is positive
* `hξ`: `ξ` is positive
* `hη`: `η` is positive
* `hβ`: `β` is not negative
* `hp`: the reference chance `p₀` is positive
* `hωr`: the robot's discount rate is positive
* `hV`: the counts where the model ends are continuous
* `h1`: the counts where the model ends are at least 1
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive
* `hVLb`: so do the numbers of long-term power

The result has three parts, each an equality up to a factor: for the counts of the persons, for the
count of powerlessness, and for the probabilities. -/
theorem numbers_upto (hO : O.Ok) (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x' x, near x' x → x ∈ O.terminal → Upto (m.η * e) (VLbar x') (VLbar x))
    [Nonempty J] (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ')
    (hn : near x' x) :
    (∀ h, Upto (m.ζ * m.gap a s v b t e (O.rank x)) ((O.under φ').gridV m r Vbar h x')
      ((O.under φ).wideV m Vbar h x)) ∧
    Upto (m.η * m.gap a s v b t e (O.rank x)) ((O.under φ').gridVL m r Vbar VLbar x')
      ((O.under φ).wideVL m Vbar VLbar x) ∧
    (x ∉ O.terminal → ∀ c, Upto (2 * (m.β * m.gap a s v b t e (O.rank x))) (φ' x' c) (φ x c)) :=
  loop_upto hO hv hζ hξ hη hβ hp hωr he hVb h1 h0 hVLb hφ.1
    (isMetric_numbers hO.fits hζ Vbar VLbar hφ.1) (follows_iff.1 hφ).2
      (good_numbers hO hζ hp hωr hV h1 hVL h0 hφ)
        (fun h x => WideModel.one_le_wideV (hO.fits φ hφ.1) hζ hp h1 h x) hφ'.1
          (isMetric_numbersOn hO.fits hζ hp hv.keeps Vbar VLbar hφ'.1)
            ((followsOn_iff hO.fits hv.keeps).1 hφ').2 hn

/-- **How far the robot's own rule is off on a grid**: with at most `n` moves left, by a factor of
at most `2β` times the gap in bits.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `r`, `near`, `a`, `s`, `v`, `b`, `t`,
  `m`, `x'`, `x`, `[Fintype A]`, `Vbar`, `VLbar`, `e`, `φ`, `φ'`, `hO`, `hv`, `hζ`, `hξ`, `hη`,
  `hβ`, `hp`, `hωr`, `hV`, `h1`, `he`, `hVb`, `hVL`, `h0`, `hVLb`, `hφ`, `hφ'`, `hn`: as in
  `numbers_upto`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `hx`: the model goes on there
* `c`: the robot's action

The result is an equality up to a factor. -/
theorem follows_error (hO : O.Ok) (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x' x, near x' x → x ∈ O.terminal → Upto (m.η * e) (VLbar x') (VLbar x))
    [Nonempty J] (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ')
    (hn : near x' x) (hx : x ∉ O.terminal) (c : Ar) :
    Upto (2 * (m.β * m.gap a s v b t e (O.rank x))) (φ' x' c) (φ x c) :=
  (numbers_upto hO hv hζ hξ hη hβ hp hωr hV h1 he hVb hVL h0 hVLb hφ hφ' hn).2.2 hx c

/-- **How far each person's power is off on a grid** if the robot follows its own rule.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `r`, `near`, `a`, `s`, `v`, `b`, `t`,
  `m`, `x'`, `x`, `[Fintype A]`, `Vbar`, `VLbar`, `e`, `φ`, `φ'`, `hO`, `hv`, `hζ`, `hξ`, `hη`,
  `hβ`, `hp`, `hωr`, `hV`, `h1`, `he`, `hVb`, `hVL`, `h0`, `hVLb`, `hφ`, `hφ'`, `hn`: as in
  `numbers_upto`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one
* `h`: the player

The result is a bound. -/
theorem follows_I_error (hO : O.Ok) (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x' x, near x' x → x ∈ O.terminal → Upto (m.η * e) (VLbar x') (VLbar x))
    [Nonempty J] (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ') (h : H)
    (hn : near x' x) : |((O.under φ').gridHier r).metricI m (WideModel.gridBar Vbar) h
      (WideModel.gridAt x') - (O.under φ).wideI m Vbar h x| ≤ m.gap a s v b t e (O.rank x) :=
  (levelI_upto hζ (one_pos.trans_le (WideModel.one_le_gridV (hO.fits φ' hφ'.1) hp r h1 h x'))
    (one_pos.trans_le (WideModel.one_le_wideV (hO.fits φ hφ.1) hζ hp h1 h x))).2
      ((numbers_upto hO hv hζ hξ hη hβ hp hωr hV h1 he hVb hVL h0 hVLb hφ hφ' hn).1 h)

/-- **How far the power of all is off on a grid** if the robot follows its own rule.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `r`, `near`, `a`, `s`, `v`, `b`, `t`,
  `m`, `x'`, `x`, `[Fintype A]`, `Vbar`, `VLbar`, `e`, `φ`, `φ'`, `hO`, `hv`, `hζ`, `hξ`, `hη`,
  `hβ`, `hp`, `hωr`, `hV`, `h1`, `he`, `hVb`, `hVL`, `h0`, `hVLb`, `hφ`, `hφ'`, `hn`: as in
  `numbers_upto`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one

The result is a bound. -/
theorem follows_P_error (hO : O.Ok) (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x' x, near x' x → x ∈ O.terminal → Upto (m.η * e) (VLbar x') (VLbar x))
    [Nonempty J] (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ')
    (hn : near x' x) : |((O.under φ').gridHier r).metricP m (WideModel.gridBar Vbar)
      (WideModel.gridAt x') - (O.under φ).wideP m Vbar x| ≤ m.gap a s v b t e (O.rank x) := by
  have h2 := levelP_upto (d := 0) hξ hO.humans_pos hO.humans_pos
    (fun h => follows_I_error hO hv hζ hξ hη hβ hp hωr hV h1 he hVb hVL h0 hVLb hφ hφ' h hn)
    fun h => upto_self (mul_zero _).ge (hO.humans_pos h).le
  rw [zero_add] at h2
  exact h2

/-- **How far long-term power is off on a grid** if the robot follows its own rule.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`, `O`, `r`, `near`, `a`, `s`, `v`, `b`, `t`,
  `m`, `x'`, `x`, `[Fintype A]`, `Vbar`, `VLbar`, `e`, `φ`, `φ'`, `hO`, `hv`, `hζ`, `hξ`, `hη`,
  `hβ`, `hp`, `hωr`, `hV`, `h1`, `he`, `hVb`, `hVL`, `h0`, `hVLb`, `hφ`, `hφ'`, `hn`: as in
  `numbers_upto`
* `[PseudoMetricSpace Y]`, `[CompactSpace Y]`: the landings form a compact metric space
* `[TopologicalSpace S]`, `[CompactSpace S]`, `[FirstCountableTopology S]`: the states form a
  compact space, and each state has a countable basis of neighbourhoods
* `[MeasurableSpace S]`, `[OpensMeasurableSpace S]`: open sets of states are measurable
* `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`: the ways to aim form a compact space
  with at least one point
* `[BorelSpace Y]`, `[MeasurableSingletonClass Y]`: the measurable sets of landings are the Borel
  sets, and single landings are measurable
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `[Fintype Ar]`, `[Nonempty Ar]`: finitely many actions of the robot, at least one

The result is a bound. -/
theorem follows_L_error (hO : O.Ok) (hv : O.Varies r near m.ωr a s v b t) (hζ : 0 < m.ζ)
    (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hV : ∀ h, Continuous (Vbar h)) (h1 : ∀ h x, 1 ≤ Vbar h x) (he : 0 ≤ e)
    (hVb : ∀ h x' x, near x' x → x ∈ O.terminal → Upto (m.ζ * e) (Vbar h x') (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x' x, near x' x → x ∈ O.terminal → Upto (m.η * e) (VLbar x') (VLbar x))
    [Nonempty J] (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ')
    (hn : near x' x) : |((O.under φ').gridHier r).metricL m (WideModel.gridBar Vbar)
      (WideModel.gridBarL VLbar) (WideModel.gridAt x') - (O.under φ).wideL m Vbar VLbar x|
        ≤ m.gap a s v b t e (O.rank x) := by
  obtain ⟨d, hd, hdu⟩ := (good_numbers hO hζ hp hωr hV h1 hVL h0 hφ).away
  have h2 := (numbers_upto hO hv hζ hξ hη hβ hp hωr hV h1 he hVb hVL h0 hVLb hφ hφ' hn).2.1
  have h3 : 0 < (O.under φ).wideVL m Vbar VLbar x := hd.trans_le (hdu x)
  exact (levelL_upto hη (h2.pos h3) h3).2 h2

end Loop

/-- Two states at a distance of at most `δ`, with the same rank, of which both end the model or
none.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `[PseudoMetricSpace S]`: the distances between states
* `O`: the model without a behaviour of the robot
* `δ`: a bound of the distance
* `x'`: the state of the grid; it is near to `x`
* `x`: the state of the continuum

The result is a proposition. -/
def Near [PseudoMetricSpace S] (O : WideOpen H A Ar J S Y) (δ : ℝ) (x' x : S) : Prop :=
  dist x' x ≤ δ ∧ O.rank x' = O.rank x ∧ (x' ∈ O.terminal ↔ x ∈ O.terminal)

omit [Fintype Ar] [Fintype A] in
/-- **The variation within small cells**, for each action of the robot. Let every landing be at most
`δ` away from the point of its cell, and let states at a distance of at most `δ` lead to such
states. If the logarithms to base 2 of the densities change by at most `K` per unit of distance with
the landing, the densities and the volumes by at most `K'`, `K''` and `k` with the start, and the
durations by at most `T` bits per unit of distance, then the data vary by at most `2Kδ`, `K'δ`,
`kδ`, `K''δ` and `Tδ` bits.

* `H`, `A`, `Ar`, `J`, `S`, `Y`, `[MeasurableSpace Y]`: as in `WideModel` (all but the instance
  implicit)
* `O`: the model without a behaviour of the robot (implicit)
* `r`: the grid (implicit)
* `ω`: the discount rate for which the durations are compared (implicit)
* `[PseudoMetricSpace S]`: the distances between states
* `[PseudoMetricSpace Y]`: the distances between landings
* `δ`, `hδ`, `hδ0`: a bound of the distance between a landing and the point of its cell
* `K`, `K'`, `K''`, `T`, `hK`, `hK'`, `hK''`, `hT`: how much the logarithms of the data change per
  unit of distance; none is negative
* `k`, `hk`: the same for the volumes
* `hstep`: near states and the two landings lead to near states
* `hpos`, `hmove`: the densities are not negative
* `hland`: the change of the density for people with the landing
* `hstart`, `hstart'`: the change of the densities for people and for the robot with the start
* `hvol`: the change of the volumes with the start
* `hd`, `hd'`: the change of the durations with the landing and with the start

The result is a bound of how much the data vary. -/
theorem varies_of_dist [PseudoMetricSpace S] [PseudoMetricSpace Y] {δ K K' K'' k T : ℝ}
    (hδ : ∀ z, dist (r z) z ≤ δ) (hK : 0 ≤ K) (hK' : 0 ≤ K') (hK'' : 0 ≤ K'') (hk : 0 ≤ k)
    (hT : 0 ≤ T) (hδ0 : 0 ≤ δ)
    (hstep : ∀ {x' x}, O.Near δ x' x → ∀ z, O.Near δ (O.next x' (r z)) (O.next x z))
    (hpos : ∀ h o j c x y, 0 ≤ O.aimIf h o j c x y) (hmove : ∀ c x y, 0 ≤ O.move c x y)
    (hland : ∀ h o j c x z z', O.rank (O.next x z) = O.rank (O.next x z') →
      O.aimIf h o j c x z ≤ 2 ^ (K * dist z z') * O.aimIf h o j c x z')
    (hstart : ∀ h o j c x x' y, O.rank x = O.rank x' →
      O.aimIf h o j c x y ≤ 2 ^ (K' * dist x x') * O.aimIf h o j c x' y)
    (hvol : ∀ x' x, O.rank x' = O.rank x → NearVol (k * dist x' x) (O.vol x') (O.vol x))
    (hstart' : ∀ c x x' y, O.rank x = O.rank x' →
      O.move c x y ≤ 2 ^ (K'' * dist x x') * O.move c x' y)
    (hd : ∀ c x y, NearDur ω (T * δ) (O.dur c x (r y)) (O.dur c x y))
    (hd' : ∀ {x' x}, O.Near δ x' x → ∀ c y, NearDur ω (T * δ) (O.dur c x' y) (O.dur c x y)) :
    O.Varies r (O.Near δ) ω (2 * K * δ) (K' * δ) (k * δ) (K'' * δ) (T * δ) where
  land_nonneg := mul_nonneg (mul_nonneg zero_le_two hK) hδ0
  start_nonneg := mul_nonneg hK' hδ0
  vol_nonneg := mul_nonneg hk hδ0
  act_nonneg := mul_nonneg hK'' hδ0
  dur_nonneg := mul_nonneg hT hδ0
  refl x := ⟨by rwa [dist_self], rfl, Iff.rfl⟩
  step := hstep
  rank_eq hn := hn.2.1
  end_iff hn := hn.2.2
  land h o j c x z z' hz := by
    have h1 : dist z z' ≤ 2 * δ := (dist_triangle z (r z) z').trans ((add_le_add
      (by rw [dist_comm]; exact hδ z) (by rw [hz]; exact hδ z')).trans_eq (two_mul δ).symm)
    have hx : O.Near δ x x := ⟨by rwa [dist_self], rfl, Iff.rfl⟩
    have h2 : O.rank (O.next x z) = O.rank (O.next x z') := by
      rw [← (hstep hx z).2.1, hz, (hstep hx z').2.1]
    have h3 := (upto_of_dist hK h1 (hpos h o j c x) (hland h o j c x z z' h2)
      (hland h o j c x z' z h2.symm)).1
    rwa [mul_left_comm, ← mul_assoc] at h3
  start {x' x} hn _ h o j c y := upto_of_dist hK' hn.1 (fun x => hpos h o j c x y)
    (hstart h o j c x' x y hn.2.1) (hstart h o j c x x' y hn.2.1.symm)
  vol {x' x} hn _ := (hvol x' x hn.2.1).mono (mul_le_mul_of_nonneg_left hn.1 hk)
  act {x' x} hn _ c y := upto_of_dist hK'' hn.1 (fun x => hmove c x y) (hstart' c x' x y hn.2.1)
    (hstart' c x x' y hn.2.1.symm)
  dur_land := hd
  dur_start hn := hd' hn

end WideOpen
end SafeAgents
