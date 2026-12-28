import Trial.Power.WideError
import Trial.Power.WideOwnRule
import Trial.Rules.RoughSharp

/-!
# How near the robot's own rule on a grid is to that on a continuum

`WideError.lean` bounds the error of a grid for a given behaviour of the robot. Here the robot
follows the soft rule of its own metric, on the grid with the numbers of the grid and on the
continuum with those of the continuum (`WideLoop.lean`). Then errors in later values change the
behaviour, and the behaviour changes the values before it.

Let the data vary within the cells by `a`, `s`, `b` and `t` bits as in `WideError.lean`, now for
each action of the robot (`WideOpen.Varies`). Let `λ = 1 + 2β max(1, 1/η)`, which is `Rough.pace`,
and `S = a + s + (λ b + 2t)/η`. If at most `n` moves are left, each person's power, the power of all
and long-term power are off by at most `S (λ + λ² + … + λⁿ)` bits (`MetricPar.gap`;
`follows_I_error`, `follows_P_error`, `follows_L_error`), and each probability of the robot by a
factor of at most `2β` times as many bits (`follows_error`).

* The gap is proportional to the size of the cells (`varies_of_dist`, `MetricPar.gap_mul`).
* For `β = 0` it is `n (a + s + (b + 2t)/η)`, as for a given behaviour (`MetricPar.gap_of_beta`).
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

/-- A count `1 + ∫ f` if what is added is shifted by the factor `2 ^ c`.

* `S`: the space (implicit)
* `[MeasurableSpace S]`: the sets that have a measure
* `μ`: the measure (implicit)
* `f`, `g`: what is added per volume, in the two cases (implicit)
* `c`, `hc`: the shift in bits; it is at most as large as the error
* `e`: the error in bits (implicit)
* `hf`, `hg`: both are integrable
* `h`: what is added is nearly shifted by the factor `2 ^ c`

The result is an equality up to a factor. -/
theorem count_shift {S : Type*} [MeasurableSpace S] {μ : Measure S} {f g : S → ℝ} {c e : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hc : |c| ≤ e)
    (h : ∀ᵐ z ∂μ, Upto e (f z) (2 ^ c * g z)) :
    Upto e (1 + ∫ z, f z ∂μ) (2 ^ c * (1 + ∫ z, g z ∂μ)) := by
  rw [mul_add, mul_one, ← integral_const_mul]
  refine Upto.add ?_ (upto_integral hf (hg.const_mul _) h)
  have h2 := upto_two_rpow (a := 0) (b := c) (e := e) (by rwa [zero_sub, abs_neg])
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

/-- What errors grow to over `n` moves if they feed back: `S (θ + θ² + … + θⁿ)`.

* `θ`: the factor per move
* `S`: the error that each move adds
* `n`: the number of moves

The result is a real. -/
def feed (θ S : ℝ) (n : ℕ) : ℝ := S * ∑ i ∈ Finset.range n, θ ^ (i + 1)

/-- One more move multiplies the error so far and that of the move.

* `θ`: the factor per move
* `S`: the error that each move adds
* `n`: the number of moves

The result is an equality. -/
theorem feed_succ (θ S : ℝ) (n : ℕ) : feed θ S (n + 1) = θ * (feed θ S n + S) := by
  have h : ∑ i ∈ Finset.range n, θ ^ (i + 1 + 1) = θ * ∑ i ∈ Finset.range n, θ ^ (i + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => pow_succ' θ (i + 1)
  rw [feed, feed, Finset.sum_range_succ', h]
  ring

/-- Without feedback the errors add up.

* `S`: the error that each move adds
* `n`: the number of moves

The result is an equality. -/
theorem feed_one (S : ℝ) (n : ℕ) : feed 1 S n = n * S := by
  simp [feed, mul_comm]

/-- The errors are not negative.

* `θ`: the factor per move (implicit)
* `S`: the error that each move adds (implicit)
* `hθ`, `hS`: both are not negative
* `n`: the number of moves

The result is an inequality. -/
theorem feed_nonneg {θ S : ℝ} (hθ : 0 ≤ θ) (hS : 0 ≤ S) (n : ℕ) : 0 ≤ feed θ S n :=
  mul_nonneg hS (Finset.sum_nonneg fun _ _ => pow_nonneg hθ _)

/-- The errors grow with the number of moves.

* `θ`, `S`, `hθ`, `hS`: as in `feed_nonneg`

The result is a monotonicity. -/
theorem feed_mono {θ S : ℝ} (hθ : 0 ≤ θ) (hS : 0 ≤ S) : Monotone (feed θ S) :=
  monotone_nat_of_le_succ fun n => by
    rw [feed, feed, Finset.sum_range_succ, mul_add]
    exact le_add_of_nonneg_right (mul_nonneg hS (pow_nonneg hθ _))

end Rough

namespace MetricPar

/-- **The gap in bits** between a grid and the continuum if at most `n` moves are left and the robot
follows its own rule: `S (θ + θ² + … + θⁿ)` with `θ = 1 + 2β max(1, 1/η)` and
`S = a + s + (θ b + 2t)/η`.

* `m`: the parameters of the metric
* `a`, `s`, `b`, `t`: how many bits the data vary by within the cells, as in `WideOpen.Varies`
* `n`: the number of moves that are left

The result is a real. -/
noncomputable def gap (m : MetricPar) (a s b t : ℝ) (n : ℕ) : ℝ :=
  feed (pace m) (a + s + (pace m * b + 2 * t) / m.η) n

/-- If the robot's rule does not react (`β = 0`), the gap is the one of a given forecast:
`a + s + (b + 2t)/η` bits for each move.

* `m`, `a`, `s`, `b`, `t`, `n`: as in `gap`
* `h`: the robot's rule does not react to values

The result is an equality. -/
theorem gap_of_beta {m : MetricPar} (h : m.β = 0) (a s b t : ℝ)
    (n : ℕ) : m.gap a s b t n = n * (a + s + (b + 2 * t) / m.η) := by
  have h2 : pace m = 1 := by rw [pace, h, mul_zero, zero_mul, add_zero]
  rw [MetricPar.gap, h2, feed_one, one_mul]

/-- **The gap is proportional to the variation of the data within the cells.**

* `m`, `a`, `s`, `b`, `t`, `n`: as in `gap`
* `δ`: the factor

The result is an equality. -/
theorem gap_mul (m : MetricPar) (δ a s b t : ℝ) (n : ℕ) :
    m.gap (a * δ) (s * δ) (b * δ) (t * δ) n = m.gap a s b t n * δ := by
  rw [MetricPar.gap, MetricPar.gap, feed, feed]
  ring

end MetricPar

namespace WideOpen

variable {H A Ar J S : Type} [MeasurableSpace S] {O : WideOpen H A Ar J S} [Fintype Ar]

/-- **How much the data vary within the cells of a grid**, in bits, for each action of the robot.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideOpen` (all but the instance implicit)
* `O`: the model without a behaviour of the robot
* `r`: the grid: each state is replaced by the point of its cell
* `ω`: the discount rate for which the durations are compared
* `a`, `s`, `b`, `t`: how many bits the data vary by: the densities for people with the landing and
  with the start, those for the robot with the start, and the durations

The result is a proposition, the conjunction of the fields. -/
structure Varies (O : WideOpen H A Ar J S) (r : SimpleFunc S S) (ω a s b t : ℝ) : Prop where
  /-- the bounds are not negative -/
  land_nonneg : 0 ≤ a
  /-- the bounds are not negative -/
  start_nonneg : 0 ≤ s
  /-- the bounds are not negative -/
  act_nonneg : 0 ≤ b
  /-- the bounds are not negative -/
  dur_nonneg : 0 ≤ t
  /-- the point of a cell has the rank of the cell's states -/
  rank_eq : ∀ z, O.rank (r z) = O.rank z
  /-- the model ends at the point of a cell exactly if it ends at the cell's states -/
  end_iff : ∀ z, r z ∈ O.terminal ↔ z ∈ O.terminal
  /-- the density of what people can reach varies by at most `a` bits with the landing -/
  land : ∀ h o j c x z z', r z = r z' → O.aimIf h o j c x z ≤ 2 ^ a * O.aimIf h o j c x z'
  /-- and by at most `s` bits with the start -/
  start : ∀ h o j c, ∀ x ∉ O.terminal, ∀ y, Upto s (O.aimIf h o j c (r x) y) (O.aimIf h o j c x y)
  /-- the density of where the robot's actions lead varies by at most `b` bits with the start -/
  act : ∀ c, ∀ x ∉ O.terminal, ∀ y, Upto b (O.move c (r x) y) (O.move c x y)
  /-- the durations vary by at most `t` bits with the landing -/
  dur_land : ∀ c x y, NearDur ω t (O.dur c x (r y)) (O.dur c x y)
  /-- the durations vary by at most `t` bits with the start -/
  dur_start : ∀ c x y, NearDur ω t (O.dur c (r x) y) (O.dur c x y)

variable {r : SimpleFunc S S} {ω a s b t : ℝ} {m : MetricPar} [Fintype A]

/-- What a landing adds per volume if the robot's probabilities are nearly shifted by the factor
`2 ^ τ` and the densities are nearly the same.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideOpen` (all but the instance implicit)
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `hO`: the conditions at each state, whatever the robot does
* `hζ`: `ζ` is positive
* `hp`: the reference chance `p₀` is positive
* `haim`: the densities are not negative
* `q`, `q'`, `h0`, `h1`, `h0'`, `h1'`: the probabilities of the robot's actions in the two cases
* `d`, `hx`: the densities at the two starts agree up to `d` bits
* `e`, `τ`, `hq`: they are nearly shifted by `2 ^ τ`, up to `e` bits
* `h`: the player
* `x`, `x'`: the two starts (implicit)
* `y`: the landing (implicit)

The result is an equality up to a factor. -/
theorem densAt_shift (hO : O.Fits) (hζ : 0 < m.ζ) (hp : 0 < m.p₀)
    (haim : ∀ h o j c x y, 0 ≤ O.aimIf h o j c x y) {q q' : Ar → ℝ} (h0 : ∀ c, 0 ≤ q c)
    (h1 : ∑ c, q c = 1) (h0' : ∀ c, 0 ≤ q' c) (h1' : ∑ c, q' c = 1) {d e τ : ℝ}
    (hq : ∀ c, Upto e (q' c) (2 ^ τ * q c)) (h : H) {x x' y : S}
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

/-- What a cell adds per volume is nearly what its points add, if the robot's probabilities on the
grid are nearly shifted by the factor `2 ^ τ`.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `m`, `[Fintype A]`, `hO`,
  `hζ`, `hp`, `haim`, `q`, `q'`, `h0`, `h1`, `h0'`, `h1'`, `e`, `τ`, `hq`, `h`, `x`: as in
  `densAt_shift`
* `r`: the grid (implicit)
* `ω`, `a`, `s`, `b`, `t`, `hv`: the data vary within the cells by at most as many bits as in
  `Varies`
* `[MeasurableSingletonClass S]`: single states are measurable
* `z`: the landing (implicit)
* `hz`: its cell has a volume

The result is an equality up to a factor. -/
theorem densOn_shift [MeasurableSingletonClass S] (hO : O.Fits) (hv : O.Varies r ω a s b t)
    (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (haim : ∀ h o j c x y, 0 ≤ O.aimIf h o j c x y)
    {q q' : Ar → ℝ} (h0 : ∀ c, 0 ≤ q c) (h1 : ∑ c, q c = 1) (h0' : ∀ c, 0 ≤ q' c)
    (h1' : ∑ c, q' c = 1) {e τ : ℝ} (hq : ∀ c, Upto e (q' c) (2 ^ τ * q c)) (h : H) (x : S)
    {z : S} (hz : O.vol.real (r ⁻¹' {r z}) ≠ 0) :
    Upto (m.ζ * (a + e)) (O.densOn m r q' h x z) (2 ^ (m.ζ * τ) * O.densAt m q h x z) := by
  have hq2 := hO (fun _ => q') ⟨fun _ => h0', fun _ => h1'⟩
  have h2 := WideModel.gridDens_upto (m := m) (a := a) hq2 (r := r) (fun h o j x z z' hz => by
    show ∑ c, _ ≤ 2 ^ a * ∑ c, _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hv.land h o j c x z z' hz) (h0' c)) hζ hp h x hz
  have h3 := densAt_shift (m := m) (d := 0) hO hζ hp haim h0 h1 h0' h1' hq h (x := x) (x' := x)
    (y := z) fun o j c => upto_self le_rfl (haim h o j c x z)
  have h4 := h2.trans h3
  rw [add_zero, ← mul_add] at h4
  exact h4

omit [Fintype Ar] [Fintype A] in
/-- The lack of power if the counts are nearly shifted by the factor `2 ^ (ζ τ)`.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `m`, `hζ`, `e`, `τ`: as in `densAt_shift`
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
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

variable [TopologicalSpace J] [CompactSpace J] [Nonempty J] [PseudoMetricSpace S] [CompactSpace S]
  [BorelSpace S] [MeasurableSingletonClass S] [Fintype H] [Nonempty H] [Nonempty Ar]
  {Vbar : H → S → ℝ} {VLbar : S → ℝ} {u : Option H × S → ℝ}

omit [Nonempty J] [MeasurableSingletonClass S] [Fintype H] [Nonempty H] [Nonempty Ar] in
/-- What the landings add to a count is integrable.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `m`, `[Fintype A]`, `hζ`,
  `h`, `q`, `h0`, `h1`, `x`: as in `densAt_shift`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[TopologicalSpace J]`: nearness of ways to aim
* `[CompactSpace J]`: the ways to aim form a compact space
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `u`, `hg`: the numbers of all states; they are tame and stay away from 0
* `hO`: the conditions on the data

The result is an integrability. -/
theorem integrable_loop (hO : O.Ok) (hζ : 0 < m.ζ) (hg : O.Good u) (h : H) {q : Ar → ℝ}
    (h0 : ∀ c, 0 ≤ q c) (h1 : ∑ c, q c = 1) (x : S) :
    Integrable (fun z => O.densAt m q h x z * u (some h, z)) O.vol := by
  have := hO.vol_fin
  obtain ⟨M, hM⟩ := (hg.tame (some h)).bdd
  obtain ⟨B, hB⟩ := exists_densAt_le (m := m) hO hζ h
  refine Integrable.of_bound ((measurable_densAt hO hζ h ⟨q, h0, h1⟩ x).mul
    (hg.tame (some h)).meas).aestronglyMeasurable (|B| * |M|) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul ((hB ⟨q, h0, h1⟩ x z).trans (le_abs_self B)) ((hM z).trans (le_abs_self M))
    (abs_nonneg _) (abs_nonneg _)

omit [Fintype A] [CompactSpace J] [Nonempty J] [MeasurableSingletonClass S] [Fintype H]
  [Nonempty H] in
/-- The mean of the counts of powerlessness after an action is positive.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideOpen` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `[TopologicalSpace J]`: nearness of ways to aim
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[Nonempty Ar]`: the robot has an action
* `u`, `hg`: the numbers of all states; they are tame and stay away from 0
* `hO`: the conditions on the data
* `c`: the robot's action
* `x`: the state (implicit)
* `hx`: the model goes on there

The result is an integrability and an inequality. -/
theorem after_pos (hO : O.Ok) (hg : O.Good u) (c : Ar) {x : S} (hx : x ∉ O.terminal) :
    Integrable (fun z => O.move c x z * u (none, z)) O.vol ∧
      0 < ∫ z, O.move c x z * u (none, z) ∂O.vol := by
  classical
  have hW := hO.under_one (Classical.arbitrary Ar)
  obtain ⟨d, hd, hdu⟩ := hg.away
  obtain ⟨M, hM⟩ := (hg.tame none).bdd
  exact ⟨WideModel.integrable_move_mul hW c x (hg.tame none).meas hM,
    hd.trans_le (WideModel.le_mean_move hW c hx (hg.tame none).meas hM fun z _ => hdu z)⟩

omit [Fintype A] [CompactSpace J] [Nonempty J] [MeasurableSingletonClass S] [Fintype H]
  [Nonempty H] in
/-- **How much the robot's rule varies within a cell**: nearly by a common factor `2 ^ τ`, with
`|τ| ≤ β b/η`, and up to as many bits.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `[TopologicalSpace J]`,
  `[BorelSpace S]`, `[Nonempty Ar]`, `u`, `hO`, `hg`, `x`, `hx`: as in `after_pos`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `r`: the grid (implicit)
* `ω`, `a`, `s`, `b`, `t`, `hv`: the data vary within the cells by at most as many bits as in
  `Varies`
* `m`: the parameters of the metric (implicit)
* `hη`: `η` is positive
* `hβ`: `β` is not negative

The result is the existence of such a factor. -/
theorem rule_start (hO : O.Ok) (hv : O.Varies r ω a s b t) (hη : 0 < m.η) (hβ : 0 ≤ m.β)
    (hg : O.Good u) {x : S} (hx : x ∉ O.terminal) :
    ∃ τ : ℝ, |τ| ≤ m.β * (b / m.η) ∧ ∀ c, Upto (m.β * (b / m.η)) (O.ruleFor m id u (r x) c)
      (2 ^ τ * O.ruleFor m id u x c) := by
  classical
  have hx' : r x ∉ O.terminal := fun h' => hx ((hv.end_iff x).1 h')
  obtain ⟨d, hd, hdu⟩ := hg.away
  obtain ⟨τ, h1, h2⟩ := soft_shift (t := Finset.univ) (β := m.β) (b := b / m.η)
    Finset.univ_nonempty hβ
    (Q := fun c => levelL m.η
      (if x ∈ O.terminal then 1 else ∫ z, O.move c x z * u (none, id z) ∂O.vol))
    (Q' := fun c => levelL m.η
      (if r x ∈ O.terminal then 1 else ∫ z, O.move c (r x) z * u (none, id z) ∂O.vol))
    fun o _ => by
      simp only [hx, hx', ite_false, id]
      rw [abs_sub_comm]
      refine (levelL_upto hη (after_pos hO hg o hx').2 (after_pos hO hg o hx).2).2 ?_
      rw [mul_div_cancel₀ _ hη.ne']
      refine upto_integral (after_pos hO hg o hx').1 (after_pos hO hg o hx).1
        (Eventually.of_forall fun z => ?_)
      have h2 := (hv.act o x hx z).const_mul (hd.le.trans (hdu z))
      simpa only [mul_comm (u (none, z))] using h2
  exact ⟨τ, h1, fun c => h2 c (Finset.mem_univ c)⟩

variable {φ φ' : S → Ar → ℝ}

omit [Nonempty J] [MeasurableSingletonClass S] [Nonempty H] in
/-- How much the counts of a robot that follows its rule vary within a cell, with the shift of the
robot's probabilities.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideOpen` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `r`: the grid (implicit)
* `ω`, `a`, `s`, `b`, `t`, `hv`: the data vary within the cells by at most as many bits as in
  `Varies`
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[TopologicalSpace J]`: nearness of ways to aim
* `[CompactSpace J]`: the ways to aim form a compact space
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[Fintype H]`: finitely many players
* `[Nonempty Ar]`: the robot has an action
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `u`, `hu`, `hg`: its metric; the numbers are tame and stay away from 0
* `φ`, `hφ`: the robot's behaviour on the continuum: probabilities of its actions at each state
* `hO`: the conditions on the data
* `hζ`: `ζ` is positive
* `hη`: `η` is positive
* `hβ`: `β` is not negative
* `hp`: the reference chance `p₀` is positive
* `hφu`: the behaviour is the soft rule for these numbers where the model goes on
* `x`: the state (implicit)
* `hx`: the model goes on there

The result is the existence of such a factor, the same for the probabilities and for the counts. -/
theorem start_shift (hO : O.Ok) (hv : O.Varies r ω a s b t) (hζ : 0 < m.ζ) (hη : 0 < m.η)
    (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hφ : IsBehaviour φ)
    (hu : O.IsMetric m (O.densAt m) id Vbar VLbar φ u)
    (hφu : ∀ x ∉ O.terminal, φ x = O.ruleFor m id u x) (hg : O.Good u) {x : S}
    (hx : x ∉ O.terminal) :
    ∃ τ : ℝ, |τ| ≤ m.β * (b / m.η) ∧
      (∀ c, Upto (m.β * (b / m.η)) (φ (r x) c) (2 ^ τ * φ x c)) ∧
      ∀ h, Upto (m.ζ * (m.β * (b / m.η) + s)) (u (some h, r x))
        (2 ^ (m.ζ * τ) * u (some h, x)) := by
  have hx' : r x ∉ O.terminal := fun h' => hx ((hv.end_iff x).1 h')
  obtain ⟨τ, h1, h2⟩ := rule_start hO hv hη hβ hg hx
  rw [← hφu x hx, ← hφu (r x) hx'] at h2
  refine ⟨τ, h1, h2, fun h => ?_⟩
  rw [((hu (r x)).1 h), ((hu x).1 h), countAt, countAt, ite_eq_right hx, ite_eq_right hx']
  refine count_shift (integrable_loop hO hζ hg h (hφ.nonneg _) (hφ.sum_one _) _)
    (integrable_loop hO hζ hg h (hφ.nonneg _) (hφ.sum_one _) _) ?_
      (Eventually.of_forall fun y => ?_)
  · rw [abs_mul, abs_of_pos hζ]
    exact mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_right hv.start_nonneg)) hζ.le
  · have h3 := (densAt_shift (m := m) hO.fits hζ hp hO.aim_nonneg (hφ.nonneg x) (hφ.sum_one x)
      (hφ.nonneg (r x)) (hφ.sum_one (r x)) h2 h (y := y)
        fun o j c => hv.start h o j c x hx y).const_mul (hg.nonneg h y)
    rw [mul_left_comm] at h3
    simpa only [id, mul_comm (u (some h, y))] using h3

omit [Nonempty J] [MeasurableSingletonClass S] [Nonempty H] in
/-- How much the counts of a robot that follows its rule vary within a cell.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `r`, `ω`, `a`, `s`, `b`,
  `t`, `m`, `[Fintype A]`, `[TopologicalSpace J]`, `[CompactSpace J]`, `[BorelSpace S]`,
  `[Fintype H]`, `[Nonempty Ar]`, `Vbar`, `VLbar`, `u`, `φ`, `hO`, `hv`, `hζ`, `hη`, `hβ`, `hp`,
  `hφ`, `hu`, `hφu`, `hg`, `x`: as in `start_shift`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `hVb`: the counts where the model ends vary within the cells by at most `ζ s` bits
* `h1`: the counts where the model ends are at least 1
* `h`: the player

The result is an equality up to a factor. -/
theorem count_start (hO : O.Ok) (hv : O.Varies r ω a s b t) (hζ : 0 < m.ζ) (hη : 0 < m.η)
    (hβ : 0 ≤ m.β) (hp : 0 < m.p₀)
    (hVb : ∀ h, ∀ x ∈ O.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (hφ : IsBehaviour φ)
    (hu : O.IsMetric m (O.densAt m) id Vbar VLbar φ u)
    (hφu : ∀ x ∉ O.terminal, φ x = O.ruleFor m id u x) (hg : O.Good u) (h : H) (x : S) :
    Upto (m.ζ * (s + 2 * (m.β * (b / m.η)))) (u (some h, r x)) (u (some h, x)) := by
  have hq : 0 ≤ m.β * (b / m.η) := mul_nonneg hβ (div_nonneg hv.act_nonneg hη.le)
  by_cases hx : x ∈ O.terminal
  · rw [((hu (r x)).1 h), ((hu x).1 h), countAt, countAt, ite_eq_left ((hv.end_iff x).2 hx),
      ite_eq_left hx]
    refine (hVb h x hx).mono (zero_le_one.trans (h1 h _)) (zero_le_one.trans (h1 h _)) ?_
    nlinarith [mul_nonneg hζ.le hq]
  · obtain ⟨τ, h2, -, h3⟩ := start_shift hO hv hζ hη hβ hp hφ hu hφu hg hx
    refine ((h3 h).trans (upto_shift _ (hg.nonneg h x))).mono (hg.nonneg h _) (hg.nonneg h _) ?_
    rw [abs_mul, abs_of_pos hζ, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hζ.le

omit [Fintype Ar] [Fintype A] [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [PseudoMetricSpace S] [CompactSpace S] [BorelSpace S] [MeasurableSingletonClass S] [Fintype H]
  [Nonempty H] [Nonempty Ar] [MeasurableSpace S] in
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

omit [Fintype Ar] [Fintype A] [TopologicalSpace J] [CompactSpace J] [Nonempty J]
  [PseudoMetricSpace S] [CompactSpace S] [BorelSpace S] [MeasurableSingletonClass S] [Fintype H]
  [Nonempty H] [Nonempty Ar] [MeasurableSpace S] in
/-- The factor per move of `near_rule_sharp`, times `η`.

* `m`: the parameters of the metric (implicit)
* `hη`: `η` is positive

The result is an equality. -/
theorem mul_pace (hη : 0 < m.η) : m.η * pace m = m.η + 2 * max m.η 1 * m.β := by
  have h : m.η * max 1 (1 / m.η) = max m.η 1 := by
    rw [mul_max_of_nonneg _ _ hη.le, mul_one, mul_one_div_cancel hη.ne']
  rw [pace, mul_add, mul_one, ← h]
  ring

omit [Nonempty J] [MeasurableSingletonClass S] in
/-- How much the counts of powerlessness of a robot that follows its rule vary within a cell.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `r`, `a`, `s`, `b`, `t`,
  `m`, `[Fintype A]`, `[TopologicalSpace J]`, `[CompactSpace J]`, `[BorelSpace S]`, `[Fintype H]`,
  `[Nonempty Ar]`, `Vbar`, `VLbar`, `u`, `φ`, `hO`, `hζ`, `hη`, `hβ`, `hp`, `hφ`, `hu`, `hφu`, `hg`,
  `x`: as in `start_shift`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `[Nonempty H]`: there is a player
* `hv`: the data vary within the cells by at most as many bits as in `Varies`
* `hξ`: `ξ` is positive
* `hωr`: the robot's discount rate is positive
* `h0`: the numbers of long-term power where the model ends are positive
* `hVLb`: the numbers of long-term power where the model ends vary within the cells by at most
  `η s + b + t` bits
* `hu1`: its metric; the numbers are tame and stay away from 0

The result is an equality up to a factor. -/
theorem low_start (hO : O.Ok) (hv : O.Varies r m.ωr a s b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x ∈ O.terminal, Upto (m.η * s + b + t) (VLbar (r x)) (VLbar x)) (hφ : IsBehaviour φ)
    (hu : O.IsMetric m (O.densAt m) id Vbar VLbar φ u)
    (hφu : ∀ x ∉ O.terminal, φ x = O.ruleFor m id u x) (hg : O.Good u)
    (hu1 : ∀ h x, 1 ≤ u (some h, x)) (x : S) :
    Upto (m.η * s + pace m * b + t) (u (none, r x)) (u (none, x)) := by
  classical
  have hW := hO.under_one (Classical.arbitrary Ar)
  obtain ⟨M, hM⟩ := (hg.tame none).bdd
  obtain ⟨d, hd, hdu⟩ := hg.away
  have hq : 0 ≤ m.β * (b / m.η) := mul_nonneg hβ (div_nonneg hv.act_nonneg hη.le)
  by_cases hx : x ∈ O.terminal
  · rw [(hu (r x)).2, (hu x).2, lowAt, lowAt, ite_eq_left ((hv.end_iff x).2 hx), ite_eq_left hx]
    refine (hVLb x hx).mono (h0 _).le (h0 _).le ?_
    linarith [mul_le_mul_of_nonneg_right (one_le_pace hβ) hv.act_nonneg]
  · have hx' : r x ∉ O.terminal := fun h' => hx ((hv.end_iff x).1 h')
    obtain ⟨τ, h2, h3, h4⟩ := start_shift hO hv hζ hη hβ hp hφ hu hφu hg hx
    obtain ⟨h5, h6⟩ := shift_parts (g := s) (η := m.η) hq h2
    have he : m.η * s + pace m * b + t = m.β * (b / m.η) +
        (b + (t + (m.η * s + (2 * max m.η 1 - 1) * (m.β * (b / m.η))))) := by
      have h7 : pace m * b = m.η * pace m * (b / m.η) := by field_simp
      rw [h7, mul_pace hη, add_mul, mul_div_cancel₀ _ hη.ne']
      ring
    have hl : ∀ x, 0 ≤ O.lowFor m fun h => u (some h, x) := fun x => Real.rpow_nonneg zero_le_two _
    have hst : ∀ c x y, 0 ≤ stayExp m.ωr (O.dur c x y) := fun c x y =>
      stayExp_nonneg hωr (hW.dur_nonneg c x y)
    have hin : ∀ c x y, 0 ≤ stayExp m.ωr (O.dur c x y) * O.lowFor m (fun h => u (some h, x)) +
        expFactor m.ωr (O.dur c x y) * u (none, y) := fun c x y =>
      add_nonneg (mul_nonneg (hst c x y) (hl x))
        (mul_nonneg (expFactor_pos _ _).le (hd.le.trans (hdu y)))
    have hlow := lowFor_shift (O := O) (m := m) hO.humans_pos hζ hξ hη
      (fun h => zero_lt_one.trans_le (hu1 h x)) (fun h => zero_lt_one.trans_le (hu1 h (r x))) h4
    rw [(hu (r x)).2, (hu x).2, lowAt, lowAt, ite_eq_right hx, ite_eq_right hx', he]
    refine upto_sum _ fun c _ => upto_shift_mul (hφ.nonneg x c)
      (integral_nonneg fun y => mul_nonneg (hW.move_nonneg c _ y) (hin c _ y)) (h3 c) ?_
    rw [← integral_const_mul]
    refine upto_integral ((WideModel.integrable_stay hW m c _ _ measurable_id
      (hg.tame none).meas hM).const_mul _) (WideModel.integrable_stay hW m c _ _ measurable_id
        (hg.tame none).meas hM) (Eventually.of_forall fun y => ?_)
    simp only [id]
    rw [mul_left_comm ((2 : ℝ) ^ τ)]
    have hy := hd.le.trans (hdu y)
    have hs := stay_shift (hv.dur_start c x y) hωr (hW.dur_nonneg c x y) (hl x) (hl (r x)) hy hy
      hlow (upto_self (mul_nonneg hη.le hv.start_nonneg) hy) h5 h6
    exact (hv.act c x hx y).mul hs (hW.move_nonneg c _ y) (hW.move_nonneg c _ y)
      (mul_nonneg (Real.rpow_nonneg zero_le_two _) (hin c (r x) y)) (hin c x y)

omit [Nonempty J] in
/-- **How the errors of a grid feed back through the robot's own rule.** Let
`λ = 1 + 2β max(1, 1/η)` and `S = a + s + (λ b + 2t)/η`. If at most `n` moves are left, the numbers
on the grid differ from those on the continuum by at most `S (λ + λ² + … + λⁿ)` bits, and the
robot's probabilities by a factor of at most `2β` times as many bits.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideOpen` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `r`: the grid (implicit)
* `a`, `s`, `b`, `t`, `hv`: the data vary within the cells by at most as many bits as in `Varies`
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[TopologicalSpace J]`: nearness of ways to aim
* `[CompactSpace J]`: the ways to aim form a compact space
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[MeasurableSingletonClass S]`: single states are measurable
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `[Nonempty Ar]`: the robot has an action
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
* `u`, `hu`, `hg`, `hu1`: its metric; the numbers are tame and stay away from 0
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
* `hVb`: the counts where the model ends vary within the cells by at most `ζ s` bits
* `h1`: the counts where the model ends are at least 1
* `h0`: the numbers of long-term power where the model ends are positive
* `hVLb`: the numbers of long-term power where the model ends vary within the cells by at most
  `η s + b + t` bits
* `hφu`: the behaviour is the soft rule for these numbers where the model goes on
* `x`: the state

The result has three parts, each an equality up to a factor: for the counts of the persons, for the
count of powerlessness, and for the probabilities. -/
theorem loop_upto {u' : Option H × S → ℝ} (hO : O.Ok) (hv : O.Varies r m.ωr a s b t)
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr)
    (hVb : ∀ h, ∀ x ∈ O.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x))
    (h1 : ∀ h x, 1 ≤ Vbar h x) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x ∈ O.terminal, Upto (m.η * s + b + t) (VLbar (r x)) (VLbar x)) (hφ : IsBehaviour φ)
    (hu : O.IsMetric m (O.densAt m) id Vbar VLbar φ u)
    (hφu : ∀ x ∉ O.terminal, φ x = O.ruleFor m id u x) (hg : O.Good u)
    (hu1 : ∀ h x, 1 ≤ u (some h, x)) (hφ' : IsBehaviour φ')
    (hu' : O.IsMetric m (O.densOn m r) r Vbar VLbar φ' u')
    (hφu' : ∀ x ∉ O.terminal, φ' x = O.ruleFor m r u' x) (x : S) :
    (∀ h, Upto (m.ζ * m.gap a s b t (O.rank x)) (u' (some h, x)) (u (some h, x))) ∧
    Upto (m.η * m.gap a s b t (O.rank x)) (u' (none, x)) (u (none, x)) ∧
    (x ∉ O.terminal → ∀ c, Upto (2 * (m.β * m.gap a s b t (O.rank x))) (φ' x c) (φ x c)) := by
  classical
  have hvol := hO.vol_fin
  have hW := hO.under_one (Classical.arbitrary Ar)
  obtain ⟨M, hM⟩ := (hg.tame none).bdd
  obtain ⟨d, hd, hdu⟩ := hg.away
  obtain ⟨M', hM'⟩ := (r.map fun y => u' (none, y)).exists_forall_norm_le
  have hbη : 0 ≤ b / m.η := div_nonneg hv.act_nonneg hη.le
  have htη : 0 ≤ t / m.η := div_nonneg hv.dur_nonneg hη.le
  have hθβ : 1 + 2 * m.β ≤ pace m := by
    have := mul_le_mul_of_nonneg_left (le_max_left 1 (1 / m.η)) (mul_nonneg zero_le_two hβ)
    rw [pace]
    linarith
  have hθ1 : 1 ≤ pace m := one_le_pace hβ
  have hθ0 : 0 < pace m := zero_lt_one.trans_le hθ1
  have hθη := mul_pace (m := m) hη
  unfold MetricPar.gap
  set θ := pace m
  have hθb : 0 ≤ θ * (b / m.η) := mul_nonneg hθ0.le hbη
  have hD : a + s + (θ * b + 2 * t) / m.η = a + s + θ * (b / m.η) + 2 * (t / m.η) := by ring
  set D := a + s + (θ * b + 2 * t) / m.η
  have hD0 : 0 ≤ D := hD ▸ add_nonneg (add_nonneg (add_nonneg hv.land_nonneg hv.start_nonneg) hθb)
    (mul_nonneg zero_le_two htη)
  induction hn : O.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hF := feed_nonneg hθ0.le hD0 n
    by_cases hx : x ∈ O.terminal
    · refine ⟨fun h => ?_, ?_, fun h => absurd hx h⟩
      · rw [(hu' x).1 h, (hu x).1 h, countAt, countAt, ite_eq_left hx, ite_eq_left hx]
        exact upto_self (mul_nonneg hζ.le hF) (zero_le_one.trans (h1 h x))
      · rw [(hu' x).2, (hu x).2, lowAt, lowAt, ite_eq_left hx, ite_eq_left hx]
        exact upto_self (mul_nonneg hη.le hF) (h0 x).le
    · obtain ⟨g, hgF⟩ : ∃ g, θ * (g + t / m.η) = feed θ D n :=
        ⟨feed θ D n / θ - t / m.η, by rw [sub_add_cancel, mul_div_cancel₀ _ hθ0.ne']⟩
      have hlow : ∀ z, O.rank z < O.rank x → feed θ D (O.rank z) + D ≤ g + t / m.η := fun z hz => by
        refine le_of_mul_le_mul_left ?_ hθ0
        rw [← feed_succ, hgF]
        exact feed_mono hθ0.le hD0 (by rw [← hn]; exact hz)
      have hg0 : 0 ≤ g := by
        obtain ⟨z, hz⟩ := WideModel.exists_lower hW (Classical.arbitrary Ar) hx
        linarith [hlow z hz, hD, feed_nonneg hθ0.le hD0 (O.rank z), hv.land_nonneg,
          hv.start_nonneg]
      have hih := fun z (hz : O.rank z < O.rank x) =>
        ih (O.rank (r z)) (by rw [hv.rank_eq, ← hn]; exact hz) (r z) rfl
      have hL : ∀ z, O.rank z < O.rank x → Upto (m.η * g) (u' (none, r z)) (u (none, z)) := by
        intro z hz
        have h2 := (hih z hz).2.1.trans (low_start hO hv hζ hξ hη hβ hp hωr h0 hVLb hφ hu hφu hg
          hu1 z)
        rw [hv.rank_eq] at h2
        refine h2.mono (h2.pos (hd.trans_le (hdu z))).le (hd.le.trans (hdu z)) ?_
        have h3 := mul_le_mul_of_nonneg_left (hlow z hz) hη.le
        have h4 : m.η * D = m.η * a + (m.η * s + θ * b + 2 * t) := by
          rw [hD]
          field_simp
          ring
        rw [mul_add, h4, mul_add, mul_div_cancel₀ _ hη.ne'] at h3
        linarith [mul_nonneg hη.le hv.land_nonneg]
      have hV : ∀ z, O.rank z < O.rank x → ∀ h,
          Upto (m.ζ * (g - a)) (u' (some h, r z)) (u (some h, z)) := by
        intro z hz h
        have h2 := ((hih z hz).1 h).trans (count_start hO hv hζ hη hβ hp hVb h1 hφ hu hφu hg h z)
        rw [hv.rank_eq, ← mul_add] at h2
        refine h2.mono (h2.pos (zero_lt_one.trans_le (hu1 h z))).le (zero_le_one.trans (hu1 h z))
          (mul_le_mul_of_nonneg_left ?_ hζ.le)
        linarith [hlow z hz, hD, mul_le_mul_of_nonneg_right hθβ hbη]
      have hval : ∀ c, Upto (m.η * g) (∫ z, O.move c x z * u' (none, r z) ∂O.vol)
          (∫ z, O.move c x z * u (none, z) ∂O.vol) := fun c => by
        refine upto_integral (WideModel.integrable_move_mul hW c x
          (r.map fun y => u' (none, y)).measurable hM') (after_pos hO hg c hx).1
            (Eventually.of_forall fun z => ?_)
        rcases lt_or_ge (O.rank z) (O.rank x) with hzx | hzx
        · exact (hL z hzx).const_mul (hW.move_nonneg c x z)
        · rw [hO.move_rank c x hx z hzx, zero_mul, zero_mul]
          exact upto_zero_zero _
      obtain ⟨τ, hτ, hrule⟩ : ∃ τ : ℝ, |τ| ≤ m.β * g ∧
          ∀ c, Upto (m.β * g) (φ' x c) (2 ^ τ * φ x c) := by
        obtain ⟨τ, h2, h3⟩ := soft_shift (t := Finset.univ) (β := m.β) (b := g)
          Finset.univ_nonempty hβ
          (Q := fun c => levelL m.η
            (if x ∈ O.terminal then 1 else ∫ z, O.move c x z * u (none, id z) ∂O.vol))
          (Q' := fun c => levelL m.η
            (if x ∈ O.terminal then 1 else ∫ z, O.move c x z * u' (none, r z) ∂O.vol))
          fun o _ => by
            simp only [hx, ite_false, id]
            rw [abs_sub_comm]
            have h2 := (after_pos hO hg o hx).2
            exact (levelL_upto hη ((hval o).pos h2) h2).2 (hval o)
        refine ⟨τ, h2, fun c => ?_⟩
        rw [hφu x hx, hφu' x hx]
        exact h3 c (Finset.mem_univ c)
      have hx0 : 0 ≤ m.β * g := mul_nonneg hβ hg0
      have hcount : ∀ h, Upto (m.ζ * (m.β * g + g)) (u' (some h, x))
          (2 ^ (m.ζ * τ) * u (some h, x)) := fun h => by
        rw [(hu' x).1 h, (hu x).1 h, countAt, countAt, ite_eq_right hx, ite_eq_right hx]
        refine count_shift ?_ (integrable_loop hO hζ hg h (hφ.nonneg _) (hφ.sum_one _) _) ?_ ?_
        · exact WideModel.integrable_cell (W := O.under φ) hvol r fun y => (∑ o : Option A,
            (o.elim 1 (O.actW h) / m.p₀) ^ (1 - m.ζ) *
              ((O.under fun _ => φ' x).cellChance r h o x y / O.vol.real (r ⁻¹' {y})) ^ m.ζ) *
                u' (some h, y)
        · rw [abs_mul, abs_of_pos hζ]
          exact mul_le_mul_of_nonneg_left (hτ.trans (le_add_of_nonneg_right hg0)) hζ.le
        · filter_upwards [ae_cell_ne_zero O.vol r] with z hz
          rcases lt_or_ge (O.rank z) (O.rank x) with hzx | hzx
          · have h2 := densOn_shift hO.fits hv hζ hp hO.aim_nonneg (hφ.nonneg x) (hφ.sum_one x)
              (hφ'.nonneg x) (hφ'.sum_one x) hrule h x hz
            have h3 := hV z hzx h
            have hd1 : 0 ≤ 2 ^ (m.ζ * τ) * O.densAt m (φ x) h x z :=
              mul_nonneg (Real.rpow_nonneg zero_le_two _)
                (densAt_nonneg hO hp h ⟨φ x, hφ.nonneg x, hφ.sum_one x⟩ x z)
            have hu3 := zero_lt_one.trans_le (hu1 h z)
            have h4 := h2.mul h3 (nonneg_of_mul_nonneg_right (hd1.trans h2.2)
              (Real.rpow_pos_of_pos two_pos _)) hd1 (h3.pos hu3).le hu3.le
            have e : m.ζ * (a + m.β * g) + m.ζ * (g - a) = m.ζ * (m.β * g + g) := by ring
            rwa [e, mul_assoc] at h4
          · rw [(lowersOn hO.fits hζ hv.rank_eq).dens_zero _ (hφ'.nonneg x) (hφ'.sum_one x) h x hx z
              (hzx.trans_eq (hv.rank_eq z).symm), (lowers hO.fits hζ).dens_zero _ (hφ.nonneg x)
                (hφ.sum_one x) h x hx z hzx, zero_mul, zero_mul, mul_zero]
            exact upto_zero_zero _
      have hgt : g ≤ g + t / m.η := le_add_of_nonneg_right htη
      have hgF' : (1 + 2 * m.β) * g ≤ feed θ D n := hgF ▸ mul_le_mul hθβ hgt hg0 hθ0.le
      have hupos := fun h => zero_lt_one.trans_le (hu1 h x)
      have hupos' : ∀ h, 0 < u' (some h, x) := fun h =>
        (hcount h).pos (mul_pos (Real.rpow_pos_of_pos two_pos _) (hupos h))
      refine ⟨fun h => ((hcount h).trans (upto_shift _ (hupos h).le)).mono (hupos' h).le
        (hupos h).le ?_, ?_, fun _ c => ((hrule c).trans (upto_shift _ (hφ.nonneg x c))).mono
          (hφ'.nonneg x c) (hφ.nonneg x c) ?_⟩
      · rw [abs_mul, abs_of_pos hζ, ← mul_add]
        exact mul_le_mul_of_nonneg_left (by linarith) hζ.le
      · obtain ⟨h5, h6⟩ := shift_parts (g := g) (η := m.η) hx0 hτ
        have hl := lowFor_shift (O := O) (m := m) hO.humans_pos hζ hξ hη hupos hupos' hcount
        have hl0 : ∀ v : H → ℝ, 0 ≤ O.lowFor m v := fun v => Real.rpow_nonneg zero_le_two _
        have hst : ∀ c y, 0 ≤ stayExp m.ωr (O.dur c x y) := fun c y =>
          stayExp_nonneg hωr (hW.dur_nonneg c x y)
        have he : m.β * g + (t + (m.η * g + (2 * max m.η 1 - 1) * (m.β * g))) ≤
            m.η * feed θ D n := by
          have h2 : m.η * (θ * (g + t / m.η)) = m.η * θ * g + θ * t := by field_simp
          rw [← hgF, h2, hθη]
          nlinarith [mul_le_mul_of_nonneg_right hθ1 hv.dur_nonneg]
        have hin : ∀ c z, Upto (t + (m.η * g + (2 * max m.η 1 - 1) * (m.β * g)))
            (2 ^ τ * (O.move c x z * (stayExp m.ωr (O.dur c x (r z)) *
              O.lowFor m (fun h => u' (some h, x)) +
                expFactor m.ωr (O.dur c x (r z)) * u' (none, r z))))
            (O.move c x z * (stayExp m.ωr (O.dur c x z) * O.lowFor m (fun h => u (some h, x)) +
              expFactor m.ωr (O.dur c x z) * u (none, z))) := fun c z => by
          rw [mul_left_comm ((2 : ℝ) ^ τ)]
          rcases lt_or_ge (O.rank z) (O.rank x) with hzx | hzx
          · have hu3 := hd.trans_le (hdu z)
            exact (stay_shift (hv.dur_land c x z) hωr (hW.dur_nonneg c x z) (hl0 _) (hl0 _) hu3.le
              ((hL z hzx).pos hu3).le hl (hL z hzx) h5 h6).const_mul (hW.move_nonneg c x z)
          · rw [hO.move_rank c x hx z hzx, zero_mul, zero_mul]
            exact upto_zero_zero _
        have hnn : ∀ c z, 0 ≤ O.move c x z * (stayExp m.ωr (O.dur c x z) *
            O.lowFor m (fun h => u (some h, x)) + expFactor m.ωr (O.dur c x z) * u (none, z)) :=
          fun c z => mul_nonneg (hW.move_nonneg c x z) (add_nonneg (mul_nonneg (hst c z) (hl0 _))
            (mul_nonneg (expFactor_pos _ _).le (hd.le.trans (hdu z))))
        have p := Real.rpow_pos_of_pos (two_pos (α := ℝ)) τ
        have hnn' : ∀ c z, 0 ≤ O.move c x z * (stayExp m.ωr (O.dur c x (r z)) *
            O.lowFor m (fun h => u' (some h, x)) +
              expFactor m.ωr (O.dur c x (r z)) * u' (none, r z)) := fun c z =>
          nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right ((hnn c z).trans (hin c z).2)
            (Real.rpow_pos_of_pos two_pos _)) p
        rw [(hu' x).2, (hu x).2, lowAt, lowAt, ite_eq_right hx, ite_eq_right hx]
        refine (upto_sum _ fun c _ => upto_shift_mul (hφ.nonneg x c)
          (integral_nonneg (hnn' c)) (hrule c) ?_).mono
            (Finset.sum_nonneg fun c _ => mul_nonneg (hφ'.nonneg x c) (integral_nonneg (hnn' c)))
              (Finset.sum_nonneg fun c _ => mul_nonneg (hφ.nonneg x c) (integral_nonneg (hnn c))) he
        rw [← integral_const_mul]
        exact upto_integral ((WideModel.integrable_stay hW m c x _ r.measurable
          (r.map fun y => u' (none, y)).measurable hM').const_mul _)
            (WideModel.integrable_stay hW m c x _ measurable_id (hg.tame none).meas hM)
              (Eventually.of_forall (hin c))
      · have h2 : m.β * g ≤ m.β * feed θ D n := mul_le_mul_of_nonneg_left
          ((hgt.trans (le_mul_of_one_le_left (hg0.trans hgt) hθ1)).trans hgF.le) hβ
        linarith

/-- **How far the numbers of a robot that follows its own rule are off on a grid**: each count by a
factor of at most the gap in bits, times `ζ` or `η`.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideOpen` (all but the instance implicit)
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `O`: the model without a behaviour of the robot (implicit)
* `[Fintype Ar]`: finitely many actions of the robot
* `r`: the grid (implicit)
* `a`, `s`, `b`, `t`, `hv`: the data vary within the cells by at most as many bits as in `Varies`
* `m`: the parameters of the metric (implicit)
* `[Fintype A]`: finitely many own actions
* `[TopologicalSpace J]`: nearness of ways to aim
* `[CompactSpace J]`: the ways to aim form a compact space
* `[Nonempty J]`: there is a way to aim
* `[BorelSpace S]`: the measurable sets are the Borel sets
* `[MeasurableSingletonClass S]`: single states are measurable
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `[Nonempty Ar]`: the robot has an action
* `Vbar`: the counts where the model ends (implicit)
* `VLbar`: the numbers of long-term power where the model ends (implicit)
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
* `hVb`: the counts where the model ends vary within the cells by at most `ζ s` bits
* `hVL`: the numbers of long-term power where the model ends are continuous
* `h0`: the numbers of long-term power where the model ends are positive
* `hVLb`: the numbers of long-term power where the model ends vary within the cells by at most
  `η s + b + t` bits
* `x`: the state

The result has three parts, each an equality up to a factor: for the counts of the persons, for the
count of powerlessness, and for the probabilities. -/
theorem numbers_upto (hO : O.Ok) (hv : O.Varies r m.ωr a s b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ O.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x ∈ O.terminal, Upto (m.η * s + b + t) (VLbar (r x)) (VLbar x))
    (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ') (x : S) :
    (∀ h, Upto (m.ζ * m.gap a s b t (O.rank x)) ((O.under φ').gridV m r Vbar h x)
      ((O.under φ).wideV m Vbar h x)) ∧
    Upto (m.η * m.gap a s b t (O.rank x)) ((O.under φ').gridVL m r Vbar VLbar x)
      ((O.under φ).wideVL m Vbar VLbar x) ∧
    (x ∉ O.terminal → ∀ c, Upto (2 * (m.β * m.gap a s b t (O.rank x))) (φ' x c) (φ x c)) :=
  have := (⟨x⟩ : Nonempty S)
  loop_upto hO hv hζ hξ hη hβ hp hωr hVb h1 h0 hVLb hφ.1
    (isMetric_numbers hO.fits hζ Vbar VLbar hφ.1) (follows_iff.1 hφ).2
      (good_numbers hO hζ hp hωr hV h1 hVL h0 hφ)
        (fun h x => WideModel.one_le_wideV (hO.fits φ hφ.1) hζ hp h1 h x) hφ'.1
          (isMetric_numbersOn hO.fits hζ hp hv.rank_eq Vbar VLbar hφ'.1)
            ((followsOn_iff hO.fits).1 hφ').2 x

/-- **How far the robot's own rule is off on a grid**: with at most `n` moves left, by a factor of
at most `2β` times the gap in bits.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `r`, `a`, `s`, `b`, `t`,
  `m`, `[Fintype A]`, `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `[Fintype H]`, `[Nonempty H]`, `[Nonempty Ar]`, `Vbar`, `VLbar`,
  `φ`, `φ'`, `hO`, `hv`, `hζ`, `hξ`, `hη`, `hβ`, `hp`, `hωr`, `hV`, `h1`, `hVb`, `hVL`, `h0`,
  `hVLb`, `hφ`, `hφ'`, `x`: as in `numbers_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `hx`: the model goes on there
* `c`: the robot's action

The result is an equality up to a factor. -/
theorem follows_error (hO : O.Ok) (hv : O.Varies r m.ωr a s b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ O.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x ∈ O.terminal, Upto (m.η * s + b + t) (VLbar (r x)) (VLbar x))
    (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ') {x : S}
    (hx : x ∉ O.terminal) (c : Ar) :
    Upto (2 * (m.β * m.gap a s b t (O.rank x))) (φ' x c) (φ x c) :=
  (numbers_upto hO hv hζ hξ hη hβ hp hωr hV h1 hVb hVL h0 hVLb hφ hφ' x).2.2 hx c

/-- **How far each person's power is off on a grid** if the robot follows its own rule.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `r`, `a`, `s`, `b`, `t`,
  `m`, `[Fintype A]`, `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `[Fintype H]`, `[Nonempty H]`, `[Nonempty Ar]`, `Vbar`, `VLbar`,
  `φ`, `φ'`, `hO`, `hv`, `hζ`, `hξ`, `hη`, `hβ`, `hp`, `hωr`, `hV`, `h1`, `hVb`, `hVL`, `h0`,
  `hVLb`, `hφ`, `hφ'`, `x`: as in `numbers_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space
* `h`: the player

The result is a bound. -/
theorem follows_I_error (hO : O.Ok) (hv : O.Varies r m.ωr a s b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ O.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x ∈ O.terminal, Upto (m.η * s + b + t) (VLbar (r x)) (VLbar x))
    (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ') (h : H) (x : S) :
    |((O.under φ').gridHier r).metricI m (Hierarchy.singleBar Vbar) h [⟨(), x⟩]
      - (O.under φ).wideI m Vbar h x| ≤ m.gap a s b t (O.rank x) :=
  (levelI_upto hζ (one_pos.trans_le (WideModel.one_le_gridV (hO.fits φ' hφ'.1) hp r h1 h x))
    (one_pos.trans_le (WideModel.one_le_wideV (hO.fits φ hφ.1) hζ hp h1 h x))).2
      ((numbers_upto hO hv hζ hξ hη hβ hp hωr hV h1 hVb hVL h0 hVLb hφ hφ' x).1 h)

/-- **How far the power of all is off on a grid** if the robot follows its own rule.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `r`, `a`, `s`, `b`, `t`,
  `m`, `[Fintype A]`, `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `[Fintype H]`, `[Nonempty H]`, `[Nonempty Ar]`, `Vbar`, `VLbar`,
  `φ`, `φ'`, `hO`, `hv`, `hζ`, `hξ`, `hη`, `hβ`, `hp`, `hωr`, `hV`, `h1`, `hVb`, `hVL`, `h0`,
  `hVLb`, `hφ`, `hφ'`, `x`: as in `numbers_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space

The result is a bound. -/
theorem follows_P_error (hO : O.Ok) (hv : O.Varies r m.ωr a s b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ O.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x ∈ O.terminal, Upto (m.η * s + b + t) (VLbar (r x)) (VLbar x))
    (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ') (x : S) :
    |((O.under φ').gridHier r).metricP m (Hierarchy.singleBar Vbar) [⟨(), x⟩]
      - (O.under φ).wideP m Vbar x| ≤ m.gap a s b t (O.rank x) := by
  have h2 := levelP_upto (d := 0) hξ hO.humans_pos hO.humans_pos
    (fun h => follows_I_error hO hv hζ hξ hη hβ hp hωr hV h1 hVb hVL h0 hVLb hφ hφ' h x)
    fun h => upto_self (mul_zero _).ge (hO.humans_pos h).le
  rw [zero_add] at h2
  exact h2

/-- **How far long-term power is off on a grid** if the robot follows its own rule.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`, `O`, `[Fintype Ar]`, `r`, `a`, `s`, `b`, `t`,
  `m`, `[Fintype A]`, `[TopologicalSpace J]`, `[CompactSpace J]`, `[Nonempty J]`, `[BorelSpace S]`,
  `[MeasurableSingletonClass S]`, `[Fintype H]`, `[Nonempty H]`, `[Nonempty Ar]`, `Vbar`, `VLbar`,
  `φ`, `φ'`, `hO`, `hv`, `hζ`, `hξ`, `hη`, `hβ`, `hp`, `hωr`, `hV`, `h1`, `hVb`, `hVL`, `h0`,
  `hVLb`, `hφ`, `hφ'`, `x`: as in `numbers_upto`
* `[PseudoMetricSpace S]`, `[CompactSpace S]`: the states form a compact metric space

The result is a bound. -/
theorem follows_L_error (hO : O.Ok) (hv : O.Varies r m.ωr a s b t) (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 ≤ m.β) (hp : 0 < m.p₀) (hωr : 0 < m.ωr) (hV : ∀ h, Continuous (Vbar h))
    (h1 : ∀ h x, 1 ≤ Vbar h x)
    (hVb : ∀ h, ∀ x ∈ O.terminal, Upto (m.ζ * s) (Vbar h (r x)) (Vbar h x))
    (hVL : Continuous VLbar) (h0 : ∀ x, 0 < VLbar x)
    (hVLb : ∀ x ∈ O.terminal, Upto (m.η * s + b + t) (VLbar (r x)) (VLbar x))
    (hφ : O.Follows m Vbar VLbar φ) (hφ' : O.FollowsOn m r Vbar VLbar φ') (x : S) :
    |((O.under φ').gridHier r).metricL m (Hierarchy.singleBar Vbar)
      (Hierarchy.singleBar (fun _ : Unit => VLbar) ()) [⟨(), x⟩]
        - (O.under φ).wideL m Vbar VLbar x| ≤ m.gap a s b t (O.rank x) := by
  have := (⟨x⟩ : Nonempty S)
  obtain ⟨d, hd, hdu⟩ := (good_numbers hO hζ hp hωr hV h1 hVL h0 hφ).away
  have h2 := (numbers_upto hO hv hζ hξ hη hβ hp hωr hV h1 hVb hVL h0 hVLb hφ hφ' x).2.1
  have h3 : 0 < (O.under φ).wideVL m Vbar VLbar x := hd.trans_le (hdu x)
  exact (levelL_upto hη (h2.pos h3) h3).2 h2

end Loop

omit [Fintype Ar] [Fintype A] in
/-- **The variation within small cells**, for each action of the robot. If every state is at most
`δ` away from the point of its cell, the logarithms to base 2 of the densities change by at most `K`
per unit of distance with the landing and by at most `K'` and `K''` with the start, and the
durations by at most `T` bits per unit of distance, then the data vary by at most `2Kδ`, `K'δ`,
`K''δ` and `Tδ` bits within the cells.

* `H`, `A`, `Ar`, `J`, `S`, `[MeasurableSpace S]`: as in `WideOpen` (all but the instance implicit)
* `O`: the model without a behaviour of the robot (implicit)
* `r`: the grid (implicit)
* `ω`: the data vary within the cells by at most as many bits as in `Varies` (implicit)
* `[PseudoMetricSpace S]`: the distances between states
* `δ`, `hδ`, `hδ0`: a bound of the distance between a state and the point of its cell
* `K`, `K'`, `K''`, `T`, `hK`, `hK'`, `hK''`, `hT`: how much the logarithms of the data change per
  unit of distance; none is negative
* `hr`, `ht`: the point of a cell has the rank of its states, and the model ends there exactly if it
  ends at them
* `hpos`, `hmove`: the densities are not negative
* `hland`: the change of the density for people with the landing
* `hstart`, `hstart'`: the change of the densities for people and for the robot with the start
* `hd`, `hd'`: the change of the durations with the landing and with the start

The result is a bound of the variation within the cells. -/
theorem varies_of_dist [PseudoMetricSpace S] {δ K K' K'' T : ℝ} (hδ : ∀ z, dist (r z) z ≤ δ)
    (hK : 0 ≤ K) (hK' : 0 ≤ K') (hK'' : 0 ≤ K'') (hT : 0 ≤ T) (hδ0 : 0 ≤ δ)
    (hr : ∀ z, O.rank (r z) = O.rank z) (ht : ∀ z, r z ∈ O.terminal ↔ z ∈ O.terminal)
    (hpos : ∀ h o j c x y, 0 ≤ O.aimIf h o j c x y) (hmove : ∀ c x y, 0 ≤ O.move c x y)
    (hland : ∀ h o j c x z z', O.rank z = O.rank z' →
      O.aimIf h o j c x z ≤ 2 ^ (K * dist z z') * O.aimIf h o j c x z')
    (hstart : ∀ h o j c x x' y, O.rank x = O.rank x' →
      O.aimIf h o j c x y ≤ 2 ^ (K' * dist x x') * O.aimIf h o j c x' y)
    (hstart' : ∀ c x x' y, O.rank x = O.rank x' →
      O.move c x y ≤ 2 ^ (K'' * dist x x') * O.move c x' y)
    (hd : ∀ c x y, NearDur ω (T * δ) (O.dur c x (r y)) (O.dur c x y))
    (hd' : ∀ c x y, NearDur ω (T * δ) (O.dur c (r x) y) (O.dur c x y)) :
    O.Varies r ω (2 * K * δ) (K' * δ) (K'' * δ) (T * δ) where
  land_nonneg := mul_nonneg (mul_nonneg zero_le_two hK) hδ0
  start_nonneg := mul_nonneg hK' hδ0
  act_nonneg := mul_nonneg hK'' hδ0
  dur_nonneg := mul_nonneg hT hδ0
  rank_eq := hr
  end_iff := ht
  land h o j c x z z' hz := by
    have h1 : dist z z' ≤ 2 * δ := (dist_triangle z (r z) z').trans ((add_le_add
      (by rw [dist_comm]; exact hδ z) (by rw [hz]; exact hδ z')).trans_eq (two_mul δ).symm)
    have h2 : O.rank z = O.rank z' := by rw [← hr z, hz, hr]
    have h3 := (upto_of_dist hK h1 (hpos h o j c x) (hland h o j c x z z' h2)
      (hland h o j c x z' z h2.symm)).1
    rwa [mul_left_comm, ← mul_assoc] at h3
  start h o j c x _ y := upto_of_dist hK' (hδ x) (fun x => hpos h o j c x y)
    (hstart h o j c (r x) x y (hr x)) (hstart h o j c x (r x) y (hr x).symm)
  act c x _ y := upto_of_dist hK'' (hδ x) (fun x => hmove c x y) (hstart' c (r x) x y (hr x))
    (hstart' c x (r x) y (hr x).symm)
  dur_land := hd
  dur_start := hd'

end WideOpen
end SafeAgents
