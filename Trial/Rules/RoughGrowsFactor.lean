import Trial.Rules.RoughGrowsRule
import Trial.Rules.RoughSharp

/-!
# With the soft rule, the error has to grow by a factor with every move

`near_rule_sharp` in `RoughSharp.lean` says the following. If the values at the edge of the
hierarchy are wrong by at most `ε₀` bits and all chances are right, the power in a situation with
`n` moves left is wrong by at most `(1 + 2β max(1, 1/η))^n ε₀` bits, if the robot follows the soft
rule in both hierarchies. This file shows that such a factor cannot be avoided, and that it is the
least one for `η ≥ 1`. The least bounds for all `η > 0` are in `RoughGrowsLeast.lean`.

* `error_grows`: for every number `B` below `(1 + 2β)^n ε₀` there are two hierarchies like this in
  which the power differs by more than `B` bits. The same holds for the long-term level.
* `bound_grows`: so every bound that depends only on the numbers of the metric, on `ε₀` and on the
  number of moves left is at least `(1 + 2β)^n ε₀`.
* `bound_iff`: for `η ≥ 1` the numbers `(1 + 2β)^n ε₀` are the least bounds of this kind: a list of
  numbers bounds the error if and only if it is nowhere below them.

If the robot does the same in both hierarchies, there is no such factor: the error stays at `ε₀`
(`near_fixed`).

## The example

One person, one model, two actions: help or turn away (`RoughGrowsWorld.lean`). At the end the value
is `j² + T j + c σ` bits (`startAt`). Here `T` is the number of times that the robot has turned
away, `σ` is one of two sides, and `j` is a large number. So turning away is worth about `j` bits
more than helping, at every place, and the robot helps with a chance of about `2^(−βj)`.

In bits the power of the person is the power after help, plus this chance, plus a constant. The
chance in bits is `−β` times the difference of the two long-term levels. The long-term level follows
the present power, up to a constant, because everything later is much greater. Now let the end
values be wrong by `ε₀` on one side and by `−ε₀` on the other one. If the errors after the move are
`a` and `−a`, the difference of the two levels has the error `2a`, and the error before the move is
`a + β 2a = (1 + 2β) a`. On the other side it is the negative of this. So every move brings the
factor `1 + 2β`.

These statements hold in the limit of large `j`. `chain_tends` has the limits, `rest_sub` the
factor.

For `η < 1` the least factor lies between `1 + 2β` and `1 + 2β/η`. Which one it is is open.
-/

namespace SafeAgents.Rough

open Hierarchy Constrained OpenHier Filter Topology

variable {m : MetricPar}

/-- **the values at the end of the example**: `j² + T j + c σ` bits, where `T` is the number of
times that the robot has turned away and `σ` is the side.

* `c`: what is added to the value at the end on each side, in bits
* `j`: a large number: the statements hold in the limit of large `j`
* `x`: the place

The result is a number of bits. -/
def startAt (c : Bool → ℝ) (j : ℕ) (x : Place) : ℝ := (j : ℝ) ^ 2 + x.away * j + c x.side

/-- the part of the levels that grows with `j`, at a place with `k` moves left: `j² + T j − k β j`.

* `β`: how decidedly the robot acts
* `k`: the number of moves left
* `T`: how often the robot has turned away
* `j`: a large number: the statements hold in the limit of large `j`

The result is a number of bits. -/
def leading (β : ℝ) (k T j : ℕ) : ℝ := (j : ℝ) ^ 2 + T * j - k * β * j

/-- what each move adds to the power, apart from the chance of help, in the limit.

* `m`: the numbers of the metric

The result is a number of bits. -/
noncomputable def pathBits (m : MetricPar) : ℝ := 1 / m.ζ * Real.logb 2 (pathFactor m)

/-- how much greater the long-term level is than the power, in the limit, if there are moves left.

* `m`: the numbers of the metric

The result is a number of bits. -/
noncomputable def timeBits (m : MetricPar) : ℝ := -(1 / m.η) * Real.logb 2 (stayExp m.ωr 1)

/-- **the part of the power that stays bounded when `j` grows**, for each number of moves left and
each side. With each move the difference between the two sides is added `β` times.

* `m`: the numbers of the metric
* `c`: what is added to the value at the end on each side, in bits

The result is a number of bits for each number of moves left and each side. -/
noncomputable def rest (m : MetricPar) (c : Bool → ℝ) : ℕ → Bool → ℝ
  | 0, σ => c σ
  | k + 1, σ => rest m c k σ + m.β * (rest m c k σ - rest m c k (!σ)) + pathBits m

/-- the difference between the long-term level and the power in the limit, for each number of moves
left. At the end it is 0.

* `m`: the numbers of the metric

The result is a number of bits for each number of moves left. -/
noncomputable def lag (m : MetricPar) : ℕ → ℝ
  | 0 => 0
  | _ + 1 => timeBits m

/-- the leading part grows without bound.

* `β`: how decidedly the robot acts
* `k`: the number of moves left
* `T`: how often the robot has turned away

The result is the limit. -/
theorem leading_tends (β : ℝ) (k T : ℕ) : Tendsto (fun j => leading β k T j) atTop atTop := by
  have h1 : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun j : ℕ => (j : ℝ) + (T - k * β)) atTop atTop :=
    tendsto_atTop_add_const_right _ _ h1
  refine (h1.atTop_mul_atTop₀ h2).congr fun j => ?_
  unfold leading
  ring

/-- **each move multiplies the difference by `1 + 2β`**, if the two lists of end values differ by
`d` on one side and by `−d` on the other one.

* `m`: the numbers of the metric (implicit)
* `c`: what is added to the value at the end on each side, in bits (implicit)
* `c'`: other numbers to be added (implicit)
* `d`: the difference on the first side (implicit)
* `h`: `∀ (σ : Bool), c' σ - c σ = bif σ then d else -d`
* `k`: the number of moves left
* `σ`: the side

The result is the equation. -/
theorem rest_sub {c c' : Bool → ℝ} {d : ℝ} (h : ∀ σ, c' σ - c σ = cond σ d (-d)) :
    ∀ k σ, rest m c' k σ - rest m c k σ = (1 + 2 * m.β) ^ k * cond σ d (-d)
  | 0, σ => by simpa [rest] using h σ
  | k + 1, σ => by
    have h1 := rest_sub h k σ
    have h2 := rest_sub h k (!σ)
    have h3 : cond (!σ) d (-d) = -cond σ d (-d) := by cases σ <;> simp
    rw [h3] at h2
    simp only [rest, pow_succ]
    linear_combination (1 + m.β) * h1 - m.β * h2

/-- **the power and the long-term level at every place of the example, for large `j`**: the leading
part plus a constant.

* `m`: the numbers of the metric (implicit)
* `hζ`: `0 < m.ζ`
* `hξ`: `0 < m.ξ`
* `hη`: `0 < m.η`
* `hβ`: `0 < m.β`
* `hp₀`: `0 < m.p₀`
* `hω`: `0 < m.ωr`
* `c`: what is added to the value at the end on each side, in bits (implicit)
* `hc`: `∀ (σ : Bool), 0 ≤ c σ`
* `p`: for each `j`, a policy that follows the soft rule (implicit)
* `hp`: `∀ (j : ℕ), (branching m (startAt c j)).Consistent (p j)`
* `k`: the number of moves left
* `σ`: the side
* `T`: how often the robot has turned away

The result is the two limits. -/
theorem chain_tends (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) {c : Bool → ℝ} (hc : ∀ σ, 0 ≤ c σ) {p : ℕ → Sit Unit PlaceSt → Bool → ℝ}
    (hp : ∀ j, (branching m (startAt c j)).Consistent (p j)) : ∀ k σ T,
    Tendsto (fun j => powerAt m (startAt c j) (p j) ⟨k, σ, T⟩ - leading m.β k T j) atTop
        (𝓝 (rest m c k σ)) ∧
      Tendsto (fun j => longAt m (startAt c j) (p j) ⟨k, σ, T⟩ - leading m.β k T j) atTop
        (𝓝 (rest m c k σ + lag m k))
  | 0, σ, T => by
    have h1 : ∀ j, powerAt m (startAt c j) (p j) ⟨0, σ, T⟩ - leading m.β 0 T j = c σ := fun j => by
      rw [powerAt_edge hζ.ne' rfl]
      simp [startAt, leading]
    have h2 : ∀ j, longAt m (startAt c j) (p j) ⟨0, σ, T⟩ - leading m.β 0 T j = c σ := fun j => by
      rw [longAt_edge hη.ne' rfl]
      simp [startAt, leading]
    simp only [h1, h2, rest, lag, add_zero]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
  | k + 1, σ, T => by
    have hs : ∀ j x, 0 ≤ startAt c j x := fun j x => by
      have := hc x.side
      unfold startAt
      positivity
    have hj : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    obtain ⟨hi, hy⟩ := chain_tends hζ hξ hη hβ hp₀ hω hc hp k σ T
    obtain ⟨-, hz⟩ := chain_tends hζ hξ hη hβ hp₀ hω hc hp k (!σ) (T + 1)
    set i : ℕ → ℝ := fun j => powerAt m (startAt c j) (p j) ⟨k, σ, T⟩ with ei
    set y : ℕ → ℝ := fun j => longAt m (startAt c j) (p j) ⟨k, σ, T⟩ with ey
    set z : ℕ → ℝ := fun j => longAt m (startAt c j) (p j) ⟨k, !σ, T + 1⟩ with ez
    have hne : (⟨k + 1, σ, T⟩ : Place).left ≠ 0 := Nat.succ_ne_zero k
    set q : ℕ → ℝ := fun j => p j (sit ⟨k + 1, σ, T⟩) true with eq
    have hq : ∀ j, q j = firstChance m.β (y j) (z j) := fun j => (chance_true (hp j) hne).1
    have l1 : ∀ j, leading m.β k (T + 1) j - leading m.β k T j = j := fun j => by
      unfold leading
      push_cast
      ring
    have l2 : ∀ j, leading m.β k T j - leading m.β (k + 1) T j = m.β * j := fun j => by
      unfold leading
      push_cast
      ring
    -- the gap between the two actions
    have g1 : Tendsto (fun j : ℕ => z j - y j - j) atTop
        (𝓝 (rest m c k (!σ) - rest m c k σ)) := by
      have h := hz.sub hy
      rw [show rest m c k (!σ) + lag m k - (rest m c k σ + lag m k) =
        rest m c k (!σ) - rest m c k σ by ring] at h
      refine h.congr fun j => ?_
      linear_combination -(l1 j)
    have g2 : Tendsto (fun j => z j - y j) atTop atTop :=
      (g1.add_atTop hj).congr fun j => by ring
    -- the chance of help, in bits
    have b1 : Tendsto (fun j => Real.logb 2 (q j) + m.β * j) atTop
        (𝓝 (m.β * (rest m c k σ - rest m c k (!σ)))) := by
      have h := (firstChance_tends hβ g2).sub (g1.const_mul m.β)
      rw [show 0 - m.β * (rest m c k (!σ) - rest m c k σ) =
        m.β * (rest m c k σ - rest m c k (!σ)) by ring] at h
      refine h.congr fun j => ?_
      rw [hq j]
      ring
    have b2 : Tendsto (fun j => i j + Real.logb 2 (q j) - leading m.β (k + 1) T j) atTop
        (𝓝 (rest m c k σ + m.β * (rest m c k σ - rest m c k (!σ)))) := by
      refine (hi.add b1).congr fun j => ?_
      linear_combination -(l2 j)
    have b3 : Tendsto (fun j => i j + Real.logb 2 (q j)) atTop atTop :=
      (b2.add_atTop (leading_tends m.β (k + 1) T)).congr fun j => by ring
    have hE : 0 < pathFactor m := mul_pos (Real.rpow_pos_of_pos (one_div_pos.2 hp₀) _)
      (Real.rpow_pos_of_pos (Real.exp_pos _) _)
    -- the power of the person
    have hP : ∀ j, powerAt m (startAt c j) (p j) ⟨k + 1, σ, T⟩ =
        levelI m.ζ (1 + pathFactor m * (2 : ℝ) ^ (m.ζ * (i j + Real.logb 2 (q j)))) := fun j =>
      powerAt_move hζ hp₀ hω (hs j) (hp j) hne
    have c1 : Tendsto (fun j => powerAt m (startAt c j) (p j) ⟨k + 1, σ, T⟩ -
        leading m.β (k + 1) T j) atTop (𝓝 (rest m c (k + 1) σ)) := by
      have h := (level_tends hE hζ b3).add b2
      rw [show 1 / m.ζ * Real.logb 2 (pathFactor m) + (rest m c k σ +
        m.β * (rest m c k σ - rest m c k (!σ))) = rest m c (k + 1) σ by
          simp only [rest, pathBits]; ring] at h
      refine h.congr fun j => ?_
      rw [hP j]
      ring
    -- its long-term version
    set P : ℕ → ℝ := fun j => powerAt m (startAt c j) (p j) ⟨k + 1, σ, T⟩ with eP
    have d1 : Tendsto (fun j => y j - P j) atTop atTop := by
      refine ((hy.sub c1).add_atTop (hj.const_mul_atTop hβ)).congr fun j => ?_
      linear_combination -(l2 j)
    have d2 : Tendsto (fun j => z j - P j) atTop atTop :=
      (g2.atTop_add_atTop d1).congr fun j => by ring
    have hK : 0 < stayExp m.ωr 1 := by
      unfold stayExp expFactor
      have h := Real.exp_lt_exp.2 (show -(m.ωr * 1) < 0 by linarith)
      rw [Real.exp_zero] at h
      exact div_pos (sub_pos.2 h) hω
    have c2 := low_tends hK hη (h := q) (i := P) (δ := expFactor m.ωr 1)
      (fun j => by rw [hq j]; exact (firstChance_mem _ _ _).1.le)
      (fun j => by rw [hq j]; exact (firstChance_mem _ _ _).2.le) d1 d2 (Real.exp_pos _).le
    have hL : ∀ j, longAt m (startAt c j) (p j) ⟨k + 1, σ, T⟩ =
        levelL m.η ((2 : ℝ) ^ (-(m.η * P j)) * stayExp m.ωr 1 + expFactor m.ωr 1 *
          (q j * (2 : ℝ) ^ (-(m.η * y j)) + (1 - q j) * (2 : ℝ) ^ (-(m.η * z j)))) := fun j =>
      longAt_move hζ hξ hη hp₀ hω (hs j) (hp j) hne
    refine ⟨c1, (c1.add c2).congr fun j => ?_⟩
    rw [hL j]
    ring

/-- **if the robot follows the soft rule, small errors at the edge have to grow by a factor with
every move.** For every number of moves and every number of bits below `(1 + 2β)^n ε₀` there are two
hierarchies with the same chances whose values at the edge differ by at most `ε₀` bits, and in which
the powers and the long-term levels differ by more than this number of bits. They have one person,
one model and two actions of the robot, every move takes the time 1, and the long-term levels at the
edge have the same error as the powers.

* `m`: the numbers of the metric (implicit)
* `hζ`: `0 < m.ζ`
* `hξ`: `0 < m.ξ`
* `hη`: `0 < m.η`
* `hβ`: `0 < m.β`
* `hp₀`: `0 < m.p₀`
* `hω`: `0 < m.ωr`
* `ε₀`: the error of the values at the end, in bits (implicit)
* `h0`: `0 ≤ ε₀`
* `n`: the number of moves left
* `B`: a number of bits below the claimed error (implicit)
* `hB`: `B < (1 + 2 * m.β) ^ n * ε₀`

The result is the two hierarchies, with policies that follow the soft rule, and a situation with `n`
moves left. -/
theorem error_grows (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) (n : ℕ) {B : ℝ} (hB : B < (1 + 2 * m.β) ^ n * ε₀) :
    ∃ N N' : OpenHier Unit Unit Bool Unit PlaceSt, N.par = m ∧ Near N N' 0 ε₀ ∧ N.Ok ∧ N'.Ok ∧
      N.Sound ∧ N'.Sound ∧ (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) ∧
        (∀ i x a, ∀ y ∈ ((N.base.model i).moveLawOf x a).support, y.1 = 1) ∧
        ∃ p p', N.Consistent p ∧ N'.Consistent p' ∧
          ∃ s, N.base.rank s = n ∧ B < N'.P p' s - N.P p s ∧ B < N'.L p' s - N.L p s := by
  have hc : ∀ σ : Bool, 0 ≤ cond σ 0 ε₀ := fun σ => by cases σ <;> simp [h0]
  have hc' : ∀ σ : Bool, 0 ≤ cond σ ε₀ 0 := fun σ => by cases σ <;> simp [h0]
  have hs : ∀ {c : Bool → ℝ}, (∀ σ, 0 ≤ c σ) → ∀ j x, 0 ≤ startAt c j x := fun hc j x => by
    have := hc x.side
    unfold startAt
    positivity
  choose p hp _ using fun j => consistent_exactly_one
    (branching_ok (m := m) (e := startAt (fun σ => cond σ 0 ε₀) j))
  choose p' hp' _ using fun j => consistent_exactly_one
    (branching_ok (m := m) (e := startAt (fun σ => cond σ ε₀ 0) j))
  obtain ⟨h1, h2⟩ := chain_tends hζ hξ hη hβ hp₀ hω hc hp n true 0
  obtain ⟨h1', h2'⟩ := chain_tends hζ hξ hη hβ hp₀ hω hc' hp' n true 0
  have hr := rest_sub (m := m) (c := fun σ => cond σ 0 ε₀) (c' := fun σ => cond σ ε₀ 0) (d := ε₀)
    (fun σ => by cases σ <;> simp) n true
  have k1 : Tendsto (fun j => powerAt m (startAt (fun σ => cond σ ε₀ 0) j) (p' j) ⟨n, true, 0⟩ -
      powerAt m (startAt (fun σ => cond σ 0 ε₀) j) (p j) ⟨n, true, 0⟩) atTop
        (𝓝 ((1 + 2 * m.β) ^ n * ε₀)) := by
    have h := h1'.sub h1
    rw [hr] at h
    exact h.congr fun j => by ring
  have k2 : Tendsto (fun j => longAt m (startAt (fun σ => cond σ ε₀ 0) j) (p' j) ⟨n, true, 0⟩ -
      longAt m (startAt (fun σ => cond σ 0 ε₀) j) (p j) ⟨n, true, 0⟩) atTop
        (𝓝 ((1 + 2 * m.β) ^ n * ε₀)) := by
    have h := h2'.sub h2
    rw [add_sub_add_right_eq_sub, hr] at h
    exact h.congr fun j => by ring
  obtain ⟨j, hj1, hj2⟩ := ((k1.eventually (lt_mem_nhds hB)).and
    (k2.eventually (lt_mem_nhds hB))).exists
  have he : ∀ x, |startAt (fun σ => cond σ 0 ε₀) j x - startAt (fun σ => cond σ ε₀ 0) j x| ≤ ε₀ :=
    fun x => by
      unfold startAt
      cases x.side <;> simp [abs_of_nonneg h0]
  refine ⟨_, _, rfl, branching_near hζ.le hη.le h0 he, branching_ok, branching_ok,
    branching_sound hζ hp₀ hω (hs hc j), branching_sound hζ hp₀ hω (hs hc' j),
    branching_edge hη.le he h0, fun i x a y hy => ?_, p j, p' j, hp j, hp' j, sit ⟨n, true, 0⟩,
    sit_rank _, ?_, hj2⟩
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hy)]
  rw [powerAt_eq hξ.ne', powerAt_eq hξ.ne']
  exact hj1

/-- **no bound for the error of the power that depends only on the number of moves left is smaller
than `(1 + 2β)^n ε₀`.** The bound `(1 + 2β max(1, 1/η))^n ε₀` holds by `near_rule_sharp`.

* `m`: the numbers of the metric (implicit)
* `hζ`: `0 < m.ζ`
* `hξ`: `0 < m.ξ`
* `hη`: `0 < m.η`
* `hβ`: `0 < m.β`
* `hp₀`: `0 < m.p₀`
* `hω`: `0 < m.ωr`
* `ε₀`: the error of the values at the end, in bits (implicit)
* `h0`: `0 ≤ ε₀`
* `E`: a bound for the error in bits, for each number of moves left (implicit)
* `hE`: `∀ (N N' : OpenHier Unit Unit Bool Unit PlaceSt), N.par = m → Near N N' 0 ε₀ → N.Ok → N'.Ok
  → N.Sound → N'.Sound → (∀ (s : Sit Unit P`
* `n`: the number of moves left

The result is the inequality. -/
theorem bound_grows (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) {E : ℕ → ℝ}
    (hE : ∀ N N' : OpenHier Unit Unit Bool Unit PlaceSt, N.par = m → Near N N' 0 ε₀ → N.Ok →
      N'.Ok → N.Sound → N'.Sound → (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) →
        ∀ p p', N.Consistent p → N'.Consistent p' →
          ∀ s, |N.P p s - N'.P p' s| ≤ E (N.base.rank s)) (n : ℕ) :
    (1 + 2 * m.β) ^ n * ε₀ ≤ E n := by
  by_contra h
  obtain ⟨N, N', h1, h2, h3, h4, h5, h6, h7, -, p, p', h8, h9, s, h10, h11, -⟩ :=
    error_grows hζ hξ hη hβ hp₀ hω h0 n (not_le.1 h)
  have h12 := hE N N' h1 h2 h3 h4 h5 h6 h7 p p' h8 h9 s
  rw [h10, abs_sub_comm] at h12
  exact absurd ((le_abs_self _).trans h12) (not_le.2 h11)

/-- **for `η ≥ 1` the least bound is `(1 + 2β)^n ε₀`.** A list of numbers bounds the error of the
power for all pairs of hierarchies of the class if and only if it is nowhere below `(1 + 2β)^n ε₀`.
The class has one person, one model and two actions of the robot. The upper bound holds for all
hierarchies (`near_rule_sharp`).

* `m`: the numbers of the metric (implicit)
* `hζ`: `0 < m.ζ`
* `hξ`: `0 < m.ξ`
* `hη`: `1 ≤ m.η`
* `hβ`: `0 < m.β`
* `hp₀`: `0 < m.p₀`
* `hω`: `0 < m.ωr`
* `ε₀`: the error of the values at the end, in bits (implicit)
* `h0`: `0 ≤ ε₀`
* `E`: a bound for the error in bits, for each number of moves left (implicit)

The result is the equivalence. -/
theorem bound_iff (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 1 ≤ m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) {E : ℕ → ℝ} :
    (∀ N N' : OpenHier Unit Unit Bool Unit PlaceSt, N.par = m → Near N N' 0 ε₀ → N.Ok →
      N'.Ok → N.Sound → N'.Sound → (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) →
        ∀ p p', N.Consistent p → N'.Consistent p' →
          ∀ s, |N.P p s - N'.P p' s| ≤ E (N.base.rank s)) ↔
      ∀ n, (1 + 2 * m.β) ^ n * ε₀ ≤ E n := by
  have hη0 : 0 < m.η := zero_lt_one.trans_le hη
  refine ⟨fun hE n => bound_grows hζ hξ hη0 hβ hp₀ hω h0 hE n, ?_⟩
  intro hE N N' h1 h2 h3 h4 h5 h6 h7 p p' h8 h9 s
  subst h1
  refine ((near_rule_sharp h2 h7 h3 h4 h5 h6 hξ hη0 hβ.le le_rfl h0 h8 h9 s).2.1).trans ?_
  refine (Eq.le ?_).trans (hE _)
  rw [sharp, pace, max_eq_left ((div_le_one hη0).2 hη)]
  ring

end SafeAgents.Rough
