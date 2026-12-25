import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Trial.Power.CompoundSplit

/-!
# Trial: the count across a hand-over with a spread entry law (plan task 6.1)

At an exit `e` of one model the description passes to another, which is entered with the law `ε`.
For `ζ ≠ 1` the count of trajectory goals is not linear in the probabilities, so there are two ways
to count at `e` (`notes/model-families.md`, Section 7.6). With the volume `μ(w)` of the next
waypoint `w`, its discounted probability `q(y, w)` from the entry state `y` and the count `V(w)`
from it on:

* `EntryCount.inside`: the hand-over is a part of the chance to reach the next waypoint,
  `V(e) = 1 + ∑_w μ(w)^(1−ζ) (∑_y ε(y) q(y, w))^ζ V(w)`: the count of the mean row.
* `EntryCount.mean`: the mean of the counts of the entry states, `V(e) = ∑_y ε(y) V(y)`, which is
  the formula at a hand-over in a hierarchy of models (`notes/hierarchy-metric.md`).

For a law `ε` and data that are not negative:

* `inside_le_mean`: for `ζ ≥ 1` the first is at most the second (Jensen); for `0 ≤ ζ ≤ 1` it is at
  least the second (`mean_le_inside`); for `ζ = 1` they are equal (`inside_eq_mean_one`).
* `inside_eq_mean_iff`: for `ζ > 1` they are equal exactly if `q(·, w)` is constant on the support
  of `ε` for every waypoint `w` of positive volume and count.
* So "equal only if `ε` is a point mass or `ζ = 1`" is false (`not_OnlyIfPointMass`: equal rows).
  Repaired: for `ζ > 1` they are equal *for all rows* exactly if `ε` is a point mass
  (`forall_inside_eq_mean_iff`).
* Example (`Halves.inside_eq`, `Halves.mean_eq`): `ε = (1/2, 1/2)`, each entry state leads for sure
  to a waypoint of its own, volumes and counts 1, `ζ = 2`: 3/2 against 2.

What each of the two expresses is the subject of `FamilyCountRead.lean`; none is chosen here.
-/

namespace SafeAgents.EntryCount

variable {Y W : Type}

/-! ## The two ways of counting -/

/-- **The count from a row of the kernel**: `1 + ∑_w μ(w)^(1−ζ) q(w)^ζ V(w)` over the next
waypoints `w`; the 1 is the empty goal.

* `W`: the next waypoints (implicit)
* `ζ`: the exponent
* `t`: the finite set of the waypoints that count
* `μ`: the volume of each waypoint
* `q`: the discounted probability of reaching each waypoint next
* `V`: the count from each waypoint on

The result is a real. -/
noncomputable def row (ζ : ℝ) (t : Finset W) (μ q V : W → ℝ) : ℝ :=
  1 + ∑ w ∈ t, termReal ζ (μ w) (q w) * V w

/-- **The count at a hand-over, first way**: the hand-over is a part of the chance to reach the next
waypoint, so the probability of a waypoint is its mean over the entry law.

* `Y`, `W`: the entry states and the next waypoints (implicit)
* `ζ`, `t`, `μ`, `V`: as in `EntryCount.row`
* `ε`: the entry law
* `q`: the discounted probability of each waypoint from each entry state

The result is a real, the count of the mean row. -/
noncomputable def inside (ζ : ℝ) (ε : Meas ℝ Y) (t : Finset W) (μ : W → ℝ) (q : Y → W → ℝ)
    (V : W → ℝ) : ℝ :=
  row ζ t μ (fun w => Meas.expect ε fun y => q y w) V

/-- **The count at a hand-over, second way**: the mean of the counts of the entry states.

* `Y`, `W`: the entry states and the next waypoints (implicit)
* `ζ`, `ε`, `t`, `μ`, `q`, `V`: as in `EntryCount.inside`

The result is a real, `∑_y ε(y) V(y)`, where `V(y)` is the count of the row of `y`. -/
noncomputable def mean (ζ : ℝ) (ε : Meas ℝ Y) (t : Finset W) (μ : W → ℝ) (q : Y → W → ℝ)
    (V : W → ℝ) : ℝ :=
  Meas.expect ε fun y => row ζ t μ (q y) V

/-- the mean of the counts, waypoint by waypoint: the power stands inside the mean.

* `Y`, `W`: the entry states and the next waypoints (implicit)
* `ε`, `hε`: the entry law, of mass 1
* `ζ`, `t`, `μ`, `q`, `V`: as in `EntryCount.inside`

The result is `1 + ∑_w μ(w)^(1−ζ) E_ε[q(·, w)^ζ] V(w)`. -/
theorem mean_eq {ε : Meas ℝ Y} (hε : Meas.mass ε = 1) (ζ : ℝ) (t : Finset W) (μ : W → ℝ)
    (q : Y → W → ℝ) (V : W → ℝ) :
    mean ζ ε t μ q V =
      1 + ∑ w ∈ t, μ w ^ (1 - ζ) * Meas.expect ε (fun y => q y w ^ ζ) * V w := by
  have h1 : Meas.expect ε (fun _ => (1 : ℝ)) = 1 := by rw [← Meas.mass_eq_expect, hε]
  show Meas.expect ε (fun y => (1 : ℝ) + ∑ w ∈ t, termReal ζ (μ w) (q y w) * V w) = _
  rw [Meas.expect_add_fun, h1]
  congr 1
  simp only [Meas.expect, Finsupp.sum, smul_eq_mul, termReal, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => by ring

/-- **At a point mass the two ways agree**, for every exponent.

* `Y`, `W`: the entry states and the next waypoints (implicit)
* `ζ`, `t`, `μ`, `q`, `V`: as in `EntryCount.inside`
* `y`: the entry state

The result is that both are the count of `y`. -/
theorem inside_pure (ζ : ℝ) (y : Y) (t : Finset W) (μ : W → ℝ) (q : Y → W → ℝ) (V : W → ℝ) :
    inside ζ (Meas.pure y) t μ q V = row ζ t μ (q y) V ∧
      mean ζ (Meas.pure y) t μ q V = row ζ t μ (q y) V :=
  ⟨by simp only [inside, Meas.expect_pure], Meas.expect_pure _ _⟩

/-! ## The comparison -/

/-- Jensen for a power `ζ ≥ 1` under a law.

* `Y`: the outcomes (implicit)
* `ε`, `hε`: the law
* `ζ`, `hζ`: the exponent, at least 1
* `f`, `hf`: the integrand, not negative on the support

The result is `E[f]^ζ ≤ E[f^ζ]`. -/
theorem rpow_expect_le {ε : Meas ℝ Y} (hε : Meas.IsProb ε) {ζ : ℝ} (hζ : 1 ≤ ζ) {f : Y → ℝ}
    (hf : ∀ y ∈ ε.support, 0 ≤ f y) :
    Meas.expect ε f ^ ζ ≤ Meas.expect ε fun y => f y ^ ζ :=
  Real.rpow_arith_mean_le_arith_mean_rpow ε.support (fun y => ε y) f (fun y _ => hε.1 y) hε.2 hf hζ

/-- the case of equality in `rpow_expect_le`, for `ζ > 1`.

* `Y`: the outcomes (implicit)
* `ε`, `hε`: the law
* `ζ`, `hζ`: the exponent, greater than 1
* `f`, `hf`: the integrand, not negative on the support

The result: equality holds exactly if `f` is constant on the support. -/
theorem rpow_expect_eq_iff {ε : Meas ℝ Y} (hε : Meas.IsProb ε) {ζ : ℝ} (hζ : 1 < ζ) {f : Y → ℝ}
    (hf : ∀ y ∈ ε.support, 0 ≤ f y) :
    Meas.expect ε f ^ ζ = Meas.expect ε (fun y => f y ^ ζ) ↔
      ∀ y ∈ ε.support, ∀ y' ∈ ε.support, f y = f y' :=
  (strictConvexOn_rpow hζ).map_sum_eq_iff_of_pos (t := ε.support) (w := fun y => ε y) (p := f)
    (fun y hy => lt_of_le_of_ne (hε.1 y) (Ne.symm (Finsupp.mem_support_iff.1 hy))) hε.2 hf

/-- one waypoint in the two ways of counting, for `ζ ≥ 1`.

* `Y`: the entry states (implicit)
* `ζ`, `hζ`: the exponent, at least 1
* `ε`, `hε`: the entry law
* `m`, `v`, `hm`, `hv`: the volume of the waypoint and its count, not negative
* `f`, `hf`: its probability from each entry state, not negative

The result is `term(m, E[f]) v ≤ m^(1−ζ) E[f^ζ] v`. -/
theorem term_le {ζ : ℝ} (hζ : 1 ≤ ζ) {ε : Meas ℝ Y} (hε : Meas.IsProb ε) {m v : ℝ} (hm : 0 ≤ m)
    (hv : 0 ≤ v) {f : Y → ℝ} (hf : ∀ y ∈ ε.support, 0 ≤ f y) :
    termReal ζ m (Meas.expect ε f) * v ≤
      m ^ (1 - ζ) * Meas.expect ε (fun y => f y ^ ζ) * v :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_expect_le hε hζ hf) (Real.rpow_nonneg hm _)) hv

/-- **The first way counts at most as much as the second**, for `ζ ≥ 1`.

* `Y`, `W`: the entry states and the next waypoints (implicit)
* `ζ`, `hζ`: the exponent, at least 1
* `ε`, `hε`: the entry law, a probability
* `t`, `μ`, `V`, `hμ`, `hV`: the waypoints, their volumes and counts, not negative
* `q`, `hq`: the probabilities from the entry states, not negative

The result is `inside ≤ mean`. -/
theorem inside_le_mean {ζ : ℝ} (hζ : 1 ≤ ζ) {ε : Meas ℝ Y} (hε : Meas.IsProb ε) {t : Finset W}
    {μ V : W → ℝ} (hμ : ∀ w ∈ t, 0 ≤ μ w) (hV : ∀ w ∈ t, 0 ≤ V w) {q : Y → W → ℝ}
    (hq : ∀ y ∈ ε.support, ∀ w ∈ t, 0 ≤ q y w) :
    inside ζ ε t μ q V ≤ mean ζ ε t μ q V := by
  rw [mean_eq hε.2]
  exact add_le_add le_rfl (Finset.sum_le_sum fun w hw =>
    term_le hζ hε (hμ w hw) (hV w hw) fun y hy => hq y hy w hw)

/-- **For `0 ≤ ζ ≤ 1` the comparison turns round**: the power is concave there.

* `Y`, `W`: the entry states and the next waypoints (implicit)
* `ζ`, `h0`, `h1`: the exponent, between 0 and 1
* `ε`, `hε`, `t`, `μ`, `V`, `hμ`, `hV`, `q`, `hq`: as in `inside_le_mean`

The result is `mean ≤ inside`. -/
theorem mean_le_inside {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) {ε : Meas ℝ Y} (hε : Meas.IsProb ε)
    {t : Finset W} {μ V : W → ℝ} (hμ : ∀ w ∈ t, 0 ≤ μ w) (hV : ∀ w ∈ t, 0 ≤ V w)
    {q : Y → W → ℝ} (hq : ∀ y ∈ ε.support, ∀ w ∈ t, 0 ≤ q y w) :
    mean ζ ε t μ q V ≤ inside ζ ε t μ q V := by
  rw [mean_eq hε.2]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hμ w hw) _)) (hV w hw))
  exact (Real.concaveOn_rpow h0 h1).le_map_sum (t := ε.support) (w := fun y => ε y)
    (p := fun y => q y w) (fun y _ => hε.1 y) hε.2 fun y hy => hq y hy w hw

/-- **For `ζ = 1` the two ways are one**: the count is linear in the probabilities.

* `Y`, `W`: the entry states and the next waypoints (implicit)
* `ε`, `hε`: the entry law, of mass 1
* `t`, `μ`, `q`, `V`: as in `EntryCount.inside`, of any sign

The result is `inside 1 … = mean 1 …`. -/
theorem inside_eq_mean_one {ε : Meas ℝ Y} (hε : Meas.mass ε = 1) (t : Finset W) (μ : W → ℝ)
    (q : Y → W → ℝ) (V : W → ℝ) : inside 1 ε t μ q V = mean 1 ε t μ q V := by
  rw [mean_eq hε]
  simp only [inside, row, termReal, sub_self, Real.rpow_zero, Real.rpow_one]

/-- **When the two ways agree**, for `ζ > 1`: exactly if every waypoint of positive volume and
count is reached with the same probability from all entry states that the law charges.

* `Y`, `W`: the entry states and the next waypoints (implicit)
* `ζ`, `hζ`: the exponent, greater than 1
* `ε`, `hε`, `t`, `μ`, `V`, `hμ`, `hV`, `q`, `hq`: as in `inside_le_mean`

The result is the equivalence. -/
theorem inside_eq_mean_iff {ζ : ℝ} (hζ : 1 < ζ) {ε : Meas ℝ Y} (hε : Meas.IsProb ε) {t : Finset W}
    {μ V : W → ℝ} (hμ : ∀ w ∈ t, 0 ≤ μ w) (hV : ∀ w ∈ t, 0 ≤ V w) {q : Y → W → ℝ}
    (hq : ∀ y ∈ ε.support, ∀ w ∈ t, 0 ≤ q y w) :
    inside ζ ε t μ q V = mean ζ ε t μ q V ↔
      ∀ w ∈ t, 0 < μ w → 0 < V w → ∀ y ∈ ε.support, ∀ y' ∈ ε.support, q y w = q y' w := by
  rw [mean_eq hε.2, inside, row, add_right_inj, Finset.sum_eq_sum_iff_of_le fun w hw =>
    term_le hζ.le hε (hμ w hw) (hV w hw) fun y hy => hq y hy w hw]
  refine forall₂_congr fun w hw => ?_
  rw [termReal]
  rcases (hμ w hw).eq_or_lt with h0 | hμw
  · have e : (0 : ℝ) ^ (1 - ζ) = 0 := Real.zero_rpow (sub_ne_zero.2 hζ.ne)
    simp [← h0, e]
  rcases (hV w hw).eq_or_lt with h0 | hVw
  · simp [← h0]
  rw [mul_left_inj' hVw.ne', mul_right_inj' (Real.rpow_pos_of_pos hμw _).ne',
    rpow_expect_eq_iff hε hζ fun y hy => hq y hy w hw]
  exact ⟨fun h _ _ => h, fun h => h hμw hVw⟩

/-! ## The example, and the claim "only if the law is a point mass" -/

/-- **The two ways agree for all rows** exactly at a point mass, for `ζ > 1`: the repaired form of
`OnlyIfPointMass`.

* `Y`, `W`: the entry states and the next waypoints (implicit)
* `ζ`, `hζ`: the exponent, greater than 1
* `ε`, `hε`: the entry law, a probability
* `t`, `μ`, `V`, `hμ`, `hV`: as in `inside_le_mean`
* `w₀`, `hw`, `hμw`, `hVw`: a waypoint of positive volume and count

The result is the equivalence. -/
theorem forall_inside_eq_mean_iff {ζ : ℝ} (hζ : 1 < ζ) {ε : Meas ℝ Y} (hε : Meas.IsProb ε)
    {t : Finset W} {μ V : W → ℝ} (hμ : ∀ w ∈ t, 0 ≤ μ w) (hV : ∀ w ∈ t, 0 ≤ V w) {w₀ : W}
    (hw : w₀ ∈ t) (hμw : 0 < μ w₀) (hVw : 0 < V w₀) :
    (∀ q : Y → W → ℝ, (∀ y w, 0 ≤ q y w) → inside ζ ε t μ q V = mean ζ ε t μ q V) ↔
      ∃ y, ε = Meas.pure y := by
  classical
  constructor
  · intro h
    obtain ⟨y₀, hy₀⟩ : ε.support.Nonempty := by
      by_contra hn
      have h0 : ε = 0 := Finsupp.support_eq_empty.1 (Finset.not_nonempty_iff_eq_empty.1 hn)
      have h1 := hε.2
      rw [h0] at h1
      exact zero_ne_one h1
    have hq : ∀ y (w : W), (0 : ℝ) ≤ if y = y₀ then 1 else 0 := fun y _ => by
      split_ifs <;> norm_num
    have hs : ∀ y ∈ ε.support, y = y₀ := fun y hy => by
      have e := (inside_eq_mean_iff hζ hε hμ hV fun y _ w _ => hq y w).1 (h _ hq) w₀ hw hμw hVw
        y hy y₀ hy₀
      by_contra hne
      simp [hne] at e
    have hss : ε.support = {y₀} := Finset.eq_singleton_iff_unique_mem.2 ⟨hy₀, hs⟩
    have e1 := (Finsupp.support_eq_singleton.1 hss).2
    have e2 : ε y₀ = 1 := by
      have h1 := hε.2
      rwa [e1, Meas.mass, Finsupp.sum_single_index rfl] at h1
    exact ⟨y₀, by rw [e1, e2]; rfl⟩
  · rintro ⟨y, rfl⟩ q -
    exact (inside_pure ζ y t μ q V).1.trans (inside_pure ζ y t μ q V).2.symm

/-- the claim of `notes/model-families.md`, Section 7.6, as first printed: the two ways of counting
agree *only if* the entry law is a point mass or `ζ = 1`. It is false (`not_OnlyIfPointMass`).

The result is a proposition on all data that are positive (the volumes and the counts) or not
negative (the probabilities). -/
def OnlyIfPointMass : Prop :=
  ∀ (Y W : Type) (ζ : ℝ) (ε : Meas ℝ Y) (t : Finset W) (μ V : W → ℝ) (q : Y → W → ℝ), 1 ≤ ζ →
    Meas.IsProb ε → (∀ w, 0 < μ w) → (∀ w, 0 < V w) → (∀ y w, 0 ≤ q y w) →
      inside ζ ε t μ q V = mean ζ ε t μ q V → (∃ y, ε = Meas.pure y) ∨ ζ = 1

namespace Halves

/-- the entry law of the examples: two entry states, each with the weight 1/2.

The result is a finite measure on `Bool`. -/
noncomputable def law : Meas ℝ Bool := Finsupp.single false (1 / 2) + Finsupp.single true (1 / 2)

/-- the expectation under the law of the examples.

* `f`: the integrand

The result is `f false / 2 + f true / 2`. -/
theorem expect_law (f : Bool → ℝ) : Meas.expect law f = 1 / 2 * f false + 1 / 2 * f true := by
  rw [law, Meas.expect_add]
  simp [Meas.expect]

/-- the law of the examples is a probability.

The result is `Meas.IsProb law`. -/
theorem law_isProb : Meas.IsProb law :=
  ⟨add_nonneg (Finsupp.single_nonneg.2 (by norm_num)) (Finsupp.single_nonneg.2 (by norm_num)), by
    rw [Meas.mass_eq_expect, expect_law]; norm_num⟩

/-- the rows of the example: each entry state leads for sure to the waypoint of its own name.

* `y`, `w`: the entry state and the waypoint

The result is 1 if they are the same, else 0. -/
def rows (y w : Bool) : ℝ := if y = w then 1 else 0

/-- **The example, first way**: with `ζ = 2` and all volumes and counts 1 the count at the
hand-over is `1 + (1/2)² + (1/2)² = 3/2`.

The result is that number. -/
theorem inside_eq : inside 2 law Finset.univ (fun _ => 1) rows (fun _ => 1) = 3 / 2 := by
  simp only [inside, row, termReal, expect_law, rows, Fintype.sum_bool]
  norm_num

/-- **The example, second way**: each entry state has the count `1 + 1`, so the mean is 2.

The result is that number. -/
theorem mean_eq : mean 2 law Finset.univ (fun _ => 1) rows (fun _ => 1) = 2 := by
  simp only [mean, row, termReal, expect_law, rows, Fintype.sum_bool]
  norm_num

/-- the law of the examples is no point mass.

* `y`: the state

The result is `law ≠ Meas.pure y`. -/
theorem law_ne_pure (y : Bool) : law ≠ Meas.pure y := fun h => by
  have e := congrArg (fun d : Meas ℝ Bool => d (!y)) h
  cases y <;> simp [law, Meas.pure] at e

end Halves

/-- **"Only if the entry law is a point mass or `ζ = 1`" is false**: two entry states with equal
rows give the same count in both ways, for `ζ = 2` and the law (1/2, 1/2).

The result is the negation of the claim. -/
theorem not_OnlyIfPointMass : ¬ OnlyIfPointMass := fun h => by
  have e : inside 2 Halves.law Finset.univ (fun _ : Unit => 1) (fun _ _ => 1) (fun _ => 1) =
      mean 2 Halves.law Finset.univ (fun _ : Unit => 1) (fun _ _ => 1) (fun _ => 1) :=
    (inside_eq_mean_iff one_lt_two Halves.law_isProb (fun _ _ => zero_le_one)
      (fun _ _ => zero_le_one) fun _ _ _ _ => zero_le_one).2 fun _ _ _ _ _ _ _ _ => rfl
  rcases h Bool Unit 2 Halves.law Finset.univ (fun _ => 1) (fun _ => 1) (fun _ _ => 1) one_le_two
    Halves.law_isProb (fun _ => one_pos) (fun _ => one_pos) (fun _ _ => zero_le_one) e with
    ⟨y, hy⟩ | h1
  · exact Halves.law_ne_pure y hy
  · exact absurd h1 (by norm_num)

end SafeAgents.EntryCount
