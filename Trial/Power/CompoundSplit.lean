import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Trial.Power.Compound

/-!
# Trial: the split of a waypoint by a hand-over, and its neutrality

For the candidate metric of `Trial/Power/Compound.lean`; specification:
`notes/hierarchy-metric.md`, Section 4. A hand-over after a move splits the waypoint `(a, x′)` of
weight `Ψ` and discounted probability `q` into the parts `(a, x′, s′)`, one for each settled
situation `s′`, reached with `q R(s′)`. Which volume `Ψ S(s′)` should a part get?

* `splitTerm`: the term of the split waypoint, `∑_i term(w S_i, q R_i) V_i`.
* `splitTerm_prop`: with the volumes in proportion to the probabilities (`S = R`) it is
  `term(w, q) ∑_i R_i V_i`, the form in which the hand-over enters the count
  (`Hierarchy.count_handover`).
* `HandoverNeutral`: a hand-over whose outcomes all have the same continuation count leaves the
  term of the waypoint as it is without the hand-over.
* `handoverNeutral_iff`: for `ζ > 1`, among the splits with positive parts that add up to the
  volume of the waypoint, the hand-over is neutral exactly for the split in proportion to `R`.
  Every other split makes the hand-over create power (`one_lt_split_sum`): the sum
  `∑_i S_i^(1−ζ) R_i^ζ` is at least 1 (`one_le_split_sum`), and equals 1 only for `S = R`
  (`split_sum_eq_one_iff`).

The hypothesis that the parts add up to the volume of the waypoint is needed: without it
`∑_i S_i^(1−ζ) R_i^ζ = 1` has other solutions.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the term of a part of a waypoint whose volume and probability are both multiplied by `r`:
`term(w r, q r) = term(w, q) r`.

* `ζ`: the exponent
* `w`: the volume of the waypoint (implicit)
* `q`: its discounted probability (implicit)
* `r`: the share of the part (implicit)
* `hw`: `0 ≤ w`
* `hq`: `0 ≤ q`
* `hr`: `0 ≤ r`

The result is `termReal ζ (w * r) (q * r) = termReal ζ w q * r`. -/
theorem termReal_split (ζ : ℝ) {w q r : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    termReal ζ (w * r) (q * r) = termReal ζ w q * r := by
  rcases hr.eq_or_lt with h0 | hr
  · rw [← h0, mul_zero, mul_zero, mul_zero]
    by_cases hz : ζ = 0
    · simp [termReal, hz]
    · simp [termReal, Real.zero_rpow hz]
  unfold termReal
  rw [Real.mul_rpow hw hr.le, Real.mul_rpow hq hr.le]
  have e : r ^ (1 - ζ) * r ^ ζ = r := by
    rw [← Real.rpow_add hr, sub_add_cancel, Real.rpow_one]
  calc w ^ (1 - ζ) * r ^ (1 - ζ) * (q ^ ζ * r ^ ζ)
      = w ^ (1 - ζ) * q ^ ζ * (r ^ (1 - ζ) * r ^ ζ) := by ring
    _ = w ^ (1 - ζ) * q ^ ζ * r := by rw [e]

/-- the term `w^(1−ζ) q^ζ` is left alone by a split in proportion, for every real `ζ`.

* `ζ`: the exponent

The result is `TermSplits (termReal ζ)`. -/
theorem termReal_splits (ζ : ℝ) : TermSplits (termReal ζ) := fun _ _ _ hw hq hr =>
  termReal_split ζ hw hq hr

/-- the term `w (q/w)^n` of the exact layer is left alone by a split in proportion.

* `K`: the scalars (implicit)
* `[Field K]`, `[LE K]`: a field with an order relation
* `n`: the exponent

The result is `TermSplits (goalContribution n)`. -/
theorem goalContribution_splits {K : Type} [Field K] [LE K] (n : ℕ) :
    TermSplits (goalContribution (K := K) n) := fun w q r _ _ _ => by
  by_cases hr : r = 0
  · simp [goalContribution, hr]
  · simp only [goalContribution, mul_div_mul_right q w hr]
    ring

/-- the two terms agree at a natural exponent and a positive volume.

* `n`: the exponent
* `w`: the volume (implicit)
* `hw`: `w` is positive
* `q`: the discounted probability

The result is `termReal n w q = goalContribution n w q`. -/
theorem termReal_natCast (n : ℕ) {w : ℝ} (hw : 0 < w) (q : ℝ) :
    termReal n w q = goalContribution n w q := by
  rw [termReal, goalContribution, Real.rpow_sub hw, Real.rpow_one, Real.rpow_natCast,
    Real.rpow_natCast, div_pow]
  ring

/-- **The term of a waypoint that a hand-over splits**: the part `i` has the volume `w S_i`,
is reached with `q R_i` and is followed by the count `V_i`.

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `ζ`: the exponent
* `w`: the volume of the waypoint
* `q`: its discounted probability
* `S`: the share of the volume of each part
* `R`: the probability of each outcome of the hand-over
* `V`: the count after each outcome

The result is the real `∑ i ∈ t, termReal ζ (w * S i) (q * R i) * V i`. -/
noncomputable def splitTerm {ι : Type} (t : Finset ι) (ζ w q : ℝ) (S R V : ι → ℝ) : ℝ :=
  ∑ i ∈ t, termReal ζ (w * S i) (q * R i) * V i

/-- **The split in proportion to the hand-over**: with `S = R` the term of the split waypoint
is the term of the waypoint times the expected count after the hand-over.

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `ζ`: the exponent
* `w`, `q`: the volume and the discounted probability of the waypoint (implicit)
* `hw`: `0 ≤ w`
* `hq`: `0 ≤ q`
* `R`: the probabilities of the outcomes (implicit)
* `hR`: they are not negative on `t`
* `V`: the count after each outcome

The result is `splitTerm t ζ w q R R V = termReal ζ w q * ∑ i ∈ t, R i * V i`. -/
theorem splitTerm_prop {ι : Type} (t : Finset ι) (ζ : ℝ) {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q)
    {R : ι → ℝ} (hR : ∀ i ∈ t, 0 ≤ R i) (V : ι → ℝ) :
    splitTerm t ζ w q R R V = termReal ζ w q * ∑ i ∈ t, R i * V i := by
  unfold splitTerm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [termReal_split ζ hw hq (hR i hi), mul_assoc]

/-- the term of a split waypoint when every outcome has the same count `v`.

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `ζ`: the exponent
* `w`, `q`: the volume and the discounted probability of the waypoint (implicit)
* `hw`: `0 ≤ w`
* `hq`: `0 ≤ q`
* `S`, `R`: the shares of the volume and the probabilities (implicit)
* `hS`, `hR`: they are not negative on `t`
* `v`: the common count

The result is `splitTerm t ζ w q S R (fun _ => v) =
termReal ζ w q * v * ∑ i ∈ t, S i ^ (1 - ζ) * R i ^ ζ`. -/
theorem splitTerm_const {ι : Type} (t : Finset ι) (ζ : ℝ) {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q)
    {S R : ι → ℝ} (hS : ∀ i ∈ t, 0 ≤ S i) (hR : ∀ i ∈ t, 0 ≤ R i) (v : ℝ) :
    splitTerm t ζ w q S R (fun _ => v) =
      termReal ζ w q * v * ∑ i ∈ t, S i ^ (1 - ζ) * R i ^ ζ := by
  unfold splitTerm termReal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Real.mul_rpow hw (hS i hi), Real.mul_rpow hq (hR i hi)]
  ring

/-- one part of the sum: `S^(1−ζ) R^ζ = S (R/S)^ζ`.

* `ζ`: the exponent
* `S`: the share of the volume (implicit)
* `R`: the probability (implicit)
* `hS`: `0 < S`
* `hR`: `0 ≤ R`

The result is `S ^ (1 - ζ) * R ^ ζ = S • (R / S) ^ ζ`. -/
theorem split_part_eq (ζ : ℝ) {S R : ℝ} (hS : 0 < S) (hR : 0 ≤ R) :
    S ^ (1 - ζ) * R ^ ζ = S • (R / S) ^ ζ := by
  rw [Real.rpow_sub hS, Real.rpow_one, Real.div_rpow hR hS.le, smul_eq_mul]
  ring

/-- **A hand-over never destroys power, whatever the split**: for `ζ ≥ 1`, shares `S > 0` that
add up to 1 and probabilities `R ≥ 0` that add up to 1, `∑_i S_i^(1−ζ) R_i^ζ ≥ 1` (Jensen).

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `ζ`: the exponent (implicit)
* `hζ`: `1 ≤ ζ`
* `S`, `R`: the shares of the volume and the probabilities (implicit)
* `hS`: the shares are positive on `t`
* `hS1`: they add up to 1
* `hR`: the probabilities are not negative on `t`
* `hR1`: they add up to 1

The result is `1 ≤ ∑ i ∈ t, S i ^ (1 - ζ) * R i ^ ζ`. -/
theorem one_le_split_sum {ι : Type} (t : Finset ι) {ζ : ℝ} (hζ : 1 ≤ ζ) {S R : ι → ℝ}
    (hS : ∀ i ∈ t, 0 < S i) (hS1 : ∑ i ∈ t, S i = 1) (hR : ∀ i ∈ t, 0 ≤ R i)
    (hR1 : ∑ i ∈ t, R i = 1) : 1 ≤ ∑ i ∈ t, S i ^ (1 - ζ) * R i ^ ζ := by
  have hterm : ∑ i ∈ t, S i ^ (1 - ζ) * R i ^ ζ = ∑ i ∈ t, S i • (R i / S i) ^ ζ :=
    Finset.sum_congr rfl fun i hi => split_part_eq ζ (hS i hi) (hR i hi)
  have hmean : ∑ i ∈ t, S i • (R i / S i) = 1 := by
    rw [← hR1]
    exact Finset.sum_congr rfl fun i hi => mul_div_cancel₀ (R i) (hS i hi).ne'
  have hJ : (∑ i ∈ t, S i • (R i / S i)) ^ ζ ≤ ∑ i ∈ t, S i • (R i / S i) ^ ζ :=
    (convexOn_rpow hζ).map_sum_le (p := fun i => R i / S i) (fun i hi => (hS i hi).le) hS1
      fun i hi => div_nonneg (hR i hi) (hS i hi).le
  rw [hmean, Real.one_rpow] at hJ
  rw [hterm]
  exact hJ

/-- **The split in proportion to the hand-over is the only one with sum 1**: for `ζ > 1`,
shares `S > 0` that add up to 1 and probabilities `R ≥ 0` that add up to 1,
`∑_i S_i^(1−ζ) R_i^ζ = 1` exactly if `S = R` (the case of equality in Jensen's inequality).

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `ζ`: the exponent (implicit)
* `hζ`: `1 < ζ`
* `S`, `R`: the shares of the volume and the probabilities (implicit)
* `hS`: the shares are positive on `t`
* `hS1`: they add up to 1
* `hR`: the probabilities are not negative on `t`
* `hR1`: they add up to 1

The result is `∑ i ∈ t, S i ^ (1 - ζ) * R i ^ ζ = 1 ↔ ∀ i ∈ t, S i = R i`. -/
theorem split_sum_eq_one_iff {ι : Type} (t : Finset ι) {ζ : ℝ} (hζ : 1 < ζ) {S R : ι → ℝ}
    (hS : ∀ i ∈ t, 0 < S i) (hS1 : ∑ i ∈ t, S i = 1) (hR : ∀ i ∈ t, 0 ≤ R i)
    (hR1 : ∑ i ∈ t, R i = 1) :
    ∑ i ∈ t, S i ^ (1 - ζ) * R i ^ ζ = 1 ↔ ∀ i ∈ t, S i = R i := by
  have hterm : ∑ i ∈ t, S i ^ (1 - ζ) * R i ^ ζ = ∑ i ∈ t, S i • (R i / S i) ^ ζ :=
    Finset.sum_congr rfl fun i hi => split_part_eq ζ (hS i hi) (hR i hi)
  have hmean : ∑ i ∈ t, S i • (R i / S i) = 1 := by
    rw [← hR1]
    exact Finset.sum_congr rfl fun i hi => mul_div_cancel₀ (R i) (hS i hi).ne'
  have hJ : (∑ i ∈ t, S i • (R i / S i)) ^ ζ = ∑ i ∈ t, S i • (R i / S i) ^ ζ ↔
      ∀ ⦃j⦄, j ∈ t → ∀ ⦃k⦄, k ∈ t → R j / S j = R k / S k :=
    (strictConvexOn_rpow hζ).map_sum_eq_iff_of_pos (p := fun i => R i / S i) hS hS1
      fun i hi => div_nonneg (hR i hi) (hS i hi).le
  rw [hmean, Real.one_rpow] at hJ
  rw [hterm, eq_comm, hJ]
  constructor
  · intro hall i hi
    have hc : ∀ j ∈ t, R j = R i / S i * S j := fun j hj =>
      (div_eq_iff (hS j hj).ne').1 (hall hj hi)
    have h1 : (1 : ℝ) = R i / S i := by
      calc (1 : ℝ) = ∑ j ∈ t, R j := hR1.symm
        _ = ∑ j ∈ t, R i / S i * S j := Finset.sum_congr rfl hc
        _ = R i / S i * ∑ j ∈ t, S j := by rw [Finset.mul_sum]
        _ = R i / S i := by rw [hS1, mul_one]
    exact ((div_eq_one_iff_eq (hS i hi).ne').1 h1.symm).symm
  · intro hall j hj k hk
    rw [← hall j hj, ← hall k hk, div_self (hS j hj).ne', div_self (hS k hk).ne']

/-- **Every other split makes the hand-over create power**: for `ζ > 1`, a split `S ≠ R` has
`∑_i S_i^(1−ζ) R_i^ζ > 1`.

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `ζ`: the exponent (implicit)
* `hζ`: `1 < ζ`
* `S`, `R`: the shares of the volume and the probabilities (implicit)
* `hS`, `hS1`, `hR`, `hR1`: as in `split_sum_eq_one_iff`
* `hne`: the split is not in proportion to `R` on `t`

The result is `1 < ∑ i ∈ t, S i ^ (1 - ζ) * R i ^ ζ`. -/
theorem one_lt_split_sum {ι : Type} (t : Finset ι) {ζ : ℝ} (hζ : 1 < ζ) {S R : ι → ℝ}
    (hS : ∀ i ∈ t, 0 < S i) (hS1 : ∑ i ∈ t, S i = 1) (hR : ∀ i ∈ t, 0 ≤ R i)
    (hR1 : ∑ i ∈ t, R i = 1) (hne : ¬ ∀ i ∈ t, S i = R i) :
    1 < ∑ i ∈ t, S i ^ (1 - ζ) * R i ^ ζ :=
  lt_of_le_of_ne (one_le_split_sum t hζ.le hS hS1 hR hR1) fun h =>
    hne ((split_sum_eq_one_iff t hζ hS hS1 hR hR1).1 h.symm)

/-- **The hand-over is neutral for the split `S`**: if every outcome of the hand-over is
followed by the same count `v`, the term of the split waypoint is the term of the waypoint
without the hand-over, `term(w, q) v`, whatever the volume `w > 0`, the discounted probability
`q > 0` and the count `v`.

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `ζ`: the exponent
* `S`: the share of the volume of each part
* `R`: the probability of each outcome

The result is a proposition. -/
def HandoverNeutral {ι : Type} (t : Finset ι) (ζ : ℝ) (S R : ι → ℝ) : Prop :=
  ∀ w q v : ℝ, 0 < w → 0 < q → splitTerm t ζ w q S R (fun _ => v) = termReal ζ w q * v

/-- **The split in proportion to the hand-over is the only neutral one**: for `ζ > 1`, among
the splits with positive parts that add up to the volume of the waypoint, the hand-over is
neutral exactly for `S = R`.

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `ζ`: the exponent (implicit)
* `hζ`: `1 < ζ`
* `S`, `R`: the shares of the volume and the probabilities (implicit)
* `hS`: the shares are positive on `t`
* `hS1`: they add up to 1
* `hR`: the probabilities are not negative on `t`
* `hR1`: they add up to 1

The result is `HandoverNeutral t ζ S R ↔ ∀ i ∈ t, S i = R i`. -/
theorem handoverNeutral_iff {ι : Type} (t : Finset ι) {ζ : ℝ} (hζ : 1 < ζ) {S R : ι → ℝ}
    (hS : ∀ i ∈ t, 0 < S i) (hS1 : ∑ i ∈ t, S i = 1) (hR : ∀ i ∈ t, 0 ≤ R i)
    (hR1 : ∑ i ∈ t, R i = 1) : HandoverNeutral t ζ S R ↔ ∀ i ∈ t, S i = R i := by
  have hsum := split_sum_eq_one_iff t hζ hS hS1 hR hR1
  constructor
  · intro hN
    have h1 := hN 1 1 1 one_pos one_pos
    rw [splitTerm_const t ζ zero_le_one zero_le_one (fun i hi => (hS i hi).le) hR] at h1
    have ht : termReal ζ 1 1 = 1 := by simp [termReal]
    simp only [ht, one_mul, mul_one] at h1
    exact hsum.1 h1
  · intro hall w q v hw hq
    rw [splitTerm_const t ζ hw.le hq.le (fun i hi => (hS i hi).le) hR, hsum.2 hall, mul_one]

end SafeAgents
