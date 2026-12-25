import Trial.Power.CompoundSplit
import Trial.Power.CountAct

/-!
# Trial: the split at a hand-over from the axiom on splitting an action

`Trial/Power/CompoundSplit.lean` proves for the term `w^(1−ζ) q^ζ` that a hand-over is neutral only
if it splits the volume of a waypoint in proportion to its probabilities (`handoverNeutral_iff`).
Here the same follows from step G6 of the derivation of the metric, the axiom on splitting an
action (`AxiomG6ActSplit θ ζ W`, `Trial/Power/CountAct.lean`), for a weight `W` of the volume that
is not fixed in advance.

* `WeightNeutral t ζ W S R`: the parts of a waypoint, with the shares `S` of its volume and the
  probabilities `R`, contribute together what the waypoint contributes.
* **The axiom is neutrality** (`actSplit_one_iff_neutral`): `AxiomG6ActSplit 1 ζ W` says that every
  hand-over with two outcomes that splits the volume in proportion to its probabilities is neutral.
  A hand-over is the case `θ = 1` of a split action: nobody can aim at one of its outcomes.
* **The proportional split is the only neutral one** (`weightNeutral_iff`): for every weight that
  meets the axiom, is not negative and not 0, and for `ζ > 1`. `handoverNeutral_of_actSplit` is
  `handoverNeutral_iff`, derived in this way.
* **Only at `θ = 1`** (`actSplit_neutral_iff_theta`): for a weight that meets the axiom with
  another `θ`, the split in proportion is not neutral.
* `actKernel_split`, `actSplit_forced_handover`: for the kernel with weights on actions and states,
  which G6 forces, the share of an outcome may sit on the weight of the action or on that of the
  state.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **A hand-over is neutral for a weight of the volume**: the parts of a waypoint with volume `w`
and discounted probability `q`, the part `i` with the volume `w S_i` and the probability `q R_i`,
contribute together as much as the waypoint itself.

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `ζ`: the exponent of the capability
* `W`: the weight of a volume
* `S`: the shares of the volume
* `R`: the probabilities of the outcomes

The result is a proposition. -/
def WeightNeutral {ι : Type} (t : Finset ι) (ζ : ℝ) (W : ℝ → ℝ) (S R : ι → ℝ) : Prop :=
  ∀ w q : ℝ, 0 < w → w ≤ 1 → 0 < q → q ≤ 1 →
    ∑ i ∈ t, W (w * S i) * (q * R i) ^ ζ = W w * q ^ ζ

/-- **The axiom on splitting an action is the neutrality of the hand-overs with two outcomes** that
split the volume in proportion to their probabilities.

* `ζ`: the exponent
* `W`: the weight

The result is the equivalence. -/
theorem actSplit_one_iff_neutral (ζ : ℝ) (W : ℝ → ℝ) :
    AxiomG6ActSplit 1 ζ W ↔ ∀ S : Fin 2 → ℝ, (∀ i, 0 < S i) → ∑ i, S i = 1 →
      WeightNeutral Finset.univ ζ W S S := by
  simp only [AxiomG6ActSplit, Real.rpow_one, WeightNeutral, Fin.sum_univ_two, Fin.forall_fin_two]
  constructor
  · rintro h S ⟨h0, h1⟩ hS w q hw hw1 hq hq1
    have e : w * S 0 + w * S 1 = w := by rw [← mul_add, hS, mul_one]
    have h2 := h (w * S 0) (w * S 1) q (mul_pos hw h0) (mul_pos hw h1) (e.trans_le hw1) hq hq1
    rw [e, mul_div_cancel_left₀ _ hw.ne', mul_div_cancel_left₀ _ hw.ne'] at h2
    exact h2.symm
  · intro h v₁ v₂ q h1 h2 hv hq hq1
    have hs : 0 < v₁ + v₂ := add_pos h1 h2
    have h3 := h ![v₁ / (v₁ + v₂), v₂ / (v₁ + v₂)] ⟨div_pos h1 hs, div_pos h2 hs⟩
      (by change v₁ / (v₁ + v₂) + v₂ / (v₁ + v₂) = 1; rw [← add_div, div_self hs.ne'])
      (v₁ + v₂) q hs hv hq hq1
    change W ((v₁ + v₂) * (v₁ / (v₁ + v₂))) * (q * (v₁ / (v₁ + v₂))) ^ ζ +
      W ((v₁ + v₂) * (v₂ / (v₁ + v₂))) * (q * (v₂ / (v₁ + v₂))) ^ ζ = _ at h3
    rw [mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne'] at h3
    exact h3.symm

/-- the parts of a waypoint for a weight that meets the axiom with the exponent `θ`.

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `θ`, `ζ`: the exponents (implicit)
* `W`: the weight (implicit)
* `hnn`: `W` is not negative
* `hA`: `W` meets the axiom
* `S`, `R`: the shares and the probabilities (implicit)
* `hS`, `hS1`: the shares lie between 0 and 1
* `hR`: the probabilities are not negative
* `w`, `q`: the volume and the probability of the waypoint (implicit)
* `hw`, `hw1`: the volume lies between 0 and 1
* `hq`: the probability is not negative

The result is
`∑ i ∈ t, W (w * S i) * (q * R i) ^ ζ = W w * q ^ ζ * ∑ i ∈ t, S i ^ (1 − θζ) R i ^ ζ`. -/
theorem actSplit_parts {ι : Type} (t : Finset ι) {θ ζ : ℝ} {W : ℝ → ℝ}
    (hnn : ∀ v, 0 < v → v ≤ 1 → 0 ≤ W v) (hA : AxiomG6ActSplit θ ζ W) {S R : ι → ℝ}
    (hS : ∀ i ∈ t, 0 < S i) (hS1 : ∀ i ∈ t, S i ≤ 1) (hR : ∀ i ∈ t, 0 ≤ R i) {w q : ℝ}
    (hw : 0 < w) (hw1 : w ≤ 1) (hq : 0 ≤ q) :
    ∑ i ∈ t, W (w * S i) * (q * R i) ^ ζ =
      W w * q ^ ζ * ∑ i ∈ t, S i ^ (1 - θ * ζ) * R i ^ ζ := by
  obtain ⟨c, -, hc⟩ := (actSplit_iff θ ζ W).1 ⟨hnn, hA⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hc _ (mul_pos hw (hS i hi)) ((mul_le_of_le_one_right hw.le (hS1 i hi)).trans hw1),
    hc w hw hw1, Real.mul_rpow hw.le (hS i hi).le, Real.mul_rpow hq (hR i hi)]
  ring

/-- **The split in proportion to the hand-over is the only neutral one**, for every weight of the
volume that meets the axiom on splitting an action at `θ = 1`, is not negative and does not vanish
at 1, and for `ζ > 1`.

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `ζ`: the exponent (implicit)
* `hζ`: `ζ` is larger than 1
* `W`: the weight (implicit)
* `hnn`: `W` is not negative
* `hA`: `W` meets the axiom
* `hW1`: `W` is not 0 at the volume 1
* `S`, `R`: the shares and the probabilities (implicit)
* `hS`, `hS1`: the shares are positive and add up to 1
* `hR`, `hR1`: the probabilities are not negative and add up to 1

The result is `WeightNeutral t ζ W S R ↔ ∀ i ∈ t, S i = R i`. -/
theorem weightNeutral_iff {ι : Type} (t : Finset ι) {ζ : ℝ} (hζ : 1 < ζ) {W : ℝ → ℝ}
    (hnn : ∀ v, 0 < v → v ≤ 1 → 0 ≤ W v) (hA : AxiomG6ActSplit 1 ζ W) (hW1 : W 1 ≠ 0)
    {S R : ι → ℝ} (hS : ∀ i ∈ t, 0 < S i) (hS1 : ∑ i ∈ t, S i = 1) (hR : ∀ i ∈ t, 0 ≤ R i)
    (hR1 : ∑ i ∈ t, R i = 1) : WeightNeutral t ζ W S R ↔ ∀ i ∈ t, S i = R i := by
  have hS2 : ∀ i ∈ t, S i ≤ 1 := fun i hi =>
    hS1 ▸ Finset.single_le_sum (fun j hj => (hS j hj).le) hi
  rw [← split_sum_eq_one_iff t hζ hS hS1 hR hR1]
  constructor
  · intro h
    have h1 := h 1 1 one_pos le_rfl one_pos le_rfl
    rw [actSplit_parts t hnn hA hS hS2 hR one_pos le_rfl zero_le_one, Real.one_rpow, mul_one,
      one_mul] at h1
    exact mul_left_cancel₀ hW1 (h1.trans (mul_one _).symm)
  · intro h w q hw hw1 hq _
    rw [actSplit_parts t hnn hA hS hS2 hR hw hw1 hq.le, one_mul, h, mul_one]

/-- the weight `v^(1−ζ)` of the note meets the axiom on splitting an action at `θ = 1`.

* `ζ`: the exponent

The result is `AxiomG6ActSplit 1 ζ fun v => v ^ (1 - ζ)`. -/
theorem actSplit_rpow (ζ : ℝ) : AxiomG6ActSplit 1 ζ fun v => v ^ (1 - ζ) :=
  ((actSplit_iff 1 ζ _).2 ⟨1, zero_le_one, fun v _ _ => by rw [one_mul, one_mul]⟩).2

/-- a hand-over is neutral for the term of the note exactly if it is for the weight `v^(1−ζ)`.

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `ζ`: the exponent
* `S`, `R`: the shares and the probabilities (implicit)
* `hS`, `hR`: the values of `S` and `R` are not negative

The result is `HandoverNeutral t ζ S R ↔ WeightNeutral t ζ (fun v => v ^ (1 - ζ)) S R`. -/
theorem handoverNeutral_iff_weight {ι : Type} (t : Finset ι) (ζ : ℝ) {S R : ι → ℝ}
    (hS : ∀ i ∈ t, 0 ≤ S i) (hR : ∀ i ∈ t, 0 ≤ R i) :
    HandoverNeutral t ζ S R ↔ WeightNeutral t ζ (fun v => v ^ (1 - ζ)) S R := by
  constructor
  · intro h w q hw _ hq _
    have h1 := h w q 1 hw hq
    simpa only [splitTerm, termReal, mul_one] using h1
  · intro h w q v hw hq
    have h1 := h 1 1 one_pos le_rfl one_pos le_rfl
    simp only [one_mul, Real.one_rpow, mul_one] at h1
    rw [splitTerm_const t ζ hw.le hq.le hS hR, h1, mul_one]

/-- **`handoverNeutral_iff`, derived from the axiom on splitting an action**: the weight `v^(1−ζ)`
meets the axiom, and for every weight that does, only the split in proportion is neutral.

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `ζ`: the exponent (implicit)
* `hζ`: `ζ` is larger than 1
* `S`, `R`: the shares and the probabilities (implicit)
* `hS`, `hS1`: the shares are positive and add up to 1
* `hR`, `hR1`: the probabilities are not negative and add up to 1

The result is `HandoverNeutral t ζ S R ↔ ∀ i ∈ t, S i = R i`. -/
theorem handoverNeutral_of_actSplit {ι : Type} (t : Finset ι) {ζ : ℝ} (hζ : 1 < ζ) {S R : ι → ℝ}
    (hS : ∀ i ∈ t, 0 < S i) (hS1 : ∑ i ∈ t, S i = 1) (hR : ∀ i ∈ t, 0 ≤ R i)
    (hR1 : ∑ i ∈ t, R i = 1) : HandoverNeutral t ζ S R ↔ ∀ i ∈ t, S i = R i :=
  (handoverNeutral_iff_weight t ζ (fun i hi => (hS i hi).le) hR).trans
    (weightNeutral_iff t hζ (fun v hv _ => Real.rpow_nonneg hv.le _) (actSplit_rpow ζ) (by simp)
      hS hS1 hR hR1)

/-- **The split in proportion is neutral at `θ = 1` only**: for a weight that meets the axiom with
the exponent `θ`, a hand-over with at least two outcomes that splits the volume in proportion to
its probabilities is neutral exactly if `θ = 1`.

* `ι`: the outcomes of the hand-over (implicit)
* `t`: the finite set of the outcomes
* `θ`: the exponent of the axiom (implicit)
* `ζ`: the exponent of the capability (implicit)
* `hζ`: `ζ` is not 0
* `W`: the weight (implicit)
* `hnn`: `W` is not negative
* `hA`: `W` meets the axiom
* `hW1`: `W` is not 0 at the volume 1
* `R`: the probabilities (implicit)
* `hR`, `hR1`: the values of `R` are positive and add up to 1
* `h2`: one of the probabilities is less than 1

The result is `WeightNeutral t ζ W R R ↔ θ = 1`. -/
theorem actSplit_neutral_iff_theta {ι : Type} (t : Finset ι) {θ ζ : ℝ} (hζ : ζ ≠ 0) {W : ℝ → ℝ}
    (hnn : ∀ v, 0 < v → v ≤ 1 → 0 ≤ W v) (hA : AxiomG6ActSplit θ ζ W) (hW1 : W 1 ≠ 0)
    {R : ι → ℝ} (hR : ∀ i ∈ t, 0 < R i) (hR1 : ∑ i ∈ t, R i = 1) (h2 : ∃ i ∈ t, R i < 1) :
    WeightNeutral t ζ W R R ↔ θ = 1 := by
  have hR2 : ∀ i ∈ t, R i ≤ 1 := fun i hi =>
    hR1 ▸ Finset.single_le_sum (fun j hj => (hR j hj).le) hi
  have hR0 : ∀ i ∈ t, 0 ≤ R i := fun i hi => (hR i hi).le
  have e : ∑ i ∈ t, R i ^ (1 - θ * ζ) * R i ^ ζ = ∑ i ∈ t, R i ^ (1 + (1 - θ) * ζ) :=
    Finset.sum_congr rfl fun i hi => by rw [← Real.rpow_add (hR i hi)]; congr 1; ring
  have hsum : WeightNeutral t ζ W R R ↔ ∑ i ∈ t, R i ^ (1 + (1 - θ) * ζ) = ∑ i ∈ t, R i := by
    rw [hR1, ← e]
    constructor
    · intro h
      have h1 := h 1 1 one_pos le_rfl one_pos le_rfl
      rw [actSplit_parts t hnn hA hR hR2 hR0 one_pos le_rfl zero_le_one, Real.one_rpow,
        mul_one] at h1
      exact mul_left_cancel₀ hW1 (h1.trans (mul_one _).symm)
    · intro h w q hw hw1 hq _
      rw [actSplit_parts t hnn hA hR hR2 hR0 hw hw1 hq.le, h, mul_one]
  rw [hsum]
  obtain ⟨j, hj, hj1⟩ := h2
  rcases lt_trichotomy ((1 - θ) * ζ) 0 with ha | ha | ha
  · refine ⟨fun h => absurd h (Finset.sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩).ne',
      fun h => absurd ha (by simp [h])⟩
    · have := Real.rpow_le_rpow_of_exponent_ge (hR i hi) (hR2 i hi)
        (by linarith : 1 + (1 - θ) * ζ ≤ 1)
      rwa [Real.rpow_one] at this
    · have := Real.rpow_lt_rpow_of_exponent_gt (hR j hj) hj1
        (by linarith : 1 + (1 - θ) * ζ < 1)
      rwa [Real.rpow_one] at this
  · have hθ : θ = 1 := by
      rcases mul_eq_zero.1 ha with h | h
      · linarith
      · exact absurd h hζ
    simp [hθ]
  · refine ⟨fun h => absurd h (Finset.sum_lt_sum (fun i hi => ?_) ⟨j, hj, ?_⟩).ne,
      fun h => absurd ha (by simp [h])⟩
    · have := Real.rpow_le_rpow_of_exponent_ge (hR i hi) (hR2 i hi)
        (by linarith : 1 ≤ 1 + (1 - θ) * ζ)
      rwa [Real.rpow_one] at this
    · have := Real.rpow_lt_rpow_of_exponent_gt (hR j hj) hj1
        (by linarith : 1 < 1 + (1 - θ) * ζ)
      rwa [Real.rpow_one] at this

/-- **The share of an outcome on the action or on the state**: for the kernel
`(v p/p₀)^(1−ζ) q^ζ` it does not matter which of the two weights a hand-over splits; either way the
part contributes its share.

* `ζ`, `p₀`: the exponent and the yardstick
* `hp₀`: the yardstick is not negative
* `v`, `p`, `q`: the weight of the action, the mass of the state and the probability (implicit)
* `hv`, `hp`, `hq`: `v`, `p` and `q` are not negative
* `r`: the share (implicit)
* `hr`: `r` is not negative

The result is the pair of the two equations. -/
theorem actKernel_split (ζ : ℝ) {p₀ v p q r : ℝ} (hp₀ : 0 ≤ p₀) (hv : 0 ≤ v) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hr : 0 ≤ r) :
    actKernel ζ p₀ (v * r) p (q * r) = actKernel ζ p₀ v p q * r ∧
      actKernel ζ p₀ v (p * r) (q * r) = actKernel ζ p₀ v p q * r := by
  have h := termReal_split ζ (div_nonneg (mul_nonneg hv hp) hp₀) hq hr
  constructor
  · refine Eq.trans ?_ h
    unfold actKernel termReal
    rw [show v * r * p / p₀ = v * p / p₀ * r by ring]
  · refine Eq.trans ?_ h
    unfold actKernel termReal
    rw [show v * (p * r) / p₀ = v * p / p₀ * r by ring]

/-- **Under the splitting axioms every outcome of a hand-over contributes its share**, for a weight
of the volume and the mass that is not fixed in advance: the hypotheses are those of
`actKernel_forced`, step G6 of the derivation.

* `ζ`, `p₀`: the exponent and the yardstick (implicit)
* `h0`, `h1`: the yardstick lies in `(0, 1]`
* `W`: the weight of the volume and the mass (implicit)
* `hnn`: `W` is not negative
* `hW1`: the normalisation
* `hA`: the axiom on splitting an action at every mass
* `hS`: the axiom on splitting a state at the volume 1
* `v`, `p`, `q`: the volume, the mass and the probability (implicit)
* `hv`, `hv1`, `hp`, `hp1`: `v` and `p` lie in `(0, 1]`
* `hq`: the probability is not negative
* `r`: the share of the outcome (implicit)
* `hr`, `hr1`: `r` lies in `(0, 1]`

The result is `W (v * r) p * (q * r) ^ ζ = W v p * q ^ ζ * r`. -/
theorem actSplit_forced_handover {ζ p₀ : ℝ} {W : ℝ → ℝ → ℝ} (h0 : 0 < p₀) (h1 : p₀ ≤ 1)
    (hnn : ∀ v p, 0 < v → v ≤ 1 → 0 < p → p ≤ 1 → 0 ≤ W v p) (hW1 : W 1 p₀ = 1)
    (hA : ∀ p, 0 < p → p ≤ 1 → AxiomG6ActSplit 1 ζ (fun v => W v p)) (hS : AxiomW2 ζ (W 1))
    {v p q r : ℝ} (hv : 0 < v) (hv1 : v ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1) (hq : 0 ≤ q) (hr : 0 < r)
    (hr1 : r ≤ 1) : W (v * r) p * (q * r) ^ ζ = W v p * q ^ ζ * r := by
  rw [actKernel_forced h0 h1 hnn hW1 hA hS (v * r) p (q * r) (mul_pos hv hr)
      ((mul_le_of_le_one_right hv.le hr1).trans hv1) hp hp1,
    actKernel_forced h0 h1 hnn hW1 hA hS v p q hv hv1 hp hp1]
  exact (actKernel_split ζ h0.le hv.le hp.le hq hr.le).1

end SafeAgents
