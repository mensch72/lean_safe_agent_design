import Trial.Power.CompoundH1Not

/-!
# Trial: If a random split of waypoints must not change the count, the unit of volume is fixed

The public note "A candidate power metric for a hierarchy of models" proposes (GR): split every
waypoint into many micro-waypoints between which the human cannot steer; nature divides the
probability of the waypoint among them at random, by the same law everywhere; the value of the
metric should be the expected count on the refined model.

* **One waypoint** (`integral_micro`): with `n` micro-waypoints of equal volume and random shares
  of the probability, the expected contribution is `C` times the term of the waypoint, where
  `C = grFactor ζ ν = E ∑ⱼ n^(ζ−1) Pⱼ^ζ` does not depend on the waypoint; `C ≥ 1` for `ζ ≥ 1`
  (`one_le_grFactor`).
* **The count** (`microTerm`): with the expected contribution as the term, `Hierarchy.count` is the
  expected count when nature draws at every waypoint, independently of the draws elsewhere [by
  hand: the count is linear, and an itinerary of an acyclic model passes each waypoint once]. With
  one draw shared by all waypoints the factors of an itinerary are not independent, and (GR) does
  not take this form.
* **Verdict** (`axiomGR_iff`): the count with the yardstick `p₁` is the expected refined count with
  the yardstick `p₀` on every hierarchy exactly if `p₁ = p₀ C^(1/(ζ−1))`. So (GR) holds with one
  yardstick on both sides only for `C = 1` (`axiomGR_same_iff`), and otherwise it is a rule for
  carrying the yardstick over from a fine model to a coarse one.
* Not here: the limit of many micro-waypoints under a Dirichlet law,
  `C = Γ(α+ζ)/(α^ζ Γ(α))` [by hand], and the refined model as a model with a random law.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

open MeasureTheory

namespace SafeAgents

/-- **The factor of a random split** into `n` micro-waypoints of equal volume: the expectation of
`∑ⱼ (1/n)^(1−ζ) Pⱼ^ζ`.

* `n`: the number of micro-waypoints (implicit)
* `ζ`: the exponent
* `ν`: the law of the shares `P` of the probability

The result is a real number. -/
noncomputable def grFactor {n : ℕ} (ζ : ℝ) (ν : Measure (Fin n → ℝ)) : ℝ :=
  ∫ P, ∑ j, (1 / n : ℝ) ^ (1 - ζ) * P j ^ ζ ∂ν

/-- **The expected contribution of the micro-waypoints of a waypoint** with volume `w` and
discounted probability `q`: each has the volume `w/n`, and the human reaches it with the
probability `q Pⱼ` by aiming at the waypoint.

* `n`: the number of micro-waypoints (implicit)
* `ζ`: the exponent
* `ν`: the law of the shares `P` of the probability
* `w`, `q`: the volume and the probability

The result is a real number. -/
noncomputable def microTerm {n : ℕ} (ζ : ℝ) (ν : Measure (Fin n → ℝ)) (w q : ℝ) : ℝ :=
  ∫ P, ∑ j, termReal ζ (w * (1 / n)) (q * P j) ∂ν

/-- **The expected contribution is the factor times the term of the waypoint.**

* `n`: the number of micro-waypoints (implicit)
* `ζ`: the exponent
* `ν`: the law of the shares (implicit)
* `hν`: the shares are not negative
* `w`, `q`: the volume and the probability (implicit)
* `hw`, `hq`: `w` and `q` are not negative

The result is `microTerm ζ ν w q = grFactor ζ ν * termReal ζ w q`. -/
theorem integral_micro {n : ℕ} (ζ : ℝ) {ν : Measure (Fin n → ℝ)} (hν : ∀ᵐ P ∂ν, ∀ j, 0 ≤ P j)
    {w q : ℝ} (hw : 0 ≤ w) (hq : 0 ≤ q) :
    microTerm ζ ν w q = grFactor ζ ν * termReal ζ w q := by
  unfold microTerm grFactor
  rw [← integral_mul_const]
  refine integral_congr_ae (hν.mono fun P hP => ?_)
  change ∑ j, termReal ζ (w * (1 / n)) (q * P j) = (∑ j, (1 / n : ℝ) ^ (1 - ζ) * P j ^ ζ) * _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold termReal
  rw [Real.mul_rpow hw (by positivity), Real.mul_rpow hq (hP j)]
  ring

/-- **The factor of a random split is at least 1** for `ζ ≥ 1`: a split that nature makes unevenly
raises the count, although the human cannot steer.

* `n`: the number of micro-waypoints (implicit)
* `hn`: `n` is positive
* `ζ`: the exponent (implicit)
* `hζ`: `ζ` is at least 1
* `ν`: the law of the shares (implicit)
* `[IsProbabilityMeasure ν]`: `ν` is a probability
* `hν`: the shares are not negative and add up to 1

The result is `1 ≤ grFactor ζ ν`. -/
theorem one_le_grFactor {n : ℕ} (hn : 0 < n) {ζ : ℝ} (hζ : 1 ≤ ζ) {ν : Measure (Fin n → ℝ)}
    [IsProbabilityMeasure ν] (hν : ∀ᵐ P ∂ν, (∀ j, 0 ≤ P j) ∧ ∑ j, P j = 1) :
    1 ≤ grFactor ζ ν := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hc : (0 : ℝ) ≤ (1 / n : ℝ) ^ (1 - ζ) := by positivity
  have hle : ∀ᵐ P ∂ν, 1 ≤ ∑ j, (1 / n : ℝ) ^ (1 - ζ) * P j ^ ζ := hν.mono fun P hP =>
    one_le_split_sum Finset.univ hζ (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
      (fun j _ => hP.1 j) hP.2
  have hint : Integrable (fun P : Fin n → ℝ => ∑ j, (1 / n : ℝ) ^ (1 - ζ) * P j ^ ζ) ν := by
    refine integrable_finsetSum _ fun j _ => Integrable.const_mul ?_ _
    refine Integrable.of_bound ((measurable_pi_apply j).pow_const ζ).aestronglyMeasurable 1
      (hν.mono fun P hP => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hP.1 j) ζ)]
    exact Real.rpow_le_one (hP.1 j)
      (hP.2 ▸ Finset.single_le_sum (fun i _ => hP.1 i) (Finset.mem_univ j)) (by linarith)
  calc (1 : ℝ) = ∫ _, 1 ∂ν := by simp
    _ ≤ grFactor ζ ν := integral_mono_ae (integrable_const 1) hint hle

/-- **A factor on the terms is a change of the yardstick.**

* `ζ`: the exponent (implicit)
* `hζ`: `ζ` is not 1
* `C`: the factor (implicit)
* `hC`: `C` is positive
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is positive
* `w`: the weight of the waypoint (implicit)
* `hw`: `w` is not negative
* `q`: its discounted probability

The result is `C * termReal ζ (w / p₀) q = termReal ζ (w / (p₀ * C ^ (1 / (ζ - 1)))) q`. -/
theorem termReal_yardstick {ζ C p₀ w : ℝ} (hζ : ζ ≠ 1) (hC : 0 < C) (hp : 0 < p₀) (hw : 0 ≤ w)
    (q : ℝ) : C * termReal ζ (w / p₀) q = termReal ζ (w / (p₀ * C ^ (1 / (ζ - 1)))) q := by
  have hc : 0 < C ^ (1 / (ζ - 1)) := Real.rpow_pos_of_pos hC _
  have hz : ζ - 1 ≠ 0 := sub_ne_zero.2 hζ
  have e : (C ^ (1 / (ζ - 1))) ^ (1 - ζ) = C⁻¹ := by
    rw [← Real.rpow_mul hC.le, show 1 / (ζ - 1) * (1 - ζ) = -1 by field_simp; ring,
      Real.rpow_neg_one]
  unfold termReal
  rw [← div_div, Real.div_rpow (div_nonneg hw hp.le) hc.le, e, div_inv_eq_mul]
  ring

namespace Hierarchy

variable {D H A Ar ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ D H A Ar ι St}

/-- **The count with a factor on the terms is the count with another yardstick.**

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `hs`: the data of `Hy` are sound
* `T`: the term (implicit)
* `hT`: `T` is `C` times `termReal ζ` on arguments that are not negative
* `ζ`: the exponent (implicit)
* `hζ`: `ζ` is not 1
* `C`: the factor (implicit)
* `hC`: `C` is positive
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is positive
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative
* `Vbar`, `h`: as in `Hierarchy.count`

The result is `Hy.count T p₀ … = Hy.count (termReal ζ) (p₀ * C ^ (1 / (ζ - 1))) …`. -/
theorem count_yardstick (hs : Hy.Sound) {T : ℝ → ℝ → ℝ} {ζ C : ℝ}
    (hT : ∀ w q, 0 ≤ w → 0 ≤ q → T w q = C * termReal ζ w q) (hζ : ζ ≠ 1) (hC : 0 < C) {p₀ : ℝ}
    (hp : 0 < p₀) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d) (Vbar : H → Sit ι St → ℝ) (h : H) :
    Hy.count T p₀ disc Vbar h =
      Hy.count (termReal ζ) (p₀ * C ^ (1 / (ζ - 1))) disc Vbar h := by
  have e : Hy.countKern T p₀ disc h =
      Hy.countKern (termReal ζ) (p₀ * C ^ (1 / (ζ - 1))) disc h := by
    funext s
    unfold countKern
    cases Hy.hand s with
    | some μ => rfl
    | none =>
      cases s with
      | nil => rfl
      | cons ix up =>
        rw [Option.getD_none, Option.getD_none, moveKern_cons, moveKern_cons]
        split_ifs
        · rfl
        · refine Finset.sum_congr rfl fun y _ => congrArg (· • _) ?_
          have hw := (hs.model ix.1).stateW_pos y.2
          have hw0 : 0 ≤ (Hy.model ix.1).wayW h y := by
            refine mul_nonneg ?_ hw.le
            cases y.1 with
            | none => exact zero_le_one
            | some a => exact ((hs.model ix.1).actW_pos h a).le
          have hq : 0 ≤ (Hy.model ix.1).aimQ disc h ix.2 y :=
            Meas.expect_nonneg ((hs.model ix.1).aim_sub h ix.2 y).1 fun d _ => hd d
          unfold WayModel.wayTerm
          rw [hT _ _ (div_nonneg hw0 hp.le) hq, termReal_yardstick hζ hC hp hw0]
  unfold count
  rw [e]

end Hierarchy

/-- **(GR) Generic refinement consistency** for the count of the candidate metric with a yardstick
`p₁` for the model and a yardstick `p₀` for its refinement: on every hierarchy with laws and sound
data, the count is the expected count of the model in which nature splits every waypoint.

* `D`, `H`, `A`, `Ar`: the durations, the players and the actions
* `n`: the number of micro-waypoints (implicit)
* `ζ`: the exponent
* `ν`: the law of the shares
* `p₁`, `p₀`: the two yardsticks
* `disc`: the discount

The result is a proposition. -/
def AxiomGR (D H A Ar : Type) {n : ℕ} (ζ : ℝ) (ν : Measure (Fin n → ℝ)) (p₁ p₀ : ℝ)
    (disc : D → ℝ) : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ D H A Ar ι St), Hy.Lawful → Hy.Sound →
    ∀ (Vbar : H → Sit ι St → ℝ) (h : H),
      Hy.count (termReal ζ) p₁ disc Vbar h = Hy.count (microTerm ζ ν) p₀ disc Vbar h

/-- **(GR) fixes the yardstick**: the count with the yardstick `p₁` is the expected count of the
refined model with the yardstick `p₀`, on every hierarchy, exactly if `p₁ = p₀ C^(1/(ζ−1))`, where
`C` is the factor of the random split.

* `D`: the durations (implicit)
* `n`: the number of micro-waypoints (implicit)
* `ζ`: the exponent (implicit)
* `hζ`: `ζ` is not 1
* `ν`: the law of the shares (implicit)
* `hν`: the shares are not negative
* `hC`: the factor of `ν` is positive
* `p₁`, `p₀`: the two yardsticks (implicit)
* `h1`, `h0`: `p₁` and `p₀` are positive
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative
* `d₀`: a duration (implicit)
* `hd1`: the discount of `d₀` is 1

The result is the equivalence, for one human with one action. -/
theorem axiomGR_iff {D : Type} {n : ℕ} {ζ : ℝ} (hζ : ζ ≠ 1) {ν : Measure (Fin n → ℝ)}
    (hν : ∀ᵐ P ∂ν, ∀ j, 0 ≤ P j) (hC : 0 < grFactor ζ ν) {p₁ p₀ : ℝ} (h1 : 0 < p₁) (h0 : 0 < p₀)
    {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d) {d₀ : D} (hd1 : disc d₀ = 1) :
    AxiomGR D Unit Unit Unit ζ ν p₁ p₀ disc ↔
      p₁ = p₀ * grFactor ζ ν ^ (1 / (ζ - 1)) := by
  constructor
  · intro H
    have hl := h1Tree_lawful p₀ d₀ false
    have key : ∀ (T : ℝ → ℝ → ℝ) (p : ℝ),
        (h1Tree p₀ d₀ false).count T p disc (fun _ _ => 1) () [⟨false, 0⟩] =
          1 + T (1 * p₀ / p) 1 := by
      intro T p
      have hh : (h1Tree p₀ d₀ false).hand [⟨false, 0⟩] = none := by
        simp [Hierarchy.hand_cons, h1Tree, h1Model, h1End, Hierarchy.enterStep]
      rw [Hierarchy.count_move _ hl.hand hl.way T p disc _ () hh rfl]
      have hw : ((h1Tree p₀ d₀ false).model false).ways () (0 : Fin 3) = {(some (), 1)} := rfl
      change 1 + ∑ y ∈ ((h1Tree p₀ d₀ false).model false).ways () (0 : Fin 3), _ = _
      rw [hw, Finset.sum_singleton]
      have e1 : (h1Tree p₀ d₀ false).count T p disc (fun _ _ => 1) () [⟨false, (1 : Fin 3)⟩] = 1 :=
        Hierarchy.count_edge _ T p disc _ () rfl rfl
      have e2 : (h1Model p₀ d₀ (h1End false)).wayTerm T p disc () 0 (some (), 1) =
          T (1 * p₀ / p) 1 := by
        rw [WayModel.wayTerm, h1Model_aimQ, hd1]
        rfl
      exact congrArg (1 + ·) ((congrArg₂ (· * ·) e2 e1).trans (mul_one _))
    have e := congrFun (H Bool (fun _ => Fin 3) (h1Tree p₀ d₀ false) hl (h1Tree_sound h0 d₀ false)
      (fun _ _ => 1) ()) [⟨false, 0⟩]
    rw [key, key, integral_micro ζ hν (by positivity) zero_le_one] at e
    have e3 : termReal ζ (p₀ / p₁) 1 = grFactor ζ ν * termReal ζ (p₀ / p₀) 1 := by
      simpa only [one_mul] using add_left_cancel e
    rw [div_self h0.ne', termReal, termReal, Real.one_rpow, Real.one_rpow, mul_one, mul_one,
      mul_one] at e3
    have hz : ζ - 1 ≠ 0 := sub_ne_zero.2 hζ
    have e4 : grFactor ζ ν ^ (1 / (ζ - 1)) = p₁ / p₀ := by
      rw [← e3, ← Real.rpow_mul (div_pos h0 h1).le,
        show (1 - ζ) * (1 / (ζ - 1)) = -1 by field_simp; ring, Real.rpow_neg_one, inv_div]
    rw [e4, mul_div_cancel₀ _ h0.ne']
  · rintro rfl ι St Hy _ hs Vbar h
    exact (Hierarchy.count_yardstick hs (fun w q hw hq => integral_micro ζ hν hw hq) hζ hC h0 hd
      Vbar h).symm

/-- **(GR) with one yardstick on both sides holds only if the factor of the split is 1.**

* `D`: the durations (implicit)
* `n`: the number of micro-waypoints (implicit)
* `ζ`: the exponent (implicit)
* `hζ`: `ζ` is not 1
* `ν`: the law of the shares (implicit)
* `hν`: the shares are not negative
* `hC`: the factor of `ν` is positive
* `p₀`: the yardstick (implicit)
* `h0`: `p₀` is positive
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative
* `d₀`: a duration (implicit)
* `hd1`: the discount of `d₀` is 1

The result is the equivalence, for one human with one action. -/
theorem axiomGR_same_iff {D : Type} {n : ℕ} {ζ : ℝ} (hζ : ζ ≠ 1) {ν : Measure (Fin n → ℝ)}
    (hν : ∀ᵐ P ∂ν, ∀ j, 0 ≤ P j) (hC : 0 < grFactor ζ ν) {p₀ : ℝ} (h0 : 0 < p₀)
    {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d) {d₀ : D} (hd1 : disc d₀ = 1) :
    AxiomGR D Unit Unit Unit ζ ν p₀ p₀ disc ↔ grFactor ζ ν = 1 := by
  rw [axiomGR_iff hζ hν hC h0 h0 hd hd1]
  have hz : ζ - 1 ≠ 0 := sub_ne_zero.2 hζ
  constructor
  · intro h
    have h1 : grFactor ζ ν ^ (1 / (ζ - 1)) = 1 :=
      mul_left_cancel₀ h0.ne' (h.symm.trans (mul_one _).symm)
    have h2 := congrArg (· ^ (ζ - 1)) h1
    simpa only [← Real.rpow_mul hC.le, one_div, inv_mul_cancel₀ hz, Real.rpow_one,
      Real.one_rpow] using h2
  · intro h
    rw [h, Real.one_rpow, mul_one]

end SafeAgents
