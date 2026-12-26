import Trial.Power.WholeLowTopSat
import Trial.Power.WholeMetricNumbers

/-!
# Trial: the complete weighted metric with long-term power ∞ at the edge

`WholeMetricIff.lean` characterises the weighted metric of the published note for real values of the
long-term power at the edge of a hierarchy. The note also names the setting `V̄_L = 0`: the world
ends at the model's horizon, and no powerlessness follows. Its long-term power at the edge is `∞`.
This file admits that value.

* `HierMetricTop`: a power metric whose long-term power reads, and has, values in `WithTop ℝ`, the
  reals with `⊤ = ∞`. The other three levels are as in `HierMetric`.
* `MetricAxiomsTop`: the same axioms on `V`, `I` and `P`, and the axioms of `WholeLowTop.lean` on
  the rule of long-term power.
* `Hierarchy.metricLTop`: the note's long-term power, with the powerlessness 0 for `∞` and back.
* **`metricAxiomsTop_iff`**: the axioms hold exactly for the metric of the note, and
  **`metricAxiomsTop_iff_unique`**: with exactly one choice of its six numbers.
* `MetricAxiomsTop.finite`, `MetricAxiomsTop.coe_finite`: with real values at the edge such a metric
  is real, and is a metric of the main theorem for real values. So the case `∞` needs no new number.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeLow WholeAgg

variable {D H A Ar ι : Type} {St : ι → Type}

/-! ### The rule on a hierarchy -/

/-- **The data of one step, where the later value may be infinite**: the joint law of the wait and
of the value `v` at the next situation.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Zero D]`: the wait 0 of a hand-over
* `Hy`: the hierarchy
* `v`: the value of each situation, a real number or `⊤`
* `s`: the situation

The result is a law on the pairs (wait, value). -/
noncomputable def Hierarchy.nextDataTop [Zero D] (Hy : Hierarchy ℝ D H A Ar ι St)
    (v : Sit ι St → WithTop ℝ) (s : Sit ι St) : Meas ℝ (D × WithTop ℝ) :=
  Meas.map (fun m => (m.1, v m.2)) (Hy.nextLaw s)

/-- the data of one step off the edge are the law of a move.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `hT`: it is timed
* `v`: the value of each situation
* `s`: the situation (implicit)
* `h`: it is not at the edge

The result is `IsTopLaw (Hy.nextDataTop v s)`. -/
theorem Hierarchy.Timed.isTopLaw_nextData {Hy : Hierarchy ℝ ℝ H A Ar ι St} (hT : Hy.Timed)
    (v : Sit ι St → WithTop ℝ) {s : Sit ι St} (h : ¬ Hy.IsEdge s) :
    IsTopLaw (Hy.nextDataTop v s) :=
  isTopLaw_map (hT.nextLaw_spec le_rfl h).1
    (fun m hm => ((hT.nextLaw_spec le_rfl h).2 m hm).1) fun m => v m.2

/-- **A rule determines the values on a hierarchy**, also with the value `∞`: two functions on the
situations with the same values at the edge that follow the same rule elsewhere are equal.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `hT`: it is timed
* `R`: the rule (implicit)
* `pow`: the present power (implicit)
* `Lbar`: the values at the edge (implicit)
* `v`, `w`: the two functions (implicit)
* `hv`, `hw`: at the edge they have the given values
* `hv'`, `hw'`: elsewhere they follow the rule

The result is `v = w`. -/
theorem eq_of_topRule {Hy : Hierarchy ℝ ℝ H A Ar ι St} (hT : Hy.Timed) {R : TopRule ℝ}
    {pow : Sit ι St → ℝ} {Lbar v w : Sit ι St → WithTop ℝ}
    (hv : ∀ s, Hy.IsEdge s → v s = Lbar s)
    (hv' : ∀ s, ¬ Hy.IsEdge s → v s = R (pow s) (Hy.nextDataTop v s))
    (hw : ∀ s, Hy.IsEdge s → w s = Lbar s)
    (hw' : ∀ s, ¬ Hy.IsEdge s → w s = R (pow s) (Hy.nextDataTop w s)) : v = w := by
  funext s
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : Hy.IsEdge s
    · rw [hv s hs, hw s hs]
    · rw [hv' s hs, hw' s hs]
      refine congrArg _ (map_congr fun m hm => ?_)
      rw [ih _ (hn ▸ ((hT.nextLaw_spec le_rfl hs).2 m hm).2) m.2 rfl]

/-! ### The long-term power of the note -/

/-- **Long-term power with the unit `κ`, where the value at the edge may be `∞`**: the level of the
solution of `V(s) = E[κ (1 − e^(−ω_r D)) 2^(−η P(s)) + e^(−ω_r D) V(s′)]` with `2^(−η L̄)` at the
edge, which is 0 for `L̄ = ∞`; and the level of 0 is `∞`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy
* `m`: the parameters
* `κ`: the unit
* `Vbar`: the counts at the edge
* `Lbar`: the long-term powers at the edge, real numbers or `⊤`
* `s`: the situation

The result is a real number or `⊤`. -/
noncomputable def Hierarchy.metricLTop [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (m : MetricPar) (κ : ℝ) (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → WithTop ℝ)
    (s : Sit ι St) : WithTop ℝ :=
  levelTop m.η (Hy.lowCount (Hy.metricLow m Vbar) (fun d => κ * (1 - expFactor m.ωr d))
    (expFactor m.ωr) (fun s => lowTop m.η (Lbar s)) s)

/-- the powerlessness count of the note is not negative.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy (implicit)
* `hT`: it is timed
* `m`: the parameters
* `hω`: the rate `ω_r` is positive
* `κ`: the unit (implicit)
* `hκ`: it is not negative
* `Vbar`: the counts at the edge
* `VL`: the powerlessness at the edge (implicit)
* `hV`: it is not negative
* `s`: the situation

The result: the count at `s` is at least 0. -/
theorem lowCount_nonneg_note [Fintype H] {Hy : Hierarchy ℝ ℝ H A Ar ι St} (hT : Hy.Timed)
    (m : MetricPar) (hω : 0 < m.ωr) {κ : ℝ} (hκ : 0 ≤ κ) (Vbar : H → Sit ι St → ℝ)
    {VL : Sit ι St → ℝ} (hV : ∀ s, 0 ≤ VL s) (s : Sit ι St) :
    0 ≤ Hy.lowCount (Hy.metricLow m Vbar) (fun d => κ * (1 - expFactor m.ωr d))
      (expFactor m.ωr) VL s := by
  have ha : IsDisc (expFactor m.ωr) := isDisc_exp hω
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hs : Hy.IsEdge s
    · rw [Hy.lowCount_edge _ _ _ _ hs.1 hs.2]
      exact hV s
    · rw [Hy.lowCount_next hT.lawful.hand hT.flow _
        (show (fun d => κ * (1 - expFactor m.ωr d)) (0 : ℝ) = 0 by
          show κ * (1 - expFactor m.ωr 0) = 0
          rw [ha.zero, sub_self, mul_zero]) ha.zero _ hs]
      refine Finset.sum_nonneg fun k hk => ?_
      obtain ⟨h0, h1⟩ := (hT.nextLaw_spec le_rfl hs).2 k hk
      refine mul_nonneg ((hT.nextLaw_spec le_rfl hs).1.1 k) (add_nonneg (mul_nonneg ?_ ?_)
        (mul_nonneg (ha.pos' h0).le (ih _ (hn ▸ h1) k.2 rfl)))
      · exact (Real.rpow_pos_of_pos two_pos _).le
      · exact mul_nonneg hκ (by linarith [ha.le_one h0])

/-- **The note's long-term power follows its rule, also with the value `∞` at the edge.**

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy (implicit)
* `hT`: it is timed
* `m`: the parameters
* `hη`, `hω`: exponent and rate are positive
* `κ`: the unit (implicit)
* `hκ`: it is positive
* `Vbar`, `Lbar`: the values at the edge

The result is the two statements: the given values at the edge, and the rule elsewhere. -/
theorem metricLTop_rule [Fintype H] {Hy : Hierarchy ℝ ℝ H A Ar ι St} (hT : Hy.Timed)
    (m : MetricPar) (hη : 0 < m.η) (hω : 0 < m.ωr) {κ : ℝ} (hκ : 0 < κ)
    (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → WithTop ℝ) :
    (∀ s, Hy.IsEdge s → Hy.metricLTop m κ Vbar Lbar s = Lbar s) ∧
      ∀ s, ¬ Hy.IsEdge s → Hy.metricLTop m κ Vbar Lbar s =
        topRule m.η κ (expFactor m.ωr) (Hy.metricP m Vbar s)
          (Hy.nextDataTop (Hy.metricLTop m κ Vbar Lbar) s) := by
  have ha : IsDisc (expFactor m.ωr) := isDisc_exp hω
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · rw [Hierarchy.metricLTop, Hy.lowCount_edge _ _ _ _ hs.1 hs.2, levelTop_lowTop hη.ne']
  · have e : topMean m.η κ (expFactor m.ωr) (Hy.metricP m Vbar s)
        (Hy.nextDataTop (Hy.metricLTop m κ Vbar Lbar) s) =
        Hy.lowCount (Hy.metricLow m Vbar) (fun d => κ * (1 - expFactor m.ωr d))
          (expFactor m.ωr) (fun s => lowTop m.η (Lbar s)) s := by
      rw [Hy.lowCount_next hT.lawful.hand hT.flow _
        (show (fun d => κ * (1 - expFactor m.ωr d)) (0 : ℝ) = 0 by
          show κ * (1 - expFactor m.ωr 0) = 0
          rw [ha.zero, sub_self, mul_zero]) ha.zero _ hs, topMean, Hierarchy.nextDataTop,
        Meas.expect_map]
      refine Meas.expect_congr fun k _ => ?_
      show κ * (1 - expFactor m.ωr k.1) * lowOf m.η (Hy.metricP m Vbar s) +
        expFactor m.ωr k.1 * lowTop m.η (Hy.metricLTop m κ Vbar Lbar k.2) = _
      rw [Hierarchy.metricLTop, lowTop_levelTop hη.ne'
        (lowCount_nonneg_note hT m hω hκ.le Vbar (fun s => lowTop_nonneg _ _) k.2)]
      refine congrArg₂ _ ?_ rfl
      rw [mul_comm]
      rfl
    rw [topRule, e, Hierarchy.metricLTop]

/-- **With real values at the edge the long-term power is real**, and it is that of the main
theorem.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy (implicit)
* `hT`: it is timed
* `m`: the parameters
* `hη`, `hω`: exponent and rate are positive
* `κ`: the unit (implicit)
* `hκ`: it is positive
* `Vbar`: the counts at the edge
* `Lbar`: the long-term powers at the edge, real numbers

The result is `metricLTop` with these values `= metricLUnit`, as functions of the situation. -/
theorem metricLTop_coe [Fintype H] {Hy : Hierarchy ℝ ℝ H A Ar ι St} (hT : Hy.Timed)
    (m : MetricPar) (hη : 0 < m.η) (hω : 0 < m.ωr) {κ : ℝ} (hκ : 0 < κ)
    (Vbar : H → Sit ι St → ℝ) (Lbar : Sit ι St → ℝ) :
    Hy.metricLTop m κ Vbar (fun s => (Lbar s : WithTop ℝ)) =
      fun s => ((Hy.metricLUnit m κ Vbar Lbar s : ℝ) : WithTop ℝ) := by
  obtain ⟨h1, h2⟩ := metricLTop_rule hT m hη hω hκ Vbar fun s => (Lbar s : WithTop ℝ)
  obtain ⟨h3, h4⟩ := WholeMetric.metricLUnit_rule hT m hη hω hκ Vbar Lbar
  refine eq_of_topRule hT h1 h2 (fun s hs => congrArg _ (h3 s hs)) fun s hs => ?_
  have ha : IsDisc (expFactor m.ωr) := isDisc_exp hω
  have hl := hT.isMoveLaw_nextData le_rfl (Hy.metricLUnit m κ Vbar Lbar) hs
  have e : Hy.nextDataTop (fun s => ((Hy.metricLUnit m κ Vbar Lbar s : ℝ) : WithTop ℝ)) s =
      toTop (Hy.nextData (Hy.metricLUnit m κ Vbar Lbar) s) := by
    rw [toTop, Hierarchy.nextData, Meas.map_map]
    rfl
  rw [e, topRule_toTop hκ.le ha _ hl, lowRuleUnit_eq hη.ne' hκ, ← h4 s hs]

/-! ### Power metrics whose long-term power may be infinite -/

/-- **A power metric on hierarchies whose long-term power may be `∞`** (for review): as
`HierMetric`, but `L` reads values in `WithTop ℝ` at the edge and has values there.

* `A`: the players' actions
* `Ar`: the robot's actions

The result is the type of such metrics. -/
structure HierMetricTop (A Ar : Type) where
  /-- `V`: what each player can bring about, a count, from the counts at the edge -/
  V : (H : Type) → [Fintype H] → HierCount ℝ ℝ H A Ar
  /-- `I`: the power of each player now, in bits, from the counts at the edge -/
  I : (H : Type) → [Fintype H] → HierCount ℝ ℝ H A Ar
  /-- `P`: the power of all players now, from the counts at the edge -/
  P : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ ℝ H A Ar ι St → (H → Sit ι St → ℝ) → Sit ι St → ℝ
  /-- `L`: long-term power, from the counts and the long-term powers at the edge -/
  L : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ ℝ H A Ar ι St → (H → Sit ι St → ℝ) → (Sit ι St → WithTop ℝ) →
      Sit ι St → WithTop ℝ

/-- **The metric for real values at the edge**: `L` at such values, read as a real number (0 where
it is `∞`, which the axioms exclude, `MetricAxiomsTop.coe_finite`).

* `A`, `Ar`: the actions (implicit)
* `M`: the metric

The result is a power metric in the sense of `WholeMetric.lean`. -/
noncomputable def HierMetricTop.finite (M : HierMetricTop A Ar) : HierMetric A Ar where
  V := M.V
  I := M.I
  P := M.P
  L H _ ι St Hy Vbar Lbar s := (M.L H ι St Hy Vbar (fun s => (Lbar s : WithTop ℝ)) s).untopD 0

/-- **The metric of the note as a power metric whose long-term power may be `∞`.**

* `A`, `Ar`: the actions (implicit)
* `m`: the parameters
* `κ`: the unit of long-term power

The result is the metric with the values `metricV`, `metricI`, `metricP` and `metricLTop`. -/
noncomputable def noteMetricTop (m : MetricPar) (κ : ℝ) : HierMetricTop A Ar where
  V _ _ _ _ Hy Vbar := Hy.metricV m Vbar
  I _ _ _ _ Hy Vbar := Hy.metricI m Vbar
  P _ _ _ _ Hy Vbar := Hy.metricP m Vbar
  L _ _ _ _ Hy Vbar Lbar := Hy.metricLTop m κ Vbar Lbar

/-- **Two such metrics have the same values** on every hierarchy of the class, for every finite type
of players that is not empty.

* `A`, `Ar`: the actions (implicit)
* `M`, `M'`: the two metrics

The result is a proposition. -/
def HierMetricTop.Same (M M' : HierMetricTop A Ar) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
      M.V H ι St Hy Vbar = M'.V H ι St Hy Vbar ∧ M.I H ι St Hy Vbar = M'.I H ι St Hy Vbar ∧
        M.P H ι St Hy Vbar = M'.P H ι St Hy Vbar ∧
          ∀ Lbar, M.L H ι St Hy Vbar Lbar = M'.L H ι St Hy Vbar Lbar

/-- **The axioms on `L`, where its values may be `∞`** (for review): (L0), at the edge `L` is the
given value, and elsewhere it is a function `R` of the present power `P` and of the joint law of the
wait and of the later `L`; and `R` meets `TopAxioms`.

* `A`, `Ar`: the actions (implicit)
* `M`: the metric

The result is a proposition. -/
def AxiomsLongTop (M : HierMetricTop A Ar) : Prop :=
  ∃ R : TopRule ℝ, TopAxioms R ∧
    ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
      ∀ Lbar : Sit ι St → WithTop ℝ,
        (∀ s, Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s = Lbar s) ∧
        ∀ s, ¬ Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s =
          R (M.P H ι St Hy Vbar s) (Hy.nextDataTop (M.L H ι St Hy Vbar Lbar) s)

/-- **The axioms on the complete metric, where long-term power may be `∞`** (for review): those of
`MetricAxiomsUnit` on `V`, `I` and `P`, and `AxiomsLongTop`.

* `A`, `Ar`: the actions (implicit)
* `M`: the metric
* `p₀`: the yardstick, the weight of volume 1

The result is a proposition, the conjunction of the fields. -/
structure MetricAxiomsTop (M : HierMetricTop A Ar) (p₀ : ℝ) : Prop where
  /-- the axioms on `V`, `I` and `P` -/
  now : NowAxioms M.finite p₀
  /-- the axioms on `L` -/
  long : AxiomsLongTop M

namespace WholeMetric

/-- **The axioms hold exactly for the metric of the note, also where long-term power may be `∞`**
(main theorem of this file). A metric meets `MetricAxiomsTop` if and only if there are numbers `ζ >
0`, `ω_H ≥ 0`, `ξ > 0`, `η > 0`, `ω_r > 0` and `κ > 0` such that its values are `metricV`,
`metricI`, `metricP` and `metricLTop`, on every hierarchy of the class and for all values at the
edge.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick, the weight of volume 1 (implicit)
* `hp`: `0 < p₀`
* `M`: the metric

The result is the equivalence. -/
theorem metricAxiomsTop_iff [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (M : HierMetricTop A Ar) :
    MetricAxiomsTop M p₀ ↔ ∃ (m : MetricPar) (κ : ℝ), m.p₀ = p₀ ∧ 0 < m.ζ ∧ 0 ≤ m.ωH ∧ 0 < m.ξ ∧
      0 < m.η ∧ 0 < m.ωr ∧ 0 < κ ∧ M.Same (noteMetricTop m κ) := by
  constructor
  · rintro ⟨h, R, hR, hL⟩
    obtain ⟨ζ, ωH, ξ, hζ, hω, hξ, hN⟩ := now_values hp h
    obtain ⟨η, κ, a, hη, hκ, ha, hRa⟩ := topRule_of_axioms hR
    obtain ⟨γ, h0, h1, hγ⟩ := isDisc_real ha
    -- the rate that belongs to the discount
    have hωr : 0 < -Real.log γ := neg_pos.2 (Real.log_neg h0 h1)
    have hd : ∀ d, 0 ≤ d → a d = expFactor (-Real.log γ) d := fun d hd => by
      rw [hγ d hd, expFactor, Real.rpow_def_of_pos h0]
      exact congrArg _ (by ring)
    refine ⟨⟨ζ, ξ, η, 1, p₀, ωH, -Real.log γ⟩, κ, rfl, hζ, hω, hξ, hη, hωr, hκ,
      fun H _ _ ι St Hy Vbar hC => ?_⟩
    obtain ⟨e1, e2, e3⟩ := hN ⟨ζ, ξ, η, 1, p₀, ωH, -Real.log γ⟩ rfl rfl rfl rfl H ι St Hy Vbar hC
    refine ⟨e1, e2, e3, fun Lbar => ?_⟩
    obtain ⟨he, hs⟩ := hL H ι St Hy Vbar hC Lbar
    obtain ⟨he', hs'⟩ := metricLTop_rule hC.timed ⟨ζ, ξ, η, 1, p₀, ωH, -Real.log γ⟩ hη hωr hκ
      Vbar Lbar
    refine eq_of_topRule (R := topRule η κ (expFactor (-Real.log γ))) hC.timed he (fun s hse => ?_)
      he' hs'
    have hl := hC.timed.isTopLaw_nextData (M.L H ι St Hy Vbar Lbar) hse
    have e3' : M.P H ι St Hy Vbar = Hy.metricP ⟨ζ, ξ, η, 1, p₀, ωH, -Real.log γ⟩ Vbar := e3
    rw [hs s hse, hRa _ _ hl, e3', topRule, topRule, topMean, topMean]
    refine congrArg _ (Meas.expect_congr fun k hk => ?_)
    rw [hd k.1 (hl.wait_nonneg k hk)]
  · rintro ⟨m, κ, rfl, hζ, hω, hξ, hη, hωr, hκ, hM⟩
    refine ⟨now_of_values hp hζ hω hξ fun H _ _ ι St Hy Vbar hC =>
      ⟨(hM H ι St Hy Vbar hC).1, (hM H ι St Hy Vbar hC).2.1, (hM H ι St Hy Vbar hC).2.2.1⟩,
      topRule m.η κ (expFactor m.ωr), topRule_axioms ⟨1, one_pos⟩ hη hκ (isDisc_exp hωr)
        fun _ _ _ => rfl, fun H _ _ ι St Hy Vbar hC Lbar => ?_⟩
    obtain ⟨_, _, e3, e4⟩ := hM H ι St Hy Vbar hC
    rw [e3, e4 Lbar]
    exact metricLTop_rule hC.timed m hη hωr hκ Vbar Lbar

/-- **For real values at the edge it is a metric of the main theorem.**

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `M`: the metric (implicit)
* `h`: it meets the axioms

The result: `M.finite` meets `MetricAxiomsUnit`. -/
theorem _root_.SafeAgents.MetricAxiomsTop.finite [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀)
    {M : HierMetricTop A Ar}
    (h : MetricAxiomsTop M p₀) : MetricAxiomsUnit M.finite p₀ := by
  obtain ⟨m, κ, h1, h2, h3, h4, h5, h6, h7, hM⟩ := (metricAxiomsTop_iff hp M).1 h
  refine (metricAxiomsUnit_iff hp _).2 ⟨m, κ, h1, h2, h3, h4, h5, h6, h7,
    fun H _ _ ι St Hy Vbar hC => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hM H ι St Hy Vbar hC
  refine ⟨e1, e2, e3, fun Lbar => funext fun s => ?_⟩
  have e5 := congrFun ((e4 fun s => (Lbar s : WithTop ℝ)).trans
    (metricLTop_coe hC.timed m h5 h6 h7 Vbar Lbar)) s
  exact congrArg (WithTop.untopD 0) e5

/-- **Real values at the edge give real long-term powers.**

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `M`: the metric (implicit)
* `h`: it meets the axioms
* `H`, `[Fintype H]`, `[Nonempty H]`: the players, finitely many and at least one (`H` implicit)
* `ι`, `St`: the nodes and their states (implicit)
* `Hy`: the hierarchy (implicit)
* `Vbar`: the counts at the edge (implicit)
* `hC`: the hierarchy and the counts are in the class
* `Lbar`: the real long-term powers at the edge
* `s`: the situation

The result: the long-term power at `s` is the real number that `M.finite` gives. -/
theorem _root_.SafeAgents.MetricAxiomsTop.coe_finite [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀)
    {M : HierMetricTop A Ar}
    (h : MetricAxiomsTop M p₀) {H : Type} [Fintype H] [Nonempty H] {ι : Type} {St : ι → Type}
    {Hy : Hierarchy ℝ ℝ H A Ar ι St} {Vbar : H → Sit ι St → ℝ} (hC : MetricClass ι St Hy Vbar)
    (Lbar : Sit ι St → ℝ) (s : Sit ι St) :
    M.L H ι St Hy Vbar (fun s => (Lbar s : WithTop ℝ)) s =
      ((M.finite.L H ι St Hy Vbar Lbar s : ℝ) : WithTop ℝ) := by
  obtain ⟨m, κ, h1, h2, h3, h4, h5, h6, h7, hM⟩ := (metricAxiomsTop_iff hp M).1 h
  have e5 := congrFun (((hM H ι St Hy Vbar hC).2.2.2 fun s => (Lbar s : WithTop ℝ)).trans
    (metricLTop_coe hC.timed m h5 h6 h7 Vbar Lbar)) s
  have e6 : M.finite.L H ι St Hy Vbar Lbar s =
      (M.L H ι St Hy Vbar (fun s => (Lbar s : WithTop ℝ)) s).untopD 0 := rfl
  rw [e6, e5]
  rfl

/-- **Exactly one choice of the six numbers**, also where long-term power may be `∞`.

* `A`, `Ar`: the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `M`: the metric

The result: `M` meets the axioms if and only if exactly one choice of the numbers, with the right
signs, gives a metric of the note with the values of `M`. -/
theorem metricAxiomsTop_iff_unique [Nonempty Ar] {p₀ : ℝ} (hp : 0 < p₀) (M : HierMetricTop A Ar) :
    MetricAxiomsTop M p₀ ↔
      ∃! n : Numbers, n.Ok ∧ M.Same (noteMetricTop (n.par p₀) n.κ) := by
  constructor
  · intro h
    obtain ⟨m, κ, h1, h2, h3, h4, h5, h6, h7, hM⟩ := (metricAxiomsTop_iff hp M).1 h
    obtain ⟨n, _, hu⟩ := (metricAxiomsUnit_iff_unique hp M.finite).1 (h.finite hp)
    -- a choice of the numbers for `M` is one for its finite part
    have hfin : ∀ k : Numbers, k.Ok → M.Same (noteMetricTop (k.par p₀) k.κ) →
        M.finite.Same (noteMetric (k.par p₀) k.κ) := fun k hk hS H _ _ ι St Hy Vbar hC => by
      obtain ⟨e1, e2, e3, e4⟩ := hS H ι St Hy Vbar hC
      refine ⟨e1, e2, e3, fun Lbar => funext fun s => ?_⟩
      have e5 := congrFun ((e4 fun s => (Lbar s : WithTop ℝ)).trans
        (metricLTop_coe hC.timed (k.par p₀) hk.η_pos hk.ωr_pos hk.κ_pos Vbar Lbar)) s
      exact congrArg (WithTop.untopD 0) e5
    subst h1
    have hS : M.Same (noteMetricTop
        ((⟨m.ζ, m.ωH, m.ξ, m.η, m.ωr, κ⟩ : Numbers).par m.p₀) κ) := hM
    have hO : (⟨m.ζ, m.ωH, m.ξ, m.η, m.ωr, κ⟩ : Numbers).Ok := ⟨h2, h3, h4, h5, h6, h7⟩
    refine ⟨_, ⟨hO, hS⟩, fun k hk => ?_⟩
    rw [hu k ⟨hk.1, hfin k hk.1 hk.2⟩, hu _ ⟨hO, hfin _ hO hS⟩]
  · rintro ⟨n, ⟨hO, hS⟩, _⟩
    exact (metricAxiomsTop_iff hp M).2 ⟨n.par p₀, n.κ, rfl, hO.ζ_pos, hO.ωH_nonneg, hO.ξ_pos,
      hO.η_pos, hO.ωr_pos, hO.κ_pos, hS⟩

end WholeMetric

end SafeAgents
