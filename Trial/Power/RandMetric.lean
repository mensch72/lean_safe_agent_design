import Trial.Power.RandCountIff
import Trial.Power.RandLow
import Trial.Power.WholeMetricNumbers

/-!
# Trial: the complete weighted metric where every duration may have any law

The metric of the published note on hierarchies of models `Hierarchy ℝ RandTime …`: every wait of a
model, until a waypoint or of a move, is a `RandTime`, a probability on the times from 0 on. Waits
with finitely many values and exponential clocks are special cases. The landings still have finitely
many values.

* `timeMetric n p₀`: the note's metric with the six numbers `n`; a duration `d` is discounted by
  `E[e^(−ω d)]` (`RandTime.disc`).
* `TimeMetricAxioms M p₀`: **the axioms on a power metric `M`**, for review. They are those of
  `WholeMetric.lean` in their local form: the count at a situation is a function `Φ` of the data of
  its waypoints that meets `TimeCountAxioms`; the power of a player is a function of the count that
  meets `PowerAxioms`; the power of all players is a function of the numbers of humans and powers
  that meets `AggAxioms`; long-term power follows a rule that meets `LowAxiomsUnit` and
  `AxiomLawOnly`.

The theorem is in `RandMetricIff.lean`.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory WholeCount WholeLow WholeAgg WholeMetric
open scoped ENNReal

variable {H A Ar ι : Type} {St : ι → Type}

/-! ### Laws of random durations -/

/-- **The law of a random choice among random durations.**

* `μ`: a finite combination of durations, whose mass may be below 1

The result is the measure `∑ μ(d) · law of d` on the times. -/
noncomputable def mixLaw (μ : Meas ℝ RandTime) : Measure ℝ :=
  μ.sum fun d w => ENNReal.ofReal w • d.law

/-- the mixed law is a law of a wait.

* `μ`: the combination (implicit)
* `h`: its weights are not negative and add up to at most 1

The result is `IsTimeLaw (mixLaw μ)`. -/
theorem isTimeLaw_mixLaw {μ : Meas ℝ RandTime} (h : Meas.IsSubProb μ) : IsTimeLaw (mixLaw μ) := by
  have hn := (Meas.nonNeg_iff μ).1 h.1
  constructor
  · rw [mixLaw, Finsupp.sum, sum_apply]
    exact Finset.sum_eq_zero fun d _ => by rw [smul_apply, d.nonneg, smul_zero]
  · rw [mixLaw, Finsupp.sum, sum_apply]
    simp only [smul_apply, smul_eq_mul, RandTime.mass, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun d _ => hn d, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h.2

/-- the discounted probability of the mixed law.

* `ω`: the discount rate (implicit)
* `hω`: it is not negative
* `μ`: the combination (implicit)
* `h`: its weights are not negative

The result is `laplace ω (mixLaw μ) = E_μ[disc ω]`. -/
theorem laplace_mixLaw {ω : ℝ} (hω : 0 ≤ ω) {μ : Meas ℝ RandTime} (h : ∀ d, 0 ≤ μ d) :
    laplace ω (mixLaw μ) = Meas.expect μ (RandTime.disc ω) := by
  rw [laplace, mixLaw, Finsupp.sum, integral_finsetSum_measure fun d _ =>
    (d.isTimeLaw.integrable hω).smul_measure ENNReal.ofReal_ne_top]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (h d)]
  rfl

/-! ### The data at a situation -/

/-- **The data of the waypoints at a situation** (for review); the counterpart of `wayData`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `p₀`: the yardstick
* `V`: the count at each situation, for the counts after the waypoints
* `h`: the player
* the last argument: the situation

The result is one `TimeDatum` for each waypoint of the player `h` in the finest model and each
situation after the hand-overs that can follow it. -/
noncomputable def Hierarchy.timeData (Hy : Hierarchy ℝ RandTime H A Ar ι St) (p₀ : ℝ)
    (V : Sit ι St → ℝ) (h : H) : Sit ι St → Multiset TimeDatum
  | [] => 0
  | ix :: up => ((Hy.model ix.1).ways h ix.2).val.bind fun y =>
      (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).support.val.map fun s' =>
        { act := y.1.elim 1 ((Hy.model ix.1).actW h)
          vol := (Hy.model ix.1).stateW y.2 *
            Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' / p₀
          law := ENNReal.ofReal (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s') •
            mixLaw ((Hy.model ix.1).aimLaw h ix.2 y)
          later := V s' }

/-- **The hierarchies on which the axioms are read** (for review): the ranks are lawful, the data
are sound, and the counts at the edge are at least 1. No duration is negative, by the type.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `ι`, `St`: the nodes and their states
* `Hy`: the hierarchy
* `Vbar`: the counts at the edge

The result is a proposition, the conjunction of the fields. -/
structure TimeClass (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ RandTime H A Ar ι St)
    (Vbar : H → Sit ι St → ℝ) : Prop where
  /-- hand-overs and moves aimed at a waypoint lower the ranks -/
  lawful : Hy.Lawful
  /-- the data of the models, the numbers of humans, and the entry and exit laws are sound -/
  sound : Hy.Sound
  /-- the moves at which nobody aims lower the rank -/
  flow : Hy.FlowLaw
  /-- the counts at the edge are at least 1 -/
  one_le : ∀ h s, 1 ≤ Vbar h s

/-- such a hierarchy is one on which long-term power follows a rule.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`, `Vbar`: the hierarchy and the counts at its edge (implicit)
* `h`: it is in the class

The result is `Hy.Timed`. -/
theorem TimeClass.timed {Hy : Hierarchy ℝ RandTime H A Ar ι St} {Vbar : H → Sit ι St → ℝ}
    (h : TimeClass ι St Hy Vbar) : Hy.Timed :=
  ⟨h.lawful, h.sound, h.flow, fun _ _ _ m _ => RandTime.zero_le m.1⟩

/-! ### Power metrics and their axioms -/

/-- **A power metric on hierarchies with random durations** (for review); the counterpart of
`HierMetric`: four values at every situation, for every finite type `H` of players, every hierarchy
of models and every choice of values at its edge.

* `A`: the players' actions
* `Ar`: the robot's actions

The result is the type of such metrics. -/
structure TimeMetric (A Ar : Type) where
  /-- `V`: what each player can bring about, a count, from the counts at the edge -/
  V : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → ℝ) → H → Sit ι St → ℝ
  /-- `I`: the power of each player now, in bits, from the counts at the edge -/
  I : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → ℝ) → H → Sit ι St → ℝ
  /-- `P`: the power of all players now, from the counts at the edge -/
  P : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → ℝ) → Sit ι St → ℝ
  /-- `L`: long-term power, from the counts and the long-term powers at the edge -/
  L : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ RandTime H A Ar ι St → (H → Sit ι St → ℝ) → (Sit ι St → ℝ) → Sit ι St → ℝ

/-- **A count follows a function of the data** (for review): at the edge it is the given value, a
hand-over is a chance event, and elsewhere it is `Φ` of the data of the waypoints.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy
* `p₀`: the yardstick
* `Φ`: the function of the data
* `Vbar`: the counts at the edge
* `V`: the count

The result is a proposition, the conjunction of the fields. -/
structure Hierarchy.CountFollows (Hy : Hierarchy ℝ RandTime H A Ar ι St) (p₀ : ℝ)
    (Φ : Multiset TimeDatum → ℝ) (Vbar V : H → Sit ι St → ℝ) : Prop where
  /-- at the edge the count is the given one -/
  edge : ∀ h s, Hy.hand s = none → Hy.atEdge s = true → V h s = Vbar h s
  /-- a hand-over is a chance event -/
  hand : ∀ h s μ, Hy.hand s = some μ → V h s = Meas.expect μ (V h)
  /-- elsewhere the count is a function of the data of the waypoints -/
  data : ∀ h s, Hy.hand s = none → Hy.atEdge s = false → V h s = Φ (Hy.timeData p₀ (V h) h s)

/-- **The axioms on the power of one player** (for review), on the function `f` that turns a count
into a power; the counterparts of `AxiomNoPower` and `AxiomBits`.

* `Φ`: the count as a function of the data
* `f`: the power as a function of the count

The result is a proposition, the conjunction of the fields. -/
structure PowerAxioms (Φ : Multiset TimeDatum → ℝ) (f : ℝ → ℝ) : Prop where
  /-- no waypoint, no power -/
  noPower : f (Φ 0) = 0
  /-- halving a chance costs one bit: if a sure step to a situation with the count `x'` is worth as
  much as a `c`-chance of one with the count `x`, the power there is lower by `log₂ (1/c)` -/
  bits : ∀ (k : TimeDatum) (n : Multiset TimeDatum) (c x x' : ℝ), 0 < c → c ≤ 1 → 1 ≤ x →
    1 ≤ x' → k.Good → (∀ a ∈ n, a.Good) →
      Φ ({ k with law := ENNReal.ofReal c • Measure.dirac 0, later := x } ::ₘ n) =
        Φ ({ k with law := Measure.dirac 0, later := x' } ::ₘ n) → f x' = f x + Real.logb 2 c

/-- **The axioms on a power metric on hierarchies with random durations** (for review), in local
form. There are four functions, each with its axioms, that the metric follows on every hierarchy of
the class:

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `Φ`, the count from the data of the waypoints: `TimeCountAxioms`;
* `f`, the power of a player from the count: `PowerAxioms`;
* `Ψ`, the power of all from the numbers of humans and the powers of the players: `AggAxioms`;
* `R`, long-term power from the present power and the law of the next move: `LowAxiomsUnit`, and
  only the joint law of time and later power counts, `AxiomLawOnly`.

Arguments:

* `M`: the metric
* `p₀`: the yardstick, the weight of volume 1

The result is a proposition. -/
def TimeMetricAxioms (M : TimeMetric A Ar) (p₀ : ℝ) : Prop :=
  ∃ (Φ : Multiset TimeDatum → ℝ) (f : ℝ → ℝ) (Ψ : Multiset (ℝ × ℝ) → ℝ) (R : MoveRule RandTime),
    (TimeCountAxioms Φ ∧ PowerAxioms Φ f ∧ AggAxioms Ψ ∧ LowAxiomsUnit R ∧ AxiomLawOnly R) ∧
    ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ RandTime H A Ar ι St) (Vbar : H → Sit ι St → ℝ),
      TimeClass ι St Hy Vbar →
        Hy.CountFollows p₀ Φ Vbar (M.V H ι St Hy Vbar) ∧
        (∀ h s, M.I H ι St Hy Vbar h s = f (M.V H ι St Hy Vbar h s)) ∧
        (∀ s, M.P H ι St Hy Vbar s = Ψ (Hy.profileAt (M.I H ι St Hy Vbar) s)) ∧
        ∀ Lbar : Sit ι St → ℝ,
          (∀ s, Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s = Lbar s) ∧
          ∀ s, ¬ Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s =
            R (M.P H ι St Hy Vbar s) (Hy.nextData (M.L H ι St Hy Vbar Lbar) s)

/-- **The metric of the note, with random durations.** Every duration `d` is discounted by
`E[e^(−ω d)]`.

* `A`, `Ar`: the players' actions and the robot's actions
* `n`: the six numbers `ζ`, `ω_H`, `ξ`, `η`, `ω_r`, `κ`
* `p₀`: the yardstick

The result is a power metric. -/
noncomputable def timeMetric (n : Numbers) (p₀ : ℝ) : TimeMetric A Ar where
  V _ _ _ _ Hy Vbar h := Hy.count (termReal n.ζ) p₀ (RandTime.disc n.ωH) Vbar h
  I _ _ _ _ Hy Vbar h s := levelI n.ζ (Hy.count (termReal n.ζ) p₀ (RandTime.disc n.ωH) Vbar h s)
  P _ _ _ _ Hy Vbar s := levelP n.ξ Hy.humans fun h =>
    levelI n.ζ (Hy.count (termReal n.ζ) p₀ (RandTime.disc n.ωH) Vbar h s)
  L _ _ _ _ Hy Vbar Lbar s := levelL n.η (Hy.lowCount
    (fun s => lowOf n.η (levelP n.ξ Hy.humans fun h =>
      levelI n.ζ (Hy.count (termReal n.ζ) p₀ (RandTime.disc n.ωH) Vbar h s)))
    (fun d => n.κ * (1 - RandTime.disc n.ωr d)) (RandTime.disc n.ωr)
    (fun s => lowOf n.η (Lbar s)) s)

/-- **Two power metrics have the same values** on every hierarchy of the class.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`, `M'`: the two metrics

The result is a proposition. -/
def TimeMetric.Same (M M' : TimeMetric A Ar) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ RandTime H A Ar ι St) (Vbar : H → Sit ι St → ℝ), TimeClass ι St Hy Vbar →
      M.V H ι St Hy Vbar = M'.V H ι St Hy Vbar ∧ M.I H ι St Hy Vbar = M'.I H ι St Hy Vbar ∧
        M.P H ι St Hy Vbar = M'.P H ι St Hy Vbar ∧
          ∀ Lbar, M.L H ι St Hy Vbar Lbar = M'.L H ι St Hy Vbar Lbar

/-! ### The count on a hierarchy as a function of the data -/

variable {Hy : Hierarchy ℝ RandTime H A Ar ι St} {Vbar : H → Sit ι St → ℝ}

/-- a sum over the data at a situation.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `Hy`: the hierarchy (implicit)
* `p₀`, `V`, `h`: as in `timeData`
* `ix`, `up`: the finest state of the situation and the chain above it
* `f`: the function that is summed

The result is the sum over the waypoints and the situations after the hand-overs. -/
theorem Hierarchy.sum_timeData (p₀ : ℝ) (V : Sit ι St → ℝ) (h : H) (ix : Σ i, St i)
    (up : Sit ι St) (f : TimeDatum → ℝ) : ((Hy.timeData p₀ V h (ix :: up)).map f).sum =
      ∑ y ∈ (Hy.model ix.1).ways h ix.2,
        ∑ s' ∈ (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).support,
          f { act := y.1.elim 1 ((Hy.model ix.1).actW h)
              vol := (Hy.model ix.1).stateW y.2 *
                Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' / p₀
              law := ENNReal.ofReal (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s') •
                mixLaw ((Hy.model ix.1).aimLaw h ix.2 y)
              later := V s' } := by
  rw [timeData, Multiset.map_bind, Multiset.sum_bind]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun y _ => ?_)
  rw [Multiset.map_map]
  rfl

end SafeAgents
