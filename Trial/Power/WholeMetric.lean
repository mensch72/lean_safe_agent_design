import Trial.Power.WholeCountIff
import Trial.Power.WholeAggHier
import Trial.Power.WholeLowUnit

/-!
# Trial: one list of axioms for the complete weighted metric (plan task 3.12)

Definitions for review (plan rule 37). A **power metric on hierarchies** (`HierMetric`) gives four
values at every situation of every hierarchy of models: the count `V_h` and the power `I_h` of each
player, the power `P` of all players now, and long-term power `L`. The axioms speak of these four
values only, not of a formula.

| Level | Axioms |
|---|---|
| `V` | (V0) to (V6), `CountAxioms`; and `AxiomSameAcross`: it does not matter who else plays |
| `I` | `AxiomSamePower`: equal counts, equal power; `AxiomBits`: halving a chance costs one bit; `AxiomNoPower`: where the play ends the power is 0 |
| `P` | `AxiomsTogether`: a function of the pairs (number of humans, power), with (P1) to (P5) |
| `L` | `AxiomsLong`: a function of the present power and of the law of (wait, later `L`), with (L1) to (L6), or with (L5′) for (L5) |

`AxiomBits` is what gives the logarithm and the factor `1/ζ` in `I_h = (1/ζ) log₂ V_h`: it compares
a sure step to a situation `s′` with a gate that opens with the probability `c` and leads to a
situation `s`. If both count the same, the power at `s′` is that at `s` minus `log₂ (1/c)` bits.

The theorems are in `Trial/Power/WholeMetricIff.lean`.

No axiom is required and no version is chosen.

**Status**: definitions for review.
-/

namespace SafeAgents

open WholeAgg WholeLow

variable {A Ar : Type}

/-- **A power metric on hierarchies** (for review): four values at every situation, for every finite
type `H` of players, every hierarchy of models and every choice of values at its edge.

* `A`: the players' actions
* `Ar`: the robot's actions

The result is the type of such metrics. -/
structure HierMetric (A Ar : Type) where
  /-- `V`: what each player can bring about, a count, from the counts at the edge -/
  V : (H : Type) → [Fintype H] → HierCount ℝ ℝ H A Ar
  /-- `I`: the power of each player now, in bits, from the counts at the edge -/
  I : (H : Type) → [Fintype H] → HierCount ℝ ℝ H A Ar
  /-- `P`: the power of all players now, from the counts at the edge -/
  P : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ ℝ H A Ar ι St → (H → Sit ι St → ℝ) → Sit ι St → ℝ
  /-- `L`: long-term power, from the counts and the long-term powers at the edge -/
  L : (H : Type) → [Fintype H] → (ι : Type) → (St : ι → Type) →
    Hierarchy ℝ ℝ H A Ar ι St → (H → Sit ι St → ℝ) → (Sit ι St → ℝ) → Sit ι St → ℝ

/-- **The hierarchies on which the axioms are read** (for review): the ranks are lawful, the data
are sound, no wait is negative, and the counts at the edge are at least 1.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `ι`, `St`: the nodes and their states
* `Hy`: the hierarchy
* `Vbar`: the counts at the edge

The result is a proposition, the conjunction of the fields. -/
structure MetricClass {H : Type} (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (Vbar : H → Sit ι St → ℝ) : Prop where
  /-- lawful ranks, sound data, and no negative wait of a move at which nobody aims -/
  timed : Hy.Timed
  /-- no wait until a waypoint is negative -/
  aim_nonneg : ∀ i h x y, ∀ d ∈ ((Hy.model i).aimLaw h x y).support, 0 ≤ d
  /-- the counts at the edge are at least 1 -/
  one_le : ∀ h s, 1 ≤ Vbar h s

/-- such a hierarchy is one on which the axioms of the count are read.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `H`, `ι`, `St`, `Hy`, `Vbar`: as in `MetricClass` (implicit)
* `h`: the hierarchy is in the class

The result is `CountClass`. -/
theorem MetricClass.countClass {H ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St}
    {Vbar : H → Sit ι St → ℝ} (h : MetricClass ι St Hy Vbar) : CountClass ι St Hy Vbar where
  lawful := h.timed.lawful
  sound := h.timed.sound
  wait_nonneg := h.aim_nonneg
  one_le := h.one_le

/-- **The class is rich**: it contains the small hierarchies of one model, which show every finite
list of waypoints.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)

The result is `HierClass.Rich`. -/
theorem metricClass_rich {H : Type} :
    HierClass.Rich (MetricClass : HierClass H A Ar) where
  sound h := h.countClass
  small hC _ hF hW := ⟨⟨hC.lawful, hC.sound, hF, hW⟩, hC.wait_nonneg, hC.one_le⟩

section Axioms

variable (M : HierMetric A Ar) (p₀ : ℝ)

/-! ### The count `V` and the power `I` of one player -/

/-- **It does not matter who else plays** (for review): the count of a player at a situation is the
same in two hierarchies with different players if the waypoints are the same. (Within one type of
players this is part of (V1).)

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`: the metric
* `p₀`: the yardstick, the weight of volume 1

The result is a proposition. -/
def AxiomSameAcross : Prop :=
  ∀ (H : Type) [Fintype H] (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
  ∀ (H' : Type) [Fintype H'] (ι' : Type) (St' : ι' → Type) (Hy' : Hierarchy ℝ ℝ H' A Ar ι' St')
    (Vbar' : H' → Sit ι' St' → ℝ), MetricClass ι' St' Hy' Vbar' →
  ∀ h h' s s' m, Hy.Shows p₀ (M.V H ι St Hy Vbar h) h s m →
    Hy'.Shows p₀ (M.V H' ι' St' Hy' Vbar' h') h' s' m →
      M.V H ι St Hy Vbar h s = M.V H' ι' St' Hy' Vbar' h' s'

/-- **Equal counts, equal power** (for review): the power of a player at a situation depends only on
what the player can bring about there, whoever it is.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`: the metric

The result is a proposition. -/
def AxiomSamePower : Prop :=
  ∀ (H : Type) [Fintype H] (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
  ∀ (H' : Type) [Fintype H'] (ι' : Type) (St' : ι' → Type) (Hy' : Hierarchy ℝ ℝ H' A Ar ι' St')
    (Vbar' : H' → Sit ι' St' → ℝ), MetricClass ι' St' Hy' Vbar' →
  ∀ h h' s s', M.V H ι St Hy Vbar h s = M.V H' ι' St' Hy' Vbar' h' s' →
    M.I H ι St Hy Vbar h s = M.I H' ι' St' Hy' Vbar' h' s'

/-- **Halving a chance costs one bit** (for review). At `s₁` the player can go through a gate that
opens at once with the probability `c` and leads to `s`; at `s₂` the same step is sure and leads to
`s′`; the other waypoints `n` are the same. If both count the same, being at `s′` is worth a
`c`-chance of being at `s`; then the power at `s′` is that at `s` minus `log₂ (1/c)`.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`: the metric
* `p₀`: the yardstick, the weight of volume 1

The result is a proposition. It fixes the unit of `I`, the bit, and with it the logarithm. -/
def AxiomBits : Prop :=
  ∀ (H : Type) [Fintype H] (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
  ∀ (h : H) (k : WayDatum) (n : Multiset WayDatum) (c : ℝ) (s s' s₁ s₂ : Sit ι St), 0 < c → c ≤ 1 →
    Hy.Shows p₀ (M.V H ι St Hy Vbar h) h s₁
      ({ k with law := c • Meas.pure 0, later := M.V H ι St Hy Vbar h s } ::ₘ n) →
    Hy.Shows p₀ (M.V H ι St Hy Vbar h) h s₂
      ({ k with law := Meas.pure 0, later := M.V H ι St Hy Vbar h s' } ::ₘ n) →
    M.V H ι St Hy Vbar h s₁ = M.V H ι St Hy Vbar h s₂ →
      M.I H ι St Hy Vbar h s' = M.I H ι St Hy Vbar h s + Real.logb 2 c

/-- **No waypoint, no power** (for review): where the play ends, the power of a player is 0.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`: the metric
* `p₀`: the yardstick, the weight of volume 1

The result is a proposition. It fixes the zero of `I`. -/
def AxiomNoPower : Prop :=
  ∀ (H : Type) [Fintype H] (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
  ∀ h s, Hy.Shows p₀ (M.V H ι St Hy Vbar h) h s 0 → M.I H ι St Hy Vbar h s = 0

/-! ### The power `P` of all players now -/

/-- **The axioms on `P`** (for review): (P0), `P` at a situation is a function `Φ` of the multiset
of the pairs (number of humans `ω_h`, power `I_h`) of the players; and `Φ` meets (P1) to (P5),
`WholeAgg.AggAxioms`.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`: the metric

The result is a proposition. -/
def AxiomsTogether : Prop :=
  ∃ Φ : Multiset (ℝ × ℝ) → ℝ, AggAxioms Φ ∧
    ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
      ∀ s, M.P H ι St Hy Vbar s = Φ (Hy.profileAt (M.I H ι St Hy Vbar) s)

/-! ### Long-term power `L` -/

/-- **The axioms on `L`** (for review): (L0), at the edge `L` is the given value, and elsewhere it
is a function `R` of the present power `P` and of the joint law of the wait and of the later `L`;
and `R` meets the axioms on a rule for one move.

* `A`, `Ar`: the players' actions, the robot's actions (implicit)
* `M`: the metric
* `Low`: the axioms on a rule for one move, (L1) to (L6): `WholeLow.LowAxioms`, or
  `WholeLow.LowAxiomsUnit`, which leaves the unit of `L` free

The result is a proposition. -/
def AxiomsLong (Low : MoveRule ℝ → Prop) : Prop :=
  ∃ R : MoveRule ℝ, Low R ∧
    ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ), MetricClass ι St Hy Vbar →
      ∀ Lbar : Sit ι St → ℝ,
        (∀ s, Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s = Lbar s) ∧
        ∀ s, ¬ Hy.IsEdge s → M.L H ι St Hy Vbar Lbar s =
          R (M.P H ι St Hy Vbar s) (Hy.nextData (M.L H ι St Hy Vbar Lbar) s)

/-! ### The lists -/

/-- **The axioms on power now**: on the count `V`, on the power `I` of one player and on the power
`P` of all players.

* `A`, `Ar`: the actions (implicit)
* `M`: the metric
* `p₀`: the yardstick, the weight of volume 1

The result is a proposition, the conjunction of the fields. -/
structure NowAxioms : Prop where
  /-- (V0) to (V6) -/
  count : ∀ (H : Type) [Fintype H] [Nonempty H], CountAxioms (M.V H) p₀ MetricClass
  /-- the count does not depend on who else plays -/
  across : AxiomSameAcross M p₀
  /-- equal counts, equal power -/
  samePower : AxiomSamePower M
  /-- halving a chance costs one bit -/
  bits : AxiomBits M p₀
  /-- no waypoint, no power -/
  noPower : AxiomNoPower M p₀
  /-- (P0) to (P5) -/
  together : AxiomsTogether M

/-- **The axioms on a power metric on hierarchies**, all levels: `NowAxioms`, and (L0) to (L6) on
long-term power.

* `A`, `Ar`: the actions (implicit)
* `M`: the metric
* `p₀`: the yardstick, the weight of volume 1

The result is a proposition, the conjunction of the fields. -/
structure MetricAxioms : Prop where
  /-- the axioms on `V`, `I` and `P` -/
  now : NowAxioms M p₀
  /-- (L0) to (L6) -/
  long : AxiomsLong M LowAxioms

/-- **The axioms with a free unit of long-term power**: as `MetricAxioms`, with (L5′) for (L5). A
present power that never changes is its own long-term power up to one constant. The metric of the
published note, whose weight of a stay is `(1 − e^(−ω d))/ω`, meets this list.

* `A`, `Ar`: the actions (implicit)
* `M`: the metric
* `p₀`: the yardstick, the weight of volume 1

The result is a proposition, the conjunction of the fields. -/
structure MetricAxiomsUnit : Prop where
  /-- the axioms on `V`, `I` and `P` -/
  now : NowAxioms M p₀
  /-- (L0) to (L4), (L5′) and (L6) -/
  long : AxiomsLong M LowAxiomsUnit

end Axioms

/-! ### The metric of the note, with a free unit of long-term power -/

/-- **Long-term power with the unit `κ`**: `−(1/η) log₂` of the solution of
`V(s) = E[κ (1 − e^(−ω_r D)) 2^(−η P(s)) + e^(−ω_r D) V(s′)]`, with `2^(−η L̄)` at the edge. For
`κ = 1/ω_r` it is the note's `metricL`, for `κ = 1` a constant power is its own long-term power.

* `[Fintype H]`: `H` is finite
* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters
* `κ`: the unit
* `Vbar`: the counts at the edge
* `Lbar`: the long-term powers at the edge
* `s`: the situation

The result is a real. -/
noncomputable def Hierarchy.metricLUnit {H ι : Type} {St : ι → Type} [Fintype H]
    (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar) (κ : ℝ) (Vbar : H → Sit ι St → ℝ)
    (Lbar : Sit ι St → ℝ) (s : Sit ι St) : ℝ :=
  levelL m.η (Hy.lowCount (Hy.metricLow m Vbar) (fun d => κ * (1 - expFactor m.ωr d))
    (expFactor m.ωr) (fun s => lowOf m.η (Lbar s)) s)

/-- **The metric of the note as a power metric on hierarchies.**

* `A`, `Ar`: the actions (implicit)
* `m`: the parameters
* `κ`: the unit of long-term power

The result is the metric with the values `metricV`, `metricI`, `metricP` and `metricLUnit`. -/
noncomputable def noteMetric (m : MetricPar) (κ : ℝ) : HierMetric A Ar where
  V _ _ _ _ Hy Vbar := Hy.metricV m Vbar
  I _ _ _ _ Hy Vbar := Hy.metricI m Vbar
  P _ _ _ _ Hy Vbar := Hy.metricP m Vbar
  L _ _ _ _ Hy Vbar Lbar := Hy.metricLUnit m κ Vbar Lbar

end SafeAgents
