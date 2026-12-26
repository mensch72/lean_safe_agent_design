import Trial.Power.WholeLowRule
import Trial.Basics

/-!
# Trial: the axioms on aggregate power, on profiles

Definitions for review (plan rule 37). The note adds up the powers of the players at one situation:
`P = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h)`, where the player `h` stands for `ω_h` humans and has the power
`I_h = (1/ζ) log₂ V_h` with the count `V_h ≥ 1` (`Hierarchy.metricP`). This file states axioms on an
abstract aggregate power, as a function of the *profile*, the multiset of the pairs
`(ω_h, I_h)`. That it depends on nothing else is the axiom (P0), *local*; on hierarchies it is
`WholeAgg.HasProfile` of `WholeAggHier.lean`.

The axioms, for a function `Φ` on profiles:

* (P1) *split*, `AxiomSplit`: a player can be split into two with the same power.
* (P2) *separable*, `AxiomSeparable`: adding one and the same player to two groups does not change
  the comparison of the groups. The groups may differ in size.
* (P3) *ratio*, `AxiomRatio`: raising all powers by the same amount raises the aggregate by it. In
  terms of the counts: a common factor `k` on all `V_h^(1/ζ)` adds `log₂ k`.
* (P4) *no compensation*, `AxiomNoComp`: for some group and some further player, no power of that
  player makes up for the rest.
* (P5) *unit*, `AxiomUnit`: one player of weight 1 has its own power as the aggregate.

They are read on profiles with positive weights and powers of at least 0, since a count is at
least 1. Two clauses that one may expect are **not asked**, because they follow: that the aggregate
increases strictly with each power, and that it is continuous.

**The logarithm is a unit here.** (P3) speaks of the powers `I_h`, so the logarithm in
`I = (1/ζ) log₂ V` is an input: the axioms say that a common factor on all capabilities, the empty
goal included, is a shift. What gives the logarithm for goals that are sets of states is another
axiom, on parallel parts of a situation, and is not part of this list.

`aggOf ξ` is the note's aggregate. The theorem that these axioms characterise it is
`aggAxioms_iff` of `WholeAggForm.lean`.

**Status**: definitions, for review; no theorem in this file.
-/

namespace SafeAgents

namespace WholeAgg

open WholeLow (lowOf)

/-- **A profile**: a multiset of pairs (weight, power), one for each player, that is not empty, with
positive weights and powers of at least 0.

* `m`: the multiset

The result is a proposition, the conjunction of the fields. -/
structure IsProfile (m : Multiset (ℝ × ℝ)) : Prop where
  /-- there is a player -/
  ne_zero : m ≠ 0
  /-- every player stands for a positive number of humans -/
  weight_pos : ∀ q ∈ m, 0 < q.1
  /-- no power is negative: every count is at least 1 -/
  power_nonneg : ∀ q ∈ m, 0 ≤ q.2

/-- **All powers raised by the same amount**, the weights unchanged.

* `c`: the amount
* `m`: the multiset of the pairs (weight, power)

The result is a multiset of pairs (weight, power). -/
def raise (c : ℝ) (m : Multiset (ℝ × ℝ)) : Multiset (ℝ × ℝ) := m.map fun q => (q.1, q.2 + c)

/-- **(P1), split**: a player of weight `ω + ω′` counts as two players of weights `ω` and `ω′` with
the same power.

* `Φ`: the aggregate as a function of the profile

The result is a proposition. -/
def AxiomSplit (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (ω ω' x : ℝ) (m : Multiset (ℝ × ℝ)), IsProfile ((ω, x) ::ₘ (ω', x) ::ₘ m) →
    Φ ((ω + ω', x) ::ₘ m) = Φ ((ω, x) ::ₘ (ω', x) ::ₘ m)

/-- **(P2), separable**: one and the same further player does not change the comparison of two
groups, whatever their sizes.

* `Φ`: the aggregate as a function of the profile

The result is a proposition. -/
def AxiomSeparable (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (q : ℝ × ℝ) (m m' : Multiset (ℝ × ℝ)), 0 < q.1 → 0 ≤ q.2 → IsProfile m → IsProfile m' →
    (Φ (q ::ₘ m) ≤ Φ (q ::ₘ m') ↔ Φ m ≤ Φ m')

/-- **(P3), ratio**: raising all powers by the same amount raises the aggregate by it.

* `Φ`: the aggregate as a function of the profile

The result is a proposition. -/
def AxiomRatio (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (c : ℝ) (m : Multiset (ℝ × ℝ)), 0 ≤ c → IsProfile m → Φ (raise c m) = Φ m + c

/-- **(P4), no compensation**: for some group `m` and some weight `ω`, the aggregate stays bounded
when the power of one further player of weight `ω` grows alone. (With the other axioms this
then holds for all groups and weights.)

* `Φ`: the aggregate as a function of the profile

The result is a proposition. -/
def AxiomNoComp (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∃ (ω B : ℝ) (m : Multiset (ℝ × ℝ)), 0 < ω ∧ IsProfile m ∧ ∀ x : ℝ, 0 ≤ x → Φ ((ω, x) ::ₘ m) ≤ B

/-- **(P5), unit**: one player of weight 1 has its own power as the aggregate. (With (P3) it is
enough to ask this at the power 0.)

* `Φ`: the aggregate as a function of the profile

The result is a proposition. -/
def AxiomUnit (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop := ∀ x : ℝ, 0 ≤ x → Φ {(1, x)} = x

/-- **The axioms on aggregate power**, for a function on profiles: (P1) to (P5).

* `Φ`: the aggregate as a function of the profile

The result is a proposition, the conjunction of the fields. -/
structure AggAxioms (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop where
  /-- (P1) a player can be split into two with the same power -/
  split : AxiomSplit Φ
  /-- (P2) one and the same further player does not change a comparison of groups -/
  separable : AxiomSeparable Φ
  /-- (P3) raising all powers by the same amount raises the aggregate by it -/
  ratio : AxiomRatio Φ
  /-- (P4) no power of one player makes up for the rest -/
  noComp : AxiomNoComp Φ
  /-- (P5) one player of weight 1 has its own power as the aggregate -/
  unit : AxiomUnit Φ

/-- **The powerlessness of a group**: `∑_h ω_h 2^(−ξ I_h)`.

* `ξ`: the exponent
* `m`: the pairs (weight, power)

The result is a real; positive on profiles. -/
noncomputable def aggLow (ξ : ℝ) (m : Multiset (ℝ × ℝ)) : ℝ :=
  (m.map fun q => q.1 * lowOf ξ q.2).sum

/-- **The note's aggregate power on profiles**: `−(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h)`.

* `ξ`: the exponent
* `m`: the pairs (weight, power)

The result is a value of level P. -/
noncomputable def aggOf (ξ : ℝ) (m : Multiset (ℝ × ℝ)) : ℝ := levelL ξ (aggLow ξ m)

/-- **The power of all, from a metric for one human**: `−(1/ξ) log₂ ∑ ω 2^(−ξ X(s))`.

* `σ`: what a human can have: a menu, a situation, a whole life (implicit)
* `ξ`: the exponent of adding up over humans
* `X`: the metric for one human
* `m`: the group: how many humans each player stands for, and what each of them has

The result is a real number, in bits. -/
noncomputable def groupPower {σ : Type*} (ξ : ℝ) (X : σ → ℝ) (m : Multiset (ℝ × σ)) : ℝ :=
  aggOf ξ (m.map fun q => (q.1, X q.2))

end WholeAgg

end SafeAgents
