import Trial.GoalFree.Regularised

/-!
# Numbers of options: what a choice and a lot do to them (trial, for review)

If a metric `X` is read in bits, `2^X` is a **number of options**: a free choice among `n` sure
outcomes of volume 1 that come at once has `2^X = n`. This file states three axioms on this number.

* `AxiomOptionsAdd`: over a choice between two situations the numbers of options add up.
* `AxiomSeenLotOptions`: after a lot that the human sees, the number of options is the
  **arithmetic** mean of the numbers that the lot may bring.
* `AxiomSeenLotBits` (`Differences.lean`): after such a lot the power in bits is averaged; that is,
  the number of options is the **geometric** mean.

`OptionAxioms` collects the axioms that hold for `ζ · power ζ r` and for `regKlyubin ζ r` alike;
`RegAxioms` is the list for `regKlyubin`.

**Status**: definitions for review: `AxiomOptionsAdd`, `AxiomSeenLotOptions`, `OptionAxioms`,
`RegAxioms`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-- **Over a choice the numbers of options add up**: if the human first chooses between two
situations, `2^X` is the sum of its values for the two.

* `X`: the metric, in bits

The result is a statement. -/
def AxiomOptionsAdd (X : Situation → ℝ) : Prop := ∀ S T : Situation, S.Ok → T.Ok →
  (2 : ℝ) ^ X (S.choice T) = 2 ^ X S + 2 ^ X T

/-- **After a lot that the human sees, the number of options is the arithmetic mean** of the numbers
that the lot may bring.

* `X`: the metric, in bits

The result is a statement. -/
def AxiomSeenLotOptions (X : Situation → ℝ) : Prop := ∀ (C : Type) [Fintype C] (γ : C → ℝ)
  (S : C → Situation), (∀ c, 0 < γ c) → ∑ c, γ c = 1 → (∀ c, (S c).Ok) →
    (2 : ℝ) ^ X (lot γ S) = ∑ c, γ c * 2 ^ X (S c)

/-- **The axioms that both kinds of metrics share**, the one that counts options and the one that
counts bits.

* `X`: the metric, in bits

The five fields are the axioms. -/
structure OptionAxioms (X : Situation → ℝ) : Prop where
  /-- what happens to the outcome later without influence gives no power -/
  unsteered : AxiomUnsteered X
  /-- a further plan does not lower power, and mixtures of plans add nothing -/
  morePlans : AxiomMorePlans X
  /-- what no plan can bring about does not matter -/
  outOfReach : AxiomOutOfReach X
  /-- power over two separate matters, one after the other, adds up -/
  oneAfterOther : AxiomOneAfterOther X
  /-- over a choice the numbers of options add up -/
  optionsAdd : AxiomOptionsAdd X

/-- **The axioms that single out the entropy-regularised version of Klyubin's empowerment**
(`regKlyubin`).

* `X`: the metric, in bits

The five fields are the axioms. -/
structure RegAxioms (X : Situation → ℝ) : Prop where
  /-- what happens to the outcome later without influence gives no power -/
  unsteered : AxiomUnsteered X
  /-- a further plan does not lower power, and mixtures of plans add nothing -/
  morePlans : AxiomMorePlans X
  /-- power over two separate matters, one after the other, adds up -/
  oneAfterOther : AxiomOneAfterOther X
  /-- after a lot that is seen power is the mean, in bits -/
  seenLotBits : AxiomSeenLotBits X
  /-- over a choice the numbers of options add up -/
  optionsAdd : AxiomOptionsAdd X

/-- the list contains the four shared axioms, with the identity as the scale of the lot.

* `hX`: `GoalFree.RegAxioms X`
* `X`: the metric (implicit), with `hX`: the list

The result is the shorter list. -/
theorem RegAxioms.shared {X : Situation → ℝ} (hX : RegAxioms X) : AxiomsShared X where
  unsteered := hX.unsteered
  morePlans := hX.morePlans
  oneAfterOther := hX.oneAfterOther
  seenLot := ⟨id, strictMono_id, hX.seenLotBits⟩

end GoalFree

end SafeAgents
