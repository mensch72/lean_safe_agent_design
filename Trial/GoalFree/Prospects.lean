import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Trial.GoalFree.Situations

/-!
# Power without goals: random times, plans that may fail, any number of plans (trial, for review)

In a situation (`Situations.lean`) each outcome comes after one fixed delay, exactly one outcome
comes, and there are finitely many plans. A *prospect* drops all three: a plan gives for each
outcome the law of the time at which it comes, a measure on the times whose mass is the chance that
it comes at all; with the rest of the chance nothing comes of the plan; and there may be any number
of plans. These are the data that the metric of the published note reads: for each waypoint the law
of the wait on the event that the waypoint is reached.

The metric is `prospectPower ζ r`: `(1/ζ) log₂ ∑_y v_y^(1−ζ) (sup_a E_a[e^(−r D); y])^ζ`. The mean
of `e^(−r D)`, taken where `y` comes, stands in the place of `e^(−r d_y) P(y | a)`.

The five axioms of `Situations.lean`, asked of prospects:

* `Prospect.AxiomUnsteered`: a change of the outcome that nobody steers does not raise power.
* `Prospect.AxiomMorePlans`: further plans do not lower power; a mixture of plans, or a plan under
  which each outcome comes later or less surely, adds nothing.
* `Prospect.AxiomOneAfterOther`: of two unrelated prospects, one after the other, the powers add up.
* `Prospect.AxiomSeenLot`: after a lot that is seen, power is the mean, on one scale, of the powers.
* `Prospect.AxiomLotForChoice`: a fair lot instead of the choice between two prospects costs one
  bit.

None of them says how a random time is to be counted. That it is by the mean of `e^(−r D)` is a
theorem (`ProspectsUnique.lean`). `ProspectShared` has the first four; `ProspectsBits.lean` shows
that the regularised version of Klyubin's empowerment has no counterpart on prospects.

**Status**: definitions for review; no `sorry`.
-/

namespace SafeAgents

open Pool MeasureTheory Set

open scoped ENNReal

namespace GoalFree

/-! ### Prospects -/

/-- **A prospect**: what one human can bring about, told without a goal, where it may be open when
an outcome comes and whether anything comes of a plan.

The result is the type of prospects. Its laws are in `Prospect.Ok`. -/
structure Prospect where
  /-- the outcomes, finitely many -/
  Out : Type
  /-- the outcomes are finitely many -/
  [fin : Fintype Out]
  /-- the plans, any number of them, at least one -/
  Opt : Type
  /-- there is a plan -/
  [ne : Nonempty Opt]
  /-- for each plan and each outcome the law of the time at which the outcome comes; its mass is the
  chance that the outcome comes at all -/
  law : Opt → Out → Measure ℝ
  /-- the volume of each outcome -/
  vol : Out → ℝ

attribute [instance] Prospect.fin Prospect.ne

/-- **The laws of a prospect.**

* `S`: the prospect

The result is a proposition, the conjunction of the fields. -/
structure Prospect.Ok (S : Prospect) : Prop where
  /-- at most one outcome comes: the chances of all outcomes add up to at most 1 -/
  mass : ∀ a, ∑ y, S.law a y univ ≤ 1
  /-- nothing comes before now -/
  later : ∀ a y, S.law a y (Iio 0) = 0
  /-- volumes are positive -/
  vol : ∀ y, 0 < S.vol y
  /-- something may come of some plan -/
  some : ∃ a y, S.law a y ≠ 0

/-- **A situation, read as a prospect**: each outcome comes at its delay, and always one comes.

* `S`: the situation

The result is a prospect with the same outcomes, plans and volumes. -/
noncomputable def Situation.toProspect (S : Situation) : Prospect where
  Out := S.Out
  Opt := S.menu.Opt
  law := fun a y => ENNReal.ofReal (S.menu.law a y) • Measure.dirac (S.delay y)
  vol := S.vol

namespace Prospect

/-- **A change of the outcome that nobody steers**: after the outcome `y` the new outcome is `z`
with the chance `κ y z`, and it comes at the same time. The volumes go through this channel with the
chances.

* `[Fintype Ω]`: the new outcomes are finitely many
* `S`: the prospect
* `Ω`: the new outcomes, finitely many (implicit)
* `κ`: the chance of each new outcome after each old one

The result is a prospect with the same plans. -/
noncomputable def noise (S : Prospect) {Ω : Type} [Fintype Ω] (κ : S.Out → Ω → ℝ) : Prospect where
  Out := Ω
  Opt := S.Opt
  law := fun a z => ∑ y, ENNReal.ofReal (κ y z) • S.law a y
  vol := through κ S.vol

/-- **Two unrelated prospects, one after the other.** The second one begins when the outcome of the
first has come, and the plan for it may depend on this outcome. If nothing comes of one of them,
then nothing comes of the whole.

* `S`: the first prospect
* `T`: the second one

The result is a prospect: its outcomes are pairs, whose volumes multiply; the time is the sum of two
independent times (`∗` is the convolution); a plan is one for `S` together with one for `T` after
each outcome of `S`. -/
noncomputable def andThen (S T : Prospect) : Prospect where
  Out := S.Out × T.Out
  Opt := S.Opt × (S.Out → T.Opt)
  law := fun a z => S.law a.1 z.1 ∗ T.law (a.2 z.1) z.2
  vol := fun z => S.vol z.1 * T.vol z.2

/-- **A lot decides which of several prospects arises, and the human sees its result** before the
plan is made. The result of the lot is a part of the outcome; the results share the volumes in
proportion to their chances.

* `[Fintype C]`: the results of the lot are finitely many
* `C`: the results of the lot, finitely many (implicit)
* `γ`: the chance of each result
* `S`: the prospect after each result

The result is a prospect; a plan is one for each result. -/
noncomputable def lot {C : Type} [Fintype C] (γ : C → ℝ) (S : C → Prospect) : Prospect where
  Out := Σ c, (S c).Out
  Opt := ∀ c, (S c).Opt
  law := fun f z => ENNReal.ofReal (γ z.1) • (S z.1).law (f z.1) z.2
  vol := fun z => γ z.1 * (S z.1).vol z.2

/-- **The choice between two separate prospects**: the human picks one of them, and a plan in it.

* `S`, `T`: the two prospects

The result is a prospect; its outcomes are those of the first and those of the second. -/
noncomputable def choice (S T : Prospect) : Prospect where
  Out := S.Out ⊕ T.Out
  Opt := S.Opt ⊕ T.Opt
  law := Sum.elim (fun a => Sum.elim (S.law a) fun _ => 0) fun b => Sum.elim (fun _ => 0) (T.law b)
  vol := Sum.elim S.vol T.vol

/-- **A fair lot in the place of this choice**: it decides which of the two prospects arises, and
the human sees the result before the plan is made. The outcomes and their volumes are those of the
choice.

* `S`, `T`: the two prospects

The result is a prospect; a plan is one for each of the two. -/
noncomputable def coin (S T : Prospect) : Prospect where
  Out := S.Out ⊕ T.Out
  Opt := S.Opt × T.Opt
  law := fun a => Sum.elim (fun y => ENNReal.ofReal (1 / 2) • S.law a.1 y)
    fun z => ENNReal.ofReal (1 / 2) • T.law a.2 z
  vol := Sum.elim S.vol T.vol

end Prospect

/-! ### The metric -/

/-- **The mean of `e^(−r D)`** for a law of the time `D`; where the law has less than the mass 1,
the rest counts 0.

* `r`: the rate at which later outcomes count less
* `μ`: the law of the time, a measure on the times

The result is an extended nonnegative real. -/
noncomputable def meanDisc (r : ℝ) (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ d, ENNReal.ofReal (Real.exp (-(r * d))) ∂μ

/-- **The best discounted chance of an outcome**: the supremum over all plans of the mean of
`e^(−r D)` where the outcome comes.

* `S`: the prospect
* `r`: the rate
* `y`: the outcome

The result is a real; it is in `[0, 1]` if `S.Ok` and `0 ≤ r`. -/
noncomputable def Prospect.best (S : Prospect) (r : ℝ) (y : S.Out) : ℝ :=
  (⨆ a, meanDisc r (S.law a y)).toReal

/-- **The count of the note's metric for a prospect**: `∑_y v_y^(1−ζ) b_y^ζ`, with `b_y` the best
discounted chance of the outcome `y` (`Prospect.best`).

* `ζ`: the exponent
* `r`: the rate
* `S`: the prospect

The result is a real. -/
noncomputable def prospectValue (ζ r : ℝ) (S : Prospect) : ℝ :=
  ∑ y, S.vol y ^ (1 - ζ) * S.best r y ^ ζ

/-- **The individual power of the published note for a prospect**: `(1/ζ) log₂` of the count.

* `ζ`, `r`: the exponent and the rate
* `S`: the prospect

The result is a real, in bits. -/
noncomputable def prospectPower (ζ r : ℝ) (S : Prospect) : ℝ :=
  1 / ζ * Real.logb 2 (prospectValue ζ r S)

/-! ### The axioms -/

namespace Prospect

/-- **A change of the outcome that nobody steers does not raise power.** (Noise and a coarser
description are such changes.)

* `X`: the metric

The axiom quantifies over the prospect `S`, the new outcomes `Ω` and the channel `κ`; each new
outcome can occur after some old one. The result is a proposition. -/
def AxiomUnsteered (X : Prospect → ℝ) : Prop := ∀ (S : Prospect) (Ω : Type) [Fintype Ω]
  (κ : S.Out → Ω → ℝ), S.Ok → IsChannel κ → (∀ z, ∃ y, κ y z ≠ 0) → X (S.noise κ) ≤ X S

/-- **Further plans do not lower power, and what is no sooner and no surer adds nothing.** Suppose
that to each plan `a` of the first prospect there is a way to draw a plan of the second one such
that each outcome has come by each time with at least the chance that it has under `a`. Then the
first prospect has at most the power of the second. (A menu with more plans, a mixture of plans, a
delay and a chance of failure are special cases.)

* `X`: the metric

The axiom quantifies over the outcomes `Ω` with their volumes `v`, over the two sets of plans `A`
and `B` and their laws `P` and `Q`. The result is a proposition. -/
def AxiomMorePlans (X : Prospect → ℝ) : Prop := ∀ (Ω : Type) [Fintype Ω] (v : Ω → ℝ)
  (A B : Type) [Nonempty A] [Nonempty B] (P : A → Ω → Measure ℝ) (Q : B → Ω → Measure ℝ),
    (⟨Ω, A, P, v⟩ : Prospect).Ok → (⟨Ω, B, Q, v⟩ : Prospect).Ok →
      (∀ a, ∃ q : PMF B, ∀ y t, P a y (Iic t) ≤ ∑' b, q b * Q b y (Iic t)) →
        X ⟨Ω, A, P, v⟩ ≤ X ⟨Ω, B, Q, v⟩

/-- **Of two unrelated prospects, one after the other, the powers add up.**

* `X`: the metric

The axiom quantifies over the two prospects. The result is a proposition. -/
def AxiomOneAfterOther (X : Prospect → ℝ) : Prop :=
  ∀ S T : Prospect, S.Ok → T.Ok → X (S.andThen T) = X S + X T

/-- **After a lot that the human sees, power is the mean of the powers that the lot may bring**, on
one strictly increasing scale, the same for all prospects and lots.

* `X`: the metric

The axiom asks for the scale `φ`, and quantifies over the results `C` of the lot, their chances `γ`
and the prospect `S` after each result. The result is a proposition. -/
def AxiomSeenLot (X : Prospect → ℝ) : Prop := ∃ φ : ℝ → ℝ, StrictMono φ ∧
  ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Prospect), (∀ c, 0 < γ c) → ∑ c, γ c = 1 →
    (∀ c, (S c).Ok) → φ (X (lot γ S)) = ∑ c, γ c * φ (X (S c))

/-- **A fair lot in the place of the choice between two separate prospects costs exactly one bit**,
whatever the two prospects are.

* `X`: the metric

The axiom quantifies over the two prospects. The result is a proposition. -/
def AxiomLotForChoice (X : Prospect → ℝ) : Prop :=
  ∀ S T : Prospect, S.Ok → T.Ok → X (S.coin T) = X (S.choice T) - 1

end Prospect

/-- **The first four axioms, asked of prospects.** On situations the note's metric and the
regularised version of Klyubin's empowerment share them (`AxiomsShared`).

* `X`: the metric

The result is a proposition, the conjunction of the fields. -/
structure ProspectShared (X : Prospect → ℝ) : Prop where
  /-- what nobody steers does not raise power -/
  unsteered : Prospect.AxiomUnsteered X
  /-- further plans do not lower power, and what is no sooner and no surer adds nothing -/
  morePlans : Prospect.AxiomMorePlans X
  /-- the powers of two unrelated prospects, one after the other, add up -/
  oneAfterOther : Prospect.AxiomOneAfterOther X
  /-- after a seen lot power is a mean of the powers, on one scale -/
  seenLot : Prospect.AxiomSeenLot X

/-- **The five axioms, asked of prospects.**

* `self`: `GoalFree.ProspectAxioms X`
* `X`: the metric

The result is a proposition, the conjunction of the fields. -/
structure ProspectAxioms (X : Prospect → ℝ) : Prop extends ProspectShared X where
  /-- a fair lot instead of a choice costs one bit -/
  lotForChoice : Prospect.AxiomLotForChoice X

end GoalFree

end SafeAgents
