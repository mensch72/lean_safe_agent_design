import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import SafeAgents.GoalFree.ProspectsUnique
import Trial.GoalFree.WideCells

/-!
# Power without goals for any set of outcomes: definitions, and a list of six axioms

A prospect (`SafeAgents/GoalFree/Prospects.lean`) has finitely many outcomes. In a *wide prospect*
the outcomes may be the points of a region, or any other set with a volume: a measure on the
outcomes. A plan gives the law of the outcome together with its time. A single outcome may then have
the volume 0, and no plan may reach a set of volume 0 with a positive chance.

The metric is `widePower ζ r`: `(1/ζ) log₂ ∫ m^ζ dv`. Here `v` is the volume, and `m` is the density
of the least measure that lies above the discounted laws of the outcome under all plans
(`WideProspect.top`). For finitely many outcomes this is the metric of the published note. The
value may be infinite, so the metric is an extended real.

One describes a wide prospect in finite terms by finitely many separate sets of outcomes
(`WideProspect.seen`). This gives a prospect. If the outcome is in none of the sets, the description
says that nothing came.

The axioms (`WideAxioms`):

* finitely many outcomes give a real number (`WideAxioms.real`), and there the five axioms of
  `SafeAgents/GoalFree/Prospects.lean` hold (`WideAxioms.five`);
* power is what finite descriptions show: the supremum of the powers over all of them
  (`WideAxioms.seen`).

`WideForm.lean` shows that these axioms hold exactly for `widePower ζ r` with `1 ≤ ζ` and `0 ≤ r`.
`WideNoise.lean` shows for all wide prospects that a change of the outcome that nobody steers does
not raise this power. `WideExample.lean` has an example: placing a marker on a line.
-/

namespace SafeAgents

open MeasureTheory Set

open scoped ENNReal

namespace GoalFree

/-! ### Wide prospects -/

/-- **A wide prospect**: what one human can bring about, told without a goal, with any number of
outcomes.

The result is the type of wide prospects. Its laws are in `WideProspect.Ok`. -/
structure WideProspect where
  /-- the outcomes, any number of them -/
  Out : Type
  /-- the sets of outcomes that can be told apart -/
  [meas : MeasurableSpace Out]
  /-- the plans, any number of them, at least one -/
  Opt : Type
  /-- there is a plan -/
  [ne : Nonempty Opt]
  /-- for each plan the law of the outcome together with its time, a measure on the pairs of an
  outcome and a time; its mass is the chance that anything comes of the plan -/
  law : Opt → Measure (Out × ℝ)
  /-- the volume, a measure on the outcomes -/
  vol : Measure Out

attribute [instance] WideProspect.meas WideProspect.ne

/-- **The laws of a wide prospect.**

* `S`: the wide prospect

The result is a proposition, the conjunction of the fields. -/
structure WideProspect.Ok (S : WideProspect) : Prop where
  /-- at most one outcome comes -/
  mass : ∀ a, S.law a univ ≤ 1
  /-- nothing comes before now -/
  later : ∀ a, S.law a (univ ×ˢ Iio 0) = 0
  /-- countably many sets of finite volume cover the outcomes -/
  sigma : SigmaFinite S.vol
  /-- no plan reaches a set of volume 0 with a positive chance -/
  null : ∀ a B, MeasurableSet B → S.vol B = 0 → S.law a (B ×ˢ univ) = 0
  /-- something may come of some plan -/
  some : ∃ a, S.law a ≠ 0

/-- **A prospect, read as a wide prospect**: all sets of outcomes can be told apart, and the volume
of a set is the sum of the volumes of its members.

* `S`: the prospect

The result is a wide prospect with the same outcomes and plans. -/
noncomputable def Prospect.wide (S : Prospect) : WideProspect where
  Out := S.Out
  meas := ⊤
  Opt := S.Opt
  law := fun a => letI : MeasurableSpace S.Out := ⊤; ∑ y, (S.law a y).map (Prod.mk y)
  vol := letI : MeasurableSpace S.Out := ⊤; ∑ y, ENNReal.ofReal (S.vol y) • Measure.dirac y

/-! ### The metric -/

namespace WideProspect

/-- **The discounted law of the outcome under a plan**: a set of outcomes has the mean of `e^(−r D)`
on the event that the outcome is in the set, where `D` is the time.

* `S`: the wide prospect
* `r`: the rate at which later outcomes count less
* `a`: the plan

The result is a measure on the outcomes. -/
noncomputable def disc (S : WideProspect) (r : ℝ) (a : S.Opt) : Measure S.Out :=
  ((S.law a).withDensity fun p => ENNReal.ofReal (Real.exp (-(r * p.2)))).map Prod.fst

/-- **The best discounted chance, as a measure**: the least measure that lies above the discounted
laws of the outcome under all plans. It stands in the place of `Prospect.best`.

* `S`: the wide prospect
* `r`: the rate

The result is a measure on the outcomes. -/
noncomputable def top (S : WideProspect) (r : ℝ) : Measure S.Out := ⨆ a, S.disc r a

end WideProspect

/-- **The count of the note's metric for a wide prospect**: `∫ m^ζ dv`, with `v` the volume and `m`
the density of the best discounted chance (`WideProspect.top`) with respect to `v`.

* `ζ`: the exponent
* `r`: the rate
* `S`: the wide prospect

The result is an extended nonnegative real; it may be `∞`. -/
noncomputable def wideValue (ζ r : ℝ) (S : WideProspect) : ℝ≥0∞ :=
  ∫⁻ y, (S.top r).rnDeriv S.vol y ^ ζ ∂S.vol

/-- **The individual power of the published note for a wide prospect**: `(1/ζ) log₂` of the count.

* `ζ`, `r`: the exponent and the rate
* `S`: the wide prospect

The result is an extended real, in bits. -/
noncomputable def widePower (ζ r : ℝ) (S : WideProspect) : EReal :=
  ((1 / (ζ * Real.log 2) : ℝ) : EReal) * ENNReal.log (wideValue ζ r S)

/-! ### Finite descriptions -/

namespace WideProspect

/-- **What a finite description shows of a wide prospect**: the outcome is the set of the
description in which the true outcome lies; if it is in none of them, nothing comes. The time does
not change.

* `S`: the wide prospect
* `T`: the sets of outcomes, finitely many

The result is a prospect with the same plans; its outcomes are the members of `T` with their
volumes. -/
noncomputable def seen (S : WideProspect) (T : Finset (Set S.Out)) : Prospect where
  Out := T
  Opt := S.Opt
  law := fun a B => ((S.law a).restrict ((B : Set S.Out) ×ˢ univ)).map Prod.snd
  vol := fun B => (S.vol B).toReal

/-- **A finite description of a wide prospect** (`IsCells`) of which at least one set can be
reached.

* `S`: the wide prospect
* `T`: the sets of outcomes, finitely many

The result is a proposition, the conjunction of the fields. -/
structure Cells (S : WideProspect) (T : Finset (Set S.Out)) : Prop extends IsCells S.vol T where
  /-- some plan reaches one of the sets with a positive chance

  * `S`: the wide prospect (implicit)
  * `T`: the sets of outcomes (implicit)
  * `self`: `S.Cells T` -/
  some : ∃ a, ∃ B ∈ T, S.law a (B ×ˢ univ) ≠ 0

end WideProspect

/-! ### The axioms -/

/-- **The axioms on a metric of power for wide prospects.**

* `Y`: the metric; it gives each wide prospect an extended real

The result is a proposition, the conjunction of the fields. -/
structure WideAxioms (Y : WideProspect → EReal) : Prop where
  /-- the power in a prospect with finitely many outcomes is a real number -/
  real : ∀ S : Prospect, S.Ok → Y S.wide ≠ ⊥ ∧ Y S.wide ≠ ⊤
  /-- in prospects with finitely many outcomes the five axioms hold -/
  five : ProspectAxioms fun S => (Y S.wide).toReal
  /-- power is what finite descriptions show: the supremum over all of them -/
  seen : ∀ S : WideProspect, S.Ok →
    Y S = ⨆ (T : Finset (Set S.Out)) (_ : S.Cells T), Y (S.seen T).wide

end GoalFree

end SafeAgents
