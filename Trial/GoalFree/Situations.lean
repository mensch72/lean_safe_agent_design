import Trial.AxiomPool.ChannelsNumbers
import Trial.GoalFree.Information

/-!
# Power without goals: situations, and five axioms on them (trial, for review)

A *situation* is what one human can bring about, told without a goal: finitely many outcomes, each
with a volume (how large a part of the possible things it stands for) and a delay (when it comes),
and a menu of plans, each with a probability law on the outcomes. A model with several rounds gives
one: the plans are the policies together with a rule where to stop, the outcomes the courses of
play up to the stop (`Rounds.lean`).

A metric of power gives a number to each situation. Two of them:

* `power ζ r` is the metric of the published note: `(1/ζ) log₂ ∑_y v_y^(1−ζ) (e^(−r d_y) m_y)^ζ`,
  with `m_y` the greatest chance of the outcome `y` over all plans.
* `klyubin` is the channel capacity of the menu, in bits (Klyubin's empowerment); it reads neither
  volumes nor delays.

Five axioms; none names a goal:

| Axiom | In words |
|---|---|
| `AxiomUnsteered` | A change of the outcome that nobody steers does not raise power. |
| `AxiomMorePlans` | A further plan does not lower power, and mixtures of plans add nothing. |
| `AxiomOneAfterOther` | Of two unrelated situations, one after the other, the powers add up. |
| `AxiomSeenLot` | After a lot that is seen, power is the mean, on one scale, of the powers. |
| `AxiomLotForChoice` | A fair lot instead of the choice between two situations costs one bit. |

`AxiomsShared` is the list of the first four, `GoalFreeAxioms` of all five. The one bit of the last
axiom is the unit: `AxiomLotLoss` asks only that this loss is the same for all pairs of situations,
and greater than 0.

| Result | File |
|---|---|
| `power ζ r` meets all five for `ζ ≥ 1` and `r ≥ 0`. | `Own.lean` |
| Nothing else does. | `Unique.lean` |
| On plays over several rounds this is the metric of the note. | `Rounds.lean` |
| `klyubin` meets the first four; no increasing function of it the fifth. | `Capacity.lean` |
| None of the five can be left out. | `Needed.lean`, `NeededPlans.lean` |
| Axioms that hold for one of the two metrics only. | `Differences.lean` |

Three more axioms are stated here that follow from the list; both metrics meet them:
`AxiomSureWorld` (one sure outcome of volume 1 gives the power 0), `AxiomOneBitTold` (to be told
which of two cases occurred adds at most one bit) and `AxiomOutOfReach` (what no plan can bring
about does not matter).

**Status**: definitions for review; no `sorry`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### Situations -/

/-- **A situation**: what one human can bring about, told without a goal.

The result is the type of situations. Its laws are in `Situation.Ok`. -/
structure Situation where
  /-- the outcomes, finitely many -/
  Out : Type
  [fin : Fintype Out]
  /-- the plans, finitely many and at least one, each with a law on the outcomes -/
  menu : Menu Out
  /-- the volume of each outcome -/
  vol : Out → ℝ
  /-- the delay of each outcome: how long after now it comes -/
  delay : Out → ℝ

attribute [instance] Situation.fin

/-- **The laws of a situation**: each plan has a probability law, volumes are positive, and nothing
comes before now.

* `S`: the situation

The result is a proposition, the conjunction of the fields. -/
structure Situation.Ok (S : Situation) : Prop where
  /-- each plan has a probability law -/
  menu : S.menu.Ok
  /-- volumes are positive -/
  vol : ∀ y, 0 < S.vol y
  /-- delays are not negative -/
  delay : ∀ y, 0 ≤ S.delay y

/-- **One sure outcome.**

* `a`: its volume
* `δ`: its delay

The result is a situation with one plan and one outcome. -/
noncomputable def sure (a δ : ℝ) : Situation where
  Out := Unit
  menu := Menu.single fun _ => 1
  vol := fun _ => a
  delay := fun _ => δ

/-- **A change of the outcome that nobody steers**: after the outcome `y` the new outcome is `z`
with the chance `κ y z`. The volumes go through this channel with the chances.

* `[Fintype Ω]`: `Ω` is finite
* `S`: the situation
* `Ω`: the new outcomes, finitely many (implicit)
* `κ`: the chance of each new outcome after each old one
* `d`: the delays of the new outcomes

The result is a situation with the same plans. -/
noncomputable def Situation.noise (S : Situation) {Ω : Type} [Fintype Ω] (κ : S.Out → Ω → ℝ)
    (d : Ω → ℝ) : Situation where
  Out := Ω
  menu := S.menu.garble κ
  vol := through κ S.vol
  delay := d

/-- **The same situation, with further outcomes on the list that no plan can bring about.**

* `[Fintype Ω]`: `Ω` is finite
* `S`: the situation
* `Ω`: the further outcomes, finitely many (implicit)
* `v`, `d`: their volumes and delays

The result is a situation with the same plans. -/
def Situation.idle (S : Situation) {Ω : Type} [Fintype Ω] (v d : Ω → ℝ) : Situation where
  Out := S.Out ⊕ Ω
  menu := ⟨S.menu.Opt, fun i => Sum.elim (S.menu.law i) fun _ => 0⟩
  vol := Sum.elim S.vol v
  delay := Sum.elim S.delay d

open Classical in
/-- **Two unrelated situations, one after the other.** The second one comes whatever has happened in
the first, and the plan for it may depend on the outcome of the first.

* `S`: the first situation
* `T`: the second one

The result is a situation: its outcomes are pairs, whose volumes multiply and whose delays add up;
a plan is one for `S` together with one for `T` after each outcome of `S`. -/
noncomputable def Situation.andThen (S T : Situation) : Situation where
  Out := S.Out × T.Out
  menu := ⟨S.menu.Opt × (S.Out → T.menu.Opt),
    fun i z => S.menu.law i.1 z.1 * T.menu.law (i.2 z.1) z.2⟩
  vol := fun z => S.vol z.1 * T.vol z.2
  delay := fun z => S.delay z.1 + T.delay z.2

open Classical in
/-- **A lot decides which of several situations arises, and the human sees its result** before the
plan is made. The result of the lot is a part of the outcome; the results share the volumes in
proportion to their chances.

* `[Fintype C]`: `C` is finite
* `C`: the results of the lot, finitely many (implicit)
* `γ`: the chance of each result
* `S`: the situation after each result

The result is a situation; a plan is one for each result. -/
noncomputable def lot {C : Type} [Fintype C] (γ : C → ℝ) (S : C → Situation) : Situation where
  Out := Σ c, (S c).Out
  menu := ⟨∀ c, (S c).menu.Opt, fun f z => γ z.1 * (S z.1).menu.law (f z.1) z.2⟩
  vol := fun z => γ z.1 * (S z.1).vol z.2
  delay := fun z => (S z.1).delay z.2

/-- **The choice between two separate situations**: the human picks one of them, and a plan in it.

* `S`, `T`: the two situations

The result is a situation; its outcomes are those of the first and those of the second. -/
noncomputable def Situation.choice (S T : Situation) : Situation where
  Out := S.Out ⊕ T.Out
  menu := S.menu.apart T.menu
  vol := Sum.elim S.vol T.vol
  delay := Sum.elim S.delay T.delay

/-- **A fair lot in the place of this choice**: it decides which of the two situations arises, and
the human sees the result before the plan is made. The outcomes, their volumes and their delays are
those of the choice.

* `S`, `T`: the two situations

The result is a situation; a plan is one for each of the two. -/
noncomputable def Situation.coin (S T : Situation) : Situation where
  Out := S.Out ⊕ T.Out
  menu := ⟨S.menu.Opt × T.menu.Opt,
    fun i => Sum.elim (fun y => S.menu.law i.1 y / 2) fun z => T.menu.law i.2 z / 2⟩
  vol := Sum.elim S.vol T.vol
  delay := Sum.elim S.delay T.delay

/-- **To forget which of two cases occurred.**

* `Ω`: the outcomes without this knowledge (implicit)
* `M`: a menu on the outcomes together with the case

The result is the menu on `Ω` with the same plans. -/
noncomputable def forget {Ω : Type} (M : Menu (Ω × Bool)) : Menu Ω :=
  ⟨M.Opt, fun i y => ∑ b, M.law i (y, b)⟩

/-! ### The two metrics -/

/-- **The count of the note's metric**: `∑_y v_y^(1−ζ) (e^(−r d_y) m_y)^ζ`, with `m_y` the greatest
chance of the outcome `y` over all plans.

* `ζ`: the exponent
* `r`: the rate at which later outcomes count less
* `S`: the situation

The result is a real. -/
noncomputable def value (ζ r : ℝ) (S : Situation) : ℝ :=
  ∑ y, S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * S.menu.reach y) ^ ζ

/-- **The individual power of the published note**, for a situation: `(1/ζ) log₂` of the count.

* `ζ`, `r`: the exponent and the rate, as in `value`
* `S`: the situation

The result is a real, in bits. -/
noncomputable def power (ζ r : ℝ) (S : Situation) : ℝ := 1 / ζ * Real.logb 2 (value ζ r S)

/-- **Klyubin's empowerment of a situation**: the capacity of the channel from the plans to the
outcomes. It reads neither the volumes nor the delays.

* `S`: the situation

The result is a real, in bits. -/
noncomputable def klyubin (S : Situation) : ℝ := klyubinEmpowerment S.menu

/-! ### The axioms -/

/-- **A change of the outcome that nobody steers does not raise power**, if nothing comes earlier
after it. (Noise, a coarser description, a loss are such changes.)

* `X`: the metric

The axiom quantifies over the situation `S`, the new outcomes `Ω`, the channel `κ` and the new
delays `d`; each new outcome can occur after some old one. The result is a proposition. -/
def AxiomUnsteered (X : Situation → ℝ) : Prop := ∀ (S : Situation) (Ω : Type) [Fintype Ω]
  (κ : S.Out → Ω → ℝ) (d : Ω → ℝ), S.Ok → IsChannel κ → (∀ z, ∃ y, κ y z ≠ 0) →
    (∀ y z, κ y z ≠ 0 → S.delay y ≤ d z) → X (S.noise κ d) ≤ X S

/-- **A further plan does not lower power, and mixtures of plans add nothing**: if each plan of the
first menu is a mixture of plans of the second, the first gives at most the power of the second.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, their volumes `v` and delays `d`, and the two menus `M`
and `L`. The result is a proposition. -/
def AxiomMorePlans (X : Situation → ℝ) : Prop := ∀ (Ω : Type) [Fintype Ω] (v d : Ω → ℝ)
  (M L : Menu Ω), (∀ y, 0 < v y) → (∀ y, 0 ≤ d y) → M.Ok → L.Ok → M.Within L →
    X ⟨Ω, M, v, d⟩ ≤ X ⟨Ω, L, v, d⟩

/-- **What no plan can bring about does not matter.** (Not on the list: it follows from
`GoalFreeAxioms`.)

* `X`: the metric

The axiom quantifies over the situation `S` and the further outcomes `Ω` with their volumes `v` and
delays `d`. The result is a proposition. -/
def AxiomOutOfReach (X : Situation → ℝ) : Prop := ∀ (S : Situation) (Ω : Type) [Fintype Ω]
  (v d : Ω → ℝ), S.Ok → (∀ y, 0 < v y) → (∀ y, 0 ≤ d y) → X (S.idle v d) = X S

/-- **Of two unrelated situations, one after the other, the powers add up.**

* `X`: the metric

The axiom quantifies over the two situations. The result is a proposition. -/
def AxiomOneAfterOther (X : Situation → ℝ) : Prop :=
  ∀ S T : Situation, S.Ok → T.Ok → X (S.andThen T) = X S + X T

/-- **After a lot that the human sees, power is the mean of the powers that the lot may bring**, on
one strictly increasing scale, the same for all situations and lots.

* `X`: the metric

The axiom asks for the scale `φ`, and quantifies over the results `C` of the lot, their chances `γ`
and the situation `S` after each result. The result is a proposition. -/
def AxiomSeenLot (X : Situation → ℝ) : Prop := ∃ φ : ℝ → ℝ, StrictMono φ ∧
  ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) → ∑ c, γ c = 1 →
    (∀ c, (S c).Ok) → φ (X (lot γ S)) = ∑ c, γ c * φ (X (S c))

/-- **To be told in addition which of two cases occurred adds at most `b`.** The two cases halve the
volume of each outcome.

* `b`: the bound, a real
* `X`: the metric

The axiom quantifies over the outcomes `Ω`, their volumes `v` and delays `d`, and the menu `M` on
the outcomes together with the case. The result is a proposition. -/
def AxiomToldAtMost (b : ℝ) (X : Situation → ℝ) : Prop := ∀ (Ω : Type) [Fintype Ω] (v d : Ω → ℝ)
  (M : Menu (Ω × Bool)), (∀ y, 0 < v y) → (∀ y, 0 ≤ d y) → M.Ok →
    X ⟨Ω × Bool, M, fun z => v z.1 / 2, fun z => d z.1⟩ ≤ X ⟨Ω, forget M, v, d⟩ + b

/-- **To be told in addition which of two cases occurred adds at most one bit.** (Not on the list:
it follows from `GoalFreeAxioms`; with some fixed bound it follows from `AxiomsShared`.)

* `X`: the metric

The result is a proposition. -/
def AxiomOneBitTold (X : Situation → ℝ) : Prop := AxiomToldAtMost 1 X

/-- **One sure outcome of volume 1 that comes at once gives the power 0.** (Not on the list: it
follows from `AxiomsShared`.)

* `X`: the metric

The result is a proposition. -/
def AxiomSureWorld (X : Situation → ℝ) : Prop := X (sure 1 0) = 0

/-- **A fair lot in the place of the choice between two separate situations costs exactly one bit**,
whatever the two situations are.

* `X`: the metric

The axiom quantifies over the two situations. The result is a proposition. -/
def AxiomLotForChoice (X : Situation → ℝ) : Prop :=
  ∀ S T : Situation, S.Ok → T.Ok → X (S.coin T) = X (S.choice T) - 1

/-- **A fair lot in the place of the choice between two separate situations always costs the same**,
whatever the two situations are, and it does cost something. (This leaves the unit open: with one
bit for the loss it is `AxiomLotForChoice`.)

* `X`: the metric

The axiom asks for the loss `c`, and quantifies over the two situations. The result is a
proposition. -/
def AxiomLotLoss (X : Situation → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧
  ∀ S T : Situation, S.Ok → T.Ok → X (S.coin T) = X (S.choice T) - c

/-- **Volumes and delays do not matter**: power depends on the menu of plans only. (Not on the list.
Klyubin's empowerment meets it by its definition.)

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, the menu `M` on them, and two choices `v`, `d` and `v'`,
`d'` of volumes and delays. The result is a proposition. -/
def AxiomMenuOnly (X : Situation → ℝ) : Prop := ∀ (Ω : Type) [Fintype Ω] (M : Menu Ω)
  (v d v' d' : Ω → ℝ), M.Ok → (∀ y, 0 < v y) → (∀ y, 0 ≤ d y) → (∀ y, 0 < v' y) →
    (∀ y, 0 ≤ d' y) → X ⟨Ω, M, v, d⟩ = X ⟨Ω, M, v', d'⟩

/-- **The four axioms of the list that both metrics meet.**

* `X`: the metric

The result is a proposition, the conjunction of the fields. -/
structure AxiomsShared (X : Situation → ℝ) : Prop where
  /-- a change of the outcome that nobody steers does not raise power -/
  unsteered : AxiomUnsteered X
  /-- a further plan does not lower power, and mixtures add nothing -/
  morePlans : AxiomMorePlans X
  /-- of two unrelated situations, one after the other, the powers add up -/
  oneAfterOther : AxiomOneAfterOther X
  /-- after a lot that is seen, power is the mean of the powers on one scale -/
  seenLot : AxiomSeenLot X

/-- **The list that singles out the individual power of the published note.**

* `X`: the metric

The result is a proposition, the conjunction of the four shared axioms and the fifth. -/
structure GoalFreeAxioms (X : Situation → ℝ) : Prop extends AxiomsShared X where
  /-- a fair lot in the place of a choice between two situations costs exactly one bit

  * `X`: the metric (implicit)
  * `self`: `GoalFree.GoalFreeAxioms X` -/
  lotForChoice : AxiomLotForChoice X

end GoalFree

end SafeAgents
