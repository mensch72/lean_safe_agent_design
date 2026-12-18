import SafeAgents.Power.Axioms.P
import SafeAgents.Power.Axioms.SemiMarkovReadings

/-!
# The readings of the levels I and P on the SemiMarkov domain

The readings of `notes/phase-a-g-semimarkov.md`, Sections 3.3 and 3.4 (steps Y5 and Y7) that
`SemiMarkovReadings.lean` does not have: (I3a) and (I7-S) at level I, and (P1a), (P1b), (P2a),
(P3a), (P4a), (P5-S), (P5-SC), (P6a), (P7a) and (P8-S) at level P with unit weights, with the
forms that the first theorems of these levels claim, and the weighted profiles of ruling 85 (b).
The readings stand beside those of the Round domain (rulings 107 to 109); they are definitions,
and the claims about them are trial statements.

A composition with a static component is read on the race product (`TimedSit.par`) of a timed
situation and one whose states are all terminal (`StaticPairSM`), at the fresh pair of two start
states at the same time, with the counted humans matched.
-/

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Static components and goal counts -/

/-- **a static timed situation**: every state is terminal.

* `K`: the scalars (implicit)
* `σ`: the timed situation

The result is the proposition that every state of `σ` is terminal. -/
def TimedSit.IsStatic (σ : TimedSit K) : Prop := ∀ x, σ.W.isTerminal x = true

/-- **a composition with a static component**: `σ₁` and `σ₂` admissible, the race product
admissible (`ParAdm`), `σ₂` static, `x₁` and `x₂` start states at the same time, and the counted
humans of `σ₂` the images of those of `σ₁` under the matching `μ`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `σ₁`: the first timed situation
* `σ₂`: the second, static, timed situation
* `μ`, `κ`: the matching of movers and its way back
* `x₁`: the start state of the first
* `x₂`: the start state of the second

The result is the proposition that `(x₁, x₂, fresh)` is a state of such a composition. -/
def StaticPairSM (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (x₁ : σ₁.X)
    (x₂ : σ₂.X) : Prop :=
  σ₁.Adm ∧ σ₂.Adm ∧ σ₁.ParAdm σ₂ μ κ ∧ σ₂.IsStatic ∧ σ₁.start x₁ = true ∧
    σ₂.start x₂ = true ∧ σ₁.t x₁ = σ₂.t x₂ ∧ σ₂.humans = σ₁.humans.map μ

/-- **every human of `hs` lies in `k` of its goals that contain `x`**: the goals of each are
listed without repetitions, and `k` of them have `x` as a target state.

* `K`: the scalars (implicit)
* `σ`: the situation
* `hs`: the humans
* `x`: the state
* `k`: the number of goals

The result is that proposition. -/
def SemiMarkovSit.GoalCountAt (σ : SemiMarkovSit K) (hs : List σ.S.M) (x : σ.X) (k : ℕ) :
    Prop :=
  ∀ h ∈ hs, ∃ (goals : List σ.Γ) (tg : σ.Γ → σ.X → Bool) (vol : σ.Γ → K),
    σ.H.goals h = GoalSet.listed goals tg vol ∧ goals.Nodup ∧
      goals.countP (fun g => σ.target h g x) = k

/-! ### Level I -/

/-- **(I3a)**: in two realised profiles of the same size with a common entry `z`, replacing `z`
by `z'` in both keeps the ordering of the powers.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `C`: the capability object (level C)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I3a) on the SemiMarkov domain. -/
def AxiomI3aSM (C : GACObject K) (I : IPObject K) : Prop :=
  ∀ (r₁ r₂ : Multiset K) (z z' v₁ v₂ v₁' v₂' : K), Multiset.card r₁ = Multiset.card r₂ →
    SMIPAt C I (z ::ₘ r₁) v₁ → SMIPAt C I (z ::ₘ r₂) v₂ →
    SMIPAt C I (z' ::ₘ r₁) v₁' → SMIPAt C I (z' ::ₘ r₂) v₂' →
    (v₁ < v₂ ↔ v₁' < v₂')

/-- **(I7-S), composition with a static component**: for a counted human `h` of `σ₁` and a
composition with a static `σ₂` (`StaticPairSM`), `I_h` at `(x₁, x₂, fresh)` in the race product
is `I_h(x₁) + I_{μ h}(x₂)`. Only counted humans are asked (`notes/phase-a-g-semimarkov.md`,
Section 3.3).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `I`: the individual power object (level I) that the axiom constrains

The result is the proposition that `I` meets (I7-S) on the timed part. -/
def AxiomI7SSM (I : IPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (x₂ : σ₂.X), StaticPairSM σ₁ σ₂ μ κ x₁ x₂ → h ∈ σ₁.humans →
    (σ₁.par σ₂ μ κ).ipv I h (x₁, x₂, .fresh) = σ₁.ipv I h x₁ + σ₂.ipv I (μ h) x₂

/-- **the separable form on the domain**: the additive form `SMIPSumForm` with `f` strictly
increasing on `[0, 1]`.

* `C`: the capability object (level C) over ℝ
* `I`: the individual power object (level I) over ℝ, whose form is claimed

The result is the proposition that `I = F (Σ f(C))` on realised profiles for some such `f`,
`F`. -/
def SMIPSeparable (C : GACObject ℝ) (I : IPObject ℝ) : Prop :=
  ∃ f F : ℝ → ℝ, StrictMonoOn f (Set.Icc 0 1) ∧ SMIPSumForm C I f F

/-- **the logarithmic form on the domain**: `I = λ ld Σ φ(C)` on realised profiles, with `λ > 0`
and `φ` continuous and strictly increasing on `[0, 1]`, `φ 0 = 0`, `φ 1 = 1`.

* `C`: the capability object (level C) over ℝ
* `I`: the individual power object (level I) over ℝ, whose form is claimed

The result is the proposition that `I` has that form for some `λ`, `φ`. -/
def SMIPLogForm (C : GACObject ℝ) (I : IPObject ℝ) : Prop :=
  ∃ (lam : ℝ) (φ : ℝ → ℝ), 0 < lam ∧ StrictMonoOn φ (Set.Icc 0 1) ∧ φ 1 = 1 ∧
    SMIPSumForm C I φ fun y => lam * Real.logb 2 y

/-- **the logarithmic form with `φ` strictly convex on `[0, 1]`** (the printed form; on the
Round domain only on the realised `[0, c]`, `IPLogFormConvexRealised`).

* `C`: the capability object (level C) over ℝ
* `I`: the individual power object (level I) over ℝ, whose form is claimed

The result is the proposition that `I` has the form of `SMIPLogForm` with a strictly convex
`φ`. -/
def SMIPLogFormConvex (C : GACObject ℝ) (I : IPObject ℝ) : Prop :=
  ∃ (lam : ℝ) (φ : ℝ → ℝ), 0 < lam ∧ StrictMonoOn φ (Set.Icc 0 1) ∧ φ 1 = 1 ∧
    StrictConvexOn ℝ (Set.Icc 0 1) φ ∧ SMIPSumForm C I φ fun y => lam * Real.logb 2 y

/-! ### Level P, unit weights -/

/-- **(P1a)**: equal realised profiles give equal aggregates.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P1a) on the SemiMarkov domain. -/
def AxiomP1aSM (I : IPObject K) (P : PPObject K) : Prop :=
  ∀ (m : Multiset K) (v v' : K), SMPPAt I P m v → SMPPAt I P m v' → v = v'

/-- **(P1b)**: realised profiles with the same distribution of values give equal aggregates.
In a formula: `|m'| • m = |m| • m'` for non-empty `m`, `m'`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P1b) on the SemiMarkov domain. -/
def AxiomP1bSM (I : IPObject K) (P : PPObject K) : Prop :=
  ∀ (m m' : Multiset K) (v v' : K), m ≠ 0 → m' ≠ 0 →
    Multiset.card m' • m = Multiset.card m • m' → SMPPAt I P m v → SMPPAt I P m' v' → v = v'

/-- **(P2a)**: strictly increasing in one entry, continuous jointly, on realised profiles
(nearness of profiles is `NearProfile`).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P2a) on the SemiMarkov domain. -/
def AxiomP2aSM (I : IPObject K) (P : PPObject K) : Prop :=
  (∀ (r : Multiset K) (x y v w : K), SMPPAt I P (x ::ₘ r) v → SMPPAt I P (y ::ₘ r) w →
    x < y → v < w) ∧
  (∀ (m : Multiset K) (v : K), SMPPAt I P m v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (m' : Multiset K) (v' : K), SMPPAt I P m' v' → NearProfile δ m m' → |v' - v| < ε)

/-- **(P3a)**: in two realised profiles of the same size with a common entry `z`, replacing `z`
by `z'` in both keeps the ordering of the aggregates.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P3a) on the SemiMarkov domain. -/
def AxiomP3aSM (I : IPObject K) (P : PPObject K) : Prop :=
  ∀ (r₁ r₂ : Multiset K) (z z' v₁ v₂ v₁' v₂' : K), Multiset.card r₁ = Multiset.card r₂ →
    SMPPAt I P (z ::ₘ r₁) v₁ → SMPPAt I P (z ::ₘ r₂) v₂ →
    SMPPAt I P (z' ::ₘ r₁) v₁' → SMPPAt I P (z' ::ₘ r₂) v₂' →
    (v₁ < v₂ ↔ v₁' < v₂')

/-- **(P4a)**: a bystander of large individual power changes the aggregate by little. As the
Round (P4a), on the situations of a model of the SemiMarkov domain: for an admissible situation
with unit weights and counted humans, and `ε > 0`, there is a bound `B` such that adding a human
(`SemiMarkovModel.addHuman`) who keeps the old behaviour, in an admissible situation with unit
weights in which the old humans keep their policies, with the new human's power at `round s`
above `B`, changes the aggregate at `round s` by less than `ε`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `[DecidableEq K]`: decidable equality of the scalars, which `SemiMarkovModel.sit` needs
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P4a) on the SemiMarkov domain. -/
def AxiomP4aSM [DecidableEq K] (I : IPObject K) (P : PPObject K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
    (M : SemiMarkovModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (s : St),
    (M.sit πr πh).Adm → (M.sit πr πh).Unit → (M.sit πr πh).humans ≠ [] →
    ∀ ε : K, 0 < ε → ∃ B : K, ∀ {Γ' : Type} (menu : St → List Ah) (goals' : List Γ')
      (target' : Γ' → St → Bool) (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
      (joint' : St → FinDist K (List Ah)) (πh' : Fin (n + 1) → St → FinDist K Ah),
      let σ' := (M.addHuman menu goals' target' cond' joint').sit πr πh'
      σ'.Adm → σ'.Unit → (∀ h : Fin n, πh' h.castSucc = πh h) →
      M.toRoundModel.KeepsOldBehaviour goals' cond' joint' →
      B < σ'.ipv I (RoundMover.human (Fin.last n)) (RoundState.round s) →
      |σ'.ppv P (RoundState.round s) - (M.sit πr πh).ppv P (RoundState.round s)| < ε

/-- **(P5-S), ordinal form**: static components in which every counted human lies in the same
number `k` of goals that contain the state keep the ordering of the aggregate: `P(x₁) < P(x₁')`
gives `P(x₁, x₂) < P(x₁', x₂')` in the race products, with unit weights.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P5-S) on the timed part. -/
def AxiomP5SSM (P : PPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (x₁ x₁' : σ₁.X)
    (x₂ x₂' : σ₂.X) (k : ℕ), StaticPairSM σ₁ σ₂ μ κ x₁ x₂ → StaticPairSM σ₁ σ₂ μ κ x₁' x₂' →
    σ₁.Unit → σ₂.Unit → σ₁.humans ≠ [] →
    σ₂.GoalCountAt σ₂.humans x₂ k → σ₂.GoalCountAt σ₂.humans x₂' k →
    σ₁.ppv P x₁ < σ₁.ppv P x₁' →
    (σ₁.par σ₂ μ κ).ppv P (x₁, x₂, .fresh) < (σ₁.par σ₂ μ κ).ppv P (x₁', x₂', .fresh)

/-- **(P5-SC), cardinal form**: the change `P(x₁, x₂) − P(x₁)` that a static component brings
depends only on the number `k` of goals of each counted human that contain its state and on the
number of counted humans, with unit weights.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P5-SC) on the timed part. -/
def AxiomP5SCSM (P : PPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (x₁ : σ₁.X) (x₂ : σ₂.X)
    (σ₁' σ₂' : TimedSit K) (μ' : σ₁'.S.M → σ₂'.S.M) (κ' : σ₂'.S.M → σ₁'.S.M) (x₁' : σ₁'.X)
    (x₂' : σ₂'.X) (k : ℕ),
    StaticPairSM σ₁ σ₂ μ κ x₁ x₂ → σ₁.Unit → σ₂.Unit → σ₁.humans ≠ [] →
    StaticPairSM σ₁' σ₂' μ' κ' x₁' x₂' → σ₁'.Unit → σ₂'.Unit → σ₁'.humans ≠ [] →
    σ₁.humans.length = σ₁'.humans.length →
    σ₂.GoalCountAt σ₂.humans x₂ k → σ₂'.GoalCountAt σ₂'.humans x₂' k →
    (σ₁.par σ₂ μ κ).ppv P (x₁, x₂, .fresh) - σ₁.ppv P x₁
      = (σ₁'.par σ₂' μ' κ').ppv P (x₁', x₂', .fresh) - σ₁'.ppv P x₁'

/-- **(P6a)**: moving power from a richer to a poorer counted human, without reversing them,
raises the aggregate.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P6a) on the SemiMarkov domain. -/
def AxiomP6aSM (I : IPObject K) (P : PPObject K) : Prop :=
  ∀ (r : Multiset K) (x y δ v₁ v₂ : K), y < x → 0 < δ → y + δ ≤ x - δ →
    SMPPAt I P (x ::ₘ y ::ₘ r) v₁ → SMPPAt I P ((x - δ) ::ₘ (y + δ) ::ₘ r) v₂ → v₁ < v₂

/-- **(P7a)**: some `x₁ < x₂` such that two humans of power `x₂` are not worse than one of
power `x₁` and one of any power `x₃ > x₂`, on realised profiles. On this domain negative powers
are realised, so the witness `x₁` is not idle (`notes/phase-a-g-semimarkov.md`, Section 3.4).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P7a) on the SemiMarkov domain. -/
def AxiomP7aSM (I : IPObject K) (P : PPObject K) : Prop :=
  ∃ x₁ x₂ : K, x₁ < x₂ ∧ ∀ (x₃ : K) (r : Multiset K) (v v' : K), x₂ < x₃ →
    SMPPAt I P (x₂ ::ₘ x₂ ::ₘ r) v → SMPPAt I P (x₁ ::ₘ x₃ ::ₘ r) v' → ¬ v < v'

/-- **(P7a) with a witness `x₁ ≥ 0`**: as `AxiomP7aSM`, with `0 ≤ x₁` (as the Round
`AxiomP7aNonneg`).

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P) that the axiom constrains

The result is that proposition. -/
def AxiomP7aNonnegSM (I : IPObject K) (P : PPObject K) : Prop :=
  ∃ x₁ x₂ : K, 0 ≤ x₁ ∧ x₁ < x₂ ∧ ∀ (x₃ : K) (r : Multiset K) (v v' : K), x₂ < x₃ →
    SMPPAt I P (x₂ ::ₘ x₂ ::ₘ r) v → SMPPAt I P (x₁ ::ₘ x₃ ::ₘ r) v' → ¬ v < v'

/-- **(P8-S), single-human composition with a static component**: with one counted human and
unit weights, `P` at `(x₁, x₂, fresh)` in the race product with a static component is
`P(x₁) + P(x₂)`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `P`: the aggregate object (level P) that the axiom constrains

The result is the proposition that `P` meets (P8-S) on the timed part. -/
def AxiomP8SSM (P : PPObject K) : Prop :=
  ∀ (σ₁ σ₂ : TimedSit K) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M) (x₁ : σ₁.X)
    (x₂ : σ₂.X), StaticPairSM σ₁ σ₂ μ κ x₁ x₂ → σ₁.Unit → σ₂.Unit → σ₁.humans = [h] →
    (σ₁.par σ₂ μ κ).ppv P (x₁, x₂, .fresh) = σ₁.ppv P x₁ + σ₂.ppv P x₂

/-- **the log-sum form on the domain**: `P = −κ ld Σ_h 2^(−ξ I_h)` with `κ, ξ > 0`, on the
profiles that `SMPPAt` realises.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ, whose form is claimed

The result is the proposition that `P` has that form for some `κ`, `ξ`. -/
def SMPPLogSumForm (I : IPObject ℝ) (P : PPObject ℝ) : Prop :=
  ∃ κ ξ : ℝ, 0 < κ ∧ 0 < ξ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMPPAt I P m v →
    v = -κ * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum

/-- **the log-mean form on the domain**: as `SMPPLogSumForm`, with the sum divided by the size
of the profile.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ, whose form is claimed

The result is the proposition that `P` has that form for some `κ`, `ξ`. -/
def SMPPLogMeanForm (I : IPObject ℝ) (P : PPObject ℝ) : Prop :=
  ∃ κ ξ : ℝ, 0 < κ ∧ 0 < ξ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMPPAt I P m v →
    v = -κ * Real.logb 2 ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / Multiset.card m)

/-! ### Level P, positive weights (ruling 85 (b)) -/

/-- **the aggregate against the weighted profile of individual powers**: in some admissible
situation with positive weights and counted humans, at some start state, the pairs of the
record's weight and the individual power of the counted humans are `m` and the aggregate is
`v`.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P)
* `m`: the weighted profile, a multiset of pairs (weight, value)
* `v`: the aggregate

The result is the proposition that some such situation realises `(m, v)`. -/
def SMWPPAt (I : IPObject K) (P : PPObject K) (m : Multiset (K × K)) (v : K) : Prop :=
  ∃ (σ : SemiMarkovSit K) (x : σ.X), σ.Adm ∧ σ.H.PosWeights ∧ σ.humans ≠ [] ∧
    σ.start x = true ∧
    ((σ.humans.map fun h => (σ.H.weight h, σ.ipv I h x) : List (K × K)) : Multiset (K × K)) = m ∧
    σ.ppv P x = v

/-- **continuity in a weight**: the aggregate of realised weighted profiles is continuous in the
weight of one entry, its value and the rest fixed.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P) that the axiom constrains

The result is that proposition. -/
def AxiomPWContSM (I : IPObject K) (P : PPObject K) : Prop :=
  ∀ (r : Multiset (K × K)) (w x v : K), SMWPPAt I P ((w, x) ::ₘ r) v → ∀ ε : K, 0 < ε →
    ∃ δ : K, 0 < δ ∧ ∀ (w' v' : K), SMWPPAt I P ((w', x) ::ₘ r) v' → |w' - w| < δ →
      |v' - v| < ε

/-- **scaling the weights**: multiplying every weight of a realised weighted profile by the same
`c > 0` changes the aggregate by an amount that depends only on `c`. A candidate axiom beside
(Split) (`Weighted.AxiomSplit`), which relates only profiles of the same total weight.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order (implicit)
* `I`: the individual power object (level I)
* `P`: the aggregate object (level P) that the axiom constrains

The result is that proposition. -/
def AxiomPWScaleSM (I : IPObject K) (P : PPObject K) : Prop :=
  ∀ (m m' : Multiset (K × K)) (c v w v' w' : K), 0 < c →
    SMWPPAt I P m v → SMWPPAt I P (m.map fun p => (c * p.1, p.2)) w →
    SMWPPAt I P m' v' → SMWPPAt I P (m'.map fun p => (c * p.1, p.2)) w' → w - v = w' - v'

/-- **the weighted log-sum form on the domain**: `P = −κ ld Σ_h w_h 2^(−ξ I_h)` with `κ, ξ > 0`,
on the weighted profiles that `SMWPPAt` realises.

* `I`: the individual power object (level I) over ℝ
* `P`: the aggregate object (level P) over ℝ, whose form is claimed

The result is the proposition that `P` has that form for some `κ`, `ξ`. -/
def SMPPWeightedLogSumForm (I : IPObject ℝ) (P : PPObject ℝ) : Prop :=
  ∃ κ ξ : ℝ, 0 < κ ∧ 0 < ξ ∧ ∀ (m : Multiset (ℝ × ℝ)) (v : ℝ), SMWPPAt I P m v →
    v = -κ * Real.logb 2 (m.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum

end SafeAgents
