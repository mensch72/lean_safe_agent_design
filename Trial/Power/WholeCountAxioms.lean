import Trial.Power.WholeCountData

/-!
# Trial: the axioms (V0) to (V6) of a count on hierarchies

The axioms on a count `V` on hierarchies (`HierCount`), in the order of the note on the weighted
metric. Each one is an invariance or a comparison of the *values* `V(s)` themselves: no axiom
mentions "what a waypoint adds". They are read on realised data: an axiom speaks of situations that
show given waypoints (`Hierarchy.Shows`), of one hierarchy and one human; only (V1) compares
different hierarchies.

| Axiom | In words |
|---|---|
| `AxiomV0Edge`, `AxiomV0End`, `AxiomV0Hand` | the given values at the edge; 1 where the play ends; the mean over a hand-over |
| `AxiomV1` | the count reads only the multiset of (volume, law of the wait, count after) |
| `AxiomV2` | *separate*: the difference that a waypoint makes does not depend on the other waypoints |
| `AxiomV3` | *flat*: a goal is a path |
| `AxiomV4Wait`, `AxiomV4Some`, `AxiomV4Subst` | a longer wait does not count more; some wait leaves something; laws that count alike may be exchanged |
| `AxiomV5Prob`, `AxiomV5Unit` | a larger probability counts more; one more goal as good as staying doubles the count |
| `AxiomV6State` | *split*: a state split in two, with probabilities in proportion to the volumes |

`CountAxioms` bundles these twelve. Beside them, to compare: `AxiomV4Cap` (the law of the wait is
read through a capability that meets the axioms of level C, in place of four of them), `AxiomV4Mean`
(the count is averaged over a random wait), `AxiomV1Apart` with `AxiomV6Act θ` (the weight of the
action and the volume of the state are read apart; an action split in two, where the human can aim
at each part with the share `r^θ`).

No axiom is required and no version is chosen.

**Status**: definitions for review; the theorems are proved in Lean, with the standard axioms
only. The characterisation is in `Trial/Power/WholeCountIff.lean`, the independence of the twelve
axioms in `WholeCountIndep.lean`; the axioms to compare are used in `WholeCountCap.lean`,
`WholeCountMean.lean` and `WholeCountCopies.lean`.
-/

namespace SafeAgents

variable {H A Ar : Type}

/-- **`V` is what the count `F` gives** for the human `h` on the hierarchy `Hy`, with some counts at
the edge, in the class `𝒟`.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `F`: the count on hierarchies
* `𝒟`: the class of hierarchies with edge values
* `Hy`: the hierarchy
* `h`: the human
* `V`: the function on the situations

The result is a proposition. -/
def HierCount.On (F : HierCount ℝ ℝ H A Ar) (𝒟 : HierClass H A Ar) {ι : Type} {St : ι → Type}
    (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ) : Prop :=
  ∃ Vbar : H → Sit ι St → ℝ, 𝒟 ι St Hy Vbar ∧ F ι St Hy Vbar h = V

section Axioms

variable (F : HierCount ℝ ℝ H A Ar) (p₀ : ℝ) (𝒟 : HierClass H A Ar)

/-! ### (V0) where nothing is counted -/

/-- **(V0) The edge** (for review): where the hierarchy ends, the count is the given one.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV0Edge : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ),
    𝒟 ι St Hy Vbar → ∀ h s, Hy.hand s = none → Hy.atEdge s = true →
      F ι St Hy Vbar h s = Vbar h s

/-- **(V0) The end of the play** (for review): with no waypoint left, the count is 1. This fixes the
unit of the count.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV0End : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ s, Hy.Shows p₀ V h s 0 → V s = 1

/-- **(V0) A hand-over** (for review): where a hand-over is due, the count is its mean over the next
situation.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV0Hand : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ s μ, Hy.hand s = some μ → V s = Meas.expect μ V

/-! ### (V1) what is read -/

/-- **(V1) Same waypoints, same count** (for review): the count at a situation is a function of the
finite multiset of the triples (volume, law of the wait, count after) of its waypoints. The volume
is the product of the weight of the action and the volume of the state. The two situations may
belong to different hierarchies and different humans.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV1 : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ (ι' : Type) (St' : ι' → Type) (Hy' : Hierarchy ℝ ℝ H A Ar ι' St') (h' : H)
      (V' : Sit ι' St' → ℝ), F.On 𝒟 Hy' h' V' → ∀ s s' m m', Hy.Shows p₀ V h s m →
        Hy'.Shows p₀ V' h' s' m' → m.map WayDatum.joint = m'.map WayDatum.joint → V s = V' s'

/-- **(V1), with the two volumes apart** (for review): as `AxiomV1`, but the count may read the
weight of the action and the volume of the state apart. This asks less than `AxiomV1`.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV1Apart : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ (ι' : Type) (St' : ι' → Type) (Hy' : Hierarchy ℝ ℝ H A Ar ι' St') (h' : H)
      (V' : Sit ι' St' → ℝ), F.On 𝒟 Hy' h' V' → ∀ s s' m, Hy.Shows p₀ V h s m →
        Hy'.Shows p₀ V' h' s' m → V s = V' s'

/-! ### (V2) separate and (V3) flat -/

/-- **(V2) Separate** (for review): the difference that a waypoint `e` makes to the count is the
same beside the waypoints `m` and beside the waypoints `n`.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV2 : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ e m n s₁ s₂ s₃ s₄, Hy.Shows p₀ V h s₁ (e ::ₘ m) → Hy.Shows p₀ V h s₂ m →
      Hy.Shows p₀ V h s₃ (e ::ₘ n) → Hy.Shows p₀ V h s₄ n → V s₁ - V s₂ = V s₃ - V s₄

/-- **(V3) Flat** (for review): a goal is a path. In `s₁` the waypoint `k` leads to a situation `s₀`
with the waypoints `m`; in `s₂` the play ends at `k`, and the paths through `k` to the waypoints of
`m` are waypoints themselves, each with the products of the weights and volumes and with the law of
the total wait (`WayDatum.after`). The other waypoints `n` are the same. Then the counts are equal.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV3 : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ (k : WayDatum) m n s₀ sE s₁ s₂, Hy.Shows p₀ V h s₀ m →
      Hy.Shows p₀ V h sE 0 → Hy.Shows p₀ V h s₁ ({ k with later := V s₀ } ::ₘ n) →
        Hy.Shows p₀ V h s₂ ({ k with later := V sE } ::ₘ (m.map k.after + n)) → V s₁ = V s₂

/-! ### (V4) the wait -/

/-- **(V4) A longer wait does not count more** (for review): two sure waits `d ≤ d′` until the same
waypoint, reached with the same probability `p`.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV4Wait : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ (k : WayDatum) (p d d' : ℝ) n s s', d ≤ d' →
      Hy.Shows p₀ V h s ({ k with law := p • Meas.pure d } ::ₘ n) →
        Hy.Shows p₀ V h s' ({ k with law := p • Meas.pure d' } ::ₘ n) → V s' ≤ V s

/-- **(V4) Some wait leaves something** (for review): there are a sure wait `d > 0` and a
probability `p > 0` such that a waypoint after the wait `d` counts at least as much as if it is
reached at once with the probability `p`. It excludes the count in which only what comes at once
counts.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV4Some : Prop :=
  ∃ d p : ℝ, 0 < d ∧ 0 < p ∧ p ≤ 1 ∧
    ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
      F.On 𝒟 Hy h V → ∀ (k : WayDatum) n s s',
        Hy.Shows p₀ V h s ({ k with law := Meas.pure d } ::ₘ n) →
          Hy.Shows p₀ V h s' ({ k with law := p • Meas.pure 0 } ::ₘ n) → V s' ≤ V s

/-- **(V4) Laws that count alike may be exchanged** (for review): if two laws `μ` and `μ′` of the
wait until a waypoint give the same count, then so do `μ + ν` and `μ′ + ν`: the same is added on the
event that the wait is as in `ν`.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV4Subst : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ (k : WayDatum) μ μ' ν n s s' t t',
      Hy.Shows p₀ V h s ({ k with law := μ } ::ₘ n) →
        Hy.Shows p₀ V h s' ({ k with law := μ' } ::ₘ n) → V s = V s' →
          Hy.Shows p₀ V h t ({ k with law := μ + ν } ::ₘ n) →
            Hy.Shows p₀ V h t' ({ k with law := μ' + ν } ::ₘ n) → V t = V t'

/-- **(V4) in one axiom, with a capability** (for review): the law of the wait is read only through
a number `κ(μ)`, the capability of reaching the waypoint, which meets the axioms of level C
(`IsCapability`), and a larger capability counts more. It is an alternative to `AxiomV4Wait`,
`AxiomV4Some`, `AxiomV4Subst` and `AxiomV5Prob` together.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV4Cap : Prop :=
  ∃ κ : Meas ℝ ℝ → ℝ, IsCapability κ ∧
    ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
      F.On 𝒟 Hy h V → ∀ (k : WayDatum) μ μ' n s s',
        Hy.Shows p₀ V h s ({ k with law := μ } ::ₘ n) →
          Hy.Shows p₀ V h s' ({ k with law := μ' } ::ₘ n) →
            (κ μ = κ μ' → V s = V s') ∧ (κ μ < κ μ' → V s < V s')

/-- **(V4), the mean over the wait** (for review): given that the waypoint is reached, the length of
the wait is a chance event over which the count is averaged. With the mass `q` of the law `μ`:
`q V(s) = ∑ d, μ(d) V(s_d)`, where in `s_d` the wait is `d` for sure and the waypoint is reached
with the probability `q`. It is a rival of `AxiomV4Subst`.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV4Mean : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ (k : WayDatum) μ n s (t : ℝ → Sit ι St),
      Hy.Shows p₀ V h s ({ k with law := μ } ::ₘ n) →
        (∀ d ∈ μ.support, Hy.Shows p₀ V h (t d)
          ({ k with law := Meas.mass μ • Meas.pure d } ::ₘ n)) →
          Meas.mass μ * V s = Meas.expect μ fun d => V (t d)

/-! ### (V5) more, and the unit -/

/-- **(V5) A larger probability counts more** (for review): a waypoint that is reached at once, with
the probability `p` or with the larger probability `p′`.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV5Prob : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ (k : WayDatum) (p p' : ℝ) n s s', p < p' →
      Hy.Shows p₀ V h s ({ k with law := p • Meas.pure 0 } ::ₘ n) →
        Hy.Shows p₀ V h s' ({ k with law := p' • Meas.pure 0 } ::ₘ n) → V s < V s'

/-- **(V5) The unit** (for review): one more goal as good as staying doubles the count. The goal is
a waypoint of volume 1 that is reached at once for sure and at which the play ends as it would end
here (`s₀`).

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV5Unit : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ s₀ s, Hy.Shows p₀ V h s₀ 0 →
      Hy.Shows p₀ V h s {⟨1, 1, Meas.pure 0, V s₀⟩} → V s = 2 * V s₀

/-! ### (V6) a waypoint split in two -/

/-- **(V6) A state split in two** (for review): a state of volume `v + v′` is modelled as two states
of volumes `v` and `v′`, with the same count after them, and aiming at one of them succeeds with the
probability in proportion to its volume. Then the count is the same.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV6State : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ (k : WayDatum) (v v' : ℝ) n s s',
      Hy.Shows p₀ V h s ({ k with vol := v + v' } ::ₘ n) →
        Hy.Shows p₀ V h s' ({ k with vol := v, law := (v / (v + v')) • k.law } ::ₘ
          { k with vol := v', law := (v' / (v + v')) • k.law } ::ₘ n) → V s = V s'

/-- **(V6) An action split in two** (for review): an action of weight `α + α′` is modelled as two
actions of weights `α` and `α′` with the same waypoint, and aiming with one of them succeeds with
the share `(α/(α+α′))^θ` or `(α′/(α+α′))^θ` of the probability. Then the count is the same.
`θ = 1`: the shares are in proportion to the weights; `θ = 0`: the human can aim with each of the
two as well as with the one before.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `θ`: the exponent of the shares
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition. -/
def AxiomV6Act (θ : ℝ) (F : HierCount ℝ ℝ H A Ar) (p₀ : ℝ) (𝒟 : HierClass H A Ar) : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ (k : WayDatum) (α α' : ℝ) n s s',
      Hy.Shows p₀ V h s ({ k with act := α + α' } ::ₘ n) →
        Hy.Shows p₀ V h s' ({ k with act := α, law := (α / (α + α')) ^ θ • k.law } ::ₘ
          { k with act := α', law := (α' / (α + α')) ^ θ • k.law } ::ₘ n) → V s = V s'

/-! ### The list -/

/-- **The axioms (V0) to (V6) on a count** (for review).

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies

The result is a proposition, the conjunction of the fields. -/
structure CountAxioms : Prop where
  /-- (V0) at the edge the count is the given one -/
  edge : AxiomV0Edge F 𝒟
  /-- (V0) where the play ends the count is 1 -/
  theEnd : AxiomV0End F p₀ 𝒟
  /-- (V0) at a hand-over the count is its mean -/
  handOver : AxiomV0Hand F 𝒟
  /-- (V1) same waypoints, same count -/
  sameData : AxiomV1 F p₀ 𝒟
  /-- (V2) the difference that a waypoint makes does not depend on the other waypoints -/
  separate : AxiomV2 F p₀ 𝒟
  /-- (V3) a goal is a path -/
  flat : AxiomV3 F p₀ 𝒟
  /-- (V4) a longer wait does not count more -/
  longer : AxiomV4Wait F p₀ 𝒟
  /-- (V4) some wait leaves something -/
  someWait : AxiomV4Some F p₀ 𝒟
  /-- (V4) laws that count alike may be exchanged -/
  exchange : AxiomV4Subst F p₀ 𝒟
  /-- (V5) a larger probability counts more -/
  likelier : AxiomV5Prob F p₀ 𝒟
  /-- (V5) one more goal as good as staying doubles the count -/
  unit : AxiomV5Unit F p₀ 𝒟
  /-- (V6) a state split in two counts the same -/
  split : AxiomV6State F p₀ 𝒟

/-- **The names of the twelve axioms**, to speak about lists of them. The result is a type with
twelve elements. -/
inductive CountAxiom
  /-- (V0) `AxiomV0Edge` -/
  | edge
  /-- (V0) `AxiomV0End` -/
  | theEnd
  /-- (V0) `AxiomV0Hand` -/
  | handOver
  /-- (V1) `AxiomV1` -/
  | sameData
  /-- (V2) `AxiomV2` -/
  | separate
  /-- (V3) `AxiomV3` -/
  | flat
  /-- (V4) `AxiomV4Wait` -/
  | longer
  /-- (V4) `AxiomV4Some` -/
  | someWait
  /-- (V4) `AxiomV4Subst` -/
  | exchange
  /-- (V5) `AxiomV5Prob` -/
  | likelier
  /-- (V5) `AxiomV5Unit` -/
  | unit
  /-- (V6) `AxiomV6State` -/
  | split

/-- the count `F` meets the axiom with the given name.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick, the weight of volume 1
* `𝒟`: the class of hierarchies
* the last argument: the name

The result is a proposition. -/
def CountAxiom.Holds : CountAxiom → Prop
  | .edge => AxiomV0Edge F 𝒟
  | .theEnd => AxiomV0End F p₀ 𝒟
  | .handOver => AxiomV0Hand F 𝒟
  | .sameData => AxiomV1 F p₀ 𝒟
  | .separate => AxiomV2 F p₀ 𝒟
  | .flat => AxiomV3 F p₀ 𝒟
  | .longer => AxiomV4Wait F p₀ 𝒟
  | .someWait => AxiomV4Some F p₀ 𝒟
  | .exchange => AxiomV4Subst F p₀ 𝒟
  | .likelier => AxiomV5Prob F p₀ 𝒟
  | .unit => AxiomV5Unit F p₀ 𝒟
  | .split => AxiomV6State F p₀ 𝒟

end Axioms

/-- a count meets the axioms (V0) to (V6) exactly if it meets each of the twelve.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`, `p₀`, `𝒟`: the count, the yardstick and the class (implicit)

The result is the equivalence. -/
theorem countAxioms_iff_holds {F : HierCount ℝ ℝ H A Ar} {p₀ : ℝ} {𝒟 : HierClass H A Ar} :
    CountAxioms F p₀ 𝒟 ↔ ∀ a : CountAxiom, a.Holds F p₀ 𝒟 := by
  refine ⟨fun h a => ?_, fun h => ⟨h .edge, h .theEnd, h .handOver, h .sameData, h .separate,
    h .flat, h .longer, h .someWait, h .exchange, h .likelier, h .unit, h .split⟩⟩
  cases a
  exacts [h.edge, h.theEnd, h.handOver, h.sameData, h.separate, h.flat, h.longer, h.someWait,
    h.exchange, h.likelier, h.unit, h.split]

/-- an axiom on a class reads the count only on that class.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`, `F'`: the counts (implicit)
* `p₀`, `𝒟`: the yardstick and the class (implicit)
* `h`: the counts agree on the class
* `a`: the axiom (implicit)
* `ha`: `F` meets it

The result is that `F'` meets it. -/
theorem CountAxiom.Holds.congr {F F' : HierCount ℝ ℝ H A Ar} {p₀ : ℝ} {𝒟 : HierClass H A Ar}
    (h : ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ),
      𝒟 ι St Hy Vbar → F ι St Hy Vbar = F' ι St Hy Vbar) {a : CountAxiom} (ha : a.Holds F p₀ 𝒟) :
    a.Holds F' p₀ 𝒟 := by
  have on : ∀ {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St} {g : H}
      {V : Sit ι St → ℝ}, F'.On 𝒟 Hy g V → F.On 𝒟 Hy g V := fun ⟨Vbar, hD, e⟩ =>
    ⟨Vbar, hD, by rw [h _ _ _ _ hD]; exact e⟩
  cases a with
  | edge => intro ι St Hy Vbar hD; rw [← h _ _ _ _ hD]; exact ha ι St Hy Vbar hD
  | sameData =>
    exact fun _ _ Hy g V hV _ _ Hy' g' V' hV' => ha _ _ Hy g V (on hV) _ _ Hy' g' V' (on hV')
  | someWait =>
    obtain ⟨d, p, h1, h2, h3, ha⟩ := ha
    exact ⟨d, p, h1, h2, h3, fun _ _ Hy g V hV => ha _ _ Hy g V (on hV)⟩
  | _ => exact fun _ _ Hy g V hV => ha _ _ Hy g V (on hV)

/-- the version of (V1) with one volume asks more than the version with the two volumes apart.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`, `p₀`, `𝒟`: the count, the yardstick and the class (implicit)
* `h`: `AxiomV1`

The result is `AxiomV1Apart`. -/
theorem AxiomV1.apart {F : HierCount ℝ ℝ H A Ar} {p₀ : ℝ} {𝒟 : HierClass H A Ar}
    (h : AxiomV1 F p₀ 𝒟) : AxiomV1Apart F p₀ 𝒟 :=
  fun _ _ _ _ _ hV _ _ _ _ _ hV' s s' m hs hs' => h _ _ _ _ _ hV _ _ _ _ _ hV' s s' m m hs hs' rfl

end SafeAgents
