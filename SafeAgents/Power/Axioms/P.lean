import SafeAgents.Models.Domains.Basic
import SafeAgents.Power.Axioms.Common
import SafeAgents.Power.Axioms.Gadgets
import SafeAgents.Power.Axioms.Objects

/-!
# The axioms (P0) to (P8) of present aggregate power

The predicates take `C : RoundGACObject K` (only for (P5)), `I : RoundIPObject K`, `P :
RoundPPObject K` and a domain. Every reading is a predicate of its own with a lettered name (ruling
46); no axiom of this level has one reading only. Of the readings, the user takes (P1a) and (P4b)
for the meaning of the EMPO paper.

Moved from `Trial/Power/Axioms/P.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: plan task 2.1 (e), level P.
-/

namespace SafeAgents

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **The individual powers of the counted humans at `s`, as a multiset**: the distribution of
the individual powers within the counted humans, of which (P1) speaks.  A value is counted as
often as humans have it.  In a formula: the multiset `{I_h(s) : h ∈ who}`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions, the goal labels
* `M`: the model of the Round domain
* `πr`: the robot's policy
* `who`: the counted humans
* `s`: the state

The result is that multiset of scalars. -/
def ipProfile (I : RoundIPObject K) {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K)
    (πr : St → FinDist K Ar) (who : List (Fin n)) (s : St) : Multiset K :=
  ((who.map fun h => I.val M πr h s : List K) : Multiset K)

/-- **Present aggregate power against the profile of individual powers, as far as the models of
the domain realise it.**  `PPAt I P 𝒟 m v`: in some admissible situation, for some list of
counted humans (no repetitions, not empty), the multiset of their individual powers is `m` and
the aggregate is `v`.  In a formula: `∃ M πr who s` with `Adm 𝒟 M πr`, `who` without repetitions and
not empty, `ipProfile I M πr who s = m` and `P(s) = v`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain
* `m`: the profile, the multiset of individual powers
* `v`: the aggregate

The result is that proposition (the relation `Φ(m) = v` of the dependence). -/
def PPAt (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) (m : Multiset K)
    (v : K) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (s : St),
    Adm 𝒟 M πr ∧ who.Nodup ∧ who ≠ [] ∧ ipProfile I M πr who s = m ∧ P.val M πr who s = v

/-! ### (P0) individualism: three readings -/

/-- **Axiom (P0), reading (P0a)**: two situations with the same number of humans and the same
list of counted humans, in which every counted human has the same individual power, have the same
aggregate.  A human is the same in two models if it has the same number.  In a formula:
`I_h(s) = I'_h(s')` for all `h ∈ who` gives `P(s) = P'(s')`, for admissible `(M, πr)`, `(M', πr')`
with `n` humans each.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP0a (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (s : St) {St' Ar' Ah' Γ' : Type} (M' : RoundModel n St' Ar' Ah' Γ' K)
    (πr' : St' → FinDist K Ar') (s' : St') (who : List (Fin n)),
    Adm 𝒟 M πr → Adm 𝒟 M' πr' → who.Nodup → who ≠ [] →
    (∀ h ∈ who, I.val M πr h s = I.val M' πr' h s') →
    P.val M πr who s = P.val M' πr' who s'

/-- **Axiom (P0), reading (P0b)**: two states of one model under one policy, with the same list
of counted humans, at which every counted human has the same individual power, have the same
aggregate.  In a formula: `I_h(s) = I_h(s')` for all `h ∈ who` gives `P(s) = P(s')`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP0b (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (s s' : St) (who : List (Fin n)), Adm 𝒟 M πr → who.Nodup → who ≠ [] →
    (∀ h ∈ who, I.val M πr h s = I.val M πr h s') → P.val M πr who s = P.val M πr who s'

/-- **Axiom (P0), reading (P0c)**: the family is the sequence of the individual powers in the
order of the list of counted humans; two situations in any models with the same sequence have
the same aggregate.  In a formula: `[I_h(s) : h ∈ who] = [I'_h(s') : h ∈ who']` gives
`P(s) = P'(s')`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP0c (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (s : St)
    {n' : ℕ} {St' Ar' Ah' Γ' : Type} (M' : RoundModel n' St' Ar' Ah' Γ' K)
    (πr' : St' → FinDist K Ar') (who' : List (Fin n')) (s' : St'),
    Adm 𝒟 M πr → Adm 𝒟 M' πr' → who.Nodup → who ≠ [] → who'.Nodup → who' ≠ [] →
    who.map (fun h => I.val M πr h s) = who'.map (fun h => I.val M' πr' h s') →
    P.val M πr who s = P.val M' πr' who' s'

/-! ### (P1) anonymity: three readings -/

/-- **Axiom (P1), reading (P1a)**: "distribution" is the multiset of the individual powers; one
dependence for all models, lists of counted humans and states.  In a formula:
`PPAt m v ∧ PPAt m v' → v = v'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP1a (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (m : Multiset K) (v v' : K), PPAt I P 𝒟 m v → PPAt I P 𝒟 m v' → v = v'

/-- **Axiom (P1), reading (P1b)**: "distribution" is the relative frequency of the individual
powers: two realised profiles in which every value has the same relative frequency give the same
aggregate.  In a formula: for non-empty `m`, `m'` with `|m'| • m = |m| • m'`, `PPAt m v` and
`PPAt m' v'` give `v = v'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP1b (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (m m' : Multiset K) (v v' : K), m ≠ 0 → m' ≠ 0 →
    Multiset.card m' • m = Multiset.card m • m' → PPAt I P 𝒟 m v → PPAt I P 𝒟 m' v' → v = v'

/-- **Axiom (P1), reading (P1c)**: one dependence for each model: in one model, two situations
(two states, two policies, two lists of counted humans) with the same multiset of individual
powers have the same aggregate.  In a formula: in one model `M`, `ipProfile` equal at
`(π₁, who₁, s₁)` and `(π₂, who₂, s₂)` gives equal `P`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP1c (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (π₁ π₂ : St → FinDist K Ar)
    (who₁ who₂ : List (Fin n)) (s₁ s₂ : St), Adm 𝒟 M π₁ → Adm 𝒟 M π₂ →
    who₁.Nodup → who₁ ≠ [] → who₂.Nodup → who₂ ≠ [] →
    ipProfile I M π₁ who₁ s₁ = ipProfile I M π₂ who₂ s₂ →
    P.val M π₁ who₁ s₁ = P.val M π₂ who₂ s₂

/-! ### (P2) continuity and monotonicity: two readings -/

/-- the monotonicity part of (P2): the aggregate is strictly increasing in one entry of the
realised profile while the others stay.  In a formula: `PPAt (x ::ₘ r) v`, `PPAt (y ::ₘ r) w` and
`x < y` give `v < w`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def PPIncreasing (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (r : Multiset K) (x y v w : K), PPAt I P 𝒟 (x ::ₘ r) v → PPAt I P 𝒟 (y ::ₘ r) w →
    x < y → v < w

/-- **Axiom (P2), reading (P2a)**: strictly increasing in one entry of the profile while the
others stay; continuous jointly in all entries (`NearProfile`).  In a formula: `PPIncreasing I P 𝒟`,
and if `PPAt m v`, then for every `ε > 0` there is `δ > 0` such that `PPAt m' v'` with
`NearProfile δ m m'` gives `|v' − v| < ε`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP2a (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  PPIncreasing I P 𝒟 ∧
  (∀ (m : Multiset K) (v : K), PPAt I P 𝒟 m v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (m' : Multiset K) (v' : K), PPAt I P 𝒟 m' v' → NearProfile δ m m' → |v' - v| < ε)

/-- **Axiom (P2), reading (P2b)**: strictly increasing as in (P2a); continuous in one entry while
the others stay.  In a formula: `PPIncreasing I P 𝒟`, and if `PPAt (x ::ₘ r) v`, then for every
`ε > 0` there is `δ > 0` such that `PPAt (y ::ₘ r) w` with `|y − x| < δ` gives `|w − v| < ε`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP2b (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  PPIncreasing I P 𝒟 ∧
  (∀ (r : Multiset K) (x v : K), PPAt I P 𝒟 (x ::ₘ r) v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (y w : K), PPAt I P 𝒟 (y ::ₘ r) w → |y - x| < δ → |w - v| < ε)

/-! ### (P3) independence: three readings -/

/-- **Axiom (P3), reading (P3a)**: if two realised profiles with the same number of humans share
the individual power `z`, the ordering of the two aggregates stays when `z` is replaced by `z'`
in both.  The common value need not belong to the same human.  In a formula: for `|r₁| = |r₂|`, the
aggregates `v₁, v₂` of `z ::ₘ r₁`, `z ::ₘ r₂` and `v₁', v₂'` of `z' ::ₘ r₁`, `z' ::ₘ r₂` satisfy
`v₁ < v₂ ↔ v₁' < v₂'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP3a (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (r₁ r₂ : Multiset K) (z z' v₁ v₂ v₁' v₂' : K), Multiset.card r₁ = Multiset.card r₂ →
    PPAt I P 𝒟 (z ::ₘ r₁) v₁ → PPAt I P 𝒟 (z ::ₘ r₂) v₂ →
    PPAt I P 𝒟 (z' ::ₘ r₁) v₁' → PPAt I P 𝒟 (z' ::ₘ r₂) v₂' →
    (v₁ < v₂ ↔ v₁' < v₂')

/-- **Axiom (P3), reading (P3b)**: as (P3a), for profiles of any sizes.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP3b (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (r₁ r₂ : Multiset K) (z z' v₁ v₂ v₁' v₂' : K),
    PPAt I P 𝒟 (z ::ₘ r₁) v₁ → PPAt I P 𝒟 (z ::ₘ r₂) v₂ →
    PPAt I P 𝒟 (z' ::ₘ r₁) v₁' → PPAt I P 𝒟 (z' ::ₘ r₂) v₂' →
    (v₁ < v₂ ↔ v₁' < v₂')

/-- **Axiom (P3), reading (P3c)**: four states of one model under one policy, one list of counted
humans, one counted human `h` with the common power `z` at `s₁, s₂` and `z'` at `s₁', s₂'`;
every other counted human has the same power at `s₁` as at `s₁'`, and at `s₂` as at `s₂'`.  In a
formula: then `P(s₁) < P(s₂) ↔ P(s₁') < P(s₂')`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP3c (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (h : Fin n) (s₁ s₂ s₁' s₂' : St), Adm 𝒟 M πr →
    who.Nodup → who ≠ [] → h ∈ who →
    I.val M πr h s₁ = I.val M πr h s₂ → I.val M πr h s₁' = I.val M πr h s₂' →
    (∀ h' ∈ who, h' ≠ h →
      I.val M πr h' s₁ = I.val M πr h' s₁' ∧ I.val M πr h' s₂ = I.val M πr h' s₂') →
    (P.val M πr who s₁ < P.val M πr who s₂ ↔ P.val M πr who s₁' < P.val M πr who s₂')

/-! ### (P4) disempowerment focus: three readings -/

/-- **The believed behaviour of the model with an added human is the old one on the old
humans** (the hypotheses of the operation `RoundModel.addHuman`, `notes/model-design.md`,
Section 8.4): the law of the actions of the first `n` humans is the old law,
under the new law without a goal and under the new law for every old goal of an old human;
under the new law for a goal of the new human it is the old law without a goal.  In a formula, with
`take n` the actions of the old humans: `take_n_* joint'(s) = joint(s)`,
`take_n_* cond'(h, inl g)(s) = cond(h, g)(s)` for every old goal `g` of an old human `h`, and
`take_n_* cond'(n, inr g')(s) = joint(s)` for every goal `g'` of the new human.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions, the old goal labels
* `Γ'`: the goal labels of the new human
* `M`: the model of the Round domain
* `goals'`: the goals of the new human
* `cond'`: the new conditioned joint laws, for every human of `Fin (n + 1)` and every old (`inl`) or
  new (`inr`) goal
* `joint'`: the new joint law without a goal

The result is that proposition. -/
def RoundModel.KeepsOldBehaviour {n : ℕ} {St Ar Ah Γ Γ' : Type} (M : RoundModel n St Ar Ah Γ K)
    (goals' : List Γ') (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
    (joint' : St → FinDist K (List Ah)) : Prop :=
  (∀ s, ((joint' s).map (List.take n)).toFinsupp = (M.joint s).toFinsupp) ∧
  (∀ h : Fin n, ∀ g ∈ M.goals h, ∀ s,
    ((cond' h.castSucc (Sum.inl g) s).map (List.take n)).toFinsupp = (M.cond h g s).toFinsupp) ∧
  (∀ g' ∈ goals', ∀ s,
    ((cond' (Fin.last n) (Sum.inr g') s).map (List.take n)).toFinsupp = (M.joint s).toFinsupp)

/-- **Axiom (P4), reading (P4a)**: on models, as a limit: adding a human (`RoundModel.addHuman`,
the new human is the last one, a bystander, and counted) that keeps the believed behaviour of
the old humans (`KeepsOldBehaviour`): for every `ε` there is a bound `B` such that, whenever the
added human has more individual power than `B` at `s`, the aggregate changes by less than `ε`.
Nothing is assumed about the individual powers of the old humans in the new model.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP4a (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (s : St), Adm 𝒟 M πr → who.Nodup → who ≠ [] →
    ∀ ε : K, 0 < ε → ∃ B : K, ∀ {Γ' : Type} (menu : St → List Ah) (goals' : List Γ')
      (target' : Γ' → St → Bool) (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
      (joint' : St → FinDist K (List Ah)),
      𝒟 (M.addHuman menu goals' target' cond' joint') →
      M.KeepsOldBehaviour goals' cond' joint' →
      B < I.val (M.addHuman menu goals' target' cond' joint') πr (Fin.last n) s →
      |P.val (M.addHuman menu goals' target' cond' joint') πr
          (who.map Fin.castSucc ++ [Fin.last n]) s - P.val M πr who s| < ε

/-- **Axiom (P4), reading (P4b)** (the form `lim_{y→∞} Φ(x₁, …, xₙ, y) = Φ(x₁, …, xₙ)` on
profiles): a further entry `y` in a realised profile changes
the aggregate by less than `ε` once `y` is large enough.  In a formula: if `PPAt m v`, then for
every `ε > 0` there is `B` such that `PPAt (y ::ₘ m) v'` with `y > B` gives `|v' − v| < ε`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP4b (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (m : Multiset K) (v : K), PPAt I P 𝒟 m v → ∀ ε : K, 0 < ε → ∃ B : K,
    ∀ (y v' : K), PPAt I P 𝒟 (y ::ₘ m) v' → B < y → |v' - v| < ε

/-- **Axiom (P4), reading (P4c)**: as (P4a), for every addition of a human, also one that changes
what the old humans are believed to do (no `KeepsOldBehaviour`).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP4c (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (s : St), Adm 𝒟 M πr → who.Nodup → who ≠ [] →
    ∀ ε : K, 0 < ε → ∃ B : K, ∀ {Γ' : Type} (menu : St → List Ah) (goals' : List Γ')
      (target' : Γ' → St → Bool) (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist K (List Ah))
      (joint' : St → FinDist K (List Ah)),
      𝒟 (M.addHuman menu goals' target' cond' joint') →
      B < I.val (M.addHuman menu goals' target' cond' joint') πr (Fin.last n) s →
      |P.val (M.addHuman menu goals' target' cond' joint') πr
          (who.map Fin.castSucc ++ [Fin.last n]) s - P.val M πr who s| < ε

/-! ### (P5) delay invariance: two readings and a neighbouring statement -/

/-- **Axiom (P5), reading (P5a)**, on states: if `P(s₂) < P(s₂')`, `0 < γ < 1`, and for all
counted humans and all their goals the capability at `s₁` is `γ` times that at `s₂`, and likewise
at `s₁'` and `s₂'`, then `P(s₁) < P(s₁')`.  `s₁, s₂` are states of one model, `s₁', s₂'` of a
second, which may be the same.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP5a (C : RoundGACObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (s₁ s₂ : St)
    {n' : ℕ} {St' Ar' Ah' Γ' : Type} (M' : RoundModel n' St' Ar' Ah' Γ' K)
    (πr' : St' → FinDist K Ar') (who' : List (Fin n')) (s₁' s₂' : St') (γ : K),
    Adm 𝒟 M πr → Adm 𝒟 M' πr' → who.Nodup → who ≠ [] → who'.Nodup → who' ≠ [] →
    0 < γ → γ < 1 →
    (∀ h ∈ who, ∀ g ∈ M.goals h, C.val M πr h g s₁ = γ * C.val M πr h g s₂) →
    (∀ h ∈ who', ∀ g ∈ M'.goals h, C.val M' πr' h g s₁' = γ * C.val M' πr' h g s₂') →
    P.val M πr who s₂ < P.val M' πr' who' s₂' → P.val M πr who s₁ < P.val M' πr' who' s₁'

/-- **Axiom (P5), reading (P5e)** (on realised profiles): if `m`, `m'`, `m + δ` and `m' + δ` are
realised (`δ < 0` added to every entry) and the aggregate of `m` is below that of `m'`, then the
aggregate of `m + δ` is below that of `m' + δ`.  In a formula: for `δ < 0`, `Φ(m) < Φ(m')` gives
`Φ(m + δ) < Φ(m' + δ)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP5e (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (m m' : Multiset K) (δ v v' w w' : K), δ < 0 →
    PPAt I P 𝒟 m v → PPAt I P 𝒟 m' v' →
    PPAt I P 𝒟 (m.map fun x => x + δ) w → PPAt I P 𝒟 (m'.map fun x => x + δ) w' →
    v < v' → w < w'

/-- **Delay invariance of the aggregate with the operation `RoundModel.delay`** (code (P5d), a
proposal as (I6d); a neighbouring statement, not a reading): a deterministic step before each of
two states of a model keeps the ordering of the aggregate.  The models with a delay never lie in
the Round domain.  In a formula: `P(s) < P(s')` gives
`P_{M.delay s ar ah}(none) < P_{M.delay s' ar ah}(none)` under `RoundModel.delayPolicy πr ar`, for
the fixed robot action `ar` and joint action `ah` of the step.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP5d (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (s s' : St) (ar : Ar) (ah : Ah),
    Adm 𝒟 M πr → who.Nodup → who ≠ [] → 𝒟 (M.delay s ar ah) → 𝒟 (M.delay s' ar ah) →
    P.val M πr who s < P.val M πr who s' →
    P.val (M.delay s ar ah) (RoundModel.delayPolicy πr ar) who none
      < P.val (M.delay s' ar ah) (RoundModel.delayPolicy πr ar) who none

/-! ### (P6) inequality aversion: two readings -/

/-- **Axiom (P6), reading (P6a)**: on realised profiles, in any two situations: transferring
power `δ` from a more powerful human (power `x`) to a less powerful one (power `y < x`), such that
still `x − δ ≥ y + δ`, with the other powers unchanged, increases the aggregate.  In a formula: for
`y < x`, `δ > 0`, `y + δ ≤ x − δ`: `Φ(x ::ₘ y ::ₘ r) < Φ((x − δ) ::ₘ (y + δ) ::ₘ r)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP6a (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ (r : Multiset K) (x y δ v₁ v₂ : K), y < x → 0 < δ → y + δ ≤ x - δ →
    PPAt I P 𝒟 (x ::ₘ y ::ₘ r) v₁ → PPAt I P 𝒟 ((x - δ) ::ₘ (y + δ) ::ₘ r) v₂ → v₁ < v₂

/-- **Axiom (P6), reading (P6b)**: two states of one model under one policy, one list of counted
humans, two counted humans `h ≠ h'` by their numbers: the transfer from `h` to `h'` between `s₁`
and `s₂`, the other counted humans unchanged, increases the aggregate.  In a formula: if
`I_{h'}(s₁) < I_h(s₁)`, `δ > 0`, `I_h(s₂) = I_h(s₁) − δ`, `I_{h'}(s₂) = I_{h'}(s₁) + δ ≤ I_h(s₂)`
and every other counted human has the same power at `s₂` as at `s₁`, then `P(s₁) < P(s₂)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP6b (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (who : List (Fin n)) (h h' : Fin n) (s₁ s₂ : St) (δ : K), Adm 𝒟 M πr →
    who.Nodup → who ≠ [] → h ∈ who → h' ∈ who → h ≠ h' →
    I.val M πr h' s₁ < I.val M πr h s₁ → 0 < δ →
    I.val M πr h s₂ = I.val M πr h s₁ - δ → I.val M πr h' s₂ = I.val M πr h' s₁ + δ →
    I.val M πr h' s₂ ≤ I.val M πr h s₂ →
    (∀ h'' ∈ who, h'' ≠ h → h'' ≠ h' → I.val M πr h'' s₂ = I.val M πr h'' s₁) →
    P.val M πr who s₁ < P.val M πr who s₂

/-! ### (P7) limited trade-off: three readings, and the alternative way of reading -/

/-- **Axiom (P7), reading (P7a)**: there are `x₁ < x₂`, the same for all powers of the other
humans and all numbers of humans, such that for no `x₃ > x₂` the aggregate rises when, of two
humans with the power `x₂`, one goes down to `x₁` and the other up to `x₃`, the others unchanged.
The printed condition on the other humans compares a state with itself; it is read as: every
other human has the same power at the second state as at the first.  In a formula:
`∃ x₁ < x₂, ∀ x₃ > x₂, ∀ r`, `¬ Φ(x₂ ::ₘ x₂ ::ₘ r) < Φ(x₁ ::ₘ x₃ ::ₘ r)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP7a (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∃ x₁ x₂ : K, x₁ < x₂ ∧ ∀ (x₃ : K) (r : Multiset K) (v v' : K), x₂ < x₃ →
    PPAt I P 𝒟 (x₂ ::ₘ x₂ ::ₘ r) v → PPAt I P 𝒟 (x₁ ::ₘ x₃ ::ₘ r) v' → ¬ v < v'

/-- **Axiom (P7), reading (P7b)**: as (P7a), with `x₁ < x₂` chosen for each multiset `r` of the
powers of the other humans.  In a formula: `∀ r, ∃ x₁ < x₂, ∀ x₃ > x₂`,
`¬ Φ(x₂ ::ₘ x₂ ::ₘ r) < Φ(x₁ ::ₘ x₃ ::ₘ r)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP7b (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ r : Multiset K, ∃ x₁ x₂ : K, x₁ < x₂ ∧ ∀ (x₃ v v' : K), x₂ < x₃ →
    PPAt I P 𝒟 (x₂ ::ₘ x₂ ::ₘ r) v → PPAt I P 𝒟 (x₁ ::ₘ x₃ ::ₘ r) v' → ¬ v < v'

/-- **Axiom (P7), reading (P7c)**: as (P7a), for two states `s, s'` of one model under one policy,
one list of counted humans and two counted humans `h₁ ≠ h₂` by their numbers.  In a formula:
`∃ x₁ < x₂` such that whenever `I_{h₁}(s) = I_{h₂}(s) = x₂`, `I_{h₁}(s') = x₁`,
`I_{h₂}(s') = x₃ > x₂` and the other counted humans keep their power, `¬ P(s) < P(s')`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP7c (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∃ x₁ x₂ : K, x₁ < x₂ ∧
    ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
      (who : List (Fin n)) (h₁ h₂ : Fin n) (s s' : St) (x₃ : K), Adm 𝒟 M πr →
      who.Nodup → who ≠ [] → h₁ ∈ who → h₂ ∈ who → h₁ ≠ h₂ → x₂ < x₃ →
      I.val M πr h₁ s = x₂ → I.val M πr h₂ s = x₂ →
      I.val M πr h₁ s' = x₁ → I.val M πr h₂ s' = x₃ →
      (∀ h ∈ who, h ≠ h₁ → h ≠ h₂ → I.val M πr h s' = I.val M πr h s) →
      ¬ P.val M πr who s < P.val M πr who s'

/-- **(P7a) on a named set of inputs** (the alternative way of reading a dependence,
`OnInputs`): the realised pairs extend to a function `Φ` on all non-empty multisets that is
strictly increasing in each entry and has the property of (P7a) for every input, realised or
not.  In a formula: `OnInputs (PPAt I P 𝒟) {m ≠ 0} Q`, where `Q(Φ)` says that `Φ` is strictly
increasing in each entry and `∃ x₁ < x₂, ∀ x₃ > x₂, ∀ r`,
`¬ Φ(x₂ ::ₘ x₂ ::ₘ r) < Φ(x₁ ::ₘ x₃ ::ₘ r)`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP7aOn (I : RoundIPObject K) (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  OnInputs (PPAt I P 𝒟) {m | m ≠ 0} fun Φ =>
    (∀ (r : Multiset K) (x y : K), x < y → Φ (x ::ₘ r) < Φ (y ::ₘ r)) ∧
    ∃ x₁ x₂ : K, x₁ < x₂ ∧ ∀ (x₃ : K) (r : Multiset K), x₂ < x₃ →
      ¬ Φ (x₂ ::ₘ x₂ ::ₘ r) < Φ (x₁ ::ₘ x₃ ::ₘ r)

/-! ### (P8) single-human composition additivity: two readings and the neighbouring (P8o) -/

/-- **Axiom (P8), reading (P8a)**: "|ℋ| = 1" is read as: the models have one human, and it is
counted; for the product of two such models (`RoundModel.prod`) under the product of two policies,
at a pair of states with the same time horizon (ruling 5), the aggregate is the sum of the two
aggregates.  In a formula: `P_{M₁×M₂}(s₁, s₂) = P_{M₁}(s₁) + P_{M₂}(s₂)`, with the one human `0`
counted, the product policy, and `SameHorizon M₁ M₂ s₁ s₂`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP8a (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel 1 St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel 1 St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂) (s₁ : St₁) (s₂ : St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → 𝒟 (M₁.prod M₂) → SameHorizon M₁ M₂ s₁ s₂ →
    P.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [0] (s₁, s₂)
      = P.val M₁ π₁ [0] s₁ + P.val M₂ π₂ [0] s₂

/-- **Axiom (P8), reading (P8b)**: "|ℋ| = 1" is read as: one human is counted (`who = [h]`), in
models with any number of humans.  In a formula: `P_{M₁×M₂}(s₁, s₂) = P_{M₁}(s₁) + P_{M₂}(s₂)` with
`who = [h]`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP8b (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂) (h : Fin n)
    (s₁ : St₁) (s₂ : St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → 𝒟 (M₁.prod M₂) → SameHorizon M₁ M₂ s₁ s₂ →
    P.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [h] (s₁, s₂)
      = P.val M₁ π₁ [h] s₁ + P.val M₂ π₂ [h] s₂

/-- **Axiom (P8) for one-shot products only** (code (P8o), as (I7o); a neighbouring statement,
not a reading): (P8a) where both components are one-shot at their state.  (P8a) implies it.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP8o (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel 1 St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel 1 St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂) (s₁ : St₁) (s₂ : St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → 𝒟 (M₁.prod M₂) → OneShotAt M₁ s₁ → OneShotAt M₂ s₂ →
    P.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [0] (s₁, s₂)
      = P.val M₁ π₁ [0] s₁ + P.val M₂ π₂ [0] s₂

/-! ### Corrected forms of (P5) and (P8) on the Round domain as a type

New axioms beside the readings (ruling 46), from the user's review of 13 December 2026.  The
static component `M₂` is a model of the domain whose states are all terminal; at its state `t₂`
every counted human lies in the same number `k` of goals (`RoundModel.goalCount`). -/

/-- **every counted human lies in `k` goals that contain `t₂`**.  In a formula:
`M.goalCount h t = k` for every `h ∈ who`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions, the goal labels
* `M`: the model of the Round domain
* `who`: the counted humans
* `t`: the state
* `k`: the number of goals

The result is that proposition. -/
def RoundModel.GoalCountIs {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K)
    (who : List (Fin n)) (t : St) (k : ℕ) : Prop :=
  ∀ h ∈ who, M.goalCount h t = k

/-- **(P5-S), ordinal form**: a static component in which every counted human lies in the same
number of goals that contain its state keeps the ordering of the aggregate: if `P(s) < P(s')`
at two states of one model under one policy, then `P(s, t₂) < P(s', t₂)` in the product
(`RoundModel.prodStatic`).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP5S (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (who : List (Fin n)) (s s' : St₁) (t₂ : St₂) (k : ℕ),
    Adm 𝒟 M₁ π₁ → 𝒟 M₂ → M₂.IsStatic → 𝒟 (M₁.prodStatic M₂) → who.Nodup → who ≠ [] →
    M₂.GoalCountIs who t₂ k →
    P.val M₁ π₁ who s < P.val M₁ π₁ who s' →
    P.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂)
      < P.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s', t₂)

/-- **(P5-SC), cardinal form**: the change `P(s, t₂) − P(s)` that a static component brings
depends only on the number `k` of goals of each counted human that contain its state and on the
number of counted humans: two situations, in any models, with the same `k` and the same number
of counted humans have the same change.  In a formula: `P(s, t₂) − P(s) = P'(s', t₂') − P'(s')` for
the same `k` and the same number of counted humans.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP5SC (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (who : List (Fin n)) (s : St₁) (t₂ : St₂)
    {n' : ℕ} {St₁' Ar₁' Ah₁' Γ₁' St₂' Ar₂' Ah₂' Γ₂' : Type}
    (M₁' : RoundModel n' St₁' Ar₁' Ah₁' Γ₁' K) (π₁' : St₁' → FinDist K Ar₁')
    (M₂' : RoundModel n' St₂' Ar₂' Ah₂' Γ₂' K) (who' : List (Fin n')) (s' : St₁') (t₂' : St₂')
    (k : ℕ),
    Adm 𝒟 M₁ π₁ → 𝒟 M₂ → M₂.IsStatic → 𝒟 (M₁.prodStatic M₂) → who.Nodup → who ≠ [] →
    Adm 𝒟 M₁' π₁' → 𝒟 M₂' → M₂'.IsStatic → 𝒟 (M₁'.prodStatic M₂') → who'.Nodup → who' ≠ [] →
    who.length = who'.length → M₂.GoalCountIs who t₂ k → M₂'.GoalCountIs who' t₂' k →
    P.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂) - P.val M₁ π₁ who s
      = P.val (M₁'.prodStatic M₂') (RoundModel.staticPolicy π₁') who' (s', t₂')
        - P.val M₁' π₁' who' s'

/-- **(P8-S), single-human composition with a static component**: for models with one human,
who is counted, and a static second model, the aggregate of the product
(`RoundModel.prodStatic`) at a pair of states is the sum of the two aggregates.  In a formula:
`P_{M₁⊗M₂}(s₁, t₂) = P_{M₁}(s₁) + P_{M₂}(t₂)`, with the one human `0` counted.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `P`: the object of present aggregate power on the Round domain
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP8S (P : RoundPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel 1 St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel 1 St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂) (s₁ : St₁) (t₂ : St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → M₂.IsStatic → 𝒟 (M₁.prodStatic M₂) →
    P.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) [0] (s₁, t₂)
      = P.val M₁ π₁ [0] s₁ + P.val M₂ π₂ [0] t₂

end SafeAgents
