import SafeAgents.Power.Axioms.P

/-!
# The axioms of aggregation across humans for weighted players

In a coarse model a player that stands for a group of humans carries a weight (ruling 58: the
weights are in the modeller's record, default 1; the Round domain is unweighted). Here are the
weighted versions of the axioms of level P, and of those of the levels T and L that aggregate across
humans.

Moved from `Trial/Power/Axioms/Weighted.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with
names, statements, proofs and documentation comments unchanged. Specification: plan task 2.1 (e).
-/

namespace SafeAgents

/- `K`: the scalars (an argument of every declaration below). -/
variable {K : Type}

/-! ### Weighted objects -/

/-- **present aggregate power with weights**: `val M πr wt who s`, the weights `wt` of the
humans being those of the record `M.toHumanModelW wt` (`RoundModel.toHumanModelW_weight`)

* `K`: the scalars, the type of weights and values

The result is the type of such objects. -/
structure RoundWPPObject (K : Type) where
  /-- the value, for every model: `val M πr wt who s`, with `M` the model of the Round domain,
  `πr` the robot's policy, `wt` the weight of each human, `who` the counted humans, `s` the
  state; the result is the weighted aggregate `P_wt(s)` -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → (Fin n → K) → List (Fin n) → St → K

/-- **the aggregate across humans along a trajectory, with weights** (the order in which the
aggregate across humans is taken after the aggregate along the trajectory)

* `K`: the scalars, the type of weights and values

The result is the type of such objects. -/
structure RoundWTPObject (K : Type) where
  /-- the value, for every model: `val M πr wt who s rest`, with `M` the model, `πr` the robot's
  policy, `wt` the weights, `who` the counted humans, `s` the start state and `rest` the later
  states of the trajectory; the result is the weighted aggregate along it -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → (Fin n → K) → List (Fin n) → St →
      List St → K

/-- **the aggregate across humans of long-term power, with weights** (the order in which the
aggregate across humans is taken last)

* `K`: the scalars, the type of weights and values

The result is the type of such objects. -/
structure RoundWLPObject (K : Type) where
  /-- the value, for every model: `val M πr wt who s`, with `M` the model, `πr` the robot's
  policy, `wt` the weights, `who` the counted humans, `s` the state; the result is the weighted
  long-term aggregate -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    RoundModel n St Ar Ah Γ K → (St → FinDist K Ar) → (Fin n → K) → List (Fin n) → St → K

/-- the unweighted object: the value at the weights 1.  In a formula:
`val M πr who s = P.val M πr 1 who s`.

* `K`: the scalars
* `[One K]`: the scalars have a 1
* `P`: the weighted object

The result is the unweighted object of level P. -/
def RoundWPPObject.atUnit [One K] (P : RoundWPPObject K) : RoundPPObject K :=
  ⟨fun {_ _ _ _ _} M πr who s => P.val M πr (fun _ => 1) who s⟩

/-- the unweighted object: the value at the weights 1.  In a formula:
`val M πr who s rest = T.val M πr 1 who s rest`.

* `K`: the scalars
* `[One K]`: the scalars have a 1
* `T`: the weighted object

The result is the unweighted object of level T. -/
def RoundWTPObject.atUnit [One K] (T : RoundWTPObject K) : RoundTPObject K :=
  ⟨fun {_ _ _ _ _} M πr who s rest => T.val M πr (fun _ => 1) who s rest⟩

/-- the unweighted object: the value at the weights 1.  In a formula:
`val M πr who s = L.val M πr 1 who s`.

* `K`: the scalars
* `[One K]`: the scalars have a 1
* `L`: the weighted object

The result is the unweighted object of level L. -/
def RoundWLPObject.atUnit [One K] (L : RoundWLPObject K) : RoundLPObject K :=
  ⟨fun {_ _ _ _ _} M πr who s => L.val M πr (fun _ => 1) who s⟩

/-- admissible weights are positive.  In a formula: `∀ h, 0 < wt h`.

* `K`: the scalars
* `[Zero K]`, `[LT K]`: a 0 and a strict order
* `n`: the number of humans
* `wt`: the weight of each human, how many humans the player stands for

The result is that proposition. -/
def WeightsOK [Zero K] [LT K] {n : ℕ} (wt : Fin n → K) : Prop := ∀ h, 0 < wt h

/-! ### The link with the record's weights (ruling 58) -/

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **the interpreted record with weights**: the record of the Round domain (`toHumanModel`),
with the weight `wt h` for the human `h`; the robot and chance keep the weight 1

* `K`: the scalars
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions, the goal labels
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality of states and actions is
  decidable (section variables, as for the interpretation `RoundModel.toHumanModel`)
* `[Field K]`, `[DecidableEq K]`: a field with decidable equality
* `M`: the model of the Round domain
* `wt`: the weight of each human, how many humans the player stands for

The result is the record over the signature `M.toRoundForm.sig` and the states
`RoundState St Ar Ah`. -/
def toHumanModelW [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K) (wt : Fin n → K) :
    HumanModel M.toRoundForm.sig (GoalSet Γ Γ (RoundState St Ar Ah) K) Γ (RoundState St Ar Ah) K :=
  { M.toHumanModel with
    weight := fun i =>
      match i with
      | .human h => wt h
      | _ => 1 }

/-- the explicit weights are the record's weights of the humans

* `K`: the scalars
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions, the goal labels
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality of states and actions is
  decidable (section variables, as for the interpretation `RoundModel.toHumanModel`)
* `[Field K]`, `[DecidableEq K]`: a field with decidable equality
* `M`: the model of the Round domain
* `wt`: the weight of each human, how many humans the player stands for
* `h`: the human

The result: `(M.toHumanModelW wt).weight (RoundMover.human h) = wt h`. -/
theorem toHumanModelW_weight [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K)
    (wt : Fin n → K) (h : Fin n) : (M.toHumanModelW wt).weight (RoundMover.human h) = wt h :=
  rfl

/-- with the weights 1 it is the record of the Round domain

* `K`: the scalars
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions, the goal labels
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality of states and actions is
  decidable (section variables, as for the interpretation `RoundModel.toHumanModel`)
* `[Field K]`, `[DecidableEq K]`: a field with decidable equality
* `M`: the model of the Round domain

The result: `M.toHumanModelW (fun _ => 1) = M.toHumanModel`. -/
theorem toHumanModelW_one [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K) :
    M.toHumanModelW (fun _ => 1) = M.toHumanModel := by
  simp only [toHumanModelW, toHumanModel, HumanModel.mk.injEq, true_and]
  funext i
  cases i <;> rfl

/-- admissible weights are the positive weights of the interpreted record (for a type of states
that is not empty, since the counted players are read at a state)

* `K`: the scalars
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans' actions, the goal labels
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality of states and actions is
  decidable (section variables, as for the interpretation `RoundModel.toHumanModel`)
* `[Field K]`, `[DecidableEq K]`: a field with decidable equality
* `[LT K]`: a strict order on the scalars
* `[Nonempty St]`: there is a state
* `M`: the model of the Round domain
* `wt`: the weight of each human, how many humans the player stands for

The result: `WeightsOK wt ↔ (M.toHumanModelW wt).PosWeights`. -/
theorem weightsOK_iff [Field K] [DecidableEq K] [LT K] [Nonempty St]
    (M : RoundModel n St Ar Ah Γ K) (wt : Fin n → K) :
    WeightsOK wt ↔ (M.toHumanModelW wt).PosWeights := by
  constructor
  · intro hw x h hh
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    exact hw j
  · intro hw j
    exact hw (RoundState.round (Classical.arbitrary St)) (RoundMover.human j)
      (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)

end RoundModel

/-- **the weighted profile** of the counted humans: the multiset of the pairs of a weight and a
value.  In a formula: the multiset `{(wt h, x h) : h ∈ who}`.

* `K`: the scalars
* `n`: the number of humans
* `wt`: the weight of each human, how many humans the player stands for
* `who`: the counted humans
* `x`: the value of each human

The result is that multiset of pairs. -/
def wProfile {n : ℕ} (wt : Fin n → K) (who : List (Fin n)) (x : Fin n → K) :
    Multiset (K × K) :=
  ((who.map fun h => (wt h, x h) : List (K × K)) : Multiset (K × K))

section Realised

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the weighted aggregate against the weighted profile of individual powers, as far as the
models of the domain realise it**.  In a formula: `∃ M πr wt who s` with `Adm 𝒟 M πr`, positive
weights, `who` without repetitions and not empty, `wProfile wt who (h ↦ I_h(s)) = m` and
`P_wt(s) = v`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the weighted object of present aggregate power
* `𝒟`: the domain, a class of models of the Round domain
* `m`: the weighted profile, a multiset of pairs (weight, value)
* `v`: the aggregate

The result is that proposition. -/
def WPPAt (I : RoundIPObject K) (P : RoundWPPObject K) (𝒟 : RoundDomain K) (m : Multiset (K × K))
    (v : K) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (wt : Fin n → K) (who : List (Fin n)) (s : St),
    Adm 𝒟 M πr ∧ WeightsOK wt ∧ who.Nodup ∧ who ≠ [] ∧
    wProfile wt who (fun h => I.val M πr h s) = m ∧ P.val M πr wt who s = v

/-- **the weighted aggregate along a trajectory against the weighted profile of individual
trajectory powers**, along possible plays.  In a formula: as `WPPAt`, along a possible play
`(s, rest)`, with the individual trajectory powers and `T_wt(s, rest) = v`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual trajectory power on the Round domain
* `T`: the weighted object of trajectory-specific aggregate power
* `𝒟`: the domain, a class of models of the Round domain
* `m`: the weighted profile, a multiset of pairs (weight, value)
* `v`: the aggregate

The result is that proposition. -/
def WTPAt (I : RoundITPObject K) (T : RoundWTPObject K) (𝒟 : RoundDomain K) (m : Multiset (K × K))
    (v : K) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (wt : Fin n → K) (who : List (Fin n)) (s : St) (rest : List St),
    Adm 𝒟 M πr ∧ WeightsOK wt ∧ who.Nodup ∧ who ≠ [] ∧ M.IsPlay s rest ∧
    wProfile wt who (fun h => I.val M πr h s rest) = m ∧ T.val M πr wt who s rest = v

/-- **the weighted long-term aggregate against the weighted profile of individual long-term
powers**.  In a formula: as `WPPAt`, with the individual long-term powers and `L_wt(s) = v`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual long-term power on the Round domain
* `L`: the weighted object of long-term aggregate power
* `𝒟`: the domain, a class of models of the Round domain
* `m`: the weighted profile, a multiset of pairs (weight, value)
* `v`: the aggregate

The result is that proposition. -/
def WLPAt (I : RoundILPObject K) (L : RoundWLPObject K) (𝒟 : RoundDomain K) (m : Multiset (K × K))
    (v : K) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (wt : Fin n → K) (who : List (Fin n)) (s : St),
    Adm 𝒟 M πr ∧ WeightsOK wt ∧ who.Nodup ∧ who ≠ [] ∧
    wProfile wt who (fun h => I.val M πr h s) = m ∧ L.val M πr wt who s = v

end Realised

/-! ### Realised weighted profiles on the general layer, with the record's weights -/

section RealisedGen

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the weighted aggregate against the weighted profile of individual powers on the general
layer**: in some triple of the domain whose counted players have positive weights, at some state
with counted players, the pairs of the record's weight and the individual power.  In a formula:
`∃ W H π x` with `𝒟 W H π`, positive weights, the counted players `H.relevant x` without repetitions
and not empty, `{(H.weight h, I_h(x)) : h counted} = m` and `P(x) = v`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the general layer
* `P`: the object of present aggregate power on the general layer
* `𝒟`: the domain on the general layer
* `m`: the weighted profile, a multiset of pairs (weight, value)
* `v`: the aggregate

The result is that proposition. -/
def WPPAtGen (I : IPObject K) (P : PPObject K) (𝒟 : GenDomain K) (m : Multiset (K × K))
    (v : K) : Prop :=
  ∃ (S : GameSig) (Γ X : Type) (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K)
    (π : Profile S K) (x : X),
    𝒟 W H π ∧ H.PosWeights ∧ (H.relevant x).Nodup ∧ H.relevant x ≠ [] ∧
    (((H.relevant x).map fun h => (H.weight h, I.val W H π h x) : List (K × K)) :
      Multiset (K × K)) = m ∧
    P.val W H π H.relevant x = v

/-- **the weighted aggregate along a trajectory on the general layer**: the pairs of the record's
weight and the individual trajectory power along a play from the state, for the players counted
there.  In a formula: as `WPPAtGen`, along a history `hist` from `x` that ends at a terminal state,
with the individual trajectory powers and `T(x, hist) = v`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual trajectory power on the general layer
* `T`: the object of trajectory-specific aggregate power on the general layer
* `𝒟`: the domain on the general layer
* `m`: the weighted profile, a multiset of pairs (weight, value)
* `v`: the aggregate

The result is that proposition. -/
def WTPAtGen (I : ITPObject K) (T : TPObject K) (𝒟 : GenDomain K) (m : Multiset (K × K))
    (v : K) : Prop :=
  ∃ (S : GameSig) (Γ X : Type) (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K)
    (π : Profile S K) (x : X) (hist : List (Move S X)),
    𝒟 W H π ∧ H.PosWeights ∧ (H.relevant x).Nodup ∧ H.relevant x ≠ [] ∧
    W.IsHistory x hist ∧ W.isTerminal (EventGameForm.endState x hist) = true ∧
    (((H.relevant x).map fun h => (H.weight h, I.val W H π h x hist) : List (K × K)) :
      Multiset (K × K)) = m ∧
    T.val W H π H.relevant x hist = v

/-- **the weighted long-term aggregate on the general layer**: the pairs of the record's weight
and the individual long-term power; the paths are generated by the same profile.  In a formula: as
`WPPAtGen`, with the individual long-term powers at `(π, π)` and `L(x) = v`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual long-term power on the general layer
* `L`: the object of long-term aggregate power on the general layer
* `𝒟`: the domain on the general layer
* `m`: the weighted profile, a multiset of pairs (weight, value)
* `v`: the aggregate

The result is that proposition. -/
def WLPAtGen (I : ILPObject K) (L : LPObject K) (𝒟 : GenDomain K) (m : Multiset (K × K))
    (v : K) : Prop :=
  ∃ (S : GameSig) (Γ X : Type) (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K)
    (π : Profile S K) (x : X),
    𝒟 W H π ∧ H.PosWeights ∧ (H.relevant x).Nodup ∧ H.relevant x ≠ [] ∧
    (((H.relevant x).map fun h => (H.weight h, I.val W H π π h x) : List (K × K)) :
      Multiset (K × K)) = m ∧
    L.val W H π π H.relevant x = v

end RealisedGen

/-! ### Readings on realised weighted profiles -/

namespace Weighted

section Profiles

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **(P1a) for weighted players**: the aggregate depends only on the multiset of the pairs
(weight, value).  In a formula: `R m v ∧ R m v' → v = v'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `R`: the realised relation between weighted profiles (multisets of pairs (weight, value)) and
  aggregates

The result is that proposition. -/
def AxiomP1a (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (m : Multiset (K × K)) (v v' : K), R m v → R m v' → v = v'

/-- the weighted distribution of the values of a weighted profile: each value with the share of
the total weight of the entries that have it.  In a formula:
`∑_{(w, x) ∈ m} (w / ∑_{(w', _) ∈ m} w') δ_x`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `m`: the weighted profile, a multiset of pairs (weight, value)

The result is that finite measure on the values. -/
noncomputable def wDist (m : Multiset (K × K)) : Meas K K :=
  (m.map fun p => Finsupp.single p.2 (p.1 / (m.map Prod.fst).sum)).sum

/-- **(P1b) for weighted players**: only the weighted distribution of the values counts.  In a
formula: for non-empty `m`, `m'` with `wDist m = wDist m'`, `R m v` and `R m' v'` give `v = v'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `R`: the realised relation between weighted profiles (multisets of pairs (weight, value)) and
  aggregates

The result is that proposition. -/
def AxiomP1b (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (m m' : Multiset (K × K)) (v v' : K), m ≠ 0 → m' ≠ 0 → wDist m = wDist m' →
    R m v → R m' v' → v = v'

/-- **a group against its parts, with a law of the parts' values**: a group of weight `w₁ + w₂`
with the value `x` has the aggregate of two groups of weights `w₁` and `w₂` with the values
`part w₁ (w₁ + w₂) x` and `part w₂ (w₁ + w₂) x`.  A law other than the plain one describes a
group whose members complement each other.  In a formula: for `w₁, w₂ > 0`,
`R((w₁ + w₂, x) ::ₘ m, v)` and `R((w₁, part w₁ (w₁+w₂) x) ::ₘ (w₂, part w₂ (w₁+w₂) x) ::ₘ m, v')`
give `v = v'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `part`: the law of the parts' values: `part wᵢ w x` is the value of a part of weight `wᵢ` of a
  group of weight `w` with the value `x`
* `R`: the realised relation between weighted profiles (multisets of pairs (weight, value)) and
  aggregates

The result is that proposition. -/
def AxiomSplitWith (part : K → K → K → K) (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (m : Multiset (K × K)) (w₁ w₂ x v v' : K), 0 < w₁ → 0 < w₂ →
    R ((w₁ + w₂, x) ::ₘ m) v →
    R ((w₁, part w₁ (w₁ + w₂) x) ::ₘ (w₂, part w₂ (w₁ + w₂) x) ::ₘ m) v' → v = v'

/-- **a group against its parts**: a group of weight `w₁ + w₂` with the value `x` has the
aggregate of two groups of weights `w₁` and `w₂`, each with the value `x`.  In a formula: for
`w₁, w₂ > 0`, `R((w₁ + w₂, x) ::ₘ m, v)` and `R((w₁, x) ::ₘ (w₂, x) ::ₘ m, v')` give `v = v'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `R`: the realised relation between weighted profiles (multisets of pairs (weight, value)) and
  aggregates

The result is that proposition. -/
def AxiomSplit (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (m : Multiset (K × K)) (w₁ w₂ x v v' : K), 0 < w₁ → 0 < w₂ →
    R ((w₁ + w₂, x) ::ₘ m) v → R ((w₁, x) ::ₘ (w₂, x) ::ₘ m) v' → v = v'

omit [IsStrictOrderedRing K] in
/-- the plain split is the split with the law that keeps the value

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order
* `R`: the realised relation between weighted profiles (multisets of pairs (weight, value)) and
  aggregates

The result: `AxiomSplit R ↔ AxiomSplitWith (fun _ _ x => x) R`. -/
theorem axiomSplit_eq (R : Multiset (K × K) → K → Prop) :
    AxiomSplit R ↔ AxiomSplitWith (fun _ _ x => x) R :=
  Iff.rfl

/-- **(P2) for weighted players**: strictly increasing in the value of one entry, the weights
fixed; continuous in it.  In a formula: `R((w, x) ::ₘ r, v)`, `R((w, y) ::ₘ r, v')` and `x < y` give
`v < v'`; and if `R((w, x) ::ₘ r, v)`, then for every `ε > 0` there is `δ > 0` such that
`R((w, y) ::ₘ r, v')` with `|y − x| < δ` gives `|v' − v| < ε`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `R`: the realised relation between weighted profiles (multisets of pairs (weight, value)) and
  aggregates

The result is that proposition. -/
def AxiomP2 (R : Multiset (K × K) → K → Prop) : Prop :=
  (∀ (r : Multiset (K × K)) (w x y v v' : K), R ((w, x) ::ₘ r) v → R ((w, y) ::ₘ r) v' →
    x < y → v < v') ∧
  (∀ (r : Multiset (K × K)) (w x v : K), R ((w, x) ::ₘ r) v → ∀ ε : K, 0 < ε → ∃ δ : K, 0 < δ ∧
    ∀ (y v' : K), R ((w, y) ::ₘ r) v' → |y - x| < δ → |v' - v| < ε)

/-- **(P3a) for weighted players**: in two profiles of the same size with a common entry
`(w, z)`, replacing `z` by `z'` in both keeps the ordering.  In a formula: for `|r₁| = |r₂|`, the
aggregates `v₁, v₂` of `(w, z) ::ₘ r₁`, `(w, z) ::ₘ r₂` and `v₁', v₂'` of `(w, z') ::ₘ r₁`,
`(w, z') ::ₘ r₂` satisfy `v₁ < v₂ ↔ v₁' < v₂'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `R`: the realised relation between weighted profiles (multisets of pairs (weight, value)) and
  aggregates

The result is that proposition. -/
def AxiomP3a (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (r₁ r₂ : Multiset (K × K)) (w z z' v₁ v₂ v₁' v₂' : K), Multiset.card r₁ = Multiset.card r₂ →
    R ((w, z) ::ₘ r₁) v₁ → R ((w, z) ::ₘ r₂) v₂ → R ((w, z') ::ₘ r₁) v₁' →
    R ((w, z') ::ₘ r₂) v₂' → (v₁ < v₂ ↔ v₁' < v₂')

/-- **(P3b) for weighted players**: as (P3a), for profiles of any sizes

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `R`: the realised relation between weighted profiles (multisets of pairs (weight, value)) and
  aggregates

The result is that proposition. -/
def AxiomP3b (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (r₁ r₂ : Multiset (K × K)) (w z z' v₁ v₂ v₁' v₂' : K),
    R ((w, z) ::ₘ r₁) v₁ → R ((w, z) ::ₘ r₂) v₂ → R ((w, z') ::ₘ r₁) v₁' →
    R ((w, z') ::ₘ r₂) v₂' → (v₁ < v₂ ↔ v₁' < v₂')

/-- **(P4b) for weighted players**: a further entry `(w, y)` changes the aggregate by less than
`ε` once `y` is large enough; the bound may depend on the weight.  In a formula: if `R m v` and
`w > 0`, then for every `ε > 0` there is `B` such that `R((w, y) ::ₘ m, v')` with `y > B` gives
`|v' − v| < ε`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `R`: the realised relation between weighted profiles (multisets of pairs (weight, value)) and
  aggregates

The result is that proposition. -/
def AxiomP4b (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (m : Multiset (K × K)) (v w : K), R m v → 0 < w → ∀ ε : K, 0 < ε → ∃ B : K,
    ∀ (y v' : K), R ((w, y) ::ₘ m) v' → B < y → |v' - v| < ε

/-- **(P5e) for weighted players**: shifting every value by `δ < 0`, the weights fixed, keeps the
ordering of two aggregates.  In a formula: for `δ < 0`, `R m v`, `R m' v'` and `v < v'`, the
aggregates `u`, `u'` of `m`, `m'` with every value shifted by `δ` satisfy `u < u'`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `R`: the realised relation between weighted profiles (multisets of pairs (weight, value)) and
  aggregates

The result is that proposition. -/
def AxiomP5e (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (m m' : Multiset (K × K)) (δ v v' u u' : K), δ < 0 → R m v → R m' v' →
    R (m.map fun p => (p.1, p.2 + δ)) u → R (m'.map fun p => (p.1, p.2 + δ)) u' →
    v < v' → u < u'

/-- **(P6a) for weighted players**: a transfer of `δ` from an entry with the value `x` to one with
the value `y < x` and the same weight, such that still `x − δ ≥ y + δ`, increases the
aggregate.  In a formula: for `y < x`, `δ > 0`, `y + δ ≤ x − δ`: the aggregate of
`(w, x) ::ₘ (w, y) ::ₘ r` is below that of `(w, x − δ) ::ₘ (w, y + δ) ::ₘ r`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `R`: the realised relation between weighted profiles (multisets of pairs (weight, value)) and
  aggregates

The result is that proposition. -/
def AxiomP6a (R : Multiset (K × K) → K → Prop) : Prop :=
  ∀ (r : Multiset (K × K)) (w x y δ v₁ v₂ : K), y < x → 0 < δ → y + δ ≤ x - δ →
    R ((w, x) ::ₘ (w, y) ::ₘ r) v₁ → R ((w, x - δ) ::ₘ (w, y + δ) ::ₘ r) v₂ → v₁ < v₂

/-- **(P7a) for weighted players**: there are `x₁ < x₂`, the same for all weights and all other
entries, such that for no `x₃ > x₂` the aggregate rises when, of two entries of equal weight with
the value `x₂`, one goes down to `x₁` and the other up to `x₃`.  In a formula:
`∃ x₁ < x₂, ∀ w, ∀ x₃ > x₂, ∀ r`, the aggregate of `(w, x₁) ::ₘ (w, x₃) ::ₘ r` is not above that of
`(w, x₂) ::ₘ (w, x₂) ::ₘ r`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `R`: the realised relation between weighted profiles (multisets of pairs (weight, value)) and
  aggregates

The result is that proposition. -/
def AxiomP7a (R : Multiset (K × K) → K → Prop) : Prop :=
  ∃ x₁ x₂ : K, x₁ < x₂ ∧ ∀ (w x₃ : K) (r : Multiset (K × K)) (v v' : K), x₂ < x₃ →
    R ((w, x₂) ::ₘ (w, x₂) ::ₘ r) v → R ((w, x₁) ::ₘ (w, x₃) ::ₘ r) v' → ¬ v < v'

end Profiles

/-! ### Readings on models -/

section Models

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **(P0a) for weighted players**: two situations with the same number of humans, the same
counted humans and the same weights, in which every counted human has the same individual power,
have the same aggregate.  In a formula: `I_h(s) = I'_h(s')` for all `h ∈ who` gives
`P_wt(s) = P'_wt(s')`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the weighted object of present aggregate power
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP0a (I : RoundIPObject K) (P : RoundWPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (s : St) {St' Ar' Ah' Γ' : Type} (M' : RoundModel n St' Ar' Ah' Γ' K)
    (πr' : St' → FinDist K Ar') (s' : St') (wt : Fin n → K) (who : List (Fin n)),
    Adm 𝒟 M πr → Adm 𝒟 M' πr' → WeightsOK wt → who.Nodup → who ≠ [] →
    (∀ h ∈ who, I.val M πr h s = I.val M' πr' h s') →
    P.val M πr wt who s = P.val M' πr' wt who s'

/-- **(P8b) for weighted players**: one counted player, of any weight; for the product of two
models with the same weights, the aggregate of the product is the sum of the aggregates.  In a
formula: `P^{M₁×M₂}_wt([h], (s₁, s₂)) = P^{M₁}_wt([h], s₁) + P^{M₂}_wt([h], s₂)` when
`SameHorizon M₁ M₂ s₁ s₂`.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `P`: the weighted object of present aggregate power
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def AxiomP8b (P : RoundWPPObject K) (𝒟 : RoundDomain K) : Prop :=
  ∀ {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    (M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ K) (π₁ : St₁ → FinDist K Ar₁)
    (M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ K) (π₂ : St₂ → FinDist K Ar₂) (wt : Fin n → K) (h : Fin n)
    (s₁ : St₁) (s₂ : St₂),
    Adm 𝒟 M₁ π₁ → Adm 𝒟 M₂ π₂ → 𝒟 (M₁.prod M₂) → WeightsOK wt → SameHorizon M₁ M₂ s₁ s₂ →
    P.val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) wt [h] (s₁, s₂)
      = P.val M₁ π₁ wt [h] s₁ + P.val M₂ π₂ wt [h] s₂

end Models

/-! ### The unweighted case -/

section Unit

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- a realised profile of the unweighted object is a realised weighted profile with the
weights 1

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the weighted object of present aggregate power
* `𝒟`: the domain, a class of models of the Round domain
* `m`: the profile of individual powers
* `v`: the aggregate
* `h`: `(m, v)` is realised for the unweighted object `P.atUnit`

The result: `WPPAt I P 𝒟 (m.map (1, ·)) v`. -/
theorem ppAt_atUnit {I : RoundIPObject K} {P : RoundWPPObject K} {𝒟 : RoundDomain K}
    {m : Multiset K} {v : K} (h : PPAt I P.atUnit 𝒟 m v) :
    WPPAt I P 𝒟 (m.map fun x => ((1 : K), x)) v := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, hA, hnd, hne, hm, hv⟩ := h
  refine ⟨n, St, Ar, Ah, Γ, M, πr, fun _ => 1, who, s, hA, fun _ => one_pos, hnd, hne, ?_, hv⟩
  rw [← hm]
  simp only [wProfile, ipProfile, Multiset.map_coe, List.map_map]
  rfl

/-- **the weighted (P1a) gives (P1a) for the unweighted object**

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `I`: the object of individual power on the Round domain
* `P`: the weighted object of present aggregate power
* `𝒟`: the domain, a class of models of the Round domain
* `h`: the weighted (P1a) holds for the relation `WPPAt I P 𝒟`

The result: (P1a) of level P for `I`, `P.atUnit` and `𝒟`. -/
theorem axiomP1a_atUnit {I : RoundIPObject K} {P : RoundWPPObject K} {𝒟 : RoundDomain K}
    (h : AxiomP1a (WPPAt I P 𝒟)) : SafeAgents.AxiomP1a I P.atUnit 𝒟 :=
  fun _ _ _ hv hv' => h _ _ _ (ppAt_atUnit hv) (ppAt_atUnit hv')

end Unit

end Weighted

end SafeAgents
