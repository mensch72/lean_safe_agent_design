import Trial.Mind.Belief

/-!
# Trial: model codes (plan task 2.6)

The specification is `notes/mind.md`, Sections 1.2 and 3.  Nothing here changes the core or
another trial file.

* **The code and its meaning** (L6).  `CodeSpec` (one signature and one state type for all
  codes) and `CodeSpec.Bundled` (a `FinModel` per code, in `Type 1`); two universe checks.
* **Where the code lives** (L2).  `Learner`, `withCode`, `withCode_codeOf`; `reachableCodes`,
  `mem_reachableCodes`.
* **Counts.**  `Counts`, `Counts.learn`; `predictive`, `predictive_isProb`; `urnSpec`; the model
  given ϑ with independent readings (`iidWorld`) and `gridFilter`, `gridFilter_isBayes`
  (through `bayesStep_iid`), and a kernel check of it.
* **Codes of codes** (HX-4).  `Refers`, `RefersBelow`, `evalInner`, `evalInner_eq`,
  `refers_irrefl_of_wf`; `refers_of_start`; `SelfModel`; the reference of `urnSpec` to itself.

A learning update is a parameter, as the updating rule of `Trial/Mind/Belief.lean` is: a
`Learner` with a meaning of its codes is a `Filter` (`Learner.withMeaning`), to which the
candidate axioms of that file apply through `Filter.Implements` and `Filter.IsBayes`.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω Mem C Θ Y : Type}

/-! ### The code and its meaning -/

/-- **a meaning map** for a type `C` of codes: one signature and one state type for all codes.
Mathematically a map `c ↦ G_c` from codes to event game forms over the fixed `S` and `X`.

* `C`: the codes (descriptions of models, for example held in a state)
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times shared
  by the meanings of all codes

The result is the type of such maps. -/
structure CodeSpec (C : Type) (S : GameSig) (X K D : Type) where
  /-- the meaning of a code -/
  mean : C → EventGameForm S X K D

/-- a signature, a state type and a form in one record: a finite model with its own types.

* `K`: the scalars of the form
* `D`: the laws of waiting times of the form (default `WaitLaw K`)

The result is a type in `Type 1`, since it holds a signature and a state type. -/
structure FinModel (K : Type) (D : Type := WaitLaw K) : Type 1 where
  /-- the signature -/
  S : GameSig
  /-- the state type -/
  X : Type
  /-- the form -/
  G : EventGameForm S X K D

/-- **a meaning map with a signature and a state type per code**: `c ↦ (S_c, X_c, G_c)`.

* `C`: the codes
* `K`: the scalars of the meanings
* `D`: the laws of waiting times of the meanings (default `WaitLaw K`)

The result is a type in `Type 1`. -/
structure CodeSpec.Bundled (C K : Type) (D : Type := WaitLaw K) : Type 1 where
  /-- the meaning of a code -/
  mean : C → FinModel K D

/-- a state type that holds a code of a bundled meaning map stays in `Type` (a universe check).

* `C`, `K`: the codes and the scalars of the bundled map
* `_cs`: a bundled meaning map (unused: only its codes are held)
* `X`: the other components of the state

The result is the type `X × C`, in `Type`. -/
example (C K : Type) (_cs : CodeSpec.Bundled C K) (X : Type) : Type := X × C

/-- a meaning map whose inner states hold codes stays in `Type` (a universe check).

* `C`: the codes
* `S`, `X`, `K`, `D`: the signature, the other components of the states, the scalars and the
  laws of waiting times

The result is the type `CodeSpec C S (X × C) K D`, in `Type`. -/
example (C : Type) (S : GameSig) (X K D : Type) : Type := CodeSpec C S (X × C) K D

/-! ### Where the code lives -/

/-- **a learning update** of codes by readings: a map `C × Ω → C`.

* `Ω`: the readings
* `C`: the codes

The result is the type of such updates. -/
structure Learner (Ω C : Type) where
  /-- the code after a reading: `learn c ω` is the code `c` updated by the reading `ω` -/
  learn : C → Ω → C

/-- a learner whose codes have a meaning: a filter, with the codes as its memories.

* `K`: the scalars of the beliefs
* `Ω`, `C`: the readings and the codes
* `Y`: the states that the beliefs are about
* `L`: the learning update, the filter's update
* `bel`: the meaning of each code, a belief (a weighted list of states)

The result is the filter `⟨bel, L.learn⟩`. -/
def Learner.withMeaning (L : Learner Ω C) (bel : C → FinDist K Y) : Filter Ω C K Y :=
  ⟨bel, L.learn⟩

/-- **the form with a memory and a code**: `withMind` with the memory `Mem × C`; at each landing
the memory is updated by `upd` and the code by `L`, both with the reading of `see`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memory beside the code
* `C`: the codes
* `G`: the form that is augmented
* `see`: the sensor, the reading of each move
* `upd`: the update of the memory by a reading
* `L`: the learning update of the code

The result is a form on the states `X × (Mem × C)`. -/
def withCode (G : EventGameForm S X K D) (see : Sensor S X Ω) (upd : Mem → Ω → Mem)
    (L : Learner Ω C) : EventGameForm S (X × (Mem × C)) K D :=
  withMind G see fun μc ω => (upd μc.1 ω, L.learn μc.2 ω)

/-- the code component is a memory with the learning update.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`, `Mem`, `C`: the readings, the memory and the codes
* `[Zero K]`: the 0 of the weights (for which moves are moves, `IsMove`)
* `G`: the form
* `see`: the sensor
* `upd`: the update of the memory
* `L`: the learning update

The result is `MemoryOf` for the code `z.2.2` of the form with a code, with the update
`L.learn` and the sensor read on the first component. -/
theorem withCode_codeOf [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) (L : Learner Ω C) :
    MemoryOf (withCode G see upd L) (see.comap Prod.fst) (fun z => z.2.2) L.learn := by
  intro m hm
  obtain ⟨h1, h2⟩ := withMind_memoryOf G see _ m hm
  exact ⟨congrArg Prod.snd h1, by show m.dst.2.2 = _; rw [h2]⟩

/-- the memory component is a memory with its update.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`, `Mem`, `C`: the readings, the memory and the codes
* `[Zero K]`: the 0 of the weights (for `IsMove`)
* `G`: the form
* `see`: the sensor
* `upd`: the update of the memory
* `L`: the learning update

The result is `MemoryOf` for the memory `z.2.1` of the form with a code, with the update `upd`. -/
theorem withCode_memOf [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) (L : Learner Ω C) :
    MemoryOf (withCode G see upd L) (see.comap Prod.fst) (fun z => z.2.1) upd := by
  intro m hm
  obtain ⟨h1, h2⟩ := withMind_memoryOf G see _ m hm
  exact ⟨congrArg Prod.fst h1, by show m.dst.2.1 = _; rw [h2]⟩

/-- **the reachable codes**: a finite list, for every learning update: the codes read at the
states reachable from `x₀` (`reachableStates`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `C`: the codes
* `[Zero K]`, `[DecidableEq K]`, `[DecidableEq X]`: the search of the reachable states
* `G`: the form
* `x₀`: the start state
* `codeOf`: the code held in each state

The result is a list of codes. -/
def reachableCodes [Zero K] [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K D) (x₀ : X)
    (codeOf : X → C) : List C :=
  (G.reachableStates x₀).map codeOf

/-- every state reachable from `x₀` has its code in `reachableCodes`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `C`: the codes
* `[Zero K]`, `[DecidableEq K]`, `[DecidableEq X]`: as in `reachableCodes`
* `G`: the form
* `hG`: the rank law of `G` (every move lowers the rank), so the search is complete
* `x₀`: the start state
* `codeOf`: the code held in each state
* `y`: the reachable state
* `hy`: `y` is reached from `x₀` by moves (`ReflTransGen G.Succ`)

The result is `codeOf y ∈ reachableCodes G x₀ codeOf`. -/
theorem mem_reachableCodes [Zero K] [DecidableEq K] [DecidableEq X]
    {G : EventGameForm S X K D} (hG : G.RankLaw) (x₀ : X) (codeOf : X → C) (y : X)
    (hy : Relation.ReflTransGen G.Succ x₀ y) : codeOf y ∈ reachableCodes G x₀ codeOf :=
  List.mem_map.2 ⟨y, (mem_reachableStates hG x₀ y).2 hy, rfl⟩

/-! ### Counts -/

/-- **counts**: the multiset of the readings so far (`count ω` is how often `ω` was read).

* `Ω`: the readings

The result is the type `Multiset Ω`. -/
abbrev Counts (Ω : Type) : Type := Multiset Ω

/-- the learning update of counts: add the reading, `c ↦ ω ::ₘ c`.

* `Ω`: the readings

The result is a learner on the codes `Counts Ω`. -/
def Counts.learn : Learner Ω (Counts Ω) := ⟨fun c ω => ω ::ₘ c⟩

/-- **the predictive law of a count**: the weight (α ω + count ω) / (Σ α + |c|) at every listed
reading (a Dirichlet–multinomial, or Pólya urn, predictive law with the pseudo-counts `α`).

* `K`: the scalars of the weights
* `Ω`: the readings
* `[DivisionRing K]`: the division
* `[DecidableEq Ω]`: to count a reading in `c`
* `obs`: the listed readings, the support of the law
* `α`: the prior pseudo-count of each reading
* `c`: the count, the readings so far

The result is a weighted list on `obs`, one entry per listed reading. -/
def predictive [DivisionRing K] [DecidableEq Ω] (obs : List Ω) (α : Ω → ℕ) (c : Counts Ω) :
    FinDist K Ω :=
  FinDist.ofFn obs fun ω =>
    ((α ω + c.count ω : ℕ) : K) / (((obs.map α).sum + Multiset.card c : ℕ) : K)

/-- with the pseudo-counts 1 and the count `{true, true, false}`, the weights are `3/5` and `2/5`.
It has no parameters; the result is the equation of the entries, by kernel evaluation. -/
example : (predictive (K := ℚ) [true, false] (fun _ => 1)
    ({true, true, false} : Counts Bool)).entries = [(true, 3 / 5), (false, 2 / 5)] := by
  decide +kernel

/-- **the predictive law is a probability** where Σ α + |c| is not 0, the listed readings have
no repetitions, and every counted reading is listed.

* `K`: the scalars
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq Ω]`: to count a reading
* `obs`: the listed readings
* `α`: the pseudo-counts
* `c`: the count
* `hobs`: `obs` has no repetitions
* `hc`: every reading counted in `c` is in `obs`
* `hne`: the total `∑ α + |c|` is not 0 in `K`

The result is `IsProb` for `predictive obs α c`: weights `≥ 0` with sum 1. -/
theorem predictive_isProb [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq Ω]
    (obs : List Ω) (α : Ω → ℕ) (c : Counts Ω) (hobs : obs.Nodup) (hc : ∀ ω ∈ c, ω ∈ obs)
    (hne : (((obs.map α).sum + Multiset.card c : ℕ) : K) ≠ 0) :
    (predictive obs α c : FinDist K Ω).IsProb := by
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hp
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hcount : (obs.map fun ω => c.count ω).sum = Multiset.card c := by
      rw [← List.sum_toFinset _ hobs]
      exact Multiset.sum_count_eq_card fun a ha => List.mem_toFinset.2 (hc a ha)
    have hsum : (obs.map fun ω => α ω + c.count ω).sum = (obs.map α).sum + Multiset.card c := by
      rw [List.sum_map_add, hcount]
    have hcast : (obs.map fun ω => ((α ω + c.count ω : ℕ) : K)).sum
        = (((obs.map fun ω => α ω + c.count ω).sum : ℕ) : K) := by
      rw [Nat.cast_list_sum, List.map_map]; rfl
    simp only [predictive, FinDist.ofFn, FinDist.mass, List.map_map, Function.comp_def,
      div_eq_mul_inv]
    rw [List.sum_map_mul_right, hcast, hsum, mul_inv_cancel₀ hne]

/-! ### Independent readings given a hypothesis -/

/-- chance owns every event type; the readings are the event types; one information state, one
action.

* `Ω`: the readings, which are the event types
* `[DecidableEq Ω]`: equality of readings (not read by the signature)

The result is the signature with one mover (chance), the event types `Ω`, one information state
and one action. -/
@[reducible] def iidSig (Ω : Type) [DecidableEq Ω] : GameSig where
  M := Unit
  E := Ω
  B := Unit
  A := Unit
  kind := fun _ => .chance
  owner := fun _ => ()
  menu := fun _ _ => [()]

/-- **the model given ϑ**: states (ϑ, readings left); every reading is drawn by chance with the
weights `lik ϑ` on the listed readings.  The state `(ϑ, k)` has `k` readings left; at
`(ϑ, k + 1)` each `ω ∈ obs` is drawn with the weight `lik ϑ ω` and lands at `(ϑ, k)`; `(ϑ, 0)` is
terminal.  Every move takes the time 1 and is a waypoint; the rank is `k`.

* `K`: the scalars
* `Ω`: the readings
* `Θ`: the hypotheses ϑ, which never change
* `[Semiring K]`: the weights
* `[DecidableEq Ω]`: as `iidSig` asks
* `obs`: the listed readings
* `lik`: the likelihood `lik ϑ ω` of the reading `ω` under ϑ

The result is a form over `iidSig Ω` on the states `Θ × ℕ`. -/
def iidWorld [Semiring K] [DecidableEq Ω] (obs : List Ω) (lik : Θ → Ω → K) :
    EventGameForm (iidSig Ω) (Θ × ℕ) K where
  info := fun _ _ => ()
  pre := fun
    | (θ, k + 1) => ⟨obs.map fun ω => ((ω, (θ, k + 1)), lik θ ω)⟩
    | (_, 0) => ⟨[]⟩
  land := fun _ y _ =>
    match y with
    | (θ, k + 1) => FinDist.pure (θ, k)
    | (_, 0) => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun y => y.2

/-- the sensor: the event type (the reading drawn is the reading perceived).

* `Ω`, `Θ`: the readings and the hypotheses
* `[DecidableEq Ω]`: as `iidSig` asks

The result is a sensor of `iidSig Ω` on the states `Θ × ℕ`. -/
def iidSees [DecidableEq Ω] : Sensor (iidSig Ω) (Θ × ℕ) Ω := fun e _ _ _ => e

/-- the policy: the one action, with probability 1.

* `K`, `Ω`: the scalars and the readings
* `[Semiring K]`: the weight 1
* `[DecidableEq Ω]`: as `iidSig` asks
* `X`: the states (any)

The result is a state policy of `iidSig Ω`. -/
def iidChance [Semiring K] [DecidableEq Ω] {X : Type} : StatePolicy (iidSig Ω) X K :=
  fun _ _ => FinDist.pure ()

/-- the likelihood of a count under ϑ: `∏_{ω ∈ c} lik ϑ ω`, with multiplicity.

* `K`, `Ω`, `Θ`: the scalars, the readings and the hypotheses
* `[CommMonoid K]`: the product
* `lik`: the likelihood of each reading under each hypothesis
* `θ`: the hypothesis
* `c`: the count

The result is a scalar. -/
def countLik [CommMonoid K] (lik : Θ → Ω → K) (θ : Θ) (c : Counts Ω) : K := (c.map (lik θ)).prod

/-- **counts as the memory of a filter** for a finite list of hypotheses with prior weights `w`:
the meaning of a count is the prior reweighted by the likelihood of the count, on the states with
n − |c| readings left.  The belief of `c` is the normalisation of
`∑_{ϑ ∈ hyps} w(ϑ) · ∏_{ω ∈ c} lik ϑ ω · δ_{(ϑ, n − |c|)}`.

* `K`, `Ω`, `Θ`: the scalars, the readings and the hypotheses
* `[Field K]`: the normalisation
* `hyps`: the listed hypotheses
* `w`: the prior weight of each hypothesis
* `lik`: the likelihood of each reading under each hypothesis
* `n`: the number of readings in all

The result is a filter with the counts as memories and beliefs on `Θ × ℕ`. -/
def gridFilter [Field K] (hyps : List Θ) (w : Θ → K) (lik : Θ → Ω → K) (n : ℕ) :
    Filter Ω (Counts Ω) K (Θ × ℕ) :=
  Counts.learn.withMeaning fun c =>
    normalise ⟨hyps.map fun θ => ((θ, n - Multiset.card c), w θ * countLik lik θ c)⟩

/-- the denotation of a concatenation of lists is the sum of the denotations.

* `K`: the scalars
* `α`, `β`: the points of the weighted lists and the index of the concatenation
* `[Semiring K]`: the sum of the measures
* `l`: the list of indices
* `f`: the weighted list of each index

The result is `toFinsupp ⟨l.flatMap f⟩ = ∑_{b ∈ l} toFinsupp ⟨f b⟩`. -/
theorem toFinsupp_flatMap {α β : Type} [Semiring K] (l : List β) (f : β → List (α × K)) :
    (⟨l.flatMap f⟩ : FinDist K α).toFinsupp
      = (l.map fun b => (⟨f b⟩ : FinDist K α).toFinsupp).sum := by
  induction l with
  | nil => simp [FinDist.toFinsupp, FinDist.expect]
  | cons b l ih =>
    rw [List.flatMap_cons, show (⟨f b ++ l.flatMap f⟩ : FinDist K α)
      = FinDist.add ⟨f b⟩ ⟨l.flatMap f⟩ from rfl, FinDist.toFinsupp_add, ih, List.map_cons,
      List.sum_cons]

/-- the denotation of a one-entry list is a point mass with that weight.

* `K`, `α`: the scalars and the points
* `[Semiring K]`: the arithmetic of `toFinsupp`
* `a`: the point
* `v`: its weight

The result is `toFinsupp ⟨[(a, v)]⟩ = v δ_a` (`Finsupp.single a v`). -/
theorem toFinsupp_single {α : Type} [Semiring K] (a : α) (v : K) :
    (⟨[(a, v)]⟩ : FinDist K α).toFinsupp = Finsupp.single a v := by
  simp [FinDist.toFinsupp, FinDist.expect]

/-- the denotation of the empty list is the zero measure.

* `K`, `α`: the scalars and the points
* `[Semiring K]`: the arithmetic of `toFinsupp`

The result is `toFinsupp ⟨[]⟩ = 0`. -/
theorem toFinsupp_nil {α : Type} [Semiring K] : (⟨[]⟩ : FinDist K α).toFinsupp = 0 := by
  simp [FinDist.toFinsupp, FinDist.expect]

/-- the denotation of a mapped list is the sum of its point masses.

* `K`: the scalars
* `α`, `β`: the points and the index
* `[Semiring K]`: the sum of the measures
* `l`: the list of indices
* `g`: the entry (point, weight) of each index

The result is `toFinsupp ⟨l.map g⟩ = ∑_{b ∈ l} (g b).2 δ_{(g b).1}`. -/
theorem toFinsupp_mapList {α β : Type} [Semiring K] (l : List β) (g : β → α × K) :
    (⟨l.map g⟩ : FinDist K α).toFinsupp
      = (l.map fun b => Finsupp.single (g b).1 (g b).2).sum := by
  induction l with
  | nil => exact toFinsupp_nil
  | cons b l ih =>
    rw [List.map_cons, show (⟨g b :: l.map g⟩ : FinDist K α) = FinDist.add ⟨[g b]⟩ ⟨l.map g⟩
      from rfl, FinDist.toFinsupp_add, ih, toFinsupp_single, List.map_cons, List.sum_cons]

/-- a sum of `v` at the occurrences of `a` is the number of occurrences times `v`.

* `α`: the elements of the list
* `β`: the values summed
* `[AddCommMonoid β]`: the sum
* `[DecidableEq α]`: the test `x = a`
* `l`: the list
* `a`: the element counted
* `v`: the value at each occurrence

The result is `∑_{x ∈ l} [x = a] v = (count a l) • v`. -/
theorem sum_map_ite_eq {α β : Type} [AddCommMonoid β] [DecidableEq α] (l : List α) (a : α) (v : β) :
    (l.map fun x => if x = a then v else 0).sum = l.count a • v := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases h : x = a
    · subst h; simp [add_smul, add_comm]
    · simp [h]

/-- one step of `bayes` on the model given ϑ, from a reweighted prior with `n − |c|` readings
left: the count gains the reading, scaled by its number of occurrences in the list (and 0 once
no reading is left).

* `K`, `Ω`, `Θ`: the scalars, the readings and the hypotheses
* `[Field K]`, `[DecidableEq Ω]`: the arithmetic, and the test of the reading
* `hyps`: the listed hypotheses
* `w`: the prior weights
* `lik`: the likelihood of each reading under each hypothesis
* `n`: the number of readings in all
* `obs`: the listed readings of the model
* `c`: the count so far
* `ω`: the new reading

The result is the equation: `bayesStep` of the reweighted prior of `c` at `ω` is
`[|c| < n] · count ω obs` times the reweighted prior of `ω ::ₘ c`. -/
theorem bayesStep_iid [Field K] [DecidableEq Ω] (hyps : List Θ) (w : Θ → K) (lik : Θ → Ω → K)
    (n : ℕ) (obs : List Ω) (c : Counts Ω) (ω : Ω) :
    (bayesStep (iidWorld obs lik) iidChance iidSees
      (⟨hyps.map fun θ => ((θ, n - Multiset.card c), w θ * countLik lik θ c)⟩ :
        FinDist K (Θ × ℕ)) ω).toFinsupp
    = (if Multiset.card c < n then (obs.count ω : K) else 0) •
      (⟨hyps.map fun θ => ((θ, n - Multiset.card (ω ::ₘ c)), w θ * countLik lik θ (ω ::ₘ c))⟩ :
        FinDist K (Θ × ℕ)).toFinsupp := by
  by_cases hc : Multiset.card c < n
  · obtain ⟨k, hk⟩ : ∃ k, n - Multiset.card c = k + 1 := ⟨n - Multiset.card c - 1, by omega⟩
    have hk' : n - Multiset.card (ω ::ₘ c) = k := by rw [Multiset.card_cons]; omega
    simp only [bayesStep, FinDist.bind, FinDist.filter, FinDist.map, moveLaw, iidWorld, hk, hk',
      List.flatMap_map, List.filter_flatMap, List.map_flatMap, List.filter_map, List.map_map,
      Function.comp_def, iidChance, FinDist.pure, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Sensor.ofMove, iidSees, hc, ↓reduceIte]
    rw [toFinsupp_flatMap, toFinsupp_mapList, List.smul_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro θ _
    rw [toFinsupp_flatMap, List.map_congr_left (g := fun a =>
      if a = ω then Finsupp.single (θ, k) (w θ * countLik lik θ c * lik θ ω) else 0),
      sum_map_ite_eq]
    · rw [Function.comp_apply, ← Nat.cast_smul_eq_nsmul K, Finsupp.smul_single,
        Finsupp.smul_single]
      congr 1
      simp only [countLik, Multiset.map_cons, Multiset.prod_cons, smul_eq_mul]
      ring
    · intro a _
      by_cases h : a = ω
      · subst h
        simp [toFinsupp_single]
      · simp [h, toFinsupp_nil]
  · have hk : n - Multiset.card c = 0 := by omega
    simp only [bayesStep, FinDist.bind, FinDist.filter, FinDist.map, moveLaw, iidWorld, hk,
      List.flatMap_map, List.filter_flatMap, List.map_flatMap, List.map_map,
      Function.comp_def, iidChance, FinDist.pure, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Sensor.ofMove, iidSees, hc, ↓reduceIte, zero_smul]
    rw [toFinsupp_flatMap]
    simp [toFinsupp_nil]
/-- reweighting by a constant multiplies the measure by it.

* `K`: the scalars
* `[CommSemiring K]`: the product, commutative
* `α`: the points
* `d`: the weighted list
* `c`: the constant weight

The result is `toFinsupp (d.reweight (fun _ => c)) = c • toFinsupp d`. -/
theorem toFinsupp_reweight_const [CommSemiring K] {α : Type} (d : FinDist K α) (c : K) :
    (d.reweight fun _ => c).toFinsupp = c • d.toFinsupp := by
  classical
  ext x
  rw [FinDist.toFinsupp_apply, FD.weight_reweight_const, Finsupp.smul_apply,
    FinDist.toFinsupp_apply, smul_eq_mul, mul_comm]

/-- a normalisation is a posterior of every multiple: `normalise d` is a posterior of `s • d`
(`IsPosteriorOf b j`: `b(x) · mass j = j(x)` for every `x`).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `α`: the points
* `d`: the weighted list
* `hd`: `d` has no negative weight
* `s`: the multiple

The result is `IsPosteriorOf (normalise d) (s • d)`, as measures. -/
theorem isPosteriorOf_normalise_smul [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : Type} {d : FinDist K α} (hd : d.NonNeg) (s : K) :
    IsPosteriorOf (normalise d).toFinsupp (s • d.toFinsupp) := by
  intro x
  by_cases hm : d.mass = 0
  · rw [toFinsupp_eq_zero_of_mass_zero hd hm]
    simp [Meas.mass]
  · rw [normalise_toFinsupp, mass_smul, FinDist.mass_toFinsupp, Finsupp.smul_apply,
      Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp

/-- **the counts are `IsBayes`** for the model given ϑ (the model after the root; the root
gives the start belief, `fwd_withRoot`).

* `K`, `Ω`, `Θ`: the scalars, the readings and the hypotheses
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq Ω]`: the test of the reading
* `hyps`: the listed hypotheses
* `w`: the prior weights
* `lik`: the likelihood of each reading under each hypothesis
* `n`: the number of readings in all
* `obs`: the listed readings of the model
* `hw`: the prior weights are not negative
* `hlik`: the likelihoods are not negative

The result is `IsBayes` of `gridFilter hyps w lik n` for `iidWorld obs lik` under `iidChance`
and `iidSees`. -/
theorem gridFilter_isBayes [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq Ω]
    (hyps : List Θ) (w : Θ → K) (lik : Θ → Ω → K) (n : ℕ) (obs : List Ω) (hw : ∀ θ, 0 ≤ w θ)
    (hlik : ∀ θ ω, 0 ≤ lik θ ω) :
    (gridFilter hyps w lik n).IsBayes (iidWorld obs lik) iidChance iidSees := by
  intro c ω
  have hnn : ∀ c' : Counts Ω, (⟨hyps.map fun θ => ((θ, n - Multiset.card c'),
      w θ * countLik lik θ c')⟩ : FinDist K (Θ × ℕ)).NonNeg := by
    intro c' p hp
    obtain ⟨θ, -, rfl⟩ := List.mem_map.1 hp
    exact mul_nonneg (hw θ) (Multiset.prod_nonneg fun a ha => by
      obtain ⟨ω', -, rfl⟩ := Multiset.mem_map.1 ha
      exact hlik θ ω')
  show IsPosteriorOf (normalise ⟨hyps.map fun θ => ((θ, n - Multiset.card (ω ::ₘ c)),
      w θ * countLik lik θ (ω ::ₘ c))⟩).toFinsupp (bayesStep (iidWorld obs lik) iidChance iidSees
      (normalise ⟨hyps.map fun θ => ((θ, n - Multiset.card c), w θ * countLik lik θ c)⟩)
      ω).toFinsupp
  simp only [normalise]
  rw [bayesStep_reweight_const, toFinsupp_reweight_const (bayesStep _ _ _ _ ω), bayesStep_iid,
    smul_smul]
  exact isPosteriorOf_normalise_smul (hnn _) _

/-- a check of `gridFilter_isBayes` by the kernel: three hypotheses, three readings, n = 2, at
every count of at most three readings.  It has no parameters; the result is that the Boolean
check `isPosteriorOfB` holds at the ten counts listed and the three readings. -/
example : let obs := [0, 1, 2]
    let lik : Fin 3 → Fin 3 → ℚ := fun θ ω => if θ = ω then 1 / 2 else 1 / 4
    let F := gridFilter [0, 1, 2] (fun θ => if θ = 0 then 1 / 2 else 1 / 4) lik 2
    let cs : List (Counts (Fin 3)) := [0, {0}, {1}, {2}, {0, 0}, {0, 1}, {1, 2}, {2, 2},
      {0, 1, 2}, {0, 0, 1}]
    (cs.all fun c => obs.all fun ω =>
      isPosteriorOfB (F.bel (F.upd c ω)) (bayesStep (iidWorld obs lik) iidChance iidSees
        (F.bel c) ω)) = true := by
  decide +kernel

/-- **the meaning of a count as an urn**: the remaining readings, at most `N` in all, are drawn
by chance with the predictive law of the current count, which the landing updates; the code is
read at the start state (c, N − |c|).  Every code has the same meaning: the state `(c, k)` has
the count `c` and `k` readings left; at `(c, k + 1)` the reading `ω` is drawn with the weight
`predictive obs α c ω` and lands at `(ω ::ₘ c, k)`.

* `K`, `Ω`: the scalars and the readings
* `[Field K]`, `[DecidableEq Ω]`: the predictive law
* `obs`: the listed readings
* `α`: the pseudo-counts

The result is a meaning map on the codes `Counts Ω`, on the states `Counts Ω × ℕ`. -/
def urnSpec [Field K] [DecidableEq Ω] (obs : List Ω) (α : Ω → ℕ) :
    CodeSpec (Counts Ω) (iidSig Ω) (Counts Ω × ℕ) K (WaitLaw K) where
  mean _ :=
    { info := fun _ _ => ()
      pre := fun
        | (c, k + 1) => (predictive obs α c).map fun ω => (ω, (c, k + 1))
        | (_, 0) => ⟨[]⟩
      land := fun e y _ =>
        match y with
        | (c, k + 1) => FinDist.pure (e ::ₘ c, k)
        | (_, 0) => ⟨[]⟩
      hold := fun _ => WaitLaw.fixed 1
      wp := fun _ _ => true
      rank := fun y => y.2 }

/-- the start state of the urn of a count, with at most `N` readings in all.

* `Ω`: the readings
* `N`: the number of readings in all
* `c`: the count

The result is the state `(c, N − |c|)`. -/
def urnStart (N : ℕ) (c : Counts Ω) : Counts Ω × ℕ := (c, N - Multiset.card c)

/-! ### Codes of codes (HX-4) -/

/-- **`c` refers to `c'`**: `codeOf` reads `c'` at a state reachable in the meaning of `c` from
its start state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  meanings
* `C`: the codes
* `[Zero K]`: the 0 of the weights (for the moves, `Succ`)
* `cs`: the meaning map
* `start`: the start state of the meaning of each code
* `codeOf`: the code held in each state
* `c`: the code whose meaning is searched
* `c'`: the code referred to

The result is the proposition: some state reachable in `cs.mean c` from `start c` holds `c'`. -/
def Refers [Zero K] (cs : CodeSpec C S X K D) (start : C → X) (codeOf : X → C) (c c' : C) :
    Prop :=
  ∃ x, Relation.ReflTransGen (cs.mean c).Succ (start c) x ∧ codeOf x = c'

/-- every code that `c` refers to is below `c` in `lt`.

**Beware**: `Refers` also counts the start state of a meaning.  If a model starts in the state that
holds its own code, the code refers to itself; and for a well-founded `lt` this proposition holds
only if there is no code at all (`isEmpty_of_refersBelow`, `Trial/Mind/CodeOrder.lean`).  The form
with content is `WellNested` of `RefersAfter` there, for review (HX-4).

* `S`, `X`, `K`, `D`: as in `Refers`
* `C`: the codes
* `[Zero K]`: as in `Refers`
* `cs`: the meaning map
* `start`: the start state of each code
* `codeOf`: the code held in each state
* `lt`: the order on the codes ("is below")

The result is the proposition: `Refers cs start codeOf c c'` implies `lt c' c`, for all `c`,
`c'`. -/
def RefersBelow [Zero K] (cs : CodeSpec C S X K D) (start : C → X) (codeOf : X → C)
    (lt : C → C → Prop) : Prop :=
  ∀ c c', Refers cs start codeOf c c' → lt c' c

/-- **a quantity of a code computed from the quantities of the codes below it**: well-founded
recursion, `q(c) = F(c, (c' ↦ q(c')) for c' below c)`.

* `C`: the codes
* `β`: the quantity
* `lt`: the order on the codes
* `wf`: `lt` is well founded
* `F`: the step: the quantity of `c` from the quantities of the codes below `c`

The result is the quantity of every code, a function `C → β`. -/
noncomputable def evalInner {β : Type} {lt : C → C → Prop} (wf : WellFounded lt)
    (F : (c : C) → ((c' : C) → lt c' c → β) → β) : C → β :=
  wf.fix F

/-- the defining equation of `evalInner`.

* `C`, `β`: the codes and the quantity
* `lt`: the order on the codes
* `wf`: `lt` is well founded
* `F`: the step of the recursion
* `c`: the code

The result is `evalInner wf F c = F c (fun c' _ => evalInner wf F c')`. -/
theorem evalInner_eq {β : Type} {lt : C → C → Prop} (wf : WellFounded lt)
    (F : (c : C) → ((c' : C) → lt c' c → β) → β) (c : C) :
    evalInner wf F c = F c fun c' _ => evalInner wf F c' :=
  wf.fix_eq F c

/-- a well-founded relation is irreflexive.

* `C`: the codes
* `lt`: the relation
* `wf`: `lt` is well founded
* `c`: the code

The result is `¬ lt c c`. -/
theorem not_rel_self_of_wf {lt : C → C → Prop} (wf : WellFounded lt) (c : C) : ¬ lt c c := by
  induction c using wf.induction with
  | _ c ih => exact fun h => ih c h h

/-- **under `RefersBelow lt` with `lt` well-founded, no code refers to itself**.

* `S`, `X`, `K`, `D`: as in `Refers`
* `C`: the codes
* `[Zero K]`: as in `Refers`
* `cs`: the meaning map
* `start`: the start state of each code
* `codeOf`: the code held in each state
* `lt`: the order on the codes
* `wf`: `lt` is well founded
* `h`: every code refers only to codes below it (`RefersBelow`)
* `c`: the code

The result is `¬ Refers cs start codeOf c c`. -/
theorem refers_irrefl_of_wf [Zero K] {cs : CodeSpec C S X K D} {start : C → X}
    {codeOf : X → C} {lt : C → C → Prop} (wf : WellFounded lt)
    (h : RefersBelow cs start codeOf lt) (c : C) : ¬ Refers cs start codeOf c c :=
  fun hc => not_rel_self_of_wf wf c (h c c hc)

/-- a code read at its own start state refers to itself (reachability includes the start).

* `S`, `X`, `K`, `D`: as in `Refers`
* `C`: the codes
* `[Zero K]`: as in `Refers`
* `cs`: the meaning map
* `start`: the start state of each code
* `codeOf`: the code held in each state
* `c`: the code
* `h`: the start state of `c` holds `c`

The result is `Refers cs start codeOf c c`. -/
theorem refers_of_start [Zero K] (cs : CodeSpec C S X K D) (start : C → X) (codeOf : X → C)
    (c : C) (h : codeOf (start c) = c) : Refers cs start codeOf c c :=
  ⟨start c, Relation.ReflTransGen.refl, h⟩

/-- **the urn of a count refers to the count itself**, since the count is read at the start
state; so no well-founded `lt` has `RefersBelow` for it.

* `K`, `Ω`: the scalars and the readings
* `[Field K]`, `[DecidableEq Ω]`: as in `urnSpec`
* `obs`: the listed readings
* `α`: the pseudo-counts
* `N`: the number of readings in all
* `c`: the count

The result is `Refers (urnSpec obs α) (urnStart N) Prod.fst c c`. -/
theorem urnSpec_refers_self [Field K] [DecidableEq Ω] (obs : List Ω) (α : Ω → ℕ) (N : ℕ)
    (c : Counts Ω) : Refers (urnSpec (K := K) obs α) (urnStart N) Prod.fst c c :=
  refers_of_start _ _ _ c rfl

/-- **a self-model**: the meaning of every code is `G` with the code held in every state, as the
code of an inner player.  It is `withMind G see` with the update that keeps the code.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings of the sensor
* `C`: the codes
* `G`: the form
* `see`: the sensor (not read, since the code never changes)

The result is a meaning map on the codes `C`, on the states `X × C`, constant in the code. -/
def SelfModel (G : EventGameForm S X K D) (see : Sensor S X Ω) : CodeSpec C S (X × C) K D :=
  ⟨fun _ => withMind G see fun c _ => c⟩

/-- in the self-model every code refers to itself, and `evalInner` with `RefersBelow` does not
apply.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`, `C`: the readings and the codes
* `[Zero K]`: as in `Refers`
* `G`: the form
* `see`: the sensor
* `x₀`: the start state, the same for every code (held with the code, `(x₀, c)`)
* `lt`: an order on the codes
* `wf`: `lt` is well founded
* `[Nonempty C]`: there is a code

The result is `¬ RefersBelow` for the self-model, the start states `(x₀, c)` and the code read
as `Prod.snd`. -/
theorem selfModel_not_below [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (x₀ : X)
    {lt : C → C → Prop} (wf : WellFounded lt) [Nonempty C] :
    ¬ RefersBelow (SelfModel (C := C) G see) (fun c => (x₀, c)) Prod.snd lt := by
  intro h
  obtain ⟨c⟩ := ‹Nonempty C›
  exact refers_irrefl_of_wf wf h c (refers_of_start _ _ _ c rfl)

end Mind
end SafeAgents
