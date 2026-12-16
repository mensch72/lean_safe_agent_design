import Trial.Levels.Hierarchy
import Trial.Steer.Strategic
import Trial.Power.Data
import Trial.Models.Inputs

/-!
# Trial: two-level models, an entity as a player (plan task 2.13)

The specification is `notes/two-level-models.md`, Sections 1.2 and 3.  One coarse player stands
for several finer players (plan Section 5.1).  The file changes nothing in the core and nothing
in the other trial files.

* **The actor map**: `ActorMap`, `ActorMap.members`.
* **Realisability**, each reading a predicate of its own: `RealisesOutcome` (o),
  `RealisesOutcomeW` (o-w), `RealisesAction` (a), `RealisableProfile` (u), `RealisableJoint` (j),
  `NoOverstate`, `NoUnderstate`; `realisableProfile_joint` ((u) implies (j)),
  `realisableJoint_of_pooled`.
* **Values**: `summary_value` and `realises_value` (exact under reading (o)),
  `value_le_of_noUnderstate`, `value_ge_of_noOverstate`.
* **The members' additive quantity at the blind spot** (ruling 16), an input held next to the
  metric: `addWith` (a candidate reader of `PeopleInputs`, ruling 30), `PeopleInputs.fromFine`,
  `addWith_exact`, `addWith_mean`, `addWith_bracket`, `aggPower_bracket`, `humanTerm`,
  `fleetTerm`, `addWith_fleet`.
* **Example** `CoinExample`: two members who should both choose the side of a coin that only
  the first one sees, with and without a message; the coarse player sees the coin.
-/

namespace SafeAgents

open Steerability

variable {Sf Sc : GameSig} {X Xc K : Type}

/-! ### The actor map -/

/-- an actor map: every fine mover belongs to a coarse mover, a map `a : M_f → M_c`.

* `Sf`, `Sc`: the signatures of the fine and the coarse form

The result is the type of maps from the fine to the coarse movers. -/
abbrev ActorMap (Sf Sc : GameSig) : Type := Sf.M → Sc.M

/-- the members of the coarse mover `E`, as a group of fine movers: `a⁻¹(E)` as an indicator.

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `a`: the actor map
* `E`: the coarse mover (the entity)

The result is the indicator of the fine movers `i` with `a i = E`. -/
def ActorMap.members (a : ActorMap Sf Sc) (E : Sc.M) : Sf.M → Bool := fun i => decide (a i = E)

/-! ### Realisability: the readings -/

section Readings

variable [Semiring K]

/-- **reading (o)**: the coarse closed kernel under `σc` is the image under `p` of the fine
first-arrival kernel under `σf` at the retained states `keep`, at every listed state
(`EventGameForm.Summarises` for the entity's behaviour).  In a formula, `p_* K̃_f(y) = K_c(p y)`
at every `y ∈ ys`, with `K̃_f` the fine closed kernel with the states outside `keep` eliminated.

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `[Semiring K]`: the sums and products of the kernels
* `D`: the laws of waiting times of the two forms
* `Gf`, `Gc`: the fine and the coarse form
* `p`: the state map, the coarse image of each fine state
* `keep`: the retained fine states (the others are eliminated: inside the members' event)
* `σf`, `σc`: the fine and the coarse state policy
* `ys`: the retained fine states at which the reading is asked

The result is a proposition. -/
def RealisesOutcome {D : Type} (Gf : EventGameForm Sf X K D) (Gc : EventGameForm Sc Xc K D)
    (p : X → Xc) (keep : X → Bool) (σf : StatePolicy Sf X K) (σc : StatePolicy Sc Xc K)
    (ys : List X) : Prop :=
  Gc.Summarises (elimKernel Gf.rank (Gf.step σf).toKern {y | keep y = false}) p σc ys

/-- **reading (o-w)**: the same for the kernels weighted by the weight `δ` of a metric:
`p_* K̃_f^δ(y) = K_c^δ(p y)` at every `y ∈ ys`, with the moves weighted by `Gf.weight δ` and
`Gc.weight δ`.

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `[Semiring K]`: the sums and products of the kernels
* `D`: the laws of waiting times of the two forms
* `Gf`, `Gc`: the fine and the coarse form
* `p`: the state map, the coarse image of each fine state
* `keep`: the retained fine states (the others are eliminated: inside the members' event)
* `δ`: the metric's weight of a law of a waiting time (for example `WaitLaw.discount`)
* `σf`, `σc`: the fine and the coarse state policy
* `ys`: the retained fine states at which the reading is asked

The result is a proposition. -/
def RealisesOutcomeW {D : Type} (Gf : EventGameForm Sf X K D) (Gc : EventGameForm Sc Xc K D)
    (δ : D → K) (p : X → Xc) (keep : X → Bool) (σf : StatePolicy Sf X K)
    (σc : StatePolicy Sc Xc K) (ys : List X) : Prop :=
  ∀ y ∈ ys, Meas.map p (elimKernel Gf.rank (Gf.stepAt (Gf.weight δ) σf).toKern
      {y | keep y = false} y)
    = (Gc.stepAt (Gc.weight δ) σc (p y)).toFinsupp

/-- the actions of the members of a group in a list of moves, in order.

* `Sf`: the fine signature
* `X`: the fine states
* `grp`: the group of fine movers
* `ms`: the list of moves (for example one event)

The result is the list of the actions of the moves whose owner is in `grp`. -/
def membersActs (grp : Sf.M → Bool) (ms : List (Move Sf X)) : List Sf.A :=
  (ms.filter fun m => grp (Sf.owner m.e)).map Move.a

/-- **reading (a)**: with an action map `act` on the lists of the members' actions of one event,
at every listed state the law of `act` of the members' part of the event is the law of the
entity at its event type `ec` and the image of the state.

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `[Semiring K]`: the arithmetic of the laws
* `Gf`: the fine form (default laws of waiting times)
* `p`: the state map
* `grp`: the members
* `act`: the coarse action that a list of the members' actions in one event stands for
* `ec`: the entity's event type in the coarse form
* `σf`: the fine state policy
* `σc`: the coarse state policy
* `ys`: the fine states at which the reading is asked

The result is the proposition: at every `y ∈ ys`, the image under `act ∘ membersActs grp` of the
law of the event from `y` (`eventLaw`, bound `rank y + 1`) is `σc ec (p y)`, as measures. -/
def RealisesAction (Gf : EventGameForm Sf X K) (p : X → Xc) (grp : Sf.M → Bool)
    (act : List Sf.A → Sc.A) (ec : Sc.E) (σf : StatePolicy Sf X K) (σc : StatePolicy Sc Xc K)
    (ys : List X) : Prop :=
  ∀ y ∈ ys, ((Gf.eventLaw σf (Gf.rank y + 1) y).map fun ms => act (membersActs grp ms)).toFinsupp
    = (σc ec (p y)).toFinsupp

/-- **reading (u)**: a profile of the members, a policy for each member, realises the entity's
state policy in reading (o), the other movers following `σ₀`: every member reads its own
information state.

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic of the kernels and the order of being a policy
* `Gf`, `Gc`: the fine and the coarse form (default laws of waiting times)
* `p`: the state map
* `keep`: the retained fine states
* `grp`: the members, the group of fine movers that the entity stands for
* `σ₀`: the fine state policy of the movers outside the group
* `σc`: the entity's state policy (with the other coarse movers)
* `ys`: the retained fine states at which the reading is asked

The result is the proposition: some profile `π`, a policy for every member, gives reading (o)
with `σ₀` updated on the group by `Gf.lift π`. -/
def RealisableProfile [PartialOrder K] (Gf : EventGameForm Sf X K) (Gc : EventGameForm Sc Xc K)
    (p : X → Xc) (keep : X → Bool) (grp : Sf.M → Bool) (σ₀ : StatePolicy Sf X K)
    (σc : StatePolicy Sc Xc K) (ys : List X) : Prop :=
  ∃ π : Profile Sf K, (∀ i, grp i = true → π.IsPolicyFor i) ∧
    RealisesOutcome Gf Gc p keep (σ₀.updateGroup grp (Gf.lift π)) σc ys

/-- **reading (j)**: a joint policy of the members, a policy on the group, realises the entity's
state policy in reading (o): it reads the tuple of the members' information states (correlated
believed behaviour, ruling 12).

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic of the kernels and the order of being a policy
* `Gf`, `Gc`: the fine and the coarse form (default laws of waiting times)
* `p`: the state map
* `keep`: the retained fine states
* `grp`: the members, the group of fine movers that the entity stands for
* `σ₀`: the fine state policy of the movers outside the group
* `σc`: the entity's state policy (with the other coarse movers)
* `ys`: the retained fine states at which the reading is asked

The result is the proposition: some joint policy `τ`, a policy on the group, gives reading (o)
with `σ₀` updated on the group by `Gf.liftInfo grp τ`. -/
def RealisableJoint [PartialOrder K] (Gf : EventGameForm Sf X K) (Gc : EventGameForm Sc Xc K)
    (p : X → Xc) (keep : X → Bool) (grp : Sf.M → Bool) (σ₀ : StatePolicy Sf X K)
    (σc : StatePolicy Sc Xc K) (ys : List X) : Prop :=
  ∃ τ : InfoPolicy Sf K, τ.IsPolicyOn Gf grp ∧
    RealisesOutcome Gf Gc p keep (σ₀.updateGroup grp (Gf.liftInfo grp τ)) σc ys

/-- every listed coarse behaviour is realised by a listed fine one (the coarse model does not
overstate what the members can do).

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `[Semiring K]`: the sums and products of the kernels
* `D`: the laws of waiting times of the two forms
* `Gf`, `Gc`: the fine and the coarse form
* `p`: the state map, the coarse image of each fine state
* `keep`: the retained fine states (the others are eliminated: inside the members' event)
* `cs`: the listed coarse behaviours
* `fs`: the listed fine behaviours
* `ys`: the retained fine states at which the readings are asked

The result is the proposition: for every `σc ∈ cs` some `σf ∈ fs` gives reading (o). -/
def NoOverstate {D : Type} (Gf : EventGameForm Sf X K D) (Gc : EventGameForm Sc Xc K D)
    (p : X → Xc) (keep : X → Bool) (cs : List (StatePolicy Sc Xc K))
    (fs : List (StatePolicy Sf X K)) (ys : List X) : Prop :=
  ∀ σc ∈ cs, ∃ σf ∈ fs, RealisesOutcome Gf Gc p keep σf σc ys

/-- every listed fine behaviour realises a listed coarse one (the coarse model does not
understate what the members can do).

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `[Semiring K]`: the sums and products of the kernels
* `D`: the laws of waiting times of the two forms
* `Gf`, `Gc`: the fine and the coarse form
* `p`: the state map, the coarse image of each fine state
* `keep`: the retained fine states (the others are eliminated: inside the members' event)
* `cs`: the listed coarse behaviours
* `fs`: the listed fine behaviours
* `ys`: the retained fine states at which the readings are asked

The result is the proposition: for every `σf ∈ fs` some `σc ∈ cs` gives reading (o). -/
def NoUnderstate {D : Type} (Gf : EventGameForm Sf X K D) (Gc : EventGameForm Sc Xc K D)
    (p : X → Xc) (keep : X → Bool) (cs : List (StatePolicy Sc Xc K))
    (fs : List (StatePolicy Sf X K)) (ys : List X) : Prop :=
  ∀ σf ∈ fs, ∃ σc ∈ cs, RealisesOutcome Gf Gc p keep σf σc ys

/-- **(u) implies (j)**: a profile is a joint policy in which every member reads its own
information state.

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic of the kernels and the order of being a policy
* `Gf`, `Gc`: the fine and the coarse form (default laws of waiting times)
* `p`: the state map
* `keep`: the retained fine states
* `grp`: the members, the group of fine movers that the entity stands for
* `σ₀`: the fine state policy of the movers outside the group
* `σc`: the entity's state policy (with the other coarse movers)
* `ys`: the retained fine states at which the reading is asked
* `h`: reading (u) holds

The result is reading (j), `RealisableJoint Gf Gc p keep grp σ₀ σc ys`. -/
theorem realisableProfile_joint [PartialOrder K] {Gf : EventGameForm Sf X K}
    {Gc : EventGameForm Sc Xc K} {p : X → Xc} {keep : X → Bool} {grp : Sf.M → Bool}
    {σ₀ : StatePolicy Sf X K} {σc : StatePolicy Sc Xc K} {ys : List X}
    (h : RealisableProfile Gf Gc p keep grp σ₀ σc ys) :
    RealisableJoint Gf Gc p keep grp σ₀ σc ys := by
  obtain ⟨π, hπ, hr⟩ := h
  refine ⟨InfoPolicy.ofProfile π, ⟨fun e he y a ha => ?_, fun x q _ hg hne => ?_⟩, ?_⟩
  · rw [InfoPolicy.liftInfo_ofProfile Gf π he] at ha
    exact (hπ _ he e rfl _).1 a ha
  · rw [InfoPolicy.liftInfo_ofProfile Gf π hg]
    exact (hπ _ hg q.1 rfl _).2 hne
  · have hl : σ₀.updateGroup grp (Gf.liftInfo grp (InfoPolicy.ofProfile π))
        = σ₀.updateGroup grp (Gf.lift π) := by
      funext e
      simp only [StatePolicy.updateGroup]
      split_ifs with he
      · funext y
        exact InfoPolicy.liftInfo_ofProfile Gf π he y
      · rfl
    rw [hl]
    exact hr

/-- **pooled information gives reading (j)**: a behaviour of the members that realises the
entity's state policy in reading (o) and reads the state only through the tuple of the members'
information states is a joint policy of the members.  (The specification's form, "every
probability law of an entity whose information is a function of that tuple is realised", is not
stated: see the note, Section 9.)

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic of the kernels and the order of being a policy
* `Gf`, `Gc`: the fine and the coarse form (default laws of waiting times)
* `p`: the state map
* `keep`: the retained fine states
* `grp`: the members, the group of fine movers that the entity stands for
* `σ₀`: the fine state policy of the movers outside the group
* `σc`: the entity's state policy (with the other coarse movers)
* `ys`: the retained fine states at which the reading is asked
* `σ`: the members' behaviour, a state policy
* `hread`: `σ` reads the state at the members' moves only through the tuple of the members'
  information states (`ReadsInfo`)
* `hmenu`: at the members' moves `σ` charges menu actions only
* `hprob`: at every charged draw of a member with a non-empty menu, `σ` is a probability
* `hr`: `σ₀` updated on the group by `σ` gives reading (o)

The result is reading (j), `RealisableJoint Gf Gc p keep grp σ₀ σc ys`. -/
theorem realisableJoint_of_pooled [PartialOrder K] {Gf : EventGameForm Sf X K}
    {Gc : EventGameForm Sc Xc K} {p : X → Xc} {keep : X → Bool} {grp : Sf.M → Bool}
    {σ₀ : StatePolicy Sf X K} {σc : StatePolicy Sc Xc K} {ys : List X}
    (σ : StatePolicy Sf X K) (hread : σ.ReadsInfo Gf grp)
    (hmenu : ∀ e, grp (Sf.owner e) = true → ∀ y a, (σ e y).Charges a → a ∈ Gf.menuAt e y)
    (hprob : ∀ x q, (Gf.pre x).Charges q → grp (Sf.owner q.1) = true →
      Gf.menuAt q.1 q.2 ≠ [] → (σ q.1 q.2).IsProb)
    (hr : RealisesOutcome Gf Gc p keep (σ₀.updateGroup grp σ) σc ys) :
    RealisableJoint Gf Gc p keep grp σ₀ σc ys := by
  obtain ⟨τ, hτ⟩ := (StatePolicy.readsInfo_iff Gf grp σ).1 hread
  refine ⟨τ, ⟨fun e he y a ha => hmenu e he y a (by rw [hτ e he]; exact ha),
    fun x q hq hg hne => by rw [← hτ q.1 hg]; exact hprob x q hq hg hne⟩, ?_⟩
  have hl : σ₀.updateGroup grp (Gf.liftInfo grp τ) = σ₀.updateGroup grp σ := by
    funext e
    simp only [StatePolicy.updateGroup]
    split_ifs with he
    · exact (hτ e he).symm
    · rfl
  rw [hl]
  exact hr

end Readings

/-! ### Values: exact under reading (o), bounds over lists of behaviours -/

section Values

variable {V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- with a constant that vanishes on the eliminated states, the eliminated constant is the
constant.

* `X`: the states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`: the rank of each state
* `k`: the kernel
* `hk`: `k` lowers the rank (`RankDecreasing`)
* `Z`: the eliminated states
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `c`: the constant
* `hcZ`: `c` is 0 on `Z`
* `x`: the state

The result is the equation `elimConst rank c k Z x = c x`. -/
theorem elimConst_of_zero {rank : X → ℕ} {k : Kern K X X} (hk : RankDecreasing rank k)
    (Z : Set X) [DecidablePred (· ∈ Z)] (c : X → V) (hcZ : ∀ y, y ∈ Z → c y = 0) (x : X) :
    elimConst rank c k Z x = c x := by
  have hZ : ∀ z, z ∈ Z → elimConst rank c k Z z = 0 := by
    intro z
    induction hn : rank z using Nat.strong_induction_on generalizing z with
    | _ n ih =>
      intro hz
      rw [elimConst, linSolve_eq (restrictTo_rankDecreasing Z hk) c z, expect_restrictTo, hcZ z hz,
        zero_add]
      rw [Meas.expect_congr (g := fun _ => (0 : V)) fun y hy => ?_]
      · simp [Meas.expect]
      · by_cases hyz : y ∈ Z
        · simp only [hyz, ↓reduceIte]
          exact ih (rank y) (hn ▸ hk z y hy) y rfl hyz
        · simp [hyz]
  rw [elimConst, linSolve_eq (restrictTo_rankDecreasing Z hk) c x, expect_restrictTo]
  rw [Meas.expect_congr (g := fun _ => (0 : V)) fun y _ => ?_]
  · simp [Meas.expect]
  · by_cases hyz : y ∈ Z
    · simp only [hyz, ↓reduceIte]
      exact hZ y hyz
    · simp [hyz]

/-- **a summary is exact for values read at the retained states**: if the image of the fine
first-arrival kernel is the coarse kernel at every retained state, the constant vanishes on the
eliminated states and reads the retained states through `p`, then the fine solution at a
retained state is the coarse solution at its image.  With `Y = Zᶜ` the retained states and
`K̃` the first-arrival kernel, `V_f(y) = V_c(p y)` for `y ∈ Y`, where `V = (I − K)⁻¹ c`.

* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`, `rank'`: the fine and the coarse rank
* `k`, `k'`: the fine and the coarse kernel
* `hk`, `hk'`: both kernels lower their rank
* `p`: the state map
* `Z`: the eliminated fine states
* `[DecidablePred (· ∈ Z)]`: membership in `Z` is decidable
* `h`: at every retained `y`, `p_*` of the first-arrival kernel at `y` is `k' (p y)`
* `c`, `c'`: the fine and the coarse constant
* `hcZ`: `c` is 0 on `Z`
* `hcY`: `c y = c' (p y)` at every retained `y`
* `y`: the fine state
* `hy`: `y` is retained

The result is `linSolve rank c k y = linSolve rank' c' k' (p y)`. -/
theorem summary_value {rank : X → ℕ} {rank' : Xc → ℕ} {k : Kern K X X} {k' : Kern K Xc Xc}
    (hk : RankDecreasing rank k) (hk' : RankDecreasing rank' k') (p : X → Xc) (Z : Set X)
    [DecidablePred (· ∈ Z)] (h : ∀ y, y ∉ Z → Meas.map p (elimKernel rank k Z y) = k' (p y))
    (c : X → V) (c' : Xc → V) (hcZ : ∀ y, y ∈ Z → c y = 0) (hcY : ∀ y, y ∉ Z → c y = c' (p y))
    (y : X) (hy : y ∉ Z) : linSolve rank c k y = linSolve rank' c' k' (p y) := by
  rw [← elimination Z hk c]
  induction hn : rank y using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rw [linSolve_eq (elimKernel_rankDecreasing Z hk) _ y, linSolve_eq hk' c' (p y), ← h y hy,
      Meas.expect_map, elimConst_of_zero hk Z c hcZ y, hcY y hy]
    congr 1
    refine Meas.expect_congr fun y' hy' => ?_
    obtain ⟨hz, hlt⟩ := elimKernel_support Z hk y y' hy'
    exact ih (rank y') (hn ▸ hlt) y' hz rfl

/-- **reading (o) gives equal values**: if `σf` realises `σc` in reading (o) at every retained
state, then for a constant that vanishes inside the stretches and reads the retained states
through `p` (a linear metric that collects nothing and passes the factor one inside a stretch),
the fine value at a retained state is the coarse value at its image.

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `D`: the laws of waiting times of the two forms
* `Gf`, `Gc`: the fine and the coarse form
* `p`: the state map
* `keep`: the retained fine states
* `σf`, `σc`: the fine and the coarse state policy
* `ys`: the listed retained states
* `hf`, `hc`: the fine and the coarse closed kernel lower the rank
* `h`: reading (o) at `ys`
* `hys`: every retained state is listed in `ys`
* `c`, `c'`: the fine and the coarse constant
* `hcZ`: `c` is 0 at the states not retained
* `hcY`: `c y = c' (p y)` at the retained states
* `y`: the fine state
* `hy`: `y` is retained

The result is the equation of the fine value at `y` and the coarse value at `p y`. -/
theorem realises_value {D : Type} {Gf : EventGameForm Sf X K D} {Gc : EventGameForm Sc Xc K D}
    {p : X → Xc} {keep : X → Bool} {σf : StatePolicy Sf X K} {σc : StatePolicy Sc Xc K}
    {ys : List X} (hf : RankDecreasing Gf.rank (Gf.step σf).toKern)
    (hc : RankDecreasing Gc.rank (Gc.step σc).toKern)
    (h : RealisesOutcome Gf Gc p keep σf σc ys) (hys : ∀ y, keep y = true → y ∈ ys)
    (c : X → V) (c' : Xc → V) (hcZ : ∀ y, keep y = false → c y = 0)
    (hcY : ∀ y, keep y = true → c y = c' (p y)) (y : X) (hy : keep y = true) :
    linSolve Gf.rank c (Gf.step σf).toKern y = linSolve Gc.rank c' (Gc.step σc).toKern (p y) :=
  summary_value hf hc p {y | keep y = false}
    (fun y hy => h y (hys y (by simpa using hy))) c c' hcZ
    (fun y hy => hcY y (by simpa using hy)) y (by simpa using hy)

end Values

section Bounds

variable [LinearOrder K]

/-- the start of a fold of `max` is at most its result.

* `K`: the values
* `[LinearOrder K]`: the order of `max`
* `a`: the start
* `l`: the list folded

The result is `a ≤ l.foldl max a`. -/
theorem le_foldl_max (a : K) (l : List K) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x l ih => exact le_trans (le_max_left a x) (ih (max a x))

/-- an element of the list is at most the fold of `max`.

* `K`: the values
* `[LinearOrder K]`: the order of `max`
* `a`: the start
* `l`: the list folded
* `x`: the element
* `hx`: `x ∈ l`

The result is `x ≤ l.foldl max a`. -/
theorem le_foldl_max_of_mem (a : K) (l : List K) {x : K} (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons z l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right a x) (le_foldl_max (max a x) l)
    · exact ih (max a z) hx

/-- a bound of the start and of every element bounds the fold of `max`.

* `K`: the values
* `[LinearOrder K]`: the order of `max`
* `a`: the start
* `b`: the bound
* `l`: the list folded
* `ha`: `a ≤ b`
* `hl`: every element of `l` is at most `b`

The result is `l.foldl max a ≤ b`. -/
theorem foldl_max_le (a b : K) (l : List K) (ha : a ≤ b) (hl : ∀ x ∈ l, x ≤ b) :
    l.foldl max a ≤ b := by
  induction l generalizing a with
  | nil => exact ha
  | cons z l ih =>
    exact ih (max a z) (max_le ha (hl z (by simp))) fun x hx => hl x (by simp [hx])

/-- an element of a list is at most its maximum.

* `K`: the values
* `[LinearOrder K]`: the order of `max`
* `d`: the value of the empty list
* `l`: the list
* `x`: the element
* `hx`: `x ∈ l`

The result is `x ≤ maxD d l`. -/
theorem le_maxD (d : K) (l : List K) {x : K} (hx : x ∈ l) : x ≤ maxD d l := by
  cases l with
  | nil => simp at hx
  | cons a l =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_foldl_max x l
    · exact le_foldl_max_of_mem a l hx

/-- the maximum of a non-empty list is at most a bound of its elements.

* `K`: the values
* `[LinearOrder K]`: the order of `max`
* `d`: the value of the empty list
* `b`: the bound
* `l`: the list
* `hne`: `l` is not empty
* `hl`: every element of `l` is at most `b`

The result is `maxD d l ≤ b`. -/
theorem maxD_le (d b : K) (l : List K) (hne : l ≠ []) (hl : ∀ x ∈ l, x ≤ b) : maxD d l ≤ b := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a l => exact foldl_max_le a b l (hl a (by simp)) fun x hx => hl x (by simp [hx])

/-- the maxima of two lists of values: if every value of the first list is a value of the
second, the first maximum is at most the second.

* `K`: the values
* `[LinearOrder K]`: the order of `max`
* `d`: the value of the empty list
* `l`, `l'`: the two lists
* `hne`: `l` is not empty
* `h`: every element of `l` is an element of `l'`

The result is `maxD d l ≤ maxD d l'`. -/
theorem maxD_le_maxD_of_forall_exists (d : K) (l l' : List K) (hne : l ≠ [])
    (h : ∀ x ∈ l, ∃ x' ∈ l', x = x') : maxD d l ≤ maxD d l' :=
  maxD_le d _ l hne fun x hx => by
    obtain ⟨x', hx', rfl⟩ := h x hx
    exact le_maxD d l' hx'

variable [Semiring K]

/-- **the coarse maximum is a ceiling** under `NoUnderstate`: every listed fine behaviour
realises a listed coarse one, so the maximum of the fine values at a retained state is at most
the maximum of the coarse values at its image (values as in `realises_value`).

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars, which are also the values
* `[LinearOrder K]`, `[Semiring K]`: the order of the maxima and the arithmetic
* `D`: the laws of waiting times of the two forms
* `Gf`, `Gc`: the fine and the coarse form
* `p`: the state map
* `keep`: the retained fine states
* `cs`, `fs`: the listed coarse and fine behaviours
* `ys`: the listed retained states
* `hf`, `hc`: every listed fine and coarse closed kernel lowers the rank
* `h`: `NoUnderstate` at `ys`
* `hys`: every retained state is listed in `ys`
* `hne`: `fs` is not empty
* `c`, `c'`: the fine and the coarse constant
* `hcZ`: `c` is 0 at the states not retained
* `hcY`: `c y = c' (p y)` at the retained states
* `y`: the fine state
* `hy`: `y` is retained

The result is `maxD 0` of the fine values at `y` `≤` `maxD 0` of the coarse values at `p y`. -/
theorem value_le_of_noUnderstate {D : Type} {Gf : EventGameForm Sf X K D}
    {Gc : EventGameForm Sc Xc K D} {p : X → Xc} {keep : X → Bool}
    {cs : List (StatePolicy Sc Xc K)} {fs : List (StatePolicy Sf X K)} {ys : List X}
    (hf : ∀ σf ∈ fs, RankDecreasing Gf.rank (Gf.step σf).toKern)
    (hc : ∀ σc ∈ cs, RankDecreasing Gc.rank (Gc.step σc).toKern)
    (h : NoUnderstate Gf Gc p keep cs fs ys) (hys : ∀ y, keep y = true → y ∈ ys)
    (hne : fs ≠ []) (c : X → K) (c' : Xc → K) (hcZ : ∀ y, keep y = false → c y = 0)
    (hcY : ∀ y, keep y = true → c y = c' (p y)) (y : X) (hy : keep y = true) :
    maxD 0 (fs.map fun σf => linSolve Gf.rank c (Gf.step σf).toKern y)
      ≤ maxD 0 (cs.map fun σc => linSolve Gc.rank c' (Gc.step σc).toKern (p y)) := by
  refine maxD_le_maxD_of_forall_exists 0 _ _ (by simpa using hne) fun x hx => ?_
  obtain ⟨σf, hσf, rfl⟩ := List.mem_map.1 hx
  obtain ⟨σc, hσc, hr⟩ := h σf hσf
  exact ⟨_, List.mem_map.2 ⟨σc, hσc, rfl⟩,
    realises_value (hf σf hσf) (hc σc hσc) hr hys c c' hcZ hcY y hy⟩

/-- **the coarse maximum is a guarantee** under `NoOverstate`: every listed coarse behaviour is
realised by a listed fine one, so the maximum of the coarse values is at most the maximum of the
fine values; with `value_le_of_noUnderstate` the two maxima are equal.

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars, which are also the values
* `[LinearOrder K]`, `[Semiring K]`: the order of the maxima and the arithmetic
* `D`: the laws of waiting times of the two forms
* `Gf`, `Gc`: the fine and the coarse form
* `p`: the state map
* `keep`: the retained fine states
* `cs`, `fs`: the listed coarse and fine behaviours
* `ys`: the listed retained states
* `hf`, `hc`: every listed fine and coarse closed kernel lowers the rank
* `h`: `NoOverstate` at `ys`
* `hys`: every retained state is listed in `ys`
* `hne`: `cs` is not empty
* `c`, `c'`: the fine and the coarse constant
* `hcZ`: `c` is 0 at the states not retained
* `hcY`: `c y = c' (p y)` at the retained states
* `y`: the fine state
* `hy`: `y` is retained

The result is `maxD 0` of the coarse values at `p y` `≤` `maxD 0` of the fine values at `y`. -/
theorem value_ge_of_noOverstate {D : Type} {Gf : EventGameForm Sf X K D}
    {Gc : EventGameForm Sc Xc K D} {p : X → Xc} {keep : X → Bool}
    {cs : List (StatePolicy Sc Xc K)} {fs : List (StatePolicy Sf X K)} {ys : List X}
    (hf : ∀ σf ∈ fs, RankDecreasing Gf.rank (Gf.step σf).toKern)
    (hc : ∀ σc ∈ cs, RankDecreasing Gc.rank (Gc.step σc).toKern)
    (h : NoOverstate Gf Gc p keep cs fs ys) (hys : ∀ y, keep y = true → y ∈ ys)
    (hne : cs ≠ []) (c : X → K) (c' : Xc → K) (hcZ : ∀ y, keep y = false → c y = 0)
    (hcY : ∀ y, keep y = true → c y = c' (p y)) (y : X) (hy : keep y = true) :
    maxD 0 (cs.map fun σc => linSolve Gc.rank c' (Gc.step σc).toKern (p y))
      ≤ maxD 0 (fs.map fun σf => linSolve Gf.rank c (Gf.step σf).toKern y) := by
  refine maxD_le_maxD_of_forall_exists 0 _ _ (by simpa using hne) fun x hx => ?_
  obtain ⟨σc, hσc, rfl⟩ := List.mem_map.1 hx
  obtain ⟨σf, hσf, hr⟩ := h σc hσc
  exact ⟨_, List.mem_map.2 ⟨σf, hσf, rfl⟩,
    (realises_value (hf σf hσf) (hc σc hσc) hr hys c c' hcZ hcY y hy).symm⟩

end Bounds

/-! ### The members' additive quantity at the blind spot (ruling 16)

A player that stands for several people is a blind spot of the coarse model.  The numbers are
inputs of the metric's formula, held next to the metric: `PeopleInputs` is an argument of the
reader, and no model type gets a field. -/

section Additive

variable {V : Type}

/-- **Candidate reader (ruling 30).**  The sum over the single players of their own values, plus
the inputs of the players that stand for several people, plus the input for the people whom the
model leaves to chance: the general form of the sum in equation (3) at count level, and of the
additive quantity of the fleet aggregate F.  In a formula,
`addWith(x) = ∑_{h ∈ singles x} q(h, x) + ∑_{E ∈ groups x} I.group(E, x) + I.absent(x)`.

* `Sc`: the coarse signature
* `Xc`: the coarse states
* `V`: the values
* `[AddCommMonoid V]`: the sums
* `singles`: the single players at each coarse state, whose own values are summed
* `groups`: the group players at each coarse state, each standing for several people
* `q`: the value of each single player at each coarse state
* `I`: the inputs for the group players and the absent people
* `x`: the coarse state

The result is the additive quantity at `x`, an element of `V`. -/
def addWith [AddCommMonoid V] (singles groups : Xc → List Sc.M) (q : Sc.M → Xc → V)
    (I : PeopleInputs Sc Xc V) (x : Xc) : V :=
  ((singles x).map fun h => q h x).sum + ((groups x).map fun E => I.group E x).sum + I.absent x

/-- **the inputs computed from a finer model**: for a group player, the mean under a law `b x`
on the fine states of the sum of the fine quantity over its members; nothing for absent
people.  In a formula, `group(E, x) = ∑_y b(x)(y) ∑_{i ∈ members E} qf(i, y)` and `absent = 0`.

* `Sf`, `Sc`: the fine and the coarse signature
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars, the weights of the laws `b x`
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `members`: the fine movers that each coarse group player stands for
* `qf`: the fine quantity of each fine mover at each fine state
* `b`: the law on the fine states at each coarse state

The result is the inputs of `addWith`. -/
def PeopleInputs.fromFine [Semiring K] [AddCommMonoid V] [Module K V]
    (members : Sc.M → List Sf.M) (qf : Sf.M → X → V) (b : Xc → FinDist K X) :
    PeopleInputs Sc Xc V where
  group E x := (b x).expect fun y => ((members E).map fun i => qf i y).sum
  absent _ := 0

/-- the expectation of a constant is the mass times the constant.

* `X`: the points
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `d`: the weighted list
* `c`: the constant

The result is `d.expect (fun _ => c) = d.mass • c`. -/
theorem FinDist.expect_const_smul [Semiring K] [AddCommMonoid V] [Module K V] (d : FinDist K X)
    (c : V) : (d.expect fun _ => c) = d.mass • c := by
  obtain ⟨es⟩ := d
  induction es with
  | nil => simp [FinDist.expect, FinDist.mass]
  | cons e es ih =>
    simp only [FinDist.expect, FinDist.mass, List.map_cons, List.sum_cons, add_smul] at ih ⊢
    rw [ih]

/-- the expectation of a finite sum of functions is the sum of the expectations.

* `X`: the points
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `α`: the index of the sum
* `d`: the weighted list
* `l`: the list of indices
* `g`: the function of each index

The result is `E_d[∑_{a ∈ l} g a] = ∑_{a ∈ l} E_d[g a]`. -/
theorem FinDist.expect_list_sum [Semiring K] [AddCommMonoid V] [Module K V] {α : Type}
    (d : FinDist K X) (l : List α) (g : α → X → V) :
    (d.expect fun y => (l.map fun a => g a y).sum) = (l.map fun a => d.expect (g a)).sum := by
  induction l with
  | nil => simp [FinDist.expect]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, FinDist.expect_add_fun, ih]

/-- a sum over a concatenation of lists is the sum of the sums.

* `V`: the values
* `[AddCommMonoid V]`: the sums
* `α`, `β`: the outer index and the elements
* `l`: the outer list
* `f`: the inner list of each index
* `g`: the value of each element

The result is `∑_{b ∈ l.flatMap f} g b = ∑_{a ∈ l} ∑_{b ∈ f a} g b`. -/
theorem sum_map_flatMap [AddCommMonoid V] {α β : Type} (l : List α) (f : α → List β)
    (g : β → V) : ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

/-- **exact at a fine state**: with the point mass at a fine state `y` as the law, single
players whose values are the fine values of their fine movers (`sing`), and a fine relevant
list that is a permutation of the single players' movers and the members, `addWith` at `x` is
the fine sum at `y`.

* `Sf`, `Sc`: the fine and the coarse signature
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `singles`: the single players at each coarse state, whose own values are summed
* `groups`: the group players at each coarse state, each standing for several people
* `q`: the value of each single player at each coarse state
* `members`: the fine movers of each group player
* `qf`: the fine quantity of each fine mover at each fine state
* `b`: the law on the fine states at each coarse state
* `sing`: the fine mover of each single player
* `x`: the coarse state
* `y`: the fine state
* `rel`: the relevant fine movers at `y`
* `hb`: `b x` is the point mass at `y`
* `hq`: the value of each single player at `x` is the fine value of its fine mover at `y`
* `hrel`: `rel` is a permutation of the single players' fine movers followed by the members

The result is `addWith … (PeopleInputs.fromFine members qf b) x = ∑_{i ∈ rel} qf i y`. -/
theorem addWith_exact [Semiring K] [AddCommMonoid V] [Module K V] (singles groups : Xc → List Sc.M)
    (q : Sc.M → Xc → V) (members : Sc.M → List Sf.M) (qf : Sf.M → X → V) (b : Xc → FinDist K X)
    (sing : Sc.M → Sf.M) (x : Xc) (y : X) (rel : List Sf.M) (hb : b x = FinDist.pure y)
    (hq : ∀ h ∈ singles x, q h x = qf (sing h) y)
    (hrel : rel.Perm ((singles x).map sing ++ (groups x).flatMap members)) :
    addWith singles groups q (PeopleInputs.fromFine members qf b) x
      = (rel.map fun i => qf i y).sum := by
  rw [(hrel.map _).sum_eq, List.map_append, List.sum_append, sum_map_flatMap, List.map_map]
  simp only [addWith, PeopleInputs.fromFine, hb, FinDist.expect_pure, add_zero]
  congr 2
  exact List.map_congr_left fun h hh => hq h hh

/-- **exact for the mean at count level**: with a law of mass one on fine states at which the
single players' values are the fine values and the fine relevant list is a permutation of the
single players' movers and the members, `addWith` at `x` is the mean of the fine sums.

* `Sf`, `Sc`: the fine and the coarse signature
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `singles`: the single players at each coarse state, whose own values are summed
* `groups`: the group players at each coarse state, each standing for several people
* `q`: the value of each single player at each coarse state
* `members`: the fine movers of each group player
* `qf`: the fine quantity of each fine mover at each fine state
* `b`: the law on the fine states at each coarse state
* `sing`: the fine mover of each single player
* `x`: the coarse state
* `rel`: the relevant fine movers at each fine state
* `hb`: `b x` has the mass 1
* `hq`: at every state `y` that `b x` charges, the value of each single player is the fine value
  of its fine mover
* `hrel`: at every charged `y`, `rel y` is a permutation of the single players' fine movers
  followed by the members

The result is `addWith … (PeopleInputs.fromFine members qf b) x = E_{b x}[∑_{i ∈ rel y} qf i y]`.
-/
theorem addWith_mean [Semiring K] [AddCommMonoid V] [Module K V] (singles groups : Xc → List Sc.M)
    (q : Sc.M → Xc → V) (members : Sc.M → List Sf.M) (qf : Sf.M → X → V) (b : Xc → FinDist K X)
    (sing : Sc.M → Sf.M) (x : Xc) (rel : X → List Sf.M) (hb : (b x).mass = 1)
    (hq : ∀ y, (b x).Charges y → ∀ h ∈ singles x, q h x = qf (sing h) y)
    (hrel : ∀ y, (b x).Charges y →
      (rel y).Perm ((singles x).map sing ++ (groups x).flatMap members)) :
    addWith singles groups q (PeopleInputs.fromFine members qf b) x
      = (b x).expect fun y => ((rel y).map fun i => qf i y).sum := by
  have hc : ∀ e ∈ (b x).entries, e.2 ≠ 0 → ((rel e.1).map fun i => qf i e.1).sum
      = ((singles x).map fun h => q h x).sum
        + ((groups x).map fun E => ((members E).map fun i => qf i e.1).sum).sum := by
    intro e he hw
    have hy : (b x).Charges e.1 := ⟨e.2, he, hw⟩
    rw [((hrel e.1 hy).map _).sum_eq, List.map_append, List.sum_append, sum_map_flatMap,
      List.map_map]
    congr 2
    exact List.map_congr_left fun h hh => (hq e.1 hy h hh).symm
  rw [FinDist.expect_congr _ _ (fun y => ((singles x).map fun h => q h x).sum
      + ((groups x).map fun E => ((members E).map fun i => qf i y).sum).sum) hc,
    FinDist.expect_add_fun, FinDist.expect_const_smul, hb,
    one_smul, FinDist.expect_list_sum]
  simp only [addWith, PeopleInputs.fromFine, add_zero]

/-- **brackets**: with lower and upper inputs that bound the members' sums and the absent
people's value at a fine state `y`, the two values of `addWith` bound the fine sum at `y`.

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `V`: the values
* `[AddCommMonoid V]`, `[PartialOrder V]`, `[IsOrderedAddMonoid V]`: sums that keep the order
* `singles`: the single players at each coarse state, whose own values are summed
* `groups`: the group players at each coarse state, each standing for several people
* `q`: the value of each single player at each coarse state
* `Ilo`, `Ihi`: the lower and the upper inputs
* `members`: the fine movers of each group player
* `qf`: the fine quantity of each fine mover at each fine state
* `sing`: the fine mover of each single player
* `x`: the coarse state
* `y`: the fine state
* `rel`: the relevant fine movers at `y`
* `absent`: the value of the absent people at `y`
* `hq`: the value of each single player at `x` is the fine value of its fine mover at `y`
* `hrel`: `rel` is a permutation of the single players' fine movers followed by the members
* `hlo`, `hhi`: the lower and the upper input of each group player bound its members' sum at `y`
* `hlo0`, `hhi0`: the lower and the upper input for the absent people bound `absent`

The result is `addWith … Ilo x ≤ ∑_{i ∈ rel} qf i y + absent ≤ addWith … Ihi x`. -/
theorem addWith_bracket [AddCommMonoid V] [PartialOrder V] [IsOrderedAddMonoid V]
    (singles groups : Xc → List Sc.M) (q : Sc.M → Xc → V) (Ilo Ihi : PeopleInputs Sc Xc V)
    (members : Sc.M → List Sf.M) (qf : Sf.M → X → V) (sing : Sc.M → Sf.M) (x : Xc) (y : X)
    (rel : List Sf.M) (absent : V) (hq : ∀ h ∈ singles x, q h x = qf (sing h) y)
    (hrel : rel.Perm ((singles x).map sing ++ (groups x).flatMap members))
    (hlo : ∀ E ∈ groups x, Ilo.group E x ≤ ((members E).map fun i => qf i y).sum)
    (hhi : ∀ E ∈ groups x, ((members E).map fun i => qf i y).sum ≤ Ihi.group E x)
    (hlo0 : Ilo.absent x ≤ absent) (hhi0 : absent ≤ Ihi.absent x) :
    addWith singles groups q Ilo x ≤ (rel.map fun i => qf i y).sum + absent ∧
      (rel.map fun i => qf i y).sum + absent ≤ addWith singles groups q Ihi x := by
  have hs : ((singles x).map fun h => q h x).sum
      = (((singles x).map sing).map fun i => qf i y).sum := by
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun h hh => hq h hh)
  rw [(hrel.map _).sum_eq, List.map_append, List.sum_append, sum_map_flatMap]
  simp only [addWith, hs]
  exact ⟨add_le_add (add_le_add le_rfl (List.sum_le_sum hlo)) hlo0,
    add_le_add (add_le_add le_rfl (List.sum_le_sum hhi)) hhi0⟩

/-- **the bracket after the logarithm is reversed**: over the real numbers, `P = −log₂` of a
positive sum is antitone, so lower and upper values of the sum give upper and lower values
of `P`.

* `lo`, `F`, `hi`: the lower value, the true value and the upper value of the sum
* `hlo`: `0 < lo`
* `h1`, `h2`: `lo ≤ F` and `F ≤ hi`

The result is `−log₂ hi ≤ −log₂ F ≤ −log₂ lo`. -/
theorem aggPower_bracket {lo F hi : ℝ} (hlo : 0 < lo) (h1 : lo ≤ F) (h2 : F ≤ hi) :
    -Real.logb 2 hi ≤ -Real.logb 2 F ∧ -Real.logb 2 F ≤ -Real.logb 2 lo :=
  ⟨neg_le_neg (Real.logb_le_logb_of_le one_lt_two (lt_of_lt_of_le hlo h1) h2),
    neg_le_neg (Real.logb_le_logb_of_le one_lt_two hlo h1)⟩

/-- the term of a human in the powerlessness mass at count level: `n⁻¹ ^ ξ` for the count
`n = 2 ^ I_h` (the term `2 ^ (−ξ I_h)`, `ξ` natural).

* `K`: the scalars
* `[DivisionRing K]`: the inverse
* `ξ`: the exponent of the metric, a natural number
* `n`: the count `2 ^ I_h` of the human

The result is `n⁻¹ ^ ξ`. -/
def humanTerm [DivisionRing K] (ξ : ℕ) (n : K) : K := n⁻¹ ^ ξ

/-- the term of a robot in the additive quantity of F at count level: `n ^ m` for the value
`n = 2 ^ (−S_r / ζ′)` (the term `2 ^ (−ξ′ S_r)`, `m = ξ′ ζ′` natural).

* `K`: the scalars
* `[Monoid K]`: the power
* `m`: the exponent `ξ′ ζ′`, a natural number
* `n`: the value `2 ^ (−S_r / ζ′)` of the robot

The result is `n ^ m`. -/
def fleetTerm [Monoid K] (m : ℕ) (n : K) : K := n ^ m

/-- the additive quantity of F with a natural exponent is the sum of the robots' terms.

* `K`: the scalars
* `[Field K]`: the integer powers of `fleetCount`
* `m`: the exponent, a natural number
* `counts`: the robots' values

The result is `fleetCount m counts = ∑_{n ∈ counts} fleetTerm m n`. -/
theorem fleetCount_natCast [Field K] (m : ℕ) (counts : List K) :
    fleetCount (m : ℤ) counts = (counts.map (fleetTerm m)).sum := by
  simp only [fleetCount, zpow_natCast]
  rfl

/-- **the fleet as group players**: with the sum of its robots' terms as the input of every
group player, `addWith` is the additive quantity of F of all the robots' values (the
representative merge, `prop7a_count`).

* `Sc`: the coarse signature
* `Xc`: the coarse states
* `K`: the scalars, also the values
* `[Field K]`: the integer powers of `fleetCount`
* `m`: the exponent, a natural number
* `groups`: the group players at each coarse state (fleets of robots)
* `q`: the value of each single player (none here: the single players are `[]`)
* `vals`: the robots' values of each group player
* `x`: the coarse state

The result is `addWith … x = fleetCount m` of all the robots' values of the groups at `x`. -/
theorem addWith_fleet [Field K] (m : ℕ) (groups : Xc → List Sc.M) (q : Sc.M → Xc → K)
    (vals : Sc.M → List K) (x : Xc) :
    addWith (fun _ => []) groups q
        ⟨fun E _ => ((vals E).map (fleetTerm m)).sum, fun _ => 0⟩ x
      = fleetCount (m : ℤ) ((groups x).map vals).flatten := by
  rw [prop7a_count, List.map_map]
  simp [addWith, Function.comp_def, fleetCount_natCast]

end Additive

/-! ### Boolean checks for the examples -/

section Checks

variable [Semiring K]

/-- Boolean check of reading (o) on the list copy of the first-arrival kernel
(`elimKernelL`), equality of weighted lists read as measures (`FinDist.equivB`).

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `[Semiring K]`: the arithmetic of the kernels
* `[DecidableEq K]`, `[DecidableEq Xc]`: the comparison of weighted lists
* `D`: the laws of waiting times of the two forms
* `Gf`, `Gc`: the fine and the coarse form
* `p`: the state map
* `keep`: the retained fine states
* `σf`, `σc`: the fine and the coarse state policy
* `ys`: the retained fine states at which the reading is checked

The result is `true` iff the check passes at every `y ∈ ys`. -/
def realisesB [DecidableEq K] [DecidableEq Xc] {D : Type} (Gf : EventGameForm Sf X K D)
    (Gc : EventGameForm Sc Xc K D) (p : X → Xc) (keep : X → Bool) (σf : StatePolicy Sf X K)
    (σc : StatePolicy Sc Xc K) (ys : List X) : Bool :=
  ys.all fun y =>
    FinDist.equivB ((elimKernelL Gf.rank (Gf.step σf) keep y).map p) (Gc.step σc (p y))

/-- the Boolean check of reading (o) is correct.

* `Sf`, `Sc`: the signatures of the fine and the coarse form
* `X`, `Xc`: the fine and the coarse states
* `K`: the scalars
* `[Semiring K]`, `[DecidableEq K]`, `[DecidableEq Xc]`: as in `realisesB`
* `D`: the laws of waiting times
* `Gf`, `Gc`: the fine and the coarse form
* `p`: the state map
* `keep`: the retained fine states
* `σf`, `σc`: the fine and the coarse state policy
* `ys`: the retained fine states

The result is `realisesB … = true ↔ RealisesOutcome Gf Gc p keep σf σc ys`. -/
theorem realisesB_iff [DecidableEq K] [DecidableEq Xc] {D : Type} (Gf : EventGameForm Sf X K D)
    (Gc : EventGameForm Sc Xc K D) (p : X → Xc) (keep : X → Bool) (σf : StatePolicy Sf X K)
    (σc : StatePolicy Sc Xc K) (ys : List X) :
    realisesB Gf Gc p keep σf σc ys = true ↔ RealisesOutcome Gf Gc p keep σf σc ys := by
  simp only [realisesB, List.all_eq_true, FinDist.equivB_iff, FinDist.toFinsupp_map,
    elimKernelL_toFinsupp]
  rfl

/-- Boolean check that a joint policy is a policy on a group, on enumerated event types and
states.

* `Sf`: the signature
* `X`: the states
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`: the arithmetic and the order of being a probability
* `[Enum Sf.E]`, `[Enum X]`: the event types and the states, enumerated
* `τ`: the joint policy
* `G`: the form (default laws of waiting times)
* `grp`: the group whose moves `τ` gives

The result is `true` iff, at the group's moves, `τ` charges menu actions only and is a
probability at every charged draw with a non-empty menu. -/
def InfoPolicy.isPolicyOnB [LinearOrder K] [Enum Sf.E] [Enum X] (τ : InfoPolicy Sf K)
    (G : EventGameForm Sf X K) (grp : Sf.M → Bool) : Bool :=
  ((Enum.elems (α := Sf.E)).all fun e => !grp (Sf.owner e) ||
    (Enum.elems (α := X)).all fun y =>
      (G.liftInfo grp τ e y).support.all fun a => decide (a ∈ G.menuAt e y)) &&
  ((Enum.elems (α := X)).all fun x => (G.pre x).support.all fun q =>
    !grp (Sf.owner q.1) || (G.menuAt q.1 q.2).isEmpty || (G.liftInfo grp τ q.1 q.2).isProbB)

/-- the Boolean check gives `IsPolicyOn`.

* `Sf`: the signature
* `X`: the states
* `K`: the scalars
* `[Semiring K]`, `[LinearOrder K]`: as in `isPolicyOnB`
* `[Enum Sf.E]`, `[Enum X]`: the enumerations
* `τ`: the joint policy
* `G`: the form
* `grp`: the group
* `h`: the check passes

The result is `τ.IsPolicyOn G grp`. -/
theorem InfoPolicy.isPolicyOn_of_isPolicyOnB [LinearOrder K] [Enum Sf.E] [Enum X]
    (τ : InfoPolicy Sf K) (G : EventGameForm Sf X K) (grp : Sf.M → Bool)
    (h : τ.isPolicyOnB G grp = true) : τ.IsPolicyOn G grp := by
  simp only [InfoPolicy.isPolicyOnB, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', FinDist.isProbB_iff, decide_eq_true_eq, List.isEmpty_iff,
    FinDist.mem_support_iff, Enum.forall_mem] at h
  refine ⟨fun e he y a ha => ?_, fun x q hq hg hne => ?_⟩
  · rcases h.1 e with h1 | h1
    · rw [he] at h1
      exact absurd h1 (by simp)
    · exact h1 y a ha
  · rcases h.2 x q hq with (h1 | h1) | h1
    · rw [hg] at h1
      exact absurd h1 (by simp)
    · exact absurd h1 hne
    · exact h1

end Checks

/-- the enumeration of `Option α`: `none`, then the elements of `α`.

* `α`: the enumerated type
* `[Enum α]`: its enumeration

The result is an enumeration of `Option α`. -/
instance {α : Type} [Enum α] : Enum (Option α) where
  elems := none :: (Enum.elems (α := α)).map some
  complete a := by
    cases a with
    | none => exact List.mem_cons_self
    | some a => exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨a, Enum.complete a, rfl⟩)
  nodup := List.nodup_cons.2 ⟨by simp, (Enum.nodup (α := α)).map (Option.some_injective α)⟩

end SafeAgents

/-! ### Example: two members and a coin

Chance draws a coin; the first member sees it, the second does not.  Both choose a side, the
second without seeing the first one's choice; in the variant `fine true` the first member first
sends a message.  The coarse player sees the coin and chooses the pair of sides.  The goal: both
on the coin's side. -/

namespace SafeAgents.CoinExample

open SafeAgents Steerability

set_option maxRecDepth 100000

/-- the actions of the fine form: a side (or, as a message, the name of a side), silence, and
chance's single action.  It has no parameters; the result is the type of actions. -/
inductive Act
  /-- a side, or as a message the name of a side

  * `b`: the side (`true` or `false`) -/
  | side (b : Bool)
  /-- silence: the message that tells nothing -/
  | silent
  /-- chance's single action -/
  | go
  deriving DecidableEq, Repr

/-- the fine states: the start; after the coin; after the first member's message (`none`:
silent); after the first member's side; the end.  It has no parameters; the result is the type
of the fine states. -/
inductive St
  /-- the start, before the coin -/
  | start
  /-- after the coin

  * `c`: the coin -/
  | coin (c : Bool)
  /-- after the first member's message

  * `c`: the coin
  * `m`: the message (`none`: silent) -/
  | told (c : Bool) (m : Option Bool)
  /-- after the first member's side

  * `c`: the coin
  * `m`: the message
  * `a`: the first member's side -/
  | chose (c : Bool) (m : Option Bool) (a : Bool)
  /-- the end

  * `c`: the coin
  * `a₁`, `a₂`: the sides of the first and the second member -/
  | fin (c : Bool) (a₁ a₂ : Bool)
  deriving DecidableEq, Repr

/-- the two members and chance.  It has no parameters; the result is the type of fine movers. -/
inductive Mv
  /-- the first member, who sees the coin -/
  | m1
  /-- the second member, who does not see the coin -/
  | m2
  /-- chance, which draws the coin -/
  | nature
  deriving DecidableEq, Repr

/-- the coin, the message, and the two choices of a side.  It has no parameters; the result is
the type of fine event types. -/
inductive Ev
  /-- the draw of the coin, by chance -/
  | draw
  /-- the first member's message -/
  | tell
  /-- the first member's side -/
  | side1
  /-- the second member's side -/
  | side2
  deriving DecidableEq, Repr

/-- the four event types, listed.  It has no parameters. -/
instance : Enum Ev := ⟨[.draw, .tell, .side1, .side2], fun e => by cases e <;> decide, by decide⟩

/-- an information state: the coin, the message and the mover's own side, where known (`none`
where not known).  It has no parameters. -/
abbrev Info : Type := Option Bool × Option (Option Bool) × Option Bool

/-- the fine signature: one action type for the four movers' sub-moves.  The menus: `go` at the
draw, a side or silence at the message, a side at each choice.  It has no parameters. -/
def sig : GameSig where
  M := Mv
  E := Ev
  B := Info
  A := Act
  kind | .nature => .chance | _ => .player
  owner | .draw => .nature | .tell => .m1 | .side1 => .m1 | .side2 => .m2
  menu
    | .draw, _ => [.go]
    | .tell, _ => [.side true, .side false, .silent]
    | _, _ => [.side true, .side false]

/-- the event types of `sig`, enumerated as `Ev`.  It has no parameters. -/
instance : Enum sig.E := inferInstanceAs (Enum Ev)

/-- the information states of `sig`, enumerated as `Info`.  It has no parameters. -/
instance : Enum sig.B := inferInstanceAs (Enum Info)

/-- the rank of a fine state: 4 at the start down to 0 at the end.  Its argument (unnamed) is
the fine state. -/
def rank : St → ℕ
  | .start => 4
  | .coin _ => 3
  | .told _ _ => 2
  | .chose _ _ _ => 1
  | .fin _ _ _ => 0

/-- **the fine form**, without (`msg = false`) and with (`msg = true`) the message.  Each
member's information records its own sub-moves (ruling 43); the second member sees the message
and never the coin or the first member's side.  The draw and the second member's side take the
time 1 and end an event; the message and the first member's side take no time.

* `msg`: whether the first member sends a message before choosing its side

The result is a fine form over `sig` on `St` with weights in ℚ. -/
def fine (msg : Bool) : EventGameForm sig St ℚ where
  info i x := match i, x with
    | .m1, .coin c => (some c, none, none)
    | .m1, .told c m => (some c, some m, none)
    | .m1, .chose c m a => (some c, some m, some a)
    | .m1, .fin c a _ => (some c, none, some a)
    | .m2, .told _ m => (none, some m, none)
    | .m2, .chose _ m _ => (none, some m, none)
    | .m2, .fin _ _ a => (none, none, some a)
    | _, _ => (none, none, none)
  pre x := match x with
    | .start => FinDist.pure (.draw, .start)
    | .coin c => if msg then FinDist.pure (.tell, .coin c) else FinDist.pure (.side1, .coin c)
    | .told c m => FinDist.pure (.side1, .told c m)
    | .chose c m a => FinDist.pure (.side2, .chose c m a)
    | .fin _ _ _ => FinDist.zero
  land e y a := match e, y, a with
    | .draw, .start, .go => ⟨[(.coin true, 1 / 2), (.coin false, 1 / 2)]⟩
    | .tell, .coin c, .side b => FinDist.pure (.told c (some b))
    | .tell, .coin c, .silent => FinDist.pure (.told c none)
    | .side1, .coin c, .side a => FinDist.pure (.chose c none a)
    | .side1, .told c m, .side a => FinDist.pure (.chose c m a)
    | .side2, .chose c _ a₁, .side a₂ => FinDist.pure (.fin c a₁ a₂)
    | _, _, _ => FinDist.zero
  hold m := match m.e with
    | .draw => WaitLaw.fixed 1
    | .side2 => WaitLaw.fixed 1
    | _ => WaitLaw.none
  wp e _ := match e with | .draw => true | .side2 => true | _ => false
  rank := rank

/-- the fine states in decreasing rank: 1 + 2 + 6 + 12 + 8 = 29.  It has no parameters. -/
def states : List St :=
  [.start, .coin true, .coin false] ++
  ([true, false].flatMap fun c => [none, some true, some false].map fun m => St.told c m) ++
  ([true, false].flatMap fun c => [none, some true, some false].flatMap fun m =>
    [true, false].map fun a => St.chose c m a) ++
  ([true, false].flatMap fun c => [true, false].flatMap fun a₁ =>
    [true, false].map fun a₂ => St.fin c a₁ a₂)

/-- the fine states, enumerated by `states`.  It has no parameters. -/
instance : Enum St where
  elems := states
  complete := by
    intro x
    cases x with
    | start => decide
    | coin c => revert c; decide
    | told c m => revert c m; decide
    | chose c m a => revert c m a; decide
    | fin c a₁ a₂ => revert c a₁ a₂; decide
  nodup := by decide

/-- there are 29 fine states.  It has no parameters. -/
theorem states_length : states.length = 29 := by decide

/-- the actions of the coarse form: a pair of sides, and chance's single action.  It has no
parameters; the result is the type of coarse actions. -/
inductive CAct
  /-- the entity's choice of the two members' sides

  * `a₁`, `a₂`: the sides of the first and the second member -/
  | pair (a₁ a₂ : Bool)
  /-- chance's single action -/
  | go
  deriving DecidableEq, Repr

/-- the coarse states.  It has no parameters; the result is the type of the coarse states. -/
inductive CSt
  /-- the start, before the coin -/
  | start
  /-- after the coin

  * `c`: the coin -/
  | coin (c : Bool)
  /-- the end

  * `c`: the coin
  * `a₁`, `a₂`: the sides of the two members -/
  | fin (c : Bool) (a₁ a₂ : Bool)
  deriving DecidableEq, Repr

/-- the entity and chance.  It has no parameters; the result is the type of coarse movers. -/
inductive CMv
  /-- the entity, the coarse player that stands for the two members -/
  | entity
  /-- chance -/
  | nature
  deriving DecidableEq, Repr

/-- the coin and the entity's choice.  It has no parameters; the result is the type of coarse
event types. -/
inductive CEv
  /-- the draw of the coin -/
  | draw
  /-- the entity's choice of a pair of sides -/
  | choose
  deriving DecidableEq, Repr

/-- the coarse signature: the entity sees the coin (information states `Option Bool`) and
chooses among four pairs.  It has no parameters. -/
def csig : GameSig where
  M := CMv
  E := CEv
  B := Option Bool
  A := CAct
  kind | .nature => .chance | .entity => .player
  owner | .draw => .nature | .choose => .entity
  menu
    | .draw, _ => [.go]
    | .choose, _ => [.pair true true, .pair true false, .pair false true, .pair false false]

/-- the rank of a coarse state: 2, 1, 0.  Its argument (unnamed) is the coarse state. -/
def crank : CSt → ℕ
  | .start => 2
  | .coin _ => 1
  | .fin _ _ _ => 0

/-- **the coarse form**: the entity sees the coin and chooses a pair of sides in one move.  It
has no parameters; the result is a form over `csig` on `CSt` with weights in ℚ. -/
def coarse : EventGameForm csig CSt ℚ where
  info i x := match i, x with
    | .entity, .coin c => some c
    | _, _ => none
  pre x := match x with
    | .start => FinDist.pure (.draw, .start)
    | .coin c => FinDist.pure (.choose, .coin c)
    | .fin _ _ _ => FinDist.zero
  land e y a := match e, y, a with
    | .draw, .start, .go => ⟨[(.coin true, 1 / 2), (.coin false, 1 / 2)]⟩
    | .choose, .coin c, .pair a₁ a₂ => FinDist.pure (.fin c a₁ a₂)
    | _, _, _ => FinDist.zero
  hold _ := WaitLaw.fixed 1
  wp _ _ := true
  rank := crank

/-- the coarse states in decreasing rank: 11.  It has no parameters. -/
def cstates : List CSt :=
  [.start, .coin true, .coin false] ++
  ([true, false].flatMap fun c => [true, false].flatMap fun a₁ =>
    [true, false].map fun a₂ => CSt.fin c a₁ a₂)

/-- the coarse states, enumerated by `cstates`.  It has no parameters. -/
instance : Enum CSt where
  elems := cstates
  complete := by
    intro x
    cases x with
    | start => decide
    | coin c => revert c; decide
    | fin c a₁ a₂ => revert c a₁ a₂; decide
  nodup := by decide

/-- the actor map: the two members are the entity, chance is chance.  Its argument (unnamed) is
the fine mover. -/
def actor : ActorMap sig csig
  | .nature => .nature
  | _ => .entity

/-- the group of the members, `actor.members .entity`.  It has no parameters. -/
def grp : Mv → Bool := actor.members .entity

/-- the state map; the states inside the members' event go to the coin state (they are not
retained).  Its argument (unnamed) is the fine state. -/
def p : St → CSt
  | .start => .start
  | .coin c => .coin c
  | .told c _ => .coin c
  | .chose c _ _ => .coin c
  | .fin c a₁ a₂ => .fin c a₁ a₂

/-- the retained fine states: the start, after the coin, the end.  Its argument (unnamed) is the
fine state. -/
def keep : St → Bool
  | .told _ _ => false
  | .chose _ _ _ => false
  | _ => true

/-- the retained fine states, listed (11).  It has no parameters. -/
def ys : List St :=
  [.start, .coin true, .coin false, .fin true true true, .fin true true false,
    .fin true false true, .fin true false false, .fin false true true, .fin false true false,
    .fin false false true, .fin false false false]

/-- every retained fine state is listed in `ys`.

* `y`: the fine state
* `hy`: `y` is retained

The result is `y ∈ ys`. -/
theorem mem_ys (y : St) (hy : keep y = true) : y ∈ ys := by
  cases y with
  | start => decide
  | coin c => revert c; decide
  | told c m => exact absurd hy (by simp [keep])
  | chose c m a => exact absurd hy (by simp [keep])
  | fin c a₁ a₂ => revert c a₁ a₂; decide

/-- the goal on fine states: both members on the coin's side at the end (1, else 0).  Its
argument (unnamed) is the fine state. -/
def win : St → ℚ
  | .fin c a₁ a₂ => if a₁ = c ∧ a₂ = c then 1 else 0
  | _ => 0

/-- the goal on coarse states: both sides equal to the coin at the end (1, else 0).  Its
argument (unnamed) is the coarse state. -/
def cwin : CSt → ℚ
  | .fin c a₁ a₂ => if a₁ = c ∧ a₂ = c then 1 else 0
  | _ => 0

/-! #### Behaviours -/

/-- a pure behaviour of the entity: a pair of sides for heads and a pair for tails.

* `h₁`, `h₂`: the sides of the first and the second member for heads (`true`)
* `t₁`, `t₂`: the sides for tails (`false`)

The result is a coarse state policy (chance plays `go`). -/
def cpol (h₁ h₂ t₁ t₂ : Bool) : StatePolicy csig CSt ℚ := fun e y => match e, y with
  | .draw, _ => FinDist.pure .go
  | .choose, .coin true => FinDist.pure (.pair h₁ h₂)
  | .choose, .coin false => FinDist.pure (.pair t₁ t₂)
  | .choose, _ => FinDist.pure (.pair true true)

/-- the entity's behaviour that matches the coin: both sides equal to the coin.
It has no parameters. -/
def cmatch : StatePolicy csig CSt ℚ := cpol true true false false

/-- the 16 pure behaviours of the entity.  It has no parameters. -/
def cs : List (StatePolicy csig CSt ℚ) :=
  [true, false].flatMap fun h₁ => [true, false].flatMap fun h₂ => [true, false].flatMap fun t₁ =>
    [true, false].map fun t₂ => cpol h₁ h₂ t₁ t₂

/-- the message as an action: `none` is silence, `some b` the name of the side `b`.  Its
argument (unnamed) is the message. -/
def msgAct : Option Bool → Act
  | none => .silent
  | some b => .side b

/-- a pure profile of the members: the first member's message and side as functions of the coin,
the second member's side as a function of the message; chance's action.

* `tell`: the first member's message for each coin
* `s₁`: the first member's side for each coin
* `s₂`: the second member's side for each message

The result is a profile of `sig`, pure at every label. -/
def prof (tell : Bool → Option Bool) (s₁ : Bool → Bool) (s₂ : Option Bool → Bool) :
    Profile sig ℚ := fun e b => match e, b with
  | .draw, _ => FinDist.pure .go
  | .tell, (some c, _, _) => FinDist.pure (msgAct (tell c))
  | .tell, _ => FinDist.pure .silent
  | .side1, (some c, _, _) => FinDist.pure (.side (s₁ c))
  | .side1, _ => FinDist.pure (.side true)
  | .side2, (_, some m, _) => FinDist.pure (.side (s₂ m))
  | .side2, _ => FinDist.pure (.side true)

/-- the behaviour of the movers outside the group (chance): a fixed profile lifted to the fine
form; only chance's part is used.

* `msg`: the variant of the fine form

The result is a fine state policy. -/
def base (msg : Bool) : StatePolicy sig St ℚ :=
  (fine msg).lift (prof (fun _ => none) (fun _ => true) fun _ => true)

/-- the fine state policy of a profile of the members: `base msg` updated on the group by the
lifted profile.

* `msg`: the variant of the fine form
* `π`: the profile of the members

The result is a fine state policy. -/
def pol (msg : Bool) (π : Profile sig ℚ) : StatePolicy sig St ℚ :=
  (base msg).updateGroup grp ((fine msg).lift π)

/-- a function on the two sides, from its two values.

* `x`: its value at `true`
* `y`: its value at `false`

The result is the function `c ↦ if c then x else y`. -/
def ofPair (x y : Bool) : Bool → Bool := fun c => if c then x else y

/-- the 8 pure profiles of the members without the message: the first member's side for heads
and for tails, the second member's side.  It has no parameters. -/
def profsNoMsg : List (Profile sig ℚ) :=
  [true, false].flatMap fun x => [true, false].flatMap fun y => [true, false].map fun z =>
    prof (fun _ => none) (ofPair x y) fun _ => z

/-- 16 pure profiles of the members with the message, in which the first member tells the coin:
its side for heads and for tails, the second member's side after each message.
It has no parameters. -/
def profsTell : List (Profile sig ℚ) :=
  [true, false].flatMap fun x => [true, false].flatMap fun y => [true, false].flatMap fun u =>
    [true, false].map fun v =>
      prof (fun c => some c) (ofPair x y) fun m => match m with
        | some b => ofPair u v b
        | none => true

/-- the profile in which the first member tells the coin and both choose its side.
It has no parameters. -/
def profTell : Profile sig ℚ :=
  prof (fun c => some c) (fun c => c) fun m => match m with
    | some b => b
    | none => true

/-- a joint policy of the members without the message: both choose the side of the coin, which
the tuple of their information states contains through the first member's.  It has no parameters. -/
def jointMatch : InfoPolicy sig ℚ := fun e t => match e, t .m1 with
  | .draw, _ => FinDist.pure .go
  | .tell, _ => FinDist.pure .silent
  | _, some (some c, _, _) => FinDist.pure (.side c)
  | _, _ => FinDist.zero

/-! #### Facts, evaluated by the kernel -/

/-- both variants of the fine form are well formed, by kernel evaluation.

* `msg`: the variant

The result is `(fine msg).WF`. -/
theorem fine_wf (msg : Bool) : (fine msg).WF := by cases msg <;> decide +kernel

/-- the coarse form is well formed, by kernel evaluation.  It has no parameters. -/
theorem coarse_wf : coarse.WF := by decide +kernel

/-- the value of the goal at the start under a fine state policy, by the table (`linTable`).

* `msg`: the variant of the fine form
* `σ`: the fine state policy

The result is the probability of the goal, in ℚ. -/
def fval (msg : Bool) (σ : StatePolicy sig St ℚ) : ℚ :=
  linTable win ((fine msg).step σ) states .start

/-- the value of the goal at the start under a coarse state policy, by the table.

* `σ`: the coarse state policy

The result is the probability of the goal, in ℚ. -/
def cval (σ : StatePolicy csig CSt ℚ) : ℚ := linTable cwin (coarse.step σ) cstates .start

/-- the coarse closed kernel of each of the 16 behaviours is closed on `cstates` and lowers the
rank (`linClosedB`).  It has no parameters. -/
theorem cs_closed : (cs.all fun σ => linClosedB crank (coarse.step σ) cstates) = true := by
  decide +kernel

/-- the same for the fine form without the message under the 8 profiles.  It has no parameters. -/
theorem noMsg_closed : (profsNoMsg.all fun π =>
    linClosedB rank ((fine false).step (pol false π)) states) = true := by decide +kernel

/-- the same for the fine form with the message under the 16 listed profiles.
It has no parameters. -/
theorem tell_closed : (profsTell.all fun π =>
    linClosedB rank ((fine true).step (pol true π)) states) = true := by decide +kernel

/-- **the coarse maximum** of the probability of the goal over the entity's 16 pure behaviours
is 1: the entity reads the coin.  It has no parameters. -/
theorem coarse_max :
    maxD 0 (cs.map fun σ => linSolve crank cwin (coarse.step σ).toKern .start) = 1 := by
  have h := cs_closed
  simp only [List.all_eq_true] at h
  rw [List.map_congr_left fun σ hσ => (linTable_eq cwin cstates (h σ hσ) .start (by decide)).symm]
  decide +kernel

/-- **the fine maximum without the message** over the members' 8 pure profiles is 1/2: the
second member guesses.  It has no parameters. -/
theorem noMsg_max :
    maxD 0 (profsNoMsg.map fun π =>
      linSolve rank win ((fine false).step (pol false π)).toKern .start) = 1 / 2 := by
  have h := noMsg_closed
  simp only [List.all_eq_true] at h
  rw [List.map_congr_left fun π hπ => (linTable_eq win states (h π hπ) .start (by decide)).symm]
  decide +kernel

/-- **the fine maximum with the message** over the 16 listed profiles is 1: the first member
tells the coin.  It has no parameters. -/
theorem tell_max :
    maxD 0 (profsTell.map fun π =>
      linSolve rank win ((fine true).step (pol true π)).toKern .start) = 1 := by
  have h := tell_closed
  simp only [List.all_eq_true] at h
  rw [List.map_congr_left fun π hπ => (linTable_eq win states (h π hπ) .start (by decide)).symm]
  decide +kernel

/-- **the ceiling is strict without the message**: 1/2 against 1.  It has no parameters. -/
theorem noMsg_lt_coarse :
    maxD 0 (profsNoMsg.map fun π =>
      linSolve rank win ((fine false).step (pol false π)).toKern .start)
      < maxD 0 (cs.map fun σ => linSolve crank cwin (coarse.step σ).toKern .start) := by
  rw [noMsg_max, coarse_max]
  norm_num

/-- **reading (j) without the message**: the joint policy `jointMatch` realises the matching
behaviour of the entity.  It has no parameters. -/
theorem match_realisableJoint :
    RealisableJoint (fine false) coarse p keep grp (base false) cmatch ys :=
  ⟨jointMatch, InfoPolicy.isPolicyOn_of_isPolicyOnB _ _ _ (by decide +kernel),
    (realisesB_iff _ _ _ _ _ _ _).1 (by decide +kernel)⟩

/-- **reading (u) without the message, pure profiles**: none of the members' 8 pure profiles
realises the matching behaviour of the entity.

* `π`: one of the listed pure profiles `profsNoMsg`

The result is that `π` does not realise the outcome `cmatch`. -/
theorem match_not_realised_pure :
    ∀ π ∈ profsNoMsg, ¬ RealisesOutcome (fine false) coarse p keep (pol false π) cmatch ys := by
  have h : (profsNoMsg.all fun π =>
      !realisesB (fine false) coarse p keep (pol false π) cmatch ys) = true := by
    decide +kernel
  simp only [List.all_eq_true, Bool.not_eq_true'] at h
  intro π hπ hr
  rw [← realisesB_iff, h π hπ] at hr
  exact absurd hr (by simp)

/-- the members' choices of sides as a function of two actions: `f` at the end state of the two
sides, 0 if either action is not a side.

* `f`: a function of the coarse states
* `c`: the coin

Applied to the two members' actions (the unnamed arguments), the result is a rational. -/
def sides (f : CSt → ℚ) (c : Bool) : Act → Act → ℚ
  | .side a₁, .side a₂ => f (.fin c a₁ a₂)
  | _, _ => 0

/-- **the first arrival from a coin state under a profile of the members**, tested with a
function of the coarse final states: the first member reads the coin, the second member reads
neither the coin nor the first member's side.

* `π`: the profile of the members
* `c`: the coin
* `f`: the test function of the coarse states

The result is the equation: the expectation of `f` under the image of the first-arrival kernel
from `coin c` is the double expectation of `sides f c` under the first member's law at its
information `(some c, none, none)` and the second member's law at `(none, some none, none)`. -/
theorem firstArrival_coin (π : Profile sig ℚ) (c : Bool) (f : CSt → ℚ) :
    Meas.expect (Meas.map p (elimKernel rank ((fine false).step (pol false π)).toKern
      {y | keep y = false} (.coin c))) f
      = Meas.expect (π .side1 (some c, none, none)).toFinsupp fun a =>
          Meas.expect (π .side2 (none, some none, none)).toFinsupp fun b => sides f c a b := by
  rw [Meas.expect_map]
  show Meas.expect (elimStep ((fine false).step (pol false π)).toKern {y | keep y = false}
    (.coin c) (rankRec (elimStep ((fine false).step (pol false π)).toKern {y | keep y = false})
      (fun _ => 0) 3)) _ = _
  rw [elimStep, Meas.expect_bind, FinKernel.toKern, EventGameForm.step_toFinsupp']
  have hpre : (fine false).pre (.coin c)
      = FinDist.pure (α := sig.E × St) (Ev.side1, St.coin c) := rfl
  have hσ1 : pol false π .side1 (.coin c) = π .side1 (some c, none, none) := rfl
  rw [hpre, FinDist.toFinsupp_pure, Meas.pure_bind, Meas.expect_bind]
  simp only
  rw [hσ1]
  refine Meas.expect_congr fun a _ => ?_
  have h0 : Meas.expect (π .side2 (none, some none, none)).toFinsupp (fun _ => (0 : ℚ)) = 0 := by
    simp [Meas.expect]
  cases a with
  | side a₁ =>
    have hl : (fine false).land .side1 (.coin c) (.side a₁)
        = FinDist.pure (St.chose c none a₁) := rfl
    have hpre2 : (fine false).pre (.chose c none a₁)
        = FinDist.pure (α := sig.E × St) (Ev.side2, St.chose c none a₁) := rfl
    have hσ2 : pol false π .side2 (.chose c none a₁) = π .side2 (none, some none, none) := rfl
    have hz : (St.chose c none a₁ ∈ {y : St | keep y = false}) = True :=
      eq_true (rfl : keep (St.chose c none a₁) = false)
    rw [hl, FinDist.toFinsupp_pure, Meas.expect_pure, ite_eq_left_of_eq_true _ _ hz]
    show Meas.expect (elimStep ((fine false).step (pol false π)).toKern {y | keep y = false}
      (.chose c none a₁) (rankRec (elimStep ((fine false).step (pol false π)).toKern
        {y | keep y = false}) (fun _ => 0) 2)) _ = _
    rw [elimStep, Meas.expect_bind, FinKernel.toKern, EventGameForm.step_toFinsupp', hpre2,
      FinDist.toFinsupp_pure, Meas.pure_bind, Meas.expect_bind]
    simp only
    rw [hσ2]
    refine Meas.expect_congr fun b _ => ?_
    cases b with
    | side a₂ =>
      have hl2 : (fine false).land .side2 (.chose c none a₁) (.side a₂)
          = FinDist.pure (St.fin c a₁ a₂) := rfl
      have hz2 : (St.fin c a₁ a₂ ∈ {y : St | keep y = false}) = False :=
        eq_false (by simp [keep])
      rw [hl2, FinDist.toFinsupp_pure, Meas.expect_pure, ite_eq_right_of_eq_false _ _ hz2,
        Meas.expect_pure]
      rfl
    | silent => rfl
    | go => rfl
  | silent => exact (show (0 : ℚ) = 0 from rfl).trans h0.symm
  | go => exact (show (0 : ℚ) = 0 from rfl).trans h0.symm

/-- the indicator of the action `side b`.

* `b`: the side
* `a`: the action

The result is 1 if `a = side b`, else 0. -/
def ind (b : Bool) (a : Act) : ℚ := if a = .side b then 1 else 0

/-- **reading (u) without the message**: no profile of the members, pure or mixed, realises the
matching behaviour of the entity (the second member's law does not depend on the coin).  It has
no parameters. -/
theorem match_not_realisableProfile :
    ¬ RealisableProfile (fine false) coarse p keep grp (base false) cmatch ys := by
  rintro ⟨π, -, hr⟩
  have hc : ∀ c (f : CSt → ℚ),
      Meas.expect (coarse.step cmatch (p (.coin c))).toFinsupp f = f (.fin c c c) := by
    intro c f
    rw [FinDist.expect_toFinsupp]
    cases c <;> simp [EventGameForm.step, EventGameForm.moveLaw, coarse, cmatch, cpol, p,
      FinDist.bind, FinDist.map, FinDist.pure, FinDist.expect]
  have heq : ∀ c (f : CSt → ℚ), (Meas.expect (π .side1 (some c, none, none)).toFinsupp fun a =>
      Meas.expect (π .side2 (none, some none, none)).toFinsupp fun b => sides f c a b)
      = f (.fin c c c) := by
    intro c f
    rw [← firstArrival_coin π c f, ← hc c f]
    exact congrArg (Meas.expect · f) (hr (.coin c) (by cases c <;> decide))
  have hs : ∀ (c a₁ a₂ : Bool) a b,
      sides (fun x => if x = .fin c a₁ a₂ then 1 else 0) c a b = ind a₁ a * ind a₂ b := by
    intro c a₁ a₂ a b
    cases a <;> cases b <;> simp [sides, ind]
    split_ifs <;> simp_all
  have hprod : ∀ (d d' : Meas ℚ sig.A) (g g' : sig.A → ℚ),
      (Meas.expect d fun a => Meas.expect d' fun b => g a * g' b)
        = Meas.expect d g * Meas.expect d' g' := by
    intro d d' g g'
    have hin : ∀ a, Meas.expect d' (fun b => g a * g' b) = g a * Meas.expect d' g' :=
      fun a => Meas.expect_smul_fun d' (g a) g'
    rw [show (fun a => Meas.expect d' fun b => g a * g' b) = fun a => g a * Meas.expect d' g'
      from funext hin]
    simp only [Meas.expect, Finsupp.sum, smul_eq_mul, Finset.sum_mul, mul_assoc]
  have hgen : ∀ c a₁ a₂, Meas.expect (π .side1 (some c, none, none)).toFinsupp (ind a₁)
      * Meas.expect (π .side2 (none, some none, none)).toFinsupp (ind a₂)
      = if CSt.fin c c c = CSt.fin c a₁ a₂ then 1 else 0 := fun c a₁ a₂ =>
    (hprod _ _ _ _).symm.trans ((congrArg _ (funext fun a => congrArg _ (funext fun b =>
      (hs c a₁ a₂ a b).symm))).trans (heq c fun x => if x = .fin c a₁ a₂ then 1 else 0))
  have h1 := hgen true true false
  have h2 := hgen true true true
  have h3 := hgen false false false
  simp only [CSt.fin.injEq, Bool.true_eq_false, and_false, ↓reduceIte] at h1 h2 h3
  have hF := right_ne_zero_of_mul_eq_one h3
  have hu := (mul_eq_zero.1 h1).resolve_right hF
  rw [hu, zero_mul] at h2
  exact zero_ne_one h2

/-- the profile in which the first member tells the coin is a policy.  It has no parameters. -/
theorem profTell_isPolicy : profTell.IsPolicy := (Profile.isPolicyB_iff _).1 (by decide +kernel)

/-- **reading (u) with the message**: the profile in which the first member tells the coin
realises the matching behaviour of the entity.  It has no parameters. -/
theorem match_realisableProfile_tell :
    RealisableProfile (fine true) coarse p keep grp (base true) cmatch ys :=
  ⟨profTell, fun i _ => profTell_isPolicy.isPolicyFor i,
    (realisesB_iff _ _ _ _ _ _ _).1 (by decide +kernel)⟩

/-- **no understatement without the message**: every one of the 8 pure profiles realises one of
the entity's 16 pure behaviours.  It has no parameters. -/
theorem noMsg_noUnderstate :
    NoUnderstate (fine false) coarse p keep cs (profsNoMsg.map (pol false)) ys := by
  have h : (profsNoMsg.all fun π => cs.any fun σc =>
      realisesB (fine false) coarse p keep (pol false π) σc ys) = true := by decide +kernel
  simp only [List.all_eq_true, List.any_eq_true] at h
  intro σf hσf
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hσf
  obtain ⟨σc, hσc, hb⟩ := h π hπ
  exact ⟨σc, hσc, (realisesB_iff _ _ _ _ _ _ _).1 hb⟩

/-- **overstatement without the message**: the matching behaviour of the entity is realised by
none of the 8 pure profiles.  It has no parameters. -/
theorem noMsg_not_noOverstate :
    ¬ NoOverstate (fine false) coarse p keep cs (profsNoMsg.map (pol false)) ys := by
  intro h
  have hm : cmatch ∈ cs :=
    List.mem_flatMap.2 ⟨true, by simp, List.mem_flatMap.2 ⟨true, by simp,
      List.mem_flatMap.2 ⟨false, by simp, List.mem_map.2 ⟨false, by simp, rfl⟩⟩⟩⟩
  obtain ⟨σf, hσf, hr⟩ := h cmatch hm
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hσf
  exact match_not_realised_pure π hπ hr

/-- **with the message neither**: the 16 listed profiles and the entity's 16 pure behaviours
realise each other (`tell_noOverstate` and `tell_noUnderstate`).  It has no parameters. -/
theorem tell_noOverstate :
    NoOverstate (fine true) coarse p keep cs (profsTell.map (pol true)) ys := by
  have h : (cs.all fun σc => profsTell.any fun π =>
      realisesB (fine true) coarse p keep (pol true π) σc ys) = true := by decide +kernel
  simp only [List.all_eq_true, List.any_eq_true] at h
  intro σc hσc
  obtain ⟨π, hπ, hb⟩ := h σc hσc
  exact ⟨pol true π, List.mem_map.2 ⟨π, hπ, rfl⟩, (realisesB_iff _ _ _ _ _ _ _).1 hb⟩

/-- the other half: every one of the 16 listed profiles realises one of the entity's pure
behaviours.  It has no parameters. -/
theorem tell_noUnderstate :
    NoUnderstate (fine true) coarse p keep cs (profsTell.map (pol true)) ys := by
  have h : (profsTell.all fun π => cs.any fun σc =>
      realisesB (fine true) coarse p keep (pol true π) σc ys) = true := by decide +kernel
  simp only [List.all_eq_true, List.any_eq_true] at h
  intro σf hσf
  obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hσf
  obtain ⟨σc, hσc, hb⟩ := h π hπ
  exact ⟨σc, hσc, (realisesB_iff _ _ _ _ _ _ _).1 hb⟩

end SafeAgents.CoinExample
