import SafeAgents.Models.GoalSets

/-!
# The modeller's record of the other players

The record (`HumanModel`) with its weights per counted player, its laws, the policies under which a
metric evaluates a model closed with it (`HumanModel.aimed`, `HumanModel.plain`), and the named
properties of the believed behaviour, the paper's setting among them. The capability of a goal read
from the record reads the goal-attainment capability of `SafeAgents/Power/Metrics.lean`, so it is in
`SafeAgents/Power/Axioms/Capability.lean`.

Specification: `notes/model-design.md`, Sections 6.1 to 6.3.

## Readings

* One record belongs to one modeller, and there is one record for each model of that modeller. In a
  modeller's model only the policy of the modeller's own movers is open; every other player, human
  or robot, is believed (ruling 17). The name `HumanModel` is older than this ruling: the record is
  about all believed players.
* One label type serves all humans of a record, so two humans may give one label different meanings.
* The record is generic in the type of its goal families: it serves goal sets with volume
  (`GoalSet`) and families without (`GoalFamily`). "Uncorrelated" for a record is asked at the draws
  of the form, and the properties about the others are stated event by event.
* No law relates `cond` to `joint`, nor the policies of two aims (ruling 26): `OthersIgnoreAim`,
  `OthersAsJoint`, `Uncorrelated`, `UncorrelatedAtDraws`, `Unweighted`, `TrajectoryGoals` and
  `PaperSetting` are named properties, hypotheses of the statements that need them.
* The field `weight` says how many humans a counted player stands for (ruling 58). `UnitWeights` is
  the default 1; `PosWeights`, positivity, is a hypothesis of the weighted readings and not a law of
  `WF`.
* The functions of the record take forms of every type `D` of laws of waiting times (ruling 85 (a));
  none of them reads `hold`, but for the weight `w` of a capability.
* Nothing here reads how a simultaneous selection of a round is written: no information map of the
  Round domain is read.
-/

namespace SafeAgents

variable {S : GameSig} {X K D Γ A C F M : Type}

/-! ## Section 6.1: the record

`own`: the modeller's own movers; all other players are the believed players (`believed`).
`relevant x`: the humans whose power counts at the state `x` (ruling 12; also an argument of the
metrics that aggregate over humans, Section 8.1).  `goals h`: the goal family of `h`, of the type
`F`.  `cond h a`: π_H(a), the believed joint policy of the believed players while `h` aims at `a`,
including the behaviour of `h` itself.  `joint`: π⁰_H, the believed joint policy when no goal is
conditioned on.  `weight h`: how many humans the counted player `h` stands for (ruling 58),
supplied by a coarse model; by default 1, which every builder states (Lean gives no default, since
it would need `One K` wherever the type is named; Section 6.8).  `HumanModel` is a working name
(see the header).

- Reading (Section 9.3): one record belongs to one modeller, one record for each of its models.
- Reading (Section 0, ruling 17): only the policy of the modeller's own movers (`own`) is open;
  every other player, human or robot, is believed.
- Reading (Section 5.1): one label type `A` serves all humans of the record, so two humans may
  give one label different meanings. -/

/-- **The modeller's record of the other players** (Section 6.1): which movers are the modeller's
own, which humans count at each state, each human's goal family, the believed joint policy of the
other players while a human aims at an aim (`π_H(a)`) and when no goal is conditioned on (`π⁰_H`),
and how many humans each counted player stands for.

* `S`: the signature of the game (movers, event types, information states, actions)
* `F`: the type of the goal families of the humans (for example `GoalSet Γ A X K`)
* `A`: the aims, one label type for all humans of the record
* `X`: the states
* `K`: the scalars, the type of the weights and probabilities

The result is the type of such records. -/
structure HumanModel (S : GameSig) (F A X K : Type) where
  /-- the modeller's own movers, whose policy is open; every other mover is believed -/
  own : S.M → Bool
  /-- the humans whose power counts at the state `x` (ruling 12) -/
  relevant : X → List S.M
  /-- the goal family of each human -/
  goals : S.M → F
  /-- `cond h a` = π_H(a): the believed joint policy of the believed players while `h` aims at `a`,
  including the behaviour of `h` itself -/
  cond : S.M → A → InfoPolicy S K
  /-- π⁰_H: the believed joint policy of the believed players when no goal is conditioned on -/
  joint : InfoPolicy S K
  /-- how many humans each counted player stands for (ruling 58); by default 1, stated by every
  builder -/
  weight : S.M → K

/-- The believed players: the movers whose behaviour the record states, those that are not the
modeller's own.

* `S`, `X`, `K`, `A`, `F`: the signature, the states, the scalars, the aims and the goal
  families of the record
* `H`: the record

The result is the indicator of the believed movers, `S.M → Bool`. -/
abbrev HumanModel.believed (H : HumanModel S F A X K) : S.M → Bool :=
  _root_.SafeAgents.believed S H.own

/-! ## Section 6.2: its laws

Stated for a form, and used at the form inside the world model (Section 4.2).  They read the goal
families through `fam` and ask nothing of a volume; being a policy is as in Section 3.4. -/

/-- **The laws of the record** (Section 6.2), stated for a form: the own movers are players, the
relevant humans are listed once and are believed, and the joint and the conditioned policies
are policies of the believed players on the form, the latter for every aim of a goal of a
relevant human.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Γ`, `A`, `F`, `M`: the goal labels, the aims, the goal families and the kind of meaning
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order in which being a policy is stated
* `G`: the event game form at which the laws are asked
* `fam`: how a goal family of type `F` is read as a `GoalFamily` (for its carrier and aims)
* `H`: the record

The result is a proposition, the conjunction of the fields. -/
structure HumanModel.WF [Semiring K] [PartialOrder K] (G : EventGameForm S X K D)
    (fam : F → GoalFamily Γ A M) (H : HumanModel S F A X K) : Prop where
  /-- every own mover of the modeller is a player (not chance, not the ambiguity agent) -/
  own_player : ∀ i, H.own i = true → S.kind i = Kind.player
  /-- at every state the relevant humans are listed without repetitions -/
  relevant_nodup : ∀ x, (H.relevant x).Nodup
  /-- every relevant human is a believed player -/
  relevant_believed : ∀ x, ∀ h ∈ H.relevant x, H.believed h = true
  /-- the joint policy π⁰_H is a policy of the believed players on `G` -/
  joint_isPolicy : H.joint.IsPolicyOn G H.believed
  /-- for every relevant human `h`, goal `g` of its family and aim `a` of `g`, the policy `π_H(a)`
  is a policy of the believed players on `G` -/
  cond_isPolicy : ∀ x, ∀ h ∈ H.relevant x, ∀ g, (fam (H.goals h)).carrier g →
    ∀ a ∈ (fam (H.goals h)).aims g, (H.cond h a).IsPolicyOn G H.believed

/-- **The policy under which the model is evaluated while `h` aims at `a`**: the closed model in
which the believed players follow `π_H(a)` and the other movers follow `π` (`closeWith`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `A`, `F`: the aims and the goal families of the record
* `H`: the record
* `G`: the event game form
* `π`: the profile of the modeller's own movers (and of chance and the ambiguity agent)
* `h`: the human whose aim is conditioned on
* `a`: the aim of `h`

The result is a state policy of `G`. -/
def HumanModel.aimed (H : HumanModel S F A X K) (G : EventGameForm S X K D) (π : Profile S K)
    (h : S.M) (a : A) : StatePolicy S X K :=
  G.closeWith H.own π (H.cond h a)

/-- **The policy under which the model is evaluated when nobody's goal is conditioned on**: the
believed players follow `π⁰_H`, the other movers `π`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `A`, `F`: the aims and the goal families of the record
* `H`: the record
* `G`: the event game form
* `π`: the profile of the modeller's own movers (and of chance and the ambiguity agent)

The result is a state policy of `G`. -/
def HumanModel.plain (H : HumanModel S F A X K) (G : EventGameForm S X K D) (π : Profile S K) :
    StatePolicy S X K :=
  G.closeWith H.own π H.joint

/-- The aimed policy is a policy at the draws of `G`, for every aim of a goal of a relevant human,
when the record satisfies its laws and `π` is a policy.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`, `A`, `F`, `M`: the goal labels, the aims, the goal families and the kind of meaning
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of being a policy
* `G`: the event game form
* `fam`: the reading of the goal families
* `H`: the record
* `hH`: the laws of the record at `G` and `fam`
* `π`: the profile of the other movers
* `hπ`: the hypothesis that `π` is a policy
* `x`: a state
* `h`: a human
* `hh`: the hypothesis that `h` is relevant at `x`
* `g`: a goal label
* `hg`: the hypothesis that `g` is a goal of the family of `h`
* `a`: an aim
* `ha`: the hypothesis that `a` is an aim of `g`

The result is `IsPolicyAtDraws` of `H.aimed G π h a`. -/
theorem HumanModel.aimed_isPolicy [Semiring K] [PartialOrder K] {G : EventGameForm S X K D}
    {fam : F → GoalFamily Γ A M} {H : HumanModel S F A X K} (hH : H.WF G fam) {π : Profile S K}
    (hπ : π.IsPolicy) {x : X} {h : S.M} (hh : h ∈ H.relevant x) {g : Γ}
    (hg : (fam (H.goals h)).carrier g) {a : A} (ha : a ∈ (fam (H.goals h)).aims g) :
    (H.aimed G π h a).IsPolicyAtDraws G :=
  G.closeWith_isPolicy H.own hπ (hH.cond_isPolicy x h hh g hg a ha)

/-- The plain policy is a policy at the draws of `G` when the record satisfies its laws and `π` is a
policy.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`, `A`, `F`, `M`: the goal labels, the aims, the goal families and the kind of meaning
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of being a policy
* `G`: the event game form
* `fam`: the reading of the goal families
* `H`: the record
* `hH`: the laws of the record at `G` and `fam`
* `π`: the profile of the other movers
* `hπ`: the hypothesis that `π` is a policy

The result is `IsPolicyAtDraws` of `H.plain G π`. -/
theorem HumanModel.plain_isPolicy [Semiring K] [PartialOrder K] {G : EventGameForm S X K D}
    {fam : F → GoalFamily Γ A M} {H : HumanModel S F A X K} (hH : H.WF G fam) {π : Profile S K}
    (hπ : π.IsPolicy) : (H.plain G π).IsPolicyAtDraws G :=
  G.closeWith_isPolicy H.own hπ hH.joint_isPolicy

/-! ## Section 6.3: named properties

`othersLaw` compares the law of what the players other than `h` do in one event, at every state
that is not terminal and where an event starts, for every own policy of the modeller, for the aims
of goals in the carrier of the goal family of `h`.  It reads `rank x + 1` moves; that this is
enough where the rank falls with every move is not proved (Section 6.3).  A limit: where a player
sees inside an event what `h` has done, the property fails although that player's rule does not
read the aim (Section 11.2, item 15). -/

/-- **The moves of the event that starts at `x`**: up to and including the first move that ends an
event (`k` bounds their number).  Mathematically the law of the list `[m₁, …, mⱼ]` of moves from
`x` under `σ` that stops at the first waypoint move, cut off after `k` moves (at depth 0 the empty
list); the weights are the undiscounted ones of `moveLaw`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the sums and products of weights
* `G`: the event game form
* `σ`: the state policy

The result is a function of the bound `k : ℕ` and the start state `x : X`, giving a weighted list
of lists of moves. -/
def EventGameForm.eventLaw [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) :
    ℕ → X → FinDist K (List (Move S X))
  | 0, _ => FinDist.pure []
  | k + 1, x => (G.moveLaw σ x).bind fun m =>
      if G.wp m.e m.y then FinDist.pure [m] else (eventLaw G σ k m.dst).map (m :: ·)

/-- **An event starts at `x`**: every move into `x` ends an event (is a waypoint move).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the arithmetic in which `IsMove` is read
* `G`: the event game form
* `x`: the state

The result is a proposition. -/
def EventGameForm.EventStart [Semiring K] (G : EventGameForm S X K D) (x : X) : Prop :=
  ∀ m, G.IsMove m → m.dst = x → G.wp m.e m.y = true

/-- What the players other than `h` do in a list of moves: the pairs (event type, action) of the
moves whose event type is not owned by `h`, in order.

* `S`, `X`: the signature and the states
* `[DecidableEq S.M]`: equality of movers is decidable
* `h`: the human whose own moves are dropped
* `ms`: the list of moves

The result is a list of pairs of an event type and an action. -/
def othersPart [DecidableEq S.M] (h : S.M) (ms : List (Move S X)) : List (S.E × S.A) :=
  (ms.filter fun m => decide (S.owner m.e ≠ h)).map fun m => (m.e, m.a)

/-- **The law of what the players other than `h` do in the event that starts at `x`**: the image of
`eventLaw` (with the bound `rank x + 1`) under `othersPart h`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[DecidableEq S.M]`: equality of movers is decidable
* `[Semiring K]`: the sums and products of weights
* `G`: the event game form
* `h`: the human whose own moves are dropped
* `σ`: the state policy
* `x`: the state at which the event starts

The result is a weighted list of lists of (event type, action) pairs. -/
def EventGameForm.othersLaw [DecidableEq S.M] [Semiring K] (G : EventGameForm S X K D) (h : S.M)
    (σ : StatePolicy S X K) (x : X) : FinDist K (List (S.E × S.A)) :=
  (G.eventLaw σ (G.rank x + 1) x).map (othersPart h)

/-- **The players other than `h` do not react to the aim of `h`**: at every state that is not
terminal and at which an event starts, the law of what they do in the event is the same for the
aims of all goals of `h`, for every own profile `π`, up to denotation.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`, `A`, `F`, `M`: the goal labels, the aims, the goal families and the kind of meaning
* `[DecidableEq S.M]`: equality of movers is decidable
* `[Semiring K]`: the sums and products of weights
* `H`: the record
* `G`: the event game form
* `fam`: the reading of the goal families
* `h`: the human

The result is a proposition. -/
def HumanModel.OthersIgnoreAim [DecidableEq S.M] [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K D) (fam : F → GoalFamily Γ A M) (h : S.M) : Prop :=
  ∀ (π : Profile S K) (g g' : Γ), (fam (H.goals h)).carrier g → (fam (H.goals h)).carrier g' →
    ∀ a ∈ (fam (H.goals h)).aims g, ∀ a' ∈ (fam (H.goals h)).aims g', ∀ x,
      G.EventStart x → G.isTerminal x = false →
        (G.othersLaw h (H.aimed G π h a) x).toFinsupp
          = (G.othersLaw h (H.aimed G π h a') x).toFinsupp

/-- **The players other than `h` behave as under the policy that is not conditioned**: for every
aim of a goal of `h`, at every event start that is not terminal, the law of what they do is that
under `H.plain G π`, for every own profile `π`, up to denotation.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`, `A`, `F`, `M`: the goal labels, the aims, the goal families and the kind of meaning
* `[DecidableEq S.M]`: equality of movers is decidable
* `[Semiring K]`: the sums and products of weights
* `H`: the record
* `G`: the event game form
* `fam`: the reading of the goal families
* `h`: the human

The result is a proposition. -/
def HumanModel.OthersAsJoint [DecidableEq S.M] [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K D) (fam : F → GoalFamily Γ A M) (h : S.M) : Prop :=
  ∀ (π : Profile S K) (g : Γ), (fam (H.goals h)).carrier g →
    ∀ a ∈ (fam (H.goals h)).aims g, ∀ x, G.EventStart x → G.isTerminal x = false →
      (G.othersLaw h (H.aimed G π h a) x).toFinsupp
        = (G.othersLaw h (H.plain G π) x).toFinsupp

/-- If the other players behave as under the plain policy, they do not react to the aim of `h`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`, `A`, `F`, `M`: the goal labels, the aims, the goal families and the kind of meaning
* `[DecidableEq S.M]`: equality of movers is decidable
* `[Semiring K]`: the sums and products of weights
* `H`: the record
* `G`: the event game form
* `fam`: the reading of the goal families
* `h`: the human
* `hH`: the hypothesis `OthersAsJoint`

The result is `OthersIgnoreAim` for the same record, form, reading and human. -/
theorem HumanModel.OthersAsJoint.ignoreAim [DecidableEq S.M] [Semiring K]
    {H : HumanModel S F A X K} {G : EventGameForm S X K D} {fam : F → GoalFamily Γ A M} {h : S.M}
    (hH : H.OthersAsJoint G fam h) : H.OthersIgnoreAim G fam h :=
  fun π g g' hg hg' a ha a' ha' x hx ht =>
    (hH π g hg a ha x hx ht).trans (hH π g' hg' a' ha' x hx ht).symm

/-- **The record is uncorrelated**: the joint policy and every conditioned policy `π_H(a)` are
uncorrelated on the believed players (every member's law is a function of its own information
state), at every tuple of information states.

* `S`, `X`, `K`, `A`, `F`: the signature, the states, the scalars, the aims and the goal families
* `[Semiring K]`: the arithmetic in which the denotations are compared
* `H`: the record

The result is a proposition. -/
def HumanModel.Uncorrelated [Semiring K] (H : HumanModel S F A X K) : Prop :=
  H.joint.Uncorrelated H.believed ∧ ∀ h a, (H.cond h a).Uncorrelated H.believed

/-- **Goal sets with volume**: every goal of every relevant human has the volume 1.

* `S`, `X`, `K`, `Γ`, `A`: the signature, the states, the scalars, the goal labels and the aims
* `[One K]`: the 1 of the scalars
* `H`: the record, whose goal families are goal sets with volume

The result is a proposition. -/
def HumanModel.Unweighted [One K] (H : HumanModel S (GoalSet Γ A X K) A X K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, (H.goals h).Unweighted

/-- **Unit weights** (ruling 58): every counted player stands for one human, the default and the
paper's case.  (`Unweighted` is about the volumes of the goals.)

* `S`, `X`, `K`, `A`, `F`: the signature, the states, the scalars, the aims and the goal families
* `[One K]`: the 1 of the scalars
* `H`: the record

The result is a proposition: `H.weight h = 1` for every human relevant at some state. -/
def HumanModel.UnitWeights [One K] (H : HumanModel S F A X K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, H.weight h = 1

/-- **Positive weights**: every counted player has a positive weight; a hypothesis of the
statements that need it (the weighted readings), not a law (Section 6.8).

* `S`, `X`, `K`, `A`, `F`: the signature, the states, the scalars, the aims and the goal families
* `[Zero K]`, `[LT K]`: the 0 and the strict order of the scalars
* `H`: the record

The result is a proposition: `0 < H.weight h` for every human relevant at some state. -/
def HumanModel.PosWeights [Zero K] [LT K] (H : HumanModel S F A X K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, 0 < H.weight h

/-- The goal sets are the trajectory goal sets of the world model, with one yardstick: every
relevant human has the goal set `GoalSet.trajectory W cell p₀`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `C`: the cell labels
* `[DivisionRing K]`, `[LT K]`: the division and order of the trajectory goal set
* `H`: the record, whose goal families are goal sets of lists of cells, with cells as aims
* `W`: the world model, whose importance measure Ψ gives the volumes
* `cell`: the set of states of each cell label
* `p₀`: the reference mass

The result is a proposition. -/
def HumanModel.TrajectoryGoals [DivisionRing K] [LT K]
    (H : HumanModel S (GoalSet (List C) C X K) C X K) (W : WorldModel S X K D)
    (cell : C → X → Bool) (p₀ : K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, H.goals h = GoalSet.trajectory W cell p₀

/-! ### The paper's setting, as a property of a record

The paper's equation (1) reads a product, and a policy of the others that does not depend on the
goal of `h`: inside the framework, uncorrelated at the draws and `OthersIgnoreAim` for every human
that is relevant at some state (Section 6.6). -/

/-- **The record is uncorrelated at the draws**: the joint law, and the law under every aim of a
goal in the carrier of a human who is relevant at some state (draws exist only at states that are
not terminal); as `OthersIgnoreAim` and `cond_isPolicy` are restricted.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`, `A`, `F`, `M`: the goal labels, the aims, the goal families and the kind of meaning
* `[Semiring K]`: the arithmetic in which the denotations are compared
* `H`: the record
* `G`: the event game form whose draws are read
* `fam`: the reading of the goal families

The result is a proposition. -/
def HumanModel.UncorrelatedAtDraws [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K D) (fam : F → GoalFamily Γ A M) : Prop :=
  H.joint.UncorrelatedAtDraws G H.believed ∧
    ∀ x, ∀ h ∈ H.relevant x, ∀ g, (fam (H.goals h)).carrier g →
      ∀ a ∈ (fam (H.goals h)).aims g, (H.cond h a).UncorrelatedAtDraws G H.believed

/-- A record that is uncorrelated at every tuple is uncorrelated at the draws.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`, `A`, `F`, `M`: the goal labels, the aims, the goal families and the kind of meaning
* `[Semiring K]`: the arithmetic in which the denotations are compared
* `H`: the record
* `hH`: the hypothesis that `H` is uncorrelated (`HumanModel.Uncorrelated`)
* `G`: the event game form
* `fam`: the reading of the goal families

The result is `H.UncorrelatedAtDraws G fam`. -/
theorem HumanModel.uncorrelatedAtDraws_of_uncorrelated [Semiring K] {H : HumanModel S F A X K}
    (hH : H.Uncorrelated) (G : EventGameForm S X K D) (fam : F → GoalFamily Γ A M) :
    H.UncorrelatedAtDraws G fam :=
  ⟨hH.1.atDraws G, fun _ _ _ _ _ a _ => (hH.2 _ a).atDraws G⟩

/-- **The paper's setting**: the believed behaviour is uncorrelated at the draws, and the players
other than a relevant human do not react to the aim of that human.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `Γ`, `A`, `F`, `M`: the goal labels, the aims, the goal families and the kind of meaning
* `[DecidableEq S.M]`: equality of movers is decidable
* `[Semiring K]`: the sums and products of weights
* `H`: the record
* `G`: the event game form
* `fam`: the reading of the goal families

The result is a proposition, the conjunction of `UncorrelatedAtDraws` and `OthersIgnoreAim` for
every human relevant at some state. -/
def HumanModel.PaperSetting [DecidableEq S.M] [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K D) (fam : F → GoalFamily Γ A M) : Prop :=
  H.UncorrelatedAtDraws G fam ∧ ∀ x, ∀ h ∈ H.relevant x, H.OthersIgnoreAim G fam h

end SafeAgents
