import SafeAgents.Models.GoalSets

/-!
# The modeller's record of the other players

The record (`HumanModel`) with its weights per counted player, its laws, the policies under which a
metric evaluates a model closed with it (`HumanModel.aimed`, `HumanModel.plain`), and the named
properties of the believed behaviour, the paper's setting among them. The capability of a goal read
from the record reads the goal-attainment capability of `SafeAgents/Power/Metrics.lean`, so it is in
`SafeAgents/Power/Axioms/Capability.lean`.

Moved from `Trial/Models/Humans.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification: `notes/model-design.md`,
Sections 6.1 to 6.3.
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

structure HumanModel (S : GameSig) (F A X K : Type) where
  own : S.M → Bool
  relevant : X → List S.M
  goals : S.M → F
  cond : S.M → A → InfoPolicy S K
  joint : InfoPolicy S K
  weight : S.M → K

/-- the believed players: the movers whose behaviour the record states -/
abbrev HumanModel.believed (H : HumanModel S F A X K) : S.M → Bool :=
  _root_.SafeAgents.believed S H.own

/-! ## Section 6.2: its laws

Stated for a form, and used at the form inside the world model (Section 4.2).  They read the goal
families through `fam` and ask nothing of a volume; being a policy is as in Section 3.4. -/

structure HumanModel.WF [Semiring K] [PartialOrder K] (G : EventGameForm S X K D)
    (fam : F → GoalFamily Γ A M) (H : HumanModel S F A X K) : Prop where
  own_player : ∀ i, H.own i = true → S.kind i = Kind.player
  relevant_nodup : ∀ x, (H.relevant x).Nodup
  relevant_believed : ∀ x, ∀ h ∈ H.relevant x, H.believed h = true
  joint_isPolicy : H.joint.IsPolicyOn G H.believed
  cond_isPolicy : ∀ x, ∀ h ∈ H.relevant x, ∀ g, (fam (H.goals h)).carrier g →
    ∀ a ∈ (fam (H.goals h)).aims g, (H.cond h a).IsPolicyOn G H.believed

/-- the policy under which the model is evaluated while `h` aims at `a` -/
def HumanModel.aimed (H : HumanModel S F A X K) (G : EventGameForm S X K D) (π : Profile S K)
    (h : S.M) (a : A) : StatePolicy S X K :=
  G.closeWith H.own π (H.cond h a)

/-- the policy under which the model is evaluated when nobody's goal is conditioned on -/
def HumanModel.plain (H : HumanModel S F A X K) (G : EventGameForm S X K D) (π : Profile S K) :
    StatePolicy S X K :=
  G.closeWith H.own π H.joint

theorem HumanModel.aimed_isPolicy [Semiring K] [PartialOrder K] {G : EventGameForm S X K D}
    {fam : F → GoalFamily Γ A M} {H : HumanModel S F A X K} (hH : H.WF G fam) {π : Profile S K}
    (hπ : π.IsPolicy) {x : X} {h : S.M} (hh : h ∈ H.relevant x) {g : Γ}
    (hg : (fam (H.goals h)).carrier g) {a : A} (ha : a ∈ (fam (H.goals h)).aims g) :
    (H.aimed G π h a).IsPolicyAtDraws G :=
  G.closeWith_isPolicy H.own hπ (hH.cond_isPolicy x h hh g hg a ha)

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

/-- the moves of the event that starts at `x`: up to and including the first move that ends an
event (`k` bounds their number) -/
def EventGameForm.eventLaw [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) :
    ℕ → X → FinDist K (List (Move S X))
  | 0, _ => FinDist.pure []
  | k + 1, x => (G.moveLaw σ x).bind fun m =>
      if G.wp m.e m.y then FinDist.pure [m] else (eventLaw G σ k m.dst).map (m :: ·)

/-- an event starts at `x`: every move into `x` ends an event -/
def EventGameForm.EventStart [Semiring K] (G : EventGameForm S X K D) (x : X) : Prop :=
  ∀ m, G.IsMove m → m.dst = x → G.wp m.e m.y = true

/-- what the players other than `h` do in a list of moves -/
def othersPart [DecidableEq S.M] (h : S.M) (ms : List (Move S X)) : List (S.E × S.A) :=
  (ms.filter fun m => decide (S.owner m.e ≠ h)).map fun m => (m.e, m.a)

/-- the law of what the players other than `h` do in the event that starts at `x` -/
def EventGameForm.othersLaw [DecidableEq S.M] [Semiring K] (G : EventGameForm S X K D) (h : S.M)
    (σ : StatePolicy S X K) (x : X) : FinDist K (List (S.E × S.A)) :=
  (G.eventLaw σ (G.rank x + 1) x).map (othersPart h)

/-- the players other than `h` do not react to the aim of `h`: at every state that is not
terminal and at which an event starts, the law of what they do in the event is the same for the
aims of all goals of `h` -/
def HumanModel.OthersIgnoreAim [DecidableEq S.M] [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K D) (fam : F → GoalFamily Γ A M) (h : S.M) : Prop :=
  ∀ (π : Profile S K) (g g' : Γ), (fam (H.goals h)).carrier g → (fam (H.goals h)).carrier g' →
    ∀ a ∈ (fam (H.goals h)).aims g, ∀ a' ∈ (fam (H.goals h)).aims g', ∀ x,
      G.EventStart x → G.isTerminal x = false →
        (G.othersLaw h (H.aimed G π h a) x).toFinsupp
          = (G.othersLaw h (H.aimed G π h a') x).toFinsupp

/-- the players other than `h` behave as under the policy that is not conditioned -/
def HumanModel.OthersAsJoint [DecidableEq S.M] [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K D) (fam : F → GoalFamily Γ A M) (h : S.M) : Prop :=
  ∀ (π : Profile S K) (g : Γ), (fam (H.goals h)).carrier g →
    ∀ a ∈ (fam (H.goals h)).aims g, ∀ x, G.EventStart x → G.isTerminal x = false →
      (G.othersLaw h (H.aimed G π h a) x).toFinsupp
        = (G.othersLaw h (H.plain G π) x).toFinsupp

theorem HumanModel.OthersAsJoint.ignoreAim [DecidableEq S.M] [Semiring K]
    {H : HumanModel S F A X K} {G : EventGameForm S X K D} {fam : F → GoalFamily Γ A M} {h : S.M}
    (hH : H.OthersAsJoint G fam h) : H.OthersIgnoreAim G fam h :=
  fun π g g' hg hg' a ha a' ha' x hx ht =>
    (hH π g hg a ha x hx ht).trans (hH π g' hg' a' ha' x hx ht).symm

def HumanModel.Uncorrelated [Semiring K] (H : HumanModel S F A X K) : Prop :=
  H.joint.Uncorrelated H.believed ∧ ∀ h a, (H.cond h a).Uncorrelated H.believed

/-- goal sets with volume: every goal of every relevant human has the volume 1 -/
def HumanModel.Unweighted [One K] (H : HumanModel S (GoalSet Γ A X K) A X K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, (H.goals h).Unweighted

/-- **unit weights** (ruling 58): every counted player stands for one human, the default and the
paper's case.  (`Unweighted` is about the volumes of the goals.) -/
def HumanModel.UnitWeights [One K] (H : HumanModel S F A X K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, H.weight h = 1

/-- **positive weights**: every counted player has a positive weight; a hypothesis of the
statements that need it (the weighted readings), not a law (Section 6.8) -/
def HumanModel.PosWeights [Zero K] [LT K] (H : HumanModel S F A X K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, 0 < H.weight h

/-- the goal sets are the trajectory goal sets of the world model, with one yardstick -/
def HumanModel.TrajectoryGoals [DivisionRing K] [LT K]
    (H : HumanModel S (GoalSet (List C) C X K) C X K) (W : WorldModel S X K D)
    (cell : C → X → Bool) (p₀ : K) : Prop :=
  ∀ x, ∀ h ∈ H.relevant x, H.goals h = GoalSet.trajectory W cell p₀

/-! ### The paper's setting, as a property of a record

The paper's equation (1) reads a product, and a policy of the others that does not depend on the
goal of `h`: inside the framework, uncorrelated at the draws and `OthersIgnoreAim` for every human
that is relevant at some state (Section 6.6). -/

/-- the record is uncorrelated at the draws: the joint law, and the law under every aim of a goal
in the carrier of a human who is relevant at some state (draws exist only at states that are
not terminal); as `OthersIgnoreAim` and `cond_isPolicy` are restricted -/
def HumanModel.UncorrelatedAtDraws [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K D) (fam : F → GoalFamily Γ A M) : Prop :=
  H.joint.UncorrelatedAtDraws G H.believed ∧
    ∀ x, ∀ h ∈ H.relevant x, ∀ g, (fam (H.goals h)).carrier g →
      ∀ a ∈ (fam (H.goals h)).aims g, (H.cond h a).UncorrelatedAtDraws G H.believed

/-- a record that is uncorrelated at every tuple is uncorrelated at the draws -/
theorem HumanModel.uncorrelatedAtDraws_of_uncorrelated [Semiring K] {H : HumanModel S F A X K}
    (hH : H.Uncorrelated) (G : EventGameForm S X K D) (fam : F → GoalFamily Γ A M) :
    H.UncorrelatedAtDraws G fam :=
  ⟨hH.1.atDraws G, fun _ _ _ _ _ a _ => (hH.2 _ a).atDraws G⟩

/-- the paper's setting: the believed behaviour is uncorrelated at the draws, and the players
other than a relevant human do not react to the aim of that human -/
def HumanModel.PaperSetting [DecidableEq S.M] [Semiring K] (H : HumanModel S F A X K)
    (G : EventGameForm S X K D) (fam : F → GoalFamily Γ A M) : Prop :=
  H.UncorrelatedAtDraws G fam ∧ ∀ x, ∀ h ∈ H.relevant x, H.OthersIgnoreAim G fam h

end SafeAgents
