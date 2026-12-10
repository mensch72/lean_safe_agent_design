import Trial.Power.Data
import Trial.Power.Sync

/-!
# Trial: the abstract objects of the power metrics (plan task 2.1 (c))

The specification is Section 6.3 of `notes/power-axiomatics.md`.  A level of a metric first
exists as an *abstract object*: a function on the models of a domain, without a formula (plan
decision 16).  The axioms of part (e) are predicates on these objects.  No formula is here, and
nothing here is a metric.

## What is here

* **On the models of the first domain as a type** (`SyncModel`): `SyncGACObject`,
  `SyncIPObject`, `SyncCountObject`, `SyncPPObject`, `SyncTPObject`, `SyncLPObject`.  These are
  the paper's objects with the paper's arguments: the model, the robot's policy, and then the
  human, the goal, the state or the trajectory.
* **On event game forms with the data of part (a)**: `GACObject`, `IPObject`, `CountObject`,
  `PPObject`, `TPObject`, `LPObject`.  These are the signatures for event game forms in general,
  and they are the objects of the first domain as a predicate: an object is a function on all
  event game forms with data, and an axiom for a domain constrains it at the members of the
  domain only.

Each object is a structure with one field, `val`, which is a function of the model for every
number of humans and all types of states, actions and goal labels (for every signature, in the
second list).  The values lie in the scalars of the model (plan decision 15).

## What the arguments are

* **The policy of the AI players** is the parameter of plan decision 13: the policy model under
  which power is evaluated.  On a `SyncModel` it is the robot's policy; on an event game form it
  is a profile, of which the parts of the AI players are read (as `PowerData.pol` is a profile of
  which the part of one human is read).
* **The policy that generates the path law** is a second parameter in decision 13.  `LPObject`
  takes it as a profile of its own.  In the first domain it is determined by the model and the
  robot's policy (the humans average over their goals), so `SyncLPObject` has no such argument.
* **The aiming map** (plan Section 5.6) is an argument of `CountObject`.  In the narrower domain
  in which the count is first treated (singleton goals on trees) it is induced by the
  goal-conditioned policies (`GoalPolicy.aimVia`), so `SyncCountObject` has no such argument.
* **A trajectory** is, on a `SyncModel`, its first state and the list of the later states; on an
  event game form, a start state and a history (a list of moves), as in the core's path law.
* **No rate.**  A discount rate is a parameter of a formula (the paper's `γ_h` and `γ_r`), not
  an argument of an abstract object, and neither a datum of a model nor a parameter of the domain
  (the user's ruling, 3 December 2026).  On an event game form a formula reads the laws of the
  waiting times of the moves through a weight of every move (`EventGameForm.weight`).

## Awkward spots

* **An object is a function on all event game forms**, also on those outside the domain, where
  no axiom speaks about it.  The alternative, a function that takes a proof of membership, would
  make every statement carry that proof.
* **The two lists differ in their arguments** (the path-law profile, the aiming map, histories
  in place of lists of states), so part (e) needs, for the predicate, the definitions that fix
  these arguments in the first domain.
* **Twelve structures that differ only in their arguments.**  A structure is used instead of a
  plain function type because a variable of a function type with implicit arguments is
  elaborated with its implicit arguments filled in at once.
-/

namespace SafeAgents

/-! ### On the models of the first domain as a type -/

/-- **The goal-attainment capability as an abstract object** on the models of the first domain:
`val M πr h g s` stands for the paper's `C_h^g(s)` in the model `M` under the robot's policy
`πr`. -/
structure SyncGACObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → Γ → St → K

/-- **Individual power as an abstract object** on the models of the first domain:
`val M πr h s` stands for the paper's `I_h(s)`. -/
structure SyncIPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → K

/-- **The trajectory count as an abstract object** on the models of the first domain:
`val M πr h s` stands for the count `V_h(s)` of the trajectory-power note.  It has the type of
`SyncIPObject`; the two differ in the axioms stated for them. -/
structure SyncCountObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → K

/-- **Present aggregate power as an abstract object** on the models of the first domain:
`val M πr s` stands for the paper's `P(s)`. -/
structure SyncPPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → St → K

/-- **Trajectory-specific aggregate power as an abstract object** on the models of the first
domain: `val M πr s rest` stands for the paper's `T(s_{≥t})`, for the trajectory that starts in
`s` and continues with the states `rest`. -/
structure SyncTPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → St → List St → K

/-- **Long-term aggregate power as an abstract object** on the models of the first domain:
`val M πr s` stands for the paper's `L(s)`. -/
structure SyncLPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → St → K

/-! ### On event game forms with the data of part (a) -/

/-- **The goal-attainment capability as an abstract object** on event game forms with their goal
and policy data: `val G D π h g x` is the capability of the human `h` for the goal label `g` at
the state `x`, under the policy model `π` of the AI players. -/
structure GACObject (K : Type) where
  /-- the value, for every event game form with data -/
  val : ∀ {S : GameSig} {Γ X : Type},
    EventGameForm S X K → PowerData S Γ X K → Profile S K → S.M → Γ → X → K

/-- **Individual power as an abstract object** on event game forms with data: `val G D π h x`. -/
structure IPObject (K : Type) where
  /-- the value, for every event game form with data -/
  val : ∀ {S : GameSig} {Γ X : Type},
    EventGameForm S X K → PowerData S Γ X K → Profile S K → S.M → X → K

/-- **The trajectory count as an abstract object** on event game forms with data:
`val G D aim π h x`, with the aiming map `aim` (plan Section 5.6). -/
structure CountObject (K : Type) where
  /-- the value, for every event game form with data -/
  val : ∀ {S : GameSig} {Γ X : Type},
    EventGameForm S X K → PowerData S Γ X K → AimPolicy S X K → Profile S K → S.M → X → K

/-- **Present aggregate power as an abstract object** on event game forms with data:
`val G D π x`. -/
structure PPObject (K : Type) where
  /-- the value, for every event game form with data -/
  val : ∀ {S : GameSig} {Γ X : Type},
    EventGameForm S X K → PowerData S Γ X K → Profile S K → X → K

/-- **Trajectory-specific aggregate power as an abstract object** on event game forms with data:
`val G D π x hist`, for the history `hist` from the state `x`. -/
structure TPObject (K : Type) where
  /-- the value, for every event game form with data -/
  val : ∀ {S : GameSig} {Γ X : Type},
    EventGameForm S X K → PowerData S Γ X K → Profile S K → X → List (Move S X) → K

/-- **Long-term aggregate power as an abstract object** on event game forms with data:
`val G D π ρ x`, under the policy model `π` of the AI players and the profile `ρ` that generates
the path law (plan decision 13). -/
structure LPObject (K : Type) where
  /-- the value, for every event game form with data -/
  val : ∀ {S : GameSig} {Γ X : Type},
    EventGameForm S X K → PowerData S Γ X K → Profile S K → Profile S K → X → K

end SafeAgents
