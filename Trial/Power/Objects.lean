import Trial.Power.Sync

/-!
# Trial: the abstract objects of the power metrics (step 8 of the batch)

The specification is `notes/model-design.md`, Section 8.1, with Section 6.7 for the objects per
human of the other orders of aggregation.  A level of a metric first exists as an *abstract
object*: a function on the models of a domain, without a formula (plan decision 16).  The axioms
of part (e) are predicates on these objects.  No formula is here, and nothing here is a metric.

## What is here

* **How an object takes discounting** (ruling 27; ruling 38: no model has a time unit).
  `Discount`: a rate with its factor function, where `factor d` stands for `e^(−rate·d)` at the
  duration `d`; `Discount.Fits` says so over the real numbers, and `Discount.ofRate` is the pair
  that fits.  `DiscountRule`: a `Discount` for the robot (`none`) and for each human (`some h`),
  at each state; `DiscountRule.weight` is the weight per move that it gives;
  `DiscountRule.paper` is the rule of the paper's candidate, one pair for the robot and one for
  all humans.  A rule is the metric's, the same in all models of one modeller (ruling 20 (ii));
  no model is mentioned in `Fits`.
* **On the general layer**: `GACObject`, `IPObject`, `CountObject`, `PPObject`, `TPObject`,
  `LPObject`, each a function of a world model, a record over goal sets with volume, a discount
  rule and the modeller's own policy, and then of what it evaluates; `GACObjectAt` for models
  with blind spots (ruling 30), whose data are given for each human and goal; `ITPObject` and
  `ILPObject`, a human's power along one trajectory and over time and trajectories (ruling 36).
* **On the models of the first domain as a type** (`SyncModel`): `SyncGACObject`,
  `SyncIPObject`, `SyncCountObject`, `SyncPPObject`, `SyncTPObject`, `SyncLPObject`,
  `SyncITPObject`, `SyncILPObject`.  They take no discount rule: every round of every model of
  the first domain has the duration 1, so the factors of a round are fixed with the object.

Each object is a structure with one field, `val`, a function of the model for all types of
states, actions and labels.  The values lie in the scalars of the model (plan decision 15).

## What the arguments are

* **The modeller's own policy** is the parameter of plan decision 13: on a `SyncModel` the
  robot's policy, on the general layer a profile, of which the parts of the modeller's own movers
  are read.  `LPObject` and `ILPObject` take a second profile, which generates the law of the
  paths (`H.plain W.toEventGameForm π′`).
* **The humans whose power counts** (ruling 12) are an argument of the aggregating objects: on
  the general layer a function of the state, by default the record's field `relevant`; in the
  first domain, whose population is constant, one list.  Which of them an object sums at which
  state is the rule of its candidate (ruling 28).
* **Every general object takes the whole discount rule**; which entries it reads is its own.

## Readings and choices

* Recommendations of Section 11.1 followed: the twelve objects are objects of models without
  exits and without blind spots, and a candidate for models with blind spots is an object
  `GACObjectAt K D` with the type of its data chosen by the candidate (item 8); `CountObject` is
  an object of its own (item 15); the aggregating objects take the humans whose power counts as
  an argument (item 14).
* Open (Section 6.7): the axioms of the orders through lives, their treatment of births and
  deaths, and which factor they use.  None of this is decided by a type here.
* `DiscountRule.paper_fits` is a small statement that the specification does not print.

## Awkward spots

* **An object is a function on all models**, also on those outside a domain, where no axiom
  speaks about it.  The alternative, a function that takes a proof of membership, would make
  every statement carry that proof.
* **The two lists differ in their arguments** (the discount rule, the second profile, histories
  in place of lists of states), so part (e) needs, for the predicate, the definitions that fix
  these arguments in the first domain.
* **Structures that differ only in their arguments.**  A structure is used instead of a plain
  function type because a variable of a function type with implicit arguments is elaborated with
  its implicit arguments filled in at once.
-/

namespace SafeAgents

variable {S : GameSig} {X K : Type}

/-! ### How an object takes discounting (ruling 27) -/

/-- **one rate of a metric with its factor function**: the rate per unit of time, and the
factor of every duration, which stands for `e^(−rate·d)` (the paper's candidate has two such
pairs: one for the robot, one for all humans) -/
structure Discount (K : Type) where
  /-- the rate per unit of time -/
  rate : K
  /-- the factor of a duration -/
  factor : K → K

/-- the weight function on laws of waiting times that it gives -/
def Discount.weight [Field K] (d : Discount K) : WaitLaw K → K :=
  WaitLaw.discount d.rate d.factor

/-- **over the real numbers the factor function is the one that the rate determines**,
`t ↦ e^(−ωt)`, at every duration.  No model is mentioned. -/
def Discount.Fits (d : Discount ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → d.factor t = expFactor d.rate t

/-- the pair of a rate over the real numbers that fits -/
noncomputable def Discount.ofRate (ω : ℝ) : Discount ℝ := ⟨ω, expFactor ω⟩

theorem Discount.ofRate_fits (ω : ℝ) : (Discount.ofRate ω).Fits := fun _ _ => rfl

/-- **how a metric discounts in a model** (ruling 27): for the robot (`none`) and for each human
(`some h`) a rate and its factor function, both of which may depend on the state at which a move
starts -/
structure DiscountRule (S : GameSig) (X K : Type) where
  /-- the rate per unit of time, for a person at a state -/
  rate : Option S.M → X → K
  /-- its factor function -/
  factor : Option S.M → X → K → K

/-- the weight per move that the rule gives for the robot or for a human -/
def DiscountRule.weight [Field K] (d : DiscountRule S X K) (G : EventGameForm S X K)
    (i : Option S.M) : Move S X → K :=
  fun m => WaitLaw.discount (d.rate i m.src) (d.factor i m.src) (G.hold m)

/-- over the real numbers every factor function is the one that its rate determines -/
def DiscountRule.Fits {S : GameSig} {X : Type} (d : DiscountRule S X ℝ) : Prop :=
  ∀ i x, ∀ t : ℝ, 0 ≤ t → d.factor i x t = expFactor (d.rate i x) t

/-- **the rule of the paper's candidate**: one pair for the robot and one for all humans, the
same at every state; the pair of two rates is a parameter of this candidate only -/
def DiscountRule.paper (dr dh : Discount K) : DiscountRule S X K where
  rate := fun i _ => if i.isSome then dh.rate else dr.rate
  factor := fun i _ => if i.isSome then dh.factor else dr.factor

/-- for a human it gives the weight of the humans' pair, for the robot that of the robot's -/
theorem DiscountRule.paper_weight [Field K] (dr dh : Discount K) (G : EventGameForm S X K)
    (h : S.M) :
    (DiscountRule.paper dr dh).weight G (some h) = G.weight dh.weight ∧
      (DiscountRule.paper dr dh).weight G none = G.weight dr.weight := by
  constructor <;> funext m <;> rfl

/-- the paper's rule of two pairs that fit is a rule that fits -/
theorem DiscountRule.paper_fits {S : GameSig} {X : Type} {dr dh : Discount ℝ} (hr : dr.Fits)
    (hh : dh.Fits) : (DiscountRule.paper dr dh : DiscountRule S X ℝ).Fits := by
  intro i x t ht
  cases i with
  | none => exact hr t ht
  | some _ => exact hh t ht

/-! ### On the general layer -/

/-- **The goal-attainment capability as an abstract object**: `val W H d π h g x` is the
capability of the human `h` for the goal `g` at the state `x`, under the own policy `π`. -/
structure GACObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K → S.M → Γ → X → K

/-- **Individual power as an abstract object**: `val W H d π h x`. -/
structure IPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K → S.M → X → K

/-- **The trajectory count as an abstract object**: `val W H d π h x`.  It is polymorphic in the
labels; statements about the count on trajectory goals take `HumanModel.TrajectoryGoals` as a
hypothesis.  It has the type of `IPObject`; the two differ in the axioms stated for them. -/
structure CountObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K → S.M → X → K

/-- **Present aggregate power as an abstract object**: `val W H d π who x`, for the humans
`who` whose power counts (ruling 12). -/
structure PPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K →
      (X → List S.M) → X → K

/-- **Trajectory-specific aggregate power as an abstract object**: `val W H d π who x hist`, for
the history `hist` from the state `x`. -/
structure TPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K →
      (X → List S.M) → X → List (Move S X) → K

/-- **Long-term aggregate power as an abstract object**: `val W H d π π′ who x`.  The first
profile is the own policy under which the capabilities are evaluated; the second generates the
law of the paths, `H.plain W.toEventGameForm π′` (plan decision 13). -/
structure LPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K → Profile S K →
      (X → List S.M) → X → K

/-- **An object for models with blind spots**: the candidate fixes the type `D` of the data that
it takes there (ruling 30); the data are given for each human and goal, since they depend on the
believed behaviour under the goal, on its target and on the human's rate.  The replacement
candidate takes `StepInputs S X K K` for each human and goal. -/
structure GACObjectAt (K : Type) (D : GameSig → Type → Type) where
  /-- the value, for every model -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → (S.M → Γ → D S X) →
      Profile S K → S.M → Γ → X → K

/-- **what a general object evaluates for a goal of a human, as a term**: the capability under
the record's policies for the aims, with the weight that the rule `d` gives for the human -/
noncomputable example [Field K] {Γ A : Type} (W : WorldModel S X K)
    (H : HumanModel S (GoalSet Γ A X K) A X K) (d : DiscountRule S X K) (π : Profile S K)
    (h : S.M) (g : Γ) : X → K :=
  H.cap W.toEventGameForm (d.weight W.toEventGameForm (some h)) π h (fun _ _ => 0) g

/-! ### The objects per human of the other orders of aggregation (Section 6.7, ruling 36) -/

/-- **Individual trajectory power as an abstract object**: one human's power along one
trajectory, `val W H d π h x hist`. -/
structure ITPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K →
      S.M → X → List (Move S X) → K

/-- **Individual long-term power as an abstract object**: one human's power over time and over
the trajectories, `val W H d π π′ h x`; the second profile generates the law of the paths, as in
`LPObject`. -/
structure ILPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {S : GameSig} {Γ A X : Type}, WorldModel S X K →
    HumanModel S (GoalSet Γ A X K) A X K → DiscountRule S X K → Profile S K → Profile S K →
      S.M → X → K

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
`val M πr h s` stands for the count `V_h(s)` of the trajectory-power note. -/
structure SyncCountObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → K

/-- **Present aggregate power as an abstract object** on the models of the first domain:
`val M πr who s` stands for the paper's `P(s)`, for the humans `who` whose power counts. -/
structure SyncPPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → List (Fin n) → St → K

/-- **Trajectory-specific aggregate power as an abstract object** on the models of the first
domain: `val M πr who s rest` stands for the paper's `T(s_{≥t})`, for the trajectory that starts
in `s` and continues with the states `rest`. -/
structure SyncTPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → List (Fin n) → St → List St → K

/-- **Long-term aggregate power as an abstract object** on the models of the first domain:
`val M πr who s` stands for the paper's `L(s)`. -/
structure SyncLPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → List (Fin n) → St → K

/-- **Individual trajectory power as an abstract object** on the models of the first domain:
`val M πr h s rest`. -/
structure SyncITPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → List St → K

/-- **Individual long-term power as an abstract object** on the models of the first domain:
`val M πr h s`. -/
structure SyncILPObject (K : Type) where
  /-- the value, for every model -/
  val : ∀ {n : ℕ} {St Ar Ah Γ : Type},
    SyncModel n St Ar Ah Γ K → (St → FinDist K Ar) → Fin n → St → K

end SafeAgents
