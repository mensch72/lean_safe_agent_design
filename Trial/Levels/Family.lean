import SafeAgents.Core.Linear

/-!
# Trial: families of models of partial scope: the definitions (plan task 6.1)

A modeller holds several models at the same time. Each describes a part of reality, starts
somewhere and stops at its *exits*, and describes its part more or less coarsely. Specification:
`notes/model-families.md`, Sections 2, 7 and 9. Definitions for review (plan rule 37).

* `PartModel`: what a linear quantity reads from one model under a fixed behaviour: the exits, the
  payments, the weighted moves. No order, no rank and no weight of a state is asked for.
* `PartLink`: a link from one model to another: the correspondence of states and the hand-overs,
  each with the law of the state at which the other model is entered (ruling 24).
* `ModelFamily`: the models and the links. No law relates them (ruling 15).
* `PassRule`: which link is used where. It belongs to the metric, not to the family (ruling 15).
* `ModelFamily.IsValue`: **the joined system** of the note, Section 7.2, as its three lines: at a
  hand-over the mean over the entry law, at another exit the input, elsewhere the payment and the
  weighted mean over the landings. `ModelFamily.isValue_iff`: it is one linear system `v = c + K v`
  with the constant `joinPay` and the kernel `joinKern`, of the form that the core solves.
* `ModelFamily.isValue_iff_cut`: **the route by inputs** (ruling 16): the values solve the joined
  system exactly if in each model by itself they solve its own system, with the inputs at its
  blind spots computed from the values in the other models.
* `PartModel.alone`: a family of one model; its joined system is that of the model
  (`ModelFamily.alone_isValue_iff`).

Where the readings come from (game forms, steps): `FamilyStep.lean`. When the joined system has
exactly one solution: `FamilyPosed.lean`, with examples in `FamilyCycle.lean`. *Consistent* and
*contained*: `FamilyConsistent.lean`, `FamilyMean.lean`, `FamilyContained.lean`. Two models side by
side: `FamilySide.lean`.
-/

namespace SafeAgents

/-! ## One model -/

/-- **What a linear quantity reads from one model of partial scope**, for a fixed behaviour of all
players and with the weights of the metric (its discounting, and for a capability the target). It
is a reading of a model and not the model: rates, targets and policies are arguments of a metric
(rulings 16 and 27).

Choices. (1) An exit is a flag, and payments and moves are not read there: the model says nothing
beyond its exits. A state at which the *world* ends is no exit; it has no moves, and its payment is
what the quantity collects at the end. (2) A step under one action is a state of the reading, if a
metric needs it as a place of its own (`stepPart`, `FamilyStep.lean`). (3) No rank: whether play
ends is a property of the family (`FamilyPosed.lean`).

* `K`: the scalars, the weights of the moves
* `V`: the values of the quantity
* `X`: the states of the model
* `[Zero K]`: the weight 0 of a landing that does not occur

The result is the type of such readings. -/
structure PartModel (K V X : Type) [Zero K] where
  /-- the exits: the states at which the description of the model ends -/
  exit : X → Bool
  /-- the payments: what the quantity collects in the mean on one move from a state -/
  pay : X → V
  /-- the moves: from each state the landings of one move with their weights; the weights lose mass
  where time passes -/
  kern : Kern K X X

/-- **A value in one model by itself**, with an input at every exit: the note's single-level
formula with boundary values.

* `K`, `V`, `X`: as in `PartModel` (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the values form a module over the scalars
* `M`: the model
* `b`: the inputs, read at the exits only
* `v`: the candidate value of each state

The result is the proposition that `v` solves the system of `M` with the inputs `b`. -/
structure PartModel.IsValue {K V X : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    (M : PartModel K V X) (b v : X → V) : Prop where
  /-- at an exit the value is the input -/
  stop : ∀ x, M.exit x = true → v x = b x
  /-- elsewhere it is the payment and the weighted mean over the landings -/
  move : ∀ x, M.exit x = false → v x = M.pay x + Meas.expect (M.kern x) v

/-! ## Links and families -/

/-- **A link** from a model with the states `X` to a model with the states `Y`. The way back is a
link of its own, from `Y` to `X`; for a narrower model beneath a wider one its hand-overs are the
map of the exits. Two models may be linked in one direction, in both, or not at all.

Choices. (1) The entry law is a datum of the link and of neither model (ruling 24). (2) The
correspondence `same` is read by no value; it serves to name properties (`PartLink.Fits`). (3) No
law: hand-overs need not fit the correspondence, and the two models may disagree where they
overlap (ruling 15).

* `K`: the scalars, the weights of the laws
* `X`: the states of the model that the link leaves
* `Y`: the states of the model that it enters
* `[Zero K]`: the weight 0

The result is the type of such links. -/
structure PartLink (K X Y : Type) [Zero K] where
  /-- the correspondence: `same x y` says that `x` and `y` can describe the same situation -/
  same : X → Y → Prop
  /-- the hand-overs: `some ε` where the description can pass to the other model, with the law `ε`
  of its state there (a point mass if the other model has one state for the situation, a spread law
  if it is finer there); `none` where it cannot -/
  hand : X → Option (Meas K Y)

/-- **The hand-overs fit the correspondence**: a named property of a link, no law.

* `K`, `X`, `Y`: as in `PartLink` (implicit)
* `[Zero K]`: the weight 0
* `L`: the link

The result is the proposition that every entry law charges only states that correspond to the state
at which the description passes on. -/
def PartLink.Fits {K X Y : Type} [Zero K] (L : PartLink K X Y) : Prop :=
  ∀ x ε, L.hand x = some ε → ∀ y ∈ ε.support, L.same x y

/-- **The entry laws are probabilities**: a named property of a link, no law.

* `K`, `X`, `Y`: as in `PartLink` (implicit)
* `[Semiring K]`, `[LE K]`: the arithmetic and the order of the weights
* `L`: the link

The result is a proposition. -/
def PartLink.EntryProb {K X Y : Type} [Semiring K] [LE K] (L : PartLink K X Y) : Prop :=
  ∀ x ε, L.hand x = some ε → Meas.IsProb ε

/-- **A family of models of partial scope**, as a linear quantity reads it: one model for each
index, and a link for each ordered pair. A family has finitely many models; `[Finite ι]` is asked
where a theorem needs it.

Choices. (1) No order between the models, no coarsest model and no tree; each model has its own
states and its own exits, and none is a piece of another (rulings 11 and 13). (2) No law relates
two models or a model and a link; *consistent* and *contained* are named properties (ruling 15).
(3) A model may be linked to itself.

* `K`, `V`: the scalars and the values, as in `PartModel`
* `ι`: the indices of the models
* `St`: the states of each model
* `[Zero K]`: the weight 0

The result is the type of such families. -/
structure ModelFamily (K V ι : Type) (St : ι → Type) [Zero K] where
  /-- the model at each index -/
  model : (i : ι) → PartModel K V (St i)
  /-- the link from the model `i` to the model `j` -/
  link : (i j : ι) → PartLink K (St i) (St j)

/-- **A place of a family**: the model in use and its present state.

* `ι`: the indices of the models
* `St`: the states of each model

The result is the disjoint union of the sets of states. -/
abbrev Place (ι : Type) (St : ι → Type) : Type := Σ i, St i

/-- **The rule that says which link is used where**: at a place, the model into which the
description passes, or `none` if it stays. A metric that reads two models says which one it uses
where (ruling 15), so the rule is an argument of the value, next to the inputs.

* `ι`, `St`: as in `Place`

The result is the type of such rules. -/
abbrev PassRule (ι : Type) (St : ι → Type) : Type := Place ι St → Option ι

namespace ModelFamily

variable {K V ι : Type} {St : ι → Type}

section Semiring

variable [Semiring K]

/-- **The hand-over at a place** under a rule: if the rule names a model and the link into it has a
hand-over here, the entry law, as a law on the places; else none, and the model in use goes on.

* `K`, `V`, `ι`, `St`: as in `ModelFamily` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `F`: the family
* `r`: the rule of the metric
* `p`: the place

The result is the law of the next place, or `none`. -/
noncomputable def handAt (F : ModelFamily K V ι St) (r : PassRule ι St) (p : Place ι St) :
    Option (Meas K (Place ι St)) :=
  (r p).bind fun j => ((F.link p.1 j).hand p.2).map (Meas.map (Sigma.mk j))

/-- the hand-over at a place where the rule names a link that has one.

* `K`, `V`, `ι`, `St`: as in `ModelFamily` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `F`, `r`, `p`: the family, the rule and the place, as in `handAt`
* `j`: the model that the rule names (implicit)
* `ε`: the entry law of the link (implicit)
* `hj`: the rule names `j`
* `hε`: the link into `j` has the entry law `ε` at the place

The result is that `handAt` is the image of `ε` on the places of the model `j`. -/
theorem handAt_eq (F : ModelFamily K V ι St) {r : PassRule ι St} {p : Place ι St} {j : ι}
    {ε : Meas K (St j)} (hj : r p = some j) (hε : (F.link p.1 j).hand p.2 = some ε) :
    F.handAt r p = some (Meas.map (Sigma.mk j) ε) := by
  simp [handAt, hj, hε]

/-- where the rule names no model, nothing is handed over.

* `K`, `V`, `ι`, `St`: as in `ModelFamily` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `F`, `r`, `p`: the family, the rule and the place, as in `handAt`
* `h`: the rule names no model at `p`

The result is `F.handAt r p = none`. -/
theorem handAt_none (F : ModelFamily K V ι St) {r : PassRule ι St} {p : Place ι St}
    (h : r p = none) : F.handAt r p = none := by
  simp [handAt, h]

/-! ## The joined system -/

variable [AddCommMonoid V] [Module K V]

/-- **A value in the family**: a solution of the joined system on the places, in the three lines of
the note, Section 7.2.

Choices. (1) A hand-over takes no time, pays nothing and is no move: nothing happens in reality
when the description changes. (2) Where the rule uses a link, the model's own payment and moves are
not read, also at a state that is no exit; so a finer model can stand beneath a state of a coarser
one. (3) The inputs `b` are held next to the metric and not in the family (ruling 16); they are
read at the exits at which no link is used.

* `K`, `V`, `ι`, `St`: as in `ModelFamily` (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the values form a module over the scalars
* `F`: the family
* `r`: the rule that says which link is used where
* `b`: the inputs at the exits of the family
* `v`: the candidate value of each place

The result is the proposition that `v` solves the joined system. -/
structure IsValue (F : ModelFamily K V ι St) (r : PassRule ι St) (b v : Place ι St → V) :
    Prop where
  /-- at a hand-over the value is the mean over the entry law -/
  hand : ∀ p ε, F.handAt r p = some ε → v p = Meas.expect ε v
  /-- at an exit at which no link is used it is the input -/
  stop : ∀ p, F.handAt r p = none → (F.model p.1).exit p.2 = true → v p = b p
  /-- elsewhere it is the payment and the weighted mean over the landings in the same model -/
  move : ∀ p, F.handAt r p = none → (F.model p.1).exit p.2 = false →
    v p = (F.model p.1).pay p.2 + Meas.expect ((F.model p.1).kern p.2) fun x => v ⟨p.1, x⟩

/-- the constant of the joined system: 0 at a hand-over, the input at another exit, else the
payment.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`: as in `IsValue`
* `F`, `r`, `b`: the family, the rule and the inputs
* `p`: the place

The result is a value. -/
noncomputable def joinPay (F : ModelFamily K V ι St) (r : PassRule ι St) (b : Place ι St → V)
    (p : Place ι St) : V :=
  match F.handAt r p with
  | some _ => 0
  | none => if (F.model p.1).exit p.2 then b p else (F.model p.1).pay p.2

/-- the kernel of the joined system: the entry law at a hand-over, nothing at another exit, else
the moves of the model in use.

* `K`, `V`, `ι`, `St`, `[Semiring K]`: as in `IsValue`
* `F`, `r`: the family and the rule

The result is a kernel on the places. -/
noncomputable def joinKern (F : ModelFamily K V ι St) (r : PassRule ι St) :
    Kern K (Place ι St) (Place ι St) := fun p =>
  match F.handAt r p with
  | some ε => ε
  | none => if (F.model p.1).exit p.2 then 0 else Meas.map (Sigma.mk p.1) ((F.model p.1).kern p.2)

omit [Module K V] in
/-- the constant at a hand-over is 0.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`: as in `IsValue`
* `F`, `r`, `b`, `p`: as in `joinPay`
* `ε`: the law of the hand-over (implicit)
* `h`: the hand-over at `p` has the law `ε`

The result is `F.joinPay r b p = 0`. -/
theorem joinPay_hand (F : ModelFamily K V ι St) {r : PassRule ι St} (b : Place ι St → V)
    {p : Place ι St} {ε : Meas K (Place ι St)} (h : F.handAt r p = some ε) :
    F.joinPay r b p = 0 := by
  simp only [joinPay, h]

omit [Module K V] in
/-- the constant at an exit at which no link is used is the input.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`: as in `IsValue`
* `F`, `r`, `b`, `p`: as in `joinPay`
* `h`: no link is used at `p`
* `he`: `p` is an exit of its model

The result is `F.joinPay r b p = b p`. -/
theorem joinPay_stop (F : ModelFamily K V ι St) {r : PassRule ι St} (b : Place ι St → V)
    {p : Place ι St} (h : F.handAt r p = none) (he : (F.model p.1).exit p.2 = true) :
    F.joinPay r b p = b p := by
  simp only [joinPay, h, he, ite_true]

omit [Module K V] in
/-- the constant at a state in use is the payment of the model.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`: as in `IsValue`
* `F`, `r`, `b`, `p`: as in `joinPay`
* `h`: no link is used at `p`
* `he`: `p` is no exit of its model

The result is `F.joinPay r b p = (F.model p.1).pay p.2`. -/
theorem joinPay_move (F : ModelFamily K V ι St) {r : PassRule ι St} (b : Place ι St → V)
    {p : Place ι St} (h : F.handAt r p = none) (he : (F.model p.1).exit p.2 = false) :
    F.joinPay r b p = (F.model p.1).pay p.2 := by
  simp [joinPay, h, he]

omit [AddCommMonoid V] [Module K V] in
/-- the kernel at a hand-over is the entry law.

* `K`, `V`, `ι`, `St`, `[Semiring K]`: as in `IsValue`
* `F`, `r`, `p`: as in `joinPay`
* `ε`: the law of the hand-over (implicit)
* `h`: the hand-over at `p` has the law `ε`

The result is `F.joinKern r p = ε`. -/
theorem joinKern_hand (F : ModelFamily K V ι St) {r : PassRule ι St} {p : Place ι St}
    {ε : Meas K (Place ι St)} (h : F.handAt r p = some ε) : F.joinKern r p = ε := by
  simp only [joinKern, h]

omit [AddCommMonoid V] [Module K V] in
/-- no weight leaves an exit at which no link is used.

* `K`, `V`, `ι`, `St`, `[Semiring K]`: as in `IsValue`
* `F`, `r`, `p`: as in `joinPay`
* `h`: no link is used at `p`
* `he`: `p` is an exit of its model

The result is `F.joinKern r p = 0`. -/
theorem joinKern_stop (F : ModelFamily K V ι St) {r : PassRule ι St} {p : Place ι St}
    (h : F.handAt r p = none) (he : (F.model p.1).exit p.2 = true) : F.joinKern r p = 0 := by
  simp only [joinKern, h, he, ite_true]

omit [AddCommMonoid V] [Module K V] in
/-- the kernel at a state in use is that of the model.

* `K`, `V`, `ι`, `St`, `[Semiring K]`: as in `IsValue`
* `F`, `r`, `p`: as in `joinPay`
* `h`: no link is used at `p`
* `he`: `p` is no exit of its model

The result is the image of the model's moves on the places. -/
theorem joinKern_move (F : ModelFamily K V ι St) {r : PassRule ι St} {p : Place ι St}
    (h : F.handAt r p = none) (he : (F.model p.1).exit p.2 = false) :
    F.joinKern r p = Meas.map (Sigma.mk p.1) ((F.model p.1).kern p.2) := by
  simp [joinKern, h, he]

/-- **The joined system is one linear system** `v = c + K v` on the places, with the constant
`joinPay` and the kernel `joinKern`.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `IsValue`
* `F`, `r`, `b`: the family, the rule and the inputs
* `v`: the candidate value

The result is the equivalence of the three lines and the linear system. -/
theorem isValue_iff (F : ModelFamily K V ι St) (r : PassRule ι St) (b v : Place ι St → V) :
    F.IsValue r b v ↔ ∀ p, v p = F.joinPay r b p + Meas.expect (F.joinKern r p) v := by
  constructor
  · intro h p
    cases hp : F.handAt r p with
    | some ε => rw [F.joinPay_hand b hp, F.joinKern_hand hp, zero_add]; exact h.hand p ε hp
    | none =>
      cases he : (F.model p.1).exit p.2 with
      | true =>
        rw [F.joinPay_stop b hp he, F.joinKern_stop hp he, Meas.expect_zero, add_zero]
        exact h.stop p hp he
      | false =>
        rw [F.joinPay_move b hp he, F.joinKern_move hp he, Meas.expect_map]
        exact h.move p hp he
  · intro h
    refine ⟨fun p ε hp => ?_, fun p hp he => ?_, fun p hp he => ?_⟩
    · have e := h p
      rwa [F.joinPay_hand b hp, F.joinKern_hand hp, zero_add] at e
    · have e := h p
      rwa [F.joinPay_stop b hp he, F.joinKern_stop hp he, Meas.expect_zero, add_zero] at e
    · have e := h p
      rwa [F.joinPay_move b hp he, F.joinKern_move hp he, Meas.expect_map] at e

/-! ## The route by inputs -/

/-- **A model of the family by itself**, cut at all its blind spots: its exits and the states at
which the rule passes the description on.

* `K`, `V`, `ι`, `St`, `[Semiring K]`: as in `IsValue`
* `F`, `r`: the family and the rule
* `i`: the model

The result is the model `i` with these states as exits. -/
noncomputable def cut (F : ModelFamily K V ι St) (r : PassRule ι St) (i : ι) :
    PartModel K V (St i) :=
  { F.model i with exit := fun x => (F.handAt r ⟨i, x⟩).isSome || (F.model i).exit x }

/-- **The inputs at the blind spots of one model** (ruling 16): where a link is used, computed from
the values in the other models, as their mean over the entry law; elsewhere the given input, an
estimate of the modeller.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `IsValue`
* `F`, `r`, `b`: the family, the rule and the given inputs
* `v`: the values of the places
* `i`: the model
* `x`: its state, read where `F.cut r i` has an exit

The result is a value. -/
noncomputable def inputs (F : ModelFamily K V ι St) (r : PassRule ι St) (b v : Place ι St → V)
    (i : ι) (x : St i) : V :=
  match F.handAt r ⟨i, x⟩ with
  | some ε => Meas.expect ε v
  | none => b ⟨i, x⟩

/-- **The two routes agree**: `v` solves the joined system exactly if in every model by itself it
solves the system of this model, with the inputs at its blind spots taken from the values in the
others. No rank and no condition on the family is needed.

* `K`, `V`, `ι`, `St`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `IsValue`
* `F`, `r`, `b`: the family, the rule and the inputs at the exits of the family
* `v`: the candidate value of each place

The result is the equivalence. -/
theorem isValue_iff_cut (F : ModelFamily K V ι St) (r : PassRule ι St) (b v : Place ι St → V) :
    F.IsValue r b v ↔
      ∀ i, (F.cut r i).IsValue (F.inputs r b v i) fun x => v ⟨i, x⟩ := by
  constructor
  · intro h i
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · cases hp : F.handAt r ⟨i, x⟩ with
      | some ε => simpa only [inputs, hp] using h.hand ⟨i, x⟩ ε hp
      | none =>
        have he : (F.model i).exit x = true := by simpa [cut, hp] using hx
        simpa only [inputs, hp] using h.stop ⟨i, x⟩ hp he
    · obtain ⟨hp, he⟩ : F.handAt r ⟨i, x⟩ = none ∧ (F.model i).exit x = false := by
        simpa [cut] using hx
      exact h.move ⟨i, x⟩ hp he
  · intro h
    refine ⟨fun p ε hp => ?_, fun p hp he => ?_, fun p hp he => ?_⟩
    · have e := (h p.1).stop p.2 (by simp [cut, hp])
      simpa only [inputs, hp] using e
    · have e := (h p.1).stop p.2 (by simp [cut, he])
      simpa only [inputs, hp] using e
    · exact (h p.1).move p.2 (by simp [cut, hp, he])

/-- **A family of one model** without a hand-over: the single-level case.

* `K`, `V`, `X`: as in `PartModel` (implicit)
* `[Zero K]`: the weight 0
* `M`: the model

The result is a family with one index, linked to itself by a link without hand-overs. -/
def _root_.SafeAgents.PartModel.alone {K V X : Type} [Zero K] (M : PartModel K V X) :
    ModelFamily K V Unit (fun _ => X) where
  model _ := M
  link _ _ := { same := Eq, hand := fun _ => none }

/-- **In a family of one model the joined system is the system of the model**, whatever the rule.

* `K`, `V`, `X`, `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `PartModel.IsValue`
* `M`: the model
* `r`: the rule, which has nothing to choose
* `b`, `v`: the inputs and the candidate value, as functions of the place

The result is the equivalence of the two notions of a value. -/
theorem alone_isValue_iff {K V X : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    (M : PartModel K V X) (r : PassRule Unit fun _ => X) (b v : Place Unit (fun _ => X) → V) :
    M.alone.IsValue r b v ↔ M.IsValue (fun x => b ⟨(), x⟩) fun x => v ⟨(), x⟩ := by
  have hn : ∀ p, M.alone.handAt r p = none := fun p => by
    cases h : r p <;> simp [handAt, h, PartModel.alone]
  constructor
  · intro h
    exact ⟨fun x hx => h.stop ⟨(), x⟩ (hn _) hx, fun x hx => h.move ⟨(), x⟩ (hn _) hx⟩
  · intro h
    exact ⟨fun p ε hp => by simp [hn p] at hp, fun p _ hx => h.stop p.2 hx,
      fun p _ hx => h.move p.2 hx⟩

end Semiring

end ModelFamily

end SafeAgents
