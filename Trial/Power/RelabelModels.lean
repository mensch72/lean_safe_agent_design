import Trial.Power.Relabel
import SafeAgents.Power.RelabelSeq
import SafeAgents.Models.RelabelPolicy
import SafeAgents.Models.Domains.RoundCopy
import SafeAgents.Power.Axioms.PaperGAC

/-!
# Trial: relabelling of profiles, joint policies, goal sets, records and world models (task 3.3)

The second trial file of plan task 3.3, after `Trial/Power/Relabel.lean` (signatures, game
forms, state policies).  A relabelling of a whole model renames, besides the signature and the
states, the goal labels (`γ`) and the aims (`α`).  As before these are relations (ruling 107):

* `Profile.RelabelledAlong`, `InfoPolicy.RelabelledAlong`: profiles and joint policies;
* `GoalSet.RelabelledAlong`: goal sets with volume (carrier, meanings, aims, volumes);
* `HumanModel.RelabelledAlong`: records; `WorldModel.RelabelledAlong`: world models.

Invariance, proved: the state policy of a closed model (`closeWith_relabelled`,
`aimed_relabelled`), the capability of a waypoint sequence (`seqCap_eq`), the capabilities of
the goals of a record (`capability_eq`, `cap_eq`), and the paper's GAC as an abstract object
(`paperGAC_relabelled`), for a rule family with the same rates along the relabelling.

The candidate axiom on abstract objects of level C is `AxiomRelabelC`; the paper's GAC satisfies
it for every rule family that is invariant under relabelling (`paperGAC_axiomRelabelC`), in
particular for the paper's family (`RuleFamily.paper_relabelInvariant`).

## Choices to revisit (for review)

* Profiles, joint policies and the importance are carried **entry by entry**, as the laws of the
  form are (`Trial/Power/Relabel.lean`).
* A joint policy reads a tuple of information states; the tuples of the two models correspond
  when the entry at the image of every mover is the image of the entry.
* The meanings of the goals correspond through `Meaning.comap`: the goal with the label `g`
  holds at a state iff the goal with the label `γ g` holds at its image.
* `AxiomRelabelC` is a candidate axiom (a definition, not an axiom of Lean).  It asks nothing of
  the rule component of the object; `RuleFamily.RelabelInvariant` is the matching property of a
  rule family.
-/

namespace SafeAgents

variable {S S' : GameSig} {X X' K D : Type} {Γ Γ' A A' : Type}

/-! ### The relations -/

/-- **a profile relabelled along a relabelling of signatures**: `π'` at the images of an event
type and an information state is `π` there with the actions renamed, entry by entry.

* `S`, `S'`: the signatures
* `K`: the scalars
* `ρ`: the relabelling of the signatures
* `π`: the first profile
* `π'`: the second profile

The result is the proposition `∀ e b, π' (ρ.E e) (ρ.B b) = (π e b).map ρ.A`. -/
def Profile.RelabelledAlong (ρ : S.Relabelling S') (π : Profile S K) (π' : Profile S' K) :
    Prop :=
  ∀ e b, π' (ρ.E e) (ρ.B b) = (π e b).map ρ.A

/-- **a joint policy relabelled along a relabelling of signatures**: at the image of an event
type and at a tuple of information states that corresponds to the tuple `t` (its entry at the
image of every mover is the image of the entry of `t`), `τ'` is `τ` at `t` with the actions
renamed, entry by entry.

* `S`, `S'`: the signatures
* `K`: the scalars
* `ρ`: the relabelling of the signatures
* `τ`: the first joint policy
* `τ'`: the second joint policy

The result is the proposition: for every event type `e` and all tuples `t`, `t'` with
`t' (ρ.M i) = (t i).map ρ.B` for every mover `i`, `τ' (ρ.E e) t' = (τ e t).map ρ.A`. -/
def InfoPolicy.RelabelledAlong (ρ : S.Relabelling S') (τ : InfoPolicy S K)
    (τ' : InfoPolicy S' K) : Prop :=
  ∀ e t t', (∀ i, t' (ρ.M i) = (t i).map ρ.B) → τ' (ρ.E e) t' = (τ e t).map ρ.A

/-- **a goal set relabelled along bijections** of the goal labels `γ`, of the aims `α` and of
the states `f`: the label `γ g` is a goal of `𝒢'` iff `g` is one of `𝒢`; the goal `g` holds at a
state iff the goal `γ g` holds at its image (the meaning of `g` is that of `γ g` read through
`f`); the aims of `γ g` are those of `g`, renamed, in their order; the volumes agree.

* `Γ`, `Γ'`: the goal labels
* `A`, `A'`: the aims
* `X`, `X'`: the states
* `K`: the scalars
* `γ`: the bijection of the goal labels
* `α`: the bijection of the aims
* `f`: the bijection of the states
* `𝒢`: the first goal set
* `𝒢'`: the second goal set

The result is a proposition, the conjunction of the four fields. -/
structure GoalSet.RelabelledAlong (γ : Γ ≃ Γ') (α : A ≃ A') (f : X ≃ X')
    (𝒢 : GoalSet Γ A X K) (𝒢' : GoalSet Γ' A' X' K) : Prop where
  /-- the image of a label is a goal iff the label is

  * `g`: the goal label -/
  carrier : ∀ g, 𝒢'.carrier (γ g) ↔ 𝒢.carrier g
  /-- the meaning of a label is the meaning of its image, read through the map of states

  * `g`: the goal label -/
  meaning : ∀ g, 𝒢.meaning g = (𝒢'.meaning (γ g)).comap f
  /-- the aims of the image of a label are the aims of the label, renamed, in their order

  * `g`: the goal label -/
  aims : ∀ g, 𝒢'.aims (γ g) = (𝒢.aims g).map α
  /-- the volume of the image of a label is the volume of the label

  * `g`: the goal label -/
  volume : ∀ g, 𝒢'.volume (γ g) = 𝒢.volume g

/-- **a record relabelled along bijections**: `H'` is the record `H` with the names of the
signature changed along `ρ`, the goal labels along `γ`, the aims along `α` and the states along
`f`.  Own movers, the lists of relevant humans (in their order), the goal sets, the believed
joint policies (with and without an aim) and the weights of the humans are carried.

* `S`, `S'`: the signatures
* `Γ`, `Γ'`, `A`, `A'`, `X`, `X'`: the goal labels, the aims and the states
* `K`: the scalars
* `ρ`: the relabelling of the signatures
* `γ`: the bijection of the goal labels
* `α`: the bijection of the aims
* `f`: the bijection of the states
* `H`: the first record
* `H'`: the second record

The result is a proposition, the conjunction of the six fields. -/
structure HumanModel.RelabelledAlong (ρ : S.Relabelling S') (γ : Γ ≃ Γ') (α : A ≃ A')
    (f : X ≃ X') (H : HumanModel S (GoalSet Γ A X K) A X K)
    (H' : HumanModel S' (GoalSet Γ' A' X' K) A' X' K) : Prop where
  /-- the image of a mover is an own mover iff the mover is

  * `i`: the mover -/
  own : ∀ i, H'.own (ρ.M i) = H.own i
  /-- the relevant humans at the image of a state are the images of the relevant humans

  * `x`: the state -/
  relevant : ∀ x, H'.relevant (f x) = (H.relevant x).map ρ.M
  /-- the goal set of the image of a human is the goal set of the human, relabelled

  * `i`: the human -/
  goals : ∀ i, (H.goals i).RelabelledAlong γ α f (H'.goals (ρ.M i))
  /-- the believed joint policy under the image of an aim of the image of a human is the
  believed joint policy under the aim, relabelled

  * `i`: the human
  * `a`: the aim -/
  cond : ∀ i a, (H.cond i a).RelabelledAlong ρ (H'.cond (ρ.M i) (α a))
  /-- the believed joint policy without an aim is carried -/
  joint : H.joint.RelabelledAlong ρ H'.joint
  /-- the weight of the image of a human is the weight of the human

  * `i`: the human -/
  weight : ∀ i, H'.weight (ρ.M i) = H.weight i

/-- **a world model relabelled along bijections**: the game form is relabelled
(`EventGameForm.RelabelledAlong`) and the importance of the second model is the image of the
importance of the first, entry by entry.

* `S`, `S'`: the signatures
* `X`, `X'`: the states
* `K`, `D`: the scalars and the laws of waiting times
* `ρ`: the relabelling of the signatures
* `f`: the bijection of the states
* `W`: the first world model
* `W'`: the second world model

The result is a proposition, the conjunction of the two fields. -/
structure WorldModel.RelabelledAlong (ρ : S.Relabelling S') (f : X ≃ X')
    (W : WorldModel S X K D) (W' : WorldModel S' X' K D) : Prop where
  /-- the game form of the second model is that of the first, relabelled -/
  form : W.toEventGameForm.RelabelledAlong ρ f W'.toEventGameForm
  /-- the importance of the second model is the image of the importance of the first -/
  importance : W'.importance = W.importance.map f

/-! ### Closed models and waypoint sequences -/

namespace EventGameForm.RelabelledAlong

variable {ρ : S.Relabelling S'} {f : X ≃ X'} {G : EventGameForm S X K D}
  {G' : EventGameForm S' X' K D}

/-- **the state policy of a closed model is carried**: for relabelled forms, own movers that
correspond, and relabelled profiles and joint policies, the state policies of the two closed
models are relabelled.

* `hown`, `hπ`, `hτ`: `∀ (i : S.M), own' (ρ.M i) = own i`; `Profile.RelabelledAlong ρ π π'`;
  `InfoPolicy.RelabelledAlong ρ τ τ'`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `own`, `own'`: the own movers of the two modellers, with `hown`: `own' (ρ.M i) = own i`
* `π`, `π'`: the two profiles, with `hπ`: `π'` is `π` relabelled
* `τ`, `τ'`: the two joint policies, with `hτ`: `τ'` is `τ` relabelled

The result is `(G.closeWith own π τ).RelabelledAlong ρ f (G'.closeWith own' π' τ')`. -/
theorem closeWith_relabelled (h : G.RelabelledAlong ρ f G') {own : S.M → Bool}
    {own' : S'.M → Bool} (hown : ∀ i, own' (ρ.M i) = own i) {π : Profile S K}
    {π' : Profile S' K} (hπ : π.RelabelledAlong ρ π') {τ : InfoPolicy S K}
    {τ' : InfoPolicy S' K} (hτ : τ.RelabelledAlong ρ τ') :
    (G.closeWith own π τ).RelabelledAlong ρ f (G'.closeWith own' π' τ') := fun e y =>
  EventGameForm.closeWith_map G G' ρ.M ρ.E ρ.B f ρ.kind_eq ρ.owner_eq h.info hown
    (R := fun d d' => d' = d.map ρ.A) hπ hτ e y

/-- **the capability of a waypoint sequence is invariant under relabelling**: for relabelled
forms, weights that agree at a move and its image, legs that correspond one by one (relabelled
state policies, cells that agree at a state and its image) and boundary values that agree, the
capabilities agree at a state and its image.

* `hw`, `hcont`: `∀ (m : Move S X), w' (Move.map (⇑ρ.E) (⇑ρ.A) (⇑f) m) = w m`; `∀ (x : X) (j : ℕ),
  cont' (f x) j = cont x j`
* `hlegs`: `List.Forall₂ (fun l l' ↦ StatePolicy.RelabelledAlong ρ f l.1 l'.1 ∧ ∀ (x : X), l'.2 (f
  x) = l.2 x) legs legs'`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `[Semiring K]`: the scalars form a semiring
* `ρ`, `f`, `G`, `G'`: the relabelling of the signatures, the bijection of the states and the two
  game forms
* `h`: `G'` is `G` relabelled along `ρ` and `f`
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `legs`, `legs'`: the legs of the two sequences, with `hlegs`: they correspond one by one
* `cont`, `cont'`: the boundary values, with `hcont`: `cont' (f x) j = cont x j`
* `x`: the state

The result is `G'.seqCap w' legs' cont' (f x) = G.seqCap w legs cont x`. -/
theorem seqCap_eq [Semiring K] (h : G.RelabelledAlong ρ f G') {w : Move S X → K}
    {w' : Move S' X' → K} (hw : ∀ m, w' (m.map ρ.E ρ.A f) = w m) {legs : List (Leg S X K)}
    {legs' : List (Leg S' X' K)}
    (hlegs : List.Forall₂
      (fun l l' => l.1.RelabelledAlong ρ f l'.1 ∧ ∀ x, l'.2 (f x) = l.2 x) legs legs')
    {cont : X → ℕ → K} {cont' : X' → ℕ → K} (hcont : ∀ x j, cont' (f x) j = cont x j) (x : X) :
    G'.seqCap w' legs' cont' (f x) = G.seqCap w legs cont x :=
  EventGameForm.seqCap_map G G' ρ.E ρ.A f h.isTerminal_eq h.rank h.wp hw
    (hlegs.imp fun _ _ hl => ⟨h.moveLaw_eq hl.1, hl.2⟩) hcont x

end EventGameForm.RelabelledAlong

/-! ### The capabilities of a record -/

namespace HumanModel.RelabelledAlong

variable {ρ : S.Relabelling S'} {γ : Γ ≃ Γ'} {α : A ≃ A'} {f : X ≃ X'}
  {H : HumanModel S (GoalSet Γ A X K) A X K} {H' : HumanModel S' (GoalSet Γ' A' X' K) A' X' K}
  {G : EventGameForm S X K D} {G' : EventGameForm S' X' K D} {π : Profile S K}
  {π' : Profile S' K}

/-- **the aimed policy is carried**: the state policy under which the model is evaluated while
the image of the human `h` aims at the image of the aim `a` is the one for `h` and `a`,
relabelled.

* `hH`, `hG`, `hπ`: `HumanModel.RelabelledAlong ρ γ α f H H'`; `EventGameForm.RelabelledAlong ρ f G
  G'`; `Profile.RelabelledAlong ρ π π'`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `Γ`, `Γ'`, `A`, `A'`: the goal labels and the aims
* `ρ`, `γ`, `α`, `f`: the relabelling of the signatures and the bijections of the goal labels,
  the aims and the states
* `H`, `H'`: the two records, with `hH`: `H'` is `H` relabelled
* `G`, `G'`: the two game forms, with `hG`: `G'` is `G` relabelled
* `π`, `π'`: the two profiles, with `hπ`: `π'` is `π` relabelled
* `h`: the human
* `a`: the aim

The result is `(H.aimed G π h a).RelabelledAlong ρ f (H'.aimed G' π' (ρ.M h) (α a))`. -/
theorem aimed_relabelled (hH : H.RelabelledAlong ρ γ α f H') (hG : G.RelabelledAlong ρ f G')
    (hπ : π.RelabelledAlong ρ π') (h : S.M) (a : A) :
    (H.aimed G π h a).RelabelledAlong ρ f (H'.aimed G' π' (ρ.M h) (α a)) :=
  hG.closeWith_relabelled hH.own hπ (hH.cond h a)

/-- **the capability for a meaning and a list of aims is invariant under relabelling**: the
capability of the image of the human for a meaning of the second model and the images of the
aims, at the image of a state, is the capability of the human for that meaning read through the
map of states and the aims, at the state.

* `hH`, `hG`, `hπ`, `hw`: `HumanModel.RelabelledAlong ρ γ α f H H'`; `EventGameForm.RelabelledAlong
  ρ f G G'`; `Profile.RelabelledAlong ρ π π'`; `∀ (m : Move S X), w' (Move.map (⇑ρ.E) (⇑ρ.A) (⇑f) m)
  = w m`
* `hcont`: `∀ (x : X) (j : ℕ), cont' (f x) j = cont x j`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `[Semiring K]`: the scalars form a semiring
* `Γ`, `Γ'`, `A`, `A'`: the goal labels and the aims
* `ρ`, `γ`, `α`, `f`: the relabelling of the signatures and the bijections of the goal labels,
  the aims and the states
* `H`, `H'`: the two records, with `hH`: `H'` is `H` relabelled
* `G`, `G'`: the two game forms, with `hG`: `G'` is `G` relabelled
* `π`, `π'`: the two profiles, with `hπ`: `π'` is `π` relabelled
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `cont`, `cont'`: the boundary values, with `hcont`: `cont' (f x) j = cont x j`
* `h`: the human
* `m'`: the meaning, on the states of the second model
* `as`: the aims, of the first model
* `x`: the state

The result is the equation of the two capabilities. -/
theorem capability_eq [Semiring K] (hH : H.RelabelledAlong ρ γ α f H')
    (hG : G.RelabelledAlong ρ f G') (hπ : π.RelabelledAlong ρ π') {w : Move S X → K}
    {w' : Move S' X' → K} (hw : ∀ m, w' (m.map ρ.E ρ.A f) = w m) {cont : X → ℕ → K}
    {cont' : X' → ℕ → K} (hcont : ∀ x j, cont' (f x) j = cont x j) (h : S.M)
    (m' : Meaning X') (as : List A) (x : X) :
    H'.capability G' w' π' (ρ.M h) cont' m' (as.map α) (f x)
      = H.capability G w π h cont (m'.comap f) as x := by
  cases m' with
  | reach t' =>
    rcases as with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · rfl
    · show G'.gac w' (H'.aimed G' π' (ρ.M h) (α a)) t' (fun x => cont' x 0) (f x)
        = G.gac w (H.aimed G π h a) (fun y => t' (f y)) (fun x => cont x 0) x
      exact hG.gac_eq (hH.aimed_relabelled hG hπ h a) hw (fun _ => rfl) (fun x => hcont x 0) x
    · rfl
  | waypoints cells' =>
    show G'.seqCap w' (((as.map α).map (H'.aimed G' π' (ρ.M h))).zip cells') cont' (f x)
      = G.seqCap w ((as.map (H.aimed G π h)).zip (cells'.map fun c y => c (f y))) cont x
    refine hG.seqCap_eq hw ?_ hcont x
    induction as generalizing cells' with
    | nil => simp
    | cons a as ih =>
      cases cells' with
      | nil => simp
      | cons c cells' =>
        simp only [List.map_cons, List.zip_cons_cons, List.forall₂_cons]
        exact ⟨⟨hH.aimed_relabelled hG hπ h a, fun _ => trivial⟩, ih cells'⟩

/-- **the capabilities of the goals of a record are invariant under relabelling**: the
capability of the image of the human `h` for the image of the goal label `g`, at the image of a
state, is the capability of `h` for `g` at the state.

* `hH`, `hG`, `hπ`, `hw`: `HumanModel.RelabelledAlong ρ γ α f H H'`; `EventGameForm.RelabelledAlong
  ρ f G G'`; `Profile.RelabelledAlong ρ π π'`; `∀ (m : Move S X), w' (Move.map (⇑ρ.E) (⇑ρ.A) (⇑f) m)
  = w m`
* `hcont`: `∀ (x : X) (j : ℕ), cont' (f x) j = cont x j`
* `S`, `S'`, `X`, `X'`, `K`, `D`: the signatures, the states, the scalars and the laws of waiting
  times
* `[Semiring K]`: the scalars form a semiring
* `Γ`, `Γ'`, `A`, `A'`: the goal labels and the aims
* `ρ`, `γ`, `α`, `f`: the relabelling of the signatures and the bijections of the goal labels,
  the aims and the states
* `H`, `H'`: the two records, with `hH`: `H'` is `H` relabelled
* `G`, `G'`: the two game forms, with `hG`: `G'` is `G` relabelled
* `π`, `π'`: the two profiles, with `hπ`: `π'` is `π` relabelled
* `w`, `w'`: the weights of the moves, with `hw`: equal at a move and its image
* `cont`, `cont'`: the boundary values, with `hcont`: `cont' (f x) j = cont x j`
* `h`: the human
* `g`: the goal label
* `x`: the state

The result is `H'.cap G' w' π' (ρ.M h) cont' (γ g) (f x) = H.cap G w π h cont g x`. -/
theorem cap_eq [Semiring K] (hH : H.RelabelledAlong ρ γ α f H')
    (hG : G.RelabelledAlong ρ f G') (hπ : π.RelabelledAlong ρ π') {w : Move S X → K}
    {w' : Move S' X' → K} (hw : ∀ m, w' (m.map ρ.E ρ.A f) = w m) {cont : X → ℕ → K}
    {cont' : X' → ℕ → K} (hcont : ∀ x j, cont' (f x) j = cont x j) (h : S.M) (g : Γ) (x : X) :
    H'.cap G' w' π' (ρ.M h) cont' (γ g) (f x) = H.cap G w π h cont g x := by
  unfold HumanModel.cap
  rw [(hH.goals h).aims g, (hH.goals h).meaning g]
  exact hH.capability_eq hG hπ hw hcont h _ _ x

end HumanModel.RelabelledAlong

/-! ### The paper's GAC as an abstract object, and the candidate axiom of level C -/

/-- **a rule family invariant under relabelling**: for every pair of world models of which the
second is the first relabelled, the rules of the two models agree along the bijections of the
movers and of the states (`RuleFamily.SameAlong`).

* `K`: the scalars
* `ρr`: the rule family

The result is a proposition. -/
def RuleFamily.RelabelInvariant (ρr : RuleFamily K) : Prop :=
  ∀ {S S' : GameSig} {X X' : Type} (ρ : S.Relabelling S') (f : X ≃ X')
    (W : WorldModel S X K) (W' : WorldModel S' X' K),
    W.RelabelledAlong ρ f W' → ρr.SameAlong W W' ρ.M f

/-- the paper's rule family is invariant under relabelling

* `K`: the scalars
* `dr`, `dh`: the robot's pair and the humans' pair

The result is `(RuleFamily.paper dr dh).RelabelInvariant`. -/
theorem RuleFamily.paper_relabelInvariant (dr dh : Discount K) :
    (RuleFamily.paper dr dh).RelabelInvariant :=
  fun ρ f W W' _ => RuleFamily.paper_sameAlong dr dh W W' ρ.M f

/-- **the paper's GAC is invariant under relabelling**: for relabelled world models, records
and profiles, and a rule family with the same rates in the two models along the bijections, the
value at the images of a human, a goal label and a state is the value at them.

* `hW`, `hH`, `hπ`: `WorldModel.RelabelledAlong ρ f W W'`; `HumanModel.RelabelledAlong ρ γ α f H
  H'`; `Profile.RelabelledAlong ρ π π'`
* `S`, `S'`, `X`, `X'`: the signatures and the states
* `Γ`, `Γ'`, `A`, `A'`: the goal labels and the aims
* `ρ`, `γ`, `α`, `f`: the relabelling of the signatures and the bijections of the goal labels,
  the aims and the states
* `ρr`: the rule family
* `W`, `W'`: the two world models over ℝ, with `hW`: `W'` is `W` relabelled
* `H`, `H'`: the two records, with `hH`: `H'` is `H` relabelled
* `π`, `π'`: the two profiles, with `hπ`: `π'` is `π` relabelled
* `hρ`: the rules of `W` and `W'` agree along `ρ.M` and `f`
* `h`: the human
* `g`: the goal label
* `x`: the state

The result is
`(paperGAC ρr).val W' H' π' (ρ.M h) (γ g) (f x) = (paperGAC ρr).val W H π h g x`. -/
theorem paperGAC_relabelled {ρ : S.Relabelling S'} {γ : Γ ≃ Γ'} {α : A ≃ A'} {f : X ≃ X'}
    (ρr : RuleFamily ℝ) {W : WorldModel S X ℝ} {W' : WorldModel S' X' ℝ}
    (hW : W.RelabelledAlong ρ f W') {H : HumanModel S (GoalSet Γ A X ℝ) A X ℝ}
    {H' : HumanModel S' (GoalSet Γ' A' X' ℝ) A' X' ℝ} (hH : H.RelabelledAlong ρ γ α f H')
    {π : Profile S ℝ} {π' : Profile S' ℝ} (hπ : π.RelabelledAlong ρ π')
    (hρ : ρr.SameAlong W W' ρ.M f) (h : S.M) (g : Γ) (x : X) :
    (paperGAC ρr).val W' H' π' (ρ.M h) (γ g) (f x) = (paperGAC ρr).val W H π h g x := by
  show H'.cap W'.toEventGameForm ((ρr W').weight W'.toEventGameForm (some (ρ.M h))) π' (ρ.M h)
      (fun _ _ => 0) (γ g) (f x)
    = H.cap W.toEventGameForm ((ρr W).weight W.toEventGameForm (some h)) π h (fun _ _ => 0) g x
  refine hH.cap_eq hW.form hπ (fun m => ?_) (fun _ _ => rfl) h g x
  show WaitLaw.discount ((ρr W').rate (some (ρ.M h)) (f m.src))
      ((ρr W').factor (some (ρ.M h)) (f m.src)) (W'.hold (m.map ρ.E ρ.A f))
    = WaitLaw.discount ((ρr W).rate (some h) m.src) ((ρr W).factor (some h) m.src) (W.hold m)
  rw [hW.form.hold m, (hρ (some h) m.src).1, (hρ (some h) m.src).2]
  rfl

/-- **candidate axiom: GAC is invariant under relabelling** (level C, general layer).  For
every pair of models of which the second is the first with the movers, event types, information
states, actions, states, goal labels and aims renamed by bijections, and for relabelled
profiles, the value of the object at the images of a human, a goal label and a state is its
value at them.  A definition, not an axiom of Lean.

Why this form: an abstract object is any function of the model, so it can read the names; the
axiom says that it does not.  The relation is the entrywise one, which relates the fewest
pairs, so the axiom asks the least.

* `K`: the scalars
* `C`: the GAC object

The result is a proposition. -/
def AxiomRelabelC (C : GACObject K) : Prop :=
  ∀ {S S' : GameSig} {Γ Γ' A A' X X' : Type} (ρ : S.Relabelling S') (γ : Γ ≃ Γ') (α : A ≃ A')
    (f : X ≃ X') (W : WorldModel S X K) (W' : WorldModel S' X' K)
    (H : HumanModel S (GoalSet Γ A X K) A X K) (H' : HumanModel S' (GoalSet Γ' A' X' K) A' X' K)
    (π : Profile S K) (π' : Profile S' K), W.RelabelledAlong ρ f W' →
    H.RelabelledAlong ρ γ α f H' → π.RelabelledAlong ρ π' →
    ∀ h g x, C.val W' H' π' (ρ.M h) (γ g) (f x) = C.val W H π h g x

/-- **the paper's GAC satisfies the candidate axiom of relabelling**, for every rule family
that is invariant under relabelling.

* `ρr`: the rule family over ℝ
* `hρ`: `ρr` is invariant under relabelling

The result is `AxiomRelabelC (paperGAC ρr)`. -/
theorem paperGAC_axiomRelabelC (ρr : RuleFamily ℝ) (hρ : ρr.RelabelInvariant) :
    AxiomRelabelC (paperGAC ρr) :=
  fun ρ _ _ f W W' _ _ _ _ hW hH hπ h g x =>
    paperGAC_relabelled ρr hW hH hπ (hρ ρ f W W' hW) h g x

end SafeAgents
