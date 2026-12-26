import Trial.Ambiguity.WorstCase
import SafeAgents.Power.Axioms.ParPathLaw

/-!
# Ambiguity about whole trajectories: one hidden choice at the start (trial; plan task 4.6)

Often it is not known which of finitely many models `F ϑ` is right, and there is no probability over
them.  The models share the signature and the states and differ in their laws.  This is not
ambiguity that is resolved separately at each move: whatever `ϑ` is, it stays the same along a whole
trajectory.  This file reduces it to ambiguity at one move.

* `hiddenForm F θs x₀ d₀`: **the modified model**.  At its start the ambiguity agent chooses `ϑ`
  from the list `θs`; the choice is stored in the state; after it the model `F ϑ` runs from `x₀`.
  No player's information state tells which `ϑ` was chosen beyond what the information maps of `F ϑ`
  say (`hiddenForm_info`).
* `hiddenForm_wf`: it is well formed if the models `F ϑ` are.
* `hidden_pathLaw_sure`: **if the ambiguity agent chooses `ϑ` for sure, and the players' policies do
  not read `ϑ`, the path law is that of `F ϑ`**, with the first move in front of every history.  So
  every metric that is a function of the path law has the value that it has in `F ϑ`.
* `hidden_expect`: if the ambiguity agent chooses at random, the mean of a function of the history
  is the mean of the means in the models.
* `hidden_isLeast`, `hidden_core_isLeast`: **hence the least mean over all resolutions, random or not, is the least mean
  over the models `ϑ`**; to know it, one evaluates each model once.

What this does not give is a best *policy* against the worst `ϑ`: see
`Trial/Ambiguity/RobustEx.lean`.

**Status**: definitions and theorems for review (plan rule 37); note: `notes/ambiguity.md`.  No
`sorry`.
-/

namespace SafeAgents.Ambiguity

variable {S : GameSig} {Θ X K D : Type} [DecidableEq Θ] [DecidableEq X]

/-! ### The modified model -/

/-- **The signature with one more mover**, the ambiguity agent `none` who chooses the model.

* `S`: the signature of the models
* `Θ`: the names of the models
* `X`: the states of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `θs`: the list of the names to choose from

The result is a signature: the movers and the event types are those of `S` and `none`; an
information state is one of `S` or a state of the modified model (for the new mover, who sees
everything); an action is one of `S` or a name. -/
@[reducible] def hiddenSig (S : GameSig) (Θ X : Type) [DecidableEq Θ] [DecidableEq X]
    (θs : List Θ) : GameSig where
  M := Option S.M
  E := Option S.E
  B := S.B ⊕ Option (Θ × X)
  A := S.A ⊕ Θ
  kind := fun i => i.elim .ambiguity S.kind
  owner := Option.map S.owner
  menu := fun e b => match e, b with
    | none, _ => θs.map Sum.inr
    | some e, .inl b => (S.menu e b).map Sum.inl
    | some _, .inr _ => []

/-- **The modified model** of a finite family of models: first the ambiguity agent chooses the name
`ϑ` of a model, then this model runs from its start state.  A state is `none`, before the choice, or
`some (ϑ, x)`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `[Zero K]`, `[One K]`: the weights 0 and 1
* `F`: the family of the models
* `θs`: the list of the names to choose from
* `x₀`: the start state of every model
* `d₀`: the law of the waiting time of the first choice, in applications "no time"

The result is a game form over `hiddenSig S Θ X θs`.  Its first move is no waypoint; draws,
landings, waiting times and waypoints after it are those of the chosen model. -/
def hiddenForm [Zero K] [One K] (F : Θ → EventGameForm S X K D) (θs : List Θ) (x₀ : X) (d₀ : D) :
    EventGameForm (hiddenSig S Θ X θs) (Option (Θ × X)) K D where
  info := fun i z => match i, z with
    | some i, some (ϑ, x) => .inl ((F ϑ).info i x)
    | some _, none => .inr none
    | none, z => .inr z
  pre := fun z => match z with
    | none => FinDist.pure (none, none)
    | some (ϑ, x) => ((F ϑ).pre x).map fun p => (some p.1, some (ϑ, p.2))
  land := fun e z a => match e, z, a with
    | none, _, .inr ϑ => FinDist.pure (some (ϑ, x₀))
    | some e, some (ϑ, y), .inl a => ((F ϑ).land e y a).map fun x' => some (ϑ, x')
    | _, _, _ => FinDist.zero
  hold := fun m => match m.src, m.e, m.y, m.a, m.dst with
    | some (ϑ, x), some e, some (_, y), .inl a, some (_, x') => (F ϑ).hold ⟨x, e, y, a, x'⟩
    | _, _, _, _, _ => d₀
  wp := fun e z => match e, z with
    | some e, some (ϑ, y) => (F ϑ).wp e y
    | _, _ => false
  rank := fun z => match z with
    | some (ϑ, x) => (F ϑ).rank x
    | none => (θs.map fun ϑ => (F ϑ).rank x₀).foldr max 0 + 1

/-- **What the players see does not tell the model**: if all models have the same information maps,
a player has the same information state at `(ϑ, x)` and at `(ϑ', x)`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `[Zero K]`, `[One K]`: the weights 0 and 1
* `F`: the family of the models
* `θs`: the list of the names
* `x₀`: the start state
* `d₀`: the law of the waiting time of the first choice
* `hF`: the hypothesis that the models have the same information maps
* `i`: the player
* `ϑ`, `ϑ'`: two names
* `x`: the state

The result is the equation of the two information states. -/
theorem hiddenForm_info [Zero K] [One K] {F : Θ → EventGameForm S X K D} {θs : List Θ} {x₀ : X}
    {d₀ : D} (hF : ∀ ϑ ϑ', (F ϑ).info = (F ϑ').info) (i : S.M) (ϑ ϑ' : Θ) (x : X) :
    (hiddenForm F θs x₀ d₀).info (some i) (some (ϑ, x)) =
      (hiddenForm F θs x₀ d₀).info (some i) (some (ϑ', x)) := by
  show Sum.inl ((F ϑ).info i x) = Sum.inl ((F ϑ').info i x)
  rw [hF ϑ ϑ']

/-- **The state policy of the modified model**: the ambiguity agent chooses the name by the law `q`;
the players follow the state policy `σ` of the models, which does not read the name.

* `S`, `X`, `K`: the signature, the states and the scalars of the models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `θs`: the list of the names
* `q`: the law of the ambiguity agent's choice, a point mass for a sure choice
* `σ`: the players' state policy

The result is a state policy over `hiddenSig S Θ X θs`. -/
def hiddenPolicy {θs : List Θ} (q : FinDist K Θ) (σ : StatePolicy S X K) :
    StatePolicy (hiddenSig S Θ X θs) (Option (Θ × X)) K := fun e z => match e, z with
  | none, _ => q.map Sum.inr
  | some e, some (_, y) => (σ e y).map Sum.inl
  | some _, none => FinDist.zero

/-- **The profile of the modified model** that belongs to a profile of the models: each player does
what it does in the models, given its information state there.

* `S`, `X`, `K`: the signature, the states and the scalars of the models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `θs`: the list of the names
* `q`: the law of the ambiguity agent's choice
* `π`: the profile

The result is a profile of `hiddenSig S Θ X θs`. -/
def hiddenProfile {θs : List Θ} (q : FinDist K Θ) (π : Profile S K) :
    Profile (hiddenSig S Θ X θs) K := fun e b => match e, b with
  | none, _ => q.map Sum.inr
  | some e, .inl b => (π e b).map Sum.inl
  | some _, .inr _ => FinDist.zero

/-- the state policy `hiddenPolicy` is the lift of the profile `hiddenProfile`, if the models have
the same information maps: the players need not know the name to follow it.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `[Zero K]`, `[One K]`: the weights 0 and 1
* `F`: the family of the models
* `θs`: the list of the names
* `x₀`: the start state
* `d₀`: the law of the waiting time of the first choice
* `hF`: the hypothesis that the models have the same information maps
* `q`: the law of the ambiguity agent's choice
* `π`: the profile
* `ϑ₀`: a name; any will do

The result is the equation of the two state policies. -/
theorem hidden_lift [Zero K] [One K] {F : Θ → EventGameForm S X K D} {θs : List Θ} {x₀ : X} {d₀ : D}
    (hF : ∀ ϑ ϑ', (F ϑ).info = (F ϑ').info) (q : FinDist K Θ) (π : Profile S K) (ϑ₀ : Θ) :
    (hiddenForm F θs x₀ d₀).lift (hiddenProfile q π) = hiddenPolicy q ((F ϑ₀).lift π) := by
  funext e z
  match e, z with
  | none, _ => rfl
  | some e, none => rfl
  | some e, some (ϑ, y) =>
    show (π e ((F ϑ).info (S.owner e) y)).map Sum.inl = (π e ((F ϑ₀).info (S.owner e) y)).map _
    rw [hF ϑ ϑ₀]

/-! ### Path laws -/

/-- a move of a model as a move of the modified model.

* `S`, `X`: the signature and the states of the models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `θs`: the list of the names
* `ϑ`: the name of the model
* `m`: the move

The result is the same move between states that carry the name. -/
def tag {θs : List Θ} (ϑ : Θ) (m : Move S X) : Move (hiddenSig S Θ X θs) (Option (Θ × X)) :=
  ⟨some (ϑ, m.src), some m.e, some (ϑ, m.y), .inl m.a, some (ϑ, m.dst)⟩

/-- the first move of the modified model.

* `S`, `X`: the signature and the states of the models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `θs`: the list of the names
* `x₀`: the start state of the models
* `ϑ`: the name that is chosen

The result is the move from `none` to `some (ϑ, x₀)`. -/
def firstMove {θs : List Θ} (x₀ : X) (ϑ : Θ) : Move (hiddenSig S Θ X θs) (Option (Θ × X)) :=
  ⟨none, none, none, .inr ϑ, some (ϑ, x₀)⟩

/-- the move of a model for which a move of the modified model stands.

* `S`, `X`: the signature and the states of the models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `θs`: the list of the names

Applied to a move (the unnamed argument), the result is the move without the name, and nothing for
the first move. -/
def untag {θs : List Θ} : Move (hiddenSig S Θ X θs) (Option (Θ × X)) → Option (Move S X)
  | ⟨some (_, x), some e, some (_, y), .inl a, some (_, x')⟩ => some ⟨x, e, y, a, x'⟩
  | _ => none

/-- **The history of the chosen model** inside a history of the modified model: without the first
move and without the name.

* `S`, `X`: the signature and the states of the models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `θs`: the list of the names
* `h`: the history of the modified model

The result is a history of moves of the models. -/
def core {θs : List Θ} (h : List (Move (hiddenSig S Θ X θs) (Option (Θ × X)))) : List (Move S X) :=
  h.filterMap untag

/-- the history of the chosen model is what came after the first move.

* `S`, `X`: the signature and the states of the models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `θs`: the list of the names
* `x₀`: the start state of the models
* `ϑ`: the name that is chosen
* `h`: the history of the model

The result is the equation. -/
theorem core_tag {θs : List Θ} (x₀ : X) (ϑ : Θ) (h : List (Move S X)) :
    core (θs := θs) (firstMove x₀ ϑ :: h.map (tag ϑ)) = h := by
  have h1 : (untag ∘ tag (θs := θs) ϑ : Move S X → Option (Move S X)) = some := rfl
  have h2 : untag (firstMove x₀ ϑ : Move (hiddenSig S Θ X θs) (Option (Θ × X))) = none := rfl
  unfold core
  refine (List.filterMap_cons_none h2).trans (List.filterMap_map.trans ?_)
  exact (congrArg (fun f => List.filterMap f h) h1).trans List.filterMap_some

section Laws

variable [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]

/-- after the choice of `ϑ` the modified model runs as the model `F ϑ` does.

* `n`: the fuel after the first move
* `x`: the state
* `Φ`: the function of the history
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `[Semiring K]`: the scalars
* `V`, `[AddCommMonoid V]`, `[Module K V]`: the values of the function of the history
* `F`: the family of the models
* `θs`: the list of the names
* `x₀`: the start state
* `d₀`: the law of the waiting time of the first choice
* `q`: the law of the ambiguity agent's choice
* `σ`: the players' state policy
* `ϑ`: the name

For a fuel `n`, a state `x` and a function `Φ` of histories (the unnamed arguments), the result is
the equation of the means of `Φ` in the modified model from `some (ϑ, x)` and in the model `F ϑ`
from `x`. -/
theorem hidden_pathLaw_expect (F : Θ → EventGameForm S X K D) (θs : List Θ) (x₀ : X) (d₀ : D)
    (q : FinDist K Θ) (σ : StatePolicy S X K) (ϑ : Θ) :
    ∀ (n : ℕ) (x : X) (Φ : List (Move (hiddenSig S Θ X θs) (Option (Θ × X))) → V),
      ((hiddenForm F θs x₀ d₀).pathLaw (hiddenPolicy q σ) n (some (ϑ, x))).expect Φ =
        ((F ϑ).pathLaw σ n x).expect fun h => Φ (h.map (tag ϑ))
  | 0, _, _ => by simp only [EventGameForm.pathLaw, FinDist.expect_pure, List.map_nil]
  | n + 1, x, Φ => by
    have hterm : (hiddenForm F θs x₀ d₀).isTerminal (some (ϑ, x)) = (F ϑ).isTerminal x := by
      simp [EventGameForm.isTerminal, hiddenForm, FinDist.map]
    by_cases ht : (F ϑ).isTerminal x = true
    · simp only [EventGameForm.pathLaw, hterm, ht, ↓reduceIte, FinDist.expect_pure, List.map_nil]
    · simp only [EventGameForm.pathLaw, hterm, (Bool.not_eq_true _).mp ht, Bool.false_eq_true,
        ↓reduceIte, EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
      have hpre : (hiddenForm F θs x₀ d₀).pre (some (ϑ, x)) =
          ((F ϑ).pre x).map fun p => (some p.1, some (ϑ, p.2)) := rfl
      rw [hpre, FinDist.expect_map]
      refine congrArg _ (funext fun p => ?_)
      have hσ : (hiddenPolicy q σ : StatePolicy (hiddenSig S Θ X θs) (Option (Θ × X)) K)
          (some p.1) (some (ϑ, p.2)) = (σ p.1 p.2).map Sum.inl := rfl
      rw [hσ, FinDist.expect_map]
      refine congrArg _ (funext fun a => ?_)
      have hland : (hiddenForm F θs x₀ d₀).land (some p.1) (some (ϑ, p.2)) (Sum.inl a) =
          ((F ϑ).land p.1 p.2 a).map fun x' => some (ϑ, x') := rfl
      rw [hland, FinDist.expect_map]
      refine congrArg _ (funext fun x' => ?_)
      rw [hidden_pathLaw_expect F θs x₀ d₀ q σ ϑ n x']
      rfl

/-- the history of the modified model from its start: the first choice, then a history of the chosen
model.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `[Semiring K]`: the scalars
* `V`, `[AddCommMonoid V]`, `[Module K V]`: the values of the function of the history
* `F`: the family of the models
* `θs`: the list of the names
* `x₀`: the start state
* `d₀`: the law of the waiting time of the first choice
* `q`: the law of the ambiguity agent's choice
* `σ`: the players' state policy
* `n`: the fuel after the first move
* `Φ`: the function of the history

The result is the equation of the mean of `Φ` from `none` with the mean, over the names, of the
means in the models. -/
theorem hidden_start_expect (F : Θ → EventGameForm S X K D) (θs : List Θ) (x₀ : X) (d₀ : D)
    (q : FinDist K Θ) (σ : StatePolicy S X K) (n : ℕ)
    (Φ : List (Move (hiddenSig S Θ X θs) (Option (Θ × X))) → V) :
    ((hiddenForm F θs x₀ d₀).pathLaw (hiddenPolicy q σ) (n + 1) none).expect Φ =
      q.expect fun ϑ => ((F ϑ).pathLaw σ n x₀).expect fun h => Φ (firstMove x₀ ϑ :: h.map (tag ϑ))
      := by
  have hterm : (hiddenForm F θs x₀ d₀).isTerminal none = false := rfl
  have hpre : (hiddenForm F θs x₀ d₀).pre none = FinDist.pure (none, none) := rfl
  simp only [EventGameForm.pathLaw, hterm, Bool.false_eq_true, ↓reduceIte, EventGameForm.moveLaw,
    FinDist.expect_bind, FinDist.expect_map, hpre, FinDist.expect_pure]
  have hσ : (hiddenPolicy q σ : StatePolicy (hiddenSig S Θ X θs) (Option (Θ × X)) K) none none =
      q.map Sum.inr := rfl
  rw [hσ, FinDist.expect_map]
  refine congrArg _ (funext fun ϑ => ?_)
  have hland : (hiddenForm F θs x₀ d₀).land none none (Sum.inr ϑ) =
      FinDist.pure (some (ϑ, x₀)) := rfl
  rw [hland, FinDist.expect_pure, hidden_pathLaw_expect]
  rfl

end Laws

/-! ### The least value over the resolutions is the least value over the models -/

section Least

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]

/-- the largest of the ranks of the models at the start state bounds each of them.

* `A`: the elements of the list
* `f`: a function of them with natural numbers as values
* `l`: the list
* `a`: an element
* `h`: the hypothesis that `a` is on the list

The result is that `f a` is at most the maximum of `f` over the list. -/
theorem le_foldr_max {A : Type} (f : A → ℕ) {l : List A} {a : A} (h : a ∈ l) :
    f a ≤ (l.map f).foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

/-- **If the ambiguity agent chooses at random, the mean is the mean of the means in the models.**

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: what a well-formed law of waiting times is
* `V`, `[AddCommMonoid V]`, `[Module K V]`: the values of the function of the history
* `F`: the family of the models
* `θs`: the list of the names
* `x₀`: the start state
* `d₀`: the law of the waiting time of the first choice
* `hF`: the hypothesis that every model is well formed
* `q`: the law of the ambiguity agent's choice
* `hq`: the hypothesis that it gives a non-zero weight to names on the list only
* `σ`: the players' state policy
* `hσ`: the hypothesis that it is a policy at the draws of every model
* `Φ`: the function of the history

The result: the mean of `Φ` under the path law of the modified model is the mean, over the names, of
the means under the path laws of the models, with the first move in front of every history. -/
theorem hidden_expect {V : Type} [AddCommMonoid V] [Module K V] {F : Θ → EventGameForm S X K D}
    {θs : List Θ} {x₀ : X} {d₀ : D} (hF : ∀ ϑ, (F ϑ).WF) {q : FinDist K Θ}
    (hq : ∀ ϑ, q.Charges ϑ → ϑ ∈ θs) {σ : StatePolicy S X K} (hσ : ∀ ϑ, σ.IsPolicyAtDraws (F ϑ))
    (Φ : List (Move (hiddenSig S Θ X θs) (Option (Θ × X))) → V) :
    ((hiddenForm F θs x₀ d₀).pathLawFrom (hiddenPolicy q σ) none).expect Φ =
      q.expect fun ϑ => ((F ϑ).pathLawFrom σ x₀).expect fun h =>
        Φ (firstMove x₀ ϑ :: h.map (tag ϑ)) := by
  refine (hidden_start_expect F θs x₀ d₀ q σ
    ((θs.map fun ϑ => (F ϑ).rank x₀).foldr max 0) Φ).trans ?_
  refine FinDist.expect_congr _ _ _ fun ϑ hϑ h0 => ?_
  have h1 := parSG_pathLaw_toFinsupp_of_rank_le (F ϑ.1) (hF ϑ.1) (hσ ϑ.1) _ x₀
    (le_foldr_max (fun ϑ => (F ϑ).rank x₀) (hq ϑ.1 ⟨ϑ.2, hϑ, h0⟩))
  rw [← FinDist.expect_toFinsupp, h1, FinDist.expect_toFinsupp]

/-- **If the ambiguity agent chooses `ϑ` for sure, the path law is that of the model `F ϑ`**, with
the first move in front of every history.  So every metric that is a function of the path law,
linear or not, has the value that it has in `F ϑ`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: what a well-formed law of waiting times is
* `F`: the family of the models
* `θs`: the list of the names
* `x₀`: the start state
* `d₀`: the law of the waiting time of the first choice
* `hF`: the hypothesis that every model is well formed
* `ϑ`: the name that is chosen
* `hϑ`: the hypothesis that it is on the list
* `σ`: the players' state policy, which does not read the name
* `hσ`: the hypothesis that it is a policy at the draws of every model

The result is the equation of the two path laws. -/
theorem hidden_pathLaw_sure {F : Θ → EventGameForm S X K D} {θs : List Θ} {x₀ : X} {d₀ : D}
    (hF : ∀ ϑ, (F ϑ).WF) {ϑ : Θ} (hϑ : ϑ ∈ θs) {σ : StatePolicy S X K}
    (hσ : ∀ ϑ, σ.IsPolicyAtDraws (F ϑ)) :
    ((hiddenForm F θs x₀ d₀).pathLawFrom (hiddenPolicy (FinDist.pure ϑ) σ) none).toFinsupp =
      Meas.map (fun h => firstMove x₀ ϑ :: h.map (tag ϑ))
        ((F ϑ).pathLawFrom σ x₀).toFinsupp := by
  rw [← FinDist.toFinsupp_map]
  refine (hidden_expect hF (fun ϑ' h => ?_) hσ (fun h => Finsupp.single h (1 : K))).trans ?_
  · rw [FinDist.Charges.of_pure h]
    exact hϑ
  · rw [FinDist.expect_pure, FinDist.toFinsupp, FinDist.expect_map]

/-- **The least mean over the resolutions of the modified model is the least mean over the models.**
The ambiguity agent gains nothing by a random choice, so for a quantity that is linear in the path
law it is enough to evaluate each model once.  (For a set of path laws with finitely many extreme
points, take the extreme points as the models.)

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: what a well-formed law of waiting times is
* `F`: the family of the models
* `θs`: the list of the names
* `hne`: the hypothesis that the list is not empty
* `x₀`: the start state
* `d₀`: the law of the waiting time of the first choice
* `hF`: the hypothesis that every model is well formed
* `σ`: the players' state policy, which does not read the name
* `hσ`: the hypothesis that it is a policy at the draws of every model
* `Φ`: the function of the history whose mean is taken

The result: the least of the means `E_{F ϑ} Φ`, with the first move in front of every history, over
the names on the list, is the least element of the set of the means of `Φ` in the modified model
over all laws of the ambiguity agent's choice. -/
theorem hidden_isLeast {F : Θ → EventGameForm S X K D} {θs : List Θ} (hne : θs ≠ []) {x₀ : X}
    {d₀ : D} (hF : ∀ ϑ, (F ϑ).WF) {σ : StatePolicy S X K} (hσ : ∀ ϑ, σ.IsPolicyAtDraws (F ϑ))
    (Φ : List (Move (hiddenSig S Θ X θs) (Option (Θ × X))) → K) :
    IsLeast {v | ∃ q : FinDist K Θ, q.IsProb ∧ (∀ ϑ, q.Charges ϑ → ϑ ∈ θs) ∧
        v = ((hiddenForm F θs x₀ d₀).pathLawFrom (hiddenPolicy q σ) none).expect Φ}
      (menuMin (fun ϑ => ((F ϑ).pathLawFrom σ x₀).expect fun h =>
        Φ (firstMove x₀ ϑ :: h.map (tag ϑ))) 0 θs) := by
  obtain ⟨h1, ϑ, hϑ, h2⟩ := menuMin_spec (fun ϑ => ((F ϑ).pathLawFrom σ x₀).expect fun h =>
    Φ (firstMove x₀ ϑ :: h.map (tag ϑ))) 0 hne
  constructor
  · have hq : ∀ ϑ', (FinDist.pure ϑ : FinDist K Θ).Charges ϑ' → ϑ' ∈ θs := fun ϑ' h => by
      rw [FinDist.Charges.of_pure h]
      exact hϑ
    refine ⟨FinDist.pure ϑ, FinDist.isProb_pure _, hq, ?_⟩
    rw [hidden_expect hF hq hσ, FinDist.expect_pure]
    exact h2
  · rintro v ⟨q, hq, hq', rfl⟩
    rw [hidden_expect hF hq' hσ]
    exact le_expect hq fun ϑ' h => h1 ϑ' (hq' ϑ' h)

/-- **The least mean over the resolutions, for a function of the history of the chosen model**: it
is the least of the means in the models.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: what a well-formed law of waiting times is
* `F`: the family of the models
* `θs`: the list of the names
* `hne`: the hypothesis that the list is not empty
* `x₀`: the start state
* `d₀`: the law of the waiting time of the first choice
* `hF`: the hypothesis that every model is well formed
* `σ`: the players' state policy, which does not read the name
* `hσ`: the hypothesis that it is a policy at the draws of every model
* `Ψ`: the function of the history of the models whose mean is taken

The result: `min_ϑ E_{F ϑ} Ψ` is the least element of the set of the means of `Ψ` in the modified
model over all laws of the ambiguity agent's choice. -/
theorem hidden_core_isLeast {F : Θ → EventGameForm S X K D} {θs : List Θ} (hne : θs ≠ []) {x₀ : X}
    {d₀ : D} (hF : ∀ ϑ, (F ϑ).WF) {σ : StatePolicy S X K} (hσ : ∀ ϑ, σ.IsPolicyAtDraws (F ϑ))
    (Ψ : List (Move S X) → K) :
    IsLeast {v | ∃ q : FinDist K Θ, q.IsProb ∧ (∀ ϑ, q.Charges ϑ → ϑ ∈ θs) ∧
        v = ((hiddenForm F θs x₀ d₀).pathLawFrom (hiddenPolicy q σ) none).expect fun h =>
          Ψ (core h)}
      (menuMin (fun ϑ => ((F ϑ).pathLawFrom σ x₀).expect Ψ) 0 θs) := by
  have h := hidden_isLeast (d₀ := d₀) (x₀ := x₀) hne hF hσ fun h => Ψ (core h)
  simpa only [core_tag] using h

/-- **The modified model is well formed** if the models are.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  models
* `Θ`: the names of the models
* `[DecidableEq Θ]`, `[DecidableEq X]`: equality of names and of states is decidable
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: what a well-formed law of waiting times is
* `F`: the family of the models
* `θs`: the list of the names
* `hne`: the hypothesis that the list is not empty
* `hnd`: the hypothesis that no name is listed twice
* `x₀`: the start state
* `d₀`: the law of the waiting time of the first choice
* `hd`: the hypothesis that it is well formed
* `hF`: the hypothesis that every model is well formed

The result is that `hiddenForm F θs x₀ d₀` is well formed. -/
theorem hiddenForm_wf {F : Θ → EventGameForm S X K D} {θs : List Θ} (hne : θs ≠ [])
    (hnd : θs.Nodup) {x₀ : X} {d₀ : D} (hd : WaitWF.WF d₀) (hF : ∀ ϑ, (F ϑ).WF) :
    (hiddenForm F θs x₀ d₀).WF := by
  -- a draw after the choice is a draw of the chosen model
  have hdraw : ∀ ϑ x p, ((hiddenForm F θs x₀ d₀).pre (some (ϑ, x))).Charges p →
      ∃ e y, p = (some e, some (ϑ, y)) ∧ ((F ϑ).pre x).Charges (e, y) := by
    intro ϑ x p hp
    obtain ⟨r, hr, hr'⟩ := FinDist.charges_map_iff.1 hp
    exact ⟨r.1, r.2, hr'.symm, hr⟩
  have hmenu : ∀ ϑ e y, (hiddenForm F θs x₀ d₀).menuAt (some e) (some (ϑ, y)) =
      ((F ϑ).menuAt e y).map Sum.inl := fun _ _ _ => rfl
  have hmenu0 : ∀ z, (hiddenForm F θs x₀ d₀).menuAt none z = θs.map Sum.inr := fun _ => rfl
  constructor
  · intro z
    match z with
    | none => exact (FinDist.isProb_pure _).1
    | some (ϑ, x) =>
      intro p hp
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      exact (hF ϑ).pre_nonneg x r hr
  · intro z
    match z with
    | none => exact .inr (FinDist.mass_pure _)
    | some (ϑ, x) =>
      rcases (hF ϑ).pre_mass x with h | h
      · left
        simpa [EventGameForm.isTerminal, hiddenForm, FinDist.map] using h
      · right
        have hpre : (hiddenForm F θs x₀ d₀).pre (some (ϑ, x)) =
            ((F ϑ).pre x).map fun p => (some p.1, some (ϑ, p.2)) := rfl
        rw [FinDist.mass_eq_expect] at h ⊢
        rw [hpre, FinDist.expect_map]
        exact h
  · intro z p hp
    match z with
    | none =>
      rw [FinDist.Charges.of_pure hp, hmenu0]
      exact ⟨by simpa using hne, hnd.map Sum.inr_injective⟩
    | some (ϑ, x) =>
      obtain ⟨e, y, rfl, h⟩ := hdraw ϑ x p hp
      obtain ⟨h1, h2⟩ := (hF ϑ).menu_ok x (e, y) h
      rw [hmenu]
      exact ⟨by simpa using h1, h2.map Sum.inl_injective⟩
  · intro z p hp hk
    match z with
    | none =>
      rw [FinDist.Charges.of_pure hp] at hk
      exact absurd hk (by simp)
    | some (ϑ, x) =>
      obtain ⟨e, y, rfl, h⟩ := hdraw ϑ x p hp
      rw [hmenu, List.length_map]
      exact (hF ϑ).chance_forced x (e, y) h hk
  · intro z p hp a ha
    match z with
    | none =>
      rw [FinDist.Charges.of_pure hp] at ha ⊢
      rw [hmenu0] at ha
      obtain ⟨ϑ, -, rfl⟩ := List.mem_map.1 ha
      exact FinDist.isProb_pure _
    | some (ϑ, x) =>
      obtain ⟨e, y, rfl, h⟩ := hdraw ϑ x p hp
      rw [hmenu] at ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact ((hF ϑ).land_prob x (e, y) h b hb).map _
  · intro m hm
    obtain ⟨z, e, y, a, z'⟩ := m
    obtain ⟨h1, h2, h3⟩ := hm
    match z with
    | none =>
      have hp := FinDist.Charges.of_pure h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      rw [hmenu0] at h2
      obtain ⟨ϑ, hϑ, rfl⟩ := List.mem_map.1 h2
      obtain rfl := FinDist.Charges.of_pure h3
      exact Nat.lt_succ_of_le (le_foldr_max (fun ϑ => (F ϑ).rank x₀) hϑ)
    | some (ϑ, x) =>
      obtain ⟨e', y', hp, h⟩ := hdraw ϑ x _ h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      rw [hmenu] at h2
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h2
      obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 h3
      exact (hF ϑ).rank_lt ⟨x, e', y', b, x'⟩ ⟨h, hb, hx'⟩
  · intro m hm
    obtain ⟨z, e, y, a, z'⟩ := m
    obtain ⟨h1, h2, h3⟩ := hm
    match z with
    | none => exact hd
    | some (ϑ, x) =>
      obtain ⟨e', y', hp, h⟩ := hdraw ϑ x _ h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      rw [hmenu] at h2
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h2
      obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 h3
      exact (hF ϑ).hold_wf ⟨x, e', y', b, x'⟩ ⟨h, hb, hx'⟩

end Least

end SafeAgents.Ambiguity
