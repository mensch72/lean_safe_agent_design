import Trial.Rules.ProposalBrouwer

/-!
# Soft rules that are computed state by state, on any set of states (trial)

A rule of this file gives at each state every action of a menu a probability proportional to `exp`
of a score. The score may read the later choices and the present one. So the rule is an equation
for the behaviour. The files `Trial/Rules/Proposal*.lean` have one such rule, for finitely many
states in rounds. Here the states are any type with a rank that falls at every step, for example
the situations of a hierarchy of models, which are infinitely many.

* **`StepRule`**: the ranks, the menus and the scores. `StepRule.Follows`: a behaviour follows the
  rule.
* **`StepRule.exactly_one`**: if the scores read later choices only, exactly one behaviour follows
  the rule.
* **`StepRule.picked_exactly_one`**: if the scores also read the present choice and are continuous
  in it, some behaviour follows the rule, and there can be several. A list of numbers (`crit`) says
  which one is meant: at every state, among the choices that solve the rule there with the same
  later choices, the first number is to be as great as possible, then the second, and so on. Exactly
  one behaviour is picked in this way, if there are finitely many actions in all, the numbers read
  the present choice and later ones and are continuous in the present one, and the numbers and the
  later choices determine the scores. The first theorem needs finite menus only.

**The proof** goes from the states of low rank to those of higher rank. At one state only the law on
the menu is unknown, so Brouwer's theorem is needed in finite dimension only, also if there are
infinitely many states.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Set

variable {X A Z Z' : Type}

/-! ### Comparing by a list of numbers -/

/-- **At least as good by a list of numbers**: the first number is greater, or it is equal and the
rest of the list says so. By the empty list everything is at least as good as everything else.

* `Z`: what is compared
* the list: the numbers, the most important one first
* the last two arguments: the first one is at least as good as the second one

The result is a proposition. -/
def AtLeast : List (Z → ℝ) → Z → Z → Prop
  | [], _, _ => True
  | c :: cs, z, z' => c z' < c z ∨ (c z' = c z ∧ AtLeast cs z z')

/-- Two things that are each at least as good as the other one agree in every number of the list.

* `Z`: what is compared (implicit)
* `z`, `z'`: the two things
* `cs`: the list

The result is an implication. -/
theorem atLeast_antisymm {z z' : Z} : ∀ {cs : List (Z → ℝ)}, AtLeast cs z z' → AtLeast cs z' z →
    ∀ c ∈ cs, c z = c z'
  | [], _, _ => fun _ hc => absurd hc List.not_mem_nil
  | c :: cs, h, h' => by
    rcases h with h | ⟨h1, h2⟩
    · rcases h' with h3 | ⟨h3, -⟩
      · exact absurd (h.trans h3) (lt_irrefl _)
      · exact absurd h (h3 ▸ lt_irrefl _)
    · rcases h' with h3 | ⟨-, h4⟩
      · exact absurd h3 (h1 ▸ lt_irrefl _)
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact h1.symm
        · exact atLeast_antisymm h2 h4 d hd

/-- The comparison of two things by numbers that read them through a map.

* `Z`, `Z'`: what is compared, the things after the map (implicit)
* `f`: the map
* `z`, `z'`: the two things
* `cs`: the numbers of their images

The result is that the images are compared. -/
theorem atLeast_map (f : Z → Z') (z z' : Z) : ∀ cs : List (Z' → ℝ),
    AtLeast (cs.map fun c x => c (f x)) z z' ↔ AtLeast cs (f z) (f z')
  | [] => Iff.rfl
  | _ :: cs => or_congr Iff.rfl (and_congr Iff.rfl (atLeast_map f z z' cs))

/-- **A best element of a compact set.**

* `Z`: what is compared (implicit)
* `[TopologicalSpace Z]`, `[T2Space Z]`: limits are unique
* `cs`: the numbers
* `K`, `hK`, `h0`: a compact set that is not empty
* `hc`: the numbers are continuous on it

The result is an element of the set that is at least as good as every other one. -/
theorem atLeast_exists [TopologicalSpace Z] [T2Space Z] : ∀ (cs : List (Z → ℝ)) {K : Set Z},
    IsCompact K → K.Nonempty → (∀ c ∈ cs, ContinuousOn c K) → ∃ z ∈ K, ∀ z' ∈ K, AtLeast cs z z'
  | [], _, _, ⟨z, hz⟩, _ => ⟨z, hz, fun _ _ => trivial⟩
  | c :: cs, K, hK, h0, hc => by
    have h1 := hc c List.mem_cons_self
    obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn h0 h1
    have h2 : IsClosed (K ∩ c ⁻¹' {c x}) :=
      h1.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
    obtain ⟨z, hz, h3⟩ := atLeast_exists cs (hK.of_isClosed_subset h2 inter_subset_left)
      ⟨x, hx, rfl⟩ fun d hd => (hc d (List.mem_cons_of_mem _ hd)).mono inter_subset_left
    refine ⟨z, hz.1, fun z' hz' => ?_⟩
    have h4 : c z = c x := hz.2
    rcases (show c z' ≤ c x from hm hz').lt_or_eq with h5 | h5
    · exact Or.inl (h4 ▸ h5)
    · exact Or.inr ⟨h5.trans h4.symm, h3 z' ⟨hz', h5⟩⟩

/-- Two laws on a menu that agree on the menu are equal.

* `A`: the actions
* `l`: the menu
* `p`, `q`, `hp`, `hq`: two laws on it
* `h`: they agree at every action of the menu

The result is `p = q`. -/
theorem lawsOn_ext {l : List A} {p q : A → ℝ} (hp : p ∈ lawsOn l) (hq : q ∈ lawsOn l)
    (h : ∀ a ∈ l, p a = q a) : p = q := by
  funext a
  by_cases ha : a ∈ l
  · exact h a ha
  · rw [hp.2.1 a ha, hq.2.1 a ha]

/-! ### The rules -/

/-- **A soft rule that is computed state by state.** At a state where the robot chooses, each action
of the menu gets a probability proportional to `exp` of its score.

* `X`: the states
* `A`: the actions

The result is the type of such rules. -/
structure StepRule (X A : Type) where
  /-- a rank of the states; the later states have a lower one -/
  rank : X → ℕ
  /-- the robot chooses at this state -/
  moves : X → Prop
  /-- the actions that the robot has at a state -/
  menu : X → List A
  /-- the score of an action at a state, for a behaviour -/
  score : (X → A → ℝ) → X → A → ℝ

namespace StepRule

variable (R : StepRule X A)

/-- **A behaviour gives laws on the menus.**

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule
* `p`: the behaviour: a probability for every state and action

The result is a proposition on the states where the robot chooses. -/
def Laws (p : X → A → ℝ) : Prop := ∀ s, R.moves s → p s ∈ lawsOn (R.menu s)

/-- **A behaviour solves the rule at a state.**

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule
* `p`: the behaviour
* `s`: the state

The result is a proposition: the probabilities at the state are those that the rule gives for the
scores of the behaviour. -/
def SolvesAt (p : X → A → ℝ) (s : X) : Prop :=
  p s ∈ lawsOn (R.menu s) ∧ ∀ a ∈ R.menu s, p s a =
    Real.exp (R.score p s a) / ((R.menu s).map fun c => Real.exp (R.score p s c)).sum

/-- **A behaviour follows the rule**: it solves it at every state where the robot chooses.

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule
* `p`: the behaviour

The result is a proposition. -/
def Follows (p : X → A → ℝ) : Prop := ∀ s, R.moves s → R.SolvesAt p s

/-- **Two behaviours agree on what comes after a state**: at every state of lower rank where the
robot chooses.

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule
* `p`, `p'`: the behaviours
* `s`: the state

The result is a proposition. -/
def SameLater (p p' : X → A → ℝ) (s : X) : Prop :=
  ∀ s', R.moves s' → R.rank s' < R.rank s → p s' = p' s'

/-- **A number that reads the present choice and later ones only.**

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule
* `f`: the number, for a behaviour and a state

The result is a proposition: behaviours that agree at the state and afterwards give one value. -/
def FromNow (f : (X → A → ℝ) → X → ℝ) : Prop :=
  ∀ p p', R.Laws p → R.Laws p' → ∀ s, R.moves s → R.SameLater p p' s → p s = p' s → f p s = f p' s

variable [DecidableEq X]

/-- **A number that is continuous in the present choice.**

* `X`, `A`: the states, the actions (implicit)
* `[DecidableEq X]`: equality in `X` can be decided
* `R`: the rule
* `f`: the number, for a behaviour and a state

The result is a proposition: with the other choices fixed, the number is continuous on the laws on
the menu. -/
def ContNow (f : (X → A → ℝ) → X → ℝ) : Prop :=
  ∀ p, R.Laws p → ∀ s, R.moves s →
    ContinuousOn (fun q => f (Function.update p s q) s) (lawsOn (R.menu s))

/-- **The laws of a rule**: the menus are not empty and name no action twice, and the scores read
the present choice and later ones only and are continuous in the present one.

* `X`, `A`: the states, the actions (implicit)
* `[DecidableEq X]`: equality in `X` can be decided
* `R`: the rule

The result is a proposition. -/
structure Ok : Prop where
  /-- the robot has some action wherever it chooses

  * `s`: the state -/
  ne_nil : ∀ s, R.moves s → R.menu s ≠ []
  /-- no action is named twice

  * `s`: the state -/
  nodup : ∀ s, R.moves s → (R.menu s).Nodup
  /-- the scores read the present choice and later ones only

  * `p`, `p'`: two behaviours
  * `s`: a state where the robot chooses; they agree there and afterwards
  * `a`: an action of the menu -/
  reads : ∀ p p', R.Laws p → R.Laws p' → ∀ s, R.moves s → R.SameLater p p' s → p s = p' s →
    ∀ a ∈ R.menu s, R.score p s a = R.score p' s a
  /-- the scores are continuous in the present choice

  * `p`: a behaviour
  * `s`: a state where the robot chooses
  * `a`: an action of the menu -/
  cont : ∀ p, R.Laws p → ∀ s, R.moves s → ∀ a ∈ R.menu s,
    ContinuousOn (fun q => R.score (Function.update p s q) s a) (lawsOn (R.menu s))

/-- **The best choice at a state**: at least as good, by a list of numbers, as every other choice
that solves the rule there with the same later choices.

* `X`, `A`: the states, the actions (implicit)
* `[DecidableEq X]`: equality in `X` can be decided
* `R`: the rule
* `crit`: the numbers, the most important one first
* `p`: the behaviour
* `s`: the state

The result is a proposition. -/
def BestAt (crit : List ((X → A → ℝ) → X → ℝ)) (p : X → A → ℝ) (s : X) : Prop :=
  ∀ q, R.SolvesAt (Function.update p s q) s →
    AtLeast (crit.map fun c q => c (Function.update p s q) s) (p s) q

/-- **A behaviour follows the rule and is picked by a list of numbers.**

* `X`, `A`: the states, the actions (implicit)
* `[DecidableEq X]`: equality in `X` can be decided
* `R`: the rule
* `crit`: the numbers, the most important one first
* `p`: the behaviour

The result is a proposition. -/
def Picked (crit : List ((X → A → ℝ) → X → ℝ)) (p : X → A → ℝ) : Prop :=
  R.Follows p ∧ ∀ s, R.moves s → R.BestAt crit p s

omit [DecidableEq X] in
/-- **The numbers and the later choices determine the scores.**

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule
* `crit`: the numbers

The result is a proposition. -/
def Separates (crit : List ((X → A → ℝ) → X → ℝ)) : Prop :=
  ∀ p p', R.Laws p → R.Laws p' → ∀ s, R.moves s → R.SameLater p p' s →
    (∀ c ∈ crit, c p s = c p' s) → ∀ a ∈ R.menu s, R.score p s a = R.score p' s a

/-! ### Building a behaviour from the end -/

variable {R}

omit [DecidableEq X] in
/-- **From a good choice at each state to a behaviour.** If at every state, for all later choices,
some law on the menu is good, and if this depends on the later choices only, then some behaviour is
good at every state.

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule; only its ranks and menus matter here
* `h0`, `h1`: the menus are not empty and name no action twice
* `good`: which laws are good at a state, for given later choices
* `ex`: some law on the menu is good
* `same`: it depends on the later choices only

The result is a behaviour that gives laws on the menus and is good at every state where the robot
chooses. -/
theorem build (h0 : ∀ s, R.moves s → R.menu s ≠ []) (h1 : ∀ s, R.moves s → (R.menu s).Nodup)
    {good : (X → A → ℝ) → X → (A → ℝ) → Prop}
    (ex : ∀ p, R.Laws p → ∀ s, R.moves s → ∃ q ∈ lawsOn (R.menu s), good p s q)
    (same : ∀ p p', R.Laws p → R.Laws p' → ∀ s, R.moves s → R.SameLater p p' s →
      ∀ q ∈ lawsOn (R.menu s), good p s q → good p' s q) :
    ∃ p, R.Laws p ∧ ∀ s, R.moves s → good p s (p s) := by
  classical
  -- the even law, used where nothing is known yet
  let bot : X → A → ℝ := fun s => (boltz (R.menu s) fun _ => 0).toFinsupp
  have hbot : R.Laws bot := fun s hs => boltz_mem (h0 s hs) (h1 s hs) _
  let cut : X → (X → A → ℝ) → X → A → ℝ := fun s v s' =>
    if R.rank s' < R.rank s then v s' else bot s'
  let F : X → (X → A → ℝ) → A → ℝ := fun s v =>
    if h : R.moves s ∧ R.Laws (cut s v) then (ex (cut s v) h.2 s h.1).choose else bot s
  have hF : RankLocal R.rank F := fun s v v' h => by
    have e : cut s v = cut s v' := funext fun s' => by
      by_cases h' : R.rank s' < R.rank s
      · simp only [cut, h', ite_true, h s' h']
      · simp only [cut, h', ite_false]
    simp only [F, e]
  let p := rankFix R.rank F bot
  have hp : ∀ s, p s = F s p := rankFix_eq hF bot
  have lcut : ∀ s, (∀ s', R.rank s' < R.rank s → R.moves s' → p s' ∈ lawsOn (R.menu s')) →
      R.Laws (cut s p) := fun s h s' hs' => by
    by_cases h' : R.rank s' < R.rank s
    · simp only [cut, h', ite_true]
      exact h s' h' hs'
    · simp only [cut, h', ite_false]
      exact hbot s' hs'
  have lp : ∀ n s, R.rank s < n → R.moves s → p s ∈ lawsOn (R.menu s) := by
    intro n
    induction n with
    | zero => exact fun s h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro s hn hs
      have h : R.moves s ∧ R.Laws (cut s p) :=
        ⟨hs, lcut s fun s' h' => ih s' (h'.trans_le (Nat.le_of_lt_succ hn))⟩
      rw [hp s]
      simp only [F, h, and_self, dite_true]
      exact (ex (cut s p) h.2 s h.1).choose_spec.1
  have hl : R.Laws p := fun s hs => lp _ s (Nat.lt_succ_self _) hs
  refine ⟨p, hl, fun s hs => ?_⟩
  have h : R.moves s ∧ R.Laws (cut s p) := ⟨hs, lcut s fun s' _ => hl s'⟩
  have e : p s = (ex (cut s p) h.2 s h.1).choose := by
    rw [hp s]
    simp only [F, h, and_self, dite_true]
  refine same (cut s p) p h.2 hl s hs (fun s' _ h' => ?_) _ (hl s hs) ?_
  · simp only [cut, h', ite_true]
  · rw [e]
    exact (ex (cut s p) h.2 s h.1).choose_spec.2

omit [DecidableEq X] in
/-- A behaviour that solves the rule wherever the robot chooses gives laws on the menus.

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule (implicit)
* `p`, `h`: the behaviour, which follows the rule

The result is `R.Laws p`. -/
theorem Follows.laws {p : X → A → ℝ} (h : R.Follows p) : R.Laws p := fun s hs => (h s hs).1

omit [DecidableEq X] in
/-- **Solving the rule at a state depends on the scores there only.**

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule (implicit)
* `p`, `p'`: two behaviours
* `s`: the state
* `h`: they agree at the state
* `e`: they have the same scores there
* `hp`: the first one solves the rule at the state

The result is that the second one solves it, too. -/
theorem SolvesAt.congr {p p' : X → A → ℝ} {s : X} (h : p s = p' s)
    (e : ∀ a ∈ R.menu s, R.score p s a = R.score p' s a) (hp : R.SolvesAt p s) :
    R.SolvesAt p' s := by
  refine ⟨h ▸ hp.1, fun a ha => ?_⟩
  rw [← h, hp.2 a ha, e a ha]
  exact congrArg (fun z => _ / z) (congrArg List.sum (List.map_congr_left fun c hc => by
    rw [e c hc]))

omit [DecidableEq X] in
/-- Two behaviours that solve the rule at a state with the same scores agree there.

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule (implicit)
* `p`, `p'`, `hp`, `hp'`: two behaviours that solve the rule at the state
* `s`: the state
* `e`: they have the same scores there

The result is that they agree at the state. -/
theorem SolvesAt.unique {p p' : X → A → ℝ} {s : X} (hp : R.SolvesAt p s) (hp' : R.SolvesAt p' s)
    (e : ∀ a ∈ R.menu s, R.score p s a = R.score p' s a) : p s = p' s := by
  funext a
  by_cases ha : a ∈ R.menu s
  · rw [hp.2 a ha, hp'.2 a ha, e a ha]
    exact congrArg (fun z => _ / z) (congrArg List.sum (List.map_congr_left fun c hc => by
      rw [e c hc]))
  · rw [hp.1.2.1 a ha, hp'.1.2.1 a ha]

/-- A behaviour with a new law at one state gives laws on the menus.

* `X`, `A`: the states, the actions (implicit)
* `[DecidableEq X]`: equality in `X` can be decided
* `R`: the rule (implicit)
* `p`, `hp`: the behaviour
* `s`: the state
* `q`, `hq`: the new law there

The result is `R.Laws (Function.update p s q)`. -/
theorem Laws.update {p : X → A → ℝ} (hp : R.Laws p) {s : X} {q : A → ℝ}
    (hq : q ∈ lawsOn (R.menu s)) : R.Laws (Function.update p s q) := fun s' hs' => by
  by_cases h : s' = s
  · subst h
    rw [Function.update_self]
    exact hq
  · rw [Function.update_of_ne h]
    exact hp s' hs'

omit [DecidableEq X] in
/-- **Uniqueness, state by state.** Two behaviours that solve the rule agree wherever the robot
chooses, if they have the same scores at each state as soon as they agree afterwards.

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule (implicit)
* `s`: the state
* `p`, `p'`, `hp`, `hp'`: two behaviours that follow the rule
* `h`: at a state, if they agree afterwards, they have the same scores

The result is that they agree at every state where the robot chooses. -/
theorem Follows.unique {p p' : X → A → ℝ} (hp : R.Follows p) (hp' : R.Follows p')
    (h : ∀ s, R.moves s → R.SameLater p p' s →
      ∀ a ∈ R.menu s, R.score p s a = R.score p' s a) : ∀ s, R.moves s → p s = p' s := by
  have un : ∀ n s, R.rank s < n → R.moves s → p s = p' s := by
    intro n
    induction n with
    | zero => exact fun s h => absurd h (Nat.not_lt_zero _)
    | succ n ih => exact fun s hn hs => (hp s hs).unique (hp' s hs) (h s hs fun s' hs' h' =>
        ih s' (h'.trans_le (Nat.le_of_lt_succ hn)) hs')
  exact fun s hs => un _ s (Nat.lt_succ_self _) hs

/-! ### Exactly one -/

omit [DecidableEq X] in
/-- **Exactly one behaviour follows a rule whose scores read later choices only.** The states and
the actions may be infinitely many; every menu is a finite list.

* `X`, `A`: the states, the actions (implicit)
* `R`: the rule (implicit)
* `h0`, `h1`: the menus are not empty and name no action twice
* `h`: behaviours that agree after a state have the same scores there

The result is a behaviour that follows the rule, and every other one agrees with it wherever the
robot chooses. -/
theorem exactly_one (h0 : ∀ s, R.moves s → R.menu s ≠ [])
    (h1 : ∀ s, R.moves s → (R.menu s).Nodup)
    (h : ∀ p p', R.Laws p → R.Laws p' → ∀ s, R.moves s → R.SameLater p p' s →
      ∀ a ∈ R.menu s, R.score p s a = R.score p' s a) :
    ∃ p, R.Follows p ∧ ∀ p', R.Follows p' → ∀ s, R.moves s → p' s = p s := by
  obtain ⟨p, hp, hg⟩ := build h0 h1
    (good := fun p s q => q = (boltz (R.menu s) (R.score p s)).toFinsupp)
    (fun p _ s hs => ⟨_, boltz_mem (h0 s hs) (h1 s hs) _, rfl⟩)
    fun p p' hp hp' s hs hl q _ e => by
      refine lawsOn_ext (e ▸ boltz_mem (h0 s hs) (h1 s hs) _)
        (boltz_mem (h0 s hs) (h1 s hs) _) fun a ha => ?_
      rw [e, boltz_apply (h1 s hs) _ ha, boltz_apply (h1 s hs) _ ha, h p p' hp hp' s hs hl a ha]
      exact congrArg (fun z => _ / z) (congrArg List.sum (List.map_congr_left fun c hc => by
        rw [h p p' hp hp' s hs hl c hc]))
  have hf : R.Follows p := fun s hs => ⟨hp s hs, fun a ha => by
    conv_lhs => rw [hg s hs]
    exact boltz_apply (h1 s hs) _ ha⟩
  exact ⟨p, hf, fun p' hp' => hp'.unique hf fun s hs hl => h p' p hp'.laws hp s hs hl⟩

/-- **The rule has a best solution at each state**, for given later choices.

* `X`, `A`: the states, the actions (implicit)
* `[DecidableEq X]`: equality in `X` can be decided
* `R`: the rule (implicit)
* `[Finite A]`: finitely many actions
* `hR`: the laws of the rule
* `crit`, `hc`: the numbers; they are continuous in the present choice
* `p`, `hp`: a behaviour that gives laws on the menus; only its later choices matter
* `s`, `hs`: a state where the robot chooses

The result is a law on the menu that solves the rule at the state and is at least as good as every
other one that does. -/
theorem best_exists [Finite A] (hR : R.Ok) {crit : List ((X → A → ℝ) → X → ℝ)}
    (hc : ∀ c ∈ crit, R.ContNow c) {p : X → A → ℝ} (hp : R.Laws p) {s : X} (hs : R.moves s) :
    ∃ q ∈ lawsOn (R.menu s), R.SolvesAt (Function.update p s q) s ∧
      ∀ q', R.SolvesAt (Function.update p s q') s →
        AtLeast (crit.map fun c q => c (Function.update p s q) s) q q' := by
  cases nonempty_fintype A
  have h0 := hR.ne_nil s hs
  have h1 := hR.nodup s hs
  let Q := ↥(lawsOn (R.menu s))
  have : CompactSpace Q := isCompact_iff_compactSpace.1 (isCompact_lawsOn _)
  have hsc : ∀ a ∈ R.menu s, Continuous fun x : Q => R.score (Function.update p s x.1) s a :=
    fun a ha => continuousOn_iff_continuous_domRestrict.1 (hR.cont p hp s hs a ha)
  -- the rule as a map on the laws on the menu
  let T : Q → A → ℝ := fun x => (boltz (R.menu s) (R.score (Function.update p s x.1) s)).toFinsupp
  have hT : ∀ x, T x ∈ lawsOn (R.menu s) := fun x => boltz_mem h0 h1 _
  have hcont : Continuous T := continuous_pi fun a => continuous_boltz h0 h1 hsc a
  have hsolve : ∀ x : Q, R.SolvesAt (Function.update p s x.1) s ↔ T x = x.1 := fun x => by
    unfold SolvesAt
    rw [Function.update_self]
    constructor
    · rintro ⟨-, h⟩
      refine lawsOn_ext (hT x) x.2 fun a ha => ?_
      rw [h a ha]
      exact boltz_apply h1 _ ha
    · intro h
      refine ⟨x.2, fun a ha => ?_⟩
      conv_lhs => rw [← h]
      exact boltz_apply h1 _ ha
  let K : Set Q := {x | T x = x.1}
  have hK : IsClosed K := isClosed_eq hcont continuous_subtype_val
  have hne : K.Nonempty := by
    obtain ⟨x, hx⟩ := brouwer_fixed_point (lawsOn (R.menu s)) (convex_lawsOn _)
      (isCompact_lawsOn _) ⟨_, boltz_mem h0 h1 fun _ => 0⟩
      ⟨fun x => ⟨T x, hT x⟩, hcont.subtype_mk _⟩
    exact ⟨x, congrArg Subtype.val hx⟩
  obtain ⟨x, hx, hb⟩ := atLeast_exists
    ((crit.map fun c q => c (Function.update p s q) s).map fun c (x : Q) => c x.1) hK.isCompact hne
    fun c hc' => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc'
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
      exact (continuousOn_iff_continuous_domRestrict.1 (hc e he p hp s hs)).continuousOn
  refine ⟨x.1, x.2, (hsolve x).2 hx, fun q' hq' => ?_⟩
  have hq : q' ∈ lawsOn (R.menu s) := by
    have := hq'.1
    rwa [Function.update_self] at this
  exact (atLeast_map Subtype.val x ⟨q', hq⟩ _).1 (hb ⟨q', hq⟩ ((hsolve ⟨q', hq⟩).1 hq'))

/-- The numbers of a list at a state, for two behaviours that agree afterwards, are the same
functions of the law there.

* `X`, `A`: the states, the actions (implicit)
* `[DecidableEq X]`: equality in `X` can be decided
* `R`: the rule (implicit)
* `crit`, `hr`: the numbers; they read the present choice and later ones only
* `p`, `p'`, `hp`, `hp'`: two behaviours that give laws on the menus
* `s`, `hs`, `hl`: a state where the robot chooses; the behaviours agree afterwards
* `q`, `q'`, `hq`, `hq'`: two laws on the menu

The result is that the comparison of the two laws is the same for both behaviours. -/
theorem atLeast_later {crit : List ((X → A → ℝ) → X → ℝ)} (hr : ∀ c ∈ crit, R.FromNow c)
    {p p' : X → A → ℝ} (hp : R.Laws p) (hp' : R.Laws p') {s : X} (hs : R.moves s)
    (hl : R.SameLater p p' s) {q q' : A → ℝ} (hq : q ∈ lawsOn (R.menu s))
    (hq' : q' ∈ lawsOn (R.menu s)) :
    AtLeast (crit.map fun c q => c (Function.update p s q) s) q q' →
      AtLeast (crit.map fun c q => c (Function.update p' s q) s) q q' := by
  have e : ∀ c ∈ crit, ∀ r ∈ lawsOn (R.menu s),
      c (Function.update p s r) s = c (Function.update p' s r) s := fun c hc r hr' =>
    hr c hc _ _ (hp.update hr') (hp'.update hr') s hs (fun s' hs' h => by
      have hne : s' ≠ s := fun h' => absurd h (h' ▸ lt_irrefl _)
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      exact hl s' hs' h) (by rw [Function.update_self, Function.update_self])
  clear hr
  induction crit with
  | nil => exact fun _ => trivial
  | cons c cs ih =>
    intro h
    have e1 := e c List.mem_cons_self
    rcases h with h | ⟨h2, h3⟩
    · refine Or.inl ?_
      have h' : c (Function.update p s q') s < c (Function.update p s q) s := h
      rw [e1 q hq, e1 q' hq'] at h'
      exact h'
    · refine Or.inr ⟨?_, ih (fun d hd => e d (List.mem_cons_of_mem _ hd)) h3⟩
      have h' : c (Function.update p s q') s = c (Function.update p s q) s := h2
      rw [e1 q hq, e1 q' hq'] at h'
      exact h'

/-- **Exactly one behaviour follows the rule and is picked.**

* `X`, `A`: the states, the actions (implicit)
* `[DecidableEq X]`: equality in `X` can be decided
* `R`: the rule (implicit)
* `[Finite A]`: finitely many actions; the states may be infinitely many
* `hR`: the laws of the rule: the scores read the present choice and later ones, and are continuous
  in the present one
* `crit`: the numbers that say which solution is meant, the most important one first
* `hr`, `hc`: they read the present choice and later ones, and are continuous in the present one
* `hs`: together with the later choices they determine the scores

The result is a behaviour that follows the rule and is picked, and every other one agrees with it
wherever the robot chooses. -/
theorem picked_exactly_one [Finite A] (hR : R.Ok) {crit : List ((X → A → ℝ) → X → ℝ)}
    (hr : ∀ c ∈ crit, R.FromNow c) (hc : ∀ c ∈ crit, R.ContNow c) (hs : R.Separates crit) :
    ∃ p, R.Picked crit p ∧ ∀ p', R.Picked crit p' → ∀ s, R.moves s → p' s = p s := by
  -- solving the rule with a law at a state depends on the later choices only
  have tr : ∀ p p', R.Laws p → R.Laws p' → ∀ s, R.moves s → R.SameLater p p' s →
      ∀ q ∈ lawsOn (R.menu s), R.SolvesAt (Function.update p s q) s →
        R.SolvesAt (Function.update p' s q) s := fun p p' hp hp' s hs hl q hq h =>
    h.congr (by rw [Function.update_self, Function.update_self]) fun a ha =>
      hR.reads _ _ (hp.update hq) (hp'.update hq) s hs (fun s' hs' h' => by
        have hne : s' ≠ s := fun e => absurd h' (e ▸ lt_irrefl _)
        rw [Function.update_of_ne hne, Function.update_of_ne hne]
        exact hl s' hs' h') (by rw [Function.update_self, Function.update_self]) a ha
  have sym : ∀ {p p' : X → A → ℝ} {s}, R.SameLater p p' s → R.SameLater p' p s :=
    fun h s' hs' h' => (h s' hs' h').symm
  have law : ∀ {p : X → A → ℝ} {s q}, R.SolvesAt (Function.update p s q) s →
      q ∈ lawsOn (R.menu s) := fun h => by
    have := h.1
    rwa [Function.update_self] at this
  obtain ⟨p, hp, hg⟩ := build hR.ne_nil hR.nodup
    (good := fun p s q => R.SolvesAt (Function.update p s q) s ∧
      ∀ q', R.SolvesAt (Function.update p s q') s →
        AtLeast (crit.map fun c q => c (Function.update p s q) s) q q')
    (fun p hp s hs => best_exists hR hc hp hs)
    fun p p' hp hp' s hs hl q hq h => ⟨tr p p' hp hp' s hs hl q hq h.1, fun q' hq' =>
      atLeast_later hr hp hp' hs hl hq (law hq')
        (h.2 q' (tr p' p hp' hp s hs (sym hl) q' (law hq') hq'))⟩
  have hf : R.Follows p := fun s hs => by
    have := (hg s hs).1
    rwa [Function.update_eq_self] at this
  refine ⟨p, ⟨hf, fun s hs => (hg s hs).2⟩, fun p' hp' => hp'.1.unique hf fun s hs' hl => ?_⟩
  -- two picked behaviours that agree afterwards have the same numbers
  have s1 : R.SolvesAt (Function.update p s (p' s)) s := by
    refine tr p' p hp'.1.laws hp s hs' hl _ (hp'.1 s hs').1 ?_
    rw [Function.update_eq_self]
    exact hp'.1 s hs'
  have s2 : R.SolvesAt (Function.update p' s (p s)) s := by
    refine tr p p' hp hp'.1.laws s hs' (sym hl) _ (hf s hs').1 ?_
    rw [Function.update_eq_self]
    exact hf s hs'
  have a1 := (hg s hs').2 _ s1
  have a2 := atLeast_later hr hp'.1.laws hp hs' hl (hp'.1 s hs').1 (hf s hs').1
    (hp'.2 s hs' _ s2)
  refine hs p' p hp'.1.laws hp s hs' hl fun c hc' => ?_
  have h3 := atLeast_antisymm a2 a1 _ (List.mem_map.2 ⟨c, hc', rfl⟩)
  have h4 : c (Function.update p s (p' s)) s = c (Function.update p s (p s)) s := h3
  rw [Function.update_eq_self] at h4
  rw [← h4]
  refine hr c hc' _ _ hp'.1.laws (hp.update (hp'.1 s hs').1) s hs' (fun s' hs'' h' => ?_) ?_
  · have hne : s' ≠ s := fun e => absurd h' (e ▸ lt_irrefl _)
    rw [Function.update_of_ne hne]
    exact hl s' hs'' h'
  · rw [Function.update_self]

end StepRule

end SafeAgents.Constrained
