import Trial.Rules.ReferenceRound

/-!
# Rules at one state, followed in a whole model (trial)

`Trial/Rules/ReferenceVersions.lean` describes a rule at one state: a relation `T c r p` between a
choice point, a reference and a law. This file says what it means that the robot follows such a rule
in a whole model of the Round domain.

* `Whole`: the situation: a model, the humans whose power counts, the assistance values and a level
  that is a component of the state. The assistance values may read how the robot chooses later.
* `Whole.policy W p`: the robot's policy with the probabilities `p s a`; `Whole.Behaviour W p`: `p`
  is a law on the menu at every state that is not terminal.
* `Whole.point W L p s`: the choice point at `s` (`roundPoint`), when the robot follows `p`.
* **`Follows T L W p`**: at every state that is not terminal the rule `T` allows the law `p s` at
  the choice point that the later choices give. The rule is asked at one state after the other; no
  state reads the choice at a state that is not later, and the present function `Λ` at `s` carries
  the choice at `s` itself.
* `LPFits L`: what is asked of an object `L` of long-term power; `RuleAt.Regular T`: what is asked
  of a rule. `Trial/Rules/ReferenceWholeLP.lean` proves the first for the paper's metric at `ρ = 1`,
  `Trial/Rules/ReferenceWholeVersions.lean` the second for the versions.
* `point_same`: the choice point at `s` reads the choices at states of lower rank only.

**Status**: definitions, for review (plan rule 37), and elementary facts, proved; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ A : Type}

/-! ### The situation, behaviours, the choice points -/

/-- **A situation of a whole model**: what a rule of the robot needs besides the metric. Why the
assistance values read a policy: the assistance value of an action is an expected utility, which
depends on how the robot chooses later. Constant assistance values are a special case.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans' actions
  and the goal labels

The result is the type of situations. -/
structure Whole (n : ℕ) (St Ar Ah Γ : Type) where
  /-- the model of the Round domain -/
  model : RoundModel n St Ar Ah Γ ℝ
  /-- the humans whose power counts -/
  who : List (Fin n)
  /-- `q π s a`: the assistance value of the action `a` at `s`, if the robot follows `π` later -/
  assist : (St → FinDist ℝ Ar) → St → Ar → ℝ
  /-- a number that is a component of the state, set before the choice there -/
  level : St → ℝ

/-- **The laws of a situation.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `W`: the situation

The result is a proposition. -/
structure Whole.Ok (W : Whole n St Ar Ah Γ) : Prop where
  /-- the model lies in the Round domain

  * `n`, `St`, `Ar`, `Ah`, `Γ`, `W`: as in `Whole.Ok`
  * `self`: the proof of the laws -/
  wf : W.model.WF
  /-- no human is counted twice

  * `n`, `St`, `Ar`, `Ah`, `Γ`, `W`: as in `Whole.Ok`
  * `self`: the proof of the laws -/
  nodup : W.who.Nodup
  /-- at least one human is counted

  * `n`, `St`, `Ar`, `Ah`, `Γ`, `W`: as in `Whole.Ok`
  * `self`: the proof of the laws -/
  ne_nil : W.who ≠ []
  /-- the assistance values at a state read the robot's choices at states of lower rank only

  * `n`, `St`, `Ar`, `Ah`, `Γ`, `W`: as in `Whole.Ok`
  * `self`: the proof of the laws
  * `π`, `π'`: two policies
  * `s`: the state -/
  later : ∀ π π' s, (∀ s', W.model.rank s' < W.model.rank s → π s' = π' s') →
    W.assist π s = W.assist π' s

/-- **The policy with given probabilities.** At terminal states, where nothing is chosen, all
actions are equally likely; this convention has no effect on any quantity.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `W`: the situation, read for the menus and the terminal states
* `p`: the probability of each action at each state

The result is a policy of the robot. -/
noncomputable def Whole.policy (W : Whole n St Ar Ah Γ) (p : St → Ar → ℝ) : St → FinDist ℝ Ar :=
  fun s => if W.model.terminal s then uniformTie (W.model.robotMenu s)
    else FinDist.ofFn (W.model.robotMenu s) (p s)

/-- **A behaviour of the robot**: a law on the menu at every state that is not terminal.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `W`: the situation
* `p`: the probability of each action at each state

The result is a proposition. -/
def Whole.Behaviour (W : Whole n St Ar Ah Γ) (p : St → Ar → ℝ) : Prop :=
  ∀ s, W.model.terminal s = false → p s ∈ lawsOn (W.model.robotMenu s)

/-- **The choice point at a state of a whole model**, when the robot follows the behaviour `p`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `[DecidableEq St]`: equality of states, to change the policy at one of them
* `W`: the situation
* `L`: the object of long-term power
* `p`: the robot's behaviour
* `s`: the state

The result is the choice point `roundPoint` with the assistance values and the level of `W`. -/
noncomputable def Whole.point [DecidableEq St] (W : Whole n St Ar Ah Γ) (L : RoundLPObject ℝ)
    (p : St → Ar → ℝ) (s : St) : ChoicePoint Ar :=
  roundPoint W.model L W.who (W.policy p) (W.assist (W.policy p) s) (W.level s) s

/-- **The robot follows the rule `T` in the whole model**: `p` is a behaviour, and at every state
that is not terminal the rule allows the law `p s`, with some reference, at the choice point there.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `T`: the rule at one state
* `L`: the object of long-term power
* `W`: the situation
* `p`: the robot's behaviour

The result is a proposition. -/
def Follows [DecidableEq St] (T : RuleAt Ar) (L : RoundLPObject ℝ) (W : Whole n St Ar Ah Γ)
    (p : St → Ar → ℝ) : Prop :=
  W.Behaviour p ∧ ∀ s, W.model.terminal s = false → ∃ r, T (W.point L p s) r (p s)

/-! ### What is asked of the metric and of the rule -/

/-- **What the statements on whole models ask of an object of long-term power**: at a state it reads
the robot's choices there and at states of lower rank, and it is continuous in the choice there.

* `L`: the object

The result is a proposition. -/
structure LPFits (L : RoundLPObject ℝ) : Prop where
  /-- the value at a state reads the choices at that state and at states of lower rank only

  * `L`, `self`: the object, and the proof of `LPFits`
  * `n`, `St`, `Ar`, `Ah`, `Γ`, `M`: a model
  * `π`, `π'`: two policies, admissible with `M`
  * `who`: the counted humans, without repetitions and not empty
  * `s`: the state, where and below which the policies agree -/
  reads : ∀ {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {π π' : St → FinDist ℝ Ar}, Adm (roundDomain ℝ) M π → Adm (roundDomain ℝ) M π' →
    ∀ {who : List (Fin n)}, who.Nodup → who ≠ [] → ∀ s, π s = π' s →
    (∀ s', M.rank s' < M.rank s → π s' = π' s') → L.val M π who s = L.val M π' who s
  /-- every state that is not terminal gives a choice point that meets `ChoicePoint.Ok`

  * `L`, `self`: the object, and the proof of `LPFits`
  * `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `M`, `π`: a model and an admissible policy
  * `who`: the counted humans, without repetitions and not empty
  * `q`, `v`: the assistance values and the level
  * `s`: the state -/
  ok : ∀ {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] {M : RoundModel n St Ar Ah Γ ℝ}
    {π : St → FinDist ℝ Ar}, Adm (roundDomain ℝ) M π → ∀ {who : List (Fin n)}, who.Nodup →
    who ≠ [] → ∀ (q : Ar → ℝ) (v : ℝ) {s : St}, M.terminal s = false →
    (roundPoint M L who π q v s).Ok

/-- **Two choice points that are the same for a rule**: the same menu and level, the same data on
the menu, and the same present function on the laws on the menu.

* `A`: the actions
* `c`, `c'`: the choice points

The result is a proposition. -/
structure ChoicePoint.Same (c c' : ChoicePoint A) : Prop where
  /-- the menus agree

  * `A`, `c`, `c'`, `self`: the choice points, and the proof of `ChoicePoint.Same` -/
  menu : c'.menu = c.menu
  /-- the levels after the actions of the menu agree

  * `A`, `c`, `c'`, `self`: as in `menu`
  * `a`: the action -/
  after : ∀ a ∈ c.menu, c'.after a = c.after a
  /-- the assistance values of the actions of the menu agree

  * `A`, `c`, `c'`, `self`: as in `menu`
  * `a`: the action -/
  assist : ∀ a ∈ c.menu, c'.assist a = c.assist a
  /-- the present functions agree on the laws on the menu

  * `A`, `c`, `c'`, `self`: as in `menu`
  * `x`: the law -/
  present : ∀ x ∈ lawsOn c.menu, c'.present x = c.present x
  /-- the levels that were set earlier agree

  * `A`, `c`, `c'`, `self`: as in `menu` -/
  level : c'.level = c.level

/-- **A regular rule at one state**: it gives laws on the menu, and it reads the data on the menu
and the present function on the laws on the menu only.

* `A`: the actions
* `T`: the rule

The result is a proposition. -/
structure RuleAt.Regular (T : RuleAt A) : Prop where
  /-- the rule gives laws on the menu

  * `A`, `T`, `self`: the rule, and the proof of `RuleAt.Regular`
  * `c`, `r`, `p`: a choice point, a reference and a law that the rule allows -/
  law : ∀ c : ChoicePoint A, c.Ok → ∀ r p, T c r p → p ∈ lawsOn c.menu
  /-- the rule does not tell two choice points apart that are the same in the sense of `Same`

  * `A`, `T`, `self`: as in `law`
  * `c`, `c'`: the choice points
  * `r`, `p`: a reference and a law that the rule allows at `c` -/
  reads : ∀ c c' : ChoicePoint A, c.Ok → c.Same c' → ∀ r p, T c r p → T c' r p

/-! ### Elementary facts -/

/-- A behaviour gives an admissible policy.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `W`: the situation, whose model lies in the Round domain
* `hW`: that hypothesis
* `p`: a behaviour
* `hp`: `p` is a behaviour

The result is that the model and the policy are admissible. -/
theorem Whole.policy_adm {W : Whole n St Ar Ah Γ} (hW : W.model.WF) {p : St → Ar → ℝ}
    (hp : W.Behaviour p) : Adm (roundDomain ℝ) W.model (W.policy p) := by
  refine ⟨hW, fun s => ?_⟩
  unfold Whole.policy
  cases hs : W.model.terminal s
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨fun a ⟨w, hw, _⟩ => ?_, fun _ => ⟨fun x hx => ?_, ?_⟩⟩
    · obtain ⟨b, hb, e⟩ := List.mem_map.1 hw
      have e1 : b = a := congrArg Prod.fst e
      exact e1 ▸ hb
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact (hp s hs).1 b
    · show (((W.model.robotMenu s).map fun a => (a, p s a)).map Prod.snd).sum = 1
      rw [List.map_map]
      exact (hp s hs).2.2
  · simp only [ite_true]
    exact ⟨uniformTie_isTie.onList _, uniformTie_isTie.prob _⟩

/-- Another choice at one state is another behaviour.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `W`, `p`: the situation and the behaviour
* `s`: a state that is not terminal
* `hs`: the state is not terminal
* `x`: the probabilities at `s`

The result is that `choiceAt` of the policy is the policy of the changed behaviour. -/
theorem Whole.choiceAt_policy [DecidableEq St] (W : Whole n St Ar Ah Γ) (p : St → Ar → ℝ) {s : St}
    (hs : W.model.terminal s = false) (x : Ar → ℝ) :
    choiceAt W.model (W.policy p) s x = W.policy (Function.update p s x) := by
  funext s'
  by_cases h : s' = s
  · subst h
    simp [choiceAt, Whole.policy, hs]
  · simp [choiceAt, Whole.policy, h]

/-- At every state that is not terminal the present function at the robot's own choice is the
long-term power there: `Λ(p s) = L(s)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `W`, `L`, `p`: the situation, the object of long-term power and the behaviour
* `s`: a state that is not terminal
* `hs`: the state is not terminal

The result is that equation. -/
theorem Whole.present_self [DecidableEq St] (W : Whole n St Ar Ah Γ) (L : RoundLPObject ℝ)
    (p : St → Ar → ℝ) {s : St} (hs : W.model.terminal s = false) :
    (W.point L p s).present (p s) = L.val W.model (W.policy p) W.who s := by
  show L.val W.model (choiceAt W.model (W.policy p) s (p s)) W.who s = _
  rw [W.choiceAt_policy p hs, Function.update_eq_self]

/-- The next state after an action of the menu has a lower rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `M`: a model of the Round domain
* `hM`: `M` lies in the Round domain
* `ν`: a joint law of the humans
* `hν`: `ν` is a joint law of the form
* `s`: a state that is not terminal
* `hs`: the state is not terminal
* `a`: an action of the menu at `s`
* `ha`: `a` is in the menu
* `s'`: a state that `nextLaw` charges
* `h`: `nextLaw` charges `s'`

The result is `rank s' < rank s`. -/
theorem nextLaw_rank_lt {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {ν : St → FinDist ℝ (List Ah)}
    (hν : M.toRoundForm.IsJoint ν) {s : St} (hs : M.terminal s = false) {a : Ar}
    (ha : a ∈ M.robotMenu s) {s' : St} (h : (nextLaw M ν s a).Charges s') :
    M.rank s' < M.rank s := by
  obtain ⟨as, has, h'⟩ := FinDist.Charges.of_bind h
  exact hM.form.rank_lt s hs a ha as ((hν s hs).2 as has) s' h'

/-- Two behaviours that agree at the states of lower rank give the same policy there.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `W`: the situation
* `p`, `p'`: two behaviours
* `N`: a bound of the rank
* `h`: they agree at the states of a rank below `N` that are not terminal
* `s`: a state of a rank below `N`
* `hs`: the rank of `s` is below `N`

The result is the equality of the two choices at `s`. -/
theorem Whole.policy_congr (W : Whole n St Ar Ah Γ) {p p' : St → Ar → ℝ} {N : ℕ}
    (h : ∀ s, W.model.rank s < N → W.model.terminal s = false → p s = p' s) {s : St}
    (hs : W.model.rank s < N) : W.policy p s = W.policy p' s := by
  unfold Whole.policy
  cases ht : W.model.terminal s
  · rw [h s hs ht]
  · rfl

/-- **The choice point at a state reads the choices at states of lower rank only.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `L`: an object of long-term power
* `hL`: `LPFits L`
* `W`: the situation
* `hW`: the laws of the situation
* `p`, `p'`: two behaviours
* `hp`, `hp'`: `p` and `p'` are behaviours
* `s`: a state that is not terminal
* `hs`: the state is not terminal
* `h`: they agree at the states of a lower rank than `s` that are not terminal

The result is that the two choice points at `s` are the same for a rule. -/
theorem point_same [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) {p p' : St → Ar → ℝ} (hp : W.Behaviour p)
    (hp' : W.Behaviour p') {s : St} (hs : W.model.terminal s = false)
    (h : ∀ s', W.model.rank s' < W.model.rank s → W.model.terminal s' = false → p s' = p' s') :
    (W.point L p s).Same (W.point L p' s) := by
  have hπ := fun s' (hs' : W.model.rank s' < W.model.rank s) => W.policy_congr h hs'
  have hA := Whole.policy_adm hW.wf hp
  have hA' := Whole.policy_adm hW.wf hp'
  refine ⟨rfl, fun a ha => ?_, fun a _ => ?_, fun x hx => ?_, rfl⟩
  · refine FinDist.expect_congr _ _ _ fun y hy hy0 => ?_
    have hlt : W.model.rank y.1 < W.model.rank s :=
      nextLaw_rank_lt hW.wf hW.wf.joint_joint hs ha ⟨y.2, hy, hy0⟩
    exact (hL.reads hA hA' hW.nodup hW.ne_nil y.1 (hπ y.1 hlt) fun s' h' =>
      hπ s' (h'.trans hlt)).symm
  · exact (congrFun (hW.later _ _ s hπ) a).symm
  · refine (hL.reads (choiceAt_adm hA s hx) (choiceAt_adm hA' s hx) hW.nodup hW.ne_nil s ?_
      fun s' h' => ?_).symm
    · show Function.update _ _ _ s = Function.update _ _ _ s
      rw [Function.update_self, Function.update_self]
    · rw [choiceAt_of_rank_lt _ _ _ _ _ h', choiceAt_of_rank_lt _ _ _ _ _ h', hπ s' h']

/-- The choice point at a state that is not terminal meets `ChoicePoint.Ok`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `L`, `hL`, `W`, `hW`: as in `point_same`
* `p`: a behaviour
* `hp`: `p` is a behaviour
* `s`: a state that is not terminal
* `hs`: the state is not terminal

The result is `ChoicePoint.Ok`. -/
theorem point_ok [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L) {W : Whole n St Ar Ah Γ}
    (hW : W.Ok) {p : St → Ar → ℝ} (hp : W.Behaviour p) {s : St}
    (hs : W.model.terminal s = false) : (W.point L p s).Ok :=
  hL.ok (Whole.policy_adm hW.wf hp) hW.nodup hW.ne_nil _ _ hs

end SafeAgents.Constrained
