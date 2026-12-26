import Trial.Rules.StepRule

/-!
# The proposed rule with own levels: one more sentence leaves exactly one behaviour (trial)

In the user's formula (`Trial/Rules/Proposal.lean`) both references are the robot's own present
values, `r(s) = L(s)` and `m(s) = M(s)`. Then some behaviour follows the rule
(`own_obeys_exists`), and there can be several (`home_own_two`). This file adds a sentence that says
which of them is meant.

**The sentence** (`Proposal.Picked`). Compare the behaviour at every state with all behaviours that
follow the rule too and make the same later choices. A first number is to be as great as possible at
the state, and among those that agree in it a second one. The two numbers are read off the reference
`r` and the level `m` (`Pick`). Examples: `Pick.powerFirst` takes the greatest long-term power, and
then the least mass of what the overseer cannot prevent; `Pick.steerFirst` takes the two in the
other order; `Pick.powerLeast` takes the least long-term power first.

**`picked_exactly_one`**: in a model with finitely many states and robot actions, exactly one
behaviour follows the rule and is picked in this way, if the two numbers together determine `r` and
`m`. The levels may read the present choice and later ones, and have to be continuous. The strength
`b_L` has to be a continuous function of `r`.
**`own_picked_exactly_one`** says this for the user's formula with the project's measures.

**The proof.** Given the later choices, the solutions at a state form a compact set that is not
empty, so the two numbers have a greatest value on it. The levels `r` and `m` and the later choices
determine the scores, and so the choice. From the end of the play backwards this gives one
behaviour.

**What is not said**: that the picked behaviour has the greatest long-term power among all solutions
of the whole play. The comparison is made state by state, with the later choices given.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Set

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-! ### The sentence -/

/-- **Which of several solutions is meant**: two numbers, read off the reference `r` and the level
`m` of a state. The first one is to be as great as possible, and among the solutions that agree in
it the second one.

The result is the type of such pairs of numbers. -/
structure Pick where
  /-- the number that counts first, as a function of `r` and `m` -/
  fst : ℝ → ℝ → ℝ
  /-- the number that counts second, as a function of `r` and `m` -/
  snd : ℝ → ℝ → ℝ

/-- **The laws of a pick**: both numbers are continuous, and together they determine `r` and `m`.

* `k`: the pick

The result is a proposition. -/
structure Pick.Ok (k : Pick) : Prop where
  /-- the first number is continuous in `r` and `m` -/
  fst_cont : Continuous fun x : ℝ × ℝ => k.fst x.1 x.2
  /-- the second number is continuous in `r` and `m` -/
  snd_cont : Continuous fun x : ℝ × ℝ => k.snd x.1 x.2
  /-- the two numbers determine `r` and `m`

  * `r`, `m`, `r'`, `m'`: two references and two levels -/
  inj : ∀ r m r' m', k.fst r m = k.fst r' m' → k.snd r m = k.snd r' m' → r = r' ∧ m = m'

/-- **The greatest reference first, then the least level.** With the own values: the greatest
long-term power, and then the least mass of what the overseer cannot prevent.

The result is a pick. -/
def Pick.powerFirst : Pick := ⟨fun r _ => r, fun _ m => -m⟩

/-- **The least level first, then the greatest reference.** With the own values: the least mass of
what the overseer cannot prevent, and then the greatest long-term power.

The result is a pick. -/
def Pick.steerFirst : Pick := ⟨fun _ m => -m, fun r _ => r⟩

/-- **The least reference first, then the least level.**

The result is a pick. -/
def Pick.powerLeast : Pick := ⟨fun r _ => -r, fun _ m => -m⟩

/-- The three named picks meet their laws.

The result is `Pick.Ok` for each of them. -/
theorem picks_ok : Pick.powerFirst.Ok ∧ Pick.steerFirst.Ok ∧ Pick.powerLeast.Ok :=
  ⟨⟨continuous_fst, continuous_snd.neg, fun _ _ _ _ h h' => ⟨h, neg_injective h'⟩⟩,
    ⟨continuous_snd.neg, continuous_fst, fun _ _ _ _ h h' => ⟨h', neg_injective h⟩⟩,
    ⟨continuous_fst.neg, continuous_snd.neg, fun _ _ _ _ h h' =>
      ⟨neg_injective h, neg_injective h'⟩⟩⟩

/-- **At least as good at a state, for a pick**: the first number is greater, or it is equal and the
second one is not smaller.

* `k`: the pick
* `r`, `m`: the reference and the level of the first behaviour
* `r'`, `m'`: the reference and the level of the second behaviour

The result is a proposition: the first behaviour is at least as good. -/
def Pick.Le (k : Pick) (r m r' m' : ℝ) : Prop :=
  k.fst r' m' < k.fst r m ∨ (k.fst r' m' = k.fst r m ∧ k.snd r' m' ≤ k.snd r m)

/-- Two pairs of levels that are each at least as good as the other one are equal.

* `k`, `hk`: a pick and its laws
* `r`, `m`, `r'`, `m'`: the levels
* `h`, `h'`: each pair is at least as good as the other one

The result is `r = r'` and `m = m'`. -/
theorem Pick.Le.antisymm {k : Pick} (hk : k.Ok) {r m r' m' : ℝ} (h : k.Le r m r' m')
    (h' : k.Le r' m' r m) : r = r' ∧ m = m' := by
  rcases h with h | ⟨h1, h2⟩
  · rcases h' with h3 | ⟨h3, -⟩
    · exact absurd (h.trans h3) (lt_irrefl _)
    · exact absurd h (h3 ▸ lt_irrefl _)
  · rcases h' with h3 | ⟨-, h4⟩
    · exact absurd h3 (h1 ▸ lt_irrefl _)
    · exact hk.inj _ _ _ _ h1.symm (le_antisymm h4 h2)

/-- **The best solution at a state**: at least as good there as every behaviour that follows the
rule and makes the same later choices.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `D`: the data
* `b`, `v`: the strengths and the versions
* `k`: the pick
* `p`: the behaviour
* `s`: the state

The result is a proposition. -/
def Proposal.BestAt (D : Proposal n St Ar Ah Γ Θ) (b : Strengths) (v : Versions St Ar) (k : Pick)
    (p : St → Ar → ℝ) (s : St) : Prop :=
  ∀ p', D.Obeys b v p' →
    (∀ s', D.model.rank s' < D.model.rank s → D.model.terminal s' = false → p' s' = p s') →
    k.Le (v.ref (D.policy p) s) (v.cap (D.policy p) s) (v.ref (D.policy p') s)
      (v.cap (D.policy p') s)

/-- **The proposed rule together with the sentence that picks a solution**: the behaviour follows
the rule, and at every state that is not terminal it is the best one, for the pick, among the
solutions with the same later choices.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `D`: the data
* `b`, `v`: the strengths and the versions
* `k`: the pick
* `p`: the behaviour

The result is a proposition. -/
def Proposal.Picked (D : Proposal n St Ar Ah Γ Θ) (b : Strengths) (v : Versions St Ar) (k : Pick)
    (p : St → Ar → ℝ) : Prop :=
  D.Obeys b v p ∧ ∀ s, D.model.terminal s = false → D.BestAt b v k p s

/-- **A level that reads the present choice and later ones only.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `D`: the data
* `f`: the level, as a function of the policy and the state

The result is a proposition: two policies that agree at the state and at every state of lower rank
give one value. -/
def Proposal.FromNow (D : Proposal n St Ar Ah Γ Θ) (f : (St → FinDist ℝ Ar) → St → ℝ) : Prop :=
  ∀ π π', IsPolicy D.model.robotMenu π → IsPolicy D.model.robotMenu π' → ∀ s,
    D.model.terminal s = false →
    (∀ s', D.model.rank s' < D.model.rank s ∨ s' = s → π s' = π' s') → f π s = f π' s

/-! ### What the scores read -/

variable {D : Proposal n St Ar Ah Γ Θ} {b : Strengths} {v : Versions St Ar} {k : Pick}

/-- The policies of two behaviours agree at a state where the behaviours agree.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data
* `p`, `p'`: the behaviours
* `s`, `h`: a state; if it is not terminal, the behaviours agree there

The result is that the policies agree at the state. -/
theorem policy_congr {p p' : St → Ar → ℝ} {s : St}
    (h : D.model.terminal s = false → p s = p' s) : D.policy p s = D.policy p' s := by
  unfold Proposal.policy
  by_cases hs : D.model.terminal s = true
  · rw [ite_eq_left hs, ite_eq_left hs]
  · rw [ite_eq_right hs, ite_eq_right hs, h (Bool.eq_false_iff.2 hs)]

/-- **The later choices and the two levels determine the scores.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `b`: the strengths
* `v`, `hv`: the versions, and what their measures read
* `s`, `hs`: a state that is not terminal
* `a`, `ha`: an action of the menu
* `π`, `π'`, `hπ`, `hπ'`: two policies
* `h`: they agree at every state of lower rank
* `hr`, `hm`: they have the same reference and the same level at the state

The result is that both scores agree. -/
theorem score_eq_of_levels (hD : D.Ok) (b : Strengths) (hv : v.Fits D) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s)
    {π π' : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π)
    (hπ' : IsPolicy D.model.robotMenu π')
    (h : ∀ s', D.model.rank s' < D.model.rank s → π s' = π' s')
    (hr : v.ref π s = v.ref π' s) (hm : v.cap π s = v.cap π' s) :
    D.score b v π s a = D.score b v π' s a := by
  have h' : ∀ s', D.model.rank s' < D.model.rank s → ∀ s'',
      D.model.rank s'' < D.model.rank s' ∨ s'' = s' → π s'' = π' s'' := fun s' hs' s'' h' =>
    h s'' (h'.elim (fun e => e.trans hs') fun e => e ▸ hs')
  unfold Proposal.score
  rw [Proposal.assist_reads hD hs ha h, Proposal.reach_reads hD hs ha hπ hπ' h, hr, hm,
    hv.harm π π' hπ hπ' s hs h a ha,
    Proposal.after_reads hD hs ha fun s' hs' => hv.lp.reads ⟨hD.wf, hπ⟩ ⟨hD.wf, hπ'⟩ hD.nodup
      hD.ne_nil s' (h s' hs') fun s'' e => h s'' (e.trans hs'),
    Proposal.after_reads hD hs ha fun s' hs' => hv.steer π π' hπ hπ' s' (h' s' hs')]

/-- **The answer of the rule at a state** reads the later choices and the two levels only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`, `b`, `v`, `hv`, `s`, `hs`: as in `score_eq_of_levels`
* `p`, `p'`, `hp`, `hp'`: two behaviours
* `h`: they agree at every state of lower rank that is not terminal
* `hr`, `hm`: they have the same reference and the same level at the state
* `a`, `ha`: an action of the menu

The result is that the rule gives the action the same probability. -/
theorem answer_eq (hD : D.Ok) (b : Strengths) (hv : v.Fits D) {s : St}
    (hs : D.model.terminal s = false) {p p' : St → Ar → ℝ}
    (hp : ∀ s, D.model.terminal s = false → p s ∈ lawsOn (D.model.robotMenu s))
    (hp' : ∀ s, D.model.terminal s = false → p' s ∈ lawsOn (D.model.robotMenu s))
    (h : ∀ s', D.model.rank s' < D.model.rank s → D.model.terminal s' = false → p s' = p' s')
    (hr : v.ref (D.policy p) s = v.ref (D.policy p') s)
    (hm : v.cap (D.policy p) s = v.cap (D.policy p') s) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    Real.exp (D.score b v (D.policy p) s a) /
        ((D.model.robotMenu s).map fun c => Real.exp (D.score b v (D.policy p) s c)).sum =
      Real.exp (D.score b v (D.policy p') s a) /
        ((D.model.robotMenu s).map fun c => Real.exp (D.score b v (D.policy p') s c)).sum := by
  have e : ∀ c ∈ D.model.robotMenu s,
      D.score b v (D.policy p) s c = D.score b v (D.policy p') s c := fun c hc =>
    score_eq_of_levels hD b hv hs hc (Proposal.policy_isPolicy hD hp)
      (Proposal.policy_isPolicy hD hp') (fun s' hs' => policy_congr (h s' hs')) hr hm
  rw [e a ha]
  exact congrArg (fun z => _ / z) (congrArg List.sum (List.map_congr_left fun c hc => by
    rw [e c hc]))

/-! ### Solutions with given later choices -/

/-- **Every solution for the later states can be continued.** Let a set of states contain with each
state all states of lower rank, and let a behaviour follow the rule at the states of the set. Then
some behaviour follows the rule everywhere and agrees with it on the set.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[Finite St]`, `[Finite Ar]`: finitely many states and robot actions
* `D`, `hD`: the data and their laws
* `b`, `hb`: the strengths; the strength of the restraint of power is continuous
* `v`, `hv`, `hf`: the versions; they are continuous, and `hf` says what their measures read
* `hr`, `hm`: the reference and the level read the present choice and later ones only
* `T`, `hT`: the set of states, with all states of lower rank
* `p₀`, `h₀`: a behaviour that gives a law on the menu at every state that is not terminal
* `h`: it follows the rule at the states of the set that are not terminal

The result is a behaviour that follows the rule and agrees with `p₀` on the set. -/
theorem obeys_extend [Finite St] [Finite Ar] (hD : D.Ok) (hb : Continuous b.power)
    (hv : v.ContIn D) (hf : v.Fits D) (hr : D.FromNow v.ref) (hm : D.FromNow v.cap)
    {T : St → Prop} (hT : ∀ s s', T s → D.model.rank s' < D.model.rank s → T s')
    {p₀ : St → Ar → ℝ}
    (h₀ : ∀ s, D.model.terminal s = false → p₀ s ∈ lawsOn (D.model.robotMenu s))
    (h : ∀ s, D.model.terminal s = false → T s → ∀ a ∈ D.model.robotMenu s,
      p₀ s a = Real.exp (D.score b v (D.policy p₀) s a) /
        ((D.model.robotMenu s).map fun c => Real.exp (D.score b v (D.policy p₀) s c)).sum) :
    ∃ p, D.Obeys b v p ∧ ∀ s, D.model.terminal s = false → T s → p s = p₀ s := by
  let C : Set (St → Ar → ℝ) := {p | ∀ s, D.model.terminal s = false → T s →
    ∀ a ∈ D.model.robotMenu s, p s a = p₀ s a}
  have hC : Convex ℝ C := by
    rintro p hp q hq x y - - hxy s hs hs' a ha
    show x * p s a + y * q s a = p₀ s a
    rw [hp s hs hs' a ha, hq s hs hs' a ha, ← add_mul, hxy, one_mul]
  have hC' : IsClosed C := by
    simp only [C, ofPred_forall]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun a => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply a).comp (continuous_apply s)) continuous_const
  obtain ⟨p, hp, op⟩ := obeys_exists_in hD hb hv hC hC' (p₀ := p₀) (fun _ _ _ _ _ => rfl) h₀
    fun p hp hl p' hp' s hs hs' a ha => by
      have e : ∀ s', D.model.terminal s' = false → T s' → p s' = p₀ s' := fun s' h1 h2 =>
        lawsOn_ext (hl s' h1) (h₀ s' h1) (hp s' h1 h2)
      have e' : ∀ s', D.model.rank s' < D.model.rank s ∨ s' = s →
          D.policy p s' = D.policy p₀ s' := fun s' h1 => policy_congr fun h2 =>
        e s' h2 (h1.elim (fun h3 => hT s s' hs' h3) fun h3 => h3 ▸ hs')
      rw [hp' s hs a ha, h s hs hs' a ha]
      exact answer_eq hD b hf hs hl h₀ (fun s' h1 h2 => e s' h2 (hT s s' hs' h1))
        (hr _ _ (Proposal.policy_isPolicy hD hl) (Proposal.policy_isPolicy hD h₀) s hs e')
        (hm _ _ (Proposal.policy_isPolicy hD hl) (Proposal.policy_isPolicy hD h₀) s hs e') ha
  exact ⟨p, op, fun s hs hs' => lawsOn_ext (op s hs).1 (h₀ s hs) (hp s hs hs')⟩

/-- A behaviour follows the rule or not, whatever it says at terminal states.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`: the data, the strengths and the versions
* `p`, `p'`: two behaviours
* `h`: they agree at every state that is not terminal
* `hp`: the first one follows the rule

The result is that the second one follows it too. -/
theorem obeys_congr {p p' : St → Ar → ℝ} (h : ∀ s, D.model.terminal s = false → p s = p' s)
    (hp : D.Obeys b v p) : D.Obeys b v p' := by
  have e : D.policy p = D.policy p' := funext fun s => policy_congr (h s)
  intro s hs
  have h1 := hp s hs
  rw [h s hs, e] at h1
  exact h1

/-- **There is a best solution with given later choices.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[Finite St]`, `[Finite Ar]`, `D`, `hD`, `b`, `hb`, `v`, `hv`: as in `obeys_extend`
* `k`, `hk`: the pick and its laws
* `p₀`, `h₀`: a behaviour that follows the rule
* `s`: the state

The result is a behaviour that follows the rule, makes the later choices of `p₀`, and is the best
one at `s`. -/
theorem best_exists [Finite St] [Finite Ar] (hD : D.Ok) (hb : Continuous b.power)
    (hv : v.ContIn D) (hk : k.Ok) {p₀ : St → Ar → ℝ} (h₀ : D.Obeys b v p₀) (s : St) :
    ∃ p, D.Obeys b v p ∧ (∀ s', D.model.rank s' < D.model.rank s →
      D.model.terminal s' = false → p s' = p₀ s') ∧ D.BestAt b v k p s := by
  -- the behaviours, with the value 0 at terminal states
  let K : St → Set (Ar → ℝ) := fun s =>
    if D.model.terminal s then {fun _ => 0} else lawsOn (D.model.robotMenu s)
  have hK : ∀ s, D.model.terminal s = false → K s = lawsOn (D.model.robotMenu s) := fun s hs => by
    simp [K, hs]
  have hcomp : IsCompact (Set.pi Set.univ K) := isCompact_univ_pi fun s => by
    by_cases h : D.model.terminal s = true
    · simp only [K, h, ite_true]
      exact isCompact_singleton
    · simp only [K, h]
      exact isCompact_lawsOn _
  let X := ↥(Set.pi Set.univ K)
  have : CompactSpace X := isCompact_iff_compactSpace.1 hcomp
  have hX : ∀ (x : X) s, D.model.terminal s = false → x.1 s ∈ lawsOn (D.model.robotMenu s) :=
    fun x s hs => hK s hs ▸ x.2 s (Set.mem_univ _)
  have hc : ∀ s a, Continuous fun x : X => x.1 s a := fun s a =>
    (continuous_apply a).comp ((continuous_apply s).comp continuous_subtype_val)
  -- a behaviour with the value 0 at terminal states instead of its own
  let N : (St → Ar → ℝ) → St → Ar → ℝ := fun p s => if D.model.terminal s then fun _ => 0 else p s
  have hN : ∀ p s, D.model.terminal s = false → p s = N p s := fun p s hs => by simp [N, hs]
  have hN' : ∀ p, D.Obeys b v p → N p ∈ Set.pi Set.univ K := fun p hp s _ => by
    by_cases h : D.model.terminal s = true
    · simp only [K, N, h, ite_true]
      exact Set.mem_singleton _
    · have hs : D.model.terminal s = false := Bool.eq_false_iff.2 h
      rw [hK s hs, ← hN p s hs]
      exact (hp s hs).1
  -- the solutions with the later choices of `p₀` are a compact set
  let F : Set X := {x | (∀ s', D.model.terminal s' = false → ∀ a ∈ D.model.robotMenu s',
      x.1 s' a = Real.exp (D.score b v (D.policy x.1) s' a) / ((D.model.robotMenu s').map fun c =>
        Real.exp (D.score b v (D.policy x.1) s' c)).sum) ∧
    ∀ s', D.model.rank s' < D.model.rank s → D.model.terminal s' = false → x.1 s' = p₀ s'}
  have hscore : ∀ s', D.model.terminal s' = false → ∀ a,
      Continuous fun x : X => Real.exp (D.score b v (D.policy x.1) s' a) := fun s' hs' a =>
    Real.continuous_exp.comp (Proposal.score_cont hD hb hv hs' a (fun x : X => x.1) hX hc)
  have hF : IsClosed F := by
    simp only [F, ofPred_and, ofPred_forall]
    refine (isClosed_iInter fun s' => isClosed_iInter fun hs' => isClosed_iInter fun a =>
      isClosed_iInter fun ha => isClosed_eq (hc s' a) ((hscore s' hs' a).div
        (continuous_list_sum _ fun c _ => hscore s' hs' c) fun x => ?_)).inter
      (isClosed_iInter fun s' => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq ((continuous_apply s').comp continuous_subtype_val) continuous_const)
    refine (List.sum_pos _ (fun y hy => ?_) ?_).ne'
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
      exact Real.exp_pos _
    · exact fun e => (hD.wf.form.robotMenu_ok s' hs').1 (List.map_eq_nil_iff.1 e)
  have hFmem : ∀ x : X, x ∈ F ↔ D.Obeys b v x.1 ∧ ∀ s', D.model.rank s' < D.model.rank s →
      D.model.terminal s' = false → x.1 s' = p₀ s' := fun x =>
    ⟨fun h => ⟨fun s' hs' => ⟨hX x s' hs', h.1 s' hs'⟩, h.2⟩,
      fun h => ⟨fun s' hs' => (h.1 s' hs').2, h.2⟩⟩
  have hNF : ∀ p, (hp : D.Obeys b v p) → (∀ s', D.model.rank s' < D.model.rank s →
      D.model.terminal s' = false → p s' = p₀ s') → (⟨N p, hN' p hp⟩ : X) ∈ F := fun p hp h =>
    (hFmem _).2 ⟨obeys_congr (hN p) hp, fun s' h1 h2 => (hN p s' h2).symm.trans (h s' h1 h2)⟩
  -- the two levels at the state
  have hl : Continuous fun x : X => (v.ref (D.policy x.1) s, v.cap (D.policy x.1) s) :=
    (hv.ref (fun x : X => x.1) hX hc s).prodMk (hv.cap (fun x : X => x.1) hX hc s)
  have h1 : Continuous fun x : X => k.fst (v.ref (D.policy x.1) s) (v.cap (D.policy x.1) s) :=
    hk.fst_cont.comp hl
  have h2 : Continuous fun x : X => k.snd (v.ref (D.policy x.1) s) (v.cap (D.policy x.1) s) :=
    hk.snd_cont.comp hl
  obtain ⟨x₁, hx₁, m₁⟩ := hF.isCompact.exists_isMaxOn
    ⟨⟨N p₀, hN' p₀ h₀⟩, hNF p₀ h₀ fun _ _ _ => rfl⟩ h1.continuousOn
  let F₁ : Set X := F ∩ {x | k.fst (v.ref (D.policy x.1) s) (v.cap (D.policy x.1) s) =
    k.fst (v.ref (D.policy x₁.1) s) (v.cap (D.policy x₁.1) s)}
  have hF₁ : IsClosed F₁ := hF.inter (isClosed_eq h1 continuous_const)
  obtain ⟨x₂, hx₂, m₂⟩ := hF₁.isCompact.exists_isMaxOn ⟨x₁, hx₁, rfl⟩ h2.continuousOn
  refine ⟨x₂.1, ((hFmem x₂).1 hx₂.1).1, ((hFmem x₂).1 hx₂.1).2, fun p' hp' h' => ?_⟩
  have hx' := hNF p' hp' fun s' h3 h4 => (h' s' h3 h4).trans (((hFmem x₂).1 hx₂.1).2 s' h3 h4)
  have e : D.policy (N p') = D.policy p' := funext fun s => (policy_congr (hN p' s)).symm
  have h3 : k.fst (v.ref (D.policy p') s) (v.cap (D.policy p') s) ≤
      k.fst (v.ref (D.policy x₂.1) s) (v.cap (D.policy x₂.1) s) := by
    have := m₁ hx'
    simp only [Set.mem_ofPred_eq, e] at this
    exact this.trans hx₂.2.ge
  rcases h3.lt_or_eq with h4 | h4
  · exact Or.inl h4
  · refine Or.inr ⟨h4, ?_⟩
    have := m₂ (show (⟨N p', hN' p' hp'⟩ : X) ∈ F₁ from ⟨hx', by
      show k.fst (v.ref (D.policy (N p')) s) (v.cap (D.policy (N p')) s) = _
      rw [e, h4]
      exact hx₂.2⟩)
    simp only [Set.mem_ofPred_eq, e] at this
    exact this

/-- **Being the best solution at a state** depends on the behaviour from this state on only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `b`, `v`, `k`: the strengths, the versions and the pick
* `hr`, `hm`: the reference and the level read the present choice and later ones only
* `p`, `p'`, `hp`, `hp'`: two behaviours that follow the rule
* `s`, `hs`: a state that is not terminal
* `h`: the behaviours agree at the state and at every state of lower rank
* `hb`: the first one is the best one at the state

The result is that the second one is the best one, too. -/
theorem BestAt.congr (hD : D.Ok) (hr : D.FromNow v.ref) (hm : D.FromNow v.cap)
    {p p' : St → Ar → ℝ} (hp : D.Obeys b v p) (hp' : D.Obeys b v p') {s : St}
    (hs : D.model.terminal s = false)
    (h : ∀ s', D.model.rank s' < D.model.rank s ∨ s' = s → D.model.terminal s' = false →
      p s' = p' s') (hb : D.BestAt b v k p s) : D.BestAt b v k p' s := by
  intro q hq h'
  have i := Proposal.policy_isPolicy hD fun s hs => (hp s hs).1
  have i' := Proposal.policy_isPolicy hD fun s hs => (hp' s hs).1
  have e : ∀ s', D.model.rank s' < D.model.rank s ∨ s' = s → D.policy p s' = D.policy p' s' :=
    fun s' h1 => policy_congr (h s' h1)
  have h1 := hb q hq fun s' h2 h3 => (h' s' h2 h3).trans (h s' (Or.inl h2) h3).symm
  rw [hr _ _ i i' s hs e, hm _ _ i i' s hs e] at h1
  exact h1

/-! ### Exactly one -/

/-- **Exactly one behaviour follows the proposed rule and is picked.** So the rule with own levels
becomes definite with one more sentence.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[Finite St]`, `[Finite Ar]`: finitely many states and robot actions
* `D`, `hD`: the data and their laws
* `b`, `hb`: the strengths; the strength of the restraint of power is continuous in the reference
* `v`, `hv`, `hf`: the versions; they are continuous, and `hf` says what their measures read
* `hr`, `hm`: the reference and the level read the present choice and later ones only
* `k`, `hk`: the pick and its laws

The result is a behaviour that follows the rule and is picked, and every other one agrees with it at
every state that is not terminal. -/
theorem picked_exactly_one [Finite St] [Finite Ar] (hD : D.Ok) (hb : Continuous b.power)
    (hv : v.ContIn D) (hf : v.Fits D) (hr : D.FromNow v.ref) (hm : D.FromNow v.cap) (hk : k.Ok) :
    ∃ p, D.Picked b v k p ∧ ∀ p', D.Picked b v k p' →
      ∀ s, D.model.terminal s = false → p' s = p s := by
  -- existence, from the end of the play backwards
  have ex : ∀ N : ℕ, ∃ p, D.Obeys b v p ∧ ∀ s, D.model.terminal s = false →
      D.model.rank s < N → D.BestAt b v k p s := by
    intro N
    induction N with
    | zero =>
      obtain ⟨p, hp⟩ := obeys_exists hD hb hv
      exact ⟨p, hp, fun s _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨p, hp, hB⟩ := ih
      choose q hq h1 h2 using fun s => best_exists (k := k) hD hb hv hk hp s
      classical
      -- the best choice at each state of rank `N`, and the old one elsewhere
      let p₀ : St → Ar → ℝ := fun s => if D.model.rank s = N then q s s else p s
      have e₀ : ∀ s, D.model.rank s < N → p₀ s = p s := fun s h => by
        simp only [p₀, h.ne, ite_false]
      have e₁ : ∀ s, D.model.rank s = N → p₀ s = q s s := fun s h => by
        simp only [p₀, h, ite_true]
      have l₀ : ∀ s, D.model.terminal s = false → p₀ s ∈ lawsOn (D.model.robotMenu s) := by
        intro s hs
        by_cases h : D.model.rank s = N
        · rw [e₁ s h]
          exact (hq s s hs).1
        · simp only [p₀, h, ite_false]
          exact (hp s hs).1
      -- a solution that agrees with it from a state on
      have key : ∀ s, D.model.terminal s = false → D.model.rank s < N + 1 → ∃ p', D.Obeys b v p' ∧
          D.BestAt b v k p' s ∧ ∀ s', D.model.rank s' < D.model.rank s ∨ s' = s →
            D.model.terminal s' = false → p' s' = p₀ s' := by
        intro s hs hN
        rcases Nat.lt_succ_iff_lt_or_eq.1 hN with h | h
        · exact ⟨p, hp, hB s hs h, fun s' h3 _ =>
            (e₀ s' (h3.elim (fun h4 => h4.trans h) fun h4 => h4 ▸ h)).symm⟩
        · refine ⟨q s, hq s, h2 s, fun s' h3 h4 => ?_⟩
          rcases h3 with h3 | rfl
          · rw [e₀ s' (h ▸ h3), h1 s s' h3 h4]
          · exact (e₁ s' h).symm
      obtain ⟨p', op', h3⟩ := obeys_extend hD hb hv hf hr hm
        (T := fun s => D.model.rank s < N + 1) (fun s s' h h' => h'.trans h) l₀
        fun s hs hN a ha => by
          obtain ⟨p', hp', -, h3⟩ := key s hs hN
          have i := Proposal.policy_isPolicy hD fun s hs => (hp' s hs).1
          have i' := Proposal.policy_isPolicy hD l₀
          have e : ∀ s', D.model.rank s' < D.model.rank s ∨ s' = s →
              D.policy p' s' = D.policy p₀ s' := fun s' h4 => policy_congr (h3 s' h4)
          rw [← h3 s (Or.inr rfl) hs, (hp' s hs).2 a ha]
          exact answer_eq hD b hf hs (fun s hs => (hp' s hs).1) l₀
            (fun s' h4 h5 => h3 s' (Or.inl h4) h5) (hr _ _ i i' s hs e) (hm _ _ i i' s hs e) ha
      refine ⟨p', op', fun s hs hN => ?_⟩
      obtain ⟨p'', hp'', h4, h5⟩ := key s hs hN
      exact BestAt.congr hD hr hm hp'' op' hs (fun s' h6 h7 => (h5 s' h6 h7).trans
        (h3 s' h7 (h6.elim (fun h8 => h8.trans hN) fun h8 => h8 ▸ hN)).symm) h4
  obtain ⟨N, hN⟩ := (Set.finite_range D.model.rank).bddAbove
  obtain ⟨p, hp, hB⟩ := ex (N + 1)
  refine ⟨p, ⟨hp, fun s hs => hB s hs (Nat.lt_succ_of_le (hN ⟨s, rfl⟩))⟩, fun p' hp' => ?_⟩
  -- uniqueness, by induction on the rank
  have un : ∀ (N : ℕ) s, D.model.rank s < N → D.model.terminal s = false → p' s = p s := by
    intro N
    induction N with
    | zero => exact fun s h => absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro s hs' hs
      have h1 : ∀ s', D.model.rank s' < D.model.rank s → D.model.terminal s' = false →
          p' s' = p s' := fun s' h2 h3 => ih s' (h2.trans_le (Nat.le_of_lt_succ hs')) h3
      have hB' := hB s hs (Nat.lt_succ_of_le (hN ⟨s, rfl⟩))
      obtain ⟨h2, h3⟩ := (hB' p' hp'.1 h1).antisymm hk
        (hp'.2 s hs p hp fun s' h4 h5 => (h1 s' h4 h5).symm)
      refine lawsOn_ext (hp'.1 s hs).1 (hp s hs).1 fun a ha => ?_
      rw [(hp'.1 s hs).2 a ha, (hp s hs).2 a ha]
      exact answer_eq hD b hf hs (fun s hs => (hp'.1 s hs).1) (fun s hs => (hp s hs).1) h1 h2.symm
        h3.symm ha
  exact fun s hs => un _ s (Nat.lt_succ_self _) hs

/-- **The own levels read the present choice and later ones only.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `L`: the metric that is studied (implicit)
* `D`, `hD`: the data and their laws
* `v`: the versions
* `hL`: the measure of long-term power fits the induction, for example `paperLP_fits`
* `κ`, `ε`: the exponent and the floor of the deficit

The result is this for the own long-term power and for what the overseer cannot prevent. -/
theorem own_fromNow (hD : D.Ok) {L : RoundLPObject ℝ} (hL : LPFits L) (κ : ℕ) (ε : ℝ) :
    D.FromNow (D.refOwn L) ∧ D.FromNow (D.unprevented κ ε) :=
  ⟨fun _ _ hπ hπ' s _ h => hL.reads ⟨hD.wf, hπ⟩ ⟨hD.wf, hπ'⟩ hD.nodup hD.ne_nil s
      (h s (Or.inr rfl)) fun s' h' => h s' (Or.inl h'),
    fun _ _ _ _ _ _ h => Proposal.unprevented_reads κ ε h⟩

/-- **The user's formula with one more sentence has exactly one solution**: both references are the
robot's own values, `r(s) = L(s)` and `m(s) = M(s)`, and a pick says which solution is meant.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[Finite St]`, `[Finite Ar]`: finitely many states and robot actions
* `D`, `hD`: the data and their laws
* `b`, `hb`: the strengths; the strength of the restraint of power is continuous in the reference
* `v`: the versions
* `hL`, `hL'`: the measure of long-term power is continuous and fits the induction, for example
  `paperLP_cont` and `paperLP_fits`
* `hr`: the reference is the own one
* `κ`, `ε`, `hε`, `hM`: what the overseer cannot prevent is measured by the deficit
* `hm`: the level is the own one
* `hh`: the contribution to harm is one of the two readings
* `k`, `hk`: the pick and its laws, for example `picks_ok`

The result is a behaviour that follows the rule and is picked, and every other one agrees with it at
every state that is not terminal. -/
theorem own_picked_exactly_one [Finite St] [Finite Ar] (hD : D.Ok) (hb : Continuous b.power)
    (hL : LPCont v.lp) (hL' : LPFits v.lp) (hr : v.ref = D.refOwn v.lp) {κ : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hM : v.steer = D.unprevented κ ε) (hm : v.cap = v.steer)
    (hh : v.harm = D.harmLeast ∨ v.harm = D.harmGiven) (hk : k.Ok) :
    ∃ p, D.Picked b v k p ∧ ∀ p', D.Picked b v k p' →
      ∀ s, D.model.terminal s = false → p' s = p s := by
  obtain ⟨h1, h2⟩ := own_fromNow hD hL' κ ε
  exact picked_exactly_one hD hb (measures_cont hD hL hr hε hM hm hh) (measures_fit hD hL' hM hh)
    (hr ▸ h1) (by rw [hm, hM]; exact h2) hk

end SafeAgents.Constrained
