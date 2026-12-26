import SafeAgents.Power.EmbeddingRank
import Trial.Power.Axioms.PaperC

/-!
# Trial: The EMPO paper's acyclic models are the models in rounds, and its capability is ours there

Plan task 3.1 (Phase B).  Statements for review, with their proofs.

**Point (a): acyclicity in place of the rank.**  The EMPO paper asks its stochastic game form to
be finite and acyclic.  A form of the Round domain (`RoundForm`) has the paper's data and a rank
that every transition lowers.  Here the paper's condition is stated on the data alone:

* `RoundForm.Next`: the successor relation of a form, read from the menus and the transition
  kernel; the rank is not read.
* `RoundForm.Acyclic`: no state reaches itself by one or more transitions.
* `RoundForm.PaperLaws`: the laws of the paper's form, with acyclicity in place of the rank.
* `RoundForm.WF.paperLaws` (proved): a form with the laws of the Round domain has the paper's
  laws.
* `RoundForm.PaperLaws.exists_rank` (proved): on a finite state space, a form with the paper's
  laws has a rank with which it has the laws of the Round domain; the rank is derived, as the
  number of the states reachable from a state.

So the paper's finite acyclic forms are exactly the data of the forms of the Round domain, and the
rank is a witness only: the capability of the embedded model does not read it
(`RoundModel.embedded_cap_rank`, `SafeAgents/Power/EmbeddingRank.lean`).  No structure without a
rank is added: `RoundForm` is the paper's form.

**Level C against the paper's formula.**  `paperGAC_onRound_eq_paperC` (proved): on the Round
domain, the paper's capability of the general layer (`paperGAC`), restricted by
`GACObject.onRound`, is the paper's formula `paperC` (`Trial/Power/Axioms/Paper.lean`,
`C = E[γ_h^τ]` over the law of the paths), with `γ_h = χ_h(1)`.  It stays here because it names
`paperC`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type}

/-- **The successor relation of the paper's form**: `s'` is a successor of `s` if `s` is not
terminal and some action of the robot's menu and some joint action of the humans' menus lead from
`s` to `s'` with a weight that is not 0.  In a formula:
`s → s'` iff `s ∉ 𝒮^⊤` and `∃ a_r ∈ 𝒜_r(s), a_H ∈ ∏_h 𝒜_h(s)` with `T(s' | s, a_r, a_H) ≠ 0`.
Why this form: it reads the data of the form only (menus and kernel), not the rank and no policy,
so the paper's acyclicity can be stated before a rank is given; it is the relation that the law
`RoundForm.WF.rank_lt` speaks of.

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `K`: the scalars
* `[Zero K]`: the weight 0, to say that a transition is charged
* `F`: the form
* `s`: the state before the transition
* `s'`: the state after it

The result is the proposition that `s'` is a successor of `s`. -/
def Next [Zero K] (F : RoundForm n St Ar Ah K) (s s' : St) : Prop :=
  F.terminal s = false ∧ ∃ ar ∈ F.robotMenu s, ∃ as, F.JointAction s as ∧
    (F.trans s ar as).Charges s'

/-- **The paper's form is acyclic**: no state reaches itself by one or more transitions.
Why this form: it is the paper's assumption ("the game form is finite and acyclic"), stated on the
transitive closure of the successor relation, with no rank.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions and the scalars
* `[Zero K]`: the weight 0, to say that a transition is charged
* `F`: the form

The result is the proposition that the successor relation `F.Next` has no cycle. -/
def Acyclic [Zero K] (F : RoundForm n St Ar Ah K) : Prop :=
  ∀ s, ¬ Relation.TransGen F.Next s s

/-- **The laws of the paper's stochastic game form, with acyclicity in place of the rank**: the
first three laws of `RoundForm.WF` and `Acyclic`.  The field `rank` of the form is not read.
Why this form: it is what the paper assumes of `(𝒮, 𝒮^⊤, 𝒜_r, (𝒜_h)_h, T)`; with a finite state
space it is equivalent to the existence of a rank with `RoundForm.WF`
(`WF.paperLaws`, `PaperLaws.exists_rank`).

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions and the scalars
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `F`: the form

The result is a proposition, the conjunction of the fields. -/
structure PaperLaws [Semiring K] [PartialOrder K] (F : RoundForm n St Ar Ah K) : Prop where
  /-- the robot's menu at a state that is not terminal is non-empty and has no repetitions -/
  robotMenu_ok : ∀ s, F.terminal s = false → F.robotMenu s ≠ [] ∧ (F.robotMenu s).Nodup
  /-- so is every human's -/
  humanMenu_ok : ∀ s, F.terminal s = false →
    ∀ h, F.humanMenu h s ≠ [] ∧ (F.humanMenu h s).Nodup
  /-- the transition kernel is a probability at the actions of the menus -/
  trans_prob : ∀ s, F.terminal s = false → ∀ ar ∈ F.robotMenu s, ∀ as, F.JointAction s as →
    (F.trans s ar as).IsProb
  /-- the form is acyclic -/
  acyclic : F.Acyclic

/-- **A form with the laws of the Round domain has the paper's laws**: its rank shows that it is
acyclic.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions and the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `F`: the form (implicit)
* `hF`: the laws of the Round domain

The result is `F.PaperLaws`. -/
theorem WF.paperLaws [Semiring K] [PartialOrder K] {F : RoundForm n St Ar Ah K} (hF : F.WF) :
    F.PaperLaws where
  robotMenu_ok := hF.robotMenu_ok
  humanMenu_ok := hF.humanMenu_ok
  trans_prob := hF.trans_prob
  acyclic := transGen_irrefl_of_rank F.rank fun s s' hss => by
    obtain ⟨hs, ar, har, as, has, hch⟩ := hss
    exact hF.rank_lt s hs ar har as has s' hch

/-- **The rank is derived from the paper's acyclicity** (plan task 3.1, point (a)): on a finite
state space, a form with the paper's laws has, with a suitable rank in place of its own, the laws
of the Round domain.  The rank found is the number of the states reachable from a state.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions and the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `[Finite St]`: the state space is finite
* `F`: the form (implicit)
* `hF`: the paper's laws

The result: there is a rank `rank` with `{ F with rank := rank }.WF`. -/
theorem PaperLaws.exists_rank [Semiring K] [PartialOrder K] [Finite St]
    {F : RoundForm n St Ar Ah K} (hF : F.PaperLaws) :
    ∃ rank : St → ℕ, ({ F with rank := rank } : RoundForm n St Ar Ah K).WF := by
  obtain ⟨rank, hrank⟩ := exists_rank_of_transGen_irrefl F.Next hF.acyclic
  exact ⟨rank, ⟨hF.robotMenu_ok, hF.humanMenu_ok, hF.trans_prob,
    fun s hs ar har as has s' hch => hrank s s' ⟨hs, ar, har, as, has, hch⟩⟩⟩

end RoundForm

/-- **The paper's capability of the general layer, restricted to the Round domain, is the paper's
formula** `paperC`, with `γ_h = χ_h(1)`, the factor of the duration 1 of the humans' pair: both
obey equation (1), which has one solution (`RoundModel.eq_of_gacStep`).  In a formula:
`(paperGAC (RuleFamily.paper dr dh)).onRound = paperC (χ_h(1))` at every admissible pair of a model
and a robot policy, every listed goal and every state.

* `dr`: the robot's pair of rate and factor function (not read at level C)
* `dh`: the pair of all humans
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions and the goal labels (implicit)
* `M`: the model of the Round domain over ℝ (implicit)
* `π`: the robot's policy (implicit)
* `hM`: the pair is admissible in the Round domain (the laws of `M`, and `π` a policy)
* `h`: the human (implicit)
* `g`: the goal label (implicit)
* `hg`: `g` is a listed goal of `h`
* `s`: the state

The result is the equation of the two values at `s`. -/
theorem paperGAC_onRound_eq_paperC (dr dh : Discount ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M π)
    {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) (s : St) :
    (paperGAC (RuleFamily.paper dr dh)).onRound.val M π h g s
      = (paperC (dh.factor 1)).val M π h g s := by
  refine RoundModel.eq_of_gacStep hM.1 hM.2 (hM.1.cond_joint h g hg) (M.target g) (dh.factor 1)
    (c := fun s => (paperGAC (RuleFamily.paper dr dh)).onRound.val M π h g s)
    (c' := fun s => (paperC (dh.factor 1)).val M π h g s)
    (fun s => paperGAC_onRound_step dr dh M hM.1 hM.2 hg s) (fun s => ?_) s
  by_cases ht : M.target g s = true
  · simp only [ht, ↓reduceIte]
    exact paperC_target hM hg ht
  · simp only [Bool.not_eq_true] at ht
    by_cases hs : M.terminal s = true
    · simp only [ht, hs, Bool.false_eq_true, ↓reduceIte]
      exact paperC_terminal hs ht
    · simp only [Bool.not_eq_true] at hs
      simp only [ht, hs, Bool.false_eq_true, ↓reduceIte]
      exact paperC_step hM hg hs ht

end SafeAgents
