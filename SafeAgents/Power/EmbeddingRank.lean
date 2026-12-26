import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import SafeAgents.Power.Axioms.Realise
import SafeAgents.Power.EmbeddingGAC

/-!
# The embedding theorem: the rank is a witness only

Plan task 3.1 (Phase B), point (a): the EMPO paper asks its game form to be finite and acyclic; a
form of the Round domain (`RoundForm`) carries a rank that every transition lowers.  This file
has the parts of point (a) that name no new definition.

* `transGen_irrefl_of_rank`, `exists_rank_of_transGen_irrefl`: a relation that a rank into the
  natural numbers lowers has no cycle; on a finite type a relation without a cycle has such a
  rank, the number of the points reachable from a point.
* `RoundModel.eq_of_gacStep`: equation (1) of the paper has at most one solution on a model of the
  Round domain: two functions of the state that obey it are equal, by induction on the rank.
* `RoundModel.embedded_cap_rank`: the capability of the embedded model does not read the rank: a
  model and the same model with another rank, both with the laws of the Round domain, have the same
  capability at the starts of rounds.

The successor relation of a form and the paper's laws with acyclicity in place of the rank are
stated in `Trial/Power/Embedding.lean`, for review, with the derived rank.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **A relation that a rank lowers has no cycle**: no point reaches itself by one or more steps.

* `a`: a point
* `α`: the points (implicit)
* `r`: the relation, read as "one step from the first point to the second" (implicit)
* `rank`: the rank, a natural number for each point
* `h`: every step lowers the rank

The result: no point is related to itself by the transitive closure of `r`. -/
theorem transGen_irrefl_of_rank {α : Type} {r : α → α → Prop} (rank : α → ℕ)
    (h : ∀ a b, r a b → rank b < rank a) : ∀ a, ¬ Relation.TransGen r a a := by
  have key : ∀ a b, Relation.TransGen r a b → rank b < rank a := by
    intro a b hab
    induction hab with
    | single h1 => exact h _ _ h1
    | tail _ h2 ih => exact lt_trans (h _ _ h2) ih
  exact fun a ha => lt_irrefl _ (key a a ha)

/-- **On a finite type a relation without a cycle has a rank** that every step lowers: the number
of the points reachable from a point by one or more steps.

* `α`: the points (implicit)
* `[Finite α]`: there are finitely many points
* `r`: the relation, read as "one step from the first point to the second"
* `h`: no point reaches itself by one or more steps

The result: there is a rank into the natural numbers that every step of `r` lowers. -/
theorem exists_rank_of_transGen_irrefl {α : Type} [Finite α] (r : α → α → Prop)
    (h : ∀ a, ¬ Relation.TransGen r a a) : ∃ rank : α → ℕ, ∀ a b, r a b → rank b < rank a := by
  refine ⟨fun a => {t | Relation.TransGen r a t}.ncard, fun a b hab => ?_⟩
  refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
  rw [Set.ssubset_def]
  exact ⟨fun t ht => Relation.TransGen.head hab ht,
    fun hsub => h b (hsub (Relation.TransGen.single hab))⟩

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-- **Equation (1) of the EMPO paper has at most one solution**: on a model of the Round domain,
two functions of the state that are 1 on a set `t`, 0 at the terminal states outside it, and
elsewhere `γ` times their expectation at the next state, are equal.  By induction on the rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of the weights
* `M`: the model of the Round domain (implicit)
* `hM`: the laws of `M`
* `πr`: the robot's policy (implicit)
* `hr`: `πr` is a policy on the robot's menu
* `ν`: the joint law of the humans at each state (implicit)
* `hν`: `ν` is a joint law
* `t`: the set of states on which the functions are 1, as a test
* `γ`: the factor of one round
* `c`, `c'`: the two functions of the state (implicit)
* `hc`, `hc'`: each obeys the equation
* `s`: the state

The result is `c s = c' s`. -/
theorem eq_of_gacStep [Semiring K] [PartialOrder K] {M : RoundModel n St Ar Ah Γ K} (hM : M.WF)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) {ν : St → FinDist K (List Ah)}
    (hν : M.toRoundForm.IsJoint ν) (t : St → Bool) (γ : K) {c c' : St → K}
    (hc : ∀ s, c s = if t s then 1 else if M.terminal s then 0
      else γ * (M.stepLaw πr ν s).expect c)
    (hc' : ∀ s, c' s = if t s then 1 else if M.terminal s then 0
      else γ * (M.stepLaw πr ν s).expect c') (s : St) : c s = c' s := by
  have key : ∀ k s, M.rank s < k → c s = c' s := by
    intro k
    induction k with
    | zero => exact fun s hs => absurd hs (Nat.not_lt_zero _)
    | succ k ih =>
      intro s hsk
      rw [hc s, hc' s]
      by_cases ht : t s = true
      · rw [ite_eq_left ht, ite_eq_left ht]
      · rw [ite_eq_right ht, ite_eq_right ht]
        by_cases hs : M.terminal s = true
        · rw [ite_eq_left hs, ite_eq_left hs]
        · rw [ite_eq_right hs, ite_eq_right hs]
          have hE : (M.stepLaw πr ν s).expect c = (M.stepLaw πr ν s).expect c' :=
            FinDist.expect_congr (M.stepLaw πr ν s) c c' fun p hp hw => ih p.1 (by
              have hlt := stepLaw_rank_lt hM hr hν (by simpa using hs) ⟨p.2, hp, hw⟩
              omega)
          rw [hE]
  exact key _ s (Nat.lt_succ_self _)

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The capability of the embedded model does not read the rank.**  A model of the Round domain
and the same model with another rank, both with the laws of the domain, have the same capability
at the starts of rounds: the rank only witnesses that the form is acyclic (plan task 3.1, point
(a)).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the paper's states, the robot's and the
  humans' actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: the test of the mass 0 in the conditional laws of the record
* `M`: the model of the Round domain
* `hM`: the laws of `M`
* `ρ`: another rank
* `hρ`: the laws of `M` with the rank `ρ`
* `δ`: the weight of a law of waiting time
* `hδ`: no wait weighs 1
* `πr`: the robot's policy
* `hr`: `πr` is a policy on the robot's menu
* `πh`: the humans' part of the profile (not read)
* `h`: the human
* `g`: the goal label
* `hg`: `g` is a listed goal of `h`
* `s`: the paper's state at which the round starts

The result is the equation of the two capabilities (`HumanModel.cap`, continuation 0) at
`round s`. -/
theorem embedded_cap_rank [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : RoundModel n St Ar Ah Γ K) (hM : M.WF) (ρ : St → ℕ)
    (hρ : ({ M with rank := ρ } : RoundModel n St Ar Ah Γ K).WF) (δ : WaitLaw K → K)
    (hδ : δ WaitLaw.none = 1) {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr)
    (πh : Fin n → St → FinDist K Ah) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) (s : St) :
    ({ M with rank := ρ } : RoundModel n St Ar Ah Γ K).toHumanModel.cap
        ({ M with rank := ρ } : RoundModel n St Ar Ah Γ K).toWorld.toEventGameForm
        (({ M with rank := ρ } : RoundModel n St Ar Ah Γ K).toWorld.weight δ)
        (({ M with rank := ρ } : RoundModel n St Ar Ah Γ K).toRoundForm.toProfile πr πh)
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round s)
      = M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
        (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
        (RoundState.round s) :=
  eq_of_gacStep hM hr (hM.cond_joint h g hg) (M.target g) (δ (WaitLaw.fixed 1))
    (c := fun s => ({ M with rank := ρ } : RoundModel n St Ar Ah Γ K).toHumanModel.cap
        ({ M with rank := ρ } : RoundModel n St Ar Ah Γ K).toWorld.toEventGameForm
        (({ M with rank := ρ } : RoundModel n St Ar Ah Γ K).toWorld.weight δ)
        (({ M with rank := ρ } : RoundModel n St Ar Ah Γ K).toRoundForm.toProfile πr πh)
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round s))
    (c' := fun s => M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
        (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
        (RoundState.round s))
    (fun s => embedded_cap_step _ hρ δ hδ hr πh hg s)
    (fun s => embedded_cap_step M hM δ hδ hr πh hg s) s

end RoundModel

end SafeAgents
