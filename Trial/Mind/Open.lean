import Trial.Mind.Code

/-!
# Trial: the statements of tasks 2.5 and 2.6 left without proof

The three statements that the trial of tasks 2.5 and 2.6 leaves to Stage 5 (`sorry`), and the
three theorems proved from them, moved here at the review (18 December 2026) so that
`Belief.lean`, `Code.lean` and `Embedded.lean` have no `sorry` and are in the audit.  Nothing
imports this file.  The specification is `notes/mind.md`; its Section 10 lists the statements.

* Task 5.2: `fwdMass_eq_recordJoint` and `labelJoint_eq_recordJoint` (`sorry`); proved from
  them: `bayesFilter_isPosterior`, `belief_eq_bayesFilter` and `credal_isPosterior`.
* Task 5.4: `gridPosterior_eq_filter` (`sorry`), checked on an instance by the kernel in
  `Code.lean` (`Mind.Ex.grid_eq_filter_here`).
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

namespace EventGameForm

section RecordJoint

variable (G : EventGameForm S X K D) (r : S.M)

/-- **statement (task 5.2; `sorry`): the forward measure times `r`'s own probabilities of its
recorded actions is the joint law of the record and the label**, when `σ` agrees with a profile
at `r`'s moves.  No hypothesis of recall. -/
theorem fwdMass_eq_recordJoint [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.LegalAtDraws G) {π : Profile S K}
    (hπ : ∀ e y, S.owner e = r → σ e y = G.lift π e y) (x₀ : X) (rec : Record S)
    (l : S.Label) :
    ownWeight π rec • G.fwdMass σ r x₀ rec l = G.recordJoint r σ x₀ rec l := by
  sorry -- task 5.2

/-- **the Bayes filter is the posterior given the record and the label** (from the statement
`fwdMass_eq_recordJoint`; `r`'s own probabilities cancel) -/
theorem bayesFilter_isPosterior [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.LegalAtDraws G) {π : Profile S K}
    (hπ : ∀ e y, S.owner e = r → σ e y = G.lift π e y) (x₀ : X) (rec : Record S)
    (l : S.Label) :
    IsPosterior (G.recordJoint r σ x₀ rec l) (G.bayesFilter σ r x₀ rec l) :=
  isPosterior_smul (G.recordJoint_nonneg r hG hσ x₀ rec l)
    (G.fwdMass_eq_recordJoint r hG hσ hπ x₀ rec l).symm

/-- **statement (task 5.2; `sorry`): under perfect recall the joint law at a label is that of the
record that reaches it** (the label fixes the record) -/
theorem labelJoint_eq_recordJoint [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.LegalAtDraws G) {x₀ : X}
    (hR : G.PerfectRecall x₀ r) {h : List (Move S X)} {m : Move S X}
    (hh : G.IsHistory x₀ (h ++ [m])) (hm : S.owner m.e = r) :
    G.labelJoint r (G.labelOf m) σ x₀ = G.recordJoint r σ x₀ (G.ownRecord r h) (G.labelOf m) := by
  sorry -- task 5.2

/-- **under perfect recall the belief at a label is the filter of the record that reaches it**,
so it depends on `r`'s information state alone and not on `r`'s own policy (decision 4,
amendment; question C19) -/
theorem belief_eq_bayesFilter [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.LegalAtDraws G) {π : Profile S K}
    (hπ : ∀ e y, S.owner e = r → σ e y = G.lift π e y) {x₀ : X} (hR : G.PerfectRecall x₀ r)
    {h : List (Move S X)} {m : Move S X} (hh : G.IsHistory x₀ (h ++ [m]))
    (hm : S.owner m.e = r) :
    IsPosterior (G.labelJoint r (G.labelOf m) σ x₀)
      (G.bayesFilter σ r x₀ (G.ownRecord r h) (G.labelOf m)) := by
  rw [G.labelJoint_eq_recordJoint r hG hσ hR hh hm]
  exact G.bayesFilter_isPosterior r hG hσ hπ x₀ _ _

end RecordJoint

section Hypotheses

variable (G : EventGameForm S X K D) {Θ : Type}

/-- every member of the credal filter is the posterior under its resolution -/
theorem credal_isPosterior [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (hG : G.WF) (σ : StatePolicy S X K) (r amb : S.M) (hamb : amb ≠ r) (acts : List S.A)
    (hleg : ∀ a ∈ acts, (resolve σ amb a).LegalAtDraws G) {π : Profile S K}
    (hπ : ∀ e y, S.owner e = r → σ e y = G.lift π e y) (x₀ : X) (rec : Record S)
    (l : S.Label) :
    ∀ a ∈ acts, IsPosterior (G.recordJoint r (resolve σ amb a) x₀ rec l)
      (G.bayesFilter (resolve σ amb a) r x₀ rec l) := by
  intro a ha
  refine G.bayesFilter_isPosterior r hG (hleg a ha) (π := π) (fun e y he => ?_) x₀ rec l
  have : S.owner e ≠ amb := fun h' => hamb (h'.symm.trans he)
  simp only [resolve, StatePolicy.update, this, ↓reduceIte]
  exact hπ e y he

end Hypotheses

end EventGameForm

namespace Mind

open EventGameForm

/-- **statement (task 5.4; `sorry`): the counts are a sufficient statistic of the exact filter**,
and the grid posterior of the counts is the filter's credence over the hypothesis, at every move
of `r` reached from the start -/
theorem gridPosterior_eq_filter [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hyps : List (K × K)) (N : ℕ) (hp : ∀ q ∈ hyps, 0 < q.1 ∧ q.1 < 1 ∧ 0 < q.2)
    (hsum : (hyps.map Prod.snd).sum = 1) {h : List (Move Coin.sig Coin.St)}
    {m : Move Coin.sig Coin.St} (hh : (coinModel hyps N).IsHistory none (h ++ [m]))
    (hm : Coin.sig.owner m.e = .r) (i : ℕ) (hi : i < hyps.length) :
    (coinModel hyps N).credence coinPol .r none Coin.hypOf
        ((coinModel hyps N).ownRecord .r h) ((coinModel hyps N).labelOf m) i
      = (gridPosterior hyps ((((coinModel hyps N).ownRecord .r h) ++
          [((coinModel hyps N).labelOf m, m.a)]).foldl (countUpd Coin.obs) (0, 0))).getD i 0 := by
  sorry -- task 5.4

end Mind

end SafeAgents
