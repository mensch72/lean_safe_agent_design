import Trial.Mind.Assist
import Trial.Mind.Open

/-!
# Trial: the theorems of task 2.4 that rest on the filter theorem of task 5.2

The specification is `notes/assistance.md`, Section 1.2.  Both theorems are proved from the
statements `fwdMass_eq_recordJoint` and `labelJoint_eq_recordJoint` of `Trial/Mind/Open.lean`
(task 5.2), through `bayesFilter_isPosterior` and `belief_eq_bayesFilter`; this file adds no
`sorry` of its own.  Nothing imports it, so that `Assist.lean` stays in the audit.

* `utilBelief_isPosterior`: the belief about the utility is the conditional probability of the
  utility given the record and the label.
* `utilBelief_eq_atLabel`: under perfect recall, the belief at `r`'s label is the belief of the
  record that reaches it.
-/

namespace SafeAgents

variable {S : GameSig} {X K D Γ : Type}

namespace EventGameForm

variable (G : EventGameForm S X K D) (r : S.M)

/-- **the belief about the utility is the posterior given the record and the label** (product
form; from the statement of task 5.2) -/
theorem utilBelief_isPosterior [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.LegalAtDraws G) {π : Profile S K}
    (hπ : ∀ e y, S.owner e = r → σ e y = G.lift π e y) (x₀ : X) (actual : X → Γ)
    (rec : Record S) (l : S.Label) :
    IsPosterior (Meas.map actual (G.recordJoint r σ x₀ rec l))
      (G.utilBelief σ r x₀ actual rec l) :=
  IsPosterior.map actual (G.bayesFilter_isPosterior r hG hσ hπ x₀ rec l)

/-- **under perfect recall the belief at `r`'s label is that of the record that reaches it**, so
it is a function of `r`'s information state alone -/
theorem utilBelief_eq_atLabel [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.LegalAtDraws G) {π : Profile S K}
    (hπ : ∀ e y, S.owner e = r → σ e y = G.lift π e y) {x₀ : X} (hR : G.PerfectRecall x₀ r)
    (actual : X → Γ) {h : List (Move S X)} {m : Move S X} (hh : G.IsHistory x₀ (h ++ [m]))
    (hm : S.owner m.e = r) :
    IsPosterior (Meas.map actual (G.labelJoint r (G.labelOf m) σ x₀))
      (G.utilBelief σ r x₀ actual (G.ownRecord r h) (G.labelOf m)) :=
  IsPosterior.map actual (G.belief_eq_bayesFilter r hG hσ hπ hR hh hm)

end EventGameForm

end SafeAgents
