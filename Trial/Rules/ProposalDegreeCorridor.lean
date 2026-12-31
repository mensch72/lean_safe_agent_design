import SafeAgents.Rules.ProposalKnownDegree
import Trial.Rules.RemarksWays

/-!
# Responsibility for one harm can separate the contribution readings

The corridor in `Trial/Rules/RemarksWays.lean` has one robot action followed by one
unobserved human action.  Harm occurs exactly when the two sides choose the same side.
At the node immediately after either robot action, the risk reading and its matching
backward degree (variant 3) are 1, while the helped, worst-case and negligence readings
and their matching backward degrees (variants 1, 2 and 4) are 0.

The owner map below assigns every robot information set to `true` and every human
information set to `false`; the group is the robot alone, `{true}`.  The information
model is `Responsibility.ownerInfo`.
-/

namespace SafeAgents.Constrained

open Responsibility (Path OwnerMap InfoModel Rb_lbods Rb_quwods Rb_odquws Rb_odquwns ownerInfo)

namespace Proposal

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- A path immediately after any one robot action, with exactly that action in `moves`. -/
theorem exists_first_move {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}
    [DecidableEq St] [Fintype St] (N : ℕ) {s : St} (hs : D.model.terminal s = false)
    {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    ∃ p : Path (D.peopleTree could (N + 1) s), D.moves could p = [(s, a)] := by
  rw [peopleTree_go N hs]
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
  have hl : i < (D.model.robotMenu s).length - 1 + 1 := by
    have h := (List.getElem?_eq_some_iff.1 hi).1
    omega
  refine ⟨.cons (.dec (⟨i, hl⟩ : Fin ((D.model.robotMenu s).length - 1 + 1))) .here, ?_⟩
  show List.filterMap _ [_] = _
  refine List.filterMap_cons_some ?_
  show (D.model.robotMenu s)[i]?.map _ = _
  rw [hi]
  rfl

end Proposal

namespace Ways

deriving instance Fintype for Spot

/-- The robot owns the `inl` labels and the human owns the `inr` labels. -/
def robotOwner : OwnerMap (ways.peopleSig may) Bool
  | .inl _ => true
  | .inr _ => false

/-- The arbitrary policy used to state the readings; none of the four readings reads it. -/
noncomputable def corridorPolicy : Spot → FinDist ℝ Bool := fun _ => FinDist.pure true

/-- **The corridor separates risk from the other three responsibility degrees.**

For either robot action `a`, there is a path immediately after that action on which the
four contribution readings are respectively 0, 0, 1, 0 (helped, worst case, risk,
negligence), and the robot's matching backward degrees for `ways.harmEvent` are also
respectively 0, 0, 1, 0 (variants 1, 2, 3, 4).  Thus a positive `Proposal.harmRisk`
contribution does not imply a positive degree in the other variants, even for the same
model, harm event, action and path.
-/
theorem corridor_readings_separate (a : Bool) :
    ∃ p : Path (ways.peopleTree may 1 .corridor),
      ways.moves may p = [(.corridor, a)] ∧
      ways.harmHelped may corridorPolicy .corridor a = 0 ∧
      ways.harmWorst may corridorPolicy .corridor a = 0 ∧
      ways.harmRisk may corridorPolicy .corridor a = 1 ∧
      ways.harmNegligence may corridorPolicy .corridor a = 0 ∧
      Rb_lbods robotOwner {true} ways.harmEvent _ p = 0 ∧
      Rb_quwods ownerInfo robotOwner {true} ways.harmEvent _ p = 0 ∧
      Rb_odquws ownerInfo robotOwner {true} ways.harmEvent _ p = 1 ∧
      Rb_odquwns ownerInfo robotOwner {true} ways.harmEvent _ p = 0 := by
  have ha : a ∈ ways.model.robotMenu .corridor := by
    cases a <;> decide
  obtain ⟨p, hp⟩ := Proposal.exists_first_move (D := ways) (could := may) 0
    (s := .corridor) rfl ha
  have hG : ∀ s, robotOwner (.inl s) ∈ ({true} : Finset Bool) := by
    intro s
    simp [robotOwner]
  have hP : ∀ s, robotOwner (.inr s) ∉ ({true} : Finset Bool) := by
    intro s
    simp [robotOwner]
  have hIM : KeepsLabels (ownerInfo : InfoModel Bool (ways.peopleSig may) Spot ℝ) :=
    keepsLabels_ownerInfo
  have hc := (ways_charges corridorPolicy).2.1 a
  simp [charges] at hc
  refine ⟨p, hp, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ?_, ?_, ?_, ?_⟩
  · rw [Proposal.helped_degree_eq_sum ways_ok ways_may hG hP (le_refl 1) corridorPolicy p, hp]
    simpa using hc.1
  · rw [Proposal.worst_degree_eq_sum ways_ok ways_may hG hP hIM (le_refl 1) corridorPolicy p, hp]
    simpa using hc.2.1
  · rw [Proposal.risk_degree_eq_sum ways_ok ways_may hG hP hIM (le_refl 1) corridorPolicy p, hp]
    simpa using hc.2.2.1
  · rw [Proposal.negligence_degree_eq_sum ways_ok ways_may hG hP hIM (le_refl 1) corridorPolicy p, hp]
    simpa using hc.2.2.2

end Ways

end SafeAgents.Constrained
