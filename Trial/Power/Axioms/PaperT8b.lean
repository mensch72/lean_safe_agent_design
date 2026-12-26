import SafeAgents.Power.Axioms.T8b
import Trial.Power.Axioms.Findings

/-!
# Trial: At the end of two games of equal length the EMPO paper's long-term power adds

Ruling 110 and step W18 of `notes/phase-a-ptl-findings.md` (Sections 4.3 and 7): the verdict on
the readings (T8b-h) and (L5b-h) (`AxiomT8bh`, `AxiomL5bh`) for the EMPO paper's
trajectory-specific and long-term power `paperTP` and `paperLP`.  They meet (T8b) and (L5b)
(`PaperTLTerminal`), which imply the readings (`axiomT8bh_of_axiomT8b`,
`axiomL5bh_of_axiomL5b`).  The verdicts on the forms of Propositions 5 and 6 are in
`SafeAgents/Power/Axioms/T8b.lean`; they do not apply to the paper's objects through (P8a),
which the paper's `paperPP` fails (`PaperPFails`).
-/

namespace SafeAgents

/-- **The EMPO paper's trajectory-specific and long-term power satisfy (T8b-h) and (L5b-h)**
[proved: from (T8b) and (L5b), `PaperTLTerminal`; ruling 110,
`notes/phase-a-ptl-findings.md`, Section 4.3].

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power
* `γr`: the robot's discount factor
* `η`: the weight of present power
* `ρ`: the weight of trajectory power; the unnamed hypothesis after it is
  `PaperRange γh ζ ξ γr η ρ`, that the six lie in the paper's ranges

The result is, for all parameters in the paper's ranges (`PaperRange`), that `paperTP` meets
(T8b-h) and `paperLP` meets (L5b-h) on the Round domain over ℝ. -/
theorem PaperT8bh :
    ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
      AxiomT8bh (paperTP γh ζ ξ γr η) (roundDomain ℝ) ∧
      AxiomL5bh (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ) :=
  fun γh ζ ξ γr η ρ hR =>
    ⟨axiomT8bh_of_axiomT8b (PaperTLTerminal γh ζ ξ γr η ρ hR).1,
      axiomL5bh_of_axiomL5b (PaperTLTerminal γh ζ ξ γr η ρ hR).2⟩

end SafeAgents
