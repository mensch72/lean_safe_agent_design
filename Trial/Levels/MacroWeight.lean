import Trial.Levels.Hierarchy

/-!
# Trial: the weighted macro form, without proof (plan task 2.9)

The one statement of task 2.9 left without proof (`notes/two-level-models.md`, Sections 2.4 and
9), kept apart from `Trial/Levels/Hierarchy.lean` so that `Hierarchy.lean` and `Entity.lean` have
no `sorry` and enter the audit (`Audit/Sketch.lean`).  Nothing imports this file.

* **Without proof** (`sorry`): `macroForm_weight`.
-/

namespace SafeAgents

section MacroWeight

variable {S : GameSig} {K D : Type}
variable {X Xc C Bc O : Type} [Semiring K] [Inv K] [DecidableEq K] [DecidableEq C] [DecidableEq Xc]
  [DecidableEq Bc] [DecidableEq O] [NoWait D] [WaitSummary K D]

/-- **the weighted macro form**: for a weight of laws that is multiplicative under concatenation,
linear under mixtures and one at no wait, and non-negative fine weights, the weighted closed
kernel of the macro form is the mixture of the lumped exit kernels of the weighted fine kernel -/
theorem macroForm_weight [LinearOrder K] [IsStrictOrderedRing K] (G : EventGameForm S X K D)
    (M : MacroSpec S X K Xc C Bc O) (δ : D → K)
    (hcat : ∀ a b, δ (WaitSummary.cat (K := K) a b) = δ a * δ b)
    (hmix : ∀ d : FinDist K D, δ (WaitSummary.mix d) = d.expect δ)
    (hnone : δ NoWait.noWait = 1)
    (hnn : ∀ o x, (G.step (M.refine o) x).NonNeg) (hμ : ∀ xc, (M.μ xc).NonNeg)
    (σc : StatePolicy (macroSig S M.who Bc O M.opts) Xc K) (xc : Xc) :
    ((G.macroForm M).stepAt ((G.macroForm M).weight δ) σc xc).toFinsupp
      = if M.termC xc then 0 else
          Meas.bind (σc () xc).toFinsupp fun o => Meas.bind (M.μ xc).toFinsupp fun y =>
            Meas.map M.p (exitKernel G.rank (G.stepAt (G.weight δ) (M.refine o)).toKern
              M.cellOf M.term y) := by
  -- Not proved (rule 37; `notes/two-level-models.md`, Section 9): it needs the δ-weighted
  -- marginal of `elimDurL` as the first-arrival kernel of the weighted fine kernel, and
  -- W · δ (condHold d y) = Σ wᵢ δ dᵢ, whose case W = 0 uses the non-negative weights.
  sorry

end MacroWeight

end SafeAgents
