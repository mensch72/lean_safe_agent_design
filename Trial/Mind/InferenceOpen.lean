import Trial.Mind.Open
import Trial.Mind.Inference

/-!
# Trial: the open statement of plan task 2.7 (active inference)

The statement marked S in `notes/active-inference.md`, Section 1.2: the sophisticated EFE of a
fixed policy of `r` is a linear value on the record augmentation for `r`.  It may stay `sorry`;
nothing imports this file.  Its instance at the start of the two-doors example is checked by
the kernel in `Inference.lean` (`Mind.TwoDoors.sophFixed_eq_linear_start`).

Route of a proof (not carried out): induction on the fuel `n`.  At `r`'s move the cost at the
filter is paid once (the filter is a probability, the landing law at a menu action too); the
linear value at a landing state is the expectation, under `nextOwn`, of the value of `r`'s next
move; grouping by the next label, the unnormalised update of the filter appears
(`beliefUpdate`), whose normalisation is the filter of the extended record (`bayesFilter_snoc`)
and whose mass is the predicted probability of that label (`beliefUpdate_mass`); labels of mass
0 contribute 0 because all weights are non-negative.  The route uses the filter theorem of task
5.2 (`Open.lean`) nowhere, which the specification expected; whether it closes is open.
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

namespace EventGameForm

/-- **statement (`sorry`): the sophisticated EFE of a fixed policy is a linear value on the
record augmentation** (plan Section 5.11, "fixed policy"; L12): for a fixed policy `pol` of `r`
that reads `r`'s record and label and charges menu actions only, the expectation under the
filter of the value of `r`'s move under the linear recursion on the record augmentation for `r`,
whose move contribution is the cost at the filter at `r`'s moves and 0 at the others
(`efeMoveCost`), equals the mean of `sophFixed` under `pol`, at every record of non-zero forward
mass whose fuel covers the rest of the play.  The cost is any function of the belief, the label
and the action; the specification's case is `efeCost`. -/
theorem sophFixed_eq_linear [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (hG : G.WF) (σ : StatePolicy S X K) (hσ : σ.LegalAtDraws G)
    (r : S.M) (x₀ : X) (cost : Meas K X → S.Label → S.A → V)
    (pol : Record S → S.Label → FinDist K S.A)
    (hpol : ∀ rec e b a, (pol rec (e, b)).Charges a → a ∈ S.menu e b)
    (n : ℕ) (rec : Record S) (hn : G.rank x₀ ≤ n + 1 + rec.length) (l : S.Label)
    (hm : Meas.mass (G.fwdMass σ r x₀ rec l) ≠ 0) :
    Meas.expect (G.bayesFilter σ r x₀ rec l)
        (G.augActValue σ r pol (G.efeMoveCost σ r x₀ cost) rec l)
      = (pol rec l).expect (G.sophFixed σ r x₀ cost pol n rec l) := by
  sorry

/-- the specification's case: the cost of the EFE (`efeCost`) with a logarithm `lg` -/
theorem sophFixed_eq_linear_efeCost [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [WaitWF D] (G : EventGameForm S X K D) (hG : G.WF) (σ : StatePolicy S X K)
    (hσ : σ.LegalAtDraws G) (r : S.M) (x₀ : X) (lg : K → K) (pref : Option S.Label → K)
    (pol : Record S → S.Label → FinDist K S.A)
    (hpol : ∀ rec e b a, (pol rec (e, b)).Charges a → a ∈ S.menu e b)
    (n : ℕ) (rec : Record S) (hn : G.rank x₀ ≤ n + 1 + rec.length) (l : S.Label)
    (hm : Meas.mass (G.fwdMass σ r x₀ rec l) ≠ 0) :
    Meas.expect (G.bayesFilter σ r x₀ rec l) (G.augActValue σ r pol
        (G.efeMoveCost σ r x₀ fun β l a => G.efeCost σ r lg pref β l.1 a) rec l)
      = (pol rec l).expect
        (G.sophFixed σ r x₀ (fun β l a => G.efeCost σ r lg pref β l.1 a) pol n rec l) :=
  G.sophFixed_eq_linear hG σ hσ r x₀ _ pol hpol n rec hn l hm

end EventGameForm

end SafeAgents
