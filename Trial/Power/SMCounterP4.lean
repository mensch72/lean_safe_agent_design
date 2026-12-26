import SafeAgents.Power.Axioms.SMSuffP4Plain
import Trial.Power.SMCounter

/-!
# Trial: A claim on the form of weighted present power on models with durations is false

`not_smFirstTheoremPWeighted_of_P4a` (`Trial/Power/SMCounter.lean`) refutes the claim
`SMFirstTheoremPWeighted` of `Trial/Power/SMLevels.lean` once (P4a) as read (`AxiomP4aSM`) holds
for the power `smLdSumIP (levelCEndGAC 1) 1` and the aggregate
`smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1`. It holds on every model of the type
`SemiMarkovModel` with admissible situations, without the laws of the models
(`smWLogSumPP_axiomP4aSM`, `SafeAgents/Power/Axioms/SMSuffP4Plain.lean`), so the claim fails
under the named hypotheses Q1 for sequences and for lotteries and Q3 alone
(`not_smFirstTheoremPWeighted`).

The trial imports `SafeAgents.Power.Axioms.SMSuffP4Plain` and `Trial.Power.SMCounter`.
-/

namespace SafeAgents

/-- **`SMFirstTheoremPWeighted` is false** under the named hypotheses [proved]: the objects of
`not_smFirstTheoremPWeighted_of_P4a` meet (P4a) as read (`smWLogSumPP_axiomP4aSM`).

* `hQ1`: the named hypothesis Q1 for sequences (`QuasiArithRepSeq`)
* `hQL`: the named hypothesis Q1 for lotteries (`QuasiArithRepLottery`)
* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)

The result is `¬ SMFirstTheoremPWeighted`. -/
theorem not_smFirstTheoremPWeighted (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter) : ¬ SMFirstTheoremPWeighted :=
  not_smFirstTheoremPWeighted_of_P4a hQ1 hQL hAO (smWLogSumPP_axiomP4aSM one_pos)

end SafeAgents
