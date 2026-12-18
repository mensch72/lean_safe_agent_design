import Trial.Power.SMLevels
import SafeAgents.Power.Axioms.SMFirstIP
import SafeAgents.Power.Axioms.SMFirstPOneClaim
import SafeAgents.Power.Axioms.SMFirstPMeanClaim
import SafeAgents.Power.Axioms.SMFirstPSumClaim
import SafeAgents.Power.Axioms.SMFirstPWScaleClaim

/-!
# Trial: the first theorems of the level P on the SemiMarkov domain with (C01) (wave 11)

Step Y7 of `notes/phase-a-g-semimarkov.md`, Section 6: the variants with (C01) (`AxiomC01SM`, the
capability in `[0, 1]` on the whole domain) of `SMFirstTheoremPOne`, `SMFirstTheoremPSum`,
`SMFirstTheoremPMean`, `SMFirstTheoremPMeanNonneg` and `SMFirstTheoremPWeightedScale`
(`Trial/Power/SMLevels.lean`), beside them (ruling 112).  Each follows from its claim
(`smFirstTheoremPOneC01_of` and the like) [proved].

`SMFirstTheoremPOneC01` is proved, with `SMFirstTheoremPOne` (`smFirstTheoremPOneC01`,
`SafeAgents/Power/Axioms/SMFirstPOneClaim.lean`; (C01) is not used).  `SMFirstTheoremPMeanC01`
and `SMFirstTheoremPMeanNonnegC01` are proved, with `SMFirstTheoremPMean` and
`SMFirstTheoremPMeanNonneg` (`SafeAgents/Power/Axioms/SMFirstPMeanClaim.lean`, wave 11; (C01) is
not used).  `SMFirstTheoremPSumC01` and `SMFirstTheoremPWeightedScaleC01` are proved, with
`SMFirstTheoremPSum` and `SMFirstTheoremPWeightedScale`
(`SafeAgents/Power/Axioms/SMFirstPSumClaim.lean` and `SMFirstPWScaleClaim.lean`, wave 11; (C01)
is not used).  The leak `SMLeak.leakC`, which refutes the first theorems of the level I, does not
reach these conclusions: they relate the aggregate to the realised individual powers, not to the
capabilities.
-/

namespace SafeAgents

/-- `SMFirstTheoremPOneC01` follows from `SMFirstTheoremPOne` [proved]: it adds a hypothesis.

* `h`: `SMFirstTheoremPOne`

The result is `SMFirstTheoremPOneC01`. -/
theorem smFirstTheoremPOneC01_of (h : SMFirstTheoremPOne) : SMFirstTheoremPOneC01 :=
  fun q1 ql ao C I P c1 c2 c3 c4 c5 _ i1 i2 i3 i4 i7 p1 p2 p8 =>
    h q1 ql ao C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8

/-- `SMFirstTheoremPSumC01` follows from `SMFirstTheoremPSum` [proved]: it adds a hypothesis.

* `h`: `SMFirstTheoremPSum`

The result is `SMFirstTheoremPSumC01`. -/
theorem smFirstTheoremPSumC01_of (h : SMFirstTheoremPSum) : SMFirstTheoremPSumC01 :=
  fun q1 ql ao C I P c1 c2 c3 c4 c5 _ i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 =>
    h q1 ql ao C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5

/-- `SMFirstTheoremPMeanC01` follows from `SMFirstTheoremPMean` [proved]: it adds a hypothesis.

* `h`: `SMFirstTheoremPMean`

The result is `SMFirstTheoremPMeanC01`. -/
theorem smFirstTheoremPMeanC01_of (h : SMFirstTheoremPMean) : SMFirstTheoremPMeanC01 :=
  fun q1 ql ao C I P c1 c2 c3 c4 c5 _ i1 i2 i3 i4 i7 p1 p2 p8 p1b p3 p5 p67 =>
    h q1 ql ao C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p1b p3 p5 p67

/-- `SMFirstTheoremPMeanNonnegC01` follows from `SMFirstTheoremPMeanNonneg` [proved]: it adds a
hypothesis.

* `h`: `SMFirstTheoremPMeanNonneg`

The result is `SMFirstTheoremPMeanNonnegC01`. -/
theorem smFirstTheoremPMeanNonnegC01_of (h : SMFirstTheoremPMeanNonneg) :
    SMFirstTheoremPMeanNonnegC01 :=
  fun q1 ql ao C I P c1 c2 c3 c4 c5 _ i1 i2 i3 i4 i7 p1 p2 p8 p1b p3 p5 p67 =>
    h q1 ql ao C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p1b p3 p5 p67

/-- `SMFirstTheoremPWeightedScaleC01` follows from `SMFirstTheoremPWeightedScale` [proved]: it
adds a hypothesis.

* `h`: `SMFirstTheoremPWeightedScale`

The result is `SMFirstTheoremPWeightedScaleC01`. -/
theorem smFirstTheoremPWeightedScaleC01_of (h : SMFirstTheoremPWeightedScale) :
    SMFirstTheoremPWeightedScaleC01 :=
  fun q1 ql ao C I P c1 c2 c3 c4 c5 _ i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 w1 ws wc wsc =>
    h q1 ql ao C I P c1 c2 c3 c4 c5 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 w1 ws wc wsc

end SafeAgents
