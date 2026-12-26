import SafeAgents.Power.Axioms.I6nI2aThinModel
import SafeAgents.Power.Axioms.I6VerdictsClaim
import SafeAgents.Power.Axioms.SMFirstIPPowClaim
import Trial.Power.SemiMarkovReadings

/-!
# Trial: Two claims that a pair of axioms of individual power exclude each other are false

The two claims (`Trial/Power/SemiMarkovReadings.lean`, `Trial/Power/TickReadings.lean`) say
that (I2a) and (I6n) do not both hold for a pair of objects that meets (I1a) and (I4b), realises
the scalings of its realised profiles and realises the profiles `{1, y, y}` with `0 < y < 1`,
`{1, 1, 1}` and `{1, 1}`.

**What fails.**  The argument of (M7) behind the claims compares `I(1, 1, 1)` with `I(1, 1)`
through the profile `{1, 1, 0}` ((I2a), strictly increasing, then (I4b)), and takes the limit
of `I(1, t, t)` at `t = 0` through the profiles `{1, 0, 0}` and `{1, 0}` ((I2a), continuous,
then (I4b) twice and (I2a), strictly increasing).  None of the three profiles is among the
hypotheses of the claims: the profiles that the claims realise have no entry 0, and the
scalings of `ScaledRealisedSM` and `ScaledRealised` are by factors in `(0, 1)`, which keep an
entry positive.  So (I4b) and the strict part of (I2a) are never read where the argument needs
them.

**The model** (`SafeAgents/Power/Axioms/I6nI2aThinModel.lean`): the capability is the thin
filter `I6nI2a.thinGAC (levelCEndGAC 1)` of the capability of the level C, the power is the
largest capability `I6nI2a.maxIP`.  The realised profiles of the filter are thin, that is
`{a, b, …, b}` with `0 ≤ b ≤ a ≤ 1` and `a = b` for two entries, or empty; neither `{1, 1, 0}`
nor `{1, 0}` is thin.  On thin profiles a change of one entry is a change of the largest entry,
so the largest entry meets (I2a); it meets (I1a), (I4b) and (I6n) on all profiles.

**The repairs** are proved in the library: `findingI6nI2aSMZero` and `findingI6nI2aTickZero`
(`SafeAgents/Power/Axioms/I6nI2aZero.lean`) add the three profiles `{1, 1, 0}`, `{1, 0, 0}` and
`{1, 0}` to the hypotheses; `findingI6nI2aSMPow` and `findingI6nI2aTickPow`
(`SafeAgents/Power/Axioms/I6nI2aPow.lean`) ask the power form of the capability instead, under
which all profiles `{1, …, 1, y, …, y}` with `y ∈ [0, 1]` are realised.  The model here does
not meet the hypotheses of either: `{1, 1, 0}` is not realised by the filter, and the filter is
not of the power form.

**Status**: both disproofs are proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **`FindingI6nI2aSM` is false** (25 December 2026): the thin filter of `levelCEndGAC 1` and
its largest capability meet every hypothesis of the claim, (I2a) and (I6n) (`I6nI2a.thin_sm`).
The claim does not ask that the profiles `{1, 1, 0}`, `{1, 0, 0}` and `{1, 0}` of the argument
of (M7) are realised; the repairs `findingI6nI2aSMZero` and `findingI6nI2aSMPow` hold.

The result is `¬ FindingI6nI2aSM`; the theorem has no parameters. -/
theorem not_FindingI6nI2aSM : ¬ FindingI6nI2aSM := fun h =>
  have ⟨h1, h4, hs, hy, h111, h11, h2, h6⟩ := I6nI2a.thin_sm smGACPowForm_levelCEndGAC
  h _ _ h1 h4 hs hy h111 h11 ⟨h2, h6⟩

/-- **`FindingI6nI2aTick` is false** (25 December 2026): the thin filter of `levelCEndGAC 1`
and its largest capability meet every hypothesis of the claim, (I2a) and (I6n)
(`I6nI2a.thin_tick`).  The claim does not ask that the profiles `{1, 1, 0}`, `{1, 0, 0}` and
`{1, 0}` of the argument of (M7) are realised; the repairs `findingI6nI2aTickZero` and
`findingI6nI2aTickPow` hold.

The result is `¬ FindingI6nI2aTick`; the theorem has no parameters. -/
theorem not_FindingI6nI2aTick : ¬ FindingI6nI2aTick := fun h =>
  have ⟨h1, h4, hs, hy, h111, h11, h2, h6⟩ := I6nI2a.thin_tick tickGACPowForm_levelCEndGAC
  h _ _ h1 h4 hs hy h111 h11 ⟨h2, h6⟩

end SafeAgents
