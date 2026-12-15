import SafeAgents.Power.Axioms.C
import SafeAgents.Power.Axioms.Duration
import SafeAgents.Power.Axioms.I
import SafeAgents.Power.Axioms.P
import Trial.Power.Operations

/-!
# Trial: the levels T and L weighted by duration

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Power/Axioms/Duration.lean`. What stays here: the theorems whose
proofs are left as `sorry`.

On the Tick domain T weights the values of P by time: a state that lasts no time contributes
nothing (ruling 56 (4)); in the instant reading (ruling 62 (a)) T reads P at every instant, so a
pair `(x, d)` of a value and a duration means "P has the value `x` for the time `d`".  The
readings here are stated on a realised relation `R : List (K × K) → K → Prop` between sequences
of pairs (value of P, duration) and values of T, so that they apply on every domain; durations
are elements of the field.

* **Instances.**  On the Round domain every duration is 1 (`TPAtUnit`), and the reading (T1) on
  pairs is (T1a) (`Duration.axiomT1_unit_iff`).  On the Tick domain, with durations 0 or 1, the
  readings of `Trial/Power/TickReadings.lean` on tick sequences are the instances.
* **Readings** (namespace `Duration`, each a predicate of its own): (T0) an entry of duration 0
  can be removed; (T1) one function of the pairs; `AxiomTSplit` splitting an entry
  `(x, d₁ + d₂)` into `(x, d₁)`, `(x, d₂)`; (T2) to (T7) in the forms of `T.lean`, with
  durations: a common entry "at the same place" is one at the same time (prefixes of equal total
  duration), impatience compares two entries of equal positive duration, the shift of (T7)
  leaves the durations.
* **Level L.**  The readings of `L.lean` read the law of the values of T and apply unchanged to
  a T weighted by duration.  Read on the law of the sequences of pairs, L is unchanged when every
  trajectory drops its instants (`Duration.AxiomL0`) or is refined by splits
  (`Duration.AxiomLSplit`).
* **Stated** (by hand, without proof): `Duration.FindingTicks`, with durations that are natural
  numbers (T0), the split and (T1) make T a function of the tick sequence, where the domain
  realises the steps.
-/

namespace SafeAgents

namespace Duration

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### The Round domain, and tick sequences -/

/-- **with durations in ℕ, T is a function of the tick sequence**: under (T0), the split and
(T1), on a domain that realises the steps, two realised sequences of pairs with the same tick
sequence have the same value.

Status [by hand]: split every entry `(x, k)` into `k` entries `(x, 1)` and remove the entries
`(x, 0)`; every step keeps the value, and both sequences end at the sequence of their ticks, each
with duration 1. -/
theorem FindingTicks (R : List (K × K) → K → Prop) (hc : ClosedUnderSteps R) (h0 : AxiomT0 R)
    (hs : AxiomTSplit R) (h1 : AxiomT1 R) (ps qs : List (K × ℕ)) (v v' : K)
    (ht : ticksOf ps = ticksOf qs) (hv : R (castDur ps) v) (hv' : R (castDur qs) v') :
    v = v' := by
  sorry

end Duration

end SafeAgents
