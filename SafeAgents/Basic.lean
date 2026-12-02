/-
Placeholder module of Stage 0: it only checks that the toolchain and Mathlib are set up.
It is replaced by the core modules in Stage 1.
-/
import Mathlib.Algebra.Order.Field.Basic

namespace SafeAgents

/-- Smoke test over a generic ordered field (rule 1 of plan Section 8.1). -/
example {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : K) (hx : 0 < x) :
    0 < x / 2 := half_pos hx

end SafeAgents
