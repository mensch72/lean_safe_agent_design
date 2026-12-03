import Responsibility.Axioms.Axioms
import Mathlib.Order.Partition.Finpartition

set_option linter.unusedSectionVars false

/-!
# Quantitative forms of (NRV): no partial responsibility voids

(NRV) (`RF.NRV`) asks, in a tree without uncertainty nodes whose event is not certain, that
every outcome in the event has *some* nonempty group with *positive* backward responsibility.
The forms below ask for a full unit of responsibility:

* (NRV1) `RF.NRV1`: the grand coalition gets at least `1`;
* (NRVΣ∃) `RF.NRVSumEx`: for *some* partition `P` of the agents, `Σ_{G ∈ P} R_b(q, G) ≥ 1`;
* (NRVΣ∀) `RF.NRVSumAll`: for *every* partition `P` of the agents, `Σ_{G ∈ P} R_b(q, G) ≥ 1`
  (in particular for the one-block partition, which is (NRV1), and for the partition into
  singletons, `Σ_i R_b(q, {i}) ≥ 1`).

"The agents" are those of the signature, `sigAgents S ag`, the image of `ag` on all labels
(a superset of the agents acting in the tree; the definitions do not depend on which superset
is chosen for functions whose values ignore agents without decision nodes).  Partitions are
Mathlib's `Finpartition`s (nonempty blocks).

A sufficient condition, (NRVpiv) `RF.NRVpiv`: some agent `i` is such that every group
containing `i` gets at least `1`.  With nonnegative values on trees without uncertainty
(`RF.RbNonnegNU`) it gives (NRVΣ∀).  For the variants of the odrsuw family `i` is the owner of
the *pivotal* node, the last node on the path from which a harmless outcome is still reachable.

Implications and instances: `Results/NRVSum.lean` (generic in `K`), `Results/NRVSumInst.lean`.
-/

namespace Responsibility

/-- the agents of a signature: the image of `ag` on all labels -/
def sigAgents {I : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) : Finset I :=
  (S.ys.map ag).toFinset

namespace RF

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

/-- (NRV1) the grand coalition carries at least one unit of backward responsibility at every
outcome in the event, in trees without uncertainty nodes whose event is not certain -/
def NRV1 : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε], T.noUncertainty = true → T.certain ε = false →
    ∀ q : Path T, q.inEvent ε → 1 ≤ R.Rb S ag T ε (sigAgents S ag) q

/-- (NRVΣ∃) some partition of the agents carries at least one unit of backward responsibility
in total -/
def NRVSumEx : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε], T.noUncertainty = true → T.certain ε = false →
    ∀ q : Path T, q.inEvent ε →
      ∃ P : Finpartition (sigAgents S ag), 1 ≤ ∑ G ∈ P.parts, R.Rb S ag T ε G q

/-- (NRVΣ∀) every partition of the agents carries at least one unit of backward
responsibility in total -/
def NRVSumAll : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε], T.noUncertainty = true → T.certain ε = false →
    ∀ q : Path T, q.inEvent ε →
      ∀ P : Finpartition (sigAgents S ag), 1 ≤ ∑ G ∈ P.parts, R.Rb S ag T ε G q

/-- (NRVpiv) a sufficient condition for (NRVΣ∀): some agent is such that every group
containing it carries at least one unit -/
def NRVpiv : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε], T.noUncertainty = true → T.certain ε = false →
    ∀ q : Path T, q.inEvent ε →
      ∃ i ∈ sigAgents S ag, ∀ G : Group I, i ∈ G → 1 ≤ R.Rb S ag T ε G q

/-- backward responsibility is nonnegative on well-formed trees without uncertainty nodes -/
def RbNonnegNU : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε], T.noUncertainty = true →
    ∀ (G : Group I) (q : Path T), 0 ≤ R.Rb S ag T ε G q

end RF

end Responsibility
