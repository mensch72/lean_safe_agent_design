import Responsibility.Axioms.Axioms
import Responsibility.Examples.Fig1
import Responsibility.Examples.Fig1cd

/-!
# Example-based axioms

The axioms that prescribe values in the paradigmatic situations of Fig. 1.  They are stated
for the concrete trees of `Examples/Fig1.lean` and `Examples/Fig1cd.lean`; by (Anon),
(Relabel) and (OCon) this is equivalent to the paper's "with `T` and `ε` as depicted in
Fig. 1".
-/

namespace Responsibility

namespace RF

open Examples

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

/-- (Norm) responsibility degree normalisation, Fig. 1(c) with `p = 0`, `q = 1` -/
def Norm : Prop :=
  R.Rf MinProb.Sg MinProb.ag (MinProb.TK 0 1) MinProb.ε MinProb.G (MinProb.v1K 0 1) = 1 ∧
    R.Rb MinProb.Sg MinProb.ag (MinProb.TK 0 1) MinProb.ε MinProb.G (MinProb.v5K 0 1) = 1 ∧
    R.Rb MinProb.Sg MinProb.ag (MinProb.TK 0 1) MinProb.ε MinProb.G (MinProb.v2K 0 1) = 0

/-- (NWT) no wishful thinking: full forward responsibility when the gun is loaded -/
def NWT : Prop := R.Rf Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v2K = 1

/-- (NUT) no unfounded trust: full forward responsibility when the gun is not loaded -/
def NUT : Prop := R.Rf Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v1K = 1

/-- (NFT) no fearful thinking: full forward responsibility when the other did not throw -/
def NFT : Prop := R.Rf Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gi Throw.v1K = 1

/-- (NUD) no unfounded distrust: full forward responsibility when the other threw -/
def NUD : Prop := R.Rf Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gi Throw.v2K = 1

/-- (UFR) undivided factual responsibility: shooting with a loaded gun -/
def UFR : Prop := R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v6K = 1

/-- (MFR) multicausal factual responsibility: throwing when the other threw as well -/
def MFR : Prop := R.Rb Throw.Sg Throw.ag Throw.TK Throw.ε Throw.Gi Throw.v6K = 1

/-- (CFR) counterfactual responsibility: shooting with a gun that was not loaded -/
def CFR : Prop := R.Rb Shoot.Sg Shoot.ag Shoot.TK Shoot.ε Shoot.G Shoot.v4K = 1

/-- (OPR) ordered probability responsiveness: in Fig. 1(c) with `p < q`, increasing `q` or
decreasing `p` strictly increases forward responsibility at the root and backward
responsibility at outcome 5 -/
def OPR : Prop :=
  ∀ p q p' q' : K, 0 ≤ p → p < q → q ≤ 1 →
    ((q < q' ∧ q' ≤ 1 ∧ p' = p) ∨ (0 ≤ p' ∧ p' < p ∧ q' = q)) →
    R.Rf MinProb.Sg MinProb.ag (MinProb.TK p q) MinProb.ε MinProb.G (MinProb.v1K p q) <
        R.Rf MinProb.Sg MinProb.ag (MinProb.TK p' q') MinProb.ε MinProb.G (MinProb.v1K p' q') ∧
      R.Rb MinProb.Sg MinProb.ag (MinProb.TK p q) MinProb.ε MinProb.G (MinProb.v5K p q) <
        R.Rb MinProb.Sg MinProb.ag (MinProb.TK p' q') MinProb.ε MinProb.G (MinProb.v5K p' q')

/-- (MAR) multiple aberration responsiveness: in Fig. 1(d) with `p > 0`, missing the second
chance strictly increases backward responsibility -/
def MAR : Prop :=
  ∀ p : K, 0 < p → p ≤ 1 →
    R.Rb Multiple.Sg Multiple.ag (Multiple.TK p) Multiple.ε Multiple.G (Multiple.v6K p) <
      R.Rb Multiple.Sg Multiple.ag (Multiple.TK p) Multiple.ε Multiple.G (Multiple.v5K p)

end RF

end Responsibility
