import Responsibility.Values

set_option linter.unusedSectionVars false

/-!
# The candidate responsibility functions `R⁰` … `R⁴`

Backward responsibility at an outcome position `p` is a sum, over the group's decision
nodes on the path to `p`, of a per-decision quantity `Δ` (increase in guaranteed likelihood,
increase in minimax likelihood, risk taken, negligence).  Forward responsibility at a
decision position is the maximum of `Δ` over the available actions (variant 3 uses the
group's influence instead).

`Rb_clbodm` is the benchmark "strict causation" function: `1` iff on the way to `p` the event
became certain directly after one of the group's decisions, at which it was not yet certain.
-/

namespace Responsibility

variable {I : Type} {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O K)

/-- sum of `Δ` over the group's decision nodes on the path to `p` -/
def pathSum (Δ : (q : Path T) → Step q.subtree → K) (p : Path T) : K :=
  (p.prefixes.map fun x => if x.1.subtree.isGdec ag G then Δ x.1 x.2 else 0).sum

/-- maximum of `Δ` over the steps available at `p` (`0` at outcome nodes) -/
def stepMax (Δ : (q : Path T) → Step q.subtree → K) (p : Path T) : K :=
  lmax (Δ p) (Step.all p.subtree)

/-! ### Backward responsibility -/

/-- variant 0: strict causation -/
def Rb_clbodm (p : Path T) : K :=
  if p.prefixes.any (fun x =>
      x.1.subtree.isGdec ag G && x.2.target.certain ε && !x.1.subtree.certain ε)
  then 1 else 0

/-- variant 1: aggregate caused increase in guaranteed likelihood -/
def Rb_lbods (p : Path T) : K := pathSum ag G T (dgamma ag G ε T) p
/-- variant 2: aggregate caused increase in minimax likelihood -/
def Rb_quwods (p : Path T) : K := pathSum ag G T (dmu IM ag G ε T) p
/-- variant 3: aggregate risk taken -/
def Rb_odquws (p : Path T) : K := pathSum ag G T (rho IM ag G ε T) p
/-- variant 4: aggregate negligence -/
def Rb_odquwns (p : Path T) : K := pathSum ag G T (drho IM ag G ε T) p

/-! ### Forward responsibility -/

/-- variant 1: maximal possible caused increase in guaranteed likelihood -/
def Rf_lbods (p : Path T) : K := stepMax T (dgamma ag G ε T) p
/-- variant 2: maximal possible caused increase in minimax likelihood -/
def Rf_quwods (p : Path T) : K := stepMax T (dmu IM ag G ε T) p
/-- variant 3: maximal influence -/
def Rf_odquws (p : Path T) : K := influence IM ag G ε T p
/-- variant 4: maximal possible negligence -/
def Rf_odquwns (p : Path T) : K := stepMax T (drho IM ag G ε T) p

end Responsibility

namespace Responsibility

/-! ### Responsibility functions as objects

An abstract responsibility function assigns to every signature, agent assignment, tree,
event, group and position a number in `K`; the axioms (`Axioms/`) are predicates on such
objects.  We package a backward and a forward function together. -/

/-- A pair of a backward and a forward responsibility function, defined for all agent types,
outcome types, signatures and trees, with values (and tree probabilities) in the scalar type
`K` (by default `ℚ`, so that `RF` alone is the rational, executable setting). -/
structure RF (K : Type) where
  /-- backward responsibility, evaluated at any position (meaningful at outcome nodes) -/
  Rb : ∀ {I O : Type} [DecidableEq I] (S : Sig), OwnerMap S I → (T : GTree S O K) →
    (ε : Event O) → [DecidablePred ε] → Group I → Path T → K
  /-- forward responsibility, evaluated at any position (meaningful at decision nodes) -/
  Rf : ∀ {I O : Type} [DecidableEq I] (S : Sig), OwnerMap S I → (T : GTree S O K) →
    (ε : Event O) → [DecidablePred ε] → Group I → Path T → K

/-- an information model available for every agent type, signature and outcome type -/
abbrev InfoModels (K : Type) :=
  ∀ {I : Type} [DecidableEq I] (S : Sig) (O : Type), InfoModel I S O K

/-- the paper's information model, for all types (`ownerInfos` is the rational one,
`ownerInfos ℝ` the real one) -/
def ownerInfos (K : Type) : InfoModels K := fun _ _ => ownerInfo
/-- the group-recall information model, for all types -/
def groupRecalls (K : Type) : InfoModels K := fun _ _ => groupRecall

/-- the benchmark variant (`Rb_clbodm`; forward responsibility is not defined, we use `0`) -/
def clbodm (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K where
  Rb _ ag T ε _ G p := Rb_clbodm ag G ε T p
  Rf _ _ _ _ _ _ _ := 0

/-- variant 1 -/
def lbods (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K where
  Rb _ ag T ε _ G p := Rb_lbods ag G ε T p
  Rf _ ag T ε _ G p := Rf_lbods ag G ε T p

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- variant 2 (with the corrected `Δμ`), relative to an information model -/
def quwods (IM : InfoModels K) : RF K where
  Rb S ag T ε _ G p := Rb_quwods (IM S _) ag G ε T p
  Rf S ag T ε _ G p := Rf_quwods (IM S _) ag G ε T p

/-- variant 3, relative to an information model -/
def odquws (IM : InfoModels K) : RF K where
  Rb S ag T ε _ G p := Rb_odquws (IM S _) ag G ε T p
  Rf S ag T ε _ G p := Rf_odquws (IM S _) ag G ε T p

/-- variant 4, relative to an information model -/
def odquwns (IM : InfoModels K) : RF K where
  Rb S ag T ε _ G p := Rb_odquwns (IM S _) ag G ε T p
  Rf S ag T ε _ G p := Rf_odquwns (IM S _) ag G ε T p

end Responsibility
