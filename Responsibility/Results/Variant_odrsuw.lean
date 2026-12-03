import Responsibility.Results.Family

set_option linter.unusedSectionVars false

/-!
# Variant 6: scenario-first aggregate risk over the reachable part of the class

Variant 5 fails the decision part of (IAT) because, after an ambiguity node has been pulled
before a decision node of the group, the copies of that node form an information set and
the class maximum of the per-scenario risk counts the risk of a copy that the scenario
itself excludes (the copy lies below another possibility of the pulled node).  Variant 6
restricts the class maximum to the class members that are *reachable* under the scenario:
the others' decisions on the path to the member follow `τ`, the ambiguity nodes are resolved
as in `r`, and the chance steps have positive probability.  (The maximum over an empty list
is `0`, so a step at a node that the scenario excludes contributes nothing.)  Everything else
is as for variant 5.  The prototype's battery finds no failing instance of (IND), (IAT),
(IOAci), (FIU), (BIL), (CAM), (PAM), (AMF), (MBF), (NRV) on 600 random trees, and the ten
example axioms hold; (GSM) and (NUR) fail as for variants 3 and 5.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- is `q` reachable under the scenario `(τ, r)` for some strategy of the group? -/
def Path.reachable {I : Type} {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    (τ : Profile S) : {t : GTree S O K} → Res t → Path t → Bool
  | _, _, .here => true
  | .decision y _, r, .cons (.dec a) q =>
      (decide (ag y ∈ G) || decide (τ y = a)) && Path.reachable ag G τ (r a) q
  | .ambiguity _ _, (i, r), .cons (.amb j) q => decide (i = j) && Path.reachable ag G τ (r j) q
  | .chance _ p _, r, .cons (.chn j) q => decide (0 < p j) && Path.reachable ag G τ (r j) q

section defs
variable {I : Type} {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O K)

/-- the per-scenario risk of the step `s` at `p`, maximised over the class members of `p`
that are reachable under the scenario -/
def riskZ_odrsuw (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) : K :=
  match s.actAt with
  | some ⟨y, a⟩ => lmax (fun q =>
      (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q))
      ((IM.cls T ag G p).filter fun q => Path.reachable ag G τ r q)
  | none => 0

/-- variant 6, backward -/
def Rb_odrsuw (p : Path T) : K := pmax fun τ => rmax T fun r => pathSum ag G T (riskZ_odrsuw IM ag G ε T τ r) p

/-- the risk of a step: the scenario maximum of the per-scenario risk -/
def rho_odrsuw (p : Path T) (s : Step p.subtree) : K := pmax fun τ => rmax T fun r => riskZ_odrsuw IM ag G ε T τ r p s

/-- variant 6, forward -/
def Rf_odrsuw (p : Path T) : K := stepMax T (rho_odrsuw IM ag G ε T) p

end defs

/-- variant 6, relative to an information model -/
def odrsuw {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (IM : InfoModels K) :
    RF K where
  Rb S ag T ε _ G p := Rb_odrsuw (IM S _) ag G ε T p
  Rf S ag T ε _ G p := Rf_odrsuw (IM S _) ag G ε T p

/-! ### The paradigmatic situations (the values of variant 5 throughout) -/

namespace Examples

namespace Shoot
theorem Rf_odrsuw_v1 : Rf_odrsuw ownerInfo ag G ε T v1 = 1 := by decide +kernel
theorem Rf_odrsuw_v2 : Rf_odrsuw ownerInfo ag G ε T v2 = 1 := by decide +kernel
theorem Rb_odrsuw_v4 : Rb_odrsuw ownerInfo ag G ε T v4 = 1 := by decide +kernel
theorem Rb_odrsuw_v6 : Rb_odrsuw ownerInfo ag G ε T v6 = 1 := by decide +kernel
end Shoot

namespace Throw
theorem Rf_odrsuw_v1 : Rf_odrsuw ownerInfo ag Gi ε T v1 = 1 := by decide +kernel
theorem Rf_odrsuw_v2 : Rf_odrsuw ownerInfo ag Gi ε T v2 = 1 := by decide +kernel
theorem Rb_odrsuw_v6 : Rb_odrsuw ownerInfo ag Gi ε T v6 = 1 := by decide +kernel
theorem Rb_odrsuw_v6_ij : Rb_odrsuw ownerInfo ag Gij ε T v6 = 2 := by decide +kernel
end Throw

namespace MinProb
theorem norm_Rf_odrsuw : Rf_odrsuw ownerInfo ag G ε (T 0 1) (v1 0 1) = 1 := by decide +kernel
theorem norm_Rb_odrsuw : Rb_odrsuw ownerInfo ag G ε (T 0 1) (v5 0 1) = 1 := by decide +kernel
theorem norm_Rb_odrsuw' : Rb_odrsuw ownerInfo ag G ε (T 0 1) (v2 0 1) = 0 := by decide +kernel
theorem Rf_odrsuw_quarter : Rf_odrsuw ownerInfo ag G ε (T (1/4) (3/4)) (v1 _ _) = 1/2 := by decide +kernel
theorem Rb_odrsuw_quarter : Rb_odrsuw ownerInfo ag G ε (T (1/4) (3/4)) (v5 _ _) = 1/2 := by decide +kernel
end MinProb

namespace Multiple
theorem Rb_odrsuw_v5 : Rb_odrsuw ownerInfo ag G ε (T (1/2)) (v5 _) = 3/2 := by decide +kernel
theorem Rb_odrsuw_v6 : Rb_odrsuw ownerInfo ag G ε (T (1/2)) (v6 _) = 1/2 := by decide +kernel
end Multiple

namespace INDfail
theorem Rb_odrsuw_T' : Rb_odrsuw ownerInfo ag' {()} ε T' v5 = 1 := by decide +kernel
theorem Rb_odrsuw_T : Rb_odrsuw ownerInfo ag {()} ε T (h.back IND.bk v5) = 1 := by decide +kernel
end INDfail

namespace IAT5fail
/-- the counterexample of variant 5 to the decision part of (IAT) is none for variant 6: in
the scenario of the bad resolution the risky copies of agent `1`'s node are unreachable -/
theorem Rb_odrsuw_T' : (Rb_odrsuw (K := ℚ)) ownerInfo ag {0, 1} ε T' (v (K := ℚ)) = 1 := by decide +kernel
theorem Rb_odrsuw_T : (Rb_odrsuw (K := ℚ)) ownerInfo ag {0, 1} ε T (h.back IATdec.bk (v (K := ℚ))) = 1 := by decide +kernel
end IAT5fail

namespace GSMfail
theorem Rb_odrsuw_i : (Rb_odrsuw (K := ℚ)) ownerInfo ag Gi ε T (o1 (K := ℚ)) = 1 := by decide +kernel
theorem Rb_odrsuw_ij : (Rb_odrsuw (K := ℚ)) ownerInfo ag Gij ε T (o1 (K := ℚ)) = 0 := by decide +kernel
end GSMfail

namespace Climate
theorem Rb_odrsuw_v10 : (Rb_odrsuw (K := ℚ)) ownerInfo ag G ε T v10 = 1 := by decide +kernel
theorem Rb_odrsuw_v11 : (Rb_odrsuw (K := ℚ)) ownerInfo ag G ε T v11 = 1 := by decide +kernel
end Climate

end Examples

/-! ### The axiom table of variant 6, as far as it is decided by examples -/

open Examples in
theorem odrsuw_NWT : (odrsuw (ownerInfos ℚ)).NWT := Shoot.Rf_odrsuw_v2
open Examples in
theorem odrsuw_NUT : (odrsuw (ownerInfos ℚ)).NUT := Shoot.Rf_odrsuw_v1
open Examples in
theorem odrsuw_UFR : (odrsuw (ownerInfos ℚ)).UFR := Shoot.Rb_odrsuw_v6
open Examples in
theorem odrsuw_CFR : (odrsuw (ownerInfos ℚ)).CFR := Shoot.Rb_odrsuw_v4
open Examples in
theorem odrsuw_NFT : (odrsuw (ownerInfos ℚ)).NFT := Throw.Rf_odrsuw_v1
open Examples in
theorem odrsuw_NUD : (odrsuw (ownerInfos ℚ)).NUD := Throw.Rf_odrsuw_v2
open Examples in
theorem odrsuw_MFR : (odrsuw (ownerInfos ℚ)).MFR := Throw.Rb_odrsuw_v6
open Examples in
theorem odrsuw_Norm : (odrsuw (ownerInfos ℚ)).Norm := ⟨MinProb.norm_Rf_odrsuw, MinProb.norm_Rb_odrsuw, MinProb.norm_Rb_odrsuw'⟩

/-- variant 6 fails (GSM), as variants 2–5 do -/
theorem odrsuw_not_GSM : ¬ (odrsuw (ownerInfos ℚ)).GSM := by
  intro h
  have := (h Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T Examples.GSMfail.wf
    Examples.GSMfail.ε Examples.GSMfail.Gi Examples.GSMfail.Gij Examples.GSMfail.Gi_subset
    Examples.GSMfail.o1).1
  have h1 : (1 : ℚ) ≤ 0 := by
    simpa [odrsuw, ownerInfos, Examples.GSMfail.Rb_odrsuw_i, Examples.GSMfail.Rb_odrsuw_ij] using this
  norm_num at h1

/-- variant 6 fails (NUR), as variants 3 and 5 do -/
theorem odrsuw_not_NUR : ¬ (odrsuw (ownerInfos ℚ)).NUR := by
  intro h
  obtain ⟨σ, hσ⟩ := h Examples.Climate.Sg Examples.Climate.ag Examples.Climate.T Examples.Climate.wf
    Examples.Climate.ε Examples.Climate.G
  exact climate_no_avoiding (fun q => Rb_odrsuw ownerInfo Examples.Climate.ag Examples.Climate.G
    Examples.Climate.ε Examples.Climate.T q) Examples.Climate.Rb_odrsuw_v10 Examples.Climate.Rb_odrsuw_v11 σ hσ

end Responsibility
