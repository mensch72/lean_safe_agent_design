import Responsibility.Results.IND
import Responsibility.Results.FIU

set_option linter.unusedSectionVars false

/-!
# A variant constructed from the axioms: scenario-first aggregate risk

Two observations from the compliance matrix of the parametrised family (`prototype/family.py`)
and from the earlier proofs:

* (NUT) and (NUD) (and (CFR), (MFR)) ask for responsibility whenever the action makes a
  difference in *some* scenario of the information class, which forces an aggregate of
  per-scenario differences (the risk `ρ` of variants 3 and 4), not a difference of
  aggregates (`Δγ`, `Δμ`);
* (IND) asks the increments of two nested decisions to add up to the increment of the merged
  decision, which holds for the per-scenario increments `ω_a − ω` of every single scenario but
  not for their scenario-wise maxima (`ρ` counts the two failures of Fig. 3 twice).

So aggregate first along the path and over the scenarios last:

  `R_b^5(v_o) = max_{τ, r} Σ_{v ∈ H(v_o) ∩ V_G} max_{q ∼ v} (ω_{C_v(v_o)}(q, τ, r) − ω(q, τ, r))`,

with `ω(q, τ, r) = min_σ ℓ(q, σ, τ, r)` and `ω_a` the same with `σ(y_v) = a` fixed; forward
responsibility is the maximal risk of an action, `R_f^5(v_d) = max_a ρ(v_d, a)`.  Variant 5
reproduces the values of variants 3 and 4 in the paradigmatic situations (all ten example
axioms hold) and gives `1` instead of `2` in Fig. 3.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section defs
variable {I : Type} {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O K)

/-- the per-scenario risk of the step `s` at `p`: in the scenario `(τ, r)`, the largest over
the true nodes of the class of `p` of the shortfall in the best achievable likelihood caused by
committing to the action of `s` (`0` for non-decision steps) -/
def riskZ (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) : K :=
  match s.actAt with
  | some ⟨y, a⟩ => cmax IM ag G T p fun q =>
      (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
        (pmin fun σ => likeAt ag G ε σ τ T r q)
  | none => 0

/-- variant 5, backward: the largest, over the scenarios, aggregate per-scenario risk taken
along the path -/
def Rb_odqsuw (p : Path T) : K := pmax fun τ => rmax T fun r => pathSum ag G T (riskZ IM ag G ε T τ r) p

/-- variant 5, forward: the maximal risk of an action -/
def Rf_odqsuw (p : Path T) : K := stepMax T (rho IM ag G ε T) p

end defs

/-- variant 5, relative to an information model -/
def odqsuw {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (IM : InfoModels K) :
    RF K where
  Rb S ag T ε _ G p := Rb_odqsuw (IM S _) ag G ε T p
  Rf S ag T ε _ G p := Rf_odqsuw (IM S _) ag G ε T p

/-! ### General properties of variant 5 -/

section general
variable {I : Type} {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K}

/-- a value of a doubly indexed family is bounded by the scenario maximum -/
theorem le_pmax_rmax (f : Profile S → Res T → K) (τ : Profile S) (r : Res T) :
    f τ r ≤ pmax fun τ => rmax T fun r => f τ r :=
  (le_rmax (f τ) r).trans (le_pmax (fun τ => rmax T (f τ)) τ)

/-- the per-scenario risk is nonnegative -/
theorem riskZ_nonneg (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree) :
    0 ≤ riskZ IM ag G ε T τ r p s := by
  unfold riskZ
  split
  · rename_i y a h
    calc (0 : K)
        ≤ (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r p) -
            (pmin fun σ => likeAt ag G ε σ τ T r p) :=
          sub_nonneg.2 (le_pmin fun σ => pmin_le (fun σ => likeAt ag G ε σ τ T r p) _)
      _ ≤ cmax IM ag G T p fun q =>
            (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
              (pmin fun σ => likeAt ag G ε σ τ T r q) :=
          self_le_cmax IM ag G p _
  · exact le_rfl

/-- `ρ` is the scenario maximum of the per-scenario risk -/
theorem rho_eq_pmax_riskZ (p : Path T) (s : Step p.subtree) :
    rho IM ag G ε T p s = pmax fun τ => rmax T fun r => riskZ IM ag G ε T τ r p s := by
  unfold rho riskZ
  split
  · rename_i h
    simp only [h]
    rfl
  · rename_i h
    simp only [h]
    have h1 : ∀ _ : Profile S, rmax T (fun _ : Res T => (0 : K)) = 0 := fun _ =>
      le_antisymm (rmax_le fun _ => le_rfl) (le_rmax _ (Res.default T))
    rw [pmax_congr h1]
    exact (le_antisymm (pmax_le fun _ => le_rfl) (le_pmax _ S.defaultProfile)).symm

/-- (BIL) for variant 5: the path sums only depend on the decisions along the path -/
theorem Rb_odqsuw_eq_of_decPrefixes {p q : Path T} (h : p.decPrefixes = q.decPrefixes) :
    Rb_odqsuw IM ag G ε T p = Rb_odqsuw IM ag G ε T q := by
  unfold Rb_odqsuw
  exact pmax_congr fun τ => rmax_congr fun r => by
    rw [pathSum_eq_decPrefixes, pathSum_eq_decPrefixes, h]

/-- (MBF) for variant 5: the risk of the riskiest action at `p` is attained in some
scenario, and the path to any outcome below `p` through that action accumulates at least
that risk in that scenario -/
theorem Rf_odqsuw_le_Rb_odqsuw (p : Path T) (hp : p.subtree.isGdec ag G = true) :
    ∃ (σ : Profile S) (q : Path p.subtree), q.subtree.isOutcome = true ∧
      q.follows ag G σ = true ∧ Rf_odqsuw IM ag G ε T p ≤ Rb_odqsuw IM ag G ε T (p.append q) := by
  obtain ⟨s, -, hmax⟩ := exists_lmax_eq (rho IM ag G ε T p) (Step.all_ne_nil_of_isGdec p hp)
  refine ⟨s.profile S.defaultProfile, .cons s (Path.followTo (s.profile S.defaultProfile) s.target),
    Path.followTo_isOutcome _ _, Step.follows_cons_profile ag G s _, ?_⟩
  unfold Rf_odqsuw stepMax
  rw [hmax, rho_eq_pmax_riskZ]
  obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax T fun r => riskZ IM ag G ε T τ r p s
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => riskZ IM ag G ε T τ r p s
  rw [hτ, hr]
  unfold Rb_odqsuw
  refine le_trans ?_ (le_pmax _ τ)
  refine le_trans ?_ (le_rmax _ r)
  exact le_pathSum_of_mem ag G _ (fun q s _ => riskZ_nonneg IM ag G ε τ r q s) _
    (Path.mem_prefixes_append_cons p s _) hp

/-- forward responsibility of variant 5 as a maximum over the actions of the label -/
theorem Rf_odqsuw_eq_lmax (p : Path T) {y : S.Y} (hp : p.subtree.label? = some y) :
    Rf_odqsuw ownerInfo ag G ε T p = lmax (rhoDec ownerInfo ag G ε T p y) (S.act y).elems := by
  refine stepMax_eq_lmax_act _ (fun y a => rhoDec ownerInfo ag G ε T p y a) p hp fun s a hs => ?_
  unfold rho
  rw [hs]

/-- (FIU) for variant 5 under the paper's information model -/
theorem Rf_odqsuw_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) : Rf_odqsuw ownerInfo ag G ε T p = Rf_odqsuw ownerInfo ag G ε T q := by
  rw [Rf_odqsuw_eq_lmax ag G ε p hp, Rf_odqsuw_eq_lmax ag G ε q hq]
  exact lmax_congr _ fun a _ => rhoDec_ownerInfo_congr ag G ε hp hq y a

end general

theorem odqsuw_FIU : (odqsuw (ownerInfos K)).FIU := fun _ ag _ _ ε _ i _ _ _ hp hq _ =>
  Rf_odqsuw_ownerInfo_congr ag {i} ε hp hq

theorem odqsuw_BIL (IM : InfoModels K) : (odqsuw IM).BIL := fun _ ag T _ ε _ G p q _ _ hpq =>
  Rb_odqsuw_eq_of_decPrefixes (IM _ _) ag G ε hpq

theorem odqsuw_MBF (IM : InfoModels K) : (odqsuw IM).MBF := fun _ ag T _ ε _ G p hp =>
  Rf_odqsuw_le_Rb_odqsuw (IM _ _) ag G ε p hp

/-! ### The paradigmatic situations -/

namespace Examples

namespace Shoot
theorem Rf_odqsuw_v1 : Rf_odqsuw ownerInfo ag G ε T v1 = 1 := by decide +kernel
theorem Rf_odqsuw_v2 : Rf_odqsuw ownerInfo ag G ε T v2 = 1 := by decide +kernel
theorem Rb_odqsuw_v4 : Rb_odqsuw ownerInfo ag G ε T v4 = 1 := by decide +kernel
theorem Rb_odqsuw_v6 : Rb_odqsuw ownerInfo ag G ε T v6 = 1 := by decide +kernel
end Shoot

namespace Throw
theorem Rf_odqsuw_v1 : Rf_odqsuw ownerInfo ag Gi ε T v1 = 1 := by decide +kernel
theorem Rf_odqsuw_v2 : Rf_odqsuw ownerInfo ag Gi ε T v2 = 1 := by decide +kernel
theorem Rb_odqsuw_v6 : Rb_odqsuw ownerInfo ag Gi ε T v6 = 1 := by decide +kernel
/-- the group of both agents: `j`'s throw is a risk, and at `i`'s information set the true
node might be the one where `j` did not throw, so `i`'s throw is a risk in the same scenario
(there is only one scenario, the class maximum is not a scenario); hence `2`, as for
variants 3 and 4 -/
theorem Rb_odqsuw_v6_ij : Rb_odqsuw ownerInfo ag Gij ε T v6 = 2 := by decide +kernel
end Throw

namespace MinProb
theorem norm_Rf_odqsuw : Rf_odqsuw ownerInfo ag G ε (T 0 1) (v1 0 1) = 1 := by decide +kernel
theorem norm_Rb_odqsuw : Rb_odqsuw ownerInfo ag G ε (T 0 1) (v5 0 1) = 1 := by decide +kernel
theorem norm_Rb_odqsuw' : Rb_odqsuw ownerInfo ag G ε (T 0 1) (v2 0 1) = 0 := by decide +kernel
theorem Rf_odqsuw_quarter : Rf_odqsuw ownerInfo ag G ε (T (1/4) (3/4)) (v1 _ _) = 1/2 := by decide +kernel
theorem Rb_odqsuw_quarter : Rb_odqsuw ownerInfo ag G ε (T (1/4) (3/4)) (v5 _ _) = 1/2 := by decide +kernel
end MinProb

namespace Multiple
/-- passing twice: the risk `1/2` of the first pass and the risk `1` of the second add up in
the single scenario (chance is not a scenario), as for variant 3 -/
theorem Rb_odqsuw_v5 : Rb_odqsuw ownerInfo ag G ε (T (1/2)) (v5 _) = 3/2 := by decide +kernel
theorem Rb_odqsuw_v6 : Rb_odqsuw ownerInfo ag G ε (T (1/2)) (v6 _) = 1/2 := by decide +kernel
end Multiple

namespace INDfail
/-- hesitate, then pass: one risk in each scenario, never two in the same -/
theorem Rb_odqsuw_T' : Rb_odqsuw ownerInfo ag' {()} ε T' v5 = 1 := by decide +kernel
theorem Rb_odqsuw_T : Rb_odqsuw ownerInfo ag {()} ε T (h.back IND.bk v5) = 1 := by decide +kernel
end INDfail

/-! ### (IAT), decision part, fails: a group node above the pulled ambiguity node -/

namespace IAT5fail

/-- label `0`: agent `0`'s node, two actions -/
abbrev Sg0 : Sig where
  Y := Fin 1
  ys := [0]
  mem_ys := fun y => by fin_cases y; simp
  act := fun _ => .fin 1

/-- plus the label `none` of agent `1`'s node with actions `none` (towards the ambiguity node)
and `some 0` (a bad outcome) -/
abbrev Sg : Sig := Sg0.addLabel (.opt (.fin 0))

/-- `none ↦ 1` (agent `j`), `some 0 ↦ 0` (agent `i`) -/
def ag : Sg.Y → Fin 2 := fun z => z.elim 1 fun _ => 0

/-- the ambiguity node: one bad and two good outcomes -/
def inner : Fin 3 → GTree Sg (Fin 5) K := ![.outcome 1, .outcome 2, .outcome 3]
/-- the other action of agent `1`: a bad outcome -/
def other : Fin 1 → GTree Sg (Fin 5) K := fun _ => .outcome 0

/-- agent `0` decides between agent `1`'s node and a good outcome -/
def T : GTree Sg (Fin 5) K :=
  .decision (some 0) ![.decision none fun a => Option.elim a (.ambiguity (.fin 2) inner) other, .outcome 4]
/-- the ambiguity node pulled before agent `1`'s node -/
def T' : GTree Sg (Fin 5) K :=
  .decision (some 0) ![.ambiguity (.fin 2) fun k => .decision none fun a => Option.elim a (inner k) other,
    .outcome 4]

def ε : Fin 5 → Prop := fun o => o = 0 ∨ o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 0 ∨ o = 1))

def h : (Ctx (K := K)) (SigHom.id Sg) ((IATdec (K := K)) (.fin 0) (.fin 2)) (T (K := K)) (T' (K := K)) :=
  @Ctx.decision Sg Sg (Fin 5) _ (SigHom.id Sg) (IATdec (.fin 0) (.fin 2)) (some 0) _ _ fun (b : Fin 2) =>
    match b with
    | 0 => (Ctx.here (IATdec.pull (S := Sg0) (O := Fin 5) (ι := .fin 0) (κ := .fin 2) inner other) :
        Ctx (SigHom.id Sg) (IATdec (.fin 0) (.fin 2))
          (.decision none fun a => Option.elim a (.ambiguity (.fin 2) inner) other)
          (.ambiguity (.fin 2) fun k => .decision none fun a => Option.elim a (inner k) other))
    | 1 => Ctx.outcome 4

/-- the bad outcome `0` in the first copy (the one where the ambiguity resolved badly) -/
def v : (Path (K := K)) (T' (K := K)) := .cons (.dec 0) (.cons (.amb 0) (.cons (.dec (some 0)) .here))

theorem wf : (T (K := K)).WF := rfl
theorem wf' : (T' (K := K)).WF := rfl
theorem count : (T (K := K)).countLabel none = 1 := rfl

/-- in the original tree the two risks are taken in different scenarios: `1`; after the
pull, agent `1`'s information set contains the copies in which its action is risky, so in
the scenario of the bad resolution both risks count: `2` -/
theorem Rb_odqsuw_T' : (Rb_odqsuw (K := ℚ)) ownerInfo ag {0, 1} ε T' (v (K := ℚ)) = 2 := by decide +kernel
theorem Rb_odqsuw_T : (Rb_odqsuw (K := ℚ)) ownerInfo ag {0, 1} ε T (h.back IATdec.bk v) = 1 := by decide +kernel

end IAT5fail

namespace GSMfail
/-- as for variants 2–4: `i` alone took a risk, the group `{i, j}` did not -/
theorem Rb_odqsuw_i : (Rb_odqsuw (K := ℚ)) ownerInfo ag Gi ε T (o1 (K := ℚ)) = 1 := by decide +kernel
theorem Rb_odqsuw_ij : (Rb_odqsuw (K := ℚ)) ownerInfo ag Gij ε T (o1 (K := ℚ)) = 0 := by decide +kernel
end GSMfail

namespace Climate
/-- as for variant 3: heating when it warms and not heating when it cools are both risks -/
theorem Rb_odqsuw_v10 : (Rb_odqsuw (K := ℚ)) ownerInfo ag G ε T v10 = 1 := by decide +kernel
theorem Rb_odqsuw_v11 : (Rb_odqsuw (K := ℚ)) ownerInfo ag G ε T v11 = 1 := by decide +kernel
end Climate

end Examples

/-! ### The axiom table of variant 5, as far as it is decided by examples -/

open Examples in
theorem odqsuw_NWT : (odqsuw (ownerInfos ℚ)).NWT := Shoot.Rf_odqsuw_v2
open Examples in
theorem odqsuw_NUT : (odqsuw (ownerInfos ℚ)).NUT := Shoot.Rf_odqsuw_v1
open Examples in
theorem odqsuw_UFR : (odqsuw (ownerInfos ℚ)).UFR := Shoot.Rb_odqsuw_v6
open Examples in
theorem odqsuw_CFR : (odqsuw (ownerInfos ℚ)).CFR := Shoot.Rb_odqsuw_v4
open Examples in
theorem odqsuw_NFT : (odqsuw (ownerInfos ℚ)).NFT := Throw.Rf_odqsuw_v1
open Examples in
theorem odqsuw_NUD : (odqsuw (ownerInfos ℚ)).NUD := Throw.Rf_odqsuw_v2
open Examples in
theorem odqsuw_MFR : (odqsuw (ownerInfos ℚ)).MFR := Throw.Rb_odqsuw_v6
open Examples in
theorem odqsuw_Norm : (odqsuw (ownerInfos ℚ)).Norm := ⟨MinProb.norm_Rf_odqsuw, MinProb.norm_Rb_odqsuw, MinProb.norm_Rb_odqsuw'⟩

open Examples in
/-- variant 5 violates the decision part of (IAT) -/
theorem odqsuw_not_IATdec : ¬ (odqsuw (ownerInfos ℚ)).IATdec := by
  intro hax
  have := (hax IAT5fail.Sg0 (.fin 0) (.fin 2) IAT5fail.ag IAT5fail.wf IAT5fail.wf' IAT5fail.h
    IAT5fail.ε {0, 1} IAT5fail.count IAT5fail.v).1 rfl
  have h1 : Rb_odqsuw ownerInfo IAT5fail.ag {0, 1} IAT5fail.ε IAT5fail.T' IAT5fail.v =
      Rb_odqsuw ownerInfo IAT5fail.ag {0, 1} IAT5fail.ε IAT5fail.T (IAT5fail.h.back IATdec.bk IAT5fail.v) :=
    this
  rw [IAT5fail.Rb_odqsuw_T', IAT5fail.Rb_odqsuw_T] at h1
  norm_num at h1

theorem odqsuw_not_IAT : ¬ (odqsuw (ownerInfos ℚ)).IAT := fun h => odqsuw_not_IATdec h.2

/-- variant 5 fails (GSM), as variants 2–4 do -/
theorem odqsuw_not_GSM : ¬ (odqsuw (ownerInfos ℚ)).GSM := by
  intro h
  have := (h Examples.GSMfail.Sg Examples.GSMfail.ag Examples.GSMfail.T Examples.GSMfail.wf
    Examples.GSMfail.ε Examples.GSMfail.Gi Examples.GSMfail.Gij Examples.GSMfail.Gi_subset
    Examples.GSMfail.o1).1
  have h1 : (1 : ℚ) ≤ 0 := by
    simpa [odqsuw, ownerInfos, Examples.GSMfail.Rb_odqsuw_i, Examples.GSMfail.Rb_odqsuw_ij] using this
  norm_num at h1

/-- variant 5 fails (NUR), as variant 3 does -/
theorem odqsuw_not_NUR : ¬ (odqsuw (ownerInfos ℚ)).NUR := by
  intro h
  obtain ⟨σ, hσ⟩ := h Examples.Climate.Sg Examples.Climate.ag Examples.Climate.T Examples.Climate.wf
    Examples.Climate.ε Examples.Climate.G
  exact climate_no_avoiding (fun q => Rb_odqsuw ownerInfo Examples.Climate.ag Examples.Climate.G
    Examples.Climate.ε Examples.Climate.T q) Examples.Climate.Rb_odqsuw_v10 Examples.Climate.Rb_odqsuw_v11 σ hσ

end Responsibility
