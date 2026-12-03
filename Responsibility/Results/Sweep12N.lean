import Responsibility.Results.Sweep12M
import Responsibility.Results.CalbSeq

/-!
# Sweep, round 3: variant 5 equals variant 3 backward on one-scenario trees; (MAR) for 5, 5^c

On a tree without ambiguity nodes whose decision nodes all belong to the group, the
likelihoods do not depend on the scenario (`likeAt_allG`); so the per-scenario risks of
variant 5 are the scenario maxima of variant 3, and the scenario maximum outside the path sum
is trivial: `R_b⁵ = R_b³` (`Rb_odqsuw_eq_Rb_odquws_allG`).  Fig. 1(d) is such a tree, so (MAR) passes from
variant 3 (`odquws_MAR`) to variant 5, and to 5^c by `RF.closure_MAR_iff`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
section allG
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε]

theorem riskZ_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G) (hamb : t.ambFree = true)
    (τ τ' : Profile S) (r r' : Res t) (x : Path t) (s : Step x.subtree) :
    riskZ ownerInfo ag G ε t τ r x s = riskZ ownerInfo ag G ε t τ' r' x s := by
  unfold riskZ
  split
  · simp only [likeAt_allG ag G ε hG hamb _ τ τ' _ r r']
  · rfl

theorem rho_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G) (hamb : t.ambFree = true)
    (τ : Profile S) (r : Res t) (x : Path t) (s : Step x.subtree) :
    rho ownerInfo ag G ε t x s = riskZ ownerInfo ag G ε t τ r x s := by
  unfold rho riskZ
  cases hs : s.actAt with
  | none => rfl
  | some ya =>
    obtain ⟨y, a⟩ := ya
    show rhoDec ownerInfo ag G ε t x y a = _
    unfold rhoDec
    have e : ∀ τ' (r' : Res t), (cmax ownerInfo ag G t x fun q =>
        (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ' t r' q) -
          (pmin fun σ => likeAt ag G ε σ τ' t r' q)) =
        cmax ownerInfo ag G t x fun q =>
          (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ t r q) -
            (pmin fun σ => likeAt ag G ε σ τ t r q) := fun τ' r' => by
      simp only [likeAt_allG ag G ε hG hamb _ τ' τ _ r' r]
    rw [pmax_congr fun τ' => rmax_congr fun r' => e τ' r', ForwardF.rmax_const, ForwardF.pmax_const]

theorem Rb_odqsuw_eq_Rb_odquws_allG {t : GTree S O K} (hG : ∀ z ∈ t.decLabels, ag z ∈ G)
    (hamb : t.ambFree = true) (x : Path t) :
    Rb_odqsuw ownerInfo ag G ε t x = Rb_odquws ownerInfo ag G ε t x := by
  unfold Rb_odqsuw
  have e : ∀ τ' (r' : Res t), pathSum ag G t (riskZ ownerInfo ag G ε t τ' r') x =
      pathSum ag G t (rho ownerInfo ag G ε t) x := fun τ' r' =>
    pathSum_congr ag G (fun q s _ => (rho_allG ag G ε hG hamb τ' r' q s).symm) x
  rw [pmax_congr fun τ' => rmax_congr fun r' => e τ' r', ForwardF.rmax_const, ForwardF.pmax_const]
  rfl

end allG

open Examples in
theorem odqsuw_MAR : (odqsuw (ownerInfos ℚ)).MAR := by
  intro p hp hp1
  have hG : ∀ z ∈ (Multiple.T p).decLabels, Multiple.ag z ∈ Multiple.G :=
    fun _ _ => Finset.mem_singleton_self _
  have hamb : (Multiple.T p).ambFree = true := rfl
  show Rb_odqsuw ownerInfo Multiple.ag Multiple.G Multiple.ε (Multiple.T p) (Multiple.v6 p) <
    Rb_odqsuw ownerInfo Multiple.ag Multiple.G Multiple.ε (Multiple.T p) (Multiple.v5 p)
  rw [Rb_odqsuw_eq_Rb_odquws_allG _ _ _ hG hamb, Rb_odqsuw_eq_Rb_odquws_allG _ _ _ hG hamb]
  exact odquws_MAR p hp hp1

theorem odqsuw_g_MAR : (odqsuw (ownerInfos ℚ)).closure.MAR := (RF.closure_MAR_iff _ (odqsuw_tame _)).2 odqsuw_MAR

end Responsibility
