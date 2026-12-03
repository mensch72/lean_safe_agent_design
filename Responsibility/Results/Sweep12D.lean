import Responsibility.Results.Sweep12Cl
import Responsibility.Results.NSRweak

/-!
# Sweep, round 3: variant 5 (CALb), (NSRdom)

* (CALb) for variant 5 (`odqsuw_CALb`): at a decision node of the group whose subtrees contain no
  node of the group, the path sum is the root's per-scenario risk; the root is its own class, so
  the scenario maximum outside the sum is the (CALb) value, as for variant 3.  Hence (CALb⁰), and
  (CALb) for 5^c (`RF.closure_CALb`: variant 5 vanishes without nodes of the group).
* (NSRdom) for variant 5 from its `DomZero` (`odqsuw_DomZero`, `RF.DomZero_NSRdom`), hence (NSRrob′),
  (NSRrob).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
theorem Rb_odqsuw_eq_zero_of_noG {I : Type} [DecidableEq I] {S : Sig} {O : Type} (ag : OwnerMap S I)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I)
    (h : ∀ z ∈ T.decLabels, ag z ∉ G) (q : Path T) : Rb_odqsuw ownerInfo ag G ε T q = 0 := by
  unfold Rb_odqsuw
  have e : ∀ τ (r : Res T), pathSum ag G T (riskZ ownerInfo ag G ε T τ r) q = 0 :=
    fun τ r => pathSum_eq_zero_of_noG ag G h _ q
  rw [pmax_congr fun τ => rmax_congr fun r => e τ r, ForwardF.rmax_const, ForwardF.pmax_const]

theorem odqsuw_CALb : (odqsuw (ownerInfos K)).CALb := by
  intro I O _ S ag y child ε _ G _ hy hno a q _
  show Rb_odqsuw ownerInfo ag G ε (.decision y child) (.cons (.dec a) q) = _
  unfold Rb_odqsuw
  refine pmax_congr fun τ => rmax_congr fun r => ?_
  rw [pathSum_dec_noG ag G _ a q (hno a), ite_eq_left hy]
  show cmax ownerInfo ag G (.decision y child) .here (fun q =>
      (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ (.decision y child) r q) -
        (pmin fun σ => likeAt ag G ε σ τ (.decision y child) r q)) = _
  rw [cmax_root ag G hy hno]
  have e1 : ∀ σ : Profile S, likeAt ag G ε (Function.update σ y a) τ (GTree.decision y child) r
      .here = wlike ε τ (child a) (r a) := by
    intro σ
    show like ag G ε _ τ (GTree.decision y child) r = _
    rw [like_root ag G ε hy hno, Function.update_self]
  have e2 : ∀ σ : Profile S, likeAt ag G ε σ τ (GTree.decision y child) r .here =
      wlike ε τ (child (σ y)) (r (σ y)) := fun σ => like_root ag G ε hy hno σ τ r
  rw [pmin_congr e1, pmin_congr e2, pmin_const', pmin_act y (fun b => wlike ε τ (child b) (r b))]

theorem odqsuw_CALb0 : (odqsuw (ownerInfos K)).CALb0 := RF.CALb_CALb0 _ odqsuw_CALb

theorem odqsuw_g_CALb : (odqsuw (ownerInfos ℚ)).closure.CALb :=
  RF.closure_CALb _ odqsuw_CALb fun _ ag T ε _ G h q => Rb_odqsuw_eq_zero_of_noG ag T ε G h q

theorem odqsuw_NSRdom : (odqsuw (ownerInfos ℚ)).NSRdom := RF.DomZero_NSRdom _ odqsuw_DomZero

end Responsibility
