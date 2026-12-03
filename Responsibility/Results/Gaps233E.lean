import Responsibility.Results.SweepHH
import Responsibility.Results.NSRweak
import Responsibility.Results.ClosureInstances

/-!
# Round 4 (agent C): (NSR) for variant 5

As for variants 3 and 4 (`odquws_NSR`, `Results/SweepHH.lean`), but per scenario: under complete
information the class of a decision of the group on a path allowed by a safe `σ` is the node
itself, the likelihood there under `σ` is `0` in every scenario, so the per-scenario risk of
`σ`'s action vanishes and so does every per-scenario path sum.  (NSR) version (c) follows
(`RF.NSR_NSRmin`).  The prototype's p✓ for both is confirmed.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

theorem riskZ_eq_zero_of_safe (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    (σ : Profile S) {T : GTree S O ℚ} (hT : T.WF) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1)
    (hsafe : SafeIn ag G ε σ T) (τ : Profile S) (r : Res T) {x : Path T} {y : S.Y}
    {a : S.Act y} (s : Step x.subtree) (hs : s.actAt = some ⟨y, a⟩)
    (hlab : x.subtree.label? = some y) (hyG : ag y ∈ G) (ha : a = σ y)
    (hpf : x.follows ag G σ = true) : riskZ ownerInfo ag G ε T τ r x s = 0 := by
  have hU : UniqM (fun y => ag y ∈ G) T := UniqM.of_countLabel hci
  refine le_antisymm ?_ (riskZ_nonneg ownerInfo ag G ε τ r x s)
  unfold riskZ
  rw [hs]
  refine cmax_le ownerInfo ag G fun q hq => ?_
  have hq' := (ownerInfo_mem_cls ag G hlab q).1 hq
  rw [hU y hyG q x hq' hlab]
  have h1 : (pmin fun σ' => likeAt ag G ε (Function.update σ' y a) τ T r x) ≤ 0 := by
    refine (pmin_le _ σ).trans ?_
    rw [ha, Function.update_eq_self, likeAt_eq_zero_of_safe ag G ε σ τ hsafe x hpf r]
  have h2 : 0 ≤ pmin fun σ' => likeAt ag G ε σ' τ T r x :=
    le_pmin fun σ' => likeAt_nonneg ag G ε σ' τ hT r x
  linarith

/-- **variant 5 has (NSR)** -/
theorem odqsuw_NSR : (odqsuw (ownerInfos ℚ)).NSR := by
  intro I O _ S ag T hT ε _ G hci σ hsafe q _ hf
  show Rb_odqsuw ownerInfo ag G ε T q = 0
  unfold Rb_odqsuw
  rw [pmax_congr fun τ => rmax_congr fun r =>
      pathSum_eq_zero_of_safe ag G σ q hf _ fun _ _ _ s hs hlab hyG ha hpf =>
        riskZ_eq_zero_of_safe ag G ε σ hT hci hsafe τ r s hs hlab hyG ha hpf]
  exact le_antisymm (pmax_le fun _ => rmax_le fun _ => le_rfl)
    (le_pmax_rmax (fun _ _ => (0 : ℚ)) S.defaultProfile (Res.default T))

/-- **variant 5 has (NSR) version (c)** -/
theorem odqsuw_NSRmin : (odqsuw (ownerInfos ℚ)).NSRmin := RF.NSR_NSRmin _ odqsuw_NSR

end Responsibility
