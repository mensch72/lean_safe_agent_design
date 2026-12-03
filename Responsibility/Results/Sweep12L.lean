import Responsibility.Results.Sweep12Cl
import Responsibility.Results.NSRweak

/-!
# Sweep, round 3: `DomZero` for variants 3 and 4, (NSRdom) for 3^c, 4^c

Under complete information of the group a decision node of the group is its own class, and the
domination condition says that committing to the plan's action there does not lower the best
achievable likelihood in any scenario; so the risk `ρ` of that action is `0` (`rho_le_zero_of_dom`),
and so is the negligence `Δρ ≤ ρ`.  Hence variants 3 and 4 have `DomZero`, and their (GSM)
closures 3^c, 4^c have (NSRdom) (`RF.closure_NSRdom`), hence (NSRrob′), (NSRrob).
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
section dom
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε] {T : GTree S O K}

theorem rho_le_zero_of_dom (σ : Profile S) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1)
    (q : Path T) (hq : q.follows ag G σ = true) (hd : DomAt ag T ε G σ q)
    (x : (q' : Path T) × Step q'.subtree) (hx : x ∈ q.prefixes) (hG : x.1.subtree.isGdec ag G = true) :
    rho ownerInfo ag G ε T x.1 x.2 ≤ 0 := by
  have hU : UniqM (fun y => ag y ∈ G) T := UniqM.of_countLabel hci
  have hdec := Step.isDec_of_isGdec hG x.2
  obtain ⟨⟨y, a⟩, hs⟩ : ∃ ya, x.2.actAt = some ya := by
    cases hact : x.2.actAt with
    | none => rw [(Step.actAt_eq_none_iff x.2).1 hact] at hdec; cases hdec
    | some ya => exact ⟨ya, rfl⟩
  have hlab : x.1.subtree.label? = some y := Step.label_of_actAt x.2 hs
  have hyG : ag y ∈ G := by
    obtain ⟨y', _, hpy, hy'⟩ := (GTree.isGdec_eq_true_iff ag G _).mp hG
    rw [hpy] at hlab
    simp only [GTree.label?, Option.some.injEq] at hlab
    exact hlab ▸ hy'
  have ha : a = σ y := Path.follows_prefix ag G σ q hq x hx hG y a hs
  unfold rho
  rw [hs]
  refine pmax_le fun τ => rmax_le fun r => cmax_le ownerInfo ag G fun p' hp' => ?_
  have hpp : p' = x.1 := hU y hyG p' x.1 ((ownerInfo_mem_cls ag G hlab p').1 hp') hlab
  subst hpp
  rw [ha, hd x hx y hlab hyG τ r, sub_self]

theorem Rb_odquws_eq_zero_of_dom (σ : Profile S) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1)
    (q : Path T) (hq : q.follows ag G σ = true) (hd : DomAt ag T ε G σ q) :
    Rb_odquws ownerInfo ag G ε T q = 0 :=
  le_antisymm (pathSum_nonpos ag G _ fun x hx hG => rho_le_zero_of_dom ag G ε σ hci q hq hd x hx hG)
    (pathSum_nonneg ag G _ (fun q s _ => rho_nonneg ownerInfo ag G ε q s) q)

theorem Rb_odquwns_eq_zero_of_dom (σ : Profile S) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1)
    (q : Path T) (hq : q.follows ag G σ = true) (hd : DomAt ag T ε G σ q) :
    Rb_odquwns ownerInfo ag G ε T q = 0 := by
  refine le_antisymm (pathSum_nonpos ag G _ fun x hx hG => ?_)
    (pathSum_nonneg ag G _ (fun q s _ => drho_nonneg ownerInfo ag G ε q s) q)
  have h1 := rho_le_zero_of_dom ag G ε σ hci q hq hd x hx hG
  have h2 : 0 ≤ rhoMin ownerInfo ag G ε T x.1 :=
    le_lmin _ (List.ne_nil_of_mem (Step.mem_all x.2)) fun s _ => rho_nonneg ownerInfo ag G ε x.1 s
  show rho ownerInfo ag G ε T x.1 x.2 - rhoMin ownerInfo ag G ε T x.1 ≤ 0
  linarith

end dom

theorem odquws_DomZero : (odquws (ownerInfos K)).DomZero := by
  intro I O _ S ag T _ ε _ G hci σ q _ hf hd
  exact Rb_odquws_eq_zero_of_dom ag G ε σ hci q hf hd

theorem odquwns_DomZero : (odquwns (ownerInfos K)).DomZero := by
  intro I O _ S ag T _ ε _ G hci σ q _ hf hd
  exact Rb_odquwns_eq_zero_of_dom ag G ε σ hci q hf hd

theorem odquws_g_NSRdom : (odquws (ownerInfos K)).closure.NSRdom := (odquws (ownerInfos K)).closure_NSRdom odquws_DomZero
theorem odquwns_g_NSRdom : (odquwns (ownerInfos K)).closure.NSRdom := (odquwns (ownerInfos K)).closure_NSRdom odquwns_DomZero

end Responsibility
