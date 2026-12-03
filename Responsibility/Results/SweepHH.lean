import Responsibility.Results.NSR_odrsuw
import Responsibility.Results.LabelClosure

/-!
# Sweep: (OwnOnly) and (NSR) for the variants of Heitzig and Hiller (0–4)

**(OwnOnly)** for strict causation (0) and variants 2–4 (`clbodm_OwnOnly`, `quwods_OwnOnly`,
`odquws_OwnOnly`, `odquwns_OwnOnly`; variant 1: `lbods_OwnOnly`, `Results/Cumulation.lean`): the
`*_congr_own` lemmas of `Results/General.lean` with `ownerInfos_ownOnly`.

**(NSR)** for 0–4 (`clbodm_NSR` … `odquwns_NSR`; the prototype's p✓ for 1–4 is confirmed, the open
entry of 0 is closed).  Let `σ` be safe for `G` (no outcome it allows lies in the event) and
`q` an outcome it allows.
* Strict causation does not even need complete information: an event made certain by a step
  on the path to `q` would contain `q`'s outcome (`Rb_clbodm_eq_zero_of_safe`).
* At every decision of `G` on the path the step is `σ`'s, and the subtrees before and after
  it are safe for `σ`; so `γ = 0` on both sides and `Δγ = 0` (variant 1, no complete
  information needed either, `Rb_lbods_eq_zero_of_safe`).
* Under complete information the class of such a node is the node itself, the likelihood
  there under `σ` is `0`, so `λ(σ) = 0`, `μ_a ≤ 0` for `a = σ(y)` and `Δμ = 0` (variant 2);
  the risk `ρ` of `σ(y)` is at most `min ℓ(σ[y ↦ σ y]) ≤ 0` (variant 3), hence the negligence
  `Δρ = ρ − ρ_min ≤ 0` (variant 4).

So every weak form of (NSR) (version (b) `NSRdom`, version (c) `NSRmin`, (a′), (a)) holds for
0–4 as well, by the implications of `Results/NSRweak.lean`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

/-! ### (OwnOnly) -/

theorem clbodm_OwnOnly : (clbodm K).OwnOnly :=
  fun _ _ _ _ ε _ _ _ h p => ⟨Rb_clbodm_congr_own ε h p, rfl⟩

theorem quwods_OwnOnly : (quwods (ownerInfos K)).OwnOnly := fun S ag ag' T ε _ G G' h p =>
  ⟨Rb_quwods_congr_own ε (ownerInfos_ownOnly S _ T ag ag' G G' h) h p,
    Rf_quwods_congr_own ε (ownerInfos_ownOnly S _ T ag ag' G G' h) h p⟩

theorem odquws_OwnOnly : (odquws (ownerInfos K)).OwnOnly := fun S ag ag' T ε _ G G' h p =>
  ⟨Rb_odquws_congr_own ε (ownerInfos_ownOnly S _ T ag ag' G G' h) h p,
    Rf_odquws_congr_own ε (ownerInfos_ownOnly S _ T ag ag' G G' h) h p⟩

theorem odquwns_OwnOnly : (odquwns (ownerInfos K)).OwnOnly := fun S ag ag' T ε _ G G' h p =>
  ⟨Rb_odquwns_congr_own ε (ownerInfos_ownOnly S _ T ag ag' G G' h) h p,
    Rf_odquwns_congr_own ε (ownerInfos_ownOnly S _ T ag ag' G G' h) h p⟩

/-! ### Safety along a path -/

section safe
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] (σ : Profile S)

/-- `σ` is safe for `G` in `t` -/
def SafeIn (t : GTree S O ℚ) : Prop :=
  ∀ q : Path t, q.subtree.isOutcome = true → q.follows ag G σ = true → ¬ q.inEvent ε

/-- the subtree at a position following `σ` is safe -/
theorem SafeIn.sub {T : GTree S O ℚ} (h : SafeIn ag G ε σ T) (p : Path T)
    (hp : p.follows ag G σ = true) : SafeIn ag G ε σ p.subtree := fun q hq hf hev =>
  h (p.append q) (by rw [Path.subtree_append]; exact hq)
    (by simp [Path.follows_append, hp, hf]) ((Path.inEvent_append ε p q).2 hev)

/-- the target of a step that follows `σ` is safe -/
theorem SafeIn.target {t : GTree S O ℚ} (h : SafeIn ag G ε σ t) (s : Step t)
    (hs : ∀ y (a : S.Act y), s.actAt = some ⟨y, a⟩ → ag y ∈ G → a = σ y) :
    SafeIn ag G ε σ s.target := by
  intro q hq hf hev
  cases s with
  | dec a =>
    rename_i y child
    refine h (.cons (.dec a) q) hq ?_ hev
    show ((!decide (ag y ∈ G) || decide (a = σ y)) && q.follows ag G σ) = true
    by_cases hy : ag y ∈ G
    · simp [hy, hs _ a rfl hy, hf]
    · simp [hy, hf]
  | amb i => exact h (.cons (.amb i) q) hq hf hev
  | chn i => exact h (.cons (.chn i) q) hq hf hev

theorem gammaT_eq_zero_of_safe {t : GTree S O ℚ} (ht : t.WF) (h : SafeIn ag G ε σ t) :
    gammaT ag G ε t = 0 :=
  le_antisymm ((pmin_le _ σ).trans ((pmin_le _ S.defaultProfile).trans
      ((rmin_le _ (Res.default t)).trans
        (like_eq_zero_of_safe ag G ε σ _ t _ h).le)))
    (gammaT_nonneg ag G ε ht)

end safe

/-! ### The data at a decision of the group on a path allowed by `σ` -/

section dec
variable {ag : OwnerMap S I} {G : Group I} {σ : Profile S} {T : GTree S O ℚ}

theorem gdec_data (q : Path T) (hq : q.follows ag G σ = true) {x : Σ p : Path T, Step p.subtree}
    (hx : x ∈ q.prefixes) (hG : x.1.subtree.isGdec ag G = true) :
    ∃ (y : S.Y) (a : S.Act y), x.2.actAt = some ⟨y, a⟩ ∧ x.1.subtree.label? = some y ∧
      ag y ∈ G ∧ a = σ y := by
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
  exact ⟨y, a, hs, hlab, hyG, Path.follows_prefix ag G σ q hq x hx hG y a hs⟩

end dec

/-! ### Strict causation -/

section rb0
variable (ε : Event O) [DecidablePred ε]

theorem certain_inEvent : ∀ {t : GTree S O ℚ}, t.certain ε = true → ∀ q : Path t,
    q.subtree.isOutcome = true → q.inEvent ε
  | .outcome o, h, .here, _ => ⟨o, rfl, of_decide_eq_true h⟩
  | .decision _ _, _, .here, hq => by simp [GTree.isOutcome] at hq
  | .ambiguity _ _, _, .here, hq => by simp [GTree.isOutcome] at hq
  | .chance _ _ _, _, .here, hq => by simp [GTree.isOutcome] at hq
  | .decision _ child, h, .cons (.dec a) q, hq => by
      simp only [GTree.certain, List.all_eq_true] at h
      exact certain_inEvent (h a (Ix.mem_elems _ a)) q hq
  | .ambiguity _ child, h, .cons (.amb i) q, hq => by
      simp only [GTree.certain, List.all_eq_true] at h
      exact certain_inEvent (h i (Ix.mem_elems _ i)) q hq
  | .chance _ _ child, h, .cons (.chn i) q, hq => by
      simp only [GTree.certain, List.all_eq_true] at h
      exact certain_inEvent (h i (Ix.mem_elems _ i)) q hq

/-- if a step on the path to an outcome makes the event certain, the outcome is in it -/
theorem inEvent_of_certain_prefix : ∀ {t : GTree S O ℚ} (q : Path t), q.subtree.isOutcome = true →
    ∀ x ∈ q.prefixes, x.2.target.certain ε = true → q.inEvent ε
  | _, .here, _, x, hx, _ => by simp [Path.prefixes] at hx
  | _, .cons s q, hq, x, hx, hc => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · exact certain_inEvent ε hc q hq
      · exact inEvent_of_certain_prefix q hq x' hx' hc

theorem Rb_clbodm_eq_zero_of_safe (ag : OwnerMap S I) (G : Group I) (σ : Profile S) {T : GTree S O ℚ}
    (hsafe : SafeIn ag G ε σ T) (q : Path T) (hq : q.subtree.isOutcome = true)
    (hf : q.follows ag G σ = true) : Rb_clbodm ag G ε T q = 0 := by
  unfold Rb_clbodm
  split_ifs with h
  · obtain ⟨x, hx, hx'⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true] at hx'
    exact absurd (inEvent_of_certain_prefix ε q hq x hx hx'.1.2) (hsafe q hq hf)
  · rfl

end rb0

/-- **strict causation has (NSR)** (even without complete information) -/
theorem clbodm_NSR : (clbodm ℚ).NSR := fun _ ag _ _ ε _ G _ σ hsafe q hq hf =>
  Rb_clbodm_eq_zero_of_safe ε ag G σ hsafe q hq hf

/-! ### Variant 1 -/

/-- a path sum whose terms at the group's decisions on the path vanish -/
theorem pathSum_eq_zero_of (ag : OwnerMap S I) (G : Group I) {T : GTree S O K}
    (Δ : (q : Path T) → Step q.subtree → K) {p : Path T}
    (hΔ : ∀ x ∈ p.prefixes, x.1.subtree.isGdec ag G = true → Δ x.1 x.2 = 0) :
    pathSum ag G T Δ p = 0 := by
  unfold pathSum
  refine List.sum_eq_zero ?_
  simp only [List.mem_map, forall_exists_index, and_imp]
  rintro _ x hx rfl
  split_ifs with h
  · exact hΔ x hx h
  · rfl

theorem Step.target_wf {t : GTree S O K} (ht : t.WF) (s : Step t) : s.target.WF := by
  exact ht.subtree (Path.cons s .here)

theorem Rb_lbods_eq_zero_of_safe (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    (σ : Profile S) {T : GTree S O ℚ} (hT : T.WF) (hsafe : SafeIn ag G ε σ T) (q : Path T)
    (hf : q.follows ag G σ = true) : Rb_lbods ag G ε T q = 0 := by
  refine pathSum_eq_zero_of ag G _ fun x hx hG => ?_
  obtain ⟨y, a, hs, -, -, ha⟩ := gdec_data q hf hx hG
  have hpf := Path.follows_of_mem_prefixes ag G σ q hf x hx
  have h1 := hsafe.sub ag G ε σ x.1 hpf
  have h2 := h1.target ag G ε σ x.2 fun y' a' hs' _ => by
    rw [hs] at hs'
    cases hs'
    exact ha
  have hwf := hT.subtree x.1
  unfold dgamma dgammaT
  rw [gammaT_eq_zero_of_safe ag G ε σ hwf h1,
    gammaT_eq_zero_of_safe ag G ε σ (Step.target_wf hwf x.2) h2]
  norm_num

/-- **variant 1 has (NSR)** (even without complete information) -/
theorem lbods_NSR : (lbods ℚ).NSR := fun _ ag _ hT ε _ G _ σ hsafe q _ hf =>
  Rb_lbods_eq_zero_of_safe ag G ε σ hT hsafe q hf

/-! ### Variants 2–4 under complete information -/

section ci
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] (σ : Profile S)
  {T : GTree S O ℚ}

/-- at a decision of the group on a path allowed by a safe `σ`, under complete information, the
class maximum of the likelihood under `σ` vanishes -/
theorem cmax_like_eq_zero (hT : T.WF) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1)
    (hsafe : SafeIn ag G ε σ T) {x : Path T} {y : S.Y} (hlab : x.subtree.label? = some y)
    (hyG : ag y ∈ G) (hpf : x.follows ag G σ = true) (τ : Profile S) (r : Res T) :
    cmax ownerInfo ag G T x (fun q => likeAt ag G ε σ τ T r q) = 0 := by
  have hU : UniqM (fun y => ag y ∈ G) T := UniqM.of_countLabel hci
  refine le_antisymm (cmax_le ownerInfo ag G fun q hq => ?_)
    (le_trans (likeAt_nonneg ag G ε σ τ hT r x) (self_le_cmax ownerInfo ag G x _))
  have hq' := (ownerInfo_mem_cls ag G hlab q).1 hq
  rw [hU y hyG q x hq' hlab, likeAt_eq_zero_of_safe ag G ε σ τ hsafe x hpf r]

theorem dmu_eq_zero_of_safe (hT : T.WF) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1)
    (hsafe : SafeIn ag G ε σ T) {x : Path T} {y : S.Y} {a : S.Act y} (s : Step x.subtree)
    (hs : s.actAt = some ⟨y, a⟩) (hlab : x.subtree.label? = some y) (hyG : ag y ∈ G)
    (ha : a = σ y) (hpf : x.follows ag G σ = true) : dmu ownerInfo ag G ε T x s = 0 := by
  refine le_antisymm ?_ (dmu_nonneg ownerInfo ag G ε x s)
  unfold dmu muAct
  rw [hs]
  have hlam : lam ownerInfo ag G ε T x σ ≤ 0 :=
    pmax_le fun τ => rmax_le fun r =>
      (cmax_like_eq_zero ag G ε σ hT hci hsafe hlab hyG hpf τ r).le
  have h1 : muActDec ownerInfo ag G ε T x y a ≤ 0 := by
    refine (pmin_le _ σ).trans ?_
    rw [ha, Function.update_eq_self]
    exact hlam
  linarith [mu_nonneg ownerInfo ag G ε hT x]

theorem rho_eq_zero_of_safe (hT : T.WF) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1)
    (hsafe : SafeIn ag G ε σ T) {x : Path T} {y : S.Y} {a : S.Act y} (s : Step x.subtree)
    (hs : s.actAt = some ⟨y, a⟩) (hlab : x.subtree.label? = some y) (hyG : ag y ∈ G)
    (ha : a = σ y) (hpf : x.follows ag G σ = true) : rho ownerInfo ag G ε T x s = 0 := by
  have hU : UniqM (fun y => ag y ∈ G) T := UniqM.of_countLabel hci
  refine le_antisymm ?_ (rho_nonneg ownerInfo ag G ε x s)
  unfold rho
  rw [hs]
  refine pmax_le fun τ => rmax_le fun r => cmax_le ownerInfo ag G fun q hq => ?_
  have hq' := (ownerInfo_mem_cls ag G hlab q).1 hq
  rw [hU y hyG q x hq' hlab]
  have h1 : (pmin fun σ' => likeAt ag G ε (Function.update σ' y a) τ T r x) ≤ 0 := by
    refine (pmin_le _ σ).trans ?_
    rw [ha, Function.update_eq_self, likeAt_eq_zero_of_safe ag G ε σ τ hsafe x hpf r]
  have h2 : 0 ≤ pmin fun σ' => likeAt ag G ε σ' τ T r x :=
    le_pmin fun σ' => likeAt_nonneg ag G ε σ' τ hT r x
  linarith

theorem drho_eq_zero_of_safe (hT : T.WF) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1)
    (hsafe : SafeIn ag G ε σ T) {x : Path T} {y : S.Y} {a : S.Act y} (s : Step x.subtree)
    (hs : s.actAt = some ⟨y, a⟩) (hlab : x.subtree.label? = some y) (hyG : ag y ∈ G)
    (ha : a = σ y) (hpf : x.follows ag G σ = true) : drho ownerInfo ag G ε T x s = 0 := by
  refine le_antisymm ?_ (drho_nonneg ownerInfo ag G ε x s)
  unfold drho
  rw [rho_eq_zero_of_safe ag G ε σ hT hci hsafe s hs hlab hyG ha hpf]
  linarith [rhoMin_nonneg ownerInfo ag G ε x]

/-- the three path sums vanish -/
theorem pathSum_eq_zero_of_safe (q : Path T)
    (hf : q.follows ag G σ = true) (Δ : (x : Path T) → Step x.subtree → ℚ)
    (hΔ : ∀ (x : Path T) {y : S.Y} {a : S.Act y} (s : Step x.subtree), s.actAt = some ⟨y, a⟩ →
      x.subtree.label? = some y → ag y ∈ G → a = σ y → x.follows ag G σ = true → Δ x s = 0) :
    pathSum ag G T Δ q = 0 := by
  refine pathSum_eq_zero_of ag G _ fun x hx hG => ?_
  obtain ⟨y, a, hs, hlab, hyG, ha⟩ := gdec_data q hf hx hG
  exact hΔ x.1 x.2 hs hlab hyG ha (Path.follows_of_mem_prefixes ag G σ q hf x hx)

end ci

/-- **variant 2 has (NSR)** -/
theorem quwods_NSR : (quwods (ownerInfos ℚ)).NSR := fun _ ag _ hT ε _ G hci σ hsafe q _ hf =>
  pathSum_eq_zero_of_safe ag G σ q hf _ fun _ _ _ s hs hlab hyG ha hpf =>
    dmu_eq_zero_of_safe ag G ε σ hT hci hsafe s hs hlab hyG ha hpf

/-- **variant 3 has (NSR)** -/
theorem odquws_NSR : (odquws (ownerInfos ℚ)).NSR := fun _ ag _ hT ε _ G hci σ hsafe q _ hf =>
  pathSum_eq_zero_of_safe ag G σ q hf _ fun _ _ _ s hs hlab hyG ha hpf =>
    rho_eq_zero_of_safe ag G ε σ hT hci hsafe s hs hlab hyG ha hpf

/-- **variant 4 has (NSR)** -/
theorem odquwns_NSR : (odquwns (ownerInfos ℚ)).NSR := fun _ ag _ hT ε _ G hci σ hsafe q _ hf =>
  pathSum_eq_zero_of_safe ag G σ q hf _ fun _ _ _ s hs hlab hyG ha hpf =>
    drho_eq_zero_of_safe ag G ε σ hT hci hsafe s hs hlab hyG ha hpf

end Responsibility
