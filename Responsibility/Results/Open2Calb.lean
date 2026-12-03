import Responsibility.Results.SweepSEQ

/-!
# Round 2: (CALb), (CALb⁰), (OPR), (MAR) for variants 1–4

At the root of a tree whose only decision node of the group is the root, the path sums of
variants 1–4 reduce to the root term (`pathSum_dec_noG`), and the information class of the root
is the root itself (`cmax_root`).

* **(CALb) for odquws** (`odquws_CALb`): the risk taken at the root is the (CALb) value, for every
  subtree without nodes of the group (the proof of `Rb_odrsuw_calb` without the reachability filter;
  `rhoDec_root`).  Prototype p✓ confirmed.
* **(CALb⁰) for lbods, quwods, odquwns** (`lbods_CALb0`, `quwods_CALb0`, `odquwns_CALb0`): with
  lotteries below the root, the guaranteed likelihood, the minimax likelihood and the minimal
  risk reduce to `lotP` and its minimum (`0` for the minimal risk).
* **(CALb) fails for lbods, quwods, odquwns** (`lbods_not_CALb`, `quwods_not_CALb`, `odquwns_not_CALb`,
  prototype p✗ confirmed): on `Examples.CalbAmb` (two actions, each leading to an ambiguity
  between the harmful and the safe outcome, in opposite order) the (CALb) value is `1` (the
  scenario in which the chosen action's ambiguity resolves to harm and the other's to safety);
  variants 1, 2 give `0` (guaranteed and minimax likelihoods are `0` resp. `1` for both
  actions), variant 4 gives `0` (both actions carry risk `1`, no excess).
* **(MAR)** for 1–4 (`lbods_MAR` … `odquwns_MAR`): (CALb⁰) and (SEQ) (`RF.CALb0_SEQ_MAR`;
  (SEQ) from `Results/SweepSEQ.lean`).  Prototype p✓ confirmed.
* **(OPR)** for 1–4 (`lbods_OPR` … `odquwns_OPR`): the backward half from (CALb⁰)
  (`RF.CALb0_oprB`); the forward half from the root value `max(p, q) − min(p, q)` of Fig. 1(c)
  (variants 1, 2, 4: maximum of the root terms; variant 3: the influence).  Prototype p✓
  confirmed.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

section root
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {y : S.Y} {child : S.Act y → GTree S O K}

theorem rmin_const' (t : GTree S O K) (c : K) : (rmin t fun _ => c) = c :=
  le_antisymm (rmin_le (fun _ => c) (Res.default t)) (le_rmin fun _ => le_rfl)

theorem pmax_act (y : S.Y) (g : S.Act y → K) :
    (pmax fun σ : Profile S => g (σ y)) = lmax g (S.act y).elems := by
  apply le_antisymm
  · exact pmax_le fun σ => le_lmax g (Ix.mem_elems _ (σ y))
  · obtain ⟨b, -, hb⟩ := exists_lmax_eq g (Ix.elems_ne_nil (S.act y))
    rw [hb]
    have := le_pmax (fun σ : Profile S => g (σ y)) (Function.update S.defaultProfile y b)
    simpa using this

/-- the information class of the root is the root -/
theorem cls_root (hy : ag y ∈ G) (hno : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G) :
    ∀ x ∈ (ownerInfo : InfoModel I S O K).cls (.decision y child) ag G .here, x = .here := by
  intro x hx
  have hx' := (ownerInfo_mem_cls ag G (p := (.here : Path (GTree.decision y child)))
    (y := y) rfl x).1 hx
  cases x with
  | here => rfl
  | cons s x =>
    cases s with
    | dec b => exact absurd hy (hno b y (GTree.mem_decLabels_of_label x hx'))

theorem cmax_root (hy : ag y ∈ G) (hno : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G)
    (f : Path (GTree.decision y child) → K) :
    cmax ownerInfo ag G (.decision y child) .here f = f .here := by
  unfold cmax
  have hmem := (ownerInfo : InfoModel I S O K).self_mem (.decision y child) ag G .here
  apply le_antisymm
  · exact lmax_le f (List.ne_nil_of_mem hmem) fun x hx => by rw [cls_root ag G hy hno x hx]
  · exact le_lmax f hmem

theorem like_root (hy : ag y ∈ G) (hno : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G)
    (σ τ : Profile S) (r : Res (GTree.decision y child)) :
    like ag G ε σ τ (.decision y child) r = wlike ε τ (child (σ y)) (r (σ y)) := by
  simp only [like]
  rw [ite_eq_left hy]
  exact like_eq_wlike_of_noG ag G ε _ τ _ (hno _) _

/-- the risk taken at the root is the (CALb) value -/
theorem rhoDec_root (hy : ag y ∈ G) (hno : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G)
    (a : S.Act y) :
    rhoDec ownerInfo ag G ε (.decision y child) .here y a =
      pmax fun τ => rmax (.decision y child) fun r =>
        wlike ε τ (child a) (r a) - lmin (fun b => wlike ε τ (child b) (r b)) (S.act y).elems := by
  unfold rhoDec
  refine pmax_congr fun τ => rmax_congr fun r => ?_
  rw [cmax_root ag G hy hno]
  have e1 : ∀ σ : Profile S, likeAt ag G ε (Function.update σ y a) τ (GTree.decision y child) r
      .here = wlike ε τ (child a) (r a) := by
    intro σ
    show like ag G ε _ τ (GTree.decision y child) r = _
    rw [like_root ag G ε hy hno, Function.update_self]
  have e2 : ∀ σ : Profile S, likeAt ag G ε σ τ (GTree.decision y child) r .here =
      wlike ε τ (child (σ y)) (r (σ y)) := fun σ => like_root ag G ε hy hno σ τ r
  rw [pmin_congr e1, pmin_congr e2, pmin_const', pmin_act y (fun b => wlike ε τ (child b) (r b))]

/-- and with lotteries below the root -/
theorem rhoDec_root_lot (hy : ag y ∈ G) (hlot : ∀ c, (child c).isLottery = true) (a : S.Act y) :
    rhoDec ownerInfo ag G ε (.decision y child) .here y a =
      lotP ε (child a) - lmin (fun b => lotP ε (child b)) (S.act y).elems := by
  have hno : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G := fun c z hz => by
    rw [GTree.decLabels_of_isLottery (hlot c)] at hz; cases hz
  rw [rhoDec_root ag G ε hy hno a]
  have e : ∀ (τ : Profile S) (r : Res (GTree.decision y child)),
      wlike ε τ (child a) (r a) - lmin (fun b => wlike ε τ (child b) (r b)) (S.act y).elems =
        lotP ε (child a) - lmin (fun b => lotP ε (child b)) (S.act y).elems := by
    intro τ r
    rw [wlike_lottery ε τ _ (hlot a)]
    congr 1
    exact lmin_congr _ fun b _ => wlike_lottery ε τ _ (hlot b) _
  rw [pmax_congr fun τ => rmax_congr fun r => e τ r, ForwardF.rmax_const, ForwardF.pmax_const]

theorem gammaT_lottery {t : GTree S O K} (h : t.isLottery = true) : gammaT ag G ε t = lotP ε t := by
  unfold gammaT
  have e : ∀ σ τ : Profile S, (rmin t fun r => like ag G ε σ τ t r) = lotP ε t := fun σ τ => by
    rw [rmin_congr fun r => like_lottery ag G ε σ τ h r, rmin_const']
  rw [pmin_congr fun σ => pmin_congr fun τ => e σ τ, pmin_const', pmin_const']

theorem gammaT_root (hy : ag y ∈ G) (hlot : ∀ c, (child c).isLottery = true) :
    gammaT ag G ε (.decision y child) = lmin (fun b => lotP ε (child b)) (S.act y).elems := by
  have hno : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G := fun c z hz => by
    rw [GTree.decLabels_of_isLottery (hlot c)] at hz; cases hz
  unfold gammaT
  have e : ∀ σ τ : Profile S, (rmin (.decision y child) fun r =>
      like ag G ε σ τ (.decision y child) r) = lotP ε (child (σ y)) := fun σ τ => by
    rw [rmin_congr fun r => (like_root ag G ε hy hno σ τ r).trans
      (wlike_lottery ε τ _ (hlot _) _), rmin_const']
  rw [pmin_congr fun σ => pmin_congr fun τ => e σ τ]
  rw [pmin_congr fun σ => pmin_const' (S := S) (lotP ε (child (σ y)))]
  exact pmin_act y fun b => lotP ε (child b)

theorem lam_root (hy : ag y ∈ G) (hlot : ∀ c, (child c).isLottery = true) (σ : Profile S) :
    lam ownerInfo ag G ε (.decision y child) .here σ = lotP ε (child (σ y)) := by
  have hno : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G := fun c z hz => by
    rw [GTree.decLabels_of_isLottery (hlot c)] at hz; cases hz
  unfold lam
  have e : ∀ τ (r : Res (GTree.decision y child)), cmax ownerInfo ag G (.decision y child) .here
      (fun q => likeAt ag G ε σ τ (.decision y child) r q) = lotP ε (child (σ y)) := fun τ r => by
    rw [cmax_root ag G hy hno]
    exact (like_root ag G ε hy hno σ τ r).trans (wlike_lottery ε τ _ (hlot _) _)
  rw [pmax_congr fun τ => rmax_congr fun r => e τ r, ForwardF.rmax_const, ForwardF.pmax_const]

/-- the root term of variant 1 -/
theorem dgamma_root (hy : ag y ∈ G) (hlot : ∀ c, (child c).isLottery = true) (a : S.Act y) :
    dgamma ag G ε (.decision y child) .here (.dec a) =
      lotP ε (child a) - lmin (fun b => lotP ε (child b)) (S.act y).elems := by
  show gammaT ag G ε (child a) - gammaT ag G ε (.decision y child) = _
  rw [gammaT_lottery ag G ε (hlot a), gammaT_root ag G ε hy hlot]

/-- the root term of variant 2 -/
theorem dmu_root (hy : ag y ∈ G) (hlot : ∀ c, (child c).isLottery = true) (a : S.Act y) :
    dmu ownerInfo ag G ε (.decision y child) .here (.dec a) =
      lotP ε (child a) - lmin (fun b => lotP ε (child b)) (S.act y).elems := by
  show muActDec ownerInfo ag G ε _ .here y a - mu ownerInfo ag G ε _ .here = _
  unfold muActDec mu
  rw [pmin_congr fun σ => lam_root ag G ε hy hlot _, pmin_congr fun σ => lam_root ag G ε hy hlot σ]
  simp only [Function.update_self]
  rw [pmin_const', pmin_act y fun b => lotP ε (child b)]

/-- the minimal risk at the root vanishes with lotteries below -/
theorem rhoMin_root (hy : ag y ∈ G) (hlot : ∀ c, (child c).isLottery = true) :
    rhoMin ownerInfo ag G ε (.decision y child) .here = 0 := by
  unfold rhoMin
  obtain ⟨b, -, hb⟩ := exists_lmin_eq (fun b => lotP ε (child b)) (Ix.elems_ne_nil (S.act y))
  apply le_antisymm
  · refine (lmin_le _ (Step.mem_all (Step.dec (y := y) (child := child) b))).trans (le_of_eq ?_)
    show rhoDec ownerInfo ag G ε _ .here y b = 0
    rw [rhoDec_root_lot ag G ε hy hlot b, hb, sub_self]
  · exact le_lmin _ (List.ne_nil_of_mem (Step.mem_all (Step.dec (y := y) (child := child) b)))
      fun s _ => rho_nonneg ownerInfo ag G ε (T := GTree.decision y child) .here s

end root

/-! ### (CALb) for variant 3, (CALb⁰) for variants 1, 2, 4 -/

theorem odquws_CALb : (odquws (ownerInfos K)).CALb := by
  intro I O _ S ag y child ε _ G _ hy hno a q _
  show pathSum ag G (.decision y child) (rho ownerInfo ag G ε (.decision y child)) (.cons (.dec a) q) = _
  rw [pathSum_dec_noG ag G _ a q (hno a), ite_eq_left hy]
  exact rhoDec_root ag G ε hy hno a

theorem odquws_CALb0 : (odquws (ownerInfos K)).CALb0 := RF.CALb_CALb0 _ odquws_CALb

theorem lbods_CALb0 : (lbods K).CALb0 := by
  intro I O _ S ag y child ε _ G _ hlot hy a q _
  have hno : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G := fun c z hz => by
    rw [GTree.decLabels_of_isLottery (hlot c)] at hz; cases hz
  show pathSum ag G (.decision y child) (dgamma ag G ε (.decision y child)) (.cons (.dec a) q) = _
  rw [pathSum_dec_noG ag G _ a q (hno a), ite_eq_left hy]
  exact dgamma_root ag G ε hy hlot a

theorem quwods_CALb0 : (quwods (ownerInfos K)).CALb0 := by
  intro I O _ S ag y child ε _ G _ hlot hy a q _
  have hno : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G := fun c z hz => by
    rw [GTree.decLabels_of_isLottery (hlot c)] at hz; cases hz
  show pathSum ag G (.decision y child) (dmu ownerInfo ag G ε (.decision y child)) (.cons (.dec a) q) = _
  rw [pathSum_dec_noG ag G _ a q (hno a), ite_eq_left hy]
  exact dmu_root ag G ε hy hlot a

theorem odquwns_CALb0 : (odquwns (ownerInfos K)).CALb0 := by
  intro I O _ S ag y child ε _ G _ hlot hy a q _
  have hno : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ G := fun c z hz => by
    rw [GTree.decLabels_of_isLottery (hlot c)] at hz; cases hz
  show pathSum ag G (.decision y child) (drho ownerInfo ag G ε (.decision y child)) (.cons (.dec a) q) = _
  rw [pathSum_dec_noG ag G _ a q (hno a), ite_eq_left hy]
  show rhoDec ownerInfo ag G ε _ .here y a - rhoMin ownerInfo ag G ε _ .here = _
  rw [rhoDec_root_lot ag G ε hy hlot a, rhoMin_root ag G ε hy hlot, sub_zero]

/-! ### (MAR) -/

theorem lbods_MAR : (lbods K).MAR := RF.CALb0_SEQ_MAR _ lbods_CALb0 lbods_SEQ
theorem quwods_MAR : (quwods (ownerInfos K)).MAR := RF.CALb0_SEQ_MAR _ quwods_CALb0 quwods_SEQ
theorem odquws_MAR : (odquws (ownerInfos K)).MAR := RF.CALb0_SEQ_MAR _ odquws_CALb0 odquws_SEQ
theorem odquwns_MAR : (odquwns (ownerInfos K)).MAR := RF.CALb0_SEQ_MAR _ odquwns_CALb0 odquwns_SEQ

/-! ### (OPR) -/

namespace RF

open Examples in
/-- (OPR) from (CALb⁰) and the forward value `max(p, q) − min(p, q)` at the root of Fig. 1(c) -/
theorem OPR_of_CALb0_fwd (R : RF K) (hC : R.CALb0)
    (hf : ∀ p q : K, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
      R.Rf MinProb.Sg MinProb.ag (MinProb.TK p q) MinProb.ε MinProb.G (MinProb.v1K p q) =
        max p q - min q p) : R.OPR := by
  intro p q p' q' hp hpq hq1 hc
  have hp' : 0 ≤ p' ∧ p' ≤ 1 ∧ 0 ≤ q' ∧ q' ≤ 1 ∧ p' < q' := by
    rcases hc with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨?_, R.CALb0_oprB hC p q p' q' hp hpq hq1 hc⟩
  rw [hf p q hp (by linarith) (by linarith) hq1, hf p' q' hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2.1,
    min_eq_right hpq.le, min_eq_right hp'.2.2.2.2.le, max_eq_right hpq.le,
    max_eq_right hp'.2.2.2.2.le]
  rcases hc with ⟨h1, -, rfl⟩ | ⟨-, h2, rfl⟩ <;> linarith

end RF

namespace Examples.MinProb

theorem steps (p q : K) : ∀ s ∈ Step.all (TK p q), s = .dec 0 ∨ s = .dec 1 := by
  intro s _
  cases s with
  | dec a => fin_cases a <;> [exact Or.inl rfl; exact Or.inr rfl]

theorem hG : ag 0 ∈ G := by simp [G, ag]

theorem lmin_AB (p q : K) :
    lmin (fun b => lotP ε (![GTree.chance (S := Sg) (.fin 1) ![1 - p, p]
      ![.outcome 2, .outcome 3], GTree.chance (.fin 1) ![1 - q, q] ![.outcome 4, .outcome 5]] b))
      (Sg.act 0).elems = min q p := by
  simp [lmin, Ix.elems, List.finRange, lotP_A p, lotP_B q]

theorem lmax_AB (p q : K) :
    lmax (fun b => lotP ε (![GTree.chance (S := Sg) (.fin 1) ![1 - p, p]
      ![.outcome 2, .outcome 3], GTree.chance (.fin 1) ![1 - q, q] ![.outcome 4, .outcome 5]] b))
      (Sg.act 0).elems = max q p := by
  simp [lmax, Ix.elems, List.finRange, lotP_A p, lotP_B q]

/-- a forward value that is the maximum of the root terms of the two actions -/
theorem fwd_of_terms {p q : K} (Δ : Step (TK p q) → K) (e0 : Δ (.dec 0) = p - min q p)
    (e1 : Δ (.dec 1) = q - min q p) : lmax Δ (Step.all (TK p q)) = max p q - min q p := by
  rw [ForwardF.lmax_pair Δ (steps p q) (Step.mem_all _) (Step.mem_all _), e0, e1,
    max_sub_sub_right]

end Examples.MinProb

namespace Examples.MinProb

/-- the two lotteries of Fig. 1(c) -/
abbrev C (p q : K) : Fin 2 → GTree Sg (Fin 6) K :=
  ![.chance (.fin 1) ![1 - p, p] ![.outcome 2, .outcome 3],
    .chance (.fin 1) ![1 - q, q] ![.outcome 4, .outcome 5]]

theorem lotP_C0 (p q : K) : lotP ε (C p q 0) = p := lotP_A p
theorem lotP_C1 (p q : K) : lotP ε (C p q 1) = q := lotP_B q
theorem lmin_C (p q : K) : lmin (fun b => lotP ε (C p q b)) (Sg.act 0).elems = min q p := lmin_AB p q
theorem lmax_C (p q : K) : lmax (fun b => lotP ε (C p q b)) (Sg.act 0).elems = max q p := lmax_AB p q
theorem hnoC (p q : K) : ∀ c, ∀ z ∈ (C p q c).decLabels, ag z ∉ G := fun c z hz => by
  rw [GTree.decLabels_of_isLottery (isLottery_child p q c)] at hz; cases hz

/-- the root term of each action is `lotP − min` -/
theorem terms_eq (p q : K) (Δ : Step (TK p q) → K)
    (h : ∀ a : Fin 2, Δ (.dec a) = lotP ε (C p q a) - lmin (fun b => lotP ε (C p q b)) (Sg.act 0).elems) :
    lmax Δ (Step.all (TK p q)) = max p q - min q p := by
  refine fwd_of_terms Δ ?_ ?_
  · rw [h 0, lotP_C0, lmin_C]
  · rw [h 1, lotP_C1, lmin_C]

end Examples.MinProb

open Examples in
theorem lbods_OPR : (lbods K).OPR := by
  refine RF.OPR_of_CALb0_fwd _ lbods_CALb0 fun p q _ _ _ _ => ?_
  show Rf_lbods MinProb.ag MinProb.G MinProb.ε (MinProb.TK p q) .here = _
  unfold Rf_lbods stepMax
  exact MinProb.terms_eq p q _ fun a =>
    dgamma_root (S := MinProb.Sg) (y := 0) (child := MinProb.C p q) _ _ _ MinProb.hG
      (MinProb.isLottery_child p q) a

open Examples in
theorem quwods_OPR : (quwods (ownerInfos K)).OPR := by
  refine RF.OPR_of_CALb0_fwd _ quwods_CALb0 fun p q _ _ _ _ => ?_
  show Rf_quwods ownerInfo MinProb.ag MinProb.G MinProb.ε (MinProb.TK p q) .here = _
  unfold Rf_quwods stepMax
  exact MinProb.terms_eq p q _ fun a =>
    dmu_root (S := MinProb.Sg) (y := 0) (child := MinProb.C p q) _ _ _ MinProb.hG
      (MinProb.isLottery_child p q) a

open Examples in
theorem odquwns_OPR : (odquwns (ownerInfos K)).OPR := by
  refine RF.OPR_of_CALb0_fwd _ odquwns_CALb0 fun p q _ _ _ _ => ?_
  show Rf_odquwns ownerInfo MinProb.ag MinProb.G MinProb.ε (MinProb.TK p q) .here = _
  unfold Rf_odquwns stepMax
  refine MinProb.terms_eq p q _ fun a => ?_
  have h1 : rhoDec ownerInfo MinProb.ag MinProb.G MinProb.ε (MinProb.TK p q) .here 0 a =
      lotP MinProb.ε (MinProb.C p q a) -
        lmin (fun b => lotP MinProb.ε (MinProb.C p q b)) (MinProb.Sg.act 0).elems :=
    rhoDec_root_lot (S := MinProb.Sg) (y := 0) (child := MinProb.C p q) _ _ _ MinProb.hG
      (MinProb.isLottery_child p q) a
  have h2 : rhoMin ownerInfo MinProb.ag MinProb.G MinProb.ε (MinProb.TK p q) .here = 0 :=
    rhoMin_root (S := MinProb.Sg) (y := 0) (child := MinProb.C p q) _ _ _ MinProb.hG
      (MinProb.isLottery_child p q)
  show rhoDec ownerInfo MinProb.ag MinProb.G MinProb.ε _ .here 0 a -
    rhoMin ownerInfo MinProb.ag MinProb.G MinProb.ε _ .here = _
  rw [h1, h2, sub_zero]

open Examples in
theorem odquws_OPR : (odquws (ownerInfos K)).OPR := by
  refine RF.OPR_of_CALb0_fwd _ odquws_CALb0 fun p q _ _ _ _ => ?_
  show influence ownerInfo MinProb.ag MinProb.G MinProb.ε (MinProb.TK p q) .here = _
  unfold influence
  have e : ∀ τ (r : Res (MinProb.TK p q)), cmax ownerInfo MinProb.ag MinProb.G (MinProb.TK p q) .here
      (fun x => (pmax fun σ => likeAt MinProb.ag MinProb.G MinProb.ε σ τ (MinProb.TK p q) r x) -
        pmin fun σ => likeAt MinProb.ag MinProb.G MinProb.ε σ τ (MinProb.TK p q) r x) =
      max q p - min q p := by
    intro τ r
    have hc : cmax ownerInfo MinProb.ag MinProb.G (MinProb.TK p q) .here
        (fun x => (pmax fun σ => likeAt MinProb.ag MinProb.G MinProb.ε σ τ (MinProb.TK p q) r x) -
          pmin fun σ => likeAt MinProb.ag MinProb.G MinProb.ε σ τ (MinProb.TK p q) r x) =
        (pmax fun σ => likeAt MinProb.ag MinProb.G MinProb.ε σ τ (MinProb.TK p q) r .here) -
          pmin fun σ => likeAt MinProb.ag MinProb.G MinProb.ε σ τ (MinProb.TK p q) r .here :=
      cmax_root (S := MinProb.Sg) (y := 0) (child := MinProb.C p q) MinProb.ag MinProb.G
        MinProb.hG (MinProb.hnoC p q) _
    have e1 : ∀ σ : Profile MinProb.Sg,
        likeAt MinProb.ag MinProb.G MinProb.ε σ τ (MinProb.TK p q) r .here =
          lotP MinProb.ε (MinProb.C p q (σ 0)) :=
      fun σ => (like_root (S := MinProb.Sg) (y := 0) (child := MinProb.C p q) MinProb.ag
        MinProb.G MinProb.ε MinProb.hG (MinProb.hnoC p q) σ τ r).trans
        (wlike_lottery MinProb.ε τ _ (MinProb.isLottery_child p q _) _)
    rw [hc, pmax_congr e1, pmin_congr e1, pmax_act (S := MinProb.Sg) 0 (fun b => lotP MinProb.ε (MinProb.C p q b)),
      pmin_act (S := MinProb.Sg) 0 (fun b => lotP MinProb.ε (MinProb.C p q b)), MinProb.lmax_C, MinProb.lmin_C]
  rw [pmax_congr fun τ => rmax_congr fun r => e τ r, ForwardF.rmax_const, ForwardF.pmax_const,
    max_comm]

/-! ### (CALb) fails for variants 1, 2, 4 -/

namespace Examples.CalbAmb

/-- one label, two actions -/
abbrev Sg : Sig := { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Unit := fun _ => ()
def ε : Fin 2 → Prop := fun o => o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))

/-- action `0`: ambiguity (harm, safe); action `1`: ambiguity (safe, harm) -/
def child : Fin 2 → GTree Sg (Fin 2) ℚ :=
  ![.ambiguity (.fin 1) ![.outcome 1, .outcome 0], .ambiguity (.fin 1) ![.outcome 0, .outcome 1]]

abbrev T : GTree Sg (Fin 2) ℚ := .decision 0 child

/-- the harmful outcome after action `0` -/
def q : Path (child 0) := .cons (.amb 0) .here

theorem wf : T.WF := by decide +kernel

theorem calbVal : (pmax fun τ => rmax T fun r =>
    wlike ε τ (child 0) (r 0) - lmin (fun b => wlike ε τ (child b) (r b)) (Sg.act 0).elems) = 1 := by
  decide +kernel

theorem Rb_lbods_v : (lbods ℚ).Rb Sg ag T ε {()} (.cons (.dec 0) q) = 0 := by decide +kernel
theorem Rb_quwods_v : (quwods (ownerInfos ℚ)).Rb Sg ag T ε {()} (.cons (.dec 0) q) = 0 := by decide +kernel
theorem Rb_odquws_v : (odquws (ownerInfos ℚ)).Rb Sg ag T ε {()} (.cons (.dec 0) q) = 1 := by decide +kernel
theorem Rb_odquwns_v : (odquwns (ownerInfos ℚ)).Rb Sg ag T ε {()} (.cons (.dec 0) q) = 0 := by decide +kernel

theorem noG : ∀ c, ∀ z ∈ (child c).decLabels, ag z ∉ ({()} : Finset Unit) := by decide

theorem not_CALb (R : RF ℚ) (h0 : R.Rb Sg ag T ε {()} (.cons (.dec 0) q) = 0) : ¬ R.CALb := by
  intro hC
  have e := hC Sg ag 0 child ε {()} wf (Finset.mem_singleton_self _) noG 0 q rfl
  rw [h0, calbVal] at e
  norm_num at e

end Examples.CalbAmb

-- `lbods_not_CALb`: stated over every ordered field in `Results/ClaimsK.lean`

-- `quwods_not_CALb`: stated over every ordered field in `Results/ClaimsK.lean`

-- `odquwns_not_CALb`: stated over every ordered field in `Results/ClaimsK.lean`

end Responsibility
