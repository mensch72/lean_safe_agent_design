import Responsibility.Results.OrbitA3

/-!
# Orbit maxima: (BIL) by simulation (variants 10 and 10h)

(BIL) compares backward responsibility at two outcomes reached through the same decision
nodes with the same choices.  The moves do not keep this relation (pulling an ambiguity node
before a decision node copies the node, and the two outcomes then pass different copies), but
they keep a weaker one: the two outcomes take the same (label, action) pairs, up to labels with
a single action (`BILRel`, entries compared by `NSEq`).  Variants 6 and 6h depend on an outcome
only through these pairs (`RF.BILs`, `odrsuw_BILs`, `odrspuw_BILs`): their path sums count, at each
decision of the group, a risk that depends on the label and the action only (the class of a
node is its information set), and vanishes when the label has a single action.

* (IND), (IATdec), (IATchn) and a deletion map the histories of the new tree onto those of the
  old one by a `flatMap` (`Results/OrbitA2.lean`); the relation travels back along it
  (`nsEq_flatMap`) and forward when the map reflects entries (`nsEq_of_flatMap`);
* (IST) only adds entries with a single action;
* a renaming maps the histories entrywise (`TIso.decHist_back`), which keeps and reflects the
  relation (`nsEq_map_iff`).

Hence `RF.subself_BILs`, `odrsuw_h_BIL`, `odrspuw_h_BIL`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
section ns
variable {S : Sig}

/-- an entry whose label has another action -/
def NS (x : Σ y : S.Y, S.Act y) : Prop := ∃ b : S.Act x.1, b ≠ x.2

/-- two lists with the same entries up to labels with a single action -/
def NSEq (l₁ l₂ : List (Σ y : S.Y, S.Act y)) : Prop := ∀ x, NS x → (x ∈ l₁ ↔ x ∈ l₂)

theorem NSEq.symm {l₁ l₂ : List (Σ y : S.Y, S.Act y)} (h : NSEq l₁ l₂) : NSEq l₂ l₁ :=
  fun x hx => (h x hx).symm

theorem not_NS_iff {x : Σ y : S.Y, S.Act y} : ¬ NS x ↔ ∀ b : S.Act x.1, b = x.2 := by
  simp [NS]

end ns

section transfer
variable {S S' : Sig}

/-- the relation travels along a `flatMap` that keeps single-action entries single -/
theorem nsEq_flatMap (F : (Σ y : S'.Y, S'.Act y) → List (Σ y : S.Y, S.Act y))
    (hF : ∀ x', ¬ NS x' → ∀ x ∈ F x', ¬ NS x) {l₁ l₂ : List (Σ y : S'.Y, S'.Act y)}
    (h : NSEq l₁ l₂) : NSEq (l₁.flatMap F) (l₂.flatMap F) := by
  intro x hx
  constructor
  · intro hm
    obtain ⟨x', hx', hxF⟩ := List.mem_flatMap.1 hm
    have hns : NS x' := by
      by_contra hn
      exact hF x' hn x hxF hx
    exact List.mem_flatMap.2 ⟨x', (h x' hns).1 hx', hxF⟩
  · intro hm
    obtain ⟨x', hx', hxF⟩ := List.mem_flatMap.1 hm
    have hns : NS x' := by
      by_contra hn
      exact hF x' hn x hxF hx
    exact List.mem_flatMap.2 ⟨x', (h x' hns).2 hx', hxF⟩

/-- the relation travels back along a `flatMap` that reflects entries -/
theorem nsEq_of_flatMap (F : (Σ y : S'.Y, S'.Act y) → List (Σ y : S.Y, S.Act y))
    (Adm : (Σ y : S'.Y, S'.Act y) → Prop)
    (hF : ∀ x', NS x' → Adm x' → ∃ x ∈ F x', NS x ∧ ∀ x'', Adm x'' → x ∈ F x'' → x'' = x')
    {l₁ l₂ : List (Σ y : S'.Y, S'.Act y)} (ha₁ : ∀ x ∈ l₁, Adm x) (ha₂ : ∀ x ∈ l₂, Adm x)
    (h : NSEq (l₁.flatMap F) (l₂.flatMap F)) : NSEq l₁ l₂ := by
  have key : ∀ {l l' : List (Σ y : S'.Y, S'.Act y)}, (∀ x ∈ l', Adm x) →
      NSEq (l.flatMap F) (l'.flatMap F) → ∀ x', NS x' → Adm x' → x' ∈ l → x' ∈ l' := by
    intro l l' ha' h x' hns hadm hx'
    obtain ⟨x, hxF, hxns, huniq⟩ := hF x' hns hadm
    obtain ⟨x'', hx'', hxF''⟩ := List.mem_flatMap.1 ((h x hxns).1 (List.mem_flatMap.2 ⟨x', hx', hxF⟩))
    rw [← huniq x'' (ha' x'' hx'') hxF'']
    exact hx''
  intro x' hns
  constructor
  · exact fun hx' => key ha₂ h x' hns (ha₁ x' hx') hx'
  · exact fun hx' => key ha₁ h.symm x' hns (ha₂ x' hx') hx'

end transfer

section isoNS
variable {S S' : Sig}

theorem NS_map_iff (φ : SigHom S S') {x : Σ y : S.Y, S.Act y} :
    NS (⟨φ.f x.1, φ.act x.2⟩ : Σ y : S'.Y, S'.Act y) ↔ NS x := by
  rcases x with ⟨y, a⟩
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨φ.actBack b, fun e => hb (by rw [← e]; exact (φ.act_actBack b).symm)⟩
  · rintro ⟨b, hb⟩
    exact ⟨φ.act b, fun e => hb ((φ.e y).injective e)⟩

theorem entry_map_inj (φ : SigHom S S') (hf : Function.Injective φ.f) {x z : Σ y : S.Y, S.Act y}
    (e : (⟨φ.f x.1, φ.act x.2⟩ : Σ y : S'.Y, S'.Act y) = ⟨φ.f z.1, φ.act z.2⟩) : x = z := by
  rcases x with ⟨x1, x2⟩
  rcases z with ⟨z1, z2⟩
  simp only [Sigma.mk.inj_iff] at e
  obtain ⟨e1, e2⟩ := e
  obtain rfl := hf e1
  have : φ.act x2 = φ.act z2 := eq_of_heq e2
  rw [(φ.e x1).injective this]

/-- the relation is reflected and preserved by a renaming of the entries -/
theorem nsEq_map_iff (φ : SigHom S S') (hf : Function.Injective φ.f)
    {l₁ l₂ : List (Σ y : S.Y, S.Act y)} :
    NSEq (l₁.map fun x => (⟨φ.f x.1, φ.act x.2⟩ : Σ y : S'.Y, S'.Act y))
      (l₂.map fun x => ⟨φ.f x.1, φ.act x.2⟩) ↔ NSEq l₁ l₂ := by
  constructor
  · intro h z hz
    have key : ∀ {l l' : List (Σ y : S.Y, S.Act y)},
        ((⟨φ.f z.1, φ.act z.2⟩ : Σ y : S'.Y, S'.Act y) ∈ l.map (fun x => ⟨φ.f x.1, φ.act x.2⟩) →
          (⟨φ.f z.1, φ.act z.2⟩ : Σ y : S'.Y, S'.Act y) ∈ l'.map (fun x => ⟨φ.f x.1, φ.act x.2⟩)) →
        z ∈ l → z ∈ l' := by
      intro l l' himp hm
      obtain ⟨z', hz', e⟩ := List.mem_map.1 (himp (List.mem_map_of_mem hm))
      rw [← entry_map_inj φ hf e]; exact hz'
    exact ⟨key (h _ ((NS_map_iff φ).2 hz)).1, key (h _ ((NS_map_iff φ).2 hz)).2⟩
  · intro h x' hx'
    constructor
    · intro hm
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
      exact List.mem_map_of_mem ((h z ((NS_map_iff φ).1 hx')).1 hz)
    · intro hm
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hm
      exact List.mem_map_of_mem ((h z ((NS_map_iff φ).1 hx')).2 hz)

end isoNS

/-! ### Decision histories from prefixes, and path sums over them -/

section sums
variable {S : Sig} {O : Type}

theorem Path.decHist_eq_filterMap :
    ∀ {t : GTree S O K} (o : Path t), o.decHist = o.prefixes.filterMap fun x => x.2.actAt
  | _, .here => rfl
  | .decision _ _, .cons (.dec a) q => by
      rw [Path.prefixes, List.filterMap_cons, List.filterMap_map]
      exact congrArg _ (Path.decHist_eq_filterMap q)
  | .ambiguity _ _, .cons (.amb _) q => by
      rw [Path.prefixes, List.filterMap_cons, List.filterMap_map]
      exact Path.decHist_eq_filterMap q
  | .chance _ _ _, .cons (.chn _) q => by
      rw [Path.prefixes, List.filterMap_cons, List.filterMap_map]
      exact Path.decHist_eq_filterMap q

theorem Path.decHist_eq_of_decPrefixes {t : GTree S O K} {o₁ o₂ : Path t}
    (h : o₁.decPrefixes = o₂.decPrefixes) : o₁.decHist = o₂.decHist := by
  have e : ∀ o : Path t, o.decHist = o.decPrefixes.filterMap fun x => x.2.actAt := by
    intro o
    rw [Path.decHist_eq_filterMap, Path.decPrefixes, List.filterMap_filter]
    refine List.filterMap_congr fun x _ => ?_
    cases hd : x.1.subtree.isDecision
    · have : x.2.actAt = none := by
        cases hs : x.2.actAt with
        | none => rfl
        | some e =>
          have := GTree.isDecision_of_label (Step.label_of_actAt x.2 hs)
          rw [hd] at this
          cases this
      simp [this]
    · simp
  rw [e o₁, e o₂, h]

theorem list_sum_filterMap {α β : Type} (l : List α) (f : α → Option β) (H : α → K) (g : β → K)
    (h1 : ∀ x ∈ l, ∀ e, f x = some e → H x = g e) (h2 : ∀ x ∈ l, f x = none → H x = 0) :
    (l.map H).sum = ((l.filterMap f).map g).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have ih' := ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      (fun y hy => h2 y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons, List.sum_cons, List.filterMap_cons]
    cases hf : f x with
    | none => rw [h2 x List.mem_cons_self hf, zero_add, ih']
    | some e => rw [List.map_cons, List.sum_cons, h1 x List.mem_cons_self e hf, ih']

theorem decHist_nodup : ∀ {t : GTree S O K}, t.WF → ∀ o : Path t, o.decHist.Nodup
  | _, _, .here => List.nodup_nil
  | .decision y child, hT, .cons (.dec a) q => by
      refine List.nodup_cons.2 ⟨fun hm => ?_, decHist_nodup (hT.decision a) q⟩
      exact countLabel_ne_zero_of_mem_decHist hm (hT.countLabel_child a)
  | .ambiguity _ _, hT, .cons (.amb i) q => decHist_nodup (hT.ambiguity i) q
  | .chance _ _ _, hT, .cons (.chn i) q => decHist_nodup (hT.chance.2.2 i) q

/-- sums over two duplicate-free lists with the same entries up to single-action ones agree,
for a function vanishing on single-action entries -/
theorem sum_eq_of_NSEq (g : (Σ y : S.Y, S.Act y) → K) (hg : ∀ x, ¬ NS x → g x = 0)
    {l₁ l₂ : List (Σ y : S.Y, S.Act y)} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (h : NSEq l₁ l₂) :
    (l₁.map g).sum = (l₂.map g).sum := by
  classical
  have e : ∀ l : List (Σ y : S.Y, S.Act y), (l.map g).sum = ((l.filter fun x => decide (NS x)).map g).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      by_cases hx : NS x
      · simp [hx, ih]
      · simp [hx, ih, hg x hx]
  rw [e l₁, e l₂]
  refine List.Perm.sum_eq (List.Perm.map g ?_)
  refine (List.perm_ext_iff_of_nodup (h₁.filter _) (h₂.filter _)).2 fun x => ?_
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · exact fun ⟨hm, hx⟩ => ⟨(h x hx).1 hm, hx⟩
  · exact fun ⟨hm, hx⟩ => ⟨(h x hx).2 hm, hx⟩

end sums

namespace RF

/-- (BIL), strong form: backward responsibility depends on an outcome only through its
(label, action) pairs with labels of more than one action -/
def BILs (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (o₁ o₂ : Path T),
    o₁.subtree.isOutcome = true → o₂.subtree.isOutcome = true → NSEq o₁.decHist o₂.decHist →
      R.Rb S ag T ε G o₁ = R.Rb S ag T ε G o₂

theorem BIL_of_BILs {R : RF K} (h : R.BILs) : R.BIL := by
  intro I O _ S ag T hT ε _ G p q hp hq hpq
  have e := Path.decHist_eq_of_decPrefixes hpq
  exact h S ag T hT ε G p q hp hq (fun x _ => by rw [e])

end RF

/-! ### Variants 6 and 6h -/

section base
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

/-- a path sum whose terms depend on the step's (label, action) only is a sum over the
history -/
theorem pathSum_eq_decHist (ag : OwnerMap S I) (G : Group I) {T : GTree S O K}
    (Δ : (q : Path T) → Step q.subtree → K) (g : (Σ y : S.Y, S.Act y) → K)
    (h1 : ∀ (q : Path T) (s : Step q.subtree) (e : Σ y : S.Y, S.Act y), s.actAt = some e →
      (if q.subtree.isGdec ag G then Δ q s else 0) = g e)
    (o : Path T) : pathSum ag G T Δ o = (o.decHist.map g).sum := by
  unfold pathSum
  rw [Path.decHist_eq_filterMap]
  refine list_sum_filterMap _ _ _ g (fun x _ e he => h1 x.1 x.2 e he) (fun x _ he => ?_)
  have : x.1.subtree.isGdec ag G = false := by
    cases hg : x.1.subtree.isGdec ag G
    · rfl
    · obtain ⟨y, a, hs⟩ := Step.exists_actAt_of_isGdec hg x.2
      rw [he] at hs
      cases hs
  simp [this]

theorem riskZ_odrsuw_Dec_single (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    {T : GTree S O K} (τ : Profile S) (r : Res T) (p : Path T) (y : S.Y) (a : S.Act y)
    (hs : ∀ b : S.Act y, b = a) : riskZ_odrsuw_Dec ownerInfo ag G ε τ r p y a = 0 := by
  unfold riskZ_odrsuw_Dec
  have e : ∀ σ : Profile S, Function.update σ y a = σ := fun σ =>
    Function.update_eq_self_iff.2 (hs (σ y)).symm
  simp only [e, sub_self]
  exact le_antisymm (lmax_le' _ le_rfl fun _ _ => le_rfl) (lmax_nonneg' _ fun _ _ => le_rfl)

theorem riskZ_odrspuw_Dec_single (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
    {T : GTree S O K} (τ : Profile S) (r : Res T) (π : Profile S) (p : Path T) (y : S.Y)
    (a : S.Act y) (hs : ∀ b : S.Act y, b = a) :
    riskZ_odrspuw_Dec (ag := ag) (G := G) (ε := ε) τ r π p y a = 0 := by
  unfold riskZ_odrspuw_Dec
  have e : ∀ σ : Profile S, Function.update σ y a = σ := fun σ =>
    Function.update_eq_self_iff.2 (hs (σ y)).symm
  simp only [e, sub_self]
  split_ifs
  · exact le_antisymm (lmax_le' _ le_rfl fun _ _ => le_rfl) (lmax_nonneg' _ fun _ _ => le_rfl)
  · rfl

open Classical in
theorem odrsuw_BILs : (odrsuw (ownerInfos K)).BILs := by
  intro I O _ S ag T hT ε _ G o₁ o₂ _ _ hns
  show Rb_odrsuw ownerInfo ag G ε T o₁ = Rb_odrsuw ownerInfo ag G ε T o₂
  unfold Rb_odrsuw
  refine pmax_congr fun τ => rmax_congr fun r => ?_
  let g : (Σ y : S.Y, S.Act y) → K := fun x =>
    if h : ∃ p : Path T, p.subtree.label? = some x.1 then
      (if ag x.1 ∈ G then riskZ_odrsuw_Dec ownerInfo ag G ε τ r h.choose x.1 x.2 else 0) else 0
  have h1 : ∀ (q : Path T) (s : Step q.subtree) (e : Σ y : S.Y, S.Act y), s.actAt = some e →
      (if q.subtree.isGdec ag G then riskZ_odrsuw ownerInfo ag G ε T τ r q s else 0) = g e := by
    intro q s e hs
    obtain ⟨y, a⟩ := e
    have hl := Step.label_of_actAt s hs
    have hex : ∃ p : Path T, p.subtree.label? = some y := ⟨q, hl⟩
    have hgd : q.subtree.isGdec ag G = decide (ag y ∈ G) := by
      revert hl
      generalize q.subtree = t
      intro hl
      cases t <;> simp_all [GTree.label?, GTree.isGdec]
    simp only [g, hex, dite_true, hgd, decide_eq_true_eq]
    split_ifs
    · rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r q s hs]
      exact riskZ_odrsuw_Dec_ownerInfo_congr ag G ε hl hex.choose_spec τ r y a
    · rfl
  have hg : ∀ x, ¬ NS x → g x = 0 := by
    intro x hx
    simp only [g]
    split_ifs
    · exact riskZ_odrsuw_Dec_single ag G ε τ r _ x.1 x.2 (not_NS_iff.1 hx)
    · rfl
    · rfl
  rw [pathSum_eq_decHist ag G _ g h1 o₁, pathSum_eq_decHist ag G _ g h1 o₂]
  exact sum_eq_of_NSEq g hg (decHist_nodup hT o₁) (decHist_nodup hT o₂) hns

open Classical in
theorem odrspuw_BILs : (odrspuw (ownerInfos K)).BILs := by
  intro I O _ S ag T hT ε _ G o₁ o₂ _ _ hns
  show Rb_odrspuw ownerInfo ag G ε T o₁ = Rb_odrspuw ownerInfo ag G ε T o₂
  unfold Rb_odrspuw
  refine pmax_congr fun τ => rmax_congr fun r => pmax_congr fun π => ?_
  let g : (Σ y : S.Y, S.Act y) → K := fun x =>
    if h : ∃ p : Path T, p.subtree.label? = some x.1 then
      (if ag x.1 ∈ G then riskZ_odrspuw_Dec (ag := ag) (G := G) (ε := ε) τ r π h.choose x.1 x.2 else 0)
    else 0
  have h1 : ∀ (q : Path T) (s : Step q.subtree) (e : Σ y : S.Y, S.Act y), s.actAt = some e →
      (if q.subtree.isGdec ag G then riskZ_odrspuw ownerInfo ag G ε T τ r π q s else 0) = g e := by
    intro q s e hs
    obtain ⟨y, a⟩ := e
    have hl := Step.label_of_actAt s hs
    have hex : ∃ p : Path T, p.subtree.label? = some y := ⟨q, hl⟩
    have hgd : q.subtree.isGdec ag G = decide (ag y ∈ G) := by
      revert hl
      generalize q.subtree = t
      intro hl
      cases t <;> simp_all [GTree.label?, GTree.isGdec]
    simp only [g, hex, dite_true, hgd, decide_eq_true_eq]
    split_ifs
    · rw [riskZ_odrspuw_eq_dec τ r π q s hs]
      exact riskZ_odrspuw_Dec_ownerInfo_congr ag G ε hl hex.choose_spec τ r π y a
    · rfl
  have hg : ∀ x, ¬ NS x → g x = 0 := by
    intro x hx
    simp only [g]
    split_ifs
    · exact riskZ_odrspuw_Dec_single ag G ε τ r π _ x.1 x.2 (not_NS_iff.1 hx)
    · rfl
    · rfl
  rw [pathSum_eq_decHist ag G _ g h1 o₁, pathSum_eq_decHist ag G _ g h1 o₂]
  exact sum_eq_of_NSEq g hg (decHist_nodup hT o₁) (decHist_nodup hT o₂) hns

end base

/-! ### Facts about the history maps -/

section maps
variable {S : Sig} {O : Type}

theorem Path.mem_decHist_cons {t : GTree S O K} (s : Step t) (p : Path s.target)
    {x : Σ y : S.Y, S.Act y} (h : x ∈ p.decHist) : x ∈ (Path.cons s p).decHist := by
  cases s with
  | dec a => exact List.mem_cons_of_mem _ h
  | amb i => exact h
  | chn i => exact h

/-- an outcome below a decision node takes some action there -/
theorem Path.exists_entry_append :
    ∀ {t : GTree S O K} (q : Path t) (r : Path q.subtree) {y : S.Y}, q.subtree.label? = some y →
      r.subtree.isOutcome = true → ∃ a : S.Act y, (⟨y, a⟩ : Σ z : S.Y, S.Act z) ∈ (q.append r).decHist
  | .outcome _, .here, _, _, hl, _ => by simp [GTree.label?] at hl
  | .ambiguity _ _, .here, _, _, hl, _ => by simp [GTree.label?] at hl
  | .chance _ _ _, .here, _, _, hl, _ => by simp [GTree.label?] at hl
  | .decision y' child, .here, .here, _, _, ho => by simp [GTree.isOutcome] at ho
  | .decision y' child, .here, .cons (.dec a) r', y, hl, _ => by
      simp only [Path.subtree_here, GTree.label?, Option.some.injEq] at hl
      subst hl
      exact ⟨a, List.mem_cons_self⟩
  | _, .cons s q', r, y, hl, ho => by
      obtain ⟨a, ha⟩ := Path.exists_entry_append q' r hl ho
      exact ⟨a, Path.mem_decHist_cons s _ ha⟩

end maps

section INDmaps
variable {S : Sig} {O : Type} {y' : S.Y} {ι : Ix}

theorem IND.NS_none (j : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Act none) :
    NS (⟨none, j⟩ : Σ z : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y,
      ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Act z) := by
  cases j with
  | inl c => exact ⟨.inr ι.default, fun h => Sum.inr_ne_inl h⟩
  | inr i => exact ⟨.inl (S.act y').default, fun h => Sum.inl_ne_inr h⟩

theorem IND.F_resp (x' : Σ z : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y,
      ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Act z) (hx' : ¬ NS x') :
    ∀ x ∈ IND.F y' ι x', ¬ NS x := by
  rcases x' with ⟨_ | z, b⟩
  · exact absurd (IND.NS_none b) hx'
  · intro x hx
    rw [IND.F_some, List.mem_singleton] at hx
    subst hx
    exact hx'

/-- the entries of the new tree that are not old labels of the merged nodes -/
def IND.Adm (y' : S.Y) (ι : Ix) (x' : Σ z : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y,
    ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Act z) : Prop :=
  x'.1 ≠ some none ∧ x'.1 ≠ some (some y')

theorem IND.F_reflect (x' : Σ z : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y,
      ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Act z) (_ : NS x') (hadm : IND.Adm y' ι x') :
    ∃ x ∈ IND.F y' ι x', NS x ∧ ∀ x'', IND.Adm y' ι x'' → x ∈ IND.F y' ι x'' → x'' = x' := by
  rcases x' with ⟨_ | z, b⟩
  · cases b with
    | inl c =>
      by_cases hc : NS (⟨some y', c⟩ : Σ z : (S.addLabel (.opt ι)).Y, (S.addLabel (.opt ι)).Act z)
      · refine ⟨⟨some y', c⟩, by simp [IND.F], hc, fun x'' had hm => ?_⟩
        rcases x'' with ⟨_ | w, b''⟩
        · cases b'' with
          | inl c'' =>
            simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false] at hm
            rcases hm with ⟨h1, -⟩ | ⟨-, h2⟩
            · cases h1
            · cases h2
              rfl
          | inr i =>
            simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false] at hm
            obtain ⟨h1, -⟩ := hm
            cases h1
        · simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false] at hm
          obtain ⟨rfl, -⟩ := hm
          exact absurd rfl had.2
      · have hall := not_NS_iff.1 hc
        refine ⟨⟨none, none⟩, by simp [IND.F], ⟨some ι.default, fun h => Option.some_ne_none _ h⟩,
          fun x'' had hm => ?_⟩
        rcases x'' with ⟨_ | w, b''⟩
        · cases b'' with
          | inl c'' =>
            rw [hall c'']
          | inr i =>
            simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false,
              heq_eq_eq, true_and] at hm
            cases hm
        · simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false] at hm
          obtain ⟨rfl, -⟩ := hm
          exact absurd rfl had.1
    | inr i =>
      refine ⟨⟨none, some i⟩, by simp [IND.F], ⟨none, fun h => by cases h⟩,
        fun x'' had hm => ?_⟩
      rcases x'' with ⟨_ | w, b''⟩
      · cases b'' with
        | inl c'' =>
          simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false,
            heq_eq_eq, true_and] at hm
          rcases hm with h1 | ⟨h1, -⟩
          · cases h1
          · cases h1
        | inr i'' =>
          simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false,
            heq_eq_eq, true_and] at hm
          rw [Option.some.inj hm]
      · simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, -⟩ := hm
        exact absurd rfl had.1
  · refine ⟨⟨z, b⟩, by simp [IND.F], ‹NS _›, fun x'' had hm => ?_⟩
    rcases x'' with ⟨_ | w, b''⟩
    · cases b'' with
      | inl c'' =>
        simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact absurd rfl hadm.1
        · exact absurd rfl hadm.2
      | inr i =>
        simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, -⟩ := hm
        exact absurd rfl hadm.1
    · simp only [IND.F, List.mem_cons, Sigma.mk.inj_iff, List.not_mem_nil, or_false] at hm
      obtain ⟨rfl, hb⟩ := hm
      cases hb
      rfl

end INDmaps

section CAMmaps
variable {S : Sig} {O : Type} {ι : Ix}

theorem CAM.F_reflect (y₀ : S.Y) (e : S.Act y₀ ≃ (Ix.opt ι).T)
    (x' : Σ z : (S.addLabel ι).Y, (S.addLabel ι).Act z) (hns : NS x') (hadm : x'.1 ≠ some y₀) :
    ∃ x ∈ CAM.F y₀ e x', NS x ∧ ∀ x'', x''.1 ≠ some y₀ → x ∈ CAM.F y₀ e x'' → x'' = x' := by
  rcases x' with ⟨_ | z, b⟩
  · refine ⟨⟨y₀, e.symm (some b)⟩, List.mem_singleton_self _,
      ⟨e.symm none, fun h => by cases e.symm.injective h⟩, fun x'' had hm => ?_⟩
    rcases x'' with ⟨_ | w, b''⟩
    · simp only [CAM.F, List.mem_singleton, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hm
      have := Option.some.inj (e.symm.injective hm)
      rw [this]
    · simp only [CAM.F, List.mem_singleton, Sigma.mk.inj_iff] at hm
      obtain ⟨rfl, -⟩ := hm
      exact absurd rfl had
  · refine ⟨⟨z, b⟩, List.mem_singleton_self _, hns, fun x'' had hm => ?_⟩
    rcases x'' with ⟨_ | w, b''⟩
    · simp only [CAM.F, List.mem_singleton, Sigma.mk.inj_iff] at hm
      obtain ⟨rfl, -⟩ := hm
      exact absurd rfl hadm
    · simp only [CAM.F, List.mem_singleton, Sigma.mk.inj_iff] at hm
      obtain ⟨rfl, hb⟩ := hm
      cases hb
      rfl

/-- after a deletion at the unique node of label `y₀`, the old label `y₀` occurs nowhere -/
theorem CAM.no_some {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (q : Path T') {y₀ : S.Y}
    (hq : h.localPositions = [q]) (hqlab : q.subtree.label? = some none)
    (hblab : (h.back CAM.bk q).subtree.label? = some y₀) (c1 : T.countLabel y₀ = 1)
    (p' : Path T') : p'.subtree.label? ≠ some (some y₀) := by
  intro hp'
  have hback := Ctx.back_labelΦ CAM.bk h (fun l _ => by
    cases l with
    | remove _ e child => exact CAM.lab_bk e child) p' y₀ hp'
  have hpq : h.back CAM.bk p' = h.back CAM.bk q := path_eq_of_countLabel_one c1 hback hblab
  have := Ctx.eq_of_back_eq_local CAM.bk (fun l => by cases l; rfl) (fun l₁ => by
    cases l₁ with
    | remove _ e₁ child₁ => exact CAM.bk_here e₁ child₁) h q p'
    (hq ▸ List.mem_singleton_self q) hpq
  rw [this, hqlab] at hp'
  cases hp'

end CAMmaps

/-! ### The simulation -/

/-- two backward configurations that differ only in the outcome, the two outcomes taking the
same (label, action) pairs up to single-action labels (or equal configurations) -/
inductive BILRel : Config K → Config K → Prop
  | refl (c : Config K) : BILRel c c
  | mk {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
      [DecidablePred ε] (G : Group I) (o₁ o₂ : Path T) (h₁ : o₁.subtree.isOutcome = true)
      (h₂ : o₂.subtree.isOutcome = true) (hns : NSEq o₁.decHist o₂.decHist) :
      BILRel (Config.mk S ag T ε G o₁ false) (Config.mk S ag T ε G o₂ false)

theorem BILRel.val {B : RF K} (hB : B.BILs) {c c' : Config K} (h : BILRel c c') (hc : c.T.WF) :
    c.val B ≤ c'.val B := by
  cases h with
  | refl => exact le_rfl
  | mk S ag T ε G o₁ o₂ h₁ h₂ hns => exact (hB S ag T hc ε G o₁ o₂ h₁ h₂ hns).le

theorem BILRel.symm {c c' : Config K} (h : BILRel c c') : BILRel c' c := by
  cases h with
  | refl => exact BILRel.refl _
  | mk S ag T ε G o₁ o₂ h₁ h₂ hns => exact BILRel.mk S ag T ε G o₂ o₁ h₂ h₁ hns.symm

theorem nsEq_of_eq {S : Sig} {l₁ l₂ l₁' l₂' : List (Σ y : S.Y, S.Act y)} (e₁ : l₁ = l₁')
    (e₂ : l₂ = l₂') (h : NSEq l₁' l₂') : NSEq l₁ l₂ := by
  subst e₁ e₂
  exact h

/-- for (IST): the old history adds only single-action entries -/
theorem nsEq_IST {S : Sig} {O : Type} {T T' : GTree S O K} (h : Ctx (SigHom.id S) IST T T')
    (q : Path T') : NSEq (h.back IST.bk q).decHist q.decHist := by
  have hsub := Ctx.decHist_back_sub IST.bk (fun x => ¬ NS x) h
    (fun l _ q' => ⟨fun x hx => ((IST.decHist_bk l q').1 x hx).imp id (fun ⟨y, hy, hxy⟩ => by
      cases l with
      | amb u => cases hy
      | chn p u => cases hy
      | dec y₁ hy₁ child =>
        cases hy
        rcases x with ⟨x1, x2⟩
        dsimp only at hxy
        subst hxy
        rw [not_NS_iff]
        intro b
        exact hy₁ _ _), (IST.decHist_bk l q').2⟩) q
  intro x hx
  exact ⟨fun hm => (hsub.1 x hm).resolve_right (not_not.2 hx), hsub.2 x⟩

theorem BILRel.sim {c c' d : Config K} (hr : BILRel c c') (hw : c.T.WF) (hs : OrbitStep c d) :
    ∃ d', Deriv c' d' ∧ BILRel d d' := by
  cases hr with
  | refl => exact ⟨d, Deriv.single hs, BILRel.refl d⟩
  | mk S₀ ag₀ T₀ ε₀ G₀ o₀ o₂ h₀ h₂ hns =>
    cases hs with
    | eq h =>
      cases h with
      | own S ag ag' T ε G G' hm p b =>
        exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.own _ _ ag' _ _ _ G' hm o₂ false)),
          BILRel.mk _ ag' _ _ G' _ o₂ h₀ h₂ hns⟩
      | igc S ag T hT ε G i i' hi hi' p b =>
        exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.igc _ _ _ hT _ _ i i' hi hi' o₂ false)),
          BILRel.mk _ _ _ _ _ _ o₂ h₀ h₂ hns⟩
      | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
        obtain ⟨q₂, rfl⟩ := Ctx.back_surj_outcome IND.bk (fun _ => True) h
          (fun l _ o ho _ => IND.surj_out l o ho) o₂ h₂ (fun _ _ => trivial)
        have hq₂ : q₂.subtree.isOutcome = true :=
          (Ctx.back_isOutcome' IND.bk h (fun l _ q' => IND.isOutcome_bk l q') q₂).symm.trans h₂
        have hd := fun o' => Ctx.decHist_back_flatMap IND.bk (IND.F y' ι) (fun _ _ => rfl) h
          (fun l _ q' => IND.decHist_bk l q') o'
        have hadm : ∀ (o' : Path T'), ∀ x ∈ o'.decHist, IND.Adm y' ι x := by
          intro o' x hx
          obtain ⟨z, b⟩ := x
          constructor
          · rintro rfl
            exact countLabel_ne_zero_of_mem_decHist hx c4
          · rintro rfl
            exact countLabel_ne_zero_of_mem_decHist hx c5
        have hns' : NSEq q.decHist q₂.decHist :=
          nsEq_of_flatMap (IND.F y' ι) (IND.Adm y' ι) IND.F_reflect (hadm q) (hadm q₂)
            (nsEq_of_eq (hd q).symm (hd q₂).symm hns)
        exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.ind _ _ _ _ _ _ hT hT' h _ _ hag
          c1 c2 c3 c4 c5 q₂ hq₂)), BILRel.mk _ _ _ _ _ q q₂ hq hq₂ hns'⟩
      | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
        obtain ⟨q₂, rfl⟩ := Ctx.back_surj_outcome IATdec.bk (fun _ => True) h
          (fun l _ o ho _ => IATdec.surj_out l o ho) o₂ h₂ (fun _ _ => trivial)
        have hq₂ : q₂.subtree.isOutcome = true :=
          (Ctx.back_isOutcome' IATdec.bk h (fun l _ q' => IATdec.isOutcome_bk l q') q₂).symm.trans h₂
        have hd := fun o' => (Ctx.decHist_back_flatMap IATdec.bk (fun x => [x]) (fun _ _ => rfl) h
          (fun l _ q' => by rw [IATdec.decHist_bk, flatMap_singleton_eq]) o').trans
          (flatMap_singleton_eq _)
        exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.iat _ _ _ _ _ _ hT hT' h _ _ c1 q₂ hq₂)),
          BILRel.mk _ _ _ _ _ q q₂ hq hq₂ (nsEq_of_eq (hd q).symm (hd q₂).symm hns)⟩
      | iatc S ag T T' hT hT' h ε G q hq =>
        obtain ⟨q₂, rfl⟩ := Ctx.back_surj_outcome IATchn.bk (fun _ => True) h
          (fun l _ o ho _ => IATchn.surj_out l o ho) o₂ h₂ (fun _ _ => trivial)
        have hq₂ : q₂.subtree.isOutcome = true :=
          (Ctx.back_isOutcome' IATchn.bk h (fun l _ q' => IATchn.isOutcome_bk l q') q₂).symm.trans h₂
        have hd := fun o' => (Ctx.decHist_back_flatMap IATchn.bk (fun x => [x]) (fun _ _ => rfl) h
          (fun l _ q' => by rw [IATchn.decHist_bk, flatMap_singleton_eq]) o').trans
          (flatMap_singleton_eq _)
        exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.iatc _ _ _ _ hT hT' h _ _ q₂ hq₂)),
          BILRel.mk _ _ _ _ _ q q₂ hq hq₂ (nsEq_of_eq (hd q).symm (hd q₂).symm hns)⟩
      | reidx S ag T T' hT hT' h ε G q hq =>
        obtain ⟨q₂, rfl⟩ := Ctx.back_surj_outcome Reindex.bk (fun _ => True) h
          (fun l _ o ho _ => Reindex.surj_out l o ho) o₂ h₂ (fun _ _ => trivial)
        have hq₂ : q₂.subtree.isOutcome = true :=
          (Ctx.back_isOutcome' Reindex.bk h (fun l _ q' => Reindex.isOutcome_bk l q') q₂).symm.trans h₂
        have hd := fun o' => (Ctx.decHist_back_flatMap Reindex.bk (fun x => [x]) (fun _ _ => rfl) h
          (fun l _ q' => by rw [Reindex.decHist_bk, flatMap_singleton_eq]) o').trans
          (flatMap_singleton_eq _)
        exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.reidx _ _ _ _ hT hT' h _ _ q₂ hq₂)),
          BILRel.mk _ _ _ _ _ q q₂ hq hq₂ (nsEq_of_eq (hd q).symm (hd q₂).symm hns)⟩
      | ist S ag T T' hT hT' h hc ε G q hq =>
        obtain ⟨q₂, rfl⟩ := Ctx.back_surj_outcome IST.bk (fun _ => True) h
          (fun l _ o ho _ => IST.surj_out l o ho) o₂ h₂ (fun _ _ => trivial)
        have hq₂ : q₂.subtree.isOutcome = true :=
          (Ctx.back_isOutcome' IST.bk h (fun l _ q' => IST.isOutcome_bk l q') q₂).symm.trans h₂
        refine ⟨_, Deriv.single (OrbitStep.eq (EqStep.ist _ _ _ _ hT hT' h hc _ _ q₂ hq₂)),
          BILRel.mk _ _ _ _ _ q q₂ hq hq₂ fun x hx => ?_⟩
        rw [← nsEq_IST h q x hx, ← nsEq_IST h q₂ x hx]
        exact hns x hx
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
        obtain ⟨q₂, rfl⟩ := h.back_surj o₂
        have hq : q.subtree.isOutcome = true := (h.atPos q).isOutcome_eq.trans h₀
        have hq₂ : q₂.subtree.isOutcome = true := (h.atPos q₂).isOutcome_eq.trans h₂
        refine ⟨_, Deriv.single (OrbitStep.eq (EqStep.iso _ _ φ hf g _ _ hag _ _ h hT _ _ hε _ q₂
          false)), BILRel.mk _ _ _ _ _ q q₂ hq hq₂ ?_⟩
        rw [h.decHist_back q, h.decHist_back q₂]
        exact (nsEq_map_iff φ hf).2 hns
    | eq' h =>
      cases h with
      | own S ag ag' T ε G G' hm p b =>
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.own _ ag _ _ _ G _ hm o₂ false)),
          BILRel.mk _ ag _ _ G _ _ h₀ h₂ hns⟩
      | igc S ag T hT ε G i i' hi hi' p b =>
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.igc _ ag _ hT _ _ i i' hi hi' o₂ false)),
          BILRel.mk _ ag _ _ _ _ _ h₀ h₂ hns⟩
      | ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq =>
        have hiso := fun o' => (Ctx.back_isOutcome' IND.bk h (fun l _ q' => IND.isOutcome_bk l q') o')
        have hd := fun o' => Ctx.decHist_back_flatMap IND.bk (IND.F y' ι) (fun _ _ => rfl) h
          (fun l _ q' => IND.decHist_bk l q') o'
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.ind _ _ _ _ _ _ hT hT' h _ _ hag
          c1 c2 c3 c4 c5 o₂ h₂)), BILRel.mk _ _ _ _ _ _ _ ((hiso _).trans hq) ((hiso _).trans h₂)
          (nsEq_of_eq (hd _) (hd _) (nsEq_flatMap (IND.F y' ι) IND.F_resp hns))⟩
      | iat S ι κ ag T T' hT hT' h ε G c1 q hq =>
        have hiso := fun o' => (Ctx.back_isOutcome' IATdec.bk h (fun l _ q' => IATdec.isOutcome_bk l q') o')
        have hd := fun o' => (Ctx.decHist_back_flatMap IATdec.bk (fun x => [x]) (fun _ _ => rfl) h
          (fun l _ q' => by rw [IATdec.decHist_bk, flatMap_singleton_eq]) o').trans
          (flatMap_singleton_eq _)
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.iat _ _ _ _ _ _ hT hT' h _ _ c1 o₂ h₂)),
          BILRel.mk _ _ _ _ _ _ _ ((hiso _).trans hq) ((hiso _).trans h₂)
          (nsEq_of_eq (hd _) (hd _) hns)⟩
      | iatc S ag T T' hT hT' h ε G q hq =>
        have hiso := fun o' => (Ctx.back_isOutcome' IATchn.bk h (fun l _ q' => IATchn.isOutcome_bk l q') o')
        have hd := fun o' => (Ctx.decHist_back_flatMap IATchn.bk (fun x => [x]) (fun _ _ => rfl) h
          (fun l _ q' => by rw [IATchn.decHist_bk, flatMap_singleton_eq]) o').trans
          (flatMap_singleton_eq _)
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.iatc _ _ _ _ hT hT' h _ _ o₂ h₂)),
          BILRel.mk _ _ _ _ _ _ _ ((hiso _).trans hq) ((hiso _).trans h₂)
          (nsEq_of_eq (hd _) (hd _) hns)⟩
      | reidx S ag T T' hT hT' h ε G q hq =>
        have hiso := fun o' => (Ctx.back_isOutcome' Reindex.bk h (fun l _ q' => Reindex.isOutcome_bk l q') o')
        have hd := fun o' => (Ctx.decHist_back_flatMap Reindex.bk (fun x => [x]) (fun _ _ => rfl) h
          (fun l _ q' => by rw [Reindex.decHist_bk, flatMap_singleton_eq]) o').trans
          (flatMap_singleton_eq _)
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.reidx _ _ _ _ hT hT' h _ _ o₂ h₂)),
          BILRel.mk _ _ _ _ _ _ _ ((hiso _).trans hq) ((hiso _).trans h₂)
          (nsEq_of_eq (hd _) (hd _) hns)⟩
      | ist S ag T T' hT hT' h hc ε G q hq =>
        have hiso := fun o' => (Ctx.back_isOutcome' IST.bk h (fun l _ q' => IST.isOutcome_bk l q') o')
        refine ⟨_, Deriv.single (OrbitStep.eq' (EqStep.ist _ _ _ _ hT hT' h hc _ _ o₂ h₂)),
          BILRel.mk _ _ _ _ _ _ _ ((hiso _).trans hq) ((hiso _).trans h₂) fun x hx => ?_⟩
        rw [nsEq_IST h _ x hx, nsEq_IST h o₂ x hx]
        exact hns x hx
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
        have hq : (h.back o₀).subtree.isOutcome = true := (h.atPos o₀).isOutcome_eq.symm.trans h₀
        have hq₂ : (h.back o₂).subtree.isOutcome = true := (h.atPos o₂).isOutcome_eq.symm.trans h₂
        refine ⟨_, Deriv.single (OrbitStep.eq' (EqStep.iso _ _ φ hf g _ _ hag _ _ h hT _ _ hε _ o₂
          false)), BILRel.mk _ _ _ _ _ _ _ hq hq₂ ?_⟩
        rw [h.decHist_back o₀, h.decHist_back o₂] at hns
        exact (nsEq_map_iff φ hf).1 hns
    | sub S ag T hT ε G H hH p b =>
      exact ⟨_, Deriv.single (OrbitStep.sub _ _ _ hT _ _ H hH o₂ false),
        BILRel.mk _ _ _ _ H _ _ h₀ h₂ hns⟩
    | pam S ι ag y₀ T T' hT hT' h ε G q hl hq hy c1 r hr =>
      obtain ⟨x₀, hx₀, hx₀y⟩ := List.map_eq_singleton_iff.1 hl
      obtain ⟨t, t', l, hlm, e1, e2⟩ := Ctx.exists_of_mem_localPositions CAM.bk
        (fun l => by cases l; rfl) h q (hq ▸ List.mem_singleton_self q)
      have hlx : (⟨t, t', l⟩ : Σ t t', CAM ι t t') = x₀ := by
        rw [hx₀] at hlm
        exact List.mem_singleton.1 hlm
      subst hlx
      cases l with
      | remove y₁ e child =>
        have hy₁ : y₁ = y₀ := hx₀y
        subst hy₁
        have hqlab : q.subtree.label? = some none := by rw [e1]; rfl
        have hblab : (h.back CAM.bk q).subtree.label? = some y₁ := by rw [e2]; rfl
        have hloc1 : ∀ {t₁ t₁'} (l₁ : CAM ι t₁ t₁'), ⟨t₁, t₁', l₁⟩ ∈ h.locals →
            (⟨t₁, t₁', l₁⟩ : Σ t t', CAM ι t t') = ⟨_, _, CAM.remove y₁ e child⟩ := fun l₁ hl₁ => by
          rw [hx₀] at hl₁
          exact List.mem_singleton.1 hl₁
        have hiso := fun o' => (Ctx.back_isOutcome' CAM.bk h (fun l₁ hl₁ q' => by
          have := hloc1 l₁ hl₁
          cases this
          exact CAM.isOutcome_bk' y₁ e child q') o')
        have hd := fun o' => Ctx.decHist_back_flatMap CAM.bk (CAM.F y₁ e) (fun _ _ => rfl) h
          (fun l₁ hl₁ q' => by
            have := hloc1 l₁ hl₁
            cases this
            exact CAM.decHist_bk' y₁ e child q') o'
        have hadm : ∀ (o' : Path T'), ∀ x ∈ o'.decHist, x.1 ≠ some y₁ := by
          intro o' x hx hx1
          obtain ⟨z, -, hza⟩ := Path.exists_prefix_of_mem_decHist o' hx
          have := Step.label_of_actAt z.2 hza
          rw [hx1] at this
          exact CAM.no_some h q hq hqlab hblab c1 z.1 this
        -- the action taken at the node
        have hro : (q.append r).subtree.isOutcome = true := by rw [Path.subtree_append]; exact hr
        obtain ⟨i, hi⟩ := Path.exists_entry_append q r hqlab hr
        have hmb : (⟨y₁, e.symm (some i)⟩ : Σ z : S₀.Y, S₀.Act z) ∈
            (h.back CAM.bk (q.append r)).decHist := by
          rw [hd, List.mem_flatMap]
          exact ⟨_, hi, List.mem_singleton_self _⟩
        have hns1 : NS (⟨y₁, e.symm (some i)⟩ : Σ z : S₀.Y, S₀.Act z) :=
          ⟨e.symm none, fun h => by cases e.symm.injective h⟩
        have hm₂ := (hns _ hns1).1 hmb
        have hQ : ∀ x ∈ o₂.decHist, x ≠ ⟨y₁, e.symm none⟩ := by
          intro x hx hxe
          subst hxe
          have := decHist_unique hw o₂ hm₂ hx
          cases e.symm.injective this
        obtain ⟨o'₂, rfl⟩ := Ctx.back_surj_outcome CAM.bk (fun x => x ≠ ⟨y₁, e.symm none⟩) h
          (fun l₁ hl₁ o ho hQ => by
            have := hloc1 l₁ hl₁
            cases this
            exact CAM.surj_out' y₁ e child o ho hQ) o₂ h₂ hQ
        have ho'₂ : o'₂.subtree.isOutcome = true := (hiso o'₂).symm.trans h₂
        have hm'₂ : (⟨none, i⟩ : Σ z : (S₀.addLabel ι).Y, (S₀.addLabel ι).Act z) ∈ o'₂.decHist := by
          rw [hd, List.mem_flatMap] at hm₂
          obtain ⟨x', hx', hxF⟩ := hm₂
          rcases x' with ⟨_ | w, b⟩
          · simp only [CAM.F, List.mem_singleton, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hxF
            have := Option.some.inj (e.symm.injective hxF)
            rw [this]
            exact hx'
          · simp only [CAM.F, List.mem_singleton, Sigma.mk.inj_iff] at hxF
            obtain ⟨rfl, -⟩ := hxF
            exact absurd rfl (hadm o'₂ _ hx')
        obtain ⟨⟨z1, z2⟩, hz, hza⟩ := Path.exists_prefix_of_mem_decHist o'₂ hm'₂
        have hzl := Step.label_of_actAt z2 hza
        have hzq : z1 = q := by
          have := Ctx.mem_localPositions_of_label none (fun w => Option.some_ne_none w) h
            (fun l₁ hl₁ q₁ hq₁ => by
              have := hloc1 l₁ hl₁
              cases this
              exact CAM.loc e child q₁ hq₁) z1 hzl
          rw [hq, List.mem_singleton] at this
          exact this
        obtain ⟨r₂, hr₂e⟩ := Path.eq_append_of_mem_prefixes o'₂ hz
        subst hzq
        subst hr₂e
        have hr₂ : r₂.subtree.isOutcome = true := by
          rw [Path.subtree_append] at ho'₂
          exact ho'₂
        have hns' : NSEq (z1.append r).decHist (z1.append r₂).decHist :=
          nsEq_of_flatMap (CAM.F y₁ e) (fun x => x.1 ≠ some y₁)
            (fun x' hns had => CAM.F_reflect y₁ e x' hns had) (hadm _) (hadm _)
            (nsEq_of_eq (hd _).symm (hd _).symm hns)
        exact ⟨_, Deriv.single (OrbitStep.pam _ ι _ y₁ _ T' hT hT' h _ _ z1 hl hq hy c1 r₂ hr₂),
          BILRel.mk _ _ T' _ _ _ _ hro ho'₂ hns'⟩

namespace RF

variable {B : RF K}

/-- the orbit maximum of a base with the strong form of (BIL) has it -/
theorem subself_BILs (hmax : HasMaxOf B) (hB : B.BILs) : B.subself.BILs := by
  intro I O _ S ag T hT ε _ G o₁ o₂ h₁ h₂ hns
  show orbitMaxOf B (Config.mk S ag T ε G o₁ false) = orbitMaxOf B (Config.mk S ag T ε G o₂ false)
  have hsim : ∀ c c' d : Config K, BILRel c c' → c.T.WF → OrbitStep c d → ∃ d', Deriv c' d' ∧ BILRel d d' :=
    fun _ _ _ hr hc hs => hr.sim hc hs
  have hval : ∀ c c' : Config K, BILRel c c' → c.T.WF → c.val B ≤ c'.val B :=
    fun _ _ hr hc => hr.val hB hc
  exact le_antisymm
    (orbitMaxOf_le_of_sim hmax BILRel hval hsim (BILRel.mk S ag T ε G o₁ o₂ h₁ h₂ hns) hT)
    (orbitMaxOf_le_of_sim hmax BILRel hval hsim (BILRel.mk S ag T ε G o₂ o₁ h₂ h₁ hns.symm) hT)

theorem subself_BIL (hmax : HasMaxOf B) (hB : B.BILs) : B.subself.BIL :=
  BIL_of_BILs (subself_BILs hmax hB)

end RF

theorem odrsuw_h_BILs : (odrsuw_h K).BILs := RF.subself_BILs hasMax odrsuw_BILs
theorem odrspuw_h_BILs : (odrspuw_h K).BILs := RF.subself_BILs hasMax_odrspuw odrspuw_BILs
theorem odrsuw_h_BIL : (odrsuw_h K).BIL := RF.BIL_of_BILs odrsuw_h_BILs
theorem odrspuw_h_BIL : (odrspuw_h K).BIL := RF.BIL_of_BILs odrspuw_h_BILs

end Responsibility
