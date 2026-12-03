import Responsibility.Results.Lemmas

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Member contributions of Hiller, Israel and Heitzig (PRIMA 2022)

Hiller, Israel and Heitzig, *An Axiomatic Approach to Formalized Responsibility Ascription*
(PRIMA 2022), split outcome responsibility into a *member contribution* `r(G, i, v, a) ∈ [0,1]`
of a member `i ∈ G` choosing action `a` at its decision node `v`, and an aggregation of the
contributions along the path (`PRIMA/Agg.lean`, `PRIMA/Composite.lean`).

## Encoding

A member contribution function (`MC K`) assigns a value to every tree, event, group, position
`p` and step `s` from `p`.  The paper's arguments `i` and `a` are determined by the position and
the step: `i = ag y` is the owner of the label `y` of `p`, and `a` the action of `s`
(`s.actAt = some ⟨y, a⟩`); values elsewhere are irrelevant (the axioms only look at decision
steps of group members).  The paper's information equivalence `∼` is our label equality; its
scenarios `ζ ∈ Z^∼(v)` (a true node `v_ζ ∼ v` and a resolution of the others' choices and of
ambiguity) are our triples `(τ, r, q)` with `q` in the information class `IM.cls p`
(the paper's model is `ownerInfos`).

## The three contributions, as printed

* `likeP` (`r^like`): `Δγ(v,a) = γ(c_v(a)) − γ(v)`, with the guaranteed likelihood at the
  actual nodes; this is H&H's `Δγ` (`dgamma`, `MC.like_eq_dgamma`, by definition).  The paper
  calls `γ` the *known* guaranteed likelihood and lets its scenarios range over `Z^∼(v)`; that
  reading (minimum over the information class) is `likeKnP`, a separate measure `MC.likeKn`
  (it agrees with `dgamma` under complete information, `likeKnP_eq_dgamma`).
* `riskP` (`r^risk`): `max_{ζ} [ω(c_{v_ζ}(a), ζ) − ω(v_ζ, ζ)]` with the optimal avoidance
  `ω(v, ζ) = min_σ ℓ(ε | v, σ, ζ)`, written literally with the successor `c_{v_ζ}(a)` of the
  true node.  On well-formed trees it is H&H's risk `ρ` of variant 3 (`riskP_eq_rho`).
* `neglP` (`r^negl`): `r^risk − min_{a'} r^risk(a')`; on well-formed trees H&H's negligence
  `Δρ` of variant 4 (`neglP_eq_drho`).

The axioms (KSym), (AMC), (AMC^∼), (FMC), (FMC^∼) and their verdicts are in
`PRIMA/ContribAxioms.lean`.
-/

namespace Responsibility

namespace PRIMA

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}
  {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Member contribution functions -/

/-- A member contribution function: a value for every tree, event, group, position and step
(the paper's `r(G, i, v, a)`, with `v` the position, `a` the action of the step and `i` the
owner of `v`). -/
structure MC (K : Type) where
  /-- the contribution of the step `s` from the position `p` -/
  r : ∀ {I O : Type} [DecidableEq I] (S : Sig), (S.Y → I) → (T : GTree S O K) →
    (ε : Event O) → [DecidablePred ε] → Finset I → (p : Path T) → Step p.subtree → K

/-! ### Small list lemmas -/

theorem lmin_map' {α β : Type*} (f : β → K) (g : α → β) (l : List α) :
    lmin f (l.map g) = lmin (f ∘ g) l := by
  cases l with
  | nil => rfl
  | cons a l => simp [lmin, List.foldr_map]

theorem lmax_eq_of_mem_iff {α : Type*} (f : α → K) {l l' : List α} (hl : l ≠ []) (hl' : l' ≠ [])
    (h : ∀ x, x ∈ l ↔ x ∈ l') : lmax f l = lmax f l' :=
  le_antisymm (lmax_le f hl fun x hx => le_lmax f ((h x).1 hx))
    (lmax_le f hl' fun x hx => le_lmax f ((h x).2 hx))

/-- the minimum of a function that is constant on a nonempty list -/
theorem lmin_eq_const {α : Type*} (f : α → K) {l : List α} {c : K} (hl : l ≠ [])
    (h : ∀ x ∈ l, f x = c) : lmin f l = c := by
  obtain ⟨x, hx, e⟩ := exists_lmin_eq f hl
  rw [e, h x hx]

/-- the minimum is attained at a member below all others -/
theorem lmin_eq_of_le {α : Type*} (f : α → K) {l : List α} {x : α} (hx : x ∈ l)
    (h : ∀ y ∈ l, f x ≤ f y) : lmin f l = f x :=
  le_antisymm (lmin_le f hx) (le_lmin f (List.ne_nil_of_mem hx) h)

/-! ### Steps of a decision node -/

theorem exists_step_of_label {t : GTree S O K} {y : S.Y} (h : t.label? = some y) (b : S.Act y) :
    ∃ s : Step t, s.actAt = some ⟨y, b⟩ := by
  cases t with
  | decision y' child =>
    simp only [GTree.label?, Option.some.injEq] at h
    subst h
    exact ⟨.dec b, rfl⟩
  | outcome _ => simp [GTree.label?] at h
  | ambiguity _ _ => simp [GTree.label?] at h
  | chance _ _ _ => simp [GTree.label?] at h

/-- at a node with label `y`, every step is the step of some action of `y` -/
theorem actAt_of_label {t : GTree S O K} {y : S.Y} (h : t.label? = some y) (s : Step t) :
    ∃ b : S.Act y, s.actAt = some ⟨y, b⟩ := by
  cases s with
  | dec b =>
    simp only [GTree.label?, Option.some.injEq] at h
    subst h
    exact ⟨b, rfl⟩
  | amb _ => simp [GTree.label?] at h
  | chn _ => simp [GTree.label?] at h

/-- two steps from the same node with the same action are equal -/
theorem Step.eq_of_actAt {t : GTree S O K} {s s' : Step t} {x : Σ y : S.Y, S.Act y}
    (h : s.actAt = some x) (h' : s'.actAt = some x) : s = s' := by
  cases s with
  | dec b =>
    cases s' with
    | dec b' =>
      simp only [Step.actAt, Option.some.injEq] at h h'
      rw [← h'] at h
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
      rw [h]
  | amb _ => simp [Step.actAt] at h
  | chn _ => simp [Step.actAt] at h

/-- a minimum over the steps of a node with label `y`, as a minimum over the actions -/
theorem lmin_steps_of_label {t : GTree S O K} {y : S.Y} (h : t.label? = some y)
    (F : Step t → K) (g : S.Act y → K) (hFg : ∀ s b, s.actAt = some ⟨y, b⟩ → F s = g b) :
    lmin F (Step.all t) = lmin g (S.act y).elems := by
  cases t with
  | decision y' child =>
    simp only [GTree.label?, Option.some.injEq] at h
    subst h
    show lmin F ((S.act y').elems.map Step.dec) = _
    rw [lmin_map']
    exact lmin_congr _ fun b _ => hFg (.dec b) b rfl
  | outcome _ => simp [GTree.label?] at h
  | ambiguity _ _ => simp [GTree.label?] at h
  | chance _ _ _ => simp [GTree.label?] at h

/-! ### Likelihood lemmas -/

section like
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- if no outcome below lies in the event, the likelihood is `0` -/
theorem like_eq_zero_of_certain_not (σ τ : Profile S) :
    ∀ (t : GTree S O K), t.certain (fun o => ¬ ε o) = true → ∀ r : Res t, like ag G ε σ τ t r = 0
  | .outcome o, h, _ => by
      simp only [GTree.certain, decide_eq_true_eq] at h
      simp [like, h]
  | .decision y child, h, r => by
      simp only [GTree.certain, List.all_eq_true] at h
      simp only [like]
      exact like_eq_zero_of_certain_not σ τ _ (h _ (Ix.mem_elems _ _)) _
  | .ambiguity ι child, h, (i, r) => by
      simp only [GTree.certain, List.all_eq_true] at h
      simp only [like]
      exact like_eq_zero_of_certain_not σ τ _ (h i (Ix.mem_elems _ i)) _
  | .chance ι p child, h, r => by
      simp only [GTree.certain, List.all_eq_true] at h
      simp only [like]
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      rw [like_eq_zero_of_certain_not σ τ _ (h i hi) _, mul_zero]

/-- if every outcome below lies in the event, the likelihood is `1` (well-formed trees) -/
theorem like_eq_one_of_certain (σ τ : Profile S) :
    ∀ (t : GTree S O K), t.WF → t.certain ε = true → ∀ r : Res t, like ag G ε σ τ t r = 1
  | .outcome o, _, h, _ => by
      simp only [GTree.certain, decide_eq_true_eq] at h
      simp [like, h]
  | .decision y child, hw, h, r => by
      simp only [GTree.certain, List.all_eq_true] at h
      simp only [like]
      exact like_eq_one_of_certain σ τ _ (hw.decision _) (h _ (Ix.mem_elems _ _)) _
  | .ambiguity ι child, hw, h, (i, r) => by
      simp only [GTree.certain, List.all_eq_true] at h
      simp only [like]
      exact like_eq_one_of_certain σ τ _ (hw.ambiguity i) (h i (Ix.mem_elems _ i)) _
  | .chance ι p child, hw, h, r => by
      simp only [GTree.certain, List.all_eq_true] at h
      obtain ⟨-, hsum, hc⟩ := hw.chance
      simp only [like]
      rw [← hsum]
      congr 1
      refine List.map_congr_left fun i hi => ?_
      rw [like_eq_one_of_certain σ τ _ (hc i) (h i hi) _, mul_one]

/-- updating the group's profile at a label absent from the tree changes nothing -/
theorem like_update_left (σ τ : Profile S) (y : S.Y) (a : S.Act y) :
    ∀ (t : GTree S O K), t.countLabel y = 0 → ∀ r : Res t,
      like ag G ε (Function.update σ y a) τ t r = like ag G ε σ τ t r
  | .outcome _, _, _ => rfl
  | .decision y' child, h, r => by
      rw [countLabel_eq_zero_iff, positionsWithLabel_decision_eq_nil] at h
      obtain ⟨hne, hchild⟩ := h
      simp only [like]
      rw [Function.update_of_ne hne]
      exact like_update_left σ τ y a (child _) (countLabel_eq_zero_iff.2 (hchild _)) (r _)
  | .ambiguity ι child, h, (i, r) => by
      simp only [like]
      refine like_update_left σ τ y a (child i) ?_ (r i)
      rw [countLabel_eq_zero_iff] at h ⊢
      simp only [positionsWithLabel, List.flatMap_eq_nil_iff] at h
      exact List.map_eq_nil_iff.1 (h i (Ix.mem_elems _ i))
  | .chance ι p child, h, r => by
      simp only [like]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [like_update_left σ τ y a (child i) ?_ (r i)]
      rw [countLabel_eq_zero_iff] at h ⊢
      simp only [positionsWithLabel, List.flatMap_eq_nil_iff] at h
      exact List.map_eq_nil_iff.1 (h i (Ix.mem_elems _ i))

/-- the likelihood at a group node under a profile choosing the action of `s`, as the
likelihood at the target of `s` -/
theorem like_step_of_actAt {t : GTree S O K} (s : Step t) {z : S.Y} {a : S.Act z}
    (hs : s.actAt = some ⟨z, a⟩) (hG : ag z ∈ G) (ρ : Res t) {σ τ : Profile S} (hσ : σ z = a) :
    like ag G ε σ τ t ρ = like ag G ε σ τ s.target (ρ.step s) := by
  cases s with
  | dec a' =>
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs
    obtain ⟨rfl, ha⟩ := hs
    have ha' := eq_of_heq ha
    subst ha'
    simp only [like]
    rw [ite_eq_left_iff.mpr (fun h => absurd hG h), hσ]
    rfl
  | amb _ => cases hs
  | chn _ => cases hs

/-- committing the group to the action of `s` at a well-formed node: the likelihood is the
likelihood at the target of `s` under the uncommitted profile -/
theorem like_update_step {t : GTree S O K} (ht : t.WF) (s : Step t) {z : S.Y} {a : S.Act z}
    (hs : s.actAt = some ⟨z, a⟩) (hG : ag z ∈ G) (ρ : Res t) (σ τ : Profile S) :
    like ag G ε (Function.update σ z a) τ t ρ = like ag G ε σ τ s.target (ρ.step s) := by
  rw [like_step_of_actAt ag G ε s hs hG ρ (Function.update_self z a σ)]
  cases s with
  | dec a' =>
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs
    obtain ⟨rfl, ha⟩ := hs
    have ha' := eq_of_heq ha
    subst ha'
    exact like_update_left ag G ε σ τ _ _ _ (ht.countLabel_child _) _
  | amb _ => cases hs
  | chn _ => cases hs

theorem likeAt_snoc' (σ τ : Profile S) :
    ∀ {t : GTree S O K} (p : Path t) (r : Res t) (s : Step p.subtree),
      likeAt ag G ε σ τ t r (p.snoc s) = like ag G ε σ τ s.target ((r.restrict p).step s)
  | _, .here, r, s => by cases s <;> rfl
  | .decision _ _, .cons (.dec a) p, r, s => likeAt_snoc' σ τ p (r a) s
  | .ambiguity _ _, .cons (.amb i) p, (_, r), s => likeAt_snoc' σ τ p (r i) s
  | .chance _ _ _, .cons (.chn i) p, r, s => likeAt_snoc' σ τ p (r i) s

end like

/-! ### The paper's quantities -/

section defs
variable (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O K)

/-- the optimal avoidance `ω(v_ζ, ζ) = min_σ ℓ(ε | v_ζ, σ, ζ)` in the scenario `ζ = (τ, r)`
with true node `q` -/
def omegaP (τ : Profile S) (r : Res T) (q : Path T) : K :=
  pmin fun σ => likeAt ag G ε σ τ T r q

/-- the steps from `q` taking action `a` of label `y` (one step if `q` has label `y`) -/
def actSteps (q : Path T) (y : S.Y) (a : S.Act y) : List (Step q.subtree) :=
  (Step.all q.subtree).filter fun s => decide (s.actAt = some ⟨y, a⟩)

/-- the optimal avoidance at the successor `c_{v_ζ}(a)` of the true node `q` in the
scenario `ζ = (τ, r)`: `min_σ ℓ(ε | c_q(a), σ, ζ)` -/
def omegaSuccP (τ : Profile S) (r : Res T) (q : Path T) (y : S.Y) (a : S.Act y) : K :=
  lmin (fun s => pmin fun σ => like ag G ε σ τ s.target ((r.restrict q).step s))
    (actSteps T q y a)

/-- `r^risk(G, i, v, a) = max_{ζ ∈ Z^∼(v)} [ω(c_{v_ζ}(a), ζ) − ω(v_ζ, ζ)]`, as printed (the
true node `q` ranges over the information class of `p`) -/
def riskP (p : Path T) (s : Step p.subtree) : K :=
  match s.actAt with
  | some ⟨y, a⟩ => pmax fun τ => rmax T fun r => cmax IM ag G T p fun q =>
      omegaSuccP ag G ε T τ r q y a - omegaP ag G ε T τ r q
  | none => 0

/-- the minimal risk `min_{a'} r^risk(G, i, v, a')` -/
def riskMinP (p : Path T) : K := lmin (riskP IM ag G ε T p) (Step.all p.subtree)

/-- `r^negl(G, i, v, a) = r^risk(G, i, v, a) − min_{a'} r^risk(G, i, v, a')`, as printed -/
def neglP (p : Path T) (s : Step p.subtree) : K := riskP IM ag G ε T p s - riskMinP IM ag G ε T p

/-- the *known* guaranteed likelihood: the guaranteed likelihood minimised over the
information class (the paper's `γ(v)` with its scenarios ranging over `Z^∼(v)`) -/
def gammaKn (x : Path T) : K := lmin (fun q => gamma ag G ε T q) (IM.cls T ag G x)

/-- `Δγ` with the known guaranteed likelihood at both nodes -/
def likeKnP (p : Path T) (s : Step p.subtree) : K :=
  gammaKn IM ag G ε T (p.snoc s) - gammaKn IM ag G ε T p

end defs

/-! ### Information models whose classes keep the label -/

/-- the members of every information class carry the label of the class's position (true for
the paper's model `ownerInfo` and for `groupRecall`) -/
def SameLabel (IM : InfoModel I S O K) : Prop :=
  ∀ (T : GTree S O K) (ag : OwnerMap S I) (G : Group I) (p q : Path T), q ∈ IM.cls T ag G p →
    q.subtree.label? = p.subtree.label?

theorem ownerInfo_sameLabel : SameLabel (ownerInfo : InfoModel I S O K) := by
  intro T ag G p q hq
  cases hp : p.subtree.label? with
  | none =>
    simp only [ownerInfo, hp, List.mem_cons, List.not_mem_nil, or_false] at hq
    rw [hq, hp]
  | some y => exact (ownerInfo_mem_cls ag G hp q).1 hq

/-! ### Agreement with the quantities of H&H's variants 3 and 4 -/

section agree
variable (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K}

/-- at a node with label `y` of a group member, the optimal avoidance after action `a` is the
optimal avoidance under profiles committed to `a` -/
theorem omegaSuccP_eq (hT : T.WF) (q : Path T) {y : S.Y} (hq : q.subtree.label? = some y)
    (hy : ag y ∈ G) (a : S.Act y) (τ : Profile S) (r : Res T) :
    omegaSuccP ag G ε T τ r q y a =
      pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q := by
  obtain ⟨s, hs⟩ := exists_step_of_label hq a
  unfold omegaSuccP
  refine lmin_eq_const _ (List.ne_nil_of_mem (List.mem_filter.2 ⟨Step.mem_all s, by simp [hs]⟩))
    fun s' hs' => ?_
  have hs'a : s'.actAt = some ⟨y, a⟩ := by simpa using (List.mem_filter.1 hs').2
  refine pmin_congr fun σ => ?_
  exact (like_update_step ag G ε (hT.subtree q) s' hs'a hy _ σ τ).symm

/-- **agreement**: on well-formed trees and at decision nodes of the group, the printed
`r^risk` is the risk `ρ` of H&H's variant 3 -/
theorem riskP_eq_rho (hIM : SameLabel IM) (hT : T.WF) (p : Path T)
    (hp : p.subtree.isGdec ag G = true) (s : Step p.subtree) :
    riskP IM ag G ε T p s = rho IM ag G ε T p s := by
  unfold riskP rho
  rcases hs : s.actAt with _ | ⟨y, a⟩
  · rfl
  · have hlab := Step.label_of_actAt s hs
    have hy : ag y ∈ G := by
      obtain ⟨y', child, e, hy'⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hp
      rw [e] at hlab
      simp only [GTree.label?, Option.some.injEq] at hlab
      exact hlab ▸ hy'
    simp only
    unfold rhoDec
    refine pmax_congr fun τ => rmax_congr fun r => cmax_congr IM ag G fun q hq => ?_
    rw [omegaSuccP_eq ag G ε hT q ((hIM T ag G p q hq).trans hlab) hy a τ r]
    rfl

theorem riskMinP_eq_rhoMin (hIM : SameLabel IM) (hT : T.WF) (p : Path T)
    (hp : p.subtree.isGdec ag G = true) : riskMinP IM ag G ε T p = rhoMin IM ag G ε T p :=
  lmin_congr _ fun s _ => riskP_eq_rho IM ag G ε hIM hT p hp s

/-- **agreement**: the printed `r^negl` is the negligence `Δρ` of H&H's variant 4 -/
theorem neglP_eq_drho (hIM : SameLabel IM) (hT : T.WF) (p : Path T)
    (hp : p.subtree.isGdec ag G = true) (s : Step p.subtree) :
    neglP IM ag G ε T p s = drho IM ag G ε T p s := by
  unfold neglP drho
  rw [riskP_eq_rho IM ag G ε hIM hT p hp s, riskMinP_eq_rhoMin IM ag G ε hIM hT p hp]

/-- **agreement**: under complete information (singleton classes) the known guaranteed
likelihood is the guaranteed likelihood, so `likeKnP` is H&H's `Δγ` of variant 1 -/
theorem likeKnP_eq_dgamma (p : Path T) (s : Step p.subtree)
    (h1 : ∀ q ∈ IM.cls T ag G p, q = p) (h2 : ∀ q ∈ IM.cls T ag G (p.snoc s), q = p.snoc s) :
    likeKnP IM ag G ε T p s = dgamma ag G ε T p s := by
  unfold likeKnP gammaKn
  rw [lmin_eq_const _ (IM.cls_ne_nil T ag G _) fun q hq => by rw [h2 q hq],
    lmin_eq_const _ (IM.cls_ne_nil T ag G _) fun q hq => by rw [h1 q hq], dgamma_eq]

end agree

/-! ### The member contribution functions -/

namespace MC

/-- `r^like`: the increase `Δγ` in guaranteed likelihood (H&H's `dgamma`) -/
def like (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : MC K where
  r _ ag T ε _ G p s := dgamma ag G ε T p s

/-- `r^like` with the *known* guaranteed likelihood (class minimum at both nodes) -/
def likeKn {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (IM : InfoModels K) :
    MC K where
  r S ag T ε _ G p s := likeKnP (IM S _) ag G ε T p s

/-- `r^risk`, as printed -/
def risk {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (IM : InfoModels K) :
    MC K where
  r S ag T ε _ G p s := riskP (IM S _) ag G ε T p s

/-- `r^negl`, as printed -/
def negl {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (IM : InfoModels K) :
    MC K where
  r S ag T ε _ G p s := neglP (IM S _) ag G ε T p s

/-- H&H's risk `ρ` (variant 3) as a member contribution function -/
def rho {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (IM : InfoModels K) :
    MC K where
  r S ag T ε _ G p s := Responsibility.rho (IM S _) ag G ε T p s

/-- H&H's negligence `Δρ` (variant 4) as a member contribution function -/
def drho {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (IM : InfoModels K) :
    MC K where
  r S ag T ε _ G p s := Responsibility.drho (IM S _) ag G ε T p s

/-- two member contribution functions agree at the decision steps of group members of
well-formed trees (the only arguments the paper's `r(G, i, v, a)` is defined for) -/
def EqOn (r r' : MC K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T),
      p.subtree.isGdec ag G = true → ∀ s : Step p.subtree,
        r.r S ag T ε G p s = r'.r S ag T ε G p s

theorem EqOn.symm {r r' : MC K} (h : r.EqOn r') : r'.EqOn r :=
  fun S ag T hT ε _ G p hp s => (h S ag T hT ε G p hp s).symm

/-- the printed `r^like` is `Δγ` (by definition) -/
theorem like_eq_dgamma {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) (s : Step p.subtree) :
    (MC.like K).r S ag T ε G p s = dgamma ag G ε T p s := rfl

/-- **agreement**: the printed `r^risk` is H&H's `ρ` -/
theorem risk_eqOn_rho (IM : InfoModels K) (hIM : ∀ {I : Type} [DecidableEq I] (S : Sig) (O : Type),
    SameLabel (IM (I := I) S O)) : (MC.risk IM).EqOn (MC.rho IM) :=
  fun S ag _ hT ε _ G p hp s => riskP_eq_rho _ ag G ε (hIM S _) hT p hp s

/-- **agreement**: the printed `r^negl` is H&H's `Δρ` -/
theorem negl_eqOn_drho (IM : InfoModels K) (hIM : ∀ {I : Type} [DecidableEq I] (S : Sig) (O : Type),
    SameLabel (IM (I := I) S O)) : (MC.negl IM).EqOn (MC.drho IM) :=
  fun S ag _ hT ε _ G p hp s => neglP_eq_drho _ ag G ε (hIM S _) hT p hp s

theorem ownerInfos_sameLabel {I : Type} [DecidableEq I] (S : Sig) (O : Type) :
    SameLabel (ownerInfos K (I := I) S O) := ownerInfo_sameLabel

end MC

end PRIMA

end Responsibility
