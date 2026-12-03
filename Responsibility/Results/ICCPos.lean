import Responsibility.Results.ICC
import Responsibility.Results.AMF
import Responsibility.Results.FIU
import Responsibility.Results.TreeIso

/-!
# (ICC) for clbodm, lbods and quwods; (ICCd) and (ICP) for clbodm

The simulation framework of `Results/Sim.lean` matches every scenario of one tree by a scenario
of the other with the *same likelihood function* of the group's profile.  (ICC) does not allow
this: the two copies of the cloned branch are resolved independently, so a scenario of the
cloned tree is a mixture of two scenarios of the original.  What survives is the extreme value
over the resolutions *for fixed profiles*: for fixed `σ`, `τ` the least and the greatest
likelihood over the resolutions recurse through the tree (the value of a decision node is that
of the chosen child, of an ambiguity node the least or greatest over the possibilities, of a
chance node the expectation; `vmin_chance`, `vmax_chance`), and the clone replaces
`p · v` by `a · v + b · v` with `a + b = p` (`ICC.vmin_eq`, `ICC.vmax_eq`).

* **lbods** (`lbods_ICC`): `γ = min_σ min_τ vmin`, so `γ` is unchanged at corresponding
  positions and after corresponding steps (`ICC.gammaT_at`, `ICC.gammaT_step`).
* **quwods** (`quwods_ICC`): `λ(p, σ) = max_τ max_r max_{q ∈ cls p} like` takes the maximum
  over the resolutions inside the minimum over `σ`; a member of the class of `p'` in the cloned
  tree is matched by its image in the class of the image of `p'` (and conversely, every
  member of that class is an image) with the same `vmax` (`lam_le_of_vmax`).
* **clbodm** (`clbodm_ICC`): certainty does not see probabilities, so the clone keeps it
  (`ICC.certain_root`); (ICCd) and (ICP) follow from (ICC) and (ICPs) because certainty and the
  path structure do not see labels (`TIso.Rb_clbodm_eq`): `clbodm_ICCd`, `clbodm_ICP`.

The measures with a risk term (`ρ`: odquws, odquwns, the odrsuw/eodpsuw/eodksuw families) take
the minimum over `σ` inside the maximum over the resolutions, and fail (ICC)
(`Results/ICCVerdicts.lean`, `Results/ICCStraddle.lean`).
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K]
  [IsStrictOrderedRing K]

/-! ### Extreme likelihoods over the resolutions, for fixed profiles -/

section vext
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] (σ τ : Profile S)

/-- the least likelihood over the resolutions, for fixed profiles -/
def vmin (t : GTree S O K) : K := rmin t fun r => like ag G ε σ τ t r

/-- the greatest likelihood over the resolutions, for fixed profiles -/
def vmax (t : GTree S O K) : K := rmax t fun r => like ag G ε σ τ t r

theorem vmin_outcome (o : O) : vmin ag G ε σ τ (GTree.outcome o : GTree S O K) = if ε o then 1 else 0 :=
  rfl

theorem vmax_outcome (o : O) : vmax ag G ε σ τ (GTree.outcome o : GTree S O K) = if ε o then 1 else 0 :=
  rfl

theorem vmin_decision {y : S.Y} {child : S.Act y → GTree S O K} :
    vmin ag G ε σ τ (.decision y child) =
      vmin ag G ε σ τ (child (if ag y ∈ G then σ y else τ y)) :=
  rmin_decision_proj (if ag y ∈ G then σ y else τ y)
    (fun r => like ag G ε σ τ (child (if ag y ∈ G then σ y else τ y)) r)

theorem vmax_decision {y : S.Y} {child : S.Act y → GTree S O K} :
    vmax ag G ε σ τ (.decision y child) =
      vmax ag G ε σ τ (child (if ag y ∈ G then σ y else τ y)) :=
  rmax_decision_proj (if ag y ∈ G then σ y else τ y)
    (fun r => like ag G ε σ τ (child (if ag y ∈ G then σ y else τ y)) r)

theorem vmin_ambiguity {ι : Ix} {child : ι.T → GTree S O K} :
    vmin ag G ε σ τ (.ambiguity ι child) = lmin (fun i => vmin ag G ε σ τ (child i)) ι.elems := by
  apply le_antisymm
  · refine le_lmin _ (Ix.elems_ne_nil _) fun i _ => ?_
    obtain ⟨r, hr⟩ := exists_rmin_eq fun r => like ag G ε σ τ (child i) r
    show _ ≤ rmin (child i) _
    rw [hr, ← like_extendAmb ε σ τ i r]
    exact rmin_le _ _
  · refine le_rmin fun r => ?_
    obtain ⟨i, rr⟩ := r
    exact (lmin_le _ (Ix.mem_elems _ i)).trans (rmin_le (fun r => like ag G ε σ τ (child i) r) (rr i))

theorem vmax_ambiguity {ι : Ix} {child : ι.T → GTree S O K} :
    vmax ag G ε σ τ (.ambiguity ι child) = lmax (fun i => vmax ag G ε σ τ (child i)) ι.elems := by
  apply le_antisymm
  · refine rmax_le fun r => ?_
    obtain ⟨i, rr⟩ := r
    exact (le_rmax (fun r => like ag G ε σ τ (child i) r) (rr i)).trans (le_lmax _ (Ix.mem_elems _ i))
  · refine lmax_le _ (Ix.elems_ne_nil _) fun i _ => ?_
    obtain ⟨r, hr⟩ := exists_rmax_eq fun r => like ag G ε σ τ (child i) r
    show rmax (child i) _ ≤ _
    rw [hr, ← like_extendAmb ε σ τ i r]
    exact le_rmax _ _

theorem vmin_chance {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K} (hp : ∀ i, 0 ≤ p i) :
    vmin ag G ε σ τ (.chance ι p child) = (ι.elems.map fun i => p i * vmin ag G ε σ τ (child i)).sum := by
  apply le_antisymm
  · choose r hr using fun i => exists_rmin_eq fun r => like ag G ε σ τ (child i) r
    calc vmin ag G ε σ τ (.chance ι p child)
        ≤ like ag G ε σ τ (.chance ι p child) (show Res (GTree.chance ι p child) from r) :=
          rmin_le _ _
      _ = (ι.elems.map fun i => p i * vmin ag G ε σ τ (child i)).sum := by
          show (ι.elems.map fun i => p i * like ag G ε σ τ (child i) (r i)).sum = _
          congr 1
          refine List.map_congr_left fun i _ => ?_
          rw [← hr i]
          rfl
  · refine le_rmin fun r => ?_
    show _ ≤ (ι.elems.map fun i => p i * like ag G ε σ τ (child i) (r i)).sum
    exact List.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (rmin_le (fun r => like ag G ε σ τ (child i) r) (r i)) (hp i)

theorem vmax_chance {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K} (hp : ∀ i, 0 ≤ p i) :
    vmax ag G ε σ τ (.chance ι p child) = (ι.elems.map fun i => p i * vmax ag G ε σ τ (child i)).sum := by
  apply le_antisymm
  · refine rmax_le fun r => ?_
    show (ι.elems.map fun i => p i * like ag G ε σ τ (child i) (r i)).sum ≤ _
    exact List.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (le_rmax (fun r => like ag G ε σ τ (child i) r) (r i)) (hp i)
  · choose r hr using fun i => exists_rmax_eq fun r => like ag G ε σ τ (child i) r
    calc (ι.elems.map fun i => p i * vmax ag G ε σ τ (child i)).sum
        = like ag G ε σ τ (.chance ι p child) (show Res (GTree.chance ι p child) from r) := by
          show _ = (ι.elems.map fun i => p i * like ag G ε σ τ (child i) (r i)).sum
          congr 1
          refine List.map_congr_left fun i _ => ?_
          rw [← hr i]
          rfl
      _ ≤ vmax ag G ε σ τ (.chance ι p child) := le_rmax _ _

theorem gammaT_eq_pmin_vmin (t : GTree S O K) :
    gammaT ag G ε t = pmin fun σ => pmin fun τ => vmin ag G ε σ τ t := rfl

end vext

/-! ### The clone keeps the extreme likelihoods -/

section clone
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] (σ τ : Profile S)

theorem Ix.elems_opt (a : Ix) : (Ix.opt a).elems = none :: a.elems.map some := rfl

/-- the sum over a cloned chance node: the copies' weights add up -/
theorem ICC.sum_tgt {ι : Ix} (p : (Ix.opt ι).T → K) (child : (Ix.opt ι).T → GTree S O K)
    (F : GTree S O K → K) (a b : K) (hab : a + b = p none) :
    ((Ix.opt (.opt ι)).elems.map fun j =>
        (j.elim a fun k => k.elim b fun i => p (some i)) * F (j.elim (child none) child)).sum =
      ((Ix.opt ι).elems.map fun j => p j * F (child j)).sum := by
  simp only [Ix.elems_opt, List.map_cons, List.sum_cons, List.map_map, Function.comp_def,
    Option.elim]
  rw [← hab]
  ring

theorem ICC.vmin_root {t t' : GTree S O K} (l : ICC t t') (ht : t.WF) (ht' : t'.WF) :
    vmin ag G ε σ τ t = vmin ag G ε σ τ t' := by
  cases l with
  | clone ι p child a b hab =>
    rw [vmin_chance ag G ε σ τ ht.chance.1, ICC.tgt, vmin_chance ag G ε σ τ ht'.chance.1]
    exact (ICC.sum_tgt p child (vmin ag G ε σ τ) a b hab).symm

theorem ICC.vmax_root {t t' : GTree S O K} (l : ICC t t') (ht : t.WF) (ht' : t'.WF) :
    vmax ag G ε σ τ t = vmax ag G ε σ τ t' := by
  cases l with
  | clone ι p child a b hab =>
    rw [vmax_chance ag G ε σ τ ht.chance.1, ICC.tgt, vmax_chance ag G ε σ τ ht'.chance.1]
    exact (ICC.sum_tgt p child (vmax ag G ε σ τ) a b hab).symm

/-- along a derivation of clones, for fixed profiles -/
theorem Ctx.ICC_vmin_eq : ∀ {t t' : GTree S O K} (_ : Ctx (SigHom.id S) ICC t t'), t.WF → t'.WF →
    vmin ag G ε σ τ t = vmin ag G ε σ τ t'
  | _, _, .outcome _, _, _ => rfl
  | _, _, .here l, ht, ht' => ICC.vmin_root ag G ε σ τ l ht ht'
  | _, _, .decision y hc, ht, ht' => by
      rw [vmin_decision, vmin_decision]
      exact Ctx.ICC_vmin_eq (hc _) (ht.decision _) (ht'.decision _)
  | _, _, .ambiguity ι hc, ht, ht' => by
      rw [vmin_ambiguity, vmin_ambiguity]
      exact lmin_congr _ fun i _ => Ctx.ICC_vmin_eq (hc i) (ht.ambiguity i) (ht'.ambiguity i)
  | _, _, .chance ι p hc, ht, ht' => by
      rw [vmin_chance ag G ε σ τ ht.chance.1, vmin_chance ag G ε σ τ ht'.chance.1]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [Ctx.ICC_vmin_eq (hc i) (ht.chance.2.2 i) (ht'.chance.2.2 i)]

theorem Ctx.ICC_vmax_eq : ∀ {t t' : GTree S O K} (_ : Ctx (SigHom.id S) ICC t t'), t.WF → t'.WF →
    vmax ag G ε σ τ t = vmax ag G ε σ τ t'
  | _, _, .outcome _, _, _ => rfl
  | _, _, .here l, ht, ht' => ICC.vmax_root ag G ε σ τ l ht ht'
  | _, _, .decision y hc, ht, ht' => by
      rw [vmax_decision, vmax_decision]
      exact Ctx.ICC_vmax_eq (hc _) (ht.decision _) (ht'.decision _)
  | _, _, .ambiguity ι hc, ht, ht' => by
      rw [vmax_ambiguity, vmax_ambiguity]
      exact lmax_congr _ fun i _ => Ctx.ICC_vmax_eq (hc i) (ht.ambiguity i) (ht'.ambiguity i)
  | _, _, .chance ι p hc, ht, ht' => by
      rw [vmax_chance ag G ε σ τ ht.chance.1, vmax_chance ag G ε σ τ ht'.chance.1]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [Ctx.ICC_vmax_eq (hc i) (ht.chance.2.2 i) (ht'.chance.2.2 i)]

theorem Ctx.ICC_gammaT_eq {t t' : GTree S O K} (h : Ctx (SigHom.id S) ICC t t') (ht : t.WF)
    (ht' : t'.WF) : gammaT ag G ε t = gammaT ag G ε t' :=
  pmin_congr fun σ => pmin_congr fun τ => Ctx.ICC_vmin_eq ag G ε σ τ h ht ht'

end clone

/-! ### Positions and steps along a derivation of clones -/

section positions

/-- the subtrees at a position of the cloned tree and at its image are related by clones -/
theorem ICC.at_local {t t' : GTree S O K} (l : ICC t t') (q' : Path t') :
    Nonempty (Ctx (SigHom.id S) ICC (ICC.bk l q').subtree q'.subtree) := by
  cases l with
  | clone ι p child a b hab =>
    cases q' with
    | here => exact ⟨.here (.clone ι p child a b hab)⟩
    | cons s q =>
      cases s with
      | chn j =>
        cases j with
        | none => exact ⟨Ctx.refl ICC _⟩
        | some k => exact ⟨Ctx.refl ICC _⟩

theorem Ctx.ICC_at : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) ICC T T') (q' : Path T'),
    Nonempty (Ctx (SigHom.id S) ICC (h.back ICC.bk q').subtree q'.subtree)
  | _, _, .outcome o, .here => ⟨.outcome o⟩
  | _, _, .here l, q' => ICC.at_local l q'
  | _, _, .decision y hc, .here => ⟨.decision y hc⟩
  | _, _, .decision _ hc, .cons (.dec b) q' => Ctx.ICC_at (hc b) q'
  | _, _, .ambiguity ι hc, .here => ⟨.ambiguity ι hc⟩
  | _, _, .ambiguity _ hc, .cons (.amb i) q' => Ctx.ICC_at (hc i) q'
  | _, _, .chance ι p hc, .here => ⟨.chance ι p hc⟩
  | _, _, .chance _ _ hc, .cons (.chn i) q' => Ctx.ICC_at (hc i) q'

/-- matching decision steps of related trees have related targets -/
theorem Ctx.ICC_step {t t' : GTree S O K} (h : Ctx (SigHom.id S) ICC t t') (s : Step t)
    (s' : Step t') {y : S.Y} {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩)
    (hs' : s'.actAt = some ⟨y, a⟩) :
    Nonempty (Ctx (SigHom.id S) ICC s.target s'.target) := by
  cases h with
  | outcome o => cases s'
  | here l =>
    cases l
    cases s'
    simp [Step.actAt] at hs'
  | decision y₀ hc =>
    cases s' with
    | dec b' =>
      cases s with
      | dec b =>
        simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at hs hs'
        obtain ⟨rfl, hb⟩ := hs
        have hb' : b = b' := (eq_of_heq hb).trans (eq_of_heq hs'.2).symm
        subst hb'
        exact ⟨hc b⟩
  | ambiguity ι hc => cases s'; simp [Step.actAt] at hs'
  | chance ι p hc => cases s'; simp [Step.actAt] at hs'

/-- related trees have the same label -/
theorem Ctx.ICC_label {t t' : GTree S O K} (h : Ctx (SigHom.id S) ICC t t') {y : S.Y}
    (hy : t'.label? = some y) : t.label? = some y := by
  cases h with
  | outcome o => simp [GTree.label?] at hy
  | here l => cases l; simp [GTree.label?] at hy
  | decision y₀ hc => exact hy
  | ambiguity ι hc => simp [GTree.label?] at hy
  | chance ι p hc => simp [GTree.label?] at hy

/-- every labelled position of the original tree is the image of one with the same label -/
theorem ICC.surj_local {t t' : GTree S O K} (l : ICC t t') (q : Path t) (y : S.Y)
    (hy : q.subtree.label? = some y) : ∃ q' : Path t', ICC.bk l q' = q ∧ q'.subtree.label? = some y := by
  cases l with
  | clone ι p child a b hab =>
    cases q with
    | here => simp [GTree.label?] at hy
    | cons s q =>
      cases s with
      | chn j =>
        cases j with
        | none => exact ⟨.cons (.chn none) q, rfl, hy⟩
        | some i => exact ⟨.cons (.chn (some (some i))) q, rfl, hy⟩

end positions

/-! ### The prefix lists -/

section corr
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem ICC.corr {t t' : GTree S O K} (l : ICC t t') (Kt : GTree S O K → GTree S O K → Prop)
    (hrefl : ∀ t, Kt t t) (q' : Path t') :
    Corr (PrefixCorr ag G (ICC.bk l) Kt) (ZeroPrefix ag G) (ZeroPrefix' ag G)
      (ICC.bk l q').prefixes q'.prefixes := by
  cases l with
  | clone ι p child a b hab =>
    cases q' with
    | here => exact .nil
    | cons s q =>
      cases s with
      | chn j =>
        cases j with
        | none =>
          refine .skip (Or.inl rfl) (.skip' rfl ?_)
          exact Corr.map_refl q.prefixes _ _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩
        | some k =>
          refine .skip (Or.inl rfl) (.skip' rfl ?_)
          exact Corr.map_refl q.prefixes _ _ fun x _ => ⟨rfl, rfl, rfl, hrefl _⟩

/-- the prefix lists along a derivation of clones correspond, with related step targets -/
theorem Ctx.ICC_corr {T T' : GTree S O K} (h : Ctx (SigHom.id S) ICC T T') (hT : T.WF) (q' : Path T') :
    Corr (PrefixCorr ag G (h.back ICC.bk) fun t t' => Nonempty (Ctx (SigHom.id S) ICC t t'))
      (ZeroPrefix ag G) (ZeroPrefix' ag G) (h.back ICC.bk q').prefixes q'.prefixes :=
  Ctx.corr_prefixes ag G ICC.bk (fun t t' => Nonempty (Ctx (SigHom.id S) ICC t t'))
    (fun _ => False) (fun _ => False) h (fun h₀ _ _ _ _ => ⟨h₀⟩)
    (fun l _ _ _ _ q' => ICC.corr ag G l _ (fun t => ⟨Ctx.refl ICC t⟩) q')
    hT (UniqM.false T) (UniqM.false T') q'

/-- path sums along a derivation of clones, for increments that agree at corresponding
group decisions -/
theorem Ctx.ICC_pathSum_eq {T T' : GTree S O K} (h : Ctx (SigHom.id S) ICC T T') (hT : T.WF)
    (Δ : (q : Path T) → Step q.subtree → K) (Δ' : (q : Path T') → Step q.subtree → K)
    (hΔ : ∀ (q' : Path T') (s : Step (h.back ICC.bk q').subtree) (s' : Step q'.subtree) (y : S.Y)
      (a : S.Act y), q'.subtree.isGdec ag G = true → s.actAt = some ⟨y, a⟩ →
        s'.actAt = some ⟨y, a⟩ → Nonempty (Ctx (SigHom.id S) ICC s.target s'.target) →
        Δ (h.back ICC.bk q') s = Δ' q' s')
    (hZ : ∀ (q : Path T) (s : Step q.subtree),
      (∃ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ ∧ ∀ b : S.Act y, b = a) → Δ q s = 0)
    (q' : Path T') : pathSum ag G T' Δ' q' = pathSum ag G T Δ (h.back ICC.bk q') := by
  unfold pathSum
  refine ((Ctx.ICC_corr ag G h hT q').sum_eq ?_ ?_ ?_).symm
  · rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    subst h1
    simp only [h2]
    split_ifs with hg
    · obtain ⟨y, a, ha⟩ := Step.exists_actAt_of_isGdec hg x2'
      exact hΔ x1' x2 x2' y a hg (h3.trans ha) ha h4
    · rfl
  · rintro ⟨x1, x2⟩ (h | h)
    · simp [h]
    · simp only
      split_ifs
      · exact hZ x1 x2 h
      · rfl
  · rintro ⟨x1, x2⟩ h
    simp [ZeroPrefix'] at h
    simp [h]

end corr

/-! ### lbods -/

section lbods
variable {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]

theorem ICC.gammaT_at {T T' : GTree S O K} (h : Ctx (SigHom.id S) ICC T T') (hT : T.WF) (hT' : T'.WF)
    (q' : Path T') : gammaT ag G ε (h.back ICC.bk q').subtree = gammaT ag G ε q'.subtree :=
  let ⟨c⟩ := Ctx.ICC_at h q'
  Ctx.ICC_gammaT_eq ag G ε c (hT.subtree _) (hT'.subtree _)

theorem ICC.gammaT_step {t t' : GTree S O K} (c : Ctx (SigHom.id S) ICC t t') (ht : t.WF) (ht' : t'.WF)
    (s : Step t) (s' : Step t') {y : S.Y} {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩)
    (hs' : s'.actAt = some ⟨y, a⟩) : gammaT ag G ε s.target = gammaT ag G ε s'.target :=
  let ⟨c'⟩ := Ctx.ICC_step c s s' hs hs'
  Ctx.ICC_gammaT_eq ag G ε c'
    (ht.subtree (.cons s .here)) (ht'.subtree (.cons s' .here))

theorem ICC.Rb_lbods_eq {T T' : GTree S O K} (h : Ctx (SigHom.id S) ICC T T') (hT : T.WF) (hT' : T'.WF)
    (q' : Path T') : Rb_lbods ag G ε T' q' = Rb_lbods ag G ε T (h.back ICC.bk q') := by
  unfold Rb_lbods
  refine Ctx.ICC_pathSum_eq ag G h hT _ _ (fun x1' x2 x2' y a _ hs hs' ⟨c⟩ => ?_)
    (fun q s hs => dgamma_eq_zero_of_single ag G ε hs) q'
  unfold dgamma dgammaT
  have hx := Ctx.ICC_at h x1'
  obtain ⟨cx⟩ := hx
  have h1 : (h.back ICC.bk x1').subtree.WF := hT.subtree _
  have h2 : x1'.subtree.WF := hT'.subtree _
  rw [ICC.gammaT_at h hT hT' x1']
  have hc1 := hT.subtree ((h.back ICC.bk x1').snoc x2)
  have hc2 := hT'.subtree (x1'.snoc x2')
  rw [Path.subtree_snoc] at hc1 hc2
  rw [Ctx.ICC_gammaT_eq ag G ε c hc1 hc2]

theorem ICC.Rf_lbods_eq {T T' : GTree S O K} (h : Ctx (SigHom.id S) ICC T T') (hT : T.WF) (hT' : T'.WF)
    (q' : Path T') (hq' : q'.subtree.isDecision = true) :
    Rf_lbods ag G ε T' q' = Rf_lbods ag G ε T (h.back ICC.bk q') := by
  obtain ⟨y, hy⟩ := GTree.label?_of_isDecision hq'
  obtain ⟨c⟩ := Ctx.ICC_at h q'
  unfold Rf_lbods
  refine (stepMax_congr_dec _ _ (h.back ICC.bk q') q' (Ctx.ICC_label c hy) hy
    fun s s' a hs1 hs2 => ?_).symm
  unfold dgamma dgammaT
  rw [ICC.gammaT_at h hT hT' q', ICC.gammaT_step c (hT.subtree _) (hT'.subtree _) s s' hs1 hs2]

end lbods

theorem lbods_ICC : (lbods K).ICC := by
  intro I O _ S ag T T' hT hT' h ε _ G _ q'
  exact ⟨fun _ => ICC.Rb_lbods_eq h hT hT' q', fun hd => ICC.Rf_lbods_eq h hT hT' q' hd⟩

/-! ### quwods -/

section quwods
variable {ag : OwnerMap S I} {G : Group I} {ε : Event O} [DecidablePred ε]

/-- `λ` is bounded by a class-wise bound on the greatest likelihoods over the resolutions -/
theorem lam_le_of_vmax {IM : InfoModel I S O K} {T T' : GTree S O K} {p : Path T} {p' : Path T'}
    (σ : Profile S)
    (h : ∀ q' ∈ IM.cls T' ag G p', ∀ τ : Profile S, ∃ q ∈ IM.cls T ag G p, ∃ τ₂ : Profile S,
      vmax ag G ε σ τ q'.subtree ≤ vmax ag G ε σ τ₂ q.subtree) :
    lam IM ag G ε T' p' σ ≤ lam IM ag G ε T p σ := by
  unfold lam
  refine pmax_le fun τ' => rmax_le fun r' => cmax_le IM ag G fun q' hq' => ?_
  obtain ⟨q, hq, τ, hv⟩ := h q' hq' τ'
  obtain ⟨r, hr⟩ := exists_rmax_eq fun r => like ag G ε σ τ q.subtree r
  calc likeAt ag G ε σ τ' T' r' q' = like ag G ε σ τ' q'.subtree (r'.restrict q') := rfl
    _ ≤ vmax ag G ε σ τ' q'.subtree := le_rmax (fun r => like ag G ε σ τ' q'.subtree r) _
    _ ≤ vmax ag G ε σ τ q.subtree := hv
    _ = likeAt ag G ε σ τ T ((Res.default T).extend q r) q := by
        rw [likeAt_extend]; exact hr
    _ ≤ cmax IM ag G T p fun q₁ => likeAt ag G ε σ τ T ((Res.default T).extend q r) q₁ :=
        le_cmax IM ag G p _ hq
    _ ≤ rmax T fun r => cmax IM ag G T p fun q => likeAt ag G ε σ τ T r q := le_rmax _ _
    _ ≤ pmax fun τ => rmax T fun r => cmax IM ag G T p fun q => likeAt ag G ε σ τ T r q :=
        le_pmax _ _

theorem ICC.vmax_at {T T' : GTree S O K} (h : Ctx (SigHom.id S) ICC T T') (hT : T.WF) (hT' : T'.WF)
    (σ τ : Profile S) (q' : Path T') :
    vmax ag G ε σ τ (h.back ICC.bk q').subtree = vmax ag G ε σ τ q'.subtree :=
  let ⟨c⟩ := Ctx.ICC_at h q'
  Ctx.ICC_vmax_eq ag G ε σ τ c (hT.subtree _) (hT'.subtree _)

theorem ICC.back_label {T T' : GTree S O K} (h : Ctx (SigHom.id S) ICC T T') (q' : Path T') {y : S.Y}
    (hy : q'.subtree.label? = some y) : (h.back ICC.bk q').subtree.label? = some y :=
  let ⟨c⟩ := Ctx.ICC_at h q'
  Ctx.ICC_label c hy

theorem ICC.lam_eq {T T' : GTree S O K} (h : Ctx (SigHom.id S) ICC T T') (hT : T.WF) (hT' : T'.WF)
    (p' : Path T') {y : S.Y} (hp' : p'.subtree.label? = some y) (σ : Profile S) :
    lam ownerInfo ag G ε T' p' σ = lam ownerInfo ag G ε T (h.back ICC.bk p') σ := by
  have hp := ICC.back_label h p' hp'
  apply le_antisymm
  · refine lam_le_of_vmax σ fun q' hq' τ => ⟨h.back ICC.bk q', ?_, τ, ?_⟩
    · exact (ownerInfo_mem_cls ag G hp _).2
        (ICC.back_label h q' ((ownerInfo_mem_cls ag G hp' q').1 hq'))
    · rw [ICC.vmax_at h hT hT' σ τ q']
  · refine lam_le_of_vmax σ fun q hq τ => ?_
    have hqy := (ownerInfo_mem_cls ag G hp q).1 hq
    obtain ⟨q', hq', hy'⟩ := Ctx.back_surj ICC.bk (fun _ => True) h
      (fun l _ q y _ hy => ICC.surj_local l q y hy) q y trivial hqy
    refine ⟨q', (ownerInfo_mem_cls ag G hp' q').2 hy', τ, ?_⟩
    rw [← ICC.vmax_at h hT hT' σ τ q', hq']

theorem ICC.mu_eq {T T' : GTree S O K} (h : Ctx (SigHom.id S) ICC T T') (hT : T.WF) (hT' : T'.WF)
    (p' : Path T') {y : S.Y} (hp' : p'.subtree.label? = some y) :
    mu ownerInfo ag G ε T' p' = mu ownerInfo ag G ε T (h.back ICC.bk p') :=
  pmin_congr fun σ => ICC.lam_eq h hT hT' p' hp' σ

theorem ICC.muActDec_eq {T T' : GTree S O K} (h : Ctx (SigHom.id S) ICC T T') (hT : T.WF) (hT' : T'.WF)
    (p' : Path T') {y : S.Y} (hp' : p'.subtree.label? = some y) (y' : S.Y) (a : S.Act y') :
    muActDec ownerInfo ag G ε T' p' y' a = muActDec ownerInfo ag G ε T (h.back ICC.bk p') y' a :=
  pmin_congr fun _ => ICC.lam_eq h hT hT' p' hp' _

theorem ICC.Rb_quwods_eq {T T' : GTree S O K} (h : Ctx (SigHom.id S) ICC T T') (hT : T.WF) (hT' : T'.WF)
    (q' : Path T') :
    Rb_quwods ownerInfo ag G ε T' q' = Rb_quwods ownerInfo ag G ε T (h.back ICC.bk q') := by
  unfold Rb_quwods
  refine Ctx.ICC_pathSum_eq ag G h hT _ _ (fun x1' s s' y a _ hs1 hs2 _ => ?_)
    (fun q s hs => dmu_eq_zero_of_single ag G ε q s (single_of_zeroPrefix hs)) q'
  have hy := Step.label_of_actAt s' hs2
  unfold dmu muAct
  rw [hs1, hs2]
  simp only
  rw [ICC.muActDec_eq h hT hT' x1' hy y a, ICC.mu_eq h hT hT' x1' hy]

theorem ICC.Rf_quwods_eq {T T' : GTree S O K} (h : Ctx (SigHom.id S) ICC T T') (hT : T.WF) (hT' : T'.WF)
    (q' : Path T') (hq' : q'.subtree.isDecision = true) :
    Rf_quwods ownerInfo ag G ε T' q' = Rf_quwods ownerInfo ag G ε T (h.back ICC.bk q') := by
  obtain ⟨y, hy⟩ := GTree.label?_of_isDecision hq'
  rw [Rf_quwods_eq_lmax ag G ε q' hy, Rf_quwods_eq_lmax ag G ε _ (ICC.back_label h q' hy)]
  exact lmax_congr _ fun a _ => by
    rw [ICC.muActDec_eq h hT hT' q' hy y a, ICC.mu_eq h hT hT' q' hy]

end quwods

theorem quwods_ICC : (quwods (ownerInfos K)).ICC := by
  intro I O _ S ag T T' hT hT' h ε _ G _ q'
  exact ⟨fun _ => ICC.Rb_quwods_eq h hT hT' q', fun hd => ICC.Rf_quwods_eq h hT hT' q' hd⟩

/-! ### clbodm -/

section clbodm
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem ICC.certain_root {t t' : GTree S O K} (l : ICC t t') : t.certain ε = t'.certain ε := by
  cases l with
  | clone ι p child a b hab =>
    simp only [GTree.certain]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine ⟨fun h j _ => ?_, fun h i _ => h (some i) (Ix.mem_elems _ _)⟩
    cases j with
    | none => exact h none (Ix.mem_elems _ _)
    | some k => exact h k (Ix.mem_elems _ _)

theorem ICC.localSpec_clbodm : LocalSpec_clbodm (K := K) ag G ε ICC ICC.bk (fun _ => True) where
  root l _ _ := ICC.certain_root ε l
  pos l _ _ q' _ := by
    cases l with
    | clone ι p child a b hab =>
      cases q' with
      | here => exact ICC.certain_root ε (.clone ι p child a b hab)
      | cons s q =>
        cases s with
        | chn j => cases j <;> rfl
  corr l _ _ Kt hrefl q' := ICC.corr ag G l Kt hrefl q'

end clbodm

theorem clbodm_ICC : (clbodm K).ICC := by
  intro I O _ S ag T T' hT _ h ε _ G _ q'
  exact ⟨fun _ => (Ctx.simSpec_clbodm ICC.bk h hT (fun _ _ => trivial)
    (ICC.localSpec_clbodm ag G ε)).Rb_clbodm_eq q', fun _ => rfl⟩

/-- strict causation sees neither probabilities nor labels: (ICCd) from (ICC) -/
theorem clbodm_ICCd : (clbodm K).ICCd := by
  intro I O _ S S₁ φ ag ag₁ hag T T' T₁ d m hT hT' _ _ _ ε _ G q
  refine ⟨fun hq => ?_, fun _ => rfl⟩
  have h1 := m.Rb_clbodm_eq (ε := ε) (ε' := ε) G hag (fun _ => Iff.rfl) q
  have h2 := ((clbodm_ICC (K := K)) S ag hT hT' d ε G trivial q).1 hq
  exact h1.symm.trans h2

/-- (ICP) from (ICPs) -/
theorem clbodm_ICP : (clbodm K).ICP := by
  intro I O _ S S₁ φ ag ag₁ hag T T' T₁ d m hT hT' _ _ _ ε _ G q
  refine ⟨fun hq => ?_, fun _ => rfl⟩
  have h1 := m.Rb_clbodm_eq (ε := ε) (ε' := ε) G hag (fun _ => Iff.rfl) q
  have h2 := ((clbodm_ICPs (K := K)) S ag hT hT' d ε G trivial q).1 hq
  exact h1.symm.trans h2

end Responsibility
