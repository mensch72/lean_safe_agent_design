import Responsibility.Results.RecallGSA
import Responsibility.Results.RecallDom
import Responsibility.Results.RecallPAMt

/-!
# (PAMpgr) for eodpsuw and eodksuw: the analysis in the old tree

`Results/ClaimsDPAM.lean` defines (PAMpgr) and sketches the argument.  This file carries out the
part of the argument that lives in the *old* tree `T`: a scenario `(τ, r)` is fixed, together
with an own past `h₀` that agrees with the group's history along the path.

* Under perfect group recall every nonempty cell of an information set is the cell of `h₀`, so
  eodpsuw's term at a decision node `x` of the group with label `y` and action `a` is
  `ω_a(x) − ω(x)` with `ω(x) = min_σ C_x(σ)` and `ω_a(x) = min_σ C_x(σ[y := a])`, where `C_x` is
  the chance-weighted likelihood over the cell of `h₀` (`riskZ_eodpsuw_Dec_pgr`); eodksuw's term is the
  same bracket times the membership `m(x)/Z*(x)` (`riskZ_eodksuw_Dec_pgr`).
* The removal of the action `a₀ = e.symm none` at the node `qv` with the unique label `y₀`
  replaces every minimum `min_σ` by the minimum over the profiles with `σ(y₀) ≠ a₀`
  (`mR`).  The *key step* (`ksl`): if the next decision node `w` of the group after `x·a` has
  label `z`, then the increase of `ω_a(x)` is at most the increase of `ω(w)`, in the
  unnormalised form `Λ_y`, `Λ_z` (the cell sums).  It rests on the decomposition of the
  likelihood at the root into the members' contributions and a rest (`likeSplit_eq`,
  `Results/RecallDom.lean`), applied at `y` and at `z`, and on the disjointness of the labels
  inside and outside the subtrees of an information set under perfect group recall.
* The cell masses decrease along the path (`cellMass_le_of_out`, `zStar_le_of_out`), so the
  normalised increases telescope: the sum of the changes of the terms along the path to `qv`
  is at most `−u(x₁) ≤ 0` (`tele`), and the terms below `qv` do not change.

The result is `pathSum_DlR_le` (`Dl`, `DlR`: the terms before and after the removal, for a
normaliser `N`, `N = cellMass` for eodpsuw and `N = zStar` for eodksuw).  The transport from the
new tree is in `Results/RecallPAMpgrT.lean`.
-/

set_option linter.deprecated false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

namespace RecallPAMpgr

/-! ### The rest of the likelihood outside the subtrees of an information set -/

section rest
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (H : Group I) (ε : Event O)
  [DecidablePred ε]

theorem likeRest_nonneg (y : S.Y) (σ τ : Profile S) : ∀ (t : GTree S O K), t.WF → ∀ r : Res t,
    0 ≤ likeRest ag H ε y σ τ t r
  | .outcome _, _, _ => by simp only [likeRest]; split_ifs <;> norm_num
  | .decision y' child, ht, r => by
      by_cases hy : y' = y
      · simp only [likeRest, if_pos hy]; exact le_rfl
      · simp only [likeRest, if_neg hy]
        exact likeRest_nonneg y σ τ _ (ht.decision _) _
  | .ambiguity _ child, ht, (i, r) => likeRest_nonneg y σ τ (child i) (ht.ambiguity i) (r i)
  | .chance ι p child, ht, r => by
      simp only [likeRest]
      exact List.sum_nonneg fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        exact mul_nonneg (ht.chance.1 i) (likeRest_nonneg y σ τ (child i) (ht.chance.2.2 i) (r i))

theorem likeRest_congr (y : S.Y) {σ σ' : Profile S} (τ : Profile S) : ∀ (t : GTree S O K),
    (∀ z ∈ t.outLabels y, ag z ∈ H → σ z = σ' z) → ∀ r : Res t,
    likeRest ag H ε y σ τ t r = likeRest ag H ε y σ' τ t r
  | .outcome _, _, _ => rfl
  | .decision y' child, h, r => by
      by_cases hy : y' = y
      · simp only [likeRest, if_pos hy]
      · have h1 : ag y' ∈ H → σ y' = σ' y' := h y' (by simp [GTree.outLabels, hy])
        have h2 : ∀ a, ∀ z ∈ (child a).outLabels y, ag z ∈ H → σ z = σ' z := fun a z hz =>
          h z (by
            simp only [GTree.outLabels, if_neg hy, List.mem_cons, List.mem_flatMap]
            exact Or.inr ⟨a, Ix.mem_elems _ a, hz⟩)
        simp only [likeRest, if_neg hy]
        by_cases hG : ag y' ∈ H
        · rw [if_pos hG, if_pos hG, h1 hG]
          exact likeRest_congr y τ _ (h2 _) _
        · rw [if_neg hG, if_neg hG]
          exact likeRest_congr y τ _ (h2 _) _
  | .ambiguity _ child, h, (i, r) =>
      likeRest_congr y τ (child i) (fun z hz => h z (by
        simp only [GTree.outLabels, List.mem_flatMap]; exact ⟨i, Ix.mem_elems _ i, hz⟩)) (r i)
  | .chance _ p child, h, r => by
      simp only [likeRest]
      congr 1
      refine List.map_congr_left fun i _ => ?_
      rw [likeRest_congr y τ (child i) (fun z hz => h z (by
        simp only [GTree.outLabels, List.mem_flatMap]; exact ⟨i, Ix.mem_elems _ i, hz⟩)) (r i)]

/-- if every node of label `z` lies below a node of label `y`, the rest outside `y` is at most
the rest outside `z` -/
theorem likeRest_le (y z : S.Y) (σ τ : Profile S) : ∀ (t : GTree S O K), t.WF →
    z ∉ t.outLabels y → ∀ r : Res t, likeRest ag H ε y σ τ t r ≤ likeRest ag H ε z σ τ t r
  | .outcome _, _, _, _ => le_rfl
  | .decision y' child, ht, hz, r => by
      by_cases hy : y' = y
      · rw [show likeRest ag H ε y σ τ (.decision y' child) r = 0 by simp [likeRest, hy]]
        exact likeRest_nonneg ag H ε z σ τ _ ht r
      · have hz' : y' ≠ z := fun e => hz (by subst e; simp [GTree.outLabels, hy])
        have h2 : ∀ a, z ∉ (child a).outLabels y := fun a h => hz (by
          simp only [GTree.outLabels, if_neg hy, List.mem_cons, List.mem_flatMap]
          exact Or.inr ⟨a, Ix.mem_elems _ a, h⟩)
        simp only [likeRest, if_neg hy, if_neg hz']
        exact likeRest_le y z σ τ _ (ht.decision _) (h2 _) _
  | .ambiguity _ child, ht, hz, (i, r) =>
      likeRest_le y z σ τ (child i) (ht.ambiguity i) (fun h => hz (by
        simp only [GTree.outLabels, List.mem_flatMap]; exact ⟨i, Ix.mem_elems _ i, h⟩)) (r i)
  | .chance _ p child, ht, hz, r => by
      simp only [likeRest]
      refine List.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ht.chance.1 i)
      exact likeRest_le y z σ τ (child i) (ht.chance.2.2 i) (fun h => hz (by
        simp only [GTree.outLabels, List.mem_flatMap]; exact ⟨i, Ix.mem_elems _ i, h⟩)) (r i)

/-- the likelihood of the sure event is `1` -/
theorem like_true (σ τ : Profile S) : ∀ (t : GTree S O K), t.WF → ∀ r : Res t,
    like ag H (fun _ => True) σ τ t r = 1
  | .outcome _, _, _ => by simp [like]
  | .decision y child, ht, r => by
      simp only [like]
      exact like_true σ τ _ (ht.decision _) _
  | .ambiguity _ child, ht, (i, r) => like_true σ τ (child i) (ht.ambiguity i) (r i)
  | .chance ι p child, ht, r => by
      simp only [like]
      rw [List.map_congr_left fun i _ => by rw [like_true σ τ (child i) (ht.chance.2.2 i) (r i),
        mul_one]]
      exact ht.chance.2.1

/-- the reached mass of the nodes of label `y` is one minus the mass that avoids them -/
theorem sum_wtR_eq (h τ : Profile S) {T : GTree S O K} (hT : T.WF) (r : Res T) (y : S.Y) :
    ((positionsWithLabel y T).map fun q => wtR (combine ag H h τ) r q * 1).sum =
      1 - likeRest ag H (fun _ => True) y h τ T r := by
  have e := likeSplit_eq ag H (fun _ => True) y h h τ T hT r
  rw [likeSplit_self, like_true ag H h τ T hT r] at e
  have e2 : ((positionsWithLabel y T).map fun q =>
      wtR (combine ag H h τ) r q * likeAt ag H (fun _ => True) h τ T r q).sum =
      ((positionsWithLabel y T).map fun q => wtR (combine ag H h τ) r q * 1).sum := by
    congr 1
    refine List.map_congr_left fun q _ => ?_
    unfold likeAt
    rw [like_true ag H h τ _ (hT.subtree q)]
  linarith

theorem sum_wtR_le_of_out (h τ : Profile S) {T : GTree S O K} (hT : T.WF) (r : Res T) {y z : S.Y}
    (hz : z ∉ T.outLabels y) :
    ((positionsWithLabel z T).map fun q => wtR (combine ag H h τ) r q * 1).sum ≤
      ((positionsWithLabel y T).map fun q => wtR (combine ag H h τ) r q * 1).sum := by
  rw [sum_wtR_eq ag H h τ hT r y, sum_wtR_eq ag H h τ hT r z]
  linarith [likeRest_le ag H (fun _ => True) y z h τ T hT hz r]

theorem cellMass_le_of_out {T : GTree S O K} (hT : T.WF) {x w : Path T} {y z : S.Y}
    (hx : x.subtree.label? = some y) (hw : w.subtree.label? = some z) (hz : z ∉ T.outLabels y)
    (τ h : Profile S) (r : Res T) :
    cellMass ownerInfo ag H T τ h r w ≤ cellMass ownerInfo ag H T τ h r x := by
  rw [cellMass_eq_sum ag H hx, cellMass_eq_sum ag H hw]
  exact sum_wtR_le_of_out ag H h τ hT r hz

theorem zStar_le_of_out {T : GTree S O K} (hT : T.WF) {x w : Path T} {y z : S.Y}
    (hx : x.subtree.label? = some y) (hw : w.subtree.label? = some z) (hz : z ∉ T.outLabels y) :
    zStar ownerInfo ag H T w ≤ zStar ownerInfo ag H T x :=
  pmax_le fun τ => rmax_le fun r => pmax_le fun h =>
    (cellMass_le_of_out ag H hT hx hw hz τ h r).trans (cellMass_le_zStar ownerInfo ag H τ h r x)

end rest


/-! ### Labels under perfect group recall -/

section labels
variable {I : Type} [DecidableEq I]

theorem mem_decLabels_of_occ {u : S.Y} {t : GTree S O K} (h : Occ u t) : u ∈ t.decLabels :=
  let ⟨q, hq⟩ := h; GTree.mem_decLabels_of_label q hq

/-- a label inside the subtrees of the nodes of label `y` occurs in one of these subtrees -/
theorem exists_of_mem_inLabels {y : S.Y} : ∀ {t : GTree S O K} {z : S.Y}, z ∈ t.inLabels y →
    ∃ q : Path t, q.subtree.label? = some y ∧ z ∈ q.subtree.decLabels
  | .outcome _, _, h => by simp [GTree.inLabels] at h
  | .decision y' child, z, h => by
      by_cases hy : y' = y
      · simp only [GTree.inLabels, if_pos hy] at h
        exact ⟨.here, by simp [GTree.label?, hy], h⟩
      · simp only [GTree.inLabels, if_neg hy, List.mem_flatMap] at h
        obtain ⟨a, -, ha⟩ := h
        obtain ⟨q, hq, hz⟩ := exists_of_mem_inLabels ha
        exact ⟨.cons (.dec a) q, hq, hz⟩
  | .ambiguity _ child, z, h => by
      simp only [GTree.inLabels, List.mem_flatMap] at h
      obtain ⟨i, -, hi⟩ := h
      obtain ⟨q, hq, hz⟩ := exists_of_mem_inLabels hi
      exact ⟨.cons (.amb i) q, hq, hz⟩
  | .chance _ _ child, z, h => by
      simp only [GTree.inLabels, List.mem_flatMap] at h
      obtain ⟨i, -, hi⟩ := h
      obtain ⟨q, hq, hz⟩ := exists_of_mem_inLabels hi
      exact ⟨.cons (.chn i) q, hq, hz⟩

variable {ag : OwnerMap S I} {G : Group I} {T : GTree S O K} (hT : T.WF)
  (hpgr : T.PerfectGroupRecall ag G)

section pair
variable {xy wz : Path T} {y z : S.Y} {a : S.Act y} (hxy : xy.subtree.label? = some y)
  (hwz : wz.subtree.label? = some z) (hyG : ag y ∈ G) (hzG : ag z ∈ G)
  (hg : wz.gHist ag G = xy.gHist ag G ++ [⟨y, a⟩])

include hpgr hwz hzG hg in
/-- every node of label `z` lies below a node of label `y` -/
theorem not_mem_outLabels : z ∉ T.outLabels y := by
  intro h
  obtain ⟨-, u, hu, he⟩ := exists_path_of_mem_outLabels ag G h
  rw [hpgr u wz z hzG hu hwz, hg] at he
  exact he ⟨y, a⟩ (by simp) rfl

include hpgr hwz hzG hg in
theorem inLabels_sub {u : S.Y} (hu : u ∈ T.inLabels z) : u ∈ T.inLabels y := by
  obtain ⟨w, hw, hu⟩ := exists_of_mem_inLabels hu
  have he : (⟨y, a⟩ : Σ y : S.Y, S.Act y) ∈ w.gHist ag G := by
    rw [hpgr w wz z hzG hw hwz, hg]; simp
  obtain ⟨x, hx, hxl, -, -⟩ := Path.mem_gHist ag G w he
  obtain ⟨rest, hrest⟩ := Path.exists_of_mem_prefixes w x hx
  subst hrest
  rw [Path.subtree_append] at hu
  exact mem_inLabels_of_subtree x.1 hxl (GTree.decLabels_subtree (Path.cons x.2 rest) hu)

include hpgr hxy hwz hyG hzG hg in
theorem not_mem_inLabels_self : y ∉ T.inLabels z := by
  intro h
  obtain ⟨w, hw, hy⟩ := exists_of_mem_inLabels h
  obtain ⟨ρ, hρ⟩ := GTree.exists_path_of_mem_decLabels hy
  have hu : (w.append ρ).subtree.label? = some y := by rw [Path.subtree_append]; exact hρ
  have e1 := hpgr (w.append ρ) xy y hyG hu hxy
  rw [Path.gHist_append, hpgr w wz z hzG hw hwz, hg] at e1
  have := congrArg List.length e1
  simp at this

include hT hpgr hxy hyG in
theorem hist_not_mem_inLabels {e : Σ y : S.Y, S.Act y} (he : e ∈ xy.gHist ag G) :
    e.1 ∉ T.inLabels y := by
  obtain ⟨x, hx, hl, hG, -⟩ := Path.mem_gHist ag G xy he
  exact inLabels_outLabels_disjoint ag G hpgr hyG (mem_outLabels_of_prefix hT xy hxy x hx hl) hG

end pair

end labels

/-! ### The cell sums and the key step -/

section key
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K}

/-- the unnormalised cell sum of the nodes of label `y` in the scenario `(τ, r)` with own past
`h₀`, as a function of the group's strategy -/
def Lam (h₀ τ : Profile S) (r : Res T) (y : S.Y) (σ : Profile S) : K :=
  ((positionsWithLabel y T).map fun q => wtR (combine ag G h₀ τ) r q * likeAt ag G ε σ τ T r q).sum

variable {ag G ε}

theorem Lam_congr (h₀ τ : Profile S) (r : Res T) (y : S.Y) {σ σ' : Profile S}
    (h : ∀ u ∈ T.inLabels y, σ u = σ' u) : Lam ag G ε h₀ τ r y σ = Lam ag G ε h₀ τ r y σ' := by
  unfold Lam
  congr 1
  refine List.map_congr_left fun q hq => ?_
  congr 1
  unfold likeAt
  exact like_congr_labels ag G ε q.subtree (fun u hu => ⟨h u (mem_inLabels_of_subtree q
    ((mem_positionsWithLabel y q).1 hq) (mem_decLabels_of_occ hu)), rfl⟩) _

variable (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G)
  {xy wz : Path T} {y z : S.Y} {a : S.Act y} (hxy : xy.subtree.label? = some y)
  (hwz : wz.subtree.label? = some z) (hyG : ag y ∈ G) (hzG : ag z ∈ G)
  (hg : wz.gHist ag G = xy.gHist ag G ++ [⟨y, a⟩]) (h₀ : Profile S)
  (hh₀ : ∀ e ∈ wz.gHist ag G, h₀ e.1 = e.2) (τ : Profile S) (r : Res T)

/-- the patched past: `h₀` at the labels of the history of `wz`, `σ` elsewhere -/
def patchL (wz : Path T) (h₀ σ : Profile S) : Profile S :=
  fun u => if u ∈ (wz.gHist ag G).map Sigma.fst then h₀ u else σ u

include hT hpgr hxy hwz hyG hzG hg hh₀ in
/-- the difference of the two cell sums is a difference of rests -/
theorem Lam_sub_eq (σ : Profile S) :
    Lam ag G ε h₀ τ r y (Function.update σ y a) - Lam ag G ε h₀ τ r z σ =
      likeRest ag G ε z (patchL (ag := ag) (G := G) wz h₀ σ) τ T r -
        likeRest ag G ε y (patchL (ag := ag) (G := G) wz h₀ σ) τ T r := by
  set h₁ := patchL (ag := ag) (G := G) wz h₀ σ with hh₁
  have hw1 : ∀ q : Path T, (q.subtree.label? = some y ∨ q.subtree.label? = some z) →
      wtR (combine ag G h₁ τ) r q = wtR (combine ag G h₀ τ) r q := by
    intro q hq
    unfold wtR
    rw [Path.reachP_combine_congr ag G h₁ h₀ τ r q fun e he => ?_]
    have he' : e ∈ wz.gHist ag G := by
      rcases hq with hq | hq
      · rw [hpgr q xy y hyG hq hxy] at he
        rw [hg]; exact List.mem_append_left _ he
      · rwa [hpgr q wz z hzG hq hwz] at he
    simp only [hh₁, patchL]
    rw [if_pos (List.mem_map_of_mem he')]
  set π : Profile S := fun u => if u ∈ T.inLabels z then σ u else h₁ u with hπ
  have Az := likeSplit_eq ag G ε z h₁ σ τ T hT r
  have Az' := like_eq_likeSplit ag G ε z h₁ σ τ (T.inLabels z) T (fun u hu => hu)
    (fun u hu huG => inLabels_outLabels_disjoint ag G hpgr hzG hu huG) r
  have Ay := likeSplit_eq ag G ε y h₁ π τ T hT r
  have Ay' := like_eq_likeSplit ag G ε y h₁ π τ (T.inLabels y) T (fun u hu => hu)
    (fun u hu huG => inLabels_outLabels_disjoint ag G hpgr hyG hu huG) r
  have hππ : (fun u => if u ∈ T.inLabels y then π u else h₁ u) = π := by
    funext u
    by_cases hu : u ∈ T.inLabels y
    · rw [if_pos hu]
    · rw [if_neg hu, hπ]
      dsimp only
      rw [if_neg fun h => hu (inLabels_sub hpgr hwz hzG hg h)]
  rw [hππ] at Ay'
  have Sz : ((positionsWithLabel z T).map fun q =>
      wtR (combine ag G h₁ τ) r q * likeAt ag G ε σ τ T r q).sum = Lam ag G ε h₀ τ r z σ := by
    unfold Lam
    congr 1
    refine List.map_congr_left fun q hq => ?_
    rw [hw1 q (Or.inr ((mem_positionsWithLabel z q).1 hq))]
  have Sy : ((positionsWithLabel y T).map fun q =>
      wtR (combine ag G h₁ τ) r q * likeAt ag G ε π τ T r q).sum =
      Lam ag G ε h₀ τ r y (Function.update σ y a) := by
    unfold Lam
    congr 1
    refine List.map_congr_left fun q hq => ?_
    have hq' := (mem_positionsWithLabel y q).1 hq
    rw [hw1 q (Or.inl hq')]
    congr 1
    unfold likeAt
    refine like_congr_labels ag G ε q.subtree (fun u hu => ⟨?_, rfl⟩) _
    have huy : u ∈ T.inLabels y := mem_inLabels_of_subtree q hq' (mem_decLabels_of_occ hu)
    rw [hπ]
    dsimp only
    by_cases huz : u ∈ T.inLabels z
    · rw [if_pos huz, Function.update_of_ne]
      rintro rfl
      exact not_mem_inLabels_self hpgr hxy hwz hyG hzG hg huz
    · rw [if_neg huz, hh₁]
      unfold patchL
      by_cases hl : u ∈ (wz.gHist ag G).map Sigma.fst
      · rw [if_pos hl]
        rw [hg, List.map_append, List.mem_append] at hl
        rcases hl with hl | hl
        · obtain ⟨e', he', rfl⟩ := List.mem_map.1 hl
          exact absurd huy (hist_not_mem_inLabels hT hpgr hxy hyG he')
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hl
          subst hl
          rw [Function.update_self]
          exact hh₀ ⟨u, a⟩ (by rw [hg]; simp)
      · rw [if_neg hl, Function.update_of_ne]
        rintro rfl
        exact hl (by rw [hg]; simp)
  rw [Sz] at Az
  rw [Sy] at Ay
  linarith

include hT hpgr hxy hwz hyG hzG hg hh₀ in
/-- **the invariance**: the difference of the cell sums does not depend on the strategy inside
the subtrees of the nodes of label `z` -/
theorem Lam_inv (σ σ' : Profile S) (hσ : ∀ u, u ∉ T.inLabels z → σ u = σ' u) :
    Lam ag G ε h₀ τ r y (Function.update σ y a) - Lam ag G ε h₀ τ r z σ =
      Lam ag G ε h₀ τ r y (Function.update σ' y a) - Lam ag G ε h₀ τ r z σ' := by
  rw [Lam_sub_eq hT hpgr hxy hwz hyG hzG hg h₀ hh₀ τ r σ,
    Lam_sub_eq hT hpgr hxy hwz hyG hzG hg h₀ hh₀ τ r σ']
  have hp : ∀ u, u ∉ T.inLabels z → patchL (ag := ag) (G := G) wz h₀ σ u =
      patchL (ag := ag) (G := G) wz h₀ σ' u := fun u hu => by
    unfold patchL
    split_ifs
    · rfl
    · exact hσ u hu
  rw [likeRest_congr ag G ε z τ T (fun u hu huG =>
      hp u (inLabels_outLabels_disjoint ag G hpgr hzG hu huG)) r,
    likeRest_congr ag G ε y τ T (fun u hu huG => hp u fun h =>
      inLabels_outLabels_disjoint ag G hpgr hyG hu huG (inLabels_sub hpgr hwz hzG hg h)) r]

end key

/-! ### The restricted minimum -/

section restricted
variable {ι : Ix} {y₀ : S.Y} (e : S.Act y₀ ≃ (Ix.opt ι).T)

theorem CAM.Φ_ne (σ' : Profile (S.addLabel ι)) : CAM.Φ y₀ e σ' y₀ ≠ e.symm none := by
  rw [CAM.Φ_self]
  intro h
  exact Option.some_ne_none _ (e.symm.injective h)

theorem CAM.exists_Φ_eq {σ : Profile S} (h : σ y₀ ≠ e.symm none) :
    ∃ σ' : Profile (S.addLabel ι), CAM.Φ y₀ e σ' = σ := by
  obtain ⟨i, hi⟩ : ∃ i : ι.T, e (σ y₀) = some i := by
    rcases hc : e (σ y₀) with _ | i
    · exact absurd (by rw [← hc, Equiv.symm_apply_apply]) h
    · exact ⟨i, rfl⟩
  refine ⟨fun u => match u with
    | none => i
    | some u => σ u, ?_⟩
  funext u
  by_cases hu : u = y₀
  · subst hu
    rw [CAM.Φ_self]
    show e.symm (some i) = σ u
    rw [← hi, Equiv.symm_apply_apply]
  · rw [CAM.Φ_of_ne _ hu]

/-- the minimum over the profiles that do not play the removed action -/
def mR (f : Profile S → K) : K := pmin fun σ' => f (CAM.Φ y₀ e σ')

theorem pmin_le_mR (f : Profile S → K) : pmin f ≤ mR e f :=
  le_pmin fun _ => pmin_le f _

theorem mR_le {f : Profile S → K} {σ : Profile S} (h : σ y₀ ≠ e.symm none) : mR e f ≤ f σ := by
  obtain ⟨σ', rfl⟩ := CAM.exists_Φ_eq e h
  exact pmin_le (fun σ' => f (CAM.Φ y₀ e σ')) σ'

theorem exists_mR_eq (f : Profile S → K) : ∃ σ, σ y₀ ≠ e.symm none ∧ mR e f = f σ := by
  obtain ⟨σ', h⟩ := exists_pmin_eq fun σ' => f (CAM.Φ y₀ e σ')
  exact ⟨_, CAM.Φ_ne e σ', h⟩

/-- the restriction does not matter for a function that does not depend on `y₀` -/
theorem mR_eq_of_indep {f : Profile S → K} (hf : ∀ σ c, f (Function.update σ y₀ c) = f σ) :
    mR e f = pmin f := by
  refine le_antisymm ?_ (pmin_le_mR e f)
  obtain ⟨σ, hσ⟩ := exists_pmin_eq f
  obtain ⟨c, hc⟩ : ∃ c : S.Act y₀, c ≠ e.symm none := ⟨e.symm (some ι.default), fun h =>
    Option.some_ne_none _ (e.symm.injective h)⟩
  refine (mR_le e (σ := Function.update σ y₀ c) (by rw [Function.update_self]; exact hc)).trans ?_
  rw [hf, hσ]

theorem mR_update {f : Profile S → K} {c : S.Act y₀} :
    mR e (fun σ => f (Function.update σ y₀ c)) = pmin fun σ => f (Function.update σ y₀ c) :=
  CAM.pmin_update_comp_Φ e f c

theorem pmin_div (f : Profile S → K) {m : K} (hm : 0 ≤ m) :
    (pmin fun σ => f σ / m) = pmin f / m := by
  rcases hm.lt_or_eq with hm | rfl
  · obtain ⟨σ, hσ⟩ := exists_pmin_eq f
    refine le_antisymm ((pmin_le _ σ).trans (by rw [hσ])) (le_pmin fun σ' => ?_)
    exact div_le_div_of_nonneg_right (pmin_le f σ') hm.le
  · simp only [div_zero]
    obtain ⟨σ, hσ⟩ := exists_pmin_eq fun _ : Profile S => (0 : K)
    exact hσ

theorem mR_div (f : Profile S → K) {m : K} (hm : 0 ≤ m) :
    (mR e fun σ => f σ / m) = mR e f / m :=
  pmin_div (fun σ' => f (CAM.Φ y₀ e σ')) hm

end restricted

/-! ### The key step with the restricted minimum -/

section ksl
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O}
  [DecidablePred ε] {T : GTree S O K}
  (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G)
  {xy wz : Path T} {y z : S.Y} {a : S.Act y} (hxy : xy.subtree.label? = some y)
  (hwz : wz.subtree.label? = some z) (hyG : ag y ∈ G) (hzG : ag z ∈ G)
  (hg : wz.gHist ag G = xy.gHist ag G ++ [⟨y, a⟩]) (h₀ : Profile S)
  (hh₀ : ∀ e ∈ wz.gHist ag G, h₀ e.1 = e.2) (τ : Profile S) (r : Res T)
  {ι : Ix} {y₀ : S.Y} (e : S.Act y₀ ≃ (Ix.opt ι).T)

include hT hpgr hxy hwz hyG hzG hg hh₀ in
/-- **the key step**: the restriction raises the value after `a` at `y` by at most the increase
of the value at `z` (unnormalised) -/
theorem ksl (hy0 : y₀ ∈ T.inLabels z) :
    mR e (fun σ => Lam ag G ε h₀ τ r y (Function.update σ y a)) -
        pmin (fun σ => Lam ag G ε h₀ τ r y (Function.update σ y a)) ≤
      mR e (Lam ag G ε h₀ τ r z) - pmin (Lam ag G ε h₀ τ r z) := by
  obtain ⟨σ1, h1⟩ := exists_pmin_eq fun σ => Lam ag G ε h₀ τ r y (Function.update σ y a)
  obtain ⟨σ2, hσ2, h2⟩ := exists_mR_eq e (Lam ag G ε h₀ τ r z)
  set σ3 : Profile S := fun u => if u ∈ T.inLabels z then σ2 u else σ1 u with hσ3
  have h3 : σ3 y₀ ≠ e.symm none := by rw [hσ3]; dsimp only; rw [if_pos hy0]; exact hσ2
  have m1 : mR e (fun σ => Lam ag G ε h₀ τ r y (Function.update σ y a)) ≤
      Lam ag G ε h₀ τ r y (Function.update σ3 y a) := mR_le e h3
  have inv := Lam_inv (ε := ε) hT hpgr hxy hwz hyG hzG hg h₀ hh₀ τ r σ1 σ3
    (fun u hu => by rw [hσ3]; dsimp only; rw [if_neg hu])
  have loc : Lam ag G ε h₀ τ r z σ3 = Lam ag G ε h₀ τ r z σ2 :=
    Lam_congr h₀ τ r z (fun u hu => by rw [hσ3]; dsimp only; rw [if_pos hu])
  have m2 := pmin_le (Lam ag G ε h₀ τ r z) σ1
  linarith

end ksl

/-! ### Normalisation -/

section norm
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O}
  [DecidablePred ε] {T : GTree S O K}

theorem cellLike_eq_Lam {x : Path T} {y : S.Y} (hx : x.subtree.label? = some y)
    (τ h₀ : Profile S) (r : Res T) (σ : Profile S) :
    cellLike ownerInfo ag G ε T τ h₀ r x σ =
      Lam ag G ε h₀ τ r y σ / cellMass ownerInfo ag G T τ h₀ r x := by
  unfold cellLike
  rw [cellSum_eq ag G hx τ h₀ r]
  rfl

theorem Lam_eq_zero (hT : T.WF) {x : Path T} {y : S.Y} (hx : x.subtree.label? = some y)
    (τ h₀ : Profile S) (r : Res T) (hm : cellMass ownerInfo ag G T τ h₀ r x = 0) (σ : Profile S) :
    Lam ag G ε h₀ τ r y σ = 0 := by
  rw [cellMass_eq_sum ag G hx] at hm
  have hw0 : ∀ q : Path T, 0 ≤ wtR (combine ag G h₀ τ) r q := fun q => by
    unfold wtR
    split_ifs
    · exact Path.prob_nonneg hT q
    · exact le_rfl
  have hnn : ∀ c ∈ (positionsWithLabel y T).map (fun q => wtR (combine ag G h₀ τ) r q * 1),
      0 ≤ c := fun c hc => by
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hc
    rw [mul_one]; exact hw0 q
  have h0 : ∀ q ∈ positionsWithLabel y T, wtR (combine ag G h₀ τ) r q * 1 = 0 := fun q hq =>
    le_antisymm (by
      have := List.single_le_sum hnn _ (List.mem_map_of_mem (f := fun q =>
        wtR (combine ag G h₀ τ) r q * 1) hq)
      rwa [hm] at this) (by rw [mul_one]; exact hw0 q)
  unfold Lam
  refine List.sum_eq_zero fun c hc => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hc
  have := h0 q hq
  rw [mul_one] at this
  rw [this, zero_mul]

theorem arith {E D mx mw Nx Nw : K} (hE : E ≤ D) (hD : 0 ≤ D) (hmw : 0 ≤ mw) (hmx : mw ≤ mx)
    (hN : Nw ≤ Nx) (hmN : mw ≤ Nw) (hmxN : mx ≤ Nx) (h0 : mw = 0 → D = 0) :
    mx / Nx * (E / mx) ≤ mw / Nw * (D / mw) := by
  rcases hmw.lt_or_eq with hpos | hzero
  · have hmx' : 0 < mx := hpos.trans_le hmx
    have hNw : 0 < Nw := hpos.trans_le hmN
    have hNx : 0 < Nx := hNw.trans_le hN
    have e1 : mx / Nx * (E / mx) = E / Nx := by field_simp
    have e2 : mw / Nw * (D / mw) = D / Nw := by field_simp
    rw [e1, e2]
    calc E / Nx ≤ D / Nx := div_le_div_of_nonneg_right hE hNx.le
      _ ≤ D / Nw := div_le_div_of_nonneg_left hD hNw hN
  · subst hzero
    have hD0 := h0 rfl
    subst hD0
    simp only [zero_div, mul_zero]
    have hmx0 : 0 ≤ mx := hmx
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hmx0 (hmx0.trans hmxN))
      (div_nonpos_of_nonpos_of_nonneg hE hmx0)

end norm

/-! ### Formulas for the terms under perfect group recall -/

section formulas
variable {I : Type} [DecidableEq I] {ag : OwnerMap S I} {G : Group I} {ε : Event O}
  [DecidablePred ε] {T : GTree S O K} (hpgr : T.PerfectGroupRecall ag G)

include hpgr in
theorem cellLike_eq_of_ne {x : Path T} {y : S.Y} (hx : x.subtree.label? = some y)
    (hyG : ag y ∈ G) (τ h h₀ : Profile S) (r : Res T)
    (hh₀ : ∀ e ∈ x.gHist ag G, h₀ e.1 = e.2) (hne : cellE ownerInfo ag G T τ h r x ≠ []) :
    cellE ownerInfo ag G T τ h r x = cellE ownerInfo ag G T τ h₀ r x ∧
      cellLike ownerInfo ag G ε T τ h r x = cellLike ownerInfo ag G ε T τ h₀ r x := by
  obtain ⟨q0, hq0⟩ := List.exists_mem_of_ne_nil _ hne
  have hh := consistent_of_mem_cellE hpgr hx hyG hq0
  have hc := cellE_congr_past hpgr hx hyG τ h h₀ r hh hh₀
  exact ⟨hc, cellLike_congr_cellE hc fun _ _ _ => rfl⟩

include hpgr in
/-- **eodpsuw's term under perfect group recall** is the bracket of any own past that agrees with
the history -/
theorem riskZ_eodpsuw_Dec_pgr {x : Path T} {y : S.Y} (hx : x.subtree.label? = some y) (hyG : ag y ∈ G)
    (τ h₀ : Profile S) (r : Res T) (hh₀ : ∀ e ∈ x.gHist ag G, h₀ e.1 = e.2) (a : S.Act y) :
    riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r x y a =
      (pmin fun σ => cellLike ownerInfo ag G ε T τ h₀ r x (Function.update σ y a)) -
        pmin fun σ => cellLike ownerInfo ag G ε T τ h₀ r x σ := by
  unfold riskZ_eodpsuw_Dec
  have hF : ∀ h ∈ pastsE ownerInfo ag G T τ r x,
      ((pmin fun σ => cellLike ownerInfo ag G ε T τ h r x (Function.update σ y a)) -
        pmin fun σ => cellLike ownerInfo ag G ε T τ h r x σ) =
      ((pmin fun σ => cellLike ownerInfo ag G ε T τ h₀ r x (Function.update σ y a)) -
        pmin fun σ => cellLike ownerInfo ag G ε T τ h₀ r x σ) := fun h hh => by
    rw [(cellLike_eq_of_ne hpgr hx hyG τ h h₀ r hh₀ ((mem_pastsE ownerInfo ag G).1 hh)).2]
  by_cases hne : cellE ownerInfo ag G T τ h₀ r x = []
  · have h0 : ((pmin fun σ => cellLike ownerInfo ag G ε T τ h₀ r x (Function.update σ y a)) -
        pmin fun σ => cellLike ownerInfo ag G ε T τ h₀ r x σ) = 0 := by
      simp only [cellLike_eq_zero_of_nil ownerInfo ag G ε hne]
      simp
    rw [h0]
    rw [h0] at hF
    exact le_antisymm (lmax_le' _ le_rfl fun h hh => (hF h hh).le)
      (lmax_nonneg' _ fun h hh => (hF h hh).ge)
  · have hmem : h₀ ∈ pastsE ownerInfo ag G T τ r x := (mem_pastsE ownerInfo ag G).2 hne
    rw [lmax_congr _ hF]
    exact le_antisymm (lmax_le _ (List.ne_nil_of_mem hmem) fun _ _ => le_rfl)
      (le_lmax (fun _ => _) hmem)

include hpgr in
/-- **eodksuw's term under perfect group recall**: the membership times the bracket -/
theorem riskZ_eodksuw_Dec_pgr {x : Path T} {y : S.Y} (hx : x.subtree.label? = some y) (hyG : ag y ∈ G)
    (τ h₀ : Profile S) (r : Res T) (hh₀ : ∀ e ∈ x.gHist ag G, h₀ e.1 = e.2) (a : S.Act y) :
    riskZ_eodksuw_Dec ownerInfo ag G ε T τ r x y a =
      membW ownerInfo ag G T τ h₀ r x * shortW ownerInfo ag G ε T τ h₀ r x y a := by
  unfold riskZ_eodksuw_Dec
  refine fuzzyMax_two (membW_nonneg ownerInfo ag G τ h₀ r x)
    (shortW_nonneg ownerInfo ag G ε τ h₀ r x y a) _ (fun pr hpr => ?_)
    (List.mem_map_of_mem (S.mem_allProfiles h₀))
  obtain ⟨h, -, rfl⟩ := List.mem_map.1 hpr
  by_cases hne : cellE ownerInfo ag G T τ h r x = []
  · right
    have hm : cellMass ownerInfo ag G T τ h r x = 0 := by simp [cellMass, hne]
    simp only [membW, shortW, hm, zero_div, cellLike_eq_zero_of_nil ownerInfo ag G ε hne]
    simp
  · left
    obtain ⟨hc, hl⟩ := cellLike_eq_of_ne (ε := ε) hpgr hx hyG τ h h₀ r hh₀ hne
    simp only [membW, shortW, cellMass, hc, hl]

end formulas

/-! ### Prefixes of a path -/

section prefixes
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)

theorem label_of_isGdec {t : GTree S O K} (h : t.isGdec ag G = true) :
    ∃ y, t.label? = some y ∧ ag y ∈ G := by
  cases t with
  | decision y child => exact ⟨y, rfl, by simpa [GTree.isGdec] using h⟩
  | outcome _ => simp [GTree.isGdec] at h
  | ambiguity _ _ => simp [GTree.isGdec] at h
  | chance _ _ _ => simp [GTree.isGdec] at h

theorem actAt_of_isGdec {t : GTree S O K} (h : t.isGdec ag G = true) (s : Step t) :
    ∃ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ ∧ t.label? = some y ∧ ag y ∈ G := by
  cases s with
  | dec a => exact ⟨_, a, rfl, rfl, by simpa [GTree.isGdec] using h⟩
  | amb _ => simp [GTree.isGdec] at h
  | chn _ => simp [GTree.isGdec] at h

/-- the prefixes of a path split at one of them -/
theorem prefixes_split : ∀ {t : GTree S O K} (p : Path t) (x : Σ q : Path t, Step q.subtree),
    x ∈ p.prefixes → ∃ L3 : List (Σ q : Path t, Step q.subtree), p.prefixes = x.1.prefixes ++ x :: L3 ∧
      ∀ w ∈ L3, ∃ ρ : Path (x.1.snoc x.2).subtree, w.1 = (x.1.snoc x.2).append ρ
  | _, .here, x, hx => by simp [Path.prefixes] at hx
  | _, .cons s p, x, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x₀, hx₀, rfl⟩
      · refine ⟨p.prefixes.map fun x => ⟨.cons s x.1, x.2⟩, rfl, fun w hw => ?_⟩
        obtain ⟨w₀, -, rfl⟩ := List.mem_map.1 hw
        exact ⟨w₀.1, rfl⟩
      · obtain ⟨L3, h1, h2⟩ := prefixes_split p x₀ hx₀
        refine ⟨L3.map fun x => ⟨.cons s x.1, x.2⟩, ?_, fun w hw => ?_⟩
        · simp only [Path.prefixes, h1, List.map_append, List.map_cons, List.cons_append]
        · obtain ⟨w₀, hw₀, rfl⟩ := List.mem_map.1 hw
          obtain ⟨ρ, hρ⟩ := h2 w₀ hw₀
          refine ⟨ρ, ?_⟩
          show Path.cons s w₀.1 = _
          rw [hρ]
          rfl

/-- consecutive decision prefixes of the group: the history of the later one is the history of
the earlier one extended by its step -/
theorem chain_prefixes : ∀ {t : GTree S O K} (p : Path t),
    List.IsChain (fun a b : Σ q : Path t, Step q.subtree =>
        b.1.gHist ag G = (a.1.snoc a.2).gHist ag G)
      (p.prefixes.filter fun x => x.1.subtree.isGdec ag G) ∧
    ∀ x ∈ (p.prefixes.filter fun x => x.1.subtree.isGdec ag G).head?, x.1.gHist ag G = []
  | _, .here => by simp [Path.prefixes]
  | t, .cons s p => by
      obtain ⟨ih1, ih2⟩ := chain_prefixes p
      set L' := p.prefixes.filter fun x => x.1.subtree.isGdec ag G with hL'
      have hf : ((p.prefixes.map fun x => (⟨.cons s x.1, x.2⟩ : Σ q : Path t, Step q.subtree)).filter
          fun x => x.1.subtree.isGdec ag G) =
          L'.map fun x => (⟨.cons s x.1, x.2⟩ : Σ q : Path t, Step q.subtree) := by
        rw [List.filter_map]; rfl
      have hlift : List.IsChain (fun a b : Σ q : Path t, Step q.subtree =>
          b.1.gHist ag G = (a.1.snoc a.2).gHist ag G)
          (L'.map fun x => (⟨.cons s x.1, x.2⟩ : Σ q : Path t, Step q.subtree)) := by
        rw [List.isChain_map]
        refine ih1.imp fun a b hab => ?_
        show (Path.cons s b.1).gHist ag G = (Path.cons s (a.1.snoc a.2)).gHist ag G
        rw [Path.gHist_cons', Path.gHist_cons', hab]
      have hhead : ∀ x ∈ (L'.map fun x => (⟨.cons s x.1, x.2⟩ : Σ q : Path t, Step q.subtree)).head?,
          x.1.gHist ag G = s.gEntry ag G := by
        intro x hx
        rw [List.head?_map] at hx
        obtain ⟨x₀, hx₀, rfl⟩ := Option.mem_map.1 hx
        show (Path.cons s x₀.1).gHist ag G = _
        rw [Path.gHist_cons', ih2 x₀ hx₀, List.append_nil]
      simp only [Path.prefixes, List.filter_cons, hf]
      by_cases hroot : t.isGdec ag G = true
      · simp only [Path.subtree_here, hroot, if_true]
        refine ⟨List.isChain_cons.2 ⟨fun y hy => ?_, hlift⟩, fun x hx => ?_⟩
        · rw [hhead y hy]
          show _ = (Path.cons s Path.here).gHist ag G
          rw [Path.gHist_cons']
          simp [Path.gHist]
        · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          subst hx
          rfl
      · simp only [Path.subtree_here, hroot, Bool.false_eq_true, if_false]
        refine ⟨hlift, fun x hx => ?_⟩
        rw [hhead x hx, Step.gEntry_of_not_isGdec ag G s (by simpa using hroot)]

/-- **the telescoping**: if each change is bounded by the increase of `u` to the next element and
the last change is `−u`, the total change is at most `−u` of the first element -/
theorem tele {α : Type} (R : α → α → Prop) (d u : α → K) (ℓ : α) (hℓ : d ℓ = -u ℓ) :
    ∀ l : List α, List.IsChain R (l ++ [ℓ]) →
      (∀ x ∈ l, ∀ w ∈ l ++ [ℓ], R x w → d x ≤ u w - u x) →
      ((l ++ [ℓ]).map d).sum ≤ -u ((l ++ [ℓ]).headD ℓ)
  | [], _, _ => by simp [hℓ]
  | x :: l, hc, h => by
      have hc' := List.isChain_cons.1 hc
      have ih := tele R d u ℓ hℓ l hc'.2 (fun x' hx' w hw =>
        h x' (List.mem_cons_of_mem _ hx') w (List.mem_cons_of_mem _ hw))
      obtain ⟨w, hw, hhd⟩ : ∃ w, (l ++ [ℓ]).head? = some w ∧ (l ++ [ℓ]).headD ℓ = w := by
        rcases l with _ | ⟨y, l'⟩
        · exact ⟨ℓ, rfl, rfl⟩
        · exact ⟨y, rfl, rfl⟩
      have hR := hc'.1 w hw
      have hwmem : w ∈ l ++ [ℓ] := List.mem_of_mem_head? hw
      have hd := h x List.mem_cons_self w (List.mem_cons_of_mem _ hwmem) hR
      rw [hhd] at ih
      simp only [List.cons_append, List.map_cons, List.sum_cons, List.headD_cons]
      linarith

end prefixes

theorem sum_map_sub' {α : Type} (l : List α) (f g : α → K) :
    (l.map f).sum - (l.map g).sum = (l.map fun x => f x - g x).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; linarith

theorem pmin_const (c : K) : (pmin fun _ : Profile S => c) = c :=
  le_antisymm (pmin_le _ S.defaultProfile) (le_pmin fun _ => le_rfl)

/-! ### The comparison along the path in the old tree -/

section main
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O K) (τ h₀ : Profile S) (r : Res T) {ι : Ix} {y₀ : S.Y}
  (e : S.Act y₀ ≃ (Ix.opt ι).T) (N : Path T → K)

/-- the terms before the removal, with the normaliser `N` -/
def Dl (x : Path T) (s : Step x.subtree) : K :=
  match s.actAt with
  | some ⟨z, c⟩ => cellMass ownerInfo ag G T τ h₀ r x / N x *
      ((pmin fun σ => cellLike ownerInfo ag G ε T τ h₀ r x (Function.update σ z c)) -
        pmin fun σ => cellLike ownerInfo ag G ε T τ h₀ r x σ)
  | none => 0

/-- the terms after the removal, computed in the old tree -/
def DlR (x : Path T) (s : Step x.subtree) : K :=
  match s.actAt with
  | some ⟨z, c⟩ => cellMass ownerInfo ag G T τ h₀ r x / N x *
      ((mR e fun σ => cellLike ownerInfo ag G ε T τ h₀ r x (Function.update σ z c)) -
        mR e fun σ => cellLike ownerInfo ag G ε T τ h₀ r x σ)
  | none => 0

variable {ag G ε T τ h₀ r e N}

theorem Dl_eq {x : Path T} {s : Step x.subtree} {z : S.Y} {c : S.Act z}
    (hs : s.actAt = some ⟨z, c⟩) : Dl ag G ε T τ h₀ r N x s =
      cellMass ownerInfo ag G T τ h₀ r x / N x *
      ((pmin fun σ => cellLike ownerInfo ag G ε T τ h₀ r x (Function.update σ z c)) -
        pmin fun σ => cellLike ownerInfo ag G ε T τ h₀ r x σ) := by
  unfold Dl; rw [hs]

theorem DlR_eq {x : Path T} {s : Step x.subtree} {z : S.Y} {c : S.Act z}
    (hs : s.actAt = some ⟨z, c⟩) : DlR ag G ε T τ h₀ r e N x s =
      cellMass ownerInfo ag G T τ h₀ r x / N x *
      ((mR e fun σ => cellLike ownerInfo ag G ε T τ h₀ r x (Function.update σ z c)) -
        mR e fun σ => cellLike ownerInfo ag G ε T τ h₀ r x σ) := by
  unfold DlR; rw [hs]

theorem Dl_none {x : Path T} {s : Step x.subtree} (hs : s.actAt = none) :
    Dl ag G ε T τ h₀ r N x s = 0 := by unfold Dl; rw [hs]

theorem DlR_none {x : Path T} {s : Step x.subtree} (hs : s.actAt = none) :
    DlR ag G ε T τ h₀ r e N x s = 0 := by unfold DlR; rw [hs]

/-- below the removed node nothing depends on its label -/
theorem not_occ_of_hist (hc1 : T.countLabel y₀ = 1) {q : Path T} {b : S.Act y₀}
    (hq : (⟨y₀, b⟩ : Σ y : S.Y, S.Act y) ∈ q.gHist ag G) : ¬ Occ y₀ q.subtree := by
  rintro ⟨ρ, hρ⟩
  have hU : UniqM (· = y₀) T := UniqM.of_countLabel fun z hz => hz ▸ hc1.le
  obtain ⟨x', hx'l, -, hx'⟩ := Path.mem_gHist' ag G q hq
  have e1 := hU y₀ rfl (q.append ρ) x' (by rw [Path.subtree_append]; exact hρ) hx'l
  have := hx'.length_le
  rw [← e1, Path.gHist_append] at this
  simp only [List.length_append, List.length_singleton] at this
  omega

theorem cellLike_indep (hpgr : T.PerfectGroupRecall ag G) (hc1 : T.countLabel y₀ = 1)
    {x : Path T} {z : S.Y} (hx : x.subtree.label? = some z) (hzG : ag z ∈ G) {b : S.Act y₀}
    (hb : (⟨y₀, b⟩ : Σ y : S.Y, S.Act y) ∈ x.gHist ag G) (σ : Profile S) (c : S.Act y₀) :
    cellLike ownerInfo ag G ε T τ h₀ r x (Function.update σ y₀ c) =
      cellLike ownerInfo ag G ε T τ h₀ r x σ := by
  unfold cellLike
  congr 2
  refine List.map_congr_left fun q hq => ?_
  have hql := label_of_mem_cellE hx hq
  have hqh : (⟨y₀, b⟩ : Σ y : S.Y, S.Act y) ∈ q.gHist ag G := by
    rw [hpgr q x z hzG hql hx]; exact hb
  have hno := not_occ_of_hist hc1 hqh
  congr 1
  unfold likeAt
  refine like_congr_labels ag G ε q.subtree (fun u hu => ⟨?_, rfl⟩) _
  rw [Function.update_of_ne]
  rintro rfl
  exact hno hu

theorem pathSum_DlR_le (hT : T.WF) (hpgr : T.PerfectGroupRecall ag G) {qv : Path T}
    (hqv : qv.subtree.label? = some y₀) (hy0G : ag y₀ ∈ G) (hc1 : T.countLabel y₀ = 1)
    {sb : Step qv.subtree} {b : S.Act y₀} (hsb : sb.actAt = some ⟨y₀, b⟩)
    {p : Path T} (hp : ⟨qv, sb⟩ ∈ p.prefixes) (hh₀ : ∀ e ∈ p.gHist ag G, h₀ e.1 = e.2)
    (hN : ∀ x, cellMass ownerInfo ag G T τ h₀ r x ≤ N x)
    (hNm : ∀ (x w : Path T) (y z : S.Y), x.subtree.label? = some y → w.subtree.label? = some z →
      z ∉ T.outLabels y → N w ≤ N x) :
    pathSum ag G T (DlR ag G ε T τ h₀ r e N) p ≤ pathSum ag G T (Dl ag G ε T τ h₀ r N) p := by
  obtain ⟨L3, hsplit, hL3⟩ := prefixes_split p _ hp
  dsimp only at hsplit hL3
  have hm0 : ∀ x, 0 ≤ cellMass ownerInfo ag G T τ h₀ r x := fun x => cellMass_nonneg _ _ _ _ _ _ _
  have hκ : ∀ x, 0 ≤ cellMass ownerInfo ag G T τ h₀ r x / N x := fun x =>
    div_nonneg (hm0 x) ((hm0 x).trans (hN x))
  -- the terms below the removed node do not change
  have hB : (L3.map fun x => if x.1.subtree.isGdec ag G then DlR ag G ε T τ h₀ r e N x.1 x.2 else 0).sum =
      (L3.map fun x => if x.1.subtree.isGdec ag G then Dl ag G ε T τ h₀ r N x.1 x.2 else 0).sum := by
    congr 1
    refine List.map_congr_left fun w hw => ?_
    split_ifs with hg
    · obtain ⟨ρ, hρ⟩ := hL3 w hw
      obtain ⟨z, c, hs, hwl, hzG⟩ := actAt_of_isGdec ag G hg w.2
      have hb : (⟨y₀, b⟩ : Σ y : S.Y, S.Act y) ∈ w.1.gHist ag G := by
        rw [hρ, Path.gHist_append, Path.gHist_snoc, Step.gEntry_of_actAt ag G sb hsb, if_pos hy0G]
        simp
      have hzy : z ≠ y₀ := by
        rintro rfl
        exact not_occ_of_hist hc1 hb ⟨.here, hwl⟩
      rw [DlR_eq hs, Dl_eq hs, mR_eq_of_indep e (cellLike_indep hpgr hc1 hwl hzG hb),
        mR_eq_of_indep e (f := fun σ => cellLike ownerInfo ag G ε T τ h₀ r w.1 (Function.update σ z c))
          (fun σ c' => by
            rw [Function.update_comm hzy.symm, cellLike_indep hpgr hc1 hwl hzG hb])]
    · rfl
  -- the telescoping above it
  set P : (Σ q : Path T, Step q.subtree) → Bool := fun x => x.1.subtree.isGdec ag G with hP
  have hPℓ : P ⟨qv, sb⟩ = true := by
    show qv.subtree.isGdec ag G = true
    rw [isGdec_eq_of_label ag G hqv]
    exact decide_eq_true hy0G
  set C := fun x : Path T => cellLike ownerInfo ag G ε T τ h₀ r x with hC
  set u : (Σ q : Path T, Step q.subtree) → K := fun x =>
    cellMass ownerInfo ag G T τ h₀ r x.1 / N x.1 * (mR e (C x.1) - pmin (C x.1)) with hu
  set d : (Σ q : Path T, Step q.subtree) → K := fun x =>
    DlR ag G ε T τ h₀ r e N x.1 x.2 - Dl ag G ε T τ h₀ r N x.1 x.2 with hd
  have hL : (qv.snoc sb).prefixes.filter P = qv.prefixes.filter P ++ [⟨qv, sb⟩] := by
    rw [Path.prefixes_snoc, List.filter_append]
    simp only [List.filter_singleton, hPℓ, cond_true]
  have hu0 : ∀ x, 0 ≤ u x := fun x => mul_nonneg (hκ x.1) (sub_nonneg.2 (pmin_le_mR e _))
  have hℓ : d ⟨qv, sb⟩ = -u ⟨qv, sb⟩ := by
    simp only [hd, hu, DlR_eq hsb, Dl_eq hsb, mR_update, hC]
    ring
  have hmemp : ∀ w ∈ qv.prefixes.filter P ++ [⟨qv, sb⟩], w ∈ p.prefixes := fun w hw => by
    rw [hsplit]
    rcases List.mem_append.1 hw with h | h
    · exact List.mem_append_left _ (List.mem_filter.1 h).1
    · rw [List.mem_singleton.1 h]; exact List.mem_append_right _ List.mem_cons_self
  have hstep : ∀ x ∈ qv.prefixes.filter P, ∀ w ∈ qv.prefixes.filter P ++ [⟨qv, sb⟩],
      w.1.gHist ag G = (x.1.snoc x.2).gHist ag G → d x ≤ u w - u x := by
    intro x hx w hw hR
    obtain ⟨hxq, hxP⟩ := List.mem_filter.1 hx
    obtain ⟨y, a, hs, hxl, hyG⟩ := actAt_of_isGdec ag G hxP x.2
    have hwP : P w = true := by
      rcases List.mem_append.1 hw with h | h
      · exact (List.mem_filter.1 h).2
      · rw [List.mem_singleton.1 h]; exact hPℓ
    obtain ⟨z, hwl, hzG⟩ := label_of_isGdec ag G hwP
    have hg : w.1.gHist ag G = x.1.gHist ag G ++ [⟨y, a⟩] := by
      rw [hR, Path.gHist_snoc, Step.gEntry_of_actAt ag G x.2 hs, if_pos hyG]
    have hh₀w : ∀ e ∈ w.1.gHist ag G, h₀ e.1 = e.2 := fun e he =>
      hh₀ e ((Path.gHist_of_mem_prefixes ag G p (hmemp w hw)).subset (List.mem_append_left _ he))
    have hy0 : y₀ ∈ T.inLabels z := by
      rcases List.mem_append.1 hw with h | h
      · obtain ⟨rest, hrest⟩ := Path.exists_of_mem_prefixes qv w (List.mem_filter.1 h).1
        refine mem_inLabels_of_subtree w.1 hwl (GTree.mem_decLabels_of_label (Path.cons w.2 rest) ?_)
        rw [← Path.subtree_append, ← hrest]; exact hqv
      · obtain rfl := List.mem_singleton.1 h
        exact mem_inLabels_of_subtree qv hwl (GTree.mem_decLabels_of_label .here hqv)
    have hk := ksl (ε := ε) hT hpgr hxl hwl hyG hzG hg h₀ hh₀w τ r e hy0
    have hout := not_mem_outLabels hpgr hwl hzG hg
    have hmx := hm0 x.1
    have hmw := hm0 w.1
    have eC : ∀ (v : Path T) (yv : S.Y), v.subtree.label? = some yv → ∀ σ,
        C v σ = Lam ag G ε h₀ τ r yv σ / cellMass ownerInfo ag G T τ h₀ r v :=
      fun v yv hv σ => cellLike_eq_Lam hv τ h₀ r σ
    have e1 : (mR e fun σ => C x.1 (Function.update σ y a)) =
        (mR e fun σ => Lam ag G ε h₀ τ r y (Function.update σ y a)) / cellMass ownerInfo ag G T τ h₀ r x.1 := by
      rw [← mR_div e _ hmx]; exact pmin_congr fun σ => eC x.1 y hxl _
    have e2 : (pmin fun σ => C x.1 (Function.update σ y a)) =
        (pmin fun σ => Lam ag G ε h₀ τ r y (Function.update σ y a)) / cellMass ownerInfo ag G T τ h₀ r x.1 := by
      rw [← pmin_div _ hmx]; exact pmin_congr fun σ => eC x.1 y hxl _
    have e3 : mR e (C w.1) = mR e (Lam ag G ε h₀ τ r z) / cellMass ownerInfo ag G T τ h₀ r w.1 := by
      rw [← mR_div e _ hmw]; exact pmin_congr fun σ => eC w.1 z hwl _
    have e4 : pmin (C w.1) = pmin (Lam ag G ε h₀ τ r z) / cellMass ownerInfo ag G T τ h₀ r w.1 := by
      rw [← pmin_div _ hmw]; exact pmin_congr fun σ => eC w.1 z hwl _
    have hdx : d x = cellMass ownerInfo ag G T τ h₀ r x.1 / N x.1 *
        (((mR e fun σ => Lam ag G ε h₀ τ r y (Function.update σ y a)) -
          pmin fun σ => Lam ag G ε h₀ τ r y (Function.update σ y a)) /
            cellMass ownerInfo ag G T τ h₀ r x.1) - u x := by
      simp only [hd, hu, DlR_eq hs, Dl_eq hs]
      rw [sub_div, ← e1, ← e2]
      ring
    have huw : u w = cellMass ownerInfo ag G T τ h₀ r w.1 / N w.1 *
        ((mR e (Lam ag G ε h₀ τ r z) - pmin (Lam ag G ε h₀ τ r z)) /
          cellMass ownerInfo ag G T τ h₀ r w.1) := by
      simp only [hu]
      rw [sub_div, ← e3, ← e4]
    rw [hdx, huw]
    have := arith hk (sub_nonneg.2 (pmin_le_mR e _)) hmw
      (cellMass_le_of_out ag G hT hxl hwl hout τ h₀ r) (hNm x.1 w.1 y z hxl hwl hout)
      (hN w.1) (hN x.1) (fun h0 => by
        have hz : Lam ag G ε h₀ τ r z = fun _ => 0 := funext (Lam_eq_zero hT hwl τ h₀ r h0)
        rw [hz]
        unfold mR
        rw [pmin_const, pmin_const, sub_self])
    linarith
  have hchain := (chain_prefixes ag G (qv.snoc sb)).1
  rw [hL] at hchain
  have ht := tele _ d u ⟨qv, sb⟩ hℓ (qv.prefixes.filter P) hchain hstep
  have ht' : ((qv.prefixes.filter P ++ [(⟨qv, sb⟩ : Σ q : Path T, Step q.subtree)]).map d).sum ≤ 0 :=
    ht.trans (neg_nonpos.2 (hu0 _))
  -- assemble
  have hA : ((qv.prefixes ++ [(⟨qv, sb⟩ : Σ q : Path T, Step q.subtree)]).map fun x =>
        if x.1.subtree.isGdec ag G then DlR ag G ε T τ h₀ r e N x.1 x.2 else 0).sum -
      ((qv.prefixes ++ [(⟨qv, sb⟩ : Σ q : Path T, Step q.subtree)]).map fun x =>
        if x.1.subtree.isGdec ag G then Dl ag G ε T τ h₀ r N x.1 x.2 else 0).sum =
      ((qv.prefixes.filter P ++ [(⟨qv, sb⟩ : Σ q : Path T, Step q.subtree)]).map d).sum := by
    have hPℓ' : qv.subtree.isGdec ag G = true := hPℓ
    rw [← sum_filter_eq_ite, ← sum_filter_eq_ite, List.filter_append]
    simp only [List.filter_singleton, hPℓ', cond_true]
    rw [sum_map_sub']
  have e1 : pathSum ag G T (DlR ag G ε T τ h₀ r e N) p =
      ((qv.prefixes ++ [(⟨qv, sb⟩ : Σ q : Path T, Step q.subtree)]).map fun x =>
        if x.1.subtree.isGdec ag G then DlR ag G ε T τ h₀ r e N x.1 x.2 else 0).sum +
      (L3.map fun x => if x.1.subtree.isGdec ag G then DlR ag G ε T τ h₀ r e N x.1 x.2 else 0).sum := by
    unfold pathSum
    rw [hsplit]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_nil,
      List.sum_nil]
    ring
  have e2 : pathSum ag G T (Dl ag G ε T τ h₀ r N) p =
      ((qv.prefixes ++ [(⟨qv, sb⟩ : Σ q : Path T, Step q.subtree)]).map fun x =>
        if x.1.subtree.isGdec ag G then Dl ag G ε T τ h₀ r N x.1 x.2 else 0).sum +
      (L3.map fun x => if x.1.subtree.isGdec ag G then Dl ag G ε T τ h₀ r N x.1 x.2 else 0).sum := by
    unfold pathSum
    rw [hsplit]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.map_nil,
      List.sum_nil]
    ring
  rw [e1, e2, hB]
  linarith

end main

end RecallPAMpgr

end Responsibility
