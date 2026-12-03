import Responsibility.Results.AddLabel

/-!
# Recursive characterisations of `γ` and of the isolated minimax value

`γ(t)` is the minimum over the children of a decision or ambiguity node and the expectation
over the children of a chance node; the isolated minimax value `mmT` is the minimum over the
group's actions, the maximum over the others' actions and over the possibilities of an
ambiguity node, and the expectation over the children of a chance node.  The chance case
and, for `mmT`, the maximum cases need the labels of different children to be disjoint (this
holds under complete information), so that optimal profiles for the children can be
combined.  Consequences: these operations are monotone and 1-Lipschitz in each child, which
is what the proof of (PAM) for variants 1 and 2 uses (`Results/PAM_lbods_quwods.lean`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type}

/-! ### Combining profiles across children with disjoint labels -/

/-- a profile agreeing with `σ i` on the labels of the `i`-th child, for children with
pairwise disjoint labels -/
theorem exists_combine {κ : Type} (child : κ → GTree S O K)
    (hdisj : ∀ i j z, Occ z (child i) → Occ z (child j) → i = j) (σ : κ → Profile S) :
    ∃ σ₀ : Profile S, ∀ i z, Occ z (child i) → σ₀ z = σ i z := by
  classical
  refine ⟨fun z => if h : ∃ i, Occ z (child i) then σ h.choose z else (S.act z).default, ?_⟩
  intro i z hi
  dsimp only
  split
  · rename_i h
    rw [hdisj _ _ _ h.choose_spec hi]
  · rename_i h
    exact absurd ⟨i, hi⟩ h

/-- under complete information, the children of a decision node have disjoint labels -/
theorem UniqM.disj_decision {y : S.Y} {child : S.Act y → GTree S O K}
    (hU : UniqM (fun _ => True) (GTree.decision y child)) :
    ∀ a b z, Occ z (child a) → Occ z (child b) → a = b := by
  rintro a b z ⟨q, hq⟩ ⟨q', hq'⟩
  have h := hU z trivial (.cons (.dec a) q) (.cons (.dec b) q') hq hq'
  have h1 := (Path.cons.inj h).1
  injection h1 with _ _ h2
  try exact h2

theorem UniqM.disj_ambiguity {κ : Ix} {child : κ.T → GTree S O K}
    (hU : UniqM (fun _ => True) (GTree.ambiguity κ child)) :
    ∀ i j z, Occ z (child i) → Occ z (child j) → i = j := by
  rintro i j z ⟨q, hq⟩ ⟨q', hq'⟩
  have h := hU z trivial (.cons (.amb i) q) (.cons (.amb j) q') hq hq'
  have h1 := (Path.cons.inj h).1
  injection h1 with _ _ h2
  try exact h2

theorem UniqM.disj_chance {κ : Ix} {p : κ.T → K} {child : κ.T → GTree S O K}
    (hU : UniqM (fun _ => True) (GTree.chance κ p child)) :
    ∀ i j z, Occ z (child i) → Occ z (child j) → i = j := by
  rintro i j z ⟨q, hq⟩ ⟨q', hq'⟩
  have h := hU z trivial (.cons (.chn i) q) (.cons (.chn j) q') hq hq'
  have h1 := (Path.cons.inj h).1
  injection h1 with _ _ _ h2
  try exact h2

theorem not_occ_of_countLabel_eq_zero {t : GTree S O K} {y : S.Y} (h : t.countLabel y = 0) :
    ¬ Occ y t := fun ho => (occ_iff_countLabel_ne_zero y t).1 ho h

section like
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] (σ τ : Profile S)

theorem like_decision {y : S.Y} {child : S.Act y → GTree S O K} (r : Res (.decision y child)) :
    like ag G ε σ τ (.decision y child) r =
      like ag G ε σ τ (child (if ag y ∈ G then σ y else τ y)) (r (if ag y ∈ G then σ y else τ y)) :=
  rfl

theorem like_decision_G {y : S.Y} {child : S.Act y → GTree S O K} (hy : ag y ∈ G)
    (r : Res (.decision y child)) :
    like ag G ε σ τ (.decision y child) r = like ag G ε σ τ (child (σ y)) (r (σ y)) := by
  rw [like_decision, ite_cond_eq_true _ _ (eq_true hy)]

theorem like_decision_notG {y : S.Y} {child : S.Act y → GTree S O K} (hy : ag y ∉ G)
    (r : Res (.decision y child)) :
    like ag G ε σ τ (.decision y child) r = like ag G ε σ τ (child (τ y)) (r (τ y)) := by
  rw [like_decision, ite_cond_eq_false _ _ (eq_false hy)]

theorem like_chance {κ : Ix} {p : κ.T → K} {child : κ.T → GTree S O K} (r : Res (.chance κ p child)) :
    like ag G ε σ τ (.chance κ p child) r =
      (κ.elems.map fun i => p i * like ag G ε σ τ (child i) (r i)).sum := rfl

end like

/-! ### `γ` -/

section gamma
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem gammaT_le_like (σ τ : Profile S) (t : GTree S O K) (r : Res t) :
    gammaT ag G ε t ≤ like ag G ε σ τ t r :=
  (pmin_le _ σ).trans ((pmin_le _ τ).trans (rmin_le _ r))

theorem gammaT_decision_eq {y : S.Y} {child : S.Act y → GTree S O K}
    (h : (GTree.decision y child).WF) :
    gammaT ag G ε (.decision y child) = lmin (fun a => gammaT ag G ε (child a)) (S.act y).elems := by
  apply le_antisymm
  · exact le_lmin _ (Ix.elems_ne_nil _) fun a _ => gammaT_decision_le ag G ε h a
  · refine le_pmin fun σ => le_pmin fun τ => le_rmin fun r => ?_
    rw [like_decision]
    exact (lmin_le _ (Ix.mem_elems _ _)).trans (gammaT_le_like ag G ε σ τ _ _)

theorem gammaT_ambiguity_eq {κ : Ix} {child : κ.T → GTree S O K} :
    gammaT ag G ε (.ambiguity κ child) = lmin (fun i => gammaT ag G ε (child i)) κ.elems := by
  apply le_antisymm
  · refine le_lmin _ (Ix.elems_ne_nil _) fun i _ => ?_
    obtain ⟨σ, hσ⟩ := exists_pmin_eq fun σ =>
      pmin fun τ => rmin (child i) fun r => like ag G ε σ τ (child i) r
    obtain ⟨τ, hτ⟩ := exists_pmin_eq fun τ => rmin (child i) fun r => like ag G ε σ τ (child i) r
    obtain ⟨r, hr⟩ := exists_rmin_eq fun r => like ag G ε σ τ (child i) r
    show gammaT ag G ε _ ≤ pmin fun σ => pmin fun τ => rmin (child i) fun r => like ag G ε σ τ (child i) r
    rw [hσ, hτ, hr, ← like_extendAmb ε σ τ i r]
    exact gammaT_le_like ag G ε σ τ _ _
  · refine le_pmin fun σ => le_pmin fun τ => le_rmin fun r => ?_
    obtain ⟨i, rr⟩ := r
    exact (lmin_le _ (Ix.mem_elems _ i)).trans (gammaT_le_like ag G ε σ τ (child i) (rr i))

theorem gammaT_chance_eq {κ : Ix} {p : κ.T → K} {child : κ.T → GTree S O K} (hp : ∀ i, 0 ≤ p i)
    (hdisj : ∀ i j z, Occ z (child i) → Occ z (child j) → i = j) :
    gammaT ag G ε (.chance κ p child) = (κ.elems.map fun i => p i * gammaT ag G ε (child i)).sum := by
  apply le_antisymm
  · have hex : ∀ i, ∃ σ τ r, gammaT ag G ε (child i) = like ag G ε σ τ (child i) r := fun i => by
      obtain ⟨σ, hσ⟩ := exists_pmin_eq fun σ =>
        pmin fun τ => rmin (child i) fun r => like ag G ε σ τ (child i) r
      obtain ⟨τ, hτ⟩ := exists_pmin_eq fun τ => rmin (child i) fun r => like ag G ε σ τ (child i) r
      obtain ⟨r, hr⟩ := exists_rmin_eq fun r => like ag G ε σ τ (child i) r
      exact ⟨σ, τ, r, by show pmin _ = _; rw [hσ, hτ, hr]⟩
    choose σ τ r hστr using hex
    obtain ⟨σ₀, hσ₀⟩ := exists_combine child hdisj σ
    obtain ⟨τ₀, hτ₀⟩ := exists_combine child hdisj τ
    calc gammaT ag G ε (.chance κ p child) ≤ like ag G ε σ₀ τ₀ (.chance κ p child) r :=
          gammaT_le_like ag G ε σ₀ τ₀ (.chance κ p child) r
      _ = (κ.elems.map fun i => p i * like ag G ε σ₀ τ₀ (child i) (r i)).sum := rfl
      _ = (κ.elems.map fun i => p i * gammaT ag G ε (child i)).sum := by
          congr 1
          refine List.map_congr_left fun i _ => ?_
          rw [hστr i, like_congr_labels ag G ε (child i) (fun z hz => ⟨hσ₀ i z hz, hτ₀ i z hz⟩)]
  · refine le_pmin fun σ => le_pmin fun τ => le_rmin fun r => ?_
    show _ ≤ (κ.elems.map fun i => p i * like ag G ε σ τ (child i) (r i)).sum
    exact List.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (gammaT_le_like ag G ε σ τ _ _) (hp i)

end gamma

/-! ### The isolated minimax value -/

section mmT
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

theorem mmT_decision_G_eq {y : S.Y} {child : S.Act y → GTree S O K}
    (h : (GTree.decision y child).WF) (hy : ag y ∈ G) :
    mmT ag G ε (.decision y child) = lmin (fun a => mmT ag G ε (child a)) (S.act y).elems := by
  apply le_antisymm
  · refine le_lmin _ (Ix.elems_ne_nil _) fun a _ => ?_
    obtain ⟨σ, hσ⟩ := exists_pmin_eq fun σ =>
      pmax fun τ => rmax (child a) fun r => like ag G ε σ τ (child a) r
    show pmin _ ≤ pmin fun σ => pmax fun τ => rmax (child a) fun r => like ag G ε σ τ (child a) r
    rw [hσ]
    refine (pmin_le _ (Function.update σ y a)).trans (pmax_le fun τ => rmax_le fun r => ?_)
    rw [like_decision_G ag G ε _ _ hy, Function.update_self,
      like_congr_labels ag G ε (child a) (σ' := σ) (τ' := τ) ?_]
    · exact (le_rmax _ (r a)).trans
        (le_pmax (fun τ => rmax (child a) fun r => like ag G ε σ τ (child a) r) τ)
    · intro z hz
      refine ⟨Function.update_of_ne ?_ _ _, rfl⟩
      rintro rfl
      exact not_occ_of_countLabel_eq_zero (h.countLabel_child a) hz
  · refine le_pmin fun σ => ?_
    refine (lmin_le _ (Ix.mem_elems _ (σ y))).trans
      ((pmin_le _ σ).trans (pmax_mono fun τ => rmax_le fun r => ?_))
    have := le_rmax (fun r' => like ag G ε σ τ (.decision y child) r') (Res.extendDec (σ y) r)
    rwa [like_decision_G ag G ε _ _ hy, Res.extendDec_self] at this

theorem mmT_decision_notG_eq {y : S.Y} {child : S.Act y → GTree S O K}
    (h : (GTree.decision y child).WF) (hy : ag y ∉ G)
    (hdisj : ∀ a b z, Occ z (child a) → Occ z (child b) → a = b) :
    mmT ag G ε (.decision y child) = lmax (fun a => mmT ag G ε (child a)) (S.act y).elems := by
  apply le_antisymm
  · choose σ hσ using fun a => exists_pmin_eq fun σ =>
      pmax fun τ => rmax (child a) fun r => like ag G ε σ τ (child a) r
    obtain ⟨σ₀, hσ₀⟩ := exists_combine child hdisj σ
    refine (pmin_le _ σ₀).trans (pmax_le fun τ => rmax_le fun r => ?_)
    rw [like_decision_notG ag G ε _ _ hy,
      like_congr_labels ag G ε (child (τ y)) (fun z hz => ⟨hσ₀ _ z hz, rfl⟩)]
    refine ((le_rmax _ (r (τ y))).trans
      (le_pmax (fun τ' => rmax (child (τ y)) fun r => like ag G ε (σ (τ y)) τ' (child (τ y)) r) τ)).trans ?_
    rw [← hσ (τ y)]
    exact le_lmax _ (Ix.mem_elems _ _)
  · refine le_pmin fun σ => lmax_le _ (Ix.elems_ne_nil _) fun a _ => ?_
    refine (pmin_le _ σ).trans (pmax_le fun τ => rmax_le fun r => ?_)
    have := le_rmax (fun r' => like ag G ε σ (Function.update τ y a) (.decision y child) r')
      (Res.extendDec a r)
    rw [like_decision_notG ag G ε _ _ hy, Function.update_self, Res.extendDec_self,
      like_congr_labels ag G ε (child a) (σ' := σ) (τ' := τ) ?_] at this
    · exact this.trans
        (le_pmax (fun τ' => rmax (GTree.decision y child) fun r' => like ag G ε σ τ' (GTree.decision y child) r') _)
    · intro z hz
      refine ⟨rfl, Function.update_of_ne ?_ _ _⟩
      rintro rfl
      exact not_occ_of_countLabel_eq_zero (h.countLabel_child a) hz

theorem mmT_ambiguity_eq {κ : Ix} {child : κ.T → GTree S O K}
    (hdisj : ∀ i j z, Occ z (child i) → Occ z (child j) → i = j) :
    mmT ag G ε (.ambiguity κ child) = lmax (fun i => mmT ag G ε (child i)) κ.elems := by
  apply le_antisymm
  · choose σ hσ using fun i => exists_pmin_eq fun σ =>
      pmax fun τ => rmax (child i) fun r => like ag G ε σ τ (child i) r
    obtain ⟨σ₀, hσ₀⟩ := exists_combine child hdisj σ
    refine (pmin_le _ σ₀).trans (pmax_le fun τ => rmax_le fun r => ?_)
    obtain ⟨i, rr⟩ := r
    show like ag G ε σ₀ τ (child i) (rr i) ≤ _
    rw [like_congr_labels ag G ε (child i) (fun z hz => ⟨hσ₀ _ z hz, rfl⟩)]
    refine ((le_rmax _ (rr i)).trans
      (le_pmax (fun τ => rmax (child i) fun r => like ag G ε (σ i) τ (child i) r) τ)).trans ?_
    rw [← hσ i]
    exact le_lmax _ (Ix.mem_elems _ _)
  · refine le_pmin fun σ => lmax_le _ (Ix.elems_ne_nil _) fun i _ => ?_
    refine (pmin_le _ σ).trans (pmax_mono fun τ => rmax_le fun r => ?_)
    have := le_rmax (fun r' => like ag G ε σ τ (.ambiguity κ child) r') (Res.extendAmb i r)
    rwa [like_extendAmb ε σ τ i r] at this

theorem mmT_chance_eq {κ : Ix} {p : κ.T → K} {child : κ.T → GTree S O K} (hp : ∀ i, 0 ≤ p i)
    (hdisj : ∀ i j z, Occ z (child i) → Occ z (child j) → i = j) :
    mmT ag G ε (.chance κ p child) = (κ.elems.map fun i => p i * mmT ag G ε (child i)).sum := by
  apply le_antisymm
  · choose σ hσ using fun i => exists_pmin_eq fun σ =>
      pmax fun τ => rmax (child i) fun r => like ag G ε σ τ (child i) r
    obtain ⟨σ₀, hσ₀⟩ := exists_combine child hdisj σ
    refine (pmin_le _ σ₀).trans (pmax_le fun τ => rmax_le fun r => ?_)
    show (κ.elems.map fun i => p i * like ag G ε σ₀ τ (child i) (r i)).sum ≤ _
    refine List.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
    rw [like_congr_labels ag G ε (child i) (fun z hz => ⟨hσ₀ _ z hz, rfl⟩)]
    refine ((le_rmax _ (r i)).trans
      (le_pmax (fun τ => rmax (child i) fun r => like ag G ε (σ i) τ (child i) r) τ)).trans ?_
    rw [← hσ i]
    exact le_rfl
  · refine le_pmin fun σ => ?_
    have hex : ∀ i, ∃ τ r, (pmax fun τ => rmax (child i) fun r => like ag G ε σ τ (child i) r)
        = like ag G ε σ τ (child i) r := fun i => by
      obtain ⟨τ, hτ⟩ := exists_pmax_eq fun τ => rmax (child i) fun r => like ag G ε σ τ (child i) r
      obtain ⟨r, hr⟩ := exists_rmax_eq fun r => like ag G ε σ τ (child i) r
      exact ⟨τ, r, by rw [hτ, hr]⟩
    choose τ r hτr using hex
    obtain ⟨τ₀, hτ₀⟩ := exists_combine child hdisj τ
    calc (κ.elems.map fun i => p i * mmT ag G ε (child i)).sum
        ≤ (κ.elems.map fun i => p i * like ag G ε σ (τ i) (child i) (r i)).sum :=
          List.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left ((pmin_le _ σ).trans (hτr i).le) (hp i)
      _ = like ag G ε σ τ₀ (.chance κ p child) r := by
          show _ = (κ.elems.map fun i => p i * like ag G ε σ τ₀ (child i) (r i)).sum
          congr 1
          refine List.map_congr_left fun i _ => ?_
          rw [like_congr_labels ag G ε (child i) (σ' := σ) (τ' := τ₀)
            (fun z hz => ⟨rfl, (hτ₀ i z hz).symm⟩)]
      _ ≤ pmax fun τ => rmax (.chance κ p child) fun r => like ag G ε σ τ (.chance κ p child) r :=
          (le_rmax (fun r' => like ag G ε σ τ₀ (.chance κ p child) r') r).trans
            (le_pmax (fun τ => rmax (.chance κ p child) fun r => like ag G ε σ τ (.chance κ p child) r) τ₀)

end mmT

/-! ### Monotone 1-Lipschitz operations -/

/-- changing one argument of a minimum: the minimum does not decrease and changes by at most
the change of the argument -/
theorem lmin_sub_le {α : Type} {f f' : α → K} {l : List α} (hl : l ≠ []) {b : α} (hb : b ∈ l)
    (hf : ∀ a ∈ l, a ≠ b → f' a = f a) (hfb : f b ≤ f' b) :
    lmin f l ≤ lmin f' l ∧ lmin f' l - lmin f l ≤ f' b - f b := by
  have hmono : lmin f l ≤ lmin f' l := lmin_mono f hl fun a ha => by
    by_cases hab : a = b
    · subst hab; exact hfb
    · rw [hf a ha hab]
  refine ⟨hmono, ?_⟩
  obtain ⟨a, ha, hmin⟩ := exists_lmin_eq f hl
  by_cases hab : a = b
  · subst hab
    have := lmin_le f' hb
    linarith
  · have h1 : lmin f' l ≤ f' a := lmin_le f' ha
    rw [hf a ha hab] at h1
    linarith

/-- the same for a maximum -/
theorem lmax_sub_le {α : Type} {f f' : α → K} {l : List α} (hl : l ≠ []) {b : α} (hb : b ∈ l)
    (hf : ∀ a ∈ l, a ≠ b → f' a = f a) (hfb : f b ≤ f' b) :
    lmax f l ≤ lmax f' l ∧ lmax f' l - lmax f l ≤ f' b - f b := by
  have hmono : lmax f l ≤ lmax f' l := lmax_mono f hl fun a ha => by
    by_cases hab : a = b
    · subst hab; exact hfb
    · rw [hf a ha hab]
  refine ⟨hmono, ?_⟩
  obtain ⟨a, ha, hmax⟩ := exists_lmax_eq f' hl
  by_cases hab : a = b
  · subst hab
    have := le_lmax f hb
    linarith
  · have h1 : f a ≤ lmax f l := le_lmax f ha
    rw [← hf a ha hab] at h1
    linarith

/-- the same for an expectation -/
theorem sum_mul_sub_le {α : Type} {f f' p : α → K} {l : List α} {b : α} (hb : b ∈ l)
    (hp : ∀ a ∈ l, 0 ≤ p a) (hp1 : (l.map p).sum = 1)
    (hf : ∀ a ∈ l, a ≠ b → f' a = f a) (hfb : f b ≤ f' b) :
    (l.map fun a => p a * f a).sum ≤ (l.map fun a => p a * f' a).sum ∧
      (l.map fun a => p a * f' a).sum - (l.map fun a => p a * f a).sum ≤ f' b - f b := by
  constructor
  · refine List.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hp a ha)
    by_cases hab : a = b
    · subst hab; exact hfb
    · rw [hf a ha hab]
  · have h2 : (l.map fun a => p a * f' a).sum ≤ (l.map fun a => p a * f a + p a * (f' b - f b)).sum :=
      List.sum_le_sum fun a ha => by
        by_cases hab : a = b
        · subst hab
          exact le_of_eq (by ring)
        · rw [hf a ha hab]
          have := mul_nonneg (hp a ha) (sub_nonneg.2 hfb)
          linarith
    rw [List.sum_map_add, List.sum_map_mul_right, hp1, one_mul] at h2
    linarith

end Responsibility
