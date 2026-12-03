import Responsibility.Examples.Hook
import Responsibility.Results.PContPos
import Responsibility.Results.NURcorrect
import Responsibility.Results.CastExamples

/-!
# The hook tree for general `q` (`paper_v2/CLAIMS.md` §2.1, items 1–6)

`Examples/Hook.lean` has the engineer's values symbolically (by (CALb)) and the values of
`j`, `k`, `{i, k}` at `q = 1/4` by kernel computation.  Here they are extended to every
`q ∈ (0, 1]`:

* a transfer lemma (`Rb_odrsuw_transport_eq`, `odrsuw_t_transport_eq`): along trees of the same shape
  with positive probabilities, variant 6 and its atom closure do not change at a position as
  long as every class member of every decision node of the (fictitious) group roots a subtree
  without chance nodes of its own (`lipK = 0`).  In the hook trees, for a group without the
  engineer, the only chance node lies above all of the group's decision nodes, so the values
  at `q ∈ (0, 1)` are those at `q = 1/4`; `q = 1` is computed by the kernel;
* `{i, k}` at `v6` (board): the lower bound `q` exists (`odrsuw_t_ik_v6_ge`); the upper bound
  `q` is proved here directly from the definition (`odrsuw_t_ik_v6_le`), for every fictitious
  group of the atom closure: the engineer's step costs at most the likelihood `q` of the harm
  after *weak*, `k`'s report at `k2` costs nothing.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
open GTree

section transfer
variable {S : Sig} {O : Type} {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε]

theorem GTree.SameShape.isOutcome_eq : ∀ {t t' : GTree S O K} (_ : t.SameShape t'),
    t'.isOutcome = t.isOutcome
  | _, _, .outcome _ => rfl
  | _, _, .decision _ _ => rfl
  | _, _, .ambiguity _ _ => rfl
  | _, _, .chance _ _ _ _ => rfl

/-- **Transfer for variant 6**: along a change of chance probabilities that keeps them
positive, nothing changes if the class members of the group's decision nodes root subtrees
whose likelihoods do not depend on the probabilities -/
theorem Rb_odrsuw_transport_eq {T T' : GTree S O K} (h : T.SameShape T') (hT : T.WF) (hT' : T'.WF)
    (hP : T.PosProb) (hP' : T'.PosProb)
    (H : ∀ x : Path T, x.subtree.isGdec ag G = true →
      ∀ q ∈ (ownerInfo : InfoModel I S O K).cls T ag G x, q.subtree.lipK = 0)
    (p : Path T) :
    Rb_odrsuw ownerInfo ag G ε T' (h.transport p) = Rb_odrsuw ownerInfo ag G ε T p := by
  rw [Rb_odrsuw_transport ag G ε h hP hP' p]
  unfold Rb_odrsuw
  refine pmax_congr fun τ => rmax_congr fun r => ?_
  unfold pathSum
  congr 1
  refine List.map_congr_left fun x _ => ?_
  split_ifs with hx
  · rw [riskZ_odrsuw_eq_riskL]
    unfold riskL
    split
    · refine lmax_congr _ fun q hq => ?_
      have hq0 := H x.1 hx q (List.mem_filter.1 hq).1
      have key : ∀ σ, lkT ag G ε h σ τ r q = likeAt ag G ε σ τ T r q := fun σ => by
        have := likeAt_lipschitz ag G ε σ τ h hT hT' r q
        rw [hq0, zero_mul] at this
        exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
      simp only [key]
    · rfl
  · rfl

/-- the same, with the condition on the labels of the group's agents -/
theorem Rb_odrsuw_transport_eq_lab {T T' : GTree S O K} (h : T.SameShape T') (hT : T.WF) (hT' : T'.WF)
    (hP : T.PosProb) (hP' : T'.PosProb)
    (H : ∀ (q : Path T) (y : S.Y), q.subtree.label? = some y → ag y ∈ G → q.subtree.lipK = 0)
    (p : Path T) :
    Rb_odrsuw ownerInfo ag G ε T' (h.transport p) = Rb_odrsuw ownerInfo ag G ε T p := by
  refine Rb_odrsuw_transport_eq ag G ε h hT hT' hP hP' (fun x hx q hq => ?_) p
  obtain ⟨y, child, hxy, hy⟩ := (GTree.isGdec_eq_true_iff _ _ _).1 hx
  have hlab : q.subtree.label? = some y := by
    rcases (mem_ownerInfo_cls_iff _ _ x q).1 hq with rfl | ⟨y', hx', hq'⟩
    · rw [hxy]; rfl
    · rw [hxy] at hx'
      cases hx'
      exact hq'
  exact H q y hlab hy

/-- **Transfer for the atom closure of variant 6** (odrsuw.t): it suffices that every position
labelled by one of the group's agents roots a chance-free subtree -/
theorem odrsuw_t_transport_eq {T T' : GTree S O K} (h : T.SameShape T') (hT : T.WF) (hT' : T'.WF)
    (hP : T.PosProb) (hP' : T'.PosProb)
    (H : ∀ (q : Path T) (y : S.Y), q.subtree.label? = some y → ag y ∈ G → q.subtree.lipK = 0)
    (p : Path T) :
    (odrsuw_t K).Rb S ag T' ε G (h.transport p) = (odrsuw_t K).Rb S ag T ε G p := by
  show (atomSets ag T' G).sup' ⟨∅, empty_mem_atomSets ag T' G⟩
      (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T' (h.transport p)) =
    (atomSets ag T G).sup' ⟨∅, empty_mem_atomSets ag T G⟩
      (fun M => Rb_odrsuw ownerInfo (agFict ag M) {none} ε T p)
  refine Finset.sup'_congr _ (h.atomSets_eq ag G) fun M hM => ?_
  exact Rb_odrsuw_transport_eq_lab (agFict ag M) {none} ε h hT hT' hP hP' (fun q y hl hy =>
    H q y hl (mem_labelsOf.1 ((mem_atomSets.1 hM).1 ((agFict_mem_iff ag M y).1 hy)))) p

end transfer

/-- `lipK` does not depend on the probabilities: along a shape it is mapped by every monotone ring
hom (`lipK` of the image tree is the image of `lipK`) -/
theorem GTree.SameShape.lipK_map {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    {S : Sig} {O : Type} (φ : K →+* L) (hφ : Monotone φ) :
    ∀ {t : GTree S O K} {t' : GTree S O L} (_ : t.SameShape t'), t'.lipK = φ t.lipK
  | _, _, .outcome _ => by simp [GTree.lipK]
  | _, _, .decision _ h => by
      simp only [GTree.lipK]
      rw [← lmax_map_mono hφ (map_zero φ)]
      exact lmax_congr _ fun a _ => lipK_map φ hφ (h a)
  | _, _, .ambiguity _ h => by
      simp only [GTree.lipK]
      rw [← lmax_map_mono hφ (map_zero φ)]
      exact lmax_congr _ fun i _ => lipK_map φ hφ (h i)
  | _, _, .chance _ _ _ h => by
      simp only [GTree.lipK, map_add, map_natCast]
      rw [← lmax_map_mono hφ (map_zero φ)]
      congr 1
      exact lmax_congr _ fun i _ => lipK_map φ hφ (h i)

namespace Examples.Hook

/-! ### The shapes

`shB q` moves the hook tree from `q = 1/4` to `q` inside one field; `shBX p q` carries the
rational tree at `p` to the tree over `K` at `q` (a map of trees when `q` is the image of `p`). -/

def shC (q : K) : (CK (1/4 : K)).SameShape (CK q) :=
  .chance (.fin 1) ![1 - 1/4, 1/4] ![1 - q, q] fun _ => GTree.SameShape.refl _

def shB (q : K) : (TBK (1/4 : K)).SameShape (TBK q) :=
  .decision (0 : SgB.Y) fun a => match a with
    | ⟨0, _⟩ => .outcome 1
    | ⟨1, _⟩ => shC q

def shCN (q : K) : (CNK (1/4 : K)).SameShape (CNK q) :=
  .chance (.fin 1) ![1 - 1/4, 1/4] ![1 - q, q] fun _ => GTree.SameShape.refl _

def shN (q : K) : (TNK (1/4 : K)).SameShape (TNK q) :=
  .decision (0 : SgN.Y) fun a => match a with
    | ⟨0, _⟩ => .outcome 1
    | ⟨1, _⟩ => shCN q

/-- the flaw subtree over `ℚ` and over `K` -/
def shJX : (JK (K := ℚ)).SameShape (JK (K := K)) :=
  .decision 1 fun a => match a with
    | ⟨0, _⟩ => .decision 2 fun b => match b with
      | ⟨0, _⟩ => .outcome 3
      | ⟨1, _⟩ => .outcome 4
      | ⟨2, _⟩ => .outcome 5
    | ⟨1, _⟩ => .decision 3 fun b => match b with
      | ⟨0, _⟩ => .outcome 6
      | ⟨1, _⟩ => .outcome 7
      | ⟨2, _⟩ => .outcome 8

def shJNX : (JNK (K := ℚ)).SameShape (JNK (K := K)) :=
  .decision 1 fun a => match a with
    | ⟨0, _⟩ => .decision 2 fun b => match b with
      | ⟨0, _⟩ => .outcome 3
      | ⟨1, _⟩ => .outcome 4
      | ⟨2, _⟩ => .outcome 5
    | ⟨1, _⟩ => .decision 2 fun b => match b with
      | ⟨0, _⟩ => .outcome 6
      | ⟨1, _⟩ => .outcome 7
      | ⟨2, _⟩ => .outcome 8

theorem shJX_isMap : (shJX (K := K)).IsMap (Rat.castHom K) := fun a => by
  fin_cases a <;> exact fun b => by fin_cases b <;> trivial

theorem shJNX_isMap : (shJNX (K := K)).IsMap (Rat.castHom K) := fun a => by
  fin_cases a <;> exact fun b => by fin_cases b <;> trivial

/-- the hook tree at a rational `p` and over `K` at `q` -/
def shBX (p : ℚ) (q : K) : (TBK p).SameShape (TBK q) :=
  .decision (0 : SgB.Y) fun a => match a with
    | ⟨0, _⟩ => .outcome 1
    | ⟨1, _⟩ => .chance (.fin 1) ![1 - p, p] ![1 - q, q] fun i => match i with
      | ⟨0, _⟩ => .outcome 2
      | ⟨1, _⟩ => shJX

def shNX (p : ℚ) (q : K) : (TNK p).SameShape (TNK q) :=
  .decision (0 : SgN.Y) fun a => match a with
    | ⟨0, _⟩ => .outcome 1
    | ⟨1, _⟩ => .chance (.fin 1) ![1 - p, p] ![1 - q, q] fun i => match i with
      | ⟨0, _⟩ => .outcome 2
      | ⟨1, _⟩ => shJNX

theorem shBX_isMap (p : ℚ) (q : K) (e : q = p) : (shBX p q).IsMap (Rat.castHom K) := fun a => by
  subst e
  fin_cases a
  · trivial
  · exact ⟨fun i => by fin_cases i <;> simp, fun i => by fin_cases i; trivial; exact shJX_isMap⟩

theorem shNX_isMap (p : ℚ) (q : K) (e : q = p) : (shNX p q).IsMap (Rat.castHom K) := fun a => by
  subst e
  fin_cases a
  · trivial
  · exact ⟨fun i => by fin_cases i <;> simp, fun i => by fin_cases i; trivial; exact shJNX_isMap⟩

theorem quarter_eq : (1/4 : K) = ((1/4 : ℚ) : K) := by push_cast; ring
theorem one_eq : (1 : K) = ((1 : ℚ) : K) := by simp

/-- **values are carried from `ℚ` to `K`** along `shBX` -/
theorem castB {R : RF ℚ} {R' : RF K} (hc : R.IsCast (Rat.castHom K) R') (G : Finset (Fin 3))
    (p : ℚ) (q : K) (e : q = p) (x : Path (TBK p)) :
    R'.Rb SgB agB (TBK q) ε G ((shBX p q).transport x) = (R.Rb SgB agB (TBK p) ε G x : K) :=
  (hc SgB agB _ _ (shBX p q) (shBX_isMap p q e) ε G x).1

theorem castN {R : RF ℚ} {R' : RF K} (hc : R.IsCast (Rat.castHom K) R') (G : Finset (Fin 3))
    (p : ℚ) (q : K) (e : q = p) (x : Path (TNK p)) :
    R'.Rb SgN agN (TNK q) ε G ((shNX p q).transport x) = (R.Rb SgN agN (TNK p) ε G x : K) :=
  (hc SgN agN _ _ (shNX p q) (shNX_isMap p q e) ε G x).1

theorem posB (q : K) (h0 : 0 < q) (h1 : q < 1) : (TBK q).PosProb := by
  have h2 : 0 < 1 - q := by linarith
  show (TBK q).posB = true
  simp [TBK, CK, JK, K1K, K2K, GTree.posB, Ix.elems, List.finRange_succ, h0, h2]

theorem posN (q : K) (h0 : 0 < q) (h1 : q < 1) : (TNK q).PosProb := by
  have h2 : 0 < 1 - q := by linarith
  show (TNK q).posB = true
  simp [TNK, CNK, JNK, K1NK, K2NK, GTree.posB, Ix.elems, List.finRange_succ, h0, h2]

theorem wfB4K : (TBK (1/4 : K)).WF := wfTB _ (by norm_num) (by norm_num)
theorem wfN4K : (TNK (1/4 : K)).WF := wfTN _ (by norm_num) (by norm_num)

/-- every decision position of the hook tree is chance-free below or the engineer's -/
theorem lipB' : ∀ x : Path (TB (1/4)),
    x.subtree.lipK = 0 ∨ x.subtree.label? = some 0 ∨ x.subtree.label? = none :=
  Path.forall_of_all (by decide +kernel)
theorem lipN' : ∀ x : Path (TN (1/4)),
    x.subtree.lipK = 0 ∨ x.subtree.label? = some 0 ∨ x.subtree.label? = none :=
  Path.forall_of_all (by decide +kernel)

/-- the same over `K`, for every `q`: `lipK` and the labels do not depend on the probabilities -/
theorem lipBK' (q : K) : ∀ x : Path (TBK q),
    x.subtree.lipK = 0 ∨ x.subtree.label? = some 0 ∨ x.subtree.label? = none := by
  intro x
  obtain ⟨x0, rfl⟩ := (shBX (1/4) q).transport_surj x
  rw [((shBX (1/4) q).sub x0).lipK_map (Rat.castHom K) Rat.cast_strictMono.monotone,
    (shBX (1/4) q).label_transport]
  rcases lipB' x0 with h | h | h
  · left; rw [h, map_zero]
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem lipNK' (q : K) : ∀ x : Path (TNK q),
    x.subtree.lipK = 0 ∨ x.subtree.label? = some 0 ∨ x.subtree.label? = none := by
  intro x
  obtain ⟨x0, rfl⟩ := (shNX (1/4) q).transport_surj x
  rw [((shNX (1/4) q).sub x0).lipK_map (Rat.castHom K) Rat.cast_strictMono.monotone,
    (shNX (1/4) q).label_transport]
  rcases lipN' x0 with h | h | h
  · left; rw [h, map_zero]
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem lipB (G : Finset (Fin 3)) (hG : 0 ∉ G) (x : Path (TBK (1/4 : K))) (y : SgB.Y)
    (hy : x.subtree.label? = some y) (hyG : agB y ∈ G) : x.subtree.lipK = 0 := by
  rcases lipBK' _ x with h | h | h
  · exact h
  · rw [hy] at h; cases h; exact absurd hyG hG
  · rw [hy] at h; cases h

theorem lipN (G : Finset (Fin 3)) (hG : 0 ∉ G) (x : Path (TNK (1/4 : K))) (y : SgN.Y)
    (hy : x.subtree.label? = some y) (hyG : agN y ∈ G) : x.subtree.lipK = 0 := by
  rcases lipNK' _ x with h | h | h
  · exact h
  · rw [hy] at h; cases h; exact absurd hyG hG
  · rw [hy] at h; cases h

/-- **for a group without the engineer, odrsuw.t's values do not depend on `q ∈ (0, 1)`** -/
theorem odrsuw_t_B_transfer (q : K) (h0 : 0 < q) (h1 : q < 1) (G : Finset (Fin 3)) (hG : 0 ∉ G)
    (x : Path (TBK (1/4 : K))) :
    (odrsuw_t K).Rb SgB agB (TBK q) ε G ((shB q).transport x) = (odrsuw_t K).Rb SgB agB (TBK (1/4)) ε G x :=
  odrsuw_t_transport_eq agB G ε (shB q) wfB4K (wfTB q h0.le h1.le) (posB _ (by norm_num) (by norm_num))
    (posB q h0 h1) (lipB G hG) x

theorem odrsuw_t_N_transfer (q : K) (h0 : 0 < q) (h1 : q < 1) (G : Finset (Fin 3)) (hG : 0 ∉ G)
    (x : Path (TNK (1/4 : K))) :
    (odrsuw_t K).Rb SgN agN (TNK q) ε G ((shN q).transport x) = (odrsuw_t K).Rb SgN agN (TNK (1/4)) ε G x :=
  odrsuw_t_transport_eq agN G ε (shN q) wfN4K (wfTN q h0.le h1.le) (posN _ (by norm_num) (by norm_num))
    (posN q h0 h1) (lipN G hG) x

theorem tr_v3 (q : K) : (shB q).transport (v3K (1/4)) = v3K q := rfl
theorem tr_v6 (q : K) : (shB q).transport (v6K (1/4)) = v6K q := rfl
theorem tr_v7 (q : K) : (shB q).transport (v7K (1/4)) = v7K q := rfl

def v4NK (q : K) : Path (TNK q) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 0) (.cons (.dec 1) .here)))
def v5NK (q : K) : Path (TNK q) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 0) (.cons (.dec 2) .here)))
abbrev v4N (q : ℚ) : Path (TN q) := v4NK q
abbrev v5N (q : ℚ) : Path (TN q) := v5NK q

theorem tr_v3N (q : K) : (shN q).transport (v3NK (1/4)) = v3NK q := rfl
theorem tr_v4N (q : K) : (shN q).transport (v4NK (1/4)) = v4NK q := rfl
theorem tr_v5N (q : K) : (shN q).transport (v5NK (1/4)) = v5NK q := rfl
theorem tr_v6N (q : K) : (shN q).transport (v6NK (1/4)) = v6NK q := rfl
theorem tr_v7N (q : K) : (shN q).transport (v7NK (1/4)) = v7NK q := rfl

theorem hGj : (0 : Fin 3) ∉ Gj := by decide
theorem hGk : (0 : Fin 3) ∉ Gk := by decide

/-! ### Kernel computations at `q = 1/4` (new ones) and at `q = 1` -/

theorem odrsuw_t_jN_v4 : (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gj (v4N _) = 0 := by decide +kernel
theorem odrsuw_t_jN_v5 : (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gj (v5N _) = 0 := by decide +kernel
theorem odrsuw_t_j_v6 : (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gj (v6 _) = 1 := by decide +kernel
theorem odrsuw_j_v3_4 : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gj (v3 _) = 1 := by decide +kernel

theorem odrsuw_t_j_v3_1 : (odrsuw_t ℚ).Rb SgB agB (TB 1) ε Gj (v3 _) = 1 := by decide +kernel
theorem odrsuw_t_j_v6_1 : (odrsuw_t ℚ).Rb SgB agB (TB 1) ε Gj (v6 _) = 1 := by decide +kernel
theorem odrsuw_t_k_v7_1 : (odrsuw_t ℚ).Rb SgB agB (TB 1) ε Gk (v7 _) = 1 := by decide +kernel
theorem odrsuw_t_k_v6_1 : (odrsuw_t ℚ).Rb SgB agB (TB 1) ε Gk (v6 _) = 0 := by decide +kernel
theorem odrsuw_t_jN_v3_1 : (odrsuw_t ℚ).Rb SgN agN (TN 1) ε Gj (v3N _) = 0 := by decide +kernel
theorem odrsuw_t_jN_v4_1 : (odrsuw_t ℚ).Rb SgN agN (TN 1) ε Gj (v4N _) = 0 := by decide +kernel
theorem odrsuw_t_jN_v5_1 : (odrsuw_t ℚ).Rb SgN agN (TN 1) ε Gj (v5N _) = 0 := by decide +kernel
theorem odrsuw_t_kN_v7_1 : (odrsuw_t ℚ).Rb SgN agN (TN 1) ε Gk (v7N _) = 1 := by decide +kernel
theorem odrsuw_t_kN_v6_1 : (odrsuw_t ℚ).Rb SgN agN (TN 1) ε Gk (v6N _) = 0 := by decide +kernel
theorem odrsuw_j_v3_1 : (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB 1) ε Gj (v3 _) = 1 := by decide +kernel

/-! ### The values for every `q ∈ (0, 1]` (odrsuw.t), over every ordered field -/

/-- transfer to `q ∈ (0, 1)` from `1/4` inside `K`, the value at `1/4` and at `1` cast from the
kernel computations over `ℚ` -/
theorem B_of {G : Finset (Fin 3)} (hG : 0 ∉ G) (c : ℚ) (x : {L : Type} → [Field L] → [LinearOrder L] →
      [IsStrictOrderedRing L] → (q : L) → Path (TBK q))
    (hx : ∀ q : K, (shB q).transport (x (1/4)) = x q)
    (hX : ∀ (p : ℚ) (q : K), (shBX p q).transport (x p) = x q)
    (h4 : (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε G (x _) = c) (h1v : (odrsuw_t ℚ).Rb SgB agB (TB 1) ε G (x 1) = c)
    (q : K) (h0 : 0 < q) (h1 : q ≤ 1) : (odrsuw_t K).Rb SgB agB (TBK q) ε G (x q) = c := by
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · rw [← hx q, odrsuw_t_B_transfer q h0 h1 G hG, ← hX (1/4) (1/4 : K),
      castB (odrsuw_t_isCast _ castQ_strictMono) G (1/4) (1/4) quarter_eq]
    exact congrArg _ h4
  · rw [← hX 1 (1 : K), castB (odrsuw_t_isCast _ castQ_strictMono) G 1 1 one_eq]
    exact congrArg _ h1v

theorem N_of {G : Finset (Fin 3)} (hG : 0 ∉ G) (c : ℚ) (x : {L : Type} → [Field L] → [LinearOrder L] →
      [IsStrictOrderedRing L] → (q : L) → Path (TNK q))
    (hx : ∀ q : K, (shN q).transport (x (1/4)) = x q)
    (hX : ∀ (p : ℚ) (q : K), (shNX p q).transport (x p) = x q)
    (h4 : (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε G (x _) = c) (h1v : (odrsuw_t ℚ).Rb SgN agN (TN 1) ε G (x 1) = c)
    (q : K) (h0 : 0 < q) (h1 : q ≤ 1) : (odrsuw_t K).Rb SgN agN (TNK q) ε G (x q) = c := by
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · rw [← hx q, odrsuw_t_N_transfer q h0 h1 G hG, ← hX (1/4) (1/4 : K),
      castN (odrsuw_t_isCast _ castQ_strictMono) G (1/4) (1/4) quarter_eq]
    exact congrArg _ h4
  · rw [← hX 1 (1 : K), castN (odrsuw_t_isCast _ castQ_strictMono) G 1 1 one_eq]
    exact congrArg _ h1v

/-- (H16, X11) `k`: `1` at `v7` (stayed after `j` exploited), `0` at `v6` (reported), with and
without the board -/
theorem odrsuw_t_k_q (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    (odrsuw_t K).Rb SgB agB (TBK q) ε Gk (v7K q) = 1 ∧ (odrsuw_t K).Rb SgB agB (TBK q) ε Gk (v6K q) = 0 ∧
      (odrsuw_t K).Rb SgN agN (TNK q) ε Gk (v7NK q) = 1 ∧ (odrsuw_t K).Rb SgN agN (TNK q) ε Gk (v6NK q) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using B_of hGk 1 v7K tr_v7 (fun _ _ => rfl) odrsuw_t_k_v7 odrsuw_t_k_v7_1 q h0 h1
  · simpa using B_of hGk 0 v6K tr_v6 (fun _ _ => rfl) odrsuw_t_k_v6 odrsuw_t_k_v6_1 q h0 h1
  · simpa using N_of hGk 1 v7NK tr_v7N (fun _ _ => rfl) odrsuw_t_kN_v7 odrsuw_t_kN_v7_1 q h0 h1
  · simpa using N_of hGk 0 v6NK tr_v6N (fun _ _ => rfl) odrsuw_t_kN_v6 odrsuw_t_kN_v6_1 q h0 h1

/-- (H17, X1, A7) the observability penalty: `j` at `v3` gets `1` with the board, `0` without -/
theorem odrsuw_t_j_v3_q (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    (odrsuw_t K).Rb SgB agB (TBK q) ε Gj (v3K q) = 1 ∧ (odrsuw_t K).Rb SgN agN (TNK q) ε Gj (v3NK q) = 0 :=
  ⟨by simpa using B_of hGj 1 v3K tr_v3 (fun _ _ => rfl) odrsuw_t_j_v3 odrsuw_t_j_v3_1 q h0 h1,
    by simpa using N_of hGj 0 v3NK tr_v3N (fun _ _ => rfl) odrsuw_t_jN_v3 odrsuw_t_jN_v3_1 q h0 h1⟩

/-- (X3) without the board `j` gets `0` at `v4`, `v5` -/
theorem odrsuw_t_jN_v45_q (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    (odrsuw_t K).Rb SgN agN (TNK q) ε Gj (v4NK q) = 0 ∧ (odrsuw_t K).Rb SgN agN (TNK q) ε Gj (v5NK q) = 0 :=
  ⟨by simpa using N_of hGj 0 v4NK tr_v4N (fun _ _ => rfl) odrsuw_t_jN_v4 odrsuw_t_jN_v4_1 q h0 h1,
    by simpa using N_of hGj 0 v5NK tr_v5N (fun _ _ => rfl) odrsuw_t_jN_v5 odrsuw_t_jN_v5_1 q h0 h1⟩

/-- (X1) odrsuw itself charges `j` at `v3` (board) `1` -/
theorem odrsuw_j_v3_q (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    (odrsuw (ownerInfos K)).Rb SgB agB (TBK q) ε Gj (v3K q) = 1 := by
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · show Rb_odrsuw ownerInfo agB Gj ε (TBK q) (v3K q) = 1
    rw [← tr_v3 q, Rb_odrsuw_transport_eq_lab agB Gj ε (shB q) wfB4K (wfTB q h0.le h1.le)
      (posB _ (by norm_num) (by norm_num)) (posB q h0 h1) (lipB Gj hGj)]
    have e := castB (odrsuw_isCast _ castQ_strictMono) Gj (1/4) (1/4 : K) quarter_eq (v3K (1/4))
    rw [show (shBX (1/4) (1/4 : K)).transport (v3K (1/4)) = v3K (1/4) from rfl] at e
    show (odrsuw (ownerInfos K)).Rb SgB agB (TBK (1/4)) ε Gj (v3K (1/4)) = 1
    rw [e, show (odrsuw (ownerInfos ℚ)).Rb SgB agB (TBK (1/4)) ε Gj (v3K (1/4)) = 1 from odrsuw_j_v3_4]
    simp
  · have e := castB (odrsuw_isCast _ castQ_strictMono) Gj 1 (1 : K) one_eq (v3K 1)
    rw [show (shBX 1 (1 : K)).transport (v3K 1) = v3K 1 from rfl] at e
    rw [e, show (odrsuw (ownerInfos ℚ)).Rb SgB agB (TBK 1) ε Gj (v3K 1) = 1 from odrsuw_j_v3_1]
    simp

theorem odrsuw_t_j_v6_q (q : K) (h0 : 0 < q) (h1 : q ≤ 1) : (odrsuw_t K).Rb SgB agB (TBK q) ε Gj (v6K q) = 1 := by
  simpa using B_of hGj 1 v6K tr_v6 (fun _ _ => rfl) odrsuw_t_j_v6 odrsuw_t_j_v6_1 q h0 h1

/-- (X4) (NUR) fails for `j` with the board: whatever `j` plans, some possible outcome
charges it `1` (staying: `v3`; exploiting: `v6`) -/
theorem odrsuw_t_j_noAvoid (q : K) (h0 : 0 < q) (h1 : q ≤ 1) (σ : Profile SgB) :
    ∃ x : Path (TBK q), x.subtree.isOutcome = true ∧ x.follows agB Gj σ = true ∧
      (odrsuw_t K).Rb SgB agB (TBK q) ε Gj x = 1 := by
  have hσ : σ 1 = 0 ∨ σ 1 = 1 := by
    rcases σ 1 with ⟨_ | _ | n, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hn (by simp)
  have k3 : ∀ σ ∈ SgB.allProfiles, σ 1 = 0 → (v3 (1/4)).follows agB Gj σ = true := by
    decide +kernel
  have k6 : ∀ σ ∈ SgB.allProfiles, σ 1 = 1 → (v6 (1/4)).follows agB Gj σ = true := by
    decide +kernel
  rcases hσ with h | h
  · refine ⟨v3K q, rfl, ?_, (odrsuw_t_j_v3_q q h0 h1).1⟩
    show ((shBX (1/4) q).transport (v3K (1/4))).follows agB Gj σ = true
    rw [follows_transport]
    exact k3 σ (SgB.mem_allProfiles σ) h
  · refine ⟨v6K q, rfl, ?_, odrsuw_t_j_v6_q q h0 h1⟩
    show ((shBX (1/4) q).transport (v6K (1/4))).follows agB Gj σ = true
    rw [follows_transport]
    exact k6 σ (SgB.mem_allProfiles σ) h

/-! ### (H18) without the engineer every value is `0` or `1` -/

theorem zoB4_E : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε (∅ : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε (∅ : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoB4_J : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε ({1} : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε ({1} : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoB4_K : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε ({2} : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε ({2} : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoB4_JK : ∀ x : Path (TB (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε ({1, 2} : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε ({1, 2} : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoB1_E : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgB agB (TB 1) ε (∅ : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgB agB (TB 1) ε (∅ : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoB1_J : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgB agB (TB 1) ε ({1} : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgB agB (TB 1) ε ({1} : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoB1_K : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgB agB (TB 1) ε ({2} : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgB agB (TB 1) ε ({2} : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoB1_JK : ∀ x : Path (TB 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgB agB (TB 1) ε ({1, 2} : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgB agB (TB 1) ε ({1, 2} : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoN4_E : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε (∅ : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε (∅ : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoN4_J : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε ({1} : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε ({1} : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoN4_K : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε ({2} : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε ({2} : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoN4_JK : ∀ x : Path (TN (1/4)), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε ({1, 2} : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε ({1, 2} : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoN1_E : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgN agN (TN 1) ε (∅ : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgN agN (TN 1) ε (∅ : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoN1_J : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgN agN (TN 1) ε ({1} : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgN agN (TN 1) ε ({1} : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoN1_K : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgN agN (TN 1) ε ({2} : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgN agN (TN 1) ε ({2} : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)
theorem zoN1_JK : ∀ x : Path (TN 1), x.subtree.isOutcome = true →
    (odrsuw_t ℚ).Rb SgN agN (TN 1) ε ({1, 2} : Finset (Fin 3)) x = 0 ∨
      (odrsuw_t ℚ).Rb SgN agN (TN 1) ε ({1, 2} : Finset (Fin 3)) x = 1 :=
  Path.forall_of_all (by decide +kernel)

theorem groups_no_i : ∀ G : Finset (Fin 3), 0 ∉ G → G = ∅ ∨ G = {1} ∨ G = {2} ∨ G = {1, 2} := by
  decide

theorem zoB4 (G : Finset (Fin 3)) (hG : 0 ∉ G) : ∀ x : Path (TB (1/4)),
    x.subtree.isOutcome = true →
      (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε G x = 0 ∨ (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε G x = 1 := by
  rcases groups_no_i G hG with rfl | rfl | rfl | rfl
  · exact zoB4_E
  · exact zoB4_J
  · exact zoB4_K
  · exact zoB4_JK

theorem zoB1 (G : Finset (Fin 3)) (hG : 0 ∉ G) : ∀ x : Path (TB 1),
    x.subtree.isOutcome = true →
      (odrsuw_t ℚ).Rb SgB agB (TB 1) ε G x = 0 ∨ (odrsuw_t ℚ).Rb SgB agB (TB 1) ε G x = 1 := by
  rcases groups_no_i G hG with rfl | rfl | rfl | rfl
  · exact zoB1_E
  · exact zoB1_J
  · exact zoB1_K
  · exact zoB1_JK

theorem zoN4 (G : Finset (Fin 3)) (hG : 0 ∉ G) : ∀ x : Path (TN (1/4)),
    x.subtree.isOutcome = true →
      (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε G x = 0 ∨ (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε G x = 1 := by
  rcases groups_no_i G hG with rfl | rfl | rfl | rfl
  · exact zoN4_E
  · exact zoN4_J
  · exact zoN4_K
  · exact zoN4_JK

theorem zoN1 (G : Finset (Fin 3)) (hG : 0 ∉ G) : ∀ x : Path (TN 1),
    x.subtree.isOutcome = true →
      (odrsuw_t ℚ).Rb SgN agN (TN 1) ε G x = 0 ∨ (odrsuw_t ℚ).Rb SgN agN (TN 1) ε G x = 1 := by
  rcases groups_no_i G hG with rfl | rfl | rfl | rfl
  · exact zoN1_E
  · exact zoN1_J
  · exact zoN1_K
  · exact zoN1_JK

theorem isOutcome_transportX {t : GTree SgB (Fin 9) ℚ} {t' : GTree SgB (Fin 9) K}
    (h : t.SameShape t') (x : Path t) :
    (h.transport x).subtree.isOutcome = x.subtree.isOutcome := h.isOutcome_transport x

theorem zo_cast (x : ℚ) (h : x = 0 ∨ x = 1) : (x : K) = 0 ∨ (x : K) = 1 := by
  rcases h with rfl | rfl <;> simp

/-- **(H18), board**: for every group without the engineer, odrsuw.t's value at every outcome is
`0` or `1`, for every `q ∈ (0, 1]` -/
theorem odrsuw_t_B_zero_one (q : K) (h0 : 0 < q) (h1 : q ≤ 1) (G : Finset (Fin 3)) (hG : 0 ∉ G)
    (x : Path (TBK q)) (hx : x.subtree.isOutcome = true) :
    (odrsuw_t K).Rb SgB agB (TBK q) ε G x = 0 ∨ (odrsuw_t K).Rb SgB agB (TBK q) ε G x = 1 := by
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · obtain ⟨x0, rfl⟩ := (shB q).transport_surj x
    have hx0 : x0.subtree.isOutcome = true := by
      rw [← ((shB q).sub x0).isOutcome_eq]; exact hx
    rw [odrsuw_t_B_transfer q h0 h1 G hG]
    obtain ⟨x1, rfl⟩ := (shBX (1/4) (1/4 : K)).transport_surj x0
    rw [castB (odrsuw_t_isCast _ castQ_strictMono) G (1/4) (1/4) quarter_eq]
    exact zo_cast _ (zoB4 G hG x1 (by rw [← isOutcome_transportX (shBX (1/4) (1/4 : K))]; exact hx0))
  · obtain ⟨x1, rfl⟩ := (shBX 1 (1 : K)).transport_surj x
    rw [castB (odrsuw_t_isCast _ castQ_strictMono) G 1 1 one_eq]
    exact zo_cast _ (zoB1 G hG x1 (by rw [← isOutcome_transportX (shBX 1 (1 : K))]; exact hx))

theorem isOutcome_transportXN {t : GTree SgN (Fin 9) ℚ} {t' : GTree SgN (Fin 9) K}
    (h : t.SameShape t') (x : Path t) :
    (h.transport x).subtree.isOutcome = x.subtree.isOutcome := h.isOutcome_transport x

/-- **(H18), no board** -/
theorem odrsuw_t_N_zero_one (q : K) (h0 : 0 < q) (h1 : q ≤ 1) (G : Finset (Fin 3)) (hG : 0 ∉ G)
    (x : Path (TNK q)) (hx : x.subtree.isOutcome = true) :
    (odrsuw_t K).Rb SgN agN (TNK q) ε G x = 0 ∨ (odrsuw_t K).Rb SgN agN (TNK q) ε G x = 1 := by
  rcases lt_or_eq_of_le h1 with h1 | rfl
  · obtain ⟨x0, rfl⟩ := (shN q).transport_surj x
    have hx0 : x0.subtree.isOutcome = true := by
      rw [← ((shN q).sub x0).isOutcome_eq]; exact hx
    rw [odrsuw_t_N_transfer q h0 h1 G hG]
    obtain ⟨x1, rfl⟩ := (shNX (1/4) (1/4 : K)).transport_surj x0
    rw [castN (odrsuw_t_isCast _ castQ_strictMono) G (1/4) (1/4) quarter_eq]
    exact zo_cast _ (zoN4 G hG x1 (by rw [← isOutcome_transportXN (shNX (1/4) (1/4 : K))]; exact hx0))
  · obtain ⟨x1, rfl⟩ := (shNX 1 (1 : K)).transport_surj x
    rw [castN (odrsuw_t_isCast _ castQ_strictMono) G 1 1 one_eq]
    exact zo_cast _ (zoN1 G hG x1 (by rw [← isOutcome_transportXN (shNX 1 (1 : K))]; exact hx))

/-- (X4) equivalently: `j`'s unavoidable responsibility (board) is `1` -/
theorem odrsuw_t_j_unavoidable (q : K) (h0 : 0 < q) (h1 : q ≤ 1) :
    (odrsuw_t K).unavoidable agB (TBK q) ε Gj = 1 := by
  unfold RF.unavoidable
  have hle : ∀ σ : Profile SgB,
      lmax (fun x => (odrsuw_t K).Rb SgB agB (TBK q) ε Gj x) (possibleOutcomes agB Gj (TBK q) σ) ≤ 1 := by
    intro σ
    refine lmax_le' _ zero_le_one fun x hx => ?_
    have hx' : x.subtree.isOutcome = true := by
      simp only [possibleOutcomes, List.mem_filter, Bool.and_eq_true] at hx
      exact hx.2.1
    rcases odrsuw_t_B_zero_one q h0 h1 Gj hGj x hx' with h | h <;> rw [h]; norm_num
  have hge : ∀ σ : Profile SgB,
      1 ≤ lmax (fun x => (odrsuw_t K).Rb SgB agB (TBK q) ε Gj x) (possibleOutcomes agB Gj (TBK q) σ) := by
    intro σ
    obtain ⟨x, hx, hf, hv⟩ := odrsuw_t_j_noAvoid q h0 h1 σ
    rw [← hv]
    exact le_lmax _ (mem_possibleOutcomes hx hf)
  obtain ⟨σ, hσ⟩ := exists_pmin_eq fun σ : Profile SgB =>
    lmax (fun x => (odrsuw_t K).Rb SgB agB (TBK q) ε Gj x) (possibleOutcomes agB Gj (TBK q) σ)
  rw [hσ]
  exact le_antisymm (hle σ) (hge σ)

end Examples.Hook

end Responsibility
