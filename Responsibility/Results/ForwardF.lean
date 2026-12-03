import Responsibility.Results.LabelClosure
import Responsibility.Results.Logic

/-!
# Forward responsibility from the `q − p` calibration

A *world* fixes an action at every information set (the group's later ones included) and a
successor at every ambiguity node; chance stays.  At a decision node `v` with actions `a`, `b`,

  `F(v) = max_{a, b, w} P_w(ε | a) − P_w(ε | b)`                    (`wlike`, `Fval`)

(pairs with `a = b` contribute `0`).  As a forward responsibility (`Ff`, `RFF`), `F` is taken
at the decision nodes of the group and maximised over the node's information set; at a
complete-information node it is `Fval` of the subtree (`ForwardF.Ff_eq`).

Results:
* the calibration: at a node with two actions leading to lotteries `F = |P(a) − P(b)|`
  (`Fval_two`); in Fig. 1(c) `F = |q − p|` (`Fval_minProb`); the forward halves of (Norm)
  and (OPR), and (NWT), (NUT), (NFT), (NUD), hold for `RFF`;
* the lower bound `ForwardF.Fval_le_Rf`: every responsibility function with (Loc), (CAL*),
  (CAM), (AMF), (IOAci), (IST), (Reindex), (GSM) and (OwnOnly) has `R_f(v) ≥ F(v)` at every
  complete-information decision node `v` of the group with at least two actions whose subtree
  has complete information.  (Loc) moves to the subtree; (OwnOnly) and (GSM) hand the group's
  later nodes to an outsider; (IOAci) turns them, one layer at a time, into ambiguity nodes;
  (Reindex) and (AMF) remove possibilities the world does not choose; (Reindex) and (IST)
  remove the ambiguity nodes left with one possibility; (CAM) removes the actions other than
  `a`, `b`; (CAL*) gives `|P_w(a) − P_w(b)|`;
* `F` satisfies all these axioms (`ForwardF.RFF_Loc`, …, `ForwardF.RFF_OwnOnly`, also (IGC)
  and (Anon)), so it is the least forward responsibility with them at such nodes
  (`ForwardF.F_least`).

New axioms, not in the catalogue: (CAL*) (`RF.CALs`, the calibration in lottery form) and
(Loc) (`RF.Loc`, locality).  (Reindex) is implicit in the paper (successors form a set) and
is needed formally because (AMF) removes the possibility `none` of an `Option`-shaped node.
(IGC) is not needed for the hand-over: (OwnOnly) and (GSM) suffice.

Not covered here: deriving (CAL*) from the binary form of Fig. 1(c) (which needs (INP), (OCon)
and an axiom merging chance branches with equal outcomes); uniqueness of `F` (which needs an
upper bound, not among these axioms); a lower bound when information sets reach into the
subtree of `v`; the comparison with variant 10 (prototype only).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### Worlds and the forward value `F` -/

/-- the probability of the event below `t` in the world `(w, r)`: every decision follows the
profile `w`, every ambiguity node is resolved by `r`, chance stays -/
def wlike (ε : Event O) [DecidablePred ε] (w : Profile S) : (t : GTree S O K) → Res t → K
  | .outcome o, _ => if ε o then 1 else 0
  | .decision y child, r => wlike ε w (child (w y)) (r (w y))
  | .ambiguity _ child, (i, r) => wlike ε w (child i) (r i)
  | .chance ι p child, r => (ι.elems.map fun i => p i * wlike ε w (child i) (r i)).sum

/-- `F` at the root of `t`: the largest difference `P_w(ε | a) − P_w(ε | b)` over pairs of
actions of the root and worlds `(w, r)` (`0` if the root is not a decision node; pairs with
`a = b` contribute `0`) -/
def Fval (ε : Event O) [DecidablePred ε] : GTree S O K → K
  | .decision y child => lmax (fun a => lmax (fun b => pmax fun w => rmax (.decision y child)
      fun r => wlike ε w (child a) (r a) - wlike ε w (child b) (r b)) (S.act y).elems) (S.act y).elems
  | _ => 0

/-! ### Lotteries -/

/-- `t` consists of chance nodes and outcomes only -/
def GTree.isLottery : GTree S O K → Bool
  | .outcome _ => true
  | .chance ι _ child => ι.elems.all fun i => (child i).isLottery
  | _ => false

/-- the probability of the event under a lottery -/
def lotP (ε : Event O) [DecidablePred ε] : GTree S O K → K
  | .outcome o => if ε o then 1 else 0
  | .chance ι p child => (ι.elems.map fun i => p i * lotP ε (child i)).sum
  | _ => 0

theorem GTree.isLottery_chance {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K}
    (h : (GTree.chance ι p child).isLottery = true) (i : ι.T) : (child i).isLottery = true := by
  simp only [GTree.isLottery, List.all_eq_true] at h
  exact h i (Ix.mem_elems _ i)

/-- in a lottery, worlds do not matter -/
theorem wlike_lottery (ε : Event O) [DecidablePred ε] (w : Profile S) :
    ∀ (t : GTree S O K), t.isLottery = true → ∀ r : Res t, wlike ε w t r = lotP ε t
  | .outcome _, _, _ => rfl
  | .chance ι p child, h, r => by
      simp only [wlike, lotP]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [wlike_lottery ε w (child i) (GTree.isLottery_chance h i) (r i)]
  | .decision _ _, h, _ => by simp [GTree.isLottery] at h
  | .ambiguity _ _, h, _ => by simp [GTree.isLottery] at h

namespace ForwardF

theorem pmax_const (c : K) : (pmax fun _ : Profile S => c) = c :=
  le_antisymm (pmax_le fun _ => le_rfl) (le_pmax (fun _ => c) S.defaultProfile)

theorem rmax_const (t : GTree S O K) (c : K) : (rmax t fun _ => c) = c :=
  le_antisymm (rmax_le fun _ => le_rfl) (le_rmax (fun _ => c) (Res.default t))

/-- a maximum over a list containing exactly the values `a` and `b` -/
theorem lmax_pair {α : Type*} (f : α → K) {l : List α} {a b : α} (hl : ∀ x ∈ l, x = a ∨ x = b)
    (ha : a ∈ l) (hb : b ∈ l) : lmax f l = max (f a) (f b) :=
  le_antisymm (lmax_le f (List.ne_nil_of_mem ha) fun x hx => (hl x hx).elim
      (fun e => e ▸ le_max_left _ _) (fun e => e ▸ le_max_right _ _))
    (max_le (le_lmax f ha) (le_lmax f hb))

end ForwardF

open ForwardF in
/-- `F` at a decision node whose successors are lotteries -/
theorem Fval_lottery (ε : Event O) [DecidablePred ε] {y : S.Y} {child : S.Act y → GTree S O K}
    (h : ∀ c, (child c).isLottery = true) :
    Fval ε (.decision y child) = lmax (fun a => lmax (fun b =>
      lotP ε (child a) - lotP ε (child b)) (S.act y).elems) (S.act y).elems := by
  unfold Fval
  refine lmax_congr _ fun a _ => lmax_congr _ fun b _ => ?_
  simp only [wlike_lottery ε _ _ (h a), wlike_lottery ε _ _ (h b), rmax_const, pmax_const]

open ForwardF in
/-- **The calibration, lottery form.**  At a decision node with exactly two actions, each
leading to a lottery, `F` is the absolute difference of the two probabilities of the event -/
theorem Fval_two (ε : Event O) [DecidablePred ε] {y : S.Y} {child : S.Act y → GTree S O K}
    (h : ∀ c, (child c).isLottery = true) {a b : S.Act y} (hab : ∀ c, c = a ∨ c = b) :
    Fval ε (.decision y child) = |lotP ε (child a) - lotP ε (child b)| := by
  rw [Fval_lottery ε h]
  have hl : ∀ x ∈ (S.act y).elems, x = a ∨ x = b := fun x _ => hab x
  rw [lmax_pair _ hl (Ix.mem_elems _ a) (Ix.mem_elems _ b), lmax_pair _ hl (Ix.mem_elems _ a)
    (Ix.mem_elems _ b), lmax_pair _ hl (Ix.mem_elems _ a) (Ix.mem_elems _ b)]
  generalize lotP ε (child a) = u
  generalize lotP ε (child b) = v
  rw [abs_eq_max_neg]
  simp only [max_def]
  split_ifs <;> linarith

open Examples in
/-- **The `q − p` calibration of Fig. 1(c)**: `F = |q − p|` at the decision node -/
theorem Fval_minProb (p q : ℚ) : Fval MinProb.ε (MinProb.T p q) = |q - p| := by
  have h : ∀ c, (![GTree.chance (.fin 1) ![1 - p, p] ![.outcome 2, .outcome 3],
      GTree.chance (.fin 1) ![1 - q, q] ![.outcome 4, .outcome 5]] c :
        GTree MinProb.Sg (Fin 6) ℚ).isLottery = true := by
    intro c; fin_cases c <;> rfl
  have hab : ∀ c : Fin 2, c = 0 ∨ c = 1 := by intro c; fin_cases c <;> simp
  rw [MinProb.T, MinProb.TK, Fval_two MinProb.ε h hab, abs_sub_comm]
  congr 1
  simp [lotP, Ix.elems, List.finRange, MinProb.ε]

/-! ### `F` as forward responsibility -/

section F
variable {I : Type} [DecidableEq I]

/-- forward responsibility `F` of the group at a position: at a decision node of the group,
the maximum of `Fval` over the node's information set (at a complete-information node this is
`Fval` of the subtree, `ForwardF.Ff_eq`); `0` elsewhere -/
def Ff (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] (T : GTree S O K)
    (p : Path T) : K :=
  if p.subtree.isGdec ag G = true then cmax ownerInfo ag G T p fun q => Fval ε q.subtree else 0

end F

/-- `F` as a responsibility function; only its forward part is meant (the backward part is
`0`) -/
def RFF : RF ℚ where
  Rb _ _ _ _ _ _ _ := 0
  Rf _ ag T ε _ G p := Ff ag G ε T p

namespace RF

variable (R : RF K)

/-- (CAL*) the `q − p` calibration in lottery form, not in the catalogue: at the root of a
well-formed tree consisting of a decision node of the group with exactly two actions, each
leading to a lottery (a tree of chance nodes over outcomes), forward responsibility is the
absolute difference of the probabilities of the event under the two lotteries -/
def CALs : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (y : S.Y) (child : S.Act y → GTree S O K)
    (ε : Event O) [DecidablePred ε] (G : Group I), (GTree.decision y child).WF →
    (∀ c, (child c).isLottery = true) → ag y ∈ G → ∀ a b : S.Act y, a ≠ b →
    (∀ c, c = a ∨ c = b) →
      R.Rf S ag (.decision y child) ε G .here = |lotP ε (child a) - lotP ε (child b)|

/-- (Loc) locality, not in the catalogue: forward responsibility at a complete-information
decision node of the group equals forward responsibility at the root of the subtree there,
taken as a tree of its own -/
def Loc {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) (y : S.Y),
    p.subtree.label? = some y → ag y ∈ G → T.countLabel y = 1 →
      R.Rf S ag T ε G p = R.Rf S ag p.subtree ε G .here

end RF

namespace ForwardF

/-- the index types are finite (a local instance) -/
local instance ixFintype (ι : Ix) : Fintype ι.T := Fintype.ofList ι.elems ι.mem_elems

section basic
variable {I : Type} [DecidableEq I]

theorem Fval_nonneg (ε : Event O) [DecidablePred ε] : ∀ t : GTree S O K, 0 ≤ Fval ε t
  | .decision y child => by
      unfold Fval
      have h0 : (pmax fun w => rmax (GTree.decision y child) fun r =>
          wlike ε w (child (S.act y).default) (r (S.act y).default) -
            wlike ε w (child (S.act y).default) (r (S.act y).default)) = 0 := by
        simp only [sub_self, rmax_const, pmax_const]
      refine le_trans ?_ (le_lmax _ (Ix.mem_elems _ (S.act y).default))
      refine le_trans ?_ (le_lmax _ (Ix.mem_elems _ (S.act y).default))
      exact h0.symm.le
  | .outcome _ => le_rfl
  | .ambiguity _ _ => le_rfl
  | .chance _ _ _ => le_rfl

theorem countLabel_lottery (y : S.Y) : ∀ t : GTree S O K, t.isLottery = true → t.countLabel y = 0
  | .outcome _, _ => rfl
  | .chance ι p child, h => by
      rw [countLabel_eq_zero_iff]
      simp only [positionsWithLabel, List.flatMap_eq_nil_iff]
      exact fun i _ => List.map_eq_nil_iff.2
        (countLabel_eq_zero_iff.1 (countLabel_lottery y (child i) (GTree.isLottery_chance h i)))
  | .decision _ _, h => by simp [GTree.isLottery] at h
  | .ambiguity _ _, h => by simp [GTree.isLottery] at h

/-- the label of a decision node whose successors do not carry it occurs once -/
theorem countLabel_root {y : S.Y} {child : S.Act y → GTree S O K}
    (h : ∀ a, (child a).countLabel y = 0) : (GTree.decision y child).countLabel y = 1 := by
  unfold GTree.countLabel
  simp only [positionsWithLabel, ite_true, List.singleton_append, List.length_cons,
    Nat.add_eq_right, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
  exact fun a _ => List.map_eq_nil_iff.2 (countLabel_eq_zero_iff.1 (h a))

/-- at a decision node whose label occurs once, the information set is the node itself -/
theorem cls_single (ag : OwnerMap S I) (G : Group I) {T : GTree S O K} {p : Path T} {y : S.Y}
    (hp : p.subtree.label? = some y) (hc : T.countLabel y = 1) :
    ∀ q ∈ (ownerInfo : InfoModel I S O K).cls T ag G p, q = p :=
  ownerInfo_cls_singleton ag G (M := fun z => z = y)
    (UniqM.of_countLabel fun z hz => by subst hz; exact hc.le) hp rfl

theorem isGdec_of_label (ag : OwnerMap S I) (G : Group I) {t : GTree S O K} {y : S.Y}
    (h : t.label? = some y) (hy : ag y ∈ G) : t.isGdec ag G = true := by
  cases t <;> simp_all [GTree.label?, GTree.isGdec]

/-- on a complete-information node of the group, `F` is `Fval` of the subtree -/
theorem Ff_eq (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O K}
    {p : Path T} {y : S.Y} (hp : p.subtree.label? = some y) (hy : ag y ∈ G)
    (hc : T.countLabel y = 1) : Ff ag G ε T p = Fval ε p.subtree := by
  unfold Ff
  rw [ite_eq_left (isGdec_of_label ag G hp hy), cmax_singleton ag G ownerInfo (cls_single ag G hp hc)]

theorem Ff_nonneg (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] (T : GTree S O K)
    (p : Path T) : 0 ≤ Ff ag G ε T p := by
  unfold Ff
  split_ifs
  · exact (Fval_nonneg ε _).trans (self_le_cmax ownerInfo ag G p _)
  · exact le_rfl

theorem Ff_congr_own {I' : Type} [DecidableEq I'] {ag : OwnerMap S I} {ag' : OwnerMap S I'} {G : Group I}
    {G' : Group I'} (h : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (ε : Event O) [DecidablePred ε]
    (T : GTree S O K) (p : Path T) : Ff ag G ε T p = Ff ag' G' ε T p := by
  unfold Ff
  rw [GTree.isGdec_congr_own h]
  rfl

end basic

/-! ### `F` satisfies (CAL*), (Loc), (OwnOnly), (IGC), (Anon), (GSM) -/

theorem RFF_CALs : RFF.CALs := by
  intro I O _ S ag y child ε _ G hwf hlot hy a b _ hab
  show Ff ag G ε (.decision y child) .here = _
  rw [Ff_eq ag G ε (p := .here) rfl hy (countLabel_root hwf.countLabel_child)]
  exact Fval_two ε hlot hab

theorem RFF_Loc : RFF.Loc := by
  intro I O _ S ag T hT ε _ G p y hp hy hc
  show Ff ag G ε T p = Ff ag G ε p.subtree .here
  rw [Ff_eq ag G ε hp hy hc]
  have hwf := hT.subtree p
  cases ht : p.subtree with
  | decision y' child =>
    rw [ht] at hp hwf
    have hy' : y' = y := by simpa [GTree.label?] using hp
    subst hy'
    rw [Ff_eq ag G ε (T := GTree.decision y' child) (p := .here) rfl hy
      (countLabel_root hwf.countLabel_child)]
    rfl
  | outcome _ => rw [ht] at hp; simp [GTree.label?] at hp
  | ambiguity _ _ => rw [ht] at hp; simp [GTree.label?] at hp
  | chance _ _ _ => rw [ht] at hp; simp [GTree.label?] at hp

theorem RFF_OwnOnly : RFF.OwnOnly :=
  fun _ _ _ _ ε _ _ _ h p => ⟨rfl, Ff_congr_own h ε _ p⟩

theorem RFF_IGC : RFF.IGC := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  exact ⟨rfl, Ff_congr_own (fun y => (own_iff_merge ag G hi hi' y).symm) ε T p⟩

theorem RFF_Anon : RFF.Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  exact ⟨rfl, Ff_congr_own (fun y => (own_iff_image ag G f hf y).symm) ε T p⟩

theorem RFF_GSM : RFF.GSM := by
  intro I O _ S ag T _ ε _ G G' hGG' p
  refine ⟨le_rfl, ?_⟩
  show Ff ag G ε T p ≤ Ff ag G' ε T p
  by_cases h : p.subtree.isGdec ag G = true
  · have h' : p.subtree.isGdec ag G' = true := by
      obtain ⟨y, child, he, hy⟩ := (GTree.isGdec_eq_true_iff ag G _).1 h
      exact (GTree.isGdec_eq_true_iff ag G' _).2 ⟨y, child, he, hGG' hy⟩
    unfold Ff
    rw [ite_eq_left h, ite_eq_left h']
    rfl
  · unfold Ff
    rw [ite_eq_right h]
    exact Ff_nonneg ag G' ε T p

/-! ### The paradigmatic forward values -/

open Examples in
theorem countLabel_minProb (p q : K) : (MinProb.TK p q).countLabel (0 : Fin 1) = 1 := rfl

open Examples in
/-- the forward half of (Norm) -/
theorem RFF_Norm_f :
    RFF.Rf MinProb.Sg MinProb.ag (MinProb.T 0 1) MinProb.ε MinProb.G (MinProb.v1 0 1) = 1 := by
  show Ff MinProb.ag MinProb.G MinProb.ε (MinProb.T 0 1) .here = 1
  rw [Ff_eq MinProb.ag MinProb.G MinProb.ε (y := 0) rfl (Finset.mem_singleton_self _)
    (countLabel_minProb 0 1)]
  rw [Path.subtree_here, Fval_minProb]
  norm_num

open Examples in
/-- the forward half of (OPR) -/
theorem RFF_OPR_f : ∀ p q p' q' : ℚ, 0 ≤ p → p < q → q ≤ 1 →
    ((q < q' ∧ q' ≤ 1 ∧ p' = p) ∨ (0 ≤ p' ∧ p' < p ∧ q' = q)) →
    RFF.Rf MinProb.Sg MinProb.ag (MinProb.T p q) MinProb.ε MinProb.G (MinProb.v1 p q) <
      RFF.Rf MinProb.Sg MinProb.ag (MinProb.T p' q') MinProb.ε MinProb.G (MinProb.v1 p' q') := by
  intro p q p' q' _ hpq _ h
  show Ff MinProb.ag MinProb.G MinProb.ε (MinProb.T p q) .here <
    Ff MinProb.ag MinProb.G MinProb.ε (MinProb.T p' q') .here
  rw [Ff_eq MinProb.ag MinProb.G MinProb.ε (y := 0) rfl (Finset.mem_singleton_self _)
      (countLabel_minProb p q),
    Ff_eq MinProb.ag MinProb.G MinProb.ε (y := 0) rfl (Finset.mem_singleton_self _)
      (countLabel_minProb p' q'), Path.subtree_here, Path.subtree_here, Fval_minProb, Fval_minProb]
  rcases h with ⟨h1, -, rfl⟩ | ⟨-, h2, rfl⟩
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith

open Examples in
theorem RFF_NWT : RFF.NWT := by
  show Ff Shoot.ag Shoot.G Shoot.ε Shoot.T Shoot.v2 = 1
  decide +kernel

open Examples in
theorem RFF_NUT : RFF.NUT := by
  show Ff Shoot.ag Shoot.G Shoot.ε Shoot.T Shoot.v1 = 1
  decide +kernel

open Examples in
theorem RFF_NFT : RFF.NFT := by
  show Ff Throw.ag Throw.Gi Throw.ε Throw.T Throw.v1 = 1
  decide +kernel

open Examples in
theorem RFF_NUD : RFF.NUD := by
  show Ff Throw.ag Throw.Gi Throw.ε Throw.T Throw.v2 = 1
  decide +kernel

/-! ### The lower bound at decision nodes over lotteries -/

section lower


theorem eq_or_eq_of_card_two {α : Type} [Fintype α] [DecidableEq α] (h : Fintype.card α = 2)
    {a b : α} (hab : a ≠ b) (c : α) : c = a ∨ c = b := by
  by_contra hc
  rw [not_or] at hc
  have h3 : ({a, b, c} : Finset α).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, hab, Ne.symm hc.1, Ne.symm hc.2, rfl⟩
  have := Finset.card_le_univ ({a, b, c} : Finset α)
  omega

theorem exists_ne_ne {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (h : Fintype.card α = n + 3)
    (a b : α) : ∃ c, c ≠ a ∧ c ≠ b := by
  by_contra hc
  have hsub : (Finset.univ : Finset α) ⊆ {a, b} := fun c _ => by
    by_cases hca : c = a
    · simp [hca]
    · have hcb : c = b := by_contra fun hcb => hc ⟨c, hca, hcb⟩
      simp [hcb]
  have h1 := Finset.card_le_card hsub
  have h2 : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
  rw [Finset.card_univ] at h1
  omega

theorem exists_equiv_none {α : Type} [Fintype α] [DecidableEq α] {n : ℕ}
    (h : Fintype.card α = n + 3) (c : α) : ∃ e : α ≃ (Ix.opt (.fin (n + 1))).T, e c = none := by
  have hc : Fintype.card {x // x ≠ c} = n + 2 := by
    have := Fintype.card_congr (Equiv.optionSubtypeNe c)
    rw [Fintype.card_option] at this
    omega
  exact ⟨(Equiv.optionSubtypeNe c).symm.trans (Equiv.optionCongr (Fintype.equivFinOfCardEq hc)),
    by simp⟩

/-- relabelling a lottery changes nothing that matters -/
theorem lottery_relabel {S' : Sig} (φ : SigHom S S') (ε : Event O) [DecidablePred ε] :
    ∀ t : GTree S O K, t.isLottery = true →
      (t.relabel φ).isLottery = true ∧ lotP ε (t.relabel φ) = lotP ε t ∧ (t.relabel φ).wfB = t.wfB
  | .outcome _, _ => ⟨rfl, rfl, rfl⟩
  | .chance ι p child, h => by
      have ih := fun i => lottery_relabel φ ε (child i) (GTree.isLottery_chance h i)
      have h1 : ∀ i, ((child i).relabel φ).isLottery = true := fun i => (ih i).1
      have h2 : ∀ i, lotP ε ((child i).relabel φ) = lotP ε (child i) := fun i => (ih i).2.1
      have h3 : ∀ i, ((child i).relabel φ).wfB = (child i).wfB := fun i => (ih i).2.2
      refine ⟨?_, ?_, ?_⟩
      · simp only [GTree.relabel, GTree.isLottery, List.all_eq_true]
        exact fun i _ => h1 i
      · simp only [GTree.relabel, lotP, h2]
      · simp only [GTree.relabel, GTree.wfB, h3]
  | .decision _ _, h => by simp [GTree.isLottery] at h
  | .ambiguity _ _, h => by simp [GTree.isLottery] at h

/-- (CAM) removes actions one at a time until (CAL*) applies -/
theorem lb_lottery (R : RF K) (hCAL : R.CALs) (hCAM : R.CAM) (n : ℕ) :
    ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (y : S.Y)
      (child : S.Act y → GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I),
      Fintype.card (S.Act y) = n + 2 → (GTree.decision y child).WF →
      (∀ c, (child c).isLottery = true) → ag y ∈ G → ∀ a b : S.Act y, a ≠ b →
        lotP ε (child a) - lotP ε (child b) ≤ R.Rf S ag (.decision y child) ε G .here := by
  induction n with
  | zero =>
    intro I O _ S ag y child ε _ G hcard hwf hlot hy a b hab
    rw [hCAL S ag y child ε G hwf hlot hy a b hab (eq_or_eq_of_card_two hcard hab)]
    exact le_abs_self _
  | succ n ih =>
    intro I O _ S ag y child ε _ G hcard hwf hlot hy a b hab
    obtain ⟨c, hca, hcb⟩ := exists_ne_ne hcard a b
    obtain ⟨e, he⟩ := exists_equiv_none hcard c
    obtain ⟨a', ha'⟩ : ∃ a', e a = some a' :=
      Option.ne_none_iff_exists'.1 fun h => hca (e.injective (he.trans h.symm))
    obtain ⟨b', hb'⟩ : ∃ b', e b = some b' :=
      Option.ne_none_iff_exists'.1 fun h => hcb (e.injective (he.trans h.symm))
    have ea : e.symm (some a') = a := by rw [← ha', e.symm_apply_apply]
    have eb : e.symm (some b') = b := by rw [← hb', e.symm_apply_apply]
    have hab' : a' ≠ b' := fun h => hab (by rw [← ea, ← eb, h])
    let φ := S.addLabelHom (.fin (n + 1))
    let child' : (Ix.fin (n + 1)).T → GTree (S.addLabel (.fin (n + 1))) O K :=
      fun i => (child (e.symm (some i))).relabel φ
    have hlot' : ∀ i, (child' i).isLottery = true := fun i => (lottery_relabel φ ε _ (hlot _)).1
    have hP : ∀ i, lotP ε (child' i) = lotP ε (child (e.symm (some i))) :=
      fun i => (lottery_relabel φ ε _ (hlot _)).2.1
    have hwf' : (GTree.decision (S := S.addLabel (.fin (n + 1))) none child').WF := by
      unfold GTree.WF GTree.wfB
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun i _ => countLabel_lottery _ _ (hlot' i), fun i _ => ?_⟩
      rw [(lottery_relabel φ ε _ (hlot _)).2.2]
      exact hwf.decision _
    have hcam := hCAM S (.fin (n + 1)) ag y hwf hwf'
      (Ctx.here (CAM.remove (ι := .fin (n + 1)) y e child)) ε G .here
      rfl rfl hy (countLabel_root hwf.countLabel_child)
    have hih := ih (S.addLabel (.fin (n + 1))) (fun z => z.elim (ag y) ag) none child' ε G
      (by convert Fintype.card_fin (n + 2)) hwf' hlot' hy a' b' hab'
    rw [hP, hP, ea, eb] at hih
    exact hih.trans hcam

/-- **Lower bound at decision nodes over lotteries.**  (Loc), (CAM) and (CAL*) give
`R_f(v) ≥ F(v)` at every complete-information decision node `v` of the group with at least two
actions, all of which lead to lotteries -/
theorem Fval_le_Rf_lottery (R : RF K) (hLoc : R.Loc) (hCAL : R.CALs) (hCAM : R.CAM)
    {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (hT : T.WF)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) {y : S.Y}
    {child : S.Act y → GTree S O K} (hp : p.subtree = .decision y child) (hc : T.countLabel y = 1)
    (hy : ag y ∈ G) (hlot : ∀ c, (child c).isLottery = true) {a₀ b₀ : S.Act y} (h₀ : a₀ ≠ b₀) :
    Fval ε p.subtree ≤ R.Rf S ag T ε G p := by
  have hwf : (GTree.decision y child).WF := hp ▸ hT.subtree p
  rw [hLoc S ag T hT ε G p y (by rw [hp]; rfl) hy hc, R.Rf_cast ag ε G hp .here, Path.cast_here, hp]
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (S.Act y) = n + 2 := by
    have := Fintype.one_lt_card_iff.2 ⟨a₀, b₀, h₀⟩
    exact ⟨Fintype.card (S.Act y) - 2, by omega⟩
  have key : ∀ a b, a ≠ b →
      lotP ε (child a) - lotP ε (child b) ≤ R.Rf S ag (.decision y child) ε G .here :=
    lb_lottery R hCAL hCAM n S ag y child ε G hn hwf hlot hy
  have h0 : 0 ≤ R.Rf S ag (.decision y child) ε G .here := by
    have h1 := key a₀ b₀ h₀
    have h2 := key b₀ a₀ h₀.symm
    linarith
  rw [Fval_lottery ε hlot]
  refine lmax_le _ (Ix.elems_ne_nil _) fun a _ => lmax_le _ (Ix.elems_ne_nil _) fun b _ => ?_
  by_cases hab : a = b
  · rw [hab, sub_self]; exact h0
  · exact key a b hab

end lower

/-! ### Rounds of rewrites below the root

The general lower bound reduces the subtree below the group's node, layer by layer, to
lotteries: (IOAci) turns the top-most decision nodes into ambiguity nodes, (Reindex) and (AMF)
remove a possibility not chosen by the world from the top-most ambiguity nodes with several
possibilities, and (Reindex) and (IST) remove the top-most ambiguity nodes with a single
possibility.  Each round is one derivation, rewriting an antichain of nodes. -/

section counts

/-- the number of decision nodes -/
def nDec : GTree S O K → ℕ
  | .outcome _ => 0
  | .decision y child => 1 + ((S.act y).elems.map fun a => nDec (child a)).sum
  | .ambiguity ι child => (ι.elems.map fun i => nDec (child i)).sum
  | .chance ι _ child => (ι.elems.map fun i => nDec (child i)).sum

/-- the number of possibilities beyond the first at ambiguity nodes -/
def nExc : GTree S O K → ℕ
  | .outcome _ => 0
  | .decision y child => ((S.act y).elems.map fun a => nExc (child a)).sum
  | .ambiguity ι child => (ι.elems.length - 1) + (ι.elems.map fun i => nExc (child i)).sum
  | .chance ι _ child => (ι.elems.map fun i => nExc (child i)).sum

/-- the number of ambiguity nodes -/
def nAmb : GTree S O K → ℕ
  | .outcome _ => 0
  | .decision y child => ((S.act y).elems.map fun a => nAmb (child a)).sum
  | .ambiguity ι child => 1 + (ι.elems.map fun i => nAmb (child i)).sum
  | .chance ι _ child => (ι.elems.map fun i => nAmb (child i)).sum

theorem sum_eq_zero_iff {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = 0 ↔ ∀ x ∈ l, f x = 0 := by
  simp [List.sum_eq_zero_iff]

theorem countLabel_decision (z y : S.Y) (child : S.Act y → GTree S O K) :
    (GTree.decision y child).countLabel z =
      (if y = z then 1 else 0) + ((S.act y).elems.map fun a => (child a).countLabel z).sum := by
  unfold GTree.countLabel
  simp only [positionsWithLabel, List.length_append, List.length_flatMap]
  congr 1
  · split_ifs <;> rfl
  · exact congrArg List.sum (List.map_congr_left fun a _ => List.length_map _)

theorem countLabel_ambiguity (z : S.Y) (ι : Ix) (child : ι.T → GTree S O K) :
    (GTree.ambiguity ι child).countLabel z = (ι.elems.map fun i => (child i).countLabel z).sum := by
  unfold GTree.countLabel
  simp only [positionsWithLabel, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun a _ => List.length_map _)

theorem countLabel_chance (z : S.Y) (ι : Ix) (p : ι.T → K) (child : ι.T → GTree S O K) :
    (GTree.chance ι p child).countLabel z = (ι.elems.map fun i => (child i).countLabel z).sum := by
  unfold GTree.countLabel
  simp only [positionsWithLabel, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun a _ => List.length_map _)

/-- a tree without decision and ambiguity nodes is a lottery -/
theorem isLottery_of : ∀ t : GTree S O K, nDec t = 0 → nAmb t = 0 → t.isLottery = true
  | .outcome _, _, _ => rfl
  | .decision _ _, h, _ => by simp [nDec] at h
  | .ambiguity _ _, _, h => by simp [nAmb] at h
  | .chance ι p child, h1, h2 => by
      simp only [GTree.isLottery, List.all_eq_true]
      intro i hi
      exact isLottery_of (child i) ((sum_eq_zero_iff _ _).1 h1 i hi) ((sum_eq_zero_iff _ _).1 h2 i hi)

end counts

/-! #### (IOAci): the top-most decision nodes become ambiguity nodes -/

section ioa

/-- the top-most decision nodes turned into ambiguity nodes -/
def ioaT : GTree S O K → GTree S O K
  | .outcome o => .outcome o
  | .decision y child => .ambiguity (S.act y) child
  | .ambiguity ι child => .ambiguity ι fun i => ioaT (child i)
  | .chance ι p child => .chance ι p fun i => ioaT (child i)

/-- the derivation -/
def ioaD : (t : GTree S O K) → Ctx (SigHom.id S) Responsibility.IOA t (ioaT t)
  | .outcome o => .outcome o
  | .decision y child => .here (IOA.toAmb y child)
  | .ambiguity ι child => .ambiguity ι fun i => ioaD (child i)
  | .chance ι p child => .chance ι p fun i => ioaD (child i)

/-- the world's choices at the converted nodes become their resolutions -/
def ioaR (w : Profile S) : (t : GTree S O K) → Res t → Res (ioaT t)
  | .outcome _, _ => ()
  | .decision y _, r => (w y, r)
  | .ambiguity _ child, (i, r) => (i, fun j => ioaR w (child j) (r j))
  | .chance _ _ child, r => fun j => ioaR w (child j) (r j)

theorem wlike_ioa (ε : Event O) [DecidablePred ε] (w : Profile S) :
    ∀ (t : GTree S O K) (r : Res t), wlike ε w (ioaT t) (ioaR w t r) = wlike ε w t r
  | .outcome _, _ => rfl
  | .decision _ _, _ => rfl
  | .ambiguity _ child, (i, r) => wlike_ioa ε w (child i) (r i)
  | .chance ι p child, r => by
      simp only [ioaT, ioaR, wlike]
      congr 1
      exact List.map_congr_left fun i _ => by rw [wlike_ioa ε w (child i) (r i)]

theorem wf_ioa : ∀ t : GTree S O K, t.WF → (ioaT t).WF
  | .outcome _, h => h
  | .decision y child, h => by
      simp only [ioaT, GTree.WF, GTree.wfB, List.all_eq_true]
      exact fun a _ => h.decision a
  | .ambiguity ι child, h => by
      simp only [ioaT, GTree.WF, GTree.wfB, List.all_eq_true]
      exact fun i _ => wf_ioa (child i) (h.ambiguity i)
  | .chance ι p child, h => by
      obtain ⟨hp, hs, hc⟩ := h.chance
      simp only [ioaT, GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨⟨fun i _ => hp i, hs⟩, fun i _ => wf_ioa (child i) (hc i)⟩

theorem nDec_ioa_le : ∀ t : GTree S O K, nDec (ioaT t) ≤ nDec t
  | .outcome _ => le_rfl
  | .decision y child => by
      change ((S.act y).elems.map fun a => nDec (child a)).sum ≤
        1 + ((S.act y).elems.map fun a => nDec (child a)).sum
      omega
  | .ambiguity ι child => by
      simp only [ioaT, nDec]
      exact List.sum_le_sum fun i _ => nDec_ioa_le (child i)
  | .chance ι p child => by
      simp only [ioaT, nDec]
      exact List.sum_le_sum fun i _ => nDec_ioa_le (child i)

theorem nDec_ioa : ∀ t : GTree S O K, 0 < nDec t → nDec (ioaT t) < nDec t
  | .outcome _, h => by simp [nDec] at h
  | .decision y child, _ => by
      change ((S.act y).elems.map fun a => nDec (child a)).sum <
        1 + ((S.act y).elems.map fun a => nDec (child a)).sum
      omega
  | .ambiguity ι child, h => by
      simp only [ioaT, nDec] at h ⊢
      obtain ⟨i, hi, hpos⟩ : ∃ i ∈ ι.elems, 0 < nDec (child i) := by
        by_contra hc
        simp only [not_exists, not_and, not_lt, Nat.le_zero] at hc
        rw [(sum_eq_zero_iff _ _).2 hc] at h
        exact lt_irrefl 0 h
      exact List.sum_lt_sum _ _ (fun j _ => nDec_ioa_le (child j)) ⟨i, hi, nDec_ioa (child i) hpos⟩
  | .chance ι p child, h => by
      simp only [ioaT, nDec] at h ⊢
      obtain ⟨i, hi, hpos⟩ : ∃ i ∈ ι.elems, 0 < nDec (child i) := by
        by_contra hc
        simp only [not_exists, not_and, not_lt, Nat.le_zero] at hc
        rw [(sum_eq_zero_iff _ _).2 hc] at h
        exact lt_irrefl 0 h
      exact List.sum_lt_sum _ _ (fun j _ => nDec_ioa_le (child j)) ⟨i, hi, nDec_ioa (child i) hpos⟩

theorem countLabel_ioa (z : S.Y) : ∀ t : GTree S O K, (ioaT t).countLabel z ≤ t.countLabel z
  | .outcome _ => le_rfl
  | .decision y child => by
      show (GTree.ambiguity (S.act y) child).countLabel z ≤ (GTree.decision y child).countLabel z
      rw [countLabel_ambiguity, countLabel_decision]
      exact Nat.le_add_left _ _
  | .ambiguity ι child => by
      show (GTree.ambiguity ι fun i => ioaT (child i)).countLabel z ≤ _
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact List.sum_le_sum fun i _ => countLabel_ioa z (child i)
  | .chance ι p child => by
      show (GTree.chance ι p fun i => ioaT (child i)).countLabel z ≤ _
      rw [countLabel_chance, countLabel_chance]
      exact List.sum_le_sum fun i _ => countLabel_ioa z (child i)

theorem occ_ioa {z : S.Y} {t : GTree S O K} (h : Occ z (ioaT t)) : Occ z t := by
  rw [occ_iff_countLabel_ne_zero] at h ⊢
  have := countLabel_ioa z t
  omega

/-- the converted labels occur in the old tree, and no longer in the new one if they occurred
there once -/
theorem ioaD_locals : ∀ (t : GTree S O K), ∀ l ∈ (ioaD t).locals,
    Occ l.2.2.label t ∧ (UniqM (· = l.2.2.label) t → ¬ Occ l.2.2.label (ioaT t))
  | .outcome _, l, hl => by simp [ioaD, Ctx.locals] at hl
  | .decision y child, l, hl => by
      simp only [ioaD, Ctx.locals, List.mem_singleton] at hl
      subst hl
      refine ⟨Occ.decision_self, fun hU ⟨q, hq⟩ => ?_⟩
      cases q with
      | here => simp [ioaT, GTree.label?] at hq
      | cons s q =>
        cases s with
        | amb a =>
          have := hU y rfl .here (.cons (.dec a) q) rfl hq
          cases this
  | .ambiguity ι child, l, hl => by
      simp only [ioaD, Ctx.locals, List.mem_flatMap] at hl
      obtain ⟨i, -, hl⟩ := hl
      obtain ⟨h1, h2⟩ := ioaD_locals (child i) l hl
      refine ⟨Occ.of_step (.amb i) h1, fun hU ⟨q, hq⟩ => ?_⟩
      cases q with
      | here => simp [ioaT, GTree.label?] at hq
      | cons s q =>
        cases s with
        | amb j =>
          by_cases hij : j = i
          · subst hij
            exact h2 (hU.step (.amb j)) ⟨q, hq⟩
          · obtain ⟨q', hq'⟩ := occ_ioa ⟨q, hq⟩
            obtain ⟨q₁, hq₁⟩ := h1
            have := hU _ rfl (.cons (.amb i) q₁) (.cons (.amb j) q') hq₁ hq'
            exact hij (Step.amb.inj (Path.cons.inj this).1).symm
  | .chance ι p child, l, hl => by
      simp only [ioaD, Ctx.locals, List.mem_flatMap] at hl
      obtain ⟨i, -, hl⟩ := hl
      obtain ⟨h1, h2⟩ := ioaD_locals (child i) l hl
      refine ⟨Occ.of_step (.chn i) h1, fun hU ⟨q, hq⟩ => ?_⟩
      cases q with
      | here => simp [ioaT, GTree.label?] at hq
      | cons s q =>
        cases s with
        | chn j =>
          by_cases hij : j = i
          · subst hij
            exact h2 (hU.step (.chn j)) ⟨q, hq⟩
          · obtain ⟨q', hq'⟩ := occ_ioa ⟨q, hq⟩
            obtain ⟨q₁, hq₁⟩ := h1
            have := hU _ rfl (.cons (.chn i) q₁) (.cons (.chn j) q') hq₁ hq'
            exact hij (Step.chn.inj (Path.cons.inj this).1).symm

end ioa

/-! #### (Reindex) and (AMF): one possibility fewer at the top-most ambiguity nodes with several -/

section amf

theorem nodup_elems : (ι : Ix) → ι.elems.Nodup
  | .fin n => List.nodup_finRange _
  | .sum a b => by
      refine List.Nodup.append ((nodup_elems a).map Sum.inl_injective)
        ((nodup_elems b).map Sum.inr_injective) ?_
      intro x hx hy
      simp only [List.mem_map] at hx hy
      obtain ⟨u, -, rfl⟩ := hx
      obtain ⟨v, -, hv⟩ := hy
      exact Sum.inr_ne_inl hv
  | .opt a => by
      refine List.nodup_cons.2 ⟨by simp, (nodup_elems a).map (Option.some_injective _)⟩

theorem sum_elems_univ {M : Type*} [AddCommMonoid M] (ι : Ix) (f : ι.T → M) :
    (ι.elems.map f).sum = ∑ x, f x :=
  (List.sum_toFinset f (nodup_elems ι)).symm

/-- a sum over the possibilities of a shape, through a bijection from the options of another -/
theorem sum_shrink {M : Type*} [AddCommMonoid M] {κ ι : Ix} (e : (Ix.opt κ).T ≃ ι.T)
    (f : ι.T → M) : (κ.elems.map fun i => f (e (some i))).sum + f (e none) = (ι.elems.map f).sum := by
  have h1 : ((Ix.opt κ).elems.map fun x => f (e x)).sum = (ι.elems.map f).sum := by
    rw [sum_elems_univ, sum_elems_univ]
    exact @Fintype.sum_equiv _ _ _ (ixFintype _) (ixFintype _) _ e (fun x => f (e x)) f (fun _ => rfl)
  rw [← h1]
  simp only [Ix.elems, List.map_cons, List.sum_cons, List.map_map]
  rw [add_comm]
  rfl

theorem length_shrink {κ ι : Ix} (e : (Ix.opt κ).T ≃ ι.T) : κ.elems.length + 1 = ι.elems.length := by
  have := sum_shrink (M := ℕ) e (fun _ => 1)
  simpa using this

theorem two_fin (n : ℕ) : ∃ x y : (Ix.fin (n + 1)).T, x ≠ y := ⟨0, 1, by simp⟩
theorem two_sum (a b : Ix) : ∃ x y : (Ix.sum a b).T, x ≠ y := ⟨.inl a.default, .inr b.default, by simp⟩
theorem two_opt (a : Ix) : ∃ x y : (Ix.opt a).T, x ≠ y := ⟨none, some a.default, by simp⟩

theorem exists_shrink (ι : Ix) (h : ∃ x y : ι.T, x ≠ y) (j : ι.T) :
    ∃ e : (Ix.opt (.fin (Fintype.card ι.T - 2))).T ≃ ι.T, e none ≠ j := by
  obtain ⟨x, y, hxy⟩ := h
  obtain ⟨c, hc⟩ : ∃ c, c ≠ j :=
    if hx : x = j then ⟨y, fun hy => hxy (hx.trans hy.symm)⟩ else ⟨x, hx⟩
  have h2 := Fintype.one_lt_card_iff.2 ⟨x, y, hxy⟩
  have hcard : Fintype.card {z // z ≠ c} = Fintype.card ι.T - 2 + 1 := by
    have := Fintype.card_congr (Equiv.optionSubtypeNe c)
    rw [Fintype.card_option] at this
    omega
  refine ⟨(Equiv.optionCongr (Fintype.equivFinOfCardEq hcard).symm).trans (Equiv.optionSubtypeNe c), ?_⟩
  change c ≠ j
  exact hc

/-- a bijection onto the possibilities of a shape with at least two, hitting a possibility
other than `j` with `none` -/
noncomputable def shrinkE (ι : Ix) (h : ∃ x y : ι.T, x ≠ y) (j : ι.T) :
    (Ix.opt (.fin (Fintype.card ι.T - 2))).T ≃ ι.T :=
  Classical.choose (exists_shrink ι h j)

theorem shrinkE_none (ι : Ix) (h : ∃ x y : ι.T, x ≠ y) (j : ι.T) : shrinkE ι h j none ≠ j :=
  Classical.choose_spec (exists_shrink ι h j)

theorem exists_shrinkIdx (ι : Ix) (h : ∃ x y : ι.T, x ≠ y) (j : ι.T) :
    ∃ i, shrinkE ι h j (some i) = j := by
  cases hj : (shrinkE ι h j).symm j with
  | none =>
    exact absurd (by rw [← hj, Equiv.apply_symm_apply]) (shrinkE_none ι h j)
  | some i => exact ⟨i, by rw [← hj, Equiv.apply_symm_apply]⟩

/-- the index of `j` after the shrinking -/
noncomputable def shrinkIdx (ι : Ix) (h : ∃ x y : ι.T, x ≠ y) (j : ι.T) :
    (Ix.fin (Fintype.card ι.T - 2)).T :=
  Classical.choose (exists_shrinkIdx ι h j)

theorem shrinkE_idx (ι : Ix) (h : ∃ x y : ι.T, x ≠ y) (j : ι.T) :
    shrinkE ι h j (some (shrinkIdx ι h j)) = j :=
  Classical.choose_spec (exists_shrinkIdx ι h j)

/-- the re-indexed node -/
noncomputable def reiAt {ι : Ix} (child : ι.T → GTree S O K) (h : ∃ x y : ι.T, x ≠ y) (j : ι.T) :
    GTree S O K :=
  .ambiguity (.opt (.fin (Fintype.card ι.T - 2))) fun x => child (shrinkE ι h j x)

/-- the node without the possibility at `none` -/
noncomputable def amfAt {ι : Ix} (child : ι.T → GTree S O K) (h : ∃ x y : ι.T, x ≠ y) (j : ι.T) :
    GTree S O K :=
  .ambiguity (.fin (Fintype.card ι.T - 2)) fun i => child (shrinkE ι h j (some i))

/-- the top-most ambiguity nodes with several possibilities re-indexed (depending on the
resolution `r`) -/
noncomputable def reiT : (t : GTree S O K) → Res t → GTree S O K
  | .outcome o, _ => .outcome o
  | .decision y child, r => .decision y fun a => reiT (child a) (r a)
  | .ambiguity (.fin 0) child, (_, r) => .ambiguity (.fin 0) fun i => reiT (child i) (r i)
  | .ambiguity (.fin (n + 1)) child, (j, _) => reiAt child (two_fin n) j
  | .ambiguity (.sum a b) child, (j, _) => reiAt child (two_sum a b) j
  | .ambiguity (.opt a) child, (j, _) => reiAt child (two_opt a) j
  | .chance ι p child, r => .chance ι p fun i => reiT (child i) (r i)

/-- … and then without their possibility at `none` -/
noncomputable def amfT : (t : GTree S O K) → Res t → GTree S O K
  | .outcome o, _ => .outcome o
  | .decision y child, r => .decision y fun a => amfT (child a) (r a)
  | .ambiguity (.fin 0) child, (_, r) => .ambiguity (.fin 0) fun i => amfT (child i) (r i)
  | .ambiguity (.fin (n + 1)) child, (j, _) => amfAt child (two_fin n) j
  | .ambiguity (.sum a b) child, (j, _) => amfAt child (two_sum a b) j
  | .ambiguity (.opt a) child, (j, _) => amfAt child (two_opt a) j
  | .chance ι p child, r => .chance ι p fun i => amfT (child i) (r i)

noncomputable def reiD : (t : GTree S O K) → (r : Res t) →
    Ctx (SigHom.id S) Responsibility.Reindex t (reiT t r)
  | .outcome o, _ => .outcome o
  | .decision y child, r => .decision y fun a => reiD (child a) (r a)
  | .ambiguity (.fin 0) child, (_, r) => .ambiguity (.fin 0) fun i => reiD (child i) (r i)
  | .ambiguity (.fin (n + 1)) child, (j, _) => .here (Reindex.amb _ _ (shrinkE _ (two_fin n) j) child)
  | .ambiguity (.sum a b) child, (j, _) => .here (Reindex.amb _ _ (shrinkE _ (two_sum a b) j) child)
  | .ambiguity (.opt a) child, (j, _) => .here (Reindex.amb _ _ (shrinkE _ (two_opt a) j) child)
  | .chance ι p child, r => .chance ι p fun i => reiD (child i) (r i)

noncomputable def amfD : (t : GTree S O K) → (r : Res t) →
    Ctx (SigHom.id S) Responsibility.AMF (reiT t r) (amfT t r)
  | .outcome o, _ => .outcome o
  | .decision y child, r => .decision y fun a => amfD (child a) (r a)
  | .ambiguity (.fin 0) child, (_, r) => .ambiguity (.fin 0) fun i => amfD (child i) (r i)
  | .ambiguity (.fin (n + 1)) child, (j, _) =>
      .here (AMF.remove _ fun x => child (shrinkE _ (two_fin n) j x))
  | .ambiguity (.sum a b) child, (j, _) =>
      .here (AMF.remove _ fun x => child (shrinkE _ (two_sum a b) j x))
  | .ambiguity (.opt a) child, (j, _) =>
      .here (AMF.remove _ fun x => child (shrinkE _ (two_opt a) j x))
  | .chance ι p child, r => .chance ι p fun i => amfD (child i) (r i)

/-- the resolution after the removal -/
noncomputable def amfR : (t : GTree S O K) → (r : Res t) → Res (amfT t r)
  | .outcome _, _ => ()
  | .decision _ child, r => fun a => amfR (child a) (r a)
  | .ambiguity (.fin 0) child, (i, r) => (i, fun j => amfR (child j) (r j))
  | .ambiguity (.fin (n + 1)) _, (j, r) =>
      (shrinkIdx _ (two_fin n) j, fun i => r (shrinkE _ (two_fin n) j (some i)))
  | .ambiguity (.sum a b) _, (j, r) =>
      (shrinkIdx _ (two_sum a b) j, fun i => r (shrinkE _ (two_sum a b) j (some i)))
  | .ambiguity (.opt a) _, (j, r) =>
      (shrinkIdx _ (two_opt a) j, fun i => r (shrinkE _ (two_opt a) j (some i)))
  | .chance _ _ child, r => fun j => amfR (child j) (r j)

theorem sum_reindex {M : Type*} [AddCommMonoid M] {ι' ι : Ix} (e : ι'.T ≃ ι.T) (f : ι.T → M) :
    (ι'.elems.map fun x => f (e x)).sum = (ι.elems.map f).sum := by
  rw [sum_elems_univ, sum_elems_univ]
  exact @Fintype.sum_equiv _ _ _ (ixFintype _) (ixFintype _) _ e (fun x => f (e x)) f (fun _ => rfl)

/-! The properties of the round at a single node -/

section atNode
variable {ι : Ix} (child : ι.T → GTree S O K) (h : ∃ x y : ι.T, x ≠ y) (j : ι.T)

theorem wlike_amfAt (ε : Event O) [DecidablePred ε] (w : Profile S) (r : (i : ι.T) → Res (child i)) :
    wlike ε w (amfAt child h j)
        ((shrinkIdx ι h j, fun i => r (shrinkE ι h j (some i))) : Res (amfAt child h j)) =
      wlike ε w (.ambiguity ι child) (j, r) := by
  have key : ∀ z, z = j → wlike ε w (child z) (r z) = wlike ε w (child j) (r j) := by
    rintro z rfl; rfl
  exact key _ (shrinkE_idx ι h j)

theorem wf_reiAt (hwf : (GTree.ambiguity ι child).WF) : (reiAt child h j).WF := by
  simp only [reiAt, GTree.WF, GTree.wfB, List.all_eq_true]
  exact fun x _ => hwf.ambiguity _

theorem wf_amfAt (hwf : (GTree.ambiguity ι child).WF) : (amfAt child h j).WF := by
  simp only [amfAt, GTree.WF, GTree.wfB, List.all_eq_true]
  exact fun x _ => hwf.ambiguity _

theorem countLabel_reiAt (z : S.Y) :
    (reiAt child h j).countLabel z = (GTree.ambiguity ι child).countLabel z := by
  rw [reiAt, countLabel_ambiguity, countLabel_ambiguity]
  exact sum_reindex (shrinkE ι h j) fun i => (child i).countLabel z

theorem countLabel_amfAt (z : S.Y) :
    (amfAt child h j).countLabel z ≤ (GTree.ambiguity ι child).countLabel z := by
  rw [amfAt, countLabel_ambiguity, countLabel_ambiguity,
    ← sum_shrink (shrinkE ι h j) fun i => (child i).countLabel z]
  exact Nat.le_add_right _ _

theorem nExc_amfAt : nExc (amfAt child h j) < nExc (.ambiguity ι child) := by
  have hl := length_shrink (shrinkE ι h j)
  have hs := sum_shrink (shrinkE ι h j) fun i => nExc (child i)
  have hne : (Ix.fin (Fintype.card ι.T - 2)).elems.length ≠ 0 :=
    fun h0 => Ix.elems_ne_nil _ (List.length_eq_zero_iff.1 h0)
  change ((Ix.fin (Fintype.card ι.T - 2)).elems.length - 1) +
      ((Ix.fin (Fintype.card ι.T - 2)).elems.map fun i => nExc (child (shrinkE ι h j (some i)))).sum <
    (ι.elems.length - 1) + (ι.elems.map fun i => nExc (child i)).sum
  omega

theorem nDec_amfAt (h0 : nDec (.ambiguity ι child) = 0) : nDec (amfAt child h j) = 0 := by
  have hs := sum_shrink (shrinkE ι h j) fun i => nDec (child i)
  change ((Ix.fin (Fintype.card ι.T - 2)).elems.map fun i => nDec (child (shrinkE ι h j (some i)))).sum = 0
  change (ι.elems.map fun i => nDec (child i)).sum = 0 at h0
  omega

end atNode

theorem wlike_amf (ε : Event O) [DecidablePred ε] (w : Profile S) :
    ∀ (t : GTree S O K) (r : Res t), wlike ε w (amfT t r) (amfR t r) = wlike ε w t r
  | .outcome _, _ => rfl
  | .decision y child, r => wlike_amf ε w (child (w y)) (r (w y))
  | .ambiguity (.fin 0) child, (i, r) => wlike_amf ε w (child i) (r i)
  | .ambiguity (.fin (n + 1)) child, (j, r) => wlike_amfAt child (two_fin n) j ε w r
  | .ambiguity (.sum a b) child, (j, r) => wlike_amfAt child (two_sum a b) j ε w r
  | .ambiguity (.opt a) child, (j, r) => wlike_amfAt child (two_opt a) j ε w r
  | .chance ι p child, r => by
      simp only [amfT, amfR, wlike]
      congr 1
      exact List.map_congr_left fun i _ => by rw [wlike_amf ε w (child i) (r i)]

theorem countLabel_rei (z : S.Y) : ∀ (t : GTree S O K) (r : Res t), (reiT t r).countLabel z = t.countLabel z
  | .outcome _, _ => rfl
  | .decision y child, r => by
      show (GTree.decision y fun a => reiT (child a) (r a)).countLabel z = _
      rw [countLabel_decision, countLabel_decision]
      congr 1
      exact congrArg List.sum (List.map_congr_left fun a _ => countLabel_rei z (child a) (r a))
  | .ambiguity (.fin 0) child, (_, r) => by
      show (GTree.ambiguity (.fin 0) fun i => reiT (child i) (r i)).countLabel z = _
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact congrArg List.sum (List.map_congr_left fun i _ => countLabel_rei z (child i) (r i))
  | .ambiguity (.fin (n + 1)) child, (j, _) => countLabel_reiAt child (two_fin n) j z
  | .ambiguity (.sum a b) child, (j, _) => countLabel_reiAt child (two_sum a b) j z
  | .ambiguity (.opt a) child, (j, _) => countLabel_reiAt child (two_opt a) j z
  | .chance ι p child, r => by
      show (GTree.chance ι p fun i => reiT (child i) (r i)).countLabel z = _
      rw [countLabel_chance, countLabel_chance]
      exact congrArg List.sum (List.map_congr_left fun i _ => countLabel_rei z (child i) (r i))

theorem countLabel_amf (z : S.Y) : ∀ (t : GTree S O K) (r : Res t), (amfT t r).countLabel z ≤ t.countLabel z
  | .outcome _, _ => le_rfl
  | .decision y child, r => by
      show (GTree.decision y fun a => amfT (child a) (r a)).countLabel z ≤ _
      rw [countLabel_decision, countLabel_decision]
      exact Nat.add_le_add_left (List.sum_le_sum fun a _ => countLabel_amf z (child a) (r a)) _
  | .ambiguity (.fin 0) child, (_, r) => by
      show (GTree.ambiguity (.fin 0) fun i => amfT (child i) (r i)).countLabel z ≤ _
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact List.sum_le_sum fun i _ => countLabel_amf z (child i) (r i)
  | .ambiguity (.fin (n + 1)) child, (j, _) => countLabel_amfAt child (two_fin n) j z
  | .ambiguity (.sum a b) child, (j, _) => countLabel_amfAt child (two_sum a b) j z
  | .ambiguity (.opt a) child, (j, _) => countLabel_amfAt child (two_opt a) j z
  | .chance ι p child, r => by
      show (GTree.chance ι p fun i => amfT (child i) (r i)).countLabel z ≤ _
      rw [countLabel_chance, countLabel_chance]
      exact List.sum_le_sum fun i _ => countLabel_amf z (child i) (r i)

theorem wf_rei : ∀ (t : GTree S O K) (r : Res t), t.WF → (reiT t r).WF
  | .outcome _, _, h => h
  | .decision y child, r, h => by
      simp only [reiT, GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun a _ => ?_, fun a _ => wf_rei (child a) (r a) (h.decision a)⟩
      rw [countLabel_rei]
      exact h.countLabel_child a
  | .ambiguity (.fin 0) child, (_, r), h => by
      simp only [reiT, GTree.WF, GTree.wfB, List.all_eq_true]
      exact fun i _ => wf_rei (child i) (r i) (h.ambiguity i)
  | .ambiguity (.fin (n + 1)) child, (j, _), h => wf_reiAt child (two_fin n) j h
  | .ambiguity (.sum a b) child, (j, _), h => wf_reiAt child (two_sum a b) j h
  | .ambiguity (.opt a) child, (j, _), h => wf_reiAt child (two_opt a) j h
  | .chance ι p child, r, h => by
      obtain ⟨hp, hs, hc⟩ := h.chance
      simp only [reiT, GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨⟨fun i _ => hp i, hs⟩, fun i _ => wf_rei (child i) (r i) (hc i)⟩

theorem wf_amf : ∀ (t : GTree S O K) (r : Res t), t.WF → (amfT t r).WF
  | .outcome _, _, h => h
  | .decision y child, r, h => by
      simp only [amfT, GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun a _ => ?_, fun a _ => wf_amf (child a) (r a) (h.decision a)⟩
      have := countLabel_amf y (child a) (r a)
      have := h.countLabel_child a
      omega
  | .ambiguity (.fin 0) child, (_, r), h => by
      simp only [amfT, GTree.WF, GTree.wfB, List.all_eq_true]
      exact fun i _ => wf_amf (child i) (r i) (h.ambiguity i)
  | .ambiguity (.fin (n + 1)) child, (j, _), h => wf_amfAt child (two_fin n) j h
  | .ambiguity (.sum a b) child, (j, _), h => wf_amfAt child (two_sum a b) j h
  | .ambiguity (.opt a) child, (j, _), h => wf_amfAt child (two_opt a) j h
  | .chance ι p child, r, h => by
      obtain ⟨hp, hs, hc⟩ := h.chance
      simp only [amfT, GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨⟨fun i _ => hp i, hs⟩, fun i _ => wf_amf (child i) (r i) (hc i)⟩

theorem nDec_amf : ∀ (t : GTree S O K) (r : Res t), nDec t = 0 → nDec (amfT t r) = 0
  | .outcome _, _, _ => rfl
  | .decision _ _, _, h => by simp [nDec] at h
  | .ambiguity (.fin 0) child, (_, r), h => by
      change ((Ix.fin 0).elems.map fun i => nDec (amfT (child i) (r i))).sum = 0
      change ((Ix.fin 0).elems.map fun i => nDec (child i)).sum = 0 at h
      rw [sum_eq_zero_iff] at h ⊢
      exact fun i hi => nDec_amf (child i) (r i) (h i hi)
  | .ambiguity (.fin (n + 1)) child, (j, _), h => nDec_amfAt child (two_fin n) j h
  | .ambiguity (.sum a b) child, (j, _), h => nDec_amfAt child (two_sum a b) j h
  | .ambiguity (.opt a) child, (j, _), h => nDec_amfAt child (two_opt a) j h
  | .chance ι p child, r, h => by
      change (ι.elems.map fun i => nDec (amfT (child i) (r i))).sum = 0
      change (ι.elems.map fun i => nDec (child i)).sum = 0 at h
      rw [sum_eq_zero_iff] at h ⊢
      exact fun i hi => nDec_amf (child i) (r i) (h i hi)

theorem nExc_amf : ∀ (t : GTree S O K) (r : Res t),
    nExc (amfT t r) ≤ nExc t ∧ (0 < nExc t → nExc (amfT t r) < nExc t)
  | .outcome _, _ => ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩
  | .decision y child, r => by
      change ((S.act y).elems.map fun a => nExc (amfT (child a) (r a))).sum ≤
          ((S.act y).elems.map fun a => nExc (child a)).sum ∧
        (0 < ((S.act y).elems.map fun a => nExc (child a)).sum →
          ((S.act y).elems.map fun a => nExc (amfT (child a) (r a))).sum <
            ((S.act y).elems.map fun a => nExc (child a)).sum)
      refine ⟨List.sum_le_sum fun a _ => (nExc_amf (child a) (r a)).1, fun hpos => ?_⟩
      obtain ⟨a, ha, hpa⟩ : ∃ a ∈ (S.act y).elems, 0 < nExc (child a) := by
        by_contra hc
        simp only [not_exists, not_and, not_lt, Nat.le_zero] at hc
        rw [(sum_eq_zero_iff _ _).2 hc] at hpos
        exact lt_irrefl 0 hpos
      exact List.sum_lt_sum _ _ (fun b _ => (nExc_amf (child b) (r b)).1)
        ⟨a, ha, (nExc_amf (child a) (r a)).2 hpa⟩
  | .ambiguity (.fin 0) child, (_, r) => by
      change (1 - 1) + ((Ix.fin 0).elems.map fun i => nExc (amfT (child i) (r i))).sum ≤
          (1 - 1) + ((Ix.fin 0).elems.map fun i => nExc (child i)).sum ∧
        (0 < (1 - 1) + ((Ix.fin 0).elems.map fun i => nExc (child i)).sum →
          (1 - 1) + ((Ix.fin 0).elems.map fun i => nExc (amfT (child i) (r i))).sum <
            (1 - 1) + ((Ix.fin 0).elems.map fun i => nExc (child i)).sum)
      simp only [Nat.sub_self, zero_add]
      refine ⟨List.sum_le_sum fun i _ => (nExc_amf (child i) (r i)).1, fun hpos => ?_⟩
      obtain ⟨i, hi, hpi⟩ : ∃ i ∈ (Ix.fin 0).elems, 0 < nExc (child i) := by
        by_contra hc
        simp only [not_exists, not_and, not_lt, Nat.le_zero] at hc
        rw [(sum_eq_zero_iff _ _).2 hc] at hpos
        exact lt_irrefl 0 hpos
      exact List.sum_lt_sum _ _ (fun k _ => (nExc_amf (child k) (r k)).1)
        ⟨i, hi, (nExc_amf (child i) (r i)).2 hpi⟩
  | .ambiguity (.fin (n + 1)) child, (j, _) =>
      ⟨(nExc_amfAt child (two_fin n) j).le, fun _ => nExc_amfAt child (two_fin n) j⟩
  | .ambiguity (.sum a b) child, (j, _) =>
      ⟨(nExc_amfAt child (two_sum a b) j).le, fun _ => nExc_amfAt child (two_sum a b) j⟩
  | .ambiguity (.opt a) child, (j, _) =>
      ⟨(nExc_amfAt child (two_opt a) j).le, fun _ => nExc_amfAt child (two_opt a) j⟩
  | .chance ι p child, r => by
      change (ι.elems.map fun i => nExc (amfT (child i) (r i))).sum ≤
          (ι.elems.map fun i => nExc (child i)).sum ∧
        (0 < (ι.elems.map fun i => nExc (child i)).sum →
          (ι.elems.map fun i => nExc (amfT (child i) (r i))).sum <
            (ι.elems.map fun i => nExc (child i)).sum)
      refine ⟨List.sum_le_sum fun i _ => (nExc_amf (child i) (r i)).1, fun hpos => ?_⟩
      obtain ⟨i, hi, hpi⟩ : ∃ i ∈ ι.elems, 0 < nExc (child i) := by
        by_contra hc
        simp only [not_exists, not_and, not_lt, Nat.le_zero] at hc
        rw [(sum_eq_zero_iff _ _).2 hc] at hpos
        exact lt_irrefl 0 hpos
      exact List.sum_lt_sum _ _ (fun k _ => (nExc_amf (child k) (r k)).1)
        ⟨i, hi, (nExc_amf (child i) (r i)).2 hpi⟩

end amf

/-! #### (Reindex) and (IST): the top-most ambiguity nodes with one possibility disappear -/

section ist

/-- the identity of a one-element shape, as a constant function -/
def e₀ : (Ix.fin 0).T ≃ (Ix.fin 0).T where
  toFun _ := 0
  invFun _ := 0
  left_inv _ := Subsingleton.elim (α := Fin 1) _ _
  right_inv _ := Subsingleton.elim (α := Fin 1) _ _

/-- the top-most ambiguity nodes with one possibility, with a constant successor function -/
def normT : GTree S O K → GTree S O K
  | .outcome o => .outcome o
  | .decision y child => .decision y fun a => normT (child a)
  | .ambiguity (.fin 0) child => .ambiguity (.fin 0) fun j => child (e₀ j)
  | .ambiguity (.fin (n + 1)) child => .ambiguity (.fin (n + 1)) fun i => normT (child i)
  | .ambiguity (.sum a b) child => .ambiguity (.sum a b) fun i => normT (child i)
  | .ambiguity (.opt a) child => .ambiguity (.opt a) fun i => normT (child i)
  | .chance ι p child => .chance ι p fun i => normT (child i)

/-- … and then removed -/
def istT : GTree S O K → GTree S O K
  | .outcome o => .outcome o
  | .decision y child => .decision y fun a => istT (child a)
  | .ambiguity (.fin 0) child => child 0
  | .ambiguity (.fin (n + 1)) child => .ambiguity (.fin (n + 1)) fun i => istT (child i)
  | .ambiguity (.sum a b) child => .ambiguity (.sum a b) fun i => istT (child i)
  | .ambiguity (.opt a) child => .ambiguity (.opt a) fun i => istT (child i)
  | .chance ι p child => .chance ι p fun i => istT (child i)

def normD : (t : GTree S O K) → Ctx (SigHom.id S) Responsibility.Reindex t (normT t)
  | .outcome o => .outcome o
  | .decision y child => .decision y fun a => normD (child a)
  | .ambiguity (.fin 0) child => .here (Reindex.amb (.fin 0) (.fin 0) e₀ child)
  | .ambiguity (.fin (n + 1)) child => .ambiguity (.fin (n + 1)) fun i => normD (child i)
  | .ambiguity (.sum a b) child => .ambiguity (.sum a b) fun i => normD (child i)
  | .ambiguity (.opt a) child => .ambiguity (.opt a) fun i => normD (child i)
  | .chance ι p child => .chance ι p fun i => normD (child i)

def istD : (t : GTree S O K) → Ctx (SigHom.id S) Responsibility.IST (normT t) (istT t)
  | .outcome o => .outcome o
  | .decision y child => .decision y fun a => istD (child a)
  | .ambiguity (.fin 0) child => .here (IST.amb (child 0))
  | .ambiguity (.fin (n + 1)) child => .ambiguity (.fin (n + 1)) fun i => istD (child i)
  | .ambiguity (.sum a b) child => .ambiguity (.sum a b) fun i => istD (child i)
  | .ambiguity (.opt a) child => .ambiguity (.opt a) fun i => istD (child i)
  | .chance ι p child => .chance ι p fun i => istD (child i)

/-- the resolution after the removal -/
def istR : (t : GTree S O K) → Res t → Res (istT t)
  | .outcome _, _ => ()
  | .decision _ child, r => fun a => istR (child a) (r a)
  | .ambiguity (.fin 0) _, (_, r) => r 0
  | .ambiguity (.fin (_ + 1)) child, (i, r) => (i, fun j => istR (child j) (r j))
  | .ambiguity (.sum _ _) child, (i, r) => (i, fun j => istR (child j) (r j))
  | .ambiguity (.opt _) child, (i, r) => (i, fun j => istR (child j) (r j))
  | .chance _ _ child, r => fun j => istR (child j) (r j)

theorem istD_label : ∀ (t : GTree S O K), ∀ l ∈ (istD t).locals, IST.label? l.2.2 = none
  | .outcome _, l, hl => by simp [istD, Ctx.locals] at hl
  | .decision y child, l, hl => by
      simp only [istD, Ctx.locals, List.mem_flatMap] at hl
      obtain ⟨a, -, hl⟩ := hl
      exact istD_label (child a) l hl
  | .ambiguity (.fin 0) child, l, hl => by
      simp only [istD, Ctx.locals, List.mem_singleton] at hl
      subst hl; rfl
  | .ambiguity (.fin (n + 1)) child, l, hl => by
      simp only [istD, Ctx.locals, List.mem_flatMap] at hl
      obtain ⟨i, -, hl⟩ := hl
      exact istD_label (child i) l hl
  | .ambiguity (.sum a b) child, l, hl => by
      simp only [istD, Ctx.locals, List.mem_flatMap] at hl
      obtain ⟨i, -, hl⟩ := hl
      exact istD_label (child i) l hl
  | .ambiguity (.opt a) child, l, hl => by
      simp only [istD, Ctx.locals, List.mem_flatMap] at hl
      obtain ⟨i, -, hl⟩ := hl
      exact istD_label (child i) l hl
  | .chance ι p child, l, hl => by
      simp only [istD, Ctx.locals, List.mem_flatMap] at hl
      obtain ⟨i, -, hl⟩ := hl
      exact istD_label (child i) l hl

theorem wlike_ist (ε : Event O) [DecidablePred ε] (w : Profile S) :
    ∀ (t : GTree S O K) (r : Res t), wlike ε w (istT t) (istR t r) = wlike ε w t r
  | .outcome _, _ => rfl
  | .decision y child, r => wlike_ist ε w (child (w y)) (r (w y))
  | .ambiguity (.fin 0) child, (i, r) => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
  | .ambiguity (.fin (n + 1)) child, (i, r) => wlike_ist ε w (child i) (r i)
  | .ambiguity (.sum a b) child, (i, r) => wlike_ist ε w (child i) (r i)
  | .ambiguity (.opt a) child, (i, r) => wlike_ist ε w (child i) (r i)
  | .chance ι p child, r => by
      simp only [istT, istR, wlike]
      congr 1
      exact List.map_congr_left fun i _ => by rw [wlike_ist ε w (child i) (r i)]

theorem countLabel_norm (z : S.Y) : ∀ t : GTree S O K, (normT t).countLabel z = t.countLabel z
  | .outcome _ => rfl
  | .decision y child => by
      show (GTree.decision y fun a => normT (child a)).countLabel z = _
      rw [countLabel_decision, countLabel_decision]
      congr 1
      exact congrArg List.sum (List.map_congr_left fun a _ => countLabel_norm z (child a))
  | .ambiguity (.fin 0) child => by
      show (GTree.ambiguity (.fin 0) fun j => child (e₀ j)).countLabel z = _
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact sum_reindex e₀ fun i => (child i).countLabel z
  | .ambiguity (.fin (n + 1)) child => by
      show (GTree.ambiguity (.fin (n + 1)) fun i => normT (child i)).countLabel z = _
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact congrArg List.sum (List.map_congr_left fun i _ => countLabel_norm z (child i))
  | .ambiguity (.sum a b) child => by
      show (GTree.ambiguity (.sum a b) fun i => normT (child i)).countLabel z = _
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact congrArg List.sum (List.map_congr_left fun i _ => countLabel_norm z (child i))
  | .ambiguity (.opt a) child => by
      show (GTree.ambiguity (.opt a) fun i => normT (child i)).countLabel z = _
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact congrArg List.sum (List.map_congr_left fun i _ => countLabel_norm z (child i))
  | .chance ι p child => by
      show (GTree.chance ι p fun i => normT (child i)).countLabel z = _
      rw [countLabel_chance, countLabel_chance]
      exact congrArg List.sum (List.map_congr_left fun i _ => countLabel_norm z (child i))

theorem countLabel_ist (z : S.Y) : ∀ t : GTree S O K, (istT t).countLabel z ≤ t.countLabel z
  | .outcome _ => le_rfl
  | .decision y child => by
      show (GTree.decision y fun a => istT (child a)).countLabel z ≤ _
      rw [countLabel_decision, countLabel_decision]
      exact Nat.add_le_add_left (List.sum_le_sum fun a _ => countLabel_ist z (child a)) _
  | .ambiguity (.fin 0) child => by
      show (child 0).countLabel z ≤ _
      rw [countLabel_ambiguity]
      exact List.le_sum_of_mem (List.mem_map.2 ⟨0, Ix.mem_elems _ 0, rfl⟩)
  | .ambiguity (.fin (n + 1)) child => by
      show (GTree.ambiguity (.fin (n + 1)) fun i => istT (child i)).countLabel z ≤ _
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact List.sum_le_sum fun i _ => countLabel_ist z (child i)
  | .ambiguity (.sum a b) child => by
      show (GTree.ambiguity (.sum a b) fun i => istT (child i)).countLabel z ≤ _
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact List.sum_le_sum fun i _ => countLabel_ist z (child i)
  | .ambiguity (.opt a) child => by
      show (GTree.ambiguity (.opt a) fun i => istT (child i)).countLabel z ≤ _
      rw [countLabel_ambiguity, countLabel_ambiguity]
      exact List.sum_le_sum fun i _ => countLabel_ist z (child i)
  | .chance ι p child => by
      show (GTree.chance ι p fun i => istT (child i)).countLabel z ≤ _
      rw [countLabel_chance, countLabel_chance]
      exact List.sum_le_sum fun i _ => countLabel_ist z (child i)

theorem wf_norm : ∀ t : GTree S O K, t.WF → (normT t).WF
  | .outcome _, h => h
  | .decision y child, h => by
      simp only [normT, GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun a _ => ?_, fun a _ => wf_norm (child a) (h.decision a)⟩
      rw [countLabel_norm]
      exact h.countLabel_child a
  | .ambiguity (.fin 0) child, h => by
      simp only [normT, GTree.WF, GTree.wfB, List.all_eq_true]
      exact fun i _ => h.ambiguity _
  | .ambiguity (.fin (n + 1)) child, h => by
      simp only [normT, GTree.WF, GTree.wfB, List.all_eq_true]
      exact fun i _ => wf_norm (child i) (h.ambiguity i)
  | .ambiguity (.sum a b) child, h => by
      simp only [normT, GTree.WF, GTree.wfB, List.all_eq_true]
      exact fun i _ => wf_norm (child i) (h.ambiguity i)
  | .ambiguity (.opt a) child, h => by
      simp only [normT, GTree.WF, GTree.wfB, List.all_eq_true]
      exact fun i _ => wf_norm (child i) (h.ambiguity i)
  | .chance ι p child, h => by
      obtain ⟨hp, hs, hc⟩ := h.chance
      simp only [normT, GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨⟨fun i _ => hp i, hs⟩, fun i _ => wf_norm (child i) (hc i)⟩

theorem wf_ist : ∀ t : GTree S O K, t.WF → (istT t).WF
  | .outcome _, h => h
  | .decision y child, h => by
      simp only [istT, GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun a _ => ?_, fun a _ => wf_ist (child a) (h.decision a)⟩
      have := countLabel_ist y (child a)
      have := h.countLabel_child a
      omega
  | .ambiguity (.fin 0) child, h => h.ambiguity 0
  | .ambiguity (.fin (n + 1)) child, h => by
      simp only [istT, GTree.WF, GTree.wfB, List.all_eq_true]
      exact fun i _ => wf_ist (child i) (h.ambiguity i)
  | .ambiguity (.sum a b) child, h => by
      simp only [istT, GTree.WF, GTree.wfB, List.all_eq_true]
      exact fun i _ => wf_ist (child i) (h.ambiguity i)
  | .ambiguity (.opt a) child, h => by
      simp only [istT, GTree.WF, GTree.wfB, List.all_eq_true]
      exact fun i _ => wf_ist (child i) (h.ambiguity i)
  | .chance ι p child, h => by
      obtain ⟨hp, hs, hc⟩ := h.chance
      simp only [istT, GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      exact ⟨⟨fun i _ => hp i, hs⟩, fun i _ => wf_ist (child i) (hc i)⟩

theorem sum_fin0 (f : (Ix.fin 0).T → ℕ) : ((Ix.fin 0).elems.map f).sum = f 0 := by
  simp [Ix.elems, List.finRange]

theorem two_le_length {ι : Ix} (h : ∃ x y : ι.T, x ≠ y) : 2 ≤ ι.elems.length := by
  have h1 := Fintype.one_lt_card_iff.2 h
  have h2 : Fintype.card ι.T ≤ ι.elems.length := List.toFinset_card_le _
  omega

theorem nExc_pos {ι : Ix} (h : ∃ x y : ι.T, x ≠ y) (child : ι.T → GTree S O K) :
    0 < nExc (.ambiguity ι child) := by
  have := two_le_length h
  change 0 < (ι.elems.length - 1) + (ι.elems.map fun i => nExc (child i)).sum
  omega

theorem nDec_ist : ∀ t : GTree S O K, nDec t = 0 → nDec (istT t) = 0
  | .outcome _, _ => rfl
  | .decision _ _, h => by simp [nDec] at h
  | .ambiguity (.fin 0) child, h => by
      change ((Ix.fin 0).elems.map fun i => nDec (child i)).sum = 0 at h
      rw [sum_fin0] at h
      exact h
  | .ambiguity (.fin (n + 1)) child, h => by
      change ((Ix.fin (n + 1)).elems.map fun i => nDec (child i)).sum = 0 at h
      change ((Ix.fin (n + 1)).elems.map fun i => nDec (istT (child i))).sum = 0
      rw [sum_eq_zero_iff] at h ⊢
      exact fun i hi => nDec_ist (child i) (h i hi)
  | .ambiguity (.sum a b) child, h => by
      change ((Ix.sum a b).elems.map fun i => nDec (child i)).sum = 0 at h
      change ((Ix.sum a b).elems.map fun i => nDec (istT (child i))).sum = 0
      rw [sum_eq_zero_iff] at h ⊢
      exact fun i hi => nDec_ist (child i) (h i hi)
  | .ambiguity (.opt a) child, h => by
      change ((Ix.opt a).elems.map fun i => nDec (child i)).sum = 0 at h
      change ((Ix.opt a).elems.map fun i => nDec (istT (child i))).sum = 0
      rw [sum_eq_zero_iff] at h ⊢
      exact fun i hi => nDec_ist (child i) (h i hi)
  | .chance ι p child, h => by
      change (ι.elems.map fun i => nDec (child i)).sum = 0 at h
      change (ι.elems.map fun i => nDec (istT (child i))).sum = 0
      rw [sum_eq_zero_iff] at h ⊢
      exact fun i hi => nDec_ist (child i) (h i hi)

theorem nExc_ist : ∀ t : GTree S O K, nExc t = 0 → nExc (istT t) = 0
  | .outcome _, _ => rfl
  | .decision y child, h => by
      change ((S.act y).elems.map fun a => nExc (child a)).sum = 0 at h
      change ((S.act y).elems.map fun a => nExc (istT (child a))).sum = 0
      rw [sum_eq_zero_iff] at h ⊢
      exact fun a ha => nExc_ist (child a) (h a ha)
  | .ambiguity (.fin 0) child, h => by
      change (1 - 1) + ((Ix.fin 0).elems.map fun i => nExc (child i)).sum = 0 at h
      change nExc (child 0) = 0
      rw [sum_fin0] at h
      omega
  | .ambiguity (.fin (n + 1)) child, h => absurd h (nExc_pos (two_fin n) child).ne'
  | .ambiguity (.sum a b) child, h => absurd h (nExc_pos (two_sum a b) child).ne'
  | .ambiguity (.opt a) child, h => absurd h (nExc_pos (two_opt a) child).ne'
  | .chance ι p child, h => by
      change (ι.elems.map fun i => nExc (child i)).sum = 0 at h
      change (ι.elems.map fun i => nExc (istT (child i))).sum = 0
      rw [sum_eq_zero_iff] at h ⊢
      exact fun i hi => nExc_ist (child i) (h i hi)

theorem nAmb_ist : ∀ t : GTree S O K, nExc t = 0 →
    nAmb (istT t) ≤ nAmb t ∧ (0 < nAmb t → nAmb (istT t) < nAmb t)
  | .outcome _, _ => ⟨le_rfl, fun h => absurd h (lt_irrefl 0)⟩
  | .decision y child, h => by
      change ((S.act y).elems.map fun a => nExc (child a)).sum = 0 at h
      rw [sum_eq_zero_iff] at h
      change ((S.act y).elems.map fun a => nAmb (istT (child a))).sum ≤
          ((S.act y).elems.map fun a => nAmb (child a)).sum ∧
        (0 < ((S.act y).elems.map fun a => nAmb (child a)).sum →
          ((S.act y).elems.map fun a => nAmb (istT (child a))).sum <
            ((S.act y).elems.map fun a => nAmb (child a)).sum)
      refine ⟨List.sum_le_sum fun a ha => (nAmb_ist (child a) (h a ha)).1, fun hpos => ?_⟩
      obtain ⟨a, ha, hpa⟩ : ∃ a ∈ (S.act y).elems, 0 < nAmb (child a) := by
        by_contra hc
        simp only [not_exists, not_and, not_lt, Nat.le_zero] at hc
        rw [(sum_eq_zero_iff _ _).2 hc] at hpos
        exact lt_irrefl 0 hpos
      exact List.sum_lt_sum _ _ (fun b hb => (nAmb_ist (child b) (h b hb)).1)
        ⟨a, ha, (nAmb_ist (child a) (h a ha)).2 hpa⟩
  | .ambiguity (.fin 0) child, _ => by
      change nAmb (child 0) ≤ 1 + ((Ix.fin 0).elems.map fun i => nAmb (child i)).sum ∧
        (0 < 1 + ((Ix.fin 0).elems.map fun i => nAmb (child i)).sum →
          nAmb (child 0) < 1 + ((Ix.fin 0).elems.map fun i => nAmb (child i)).sum)
      rw [sum_fin0]
      omega
  | .ambiguity (.fin (n + 1)) child, h => absurd h (nExc_pos (two_fin n) child).ne'
  | .ambiguity (.sum a b) child, h => absurd h (nExc_pos (two_sum a b) child).ne'
  | .ambiguity (.opt a) child, h => absurd h (nExc_pos (two_opt a) child).ne'
  | .chance ι p child, h => by
      change (ι.elems.map fun i => nExc (child i)).sum = 0 at h
      rw [sum_eq_zero_iff] at h
      change (ι.elems.map fun i => nAmb (istT (child i))).sum ≤ (ι.elems.map fun i => nAmb (child i)).sum ∧
        (0 < (ι.elems.map fun i => nAmb (child i)).sum →
          (ι.elems.map fun i => nAmb (istT (child i))).sum < (ι.elems.map fun i => nAmb (child i)).sum)
      refine ⟨List.sum_le_sum fun i hi => (nAmb_ist (child i) (h i hi)).1, fun hpos => ?_⟩
      obtain ⟨i, hi, hpi⟩ : ∃ i ∈ ι.elems, 0 < nAmb (child i) := by
        by_contra hc
        simp only [not_exists, not_and, not_lt, Nat.le_zero] at hc
        rw [(sum_eq_zero_iff _ _).2 hc] at hpos
        exact lt_irrefl 0 hpos
      exact List.sum_lt_sum _ _ (fun k hk => (nAmb_ist (child k) (h k hk)).1)
        ⟨i, hi, (nAmb_ist (child i) (h i hi)).2 hpi⟩

end ist

/-! ### The general lower bound -/

section bound

/-- the lower bound at the root of `.decision y child`: every world and every pair of distinct
actions give a lower bound on forward responsibility -/
def LB (R : RF K) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (y : S.Y)
    (child : S.Act y → GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) : Prop :=
  ∀ (w : Profile S) (r : Res (GTree.decision y child)) (a b : S.Act y), a ≠ b →
    wlike ε w (child a) (r a) - wlike ε w (child b) (r b) ≤ R.Rf S ag (.decision y child) ε G .here

theorem exists_card {α : Type} [Fintype α] {a b : α} (hab : a ≠ b) :
    ∃ m, Fintype.card α = m + 2 := by
  have := Fintype.one_lt_card_iff.2 ⟨a, b, hab⟩
  exact ⟨Fintype.card α - 2, by omega⟩

theorem pos_of_ne {α : Type*} {l : List α} {g : α → ℕ} (h : (l.map g).sum ≠ 0) :
    ∃ a ∈ l, 0 < g a := by
  by_contra hc
  simp only [not_exists, not_and, not_lt, Nat.le_zero] at hc
  exact h ((sum_eq_zero_iff _ _).2 hc)

variable (R : RF K)

/-- lotteries below the root: (CAM) and (CAL*) -/
theorem lb_base (hCAL : R.CALs) (hCAM : R.CAM) {I O : Type} [DecidableEq I] (S : Sig)
    (ag : OwnerMap S I) (y : S.Y) (child : S.Act y → GTree S O K) (ε : Event O) [DecidablePred ε]
    (G : Group I) (hwf : (GTree.decision y child).WF) (hy : ag y ∈ G)
    (hlot : ∀ c, (child c).isLottery = true) : LB R S ag y child ε G := by
  intro w r a b hab
  rw [wlike_lottery ε w _ (hlot a), wlike_lottery ε w _ (hlot b)]
  obtain ⟨m, hm⟩ := exists_card hab
  exact lb_lottery R hCAL hCAM m S ag y child ε G hm hwf hlot hy a b hab

/-- phase 3: ambiguity nodes with a single possibility are removed by (Reindex) and (IST) -/
theorem lb3 (hCAL : R.CALs) (hCAM : R.CAM) (hRe : R.Reindex) (hIST : R.IST) (n : ℕ) :
    ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (y : S.Y)
      (child : S.Act y → GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I),
      (GTree.decision y child).WF → ag y ∈ G → (∀ a, nDec (child a) = 0) →
      (∀ a, nExc (child a) = 0) → ((S.act y).elems.map fun a => nAmb (child a)).sum ≤ n →
      LB R S ag y child ε G := by
  induction n with
  | zero =>
    intro I O _ S ag y child ε _ G hwf hy hd _ hn
    exact lb_base R hCAL hCAM S ag y child ε G hwf hy fun c =>
      isLottery_of _ (hd c) ((sum_eq_zero_iff _ _).1 (Nat.le_zero.1 hn) c (Ix.mem_elems _ c))
  | succ n ih =>
    intro I O _ S ag y child ε _ G hwf hy hd he hn
    by_cases h0 : ((S.act y).elems.map fun a => nAmb (child a)).sum = 0
    · exact lb_base R hCAL hCAM S ag y child ε G hwf hy fun c =>
        isLottery_of _ (hd c) ((sum_eq_zero_iff _ _).1 h0 c (Ix.mem_elems _ c))
    intro w r a b hab
    have hwf1 := wf_norm _ hwf
    have hwf2 := wf_ist _ hwf
    have e1 := (hRe S ag hwf hwf1 (normD (.decision y child)) ε G trivial .here).2 rfl
    have e2 := (hIST S ag hwf1 hwf2 (istD (.decision y child)) ε G
      (fun l hl z hz => by rw [istD_label _ l hl] at hz; cases hz) .here).2 rfl
    have hlt : ((S.act y).elems.map fun a => nAmb (istT (child a))).sum <
        ((S.act y).elems.map fun a => nAmb (child a)).sum := by
      obtain ⟨c, hc, hpc⟩ := pos_of_ne h0
      exact List.sum_lt_sum _ _ (fun d _ => (nAmb_ist (child d) (he d)).1)
        ⟨c, hc, (nAmb_ist (child c) (he c)).2 hpc⟩
    have key := ih S ag y (fun a => istT (child a)) ε G hwf2 hy (fun a => nDec_ist _ (hd a))
      (fun a => nExc_ist _ (he a)) (by omega) w (fun a => istR (child a) (r a)) a b hab
    rw [wlike_ist, wlike_ist] at key
    calc _ ≤ _ := key
      _ = _ := e2
      _ = _ := e1

/-- phase 2: (Reindex) and (AMF) remove possibilities not chosen by the world -/
theorem lb2 (hCAL : R.CALs) (hCAM : R.CAM) (hRe : R.Reindex) (hIST : R.IST) (hAMF : R.AMF)
    (n : ℕ) :
    ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (y : S.Y)
      (child : S.Act y → GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I),
      (GTree.decision y child).WF → ag y ∈ G → (∀ a, nDec (child a) = 0) →
      ((S.act y).elems.map fun a => nExc (child a)).sum ≤ n → LB R S ag y child ε G := by
  induction n with
  | zero =>
    intro I O _ S ag y child ε _ G hwf hy hd hn
    exact lb3 R hCAL hCAM hRe hIST _ S ag y child ε G hwf hy hd
      (fun c => (sum_eq_zero_iff _ _).1 (Nat.le_zero.1 hn) c (Ix.mem_elems _ c)) le_rfl
  | succ n ih =>
    intro I O _ S ag y child ε _ G hwf hy hd hn
    by_cases h0 : ((S.act y).elems.map fun a => nExc (child a)).sum = 0
    · exact lb3 R hCAL hCAM hRe hIST _ S ag y child ε G hwf hy hd
        (fun c => (sum_eq_zero_iff _ _).1 h0 c (Ix.mem_elems _ c)) le_rfl
    intro w r a b hab
    have hwf1 := wf_rei _ r hwf
    have hwf2 := wf_amf _ r hwf
    have e1 := (hRe S ag hwf hwf1 (reiD (.decision y child) r) ε G trivial .here).2 rfl
    have e2 := hAMF S ag hwf1 hwf2 (amfD (.decision y child) r) ε G .here rfl
    have hlt : ((S.act y).elems.map fun a => nExc (amfT (child a) (r a))).sum <
        ((S.act y).elems.map fun a => nExc (child a)).sum := by
      obtain ⟨c, hc, hpc⟩ := pos_of_ne h0
      exact List.sum_lt_sum _ _ (fun d _ => (nExc_amf (child d) (r d)).1)
        ⟨c, hc, (nExc_amf (child c) (r c)).2 hpc⟩
    have key := ih S ag y (fun a => amfT (child a) (r a)) ε G hwf2 hy
      (fun a => nDec_amf _ _ (hd a)) (by omega) w (fun a => amfR (child a) (r a)) a b hab
    rw [wlike_amf, wlike_amf] at key
    calc _ ≤ _ := key
      _ ≤ _ := e2
      _ = _ := e1

/-- the round of (IOAci) below the root -/
def ioaRootD (y : S.Y) (child : S.Act y → GTree S O K) :
    Ctx (SigHom.id S) Responsibility.IOA (.decision y child) (.decision y fun a => ioaT (child a)) :=
  Ctx.decision y fun a => ioaD (child a)

/-- the condition of (IOAci) for a round below the root -/
theorem ioa_cond {I : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (G : Group I) {y : S.Y}
    {child : S.Act y → GTree S O K} (hwf : (GTree.decision y child).WF)
    (hci : ∀ z, (GTree.decision y child).countLabel z ≤ 1) (hag : ∀ z, ag z ∈ G ↔ z = y) :
    ∀ l ∈ (ioaRootD y child).locals,
      ag l.2.2.label ∉ G ∧ (GTree.decision y child).countLabel l.2.2.label = 1 ∧
        (GTree.decision y fun a => ioaT (child a)).countLabel l.2.2.label = 0 := by
  intro l hl
  simp only [ioaRootD, Ctx.locals, List.mem_flatMap] at hl
  obtain ⟨a, -, hl⟩ := hl
  obtain ⟨hocc, hnot⟩ := ioaD_locals (child a) l hl
  have hU : UniqM (· = l.2.2.label) (GTree.decision y child) :=
    UniqM.of_countLabel fun z hz => by subst hz; exact hci _
  have hne : l.2.2.label ≠ y := fun h => by
    have := hwf.countLabel_child a
    rw [← h] at this
    exact (occ_iff_countLabel_ne_zero _ _).1 hocc this
  refine ⟨fun hG => hne ((hag _).1 hG), ?_, ?_⟩
  · have h1 := hci l.2.2.label
    have h2 := (occ_iff_countLabel_ne_zero _ _).1
      (Occ.of_step (t := GTree.decision y child) (.dec a) hocc)
    omega
  · by_contra hne0
    obtain ⟨q, hq⟩ := (occ_iff_countLabel_ne_zero _ _).2 hne0
    cases q with
    | here => exact hne (by simpa [GTree.label?] using hq.symm)
    | cons s q =>
      cases s with
      | dec b =>
        by_cases hab : b = a
        · subst hab
          exact hnot (hU.step (.dec b)) ⟨q, hq⟩
        · obtain ⟨q', hq'⟩ := occ_ioa ⟨q, hq⟩
          obtain ⟨q₁, hq₁⟩ := hocc
          have := hU _ rfl (.cons (.dec a) q₁) (.cons (.dec b) q') hq₁ hq'
          exact hab (Step.dec.inj (Path.cons.inj this).1).symm

/-- phase 1: the decision nodes below the root, all of outsiders, become ambiguity nodes
by (IOAci) -/
theorem lb1 (hCAL : R.CALs) (hCAM : R.CAM) (hRe : R.Reindex) (hIST : R.IST) (hAMF : R.AMF)
    (hIOAci : R.IOAci) (n : ℕ) :
    ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (y : S.Y)
      (child : S.Act y → GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I),
      (GTree.decision y child).WF → (∀ z, (GTree.decision y child).countLabel z ≤ 1) →
      (∀ z, ag z ∈ G ↔ z = y) → ((S.act y).elems.map fun a => nDec (child a)).sum ≤ n →
      LB R S ag y child ε G := by
  induction n with
  | zero =>
    intro I O _ S ag y child ε _ G hwf _ hag hn
    exact lb2 R hCAL hCAM hRe hIST hAMF _ S ag y child ε G hwf ((hag y).2 rfl)
      (fun c => (sum_eq_zero_iff _ _).1 (Nat.le_zero.1 hn) c (Ix.mem_elems _ c)) le_rfl
  | succ n ih =>
    intro I O _ S ag y child ε _ G hwf hci hag hn
    by_cases h0 : ((S.act y).elems.map fun a => nDec (child a)).sum = 0
    · exact lb2 R hCAL hCAM hRe hIST hAMF _ S ag y child ε G hwf ((hag y).2 rfl)
        (fun c => (sum_eq_zero_iff _ _).1 h0 c (Ix.mem_elems _ c)) le_rfl
    intro w r a b hab
    have hwf' : (GTree.decision y fun a => ioaT (child a)).WF := by
      simp only [GTree.WF, GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun c _ => ?_, fun c _ => wf_ioa _ (hwf.decision c)⟩
      have := countLabel_ioa y (child c)
      have := hwf.countLabel_child c
      omega
    have hci' : ∀ z, (GTree.decision y fun a => ioaT (child a)).countLabel z ≤ 1 := fun z => by
      have := hci z
      rw [countLabel_decision] at this ⊢
      have : ((S.act y).elems.map fun a => (ioaT (child a)).countLabel z).sum ≤
          ((S.act y).elems.map fun a => (child a).countLabel z).sum :=
        List.sum_le_sum fun c _ => countLabel_ioa z (child c)
      omega
    have e1 := (hIOAci S ag hwf hwf' (ioaRootD y child) ε G (ioa_cond ag G hwf hci hag) .here).2 rfl
    have hlt : ((S.act y).elems.map fun a => nDec (ioaT (child a))).sum <
        ((S.act y).elems.map fun a => nDec (child a)).sum := by
      obtain ⟨c, hc, hpc⟩ := pos_of_ne h0
      exact List.sum_lt_sum _ _ (fun d _ => nDec_ioa_le (child d))
        ⟨c, hc, nDec_ioa (child c) hpc⟩
    have key := ih S ag y (fun a => ioaT (child a)) ε G hwf' hci' hag (by omega) w
      (fun a => ioaR w (child a) (r a)) a b hab
    rw [wlike_ioa, wlike_ioa] at key
    calc _ ≤ _ := key
      _ = _ := e1

/-- phase 0: the group's later nodes are handed to an outsider by (OwnOnly) and (GSM) -/
theorem lb0 (hCAL : R.CALs) (hCAM : R.CAM) (hRe : R.Reindex) (hIST : R.IST) (hAMF : R.AMF)
    (hIOAci : R.IOAci) (hOwn : R.OwnOnly) (hG : R.GSM) {I O : Type} [DecidableEq I] (S : Sig)
    (ag : OwnerMap S I) (y : S.Y) (child : S.Act y → GTree S O K) (ε : Event O) [DecidablePred ε]
    (G : Group I) (hwf : (GTree.decision y child).WF)
    (hci : ∀ z, (GTree.decision y child).countLabel z ≤ 1) (hy : ag y ∈ G) :
    LB R S ag y child ε G := by
  classical
  intro w r a b hab
  let ag₂ : S.Y → Option I := fun z => if z = y then none else some (ag z)
  let G₂ : Finset (Option I) := insert none (G.image some)
  have hmem : ∀ z, ag z ∈ G ↔ ag₂ z ∈ G₂ := fun z => by
    by_cases hz : z = y
    · subst hz; simp [ag₂, G₂, hy]
    · simp [ag₂, G₂, hz]
  have hag₂ : ∀ z, ag₂ z ∈ ({none} : Finset (Option I)) ↔ z = y := fun z => by
    by_cases hz : z = y <;> simp [ag₂, hz]
  have e1 := (hOwn S ag ag₂ (.decision y child) ε G G₂ hmem .here).2
  have e2 := (hG S ag₂ (.decision y child) hwf ε {none} G₂ (by simp [G₂]) .here).2
  have key := lb1 R hCAL hCAM hRe hIST hAMF hIOAci _ S ag₂ y child ε {none} hwf hci hag₂ le_rfl
    w r a b hab
  rw [e1]
  exact key.trans e2

/-- **The lower bound at the root.**  At the root of a complete-information tree whose root is
a decision node of the group with at least two actions, forward responsibility is at least
`F`, for every responsibility function with (CAL*), (CAM), (AMF), (IOAci), (IST), (Reindex),
(GSM) and (OwnOnly) -/
theorem Fval_le_Rf_root (hCAL : R.CALs) (hCAM : R.CAM) (hAMF : R.AMF) (hIOAci : R.IOAci)
    (hIST : R.IST) (hRe : R.Reindex) (hG : R.GSM) (hOwn : R.OwnOnly) {I O : Type} [DecidableEq I]
    (S : Sig) (ag : OwnerMap S I) (y : S.Y) (child : S.Act y → GTree S O K) (ε : Event O)
    [DecidablePred ε] (G : Group I) (hwf : (GTree.decision y child).WF)
    (hci : ∀ z, (GTree.decision y child).countLabel z ≤ 1) (hy : ag y ∈ G) {a₀ b₀ : S.Act y}
    (h₀ : a₀ ≠ b₀) : Fval ε (.decision y child) ≤ R.Rf S ag (.decision y child) ε G .here := by
  have key := lb0 R hCAL hCAM hRe hIST hAMF hIOAci hOwn hG S ag y child ε G hwf hci hy
  have h0 : 0 ≤ R.Rf S ag (.decision y child) ε G .here := by
    have h1 := key S.defaultProfile (Res.default _) a₀ b₀ h₀
    have h2 := key S.defaultProfile (Res.default _) b₀ a₀ h₀.symm
    linarith
  unfold Fval
  refine lmax_le _ (Ix.elems_ne_nil _) fun a _ => lmax_le _ (Ix.elems_ne_nil _) fun b _ =>
    pmax_le fun w => rmax_le fun r => ?_
  by_cases hab : a = b
  · subst hab; rw [sub_self]; exact h0
  · exact key w r a b hab

/-- **The lower bound.**  At every complete-information decision node `v` of the group with at
least two actions, in a tree whose subtree at `v` has complete information, forward
responsibility is at least `F(v)`, for every responsibility function with (Loc), (CAL*),
(CAM), (AMF), (IOAci), (IST), (Reindex), (GSM) and (OwnOnly) -/
theorem Fval_le_Rf (hLoc : R.Loc) (hCAL : R.CALs) (hCAM : R.CAM) (hAMF : R.AMF)
    (hIOAci : R.IOAci) (hIST : R.IST) (hRe : R.Reindex) (hG : R.GSM) (hOwn : R.OwnOnly)
    {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (hT : T.WF)
    (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) {y : S.Y}
    {child : S.Act y → GTree S O K} (hp : p.subtree = .decision y child) (hc : T.countLabel y = 1)
    (hci : ∀ z, p.subtree.countLabel z ≤ 1) (hy : ag y ∈ G) {a₀ b₀ : S.Act y} (h₀ : a₀ ≠ b₀) :
    Fval ε p.subtree ≤ R.Rf S ag T ε G p := by
  have hwf : (GTree.decision y child).WF := hp ▸ hT.subtree p
  have hci' : ∀ z, (GTree.decision y child).countLabel z ≤ 1 := fun z => hp ▸ hci z
  rw [hLoc S ag T hT ε G p y (by rw [hp]; rfl) hy hc, R.Rf_cast ag ε G hp .here, Path.cast_here, hp]
  exact Fval_le_Rf_root R hCAL hCAM hAMF hIOAci hIST hRe hG hOwn S ag y child ε G hwf hci' hy h₀

end bound

/-! ### `F` satisfies (CAM) -/

section camF

theorem wlike_eq_like {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    (ε : Event O) [DecidablePred ε] (w : Profile S) :
    ∀ (t : GTree S O K) (r : Res t), wlike ε w t r = like ag G ε w w t r
  | .outcome _, _ => rfl
  | .decision y child, r => by
      show wlike ε w (child (w y)) (r (w y)) =
        like ag G ε w w (child (if ag y ∈ G then w y else w y)) (r (if ag y ∈ G then w y else w y))
      rw [ite_self]
      exact wlike_eq_like ag G ε w (child (w y)) (r (w y))
  | .ambiguity _ child, (i, r) => wlike_eq_like ag G ε w (child i) (r i)
  | .chance ι p child, r => by
      simp only [wlike, like]
      congr 1
      exact List.map_congr_left fun i _ => by rw [wlike_eq_like ag G ε w (child i) (r i)]

/-- worlds along the inclusion of labels -/
theorem wlike_relabel {ι : Ix} (ε : Event O) [DecidablePred ε] (w' : Profile (S.addLabel ι))
    (t : GTree S O K) (r' : Res (t.relabel (S.addLabelHom ι))) :
    wlike ε w' (t.relabel (S.addLabelHom ι)) r' = wlike ε (Profile.pullA w') t r'.relabelBackA := by
  rw [wlike_eq_like (fun _ => ()) ∅ ε w', wlike_eq_like (fun _ => ()) ∅ ε (Profile.pullA w'),
    like_relabelBackA (fun _ : S.Y => ()) (fun _ => ()) ∅ ε (fun _ => rfl) w' w' t r']

/-- removing an action does not increase `F` -/
theorem Fval_CAM_le (ε : Event O) [DecidablePred ε] {ι : Ix} {y : S.Y}
    (e : S.Act y ≃ (Ix.opt ι).T) (child : S.Act y → GTree S O K) :
    Fval ε (GTree.decision (S := S.addLabel ι) none
        fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)) ≤
      Fval ε (.decision y child) := by
  unfold Fval
  refine lmax_le _ (Ix.elems_ne_nil _) fun i _ => lmax_le _ (Ix.elems_ne_nil _) fun j _ =>
    pmax_le fun w' => rmax_le fun r' => ?_
  rw [wlike_relabel, wlike_relabel]
  refine le_trans ?_ (le_lmax _ (Ix.mem_elems _ (e.symm (some i))))
  refine le_trans ?_ (le_lmax _ (Ix.mem_elems _ (e.symm (some j))))
  refine le_trans ?_ (le_pmax _ (Profile.pullA w'))
  refine le_trans (le_of_eq ?_) (le_rmax _ (CAM.res e child r'))
  rw [CAM.res_spec, CAM.res_spec]

theorem RFF_CAM : RFF.CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hloc hy hc1
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  show Ff (CAM.ag' ag y) G ε T' q ≤ Ff ag G ε T (h.back CAM.bk q)
  have hql : q.subtree.label? = some none := by rw [hq]; rfl
  have hbl : (h.back CAM.bk q).subtree.label? = some y := by rw [hb]; rfl
  unfold Ff
  rw [ite_eq_left (by rw [hq]; simp [GTree.isGdec, hy]),
    cmax_singleton _ _ ownerInfo (CAM.cls_new ag G h q hloc hql),
    ite_eq_left (by rw [hb]; simp [GTree.isGdec, hy]),
    cmax_singleton _ _ ownerInfo (cls_single ag G hbl hc1), hq, hb]
  exact Fval_CAM_le ε e child

end camF

/-! ### `F` under the invariance axioms over the identity signature

The class simulations of `Results/Sim.lean` are stated for an arbitrary group; for the group
`{true}` of the assignment `agOf z`, in which only the label `z` belongs to the group, the
likelihood of a scenario at a decision node with label `z`, as a function of the group's
profile, records the world probability below each action of the node in the same world.  So
the simulations transport the terms of `Fval` between corresponding positions. -/

section inv

/-- only the label `z` belongs to the group `{true}` -/
def agOf (z : S.Y) : S.Y → Bool := fun y => decide (y = z)

theorem like_agOf (ε : Event O) [DecidablePred ε] (z : S.Y) (σ τ : Profile S) :
    ∀ (t : GTree S O K), ¬ Occ z t → ∀ r : Res t, like (agOf z) {true} ε σ τ t r = wlike ε τ t r
  | .outcome _, _, _ => rfl
  | .decision y child, h, r => by
      have hy : y ≠ z := fun e => h (e ▸ Occ.decision_self)
      have hn : agOf z y ∉ ({true} : Finset Bool) := by simp [agOf, hy]
      show like (agOf z) {true} ε σ τ (child (if agOf z y ∈ ({true} : Finset Bool) then σ y else τ y))
          (r (if agOf z y ∈ ({true} : Finset Bool) then σ y else τ y)) = wlike ε τ (child (τ y)) (r (τ y))
      rw [ite_eq_right hn]
      exact like_agOf ε z σ τ (child (τ y))
        (fun ho => h (Occ.of_step (t := GTree.decision y child) (.dec (τ y)) ho)) _
  | .ambiguity _ child, h, (i, r) =>
      like_agOf ε z σ τ (child i) (fun ho => h (Occ.of_step (.amb i) ho)) (r i)
  | .chance ι p child, h, r => by
      simp only [like, wlike]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [like_agOf ε z σ τ (child i) (fun ho => h (Occ.of_step (.chn i) ho)) (r i)]

/-- equal likelihoods for the group of the root label give equal world probabilities below
every action -/
theorem wlike_child_eq (ε : Event O) [DecidablePred ε] {z : S.Y} {c c' : S.Act z → GTree S O K}
    {τ τ' : Profile S} {r : Res (GTree.decision z c)} {r' : Res (GTree.decision z c')}
    (hc : ∀ a, ¬ Occ z (c a)) (hc' : ∀ a, ¬ Occ z (c' a))
    (hl : ∀ σ, like (agOf z) {true} ε σ τ (.decision z c) r =
      like (agOf z) {true} ε σ τ' (.decision z c') r') (a : S.Act z) :
    wlike ε τ' (c' a) (r' a) = wlike ε τ (c a) (r a) := by
  have h1 := hl (Function.update S.defaultProfile z a)
  have hz : agOf z z ∈ ({true} : Finset Bool) := by simp [agOf]
  have e : ∀ (τ₀ : Profile S) (c₀ : S.Act z → GTree S O K) (r₀ : Res (GTree.decision z c₀)),
      (∀ a, ¬ Occ z (c₀ a)) →
      like (agOf z) {true} ε (Function.update S.defaultProfile z a) τ₀ (.decision z c₀) r₀ =
        wlike ε τ₀ (c₀ a) (r₀ a) := by
    intro τ₀ c₀ r₀ h₀
    show like (agOf z) {true} ε _ τ₀ (c₀ (if agOf z z ∈ ({true} : Finset Bool) then
        Function.update S.defaultProfile z a z else τ₀ z)) (r₀ _) = _
    rw [ite_eq_left hz, Function.update_self]
    exact like_agOf ε z _ τ₀ (c₀ a) (h₀ a) (r₀ a)
  rw [e τ c r hc, e τ' c' r' hc'] at h1
  exact h1.symm

theorem not_occ_child {z : S.Y} {c : S.Act z → GTree S O K} (h : (GTree.decision z c).WF) (a : S.Act z) :
    ¬ Occ z (c a) := fun ho => (occ_iff_countLabel_ne_zero _ _).1 ho (h.countLabel_child a)

/-- every term of `Fval` is bounded by it -/
theorem term_le_Fval (ε : Event O) [DecidablePred ε] {z : S.Y} (c : S.Act z → GTree S O K)
    (τ : Profile S) (r : Res (GTree.decision z c)) (a b : S.Act z) :
    wlike ε τ (c a) (r a) - wlike ε τ (c b) (r b) ≤ Fval ε (.decision z c) := by
  unfold Fval
  refine le_trans ?_ (le_lmax _ (Ix.mem_elems _ a))
  refine le_trans ?_ (le_lmax _ (Ix.mem_elems _ b))
  refine le_trans ?_ (le_pmax _ τ)
  exact le_rmax (fun r : Res (GTree.decision z c) => wlike ε τ (c a) (r a) - wlike ε τ (c b) (r b)) r

/-- `Fval` at a decision node with label `z` is bounded by a bound on `Fval` at the nodes that
simulate its scenarios -/
theorem Fval_le_of_sim (ε : Event O) [DecidablePred ε] {z : S.Y} {X : K} :
    ∀ {t' : GTree S O K}, t'.label? = some z → t'.WF →
      (∀ (τ' : Profile S) (r' : Res t'), ∃ (t : GTree S O K) (τ : Profile S) (r : Res t),
        t.label? = some z ∧ t.WF ∧ Fval ε t ≤ X ∧
          ∀ σ, like (agOf z) {true} ε σ τ t r = like (agOf z) {true} ε σ τ' t' r') →
      Fval ε t' ≤ X
  | .decision z' c', ht', hwf', h => by
      obtain rfl : z' = z := by simpa [GTree.label?] using ht'
      unfold Fval
      refine lmax_le _ (Ix.elems_ne_nil _) fun a _ => lmax_le _ (Ix.elems_ne_nil _) fun b _ =>
        pmax_le fun τ' => rmax_le fun r' => ?_
      obtain ⟨t, τ, r, ht, hwf, hX, hl⟩ := h τ' r'
      cases t with
      | decision z₀ c =>
        obtain rfl : z₀ = z' := by simpa [GTree.label?] using ht
        rw [wlike_child_eq ε (not_occ_child hwf) (not_occ_child hwf') hl a,
          wlike_child_eq ε (not_occ_child hwf) (not_occ_child hwf') hl b]
        exact (term_le_Fval ε c τ r a b).trans hX
      | outcome _ => simp [GTree.label?] at ht
      | ambiguity _ _ => simp [GTree.label?] at ht
      | chance _ _ _ => simp [GTree.label?] at ht
  | .outcome _, ht', _, _ => by simp [GTree.label?] at ht'
  | .ambiguity _ _, ht', _, _ => by simp [GTree.label?] at ht'
  | .chance _ _ _, ht', _, _ => by simp [GTree.label?] at ht'

/-- the class maxima of `Fval` along a scenario-wise class simulation -/
theorem cmaxF_le {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
    [DecidablePred ε] {M : S.Y → Prop} {T T' : GTree S O K} (hT : T.WF) (hT' : T'.WF) {p : Path T}
    {p' : Path T'} {z : S.Y} (hp : p.subtree.label? = some z) (hp' : p'.subtree.label? = some z)
    (h : ClsSim (agOf z) {true} ε ownerInfo M T p T' p') :
    cmax ownerInfo ag G T' p' (fun q => Fval ε q.subtree) ≤
      cmax ownerInfo ag G T p (fun q => Fval ε q.subtree) := by
  refine cmax_le ownerInfo ag G fun q'' hq'' => ?_
  have hq''z := (ownerInfo_mem_cls ag G hp' q'').1 hq''
  refine Fval_le_of_sim ε hq''z (hT'.subtree q'') fun τ' r' => ?_
  obtain ⟨q, hq, τ, r, -, hl⟩ := h q'' ((ownerInfo_mem_cls (agOf z) {true} hp' q'').2 hq''z) τ' r'
  have hqz := (ownerInfo_mem_cls (agOf z) {true} hp q).1 hq
  exact ⟨q.subtree, τ, r, hqz, hT.subtree q,
    le_cmax ownerInfo ag G p _ ((ownerInfo_mem_cls ag G hp q).2 hqz), hl⟩

theorem isGdec_eq_of_label {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) {t : GTree S O K}
    {z : S.Y} (h : t.label? = some z) : t.isGdec ag G = decide (ag z ∈ G) := by
  cases t <;> simp_all [GTree.label?, GTree.isGdec]

/-- `F` at corresponding decision positions, from class simulations in both directions -/
theorem Ff_eq_of_sim {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
    [DecidablePred ε] {M M' : S.Y → Prop} {T T' : GTree S O K} (hT : T.WF) (hT' : T'.WF)
    {f : Path T' → Path T} (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z)
    (hlab : (f q').subtree.label? = some z)
    (h1 : ClsSim (agOf z) {true} ε ownerInfo M T (f q') T' q')
    (h2 : ClsSim (agOf z) {true} ε ownerInfo M' T' q' T (f q')) :
    Ff ag G ε T' q' = Ff ag G ε T (f q') := by
  unfold Ff
  rw [isGdec_eq_of_label ag G hq', isGdec_eq_of_label ag G hlab]
  split_ifs
  · exact le_antisymm (cmaxF_le ag G ε hT hT' hlab hq' h1) (cmaxF_le ag G ε hT' hT hq' hlab h2)
  · rfl

/-- … and in one direction -/
theorem Ff_le_of_sim {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O)
    [DecidablePred ε] {M : S.Y → Prop} {T T' : GTree S O K} (hT : T.WF) (hT' : T'.WF)
    {f : Path T' → Path T} (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z)
    (hlab : (f q').subtree.label? = some z)
    (h1 : ClsSim (agOf z) {true} ε ownerInfo M T (f q') T' q') :
    Ff ag G ε T' q' ≤ Ff ag G ε T (f q') := by
  unfold Ff
  rw [isGdec_eq_of_label ag G hq', isGdec_eq_of_label ag G hlab]
  split_ifs
  · exact cmaxF_le ag G ε hT hT' hlab hq' h1
  · exact le_rfl

theorem RFF_IST : RFF.IST := by
  intro I O _ S ag T T' hT hT' h ε _ G hcond q' 
  refine ⟨fun _ => rfl, fun hd => ?_⟩
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  have hs := IST.simSpecIM (K := ℚ) (ag := agOf z) (G := {true}) (ε := ε) hT h hcond
  exact Ff_eq_of_sim ag G ε hT hT' q' hz (hs.lab q' z hz) (hs.cls q' z hz).1 (hs.cls q' z hz).2

theorem RFF_Reindex : RFF.Reindex := by
  intro I O _ S ag T T' hT hT' h ε _ G _ q'
  refine ⟨fun _ => rfl, fun hd => ?_⟩
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  have hs := Ctx.simSpecIM (K := ℚ) (ag := agOf z) (G := {true}) (ε := ε) Reindex.bk h hT (UniqM.false T)
    (UniqM.false T') (fun _ _ => trivial) (fun _ h => h)
    (Reindex.localSpec (K := ℚ) (agOf z) {true} ε (Occ · T')).toLocalSpecIM
  exact Ff_eq_of_sim ag G ε hT hT' q' hz (hs.lab q' z hz) (hs.cls q' z hz).1 (hs.cls q' z hz).2

theorem RFF_IOAci : RFF.IOAci := by
  intro I O _ S ag T T' hT hT' h ε _ G hcond q'
  refine ⟨fun _ => rfl, fun hd => ?_⟩
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  have hcond' : ∀ l ∈ h.locals, agOf z l.2.2.label ∉ ({true} : Finset Bool) ∧
      T.countLabel l.2.2.label = 1 ∧ T'.countLabel l.2.2.label = 0 := fun l hl => by
    refine ⟨fun hm => ?_, (hcond l hl).2⟩
    have hlz : l.2.2.label = z := by simpa [agOf] using hm
    have := (hcond l hl).2.2
    rw [hlz] at this
    exact (occ_iff_countLabel_ne_zero _ _).1 ⟨q', hz⟩ this
  have hs := IOA.simSpecIM (K := ℚ) (ag := agOf z) (G := {true}) (ε := ε) hT h hcond'
  exact Ff_eq_of_sim ag G ε hT hT' q' hz (hs.lab q' z hz) (hs.cls q' z hz).1 (hs.cls q' z hz).2

theorem RFF_AMF : RFF.AMF := by
  intro I O _ S ag T T' hT hT' h ε _ G q' hd
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  have hpos := Ctx.domM_at (agOf z) {true} ε AMF.bk (fun _ => False) h
    (fun l _ _ _ => AMF.root (agOf z) {true} ε l) (fun l _ _ _ q _ => AMF.pos (agOf z) {true} ε l q)
    hT (UniqM.false T)
  have hlab := Ctx.back_label AMF.bk h fun l _ => AMF.lab l
  have hcls : ClsSim (agOf z) {true} ε ownerInfo (fun _ => False) T (h.back AMF.bk q') T' q' :=
    ClsDom.toClsSim fun q'' hq'' => by
      have hq''z := (ownerInfo_mem_cls (agOf z) {true} hz q'').1 hq''
      refine ⟨h.back AMF.bk q'', (ownerInfo_mem_cls (agOf z) {true} (hlab q' z hz) _).2
        (hlab q'' z hq''z), hpos q'' ?_⟩
      exact GTree.isDecision_of_label hq''z
  exact Ff_le_of_sim ag G ε hT hT' q' hz (hlab q' z hz) hcls

end inv

/-! ### `F` is the least forward responsibility with these axioms -/

/-- **`F` is the least.**  `F` satisfies (Loc), (CAL*), (CAM), (AMF), (IOAci), (IST), (Reindex),
(GSM) and (OwnOnly); and every responsibility function with these axioms has at least `F`'s
forward responsibility at every complete-information decision node of the group with at least
two actions whose subtree has complete information -/
theorem F_least :
    (RFF.Loc ∧ RFF.CALs ∧ RFF.CAM ∧ RFF.AMF ∧ RFF.IOAci ∧ RFF.IST ∧ RFF.Reindex ∧ RFF.GSM ∧
      RFF.OwnOnly) ∧
    ∀ R : RF ℚ, R.Loc → R.CALs → R.CAM → R.AMF → R.IOAci → R.IST → R.Reindex → R.GSM → R.OwnOnly →
      ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ), T.WF →
      ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) (y : S.Y)
        (child : S.Act y → GTree S O ℚ), p.subtree = .decision y child → T.countLabel y = 1 →
        (∀ z, p.subtree.countLabel z ≤ 1) → ag y ∈ G → (∃ a b : S.Act y, a ≠ b) →
          RFF.Rf S ag T ε G p ≤ R.Rf S ag T ε G p := by
  refine ⟨⟨RFF_Loc, RFF_CALs, RFF_CAM, RFF_AMF, RFF_IOAci, RFF_IST, RFF_Reindex, RFF_GSM,
    RFF_OwnOnly⟩, ?_⟩
  intro R hLoc hCAL hCAM hAMF hIOAci hIST hRe hG hOwn I O _ S ag T hT ε _ G p y child hp hc hci hy
    ⟨a₀, b₀, h₀⟩
  show Ff ag G ε T p ≤ _
  rw [Ff_eq ag G ε (by rw [hp]; rfl) hy hc]
  exact Fval_le_Rf R hLoc hCAL hCAM hAMF hIOAci hIST hRe hG hOwn S ag T hT ε G p hp hc hci hy h₀

end ForwardF

end Responsibility
