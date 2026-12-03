import Responsibility.Results.INDclosure

/-!
# odrspuw.tm: (ASM) and (IATdec) fail

`odrspuw_tm` = odrspuw.tm (`Results/INDclosure.lean`) is the maximum of odrspuw.t over the (IND)
orbit of a configuration.  Its three open axioms were (ASM), (IATdec) and (IOAci).  This file
refutes the first two; (IOAci) stays open (prototype: no failure, `prototype/rf7hi_asm.py`).

**The mechanism.**  odrspuw.t is not constant on the (IND) class of a tree: on the
`odrspuw_not_IND` witness (`i` stops, or goes on and chooses `c` or `c'`; each leads to a fair
coin between a bad outcome and a node of `j`'s information set) the split "stop | go → (c | c')"
charges the pair `3/2` at "`c`, coin, `j` safe", the merged node `1`, and the other split
"`c` | go → (stop | c')" also `1` (the plan "go, `c'`" charges the hesitation only in the first
split).  So whatever makes the first split reachable in the orbit raises odrspuw.tm from `1` to
`3/2`, and whatever makes it unreachable lowers it back.

* (ASM) fails (`odrspuw_tm_not_ASM`): in the second split let the inner node belong to a third member
  `i'`.  Nothing can be merged, the value is odrspuw.t's, `1` (`odrspuw_tm_TR_before`).  Merging `i'`
  into `i` creates the redex, and through "merge, permute the actions, split the other way" the
  first split lies in the orbit: `3/2` (`odrspuw_tm_TR_after`).  The prototype finds such failures on
  random trees (`rf7hi_asm.py asm`: 9 of 733 merges on 600 critical trees).
* (IATdec) fails (`odrspuw_tm_not_IATdec`): in the second split, both nodes `i`'s, put a sure-thing
  ambiguity node (two copies of the coin) below `c`.  Before the pull the orbit contains the first
  split: `3/2`.  Pulling the ambiguity node before `i`'s outer node turns its copies into an
  information set and duplicates the inner node, so no label of the new tree occurs once, the
  orbit has no (IND) move, and the value is odrspuw.t's, `1`.

**Tools.**  `LowInv ag T`: every complete-information label has at most two actions, and of two
nested complete-information labels of one owner the inner one has one action.  Every (IND) move
of the orbit then merges a single-action inner node (`odrspuw_t_INDb1`), and the invariant is kept
(`LowInv.fwd`, `LowInv.bwd`, renamings, absent owners), so odrspuw.t is constant on the orbit
(`odrspuw_t_orbit_const_low`) and odrspuw.tm equals odrspuw.t there (`odrspuw_tm_val_eq_of_low`).  The
lower bounds exhibit explicit derivations (`NDeriv`) through the renaming `permHom` that permutes
the actions of one label (`isoPerm`).  `GTree.nest_asymm`: in a well-formed tree a label occurring
once is not nested below a label nested below it.

**What survives.**  Forward responsibility is odrsuw.t's, so the forward halves of (ASM),
(IATdec) and (IOAci) hold (`odrspuw_tm_ASM_Rf`, `odrspuw_tm_IATdec_Rf`, `odrspuw_tm_IOAci_Rf`); the failures are
in backward responsibility.  They are not an artefact of taking the *least* closure: every
function above odrspuw.t with (IND), `RF.AgOcc` and `RF.IsoInv` lies above odrspuw.tm
(`odrspuw_tm_least`), so with (ASM) it charges the unmerged witness, where nothing can be merged, at
least `3/2` where odrspuw.t gives `1` (`ASM_above_odrspuw_t`), and with (IATdec) it charges the
pulled tree at least `3/2` (`IATdec_above_odrspuw_t`).

**(IOAci) stays open** (prototype: no failure in 308 + 300 instances, the second battery on
outsiders' nodes inside (IND) redexes).  A proof needs two things not yet in Lean: the
commutation of an (IOAci) conversion with the (IND) moves at other nodes (both directions, with
the back maps), and the invariance of odrspuw.t under merges of two nested
complete-information nodes of an *outsider*, which would follow from its (IOAci), (INA) and
renaming invariance applied to the merged and the unmerged node.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-! ### Nested labels in well-formed trees -/

section nest
variable {S : Sig} {O : Type}

theorem wf_decision {y : S.Y} {child : S.Act y → GTree S O ℚ} (hw : (GTree.decision y child).WF) :
    ∀ a, (child a).countLabel y = 0 ∧ (child a).WF := by
  unfold GTree.WF at hw
  simp only [GTree.wfB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hw
  exact fun a => ⟨hw.1 a (Ix.mem_elems _ a), hw.2 a (Ix.mem_elems _ a)⟩

theorem wf_ambiguity {ι : Ix} {child : ι.T → GTree S O K} (hw : (GTree.ambiguity ι child).WF) :
    ∀ i, (child i).WF := by
  unfold GTree.WF at hw
  simp only [GTree.wfB, List.all_eq_true] at hw
  exact fun i => hw i (Ix.mem_elems _ i)

theorem wf_chance {ι : Ix} {p : ι.T → K} {child : ι.T → GTree S O K}
    (hw : (GTree.chance ι p child).WF) : ∀ i, (child i).WF := by
  unfold GTree.WF at hw
  simp only [GTree.wfB, Bool.and_eq_true, List.all_eq_true] at hw
  exact fun i => hw.2 i (Ix.mem_elems _ i)

theorem two_le_sum_map {α : Type} [DecidableEq α] (l : List α) (f : α → ℕ) {a b : α} (ha : a ∈ l)
    (hb : b ∈ l) (hab : a ≠ b) (hfa : 1 ≤ f a) (hfb : 1 ≤ f b) : 2 ≤ (l.map f).sum := by
  have h1 := List.perm_cons_erase ha
  have hb' : b ∈ l.erase a := (List.mem_erase_of_ne (Ne.symm hab)).2 hb
  have h2 := List.perm_cons_erase hb'
  rw [(h1.map f).sum_eq, List.map_cons, List.sum_cons, (h2.map f).sum_eq, List.map_cons,
    List.sum_cons]
  omega

theorem le_sum_map {α : Type} (l : List α) (f : α → ℕ) {a : α} (ha : a ∈ l) : f a ≤ (l.map f).sum :=
  List.le_sum_of_mem (List.mem_map.2 ⟨a, ha, rfl⟩)

theorem one_le_count_of_mem {t : GTree S O K} {z : S.Y} (h : z ∈ t.decLabels) : 1 ≤ t.countLabel z :=
  Nat.pos_of_ne_zero (GTree.countLabel_ne_zero_of_mem_decLabels h)

/-- in a well-formed tree a label occurring once is not nested below a label nested below it
(with `u = v`: a label occurring once is not nested below itself) -/
theorem GTree.nest_asymm : ∀ {t : GTree S O ℚ} {u v : S.Y}, t.WF → t.countLabel u = 1 →
    (u, v) ∈ t.nestPairs → (v, u) ∈ t.nestPairs → False
  | .outcome _, _, _, _, _, h1, _ => by simp [GTree.nestPairs] at h1
  | .decision y child, u, v, hw, hu, h1, h2 => by
      have hw' := wf_decision hw
      rw [cnt_decision] at hu
      obtain ⟨a, h1'⟩ := GTree.mem_nestPairs_decision.1 h1
      obtain ⟨b, h2'⟩ := GTree.mem_nestPairs_decision.1 h2
      rcases h1' with ⟨e1, hv⟩ | h1'
      · have hub : u ∈ (child b).decLabels := by
          rcases h2' with ⟨_, hub⟩ | h2'
          · exact hub
          · exact (GTree.mem_decLabels_of_nestPairs h2').2
        have := le_sum_map _ (fun a => (child a).countLabel u) (Ix.mem_elems _ b)
        have := one_le_count_of_mem hub
        have hc : (if y = u then 1 else 0) = 1 := by rw [e1]; simp
        rw [hc] at hu
        omega
      · rcases h2' with ⟨e2, hub⟩ | h2'
        · have hne := GTree.countLabel_ne_zero_of_mem_decLabels
            (GTree.mem_decLabels_of_nestPairs h1').2
          rw [e2] at hne
          exact hne (hw' a).1
        · have hua : u ∈ (child a).decLabels := (GTree.mem_decLabels_of_nestPairs h1').1
          have hub : u ∈ (child b).decLabels := (GTree.mem_decLabels_of_nestPairs h2').2
          by_cases hab : a = b
          · subst hab
            have hle := le_sum_map _ (fun a => (child a).countLabel u) (Ix.mem_elems _ a)
            have hge := one_le_count_of_mem hua
            refine GTree.nest_asymm (hw' a).2 ?_ h1' h2'
            split_ifs at hu <;> omega
          · have := two_le_sum_map _ (fun a => (child a).countLabel u) (Ix.mem_elems _ a)
              (Ix.mem_elems _ b) hab (one_le_count_of_mem hua) (one_le_count_of_mem hub)
            split_ifs at hu <;> omega
  | .ambiguity ι child, u, v, hw, hu, h1, h2 => by
      have hw' := wf_ambiguity hw
      rw [cnt_ambiguity] at hu
      obtain ⟨a, h1'⟩ := GTree.mem_nestPairs_ambiguity.1 h1
      obtain ⟨b, h2'⟩ := GTree.mem_nestPairs_ambiguity.1 h2
      have hua : u ∈ (child a).decLabels := (GTree.mem_decLabels_of_nestPairs h1').1
      have hub : u ∈ (child b).decLabels := (GTree.mem_decLabels_of_nestPairs h2').2
      by_cases hab : a = b
      · subst hab
        have hle := le_sum_map _ (fun a => (child a).countLabel u) (Ix.mem_elems _ a)
        have hge := one_le_count_of_mem hua
        exact GTree.nest_asymm (hw' a) (by omega) h1' h2'
      · have := two_le_sum_map _ (fun a => (child a).countLabel u) (Ix.mem_elems _ a)
          (Ix.mem_elems _ b) hab (one_le_count_of_mem hua) (one_le_count_of_mem hub)
        omega
  | .chance ι p child, u, v, hw, hu, h1, h2 => by
      have hw' := wf_chance hw
      rw [cnt_chance] at hu
      obtain ⟨a, h1'⟩ := GTree.mem_nestPairs_chance.1 h1
      obtain ⟨b, h2'⟩ := GTree.mem_nestPairs_chance.1 h2
      have hua : u ∈ (child a).decLabels := (GTree.mem_decLabels_of_nestPairs h1').1
      have hub : u ∈ (child b).decLabels := (GTree.mem_decLabels_of_nestPairs h2').2
      by_cases hab : a = b
      · subst hab
        have hle := le_sum_map _ (fun a => (child a).countLabel u) (Ix.mem_elems _ a)
        have hge := one_le_count_of_mem hua
        exact GTree.nest_asymm (hw' a) (by omega) h1' h2'
      · have := two_le_sum_map _ (fun a => (child a).countLabel u) (Ix.mem_elems _ a)
          (Ix.mem_elems _ b) hab (one_le_count_of_mem hua) (one_le_count_of_mem hub)
        omega

end nest

/-! ### The invariant: single-action inner nodes only -/

/-- every complete-information label has at most two actions, and of two nested
complete-information labels of one owner the inner one has a single action: then every (IND)
move of the orbit merges a single-action inner node -/
def LowInv {I : Type} {S : Sig} {O : Type} (ag : OwnerMap S I) (T : GTree S O ℚ) : Prop :=
  (∀ y, T.countLabel y = 1 → (S.act y).elems.length ≤ 2) ∧
    ∀ u v, T.countLabel u = 1 → T.countLabel v = 1 → (u, v) ∈ T.nestPairs → ag u = ag v →
      (S.act v).elems.length ≤ 1

namespace LowInv

variable {I : Type} {S : Sig} {O : Type} {y' : S.Y} {ι : Ix}
  {T : GTree (S.addLabel (.opt ι)) O ℚ}
  {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O ℚ}

theorem len_none :
    (((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).act none).elems.length =
      (S.act y').elems.length + ι.elems.length :=
  IND1.len_sum _ _

theorem len_outer : ((S.addLabel (.opt ι)).act none).elems.length = ι.elems.length + 1 :=
  IND1.len_opt _

/-- the inner node of a merge has a single action -/
theorem len1 {ag : Option S.Y → I} (hI : LowInv ag T)
    (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (hag : ag none = ag (some y')) (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
    (c3 : T'.countLabel none = 1) : (S.act y').elems.length = 1 := by
  have h1 := hI.2 none (some y') c1 c2 (pair_mem h c3) hag
  have h2 := Ix.one_le_length (S.act y')
  change (S.act y').elems.length ≤ 1 at h1
  omega

/-- the inner node of a split has a single action -/
theorem len1' {ag' : Option (Option S.Y) → I} (hI : LowInv ag' T') (c3 : T'.countLabel none = 1) :
    (S.act y').elems.length = 1 := by
  have h := hI.1 none c3
  rw [len_none] at h
  have := Ix.one_le_length (S.act y')
  have := Ix.one_le_length ι
  omega

/-- the invariant is kept by a merge -/
theorem fwd (ag : Option S.Y → I)
    (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (hag : ag none = ag (some y')) (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
    (c3 : T'.countLabel none = 1) (c4 : T'.countLabel (some none) = 0)
    (c5 : T'.countLabel (some (some y')) = 0) (hI : LowInv ag T) :
    LowInv (fun z : Option (Option S.Y) => z.elim (ag none) ag) T' := by
  have hl := hI.len1 h hag c1 c2 c3
  have key : ∀ z, T'.countLabel z = 1 → z = none ∨ ∃ x, z = some (some x) ∧ x ≠ y' ∧
      T.countLabel (some x) = 1 := by
    intro z hz
    rcases z with _ | _ | x
    · exact Or.inl rfl
    · rw [c4] at hz; exact absurd hz (by decide)
    · by_cases hx : x = y'
      · subst hx; rw [c5] at hz; exact absurd hz (by decide)
      · refine Or.inr ⟨x, rfl, hx, ?_⟩
        rw [← IND1.cnt_other (some x) (by simp) (by simpa using hx) h]
        exact hz
  have cnt : ∀ z, T'.countLabel z = 1 → T.countLabel (INDnest.gB z) = 1 := by
    intro z hz
    rcases key z hz with rfl | ⟨x, rfl, -, hx⟩
    · exact c1
    · exact hx
  have hg : ∀ z : Option (Option S.Y), z.elim (ag none) ag = ag (INDnest.gB z) := fun z => by
    cases z <;> rfl
  refine ⟨fun z hz => ?_, fun u v hu hv huv he => ?_⟩
  · rcases key z hz with rfl | ⟨x, rfl, -, hx⟩
    · rw [len_none, hl]
      have := hI.1 none c1
      rw [len_outer] at this
      omega
    · exact hI.1 (some x) hx
  · have hp := (IND.nest_fwd h).2 u v huv
    have he' : ag (INDnest.gB u) = ag (INDnest.gB v) := by rw [← hg u, ← hg v]; exact he
    have hv' := hI.2 _ _ (cnt u hu) (cnt v hv) hp he'
    rcases key v hv with rfl | ⟨x, rfl, -, -⟩
    · exfalso
      change ((S.addLabel (.opt ι)).act none).elems.length ≤ 1 at hv'
      rw [len_outer] at hv'
      have := Ix.one_le_length ι
      omega
    · exact hv'

/-- the invariant is reflected by a merge (kept by a split) -/
theorem bwd (ag : Option S.Y → I) (hT : T.WF)
    (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (hag : ag none = ag (some y')) (c1 : T.countLabel none = 1) (c2 : T.countLabel (some y') = 1)
    (c3 : T'.countLabel none = 1) (c4 : T'.countLabel (some none) = 0)
    (c5 : T'.countLabel (some (some y')) = 0)
    (hI : LowInv (fun z : Option (Option S.Y) => z.elim (ag none) ag) T') : LowInv ag T := by
  have hl := hI.len1' c3
  have hsum := hI.1 none c3
  rw [len_none, hl] at hsum
  have H4 : some none ∉ T'.decLabels := fun hz => GTree.countLabel_ne_zero_of_mem_decLabels hz c4
  have H5 : some (some y') ∉ T'.decLabels := fun hz =>
    GTree.countLabel_ne_zero_of_mem_decLabels hz c5
  have hh : ∀ x, (fun z : Option (Option S.Y) => z.elim (ag none) ag) (INDnest.hF y' x) = ag x := by
    intro x
    by_cases h1 : x = none
    · subst x; rw [INDnest.hF_none]; rfl
    · by_cases h2 : x = some y'
      · subst x; rw [INDnest.hF_inner]; exact hag
      · rw [INDnest.hF_of_ne h1 h2]; rfl
  have hcnt : ∀ x, T.countLabel x = 1 → T'.countLabel (INDnest.hF y' x) = 1 := by
    intro x hx
    by_cases h1 : x = none
    · subst x; rw [INDnest.hF_none]; exact c3
    · by_cases h2 : x = some y'
      · subst x; rw [INDnest.hF_inner]; exact c3
      · rw [INDnest.hF_of_ne h1 h2, IND1.cnt_other x h1 h2 h]; exact hx
  refine ⟨fun x hx => ?_, fun u v hu hv huv he => ?_⟩
  · rcases x with _ | v
    · rw [len_outer]; omega
    · by_cases hv : v = y'
      · subst hv; change (S.act v).elems.length ≤ 2; omega
      · have := hI.1 (some (some v)) (by rw [IND1.cnt_other (some v) (by simp) (by simpa using hv) h]; exact hx)
        exact this
  · rcases (IND.nest_bwd h H4 H5).2 u v huv with e | hp
    · -- the two labels are identified by the merge: the pair is (outer, inner), or impossible
      by_cases hu1 : u = none
      · subst hu1
        by_cases hv1 : v = none
        · subst hv1; exact (GTree.nest_asymm hT c1 huv huv).elim
        · by_cases hv2 : v = some y'
          · subst hv2; change (S.act y').elems.length ≤ 1; omega
          · rw [INDnest.hF_none, INDnest.hF_of_ne hv1 hv2] at e; simp at e
      · by_cases hu2 : u = some y'
        · subst hu2
          by_cases hv1 : v = none
          · subst hv1; exact (GTree.nest_asymm hT c1 (pair_mem h c3) huv).elim
          · by_cases hv2 : v = some y'
            · subst hv2; exact (GTree.nest_asymm hT c2 huv huv).elim
            · rw [INDnest.hF_inner, INDnest.hF_of_ne hv1 hv2] at e; simp at e
        · rw [INDnest.hF_of_ne hu1 hu2] at e
          by_cases hv1 : v = none
          · subst hv1; rw [INDnest.hF_none] at e; simp at e
          · by_cases hv2 : v = some y'
            · subst hv2; rw [INDnest.hF_inner] at e; simp at e
            · rw [INDnest.hF_of_ne hv1 hv2] at e
              have := Option.some_injective _ e
              subst this
              exact (GTree.nest_asymm hT hu huv huv).elim
    · have hv' := hI.2 _ _ (hcnt u hu) (hcnt v hv) hp (by rw [hh u, hh v]; exact he)
      by_cases hv1 : v = none
      · subst hv1
        exfalso
        rw [INDnest.hF_none] at hv'
        change (((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).act none).elems.length ≤ 1 at hv'
        rw [len_none, hl] at hv'
        have := Ix.one_le_length ι
        omega
      · by_cases hv2 : v = some y'
        · subst hv2; change (S.act y').elems.length ≤ 1; omega
        · rw [INDnest.hF_of_ne hv1 hv2] at hv'; exact hv'

/-- the invariant depends on the owners of occurring labels only -/
theorem junk {I : Type} {S : Sig} {O : Type} {ag ag' : OwnerMap S I} {T : GTree S O ℚ}
    (hag : ∀ y, Occ y T → ag y = ag' y) (hI : LowInv ag T) : LowInv ag' T := by
  refine ⟨hI.1, fun u v hu hv huv he => hI.2 u v hu hv huv ?_⟩
  have h := GTree.mem_decLabels_of_nestPairs huv
  rw [hag u (RF.occ_iff_mem_decLabels.2 h.1), hag v (RF.occ_iff_mem_decLabels.2 h.2)]
  exact he

/-- the invariant is carried along a renaming -/
theorem tiso_fwd {I : Type} {S S' : Sig} {O O' : Type} {φ : SigHom S S'} {g : O → O'}
    {ag : OwnerMap S I} {ag' : OwnerMap S' I} (hag : ∀ y, ag' (φ.f y) = ag y) {t : GTree S O ℚ}
    {t' : GTree S' O' ℚ} (h : TIso φ g t t') (hf : Function.Injective φ.f) (hI : LowInv ag t) :
    LowInv ag' t' := by
  have key : ∀ z, t'.countLabel z = 1 → ∃ y, φ.f y = z ∧ t.countLabel y = 1 ∧
      (S'.act z).elems.length = (S.act y).elems.length := by
    intro z hz
    obtain ⟨y, rfl, -⟩ := h.occ_of (occ_of_count hz)
    exact ⟨y, rfl, (TIso.countLabel_eq hf y h).symm.trans hz, Ix.length_elems_equiv (φ.e y).symm⟩
  refine ⟨fun z hz => ?_, fun u' v' hu hv huv he => ?_⟩
  · obtain ⟨y, rfl, hy, hl⟩ := key z hz
    rw [hl]; exact hI.1 y hy
  · obtain ⟨u, v, huv', rfl, rfl⟩ := h.nest_of huv
    rw [Ix.length_elems_equiv (φ.e v).symm]
    refine hI.2 u v ?_ ?_ huv' ?_
    · rw [← TIso.countLabel_eq hf u h]; exact hu
    · rw [← TIso.countLabel_eq hf v h]; exact hv
    · rw [← hag u, ← hag v]; exact he

/-- the invariant is reflected by a renaming -/
theorem tiso_bwd {I : Type} {S S' : Sig} {O O' : Type} {φ : SigHom S S'} {g : O → O'}
    {ag : OwnerMap S I} {ag' : OwnerMap S' I} (hag : ∀ y, ag' (φ.f y) = ag y) {t : GTree S O ℚ}
    {t' : GTree S' O' ℚ} (h : TIso φ g t t') (hf : Function.Injective φ.f) (hI : LowInv ag' t') :
    LowInv ag t := by
  refine ⟨fun y hy => ?_, fun u v hu hv huv he => ?_⟩
  · rw [← Ix.length_elems_equiv (φ.e y).symm]
    exact hI.1 _ ((TIso.countLabel_eq hf y h).trans hy)
  · rw [← Ix.length_elems_equiv (φ.e v).symm]
    refine hI.2 _ _ ((TIso.countLabel_eq hf u h).trans hu) ((TIso.countLabel_eq hf v h).trans hv)
      (h.nest_map huv) ?_
    rw [hag u, hag v]; exact he

end LowInv

/-! ### odrspuw.t is constant on such orbits -/

/-- along the orbit of a well-formed configuration with `LowInv`, the invariant is kept and
odrspuw.t does not change (`odrspuw_t_orbit_const` with `LowInv` instead of `SAInv`) -/
theorem odrspuw_t_orbit_const_low {I : Type} [DecidableEq I] (G : Group I) (c : NConf ℚ I) (hc : c.T.WF)
    (hI : LowInv c.ag c.T) :
    ∀ d, NDeriv c d → d.T.WF ∧ LowInv d.ag d.T ∧ d.val (odrspuw_t ℚ) G = c.val (odrspuw_t ℚ) G := by
  intro d hd
  induction hd with
  | refl => exact ⟨hc, hI, rfl⟩
  | tail _ hs ih =>
    obtain ⟨hw, hi, hv⟩ := ih
    rcases hs with hs | hs
    · cases hs with
      | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
        have hsub := IND1.sub_of_len_one (LowInv.len1 hi h hag c1 c2 c3)
        refine ⟨hT', LowInv.fwd ag h hag c1 c2 c3 c4 c5 hi, ?_⟩
        rw [← hv]
        exact odrspuw_t_INDb1 S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 hsub q hq
      | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
        refine ⟨hT', LowInv.fwd ag h hag c1 c2 c3 c4 c5 hi, ?_⟩
        rw [← hv]
        exact (odrsuw_t_IND S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).2 hq hql
      | junk S ag ag' T hag ε p b =>
        refine ⟨hw, LowInv.junk hag hi, ?_⟩
        rw [← hv]
        cases b
        · exact (odrspuw_t_agOcc S ag ag' T hag ε G p).1.symm
        · exact (odrspuw_t_agOcc S ag ag' T hag ε G p).2.symm
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
        refine ⟨h.wf_fwd hf hT, LowInv.tiso_fwd hag h hf hi, ?_⟩
        rw [← hv]
        cases b
        · exact (odrspuw_t_IsoInv S S' φ hf g ag ag' hag h hT ε ε' hε G q).1
        · exact (odrspuw_t_IsoInv S S' φ hf g ag ag' hag h hT ε ε' hε G q).2
    · cases hs with
      | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
        have hsub := IND1.sub_of_len_one (LowInv.len1' hi c3)
        refine ⟨hT, LowInv.bwd ag hT h hag c1 c2 c3 c4 c5 hi, ?_⟩
        rw [← hv]
        exact (odrspuw_t_INDb1 S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 hsub q hq).symm
      | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
        refine ⟨hT, LowInv.bwd ag hT h hag c1 c2 c3 c4 c5 hi, ?_⟩
        rw [← hv]
        exact ((odrsuw_t_IND S y' ι ag hT hT' h ε G hag c1 c2 c3 c4 c5 q).2 hq hql).symm
      | junk S ag ag' T hag ε p b =>
        refine ⟨hw, LowInv.junk (fun y hy => (hag y hy).symm) hi, ?_⟩
        rw [← hv]
        cases b
        · exact (odrspuw_t_agOcc S ag ag' T hag ε G p).1
        · exact (odrspuw_t_agOcc S ag ag' T hag ε G p).2
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
        refine ⟨hT, LowInv.tiso_bwd hag h hf hi, ?_⟩
        rw [← hv]
        cases b
        · exact (odrspuw_t_IsoInv S S' φ hf g ag ag' hag h hT ε ε' hε G q).1.symm
        · exact (odrspuw_t_IsoInv S S' φ hf g ag ag' hag h hT ε ε' hε G q).2.symm

/-- on such configurations odrspuw.tm is odrspuw.t -/
theorem odrspuw_tm_val_eq_of_low {I : Type} [DecidableEq I] (G : Group I) (c : NConf ℚ I) (hc : c.T.WF)
    (hI : LowInv c.ag c.T) : c.val (odrspuw_tm ℚ) G = c.val (odrspuw_t ℚ) G :=
  le_antisymm (RF.indClosure_le_of odrspuw_t_indHasMax G c fun d hd =>
      (odrspuw_t_orbit_const_low G c hc hI d hd).2.2.le)
    (RF.le_indClosure_val odrspuw_t_indHasMax G c)

/-- every orbit value is a lower bound -/
theorem odrspuw_t_le_odrspuw_tm_of_deriv {I : Type} [DecidableEq I] (G : Group I) {c d : NConf K I}
    (h : NDeriv c d) : d.val (odrspuw_t K) G ≤ c.val (odrspuw_tm K) G := by
  show d.val (odrspuw_t K) G ≤ c.val (odrspuw_t K).indClosure G
  rw [RF.indClosure_val]
  exact le_indMax G odrspuw_t_indHasMax ⟨d, h, rfl⟩

/-! ### Permuting the actions of one label -/

section perm
variable {S : Sig} {ι : Ix} {O : Type}

/-- the renaming that permutes the actions of the label `none` of `S.addLabel ι` by `σ` and
fixes every other label and action -/
def permHom (S : Sig) (ι : Ix) (σ : ι.T ≃ ι.T) : SigHom (S.addLabel ι) (S.addLabel ι) where
  f := id
  e := fun y => match y with
    | none => σ
    | some _ => Equiv.refl _

theorem permHom_injective (σ : ι.T ≃ ι.T) : Function.Injective (permHom S ι σ).f := fun _ _ e => e

/-- a tree without the label `none` is renamed to itself -/
def isoPerm (σ : ι.T ≃ ι.T) : (t : GTree (S.addLabel ι) O ℚ) → (∀ z, Occ z t → z ≠ none) →
    TIso (permHom S ι σ) id t t
  | .outcome o, _ => .outcome o
  | .decision none _, hF => absurd rfl (hF none Occ.decision_self)
  | .decision (some x) child, hF =>
      @TIso.decision _ _ _ _ _ (permHom S ι σ) id (some x) child child
        fun b => isoPerm σ (child b) fun z hz => hF z (Occ.of_step (Step.dec (child := child) b) hz)
  | .ambiguity κ child, hF =>
      .ambiguity κ fun i => isoPerm σ (child i) fun z hz => hF z (Occ.of_step (.amb i) hz)
  | .chance κ p child, hF =>
      .chance κ p fun i => isoPerm σ (child i) fun z hz => hF z (Occ.of_step (.chn i) hz)

theorem isoPerm_back (σ : ι.T ≃ ι.T) : ∀ (t : GTree (S.addLabel ι) O ℚ) (hF : ∀ z, Occ z t → z ≠ none)
    (q : Path t), (isoPerm σ t hF).back q = q
  | .outcome _, _, .here => rfl
  | .decision none _, hF, _ => absurd rfl (hF none Occ.decision_self)
  | .decision (some _) _, _, .here => rfl
  | .decision (some _) child, _, .cons (.dec b) q =>
      congrArg (Path.cons (Step.dec (child := child) b)) (isoPerm_back σ (child b) _ q)
  | .ambiguity _ _, _, .here => rfl
  | .ambiguity _ child, _, .cons (.amb i) q =>
      congrArg (Path.cons (.amb i)) (isoPerm_back σ (child i) _ q)
  | .chance _ _ _, _, .here => rfl
  | .chance _ _ child, _, .cons (.chn i) q =>
      congrArg (Path.cons (.chn i)) (isoPerm_back σ (child i) _ q)

theorem fresh_of_count {t : GTree (S.addLabel ι) O K} (h : t.countLabel none = 0) :
    ∀ z, Occ z t → z ≠ none := fun z hz e => by
  subst e
  exact (occ_iff_countLabel_ne_zero _ _).1 hz h

end perm

/-! ### The witnesses: the `odrspuw_not_IND` tree split the other way round -/

namespace Examples.ReSplit

/-- labels: `0` = the inner node, `1` = `j`'s information set; two actions each -/
abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }
/-- the outer node `none` with two actions -/
abbrev Sg₁ : Sig := Sg.addLabel (.opt (.fin 0))
/-- the merged node `none` with three actions -/
abbrev Sg₂ : Sig := Sg₁.addLabel (.sum (.fin 1) (.fin 0))

/-- outcome `1` is bad -/
def ε (o : Fin 2) : Prop := o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))

/-- `j`'s node after `c`: the first action is safe -/
def w : GTree Sg₁ (Fin 2) ℚ := .decision (some 1) ![.outcome 0, .outcome 1]
/-- `j`'s node after `c'`: the first action is bad -/
def w' : GTree Sg₁ (Fin 2) ℚ := .decision (some 1) ![.outcome 1, .outcome 0]
/-- a fair coin between a bad outcome and `j`'s node -/
def coin : GTree Sg₁ (Fin 2) ℚ := .chance (.fin 1) ![1/2, 1/2] ![.outcome 1, w]
def coin' : GTree Sg₁ (Fin 2) ℚ := .chance (.fin 1) ![1/2, 1/2] ![.outcome 1, w']

/-- the inner node of the re-split: `stop` (safe), `c'` -/
def childR : Fin 2 → GTree Sg₁ (Fin 2) ℚ := ![.outcome 0, coin']
/-- the other action of the outer node: `c` -/
def otherR : Fin 1 → GTree Sg₁ (Fin 2) ℚ := fun _ => coin
/-- the re-split: `r` (`none`): `go` (`none`) to `m` (`some 0`: `stop`, `c'`), `c` (`some 0`)
to the coin -/
abbrev TR : GTree Sg₁ (Fin 2) ℚ :=
  .decision none fun a => Option.elim a (.decision (some 0) childR) otherR
/-- its merged tree: `inl 0` = `stop`, `inl 1` = `c'`, `inr 0` = `c` -/
abbrev TRm : GTree Sg₂ (Fin 2) ℚ :=
  .decision none fun j => Sum.elim (fun c => (childR c).relabel (Sg₁.addLabelHom _))
    (fun i => (otherR i).relabel (Sg₁.addLabelHom _)) j
def lR : IND (S := Sg) 0 (.fin 0) TR TRm := @IND.merge Sg (Fin 2) _ 0 (Ix.fin 0) childR otherR
def hR : Ctx (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0)) TR TRm := .here lR

/-- the inner node of the original split: `c`, `c'` -/
def childO : Fin 2 → GTree Sg₁ (Fin 2) ℚ := ![coin, coin']
/-- the other action of the outer node: `stop` -/
def otherO : Fin 1 → GTree Sg₁ (Fin 2) ℚ := fun _ => .outcome 0
/-- the original split (the `odrspuw_not_IND` witness): `r`: `go` to `m` (`c`, `c'`), `stop` -/
abbrev TO : GTree Sg₁ (Fin 2) ℚ :=
  .decision none fun a => Option.elim a (.decision (some 0) childO) otherO
/-- its merged tree: `inl 0` = `c`, `inl 1` = `c'`, `inr 0` = `stop` -/
abbrev TOm : GTree Sg₂ (Fin 2) ℚ :=
  .decision none fun j => Sum.elim (fun c => (childO c).relabel (Sg₁.addLabelHom _))
    (fun i => (otherO i).relabel (Sg₁.addLabelHom _)) j
def lO : IND (S := Sg) 0 (.fin 0) TO TOm := @IND.merge Sg (Fin 2) _ 0 (Ix.fin 0) childO otherO
def hO : Ctx (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0)) TO TOm := .here lO

/-- the permutation of the merged node's actions that takes `TRm` to `TOm`: `inl 0 ↔ inr 0` -/
def σ : (Ix.sum (.fin 1) (.fin 0)).T ≃ (Ix.sum (.fin 1) (.fin 0)).T where
  toFun := Sum.elim ![Sum.inr (0 : Fin 1), Sum.inl (1 : Fin 2)] ![Sum.inl (0 : Fin 2)]
  invFun := Sum.elim ![Sum.inr (0 : Fin 1), Sum.inl (1 : Fin 2)] ![Sum.inl (0 : Fin 2)]
  left_inv := fun b => by revert b; decide
  right_inv := fun b => by revert b; decide

theorem coinm_fresh : ∀ z, Occ z (coin.relabel (Sg₁.addLabelHom (.sum (.fin 1) (.fin 0)))) → z ≠ none :=
  fresh_of_count (by decide)
theorem coinm'_fresh : ∀ z, Occ z (coin'.relabel (Sg₁.addLabelHom (.sum (.fin 1) (.fin 0)))) → z ≠ none :=
  fresh_of_count (by decide)

/-- `TOm` is `TRm` with the merged node's actions permuted -/
def isoM : TIso (permHom Sg₁ _ σ) id TRm TOm :=
  TIso.decision (φ := permHom Sg₁ _ σ) (g := id) none fun b =>
    match (b : Fin 2 ⊕ Fin 1) with
    | Sum.inl 0 => isoPerm σ _ coinm_fresh
    | Sum.inl 1 => isoPerm σ _ coinm'_fresh
    | Sum.inr 0 => .outcome 0

/-- `c`, coin to `w`, `j` takes the first (safe) action -/
def pR : Path TR := .cons (.dec (some 0)) (.cons (.chn 1) (.cons (.dec (0 : Fin 2)) .here))
def qRm : Path TRm :=
  .cons (.dec (Sum.inr (0 : Fin 1))) (.cons (.chn 1) (.cons (.dec (0 : Fin 2)) .here))
def qOm : Path TOm :=
  .cons (.dec (Sum.inl (0 : Fin 2))) (.cons (.chn 1) (.cons (.dec (0 : Fin 2)) .here))
/-- `go`, `c`, coin to `w`, `j` takes the first action -/
def pO : Path TO :=
  .cons (.dec none) (.cons (.dec (0 : Fin 2)) (.cons (.chn 1) (.cons (.dec (0 : Fin 2)) .here)))

theorem back_qRm : hR.back IND.bk qRm = pR := by decide
theorem back_qOm : hO.back IND.bk qOm = pO := by decide
theorem isoM_back : isoM.back qOm = qRm := by decide

theorem wfR : TR.WF := by decide +kernel
theorem wfRm : TRm.WF := by decide +kernel
theorem wfO : TO.WF := by decide +kernel
theorem wfOm : TOm.WF := by decide +kernel
theorem cR1 : TR.countLabel none = 1 := by decide
theorem cR2 : TR.countLabel (some 0) = 1 := by decide
theorem cRm3 : TRm.countLabel none = 1 := by decide
theorem cRm4 : TRm.countLabel (some none) = 0 := by decide
theorem cRm5 : TRm.countLabel (some (some 0)) = 0 := by decide
theorem cO1 : TO.countLabel none = 1 := by decide
theorem cO2 : TO.countLabel (some 0) = 1 := by decide
theorem cOm3 : TOm.countLabel none = 1 := by decide
theorem cOm4 : TOm.countLabel (some none) = 0 := by decide
theorem cOm5 : TOm.countLabel (some (some 0)) = 0 := by decide

/-! #### (ASM): the inner node belongs to a third member -/

/-- `r` belongs to `i` = `0`, `m` to `i'` = `1`, `j`'s information set to `2` -/
def agR : Sg₁.Y → Fin 3 := fun z => match z with
  | none => 0
  | some 0 => 1
  | some 1 => 2
/-- `i'` merged into `i`, in the form of (ASM) -/
abbrev agM : Sg₁.Y → Fin 3 := fun y => if agR y = 1 then 0 else agR y
/-- the owners of the merged tree -/
abbrev agM₂ : Sg₂.Y → Fin 3 := fun z => z.elim (agM none) agM
def G : Finset (Fin 3) := Finset.univ

theorem lowR : LowInv agR TR := by unfold LowInv; decide +kernel

/-- odrspuw.t before the merge of the members: `1` -/
theorem odrspuw_t_TR : (odrspuw_t ℚ).Rb Sg₁ agR TR ε G pR = 1 := by decide +kernel
/-- odrspuw.t on the original split with both nodes `i`'s: `3/2` -/
theorem odrspuw_t_TO : (odrspuw_t ℚ).Rb Sg₁ agM TO ε G pO = 3 / 2 := by decide +kernel

/-- before the merge nothing can be merged: odrspuw.tm is odrspuw.t, `1` -/
theorem odrspuw_tm_TR_before : (odrspuw_tm ℚ).Rb Sg₁ agR TR ε G pR = 1 :=
  (odrspuw_tm_val_eq_of_low G (NConf.mk Sg₁ agR TR ε pR false) wfR lowR).trans odrspuw_t_TR

/-- after the merge the original split lies in the orbit: at least `3/2` -/
theorem odrspuw_tm_TR_after : 3 / 2 ≤ (odrspuw_tm ℚ).Rb Sg₁ agM TR ε G pR := by
  have s1 := NStep.ind Sg 0 (.fin 0) agM TR TRm wfR wfRm hR ε (by decide) cR1 cR2 cRm3 cRm4 cRm5
    qRm rfl
  have s2 := NStep.iso Sg₂ Sg₂ (permHom Sg₁ _ σ) (permHom_injective σ) id agM₂ agM₂ (fun _ => rfl)
    TRm TOm isoM wfRm ε ε (fun _ => Iff.rfl) qOm false
  have s3 := NStep.ind Sg 0 (.fin 0) agM TO TOm wfO wfOm hO ε (by decide) cO1 cO2 cOm3 cOm4 cOm5
    qOm rfl
  rw [back_qRm] at s1
  rw [isoM_back] at s2
  rw [back_qOm] at s3
  have hd : NDeriv (NConf.mk Sg₁ agM TR ε pR false) (NConf.mk Sg₁ agM TO ε pO false) :=
    ((NDeriv.fwd s1).trans (NDeriv.fwd s2)).trans (NDeriv.bwd s3)
  have h1 := odrspuw_t_le_odrspuw_tm_of_deriv G hd
  have e : (NConf.mk Sg₁ agM TO ε pO false).val (odrspuw_t ℚ) G = 3 / 2 := odrspuw_t_TO
  rw [e] at h1
  exact h1


/-! #### (IATdec): a sure-thing ambiguity node below `c` -/

/-- the sure-thing ambiguity node: two copies of the coin -/
def amb : GTree Sg₁ (Fin 2) ℚ := .ambiguity (.fin 1) fun _ => coin
/-- the inner node `m`: `stop`, `c'` -/
def M : GTree Sg₁ (Fin 2) ℚ := .decision (some 0) childR
/-- the re-split in the form of (IATdec): `r` (`none`): `c` (`none`) to the ambiguity node,
`go` (`some 0`) to `m` -/
abbrev TA : GTree Sg₁ (Fin 2) ℚ :=
  .decision none fun a => Option.elim a (.ambiguity (.fin 1) fun _ => coin) (fun _ => M)
/-- after the pull: two copies of `r` (one information set), each with its own coin and its
own copy of `m` -/
abbrev UA : GTree Sg₁ (Fin 2) ℚ :=
  .ambiguity (.fin 1) fun k => .decision none fun a => Option.elim a ((fun _ => coin) k) (fun _ => M)
def hA : Ctx (SigHom.id Sg₁) (IATdec (.fin 0) (.fin 1)) TA UA :=
  .here (IATdec.pull (fun _ => coin) (fun _ => M))

/-- the re-split in the form of (IND): `go` (`none`) to `m`, `c` (`some 0`) to the ambiguity
node -/
abbrev TB : GTree Sg₁ (Fin 2) ℚ :=
  .decision none fun a => Option.elim a (.decision (some 0) childR) (fun _ => amb)
abbrev TBm : GTree Sg₂ (Fin 2) ℚ :=
  .decision none fun j => Sum.elim (fun c => (childR c).relabel (Sg₁.addLabelHom _))
    (fun i => ((fun _ => amb) i).relabel (Sg₁.addLabelHom _)) j
def lB : IND (S := Sg) 0 (.fin 0) TB TBm := @IND.merge Sg (Fin 2) _ 0 (Ix.fin 0) childR (fun _ => amb)
def hB : Ctx (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0)) TB TBm := .here lB

/-- the original split: `go` to `m` (`c` to the ambiguity node, `c'`), `stop` -/
def childC : Fin 2 → GTree Sg₁ (Fin 2) ℚ := ![amb, coin']
abbrev TC : GTree Sg₁ (Fin 2) ℚ :=
  .decision none fun a => Option.elim a (.decision (some 0) childC) otherO
abbrev TCm : GTree Sg₂ (Fin 2) ℚ :=
  .decision none fun j => Sum.elim (fun c => (childC c).relabel (Sg₁.addLabelHom _))
    (fun i => (otherO i).relabel (Sg₁.addLabelHom _)) j
def lC : IND (S := Sg) 0 (.fin 0) TC TCm := @IND.merge Sg (Fin 2) _ 0 (Ix.fin 0) childC otherO
def hC : Ctx (Sg₁.addLabelHom _) (IND (S := Sg) 0 (.fin 0)) TC TCm := .here lC

/-- swapping the two actions of the outer node: `TA` to `TB` -/
def σ₁ : (Ix.opt (.fin 0)).T ≃ (Ix.opt (.fin 0)).T where
  toFun := fun a => Option.elim a (some 0) fun _ => none
  invFun := fun a => Option.elim a (some 0) fun _ => none
  left_inv := fun b => by revert b; decide
  right_inv := fun b => by revert b; decide

theorem M_fresh : ∀ z, Occ z M → z ≠ none := fresh_of_count (by decide)
theorem amb_fresh : ∀ z, Occ z amb → z ≠ none := fresh_of_count (by decide)
theorem ambm_fresh : ∀ z, Occ z (amb.relabel (Sg₁.addLabelHom (.sum (.fin 1) (.fin 0)))) → z ≠ none :=
  fresh_of_count (by decide)

def isoAB : TIso (permHom Sg (.opt (.fin 0)) σ₁) id TA TB :=
  TIso.decision (φ := permHom Sg (.opt (.fin 0)) σ₁) (g := id) none fun b =>
    match (b : Option (Fin 1)) with
    | none => isoPerm σ₁ _ M_fresh
    | some 0 => isoPerm σ₁ _ amb_fresh

/-- `TCm` is `TBm` with the merged node's actions permuted -/
def isoBC : TIso (permHom Sg₁ _ σ) id TBm TCm :=
  TIso.decision (φ := permHom Sg₁ _ σ) (g := id) none fun b =>
    match (b : Fin 2 ⊕ Fin 1) with
    | Sum.inl 0 => isoPerm σ _ ambm_fresh
    | Sum.inl 1 => isoPerm σ _ coinm'_fresh
    | Sum.inr 0 => .outcome 0

/-- in the pulled tree: the first copy, `c`, coin to `w`, `j` takes the first action -/
def qU : Path UA :=
  .cons (.amb 0) (.cons (.dec none) (.cons (.chn 1) (.cons (.dec (0 : Fin 2)) .here)))
/-- `c`, the first possibility, coin to `w`, `j` takes the first action -/
def pA : Path TA :=
  .cons (.dec none) (.cons (.amb 0) (.cons (.chn 1) (.cons (.dec (0 : Fin 2)) .here)))
def pB : Path TB :=
  .cons (.dec (some 0)) (.cons (.amb 0) (.cons (.chn 1) (.cons (.dec (0 : Fin 2)) .here)))
def qBm : Path TBm :=
  .cons (.dec (Sum.inr (0 : Fin 1))) (.cons (.amb 0) (.cons (.chn 1) (.cons (.dec (0 : Fin 2)) .here)))
def qCm : Path TCm :=
  .cons (.dec (Sum.inl (0 : Fin 2))) (.cons (.amb 0) (.cons (.chn 1) (.cons (.dec (0 : Fin 2)) .here)))
def pC : Path TC :=
  .cons (.dec none) (.cons (.dec (0 : Fin 2))
    (.cons (.amb 0) (.cons (.chn 1) (.cons (.dec (0 : Fin 2)) .here))))

theorem back_qU : hA.back IATdec.bk qU = pA := by decide
theorem isoAB_back : isoAB.back pB = pA := by decide
theorem back_qBm : hB.back IND.bk qBm = pB := by decide
theorem isoBC_back : isoBC.back qCm = qBm := by decide
theorem back_qCm : hC.back IND.bk qCm = pC := by decide

theorem wfA : TA.WF := by decide +kernel
theorem wfU : UA.WF := by decide +kernel
theorem wfB : TB.WF := by decide +kernel
theorem wfBm : TBm.WF := by decide +kernel
theorem wfC : TC.WF := by decide +kernel
theorem wfCm : TCm.WF := by decide +kernel
theorem cA1 : TA.countLabel none = 1 := by decide
theorem cB1 : TB.countLabel none = 1 := by decide
theorem cB2 : TB.countLabel (some 0) = 1 := by decide
theorem cBm3 : TBm.countLabel none = 1 := by decide
theorem cBm4 : TBm.countLabel (some none) = 0 := by decide
theorem cBm5 : TBm.countLabel (some (some 0)) = 0 := by decide
theorem cC1 : TC.countLabel none = 1 := by decide
theorem cC2 : TC.countLabel (some 0) = 1 := by decide
theorem cCm3 : TCm.countLabel none = 1 := by decide
theorem cCm4 : TCm.countLabel (some none) = 0 := by decide
theorem cCm5 : TCm.countLabel (some (some 0)) = 0 := by decide

/-- `r` and `m` belong to `i` = `0`, `j`'s information set to `1` -/
def agA : Sg₁.Y → Fin 2 := fun z => match z with
  | none => 0
  | some 0 => 0
  | some 1 => 1
abbrev agA₂ : Sg₂.Y → Fin 2 := fun z => z.elim (agA none) agA
def GA : Finset (Fin 2) := Finset.univ

/-- in the pulled tree no label occurs once -/
theorem lowU : LowInv agA UA := by unfold LowInv; decide +kernel

/-- odrspuw.t after the pull: `1` -/
theorem odrspuw_t_UA : (odrspuw_t ℚ).Rb Sg₁ agA UA ε GA qU = 1 := by decide +kernel
/-- odrspuw.t on the original split: `3/2` -/
theorem odrspuw_t_TC : (odrspuw_t ℚ).Rb Sg₁ agA TC ε GA pC = 3 / 2 := by decide +kernel

/-- after the pull the orbit has no (IND) move: odrspuw.tm is odrspuw.t, `1` -/
theorem odrspuw_tm_UA : (odrspuw_tm ℚ).Rb Sg₁ agA UA ε GA qU = 1 :=
  (odrspuw_tm_val_eq_of_low GA (NConf.mk Sg₁ agA UA ε qU false) wfU lowU).trans odrspuw_t_UA

/-- before the pull the original split lies in the orbit: at least `3/2` -/
theorem odrspuw_tm_TA : 3 / 2 ≤ (odrspuw_tm ℚ).Rb Sg₁ agA TA ε GA pA := by
  have s0 := NStep.iso Sg₁ Sg₁ (permHom Sg _ σ₁) (permHom_injective σ₁) id agA agA (fun _ => rfl)
    TA TB isoAB wfA ε ε (fun _ => Iff.rfl) pB false
  have s1 := NStep.ind Sg 0 (.fin 0) agA TB TBm wfB wfBm hB ε rfl cB1 cB2 cBm3 cBm4 cBm5 qBm rfl
  have s2 := NStep.iso Sg₂ Sg₂ (permHom Sg₁ _ σ) (permHom_injective σ) id agA₂ agA₂ (fun _ => rfl)
    TBm TCm isoBC wfBm ε ε (fun _ => Iff.rfl) qCm false
  have s3 := NStep.ind Sg 0 (.fin 0) agA TC TCm wfC wfCm hC ε rfl cC1 cC2 cCm3 cCm4 cCm5 qCm rfl
  rw [isoAB_back] at s0
  rw [back_qBm] at s1
  rw [isoBC_back] at s2
  rw [back_qCm] at s3
  have hd : NDeriv (NConf.mk Sg₁ agA TA ε pA false) (NConf.mk Sg₁ agA TC ε pC false) :=
    (((NDeriv.fwd s0).trans (NDeriv.fwd s1)).trans (NDeriv.fwd s2)).trans (NDeriv.bwd s3)
  have h1 := odrspuw_t_le_odrspuw_tm_of_deriv GA hd
  have e : (NConf.mk Sg₁ agA TC ε pC false).val (odrspuw_t ℚ) GA = 3 / 2 := odrspuw_t_TC
  rw [e] at h1
  exact h1

end Examples.ReSplit

open Examples.ReSplit in
/-- odrspuw.tm violates (IATdec): pulling the sure-thing ambiguity node before `r` lowers the
value from at least `3/2` to `1` -/
theorem odrspuw_tm_not_IATdec : ¬ (odrspuw_tm ℚ).IATdec := by
  intro h
  have h1 := (h Sg (.fin 0) (.fin 1) agA wfA wfU hA ε GA cA1 qU).1 rfl
  rw [back_qU, odrspuw_tm_UA] at h1
  have h2 := odrspuw_tm_TA
  rw [← h1] at h2
  norm_num at h2

/-! ### What survives: the forward halves, and every (IND)-closed function above odrspuw.t -/

/-- the forward half of (ASM) holds: forward responsibility is odrsuw.t's -/
theorem odrspuw_tm_ASM_Rf {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
    (hT : T.WF) (ε : Event O) [DecidablePred ε] (G : Group I) (i i' : I) (hi : i ∈ G)
    (hi' : i' ∈ G) (p : Path T) :
    (odrspuw_tm K).Rf S (fun y => if ag y = i' then i else ag y) T ε G p ≤ (odrspuw_tm K).Rf S ag T ε G p := by
  rw [odrspuw_tm_Rf_eq hT, odrspuw_tm_Rf_eq hT]
  exact (odrsuw_t_ASM S ag T hT ε G i i' hi hi' p).2

/-- the forward half of (IATdec) holds -/
theorem odrspuw_tm_IATdec_Rf {I O : Type} [DecidableEq I] (S : Sig) (ι κ : Ix) (ag : Option S.Y → I)
    {T T' : GTree (S.addLabel (.opt ι)) O K} (hT : T.WF) (hT' : T'.WF)
    (h : Ctx (SigHom.id _) (IATdec ι κ) T T') (ε : Event O) [DecidablePred ε] (G : Group I)
    (c1 : T.countLabel none = 1) (q : Path T') (hq : q.subtree.isDecision = true) :
    (odrspuw_tm K).Rf _ ag T' ε G q = (odrspuw_tm K).Rf _ ag T ε G (h.back IATdec.bk q) := by
  rw [odrspuw_tm_Rf_eq hT', odrspuw_tm_Rf_eq hT]
  exact (odrsuw_t_IATdec S ι κ ag hT hT' h ε G c1 q).2 hq

/-- the forward half of (IOAci) holds -/
theorem odrspuw_tm_IOAci_Rf {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) {T T' : GTree S O K}
    (hT : T.WF) (hT' : T'.WF) (h : Ctx (SigHom.id S) IOA T T') (ε : Event O) [DecidablePred ε]
    (G : Group I)
    (hc : ∀ l ∈ h.locals, ag l.2.2.label ∉ G ∧ T.countLabel l.2.2.label = 1 ∧
      T'.countLabel l.2.2.label = 0)
    (q : Path T') (hq : q.subtree.isDecision = true) :
    (odrspuw_tm K).Rf S ag T' ε G q = (odrspuw_tm K).Rf S ag T ε G (h.back IOA.bk q) := by
  rw [odrspuw_tm_Rf_eq hT', odrspuw_tm_Rf_eq hT]
  exact (odrsuw_t_IOAci S ag hT hT' h ε G hc q).2 hq

open Examples.ReSplit in
/-- every function above odrspuw.t with (IND), `RF.AgOcc`, `RF.IsoInv` and (ASM) charges the
unmerged witness, in which nothing can be merged, at least `3/2` (odrspuw.t: `1`) -/
theorem ASM_above_odrspuw_t (R : RF ℚ) (hN : R.IND) (hJ : R.AgOcc) (hS : R.IsoInv) (hle : (odrspuw_t ℚ).LeWF R)
    (hA : R.ASM) : 3 / 2 ≤ R.Rb Sg₁ agR TR ε G pR :=
  (odrspuw_tm_TR_after.trans (odrspuw_tm_least R hN hJ hS hle Sg₁ agM TR wfR ε G pR).1).trans
    (hA Sg₁ agR TR wfR ε G 0 1 (Finset.mem_univ _) (Finset.mem_univ _) pR).1

open Examples.ReSplit in
/-- every function above odrspuw.t with (IND), `RF.AgOcc`, `RF.IsoInv` and (IATdec) charges the
pulled tree, in which nothing can be merged, at least `3/2` (odrspuw.t: `1`) -/
theorem IATdec_above_odrspuw_t (R : RF ℚ) (hN : R.IND) (hJ : R.AgOcc) (hS : R.IsoInv) (hle : (odrspuw_t ℚ).LeWF R)
    (hI : R.IATdec) : 3 / 2 ≤ R.Rb Sg₁ agA UA ε GA qU := by
  have h1 := odrspuw_tm_TA.trans (odrspuw_tm_least R hN hJ hS hle Sg₁ agA TA wfA ε GA pA).1
  have h2 := (hI Sg (.fin 0) (.fin 1) agA wfA wfU hA ε GA cA1 qU).1 rfl
  rw [back_qU] at h2
  rw [h2]
  exact h1

open Examples.ReSplit in
/-- odrspuw.tm violates (ASM): merging `i'` into `i` raises the value from `1` to at least
`3/2` -/
theorem odrspuw_tm_not_ASM : ¬ (odrspuw_tm ℚ).ASM := by
  intro h
  have h1 := (h Sg₁ agR TR wfR ε G 0 1 (Finset.mem_univ _) (Finset.mem_univ _) pR).1
  rw [odrspuw_tm_TR_before] at h1
  have h2 := odrspuw_tm_TR_after.trans h1
  norm_num at h2

end Responsibility
