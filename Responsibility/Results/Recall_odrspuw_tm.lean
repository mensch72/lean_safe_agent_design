import Responsibility.Results.INDclosure
import Responsibility.Results.OrbitA4
import Responsibility.Results.Recall_odrspuw

/-!
# odrspuw.tm (7hi) by simulation: (BIL)

The (IND) closure of a base (`RF.indClosure`, `Results/INDclosure.lean`) is the greatest value of
the base on the orbit of a configuration under (IND) merges and splits, changes of the owners of
absent labels and renamings.  As for variant 10 (`orbitMaxOf_le_of_sim`, `Results/OrbitA.lean`),
an axiom transfers from the base to the closure when the related configurations simulate each
other's moves (`indMax_le_of_sim`).

* (BIL), strong form `RF.BILs` (backward responsibility depends on an outcome only through its
  (label, action) pairs with labels of more than one action): the relation "same configuration,
  outcomes with the same such pairs" is kept by every move (the history maps of the (IND) merge,
  `IND.F`, and of renamings, as for variant 10 in `Results/OrbitA4.lean`).  The atom closure
  keeps `BILs` (`RF.atomClosure_BILs`), so odrspuw.t has it (`odrspuw_t_BILs`, from `odrspuw_BILs`), and
  so has odrspuw.tm: **7hi BIL ✓** `odrspuw_tm_BIL`.
* (GSApgr): the orbit does not depend on the group, and perfect group recall is kept by every
  move (`NDeriv.pgr`: the history of the group's own (label, action) pairs is mapped by `IND.F`,
  a prefix code on the admissible entries, `IND.flatMap_F_inj`, resp. by the renaming).  So the
  orbit maximum for `G ∪ G'` is attained at a configuration with perfect group recall, where
  odrspuw.t has (GSApgr) (`odrspuw_t_GSApgr`), and both summands are at least their values there:
  **7hi GSApgr ✓** `odrspuw_tm_GSApgr`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-! ### The simulation principle for the (IND) closure -/

section sim
variable {I : Type} [DecidableEq I]

/-- if `Rel` is preserved by the moves in both directions (up to derivations on the right) and
the base does not decrease along `Rel`, the closure does not decrease along `Rel` -/
theorem indMax_le_of_sim {B : RF K} (hmax : INDHasMax B) (G : Group I)
    (Rel : NConf K I → NConf K I → Prop)
    (hval : ∀ c c', Rel c c' → c.T.WF → c.val B G ≤ c'.val B G)
    (hsim : ∀ c c' d, Rel c c' → c.T.WF → (NStep c d ∨ NStep d c) → ∃ d', NDeriv c' d' ∧ Rel d d')
    {c c' : NConf K I} (h : Rel c c') (hc : c.T.WF) : indMax B G c ≤ indMax B G c' := by
  obtain ⟨d, hd, hx⟩ := (indMax_spec G hmax c).1
  have key : ∀ d, NDeriv c d → ∃ d', NDeriv c' d' ∧ Rel d d' := by
    intro d hd
    induction hd with
    | refl => exact ⟨c', NDeriv.refl _, h⟩
    | tail hcd hs ih =>
      obtain ⟨e', he', hr⟩ := ih
      obtain ⟨f', hf', hr'⟩ := hsim _ _ _ hr (NDeriv.wf hcd hc) hs
      exact ⟨f', he'.trans hf', hr'⟩
  obtain ⟨d', hd', hr⟩ := key d hd
  rw [hx]
  exact (hval _ _ hr (hd.wf hc)).trans (le_indMax G hmax ⟨d', hd', rfl⟩)

end sim

/-! ### (BIL) for the atom closure -/

namespace RF

/-- the atom closure keeps the strong form of (BIL): the unions of atoms do not depend on the
outcome -/
theorem atomClosure_BILs (R : RF K) (hR : R.BILs) : R.atomClosure.BILs := by
  intro I O _ S ag T hT ε _ G o₁ o₂ h₁ h₂ hns
  have key : ∀ (o o' : Path T), o.subtree.isOutcome = true → o'.subtree.isOutcome = true →
      NSEq o.decHist o'.decHist →
      R.atomClosure.Rb S ag T ε G o ≤ R.atomClosure.Rb S ag T ε G o' := by
    intro o o' ho ho' hn
    refine R.atomClosure_Rb_le ag T ε fun M hM => ?_
    rw [hR S (agFict ag M) T hT ε {none} o o' ho ho' hn]
    exact R.le_atomClosure_Rb ag T ε hM o'
  exact le_antisymm (key o₁ o₂ h₁ h₂ hns) (key o₂ o₁ h₂ h₁ hns.symm)

end RF

theorem odrspuw_t_BILs : (odrspuw_t K).BILs := RF.atomClosure_BILs _ odrspuw_BILs

/-! ### The simulation for (BIL) -/

/-- two backward configurations that differ only in the outcome, the two outcomes taking the
same (label, action) pairs up to single-action labels (or equal configurations) -/
inductive BILRelN {I : Type} [DecidableEq I] : NConf ℚ I → NConf ℚ I → Prop
  | refl (c : NConf ℚ I) : BILRelN c c
  | mk {O : Type} (S : Sig) (ag : OwnerMap S I) (T : GTree S O ℚ) (ε : Event O) [DecidablePred ε]
      (o₁ o₂ : Path T) (h₁ : o₁.subtree.isOutcome = true) (h₂ : o₂.subtree.isOutcome = true)
      (hns : NSEq o₁.decHist o₂.decHist) :
      BILRelN (NConf.mk S ag T ε o₁ false) (NConf.mk S ag T ε o₂ false)

section bil
variable {I : Type} [DecidableEq I]

theorem BILRelN.val {B : RF ℚ} (hB : B.BILs) (G : Group I) {c c' : NConf ℚ I} (h : BILRelN c c')
    (hc : c.T.WF) : c.val B G ≤ c'.val B G := by
  cases h with
  | refl => exact le_rfl
  | mk S ag T ε o₁ o₂ h₁ h₂ hns => exact (hB S ag T hc ε G o₁ o₂ h₁ h₂ hns).le

theorem BILRelN.sim {c c' d : NConf ℚ I} (hr : BILRelN c c') (hs : NStep c d ∨ NStep d c) :
    ∃ d', NDeriv c' d' ∧ BILRelN d d' := by
  cases hr with
  | refl => exact ⟨d, hs.elim NDeriv.fwd NDeriv.bwd, BILRelN.refl d⟩
  | mk S₀ ag₀ T₀ ε₀ o₀ o₂ h₀ h₂ hns =>
    rcases hs with hs | hs
    · cases hs with
      | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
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
        exact ⟨_, NDeriv.fwd (NStep.ind _ _ _ _ _ _ hT hT' h _ hag c1 c2 c3 c4 c5 q₂ hq₂),
          BILRelN.mk _ _ _ _ q q₂ hq hq₂ hns'⟩
      | junk S ag ag' T hag ε p b =>
        exact ⟨_, NDeriv.fwd (NStep.junk _ _ ag' _ hag _ o₂ false),
          BILRelN.mk _ ag' _ _ _ o₂ h₀ h₂ hns⟩
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
        obtain ⟨q₂, rfl⟩ := h.back_surj o₂
        have hq : q.subtree.isOutcome = true := (h.atPos q).isOutcome_eq.trans h₀
        have hq₂ : q₂.subtree.isOutcome = true := (h.atPos q₂).isOutcome_eq.trans h₂
        refine ⟨_, NDeriv.fwd (NStep.iso _ _ φ hf g _ _ hag _ _ h hT _ _ hε q₂ false),
          BILRelN.mk _ _ _ _ q q₂ hq hq₂ ?_⟩
        rw [h.decHist_back q, h.decHist_back q₂]
        exact (nsEq_map_iff φ hf).2 hns
    · cases hs with
      | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
        have hiso := fun o' => (Ctx.back_isOutcome' IND.bk h (fun l _ q' => IND.isOutcome_bk l q') o')
        have hd := fun o' => Ctx.decHist_back_flatMap IND.bk (IND.F y' ι) (fun _ _ => rfl) h
          (fun l _ q' => IND.decHist_bk l q') o'
        exact ⟨_, NDeriv.bwd (NStep.ind _ _ _ _ _ _ hT hT' h _ hag c1 c2 c3 c4 c5 o₂ h₂),
          BILRelN.mk _ _ _ _ _ _ ((hiso _).trans hq) ((hiso _).trans h₂)
            (nsEq_of_eq (hd _) (hd _) (nsEq_flatMap (IND.F y' ι) IND.F_resp hns))⟩
      | junk S ag ag' T hag ε p b =>
        exact ⟨_, NDeriv.bwd (NStep.junk _ ag _ _ hag _ o₂ false),
          BILRelN.mk _ ag _ _ _ _ h₀ h₂ hns⟩
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
        have hq : (h.back o₀).subtree.isOutcome = true := (h.atPos o₀).isOutcome_eq.symm.trans h₀
        have hq₂ : (h.back o₂).subtree.isOutcome = true := (h.atPos o₂).isOutcome_eq.symm.trans h₂
        refine ⟨_, NDeriv.bwd (NStep.iso _ _ φ hf g _ _ hag _ _ h hT _ _ hε o₂ false),
          BILRelN.mk _ _ _ _ _ _ hq hq₂ ?_⟩
        rw [h.decHist_back o₀, h.decHist_back o₂] at hns
        exact (nsEq_map_iff φ hf).1 hns

end bil

namespace RF

/-- the (IND) closure of a base with the strong form of (BIL) has it -/
theorem indClosure_BILs {B : RF ℚ} (hmax : INDHasMax B) (hB : B.BILs) : B.indClosure.BILs := by
  intro I O _ S ag T hT ε _ G o₁ o₂ h₁ h₂ hns
  show indMax B G (NConf.mk S ag T ε o₁ false) = indMax B G (NConf.mk S ag T ε o₂ false)
  have hval : ∀ c c' : NConf ℚ I, BILRelN c c' → c.T.WF → c.val B G ≤ c'.val B G :=
    fun _ _ hr hc => hr.val hB G hc
  have hsim : ∀ c c' d : NConf ℚ I, BILRelN c c' → c.T.WF → (NStep c d ∨ NStep d c) →
      ∃ d', NDeriv c' d' ∧ BILRelN d d' := fun _ _ _ hr _ hs => hr.sim hs
  exact le_antisymm
    (indMax_le_of_sim hmax G BILRelN hval hsim (BILRelN.mk S ag T ε o₁ o₂ h₁ h₂ hns) hT)
    (indMax_le_of_sim hmax G BILRelN hval hsim (BILRelN.mk S ag T ε o₂ o₁ h₂ h₁ hns.symm) hT)

end RF

theorem odrspuw_tm_BILs : (odrspuw_tm ℚ).BILs := RF.indClosure_BILs odrspuw_t_indHasMax odrspuw_t_BILs

/-- **odrspuw.tm has (BIL)** -/
theorem odrspuw_tm_BIL : (odrspuw_tm ℚ).BIL := RF.BIL_of_BILs odrspuw_tm_BILs


/-! ### Perfect group recall along the moves -/

section pgr
variable {I : Type} [DecidableEq I] {S S' : Sig} {O O' : Type}

theorem Path.gHist_eq_filter (ag : OwnerMap S I) (G : Group I) : ∀ {t : GTree S O ℚ} (p : Path t),
    p.gHist ag G = p.decHist.filter (fun x => decide (ag x.1 ∈ G))
  | _, .here => rfl
  | .decision y _, .cons (.dec a) p => by
      simp only [Path.gHist, Path.decHist, List.filter_cons]
      rw [Path.gHist_eq_filter ag G p]
      by_cases h : ag y ∈ G <;> simp [h]
  | .ambiguity _ _, .cons (.amb _) p => Path.gHist_eq_filter ag G p
  | .chance _ _ _, .cons (.chn _) p => Path.gHist_eq_filter ag G p

theorem filter_flatMap_eq {α β : Type} (F : α → List β) (P : β → Bool) (Q : α → Bool)
    (hPQ : ∀ x, ∀ e ∈ F x, P e = Q x) : ∀ l : List α,
    (l.flatMap F).filter P = (l.filter Q).flatMap F
  | [] => rfl
  | x :: l => by
      rw [List.flatMap_cons, List.filter_append, filter_flatMap_eq F P Q hPQ l, List.filter_cons]
      by_cases hq : Q x = true
      · rw [if_pos hq, List.flatMap_cons, List.filter_eq_self.2 fun e he => (hPQ x e he).trans hq]
      · rw [if_neg hq, List.filter_eq_nil_iff.2 fun e he h => hq ((hPQ x e he).symm.trans h),
          List.nil_append]

theorem Path.gHist_congr_occ {ag ag' : OwnerMap S I} (G : Group I) :
    ∀ {t : GTree S O K}, (∀ y, Occ y t → ag y = ag' y) → ∀ p : Path t, p.gHist ag G = p.gHist ag' G
  | _, _, .here => rfl
  | .decision y _, h, .cons (.dec a) p => by
      simp only [Path.gHist]
      rw [h y ⟨.here, rfl⟩, Path.gHist_congr_occ G (fun z hz => h z (Occ.of_step (.dec a) hz)) p]
  | .ambiguity _ _, h, .cons (.amb i) p =>
      Path.gHist_congr_occ G (fun z hz => h z (Occ.of_step (.amb i) hz)) p
  | .chance _ _ _, h, .cons (.chn i) p =>
      Path.gHist_congr_occ G (fun z hz => h z (Occ.of_step (.chn i) hz)) p

section INDpgr
variable {y' : S.Y} {ι : Ix}

/-- `IND.F` is a prefix code on the admissible entries -/
theorem IND.F_prefix (x₁ x₂ : Σ z : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y,
      ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Act z)
    (h₁ : IND.Adm y' ι x₁) (h₂ : IND.Adm y' ι x₂)
    (l₁ l₂ : List (Σ z : (S.addLabel (.opt ι)).Y, (S.addLabel (.opt ι)).Act z))
    (e : IND.F y' ι x₁ ++ l₁ = IND.F y' ι x₂ ++ l₂) : x₁ = x₂ ∧ l₁ = l₂ := by
  rcases x₁ with ⟨_ | w₁, b₁⟩ <;> rcases x₂ with ⟨_ | w₂, b₂⟩
  · cases b₁ with
    | inl c₁ =>
      cases b₂ with
      | inl c₂ =>
        simp only [IND.F, List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.inj_iff,
          heq_eq_eq, true_and] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨rfl, rfl⟩
      | inr i₂ =>
        simp only [IND.F, List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.inj_iff,
          heq_eq_eq, true_and] at e
        cases e.1
    | inr i₁ =>
      cases b₂ with
      | inl c₂ =>
        simp only [IND.F, List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.inj_iff,
          heq_eq_eq, true_and] at e
        cases e.1
      | inr i₂ =>
        simp only [IND.F, List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.inj_iff,
          heq_eq_eq, true_and] at e
        obtain ⟨e1, rfl⟩ := e
        cases e1
        exact ⟨rfl, rfl⟩
  · exfalso
    cases b₁ with
    | inl c₁ =>
      simp only [IND.F, List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.inj_iff] at e
      obtain ⟨⟨rfl, -⟩, -⟩ := e
      exact h₂.1 rfl
    | inr i₁ =>
      simp only [IND.F, List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.inj_iff] at e
      obtain ⟨⟨rfl, -⟩, -⟩ := e
      exact h₂.1 rfl
  · exfalso
    cases b₂ with
    | inl c₂ =>
      simp only [IND.F, List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.inj_iff] at e
      obtain ⟨⟨rfl, -⟩, -⟩ := e
      exact h₁.1 rfl
    | inr i₂ =>
      simp only [IND.F, List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.inj_iff] at e
      obtain ⟨⟨rfl, -⟩, -⟩ := e
      exact h₁.1 rfl
  · simp only [IND.F, List.cons_append, List.nil_append, List.cons.injEq, Sigma.mk.inj_iff] at e
    obtain ⟨⟨rfl, hb⟩, rfl⟩ := e
    cases hb
    exact ⟨rfl, rfl⟩

theorem IND.F_ne_nil (x : Σ z : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y,
    ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Act z) : IND.F y' ι x ≠ [] := by
  rcases x with ⟨_ | w, b⟩
  · cases b <;> simp [IND.F]
  · simp [IND.F]

theorem IND.flatMap_F_inj : ∀ (l₁ l₂ : List (Σ z : ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Y,
      ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)).Act z)),
    (∀ x ∈ l₁, IND.Adm y' ι x) → (∀ x ∈ l₂, IND.Adm y' ι x) →
    l₁.flatMap (IND.F y' ι) = l₂.flatMap (IND.F y' ι) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], x :: l, _, _, e => by
      rw [List.flatMap_nil, List.flatMap_cons] at e
      exact absurd (List.append_eq_nil_iff.1 e.symm).1 (IND.F_ne_nil x)
  | x :: l, [], _, _, e => by
      rw [List.flatMap_nil, List.flatMap_cons] at e
      exact absurd (List.append_eq_nil_iff.1 e).1 (IND.F_ne_nil x)
  | x₁ :: l₁, x₂ :: l₂, h₁, h₂, e => by
      rw [List.flatMap_cons, List.flatMap_cons] at e
      obtain ⟨rfl, e'⟩ := IND.F_prefix x₁ x₂ (h₁ x₁ List.mem_cons_self) (h₂ x₂ List.mem_cons_self)
        _ _ e
      rw [IND.flatMap_F_inj l₁ l₂ (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
        (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) e']

variable {T : GTree (S.addLabel (.opt ι)) O ℚ}
  {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O ℚ}

theorem IND.gHist_back (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (ag : Option S.Y → I) (G : Group I) (hag : ag none = ag (some y')) (q' : Path T') :
    (h.back IND.bk q').gHist ag G =
      (q'.gHist (fun z : Option (Option S.Y) => z.elim (ag none) ag) G).flatMap (IND.F y' ι) := by
  rw [Path.gHist_eq_filter, Path.gHist_eq_filter,
    Ctx.decHist_back_flatMap IND.bk (IND.F y' ι) (fun _ _ => rfl) h
      (fun l _ q' => IND.decHist_bk l q') q']
  refine filter_flatMap_eq _ _ _ (fun x e he => ?_) _
  rcases x with ⟨_ | w, b⟩
  · cases b with
    | inl c =>
      simp only [IND.F, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · rfl
      · simp [Option.elim, hag]
    | inr i =>
      simp only [IND.F, List.mem_singleton] at he
      subst he; rfl
  · simp only [IND.F, List.mem_singleton] at he
    subst he; rfl

theorem IND.adm_of_mem (c4 : T'.countLabel (some none) = 0)
    (c5 : T'.countLabel (some (some y')) = 0) (o' : Path T') :
    ∀ x ∈ o'.decHist, IND.Adm y' ι x := by
  intro x hx
  obtain ⟨z, b⟩ := x
  constructor
  · rintro rfl
    exact countLabel_ne_zero_of_mem_decHist hx c4
  · rintro rfl
    exact countLabel_ne_zero_of_mem_decHist hx c5

theorem IND.pgr_fwd (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (ag : Option S.Y → I) (G : Group I) (hag : ag none = ag (some y')) (c3 : T'.countLabel none = 1)
    (c4 : T'.countLabel (some none) = 0) (c5 : T'.countLabel (some (some y')) = 0)
    (hp : T.PerfectGroupRecall ag G) :
    T'.PerfectGroupRecall (fun z : Option (Option S.Y) => z.elim (ag none) ag) G := by
  intro p' q' y hy hp' hq'
  rcases y with _ | z
  · rw [path_eq_of_countLabel_one c3 hp' hq']
  · have hb1 := Ctx.back_labelΦ IND.bk h (fun l _ q' z hz => IND.lab' l q' z hz) p' z hp'
    have hb2 := Ctx.back_labelΦ IND.bk h (fun l _ q' z hz => IND.lab' l q' z hz) q' z hq'
    have e := hp _ _ z hy hb1 hb2
    rw [IND.gHist_back h ag G hag, IND.gHist_back h ag G hag] at e
    refine IND.flatMap_F_inj _ _ (fun x hx => ?_) (fun x hx => ?_) e
    · rw [Path.gHist_eq_filter] at hx
      exact IND.adm_of_mem c4 c5 p' x (List.mem_filter.1 hx).1
    · rw [Path.gHist_eq_filter] at hx
      exact IND.adm_of_mem c4 c5 q' x (List.mem_filter.1 hx).1

theorem IND.pgr_bwd (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')
    (ag : Option S.Y → I) (G : Group I) (hag : ag none = ag (some y')) (c1 : T.countLabel none = 1)
    (c2 : T.countLabel (some y') = 1)
    (hp : T'.PerfectGroupRecall (fun z : Option (Option S.Y) => z.elim (ag none) ag) G) :
    T.PerfectGroupRecall ag G := by
  intro p q z hz hpz hqz
  by_cases h0 : z = none
  · subst h0; rw [path_eq_of_countLabel_one c1 hpz hqz]
  by_cases h1 : z = some y'
  · subst h1; rw [path_eq_of_countLabel_one c2 hpz hqz]
  obtain ⟨p', rfl, hp'⟩ := Ctx.back_surjΦ IND.bk (fun z => z ≠ none ∧ z ≠ some y') h
    (fun l _ q z hP hz => IND.surj' l q z hP hz) p z ⟨h0, h1⟩ hpz
  obtain ⟨q', rfl, hq'⟩ := Ctx.back_surjΦ IND.bk (fun z => z ≠ none ∧ z ≠ some y') h
    (fun l _ q z hP hz => IND.surj' l q z hP hz) q z ⟨h0, h1⟩ hqz
  rw [IND.gHist_back h ag G hag, IND.gHist_back h ag G hag, hp p' q' (some z) hz hp' hq']

end INDpgr

section isopgr
variable {φ : SigHom S S'} {g : O → O'} {T : GTree S O ℚ} {T' : GTree S' O' ℚ}

theorem TIso.gHist_back (h : TIso φ g T T') (ag : OwnerMap S I) (ag' : OwnerMap S' I)
    (hag : ∀ y, ag' (φ.f y) = ag y) (G : Group I) (q : Path T') :
    q.gHist ag' G = ((h.back q).gHist ag G).map fun x => ⟨φ.f x.1, φ.act x.2⟩ := by
  rw [Path.gHist_eq_filter, Path.gHist_eq_filter, h.decHist_back q, List.filter_map]
  congr 1
  refine List.filter_congr fun x _ => ?_
  simp only [Function.comp_apply, hag]

theorem TIso.pgr_fwd (h : TIso φ g T T') (hf : Function.Injective φ.f) (ag : OwnerMap S I)
    (ag' : OwnerMap S' I) (hag : ∀ y, ag' (φ.f y) = ag y) (G : Group I)
    (hp : T.PerfectGroupRecall ag G) : T'.PerfectGroupRecall ag' G := by
  intro p' q' y hy hp' hq'
  obtain ⟨x, rfl, hx⟩ := h.back_label_of p' hp'
  obtain ⟨x₂, e₂, hx₂⟩ := h.back_label_of q' hq'
  have hxx : x₂ = x := hf e₂
  rw [hxx] at hx₂
  rw [h.gHist_back ag ag' hag G p', h.gHist_back ag ag' hag G q',
    hp _ _ x (hag x ▸ hy) hx hx₂]

theorem TIso.pgr_bwd (h : TIso φ g T T') (hf : Function.Injective φ.f) (ag : OwnerMap S I)
    (ag' : OwnerMap S' I) (hag : ∀ y, ag' (φ.f y) = ag y) (G : Group I)
    (hp : T'.PerfectGroupRecall ag' G) : T.PerfectGroupRecall ag G := by
  intro p q x hx hpx hqx
  obtain ⟨p', rfl⟩ := h.back_surj p
  obtain ⟨q', rfl⟩ := h.back_surj q
  have e := hp p' q' (φ.f x) ((hag x).symm ▸ hx) (h.label_back p' hpx) (h.label_back q' hqx)
  rw [h.gHist_back ag ag' hag G p', h.gHist_back ag ag' hag G q'] at e
  exact List.map_injective_iff.2 (fun a b hab => entry_map_inj φ hf hab) e

end isopgr

theorem NStep.pgr (G : Group I) {c d : NConf ℚ I} (hs : NStep c d) :
    (c.T.PerfectGroupRecall c.ag G → d.T.PerfectGroupRecall d.ag G) ∧
      (d.T.PerfectGroupRecall d.ag G → c.T.PerfectGroupRecall c.ag G) := by
  cases hs with
  | ind S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq =>
    exact ⟨IND.pgr_fwd h ag G hag c3 c4 c5, IND.pgr_bwd h ag G hag c1 c2⟩
  | indf S y' ι ag T T' hT hT' h ε hag c1 c2 c3 c4 c5 q hq hql =>
    exact ⟨IND.pgr_fwd h ag G hag c3 c4 c5, IND.pgr_bwd h ag G hag c1 c2⟩
  | junk S ag ag' T hag ε p b =>
    refine ⟨fun hp p q y hy h1 h2 => ?_, fun hp p q y hy h1 h2 => ?_⟩
    · have hy' : ag y ∈ G := by rw [hag y ⟨p, h1⟩]; exact hy
      rw [← Path.gHist_congr_occ G hag p, ← Path.gHist_congr_occ G hag q]
      exact hp p q y hy' h1 h2
    · have hy' : ag' y ∈ G := by rw [← hag y ⟨p, h1⟩]; exact hy
      rw [Path.gHist_congr_occ G hag p, Path.gHist_congr_occ G hag q]
      exact hp p q y hy' h1 h2
  | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε q b =>
    exact ⟨TIso.pgr_fwd h hf ag ag' hag G, TIso.pgr_bwd h hf ag ag' hag G⟩

theorem NDeriv.pgr (G : Group I) {c d : NConf ℚ I} (hd : NDeriv c d)
    (hp : c.T.PerfectGroupRecall c.ag G) : d.T.PerfectGroupRecall d.ag G := by
  induction hd with
  | refl => exact hp
  | tail _ hs ih =>
    rcases hs with hs | hs
    · exact (hs.pgr G).1 ih
    · exact (hs.pgr G).2 ih

end pgr

namespace RF

/-- the (IND) closure keeps (GSApgr): the orbit maximum for the union is attained where perfect
group recall still holds, and the orbit does not depend on the group -/
theorem indClosure_GSApgr {B : RF ℚ} (hmax : INDHasMax B) (hB : B.GSApgr) : B.indClosure.GSApgr := by
  intro I O _ S ag T hT ε _ G G' hpgr p
  have key : ∀ c : NConf ℚ I, c.T.WF → c.T.PerfectGroupRecall c.ag (G ∪ G') →
      c.val B.indClosure (G ∪ G') ≤ c.val B.indClosure G + c.val B.indClosure G' := by
    intro c hc hpc
    obtain ⟨d, hd, e⟩ := indClosure_attained hmax (G ∪ G') c
    rw [e]
    have hdw := hd.wf hc
    have hdp := NDeriv.pgr (G ∪ G') hd hpc
    have h1 := le_indClosure_val hmax G d
    have h2 := le_indClosure_val hmax G' d
    rw [indClosure_val, indMax_eq_of_deriv G hmax hd, ← indClosure_val] at h1
    rw [indClosure_val, indMax_eq_of_deriv G' hmax hd, ← indClosure_val] at h2
    rcases d with ⟨S₁, ag₁, T₁, ε₁, p₁, b⟩
    have hB' := hB S₁ ag₁ T₁ hdw ε₁ G G' hdp p₁
    cases b
    · exact hB'.1.trans (add_le_add h1 h2)
    · exact hB'.2.trans (add_le_add h1 h2)
  exact ⟨key (NConf.mk S ag T ε p false) hT hpgr, key (NConf.mk S ag T ε p true) hT hpgr⟩

end RF

/-- **odrspuw.tm has (GSApgr)** -/
theorem odrspuw_tm_GSApgr : (odrspuw_tm ℚ).GSApgr := RF.indClosure_GSApgr odrspuw_t_indHasMax odrspuw_t_GSApgr

end Responsibility
