import Responsibility.Results.Variant_odrspuw
import Responsibility.Results.IAT
import Responsibility.Results.IND
import Responsibility.Results.Variant_odrsuw_General
import Responsibility.Results.TreeIso

/-!
# Orbit maxima: axioms by simulation (variants 10 and 10h, part A)

`RF.subself B` (`Results/SubselfBase.lean`) is the greatest value of a base `B` on the orbit
of a configuration under the moves `OrbitStep` (`Results/Subself.lean`).  An axiom of the form
"the value at `c` equals (or is at most) the value at `c'`" holds for the orbit maximum when

* (a) `c'` is reached from `c` by moves, or
* (b) the pair is related by a relation `Rel` that the moves preserve (every move from `c`
  is matched by a derivation from `c'` to a configuration related to the target) and along
  which the base does not decrease (`orbitMaxOf_le_of_sim`).

Results.

* `orbitMaxOf_le_of_sim`: the simulation principle (b).  Renamings (`EqStep.iso`) are simulated
  by the same renaming on the other side (positions correspond along `TIso.back`, labels along
  the label map: `TIso.label_back`, `TIso.back_label_of`).
* (Anon) by (a): renaming agents injectively is an (OwnOnly) move (`RF.subself_Anon`).
* (FIU) by (b), in the strong form `RF.FIUs` (any group, any two decision nodes with one label):
  the relation "same configuration except for the position, both positions carrying the same
  label" is preserved by every move (`FIURel`, `FIURel.sim`).  For the tree moves this uses that
  the back maps keep labels (`Ctx.back_label`, `Ctx.back_labelΦ`) and are onto the positions
  with a label that the move does not consume (`Ctx.back_surj`, `Ctx.back_surjΦ`); a deletion
  (CAM) acts at a complete-information node, whose label is carried by no other node.
  Variant 6 has `FIUs` (`Rf_odrsuw_ownerInfo_congr`), and 6h has variant 6's forward part.
  Hence `odrsuw_h_FIU`, `odrspuw_h_FIU`.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
/-! ### The simulation principle -/

/-- if `Rel` is preserved by the moves (up to derivations on the right) and the base does not
decrease along `Rel`, the orbit maximum does not decrease along `Rel` -/
theorem orbitMaxOf_le_of_sim {B : RF K} (hmax : HasMaxOf B) (Rel : Config K → Config K → Prop)
    (hval : ∀ c c', Rel c c' → c.T.WF → c.val B ≤ c'.val B)
    (hsim : ∀ c c' d, Rel c c' → c.T.WF → OrbitStep c d → ∃ d', Deriv c' d' ∧ Rel d d')
    {c c' : Config K} (h : Rel c c') (hc : c.T.WF) : orbitMaxOf B c ≤ orbitMaxOf B c' := by
  obtain ⟨d, hd, hx⟩ := (orbitMaxOf_spec hmax c).1
  have key : ∀ d, Deriv c d → ∃ d', Deriv c' d' ∧ Rel d d' := by
    intro d hd
    induction hd with
    | refl => exact ⟨c', Deriv.refl _, h⟩
    | tail hcd hs ih =>
      obtain ⟨e', he', hr⟩ := ih
      obtain ⟨f', hf', hr'⟩ := hsim _ _ _ hr (Deriv.wf hcd hc) hs
      exact ⟨f', he'.trans hf', hr'⟩
  obtain ⟨d', hd', hr⟩ := key d hd
  rw [hx]
  exact (hval _ _ hr (hd.wf hc)).trans (le_orbitMaxOf hmax ⟨d', hd', rfl⟩)

/-! ### (Anon): an (OwnOnly) move -/

namespace RF

variable {B : RF K}

theorem subself_Anon (hmax : HasMaxOf B) : B.subself.Anon := by
  intro I I' O _ _ S ag T _ ε _ G f hf p
  have hm : ∀ y, ag y ∈ G ↔ (f ∘ ag) y ∈ G.image f := fun y => by
    simp only [Function.comp_apply, Finset.mem_image, hf.eq_iff, exists_eq_right]
  exact ⟨orbitMaxOf_eq_of_eqStep hmax (EqStep.own S ag (f ∘ ag) T ε G (G.image f) hm p false),
    orbitMaxOf_eq_of_eqStep hmax (EqStep.own S ag (f ∘ ag) T ε G (G.image f) hm p true)⟩

/-- (FIU), strong form: forward responsibility of any group is the same at any two decision
nodes carrying the same label -/
def FIUs (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (y : S.Y) (p q : Path T),
    p.subtree.label? = some y → q.subtree.label? = some y →
      R.Rf S ag T ε G p = R.Rf S ag T ε G q

theorem FIU_of_FIUs {R : RF K} (h : R.FIUs) : R.FIU :=
  fun S ag T hT ε _ i y p q hp hq _ => h S ag T hT ε {i} y p q hp hq

end RF

theorem odrsuw_FIUs : (odrsuw (ownerInfos K)).FIUs :=
  fun _ ag _ _ ε _ G _ _ _ hp hq => Rf_odrsuw_ownerInfo_congr ag G ε hp hq

theorem odrspuw_FIUs : (odrspuw (ownerInfos K)).FIUs := odrsuw_FIUs

/-! ### Positions with a label -/

section labels
variable {S : Sig} {O : Type}

theorem path_eq_of_countLabel_one {t : GTree S O K} {y : S.Y} (h : t.countLabel y = 1)
    {p q : Path t} (hp : p.subtree.label? = some y) (hq : q.subtree.label? = some y) : p = q := by
  have hp' := (mem_positionsWithLabel y p).2 hp
  have hq' := (mem_positionsWithLabel y q).2 hq
  unfold GTree.countLabel at h
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 h
  rw [ha, List.mem_singleton] at hp' hq'
  rw [hp', hq']

theorem countLabel_ne_zero_of_label {t : GTree S O K} {y : S.Y} {p : Path t}
    (hp : p.subtree.label? = some y) : t.countLabel y ≠ 0 := by
  have hp' := (mem_positionsWithLabel y p).2 hp
  unfold GTree.countLabel
  intro h0
  rw [List.length_eq_zero_iff] at h0
  rw [h0] at hp'
  simp at hp'

theorem exists_label_of_isDecision {t : GTree S O K} (h : t.isDecision = true) :
    ∃ y, t.label? = some y := by
  cases t with
  | decision y _ => exact ⟨y, rfl⟩
  | _ => simp [GTree.isDecision] at h

end labels

/-! ### Labels along renamings -/

section tisoLabels
variable {S S' : Sig} {O O' : Type} {φ : SigHom S S'} {g : O → O'}

theorem TIso.label_back {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T') (q : Path T')
    {x : S.Y} (hx : (h.back q).subtree.label? = some x) : q.subtree.label? = some (φ.f x) := by
  rw [(h.atPos q).label_eq, hx]; rfl

theorem TIso.back_label_of {T : GTree S O K} {T' : GTree S' O' K} (h : TIso φ g T T') (q : Path T')
    {y : S'.Y} (hy : q.subtree.label? = some y) :
    ∃ x, φ.f x = y ∧ (h.back q).subtree.label? = some x := by
  have e := (h.atPos q).label_eq
  rw [hy] at e
  cases hb : (h.back q).subtree.label? with
  | none => rw [hb] at e; cases e
  | some x => rw [hb] at e; exact ⟨x, (Option.some.inj e).symm, rfl⟩

end tisoLabels

/-! ### (FIU) by simulation -/

/-- two forward configurations that differ only in the position, both positions carrying the
same label (or equal configurations) -/
inductive FIURel : Config K → Config K → Prop
  | refl (c : Config K) : FIURel c c
  | mk {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
      [DecidablePred ε] (G : Group I) (y : S.Y) (p q : Path T)
      (hp : p.subtree.label? = some y) (hq : q.subtree.label? = some y) :
      FIURel (Config.mk S ag T ε G p true) (Config.mk S ag T ε G q true)

section INDfacts
variable {S : Sig} {O : Type} {y' : S.Y} {ι : Ix}

theorem IND.bk_here' {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t') :
    IND.bk l .here = .here := by
  cases l; rfl

theorem IND.label_root {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t') :
    t'.label? = some none := by
  cases l; rfl

theorem IND.lab' {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t')
    (q' : Path t') (z : (S.addLabel (.opt ι)).Y) (hz : q'.subtree.label? = some (some z)) :
    (IND.bk l q').subtree.label? = some z := by
  cases l with
  | merge child' other => exact IND.lab q' z hz

theorem IND.loc' {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t')
    (q' : Path t') (hq : q'.subtree.label? = some none) : q' = .here := by
  cases l with
  | merge child' other => exact IND.loc q' hq

theorem IND.surj' {t : GTree (S.addLabel (.opt ι)) O K}
    {t' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K} (l : IND y' ι t t')
    (q : Path t) (z : (S.addLabel (.opt ι)).Y) (hP : z ≠ none ∧ z ≠ some y')
    (hz : q.subtree.label? = some z) :
    ∃ q' : Path t', IND.bk l q' = q ∧ q'.subtree.label? = some (some z) := by
  cases l with
  | merge child' other => exact IND.surj q z hP hz

variable {T : GTree (S.addLabel (.opt ι)) O K}
  {T' : GTree ((S.addLabel (.opt ι)).addLabel (.sum (S.act y') ι)) O K}
  (h : Ctx ((S.addLabel (.opt ι)).addLabelHom _) (Responsibility.IND y' ι) T T')

/-- a decision position outside the merged nodes carries an old label -/
theorem IND.label_some_of_not_local {q : Path T'} (hq : q.subtree.isDecision = true)
    (hql : q ∉ h.localPositions) : ∃ z, q.subtree.label? = some (some z) := by
  obtain ⟨w, hw⟩ := exists_label_of_isDecision hq
  cases w with
  | none =>
    exact absurd (Ctx.mem_localPositions_of_label none (fun _ h => by cases h) h
      (fun l _ q' hq' => IND.loc' l q' hq') q hw) hql
  | some z => exact ⟨z, hw⟩

/-- a position with an old label is not a merged node -/
theorem IND.not_local_of_label {q : Path T'} {z : (S.addLabel (.opt ι)).Y}
    (hq : q.subtree.label? = some (some z)) : q ∉ h.localPositions := by
  intro hl
  obtain ⟨t, t', l, -, e1, -⟩ := Ctx.exists_of_mem_localPositions IND.bk
    (fun l => IND.bk_here' l) h q hl
  rw [e1, IND.label_root l] at hq
  cases hq

end INDfacts

section CAMfacts
variable {S : Sig} {O : Type} {ι : Ix}

theorem CAM.bk_here' {t : GTree S O K} {t' : GTree (S.addLabel ι) O K} (l : CAM ι t t') :
    CAM.bk l .here = .here := by
  cases l; rfl

theorem CAM.label_src {t : GTree S O K} {t' : GTree (S.addLabel ι) O K} (l : CAM ι t t') :
    t.label? = some l.label := by
  cases l; rfl

end CAMfacts

theorem FIURel.val {B : RF K} (hB : B.FIUs) {c c' : Config K} (h : FIURel c c') (hc : c.T.WF) :
    c.val B ≤ c'.val B := by
  cases h with
  | refl => exact le_rfl
  | mk S ag T ε G y p q hp hq => exact (hB S ag T hc ε G y p q hp hq).le

theorem FIURel.sim {c c' d : Config K} (hr : FIURel c c') (hs : OrbitStep c d) :
    ∃ d', Deriv c' d' ∧ FIURel d d' := by
  cases hr with
  | refl => exact ⟨d, Deriv.single hs, FIURel.refl d⟩
  | mk S₀ ag₀ T₀ ε₀ G₀ y p₀ p₂ hp hp₂ =>
    cases hs with
    | eq h =>
      cases h with
      | own S ag ag' T ε G G' hm p b =>
        exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.own _ _ ag' _ _ _ G' hm p₂ true)),
          FIURel.mk _ ag' _ _ G' y _ p₂ hp hp₂⟩
      | igc S ag T hT ε G i i' hi hi' p b =>
        exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.igc _ _ _ hT _ _ i i' hi hi' p₂ true)),
          FIURel.mk _ _ _ _ _ y _ p₂ hp hp₂⟩
      | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
        obtain ⟨z, hz⟩ := IND.label_some_of_not_local h hq hql
        have hzb := Ctx.back_labelΦ IND.bk h (fun l _ q' z hz => IND.lab' l q' z hz) q z hz
        have hyz : y = z := Option.some.inj (hp.symm.trans hzb)
        subst hyz
        by_cases he : p₂ = h.back IND.bk q
        · subst he
          exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.indf _ _ _ _ _ _ hT hT' h _ _ hag
            c1 c2 c3 c4 c5 q hq hql)), FIURel.refl _⟩
        · have hP : y ≠ none ∧ y ≠ some y' := by
            constructor
            · rintro rfl
              exact he (path_eq_of_countLabel_one c1 hp₂ hzb)
            · rintro rfl
              exact he (path_eq_of_countLabel_one c2 hp₂ hzb)
          obtain ⟨q₂, rfl, hq₂⟩ := Ctx.back_surjΦ IND.bk (fun z => z ≠ none ∧ z ≠ some y') h
            (fun l _ q z hP hz => IND.surj' l q z hP hz) p₂ y hP hp₂
          exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.indf _ _ _ _ _ _ hT hT' h _ _ hag
            c1 c2 c3 c4 c5 q₂ (GTree.isDecision_of_label hq₂) (IND.not_local_of_label h hq₂))),
            FIURel.mk _ _ _ _ _ (some y) q q₂ hz hq₂⟩
      | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
        obtain ⟨z, hz⟩ := exists_label_of_isDecision hq
        have hzb := Ctx.back_label IATdec.bk h
          (fun l _ q' y hy => (IATdec.localSpecIM (K := K) ag G₀ ε₀ (fun _ => True)).lab l trivial q' y hy)
          q z hz
        have hyz : y = z := Option.some.inj (hp.symm.trans hzb)
        subst hyz
        obtain ⟨q₂, rfl, hq₂⟩ := Ctx.back_surj IATdec.bk (fun _ => True) h
          (fun l _ q y _ hy => (IATdec.localSpecIM (K := K) ag G₀ ε₀ (fun _ => True)).surj l trivial q y
            trivial hy) p₂ y trivial hp₂
        exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.iatf _ _ _ _ _ _ hT hT' h _ _ c1 q₂
          (GTree.isDecision_of_label hq₂))), FIURel.mk _ _ _ _ _ y q q₂ hz hq₂⟩
      | iatcf S ag T T' hT hT' h ε G q hq =>
        obtain ⟨z, hz⟩ := exists_label_of_isDecision hq
        have hzb := Ctx.back_label IATchn.bk h
          (fun l _ q' y hy => (IATchn.localSpec ag₀ G₀ ε₀ (fun _ => True)).lab l trivial q' y hy)
          q z hz
        have hyz : y = z := Option.some.inj (hp.symm.trans hzb)
        subst hyz
        obtain ⟨q₂, rfl, hq₂⟩ := Ctx.back_surj IATchn.bk (fun _ => True) h
          (fun l _ q y _ hy => (IATchn.localSpec ag₀ G₀ ε₀ (fun _ => True)).surj l trivial q y
            trivial hy) p₂ y trivial hp₂
        exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.iatcf _ _ _ _ hT hT' h _ _ q₂
          (GTree.isDecision_of_label hq₂))), FIURel.mk _ _ _ _ _ y q q₂ hz hq₂⟩
      | reidxf S ag T T' hT hT' h ε G q hq =>
        obtain ⟨z, hz⟩ := exists_label_of_isDecision hq
        have hzb := Ctx.back_label Reindex.bk h
          (fun l _ q' y hy => (Reindex.localSpec ag₀ G₀ ε₀ (fun _ => True)).lab l trivial q' y hy)
          q z hz
        have hyz : y = z := Option.some.inj (hp.symm.trans hzb)
        subst hyz
        obtain ⟨q₂, rfl, hq₂⟩ := Ctx.back_surj Reindex.bk (fun _ => True) h
          (fun l _ q y _ hy => (Reindex.localSpec ag₀ G₀ ε₀ (fun _ => True)).surj l trivial q y
            trivial hy) p₂ y trivial hp₂
        exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.reidxf _ _ _ _ hT hT' h _ _ q₂
          (GTree.isDecision_of_label hq₂))), FIURel.mk _ _ _ _ _ y q q₂ hz hq₂⟩
      | istf S ag T T' hT hT' h hc ε G q hq =>
        obtain ⟨z, hz⟩ := exists_label_of_isDecision hq
        have hzb := Ctx.back_label IST.bk h
          (fun l hl q' y hy => (IST.localSpec ag₀ G₀ ε₀ (fun y => T'.countLabel y ≠ 0)).lab l
            (fun y hy hP => hP (hc _ hl y hy)) q' y hy) q z hz
        have hyz : y = z := Option.some.inj (hp.symm.trans hzb)
        subst hyz
        obtain ⟨q₂, rfl, hq₂⟩ := Ctx.back_surj IST.bk (fun y => T'.countLabel y ≠ 0) h
          (fun l hl q y hP hy => (IST.localSpec ag₀ G₀ ε₀ (fun y => T'.countLabel y ≠ 0)).surj l
            (fun y hy hP => hP (hc _ hl y hy)) q y hP hy) p₂ y (countLabel_ne_zero_of_label hz) hp₂
        exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.istf _ _ _ _ hT hT' h hc _ _ q₂
          (GTree.isDecision_of_label hq₂))), FIURel.mk _ _ _ _ _ y q q₂ hz hq₂⟩
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
        obtain ⟨q₂, rfl⟩ := h.back_surj p₂
        exact ⟨_, Deriv.single (OrbitStep.eq (EqStep.iso _ _ φ hf g _ _ hag _ _ h hT _ _ hε _ q₂
          true)), FIURel.mk _ _ _ _ _ (φ.f y) q q₂ (h.label_back q hp) (h.label_back q₂ hp₂)⟩
    | eq' h =>
      cases h with
      | own S ag ag' T ε G G' hm p b =>
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.own _ ag _ _ _ G _ hm p₂ true)),
          FIURel.mk _ ag _ _ G y _ p₂ hp hp₂⟩
      | igc S ag T hT ε G i i' hi hi' p b =>
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.igc _ ag _ hT _ _ i i' hi hi' p₂ true)),
          FIURel.mk _ ag _ _ _ y _ p₂ hp hp₂⟩
      | indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql =>
        obtain ⟨z, hz⟩ := IND.label_some_of_not_local h hq hql
        have hyz : y = some z := Option.some.inj (hp.symm.trans hz)
        subst hyz
        have lab := fun {t t'} (l : Responsibility.IND y' ι t t') (_ : ⟨t, t', l⟩ ∈ h.locals) q' z hz =>
          IND.lab' (O := _) l q' z hz
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.indf _ _ _ _ _ _ hT hT' h _ _ hag
          c1 c2 c3 c4 c5 p₂ (GTree.isDecision_of_label hp₂) (IND.not_local_of_label h hp₂))),
          FIURel.mk _ _ _ _ _ z _ _ (Ctx.back_labelΦ IND.bk h lab _ z hz)
            (Ctx.back_labelΦ IND.bk h lab p₂ z hp₂)⟩
      | iatf S ι κ ag T T' hT hT' h ε G c1 q hq =>
        have lab := fun {t t'} (l : IATdec ι κ t t') (_ : ⟨t, t', l⟩ ∈ h.locals) q' y hy =>
          (IATdec.localSpecIM (K := K) ag G₀ ε₀ (fun _ => True)).lab l trivial q' y hy
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.iatf _ _ _ _ _ _ hT hT' h _ _ c1 p₂
          (GTree.isDecision_of_label hp₂))), FIURel.mk _ _ _ _ _ y _ _
          (Ctx.back_label IATdec.bk h lab _ y hp) (Ctx.back_label IATdec.bk h lab p₂ y hp₂)⟩
      | iatcf S ag T T' hT hT' h ε G q hq =>
        have lab := fun {t t'} (l : IATchn t t') (_ : ⟨t, t', l⟩ ∈ h.locals) q' y hy =>
          (IATchn.localSpec ag₀ G₀ ε₀ (fun _ => True)).lab l trivial q' y hy
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.iatcf _ _ _ _ hT hT' h _ _ p₂
          (GTree.isDecision_of_label hp₂))), FIURel.mk _ _ _ _ _ y _ _
          (Ctx.back_label IATchn.bk h lab _ y hp) (Ctx.back_label IATchn.bk h lab p₂ y hp₂)⟩
      | reidxf S ag T T' hT hT' h ε G q hq =>
        have lab := fun {t t'} (l : Reindex t t') (_ : ⟨t, t', l⟩ ∈ h.locals) q' y hy =>
          (Reindex.localSpec ag₀ G₀ ε₀ (fun _ => True)).lab l trivial q' y hy
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.reidxf _ _ _ _ hT hT' h _ _ p₂
          (GTree.isDecision_of_label hp₂))), FIURel.mk _ _ _ _ _ y _ _
          (Ctx.back_label Reindex.bk h lab _ y hp) (Ctx.back_label Reindex.bk h lab p₂ y hp₂)⟩
      | istf S ag T T' hT hT' h hc ε G q hq =>
        have lab := fun {t t'} (l : IST t t') (hl : ⟨t, t', l⟩ ∈ h.locals) q' y hy =>
          (IST.localSpec ag₀ G₀ ε₀ (fun y => T₀.countLabel y ≠ 0)).lab l
            (fun y hy hP => hP (hc _ hl y hy)) q' y hy
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.istf _ _ _ _ hT hT' h hc _ _ p₂
          (GTree.isDecision_of_label hp₂))), FIURel.mk _ _ _ _ _ y _ _
          (Ctx.back_label IST.bk h lab _ y hp) (Ctx.back_label IST.bk h lab p₂ y hp₂)⟩
      | iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q b =>
        obtain ⟨x, rfl, hx⟩ := h.back_label_of _ hp
        obtain ⟨x', e, hx'⟩ := h.back_label_of p₂ hp₂
        obtain rfl := hf e
        exact ⟨_, Deriv.single (OrbitStep.eq' (EqStep.iso _ _ φ hf g _ _ hag _ _ h hT _ _ hε _ p₂
          true)), FIURel.mk _ _ _ _ _ _ _ _ hx hx'⟩
    | sub S ag T hT ε G H hH p b =>
      exact ⟨_, Deriv.single (OrbitStep.sub _ _ _ hT _ _ H hH p₂ true),
        FIURel.mk _ _ _ _ H y _ p₂ hp hp₂⟩
    | cam S ι ag y₀ T T' hT hT' h ε G q hl hq hy c1 =>
      have hmem : q ∈ h.localPositions := by rw [hq]; exact List.mem_singleton_self _
      obtain ⟨t, t', l, hlm, -, e2⟩ := Ctx.exists_of_mem_localPositions CAM.bk
        (fun l => CAM.bk_here' l) h q hmem
      have hlab : l.label = y₀ := by
        have := List.mem_map_of_mem (f := fun l : (Σ (t : GTree _ _ K) (t' : GTree _ _ K), CAM ι t t') =>
          l.2.2.label) hlm
        rw [hl, List.mem_singleton] at this
        exact this
      have hb : (h.back CAM.bk q).subtree.label? = some y₀ := by
        rw [e2, CAM.label_src l, hlab]
      have hyz : y = y₀ := Option.some.inj (hp.symm.trans hb)
      subst hyz
      obtain rfl := path_eq_of_countLabel_one c1 hp₂ hb
      exact ⟨_, Deriv.single (OrbitStep.cam _ ι _ y _ T' hT hT' h _ _ q hl hq hy c1),
        FIURel.refl _⟩

theorem FIURel.symm {c c' : Config K} (h : FIURel c c') : FIURel c' c := by
  cases h with
  | refl => exact FIURel.refl _
  | mk S ag T ε G y p q hp hq => exact FIURel.mk S ag T ε G y q p hq hp

namespace RF

variable {B : RF K}

/-- the orbit maximum of a base with (FIU) in the strong form has it -/
theorem subself_FIUs (hmax : HasMaxOf B) (hB : B.FIUs) : B.subself.FIUs := by
  intro I O _ S ag T hT ε _ G y p q hp hq
  show orbitMaxOf B (Config.mk S ag T ε G p true) = orbitMaxOf B (Config.mk S ag T ε G q true)
  have hsim : ∀ c c' d : Config K, FIURel c c' → c.T.WF → OrbitStep c d → ∃ d', Deriv c' d' ∧ FIURel d d' :=
    fun _ _ _ hr _ hs => hr.sim hs
  have hval : ∀ c c' : Config K, FIURel c c' → c.T.WF → c.val B ≤ c'.val B :=
    fun _ _ hr hc => hr.val hB hc
  exact le_antisymm (orbitMaxOf_le_of_sim hmax FIURel hval hsim (FIURel.mk S ag T ε G y p q hp hq) hT)
    (orbitMaxOf_le_of_sim hmax FIURel hval hsim (FIURel.mk S ag T ε G y q p hq hp) hT)

theorem subself_FIU (hmax : HasMaxOf B) (hB : B.FIUs) : B.subself.FIU :=
  FIU_of_FIUs (subself_FIUs hmax hB)

end RF

/-! ### Instances: variants 10 and 10h -/

theorem odrsuw_h_Anon : (odrsuw_h K).Anon := RF.subself_Anon hasMax
theorem odrspuw_h_Anon : (odrspuw_h K).Anon := RF.subself_Anon hasMax_odrspuw
theorem odrsuw_h_FIUs : (odrsuw_h K).FIUs := RF.subself_FIUs hasMax odrsuw_FIUs
theorem odrspuw_h_FIUs : (odrspuw_h K).FIUs := RF.subself_FIUs hasMax_odrspuw odrspuw_FIUs
theorem odrsuw_h_FIU : (odrsuw_h K).FIU := RF.FIU_of_FIUs odrsuw_h_FIUs
theorem odrspuw_h_FIU : (odrspuw_h K).FIU := RF.FIU_of_FIUs odrspuw_h_FIUs

end Responsibility
