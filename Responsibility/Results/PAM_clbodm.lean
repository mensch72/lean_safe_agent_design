import Responsibility.Results.AddLabel

/-!
# (PAM) for variant 0

Removing a non-taken action of a past complete-information decision node of the group does
not increase `R_b^0`.  `R_b^0` is `1` iff some decision of the group along the path flips
the event from uncertain to certain.  Removing a branch can only make nodes certain, so a
flip of the new tree at or below the rewritten node is a flip of the old tree, and a flip at
an ancestor whose old successor was not certain forces a flip at the rewritten node itself
in the old tree: its remaining successors are certain (they are certain in the new tree) and
it is not (the removed branch contains an outcome outside the event).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {ι : Ix}

section flips
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]

/-- some decision of the group along the path flips the event from uncertain to certain:
the condition of `Rb_clbodm`, in recursive form -/
def flips : {t : GTree S O K} → Path t → Bool
  | _, .here => false
  | t, .cons s p => (t.isGdec ag G && s.target.certain ε && !t.certain ε) || flips p

theorem prefixes_any_eq_flips : ∀ {t : GTree S O K} (p : Path t),
    (p.prefixes.any fun x =>
      x.1.subtree.isGdec ag G && x.2.target.certain ε && !x.1.subtree.certain ε) = flips ag G ε p
  | _, .here => rfl
  | _, .cons s p => by
      rw [Path.prefixes, List.any_cons, List.any_map, flips]
      exact congrArg _ (prefixes_any_eq_flips p)

theorem Rb_clbodm_eq_flips {T : GTree S O K} (p : Path T) :
    Rb_clbodm ag G ε T p = if flips ag G ε p then 1 else 0 := by
  unfold Rb_clbodm
  rw [prefixes_any_eq_flips]

end flips

section relabel
variable {ag : OwnerMap S I} {ag' : (S.addLabel ι).Y → I} {G : Group I} {ε : Event O}
  [DecidablePred ε]

theorem GTree.isGdec_relabelA (hag : ∀ y, ag' (some y) = ag y) (t : GTree S O K) :
    (t.relabel (S.addLabelHom ι)).isGdec ag' G = t.isGdec ag G := by
  cases t <;> simp [GTree.relabel, GTree.isGdec, Sig.addLabelHom, hag]

theorem flips_relabelA (hag : ∀ y, ag' (some y) = ag y) :
    ∀ {t : GTree S O K} (q : Path (t.relabel (S.addLabelHom ι))),
      flips ag' G ε q = flips ag G ε (q.relabelBack (S.addLabelHom ι))
  | .outcome _, .here => rfl
  | .decision _ _, .here => rfl
  | .ambiguity _ _, .here => rfl
  | .chance _ _ _, .here => rfl
  | .decision y child, .cons (.dec b) q => by
      show _ = flips ag G ε (Path.cons (t := .decision y child) (.dec ((S.addLabelHom ι).actBack b))
        (q.relabelBack (S.addLabelHom ι)))
      simp only [flips, Step.target, flips_relabelA hag q, GTree.isGdec_relabelA hag,
        GTree.certain_relabelA]
  | .ambiguity κ child, .cons (.amb i) q => by
      show _ = flips ag G ε (Path.cons (t := .ambiguity κ child) (.amb i) (q.relabelBack (S.addLabelHom ι)))
      simp only [flips, Step.target, flips_relabelA hag q, GTree.isGdec_relabelA hag,
        GTree.certain_relabelA]
  | .chance κ p child, .cons (.chn i) q => by
      show _ = flips ag G ε (Path.cons (t := .chance κ p child) (.chn i) (q.relabelBack (S.addLabelHom ι)))
      simp only [flips, Step.target, flips_relabelA hag q, GTree.isGdec_relabelA hag,
        GTree.certain_relabelA]

end relabel

/-- a derivation without local positions has no local rewrites -/
theorem Ctx.locals_eq_nil {S' : Sig} {φ : SigHom S S'} {L : GTree S O K → GTree S' O K → Type} :
    ∀ {T : GTree S O K} {T' : GTree S' O K} (h : Ctx φ L T T'), h.localPositions = [] → h.locals = []
  | _, _, .outcome _, _ => rfl
  | _, _, .here _, h => by simp [Ctx.localPositions] at h
  | _, _, .decision y hc, h => by
      simp only [Ctx.localPositions, Ctx.locals, List.flatMap_eq_nil_iff] at h ⊢
      exact fun b hb => Ctx.locals_eq_nil (hc b) (List.map_eq_nil_iff.1 (h b hb))
  | _, _, .ambiguity κ hc, h => by
      simp only [Ctx.localPositions, Ctx.locals, List.flatMap_eq_nil_iff] at h ⊢
      exact fun i hi => Ctx.locals_eq_nil (hc i) (List.map_eq_nil_iff.1 (h i hi))
  | _, _, .chance κ p hc, h => by
      simp only [Ctx.localPositions, Ctx.locals, List.flatMap_eq_nil_iff] at h ⊢
      exact fun i hi => Ctx.locals_eq_nil (hc i) (List.map_eq_nil_iff.1 (h i hi))

theorem Path.cons_append {t : GTree S O K} (s : Step t) (p : Path s.target)
    (q : Path (Path.cons s p).subtree) : (Path.cons s p).append q = Path.cons s (p.append q) := rfl

section CAM
variable {ag : OwnerMap S I} {ag' : (S.addLabel ι).Y → I} {G : Group I} (ε : Event O)
  [DecidablePred ε]

/-- removing branches can only make nodes certain -/
theorem CAM.certain_imp : ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K},
    Ctx (S.addLabelHom ι) (CAM ι) T T' → T.certain ε = true → T'.certain ε = true
  | _, _, .outcome _, h => h
  | _, _, .here (.remove y e child), h => by
      simp only [GTree.certain, List.all_eq_true] at h ⊢
      intro i _
      rw [GTree.certain_relabelA]
      exact h _ (Ix.mem_elems _ _)
  | _, _, .decision y hc, h => by
      simp only [GTree.certain, List.all_eq_true] at h ⊢
      exact fun b _ => CAM.certain_imp (hc b) (h _ (Ix.mem_elems _ _))
  | _, _, .ambiguity κ hc, h => by
      simp only [GTree.certain, List.all_eq_true] at h ⊢
      exact fun i _ => CAM.certain_imp (hc i) (h _ (Ix.mem_elems _ _))
  | _, _, .chance κ p hc, h => by
      simp only [GTree.certain, List.all_eq_true] at h ⊢
      exact fun i _ => CAM.certain_imp (hc i) (h _ (Ix.mem_elems _ _))

/-- a node of the old tree whose branch contains no rewrite is certain iff its copy is -/
theorem CAM.certain_of_nil {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (hnil : h.localPositions = []) (hwf : T.WF) :
    T.certain ε = T'.certain ε :=
  Ctx.certainΦ_eq ε h (fun _ hl => absurd hl (by rw [Ctx.locals_eq_nil h hnil]; exact List.not_mem_nil)) hwf

/-- the main transfer: a flip of the new tree along a path through the rewritten node is
matched by a flip of the old tree along the corresponding path; and if the new tree is
certain while the old one is not, the old tree has a flip along that path -/
theorem CAM.flips_back (hag : ∀ y, ag' (some y) = ag y) :
    ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
      (∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals → ag l.label ∈ G) →
      T.WF → ∀ p' : Path T', p'.subtree.isOutcome = true →
      (∀ q ∈ h.localPositions, ∃ r, p' = q.append r) →
      (flips ag' G ε p' = true → flips ag G ε (h.back CAM.bk p') = true) ∧
        (T'.certain ε = true → T.certain ε = false → flips ag G ε (h.back CAM.bk p') = true)
  | _, _, .outcome _, _, _, .here, _, _ =>
      ⟨fun h => absurd h Bool.false_ne_true, fun h1 h2 => by
        simp only [GTree.certain] at h1 h2
        rw [h1] at h2
        cases h2⟩
  | _, _, .here (.remove y e child), hG, _, .here, hp, _ => by cases hp
  | _, _, .here (.remove y e child), hG, _, .cons (.dec i) r', _, _ => by
      have hy : ag y ∈ G := hG (.remove y e child) List.mem_cons_self
      have hroot : (GTree.decision y child).isGdec ag G = true := decide_eq_true hy
      have hchild : ((child (e.symm (some i))).relabel (S.addLabelHom ι)).certain ε
          = (child (e.symm (some i))).certain ε := GTree.certain_relabelA ε _
      have hT : (GTree.decision y child).certain ε = true →
          (GTree.decision (S := S.addLabel ι) none fun i =>
            (child (e.symm (some i))).relabel (S.addLabelHom ι)).certain ε = true :=
        CAM.certain_imp ε (.here (.remove y e child))
      constructor
      · intro hf
        simp only [flips, Step.target, Ctx.back, CAM.bk, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_eq_eq_not, Bool.not_true] at hf ⊢
        rcases hf with ⟨⟨-, h2⟩, h3⟩ | h4
        · refine Or.inl ⟨⟨hroot, hchild ▸ h2⟩, ?_⟩
          cases hc : (GTree.decision y child).certain ε
          · rfl
          · exact absurd (hT hc) (by rw [h3]; exact Bool.false_ne_true)
        · exact Or.inr ((flips_relabelA (t := child (e.symm (some i))) hag r').symm.trans h4)
      · intro h1 h2
        simp only [flips, Step.target, Ctx.back, CAM.bk, Bool.or_eq_true, Bool.and_eq_true,
          Bool.not_eq_eq_eq_not, Bool.not_true]
        refine Or.inl ⟨⟨hroot, ?_⟩, h2⟩
        rw [← hchild]
        exact GTree.certain_decision_imp (S := S.addLabel ι) ε none _ i h1
  | _, _, .decision y hc, hG, hwf, .here, hp, _ => by cases hp
  | _, _, @Ctx.decision _ _ _ _ _ _ y child child' hc, hG, hwf, .cons (.dec b) p'', hp, hall => by
      have hall_b : ∀ q ∈ (hc b).localPositions, ∃ r, p'' = q.append r := by
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.dec b) q)
          (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans
          (Path.cons_append (t := .decision ((S.addLabelHom ι).f y) child') (.dec b) q r)
        exact ⟨r, eq_of_heq (Path.cons.inj hr').2⟩
      have hnil : ∀ b₁, b₁ ≠ b → (hc b₁).localPositions = [] := by
        intro b₁ hb₁
        rw [List.eq_nil_iff_forall_not_mem]
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.dec b₁) q)
          (List.mem_flatMap.2 ⟨b₁, Ix.mem_elems _ b₁, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans
          (Path.cons_append (t := .decision ((S.addLabelHom ι).f y) child') (.dec b₁) q r)
        have := (Path.cons.inj hr').1
        injection this with _ _ hb
        exact hb₁ hb.symm
      have ih := CAM.flips_back hag (hc b)
        (fun l hl => hG l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩)) (hwf.decision b) p'' hp hall_b
      have hcert : (GTree.decision y child).certain ε = true →
          (GTree.decision ((S.addLabelHom ι).f y) child').certain ε = true :=
        CAM.certain_imp ε (.decision y hc)
      constructor
      · intro hf
        simp only [flips, Step.target, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, Ctx.back] at hf ⊢
        rcases hf with ⟨⟨h1, h2⟩, h3⟩ | h4
        · have h1' : (GTree.decision y child).isGdec ag G = true := by
            simpa [GTree.isGdec, Sig.addLabelHom, hag] using h1
          have h3' : (GTree.decision y child).certain ε = false := by
            cases hc' : (GTree.decision y child).certain ε
            · rfl
            · exact absurd (hcert hc') (by rw [h3]; exact Bool.false_ne_true)
          cases hb : (child ((S.addLabelHom ι).actBack b)).certain ε
          · exact Or.inr (ih.2 h2 hb)
          · exact Or.inl ⟨⟨h1', rfl⟩, h3'⟩
        · exact Or.inr (ih.1 h4)
      · intro h1 h2
        simp only [flips, Step.target, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
          Bool.not_true, Ctx.back]
        have h2' := h2
        simp only [GTree.certain, List.all_eq_false] at h2'
        obtain ⟨a, -, ha⟩ := h2'
        rw [Bool.not_eq_true] at ha
        have h1a : (child' a).certain ε = true :=
          GTree.certain_decision_imp (S := S.addLabel ι) ε ((S.addLabelHom ι).f y) child' a h1
        by_cases hab : a = b
        · subst hab
          exact Or.inr (ih.2 h1a ha)
        · exfalso
          have := CAM.certain_of_nil ε (hc a) (hnil a hab) (hwf.decision a)
          rw [h1a] at this
          have this' : (child a).certain ε = true := this
          rw [this'] at ha
          cases ha
  | _, _, .ambiguity κ hc, hG, hwf, .here, hp, _ => by cases hp
  | _, _, @Ctx.ambiguity _ _ _ _ _ _ κ child child' hc, hG, hwf, .cons (.amb i) p'', hp, hall => by
      have hall_i : ∀ q ∈ (hc i).localPositions, ∃ r, p'' = q.append r := by
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.amb i) q)
          (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans (Path.cons_append (t := .ambiguity κ child') (.amb i) q r)
        exact ⟨r, eq_of_heq (Path.cons.inj hr').2⟩
      have hnil : ∀ j, j ≠ i → (hc j).localPositions = [] := by
        intro j hj
        rw [List.eq_nil_iff_forall_not_mem]
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.amb j) q)
          (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans (Path.cons_append (t := .ambiguity κ child') (.amb j) q r)
        have := (Path.cons.inj hr').1
        injection this with _ _ hb
        exact hj hb.symm
      have ih := CAM.flips_back hag (hc i)
        (fun l hl => hG l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.ambiguity i) p'' hp hall_i
      constructor
      · intro hf
        simp only [flips, Step.target, GTree.isGdec, Bool.false_and, Bool.false_or, Ctx.back] at hf ⊢
        exact ih.1 hf
      · intro h1 h2
        simp only [flips, Step.target, GTree.isGdec, Bool.false_and, Bool.false_or, Ctx.back]
        have h2' := h2
        simp only [GTree.certain, List.all_eq_false] at h2'
        obtain ⟨j, -, hj⟩ := h2'
        rw [Bool.not_eq_true] at hj
        have h1j : (child' j).certain ε = true := by
          simp only [GTree.certain, List.all_eq_true] at h1
          exact h1 j (Ix.mem_elems _ j)
        by_cases hji : j = i
        · subst hji
          exact ih.2 h1j hj
        · exfalso
          have := CAM.certain_of_nil ε (hc j) (hnil j hji) (hwf.ambiguity j)
          rw [h1j] at this
          rw [this] at hj
          cases hj
  | _, _, .chance κ p hc, hG, hwf, .here, hp, _ => by cases hp
  | _, _, @Ctx.chance _ _ _ _ _ _ κ p child child' hc, hG, hwf, .cons (.chn i) p'', hp, hall => by
      have hall_i : ∀ q ∈ (hc i).localPositions, ∃ r, p'' = q.append r := by
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.chn i) q)
          (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans (Path.cons_append (t := .chance κ p child') (.chn i) q r)
        exact ⟨r, eq_of_heq (Path.cons.inj hr').2⟩
      have hnil : ∀ j, j ≠ i → (hc j).localPositions = [] := by
        intro j hj
        rw [List.eq_nil_iff_forall_not_mem]
        intro q hq
        obtain ⟨r, hr⟩ := hall (.cons (.chn j) q)
          (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, List.mem_map.2 ⟨q, hq, rfl⟩⟩)
        have hr' := hr.trans (Path.cons_append (t := .chance κ p child') (.chn j) q r)
        have := (Path.cons.inj hr').1
        injection this with _ _ _ hb
        exact hj hb.symm
      have ih := CAM.flips_back hag (hc i)
        (fun l hl => hG l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩)) (hwf.chance.2.2 i) p'' hp hall_i
      constructor
      · intro hf
        simp only [flips, Step.target, GTree.isGdec, Bool.false_and, Bool.false_or, Ctx.back] at hf ⊢
        exact ih.1 hf
      · intro h1 h2
        simp only [flips, Step.target, GTree.isGdec, Bool.false_and, Bool.false_or, Ctx.back]
        have h2' := h2
        simp only [GTree.certain, List.all_eq_false] at h2'
        obtain ⟨j, -, hj⟩ := h2'
        rw [Bool.not_eq_true] at hj
        have h1j : (child' j).certain ε = true := by
          simp only [GTree.certain, List.all_eq_true] at h1
          exact h1 j (Ix.mem_elems _ j)
        by_cases hji : j = i
        · subst hji
          exact ih.2 h1j hj
        · exfalso
          have := CAM.certain_of_nil ε (hc j) (hnil j hji) (hwf.chance.2.2 j)
          rw [h1j] at this
          rw [this] at hj
          cases hj

end CAM

/-- (PAM) holds for variant 0 -/
theorem clbodm_PAM : (clbodm K).PAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy hcount r hr
  show Rb_clbodm _ G ε T' (q.append r) ≤ Rb_clbodm ag G ε T (h.back CAM.bk (q.append r))
  rw [Rb_clbodm_eq_flips, Rb_clbodm_eq_flips]
  have key := CAM.flips_back (ag := ag) (ag' := fun z : Option S.Y => z.elim (ag y) ag) (G := G) ε
    (fun _ => rfl) h
    (fun l hl => by
      have hl' := List.mem_map_of_mem (f := fun l : Σ t t', CAM ι t t' => l.2.2.label) hl
      rw [hlab] at hl'
      rw [List.mem_singleton.1 hl']
      exact hy)
    hT (q.append r) (by rw [Path.subtree_append]; exact hr)
    (fun q' hq' => by
      rw [hpos] at hq'
      rw [List.mem_singleton.1 hq']
      exact ⟨r, rfl⟩)
  by_cases hf : flips (fun z : Option S.Y => z.elim (ag y) ag) G ε (q.append r) = true
  · simp only [key.1 hf, hf, ite_true, le_refl]
  · rw [Bool.not_eq_true] at hf
    simp only [hf, Bool.false_eq_true, ite_false]
    split <;> norm_num

end Responsibility
