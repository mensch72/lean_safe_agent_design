import Responsibility.Results.NURizp

/-!
# (IZP′) for the corrected variants 6, 7 and 8

`Results/NURizp.lean` shows that (IZP′) does not pass to `R.nurCorrect` in general: a removed
zero-probability branch can carry unavoidable responsibility of its own.  Here the missing
property is isolated and proved for variants 6, 7 and 8.

`RF.ZeroDom`: if the labels below a chance step `s₁` of probability zero occur only below
such steps, every outcome below `s₁` is charged at most as much as every outcome below a
sibling step `s₂`, for every agent assignment and group.  Variant 6 has it (`odrsuw_ZeroDom`):
below `s₁` no member of a step's class is reachable, so those steps carry no risk, and every
risk is nonnegative, so the path sum below `s₂` is at least the one below `s₁`.  Variants 7
and 8 are maxima of variant 6 over groups and over fictitious groups, so they inherit it
(`odrsuw_g_ZeroDom`, `odrsuw_i_ZeroDom`).

`RF.nurCorrect_IZP'_of`: (IZP′) and `ZeroDom` give (IZP′) for the correction.  Along the
derivation, every outcome of the old tree that is possible under a strategy is either the
image of a possible outcome of the new tree, with the same value, or lies in a removed
branch; then the derivation supplies a possible outcome of the new tree through the same
chance node whose image dominates it (`IZP.split`).  (IZP′)'s condition makes the labels of a
removed branch occur only in removed branches (`IZP.cover`).  So the unavoidable
responsibility is the same in both trees.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I O : Type} [DecidableEq I] {S : Sig}

/-! ### Zero-probability steps -/

/-- a chance step of probability zero -/
def Step.zeroProb : {t : GTree S O K} → Step t → Prop
  | _, .dec _ => False
  | _, .amb _ => False
  | _, .chn (p := p) j => p j = 0

/-- the path passes a chance step of probability zero -/
def Path.passesZero {t : GTree S O K} (u : Path t) : Prop := ∃ x ∈ u.prefixes, x.2.zeroProb

/-- the labels below the step `s` at `v` occur in `T` only below chance steps of probability
zero -/
def ZeroLocal (T : GTree S O K) {v : Path T} (s : Step v.subtree) : Prop :=
  ∀ y, Occ y s.target → ∀ u : Path T, u.subtree.label? = some y → u.passesZero

theorem Path.passesZero_cons {t : GTree S O K} (s : Step t) {u : Path s.target}
    (h : u.passesZero) : (Path.cons s u).passesZero :=
  let ⟨x, hx, hz⟩ := h
  ⟨⟨.cons s x.1, x.2⟩, List.mem_cons_of_mem _ (List.mem_map_of_mem hx), hz⟩

theorem Step.isGdec_eq_false_of_zeroProb (ag : OwnerMap S I) (G : Group I) {t : GTree S O K}
    (s : Step t) (h : s.zeroProb) : t.isGdec ag G = false := by
  cases s with
  | dec a => exact h.elim
  | amb i => exact h.elim
  | chn j => rfl

/-- a path through a chance step of probability zero is reachable in no scenario -/
theorem Path.reachable_eq_false_of_passesZero (ag : OwnerMap S I) (G : Group I) (τ : Profile S) :
    ∀ {t : GTree S O K} (r : Res t) (u : Path t), u.passesZero → u.reachable ag G τ r = false
  | _, _, .here, ⟨_, hx, _⟩ => by simp [Path.prefixes] at hx
  | .decision _ _, r, .cons (.dec a) u, ⟨x, hx, hz⟩ => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · exact hz.elim
      · show ((_ : Bool) && u.reachable ag G τ (r a)) = false
        rw [Path.reachable_eq_false_of_passesZero ag G τ (r a) u ⟨x', hx', hz⟩, Bool.and_false]
  | .ambiguity _ _, (i, r), .cons (.amb j) u, ⟨x, hx, hz⟩ => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · exact hz.elim
      · show ((_ : Bool) && u.reachable ag G τ (r j)) = false
        rw [Path.reachable_eq_false_of_passesZero ag G τ (r j) u ⟨x', hx', hz⟩, Bool.and_false]
  | .chance _ p _, r, .cons (.chn j) u, ⟨x, hx, hz⟩ => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · have hz' : p j = 0 := hz
        show (decide (0 < p j) && u.reachable ag G τ (r j)) = false
        simp [hz']
      · show (decide (0 < p j) && u.reachable ag G τ (r j)) = false
        rw [Path.reachable_eq_false_of_passesZero ag G τ (r j) u ⟨x', hx', hz⟩, Bool.and_false]

/-- an outcome position following a given strategy exists in every tree -/
theorem exists_outcome_follows (ag : OwnerMap S I) (G : Group I) (σ : Profile S) :
    ∀ t : GTree S O K, ∃ w : Path t, w.subtree.isOutcome = true ∧ w.follows ag G σ = true
  | .outcome _ => ⟨.here, rfl, rfl⟩
  | .decision y child => by
      obtain ⟨w, hw, hf⟩ := exists_outcome_follows ag G σ (child (σ y))
      refine ⟨.cons (.dec (σ y)) w, hw, ?_⟩
      show ((!decide (ag y ∈ G) || decide (σ y = σ y)) && w.follows ag G σ) = true
      simp [hf]
  | .ambiguity ι child => by
      obtain ⟨w, hw, hf⟩ := exists_outcome_follows ag G σ (child ι.default)
      exact ⟨.cons (.amb ι.default) w, hw, hf⟩
  | .chance ι _ child => by
      obtain ⟨w, hw, hf⟩ := exists_outcome_follows ag G σ (child ι.default)
      exact ⟨.cons (.chn ι.default) w, hw, hf⟩

/-! ### Variant 6: no risk below a zero-probability step -/

theorem Path.subtree_extendPrefix :
    ∀ {t : GTree S O K} (v : Path t) (x : Σ q : Path v.subtree, Step q.subtree),
      (v.extendPrefix x).1.subtree = x.1.subtree
  | _, .here, _ => rfl
  | _, .cons _ v, x => Path.subtree_extendPrefix v x

omit [DecidableEq I] in
theorem ownerInfo_cls_label {T : GTree S O K} (ag : OwnerMap S I) (G : Group I) {p q : Path T}
    (hq : q ∈ (ownerInfo (I := I) (S := S) (O := O) (K := K)).cls T ag G p) {y : S.Y}
    (hy : p.subtree.label? = some y) : q.subtree.label? = some y := by
  simp only [ownerInfo, hy, List.mem_cons] at hq
  rcases hq with rfl | hq
  · exact hy
  · exact (mem_positionsWithLabel y q).1 hq

section risk
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O K}

/-- a step whose label occurs only below zero-probability steps carries no risk -/
theorem riskZ_odrsuw_eq_zero_of_zero (τ : Profile S) (r : Res T) (p : Path T) (s : Step p.subtree)
    (hz : ∀ y, p.subtree.label? = some y → ∀ u : Path T, u.subtree.label? = some y →
      u.passesZero) :
    riskZ_odrsuw ownerInfo ag G ε T τ r p s = 0 := by
  unfold riskZ_odrsuw
  split
  · rename_i y a hs
    have hy := Step.label_of_actAt s hs
    have hnil : ((ownerInfo (I := I) (S := S) (O := O) (K := K)).cls T ag G p).filter
        (fun q => Path.reachable ag G τ r q) = [] := by
      rw [List.filter_eq_nil_iff]
      intro q hq
      rw [Path.reachable_eq_false_of_passesZero ag G τ r q
        (hz y hy q (ownerInfo_cls_label ag G hq hy))]
      simp
    rw [hnil]
    rfl
  · rfl

/-- a path sum after a common prefix: if the terms along `q₁` vanish and those along `q₂` are
nonnegative, `v.append q₁` has the smaller sum -/
theorem pathSum_append_le (Δ : (q : Path T) → Step q.subtree → K) (v : Path T)
    (q₁ q₂ : Path v.subtree)
    (h₁ : ∀ x ∈ q₁.prefixes, (v.extendPrefix x).1.subtree.isGdec ag G = true →
      Δ (v.extendPrefix x).1 (v.extendPrefix x).2 = 0)
    (h₂ : ∀ x ∈ q₂.prefixes, (v.extendPrefix x).1.subtree.isGdec ag G = true →
      0 ≤ Δ (v.extendPrefix x).1 (v.extendPrefix x).2) :
    pathSum ag G T Δ (v.append q₁) ≤ pathSum ag G T Δ (v.append q₂) := by
  have e₁ : (q₁.prefixes.map fun x => if (v.extendPrefix x).1.subtree.isGdec ag G then
      Δ (v.extendPrefix x).1 (v.extendPrefix x).2 else 0).sum = 0 := by
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    split
    · exact h₁ x hx ‹_›
    · rfl
  have e₂ : 0 ≤ (q₂.prefixes.map fun x => if (v.extendPrefix x).1.subtree.isGdec ag G then
      Δ (v.extendPrefix x).1 (v.extendPrefix x).2 else 0).sum := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    split
    · exact h₂ x hx ‹_›
    · exact le_rfl
  rw [pathSum_append, pathSum_append, e₁]
  linarith

/-- variant 6 charges an outcome below a zero-probability step whose labels are local at most
as much as any outcome below a sibling step -/
theorem Rb_odrsuw_zeroDom (v : Path T) (s₁ s₂ : Step v.subtree) (w₁ : Path s₁.target)
    (w₂ : Path s₂.target) (hz : s₁.zeroProb) (hloc : ZeroLocal T s₁) :
    Rb_odrsuw ownerInfo ag G ε T (v.append (.cons s₁ w₁)) ≤
      Rb_odrsuw ownerInfo ag G ε T (v.append (.cons s₂ w₂)) := by
  unfold Rb_odrsuw
  refine pmax_mono fun τ => rmax_mono fun r => ?_
  refine pathSum_append_le ag G _ v _ _ (fun x hx hg => ?_)
    fun x _ _ => riskZ_odrsuw_nonneg ownerInfo ag G ε τ r _ _
  have hx' : x = ⟨.here, s₁⟩ ∨ ∃ x' ∈ w₁.prefixes, x = ⟨.cons s₁ x'.1, x'.2⟩ := by
    rcases List.mem_cons.1 hx with h | h
    · exact .inl h
    · obtain ⟨x', hx', e⟩ := List.mem_map.1 h
      exact .inr ⟨x', hx', e.symm⟩
  rcases hx' with rfl | ⟨x', -, rfl⟩
  · exfalso
    rw [Path.subtree_extendPrefix] at hg
    have h0 := Step.isGdec_eq_false_of_zeroProb ag G s₁ hz
    exact Bool.noConfusion (h0.symm.trans hg)
  · refine riskZ_odrsuw_eq_zero_of_zero ag G ε τ r _ _ fun y hy u hu => ?_
    rw [Path.subtree_extendPrefix] at hy
    exact hloc y ⟨x'.1, hy⟩ u hu

end risk

/-! ### The domination property and the closures -/

namespace RF

/-- outcomes below a zero-probability step with local labels are dominated by the outcomes
below any sibling step, for every agent assignment and group -/
def ZeroDom (R : RF K) : Prop :=
  ∀ {O : Type} (S : Sig) {T : GTree S O K} (v : Path T) (s₁ s₂ : Step v.subtree)
    (w₁ : Path s₁.target) (w₂ : Path s₂.target), s₁.zeroProb → ZeroLocal T s₁ →
    ∀ {I : Type} [DecidableEq I] (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε] (G : Group I),
      R.Rb S ag T ε G (v.append (.cons s₁ w₁)) ≤ R.Rb S ag T ε G (v.append (.cons s₂ w₂))

theorem labelClosure_ZeroDom (R : RF K) (hR : R.ZeroDom) : R.labelClosure.ZeroDom := by
  intro O S T v s₁ s₂ w₁ w₂ hz hloc I _ ag ε _ G
  exact R.labelClosure_Rb_le ag T ε fun M hM =>
    (hR S v s₁ s₂ w₁ w₂ hz hloc (agFict ag M) ε {none}).trans (R.le_labelClosure_Rb ag T ε hM _)

end RF

theorem odrsuw_ZeroDom : (odrsuw (ownerInfos K)).ZeroDom :=
  fun _ _ v s₁ s₂ w₁ w₂ hz hloc _ _ ag ε _ G => Rb_odrsuw_zeroDom ag G ε v s₁ s₂ w₁ w₂ hz hloc

theorem odrsuw_g_ZeroDom : (odrsuw_g (ownerInfos K)).ZeroDom := by
  intro O S T v s₁ s₂ w₁ w₂ hz hloc I _ ag ε _ G
  show Rb_odrsuw_g ownerInfo ag G ε T _ ≤ Rb_odrsuw_g ownerInfo ag G ε T _
  exact Rb_odrsuw_g_le ownerInfo ag ε T fun H hH =>
    (Rb_odrsuw_zeroDom ag H ε v s₁ s₂ w₁ w₂ hz hloc).trans (Rb_odrsuw_le_Rb_odrsuw_g ownerInfo ag ε T hH _)

theorem odrsuw_i_ZeroDom : (odrsuw_i K).ZeroDom := RF.labelClosure_ZeroDom _ odrsuw_ZeroDom

/-! ### Derivations of (IZP) -/

section izp
variable (ag : OwnerMap S I) (G : Group I) (σ : Profile S)

theorem IZP.back_isOutcome :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) IZP T T') (q' : Path T'),
      (h.back IZP.bk q').subtree.isOutcome = q'.subtree.isOutcome
  | _, _, .outcome _, .here => rfl
  | _, _, .here l, q' => by
      cases l with
      | zero ι p child h0 =>
        cases q' with
        | here => rfl
        | cons s q => cases s with | chn i => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ hc, .cons (.dec b) q' => IZP.back_isOutcome (hc b) q'
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ hc, .cons (.amb i) q' => IZP.back_isOutcome (hc i) q'
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ hc, .cons (.chn i) q' => IZP.back_isOutcome (hc i) q'

theorem IZP.back_label :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) IZP T T') (q' : Path T'),
      (h.back IZP.bk q').subtree.label? = q'.subtree.label?
  | _, _, .outcome _, .here => rfl
  | _, _, .here l, q' => by
      cases l with
      | zero ι p child h0 =>
        cases q' with
        | here => rfl
        | cons s q => cases s with | chn i => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ hc, .cons (.dec b) q' => IZP.back_label (hc b) q'
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ hc, .cons (.amb i) q' => IZP.back_label (hc i) q'
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ hc, .cons (.chn i) q' => IZP.back_label (hc i) q'

theorem IZP.back_follows :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) IZP T T') (q' : Path T'),
      (h.back IZP.bk q').follows ag G σ = q'.follows ag G σ
  | _, _, .outcome _, .here => rfl
  | _, _, .here l, q' => by
      cases l with
      | zero ι p child h0 =>
        cases q' with
        | here => rfl
        | cons s q => cases s with | chn i => rfl
  | _, _, .decision _ _, .here => rfl
  | _, _, .decision _ hc, .cons (.dec b) q' => congrArg (and _) (IZP.back_follows (hc b) q')
  | _, _, .ambiguity _ _, .here => rfl
  | _, _, .ambiguity _ hc, .cons (.amb i) q' => IZP.back_follows (hc i) q'
  | _, _, .chance _ _ _, .here => rfl
  | _, _, .chance _ _ hc, .cons (.chn i) q' => IZP.back_follows (hc i) q'

/-- every position of the old tree is the image of a position of the new one or lies below a
zero-probability step -/
theorem IZP.cover :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) IZP T T') (u : Path T),
      (∃ u' : Path T', h.back IZP.bk u' = u) ∨ u.passesZero
  | _, _, .outcome _, .here => .inl ⟨.here, rfl⟩
  | _, _, .here l, u => by
      cases l with
      | zero ι p child h0 =>
        cases u with
        | here => exact .inl ⟨.here, rfl⟩
        | cons s u =>
          cases s with
          | chn j =>
            cases j with
            | none => exact .inr ⟨⟨.here, .chn none⟩, List.mem_cons_self, h0⟩
            | some i => exact .inl ⟨.cons (.chn i) u, rfl⟩
  | _, _, .decision _ _, .here => .inl ⟨.here, rfl⟩
  | _, _, .decision _ hc, .cons (.dec a) u =>
      (IZP.cover (hc a) u).elim (fun ⟨u', hu'⟩ => .inl ⟨.cons (.dec a) u', congrArg _ hu'⟩)
        fun hz => .inr (Path.passesZero_cons _ hz)
  | _, _, .ambiguity _ _, .here => .inl ⟨.here, rfl⟩
  | _, _, .ambiguity _ hc, .cons (.amb i) u =>
      (IZP.cover (hc i) u).elim (fun ⟨u', hu'⟩ => .inl ⟨.cons (.amb i) u', congrArg _ hu'⟩)
        fun hz => .inr (Path.passesZero_cons _ hz)
  | _, _, .chance _ _ _, .here => .inl ⟨.here, rfl⟩
  | _, _, .chance _ _ hc, .cons (.chn i) u =>
      (IZP.cover (hc i) u).elim (fun ⟨u', hu'⟩ => .inl ⟨.cons (.chn i) u', congrArg _ hu'⟩)
        fun hz => .inr (Path.passesZero_cons _ hz)

/-- an outcome of the old tree possible under `σ` is the image of one of the new tree, or it
lies below a removed zero-probability step and the image of a possible outcome of the new
tree leaves the same chance node through a kept step -/
theorem IZP.split :
    ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) IZP T T') (q : Path T),
      q.subtree.isOutcome = true → q.follows ag G σ = true →
      (∃ q' : Path T', h.back IZP.bk q' = q ∧ q'.follows ag G σ = true) ∨
      ∃ q' : Path T', q'.subtree.isOutcome = true ∧ q'.follows ag G σ = true ∧
        ∃ (v : Path T) (s₁ s₂ : Step v.subtree) (w₁ : Path s₁.target) (w₂ : Path s₂.target),
          s₁.zeroProb ∧ (∃ l ∈ h.locals, l.2.2.removed = s₁.target) ∧
          q = v.append (.cons s₁ w₁) ∧ h.back IZP.bk q' = v.append (.cons s₂ w₂)
  | _, _, .outcome _, .here, _, _ => .inl ⟨.here, rfl, rfl⟩
  | _, _, .here l, q, hq, hf => by
      cases l with
      | zero ι p child h0 =>
        cases q with
        | here => exact Bool.noConfusion hq
        | cons s w₁ =>
          cases s with
          | chn j =>
            cases j with
            | none =>
              obtain ⟨w₂, hw₂, hf₂⟩ := exists_outcome_follows ag G σ (child (some ι.default))
              refine .inr ⟨.cons (.chn ι.default) w₂, hw₂, hf₂, .here, .chn none,
                .chn (some ι.default), w₁, w₂, h0, ⟨_, List.mem_cons_self, rfl⟩, rfl, rfl⟩
            | some i => exact .inl ⟨.cons (.chn i) w₁, rfl, hf⟩
  | _, _, .decision _ _, .here, hq, _ => Bool.noConfusion hq
  | _, _, .decision y hc, .cons (.dec a) q, hq, hf => by
      have hf' : q.follows ag G σ = true := ((Bool.and_eq_true _ _).mp hf).2
      have hm : ∀ l ∈ (hc a).locals, l ∈ (Ctx.decision (φ := SigHom.id S) (L := IZP) y hc).locals :=
        fun l hl => List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hl⟩
      rcases IZP.split (hc a) q hq hf' with ⟨q', hq', hf₂⟩ | ⟨q', ho, hf₂, v, s₁, s₂, w₁, w₂, hz, hl, rfl, hb⟩
      · refine .inl ⟨.cons (.dec a) q', congrArg _ hq', ?_⟩
        show ((!decide (ag y ∈ G) || decide (a = σ y)) && q'.follows ag G σ) = true
        rw [hf₂, Bool.and_true]
        exact ((Bool.and_eq_true _ _).mp hf).1
      · refine .inr ⟨.cons (.dec a) q', ho, ?_, .cons (.dec a) v, s₁, s₂, w₁, w₂, hz,
          (let ⟨l, hl', he⟩ := hl; ⟨l, hm l hl', he⟩), rfl, congrArg _ hb⟩
        show ((!decide (ag y ∈ G) || decide (a = σ y)) && q'.follows ag G σ) = true
        rw [hf₂, Bool.and_true]
        exact ((Bool.and_eq_true _ _).mp hf).1
  | _, _, .ambiguity _ _, .here, hq, _ => Bool.noConfusion hq
  | _, _, .ambiguity ι hc, .cons (.amb i) q, hq, hf => by
      have hm : ∀ l ∈ (hc i).locals, l ∈ (Ctx.ambiguity (φ := SigHom.id S) (L := IZP) ι hc).locals :=
        fun l hl => List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩
      rcases IZP.split (hc i) q hq hf with ⟨q', hq', hf₂⟩ | ⟨q', ho, hf₂, v, s₁, s₂, w₁, w₂, hz, hl, rfl, hb⟩
      · exact .inl ⟨.cons (.amb i) q', congrArg _ hq', hf₂⟩
      · exact .inr ⟨.cons (.amb i) q', ho, hf₂, .cons (.amb i) v, s₁, s₂, w₁, w₂, hz,
          (let ⟨l, hl', he⟩ := hl; ⟨l, hm l hl', he⟩), rfl, congrArg _ hb⟩
  | _, _, .chance _ _ _, .here, hq, _ => Bool.noConfusion hq
  | _, _, .chance ι p hc, .cons (.chn i) q, hq, hf => by
      have hm : ∀ l ∈ (hc i).locals, l ∈ (Ctx.chance (φ := SigHom.id S) (L := IZP) ι p hc).locals :=
        fun l hl => List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩
      rcases IZP.split (hc i) q hq hf with ⟨q', hq', hf₂⟩ | ⟨q', ho, hf₂, v, s₁, s₂, w₁, w₂, hz, hl, rfl, hb⟩
      · exact .inl ⟨.cons (.chn i) q', congrArg _ hq', hf₂⟩
      · exact .inr ⟨.cons (.chn i) q', ho, hf₂, .cons (.chn i) v, s₁, s₂, w₁, w₂, hz,
          (let ⟨l, hl', he⟩ := hl; ⟨l, hm l hl', he⟩), rfl, congrArg _ hb⟩

end izp

/-! ### The transfer -/

namespace RF

theorem nurCorrect_IZP'_of (R : RF K) (hR : R.IZP') (hD : R.ZeroDom) : R.nurCorrect.IZP' := by
  intro I O _ S ag T T' hT hT' h ε _ G hcond q
  -- the labels of a removed branch occur only below zero-probability steps
  have hloc : ∀ l ∈ h.locals, ∀ y, Occ y l.2.2.removed → ∀ u : Path T,
      u.subtree.label? = some y → u.passesZero := by
    intro l hl y hy u hu
    rcases IZP.cover h u with ⟨u', rfl⟩ | hp
    · exfalso
      exact (occ_iff_countLabel_ne_zero y T').1 ⟨u', (IZP.back_label h u').symm.trans hu⟩
        (hcond l hl y ((occ_iff_countLabel_ne_zero y _).1 hy))
    · exact hp
  have hval : ∀ q' : Path T', q'.subtree.isOutcome = true →
      R.Rb S ag T' ε G q' = R.Rb S ag T ε G (h.back IZP.bk q') :=
    fun q' hq' => (hR S ag hT hT' h ε G hcond q').1 hq'
  have hne : ∀ {t : GTree S O K} (σ : Profile S), possibleOutcomes ag G t σ ≠ [] := fun σ => by
    obtain ⟨w, hw, hf⟩ := (exists_outcome_follows (K := K)) ag G σ _
    exact List.ne_nil_of_mem (mem_possibleOutcomes hw hf)
  have hu : R.unavoidable ag T' ε G = R.unavoidable ag T ε G := by
    unfold RF.unavoidable
    refine pmin_congr fun σ => le_antisymm ?_ ?_
    · refine lmax_le _ (hne σ) fun q' hq' => ?_
      rw [mem_possibleOutcomes_iff] at hq'
      rw [hval q' hq'.1]
      refine le_lmax _ (mem_possibleOutcomes ?_ ?_)
      · rw [IZP.back_isOutcome]
        exact hq'.1
      · rw [IZP.back_follows]
        exact hq'.2
    · refine lmax_le _ (hne σ) fun q hq => ?_
      rw [mem_possibleOutcomes_iff] at hq
      rcases IZP.split ag G σ h q hq.1 hq.2 with ⟨q', rfl, hf'⟩ |
          ⟨q', ho, hf', v, s₁, s₂, w₁, w₂, hz, ⟨l, hl, he⟩, rfl, hb⟩
      · have ho : q'.subtree.isOutcome = true := by
          rw [← IZP.back_isOutcome h q']
          exact hq.1
        rw [← hval q' ho]
        exact le_lmax _ (mem_possibleOutcomes ho hf')
      · have hle := hD S v s₁ s₂ w₁ w₂ hz
          (fun y hy u hu => hloc l hl y (he ▸ hy) u hu) ag ε G
        rw [← hb, ← hval q' ho] at hle
        exact hle.trans (le_lmax _ (mem_possibleOutcomes ho hf'))
  refine ⟨fun hq => ?_, fun hq => (hR S ag hT hT' h ε G hcond q).2 hq⟩
  rw [nurCorrect_Rb, nurCorrect_Rb, hu, (hR S ag hT hT' h ε G hcond q).1 hq]

end RF

/-! ### The corrected variants -/

theorem odrsuw_c_IZP' : (odrsuw (ownerInfos K)).nurCorrect.IZP' :=
  RF.nurCorrect_IZP'_of _ odrsuw_IZP' odrsuw_ZeroDom
theorem odrsuw_gc_IZP' : (odrsuw_gc ℚ).IZP' := RF.nurCorrect_IZP'_of _ odrsuw_g_IZP' odrsuw_g_ZeroDom
theorem odrsuw_ic_IZP' : (odrsuw_i K).nurCorrect.IZP' := RF.nurCorrect_IZP'_of _ odrsuw_i_IZP' odrsuw_i_ZeroDom

theorem odrsuw_c_IZP'c : (odrsuw (ownerInfos K)).nurCorrect.IZP'c :=
  RF.IZP'c_of odrsuw_c_IZP' (RF.nurCorrect_IST _ odrsuw_IST)
theorem odrsuw_gc_IZP'c : (odrsuw_gc ℚ).IZP'c := RF.IZP'c_of odrsuw_gc_IZP' odrsuw_gc_IST
theorem odrsuw_ic_IZP'c : (odrsuw_i K).nurCorrect.IZP'c := RF.IZP'c_of odrsuw_ic_IZP' (RF.nurCorrect_IST _ odrsuw_i_IST)

/-- the domination property is not automatic: variant 1 has (IZP′), its correction does not -/
theorem lbods_not_ZeroDom : ¬ (lbods ℚ).ZeroDom := fun hD =>
  lbods_nurCorrect_not_IZP' (RF.nurCorrect_IZP'_of _ lbods_IZP' hD)

end Responsibility
