import Responsibility.Results.RecallPAM
import Responsibility.Results.IND_odrsuw_t
import Responsibility.Results.PastWeightedIND

/-!
# (PAMci) for the atom closures odrsuw.t, eodpsuw.t, PLW.t

`paper_v2/WEAK_FORMS.md` §2; continues `Results/RecallPAM.lean`, which proves (PAMci) for
odrsuw, eodpsuw and PLW.

**The generic transfer** (`RF.atomClosure_PAMci`).  The atom closure of `R` has (PAMci) when
`R` depends on the assignment only through membership at occurring labels (`RF.OccOnly`), has
(PAMci), and has its counterpart for a removal at a node the group does *not* own
(`RF.PAMoutci`, same statement with `ag y ∉ G`).  Given a union of atoms `M'` of the new tree,
a union of atoms `M` of the old tree is built that agrees with `M'` on the labels still present
(the rewritten node's fresh label `none` standing for `y`) and puts a label of the removed
branch into `M` iff some ancestor of the same agent with a present label is in `M'`.  Under
complete information this is a union of atoms (`CAM.nest`: the nesting of the present labels
is unchanged, the removed branch lies below the rewritten node, nesting is transitive and the
ancestors of a node form a chain).  The fictitious group owning `M` either owns the rewritten
node (then (PAMci) of `R` applies) or not (then `RF.PAMoutci` applies).

**The outsiders' case for odrsuw** (`odrsuw_PAMoutci`).  Removing a non-taken action of a node the
group does not own maps every scenario `(τ', ρ')` of the new tree to the scenario
`(CAM.Φ τ', ρ)` of the old tree with the same least attainable likelihoods at all nodes and the
same cut path sums (`CAM.zSum_out`); the new value is a maximum over fewer scenarios.
eodpsuw and PLW follow from odrsuw under complete information.

**Results.** `odrsuw_t_PAMci` (odrsuw.t), `eodpsuw_t_PAMci` (eodpsuw.t), `eodksuw_t_PAMci` (PLW.t); also
`odrsuw_PAMoutci`, `eodpsuw_PAMoutci`, `eodksuw_PAMoutci`.  The capped closures are in
`Results/RecallPAMtCap.lean`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

namespace RecallPAMt

/-! ### Labels and nesting under complete information -/

theorem step_eq_of_mem {t : GTree S O K} (hU : UniqM (fun _ => True) t) {s₁ s₂ : Step t} {z : S.Y}
    (h₁ : z ∈ s₁.target.decLabels) (h₂ : z ∈ s₂.target.decLabels) : s₁ = s₂ := by
  obtain ⟨q₁, hq₁⟩ := GTree.exists_path_of_mem_decLabels h₁
  obtain ⟨q₂, hq₂⟩ := GTree.exists_path_of_mem_decLabels h₂
  have := hU z trivial (.cons s₁ q₁) (.cons s₂ q₂) hq₁ hq₂
  exact (Path.cons.inj this).1

theorem dec_eq {y : S.Y} {child : S.Act y → GTree S O K} (hU : UniqM (fun _ => True) (.decision y child))
    {a b : S.Act y} {z : S.Y} (ha : z ∈ (child a).decLabels) (hb : z ∈ (child b).decLabels) : a = b := by
  have := step_eq_of_mem hU (s₁ := .dec a) (s₂ := .dec b) ha hb
  injection this

theorem amb_eq {κ : Ix} {child : κ.T → GTree S O K} (hU : UniqM (fun _ => True) (.ambiguity κ child))
    {a b : κ.T} {z : S.Y} (ha : z ∈ (child a).decLabels) (hb : z ∈ (child b).decLabels) : a = b := by
  have := step_eq_of_mem hU (s₁ := .amb a) (s₂ := .amb b) ha hb
  injection this

theorem chn_eq {κ : Ix} {p : κ.T → K} {child : κ.T → GTree S O K}
    (hU : UniqM (fun _ => True) (.chance κ p child))
    {a b : κ.T} {z : S.Y} (ha : z ∈ (child a).decLabels) (hb : z ∈ (child b).decLabels) : a = b := by
  have := step_eq_of_mem hU (s₁ := .chn a) (s₂ := .chn b) ha hb
  injection this

theorem not_mem_child {y : S.Y} {child : S.Act y → GTree S O K} (h : (GTree.decision y child).WF)
    (a : S.Act y) : y ∉ (child a).decLabels := fun hy =>
  GTree.countLabel_ne_zero_of_mem_decLabels hy (h.countLabel_child a)

/-- the ancestors of a node form a chain -/
theorem chain : ∀ {t : GTree S O K}, t.WF → UniqM (fun _ => True) t → ∀ {a a' c : S.Y},
    (a, c) ∈ t.nestPairs → (a', c) ∈ t.nestPairs →
      a = a' ∨ (a, a') ∈ t.nestPairs ∨ (a', a) ∈ t.nestPairs
  | .outcome _, _, _, _, _, _, h, _ => by simp [GTree.nestPairs] at h
  | .decision z child, hwf, hU, a, a', c, h1, h2 => by
      rcases GTree.mem_nestPairs_decision.1 h1 with ⟨k, ⟨ha, hc⟩ | h1'⟩ <;>
        rcases GTree.mem_nestPairs_decision.1 h2 with ⟨k', ⟨ha', hc'⟩ | h2'⟩
      · exact Or.inl (ha.trans ha'.symm)
      · subst ha
        exact Or.inr (Or.inl (GTree.mem_nestPairs_decision.2
          ⟨k', Or.inl ⟨rfl, (GTree.mem_decLabels_of_nestPairs h2').1⟩⟩))
      · subst ha'
        exact Or.inr (Or.inr (GTree.mem_nestPairs_decision.2
          ⟨k, Or.inl ⟨rfl, (GTree.mem_decLabels_of_nestPairs h1').1⟩⟩))
      · have hk : k = k' := dec_eq hU (GTree.mem_decLabels_of_nestPairs h1').2
          (GTree.mem_decLabels_of_nestPairs h2').2
        subst hk
        rcases chain (hwf.decision k) (hU.step (.dec k)) h1' h2' with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl (GTree.nestPairs_step (.dec k) e))
        · exact Or.inr (Or.inr (GTree.nestPairs_step (.dec k) e))
  | .ambiguity κ child, hwf, hU, a, a', c, h1, h2 => by
      obtain ⟨k, h1'⟩ := GTree.mem_nestPairs_ambiguity.1 h1
      obtain ⟨k', h2'⟩ := GTree.mem_nestPairs_ambiguity.1 h2
      have hk : k = k' := amb_eq hU (GTree.mem_decLabels_of_nestPairs h1').2
        (GTree.mem_decLabels_of_nestPairs h2').2
      subst hk
      rcases chain (hwf.ambiguity k) (hU.step (.amb k)) h1' h2' with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl (GTree.nestPairs_step (.amb k) e))
      · exact Or.inr (Or.inr (GTree.nestPairs_step (.amb k) e))
  | .chance κ p child, hwf, hU, a, a', c, h1, h2 => by
      obtain ⟨k, h1'⟩ := GTree.mem_nestPairs_chance.1 h1
      obtain ⟨k', h2'⟩ := GTree.mem_nestPairs_chance.1 h2
      have hk : k = k' := chn_eq hU (GTree.mem_decLabels_of_nestPairs h1').2
        (GTree.mem_decLabels_of_nestPairs h2').2
      subst hk
      rcases chain (hwf.chance.2.2 k) (hU.step (.chn k)) h1' h2' with e | e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl (GTree.nestPairs_step (.chn k) e))
      · exact Or.inr (Or.inr (GTree.nestPairs_step (.chn k) e))

/-- nesting is transitive -/
theorem trans : ∀ {t : GTree S O K}, t.WF → UniqM (fun _ => True) t → ∀ {a b c : S.Y},
    (a, b) ∈ t.nestPairs → (b, c) ∈ t.nestPairs → (a, c) ∈ t.nestPairs
  | .outcome _, _, _, _, _, _, h, _ => by simp [GTree.nestPairs] at h
  | .decision z child, hwf, hU, a, b, c, h1, h2 => by
      obtain ⟨k, hk1⟩ := GTree.mem_nestPairs_decision.1 h1
      have hbk : b ∈ (child k).decLabels := by
        rcases hk1 with ⟨-, hb⟩ | h1'
        · exact hb
        · exact (GTree.mem_decLabels_of_nestPairs h1').2
      rcases GTree.mem_nestPairs_decision.1 h2 with ⟨k', ⟨hb', -⟩ | h2'⟩
      · subst hb'
        exact absurd hbk (not_mem_child hwf k)
      · have hk : k' = k := dec_eq hU (GTree.mem_decLabels_of_nestPairs h2').1 hbk
        subst hk
        rcases hk1 with ⟨ha, -⟩ | h1'
        · exact GTree.mem_nestPairs_decision.2 ⟨k', Or.inl ⟨ha, (GTree.mem_decLabels_of_nestPairs h2').2⟩⟩
        · exact GTree.nestPairs_step (.dec k') (trans (hwf.decision k') (hU.step (.dec k')) h1' h2')
  | .ambiguity κ child, hwf, hU, a, b, c, h1, h2 => by
      obtain ⟨k, h1'⟩ := GTree.mem_nestPairs_ambiguity.1 h1
      obtain ⟨k', h2'⟩ := GTree.mem_nestPairs_ambiguity.1 h2
      have hk : k' = k := amb_eq hU (GTree.mem_decLabels_of_nestPairs h2').1
        (GTree.mem_decLabels_of_nestPairs h1').2
      subst hk
      exact GTree.nestPairs_step (.amb k') (trans (hwf.ambiguity k') (hU.step (.amb k')) h1' h2')
  | .chance κ p child, hwf, hU, a, b, c, h1, h2 => by
      obtain ⟨k, h1'⟩ := GTree.mem_nestPairs_chance.1 h1
      obtain ⟨k', h2'⟩ := GTree.mem_nestPairs_chance.1 h2
      have hk : k' = k := chn_eq hU (GTree.mem_decLabels_of_nestPairs h2').1
        (GTree.mem_decLabels_of_nestPairs h1').2
      subst hk
      exact GTree.nestPairs_step (.chn k') (trans (hwf.chance.2.2 k') (hU.step (.chn k')) h1' h2')

theorem relabel_dec {ι : Ix} (t : GTree S O K) (z : Option S.Y) :
    z ∈ (t.relabel (S.addLabelHom ι)).decLabels ↔ ∃ w ∈ t.decLabels, z = some w :=
  (TIso.ofRelabel (S.addLabelHom ι) t).mem_decLabels z

theorem relabel_nest {ι : Ix} (t : GTree S O K) (u v : Option S.Y) :
    (u, v) ∈ (t.relabel (S.addLabelHom ι)).nestPairs ↔
      ∃ a b, (a, b) ∈ t.nestPairs ∧ u = some a ∧ v = some b :=
  (TIso.ofRelabel (S.addLabelHom ι) t).mem_nestPairs u v

/-! ### Labels before and after the removal -/

/-- the label of the new tree standing for an old label: `none` for the rewritten node -/
def fwd (y z : S.Y) : Option S.Y := if z = y then none else some z

theorem fwd_self (y : S.Y) : fwd y y = none := by simp [fwd]

theorem fwd_of_ne {y z : S.Y} (h : z ≠ y) : fwd y z = some z := by simp [fwd, h]

theorem fwd_injective (y : S.Y) : Function.Injective (fwd y) := by
  intro a b h
  unfold fwd at h
  split_ifs at h with h1 h2 h2
  · exact h1.trans h2.symm
  · exact Option.some.inj h

theorem ag'_fwd {I : Type} (g : OwnerMap S I) (y z : S.Y) : CAM.ag' g y (fwd y z) = g z := by
  unfold fwd
  split_ifs with h
  · subst h; rfl
  · rfl

variable {ι : Ix}

/-- the labels of the removed branch of a local rewrite -/
def remCAM : {t : GTree S O K} → {t' : GTree (S.addLabel ι) O K} → CAM ι t t' → List S.Y
  | _, _, .remove _ e child => (child (e.symm none)).decLabels

/-- the labels of the removed branches -/
def remL {T : GTree S O K} {T' : GTree (S.addLabel ι) O K} (h : Ctx (S.addLabelHom ι) (CAM ι) T T') :
    List S.Y :=
  h.locals.flatMap fun l => remCAM l.2.2

theorem mem_remL_decision {y : S.Y} {child : S.Act y → GTree S O K}
    {child' : (S.addLabel ι).Act ((S.addLabelHom ι).f y) → GTree (S.addLabel ι) O K}
    (hc : ∀ b, Ctx (S.addLabelHom ι) (CAM ι) (child ((S.addLabelHom ι).actBack b)) (child' b))
    {x : S.Y} : x ∈ remL (.decision y hc) ↔ ∃ b, x ∈ remL (hc b) := by
  unfold remL
  constructor
  · rintro hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨b, -, hl'⟩ := List.mem_flatMap.1 hl
    exact ⟨b, List.mem_flatMap.2 ⟨l, hl', hx⟩⟩
  · rintro ⟨b, hx⟩
    obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
    exact List.mem_flatMap.2 ⟨l, List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩, hx⟩

theorem mem_remL_ambiguity {κ : Ix} {child : κ.T → GTree S O K} {child' : κ.T → GTree (S.addLabel ι) O K}
    (hc : ∀ i, Ctx (S.addLabelHom ι) (CAM ι) (child i) (child' i))
    {x : S.Y} : x ∈ remL (.ambiguity κ hc) ↔ ∃ i, x ∈ remL (hc i) := by
  unfold remL
  constructor
  · rintro hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨b, -, hl'⟩ := List.mem_flatMap.1 hl
    exact ⟨b, List.mem_flatMap.2 ⟨l, hl', hx⟩⟩
  · rintro ⟨b, hx⟩
    obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
    exact List.mem_flatMap.2 ⟨l, List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩, hx⟩

theorem mem_remL_chance {κ : Ix} {p : κ.T → K} {child : κ.T → GTree S O K}
    {child' : κ.T → GTree (S.addLabel ι) O K}
    (hc : ∀ i, Ctx (S.addLabelHom ι) (CAM ι) (child i) (child' i))
    {x : S.Y} : x ∈ remL (.chance κ p hc) ↔ ∃ i, x ∈ remL (hc i) := by
  unfold remL
  constructor
  · rintro hx
    obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨b, -, hl'⟩ := List.mem_flatMap.1 hl
    exact ⟨b, List.mem_flatMap.2 ⟨l, hl', hx⟩⟩
  · rintro ⟨b, hx⟩
    obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
    exact List.mem_flatMap.2 ⟨l, List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩, hx⟩

theorem act_cases {y : S.Y} (e : S.Act y ≃ (Ix.opt ι).T) (a : S.Act y) :
    a = e.symm none ∨ ∃ i, a = e.symm (some i) := by
  rcases h : e a with _ | i
  · exact Or.inl (by rw [← h, e.symm_apply_apply])
  · exact Or.inr ⟨i, by rw [← h, e.symm_apply_apply]⟩

/-- **labels and nesting before and after the removal**, under complete information -/
theorem CAM.nest {y : S.Y} : ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
    (∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals → l.label = y) →
    T.WF → UniqM (fun _ => True) T → some y ∉ T'.decLabels →
    (∀ z ∈ T.decLabels, fwd y z ∈ T'.decLabels ∨ z ∈ remL h) ∧
    (∀ z' ∈ T'.decLabels, ∃ z ∈ T.decLabels, z ∉ remL h ∧ z' = fwd y z) ∧
    (∀ a b, (a, b) ∈ T.nestPairs → (fwd y a, fwd y b) ∈ T'.nestPairs ∨ b ∈ remL h) ∧
    (∀ a b, (a, b) ∈ T.nestPairs → a ∈ remL h → b ∈ remL h) ∧
    (∀ z ∈ remL h, z ∈ T.decLabels)
  | _, _, .outcome _, _, _, _, _ => by
      simp [GTree.decLabels, GTree.nestPairs, remL, Ctx.locals]
  | _, _, .here (.remove y₀ e child), hlab, hwf, hU, _ => by
      have hy₀ : y₀ = y := hlab (.remove y₀ e child) List.mem_cons_self
      subst hy₀
      have hrem : ∀ x, x ∈ remL (Ctx.here (φ := S.addLabelHom ι) (CAM.remove y₀ e child)) ↔
          x ∈ (child (e.symm none)).decLabels := fun x => by
        simp [remL, Ctx.locals, remCAM]
      have hy0 := not_mem_child hwf
      have hne : ∀ a, ∀ z ∈ (child a).decLabels, z ≠ y₀ := fun a z hz e' => hy0 a (e' ▸ hz)
      have hsome : ∀ i, e.symm (some i) ≠ e.symm none := fun i h' => by
        have := e.symm.injective h'; cases this
      refine ⟨fun z hz => ?_, fun z' hz' => ?_, fun a b hab => ?_, fun a b hab ha => ?_,
        fun z hz => ?_⟩
      · rcases GTree.mem_decLabels_decision.1 hz with rfl | ⟨a, ha⟩
        · rw [fwd_self]; exact Or.inl (GTree.mem_decLabels_decision.2 (Or.inl rfl))
        · rcases act_cases e a with rfl | ⟨i, rfl⟩
          · exact Or.inr ((hrem z).2 ha)
          · refine Or.inl (GTree.mem_decLabels_decision.2 (Or.inr ⟨i, (relabel_dec _ _).2 ⟨z, ha, ?_⟩⟩))
            exact fwd_of_ne (hne _ z ha)
      · rcases GTree.mem_decLabels_decision.1 hz' with rfl | ⟨i, hi⟩
        · exact ⟨y₀, GTree.mem_decLabels_decision.2 (Or.inl rfl), fun h' => hy0 _ ((hrem _).1 h'),
            (fwd_self y₀).symm⟩
        · obtain ⟨w, hw, rfl⟩ := (relabel_dec _ _).1 hi
          refine ⟨w, GTree.mem_decLabels_decision.2 (Or.inr ⟨_, hw⟩), fun h' => ?_,
            (fwd_of_ne (hne _ w hw)).symm⟩
          exact hsome i (dec_eq hU hw ((hrem w).1 h'))
      · rcases GTree.mem_nestPairs_decision.1 hab with ⟨c, ⟨rfl, hb⟩ | h'⟩
        · rcases act_cases e c with rfl | ⟨i, rfl⟩
          · exact Or.inr ((hrem b).2 hb)
          · refine Or.inl (GTree.mem_nestPairs_decision.2 ⟨i, Or.inl ⟨fwd_self _, ?_⟩⟩)
            exact (relabel_dec _ _).2 ⟨b, hb, fwd_of_ne (hne _ b hb)⟩
        · obtain ⟨ha', hb'⟩ := GTree.mem_decLabels_of_nestPairs h'
          rcases act_cases e c with rfl | ⟨i, rfl⟩
          · exact Or.inr ((hrem b).2 hb')
          · refine Or.inl (GTree.mem_nestPairs_decision.2 ⟨i, Or.inr ?_⟩)
            exact (relabel_nest _ _ _).2 ⟨a, b, h', fwd_of_ne (hne _ a ha'), fwd_of_ne (hne _ b hb')⟩
      · have ha' := (hrem a).1 ha
        refine (hrem b).2 ?_
        rcases GTree.mem_nestPairs_decision.1 hab with ⟨c, ⟨rfl, -⟩ | h'⟩
        · exact absurd ha' (hy0 _)
        · have hc : c = e.symm none := dec_eq hU (GTree.mem_decLabels_of_nestPairs h').1 ha'
          subst hc
          exact (GTree.mem_decLabels_of_nestPairs h').2
      · exact GTree.mem_decLabels_decision.2 (Or.inr ⟨_, (hrem z).1 hz⟩)
  | .decision z child, _, .decision _ hc, hlab, hwf, hU, H0 => by
      have ih := fun b => CAM.nest (hc b)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl⟩))
        (hwf.decision _) (hU.step (.dec ((S.addLabelHom ι).actBack b)))
        (fun h' => H0 (GTree.mem_decLabels_decision.2 (Or.inr ⟨b, h'⟩)))
      have hzy : z ≠ y := fun e' => H0 (by rw [← e']; exact GTree.mem_decLabels_decision.2 (Or.inl rfl))
      have hfz : fwd y z = some z := fwd_of_ne hzy
      have remsub : ∀ b x, x ∈ remL (hc b) → x ∈ (child b).decLabels := fun b x hx => (ih b).2.2.2.2 x hx
      refine ⟨fun x hx => ?_, fun x' hx' => ?_, fun a b hab => ?_, fun a b hab ha => ?_,
        fun x hx => ?_⟩
      · rcases GTree.mem_decLabels_decision.1 hx with rfl | ⟨a, ha⟩
        · rw [hfz]; exact Or.inl (GTree.mem_decLabels_decision.2 (Or.inl rfl))
        · rcases (ih a).1 x ha with h' | h'
          · exact Or.inl (GTree.mem_decLabels_decision.2 (Or.inr ⟨a, h'⟩))
          · exact Or.inr ((mem_remL_decision hc).2 ⟨a, h'⟩)
      · rcases GTree.mem_decLabels_decision.1 hx' with rfl | ⟨b, hb⟩
        · refine ⟨z, GTree.mem_decLabels_decision.2 (Or.inl rfl), fun h' => ?_, hfz.symm⟩
          obtain ⟨b, hb⟩ := (mem_remL_decision hc).1 h'
          exact not_mem_child hwf b (remsub b z hb)
        · obtain ⟨w, hw, hwr, rfl⟩ := (ih b).2.1 x' hb
          refine ⟨w, GTree.mem_decLabels_decision.2 (Or.inr ⟨b, hw⟩), fun h' => ?_, rfl⟩
          obtain ⟨b', hb'⟩ := (mem_remL_decision hc).1 h'
          have : b' = b := dec_eq hU (remsub b' w hb') hw
          subst this
          exact hwr hb'
      · rcases GTree.mem_nestPairs_decision.1 hab with ⟨c, ⟨rfl, hb⟩ | h'⟩
        · rcases (ih c).1 b hb with h'' | h''
          · rw [hfz]; exact Or.inl (GTree.mem_nestPairs_decision.2 ⟨c, Or.inl ⟨rfl, h''⟩⟩)
          · exact Or.inr ((mem_remL_decision hc).2 ⟨c, h''⟩)
        · rcases (ih c).2.2.1 a b h' with h'' | h''
          · exact Or.inl (GTree.mem_nestPairs_decision.2 ⟨c, Or.inr h''⟩)
          · exact Or.inr ((mem_remL_decision hc).2 ⟨c, h''⟩)
      · obtain ⟨c', hc'⟩ := (mem_remL_decision hc).1 ha
        rcases GTree.mem_nestPairs_decision.1 hab with ⟨c, ⟨rfl, -⟩ | h'⟩
        · exact absurd (remsub c' a hc') (not_mem_child hwf c')
        · have : c = c' := dec_eq hU (GTree.mem_decLabels_of_nestPairs h').1 (remsub c' a hc')
          subst this
          exact (mem_remL_decision hc).2 ⟨c, (ih c).2.2.2.1 a b h' hc'⟩
      · obtain ⟨b, hb⟩ := (mem_remL_decision hc).1 hx
        exact GTree.mem_decLabels_decision.2 (Or.inr ⟨b, remsub b x hb⟩)
  | .ambiguity κ child, _, .ambiguity _ hc, hlab, hwf, hU, H0 => by
      have ih := fun i => CAM.nest (hc i)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.ambiguity i) (hU.step (.amb i))
        (fun h' => H0 (GTree.mem_decLabels_ambiguity.2 ⟨i, h'⟩))
      have remsub : ∀ b x, x ∈ remL (hc b) → x ∈ (child b).decLabels := fun b x hx => (ih b).2.2.2.2 x hx
      refine ⟨fun x hx => ?_, fun x' hx' => ?_, fun a b hab => ?_, fun a b hab ha => ?_,
        fun x hx => ?_⟩
      · obtain ⟨a, ha⟩ := GTree.mem_decLabels_ambiguity.1 hx
        rcases (ih a).1 x ha with h' | h'
        · exact Or.inl (GTree.mem_decLabels_ambiguity.2 ⟨a, h'⟩)
        · exact Or.inr ((mem_remL_ambiguity hc).2 ⟨a, h'⟩)
      · obtain ⟨b, hb⟩ := GTree.mem_decLabels_ambiguity.1 hx'
        obtain ⟨w, hw, hwr, rfl⟩ := (ih b).2.1 x' hb
        refine ⟨w, GTree.mem_decLabels_ambiguity.2 ⟨b, hw⟩, fun h' => ?_, rfl⟩
        obtain ⟨b', hb'⟩ := (mem_remL_ambiguity hc).1 h'
        have : b' = b := amb_eq hU (remsub b' w hb') hw
        subst this
        exact hwr hb'
      · obtain ⟨c, h'⟩ := GTree.mem_nestPairs_ambiguity.1 hab
        rcases (ih c).2.2.1 a b h' with h'' | h''
        · exact Or.inl (GTree.mem_nestPairs_ambiguity.2 ⟨c, h''⟩)
        · exact Or.inr ((mem_remL_ambiguity hc).2 ⟨c, h''⟩)
      · obtain ⟨c', hc'⟩ := (mem_remL_ambiguity hc).1 ha
        obtain ⟨c, h'⟩ := GTree.mem_nestPairs_ambiguity.1 hab
        have : c = c' := amb_eq hU (GTree.mem_decLabels_of_nestPairs h').1 (remsub c' a hc')
        subst this
        exact (mem_remL_ambiguity hc).2 ⟨c, (ih c).2.2.2.1 a b h' hc'⟩
      · obtain ⟨b, hb⟩ := (mem_remL_ambiguity hc).1 hx
        exact GTree.mem_decLabels_ambiguity.2 ⟨b, remsub b x hb⟩
  | .chance κ p child, _, .chance _ _ hc, hlab, hwf, hU, H0 => by
      have ih := fun i => CAM.nest (hc i)
        (fun l hl => hlab l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl⟩))
        (hwf.chance.2.2 i) (hU.step (.chn i))
        (fun h' => H0 (GTree.mem_decLabels_chance.2 ⟨i, h'⟩))
      have remsub : ∀ b x, x ∈ remL (hc b) → x ∈ (child b).decLabels := fun b x hx => (ih b).2.2.2.2 x hx
      refine ⟨fun x hx => ?_, fun x' hx' => ?_, fun a b hab => ?_, fun a b hab ha => ?_,
        fun x hx => ?_⟩
      · obtain ⟨a, ha⟩ := GTree.mem_decLabels_chance.1 hx
        rcases (ih a).1 x ha with h' | h'
        · exact Or.inl (GTree.mem_decLabels_chance.2 ⟨a, h'⟩)
        · exact Or.inr ((mem_remL_chance hc).2 ⟨a, h'⟩)
      · obtain ⟨b, hb⟩ := GTree.mem_decLabels_chance.1 hx'
        obtain ⟨w, hw, hwr, rfl⟩ := (ih b).2.1 x' hb
        refine ⟨w, GTree.mem_decLabels_chance.2 ⟨b, hw⟩, fun h' => ?_, rfl⟩
        obtain ⟨b', hb'⟩ := (mem_remL_chance hc).1 h'
        have : b' = b := chn_eq hU (remsub b' w hb') hw
        subst this
        exact hwr hb'
      · obtain ⟨c, h'⟩ := GTree.mem_nestPairs_chance.1 hab
        rcases (ih c).2.2.1 a b h' with h'' | h''
        · exact Or.inl (GTree.mem_nestPairs_chance.2 ⟨c, h''⟩)
        · exact Or.inr ((mem_remL_chance hc).2 ⟨c, h''⟩)
      · obtain ⟨c', hc'⟩ := (mem_remL_chance hc).1 ha
        obtain ⟨c, h'⟩ := GTree.mem_nestPairs_chance.1 hab
        have : c = c' := chn_eq hU (GTree.mem_decLabels_of_nestPairs h').1 (remsub c' a hc')
        subst this
        exact (mem_remL_chance hc).2 ⟨c, (ih c).2.2.2.1 a b h' hc'⟩
      · obtain ⟨b, hb⟩ := (mem_remL_chance hc).1 hx
        exact GTree.mem_decLabels_chance.2 ⟨b, remsub b x hb⟩

/-- under complete information the old label `y` of the rewritten node is gone -/
theorem CAM.some_y_not_mem {y : S.Y} {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T') (q : Path T')
    (hlab : h.locals.map (fun l => l.2.2.label) = [y]) (hloc : h.localPositions = [q])
    (hU : UniqM (fun _ => True) T) : some y ∉ T'.decLabels := by
  intro hm
  obtain ⟨q', hq'⟩ := GTree.exists_path_of_mem_decLabels hm
  obtain ⟨e, child, hq, hb⟩ := CAM.setup h q hlab hloc
  have e1 := Ctx.back_labelΦ CAM.bk h (fun l _ => CAM.bk_label l) q' y hq'
  have e2 : (h.back CAM.bk q).subtree.label? = some y := by rw [hb]; rfl
  have := Ctx.back_injective CAM.bk CAM.bk_injective h q' q (hU y trivial _ _ e1 e2)
  subst this
  rw [hq] at hq'
  simp [GTree.label?] at hq'

end RecallPAMt

open RecallPAMt

namespace RF

/-- (PAMci) for a removal at a node the group does not own -/
def PAMoutci (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ι : Ix) (ag : OwnerMap S I) (y : S.Y)
    {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}, T.WF → T'.WF →
    ∀ (h : Ctx (S.addLabelHom ι) (Responsibility.CAM ι) T T')
    (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T'),
    h.locals.map (fun l => l.2.2.label) = [y] → h.localPositions = [q] → ag y ∉ G →
    T.countLabel y = 1 → (∀ z, T.countLabel z ≤ 1) →
    ∀ r : Path q.subtree, r.subtree.isOutcome = true →
      R.Rb _ (fun z : Option S.Y => z.elim (ag y) ag) T' ε G (q.append r) ≤
        R.Rb S ag T ε G (h.back CAM.bk (q.append r))

/-- **the atom closure has (PAMci)** when the base has (PAMci), its outsiders' form and
depends on the assignment only through membership at occurring labels -/
theorem atomClosure_PAMci (R : RF K) (hO : R.OccOnly) (hP : R.PAMci) (hQ : R.PAMoutci) :
    R.atomClosure.PAMci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy hc1 hU r hr
  classical
  have hUT : UniqM (fun _ => True) T := UniqM.of_countLabel fun z _ => hU z
  have hlab' : ∀ {t t'} (l : Responsibility.CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals → l.label = y :=
    fun l hl => by
      have hl' := List.mem_map_of_mem (f := fun l : Σ t t', Responsibility.CAM ι t t' => l.2.2.label) hl
      rw [hlab] at hl'
      exact List.mem_singleton.1 hl'
  have H0 := CAM.some_y_not_mem h q hlab hpos hUT
  obtain ⟨hD, hD', hS, hR1, -⟩ := CAM.nest h hlab' hT hUT H0
  have hpres : ∀ z ∈ T.decLabels, (fwd y z ∈ T'.decLabels ↔ z ∉ remL h) := by
    intro z hz
    constructor
    · intro hp
      obtain ⟨z0, -, hz0, he⟩ := hD' _ hp
      rw [fwd_injective y he]
      exact hz0
    · intro hnr
      rcases hD z hz with h' | h'
      · exact h'
      · exact absurd h' hnr
  refine R.atomClosure_Rb_le _ T' ε fun M' hM' => ?_
  obtain ⟨hsub', hcl'⟩ := mem_atomSets.1 hM'
  let P : S.Y → Prop := fun z => fwd y z ∈ T'.decLabels
  let M : Finset S.Y := (labelsOf ag G).filter fun z => (P z ∧ fwd y z ∈ M') ∨
    (¬ P z ∧ ∃ a, (a, z) ∈ T.nestPairs ∧ ag a = ag z ∧ P a ∧ fwd y a ∈ M')
  have hmem : ∀ z, z ∈ M ↔ ag z ∈ G ∧ ((P z ∧ fwd y z ∈ M') ∨
      (¬ P z ∧ ∃ a, (a, z) ∈ T.nestPairs ∧ ag a = ag z ∧ P a ∧ fwd y a ∈ M')) := fun z => by
    simp only [M, Finset.mem_filter, mem_labelsOf]
  have hG' : ∀ z, fwd y z ∈ M' → ag z ∈ G := fun z hz => by
    have := mem_labelsOf.1 (hsub' hz)
    rw [← ag'_fwd ag y z]
    exact this
  have hMP : ∀ z, P z → (z ∈ M ↔ fwd y z ∈ M') := fun z hp => by
    rw [hmem]
    constructor
    · rintro ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩
      · exact h'
      · exact absurd hp h'
    · intro h'
      exact ⟨hG' z h', Or.inl ⟨hp, h'⟩⟩
  have hMnP : ∀ z, ¬ P z → (z ∈ M ↔ ag z ∈ G ∧
      ∃ a, (a, z) ∈ T.nestPairs ∧ ag a = ag z ∧ P a ∧ fwd y a ∈ M') := fun z hp => by
    rw [hmem]
    constructor
    · rintro ⟨hg, ⟨h', -⟩ | ⟨-, h'⟩⟩
      · exact absurd h' hp
      · exact ⟨hg, h'⟩
    · rintro ⟨hg, h'⟩
      exact ⟨hg, Or.inr ⟨hp, h'⟩⟩
  have hcl'' : ∀ a b, (fwd y a, fwd y b) ∈ T'.nestPairs → ag a = ag b →
      (fwd y a ∈ M' ↔ fwd y b ∈ M') := fun a b hn he =>
    hcl' _ hn (by show CAM.ag' ag y (fwd y a) = CAM.ag' ag y (fwd y b); rw [ag'_fwd, ag'_fwd]; exact he)
  have hMat : M ∈ atomSets ag T G := by
    refine mem_atomSets.2 ⟨Finset.filter_subset _ _, fun pr hpr he => ?_⟩
    rcases pr with ⟨a, b⟩
    simp only at he ⊢
    have ha := (GTree.mem_decLabels_of_nestPairs hpr).1
    by_cases hPb : P b
    · rcases hS a b hpr with hn | hrem
      · have hPa : P a := (GTree.mem_decLabels_of_nestPairs hn).1
        rw [hMP a hPa, hMP b hPb]
        exact hcl'' a b hn he
      · exact absurd hrem ((hpres b (GTree.mem_decLabels_of_nestPairs hpr).2).1 hPb)
    · rw [hMnP b hPb]
      by_cases hPa : P a
      · rw [hMP a hPa]
        constructor
        · intro h1
          exact ⟨he ▸ hG' a h1, a, hpr, he, hPa, h1⟩
        · rintro ⟨-, a0, h0, he0, hP0, hm0⟩
          have ha0 := (GTree.mem_decLabels_of_nestPairs h0).1
          rcases chain hT hUT hpr h0 with rfl | hn | hn
          · exact hm0
          · rcases hS _ _ hn with hn' | hrem
            · exact (hcl'' a a0 hn' (he.trans he0.symm)).2 hm0
            · exact absurd hrem ((hpres a0 ha0).1 hP0)
          · rcases hS _ _ hn with hn' | hrem
            · exact (hcl'' a0 a hn' (he0.trans he.symm)).1 hm0
            · exact absurd hrem ((hpres a ha).1 hPa)
      · rw [hMnP a hPa]
        constructor
        · rintro ⟨hg, a1, h1, he1, hP1, hm1⟩
          exact ⟨he ▸ hg, a1, trans hT hUT h1 hpr, he1.trans he, hP1, hm1⟩
        · rintro ⟨hg, a0, h0, he0, hP0, hm0⟩
          refine ⟨he.symm ▸ hg, ?_⟩
          have ha0 := (GTree.mem_decLabels_of_nestPairs h0).1
          rcases chain hT hUT hpr h0 with rfl | hn | hn
          · exact absurd hP0 hPa
          · have har : a ∈ remL h := by
              rcases hD a ha with h' | h'
              · exact absurd h' hPa
              · exact h'
            exact absurd (hR1 a a0 hn har) ((hpres a0 ha0).1 hP0)
          · exact ⟨a0, hn, he0.trans he.symm, hP0, hm0⟩
  have hkey : ∀ z' ∈ T'.decLabels, (agFict (fun z : Option S.Y => z.elim (ag y) ag) M' z' ∈
      ({none} : Finset (Option I)) ↔ CAM.ag' (agFict ag M) y z' ∈ ({none} : Finset (Option I))) := by
    intro z' hz'
    obtain ⟨z, hz, hzr, rfl⟩ := hD' z' hz'
    rw [agFict_mem_iff, ag'_fwd, agFict_mem_iff]
    exact (hMP z ((hpres z hz).2 hzr)).symm
  have o := (hO _ (agFict (fun z : Option S.Y => z.elim (ag y) ag) M') (CAM.ag' (agFict ag M) y) T' ε
    {none} {none} hkey (q.append r)).1
  rw [o]
  refine le_trans ?_ (R.le_atomClosure_Rb ag T ε hMat _)
  by_cases hyM : y ∈ M
  · exact hP S ι (agFict ag M) y hT hT' h ε {none} q hlab hpos ((agFict_mem_iff ag M y).2 hyM) hc1 hU r hr
  · exact hQ S ι (agFict ag M) y hT hT' h ε {none} q hlab hpos
      (fun h' => hyM ((agFict_mem_iff ag M y).1 h')) hc1 hU r hr

end RF

/-! ### The outsiders' case for odrsuw: the scenario transport with `CAM.Φ` -/

namespace RecallPAMt

section congr
variable {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
  {τ τ₂ : Profile S}

theorem wZ_congr_tau (t : GTree S O K) (ρ : Res t) (h : ∀ z ∈ t.decLabels, τ z = τ₂ z) :
    wZ ag G ε τ t ρ = wZ ag G ε τ₂ t ρ :=
  pmin_congr fun _ => like_congr_labels ag G ε t
    (fun z hz => ⟨rfl, h z (let ⟨q, hq⟩ := hz; GTree.mem_decLabels_of_label q hq)⟩) ρ

theorem zSum_congr_tau : ∀ {t : GTree S O K} (ρ : Res t) (p : Path t),
    (∀ z ∈ t.decLabels, τ z = τ₂ z) → zSum ag G ε τ ρ p = zSum ag G ε τ₂ ρ p
  | _, _, .here, _ => rfl
  | t, ρ, .cons s p, h => by
      have hs : ∀ z ∈ s.target.decLabels, τ z = τ₂ z := fun z hz =>
        h z (GTree.decLabels_subtree (Path.cons s Path.here) hz)
      have hr : Path.reachable ag G τ ρ (.cons s .here) = Path.reachable ag G τ₂ ρ (.cons s .here) := by
        cases s with
        | dec a => simp only [Path.reachable, h _ (GTree.mem_decLabels_decision.2 (Or.inl rfl))]
        | amb i => obtain ⟨i0, ρ⟩ := ρ; rfl
        | chn i => rfl
      rw [zSum_cons, zSum_cons, wZ_congr_tau ag G ε t ρ h, wZ_congr_tau ag G ε _ _ hs, hr,
        zSum_congr_tau (ρ.step s) p hs]

end congr

section out
variable {I : Type} [DecidableEq I] {ι : Ix} (ag : OwnerMap S I) (y : S.Y) (G : Group I) (ε : Event O)
  [DecidablePred ε] (τ' : Profile (S.addLabel ι)) (τ : Profile S)

/-- the old profile plays at the rewritten node the action the new profile plays there -/
def CAM.agreeL : {t : GTree S O K} → {t' : GTree (S.addLabel ι) O K} → CAM ι t t' → Prop
  | _, _, .remove y₀ e _ => τ y₀ = e.symm (some (τ' none))

/-- at a node the group does not own, the least attainable likelihoods agree -/
theorem CAM.wZ_out (hy : ag y ∉ G) : ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
    (∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals → l.label = y ∧ CAM.agreeL τ' τ l) →
    T.WF → T'.WF → UniqM (fun _ => True) T → UniqM (fun _ => True) T' →
    (∀ z, some z ∈ T'.decLabels → τ z = τ' (some z)) →
    ∀ ρ', wZ (CAM.ag' ag y) G ε τ' T' ρ' = wZ ag G ε τ T (h.resBk CAM.R ρ')
  | _, _, .outcome _, _, _, _, _, _, _, _ => by
      simp only [wZ, like]
      rw [pmin_const', pmin_const']
  | _, _, .here (.remove y₀ e child), hl, _, _, _, _, hτ, ρ' => by
      have hy₀ : y₀ = y := (hl (.remove y₀ e child) List.mem_cons_self).1
      subst hy₀
      have hag : τ y₀ = e.symm (some (τ' none)) := (hl (.remove y₀ e child) List.mem_cons_self).2
      show wZ (CAM.ag' ag y₀) G ε τ' _ ρ' = wZ ag G ε τ (.decision y₀ child) (CAM.res e child ρ')
      rw [wZ_decision_notG (CAM.ag' ag y₀) G ε τ' (show CAM.ag' ag y₀ none ∉ G from hy) ρ',
        wZ_decision_notG ag G ε τ hy, hag, CAM.res_spec,
        wZ_relabelA ag (CAM.ag' ag y₀) G ε (CAM.hag ag y₀) τ']
      exact wZ_congr_tau ag G ε _ _ fun z hz => (hτ z (GTree.mem_decLabels_decision.2
        (Or.inr ⟨τ' none, (relabel_dec _ _).2 ⟨z, hz, rfl⟩⟩))).symm
  | _, _, @Ctx.decision _ _ _ _ _ _ z child child' hc, hl, hwf, hwf', hU, hU', hτ, ρ' => by
      have ih := fun b => CAM.wZ_out hy (hc b)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)) (hwf.decision _)
        (hwf'.decision b) (hU.step (.dec ((S.addLabelHom ι).actBack b))) (hU'.step (.dec b))
        (fun z' hz' => hτ z' (GTree.mem_decLabels_decision.2 (Or.inr ⟨b, hz'⟩)))
      have hres : (Ctx.decision z hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R ρ' =
          fun a => (hc a).resBk CAM.R (ρ' a) := rfl
      rw [hres]
      by_cases hz : ag z ∈ G
      · have hT := wZ_decision_G ag G ε τ hwf hz (fun a => (hc a).resBk CAM.R (ρ' a))
        rw [wZ_decision_G (CAM.ag' ag y) G ε τ' hwf'
          (show CAM.ag' ag y ((S.addLabelHom ι).f z) ∈ G from hz) ρ']
        refine Eq.trans ?_ hT.symm
        congr 1
        funext b
        exact ih b (ρ' b)
      · have hT := wZ_decision_notG ag G ε τ hz (fun a => (hc a).resBk CAM.R (ρ' a))
        rw [wZ_decision_notG (CAM.ag' ag y) G ε τ'
          (show CAM.ag' ag y ((S.addLabelHom ι).f z) ∉ G from hz) ρ']
        refine Eq.trans ?_ hT.symm
        have hτz : τ z = τ' (some z) := hτ z (GTree.mem_decLabels_decision.2 (Or.inl rfl))
        have key : ∀ a b, a = b → wZ ag G ε τ (child a) ((hc a).resBk CAM.R (ρ' a)) =
            wZ ag G ε τ (child b) ((hc b).resBk CAM.R (ρ' b)) := by
          rintro a b rfl; rfl
        exact (ih _ (ρ' _)).trans (key _ _ hτz.symm)
  | _, _, @Ctx.ambiguity _ _ _ _ _ _ κ child child' hc, hl, hwf, hwf', hU, hU', hτ, (i, ρ') => by
      show wZ (CAM.ag' ag y) G ε τ' (child' i) (ρ' i) = wZ ag G ε τ (child i) ((hc i).resBk CAM.R (ρ' i))
      exact CAM.wZ_out hy (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) (hwf.ambiguity i)
        (hwf'.ambiguity i) (hU.step (.amb i)) (hU'.step (.amb i))
        (fun z' hz' => hτ z' (GTree.mem_decLabels_ambiguity.2 ⟨i, hz'⟩)) (ρ' i)
  | _, _, @Ctx.chance _ _ _ _ _ _ κ p child child' hc, hl, hwf, hwf', hU, hU', hτ, ρ' => by
      have ih := fun i => CAM.wZ_out hy (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) (hwf.chance.2.2 i)
        (hwf'.chance.2.2 i) (hU.step (.chn i)) (hU'.step (.chn i))
        (fun z' hz' => hτ z' (GTree.mem_decLabels_chance.2 ⟨i, hz'⟩))
      have hres : (Ctx.chance κ p hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R ρ' =
          fun j => (hc j).resBk CAM.R (ρ' j) := rfl
      have hT := wZ_chance ag G ε τ hwf.chance.1 hU.disj_chance (fun j => (hc j).resBk CAM.R (ρ' j))
      rw [wZ_chance (CAM.ag' ag y) G ε τ' hwf'.chance.1 hU'.disj_chance ρ', hres]
      refine Eq.trans ?_ hT.symm
      congr 1
      refine List.map_congr_left fun j _ => ?_
      rw [ih j (ρ' j)]

/-- at a node the group does not own, the cut path sums agree -/
theorem CAM.zSum_out (hy : ag y ∉ G) : ∀ {T : GTree S O K} {T' : GTree (S.addLabel ι) O K}
    (h : Ctx (S.addLabelHom ι) (CAM ι) T T'),
    (∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals → l.label = y ∧ CAM.agreeL τ' τ l) →
    T.WF → T'.WF → UniqM (fun _ => True) T → UniqM (fun _ => True) T' →
    (∀ z, some z ∈ T'.decLabels → τ z = τ' (some z)) →
    ∀ ρ' (p' : Path T'), zSum (CAM.ag' ag y) G ε τ' ρ' p' =
      zSum ag G ε τ (h.resBk CAM.R ρ') (h.back CAM.bk p')
  | _, _, .outcome _, _, _, _, _, _, _, _, .here => rfl
  | _, _, .here (.remove _ _ _), _, _, _, _, _, _, _, .here => rfl
  | _, _, .here (.remove y₀ e child), hl, _, _, _, _, hτ, ρ', .cons (.dec i) r' => by
      have hy₀ : y₀ = y := (hl (.remove y₀ e child) List.mem_cons_self).1
      subst hy₀
      have hag : τ y₀ = e.symm (some (τ' none)) := (hl (.remove y₀ e child) List.mem_cons_self).2
      have hres : (Ctx.here (CAM.remove y₀ e child) : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R ρ' =
          CAM.res e child ρ' := rfl
      have hback : (Ctx.here (CAM.remove y₀ e child) : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk
          (.cons (.dec i) r') = Path.cons (t := .decision y₀ child) (.dec (e.symm (some i)))
            (r'.relabelBack (S.addLabelHom ι)) := rfl
      rw [hres, hback]
      have hL := zSum_dec (CAM.ag' ag y₀) G ε τ' (z := none)
        (child := fun i => (child (e.symm (some i))).relabel (S.addLabelHom ι)) ρ' i r'
      have hR := zSum_dec ag G ε τ (z := y₀) (child := child) (CAM.res e child ρ')
        (e.symm (some i)) (r'.relabelBack (S.addLabelHom ι))
      rw [hL, hR, if_neg (show CAM.ag' ag y₀ none ∉ G from hy), if_neg hy, zero_add, zero_add]
      by_cases hi : τ' none = i
      · have hi' : τ y₀ = e.symm (some i) := by rw [hag, hi]
        rw [if_pos (Or.inr hi), if_pos (Or.inr hi')]
        have hz := zSum_relabelA ag (CAM.ag' ag y₀) G ε (CAM.hag ag y₀) τ'
          (t := child (e.symm (some i))) (ρ' i) r'
        rw [← CAM.res_spec e child ρ' i] at hz
        rw [hz]
        exact zSum_congr_tau ag G ε _ _ fun z hz' => (hτ z (GTree.mem_decLabels_decision.2
          (Or.inr ⟨i, (relabel_dec _ _).2 ⟨z, hz', rfl⟩⟩))).symm
      · have hi' : τ y₀ ≠ e.symm (some i) := fun h' => by
          rw [hag] at h'
          exact hi (Option.some.inj (e.symm.injective h'))
        rw [if_neg (fun h' => h'.elim hy hi), if_neg (fun h' => h'.elim hy hi')]
  | _, _, .decision _ _, _, _, _, _, _, _, _, .here => rfl
  | _, _, @Ctx.decision _ _ _ _ _ _ z child child' hc, hl, hwf, hwf', hU, hU', hτ, ρ', .cons (.dec b) p'' => by
      have hlb : ∀ {t t'} (l : CAM ι t t'), ⟨t, t', l⟩ ∈ (hc b).locals →
          l.label = y ∧ CAM.agreeL τ' τ l :=
        fun l hl' => hl l (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hl'⟩)
      have hτb : ∀ z', some z' ∈ (child' b).decLabels → τ z' = τ' (some z') :=
        fun z' hz' => hτ z' (GTree.mem_decLabels_decision.2 (Or.inr ⟨b, hz'⟩))
      have hW := CAM.wZ_out ag y G ε τ' τ hy (.decision z hc) hl hwf hwf' hU hU' hτ ρ'
      have hWb := CAM.wZ_out ag y G ε τ' τ hy (hc b) hlb (hwf.decision _) (hwf'.decision b)
        (hU.step (.dec ((S.addLabelHom ι).actBack b))) (hU'.step (.dec b)) hτb (ρ' b)
      have hih := CAM.zSum_out hy (hc b) hlb (hwf.decision _) (hwf'.decision b)
        (hU.step (.dec ((S.addLabelHom ι).actBack b))) (hU'.step (.dec b)) hτb (ρ' b) p''
      have hres : (Ctx.decision z hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R ρ' =
          fun a => (hc a).resBk CAM.R (ρ' a) := rfl
      have hback : (Ctx.decision z hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk
          (.cons (.dec b) p'') = Path.cons (t := .decision z child)
            (.dec ((S.addLabelHom ι).actBack b)) ((hc b).back CAM.bk p'') := rfl
      rw [hres] at hW
      rw [hres, hback]
      have hL := zSum_dec (CAM.ag' ag y) G ε τ' (z := (S.addLabelHom ι).f z) (child := child') ρ' b p''
      have hR := zSum_dec ag G ε τ (z := z) (child := child)
        (fun a => (hc a).resBk CAM.R (ρ' a)) ((S.addLabelHom ι).actBack b) ((hc b).back CAM.bk p'')
      erw [hL, hR]
      have hτz : τ z = τ' (some z) := hτ z (GTree.mem_decLabels_decision.2 (Or.inl rfl))
      rw [hW, hWb, hih, hτz]
      rfl
  | _, _, .ambiguity _ _, _, _, _, _, _, _, (_, _), .here => rfl
  | _, _, @Ctx.ambiguity _ _ _ _ _ _ κ child child' hc, hl, hwf, hwf', hU, hU', hτ, (i0, ρ'),
      .cons (.amb i) p'' => by
      have hih := CAM.zSum_out hy (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) (hwf.ambiguity i)
        (hwf'.ambiguity i) (hU.step (.amb i)) (hU'.step (.amb i))
        (fun z' hz' => hτ z' (GTree.mem_decLabels_ambiguity.2 ⟨i, hz'⟩)) (ρ' i) p''
      have hres : (Ctx.ambiguity κ hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R (i0, ρ') =
          (i0, fun j => (hc j).resBk CAM.R (ρ' j)) := rfl
      have hback : (Ctx.ambiguity κ hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk
          (.cons (.amb i) p'') = Path.cons (t := .ambiguity κ child) (.amb i) ((hc i).back CAM.bk p'') := rfl
      rw [hres, hback]
      erw [zSum_amb, zSum_amb]
      rw [hih]
  | _, _, .chance _ _ _, _, _, _, _, _, _, _, .here => rfl
  | _, _, @Ctx.chance _ _ _ _ _ _ κ pr child child' hc, hl, hwf, hwf', hU, hU', hτ, ρ', .cons (.chn i) p'' => by
      have hih := CAM.zSum_out hy (hc i)
        (fun l hl' => hl l (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hl'⟩)) (hwf.chance.2.2 i)
        (hwf'.chance.2.2 i) (hU.step (.chn i)) (hU'.step (.chn i))
        (fun z' hz' => hτ z' (GTree.mem_decLabels_chance.2 ⟨i, hz'⟩)) (ρ' i) p''
      have hres : (Ctx.chance κ pr hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).resBk CAM.R ρ' =
          fun j => (hc j).resBk CAM.R (ρ' j) := rfl
      have hback : (Ctx.chance κ pr hc : Ctx (S.addLabelHom ι) (CAM ι) _ _).back CAM.bk
          (.cons (.chn i) p'') = Path.cons (t := .chance κ pr child) (.chn i) ((hc i).back CAM.bk p'') := rfl
      rw [hres, hback]
      erw [zSum_chn, zSum_chn]
      rw [hih]

end out

end RecallPAMt

/-- **odrsuw has the outsiders' form of (PAMci)** -/
theorem odrsuw_PAMoutci : (odrsuw (ownerInfos K)).PAMoutci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy hc1 hU r hr
  have hUT : UniqM (fun _ => True) T := UniqM.of_countLabel fun z _ => hU z
  have hU' := CAM.uniq' h hpos hUT
  have H0 := CAM.some_y_not_mem h q hlab hpos hUT
  obtain ⟨x₀, hx₀, hx₀y⟩ := List.map_eq_singleton_iff.1 hlab
  obtain ⟨t₀, t₀', l₀⟩ := x₀
  cases l₀ with
  | remove y₀ e child =>
    have hy₀ : y₀ = y := hx₀y
    subst hy₀
    show Rb_odrsuw ownerInfo (CAM.ag' ag y₀) G ε T' (q.append r) ≤
      Rb_odrsuw ownerInfo ag G ε T (h.back CAM.bk (q.append r))
    refine pmax_le fun τ' => rmax_le fun r' => ?_
    have hl : ∀ {t t'} (l : Responsibility.CAM ι t t'), ⟨t, t', l⟩ ∈ h.locals →
        l.label = y₀ ∧ CAM.agreeL τ' (CAM.Φ y₀ e τ') l := by
      intro t t' l hl
      rw [hx₀, List.mem_singleton] at hl
      cases hl
      exact ⟨rfl, CAM.Φ_self τ'⟩
    have hτ : ∀ z, some z ∈ T'.decLabels → CAM.Φ y₀ e τ' z = τ' (some z) := fun z hz =>
      CAM.Φ_of_ne τ' (fun e' => H0 (e' ▸ hz))
    rw [pathSum_riskZ_odrsuw_eq_zSum (CAM.ag' ag y₀) G ε τ' hT' hU' r',
      CAM.zSum_out ag y₀ G ε τ' (CAM.Φ y₀ e τ') hy h hl hT hT' hUT hU' hτ r' (q.append r),
      ← pathSum_riskZ_odrsuw_eq_zSum ag G ε (CAM.Φ y₀ e τ') hT hUT]
    exact (le_rmax (fun ρ => pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T (CAM.Φ y₀ e τ') ρ)
      (h.back CAM.bk (q.append r))) (h.resBk CAM.R r')).trans (le_pmax (fun τ => rmax T fun ρ =>
      pathSum ag G T (riskZ_odrsuw ownerInfo ag G ε T τ ρ) (h.back CAM.bk (q.append r))) _)

/-- **eodpsuw has the outsiders' form of (PAMci)** -/
theorem eodpsuw_PAMoutci : (eodpsuw (ownerInfos K)).PAMoutci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy hc1 hU r hr
  have hUT : UniqM (fun _ => True) T := UniqM.of_countLabel fun z _ => hU z
  have hU' := CAM.uniq' h hpos hUT
  have hRU : ∀ {I' : Type} [DecidableEq I'] {S' : Sig} {t : GTree S' O K} (ag₀ : OwnerMap S' I') (G₀ : Group I'),
      UniqM (fun _ => True) t → t.ReachUnique ag₀ G₀ :=
    fun _ _ hu => fun _ _ y₀ q₀ q₁ _ h₀ h₁ _ _ => hu y₀ trivial q₀ q₁ h₀ h₁
  show Rb_eodpsuw ownerInfo (CAM.ag' ag y) G ε T' (q.append r) ≤ Rb_eodpsuw ownerInfo ag G ε T (h.back CAM.bk (q.append r))
  rw [Rb_eodpsuw_eq_Rb_odrsuw_of_reachUnique _ G ε hT' (hRU _ G hU'), Rb_eodpsuw_eq_Rb_odrsuw_of_reachUnique ag G ε hT (hRU ag G hUT)]
  exact odrsuw_PAMoutci S ι ag y hT hT' h ε G q hlab hpos hy hc1 hU r hr

/-- **PLW has the outsiders' form of (PAMci)** -/
theorem eodksuw_PAMoutci : (eodksuw (ownerInfos K)).PAMoutci := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hlab hpos hy hc1 hU r hr
  refine (Rb_eodksuw_le_Rb_eodpsuw ownerInfo _ G ε (q.append r)).trans ?_
  refine (eodpsuw_PAMoutci S ι ag y hT hT' h ε G q hlab hpos hy hc1 hU r hr).trans (le_of_eq ?_)
  exact (eodksuw_eq_eodpsuw_of_ci S ag T ε G (fun z _ => hU z) _).symm

/-! ### (PAMci) for the atom closures -/

/-- **odrsuw.t has (PAMci)** -/
theorem odrsuw_t_PAMci : (odrsuw_t ℚ).PAMci :=
  RF.atomClosure_PAMci _ odrsuw_occOnly odrsuw_PAMci odrsuw_PAMoutci

/-- **eodpsuw.t has (PAMci)** -/
theorem eodpsuw_t_PAMci : (eodpsuw_t K).PAMci :=
  RF.atomClosure_PAMci _ eodpsuw_occOnly eodpsuw_PAMci eodpsuw_PAMoutci

/-- **PLW.t has (PAMci)** -/
theorem eodksuw_t_PAMci : (eodksuw_t K).PAMci :=
  RF.atomClosure_PAMci _ eodksuw_occOnly eodksuw_PAMci eodksuw_PAMoutci

end Responsibility
