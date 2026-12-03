import Responsibility.Results.Cap

/-!
# (IZP′) with a single removed branch holds for the atom closures

(IZP′) as formalised (`RF.IZP'`) removes any number of probability-`0` branches at once, and
the atom closures fail it when two removed branches share a fresh label
(`eodpsuw_t_not_IZP'`, `Results/WeightedInvIZP.lean`; `eodksuw_t_not_IZP'`, `Results/GapsBIZP.lean`).
With a single removed branch (`RF.IZP1'`) the atoms of the labels that survive do not change:
a label `c` of the removed branch `B` is nested only with the labels above the branch (`ancL`,
the decision nodes on the path to the removed branch) and with labels of `B`, and the labels
above the branch lie on one path, so any two of them of one agent are nested in the new tree.
So every union of atoms `M` of the new tree extends to a union of atoms `M̃` of the old tree
that agrees with `M` on the labels of the new tree (`M̃` adds a label of `B` iff some label above
the branch of the same agent lies in `M`), and every union of atoms of the old tree is one of
the new tree.  With a base function that depends on the group only through the membership of
occurring labels (`RF.OccOnly`) and has (IZP′), the atom closure has `RF.IZP1'`
(`RF.atomClosure_IZP1'`): `odrsuw_t_IZP1'`, `eodpsuw_t_IZP1'`, `eodksuw_t_IZP1'` and the caps.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

/-- (IZP′) for a derivation that removes a single probability-`0` branch -/
def IZP1' (R : RF K) : Prop :=
  R.InvariantUnder Responsibility.IZP IZP.bk fun _ _ _ _ _ _ _ T' h =>
    h.locals.length = 1 ∧
      ∀ l ∈ h.locals, ∀ y, l.2.2.removed.countLabel y ≠ 0 → T'.countLabel y = 0

theorem IZP1'_of_IZP' (R : RF K) (h : R.IZP') : R.IZP1' := by
  intro I O _ S ag T T' hT hT' d ε _ G hc q
  exact h S ag hT hT' d ε G hc.2 q

end RF

namespace IZP1

variable {S : Sig} {O : Type}

/-- the labels of the removed branches -/
def remB : {T T' : GTree S O K} → Ctx (SigHom.id S) Responsibility.IZP T T' → List S.Y
  | _, _, .outcome _ => []
  | _, _, .here l => l.removed.decLabels
  | .decision y _, _, .decision _ h => (S.act ((SigHom.id S).f y)).elems.flatMap fun b => remB (h b)
  | .ambiguity ι _, _, .ambiguity _ h => ι.elems.flatMap fun i => remB (h i)
  | .chance ι _ _, _, .chance _ _ h => ι.elems.flatMap fun i => remB (h i)

/-- the labels of the decision nodes above the removed branches -/
def ancL : {T T' : GTree S O K} → Ctx (SigHom.id S) Responsibility.IZP T T' → List S.Y
  | _, _, .outcome _ => []
  | _, _, .here _ => []
  | .decision y _, _, .decision _ h =>
      (S.act ((SigHom.id S).f y)).elems.flatMap fun b =>
        if (h b).locals.isEmpty then [] else y :: ancL (h b)
  | .ambiguity ι _, _, .ambiguity _ h => ι.elems.flatMap fun i => ancL (h i)
  | .chance ι _ _, _, .chance _ _ h => ι.elems.flatMap fun i => ancL (h i)

theorem mem_remB_decision {y : S.Y} {child : S.Act y → GTree S O K}
    {child' : S.Act ((SigHom.id S).f y) → GTree S O K}
    {h : ∀ b, Ctx (SigHom.id S) Responsibility.IZP (child ((SigHom.id S).actBack b)) (child' b)}
    {z : S.Y} :
    z ∈ remB (Ctx.decision (φ := SigHom.id S) y h) ↔ ∃ b, z ∈ remB (h b) := by
  show z ∈ (S.act ((SigHom.id S).f y)).elems.flatMap (fun b => remB (h b)) ↔ _
  rw [List.mem_flatMap]
  exact ⟨fun ⟨b, _, hb⟩ => ⟨b, hb⟩, fun ⟨b, hb⟩ => ⟨b, Ix.mem_elems _ b, hb⟩⟩

theorem mem_remB_ambiguity {ι : Ix} {child child' : ι.T → GTree S O K}
    {h : ∀ i, Ctx (SigHom.id S) Responsibility.IZP (child i) (child' i)} {z : S.Y} :
    z ∈ remB (Ctx.ambiguity (φ := SigHom.id S) ι h) ↔ ∃ i, z ∈ remB (h i) := by
  simp [remB, List.mem_flatMap, Ix.mem_elems]

theorem mem_remB_chance {ι : Ix} {p : ι.T → K} {child child' : ι.T → GTree S O K}
    {h : ∀ i, Ctx (SigHom.id S) Responsibility.IZP (child i) (child' i)} {z : S.Y} :
    z ∈ remB (Ctx.chance (φ := SigHom.id S) ι p h) ↔ ∃ i, z ∈ remB (h i) := by
  simp [remB, List.mem_flatMap, Ix.mem_elems]

theorem mem_ancL_decision {y : S.Y} {child : S.Act y → GTree S O K}
    {child' : S.Act ((SigHom.id S).f y) → GTree S O K}
    {h : ∀ b, Ctx (SigHom.id S) Responsibility.IZP (child ((SigHom.id S).actBack b)) (child' b)}
    {z : S.Y} :
    z ∈ ancL (Ctx.decision (φ := SigHom.id S) y h) ↔
      ∃ b, (h b).locals ≠ [] ∧ (z = y ∨ z ∈ ancL (h b)) := by
  show z ∈ (S.act ((SigHom.id S).f y)).elems.flatMap
    (fun b => if (h b).locals.isEmpty then [] else y :: ancL (h b)) ↔ _
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨b, -, hb⟩
    by_cases he : (h b).locals.isEmpty
    · simp only [he, ite_true] at hb; cases hb
    · simp only [he, Bool.false_eq_true, ite_false] at hb
      exact ⟨b, fun e => he (by rw [e]; rfl), List.mem_cons.1 hb⟩
  · rintro ⟨b, hne, hz⟩
    refine ⟨b, Ix.mem_elems _ b, ?_⟩
    have he : (h b).locals.isEmpty = false := by
      cases e : (h b).locals with
      | nil => exact absurd e hne
      | cons _ _ => rfl
    simp only [he, Bool.false_eq_true, ite_false]
    exact List.mem_cons.2 hz

theorem mem_ancL_ambiguity {ι : Ix} {child child' : ι.T → GTree S O K}
    {h : ∀ i, Ctx (SigHom.id S) Responsibility.IZP (child i) (child' i)} {z : S.Y} :
    z ∈ ancL (Ctx.ambiguity (φ := SigHom.id S) ι h) ↔ ∃ i, z ∈ ancL (h i) := by
  simp [ancL, List.mem_flatMap, Ix.mem_elems]

theorem mem_ancL_chance {ι : Ix} {p : ι.T → K} {child child' : ι.T → GTree S O K}
    {h : ∀ i, Ctx (SigHom.id S) Responsibility.IZP (child i) (child' i)} {z : S.Y} :
    z ∈ ancL (Ctx.chance (φ := SigHom.id S) ι p h) ↔ ∃ i, z ∈ ancL (h i) := by
  simp [ancL, List.mem_flatMap, Ix.mem_elems]

theorem locals_decision {y : S.Y} {child : S.Act y → GTree S O K}
    {child' : S.Act ((SigHom.id S).f y) → GTree S O K}
    {h : ∀ b, Ctx (SigHom.id S) Responsibility.IZP (child ((SigHom.id S).actBack b)) (child' b)} :
    (Ctx.decision (φ := SigHom.id S) y h).locals =
      (S.act ((SigHom.id S).f y)).elems.flatMap fun b => (h b).locals :=
  rfl

theorem locals_ambiguity {ι : Ix} {child child' : ι.T → GTree S O K}
    {h : ∀ i, Ctx (SigHom.id S) Responsibility.IZP (child i) (child' i)} :
    (Ctx.ambiguity (φ := SigHom.id S) ι h).locals = ι.elems.flatMap fun i => (h i).locals := rfl

theorem locals_chance {ι : Ix} {p : ι.T → K} {child child' : ι.T → GTree S O K}
    {h : ∀ i, Ctx (SigHom.id S) Responsibility.IZP (child i) (child' i)} :
    (Ctx.chance (φ := SigHom.id S) ι p h).locals = ι.elems.flatMap fun i => (h i).locals := rfl

/-- a label of a removed branch lies in the removed subtree of some local step -/
theorem mem_remB_iff : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T')
    (z : S.Y), z ∈ remB h ↔ ∃ l ∈ h.locals, z ∈ l.2.2.removed.decLabels
  | _, _, .outcome _, z => by simp [remB, Ctx.locals]
  | _, _, .here l, z => by simp [remB, Ctx.locals]
  | _, _, .decision y h, z => by
      rw [mem_remB_decision, locals_decision]
      simp only [List.mem_flatMap, Ix.mem_elems, true_and]
      constructor
      · rintro ⟨b, hb⟩
        obtain ⟨l, hl, hz⟩ := (mem_remB_iff (h b) z).1 hb
        exact ⟨l, ⟨b, hl⟩, hz⟩
      · rintro ⟨l, ⟨b, hl⟩, hz⟩
        exact ⟨b, (mem_remB_iff (h b) z).2 ⟨l, hl, hz⟩⟩
  | _, _, .ambiguity ι h, z => by
      rw [mem_remB_ambiguity, locals_ambiguity]
      simp only [List.mem_flatMap, Ix.mem_elems, true_and]
      constructor
      · rintro ⟨b, hb⟩
        obtain ⟨l, hl, hz⟩ := (mem_remB_iff (h b) z).1 hb
        exact ⟨l, ⟨b, hl⟩, hz⟩
      · rintro ⟨l, ⟨b, hl⟩, hz⟩
        exact ⟨b, (mem_remB_iff (h b) z).2 ⟨l, hl, hz⟩⟩
  | _, _, .chance ι p h, z => by
      rw [mem_remB_chance, locals_chance]
      simp only [List.mem_flatMap, Ix.mem_elems, true_and]
      constructor
      · rintro ⟨b, hb⟩
        obtain ⟨l, hl, hz⟩ := (mem_remB_iff (h b) z).1 hb
        exact ⟨l, ⟨b, hl⟩, hz⟩
      · rintro ⟨l, ⟨b, hl⟩, hz⟩
        exact ⟨b, (mem_remB_iff (h b) z).2 ⟨l, hl, hz⟩⟩

theorem locals_ne_nil_of_mem_remB {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T')
    {z : S.Y} (hz : z ∈ remB h) : h.locals ≠ [] := by
  obtain ⟨l, hl, -⟩ := (mem_remB_iff h z).1 hz
  exact List.ne_nil_of_mem hl

/-! ### Labels -/

/-- the labels of the new tree occur in the old one -/
theorem dec_sub : ∀ {T T' : GTree S O K} (_ : Ctx (SigHom.id S) Responsibility.IZP T T'),
    ∀ z ∈ T'.decLabels, z ∈ T.decLabels
  | _, _, .outcome _, _, hz => hz
  | _, _, .here l, z, hz => by
      cases l with
      | zero ι p child _ =>
        obtain ⟨i, hi⟩ := GTree.mem_decLabels_chance.1 hz
        exact GTree.mem_decLabels_chance.2 ⟨some i, hi⟩
  | _, _, .decision y h, z, hz => by
      rcases GTree.mem_decLabels_decision.1 hz with e | ⟨a, ha⟩
      · exact GTree.mem_decLabels_decision.2 (Or.inl e)
      · exact GTree.mem_decLabels_decision.2 (Or.inr ⟨a, dec_sub (h a) z ha⟩)
  | _, _, .ambiguity ι h, z, hz => by
      obtain ⟨i, hi⟩ := GTree.mem_decLabels_ambiguity.1 hz
      exact GTree.mem_decLabels_ambiguity.2 ⟨i, dec_sub (h i) z hi⟩
  | _, _, .chance ι p h, z, hz => by
      obtain ⟨i, hi⟩ := GTree.mem_decLabels_chance.1 hz
      exact GTree.mem_decLabels_chance.2 ⟨i, dec_sub (h i) z hi⟩

/-- a label of the old tree outside the removed branches occurs in the new one -/
theorem dec_keep : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T'),
    ∀ z ∈ T.decLabels, z ∉ remB h → z ∈ T'.decLabels
  | _, _, .outcome _, _, hz, _ => hz
  | _, _, .here l, z, hz, hB => by
      cases l with
      | zero ι p child _ =>
        obtain ⟨i, hi⟩ := GTree.mem_decLabels_chance.1 hz
        rcases i with _ | i
        · exact absurd hi hB
        · exact GTree.mem_decLabels_chance.2 ⟨i, hi⟩
  | _, _, .decision y h, z, hz, hB => by
      rcases GTree.mem_decLabels_decision.1 hz with e | ⟨a, ha⟩
      · exact GTree.mem_decLabels_decision.2 (Or.inl e)
      · exact GTree.mem_decLabels_decision.2 (Or.inr ⟨a, dec_keep (h a) z ha
          fun hb => hB (mem_remB_decision.2 ⟨a, hb⟩)⟩)
  | _, _, .ambiguity ι h, z, hz, hB => by
      obtain ⟨i, hi⟩ := GTree.mem_decLabels_ambiguity.1 hz
      exact GTree.mem_decLabels_ambiguity.2 ⟨i, dec_keep (h i) z hi
        fun hb => hB (mem_remB_ambiguity.2 ⟨i, hb⟩)⟩
  | _, _, .chance ι p h, z, hz, hB => by
      obtain ⟨i, hi⟩ := GTree.mem_decLabels_chance.1 hz
      exact GTree.mem_decLabels_chance.2 ⟨i, dec_keep (h i) z hi
        fun hb => hB (mem_remB_chance.2 ⟨i, hb⟩)⟩

/-- the labels above the removed branches occur in the new tree -/
theorem ancL_sub : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T'),
    ∀ z ∈ ancL h, z ∈ T'.decLabels
  | _, _, .outcome _, _, hz => by simp [ancL] at hz
  | _, _, .here _, _, hz => by simp [ancL] at hz
  | _, _, .decision y h, z, hz => by
      obtain ⟨b, -, e | hb⟩ := mem_ancL_decision.1 hz
      · exact GTree.mem_decLabels_decision.2 (Or.inl e)
      · exact GTree.mem_decLabels_decision.2 (Or.inr ⟨b, ancL_sub (h b) z hb⟩)
  | _, _, .ambiguity ι h, z, hz => by
      obtain ⟨i, hi⟩ := mem_ancL_ambiguity.1 hz
      exact GTree.mem_decLabels_ambiguity.2 ⟨i, ancL_sub (h i) z hi⟩
  | _, _, .chance ι p h, z, hz => by
      obtain ⟨i, hi⟩ := mem_ancL_chance.1 hz
      exact GTree.mem_decLabels_chance.2 ⟨i, ancL_sub (h i) z hi⟩

/-! ### Nested pairs -/

/-- the nested pairs of the new tree are nested pairs of the old one -/
theorem nest_sub : ∀ {T T' : GTree S O K} (_ : Ctx (SigHom.id S) Responsibility.IZP T T'),
    ∀ u v : S.Y, (u, v) ∈ T'.nestPairs → (u, v) ∈ T.nestPairs
  | _, _, .outcome _, _, _, hz => hz
  | _, _, .here l, u, v, hz => by
      cases l with
      | zero ι p child _ =>
        obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 hz
        exact GTree.mem_nestPairs_chance.2 ⟨some i, hi⟩
  | _, _, .decision y h, u, v, hz => by
      obtain ⟨a, ha⟩ := GTree.mem_nestPairs_decision.1 hz
      rcases ha with ⟨e, hv⟩ | hp
      · exact GTree.mem_nestPairs_decision.2 ⟨a, Or.inl ⟨e, dec_sub (h a) v hv⟩⟩
      · exact GTree.mem_nestPairs_decision.2 ⟨a, Or.inr (nest_sub (h a) u v hp)⟩
  | _, _, .ambiguity ι h, u, v, hz => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_ambiguity.1 hz
      exact GTree.mem_nestPairs_ambiguity.2 ⟨i, nest_sub (h i) u v hi⟩
  | _, _, .chance ι p h, u, v, hz => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 hz
      exact GTree.mem_nestPairs_chance.2 ⟨i, nest_sub (h i) u v hi⟩

/-- pairs of the old tree outside the removed branches are pairs of the new tree -/
theorem nest_keep : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T'),
    ∀ u v : S.Y, (u, v) ∈ T.nestPairs → u ∉ remB h → v ∉ remB h → (u, v) ∈ T'.nestPairs
  | _, _, .outcome _, _, _, hz, _, _ => hz
  | _, _, .here l, u, v, hz, hu, _ => by
      cases l with
      | zero ι p child _ =>
        obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 hz
        rcases i with _ | i
        · exact absurd (GTree.mem_decLabels_of_nestPairs hi).1 hu
        · exact GTree.mem_nestPairs_chance.2 ⟨i, hi⟩
  | _, _, .decision y h, u, v, hz, hu, hv => by
      obtain ⟨a, ha⟩ := GTree.mem_nestPairs_decision.1 hz
      rcases ha with ⟨e, hva⟩ | hp
      · exact GTree.mem_nestPairs_decision.2 ⟨a, Or.inl ⟨e, dec_keep (h a) v hva
          fun hb => hv (mem_remB_decision.2 ⟨a, hb⟩)⟩⟩
      · exact GTree.mem_nestPairs_decision.2 ⟨a, Or.inr (nest_keep (h a) u v hp
          (fun hb => hu (mem_remB_decision.2 ⟨a, hb⟩))
          (fun hb => hv (mem_remB_decision.2 ⟨a, hb⟩)))⟩
  | _, _, .ambiguity ι h, u, v, hz, hu, hv => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_ambiguity.1 hz
      exact GTree.mem_nestPairs_ambiguity.2 ⟨i, nest_keep (h i) u v hi
        (fun hb => hu (mem_remB_ambiguity.2 ⟨i, hb⟩)) (fun hb => hv (mem_remB_ambiguity.2 ⟨i, hb⟩))⟩
  | _, _, .chance ι p h, u, v, hz, hu, hv => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 hz
      exact GTree.mem_nestPairs_chance.2 ⟨i, nest_keep (h i) u v hi
        (fun hb => hu (mem_remB_chance.2 ⟨i, hb⟩)) (fun hb => hv (mem_remB_chance.2 ⟨i, hb⟩))⟩

/-- with the labels of the removed branches absent from the new tree, a pair starting in a
removed branch stays there -/
theorem nest_rem : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T'),
    (∀ z ∈ remB h, z ∉ T'.decLabels) →
    ∀ u v : S.Y, (u, v) ∈ T.nestPairs → u ∈ remB h → v ∈ remB h
  | _, _, .outcome _, _, _, _, _, hu => by simp [remB] at hu
  | _, _, .here l, hc, u, v, hz, hu => by
      cases l with
      | zero ι p child _ =>
        obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 hz
        rcases i with _ | i
        · exact (GTree.mem_decLabels_of_nestPairs hi).2
        · exact absurd (GTree.mem_decLabels_chance.2 ⟨i, (GTree.mem_decLabels_of_nestPairs hi).1⟩)
            (hc u hu)
  | _, _, .decision y h, hc, u, v, hz, hu => by
      obtain ⟨a, ha⟩ := GTree.mem_nestPairs_decision.1 hz
      rcases ha with ⟨e, -⟩ | hp
      · subst e
        exact absurd (GTree.mem_decLabels_decision.2 (Or.inl rfl)) (hc _ hu)
      · have huA : u ∈ remB (h a) := by
          by_contra hn
          exact hc u hu (GTree.mem_decLabels_decision.2 (Or.inr ⟨a,
            dec_keep (h a) u (GTree.mem_decLabels_of_nestPairs hp).1 hn⟩))
        exact mem_remB_decision.2 ⟨a, nest_rem (h a) (fun z hz' hz'' => hc z
          (mem_remB_decision.2 ⟨a, hz'⟩) (GTree.mem_decLabels_decision.2 (Or.inr ⟨a, hz''⟩)))
          u v hp huA⟩
  | _, _, .ambiguity ι h, hc, u, v, hz, hu => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_ambiguity.1 hz
      have huA : u ∈ remB (h i) := by
        by_contra hn
        exact hc u hu (GTree.mem_decLabels_ambiguity.2 ⟨i,
          dec_keep (h i) u (GTree.mem_decLabels_of_nestPairs hi).1 hn⟩)
      exact mem_remB_ambiguity.2 ⟨i, nest_rem (h i) (fun z hz' hz'' => hc z
        (mem_remB_ambiguity.2 ⟨i, hz'⟩) (GTree.mem_decLabels_ambiguity.2 ⟨i, hz''⟩)) u v hi huA⟩
  | _, _, .chance ι p h, hc, u, v, hz, hu => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 hz
      have huA : u ∈ remB (h i) := by
        by_contra hn
        exact hc u hu (GTree.mem_decLabels_chance.2 ⟨i,
          dec_keep (h i) u (GTree.mem_decLabels_of_nestPairs hi).1 hn⟩)
      exact mem_remB_chance.2 ⟨i, nest_rem (h i) (fun z hz' hz'' => hc z
        (mem_remB_chance.2 ⟨i, hz'⟩) (GTree.mem_decLabels_chance.2 ⟨i, hz''⟩)) u v hi huA⟩

/-- a pair from outside into a removed branch starts above the branch -/
theorem nest_into : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T'),
    (∀ z ∈ remB h, z ∉ T'.decLabels) →
    ∀ u v : S.Y, (u, v) ∈ T.nestPairs → u ∉ remB h → v ∈ remB h → u ∈ ancL h
  | _, _, .outcome _, _, _, _, _, _, hv => by simp [remB] at hv
  | _, _, .here l, hc, u, v, hz, hu, hv => by
      cases l with
      | zero ι p child _ =>
        obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 hz
        rcases i with _ | i
        · exact absurd (GTree.mem_decLabels_of_nestPairs hi).1 hu
        · exact absurd (GTree.mem_decLabels_chance.2 ⟨i, (GTree.mem_decLabels_of_nestPairs hi).2⟩)
            (hc v hv)
  | _, _, .decision y h, hc, u, v, hz, hu, hv => by
      obtain ⟨a, ha⟩ := GTree.mem_nestPairs_decision.1 hz
      rcases ha with ⟨e, hva⟩ | hp
      · subst e
        have hvA : v ∈ remB (h a) := by
          by_contra hn
          exact hc v hv (GTree.mem_decLabels_decision.2 (Or.inr ⟨a, dec_keep (h a) v hva hn⟩))
        exact mem_ancL_decision.2 ⟨a, locals_ne_nil_of_mem_remB (h a) hvA, Or.inl rfl⟩
      · have hvA : v ∈ remB (h a) := by
          by_contra hn
          exact hc v hv (GTree.mem_decLabels_decision.2 (Or.inr ⟨a,
            dec_keep (h a) v (GTree.mem_decLabels_of_nestPairs hp).2 hn⟩))
        exact mem_ancL_decision.2 ⟨a, locals_ne_nil_of_mem_remB (h a) hvA, Or.inr
          (nest_into (h a) (fun z hz' hz'' => hc z (mem_remB_decision.2 ⟨a, hz'⟩)
            (GTree.mem_decLabels_decision.2 (Or.inr ⟨a, hz''⟩))) u v hp
            (fun hb => hu (mem_remB_decision.2 ⟨a, hb⟩)) hvA)⟩
  | _, _, .ambiguity ι h, hc, u, v, hz, hu, hv => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_ambiguity.1 hz
      have hvA : v ∈ remB (h i) := by
        by_contra hn
        exact hc v hv (GTree.mem_decLabels_ambiguity.2 ⟨i,
          dec_keep (h i) v (GTree.mem_decLabels_of_nestPairs hi).2 hn⟩)
      exact mem_ancL_ambiguity.2 ⟨i, nest_into (h i) (fun z hz' hz'' => hc z
        (mem_remB_ambiguity.2 ⟨i, hz'⟩) (GTree.mem_decLabels_ambiguity.2 ⟨i, hz''⟩)) u v hi
        (fun hb => hu (mem_remB_ambiguity.2 ⟨i, hb⟩)) hvA⟩
  | _, _, .chance ι p h, hc, u, v, hz, hu, hv => by
      obtain ⟨i, hi⟩ := GTree.mem_nestPairs_chance.1 hz
      have hvA : v ∈ remB (h i) := by
        by_contra hn
        exact hc v hv (GTree.mem_decLabels_chance.2 ⟨i,
          dec_keep (h i) v (GTree.mem_decLabels_of_nestPairs hi).2 hn⟩)
      exact mem_ancL_chance.2 ⟨i, nest_into (h i) (fun z hz' hz'' => hc z
        (mem_remB_chance.2 ⟨i, hz'⟩) (GTree.mem_decLabels_chance.2 ⟨i, hz''⟩)) u v hi
        (fun hb => hu (mem_remB_chance.2 ⟨i, hb⟩)) hvA⟩

/-! ### A single removed branch: the labels above it lie on one path -/

theorem flatMap_length_one {α β : Type} (f : α → List β) : ∀ (l : List α),
    (l.flatMap f).length = 1 → ∃ a ∈ l, (f a).length = 1 ∧ ∀ b ∈ l, b ≠ a → f b = []
  | [], h => by simp at h
  | a :: t, h => by
      rw [List.flatMap_cons, List.length_append] at h
      rcases Nat.eq_zero_or_pos (f a).length with h0 | hpos
      · rw [h0, zero_add] at h
        obtain ⟨a', ha', h1, h2⟩ := flatMap_length_one f t h
        refine ⟨a', List.mem_cons_of_mem _ ha', h1, fun b hb hne => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact List.length_eq_zero_iff.1 h0
        · exact h2 b hb hne
      · have h1 : (f a).length = 1 := by omega
        have h2 : (t.flatMap f).length = 0 := by omega
        refine ⟨a, List.mem_cons_self, h1, fun b hb hne => ?_⟩
        rcases List.mem_cons.1 hb with rfl | hb
        · exact absurd rfl hne
        · rw [List.length_eq_zero_iff, List.flatMap_eq_nil_iff] at h2
          exact h2 b hb

/-- the labels above a single removed branch are pairwise nested in the new tree -/
theorem ancL_chain : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T'),
    h.locals.length = 1 → ∀ x ∈ ancL h, ∀ u ∈ ancL h,
      x = u ∨ (x, u) ∈ T'.nestPairs ∨ (u, x) ∈ T'.nestPairs
  | _, _, .outcome _, _, x, hx, _, _ => by simp [ancL] at hx
  | _, _, .here _, _, x, hx, _, _ => by simp [ancL] at hx
  | _, _, .decision y h, hl, x, hx, u, hu => by
      rw [locals_decision] at hl
      obtain ⟨b0, -, h1, h2⟩ := flatMap_length_one (fun b => (h b).locals) _ hl
      have hb : ∀ b, (h b).locals ≠ [] → b = b0 := fun b hb => by
        by_contra hne
        exact hb (h2 b (Ix.mem_elems _ b) hne)
      obtain ⟨bx, hbx, hxx⟩ := mem_ancL_decision.1 hx
      obtain ⟨bu, hbu, huu⟩ := mem_ancL_decision.1 hu
      have e1 := hb bx hbx
      have e2 := hb bu hbu
      subst bx
      subst bu
      rcases hxx with ex | hx' <;> rcases huu with eu | hu'
      · exact Or.inl (ex.trans eu.symm)
      · subst ex
        exact Or.inr (Or.inl (GTree.mem_nestPairs_decision.2
          ⟨b0, Or.inl ⟨rfl, ancL_sub (h b0) u hu'⟩⟩))
      · subst eu
        exact Or.inr (Or.inr (GTree.mem_nestPairs_decision.2
          ⟨b0, Or.inl ⟨rfl, ancL_sub (h b0) x hx'⟩⟩))
      · rcases ancL_chain (h b0) h1 x hx' u hu' with e | p | p
        · exact Or.inl e
        · exact Or.inr (Or.inl (GTree.mem_nestPairs_decision.2 ⟨b0, Or.inr p⟩))
        · exact Or.inr (Or.inr (GTree.mem_nestPairs_decision.2 ⟨b0, Or.inr p⟩))
  | _, _, .ambiguity ι h, hl, x, hx, u, hu => by
      rw [locals_ambiguity] at hl
      obtain ⟨b0, -, h1, h2⟩ := flatMap_length_one (fun b => (h b).locals) _ hl
      obtain ⟨bx, hx'⟩ := mem_ancL_ambiguity.1 hx
      obtain ⟨bu, hu'⟩ := mem_ancL_ambiguity.1 hu
      have hb : ∀ b z, z ∈ ancL (h b) → b = b0 := fun b z hz => by
        by_contra hne
        have e := h2 b (Ix.mem_elems _ b) hne
        exact ancL_nil_of_locals (h b) e z hz
      have e1 := hb bx x hx'
      have e2 := hb bu u hu'
      subst bx
      subst bu
      rcases ancL_chain (h b0) h1 x hx' u hu' with e | p | p
      · exact Or.inl e
      · exact Or.inr (Or.inl (GTree.mem_nestPairs_ambiguity.2 ⟨b0, p⟩))
      · exact Or.inr (Or.inr (GTree.mem_nestPairs_ambiguity.2 ⟨b0, p⟩))
  | _, _, .chance ι p h, hl, x, hx, u, hu => by
      rw [locals_chance] at hl
      obtain ⟨b0, -, h1, h2⟩ := flatMap_length_one (fun b => (h b).locals) _ hl
      obtain ⟨bx, hx'⟩ := mem_ancL_chance.1 hx
      obtain ⟨bu, hu'⟩ := mem_ancL_chance.1 hu
      have hb : ∀ b z, z ∈ ancL (h b) → b = b0 := fun b z hz => by
        by_contra hne
        have e := h2 b (Ix.mem_elems _ b) hne
        exact ancL_nil_of_locals (h b) e z hz
      have e1 := hb bx x hx'
      have e2 := hb bu u hu'
      subst bx
      subst bu
      rcases ancL_chain (h b0) h1 x hx' u hu' with e | p | p
      · exact Or.inl e
      · exact Or.inr (Or.inl (GTree.mem_nestPairs_chance.2 ⟨b0, p⟩))
      · exact Or.inr (Or.inr (GTree.mem_nestPairs_chance.2 ⟨b0, p⟩))
where
  /-- no local steps, no labels above them -/
  ancL_nil_of_locals : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) Responsibility.IZP T T'),
      h.locals = [] → ∀ z, z ∉ ancL h
    | _, _, .outcome _, _, z, hz => by simp [ancL] at hz
    | _, _, .here _, _, z, hz => by simp [ancL] at hz
    | _, _, .decision y h, hl, z, hz => by
        obtain ⟨b, hb, -⟩ := mem_ancL_decision.1 hz
        rw [locals_decision, List.flatMap_eq_nil_iff] at hl
        exact hb (hl b (Ix.mem_elems _ b))
    | _, _, .ambiguity ι h, hl, z, hz => by
        obtain ⟨b, hb⟩ := mem_ancL_ambiguity.1 hz
        rw [locals_ambiguity, List.flatMap_eq_nil_iff] at hl
        exact ancL_nil_of_locals (h b) (hl b (Ix.mem_elems _ b)) z hb
    | _, _, .chance ι p h, hl, z, hz => by
        obtain ⟨b, hb⟩ := mem_ancL_chance.1 hz
        rw [locals_chance, List.flatMap_eq_nil_iff] at hl
        exact ancL_nil_of_locals (h b) (hl b (Ix.mem_elems _ b)) z hb

end IZP1

namespace RF

open IZP1

variable (R : RF K)

/-- **(IZP′) with a single removed branch for an atom closure** -/
theorem atomClosure_IZP1' (hO : R.OccOnly) (hR : R.IZP') : R.atomClosure.IZP1' := by
  intro I O _ S ag T T' hT hT' h ε _ G hcond q
  obtain ⟨hlen, hc⟩ := hcond
  -- the labels of the removed branch do not occur in the new tree
  have hcB : ∀ z ∈ remB h, z ∉ T'.decLabels := fun z hz hz' => by
    obtain ⟨l, hl, hzl⟩ := (mem_remB_iff h z).1 hz
    exact GTree.countLabel_ne_zero_of_mem_decLabels hz' (hc l hl z
      (GTree.countLabel_ne_zero_of_mem_decLabels hzl))
  -- unions of atoms of the old tree are unions of atoms of the new tree
  have hold : ∀ M ∈ atomSets ag T G, M ∈ atomSets ag T' G := fun M hM =>
    mem_atomSets.2 ⟨(mem_atomSets.1 hM).1, fun pr hpr he =>
      (mem_atomSets.1 hM).2 pr (nest_sub h pr.1 pr.2 hpr) he⟩
  -- unions of atoms of the new tree extend to unions of atoms of the old tree
  have hnew : ∀ M ∈ atomSets ag T' G, ∃ M' ∈ atomSets ag T G,
      ∀ z ∈ T'.decLabels, (z ∈ M ↔ z ∈ M') := by
    intro M hM
    have hcl := (mem_atomSets.1 hM).2
    have hML := (mem_atomSets.1 hM).1
    classical
    let M' : Finset S.Y := M.filter (fun z => z ∉ remB h) ∪
      (labelsOf ag G).filter (fun c => c ∈ remB h ∧ ∃ x ∈ ancL h, x ∈ M ∧ ag x = ag c)
    have hmem : ∀ z, z ∈ M' ↔ (z ∈ M ∧ z ∉ remB h) ∨
        (z ∈ labelsOf ag G ∧ z ∈ remB h ∧ ∃ x ∈ ancL h, x ∈ M ∧ ag x = ag z) := fun z => by
      simp only [M', Finset.mem_union, Finset.mem_filter]
    refine ⟨M', mem_atomSets.2 ⟨fun z hz => ?_, fun pr hpr he => ?_⟩, fun z hz => ?_⟩
    · rcases (hmem z).1 hz with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact hML h1
      · exact h1
    · obtain ⟨u, v⟩ := pr
      simp only at he ⊢
      by_cases hu : u ∈ remB h
      · have hv := nest_rem h hcB u v hpr hu
        rw [hmem, hmem]
        have hlab : u ∈ labelsOf ag G ↔ v ∈ labelsOf ag G := by
          rw [mem_labelsOf, mem_labelsOf, he]
        simp only [hu, hv, not_true_eq_false, and_false, false_or, true_and, he, hlab]
      · by_cases hv : v ∈ remB h
        · have hua := nest_into h hcB u v hpr hu hv
          rw [hmem, hmem]
          simp only [hu, hv, not_false_eq_true, and_true, not_true_eq_false, and_false, false_or,
            true_and]
          constructor
          · rintro (huM | ⟨-, hc', -⟩)
            · exact ⟨mem_labelsOf.2 (he ▸ mem_labelsOf.1 (hML huM)), u, hua, huM, he⟩
            · exact hc'.elim
          · rintro ⟨-, x, hx, hxM, hxag⟩
            left
            rcases ancL_chain h hlen x hx u hua with e | p | p
            · exact e ▸ hxM
            · exact (hcl (x, u) p (hxag.trans he.symm)).1 hxM
            · exact (hcl (u, x) p (he.trans hxag.symm)).2 hxM
        · have hp := nest_keep h u v hpr hu hv
          rw [hmem, hmem]
          simp only [hu, hv, not_false_eq_true, and_true, false_and, and_false, or_false]
          exact hcl (u, v) hp he
    · have hzB : z ∉ remB h := fun hb => hcB z hb hz
      rw [hmem]
      simp only [hzB, not_false_eq_true, and_true, false_and, and_false, or_false]
  have hneg : ∀ M ∈ atomSets ag T' G, ∃ M' ∈ atomSets ag T G,
      R.Rb S (agFict ag M) T' ε {none} q = R.Rb S (agFict ag M') T' ε {none} q ∧
        R.Rf S (agFict ag M) T' ε {none} q = R.Rf S (agFict ag M') T' ε {none} q := by
    intro M hM
    obtain ⟨M', hM', hag⟩ := hnew M hM
    refine ⟨M', hM', hO S (agFict ag M) (agFict ag M') T' ε {none} {none} (fun z hz => ?_) q⟩
    rw [agFict_mem_iff, agFict_mem_iff]
    exact hag z hz
  constructor
  · intro hq
    apply le_antisymm
    · refine R.atomClosure_Rb_le ag T' ε fun M hM => ?_
      obtain ⟨M', hM', e1, -⟩ := hneg M hM
      rw [e1, (hR S (agFict ag M') hT hT' h ε {none} hc q).1 hq]
      exact R.le_atomClosure_Rb ag T ε hM' _
    · refine R.atomClosure_Rb_le ag T ε fun M hM => ?_
      rw [← (hR S (agFict ag M) hT hT' h ε {none} hc q).1 hq]
      exact R.le_atomClosure_Rb ag T' ε (hold M hM) q
  · intro hq
    apply le_antisymm
    · refine R.atomClosure_Rf_le ag T' ε fun M hM => ?_
      obtain ⟨M', hM', -, e2⟩ := hneg M hM
      rw [e2, (hR S (agFict ag M') hT hT' h ε {none} hc q).2 hq]
      exact R.le_atomClosure_Rf ag T ε hM' _
    · refine R.atomClosure_Rf_le ag T ε fun M hM => ?_
      rw [← (hR S (agFict ag M) hT hT' h ε {none} hc q).2 hq]
      exact R.le_atomClosure_Rf ag T' ε (hold M hM) q

end RF

/-- **odrsuw.t satisfies (IZP′) for a single removed branch** -/
theorem odrsuw_t_IZP1' : (odrsuw_t ℚ).IZP1' := RF.atomClosure_IZP1' _ odrsuw_occOnly odrsuw_IZP'
/-- **eodpsuw.t satisfies (IZP′) for a single removed branch** -/
theorem eodpsuw_t_IZP1' : (eodpsuw_t K).IZP1' := RF.atomClosure_IZP1' _ eodpsuw_occOnly eodpsuw_IZP'
/-- **PLW.t satisfies (IZP′) for a single removed branch** -/
theorem eodksuw_t_IZP1' : (eodksuw_t K).IZP1' := RF.atomClosure_IZP1' _ eodksuw_occOnly eodksuw_IZP'

theorem odrsuw_tv_IZP1' : (odrsuw_tv ℚ).IZP1' := (odrsuw_t ℚ).map_InvariantUnder _ odrsuw_t_IZP1'
theorem eodpsuw_tv_IZP1' : (eodpsuw_tv ℚ).IZP1' := (eodpsuw_t ℚ).map_InvariantUnder _ eodpsuw_t_IZP1'
theorem eodksuw_tv_IZP1' : (eodksuw_tv ℚ).IZP1' := (eodksuw_t ℚ).map_InvariantUnder _ eodksuw_t_IZP1'

end Responsibility
