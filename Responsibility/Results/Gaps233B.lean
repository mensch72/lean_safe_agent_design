import Responsibility.Results.Gaps233A

/-!
# Round 4 (agent C): (SEQ) for the (GSM) closures

`RF.closure_SEQ`: the (GSM) closure `R^c(G) = max_{H ⊆ G} R(H)` has (SEQ) if `R` has (SEQ),
is nonnegative, depends on the group only through membership at the labels occurring in a tree
(`RF.RbOcc`), and satisfies the part of (SEQ) for groups *without* the hole's member `i`
(`RF.SEQout`: values outside the hole are kept, values inside the hole, at the lottery and in
the hole taken alone vanish).  This is the argument of `odrsuw_g_SEQ` (`Results/CalbSeq.lean`) for
an abstract base: a subgroup containing `i` owns the hole and the path to it, so (SEQ) applies
to it and its value in the hole alone is the group's; a subgroup without `i` owns neither.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace RF

variable (R : RF K)

/-- the part of (SEQ) for groups without the hole's member -/
def SEQout : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (G : Group I) (i : I)
    (ε : Event O) [DecidablePred ε] (T T' u : GTree S O K) (σ₀ : Profile S)
    (g : Graft u (u.play σ₀) T T') (pw : Path T) (pw' : Path T'), g.IsHole pw pw' → T.WF →
    i ∉ G → u.isDecision = true → (∀ z ∈ u.decLabels, ag z = i) → u.ambFree = true →
    (∀ (σ : Profile S) (r : Res u), wlike ε σ₀ u r ≤ wlike ε σ u r) →
    (∀ z ∈ T'.decLabels, z ∉ u.decLabels) →
    (∀ (x : Path T) (z : S.Y), x.subtree.label? = some z → z ∈ u.decLabels →
      ∃ q : Path pw.subtree, x = pw.append q) →
    Path.clean ag {i} pw = true →
    (∀ q' : Path T', g.out q' = true → q'.subtree.isOutcome = true →
      R.Rb S ag T' ε G q' = R.Rb S ag T ε G (g.back q')) ∧
    (∀ (q : Path pw.subtree) (q' : Path pw'.subtree), q.subtree.isOutcome = true →
      q'.subtree.isOutcome = true →
      R.Rb S ag T ε G (pw.append q) = 0 ∧ R.Rb S ag T' ε G (pw'.append q') = 0 ∧
        R.Rb S ag pw.subtree ε G q = 0)

/-- backward values depend on the group only through membership at the occurring labels -/
def RbOcc : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (t : GTree S O K) (ε : Event O)
    [DecidablePred ε] (H G : Group I), (∀ y ∈ t.decLabels, ag y ∈ H ↔ ag y ∈ G) →
    ∀ p : Path t, R.Rb S ag t ε H p = R.Rb S ag t ε G p

/-- backward values are nonnegative -/
def RbNonneg : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O)
    [DecidablePred ε] (G : Group I) (p : Path T), 0 ≤ R.Rb S ag T ε G p

/-- **The (GSM) closure keeps (SEQ)** -/
theorem closure_SEQ (hS : R.SEQ) (hO : R.SEQout) (hocc : R.RbOcc) (hnn : R.RbNonneg) :
    R.closure.SEQ := by
  intro I O _ S ag G i ε _ T T' u σ₀ g pw pw' hp hwf hi hdec hown hamb hopt hctx hS2 hclean
  have hs1 := hp.subtree.1
  have caseA := fun (H : Group I) (hiH : i ∈ H) =>
    hS S ag H i ε T T' u σ₀ g pw pw' hp hwf hiH hdec hown hamb hopt hctx hS2 hclean
  have caseB := fun (H : Group I) (hiH : i ∉ H) =>
    hO S ag H i ε T T' u σ₀ g pw pw' hp hwf hiH hdec hown hamb hopt hctx hS2 hclean
  have hoccS : ∀ H : Group I, i ∈ H → ∀ q : Path pw.subtree,
      R.Rb S ag pw.subtree ε H q = R.Rb S ag pw.subtree ε G q := fun H hiH q =>
    hocc S ag pw.subtree ε H G (fun y hy => by
      have hyi := hown y (hs1 ▸ hy)
      exact iff_of_true (hyi ▸ hiH) (hyi ▸ hi)) q
  refine ⟨fun q' hq ho => ?_, fun q q' hqo hqo' => ?_⟩
  · apply le_antisymm
    · refine R.closure_Rb_le ag T' ε fun H hH => ?_
      have e : R.Rb S ag T' ε H q' = R.Rb S ag T ε H (g.back q') := by
        by_cases hiH : i ∈ H
        · exact (caseA H hiH).1 q' hq ho
        · exact (caseB H hiH).1 q' hq ho
      rw [e]; exact R.le_closure_Rb ag T ε hH _
    · refine R.closure_Rb_le ag T ε fun H hH => ?_
      have e : R.Rb S ag T' ε H q' = R.Rb S ag T ε H (g.back q') := by
        by_cases hiH : i ∈ H
        · exact (caseA H hiH).1 q' hq ho
        · exact (caseB H hiH).1 q' hq ho
      rw [← e]; exact R.le_closure_Rb ag T' ε hH _
  · have hB : R.closure.Rb S ag pw.subtree ε G q = R.Rb S ag pw.subtree ε G q := by
      apply le_antisymm
      · refine R.closure_Rb_le ag _ ε fun H _ => ?_
        by_cases hiH : i ∈ H
        · rw [hoccS H hiH q]
        · rw [((caseB H hiH).2 q q' hqo hqo').2.2]; exact hnn S ag _ ε G q
      · exact R.le_closure_Rb ag _ ε subset_rfl q
    rw [hB]
    have hnn' : 0 ≤ R.closure.Rb S ag T' ε G (pw'.append q') :=
      (hnn S ag T' ε ∅ _).trans (R.le_closure_Rb ag T' ε (Finset.empty_subset G) _)
    have hB0 := hnn S ag pw.subtree ε G q
    apply le_antisymm
    · refine R.closure_Rb_le ag T ε fun H hH => ?_
      by_cases hiH : i ∈ H
      · rw [(caseA H hiH).2 q q' hqo hqo', hoccS H hiH q]
        linarith [R.le_closure_Rb ag T' ε hH (pw'.append q')]
      · rw [((caseB H hiH).2 q q' hqo hqo').1]
        linarith
    · have key : R.closure.Rb S ag T' ε G (pw'.append q') ≤
          R.closure.Rb S ag T ε G (pw.append q) - R.Rb S ag pw.subtree ε G q := by
        refine R.closure_Rb_le ag T' ε fun H hH => ?_
        by_cases hiH : i ∈ H
        · have e := (caseA H hiH).2 q q' hqo hqo'
          rw [hoccS H hiH q] at e
          linarith [R.le_closure_Rb ag T ε hH (pw.append q)]
        · rw [((caseB H hiH).2 q q' hqo hqo').2.1]
          have hall : R.Rb S ag pw.subtree ε G q ≤ R.closure.Rb S ag T ε G (pw.append q) := by
            refine le_trans ?_ (R.le_closure_Rb ag T ε subset_rfl (pw.append q))
            rw [(caseA G hi).2 q q' hqo hqo']
            linarith [hnn S ag T' ε G (pw'.append q')]
          linarith
      linarith

end RF

end Responsibility
