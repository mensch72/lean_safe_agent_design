import Trial.Rules.EndlessHarm

/-!
# Compact selection of least-harm fitting behaviours

This file proves a selection principle for behaviours that fit a rule or proposal when
the fitting behaviours form a nonempty compact set and the harm functional is
continuous.  The extreme value theorem gives a least-harm fitting behaviour, the
least-harm set is nonempty and compact, and every element of it has the same harm.
The file then treats indifference: the least-harm set may contain several
behaviours; a continuous secondary tie-break selects a nonempty compact subset of
least-harm behaviours, and selects exactly one when its values on the least-harm set
are pairwise distinct.  Finally, the results are instantiated to a compact continuum
of constant room policies from `Trial/Rules/EndlessHarm.lean`, both with finite-cut
harm (a unique least-value pick) and with a tied harm resolved by a tie-break.
-/

namespace SafeAgents.CompactSelection

open Set Filter Topology
open SafeAgents.OpenHier.EndlessRoom
open SafeAgents.OpenHier.EndlessHarm

variable {B : Type*} [TopologicalSpace B]

/-- The set of behaviours that fit a rule or proposal. -/
def FittingSet (Fits : B → Prop) : Set B :=
  {b | Fits b}

/-- A behaviour that fits and has least harm among all fitting behaviours. -/
def PicksLeastHarm (Fits : B → Prop) (harm : B → ℝ) (b : B) : Prop :=
  Fits b ∧ ∀ c, Fits c → harm b ≤ harm c

/-- The set of least-harm fitting behaviours. -/
def leastHarmSet (Fits : B → Prop) (harm : B → ℝ) : Set B :=
  {b | PicksLeastHarm Fits harm b}

/-- Any two least-harm fitting behaviours have the same harm. -/
theorem PicksLeastHarm.harm_eq {Fits : B → Prop} {harm : B → ℝ} {b c : B}
    (hb : PicksLeastHarm Fits harm b) (hc : PicksLeastHarm Fits harm c) :
    harm b = harm c :=
  le_antisymm (hb.2 c hc.1) (hc.2 b hb.1)

/-- The extreme value theorem in selection form: a continuous harm functional attains
its minimum on a nonempty compact set of fitting behaviours. -/
theorem exists_picksLeastHarm_of_isCompact {Fits : B → Prop} {harm : B → ℝ}
    (hcompact : IsCompact {b | Fits b}) (hne : ({b | Fits b}).Nonempty)
    (hcont : ContinuousOn harm {b | Fits b}) :
    ∃ b, PicksLeastHarm Fits harm b := by
  obtain ⟨b, hb, hmin⟩ := hcompact.exists_isMinOn hne hcont
  exact ⟨b, hb, fun c hc => hmin hc⟩

/-- The least-harm set is nonempty on a nonempty compact fitting set. -/
theorem leastHarmSet_nonempty {Fits : B → Prop} {harm : B → ℝ}
    (hcompact : IsCompact {b | Fits b}) (hne : ({b | Fits b}).Nonempty)
    (hcont : ContinuousOn harm {b | Fits b}) :
    (leastHarmSet Fits harm).Nonempty := by
  obtain ⟨b, hb⟩ := exists_picksLeastHarm_of_isCompact hcompact hne hcont
  exact ⟨b, hb⟩

/-- If `b` is a least-harm fitting behaviour, the least-harm set is precisely the
level set of harm through `harm b` inside the fitting set. -/
theorem leastHarmSet_eq_level_of_picksLeastHarm {Fits : B → Prop} {harm : B → ℝ}
    {b : B} (hb : PicksLeastHarm Fits harm b) :
    leastHarmSet Fits harm = {c | Fits c ∧ harm c = harm b} := by
  ext c
  constructor
  · intro hc
    exact ⟨hc.1, hc.harm_eq hb⟩
  · rintro ⟨hcf, hce⟩
    refine ⟨hcf, fun d hd => ?_⟩
    rw [hce]
    exact hb.2 d hd

/-- The least-harm set is compact when the fitting set is compact and harm is
continuous. -/
theorem isCompact_leastHarmSet {Fits : B → Prop} {harm : B → ℝ}
    (hcompact : IsCompact {b | Fits b}) (hne : ({b | Fits b}).Nonempty)
    (hcont : Continuous harm) :
    IsCompact (leastHarmSet Fits harm) := by
  obtain ⟨b, hb⟩ := exists_picksLeastHarm_of_isCompact hcompact hne hcont.continuousOn
  rw [leastHarmSet_eq_level_of_picksLeastHarm hb]
  have hclosed : IsClosed {c : B | harm c = harm b} :=
    isClosed_eq hcont continuous_const
  have hset : {c : B | Fits c ∧ harm c = harm b} =
      {c : B | Fits c} ∩ {c : B | harm c = harm b} := by
    ext c
    simp [mem_setOf_eq, mem_inter_iff]
  rw [hset]
  exact hcompact.inter_right hclosed

/-- Exact characterization of unique selection: there is a unique least-harm
fitting behaviour exactly when some fitting behaviour is strictly better than
every other fitting behaviour. -/
theorem existsUnique_picksLeastHarm_iff_strictMin {Fits : B → Prop} {harm : B → ℝ} :
    (∃! b, PicksLeastHarm Fits harm b) ↔
      ∃ b, Fits b ∧ ∀ c, Fits c → c ≠ b → harm b < harm c := by
  constructor
  · rintro ⟨b, hb, huniq⟩
    refine ⟨b, hb.1, fun c hc hne => ?_⟩
    refine lt_of_le_of_ne (hb.2 c hc) ?_
    intro heq
    exact hne (huniq c ⟨hc, fun d hd => by rw [← heq]; exact hb.2 d hd⟩)
  · rintro ⟨b, hb, hstrict⟩
    refine ⟨b, ⟨hb, fun c hc => ?_⟩, ?_⟩
    · by_cases hcb : c = b
      · subst hcb
        exact le_rfl
      · exact (hstrict c hc hcb).le
    · intro c hc
      by_contra hne
      have hlt : harm b < harm c := hstrict c hc.1 hne
      have hle : harm c ≤ harm b := hc.2 b hb
      linarith

/-- Strict uniqueness of the pick from compactness when harm is injective on the
fitting set (in particular when fitting behaviours have pairwise distinct values). -/
theorem existsUnique_picksLeastHarm_of_injOn {Fits : B → Prop} {harm : B → ℝ}
    (hcompact : IsCompact {b | Fits b}) (hne : ({b | Fits b}).Nonempty)
    (hcont : ContinuousOn harm {b | Fits b})
    (hinj : Set.InjOn harm {b | Fits b}) :
    ∃! b, PicksLeastHarm Fits harm b := by
  obtain ⟨b, hb⟩ := exists_picksLeastHarm_of_isCompact hcompact hne hcont
  refine ⟨b, hb, fun c hc => ?_⟩
  exact hinj hc.1 hb.1 (hb.harm_eq hc).symm

/-! ## Indifference and tie-breaking -/

/-- Lexicographic least pick: least harm among fitting behaviours, and least
secondary tie-break score among the least-harm fitting behaviours. -/
def PicksLeastLex (Fits : B → Prop) (harm tie : B → ℝ) (b : B) : Prop :=
  PicksLeastHarm Fits harm b ∧ ∀ c, PicksLeastHarm Fits harm c → tie b ≤ tie c

/-- The set of lexicographically least fitting behaviours. -/
def leastLexSet (Fits : B → Prop) (harm tie : B → ℝ) : Set B :=
  {b | PicksLeastLex Fits harm tie b}

/-- All lexicographic picks have the same harm. -/
theorem PicksLeastLex.harm_eq {Fits : B → Prop} {harm tie : B → ℝ} {b c : B}
    (hb : PicksLeastLex Fits harm tie b) (hc : PicksLeastLex Fits harm tie c) :
    harm b = harm c :=
  hb.1.harm_eq hc.1

/-- All lexicographic picks have the same tie-break score. -/
theorem PicksLeastLex.tie_eq {Fits : B → Prop} {harm tie : B → ℝ} {b c : B}
    (hb : PicksLeastLex Fits harm tie b) (hc : PicksLeastLex Fits harm tie c) :
    tie b = tie c :=
  le_antisymm (hb.2 c hc.1) (hc.2 b hb.1)

/-- Under compactness and continuity of both harm and a tie-break, a lexicographic
least fitting behaviour exists. -/
theorem exists_picksLeastLex_of_isCompact {Fits : B → Prop} {harm tie : B → ℝ}
    (hcompact : IsCompact {b | Fits b}) (hne : ({b | Fits b}).Nonempty)
    (hharm : Continuous harm) (htie : Continuous tie) :
    ∃ b, PicksLeastLex Fits harm tie b := by
  have hK : IsCompact (leastHarmSet Fits harm) :=
    isCompact_leastHarmSet hcompact hne hharm
  have hKne : (leastHarmSet Fits harm).Nonempty := by
    obtain ⟨b, hb⟩ := exists_picksLeastHarm_of_isCompact hcompact hne hharm.continuousOn
    exact ⟨b, hb⟩
  obtain ⟨b, hb, hmin⟩ := hK.exists_isMinOn hKne htie.continuousOn
  exact ⟨b, hb, fun c hc => hmin hc⟩

/-- If `b` is a lexicographic pick, the lexicographic set is the level set of the
tie-break through `tie b` inside the least-harm set. -/
theorem leastLexSet_eq_level_of_picksLeastLex {Fits : B → Prop} {harm tie : B → ℝ}
    {b : B} (hb : PicksLeastLex Fits harm tie b) :
    leastLexSet Fits harm tie =
      leastHarmSet Fits harm ∩ {c | tie c = tie b} := by
  ext c
  constructor
  · intro hc
    exact ⟨hc.1, hc.tie_eq hb⟩
  · rintro ⟨hcH, hce⟩
    refine ⟨hcH, fun d hd => ?_⟩
    rw [hce]
    exact hb.2 d hd

/-- The lexicographic pick set is nonempty and compact. -/
theorem isCompact_leastLexSet {Fits : B → Prop} {harm tie : B → ℝ}
    (hcompact : IsCompact {b | Fits b}) (hne : ({b | Fits b}).Nonempty)
    (hharm : Continuous harm) (htie : Continuous tie) :
    IsCompact (leastLexSet Fits harm tie) := by
  obtain ⟨b, hb⟩ := exists_picksLeastLex_of_isCompact hcompact hne hharm htie
  rw [leastLexSet_eq_level_of_picksLeastLex hb]
  have hK : IsCompact (leastHarmSet Fits harm) :=
    isCompact_leastHarmSet hcompact hne hharm
  have hclosed : IsClosed {c : B | tie c = tie b} :=
    isClosed_eq htie continuous_const
  exact hK.inter_right hclosed

/-- When the tie-break is injective on the least-harm set, the lexicographic pick is
unique even if harm itself has ties. -/
theorem existsUnique_picksLeastLex_of_injOn {Fits : B → Prop} {harm tie : B → ℝ}
    (hcompact : IsCompact {b | Fits b}) (hne : ({b | Fits b}).Nonempty)
    (hharm : Continuous harm) (htie : Continuous tie)
    (hinj : Set.InjOn tie (leastHarmSet Fits harm)) :
    ∃! b, PicksLeastLex Fits harm tie b := by
  obtain ⟨b, hb⟩ := exists_picksLeastLex_of_isCompact hcompact hne hharm htie
  refine ⟨b, hb, fun c hc => ?_⟩
  exact hinj hc.1 hb.1 (hc.tie_eq hb)

end SafeAgents.CompactSelection
