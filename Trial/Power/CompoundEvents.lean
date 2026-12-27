import SafeAgents.Power.EndlessKernels
import Trial.Power.CompoundVerdicts

/-!
# The count in which only events of some models count

The public note "A candidate power metric for a hierarchy of models" names a variant that counts
goals at coarse events only.

* `Hierarchy.eventCount I`: a goal may end only at an event of a model in `I`; the terms are those
  of `Hierarchy.count`. With all models it is that count (`eventCount_univ`).
* **`rootCount`**: only events of the coarsest model count. For it (H1) holds as worded, for every
  multiplicative term that splits (`axiomH1_rootCount`): a consistent refinement with capabilities
  in proportion to the volumes changes nothing. For the count of all events (H1) fails as worded
  (`not_axiomH1`), because the goals that end inside the new model are new.
* (H3) holds for it too, for `ζ ≥ 1` (`axiomH3_rootCount`).
* What this variant gives up: a fine model then says only how well the coarse events can be reached.
  What a person can do inside the stretch of a coarse move does not count.
-/

namespace SafeAgents

variable {K D H A Ar : Type}

namespace Hierarchy

variable {ι : Type} {St : ι → Type} [Field K]

open Classical in
/-- **The weight of the goal that ends at a situation, if only events of the models `I` count.**
At the edge it is the value there. Elsewhere it is 1 if the present state is an event of a model in
`I` and is not handed over to a model in `I` (which then has the same event as its own), and 0
otherwise.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `I`: the models whose events count
* `Vbar`: the values at the edge
* the last argument: a situation

The result is a scalar. -/
noncomputable def eventConst (Hy : Hierarchy K D H A Ar ι St) (I : ι → Prop) (Vbar : Sit ι St → K) :
    Sit ι St → K
  | [] => Vbar []
  | ix :: up =>
    if (Hy.model ix.1).terminal ix.2 then
      if (Hy.hand (ix :: up)).isSome then 0 else Vbar (ix :: up)
    else if I ix.1 ∧ ∀ cμ, Hy.enter ix.1 ix.2 = some cμ → ¬ I cμ.1 then 1 else 0

/-- **The count in which only events of the models `I` count**: the finer models tell with which
probability a goal can be reached, but a goal ends at an event of a model in `I`. With
`I = (· = Hy.root)` only events of the coarsest model count; with all models it is
`Hierarchy.count` (`eventCount_univ`).

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `I`: the models whose events count
* `term`, `p₀`, `disc`, `Vbar`, `h`: as in `Hierarchy.count`

The result is a function on the situations. -/
noncomputable def eventCount (Hy : Hierarchy K D H A Ar ι St) (I : ι → Prop) (term : K → K → K)
    (p₀ : K) (disc : D → K) (Vbar : H → Sit ι St → K) (h : H) : Sit ι St → K :=
  linSolve Hy.rank (Hy.eventConst I (Vbar h)) (Hy.countKern term p₀ disc h)

variable {Hy : Hierarchy K D H A Ar ι St}

open Classical in
/-- The weight at a chain.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `Hy`: the hierarchy (implicit)
* `I`, `Vbar`: as in `Hierarchy.eventConst`
* `ix`, `up`: the finest state and the chain above it

The result is the definition, spelled out. -/
theorem eventConst_cons (I : ι → Prop) (Vbar : Sit ι St → K) (ix : Σ i, St i) (up : Sit ι St) :
    Hy.eventConst I Vbar (ix :: up) = if (Hy.model ix.1).terminal ix.2 then
      if (Hy.hand (ix :: up)).isSome then 0 else Vbar (ix :: up)
    else if I ix.1 ∧ ∀ cμ, Hy.enter ix.1 ix.2 = some cμ → ¬ I cμ.1 then 1 else 0 := rfl

/-- If the events of all models count, this is the count.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `Hy`: the hierarchy (implicit)
* `term`, `p₀`, `disc`, `Vbar`, `h`: as in `Hierarchy.count`

The result is an equality of functions. -/
theorem eventCount_univ (term : K → K → K) (p₀ : K) (disc : D → K) (Vbar : H → Sit ι St → K)
    (h : H) : Hy.eventCount (fun _ => True) term p₀ disc Vbar h = Hy.count term p₀ disc Vbar h := by
  unfold eventCount count
  congr 1
  funext s
  cases s with
  | nil => simp [eventConst, countConst, hand, atEdge]
  | cons ix up =>
    cases ht : (Hy.model ix.1).terminal ix.2 with
    | true => simp [eventConst, countConst, atEdge, ht]
    | false =>
      cases he : Hy.enter ix.1 ix.2 with
      | none => simp [eventConst, countConst, hand_cons, enterStep, atEdge, ht, he]
      | some cμ => simp [eventConst, countConst, hand_cons, enterStep, ht, he]

open Classical in
/-- The weight at the start of a stretch that is not refined by the model `r`, if only events of `r`
count.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `r`, `Vbar`: the model whose events count and the values at the edge
* `i`, `x`, `h1`: a state that is not terminal, and its model (`i`, `x` implicit)
* `h2`: if the stretch at `x` is refined, then not by `r`
* `up`: the chain above

The result: 1 if the state is one of `r`, otherwise 0. -/
theorem eventConst_start (Hy : Hierarchy K D H A Ar ι St) (r : ι) (Vbar : Sit ι St → K) {i : ι}
    {x : St i} (h1 : (Hy.model i).terminal x = false)
    (h2 : ∀ cμ, Hy.enter i x = some cμ → ¬ cμ.1 = r) (up : Sit ι St) :
    Hy.eventConst (fun i => i = r) Vbar (⟨i, x⟩ :: up) = if i = r then 1 else 0 := by
  rw [eventConst_cons]
  simp only [h1, Bool.false_eq_true, ite_false]
  exact if_congr ⟨fun hh => hh.1, fun hh => ⟨hh, h2⟩⟩ rfl rfl

/-- The equation of this count.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `I`, `term`, `p₀`, `disc`, `Vbar`, `h`: as in `Hierarchy.eventCount`
* `s`: a situation

The result is an equality. -/
theorem eventCount_eq (hl : Hy.Lawful) (I : ι → Prop) (term : K → K → K) (p₀ : K) (disc : D → K)
    (Vbar : H → Sit ι St → K) (h : H) (s : Sit ι St) :
    Hy.eventCount I term p₀ disc Vbar h s = Hy.eventConst I (Vbar h) s +
      Meas.expect (Hy.countKern term p₀ disc h s) (Hy.eventCount I term p₀ disc Vbar h) :=
  linSolve_eq (Hy.countKern_rankDecreasing hl.hand hl.way term p₀ disc h) _ s

/-- **At the start of a stretch that a leaf outside `I` refines**: 1 if the parent is in `I`, plus
the mean of the passage sums through the leaf.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `I`, `term`, `p₀`, `disc`, `Vbar`, `h`: as in `Hierarchy.eventCount`
* `c`, `hc`, `hI`: a model without refined stretches that is not in `I` (`c` implicit)
* `x`, `hx`: a state of its parent, not terminal (`x` implicit)
* `μ`, `he`: the stretch at `x` is refined by `c` with the entry law `μ` (`μ` implicit)
* `up`: the chain above

The result is an equality. -/
theorem eventCount_stretch (hl : Hy.Lawful) (I : ι → Prop) (term : K → K → K) (p₀ : K)
    (disc : D → K) (Vbar : H → Sit ι St → K) (h : H) {c : ι} (hc : ∀ z, Hy.enter c z = none)
    (hI : ¬ I c) {x : St (Hy.parent c)} (hx : (Hy.model (Hy.parent c)).terminal x = false)
    {μ : Meas K (St c)} (he : Hy.enter (Hy.parent c) x = some ⟨c, μ⟩) (up : Sit ι St) :
    Hy.eventCount I term p₀ disc Vbar h (⟨Hy.parent c, x⟩ :: up) =
      Hy.eventConst I (Vbar h) (⟨Hy.parent c, x⟩ :: up) + Meas.expect μ
        ((Hy.model c).passage term p₀ disc (fun e => Meas.expect (Hy.exit c e) fun x' =>
          Hy.eventCount I term p₀ disc Vbar h (⟨Hy.parent c, x'⟩ :: up)) h) := by
  have e : Hy.hand ((⟨Hy.parent c, x⟩ : Σ i, St i) :: up) =
      some (Meas.map (fun z => (⟨c, z⟩ : Σ i, St i) :: ⟨Hy.parent c, x⟩ :: up) μ) := by
    rw [hand_cons]
    simp [hx, enterStep, he]
  rw [eventCount_eq hl, show Hy.countKern term p₀ disc h (⟨Hy.parent c, x⟩ :: up) =
    Meas.map (fun z => (⟨c, z⟩ : Σ i, St i) :: ⟨Hy.parent c, x⟩ :: up) μ by
      simp [countKern, e], Meas.expect_map]
  refine congrArg (_ + ·) (Meas.expect_congr fun z _ => ?_)
  refine congrFun (linSolve_unique ((Hy.model c).countKern_rankDecreasing (hl.model_rank c)
    term p₀ disc h) _ (fun z => Hy.eventCount I term p₀ disc Vbar h
      ((⟨c, z⟩ : Σ i, St i) :: ⟨Hy.parent c, x⟩ :: up)) fun z => ?_) z
  cases ht : (Hy.model c).terminal z with
  | true =>
    have e1 : Hy.hand ((⟨c, z⟩ : Σ i, St i) :: ⟨Hy.parent c, x⟩ :: up) =
        some (Meas.map (fun x' => (⟨Hy.parent c, x'⟩ : Σ i, St i) :: up) (Hy.exit c z)) := by
      rw [hand_cons]
      simp [ht, exitStep]
    rw [eventCount_eq hl, show Hy.countKern term p₀ disc h (⟨c, z⟩ :: ⟨Hy.parent c, x⟩ :: up) =
      Meas.map (fun x' => (⟨Hy.parent c, x'⟩ : Σ i, St i) :: up) (Hy.exit c z) by
        simp [countKern, e1], Meas.expect_map]
    simp [eventConst, ht, e1, WayModel.endVal, WayModel.countKern]
  | false =>
    have e1 := hand_leaf hc ht (⟨Hy.parent c, x⟩ :: up)
    rw [eventCount_eq hl, show Hy.countKern term p₀ disc h (⟨c, z⟩ :: ⟨Hy.parent c, x⟩ :: up) =
      Hy.moveKern term p₀ disc h (⟨c, z⟩ :: ⟨Hy.parent c, x⟩ :: up) by simp [countKern, e1],
      moveKern_cons]
    simp only [eventConst, ht, hI, false_and, ite_false, Bool.false_eq_true, WayModel.endVal,
      WayModel.countKern, compound_expect_sum, Meas.expect_smul, Meas.expect_pure]

end Hierarchy

/-- **The induction for an added model whose events do not count**: a relation between the values
before and after holds at every situation outside the new model if it passes through the steps of
the count, and holds at the start of each new stretch once it holds after the coarse move.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `Hierarchy` (implicit)
* `Hy`, `Hy'`, `c`, `ha`: `Hy'` is `Hy` with the model `c` added (the first three implicit)
* `hl`, `hl'`: both are lawful
* `I`, `term`, `p₀`, `disc`, `Vbar`, `h`: as in `Hierarchy.eventCount`
* `R`: a relation
* `hstep`: it passes through a step from any situation outside `c`
* `hin`: it holds at the start of a new stretch once it holds after the coarse move
* `s`, `ho`: a situation outside `c`

The result is `R (Hy.eventCount … s) (Hy'.eventCount … s)`. -/
theorem AddsModel.eventCount_rel [Field K] {ι : Type} {St : ι → Type}
    {Hy Hy' : Hierarchy K D H A Ar ι St} {c : ι} (ha : AddsModel Hy Hy' c) (hl : Hy.Lawful)
    (hl' : Hy'.Lawful) (I : ι → Prop) (term : K → K → K) (p₀ : K) (disc : D → K)
    (Vbar : H → Sit ι St → K) (h : H) (R : K → K → Prop)
    (hstep : ∀ (s : Sit ι St) (a : K) (f g : Sit ι St → K),
      (∀ s' ∈ (Hy.countKern term p₀ disc h s).support, R (f s') (g s')) →
      R (a + Meas.expect (Hy.countKern term p₀ disc h s) f)
        (a + Meas.expect (Hy.countKern term p₀ disc h s) g))
    (hin : ∀ (x : St (Hy.parent c)) (up : Sit ι St) (μ : Meas K (St c)),
      (Hy.model (Hy.parent c)).terminal x = false → Hy.enter (Hy.parent c) x = none →
      Hy'.enter (Hy.parent c) x = some ⟨c, μ⟩ →
      (∀ y ∈ (Hy.model (Hy.parent c)).ways h x,
        R (Hy.eventCount I term p₀ disc Vbar h (⟨Hy.parent c, y.2⟩ :: up))
          (Hy'.eventCount I term p₀ disc Vbar h (⟨Hy.parent c, y.2⟩ :: up))) →
      R (Hy.eventCount I term p₀ disc Vbar h (⟨Hy.parent c, x⟩ :: up))
        (Hy'.eventCount I term p₀ disc Vbar h (⟨Hy.parent c, x⟩ :: up)))
    (s : Sit ι St) (ho : Off c s) :
    R (Hy.eventCount I term p₀ disc Vbar h s) (Hy'.eventCount I term p₀ disc Vbar h s) := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases hEs : Hy'.Enters c s
    · obtain ⟨x, up, μ, rfl, ht, he, he'⟩ := ha.of_enters hEs
      have hh : Hy.hand ((⟨Hy.parent c, x⟩ : Σ i, St i) :: up) = none := by
        rw [Hierarchy.hand_cons]
        simp [ht, Hierarchy.enterStep, he]
      refine hin x up μ ht he he' fun y hy => ih _ (hn ▸ hl.way _ x up hh ht h y hy) _
        (fun jy hjy => ?_) rfl
      rcases List.mem_cons.1 hjy with rfl | hj
      · exact ha.no_child c
      · exact ho jy (List.mem_cons_of_mem _ hj)
    · have hhs := ha.hand_eq hEs
      have hEs0 : ¬ Hy.Enters c s := fun hE0 => by
        cases s with
        | nil => exact hE0
        | cons ix up => obtain ⟨-, μ, hμ⟩ := hE0; exact ha.absent _ _ _ hμ
      have hsame : ∀ i, Hy'.model i = Hy.model i := by
        obtain ⟨en, rk, rfl⟩ := ha.same
        exact fun _ => rfl
      have ek : Hy'.countKern term p₀ disc h s = Hy.countKern term p₀ disc h s := by
        unfold Hierarchy.countKern
        rw [hhs]
        cases s with
        | nil => rfl
        | cons ix up => rw [Hierarchy.moveKern_cons, Hierarchy.moveKern_cons, hsame]
      have ec : Hy'.eventConst I (Vbar h) s = Hy.eventConst I (Vbar h) s := by
        cases s with
        | nil => rfl
        | cons ix up =>
          rw [Hierarchy.eventConst_cons, Hierarchy.eventConst_cons, hhs, hsame]
          cases ht : (Hy.model ix.1).terminal ix.2 with
          | true => rfl
          | false =>
            have en : Hy'.enter ix.1 ix.2 = Hy.enter ix.1 ix.2 := by
              cases h1 : Hy.enter ix.1 ix.2 with
              | some cμ => exact ha.old _ _ _ h1
              | none =>
                cases h2 : Hy'.enter ix.1 ix.2 with
                | none => rfl
                | some cμ =>
                  rcases ha.new _ _ _ h2 with h3 | ⟨h3, -⟩
                  · exact absurd (h1.symm.trans h3) (by simp)
                  · obtain ⟨c', ν⟩ := cμ
                    change c' = c at h3
                    subst h3
                    exact absurd ⟨by rw [hsame]; exact ht, ν, h2⟩ hEs
            rw [en]
      rw [Hierarchy.eventCount_eq hl, Hierarchy.eventCount_eq hl', ek, ec]
      refine hstep s _ _ _ fun s' hs' => ih _ (hn ▸
        Hy.countKern_rankDecreasing hl.hand hl.way term p₀ disc h s s' hs') s' ?_ rfl
      cases hμ : Hy.hand s with
      | some μ =>
        rw [show Hy.countKern term p₀ disc h s = μ by simp [Hierarchy.countKern, hμ]] at hs'
        exact Hierarchy.hand_off ha.no_child ho hEs0 hμ hs'
      | none =>
        rw [show Hy.countKern term p₀ disc h s = Hy.moveKern term p₀ disc h s by
          simp [Hierarchy.countKern, hμ]] at hs'
        cases s with
        | nil => exact absurd hs' (by simp [Hierarchy.moveKern])
        | cons ix up =>
          rw [Hierarchy.moveKern_cons] at hs'
          split_ifs at hs' with ht
          · exact absurd hs' (by simp)
          · obtain ⟨y, hy, hys⟩ := Finsupp.mem_support_finsetSum s' hs'
            have h1 : s' ∈ ({(⟨ix.1, y.2⟩ : Σ i, St i) :: up} : Finset (Sit ι St)) :=
              Finsupp.support_single_subset (Finsupp.support_smul hys)
            rw [Finset.mem_singleton] at h1
            subst h1
            intro jy hjy
            rcases List.mem_cons.1 hjy with rfl | hj
            · exact ho ix List.mem_cons_self
            · exact ho jy (List.mem_cons_of_mem _ hj)

/-- **The count in which only events of the coarsest model count**, as a function of the hierarchy.

* `K`, `D`, `H`, `A`, `Ar`: as in `HierCount` (implicit)
* `[Field K]`: the scalars form a field
* `term`, `p₀`, `disc`: as in `Hierarchy.count`

The result is a count on hierarchies. -/
noncomputable def rootCount [Field K] (term : K → K → K) (p₀ : K) (disc : D → K) :
    HierCount K D H A Ar :=
  fun _ _ Hy Vbar h => Hy.eventCount (fun i => i = Hy.root) term p₀ disc Vbar h

/-- **(H1) holds as worded for the count of the coarsest events**: a consistent refinement with
capabilities in proportion to the volumes leaves it unchanged, for every multiplicative term that
splits (in particular `w^(1−ζ) q^ζ` for every `ζ`).

* `K`, `D`, `H`, `A`, `Ar`: as in `HierCount` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `term`, `ht`, `hsp`: the term, multiplicative and splitting (`term` implicit)
* `p₀`, `hp`: the unit of volume, positive (`p₀` implicit)
* `disc`, `hd`: the discount, not negative (`disc` implicit)

The result is `AxiomH1 p₀ disc (rootCount term p₀ disc)`. -/
theorem axiomH1_rootCount [Field K] [LinearOrder K] [IsStrictOrderedRing K] {term : K → K → K}
    (ht : TermMul term) (hsp : TermSplits term) {p₀ : K} (hp : 0 < p₀) {disc : D → K}
    (hd : ∀ d, 0 ≤ disc d) : AxiomH1 p₀ disc (rootCount term p₀ disc : HierCount K D H A Ar) := by
  intro ι St Hy Hy' c ha hT _ hl hl' hs hs' hstretch Vbar _ h s ho
  have hroot : Hy'.root = Hy.root := by
    obtain ⟨en, rk, rfl⟩ := ha.same
    rfl
  have hI : ¬ c = Hy.root := fun e => ha.no_child Hy.root (hT.parent_root.trans e.symm)
  show Hy.eventCount (fun i => i = Hy.root) term p₀ disc Vbar h s =
    Hy'.eventCount (fun i => i = Hy'.root) term p₀ disc Vbar h s
  rw [hroot]
  refine ha.eventCount_rel hl hl' _ term p₀ disc Vbar h Eq
    (fun s a f g hfg => by rw [Meas.expect_congr hfg]) (fun x up μ hx he he' hv => ?_) s ho
  obtain ⟨act, hcons, hprop⟩ := hstretch x μ he he'
  have hh : Hy.hand ((⟨Hy.parent c, x⟩ : Σ i, St i) :: up) = none := by
    rw [Hierarchy.hand_cons]
    simp [hx, Hierarchy.enterStep, he]
  obtain ⟨en, rk, rfl⟩ := ha.same
  refine Eq.trans ?_ (Hierarchy.eventCount_stretch (Hy := { Hy with enter := en, rank := rk })
    (c := c) hl' (fun i => i = Hy.root) term p₀ disc Vbar h ha.leaf hI (x := x) hx (μ := μ) he'
      up).symm
  rw [Hierarchy.eventCount_eq hl, show Hy.countKern term p₀ disc h (⟨Hy.parent c, x⟩ :: up) =
    Hy.moveKern term p₀ disc h (⟨Hy.parent c, x⟩ :: up) by simp [Hierarchy.countKern, hh],
    Hierarchy.moveKern_cons]
  simp only [hx, Bool.false_eq_true, ite_false, compound_expect_sum, Meas.expect_smul,
    Meas.expect_pure, smul_eq_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (Hy.eventConst_start Hy.root (Vbar h) hx (fun cμ hcμ =>
      absurd (he.symm.trans hcμ) (by simp)) up).trans (Hierarchy.eventConst_start
        { Hy with enter := en, rank := rk } Hy.root (Vbar h) hx (fun cμ hcμ => by
          rw [show cμ = ⟨c, μ⟩ from Option.some.inj (hcμ.symm.trans he')]
          exact hI) up).symm
  · generalize hv' : (fun x' : St (Hy.parent c) => Hierarchy.eventCount
      { Hy with enter := en, rank := rk } (fun i => i = Hy.root) term p₀ disc Vbar h
        (⟨Hy.parent c, x'⟩ :: up)) = v at *
    have e1 : ∀ z ∈ μ.support, (Hy.model c).passage term p₀ disc
        (fun e => Meas.expect (Hy.exit c e) v) h z =
        ∑ y ∈ (Hy.model (Hy.parent c)).ways h x,
          (Hy.model c).passage term p₀ disc (exitShare (Hy.exit c) (act h) y) h z * v y.2 := by
      intro z _
      rw [WayModel.sum_passage (hl.model_rank c)]
      exact congrFun ((Hy.model c).passage_congr term p₀ disc
        (fun e hT => (sum_exitShare _ _ _ (hcons.landings h e hT) v).symm) h) z
    refine Eq.trans ?_ (Meas.expect_congr e1).symm
    rw [compound_expect_sum_mul]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [passage_of_proportional (hs.model _) (hl.model_rank c) (hs.model c) ht hsp hp hd hcons
      hprop h hy, hv y hy, ← hv']

/-- The count of chosen events is not negative.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hs`: its data are sound
* `I`: the models whose events count
* `term`, `ht`: the term, not negative (`term` implicit)
* `p₀`, `hp`, `disc`, `hd`: the unit of volume and the discount, not negative (`p₀`, `disc`
  implicit)
* `Vbar`, `hV`: the values at the edge, not negative (`Vbar` implicit)
* `h`, `s`: the human and a situation

The result is an inequality. -/
theorem Hierarchy.eventCount_nonneg {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ D H A Ar ι St}
    (hs : Hy.Sound) (I : ι → Prop) {term : ℝ → ℝ → ℝ}
    (ht : ∀ w q, 0 ≤ w → 0 ≤ q → 0 ≤ term w q) {p₀ : ℝ} (hp : 0 ≤ p₀) {disc : D → ℝ}
    (hd : ∀ d, 0 ≤ disc d) {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 0 ≤ Vbar h s) (h : H)
    (s : Sit ι St) : 0 ≤ Hy.eventCount I term p₀ disc Vbar h s := by
  refine linSolve_nonneg _ _ (hs.countKern_nonNeg ht hp hd h) _ (fun s => ?_) s
  cases s with
  | nil => exact hV h _
  | cons ix up =>
    rw [eventConst_cons]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | exact hV h _

/-- **(H3) holds for the count of the coarsest events** with the term `w^(1−ζ) q^ζ`, for every
`ζ ≥ 1`: a refinement that is at least consistent never lowers it.

* `D`, `H`, `A`, `Ar`: as in `HierCount` (implicit)
* `ζ`, `hζ`: the exponent, at least 1 (`ζ` implicit)
* `p₀`, `hp`: the unit of volume, positive (`p₀` implicit)
* `disc`, `hd`: the discount, not negative (`disc` implicit)

The result is `AxiomH3 p₀ disc (rootCount (termReal ζ) p₀ disc)`. -/
theorem axiomH3_rootCount {ζ : ℝ} (hζ : 1 ≤ ζ) {p₀ : ℝ} (hp : 0 < p₀) {disc : D → ℝ}
    (hd : ∀ d, 0 ≤ disc d) :
    AxiomH3 p₀ disc (rootCount (termReal ζ) p₀ disc : HierCount ℝ D H A Ar) := by
  intro ι St Hy Hy' c ha hT _ hl hl' hs hs' hstretch Vbar hV h s ho
  have hroot : Hy'.root = Hy.root := by
    obtain ⟨en, rk, rfl⟩ := ha.same
    rfl
  have hI : ¬ c = Hy.root := fun e => ha.no_child Hy.root (hT.parent_root.trans e.symm)
  have ht0 : ∀ w q : ℝ, 0 ≤ w → 0 ≤ q → 0 ≤ termReal ζ w q := fun w q hw hq =>
    mul_nonneg (Real.rpow_nonneg hw _) (Real.rpow_nonneg hq _)
  have hV0 : ∀ h s, 0 ≤ Vbar h s := fun h s => zero_le_one.trans (hV h s)
  show Hy.eventCount (fun i => i = Hy.root) (termReal ζ) p₀ disc Vbar h s ≤
    Hy'.eventCount (fun i => i = Hy'.root) (termReal ζ) p₀ disc Vbar h s
  rw [hroot]
  refine ha.eventCount_rel hl hl' _ (termReal ζ) p₀ disc Vbar h (· ≤ ·)
    (fun s a f g hfg => add_le_add le_rfl
      (Meas.expect_mono (hs.countKern_nonNeg ht0 hp.le hd h s) hfg))
    (fun x up μ hx he he' hv => ?_) s ho
  obtain ⟨act, hsub⟩ := hstretch x μ he he'
  have hh : Hy.hand ((⟨Hy.parent c, x⟩ : Σ i, St i) :: up) = none := by
    rw [Hierarchy.hand_cons]
    simp [hx, Hierarchy.enterStep, he]
  have hμ : Meas.IsProb μ := hs'.enter_prob _ _ _ he'
  have hc0 := Hierarchy.eventCount_nonneg hs (fun i => i = Hy.root) ht0 hp.le hd hV0 h
  have hc1 := Hierarchy.eventCount_nonneg hs' (fun i => i = Hy.root) ht0 hp.le hd hV0 h
  have hexit : ∀ e, (Hy.model c).terminal e = true → Meas.NonNeg (Hy.exit c e) := fun e hT =>
    (hs.exit_prob c e hT).1
  obtain ⟨en, rk, rfl⟩ := ha.same
  refine le_of_le_of_eq ?_ (Hierarchy.eventCount_stretch
    (Hy := { Hy with enter := en, rank := rk }) (c := c) hl' (fun i => i = Hy.root) (termReal ζ) p₀
      disc Vbar h ha.leaf hI (x := x) hx (μ := μ) he' up).symm
  rw [Hierarchy.eventCount_eq hl, show Hy.countKern (termReal ζ) p₀ disc h
    (⟨Hy.parent c, x⟩ :: up) = Hy.moveKern (termReal ζ) p₀ disc h (⟨Hy.parent c, x⟩ :: up) by
      simp [Hierarchy.countKern, hh], Hierarchy.moveKern_cons]
  simp only [hx, Bool.false_eq_true, ite_false, compound_expect_sum, Meas.expect_smul,
    Meas.expect_pure, smul_eq_mul]
  refine add_le_add (le_of_eq ?_) ?_
  · exact (Hy.eventConst_start Hy.root (Vbar h) hx (fun cμ hcμ =>
      absurd (he.symm.trans hcμ) (by simp)) up).trans (Hierarchy.eventConst_start
        { Hy with enter := en, rank := rk } Hy.root (Vbar h) hx (fun cμ hcμ => by
          rw [show cμ = ⟨c, μ⟩ from Option.some.inj (hcμ.symm.trans he')]
          exact hI) up).symm
  · have hv0 : ∀ x' : St (Hy.parent c), 0 ≤ Hierarchy.eventCount
        { Hy with enter := en, rank := rk } (fun i => i = Hy.root) (termReal ζ) p₀ disc Vbar h
          (⟨Hy.parent c, x'⟩ :: up) := fun x' => hc1 _
    generalize hv' : (fun x' : St (Hy.parent c) => Hierarchy.eventCount
      { Hy with enter := en, rank := rk } (fun i => i = Hy.root) (termReal ζ) p₀ disc Vbar h
        (⟨Hy.parent c, x'⟩ :: up)) = v
    have hvx : ∀ x', v x' = Hierarchy.eventCount { Hy with enter := en, rank := rk }
        (fun i => i = Hy.root) (termReal ζ) p₀ disc Vbar h (⟨Hy.parent c, x'⟩ :: up) :=
      fun x' => by rw [← hv']
    have hcore : ∀ y ∈ (Hy.model (Hy.parent c)).ways h x,
        (Hy.model (Hy.parent c)).wayTerm (termReal ζ) p₀ disc h x y ≤ Meas.expect μ
          ((Hy.model c).passage (termReal ζ) p₀ disc (exitShare (Hy.exit c) (act h) y) h) :=
      fun y hy => le_passage_of_subConsistent (hs.model _) (hl.model_rank c) (hs.model c) hζ hp hd
        hμ.1 hexit hsub h hy
    calc ∑ y ∈ (Hy.model (Hy.parent c)).ways h x,
          (Hy.model (Hy.parent c)).wayTerm (termReal ζ) p₀ disc h x y * Hy.eventCount
            (fun i => i = Hy.root) (termReal ζ) p₀ disc Vbar h (⟨Hy.parent c, y.2⟩ :: up)
        ≤ ∑ y ∈ (Hy.model (Hy.parent c)).ways h x, Meas.expect μ ((Hy.model c).passage
            (termReal ζ) p₀ disc (exitShare (Hy.exit c) (act h) y) h) * v y.2 :=
          Finset.sum_le_sum fun y hy => mul_le_mul (hcore y hy)
            ((hv y hy).trans_eq (hvx y.2).symm) (hc0 _)
            ((hs.wayTerm_nonneg ht0 hp.le hd h _ x y).trans (hcore y hy))
      _ = Meas.expect μ fun z => ∑ y ∈ (Hy.model (Hy.parent c)).ways h x, (Hy.model c).passage
            (termReal ζ) p₀ disc (exitShare (Hy.exit c) (act h) y) h z * v y.2 := by
          rw [compound_expect_sum_mul]
      _ ≤ _ := Meas.expect_mono hμ.1 fun z hz => by
          rw [WayModel.sum_passage (hl.model_rank c)]
          exact WayModel.passage_mono (hl.model_rank c) (hs.model c) ht0 hp.le hd (fun e hT =>
            sum_exitShare_le _ _ _ (hexit e hT) fun x' => (hv0 x').trans_eq (hvx x').symm) h z

end SafeAgents
