import Trial.Power.CompoundStretch

/-!
# Trial: the count of the candidate metric meets (H3), and (H1) for stretches of one fine move

For the axioms of `Trial/Power/CompoundAxioms.lean`.

* `AddsModel.hand_eq`, `AddsModel.of_enters`: when a model is added, a situation outside it either
  has the hand-over that it had, or was settled in the parent and now enters the new model.
* `AddsModel.count_rel`: the induction. A relation between the counts before and after that passes
  through expectations and moves, and holds at the new stretches, holds outside the new model.
* `Hierarchy.count_stretch`: the count at the start of a stretch that a leaf refines, as the goals
  that end inside the leaf plus the passage sum.
* **Verdicts**: `axiomH1Step_compoundCount`, `axiomH3_compoundCount`. (H1) as worded fails by the
  goals that end inside the new model and by nothing else (`Trial/Power/CompoundH1Not.lean`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {K D H A Ar ι : Type} {St : ι → Type}

section Hand

variable [Field K] {Hy Hy' : Hierarchy K D H A Ar ι St} {c : ι}

/-- when a model is added, a situation from which it is not entered keeps its hand-over.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`, `Hy'`: the hierarchies before and after (implicit)
* `c`: the added model (implicit)
* `ha`: `c` is added
* `s`: the situation (implicit)
* `hE`: `c` is not entered from `s`

The result is `Hy'.hand s = Hy.hand s`. -/
theorem AddsModel.hand_eq (ha : AddsModel Hy Hy' c) {s : Sit ι St} (hE : ¬ Hy'.Enters c s) :
    Hy'.hand s = Hy.hand s := by
  cases s with
  | nil => rfl
  | cons ix up =>
    have h1 : (Hy.model ix.1).terminal ix.2 = false → Hy'.enter ix.1 ix.2 = Hy.enter ix.1 ix.2 := by
      intro ht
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
            refine absurd ⟨?_, ν, h2⟩ hE
            obtain ⟨en, rk, rfl⟩ := ha.same
            exact ht
    obtain ⟨en, rk, rfl⟩ := ha.same
    rw [Hierarchy.hand_cons, Hierarchy.hand_cons]
    change (if (Hy.model ix.1).terminal ix.2 then _ else _) = _
    split_ifs with ht
    · rfl
    · have h2 : en ix.1 ix.2 = Hy.enter ix.1 ix.2 := h1 (by simpa using ht)
      change Hierarchy.enterStep { Hy with enter := en, rank := rk } ix.1 ix.2 up = _
      unfold Hierarchy.enterStep
      rw [← h2]

/-- a situation from which the added model is entered was a settled one of the parent of that
model.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`, `Hy'`: the hierarchies before and after (implicit)
* `c`: the added model (implicit)
* `ha`: `c` is added
* `s`: the situation (implicit)
* `hE`: `c` is entered from `s`

The result is the state `x` of the parent, the chain above it and the entry law, with their
properties. -/
theorem AddsModel.of_enters (ha : AddsModel Hy Hy' c) {s : Sit ι St} (hE : Hy'.Enters c s) :
    ∃ (x : St (Hy.parent c)) (up : Sit ι St) (μ : Meas K (St c)), s = ⟨Hy.parent c, x⟩ :: up ∧
      (Hy.model (Hy.parent c)).terminal x = false ∧ Hy.enter (Hy.parent c) x = none ∧
      Hy'.enter (Hy.parent c) x = some ⟨c, μ⟩ := by
  cases s with
  | nil => exact hE.elim
  | cons ix up =>
    obtain ⟨i, x⟩ := ix
    obtain ⟨ht, μ, hμ⟩ := hE
    rcases ha.new _ _ _ hμ with h3 | ⟨-, h3⟩
    · exact absurd h3 (ha.absent _ _ _)
    · change i = Hy.parent c at h3
      subst h3
      refine ⟨x, up, μ, rfl, ?_, ?_, hμ⟩
      · obtain ⟨en, rk, rfl⟩ := ha.same
        exact ht
      · cases h1 : Hy.enter (Hy.parent c) x with
        | none => rfl
        | some cμ =>
          have e : cμ = ⟨c, μ⟩ := Option.some.inj ((ha.old _ _ _ h1).symm.trans hμ)
          rw [e] at h1
          exact absurd h1 (ha.absent _ _ _)

/-- **The induction for an added model**: a relation between the counts before and after holds at
every situation outside the new model if it is reflexive, passes through expectations and through
the moves of a model, and holds at the start of each new stretch once it holds after the coarse
move.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`, `[LinearOrder K]`: the scalars, with their order
* `Hy`, `Hy'`: the hierarchies before and after (implicit)
* `hl`, `hl'`: the rank laws of `Hy` and `Hy'`
* `hs`: the data of `Hy` are sound
* `c`: the added model (implicit)
* `ha`: `c` is added
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `term`, `p₀`, `disc`, `Vbar`: as in `Hierarchy.count`
* `h`: the human
* `R`: the relation
* `hR`: `R` is reflexive
* `hE`: it passes through expectations with weights that are not negative
* `hM`: it passes through a move of any model
* `hin`: it holds at the start of a new stretch once it holds after the coarse move
* `s`: the situation
* `ho`: `s` is outside `c`

The result is `R (Hy.count … h s) (Hy'.count … h s)`. -/
theorem AddsModel.count_rel [LinearOrder K] [IsStrictOrderedRing K] (ha : AddsModel Hy Hy' c)
    (hl : Hy.Lawful) (hl' : Hy'.Lawful) (hs : Hy.Sound) (term : K → K → K) (p₀ : K) (disc : D → K)
    (Vbar : H → Sit ι St → K) (h : H) (R : K → K → Prop) (hR : ∀ a, R a a)
    (hE : ∀ (μ : Meas K (Sit ι St)) (f g : Sit ι St → K), Meas.NonNeg μ →
      (∀ s ∈ μ.support, R (f s) (g s)) → R (Meas.expect μ f) (Meas.expect μ g))
    (hM : ∀ (i : ι) (x : St i) (f g : Option A × St i → K),
      (∀ y ∈ (Hy.model i).ways h x, R (f y) (g y)) →
      R (1 + ∑ y ∈ (Hy.model i).ways h x, (Hy.model i).wayTerm term p₀ disc h x y * f y)
        (1 + ∑ y ∈ (Hy.model i).ways h x, (Hy.model i).wayTerm term p₀ disc h x y * g y))
    (hin : ∀ (x : St (Hy.parent c)) (up : Sit ι St) (μ : Meas K (St c)),
      (Hy.model (Hy.parent c)).terminal x = false → Hy.enter (Hy.parent c) x = none →
      Hy'.enter (Hy.parent c) x = some ⟨c, μ⟩ →
      (∀ y ∈ (Hy.model (Hy.parent c)).ways h x,
        R (Hy.count term p₀ disc Vbar h (⟨Hy.parent c, y.2⟩ :: up))
          (Hy'.count term p₀ disc Vbar h (⟨Hy.parent c, y.2⟩ :: up))) →
      R (Hy.count term p₀ disc Vbar h (⟨Hy.parent c, x⟩ :: up))
        (Hy'.count term p₀ disc Vbar h (⟨Hy.parent c, x⟩ :: up)))
    (s : Sit ι St) (ho : Off c s) :
    R (Hy.count term p₀ disc Vbar h s) (Hy'.count term p₀ disc Vbar h s) := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    have hstep : ∀ (i : ι) (x : St i) (up : Sit ι St), s = ⟨i, x⟩ :: up → Hy.hand s = none →
        (Hy.model i).terminal x = false → ∀ y ∈ (Hy.model i).ways h x,
        R (Hy.count term p₀ disc Vbar h (⟨i, y.2⟩ :: up))
          (Hy'.count term p₀ disc Vbar h (⟨i, y.2⟩ :: up)) := by
      rintro i x up rfl hh ht y hy
      refine ih _ (hn ▸ hl.way i x up hh ht h y hy) _ (fun jy hjy => ?_) rfl
      rcases List.mem_cons.1 hjy with rfl | hj
      · exact ho ⟨i, x⟩ List.mem_cons_self
      · exact ho jy (List.mem_cons_of_mem _ hj)
    by_cases hEs : Hy'.Enters c s
    · obtain ⟨x, up, μ, rfl, ht, he, he'⟩ := ha.of_enters hEs
      have hh : Hy.hand ((⟨Hy.parent c, x⟩ : Σ i, St i) :: up) = none := by
        rw [Hierarchy.hand_cons]
        simp [ht, Hierarchy.enterStep, he]
      exact hin x up μ ht he he' (hstep _ x up rfl hh ht)
    · have hhs := ha.hand_eq hEs
      have hEs0 : ¬ Hy.Enters c s := fun hE0 => by
        cases s with
        | nil => exact hE0
        | cons ix up => obtain ⟨-, μ, hμ⟩ := hE0; exact ha.absent _ _ _ hμ
      cases hμ : Hy.hand s with
      | some μ =>
        rw [Hy.count_hand hl.hand hl.way term p₀ disc Vbar h hμ,
          Hy'.count_hand hl'.hand hl'.way term p₀ disc Vbar h (hhs.trans hμ)]
        exact hE μ _ _ (hs.hand_prob hμ).1 fun s' hs' => ih _ (hn ▸ hl.hand s μ hμ s' hs') s'
          (Hierarchy.hand_off ha.no_child ho hEs0 hμ hs') rfl
      | none =>
        have hμ' : Hy'.hand s = none := hhs.trans hμ
        cases s with
        | nil =>
          rw [Hy.count_edge term p₀ disc Vbar h hμ rfl, Hy'.count_edge term p₀ disc Vbar h hμ' rfl]
          exact hR _
        | cons ix up =>
          have hmi : (Hy'.model ix.1) = Hy.model ix.1 := by
            obtain ⟨en, rk, rfl⟩ := ha.same
            rfl
          cases ht : (Hy.model ix.1).terminal ix.2 with
          | true =>
            rw [Hy.count_edge term p₀ disc Vbar h hμ ht,
              Hy'.count_edge term p₀ disc Vbar h hμ' (by rw [← ht, ← hmi]; rfl)]
            exact hR _
          | false =>
            rw [Hy.count_move hl.hand hl.way term p₀ disc Vbar h hμ ht,
              Hy'.count_move hl'.hand hl'.way term p₀ disc Vbar h hμ' (by rw [hmi, ht]), hmi]
            exact hM ix.1 ix.2 _ _ (hstep ix.1 ix.2 up rfl hμ ht)

/-- **The count at the start of a stretch that a leaf refines**: the mean, under the entry law, of
the goals that end inside the leaf plus the passage sum with the values after the exits.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy (implicit)
* `hl`: the rank laws of `Hy`
* `term`, `p₀`, `disc`, `Vbar`: as in `Hierarchy.count`
* `h`: the human
* `c`: the leaf (implicit)
* `hc`: no stretch of it is refined
* `x`: the state of its parent (implicit)
* `hx`: `x` is not terminal
* `μ`: the entry law (implicit)
* `he`: `x` starts a stretch that `c` refines
* `up`: the chain above

The result is that equation. -/
theorem Hierarchy.count_stretch (hl : Hy.Lawful) (term : K → K → K) (p₀ : K) (disc : D → K)
    (Vbar : H → Sit ι St → K) (h : H) (hc : ∀ z, Hy.enter c z = none) {x : St (Hy.parent c)}
    (hx : (Hy.model (Hy.parent c)).terminal x = false) {μ : Meas K (St c)}
    (he : Hy.enter (Hy.parent c) x = some ⟨c, μ⟩) (up : Sit ι St) :
    Hy.count term p₀ disc Vbar h (⟨Hy.parent c, x⟩ :: up) = Meas.expect μ fun z =>
      (Hy.model c).within term p₀ disc h z + (Hy.model c).passage term p₀ disc
        (fun e => Meas.expect (Hy.exit c e) fun x' =>
          Hy.count term p₀ disc Vbar h (⟨Hy.parent c, x'⟩ :: up)) h z := by
  rw [Hierarchy.count_enter hl term p₀ disc Vbar h hx he up]
  refine Meas.expect_congr fun z _ => ?_
  rw [Hierarchy.count_leaf hl term p₀ disc Vbar h hc _ z,
    WayModel.count_eq_within_add (hl.model_rank c)]
  refine congrArg (_ + ·) (congrFun ((Hy.model c).passage_congr term p₀ disc
    (fun e hT => ?_) h) z)
  exact Hierarchy.count_exit hl term p₀ disc Vbar h hT _ up

end Hand

/-- **(H1) holds for the count of the candidate metric on stretches of one fine move**, for every
multiplicative term that splits (in particular `w^(1−ζ) q^ζ` for every `ζ`).

* `K`, `D`, `H`, `A`, `Ar`: as in `HierCount` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `term`: the term (implicit)
* `ht`: `term` is multiplicative
* `hsp`: `term` splits
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is positive
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative

The result is `AxiomH1Step p₀ disc (compoundCount term p₀ disc)`. -/
theorem axiomH1Step_compoundCount [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {term : K → K → K} (ht : TermMul term) (hsp : TermSplits term) {p₀ : K} (hp : 0 < p₀)
    {disc : D → K} (hd : ∀ d, 0 ≤ disc d) :
    AxiomH1Step p₀ disc (compoundCount term p₀ disc : HierCount K D H A Ar) := by
  intro ι St Hy Hy' c ha _ _ hl hl' hs hs' hstretch Vbar _ h s ho
  refine ha.count_rel hl hl' hs term p₀ disc Vbar h Eq (fun _ => rfl)
    (fun μ f g _ hfg => Meas.expect_congr hfg)
    (fun i x f g hfg => congrArg (1 + ·) (Finset.sum_congr rfl fun y hy => by rw [hfg y hy]))
    (fun x up μ hx he he' hv => ?_) s ho
  obtain ⟨h1, act, hcons, hprop⟩ := hstretch x μ he he'
  have hh : Hy.hand ((⟨Hy.parent c, x⟩ : Σ i, St i) :: up) = none := by
    rw [Hierarchy.hand_cons]
    simp [hx, Hierarchy.enterStep, he]
  have hμ : Meas.mass μ = 1 := (hs'.enter_prob _ _ _ he').2
  obtain ⟨en, rk, rfl⟩ := ha.same
  refine Eq.trans ?_ (Hierarchy.count_stretch (Hy := { Hy with enter := en, rank := rk })
    (c := c) hl' term p₀ disc Vbar h ha.leaf (x := x) hx (μ := μ) he' up).symm
  rw [Hy.count_move hl.hand hl.way term p₀ disc Vbar h hh hx]
  generalize hv' : (fun x' : St (Hy.parent c) => Hierarchy.count
    { Hy with enter := en, rank := rk } term p₀ disc Vbar h (⟨Hy.parent c, x'⟩ :: up)) = v at *
  have e1 : ∀ z ∈ μ.support, (Hy.model c).within term p₀ disc h z +
      (Hy.model c).passage term p₀ disc (fun e => Meas.expect (Hy.exit c e) v) h z =
      1 + ∑ y ∈ (Hy.model (Hy.parent c)).ways h x,
        (Hy.model c).passage term p₀ disc (exitShare (Hy.exit c) (act h) y) h z * v y.2 := by
    intro z hz
    rw [WayModel.within_of_oneMove (hl.model_rank c) term p₀ disc h (hcons.entry z hz)
      (h1 h z hz), WayModel.sum_passage (hl.model_rank c)]
    exact congrArg (1 + ·) (congrFun ((Hy.model c).passage_congr term p₀ disc
      (fun e hT => (sum_exitShare _ _ _ (hcons.landings h e hT) v).symm) h) z)
  refine Eq.trans ?_ (Meas.expect_congr e1).symm
  rw [Meas.expect_add_fun, ← Meas.mass_eq_expect, hμ, compound_expect_sum_mul]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun y hy => ?_)
  rw [passage_of_proportional (hs.model _) (hl.model_rank c) (hs.model c) ht hsp hp hd hcons hprop h
    hy, hv y hy, ← hv']

/-- **(H3) holds for the count of the candidate metric** with the note's term `w^(1−ζ) q^ζ`, for
every `ζ ≥ 1`: adding a model whose refinement is at least consistent never lowers the count, at
any situation of the old hierarchy.

* `D`, `H`, `A`, `Ar`: as in `HierCount` (implicit)
* `ζ`: the exponent (implicit)
* `hζ`: `ζ` is at least 1
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is positive
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative

The result is `AxiomH3 p₀ disc (compoundCount (termReal ζ) p₀ disc)`. -/
theorem axiomH3_compoundCount {ζ : ℝ} (hζ : 1 ≤ ζ) {p₀ : ℝ} (hp : 0 < p₀) {disc : D → ℝ}
    (hd : ∀ d, 0 ≤ disc d) :
    AxiomH3 p₀ disc (compoundCount (termReal ζ) p₀ disc : HierCount ℝ D H A Ar) := by
  intro ι St Hy Hy' c ha _ _ hl hl' hs hs' hstretch Vbar hV h s ho
  have ht0 : ∀ w q : ℝ, 0 ≤ w → 0 ≤ q → 0 ≤ termReal ζ w q := fun w q hw hq =>
    mul_nonneg (Real.rpow_nonneg hw _) (Real.rpow_nonneg hq _)
  have hw0 : ∀ (i : ι) (x : St i) (y : Option A × St i),
      0 ≤ (Hy.model i).wayTerm (termReal ζ) p₀ disc h x y := fun i x y =>
    ht0 _ _ (div_nonneg (WayModel.wayW_pos (hs.model i) h y).le hp.le)
      (Meas.expect_nonneg ((hs.model i).aim_sub h x y).1 fun d _ => hd d)
  refine ha.count_rel hl hl' hs (termReal ζ) p₀ disc Vbar h (· ≤ ·) (fun _ => le_rfl)
    (fun μ f g hμ hfg => Meas.expect_mono hμ hfg)
    (fun i x f g hfg => add_le_add le_rfl (Finset.sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left (hfg y hy) (hw0 i x y)))
    (fun x up μ hx he he' hv => ?_) s ho
  obtain ⟨act, hsub⟩ := hstretch x μ he he'
  have hh : Hy.hand ((⟨Hy.parent c, x⟩ : Σ i, St i) :: up) = none := by
    rw [Hierarchy.hand_cons]
    simp [hx, Hierarchy.enterStep, he]
  have hμ : Meas.IsProb μ := hs'.enter_prob _ _ _ he'
  have hc0 : ∀ s, 0 ≤ Hy.count (termReal ζ) p₀ disc Vbar h s := fun s =>
    zero_le_one.trans (Hierarchy.one_le_count hl hs ht0 hp.le hd hV h s)
  have hc1 : ∀ s, 0 ≤ Hy'.count (termReal ζ) p₀ disc Vbar h s := fun s =>
    zero_le_one.trans (Hierarchy.one_le_count hl' hs' ht0 hp.le hd hV h s)
  have hexit : ∀ e, (Hy.model c).terminal e = true → Meas.NonNeg (Hy.exit c e) := fun e hT =>
    (hs.exit_prob c e hT).1
  obtain ⟨en, rk, rfl⟩ := ha.same
  refine le_of_le_of_eq ?_ (Hierarchy.count_stretch (Hy := { Hy with enter := en, rank := rk })
    (c := c) hl' (termReal ζ) p₀ disc Vbar h ha.leaf (x := x) hx (μ := μ) he' up).symm
  rw [Hy.count_move hl.hand hl.way (termReal ζ) p₀ disc Vbar h hh hx]
  have hv0 : ∀ x' : St (Hy.parent c), 0 ≤ Hierarchy.count { Hy with enter := en, rank := rk }
      (termReal ζ) p₀ disc Vbar h (⟨Hy.parent c, x'⟩ :: up) := fun x' => hc1 _
  generalize hv' : (fun x' : St (Hy.parent c) => Hierarchy.count
    { Hy with enter := en, rank := rk } (termReal ζ) p₀ disc Vbar h
      (⟨Hy.parent c, x'⟩ :: up)) = v
  have hvx : ∀ x', v x' = Hierarchy.count { Hy with enter := en, rank := rk }
      (termReal ζ) p₀ disc Vbar h (⟨Hy.parent c, x'⟩ :: up) := fun x' => by rw [← hv']
  have hcore : ∀ y ∈ (Hy.model (Hy.parent c)).ways h x,
      (Hy.model (Hy.parent c)).wayTerm (termReal ζ) p₀ disc h x y ≤ Meas.expect μ
        ((Hy.model c).passage (termReal ζ) p₀ disc (exitShare (Hy.exit c) (act h) y) h) :=
    fun y hy => le_passage_of_subConsistent (hs.model _) (hl.model_rank c) (hs.model c) hζ hp hd
      hμ.1 hexit hsub h hy
  calc 1 + ∑ y ∈ (Hy.model (Hy.parent c)).ways h x,
        (Hy.model (Hy.parent c)).wayTerm (termReal ζ) p₀ disc h x y *
          Hy.count (termReal ζ) p₀ disc Vbar h (⟨Hy.parent c, y.2⟩ :: up)
      ≤ 1 + ∑ y ∈ (Hy.model (Hy.parent c)).ways h x, Meas.expect μ ((Hy.model c).passage
          (termReal ζ) p₀ disc (exitShare (Hy.exit c) (act h) y) h) * v y.2 :=
        add_le_add le_rfl (Finset.sum_le_sum fun y hy => mul_le_mul (hcore y hy)
          ((hv y hy).trans_eq (hvx y.2).symm) (hc0 _) ((hw0 _ _ _).trans (hcore y hy)))
    _ = Meas.expect μ fun z => 1 + ∑ y ∈ (Hy.model (Hy.parent c)).ways h x, (Hy.model c).passage
          (termReal ζ) p₀ disc (exitShare (Hy.exit c) (act h) y) h z * v y.2 := by
        rw [Meas.expect_add_fun, ← Meas.mass_eq_expect, hμ.2, compound_expect_sum_mul]
    _ ≤ _ := Meas.expect_mono hμ.1 fun z hz => by
        refine add_le_add (WayModel.one_le_within (hl.model_rank c) (hs.model c) ht0 hp.le hd h
          (hsub.entry z hz)) ?_
        rw [WayModel.sum_passage (hl.model_rank c)]
        exact WayModel.passage_mono (hl.model_rank c) (hs.model c) ht0 hp.le hd (fun e hT =>
          sum_exitShare_le _ _ _ (hexit e hT) fun x' => (hv0 x').trans_eq (hvx x').symm) h z

end SafeAgents
