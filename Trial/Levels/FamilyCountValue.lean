import Trial.Levels.FamilyCountGoals
import Trial.Levels.FamilyConsistent

/-!
# Trial: the count of trajectory goals as a value of a family (plan task 6.1)

In one model the count of a human is linear in the count at the next waypoints, with the terms of
the waypoints as weights (`Trial/Power/Compound.lean`). So it is read from a model like any linear
quantity, and the design of `Family.lean` applies to it as it stands: the weights `Ψ` of the states
and actions, the exponent, the yardstick and the discounting enter the terms.

* `WayModel.countPart`: what the count reads from one model. Its value is the count of the model
  and nothing else (`WayModel.countPart_isValue_iff_count`).
* `countFamily`: a family of models with their links, as the count of one human reads it. A value of
  it (`countFamily_isValue_iff`) is the mean `∑_y ε(y) V(y)` at a hand-over, the input at an exit at
  which no link is used, and `1 + ∑_w term_w V(landing of w)` elsewhere. This is the second of the
  two ways of counting at a hand-over (`countFamily_hand_mean`), so for `ζ ≥ 1` the first way gives
  at most the value (`countFamily_inside_le`).
* `countFamily_wellPosed_iff`: where in every model the terms of the waypoints add up to at most 1,
  `ModelFamily.wellPosed_iff` applies to the count. `termReal_le_right` is a sufficient condition:
  every probability is at most the volume, and the probabilities add up to at most 1. Rows that add
  up to more, the usual case for a human who can choose, are the subject of `FamilyCountSum.lean`.

The yardstick `p₀` may differ from model to model (the axiom on generic refinement asks for that,
`notes/hierarchy-metric.md`, Section 3); the exponent and the discount are the same in all models
(`notes/model-families.md`, Section 3.6).
-/

namespace SafeAgents

variable {K D H A Ar X ι : Type} {St : ι → Type}

/-! ## One model -/

section OneModel

variable [Field K]

/-- **What the count of a human reads from one model**: the terminal states are the exits, every
other state pays 1, for the empty goal, and the weight of a move is the term of its waypoint. The
result is no probability kernel: its rows can add up to more than 1.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `h`: the human

The result is a reading in the sense of `PartModel`. -/
noncomputable def WayModel.countPart (M : WayModel K D H A Ar X) (term : K → K → K) (p₀ : K)
    (disc : D → K) (h : H) : PartModel K K X where
  exit := M.terminal
  pay _ := 1
  kern := M.countKern term p₀ disc h

/-- the expectation under the kernel of the count, at a state that is not terminal.

* `K`, `D`, `H`, `A`, `Ar`, `X`, `[Field K]`, `M`, `term`, `p₀`, `disc`, `h`: as in
  `WayModel.countPart`
* `x`, `hx`: a state that is not terminal
* `v`: the integrand

The result is `∑ y ∈ M.ways h x, term_y * v y.2`. -/
theorem WayModel.expect_countKern (M : WayModel K D H A Ar X) (term : K → K → K) (p₀ : K)
    (disc : D → K) (h : H) {x : X} (hx : M.terminal x = false) (v : X → K) :
    Meas.expect (M.countKern term p₀ disc h x) v =
      ∑ y ∈ M.ways h x, M.wayTerm term p₀ disc h x y * v y.2 := by
  have hk : M.countKern term p₀ disc h x = ∑ y ∈ M.ways h x,
      M.wayTerm term p₀ disc h x y • Meas.pure y.2 := by simp [WayModel.countKern, hx]
  rw [hk, compound_expect_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]

/-- **A value of the reading is a solution of the equation of the count.**

* `K`, `D`, `H`, `A`, `Ar`, `X`, `[Field K]`, `M`, `term`, `p₀`, `disc`, `h`: as in
  `WayModel.countPart`
* `b`, `v`: the continuation counts and the candidate

The result is the equivalence with the two lines of the count. -/
theorem WayModel.countPart_isValue_iff (M : WayModel K D H A Ar X) (term : K → K → K) (p₀ : K)
    (disc : D → K) (h : H) (b v : X → K) :
    (M.countPart term p₀ disc h).IsValue b v ↔
      (∀ x, M.terminal x = true → v x = b x) ∧ ∀ x, M.terminal x = false →
        v x = 1 + ∑ y ∈ M.ways h x, M.wayTerm term p₀ disc h x y * v y.2 :=
  ⟨fun hv => ⟨hv.stop, fun x hx =>
      (hv.move x hx).trans (congrArg (1 + ·) (M.expect_countKern term p₀ disc h hx v))⟩,
    fun hv => ⟨hv.1, fun x hx =>
      (hv.2 x hx).trans (congrArg (1 + ·) (M.expect_countKern term p₀ disc h hx v).symm)⟩⟩

/-- **The value of the reading is the count of the model**, and nothing else is, under the rank law.

* `K`, `D`, `H`, `A`, `Ar`, `X`, `[Field K]`: as in `WayModel.countPart`
* `M`, `hM`: the model, with the rank law
* `term`, `p₀`, `disc`, `h`: as in `WayModel.countPart`
* `Vbar`: the continuation counts at the terminal states
* `v`: the candidate

The result is the equivalence. -/
theorem WayModel.countPart_isValue_iff_count {M : WayModel K D H A Ar X} (hM : M.RankLaw)
    (term : K → K → K) (p₀ : K) (disc : D → K) (Vbar : H → X → K) (h : H) (v : X → K) :
    (M.countPart term p₀ disc h).IsValue (Vbar h) v ↔ v = M.count term p₀ disc Vbar h := by
  rw [M.countPart_isValue_iff]
  constructor
  · exact fun hv => WayModel.count_unique hM term p₀ disc Vbar h v hv.1 hv.2
  · rintro rfl
    exact ⟨fun _ hx => M.count_terminal term p₀ disc Vbar h hx,
      fun _ hx => WayModel.count_move hM term p₀ disc Vbar h hx⟩

/-- the mass of a row of the count at a state that is not terminal is the sum of its terms.

* `K`, `D`, `H`, `A`, `Ar`, `X`, `[Field K]`, `M`, `term`, `p₀`, `disc`, `h`, `x`, `hx`: as in
  `WayModel.expect_countKern`

The result is the equation. -/
theorem WayModel.mass_countKern (M : WayModel K D H A Ar X) (term : K → K → K) (p₀ : K)
    (disc : D → K) (h : H) {x : X} (hx : M.terminal x = false) :
    Meas.mass (M.countKern term p₀ disc h x) = ∑ y ∈ M.ways h x, M.wayTerm term p₀ disc h x y := by
  rw [Meas.mass_eq_expect, M.expect_countKern term p₀ disc h hx]
  simp only [mul_one]

/-- the weights of the count are not negative if the terms are not.

* `K`, `D`, `H`, `A`, `Ar`, `X`, `[Field K]`, `M`, `term`, `p₀`, `disc`, `h`: as in
  `WayModel.countPart`
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `ht`: the terms of the waypoints are not negative
* `x`: the state

The result is `Meas.NonNeg (M.countKern term p₀ disc h x)`. -/
theorem WayModel.countKern_nonNeg [LinearOrder K] [IsStrictOrderedRing K]
    {M : WayModel K D H A Ar X} {term : K → K → K} {p₀ : K} {disc : D → K} {h : H}
    (ht : ∀ x, ∀ y ∈ M.ways h x, 0 ≤ M.wayTerm term p₀ disc h x y) (x : X) :
    Meas.NonNeg (M.countKern term p₀ disc h x) := by
  unfold WayModel.countKern
  split_ifs
  · exact le_rfl
  · refine Finset.sum_nonneg fun y hy a => ?_
    exact mul_nonneg (ht x y hy) ((Meas.isProb_pure y.2).1 a)

end OneModel

/-! ## A family of models -/

section Family

variable [Field K]

/-- **A family of models as the count of a human reads it.**

* `K`, `D`, `H`, `A`, `Ar`: as in `WayModel` (implicit)
* `ι`, `St`: the indices of the models and the states of each (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model at each index
* `L`: the link from each model to each other, with the entry laws of its hand-overs
* `term`, `disc`: the term of a waypoint and the discount, the same in all models
* `p₀`: the yardstick, for each model
* `h`: the human, under the same label in all models

The result is a `ModelFamily`. -/
noncomputable def countFamily (M : (i : ι) → WayModel K D H A Ar (St i))
    (L : (i j : ι) → PartLink K (St i) (St j)) (term : K → K → K) (p₀ : ι → K) (disc : D → K)
    (h : H) : ModelFamily K K ι St where
  model i := (M i).countPart term (p₀ i) disc h
  link := L

variable (M : (i : ι) → WayModel K D H A Ar (St i)) (L : (i j : ι) → PartLink K (St i) (St j))
  (term : K → K → K) (p₀ : ι → K) (disc : D → K) (h : H)

/-- **The count in a family**: the three lines of the joined system, written out. At a hand-over the
count is the mean of the counts of the entry states.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `M`, `L`, `term`, `p₀`, `disc`, `h`: as in
  `countFamily`
* `r`: the rule that says which link is used where
* `b`, `v`: the continuation counts at the exits at which no link is used, and the candidate

The result is the equivalence of `ModelFamily.IsValue` and the three lines. -/
theorem countFamily_isValue_iff (r : PassRule ι St) (b v : Place ι St → K) :
    (countFamily M L term p₀ disc h).IsValue r b v ↔
      (∀ (i j : ι) (x : St i) (ε : Meas K (St j)), r ⟨i, x⟩ = some j → (L i j).hand x = some ε →
        v ⟨i, x⟩ = Meas.expect ε fun y => v ⟨j, y⟩) ∧
      (∀ i x, (countFamily M L term p₀ disc h).handAt r ⟨i, x⟩ = none →
        (M i).terminal x = true → v ⟨i, x⟩ = b ⟨i, x⟩) ∧
      ∀ i x, (countFamily M L term p₀ disc h).handAt r ⟨i, x⟩ = none →
        (M i).terminal x = false → v ⟨i, x⟩ =
          1 + ∑ y ∈ (M i).ways h x, (M i).wayTerm term (p₀ i) disc h x y * v ⟨i, y.2⟩ := by
  constructor
  · refine fun hv => ⟨fun i j x ε hj hε => ?_, fun i x hn ht => hv.stop ⟨i, x⟩ hn ht,
      fun i x hn ht => ?_⟩
    · rw [hv.hand ⟨i, x⟩ _ ((countFamily M L term p₀ disc h).handAt_eq hj hε), Meas.expect_map]
    · exact (hv.move ⟨i, x⟩ hn ht).trans
        (congrArg (1 + ·) ((M i).expect_countKern term (p₀ i) disc h ht _))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun p ε hp => ?_, fun p hn ht => h2 p.1 p.2 hn ht, fun p hn ht => ?_⟩
    · obtain ⟨j, ε, hj, hε, rfl⟩ := ModelFamily.handAt_some hp
      rw [Meas.expect_map]
      exact h1 p.1 j p.2 ε hj hε
    · exact (h3 p.1 p.2 hn ht).trans
        (congrArg (1 + ·) ((M p.1).expect_countKern term (p₀ p.1) disc h ht
          fun x => v ⟨p.1, x⟩).symm)

section Order

variable [LinearOrder K] [IsStrictOrderedRing K] {M L term p₀ disc h}

/-- **When the count in a finite family is well posed**, where in every model the terms of the
waypoints of a state add up to at most 1: exactly if from every place play can reach an exit at
which no link is used, or a state at which they add up to less than 1.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `M`, `L`, `term`, `p₀`, `disc`, `h`: as in
  `countFamily` (the data implicit)
* `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[Finite ι]`, `[∀ i, Finite (St i)]`: finitely many models with finitely many states
* `r`: the rule (implicit)
* `hε`: every entry law is a probability
* `ht`, `hs`: the terms are not negative, and those of a state add up to at most 1

The result is the equivalence. -/
theorem countFamily_wellPosed_iff [Finite ι] [∀ i, Finite (St i)] {r : PassRule ι St}
    (hε : ∀ i j, (L i j).EntryProb)
    (ht : ∀ i x, ∀ y ∈ (M i).ways h x, 0 ≤ (M i).wayTerm term (p₀ i) disc h x y)
    (hs : ∀ i x, ∑ y ∈ (M i).ways h x, (M i).wayTerm term (p₀ i) disc h x y ≤ 1) :
    WellPosed K ((countFamily M L term p₀ disc h).joinKern r) ↔
      ∀ p, ∃ q, Passes ((countFamily M L term p₀ disc h).joinKern r) p q ∧
        (countFamily M L term p₀ disc h).handAt r q = none ∧ ((M q.1).terminal q.2 = true ∨
          ∑ y ∈ (M q.1).ways h q.2, (M q.1).wayTerm term (p₀ q.1) disc h q.2 y < 1) := by
  have hk : ∀ i x, Meas.IsSubProb (((countFamily M L term p₀ disc h).model i).kern x) :=
    fun i x => by
      refine ⟨WayModel.countKern_nonNeg (ht i) x, ?_⟩
      cases hx : (M i).terminal x with
      | true =>
        have e : (M i).countKern term (p₀ i) disc h x = 0 := by simp [WayModel.countKern, hx]
        show Meas.mass ((M i).countKern term (p₀ i) disc h x) ≤ 1
        rw [e]
        exact zero_le_one
      | false => exact ((M i).mass_countKern term (p₀ i) disc h hx).le.trans (hs i x)
  rw [ModelFamily.wellPosed_iff hε hk]
  refine forall_congr' fun p => exists_congr fun q => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  show (M q.1).terminal q.2 = true ∨ Meas.mass ((M q.1).countKern term (p₀ q.1) disc h q.2) < 1 ↔ _
  cases hq : (M q.1).terminal q.2 with
  | true => simp
  | false => rw [(M q.1).mass_countKern term (p₀ q.1) disc h hq]

end Order

end Family

/-! ## The term `w^(1−ζ) q^ζ`: the two ways of counting, and a bound of the rows -/

section Real

/-- the term of a waypoint is at most its probability, if this is at most the volume and `ζ ≥ 1`. So
the terms of a state add up to at most 1 if every probability is at most the volume of its waypoint
and the probabilities add up to at most 1.

* `ζ`, `hζ`: the exponent, at least 1
* `w`, `q`, `hq`, `hqw`: the volume and the probability, with `0 ≤ q ≤ w`

The result is `termReal ζ w q ≤ q`. -/
theorem termReal_le_right {ζ w q : ℝ} (hζ : 1 ≤ ζ) (hq : 0 ≤ q) (hqw : q ≤ w) :
    termReal ζ w q ≤ q := by
  rcases hq.eq_or_lt with h0 | hq
  · rw [← h0, termReal, Real.zero_rpow (by linarith), mul_zero]
  have h1 : w ^ (1 - ζ) ≤ q ^ (1 - ζ) := Real.rpow_le_rpow_of_nonpos hq hqw (by linarith)
  calc termReal ζ w q ≤ q ^ (1 - ζ) * q ^ ζ :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hq.le _)
    _ = q := by rw [← Real.rpow_add hq, sub_add_cancel, Real.rpow_one]

variable {M : (i : ι) → WayModel ℝ D H A Ar (St i)} {L : (i j : ι) → PartLink ℝ (St i) (St j)}
  {ζ : ℝ} {p₀ : ι → ℝ} {disc : D → ℝ} {h : H} {r : PassRule ι St} {b v : Place ι St → ℝ}

/-- **The count of a family at a hand-over is the second way of counting**, if the entry states are
in use and not terminal.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `M`, `L`, `p₀`, `disc`, `h`: as in `countFamily`, over ℝ
* `ζ`, `hζ`: the exponent, not 0
* `r`, `b`, `v`, `hv`: the rule, the inputs and a value of the family
* `i`, `j`, `x`, `ε`, `hj`, `hε`: at the state `x` of the model `i` the rule uses the link into `j`,
  which has the entry law `ε`
* `hu`, `ht`: the states that `ε` charges are not handed over and not terminal

The result is `v ⟨i, x⟩ = EntryCount.mean …`, with the rows of the entry states. -/
theorem countFamily_hand_mean (hζ : ζ ≠ 0)
    (hv : (countFamily M L (termReal ζ) p₀ disc h).IsValue r b v) {i j : ι} {x : St i}
    {ε : Meas ℝ (St j)} (hj : r ⟨i, x⟩ = some j) (hε : (L i j).hand x = some ε)
    (hu : ∀ y ∈ ε.support, (countFamily M L (termReal ζ) p₀ disc h).handAt r ⟨j, y⟩ = none)
    (ht : ∀ y ∈ ε.support, (M j).terminal y = false) :
    v ⟨i, x⟩ = EntryCount.mean ζ ε ((M j).entryWays h ε) (fun w => (M j).wayW h w / p₀ j)
      ((M j).entryQ disc h) fun w => v ⟨j, w.2⟩ := by
  obtain ⟨h1, -, h3⟩ := (countFamily_isValue_iff M L _ p₀ disc h r b v).1 hv
  rw [h1 i j x ε hj hε]
  exact Meas.expect_congr fun y hy => (h3 j y (hu y hy) (ht y hy)).trans
    (EntryCount.row_entryQ (M j) hζ (p₀ j) disc h ((M j).ways_subset_entryWays h hy)
      fun w => v ⟨j, w.2⟩).symm

/-- **The first way of counting gives at most the count of the family**, for `ζ ≥ 1`.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `M`, `L`, `p₀`, `disc`, `h`, `r`, `b`, `v`, `hv`, `i`, `j`, `x`,
  `ε`, `hj`, `hε`, `hu`, `ht`: as in `countFamily_hand_mean`
* `ζ`, `hζ`: the exponent, at least 1
* `hp`: `ε` is a probability
* `hM`, `hp₀`, `hd`: the data of the model `j` are sound; its yardstick and the discount are not
  negative
* `h0`: the value is not negative

The result is `EntryCount.inside … ≤ v ⟨i, x⟩`. -/
theorem countFamily_inside_le (hζ : 1 ≤ ζ)
    (hv : (countFamily M L (termReal ζ) p₀ disc h).IsValue r b v) {i j : ι} {x : St i}
    {ε : Meas ℝ (St j)} (hj : r ⟨i, x⟩ = some j) (hε : (L i j).hand x = some ε)
    (hu : ∀ y ∈ ε.support, (countFamily M L (termReal ζ) p₀ disc h).handAt r ⟨j, y⟩ = none)
    (ht : ∀ y ∈ ε.support, (M j).terminal y = false) (hp : Meas.IsProb ε) (hM : (M j).Sound)
    (hp₀ : 0 ≤ p₀ j) (hd : ∀ d, 0 ≤ disc d) (h0 : ∀ p, 0 ≤ v p) :
    EntryCount.inside ζ ε ((M j).entryWays h ε) (fun w => (M j).wayW h w / p₀ j)
      ((M j).entryQ disc h) (fun w => v ⟨j, w.2⟩) ≤ v ⟨i, x⟩ := by
  rw [countFamily_hand_mean (by linarith) hv hj hε hu ht]
  refine EntryCount.inside_le_mean hζ hp (fun w _ => div_nonneg ?_ hp₀) (fun w _ => h0 _)
    fun y _ w _ => EntryCount.entryQ_nonneg hM hd h y w
  refine mul_nonneg ?_ (hM.stateW_pos w.2).le
  cases w.1 with
  | none => exact zero_le_one
  | some a => exact (hM.actW_pos h a).le

end Real

end SafeAgents
