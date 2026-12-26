import Trial.Mind.VersionsAgreeFinite

/-!
# To agree in the long run: two examples

* `Coins.merge`, `Coins.never_agree`: **to agree in the long run asks for less than to agree after
  each record.**  Two AI players see tosses of a coin that shows one side with chance 3/4 and do not
  know which side.  They start from different beliefs.  After no record do they agree, but almost
  surely their beliefs merge.
* `not_mergeAnyway`: **a law that neither holds possible has to be left out.**  The claim that
  beliefs which are proportional on each set of hypotheses with the same law merge under *every* law
  (`MergeAnyway`) is false.  In the example the readings that come say nothing about the two
  hypotheses in question, so each AI player keeps its first belief for ever
  (`Unforeseen.after_eq`).
-/

open MeasureTheory Filter Topology

namespace SafeAgents.Mind

/-! ### Two coins -/

namespace Coins

/-- The table: the coin shows one of its sides with chance 3/4.

* `θ`: the side that comes more often
* `ω`: the side that is shown

The result is a probability. -/
noncomputable def table (θ ω : Bool) : ℝ := if ω = θ then 3 / 4 else 1 / 4

/-- The first belief of the one AI player: both hypotheses alike.

The result is a weighted list. -/
noncomputable def one : FinDist ℝ Bool := ⟨[(true, 1 / 2), (false, 1 / 2)]⟩

/-- The first belief of the other: 1/4 and 3/4.

The result is a weighted list. -/
noncomputable def two : FinDist ℝ Bool := ⟨[(true, 1 / 4), (false, 3 / 4)]⟩

/-- Each entry of the table is positive.

* `θ`: the side that comes more often
* `ω`: the side that is shown

The result is the strict inequality. -/
theorem table_pos (θ ω : Bool) : 0 < table θ ω := by
  unfold table; split_ifs <;> norm_num

/-- Each row of the table adds up to 1.

* `θ`: the side that comes more often

The result is the equation. -/
theorem table_sum (θ : Bool) : ∑ ω, table θ ω = 1 := by
  cases θ <;> simp [table] <;> norm_num

/-- The two laws of the tosses.

The result is the family that the table gives. -/
noncomputable def laws : ReadingLaws Bool Bool :=
  ReadingLaws.ofFinite table (fun θ ω => (table_pos θ ω).le) table_sum

/-- Both first beliefs are probabilities.

The result is the pair of the two statements. -/
theorem isProb : one.IsProb ∧ two.IsProb := by
  refine ⟨⟨fun p hp => ?_, ?_⟩, ⟨fun p hp => ?_, ?_⟩⟩
  · rcases List.mem_pair.1 hp with rfl | rfl <;> norm_num
  · simp [one, FinDist.mass]; norm_num
  · rcases List.mem_pair.1 hp with rfl | rfl <;> norm_num
  · simp [two, FinDist.mass]; norm_num

/-- The weights of the two beliefs.

* `θ`: the side that comes more often

The result is that neither gives a hypothesis the weight 0. -/
theorem weight_ne_zero (θ : Bool) : one.toFinsupp θ ≠ 0 ∧ two.toFinsupp θ ≠ 0 := by
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply]
  cases θ <;> simp [one, two, FinDist.weight]

/-- **The beliefs merge**, almost surely under each of the two hypotheses.

* `θ₀`: the side that comes more often

The result is that for almost all sequences of tosses the distance tends to 0. -/
theorem merge (θ₀ : Bool) : ∀ᵐ ω ∂laws.seqLaw θ₀, laws.Merge one two ω := by
  refine merge_of_injective isProb.1.1 isProb.2.1 (fun θ θ' h => ?_) (weight_ne_zero θ₀).1
    (weight_ne_zero θ₀).2
  have h1 := congrFun h θ
  unfold table at h1
  by_contra hne
  rw [ite_eq_left rfl, ite_eq_right hne] at h1
  norm_num at h1

/-- **After no record do the two agree.**

* `ω`: the sequence of the tosses
* `n`: how many of them have been seen

The result is that the two beliefs differ. -/
theorem never_agree (ω : ℕ → Bool) (n : ℕ) : laws.after one ω n ≠ laws.after two ω n := by
  intro h
  have hl : ∀ θ, laws.firstLik θ (n, ω) ≠ 0 := fun θ =>
    (Finset.prod_pos fun i _ => table_pos θ (ω i)).ne'
  have hmass : ∀ p : FinDist ℝ Bool, p.NonNeg → p.toFinsupp true ≠ 0 →
      (jointGiven p laws.firstLik (n, ω)).mass ≠ 0 := by
    intro p hp h1 h2
    exact h1 (prior_zero_of_mass_zero hp
      (fun θ r => Finset.prod_nonneg fun i _ => (table_pos θ (r.2 i)).le) h2 (hl true))
  have h3 := eq_of_agree_of_full isProb.1 isProb.2 hl (hmass _ isProb.1.1 (weight_ne_zero true).1)
    (hmass _ isProb.2.1 (weight_ne_zero true).2) h
  have h4 := DFunLike.congr_fun h3 true
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply] at h4
  simp [one, two, FinDist.weight] at h4

end Coins

/-! ### A law that nobody expected -/

namespace Unforeseen

/-- The table for three hypotheses and three readings, each called 0, 1, 2.  The reading 1 speaks
for the hypothesis 1 and against 2, the reading 2 the other way round, and the reading 0 says
nothing about the two.  Under the hypothesis 0 only the reading 0 comes.

* `θ`: the hypothesis
* `ω`: the reading

The result is a probability. -/
noncomputable def table (θ ω : Fin 3) : ℝ :=
  if θ = 0 then (if ω = 0 then 1 else 0) else if ω = θ then 1 / 2 else 1 / 4

/-- The first belief of the one AI player: the hypotheses 1 and 2 alike, the hypothesis 0 not at
all.

The result is a weighted list. -/
noncomputable def one : FinDist ℝ (Fin 3) := ⟨[(1, 1 / 2), (2, 1 / 2)]⟩

/-- The first belief of the other: 1/4 and 3/4, the hypothesis 0 not at all.

The result is a weighted list. -/
noncomputable def two : FinDist ℝ (Fin 3) := ⟨[(1, 1 / 4), (2, 3 / 4)]⟩

/-- No entry of the table is negative.

* `θ`: the hypothesis
* `ω`: the reading

The result is the inequality. -/
theorem table_nonneg (θ ω : Fin 3) : 0 ≤ table θ ω := by
  unfold table; split_ifs <;> norm_num

/-- Each row of the table adds up to 1.

* `θ`: the hypothesis

The result is the equation. -/
theorem table_sum (θ : Fin 3) : ∑ ω, table θ ω = 1 := by
  fin_cases θ <;> simp [table, Fin.sum_univ_three] <;> norm_num

/-- The three laws of the readings.

The result is the family that the table gives. -/
noncomputable def laws : ReadingLaws (Fin 3) (Fin 3) :=
  ReadingLaws.ofFinite table table_nonneg table_sum

/-- Both first beliefs are probabilities.

The result is the pair of the two statements. -/
theorem isProb : one.IsProb ∧ two.IsProb := by
  refine ⟨⟨fun p hp => ?_, ?_⟩, ⟨fun p hp => ?_, ?_⟩⟩
  · rcases List.mem_pair.1 hp with rfl | rfl <;> norm_num
  · simp [one, FinDist.mass]; norm_num
  · rcases List.mem_pair.1 hp with rfl | rfl <;> norm_num
  · simp [two, FinDist.mass]; norm_num

/-- Different hypotheses give the readings different laws.

The result is that the rows of the table are different. -/
theorem table_injective : Function.Injective table := by
  intro θ θ' h
  have h1 := congrFun h 0
  have h2 := congrFun h 1
  fin_cases θ <;> fin_cases θ' <;> simp [table] at h1 h2 ⊢

/-- **As long as only the reading 0 comes, the two keep their first beliefs**: the weight of the
hypothesis 1 stays 1/2 and 1/4.

* `ω`: the sequence of the readings
* `h`: the hypothesis that each of them is 0
* `n`: how many of them have been seen

The result is the pair of the two weights. -/
theorem after_eq {ω : ℕ → Fin 3} (h : ∀ i, ω i = 0) (n : ℕ) :
    laws.after one ω n 1 = 1 / 2 ∧ laws.after two ω n 1 = 1 / 4 := by
  have hl : ∀ θ : Fin 3, θ ≠ 0 → laws.firstLik θ (n, ω) = (1 / 4) ^ n := by
    intro θ hθ
    have h1 : ∀ i, laws.dens θ (ω i) = 1 / 4 := fun i => by
      rw [h i]
      change table θ 0 = 1 / 4
      rw [table, ite_eq_right hθ, ite_eq_right hθ.symm]
    simp only [ReadingLaws.firstLik, h1, Finset.prod_const, Finset.card_range]
  have h1 := hl 1 (by decide)
  have h2 := hl 2 (by decide)
  have hc : ((1 : ℝ) / 4) ^ n ≠ 0 := by positivity
  constructor
  · rw [ReadingLaws.after, FinDist.toFinsupp_apply, postGiven, normalise_weight]
    simp only [jointGiven, one, FinDist.reweight, FinDist.weight, FinDist.mass, List.map_cons,
      List.map_nil, h1, h2]
    generalize ((1 : ℝ) / 4) ^ n = c at hc ⊢
    simp
    field_simp
    norm_num
  · rw [ReadingLaws.after, FinDist.toFinsupp_apply, postGiven, normalise_weight]
    simp only [jointGiven, two, FinDist.reweight, FinDist.weight, FinDist.mass, List.map_cons,
      List.map_nil, h1, h2]
    generalize ((1 : ℝ) / 4) ^ n = c at hc ⊢
    simp
    field_simp
    norm_num

end Unforeseen

/-- **The claim without the restriction**: beliefs that are proportional on each set of hypotheses
that give the readings the same law merge almost surely under every hypothesis, also under one whose
law neither holds possible.

The result is a closed proposition; it is false (`not_mergeAnyway`). -/
def MergeAnyway : Prop :=
  ∀ (Θ Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (L : Θ → Ω → ℝ)
    (h0 : ∀ θ ω, 0 ≤ L θ ω) (h1 : ∀ θ, ∑ ω, L θ ω = 1) (p q : FinDist ℝ Θ),
    p.IsProb → q.IsProb → (∀ θ₀, PropOn p.toFinsupp q.toFinsupp {θ | L θ = L θ₀}) →
      ∀ θ₀, ∀ᵐ ω ∂(ReadingLaws.ofFinite L h0 h1).seqLaw θ₀,
        (ReadingLaws.ofFinite L h0 h1).Merge p q ω

/-- **It is false**: under a law that neither expected, only readings come that say nothing about
the hypotheses which the two hold possible.

The result is the negation of `MergeAnyway`. -/
theorem not_mergeAnyway : ¬ MergeAnyway := by
  intro h
  have h1 := h (Fin 3) (Fin 3) Unforeseen.table Unforeseen.table_nonneg
    Unforeseen.table_sum Unforeseen.one Unforeseen.two Unforeseen.isProb.1 Unforeseen.isProb.2
    (fun θ₀ θ hθ θ' hθ' => by rw [Unforeseen.table_injective (hθ.trans hθ'.symm)]) 0
  have h2 : ∀ᵐ ω ∂Unforeseen.laws.seqLaw 0, ∀ i, ω i = 0 := by
    refine Unforeseen.laws.ae_forall (p := fun a => a = 0)
      ((Unforeseen.laws.ae_dens_pos 0).mono fun ω hω => ?_)
    by_contra hne
    have h3 : Unforeseen.laws.dens 0 ω = 0 := ite_eq_right hne
    exact hω.ne' h3
  obtain ⟨ω, h3, h4⟩ := (Filter.Eventually.and h1 h2).exists
  have h5 := h3 1
  have h6 : ∀ n, Unforeseen.laws.after Unforeseen.one ω n 1
      - Unforeseen.laws.after Unforeseen.two ω n 1 = 1 / 4 := fun n => by
    rw [(Unforeseen.after_eq h4 n).1, (Unforeseen.after_eq h4 n).2]; norm_num
  have h7 : Tendsto (fun _ : ℕ => (1 / 4 : ℝ)) atTop (𝓝 0) := by
    refine h5.congr fun n => ?_
    exact h6 n
  have h8 := tendsto_nhds_unique h7 tendsto_const_nhds
  norm_num at h8

end SafeAgents.Mind
