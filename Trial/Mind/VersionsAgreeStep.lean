import Trial.Mind.VersionsAgreeEx

/-!
# To agree in the long run: independent readings are not enough, they must be repeated

The theorems of `VersionsAgreeIff.lean` are about readings that are independent *and* have the same
law at each step.  This file shows that independence alone is not enough.  If the law of a reading
may change from step to step (`stepLaw`), then the claim that beliefs merge which are proportional
on each set of hypotheses that give the whole sequence the same law (`IndependentIsEnough`) is
false (`not_independentIsEnough`).

In the example only the first reading says something about the two hypotheses, and all later ones
are tosses of a fair coin.  So two different first beliefs differ for ever, though the two
hypotheses give the sequence different laws.
-/

open MeasureTheory Filter Topology

namespace SafeAgents.Mind

section Step

variable {Θ Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- **The law of a sequence of independent readings whose law may change from step to step.**

* `Θ`, `Ω`: the hypotheses and the readings
* `[Fintype Ω]`: there are finitely many readings
* `[MeasurableSpace Ω]`, `[MeasurableSingletonClass Ω]`: each set of readings has a probability
* `L`: the table of the probabilities at each step
* `h0`: the hypothesis that no entry is negative
* `h1`: the hypothesis that each row adds up to 1
* `θ`: the hypothesis

The result is a measure on the sequences. -/
noncomputable def stepLaw (L : ℕ → Θ → Ω → ℝ) (h0 : ∀ i θ ω, 0 ≤ L i θ ω)
    (h1 : ∀ i θ, ∑ ω, L i θ ω = 1) (θ : Θ) : Measure (ℕ → Ω) :=
  Measure.infinitePi fun i => (ReadingLaws.ofFinite (L i) (h0 i) (h1 i)).law θ

omit [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
/-- **The likelihood of the first readings**, with a table for each step.

* `Θ`, `Ω`: the hypotheses and the readings
* `L`: the table of the probabilities at each step
* `θ`: the hypothesis
* `r`: the record `(n, ω)`: the first `n` readings of the sequence `ω`

The result is the product of the probabilities. -/
def stepLik (L : ℕ → Θ → Ω → ℝ) (θ : Θ) (r : ℕ × (ℕ → Ω)) : ℝ :=
  ∏ i ∈ Finset.range r.1, L i θ (r.2 i)

end Step

/-- **The claim for independent readings with changing laws**: beliefs that are proportional on each
set of hypotheses that give the whole sequence the same law merge almost surely under each
hypothesis that both hold possible.

The result is a closed proposition; it is false (`not_independentIsEnough`). -/
def IndependentIsEnough : Prop :=
  ∀ (Θ Ω : Type) [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (L : ℕ → Θ → Ω → ℝ) (h0 : ∀ i θ ω, 0 ≤ L i θ ω) (h1 : ∀ i θ, ∑ ω, L i θ ω = 1)
    (p q : FinDist ℝ Θ), p.IsProb → q.IsProb →
    (∀ θ₀, PropOn p.toFinsupp q.toFinsupp {θ | stepLaw L h0 h1 θ = stepLaw L h0 h1 θ₀}) →
      ∀ θ₀, p.toFinsupp θ₀ ≠ 0 → q.toFinsupp θ₀ ≠ 0 → ∀ᵐ ω ∂stepLaw L h0 h1 θ₀, ∀ θ,
        Tendsto (fun n => (postGiven p (stepLik L) (n, ω)).toFinsupp θ
          - (postGiven q (stepLik L) (n, ω)).toFinsupp θ) atTop (𝓝 0)

namespace OnlyFirst

/-- The tables: at the first step the coin of `Coins.table`, later a fair coin.

* `i`: the step
* `θ`: the hypothesis
* `ω`: the side that is shown

The result is a probability. -/
noncomputable def table (i : ℕ) (θ ω : Bool) : ℝ := if i = 0 then Coins.table θ ω else 1 / 2

/-- No entry is negative.

* `i`: the step
* `θ`: the hypothesis
* `ω`: the side that is shown

The result is the inequality. -/
theorem table_nonneg (i : ℕ) (θ ω : Bool) : 0 ≤ table i θ ω := by
  unfold table
  split_ifs
  · exact (Coins.table_pos θ ω).le
  · norm_num

/-- Each row adds up to 1.

* `i`: the step
* `θ`: the hypothesis

The result is the equation. -/
theorem table_sum (i : ℕ) (θ : Bool) : ∑ ω, table i θ ω = 1 := by
  unfold table
  split_ifs
  · exact Coins.table_sum θ
  · simp

/-- The likelihood of a record with at least one reading: only the first one matters.

* `θ`: the hypothesis
* `n`: the number of the readings after the first one
* `ω`: the sequence of the readings

The result is the product of a common factor and the entry for the first reading. -/
theorem stepLik_succ (θ : Bool) (n : ℕ) (ω : ℕ → Bool) :
    stepLik table θ (n + 1, ω) = (1 / 2) ^ n * Coins.table θ (ω 0) := by
  have h1 : ∀ i, table (i + 1) θ (ω (i + 1)) = 1 / 2 := fun i =>
    ite_eq_right (Nat.succ_ne_zero i)
  simp only [stepLik, Finset.prod_range_succ', h1, Finset.prod_const, Finset.card_range]
  rfl

/-- The two hypotheses give the sequence different laws.

The result is that no two different hypotheses have the same `stepLaw`. -/
theorem stepLaw_injective : Function.Injective (stepLaw table table_nonneg table_sum) := by
  intro θ θ' h
  have h1 := congrArg (Measure.map fun ω : ℕ → Bool => ω 0) h
  simp only [stepLaw, Measure.infinitePi_map_eval] at h1
  have h2 := congrFun ((ofFinite_law_eq_iff θ θ').1 h1) θ
  by_contra hne
  simp only [table, ite_eq_left, Coins.table] at h2
  rw [ite_eq_right hne] at h2
  norm_num at h2

/-- **The two beliefs keep a distance**: after each record with at least one reading the weights
that they give to `true` differ by 1/4 if the first toss shows `true`, and by 3/20 if not.

* `n`: the number of the readings after the first one
* `ω`: the sequence of the readings

The result is the equation. -/
theorem distance (n : ℕ) (ω : ℕ → Bool) :
    (postGiven Coins.one (stepLik table) (n + 1, ω)).toFinsupp true
        - (postGiven Coins.two (stepLik table) (n + 1, ω)).toFinsupp true
      = if ω 0 = true then 1 / 4 else 3 / 20 := by
  have hc : ((1 : ℝ) / 2) ^ n ≠ 0 := by positivity
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, postGiven, postGiven, normalise_weight,
    normalise_weight]
  simp only [jointGiven, Coins.one, Coins.two, FinDist.reweight, FinDist.weight, FinDist.mass,
    List.map_cons, List.map_nil, stepLik_succ]
  generalize ((1 : ℝ) / 2) ^ n = c at hc ⊢
  cases ω 0 <;> simp [Coins.table] <;> field_simp <;> norm_num

end OnlyFirst

/-- **It is false**: a hypothesis on which only the first reading depends is never settled.

The result is the negation of `IndependentIsEnough`. -/
theorem not_independentIsEnough : ¬ IndependentIsEnough := by
  intro h
  have h1 := h Bool Bool OnlyFirst.table OnlyFirst.table_nonneg OnlyFirst.table_sum Coins.one
    Coins.two Coins.isProb.1 Coins.isProb.2
    (fun θ₀ θ hθ θ' hθ' => by rw [OnlyFirst.stepLaw_injective (hθ.trans hθ'.symm)]) true
    (Coins.weight_ne_zero true).1 (Coins.weight_ne_zero true).2
  have hprob : IsProbabilityMeasure (stepLaw OnlyFirst.table OnlyFirst.table_nonneg
      OnlyFirst.table_sum true) := by
    unfold stepLaw
    infer_instance
  obtain ⟨ω, h2⟩ := h1.exists
  have h3 := (h2 true).comp (tendsto_add_atTop_nat 1)
  simp only [Function.comp_def, OnlyFirst.distance] at h3
  have h4 := tendsto_nhds_unique h3 tendsto_const_nhds
  split_ifs at h4 <;> norm_num at h4

end SafeAgents.Mind
