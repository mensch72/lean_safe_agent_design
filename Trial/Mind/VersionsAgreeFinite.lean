import Trial.Mind.VersionsAgreeIff

/-!
# When two AI players come to agree in the long run: finitely many readings

With finitely many readings a law of the readings is a table `L θ ω` of probabilities.  This file
reads the theorems of `VersionsAgreeIff.lean` for such tables.

* `ReadingLaws.ofFinite`: the family of laws that a table gives; `ofFinite_law_singleton`: the
  probability of a reading is its entry; `ofFinite_law_eq_iff`: two hypotheses give the readings the
  same law exactly if their rows are the same.
* `merge_iff_propOn_finite`: **the beliefs merge almost surely under each law of the readings that
  both hold possible exactly if they are proportional on each set of hypotheses with the same row.**
* `merge_iff_scaledOn_finite`: the same for each law that at least one of them holds possible, with
  a factor other than 0.
* `merge_of_injective`: if no two hypotheses have the same row, all first beliefs merge.
-/

open MeasureTheory Filter Topology

namespace SafeAgents.Mind

variable {Θ Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- **The laws of the readings that a table of probabilities gives.**

* `Θ`, `Ω`: the hypotheses and the readings
* `[Fintype Ω]`: there are finitely many readings
* `[MeasurableSpace Ω]`, `[MeasurableSingletonClass Ω]`: each set of readings has a probability
* `L`: the table: the probability of each reading under each hypothesis
* `h0`: the hypothesis that no entry is negative
* `h1`: the hypothesis that each row adds up to 1

The result is the family with the entries as densities with respect to counting. -/
noncomputable def ReadingLaws.ofFinite (L : Θ → Ω → ℝ) (h0 : ∀ θ ω, 0 ≤ L θ ω)
    (h1 : ∀ θ, ∑ ω, L θ ω = 1) : ReadingLaws Θ Ω where
  base := Measure.count
  dens := L
  meas := fun θ => measurable_of_finite (L θ)
  nonneg := h0
  total := fun θ => by
    rw [lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun ω _ => h0 θ ω, h1,
      ENNReal.ofReal_one]

variable {L : Θ → Ω → ℝ} {h0 : ∀ θ ω, 0 ≤ L θ ω} {h1 : ∀ θ, ∑ ω, L θ ω = 1}

/-- The probability of a reading is its entry in the table.

* `Θ`, `Ω`: the hypotheses and the readings
* `[Fintype Ω]`: there are finitely many readings
* `[MeasurableSpace Ω]`, `[MeasurableSingletonClass Ω]`: each set of readings has a probability
* `L`: the table
* `h0`: the hypothesis that no entry is negative
* `h1`: the hypothesis that each row adds up to 1
* `θ`: the hypothesis
* `ω`: the reading

The result is the equation. -/
theorem ofFinite_law_singleton (θ : Θ) (ω : Ω) :
    (ReadingLaws.ofFinite L h0 h1).law θ {ω} = ENNReal.ofReal (L θ ω) := by
  rw [ReadingLaws.law, withDensity_apply _ (measurableSet_singleton ω)]
  change ∫⁻ a in {ω}, ENNReal.ofReal (L θ a) ∂Measure.count = _
  rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac, Measure.count_singleton,
    one_smul]

/-- Two hypotheses give the readings the same law exactly if their rows are the same.

* `Θ`, `Ω`: the hypotheses and the readings
* `[Fintype Ω]`: there are finitely many readings
* `[MeasurableSpace Ω]`, `[MeasurableSingletonClass Ω]`: each set of readings has a probability
* `L`: the table
* `h0`: the hypothesis that no entry is negative
* `h1`: the hypothesis that each row adds up to 1
* `θ`, `θ'`: the hypotheses

The result is the equivalence. -/
theorem ofFinite_law_eq_iff (θ θ' : Θ) :
    (ReadingLaws.ofFinite L h0 h1).law θ = (ReadingLaws.ofFinite L h0 h1).law θ' ↔ L θ = L θ' := by
  constructor
  · intro h
    funext ω
    have h2 := congrArg (fun P : Measure Ω => P {ω}) h
    simp only [ofFinite_law_singleton] at h2
    exact (ENNReal.ofReal_eq_ofReal_iff (h0 θ ω) (h0 θ' ω)).1 h2
  · intro h
    change Measure.count.withDensity _ = Measure.count.withDensity _
    change (Measure.count.withDensity fun ω => ENNReal.ofReal (L θ ω))
      = Measure.count.withDensity fun ω => ENNReal.ofReal (L θ' ω)
    rw [h]

variable {p q : FinDist ℝ Θ}

/-- **With independent readings of finitely many kinds the beliefs of two AI players merge almost
surely under each law of the readings that both hold possible exactly if their first beliefs are
proportional on each set of hypotheses that give the readings the same law.**

* `Θ`, `Ω`: the hypotheses and the readings
* `[Fintype Ω]`: there are finitely many readings
* `[MeasurableSpace Ω]`, `[MeasurableSingletonClass Ω]`: each set of readings has a probability
* `L`: the table of the probabilities
* `h0`: the hypothesis that no entry is negative
* `h1`: the hypothesis that each row adds up to 1
* `p`, `q`: the two first beliefs, about finitely many hypotheses
* `hp`, `hq`: the hypotheses that no weight is negative

The result is the equivalence. -/
theorem merge_iff_propOn_finite (hp : p.NonNeg) (hq : q.NonNeg) :
    (∀ θ₀, (∃ θ, p.toFinsupp θ ≠ 0 ∧ L θ = L θ₀) → (∃ θ, q.toFinsupp θ ≠ 0 ∧ L θ = L θ₀) →
        ∀ᵐ ω ∂(ReadingLaws.ofFinite L h0 h1).seqLaw θ₀,
          (ReadingLaws.ofFinite L h0 h1).Merge p q ω) ↔
      ∀ θ₀, PropOn p.toFinsupp q.toFinsupp {θ | L θ = L θ₀} := by
  have h := ReadingLaws.merge_iff_propOn (𝓛 := ReadingLaws.ofFinite L h0 h1) hp hq
  simpa only [ReadingLaws.Possible, ofFinite_law_eq_iff] using h

/-- **They merge almost surely under each law that at least one of them holds possible exactly if
their first beliefs are proportional there with a factor other than 0.**

* `Θ`, `Ω`: the hypotheses and the readings
* `[Fintype Ω]`: there are finitely many readings
* `[MeasurableSpace Ω]`, `[MeasurableSingletonClass Ω]`: each set of readings has a probability
* `L`: the table of the probabilities
* `h0`: the hypothesis that no entry is negative
* `h1`: the hypothesis that each row adds up to 1
* `p`, `q`: the two first beliefs, about finitely many hypotheses
* `hp`, `hq`: the hypotheses that no weight is negative

The result is the equivalence. -/
theorem merge_iff_scaledOn_finite (hp : p.NonNeg) (hq : q.NonNeg) :
    (∀ θ₀, (∃ θ, p.toFinsupp θ ≠ 0 ∧ L θ = L θ₀) ∨ (∃ θ, q.toFinsupp θ ≠ 0 ∧ L θ = L θ₀) →
        ∀ᵐ ω ∂(ReadingLaws.ofFinite L h0 h1).seqLaw θ₀,
          (ReadingLaws.ofFinite L h0 h1).Merge p q ω) ↔
      ∀ θ₀, ScaledOn p.toFinsupp q.toFinsupp {θ | L θ = L θ₀} := by
  have h := ReadingLaws.merge_iff_scaledOn (𝓛 := ReadingLaws.ofFinite L h0 h1) hp hq
  simpa only [ReadingLaws.Possible, ofFinite_law_eq_iff] using h

/-- **If no two hypotheses give the readings the same law, all first beliefs merge** almost surely,
under each hypothesis that both hold possible.

* `Θ`, `Ω`: the hypotheses and the readings
* `[Fintype Ω]`: there are finitely many readings
* `[MeasurableSpace Ω]`, `[MeasurableSingletonClass Ω]`: each set of readings has a probability
* `L`: the table of the probabilities
* `h0`: the hypothesis that no entry is negative
* `h1`: the hypothesis that each row adds up to 1
* `p`, `q`: the two first beliefs, about finitely many hypotheses
* `hp`, `hq`: the hypotheses that no weight is negative
* `hL`: the hypothesis that different hypotheses have different rows
* `θ₀`: the hypothesis from which the readings come
* `h`, `h'`: the hypotheses that both beliefs give it a weight other than 0

The result is that the beliefs merge for almost all sequences of readings. -/
theorem merge_of_injective (hp : p.NonNeg) (hq : q.NonNeg) (hL : Function.Injective L) {θ₀ : Θ}
    (h : p.toFinsupp θ₀ ≠ 0) (h' : q.toFinsupp θ₀ ≠ 0) :
    ∀ᵐ ω ∂(ReadingLaws.ofFinite L h0 h1).seqLaw θ₀,
      (ReadingLaws.ofFinite L h0 h1).Merge p q ω :=
  (merge_iff_propOn_finite hp hq).2 (fun θ₁ θ hθ θ' hθ' => by
    rw [hL (hθ.trans hθ'.symm)]) θ₀ ⟨θ₀, h, rfl⟩ ⟨θ₀, h', rfl⟩

end SafeAgents.Mind
