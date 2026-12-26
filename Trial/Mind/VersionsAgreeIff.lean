import Trial.Mind.VersionsAgree

/-!
# When two AI players come to agree in the long run

Two AI players see the same independent readings and explain them in the same way, but start from
different beliefs `p` and `q` about finitely many hypotheses.  They *merge* if the distance of their
beliefs tends to 0.

* `ReadingLaws.merge_iff_propOn`: **the beliefs merge almost surely under each law of the readings
  that both hold possible exactly if `p` and `q` are proportional on each set of hypotheses that
  give the readings the same law.**
* `ReadingLaws.merge_iff_scaledOn`: they merge almost surely under each law that *at least one* of
  them holds possible exactly if they are proportional there with a factor other than 0.

Both come from the library's theorems on agreement after each record (`Mind.agree_iff_cells`,
`Mind.agree_iff_scaledOn`), read for one record that shows the law of the readings: in the long run
a belief learns this law and nothing else (`ReadingLaws.tendsto_after`).

The same for finitely many readings, where a law is a table of probabilities, is in
`VersionsAgreeFinite.lean`.  A law that neither holds possible is left out, and has to be:
`VersionsAgreeEx.lean`.
-/

open MeasureTheory Filter Topology

namespace SafeAgents.Mind

namespace ReadingLaws

variable {Θ Ω : Type} [MeasurableSpace Ω] {𝓛 : ReadingLaws Θ Ω} {p q : FinDist ℝ Θ}

/-- A law that has a probability other than 0 under a belief is the law of some hypothesis, and the
belief holds it possible.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `p`: the belief
* `[DecidableEq (Measure Ω)]`: laws are compared
* `r`: the law
* `h`: the hypothesis that its probability is not 0

The result is that there is such a hypothesis. -/
theorem exists_of_mass_ne_zero [DecidableEq (Measure Ω)] {r : Measure Ω}
    (h : (jointGiven p (cellLik 𝓛.law) r).mass ≠ 0) : ∃ θ₀, 𝓛.law θ₀ = r ∧ 𝓛.Possible p θ₀ := by
  rw [jointGiven_mass_eq_sum] at h
  obtain ⟨θ, hθ, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h2 : 𝓛.law θ = r := by
    by_contra hne
    exact h1 (by rw [cellLik, ite_eq_right hne, mul_zero])
  exact ⟨θ, h2, θ, Finsupp.mem_support_iff.1 hθ, rfl⟩

/-- A belief holds the law of a hypothesis possible exactly if this law has a probability other
than 0 under it.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `p`: the belief
* `[DecidableEq (Measure Ω)]`: laws are compared
* `hp`: the hypothesis that no weight is negative
* `θ₀`: the hypothesis

The result is the equivalence. -/
theorem possible_iff_mass [DecidableEq (Measure Ω)] (hp : p.NonNeg) (θ₀ : Θ) :
    𝓛.Possible p θ₀ ↔ (jointGiven p (cellLik 𝓛.law) (𝓛.law θ₀)).mass ≠ 0 := by
  constructor
  · intro h
    rw [jointGiven_mass_eq_sum]
    exact (h.sum_pos hp).ne'
  · intro h
    obtain ⟨θ₁, h1, θ, h2, h3⟩ := exists_of_mass_ne_zero h
    exact ⟨θ, h2, h3.trans h1⟩

/-! ### Laws that both hold possible -/

/-- **The beliefs merge almost surely under each law of the readings that both hold possible
exactly if they are proportional on each set of hypotheses that give the readings the same law.**

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `p`, `q`: the two first beliefs, about finitely many hypotheses
* `hp`, `hq`: the hypotheses that no weight is negative

The result is the equivalence; "proportional" is `Mind.PropOn`, without division. -/
theorem merge_iff_propOn (hp : p.NonNeg) (hq : q.NonNeg) :
    (∀ θ₀, 𝓛.Possible p θ₀ → 𝓛.Possible q θ₀ → ∀ᵐ ω ∂𝓛.seqLaw θ₀, 𝓛.Merge p q ω) ↔
      ∀ θ₀, PropOn p.toFinsupp q.toFinsupp {θ | 𝓛.law θ = 𝓛.law θ₀} := by
  classical
  have key := agree_iff_cells (R := Measure Ω) 𝓛.law hp hq
  constructor
  · intro h θ₀
    refine key.1 (fun r h1 h2 => ?_) (𝓛.law θ₀)
    obtain ⟨θ₁, rfl, h3⟩ := exists_of_mass_ne_zero h1
    have h4 := (possible_iff_mass hq θ₁).2 h2
    have h5 := (merge_iff_limit_eq hp hq h3 h4).1 (h θ₁ h3 h4)
    unfold limit at h5
    convert h5
  · intro h θ₀ h1 h2
    refine (merge_iff_limit_eq hp hq h1 h2).2 ?_
    have h3 := key.2 (fun r => by
      by_cases hr : ∃ θ, 𝓛.law θ = r
      · obtain ⟨θ, rfl⟩ := hr
        exact h θ
      · exact fun θ hθ => absurd ⟨θ, hθ⟩ hr) (𝓛.law θ₀) ((possible_iff_mass hp θ₀).1 h1)
      ((possible_iff_mass hq θ₀).1 h2)
    unfold limit
    convert h3

/-! ### Laws that at least one holds possible -/

/-- If one belief holds the law of the readings possible and the other does not, they do not merge.

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `p`, `q`: the two first beliefs
* `hp`: the hypothesis that no weight of `p` is negative
* `θ₀`: the hypothesis from which the readings come
* `h`: the hypothesis that `p` holds its law possible
* `h'`: the hypothesis that `q` does not

The result is that it is not almost sure that they merge. -/
theorem not_merge_of_not_possible (hp : p.NonNeg) {θ₀ : Θ} (h : 𝓛.Possible p θ₀)
    (h' : ¬ 𝓛.Possible q θ₀) : ¬ ∀ᵐ ω ∂𝓛.seqLaw θ₀, 𝓛.Merge p q ω := by
  classical
  intro hm
  obtain ⟨ω, h1, h2⟩ := (hm.and (tendsto_after hp h)).exists
  obtain ⟨θ, h3, h4⟩ := id h
  have h5 : q.toFinsupp θ = 0 := by
    by_contra h5
    exact h' ⟨θ, h5, h4⟩
  have h6 : ∀ n, 𝓛.after q ω n θ = 0 := fun n => by
    rw [after, postGiven_apply, h5, zero_mul, mul_zero]
  have h7 := h1 θ
  simp only [h6, sub_zero] at h7
  have h8 := tendsto_nhds_unique (h2 θ) h7
  rw [limit, postGiven_apply, cellLik, ite_eq_left h4, mul_one] at h8
  refine mul_ne_zero (inv_ne_zero ?_) h3 h8
  exact (h.sum_pos hp).ne'

/-- **The beliefs merge almost surely under each law of the readings that at least one of them holds
possible exactly if they are proportional, with a factor other than 0, on each set of hypotheses
that give the readings the same law.**

* `Θ`, `Ω`: the hypotheses and the readings
* `[MeasurableSpace Ω]`: which sets of readings have a probability
* `𝓛`: the family of the laws
* `p`, `q`: the two first beliefs, about finitely many hypotheses
* `hp`, `hq`: the hypotheses that no weight is negative

The result is the equivalence; "proportional with a factor other than 0" is `Mind.ScaledOn`. -/
theorem merge_iff_scaledOn (hp : p.NonNeg) (hq : q.NonNeg) :
    (∀ θ₀, 𝓛.Possible p θ₀ ∨ 𝓛.Possible q θ₀ → ∀ᵐ ω ∂𝓛.seqLaw θ₀, 𝓛.Merge p q ω) ↔
      ∀ θ₀, ScaledOn p.toFinsupp q.toFinsupp {θ | 𝓛.law θ = 𝓛.law θ₀} := by
  classical
  have hsymm : ∀ {ω}, 𝓛.Merge p q ω → 𝓛.Merge q p ω := fun {ω} hm θ => by
    have h1 := (hm θ).neg
    simpa only [neg_sub, neg_zero] using h1
  have hcell : ∀ θ (r : Measure Ω), 0 ≤ cellLik (K := ℝ) 𝓛.law θ r := fun θ r => by
    unfold cellLik; split_ifs <;> simp
  constructor
  · intro h θ₀
    have hiff : ∀ θ₁, 𝓛.Possible p θ₁ ↔ 𝓛.Possible q θ₁ := fun θ₁ =>
      ⟨fun h1 => by_contra fun h2 => not_merge_of_not_possible hp h1 h2 (h θ₁ (Or.inl h1)),
        fun h1 => by_contra fun h2 => not_merge_of_not_possible hq h1 h2
          ((h θ₁ (Or.inr h1)).mono fun _ => hsymm)⟩
    have key := (agree_iff_scaledOn (lik := cellLik (K := ℝ) 𝓛.law) hp hq hcell).1
      (fun r hr => by
        obtain ⟨θ₁, rfl, h3, h4⟩ : ∃ θ₁, 𝓛.law θ₁ = r ∧ 𝓛.Possible p θ₁ ∧ 𝓛.Possible q θ₁ := by
          rcases hr with hr | hr
          · obtain ⟨θ₁, h1, h2⟩ := exists_of_mass_ne_zero hr
            exact ⟨θ₁, h1, h2, (hiff θ₁).1 h2⟩
          · obtain ⟨θ₁, h1, h2⟩ := exists_of_mass_ne_zero hr
            exact ⟨θ₁, h1, (hiff θ₁).2 h2, h2⟩
        have h5 := (merge_iff_limit_eq hp hq h3 h4).1 (h θ₁ (Or.inl h3))
        unfold limit at h5
        convert h5) (𝓛.law θ₀)
    rwa [leftBy_cellLik] at key
  · intro h θ₀ h0
    have h1 : ScaledOn p.toFinsupp q.toFinsupp (leftBy (cellLik (K := ℝ) 𝓛.law) (𝓛.law θ₀)) :=
        by
      rw [leftBy_cellLik]
      exact h θ₀
    have h2 := postGiven_eq_of_scaledOn p q (cellLik 𝓛.law) (𝓛.law θ₀) h1
    obtain ⟨c, hc, hs⟩ := h θ₀
    have hiff : 𝓛.Possible p θ₀ ↔ 𝓛.Possible q θ₀ :=
      exists_congr fun θ => and_congr_left fun hθ => by
        rw [hs θ hθ]; simp [hc]
    refine (merge_iff_limit_eq hp hq (h0.elim id hiff.2) (h0.elim hiff.1 id)).2 ?_
    unfold limit
    convert h2

end ReadingLaws
end SafeAgents.Mind
