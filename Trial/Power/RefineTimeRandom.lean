import Trial.Power.RefineTime
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.ConditionalProbability

/-!
# Events on the way that nobody has recorded, and of which only a rate is known

`RefineTime.lean` says what recorded events do to the count. Here the events come at random, and the
coarse model does not know them. As the yardstick of volume carries what is assumed about places
that the model does not tell apart (`RefineRandom.lean`), one number carries what is assumed about
events that it does not record: the rate `λ` at which they come.

* **Events at a rate** (`ComesAtRate`): the mean number of events in each part of a stay is `λ`
  times its length. This holds for the Poisson process and for a fixed number of independent times
  that are spread evenly (`comesAtRate_of_indep`). Then the discounted number of events has the mean
  `λ stayLen(ℓ)` (`ComesAtRate.integral`).
* **The mean count** (`integral_count_ticks`): over all such refinements, the mean of the count is
  the count of the coarse hierarchy with `1 + λ stayLen(ℓ)` for each stay in the place of 1; `ℓ` is
  the time for which one stays there at least. With `λ = 0` this is the count of the note.
* **Rates add up** (`integral_family_ticks`): who records events that come at the rate `λ'`, and
  assumes the rate `λ` for those that are still missing, gets on average the count for the rate
  `λ + λ'`. So the family of these counts is consistent: a finer model needs a smaller rate, and the
  mean stays the same.
* **The limit** (`tendsto_count_ticks`): if more and more events are recorded, then for almost every
  draw the count, divided by their rate, tends to the count of time, with `stayLen(ℓ)` for each
  stay. If two situations differ in it, then all fine enough records order them in the same way
  (`eventually_count_ticks_lt`), and this can be against the order of the coarse count, whatever its
  yardstick is (`RefineTimeExample.lean`).

The times of the events are sorted first (`sortedTimes`), because the refined hierarchy takes them
one after the other.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SafeAgents

/-! ### Events in the order of their times -/

/-- **The times in increasing order**, after the time 0 of the arrival.

* `n`: the number of events
* `τ`: their times, in any order; only the first `n` are read
* the last argument: the number of the event, 0 for the arrival

The result is a real number. -/
noncomputable def sortedTimes (n : ℕ) (τ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (((Multiset.range n).map τ).sort).getD k 0

/-- A sum over the entries of a list.

* `L`: the list
* `f`: the function

The result is an equality. -/
theorem sum_getD (L : List ℝ) (f : ℝ → ℝ) :
    ∑ k ∈ Finset.range L.length, f (L.getD k 0) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
    simp

/-- **A sum over the events does not depend on their order.**

* `n`, `τ`: the number and the times of the events
* `f`: the function of the time

The result is an equality. -/
theorem sum_sortedTimes (n : ℕ) (τ : ℕ → ℝ) (f : ℝ → ℝ) :
    ∑ k ∈ Finset.range n, f (sortedTimes n τ (k + 1)) = ∑ k ∈ Finset.range n, f (τ k) := by
  have h1 : ∀ (m : ℕ) (L : List ℝ), m = L.length →
      ∑ k ∈ Finset.range m, f (L.getD k 0) = (L.map f).sum := by
    rintro _ L rfl
    exact sum_getD L f
  refine (h1 n ((Multiset.range n).map τ).sort ?_).trans ?_
  · rw [Multiset.length_sort, Multiset.card_map, Multiset.card_range]
  · rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
    rfl

/-- An entry of the sorted list is one of the times.

* `n`, `τ`: the number and the times of the events (implicit)
* `k`, `hk`: the number of an event (the first one implicit)

The result is `∃ j < n, sortedTimes n τ (k + 1) = τ j`. -/
theorem sortedTimes_mem {n : ℕ} {τ : ℕ → ℝ} {k : ℕ} (hk : k < n) :
    ∃ j < n, sortedTimes n τ (k + 1) = τ j := by
  have hlen : (((Multiset.range n).map τ).sort).length = n := by
    rw [Multiset.length_sort, Multiset.card_map, Multiset.card_range]
  have h1 : sortedTimes n τ (k + 1) ∈ ((Multiset.range n).map τ).sort := by
    show List.getD _ k 0 ∈ _
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hk)]
    exact List.getElem_mem _
  obtain ⟨j, hj, e⟩ := Multiset.mem_map.1 ((Multiset.mem_sort _).1 h1)
  exact ⟨j, Multiset.mem_range.1 hj, e.symm⟩

/-- The sorted times are in order from the first event on.

* `n`, `τ`: the number and the times of the events (implicit)
* `k`, `hk`: the number of an event that is not the last one (the first one implicit)

The result is an inequality. -/
theorem sortedTimes_succ_le {n : ℕ} {τ : ℕ → ℝ} {k : ℕ} (hk : k + 1 < n) :
    sortedTimes n τ (k + 1) ≤ sortedTimes n τ (k + 2) := by
  have hlen : (((Multiset.range n).map τ).sort).length = n := by
    rw [Multiset.length_sort, Multiset.card_map, Multiset.card_range]
  show List.getD _ k 0 ≤ List.getD _ (k + 1) 0
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega),
    List.getD_eq_getElem _ _ (by rw [hlen]; omega)]
  exact List.pairwise_iff_getElem.1 (Multiset.pairwise_sort _ _) k (k + 1) _ _
    (Nat.lt_succ_self k)

/-- **The sorted times are in order**, if none is negative.

* `n`, `τ`: the number and the times of the events (implicit)
* `h0`: no time is negative
* `k`, `hk`: the number of an event (the first one implicit)

The result is an inequality. -/
theorem sortedTimes_le_succ {n : ℕ} {τ : ℕ → ℝ} (h0 : ∀ k < n, 0 ≤ τ k) {k : ℕ} (hk : k < n) :
    sortedTimes n τ k ≤ sortedTimes n τ (k + 1) := by
  cases k with
  | zero =>
    obtain ⟨j, hj, e⟩ := sortedTimes_mem (τ := τ) hk
    rw [e]
    exact h0 j hj
  | succ k => exact sortedTimes_succ_le hk

/-- The sorted times lie in the stay if the times do.

* `n`, `τ`: the number and the times of the events (implicit)
* `ℓ`, `hℓ`: the length of the stay, not negative (the first one implicit)
* `h`: every time is at most `ℓ`
* `k`, `hk`: the number of an event, or 0 for the arrival

The result is an inequality. -/
theorem sortedTimes_le {n : ℕ} {τ : ℕ → ℝ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (h : ∀ k < n, τ k ≤ ℓ) (k : ℕ)
    (hk : k ≤ n) : sortedTimes n τ k ≤ ℓ := by
  cases k with
  | zero => exact hℓ
  | succ k =>
    obtain ⟨j, hj, e⟩ := sortedTimes_mem (τ := τ) hk
    rw [e]
    exact h j hj

/-! ### Events that come at a rate -/

/-- **Events come at the rate `lam` during a stay of the length `ℓ`**: the mean number of events
whose time lies in a set of times is `lam` times the length of the part of the set that belongs to
the stay. Nothing is assumed about how the events depend on each other.

* `Ω`, `[MeasurableSpace Ω]`: the space of the draws (implicit)
* `μ`: its law
* `n`: the number of events
* `τ`: their times, in any order; only the first `n` are read
* `lam`: the rate
* `ℓ`: the length of the stay

The result is a proposition with three parts. -/
structure ComesAtRate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (n : Ω → ℕ) (τ : ℕ → Ω → ℝ)
    (lam ℓ : ℝ) : Prop where
  /-- the number is measurable -/
  number : Measurable n
  /-- the times are measurable -/
  time : ∀ k, Measurable (τ k)
  /-- the mean number of events in a set of times -/
  rate : ∀ B, MeasurableSet B →
    ∑' k, μ {ω | k < n ω ∧ τ k ω ∈ B} = ENNReal.ofReal lam * volume (B ∩ Set.Icc 0 ℓ)

/-- **The mean of a sum over the events** is the rate times the integral over the stay.

* `Ω`, `[MeasurableSpace Ω]`, `μ`: the chances and their law (implicit)
* `n`, `τ`, `lam`, `ℓ`: as in `ComesAtRate` (implicit)
* `h`: the events come at the rate `lam`
* `hlam`: the rate is not negative
* `F`, `hF`, `h0`, `hi`: what an event counts, by its time: measurable, not negative, and with an
  integral over the stay (the first one implicit)

The result has two parts: the sum is integrable, and an equality. -/
theorem ComesAtRate.integral_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : Ω → ℕ}
    {τ : ℕ → Ω → ℝ} {lam ℓ : ℝ} (h : ComesAtRate μ n τ lam ℓ) (hlam : 0 ≤ lam)
    {F : ℝ → ℝ} (hF : Measurable F) (h0 : ∀ x, 0 ≤ F x) (hi : IntegrableOn F (Set.Icc 0 ℓ)) :
    Integrable (fun ω => ∑ k ∈ Finset.range (n ω), F (τ k ω)) μ ∧
      ∫ ω, ∑ k ∈ Finset.range (n ω), F (τ k ω) ∂μ = lam * ∫ x in Set.Icc 0 ℓ, F x := by
  have hA : ∀ k, MeasurableSet {ω | k < n ω} := fun k => h.number (measurableSet_Ioi (a := k))
  set G : ℝ → ENNReal := fun x => ENNReal.ofReal (F x) with hG
  have hGm : Measurable G := hF.ennreal_ofReal
  have hν : Measure.sum (fun k => (μ.restrict {ω | k < n ω}).map (τ k)) =
      ENNReal.ofReal lam • volume.restrict (Set.Icc 0 ℓ) := by
    ext B hB
    rw [Measure.sum_apply _ hB, smul_apply, Measure.restrict_apply hB, smul_eq_mul,
      ← h.rate B hB]
    refine tsum_congr fun k => ?_
    rw [Measure.map_apply (h.time k) hB, Measure.restrict_apply (h.time k hB)]
    congr 1
    ext ω
    exact and_comm
  have hm : ∀ k, Measurable fun ω => {ω | k < n ω}.indicator (fun ω => G (τ k ω)) ω := fun k =>
    (hGm.comp (h.time k)).indicator (hA k)
  have hnn : ∀ ω, 0 ≤ ∑ k ∈ Finset.range (n ω), F (τ k ω) := fun ω =>
    Finset.sum_nonneg fun _ _ => h0 _
  have e1 : ∀ ω, ENNReal.ofReal (∑ k ∈ Finset.range (n ω), F (τ k ω)) =
      ∑' k, {ω | k < n ω}.indicator (fun ω => G (τ k ω)) ω := fun ω => by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => h0 _, tsum_eq_sum (s := Finset.range (n ω))]
    · exact Finset.sum_congr rfl fun k hk =>
        (Set.indicator_of_mem (s := {ω | k < n ω}) (Finset.mem_range.1 hk)
          (fun ω => G (τ k ω))).symm
    · intro k hk
      exact Set.indicator_of_notMem (fun h' : k < n ω => hk (Finset.mem_range.2 h')) _
  have hS : Measurable fun ω => ∑ k ∈ Finset.range (n ω), F (τ k ω) := by
    have e : (fun ω => ∑ k ∈ Finset.range (n ω), F (τ k ω)) = fun ω =>
        (∑' k, {ω | k < n ω}.indicator (fun ω => G (τ k ω)) ω).toReal := funext fun ω => by
      rw [← e1 ω, ENNReal.toReal_ofReal (hnn ω)]
    rw [e]
    exact (Measurable.tsum hm).ennreal_toReal
  have h1 : ∫⁻ ω, ENNReal.ofReal (∑ k ∈ Finset.range (n ω), F (τ k ω)) ∂μ =
      ENNReal.ofReal (lam * ∫ x in Set.Icc 0 ℓ, F x) := by
    simp_rw [e1]
    rw [lintegral_tsum fun k => (hm k).aemeasurable]
    have e2 : ∀ k, ∫⁻ ω, {ω | k < n ω}.indicator (fun ω => G (τ k ω)) ω ∂μ =
        ∫⁻ x, G x ∂((μ.restrict {ω | k < n ω}).map (τ k)) := fun k => by
      rw [lintegral_indicator (hA k), lintegral_map hGm (h.time k)]
    simp_rw [e2]
    rw [← lintegral_sum_measure, hν, lintegral_smul_measure, smul_eq_mul,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0),
      ← ENNReal.ofReal_mul hlam]
  refine ⟨⟨hS.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), h1]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hS.aestronglyMeasurable, h1,
      ENNReal.toReal_ofReal (mul_nonneg hlam (integral_nonneg h0))]

/-- **The mean discounted number of events** is the rate times the discounted length of the stay.

* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its law (implicit)
* `n`, `τ`, `lam`, `ℓ`: the events, their rate and the length of the stay (implicit)
* `h`: they come at this rate
* `hlam`, `hℓ`: the rate and the length are not negative
* `ρ`: the rate at which later things count less

The result has two parts: the discounted number has a mean, and its value. -/
theorem ComesAtRate.integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : Ω → ℕ}
    {τ : ℕ → Ω → ℝ} {lam ℓ : ℝ} (h : ComesAtRate μ n τ lam ℓ) (hlam : 0 ≤ lam) (hℓ : 0 ≤ ℓ)
    (ρ : ℝ) :
    Integrable (fun ω => ∑ k ∈ Finset.range (n ω), expFactor ρ (τ k ω)) μ ∧
      ∫ ω, ∑ k ∈ Finset.range (n ω), expFactor ρ (τ k ω) ∂μ = lam * stayLen ρ ℓ := by
  have key := h.integral_sum hlam (continuous_expFactor ρ).measurable
    (fun _ => (expFactor_pos _ _).le) (continuous_expFactor ρ).integrableOn_Icc
  rwa [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hℓ] at key

/-- **Independent times that are spread evenly over the stay come at a rate**, if their number does
not depend on them. With a number that has a Poisson law this is the Poisson process; the number may
also be fixed.

* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `n`, `τ`, `lam`, `ℓ`: the events, the rate and the length of the stay (implicit)
* `hℓ`: the length is positive
* `hn`, `hτ`: the number and the times are measurable
* `hlaw`: each time is spread evenly over the stay
* `hind`: the number is independent of each time
* `hmean`: its mean is `lam * ℓ`

The result is `ComesAtRate μ n τ lam ℓ`. -/
theorem comesAtRate_of_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : Ω → ℕ} {τ : ℕ → Ω → ℝ} {lam ℓ : ℝ} (hℓ : 0 < ℓ)
    (hn : Measurable n) (hτ : ∀ k, Measurable (τ k))
    (hlaw : ∀ k, μ.map (τ k) = ProbabilityTheory.cond volume (Set.Icc 0 ℓ))
    (hind : ∀ k, IndepFun n (τ k) μ)
    (hmean : ∫⁻ ω, (n ω : ENNReal) ∂μ = ENNReal.ofReal (lam * ℓ)) : ComesAtRate μ n τ lam ℓ := by
  have hA : ∀ k, MeasurableSet {ω | k < n ω} := fun k => hn (measurableSet_Ioi (a := k))
  refine ⟨hn, hτ, fun B hB => ?_⟩
  have h1 : ∀ k, μ {ω | k < n ω ∧ τ k ω ∈ B} =
      μ {ω | k < n ω} * ProbabilityTheory.cond volume (Set.Icc 0 ℓ) B := fun k => by
    rw [← hlaw k, Measure.map_apply (hτ k) hB]
    exact (hind k).measure_inter_preimage_eq_mul (Set.Ioi k) B measurableSet_Ioi hB
  have h2 : ∑' k, μ {ω | k < n ω} = ENNReal.ofReal (lam * ℓ) := by
    rw [← hmean]
    have e : ∀ ω, (n ω : ENNReal) = ∑' k, {ω | k < n ω}.indicator (fun _ => (1 : ENNReal)) ω :=
      fun ω => by
        rw [tsum_eq_sum (s := Finset.range (n ω))]
        · rw [Finset.sum_congr rfl fun k hk => Set.indicator_of_mem
            (show ω ∈ {ω | k < n ω} from Finset.mem_range.1 hk) _]
          simp
        · intro k hk
          exact Set.indicator_of_notMem (fun h' : k < n ω => hk (Finset.mem_range.2 h')) _
    simp_rw [e]
    rw [lintegral_tsum fun k => (measurable_const.indicator (hA k)).aemeasurable]
    refine tsum_congr fun k => ?_
    rw [lintegral_indicator (hA k), setLIntegral_const, one_mul]
  simp_rw [h1]
  rw [ENNReal.tsum_mul_right, h2, ProbabilityTheory.cond_apply measurableSet_Icc, Real.volume_Icc,
    sub_zero, Set.inter_comm, mul_comm lam ℓ, ENNReal.ofReal_mul hℓ.le, ← mul_assoc,
    mul_comm (ENNReal.ofReal ℓ), mul_assoc (ENNReal.ofReal lam),
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 hℓ).ne' ENNReal.ofReal_ne_top, mul_one]

namespace Hierarchy

variable {H A Ar ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St} {p₀ : ℝ}

/-! ### The mean count -/

/-- **Rates add up.** Events that come at the rate `lam'` are recorded, and in the refined hierarchy
a stay of the length `d` has the value `α + lam stayLen(d)`: `α` for the event at its beginning and
`lam` for each hour, that is, for what is still not recorded. Then the mean of the count is the
count of the coarse hierarchy with the value `α + (lam + α lam') stayLen(ℓ)` for each stay.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `p₀`: the coarse hierarchy and the yardstick (implicit)
* `hl`, `hs`: the coarse hierarchy is lawful and sound
* `hp`: the yardstick is positive
* `ζ`, `ωH`: the exponent and the rate of the persons
* `α`, `lam`: the value of a recorded event and that of time
* `lam'`, `hlam'`: the rate of the recorded events, not negative (the first one implicit)
* `ℓ`, `hℓ`: the length of the stay in each state, not negative (the first one implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `N`: a bound on the numbers of events, for each draw (implicit)
* `n`, `τ`: the numbers and the times of the events (implicit)
* `hN`: `N` is a bound
* `hr`: the events come at the rate `lam'` in each stay
* `Vbar`, `h`: the values at the edge, which do not read the labels, and the human
* `s`: a situation of the coarse hierarchy

The result has two parts: the count has a mean, and its value. -/
theorem integral_family_ticks (hl : Hy.Lawful) (hs : Hy.Sound) (hp : 0 < p₀) (ζ ωH α lam : ℝ)
    {lam' : ℝ} (hlam' : 0 ≤ lam') {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Ω → ℕ}
    {n : (i : ι) → St i → Ω → ℕ} {τ : (i : ι) → St i → ℕ → Ω → ℝ}
    (hN : ∀ i x ω, n i x ω ≤ N ω) (hr : ∀ i x, ComesAtRate μ (n i x) (τ i x) lam' (ℓ i x))
    (Vbar : H → Sit ι St → ℝ) (h : H) (s : Sit ι St) :
    Integrable (fun ω => (Hy.ticks (N ω) p₀ (fun i x => n i x ω)
        fun i x => sortedTimes (n i x ω) fun k => τ i x k ω).stayCount (termReal ζ) p₀
          (expFactor ωH)
          (fun i z => α + lam * stayLen (ζ * ωH) (partLen (n i z.1 ω)
            (sortedTimes (n i z.1 ω) fun k => τ i z.1 k ω) (ℓ i z.1) z.2.1))
          (fun h s => Vbar h (forget s)) h (label (N ω + 1) s)) μ ∧
      ∫ ω, (Hy.ticks (N ω) p₀ (fun i x => n i x ω)
        fun i x => sortedTimes (n i x ω) fun k => τ i x k ω).stayCount (termReal ζ) p₀
          (expFactor ωH)
          (fun i z => α + lam * stayLen (ζ * ωH) (partLen (n i z.1 ω)
            (sortedTimes (n i z.1 ω) fun k => τ i z.1 k ω) (ℓ i z.1) z.2.1))
          (fun h s => Vbar h (forget s)) h (label (N ω + 1) s) ∂μ =
        Hy.stayCount (termReal ζ) p₀ (expFactor ωH)
          (fun i x => α + (lam + α * lam') * stayLen (ζ * ωH) (ℓ i x)) Vbar h s := by
  have e : ∀ ω, (Hy.ticks (N ω) p₀ (fun i x => n i x ω)
        fun i x => sortedTimes (n i x ω) fun k => τ i x k ω).stayCount (termReal ζ) p₀
          (expFactor ωH)
          (fun i z => α + lam * stayLen (ζ * ωH) (partLen (n i z.1 ω)
            (sortedTimes (n i z.1 ω) fun k => τ i z.1 k ω) (ℓ i z.1) z.2.1))
          (fun h s => Vbar h (forget s)) h (label (N ω + 1) s) =
      Hy.stayCount (termReal ζ) p₀ (expFactor ωH)
        (fun i x => α * (1 + ∑ k ∈ Finset.range (n i x ω), expFactor (ζ * ωH) (τ i x k ω)) +
          lam * stayLen (ζ * ωH) (ℓ i x)) Vbar h s := fun ω => by
    refine (stayCount_ticks_family hl hs (fun i x => hN i x ω) hp (fun _ _ => rfl) ζ ωH α lam ℓ
      Vbar h s).trans ?_
    congr 1
    funext i x
    rw [sum_sortedTimes (n i x ω) (fun k => τ i x k ω) (expFactor (ζ * ωH))]
  simp_rw [e]
  have hi : ∀ i x, Integrable (fun ω => α * (1 + ∑ k ∈ Finset.range (n i x ω),
      expFactor (ζ * ωH) (τ i x k ω)) + lam * stayLen (ζ * ωH) (ℓ i x)) μ := fun i x =>
    (((integrable_const _).add ((hr i x).integral hlam' (hℓ i x) (ζ * ωH)).1).const_mul α).add
      (integrable_const _)
  obtain ⟨h1, h2⟩ := integral_stayCount hl (termReal ζ) p₀ (expFactor ωH) Vbar h
    hi s
  refine ⟨h1, h2.trans ?_⟩
  congr 1
  funext i x
  obtain ⟨h3, h4⟩ := (hr i x).integral hlam' (hℓ i x) (ζ * ωH)
  have h5 : Integrable (fun ω => 1 + ∑ k ∈ Finset.range (n i x ω),
      expFactor (ζ * ωH) (τ i x k ω)) μ := (integrable_const _).add h3
  rw [integral_add (h5.const_mul α) (integrable_const _), integral_const_mul,
    integral_add (integrable_const _) h3, h4]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **The mean of the count over the events that nobody has recorded.** If they come at the rate
`lam`, it is the count of the coarse hierarchy with `1 + lam stayLen(ℓ)` for each stay, in the place
of 1.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `p₀`: the coarse hierarchy and the yardstick (implicit)
* `hl`, `hs`: the coarse hierarchy is lawful and sound
* `hp`: the yardstick is positive
* `ζ`, `ωH`: the exponent and the rate of the persons
* `lam`, `hlam`: the rate of the events, not negative (the first one implicit)
* `ℓ`, `hℓ`: the length of the stay in each state, not negative (the first one implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `N`: a bound on the numbers of events, for each draw (implicit)
* `n`, `τ`: the numbers and the times of the events (implicit)
* `hN`: `N` is a bound
* `hr`: the events come at the rate `lam` in each stay
* `Vbar`, `h`: the values at the edge, which do not read the labels, and the human
* `s`: a situation of the coarse hierarchy

The result has two parts: the count has a mean, and its value. -/
theorem integral_count_ticks (hl : Hy.Lawful) (hs : Hy.Sound) (hp : 0 < p₀) (ζ ωH : ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x) {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : Ω → ℕ}
    {n : (i : ι) → St i → Ω → ℕ} {τ : (i : ι) → St i → ℕ → Ω → ℝ}
    (hN : ∀ i x ω, n i x ω ≤ N ω) (hr : ∀ i x, ComesAtRate μ (n i x) (τ i x) lam (ℓ i x))
    (Vbar : H → Sit ι St → ℝ) (h : H) (s : Sit ι St) :
    Integrable (fun ω => (Hy.ticks (N ω) p₀ (fun i x => n i x ω)
        fun i x => sortedTimes (n i x ω) fun k => τ i x k ω).count (termReal ζ) p₀
          (expFactor ωH) (fun h s => Vbar h (forget s)) h (label (N ω + 1) s)) μ ∧
      ∫ ω, (Hy.ticks (N ω) p₀ (fun i x => n i x ω)
        fun i x => sortedTimes (n i x ω) fun k => τ i x k ω).count (termReal ζ) p₀
          (expFactor ωH) (fun h s => Vbar h (forget s)) h (label (N ω + 1) s) ∂μ =
        Hy.stayCount (termReal ζ) p₀ (expFactor ωH)
          (fun i x => 1 + lam * stayLen (ζ * ωH) (ℓ i x)) Vbar h s := by
  have key := integral_family_ticks hl hs hp ζ ωH 1 0 hlam hℓ hN hr Vbar h s
  simp only [zero_mul, add_zero, zero_add, one_mul, stayCount_one] at key
  exact key

end Hierarchy

/-! ### More and more events -/

/-- The discounted length of a stay as the mean over a moment that is spread evenly over it.

* `ρ`: the rate
* `ℓ`: the length

The result is an equality. -/
theorem stayLen_eq_mean (ρ ℓ : ℝ) :
    ℓ * ∫ x in Set.Icc (0 : ℝ) 1, expFactor ρ (ℓ * x) = stayLen ρ ℓ := by
  have h1 : ∫ x in Set.Icc (0 : ℝ) 1, expFactor ρ (ℓ * x) =
      ∫ x in (0 : ℝ)..1, expFactor ρ (ℓ * x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  have h2 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := fun t => expFactor ρ t) ℓ
  rw [h1, h2, mul_zero, mul_one]
  rfl

/-- **The discounted number of events, divided by their rate, tends to the discounted length of the
stay**, for almost every draw of their times.

* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its law (implicit)
* `U`: independent moments, spread evenly over the unit interval (implicit)
* `hU`: that is what they are
* `ρ`: the rate at which later things count less
* `ℓ`, `hℓ`: the length of the stay, not negative; the `k`-th event takes place at the time `ℓ Uₖ`
  (the first one implicit)
* `I`, `l`: the indices and the filter along which the limit is taken (implicit)
* `m`, `lam`: the number of events and their rate (implicit)
* `hlam`: the rate tends to infinity
* `hm`: the number of events per rate tends to the length

The result is the convergence, almost surely. -/
theorem tendsto_events {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {U : ℕ → Ω → ℝ}
    (hU : IsSplit μ (volume.restrict (Set.Icc 0 1)) U) (ρ : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) {I : Type*}
    {l : Filter I} {m : I → ℕ} {lam : I → ℝ} (hlam : Tendsto lam l atTop)
    (hm : Tendsto (fun j => (m j : ℝ) / lam j) l (𝓝 ℓ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => (lam j)⁻¹ *
      (1 + ∑ k ∈ Finset.range (m j), expFactor ρ (ℓ * U k ω))) l (𝓝 (stayLen ρ ℓ)) := by
  have hinv : Tendsto (fun j => (lam j)⁻¹) l (𝓝 0) := tendsto_inv_atTop_zero.comp hlam
  rcases hℓ.eq_or_lt with rfl | hpos
  · refine Eventually.of_forall fun ω => ?_
    have h1 : Tendsto (fun j => (lam j)⁻¹ + (m j : ℝ) / lam j) l (𝓝 (stayLen ρ 0)) := by
      rw [stayLen_zero, ← add_zero (0 : ℝ)]
      exact hinv.add hm
    refine h1.congr fun j => ?_
    simp only [zero_mul, expFactor_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]
    rw [mul_add, mul_one, div_eq_mul_inv, mul_comm (lam j)⁻¹ (m j : ℝ)]
  · set f : ℝ → ℝ := fun x => expFactor ρ (ℓ * x) with hf
    have hfc : Continuous f :=
      (continuous_expFactor ρ).comp (continuous_const.mul continuous_id)
    have hi : Integrable (fun ω => f (U 0 ω)) μ := by
      have h1 : Integrable f (volume.restrict (Set.Icc 0 1)) := hfc.integrableOn_Icc
      rw [← hU.law 0] at h1
      exact h1.comp_aemeasurable (hU.meas 0)
    have hid : ∀ k, IdentDistrib (U k) (U 0) μ μ := fun k =>
      ⟨hU.meas k, hU.meas 0, by rw [hU.law k, hU.law 0]⟩
    have h2 := strong_law_ae_real (fun k ω => f (U k ω)) hi
      (fun k l hkl => (hU.indep hkl).comp hfc.measurable hfc.measurable)
      fun k => (hid k).comp hfc.measurable
    have e : ∫ ω, f (U 0 ω) ∂μ = ∫ x in Set.Icc (0 : ℝ) 1, f x := by
      rw [← hU.law 0, integral_map (hU.meas 0) hfc.aestronglyMeasurable]
    rw [e] at h2
    have hmR : Tendsto (fun j => (m j : ℝ)) l atTop := by
      have h3 := hm.pos_mul_atTop hpos hlam
      refine h3.congr' ?_
      filter_upwards [hlam.eventually_gt_atTop 0] with j hj
      exact div_mul_cancel₀ _ hj.ne'
    have hmN : Tendsto m l atTop := tendsto_natCast_atTop_iff.1 hmR
    filter_upwards [h2] with ω h3
    have h4 := (h3.comp hmN).mul hm
    have h5 := hinv.add h4
    rw [zero_add, mul_comm, stayLen_eq_mean] at h5
    refine h5.congr' ?_
    filter_upwards [hmN.eventually_gt_atTop 0] with j hj
    have hj' : (m j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hj.ne'
    show (lam j)⁻¹ + (∑ k ∈ Finset.range (m j), f (U k ω)) / (m j : ℝ) * ((m j : ℝ) / lam j) = _
    rw [div_mul_div_cancel₀ hj', mul_add, mul_one, div_eq_mul_inv, mul_comm (lam j)⁻¹]

namespace Hierarchy

variable {H A Ar ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St} {p₀ : ℝ}

/-- **The limit of finer and finer records is a count of time.** In each stay of the length `ℓ`,
more and more events are recorded, about `λ ℓ` of them, at independent moments that are spread
evenly over the stay. For `λ → ∞` and almost every draw, the count divided by `λ` tends to the count
of the coarse hierarchy with the value `stayLen(ℓ)` for each stay. The counts at the edge may also
grow with the records; if they do not, their limit `W` is 0.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `p₀`: the coarse hierarchy and the yardstick (implicit)
* `hl`, `hs`: the coarse hierarchy is lawful and sound
* `hp`: the yardstick is positive
* `ζ`, `ωH`: the exponent and the rate of the persons
* `ℓ`, `hℓ`: the length of the stay in each state, not negative (the first one implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its law (implicit)
* `U`, `hU`: for each stay independent moments, spread evenly over the unit interval (the first one
  implicit)
* `I`, `l`: the indices and the filter along which the limit is taken (implicit)
* `N`, `m`, `hN`: the numbers of events and a bound on them (the first two implicit)
* `lam`, `hlam`: the rate; it tends to infinity (the first one implicit)
* `hm`: the numbers of events per rate tend to the lengths
* `h`: the human
* `V`, `W`, `hV`: the counts at the edge, which do not read the labels; divided by the rate they
  tend to `W` (the first two implicit)
* `s`: a situation of the coarse hierarchy

The result is the convergence, almost surely. The draws of different stays may depend on each other
in any way. -/
theorem tendsto_count_ticks (hl : Hy.Lawful) (hs : Hy.Sound) (hp : 0 < p₀) (ζ ωH : ℝ)
    {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : (i : ι) → St i → ℕ → Ω → ℝ} (hU : ∀ i x, IsSplit μ (volume.restrict (Set.Icc 0 1)) (U i x))
    {I : Type*} {l : Filter I} {N : I → ℕ} {m : I → (i : ι) → St i → ℕ}
    (hN : ∀ j i x, m j i x ≤ N j) {lam : I → ℝ} (hlam : Tendsto lam l atTop)
    (hm : ∀ i x, Tendsto (fun j => (m j i x : ℝ) / lam j) l (𝓝 (ℓ i x)))
    (h : H) {V : I → H → Sit ι St → ℝ} {W : H → Sit ι St → ℝ}
    (hV : ∀ s, Tendsto (fun j => (lam j)⁻¹ * V j h s) l (𝓝 (W h s))) (s : Sit ι St) :
    ∀ᵐ ω ∂μ, Tendsto (fun j => (lam j)⁻¹ * (Hy.ticks (N j) p₀ (m j)
        fun i x => sortedTimes (m j i x) fun k => ℓ i x * U i x k ω).count (termReal ζ) p₀
          (expFactor ωH) (fun h s => V j h (forget s)) h (label (N j + 1) s)) l
      (𝓝 (Hy.stayCount (termReal ζ) p₀ (expFactor ωH)
        (fun i x => stayLen (ζ * ωH) (ℓ i x)) W h s)) := by
  have e : ∀ ω j, (lam j)⁻¹ * (Hy.ticks (N j) p₀ (m j)
        fun i x => sortedTimes (m j i x) fun k => ℓ i x * U i x k ω).count (termReal ζ) p₀
          (expFactor ωH) (fun h s => V j h (forget s)) h (label (N j + 1) s) =
      Hy.stayCount (termReal ζ) p₀ (expFactor ωH)
        (fun i x => (lam j)⁻¹ * (1 + ∑ k ∈ Finset.range (m j i x),
          expFactor (ζ * ωH) (ℓ i x * U i x k ω))) (fun h s => (lam j)⁻¹ * V j h s) h s :=
    fun ω j => by
      rw [count_ticks hl hs (hN j) hp (fun _ _ => rfl) ζ ωH (V j) h s, ← stayCount_smul]
      congr 1
      funext i x
      rw [sum_sortedTimes (m j i x) (fun k => ℓ i x * U i x k ω)
        (expFactor (ζ * ωH))]
  simp_rw [e]
  exact tendsto_stayCount hl _ _ _ h (V := fun j h s => (lam j)⁻¹ * V j h s)
    (fun i x => tendsto_events (hU i x) (ζ * ωH) (hℓ i x) hlam (hm i x)) hV s

/-- **If the count of time puts one situation below another one, so do all fine enough records**,
for almost every draw.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `p₀`: the coarse hierarchy and the yardstick (implicit)
* `hl`, `hs`: the coarse hierarchy is lawful and sound
* `hp`: the yardstick is positive
* `ζ`, `ωH`: the exponent and the rate of the persons
* `ℓ`, `hℓ`: the length of the stay in each state, not negative (the first one implicit)
* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its law (implicit)
* `U`, `hU`: for each stay independent moments, spread evenly over the unit interval (the first one
  implicit)
* `I`, `l`: the indices and the filter along which the limit is taken (implicit)
* `N`, `m`, `hN`: the numbers of events and a bound on them (the first two implicit)
* `lam`, `hlam`: the rate; it tends to infinity (the first one implicit)
* `hm`: the numbers of events per rate tend to the lengths
* `h`: the human
* `V`, `W`, `hV`: the counts at the edge, which do not read the labels; divided by the rate they
  tend to `W` (the first two implicit)
* `s`, `s'`, `hlt`: two situations of the coarse hierarchy, the first one lower (the first two
  implicit)

The result is an inequality that holds in the end, almost surely. -/
theorem eventually_count_ticks_lt (hl : Hy.Lawful) (hs : Hy.Sound) (hp : 0 < p₀) (ζ ωH : ℝ)
    {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : (i : ι) → St i → ℕ → Ω → ℝ} (hU : ∀ i x, IsSplit μ (volume.restrict (Set.Icc 0 1)) (U i x))
    {I : Type*} {l : Filter I} {N : I → ℕ} {m : I → (i : ι) → St i → ℕ}
    (hN : ∀ j i x, m j i x ≤ N j) {lam : I → ℝ} (hlam : Tendsto lam l atTop)
    (hm : ∀ i x, Tendsto (fun j => (m j i x : ℝ) / lam j) l (𝓝 (ℓ i x)))
    (h : H) {V : I → H → Sit ι St → ℝ} {W : H → Sit ι St → ℝ}
    (hV : ∀ s, Tendsto (fun j => (lam j)⁻¹ * V j h s) l (𝓝 (W h s))) {s s' : Sit ι St}
    (hlt : Hy.stayCount (termReal ζ) p₀ (expFactor ωH)
        (fun i x => stayLen (ζ * ωH) (ℓ i x)) W h s <
      Hy.stayCount (termReal ζ) p₀ (expFactor ωH)
        (fun i x => stayLen (ζ * ωH) (ℓ i x)) W h s') :
    ∀ᵐ ω ∂μ, ∀ᶠ j in l, (Hy.ticks (N j) p₀ (m j)
        fun i x => sortedTimes (m j i x) fun k => ℓ i x * U i x k ω).count (termReal ζ) p₀
          (expFactor ωH) (fun h s => V j h (forget s)) h (label (N j + 1) s) <
      (Hy.ticks (N j) p₀ (m j)
        fun i x => sortedTimes (m j i x) fun k => ℓ i x * U i x k ω).count (termReal ζ) p₀
          (expFactor ωH) (fun h s => V j h (forget s)) h (label (N j + 1) s') := by
  filter_upwards [tendsto_count_ticks hl hs hp ζ ωH hℓ hU hN hlam hm h hV s,
    tendsto_count_ticks hl hs hp ζ ωH hℓ hU hN hlam hm h hV s'] with ω h1 h2
  filter_upwards [h1.eventually_lt h2 hlt, hlam.eventually_gt_atTop 0] with j h3 hj
  exact lt_of_mul_lt_mul_left h3 (inv_pos.2 hj).le

end Hierarchy

end SafeAgents
