import Trial.Power.RefineTimeHeld
import Trial.Power.EventSpreadRandom
import Trial.Power.LackMean

/-!
# Long-term power if events come at random at a finite rate

`RefineTimeRandom.lean` computes the mean of a count over all models that also record events that
come at a rate `λ`: it is the count of the coarse model with `1 + λ stayLen(ℓ)` for each stay. For
long-term power (`V_L`, `L`) the mean count is not enough, because the lack of power is not linear
in the counts. This file says what is true for every rate.

* **`metricL_le_ticks`**: whoever records more events never finds less long-term power: for every
  record `L` is at least the `L` of the coarse model.
* **`levelL_mean_mem`**: the formula with the mean count at every moment of a stay (`rateL` with
  `α = 1`) finds at least as much long-term power as the mean over all models that record the events
  (`rateVL_le_mean`), and this mean is at least the `L` of the coarse model (`mean_le_metricVL`).
* **`rateL_le_metricL`**: the two bounds are near each other if few events are missing: if the
  coarse count is at least the share `1 − δ` of the mean count, then they differ by at most
  `(1/ζ) log₂(1/(1 − δ)) + ω_H ℓ'/ln 2` bits, for stays up to the length `ℓ'`.

How far the formula is above the mean if many events are missing is in `RefineTimeSpread.lean`, and
for a random number of events, as in a Poisson process, in `RefineTimePoisson.lean`.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SafeAgents

/-! ### Random times in their order -/

/-- The `(k+1)`-st time is at most `c` if more than `k` events have come up to `c`.

* `n`, `τ`: the number and the times of the events (implicit)
* `k`, `hk`: the number of an event (the first one implicit)
* `c`: the time

The result is an equivalence. -/
theorem sortedTimes_succ_le_iff {n : ℕ} {τ : ℕ → ℝ} {k : ℕ} (hk : k < n) (c : ℝ) :
    sortedTimes n τ (k + 1) ≤ c ↔
      (k : ℝ) < ∑ j ∈ Finset.range n, if τ j ≤ c then (1 : ℝ) else 0 := by
  have h := lt_upTo_iff (n := n)
    (t := fun j => Nat.casesOn j (sortedTimes n τ 1) fun j => sortedTimes n τ (j + 1))
    (fun j hj => by
      cases j with
      | zero => exact le_rfl
      | succ j => exact sortedTimes_succ_le hj) c k
  rw [← upTo_sortedTimes, Nat.cast_lt]
  exact ⟨fun h' => h.2 ⟨hk, h'⟩, fun h' => (h.1 h').2⟩

section Measurable

variable {Ω : Type*} [MeasurableSpace Ω] {n : Ω → ℕ} {τ : ℕ → Ω → ℝ}

/-- The sorted times are measurable.

* `Ω`, `[MeasurableSpace Ω]`: the space of the draws (implicit)
* `n`, `τ`, `hn`, `hτ`: the number and the times of the events, measurable (the first two implicit)
* `j`: the number of the event

The result is that the time of the `j`-th event is measurable. -/
theorem measurable_sortedTimes (hn : Measurable n) (hτ : ∀ k, Measurable (τ k)) (j : ℕ) :
    Measurable fun ω => sortedTimes (n ω) (fun k => τ k ω) j := by
  have key : ∀ N, Measurable fun ω => sortedTimes N (fun k => τ k ω) j := fun N => by
    cases j with
    | zero => exact measurable_const
    | succ j =>
      by_cases hj : j < N
      · refine measurable_of_Iic fun c => ?_
        have e : (fun ω => sortedTimes N (fun k => τ k ω) (j + 1)) ⁻¹' Set.Iic c =
            {ω | (j : ℝ) < ∑ k ∈ Finset.range N, if τ k ω ≤ c then (1 : ℝ) else 0} := by
          ext ω
          exact sortedTimes_succ_le_iff hj c
        rw [e]
        exact measurableSet_lt measurable_const (Finset.measurable_sum _ fun k _ =>
          Measurable.ite (measurableSet_le (hτ k) measurable_const) measurable_const
            measurable_const)
      · have e : (fun ω => sortedTimes N (fun k => τ k ω) (j + 1)) = fun _ => 0 := by
          funext ω
          refine List.getD_eq_default _ _ ?_
          rw [Multiset.length_sort, Multiset.card_map, Multiset.card_range]
          exact not_lt.1 hj
        rw [e]
        exact measurable_const
  have h : Measurable fun p : ℕ × Ω => sortedTimes p.1 (fun k => τ k p.2) j :=
    measurable_from_prod_countable_right key
  exact h.comp (hn.prodMk measurable_id)

/-- A sum over the events is measurable.

* `Ω`, `[MeasurableSpace Ω]`: the space of the draws (implicit)
* `n`, `hn`: the number of the events, measurable (the first one implicit)
* `f`, `hf`: what each event adds, measurable (the first one implicit)

The result is that the sum is measurable. -/
theorem measurable_sum_events (hn : Measurable n) {f : ℕ → Ω → ℝ} (hf : ∀ k, Measurable (f k)) :
    Measurable fun ω => ∑ k ∈ Finset.range (n ω), f k ω := by
  have h : Measurable fun p : ℕ × Ω => ∑ k ∈ Finset.range p.1, f k p.2 :=
    measurable_from_prod_countable_right fun N =>
      Finset.measurable_sum (Finset.range N) fun k _ => hf k
  exact h.comp (hn.prodMk measurable_id)

omit [MeasurableSpace Ω] in
/-- The number of events up to a time, counted in any order.

* `Ω`: the space of the draws (implicit)
* `τ`: the times of the events (implicit)
* `N`, `ω`, `σ`: the number of events, the draw and the time

The result is an equality of natural numbers. -/
theorem upTo_eq_count (N : ℕ) (ω : Ω) (σ : ℝ) :
    upTo N (sortedTimes N fun k => τ k ω) σ =
      ∑ k ∈ Finset.range N, if τ k ω ≤ σ then 1 else 0 := by
  have h := upTo_sortedTimes N (fun k => τ k ω) σ
  rw [← Nat.cast_inj (R := ℝ), h, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- The number of events up to a time is measurable in the draw and the time.

* `Ω`, `[MeasurableSpace Ω]`: the space of the draws (implicit)
* `n`, `τ`, `hn`, `hτ`: the number and the times of the events, measurable (the first two implicit)

The result is that the number is measurable. -/
theorem measurable_upTo_prod (hn : Measurable n) (hτ : ∀ k, Measurable (τ k)) :
    Measurable fun p : Ω × ℝ => upTo (n p.1) (sortedTimes (n p.1) fun k => τ k p.1) p.2 := by
  simp only [upTo_eq_count]
  have key : ∀ N : ℕ, Measurable fun p : Ω × ℝ =>
      ∑ k ∈ Finset.range N, if τ k p.1 ≤ p.2 then 1 else 0 := fun N =>
    Finset.measurable_sum _ fun k _ => Measurable.ite
      (measurableSet_le ((hτ k).comp measurable_fst) measurable_snd) measurable_const
      measurable_const
  have h : Measurable fun p : ℕ × Ω × ℝ =>
      ∑ k ∈ Finset.range p.1, if τ k p.2.1 ≤ p.2.2 then 1 else 0 :=
    measurable_from_prod_countable_right key
  have h' : Measurable fun p : Ω × ℝ => (n p.1, p) := (hn.comp measurable_fst).prodMk measurable_id
  exact h.comp h'

/-- Almost surely all events that come at a rate during a stay lie in it.

* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its law (implicit)
* `n`, `τ`, `lam`, `ℓ`: the events, their rate and the length of the stay (implicit)
* `h`: they come at this rate

The result holds for almost every draw. -/
theorem ComesAtRate.mem {μ : Measure Ω} {lam ℓ : ℝ} (h : ComesAtRate μ n τ lam ℓ) :
    ∀ᵐ ω ∂μ, ∀ k < n ω, τ k ω ∈ Set.Icc 0 ℓ := by
  have h1 := h.rate (Set.Icc 0 ℓ)ᶜ measurableSet_Icc.compl
  rw [Set.compl_inter_self, measure_empty, mul_zero, tsum_eq_zero_iff] at h1
  refine ae_all_iff.2 fun k => ae_iff.2 ?_
  refine measure_mono_null (fun ω hω => ?_) (h1 k)
  simp only [Set.mem_ofPred_eq, not_forall] at hω
  exact ⟨hω.1, hω.2⟩

/-- **The mean discounted number of the events up to a time** is the rate times the discounted time.

* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its law (implicit)
* `n`, `τ`, `lam`, `ℓ`: the events, their rate and the length of the stay (implicit)
* `h`: they come at this rate
* `hlam`: the rate is not negative
* `ρ`: the rate at which later things count less
* `σ`, `hσ`: a time of the stay (the first one implicit)

The result has two parts: the discounted number has a mean, and its value. -/
theorem ComesAtRate.integral_upTo {μ : Measure Ω} {lam ℓ : ℝ} (h : ComesAtRate μ n τ lam ℓ)
    (hlam : 0 ≤ lam) (ρ : ℝ) {σ : ℝ} (hσ : σ ∈ Set.Icc 0 ℓ) :
    Integrable (fun ω => ∑ k ∈ Finset.range (n ω),
        if τ k ω ≤ σ then expFactor ρ (τ k ω) else 0) μ ∧
      ∫ ω, ∑ k ∈ Finset.range (n ω), (if τ k ω ≤ σ then expFactor ρ (τ k ω) else 0) ∂μ =
        lam * stayLen ρ σ := by
  have hc := continuous_expFactor ρ
  have e : ∀ x, (if x ≤ σ then expFactor ρ x else 0) = (Set.Iic σ).indicator (expFactor ρ) x :=
    fun x => by
      by_cases hx : x ≤ σ
      · rw [ite_eq_left hx, Set.indicator_of_mem (Set.mem_Iic.2 hx)]
      · rw [ite_eq_right hx, Set.indicator_of_notMem fun h' => hx (Set.mem_Iic.1 h')]
  have key := h.integral_sum hlam (F := fun x => if x ≤ σ then expFactor ρ x else 0)
    (Measurable.ite measurableSet_Iic hc.measurable measurable_const)
    (fun x => by split_ifs; exacts [(expFactor_pos _ _).le, le_rfl])
    (by simp only [e]; exact hc.integrableOn_Icc.indicator measurableSet_Iic)
  refine ⟨key.1, key.2.trans ?_⟩
  have hset : Set.Icc 0 ℓ ∩ Set.Iic σ = Set.Icc 0 σ := by
    ext x
    exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, h'.2.trans hσ.2⟩, h'.2⟩⟩
  simp only [e]
  rw [setIntegral_indicator measurableSet_Iic, hset, integral_Icc_eq_integral_Ioc, stayLen,
    intervalIntegral.integral_of_le hσ.1]

end Measurable

/-! ### What is left of a count -/

/-- What is left of a count after an event: the present stay counts 1, and what comes later has come
nearer.

* `ρ`: the rate at which later things count less
* `t`, `h0`: the times of the events, the first one 0 (`t` implicit)
* `V`: the count at the beginning
* `k`: the number of the event

The result is an equality. -/
theorem leftAfter_eq (ρ : ℝ) {t : ℕ → ℝ} (h0 : t 0 = 0) (V : ℝ) (k : ℕ) :
    Hierarchy.leftAfter ρ t V k = 1 + expFactor ρ (-t k) *
      (V - 1 - ∑ j ∈ Finset.range k, expFactor ρ (t (j + 1))) := by
  have e := Finset.sum_range_succ (fun i => expFactor ρ (t i)) k
  rw [Finset.sum_range_succ', h0, expFactor_zero] at e
  have e2 : expFactor ρ (-t k) * expFactor ρ (t k) = 1 := by
    rw [← expFactor_add, neg_add_cancel, expFactor_zero]
  rw [Hierarchy.leftAfter]
  linear_combination expFactor ρ (-t k) * e + e2

/-- What is left of a random count after a random number of events is measurable.

* `Ω`, `[MeasurableSpace Ω]`, `Ω'`, `[MeasurableSpace Ω']`: the space of the draws, and a space that
  says more, such as the draw and a time (implicit)
* `T`, `V`, `hT`, `hV`: the times of the events and the count, measurable (the first two implicit)
* `g`, `k`, `hg`, `hk`: the draw and the number of events, measurable (the first two implicit)
* `ρ`: the rate at which later things count less

The result is that it is measurable. -/
theorem measurable_leftAfter {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {T : ℕ → Ω → ℝ} {V : Ω → ℝ} (hT : ∀ j, Measurable (T j)) (hV : Measurable V) {g : Ω' → Ω}
    {k : Ω' → ℕ} (hg : Measurable g) (hk : Measurable k) (ρ : ℝ) :
    Measurable fun p => Hierarchy.leftAfter ρ (fun j => T j (g p)) (V (g p)) (k p) := by
  have hc := (continuous_expFactor ρ).measurable
  have h1 : ∀ k, Measurable fun x => expFactor ρ (T k x) := fun k => hc.comp (hT k)
  have h2 : ∀ k, Measurable fun x => expFactor ρ (-T k x) := fun k => hc.comp (hT k).neg
  have h3 : ∀ k, Measurable fun x => ∑ j ∈ Finset.range k, expFactor ρ (T j x) := fun k =>
    Finset.measurable_sum (Finset.range k) fun j _ => h1 j
  have h4 : ∀ k, Measurable fun x => expFactor ρ (-T k x) *
      (V x - ∑ j ∈ Finset.range k, expFactor ρ (T j x)) := fun k => (h2 k).mul (hV.sub (h3 k))
  have h : Measurable fun q : ℕ × Ω => expFactor ρ (-T q.1 q.2) *
      (V q.2 - ∑ j ∈ Finset.range q.1, expFactor ρ (T j q.2)) :=
    measurable_from_prod_countable_right h4
  have h5 := h.comp (hk.prodMk hg)
  simpa only [Function.comp_def, Hierarchy.leftAfter] using h5

/-- The events up to a time, summed in their order or in any order.

* `n`, `τ`: the number and the times of the events (implicit)
* `h0`: no time is negative
* `ρ`: the rate at which later things count less
* `σ`: the time

The result is an equality. -/
theorem sum_upTo_sortedTimes {n : ℕ} {τ : ℕ → ℝ} (h0 : ∀ k < n, 0 ≤ τ k) (ρ σ : ℝ) :
    ∑ j ∈ Finset.range (upTo n (sortedTimes n τ) σ), expFactor ρ (sortedTimes n τ (j + 1)) =
      ∑ k ∈ Finset.range n, if τ k ≤ σ then expFactor ρ (τ k) else 0 := by
  rw [← sum_sortedTimes n τ fun x => if x ≤ σ then expFactor ρ x else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext k
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range,
    lt_upTo_iff (t := sortedTimes n τ) fun k hk => sortedTimes_le_succ h0 hk]

/-- The last event up to a time comes at most then.

* `n`, `τ`: the number and the times of the events (implicit)
* `h0`: no time is negative
* `σ`, `hσ`: the time, not negative (the first one implicit)

The result is an inequality. -/
theorem sortedTimes_upTo_le {n : ℕ} {τ : ℕ → ℝ} (h0 : ∀ k < n, 0 ≤ τ k) {σ : ℝ} (hσ : 0 ≤ σ) :
    sortedTimes n τ (upTo n (sortedTimes n τ) σ) ≤ σ := by
  cases hk : upTo n (sortedTimes n τ) σ with
  | zero => exact hσ
  | succ k =>
    exact ((lt_upTo_iff (t := sortedTimes n τ) (fun k hk => sortedTimes_le_succ h0 hk) σ k).1
      (by omega)).2

namespace Hierarchy

variable {H A Ar ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St} {m : MetricPar}

/-- **The count in a record of events**, at the beginning of a stay: each stay counts 1 and its
events, discounted.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `m`: the coarse hierarchy and the parameters
* `n`, `t`: the numbers and the times of the events
* `W`: the counts at the edge
* `h`: the player

The result is a real number for each situation. -/
noncomputable def recordCount (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (n : (i : ι) → St i → ℕ) (t : (i : ι) → St i → ℕ → ℝ) (W : H → Sit ι St → ℝ) (h : H) :
    Sit ι St → ℝ :=
  Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH)
    (fun i x => 1 + ∑ k ∈ Finset.range (n i x), expFactor (m.ζ * m.ωH) (t i x (k + 1))) W h

/-- What is left of a count in a record is at least what the coarse model counts.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `n`, `t`: the numbers and the times of the events
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `h`: the player
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)
* `k`, `hk`: a number of events of this stay (the first one implicit)

The result has two parts: the coarse count is at least 1, and what comes after the present step is
in the record at least what it is in the coarse model. -/
theorem metricV_le_rest (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual) (n : (i : ι) → St i → ℕ)
    (t : (i : ι) → St i → ℕ → ℝ) {W : H → Sit ι St → ℝ} (hW : ∀ h s, 0 ≤ W h s) (h : H) {i : ι}
    {x : St i} {up : Sit ι St} (hh : Hy.hand (⟨i, x⟩ :: up) = none)
    (hx : (Hy.model i).terminal x = false) {k : ℕ} (hk : k ≤ n i x) :
    1 ≤ Hy.metricV m W h (⟨i, x⟩ :: up) ∧ Hy.metricV m W h (⟨i, x⟩ :: up) - 1 ≤
      Hy.recordCount m n t W h (⟨i, x⟩ :: up) - 1 -
        ∑ j ∈ Finset.range k, expFactor (m.ζ * m.ωH) (t i x (j + 1)) := by
  have e := congrFun (stayCount_one Hy (termReal m.ζ) m.p₀ (expFactor m.ωH) W h) (⟨i, x⟩ :: up)
  have h1 := (le_stayCount hl hs hu (u := fun _ _ => 1) (fun _ _ => zero_le_one) hW h).2 i x up
    hh hx
  have h2 := (add_le_stayCount hl hs hu (fun _ _ => 1)
    (v := fun i x => ∑ k ∈ Finset.range (n i x), expFactor (m.ζ * m.ωH) (t i x (k + 1)))
    (fun i x => Finset.sum_nonneg fun _ _ => (expFactor_pos _ _).le) W h).2 i x up hh hx
  rw [e] at h1 h2
  have h3 : ∑ j ∈ Finset.range k, expFactor (m.ζ * m.ωH) (t i x (j + 1)) ≤
      ∑ j ∈ Finset.range (n i x), expFactor (m.ζ * m.ωH) (t i x (j + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hk)
      fun _ _ _ => (expFactor_pos _ _).le
  refine ⟨h1, ?_⟩
  have h4 : Hy.metricV m W h (⟨i, x⟩ :: up) +
      ∑ k ∈ Finset.range (n i x), expFactor (m.ζ * m.ωH) (t i x (k + 1)) ≤
        Hy.recordCount m n t W h (⟨i, x⟩ :: up) := h2
  linarith

variable [Fintype H] [Nonempty H]

/-! ### More records, more long-term power -/

/-- What a stay adds to the count of powerlessness in a record of events is not negative, and at
most what it adds in the coarse model.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `n`, `t`: the numbers and the times of the events (implicit)
* `Vbar`, `hV`: the counts at the edge, at least 1 (the first one implicit)
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)
* `h0`, `ht`: the times of this stay are in order, with 0 for the arrival
* `hlast`: this stay does not end before its last event

The result has two parts, the two inequalities. -/
theorem tickStay_mem (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual)
    {n : (i : ι) → St i → ℕ} {t : (i : ι) → St i → ℕ → ℝ}
    {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) {i : ι} {x : St i} {up : Sit ι St}
    (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false)
    (h0 : t i x 0 = 0) (ht : ∀ k < n i x, t i x k ≤ t i x (k + 1))
    (hlast : ∀ y ∈ ((Hy.model i).moveLaw x).support, t i x (n i x) ≤ y.1) :
    0 ≤ Hy.tickStay n t m.ωr (Hy.leftLow m n t Vbar) (⟨i, x⟩ :: up) ∧
      Hy.tickStay n t m.ωr (Hy.leftLow m n t Vbar) (⟨i, x⟩ :: up) ≤
        (lowWeight m.ζ m.ξ m.η Hy.humans fun h => Hy.metricV m Vbar h (⟨i, x⟩ :: up)) *
          Hy.stayOf (stayExp m.ωr) (⟨i, x⟩ :: up) := by
  have hW : ∀ h s, 0 ≤ Vbar h s := fun h s => zero_le_one.trans (hV h s)
  have hmono : ∀ {a b : ℝ}, a ≤ b → stayExp m.ωr a ≤ stayExp m.ωr b := fun {a b} hab =>
    div_le_div_of_nonneg_right (sub_le_sub_left
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hab hu.hr.le))) 1) hu.hr.le
  have hpos : ∀ k ≤ n i x, 0 ≤ t i x k := fun k => by
    induction k with
    | zero => exact fun _ => h0.ge
    | succ k ih => exact fun hk => (ih (by omega)).trans (ht k (by omega))
  -- after every event the lack of power is at most that of the coarse model
  have hleft : ∀ k ≤ n i x, ∀ h, 1 ≤ Hy.metricV m Vbar h (⟨i, x⟩ :: up) ∧
      Hy.metricV m Vbar h (⟨i, x⟩ :: up) ≤ leftAfter (m.ζ * m.ωH) (t i x)
        (Hy.recordCount m n t Vbar h (⟨i, x⟩ :: up)) k := fun k hk h => by
    obtain ⟨h1, h2⟩ := metricV_le_rest hl hs hu n t hW h hh hx hk
    have h3 : 1 ≤ expFactor (m.ζ * m.ωH) (-t i x k) := by
      unfold expFactor
      rw [mul_neg, neg_neg]
      exact Real.one_le_exp (mul_nonneg (mul_nonneg hu.hζ.le hu.hH) (hpos k hk))
    rw [leftAfter_eq _ h0]
    have h4 := mul_le_mul h3 h2 (sub_nonneg.2 h1) (zero_le_one.trans h3)
    exact ⟨h1, by linarith⟩
  have hg : ∀ k ≤ n i x, 0 ≤ Hy.leftLow m n t Vbar (⟨i, x⟩ :: up) k ∧
      Hy.leftLow m n t Vbar (⟨i, x⟩ :: up) k ≤ lowWeight m.ζ m.ξ m.η Hy.humans fun h =>
        Hy.metricV m Vbar h (⟨i, x⟩ :: up) := fun k hk => by
    simp only [leftLow, min_eq_left hk]
    exact ⟨(lowWeight_pos _ _ _ hs.humans_pos fun h =>
        (zero_lt_one.trans_le (hleft k hk h).1).trans_le (hleft k hk h).2).le,
      lowWeight_anti hu.hζ hu.hξ hu.hη (fun h => (hs.humans_pos h).le)
        (fun h => zero_lt_one.trans_le (hleft k hk h).1) fun h => (hleft k hk h).2⟩
  set G := lowWeight m.ζ m.ξ m.η Hy.humans fun h => Hy.metricV m Vbar h (⟨i, x⟩ :: up)
  obtain ⟨p0, p1⟩ := (hs.model i).move_prob x hx
  have hend : stayExp m.ωr (t i x (n i x)) ≤
      Meas.expect ((Hy.model i).moveLaw x) fun y => stayExp m.ωr y.1 := by
    have h1 := Meas.expect_mono (f := fun _ => stayExp m.ωr (t i x (n i x)))
      (g := fun y : ℝ × St i => stayExp m.ωr y.1) p0 fun y hy => hmono (hlast y hy)
    rwa [expect_const, p1, one_mul] at h1
  have hstep : ∀ k ∈ Finset.range (n i x), 0 ≤ stayExp m.ωr (t i x (k + 1)) -
      stayExp m.ωr (t i x k) := fun k hk => sub_nonneg.2 (hmono (ht k (Finset.mem_range.1 hk)))
  have hsum : ∑ k ∈ Finset.range (n i x), G * (stayExp m.ωr (t i x (k + 1)) -
      stayExp m.ωr (t i x k)) = G * stayExp m.ωr (t i x (n i x)) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun k => stayExp m.ωr (t i x k)), h0,
      show stayExp m.ωr 0 = 0 by simp [stayExp, expFactor], sub_zero]
  show 0 ≤ Hy.tickStay n t m.ωr (Hy.leftLow m n t Vbar) (⟨i, x⟩ :: up) ∧
    Hy.tickStay n t m.ωr (Hy.leftLow m n t Vbar) (⟨i, x⟩ :: up) ≤
      G * Meas.expect ((Hy.model i).moveLaw x) fun y => stayExp m.ωr y.1
  rw [tickStay]
  constructor
  · exact add_nonneg (Finset.sum_nonneg fun k hk => mul_nonneg
      (hg k (Finset.mem_range.1 hk).le).1 (hstep k hk))
      (mul_nonneg (hg (n i x) le_rfl).1 (sub_nonneg.2 hend))
  · have h5 := Finset.sum_le_sum fun k (hk : k ∈ Finset.range (n i x)) =>
      mul_le_mul_of_nonneg_right (hg k (Finset.mem_range.1 hk).le).2 (hstep k hk)
    have h6 := mul_le_mul_of_nonneg_right (hg (n i x) le_rfl).2 (sub_nonneg.2 hend)
    rw [hsum] at h5
    linarith

/-- **Whoever records more events never finds more powerlessness**: for every record the count of
powerlessness is at most that of the coarse model.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `N`, `n`, `t`, `hn`, `h0`, `ht`: the numbers of the events, at most `N`, and their times, in
  order, with 0 for the arrival (the first three implicit)
* `hlast`: no stay ends before its last event
* `Vbar`, `hV`: the counts at the edge, at least 1 (the first one implicit)
* `VLbar`, `hb`: the powerlessness at the edge, positive (the first one implicit)
* `s`: the situation

The result has two parts: the count is positive, and the inequality. -/
theorem metricVL_ticks_le (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    {N : ℕ} {n : (i : ι) → St i → ℕ} {t : (i : ι) → St i → ℕ → ℝ} (hn : ∀ i x, n i x ≤ N)
    (h0 : ∀ i x, t i x 0 = 0) (ht : ∀ i x, ∀ k < n i x, t i x k ≤ t i x (k + 1))
    (hlast : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, t i x (n i x) ≤ y.1)
    {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) {VLbar : Sit ι St → ℝ}
    (hb : ∀ s, 0 < VLbar s) (s : Sit ι St) :
    0 < (Hy.ticks N m.p₀ n t).metricVL m (fun h s => Vbar h (forget s))
        (fun s => VLbar (forget s)) (label (N + 1) s) ∧
      (Hy.ticks N m.p₀ n t).metricVL m (fun h s => Vbar h (forget s))
        (fun s => VLbar (forget s)) (label (N + 1) s) ≤ Hy.metricVL m Vbar VLbar s := by
  rw [metricVL_ticks hl hs hf hu.hp hn h0 hV, metricVL_eq hl hs hu.hp.le hV, lowCount_eq_stayLow]
  constructor
  · refine stayLow_pos hl hs hf (fun s hh he => ?_) (expFactor_pos _) hb s
    rcases s with _ | ⟨⟨i, x⟩, up⟩
    · exact absurd he (by simp [atEdge])
    · exact (tickStay_mem hl hs hu hV hh he (h0 i x) (ht i x) (hlast i x he)).1
  · refine stayLow_mono hl hs hf (fun s hh he => ?_) (fun d => (expFactor_pos _ d).le)
      (fun _ => le_rfl) s
    rcases s with _ | ⟨⟨i, x⟩, up⟩
    · exact absurd he (by simp [atEdge])
    · exact (tickStay_mem hl hs hu hV hh he (h0 i x) (ht i x) (hlast i x he)).2

omit [Fintype H] [Nonempty H] in
/-- A count of powerlessness depends only on the values of the stays where one can stay.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hf`: it is lawful and has the flow law
* `w`, `w'`, `hw`: values of the stays that agree where one can stay (the first two implicit)
* `discR`: the discount factor of the robot for a duration
* `VLbar`: the powerlessness at the edge

The result is an equality. -/
theorem stayLow_congr {D : Type} {Hy : Hierarchy ℝ D H A Ar ι St} (hl : Hy.Lawful)
    (hf : Hy.FlowLaw) {w w' : Sit ι St → ℝ}
    (hw : ∀ s, Hy.hand s = none → Hy.atEdge s = false → w s = w' s) (discR : D → ℝ)
    (VLbar : Sit ι St → ℝ) : Hy.stayLow w discR VLbar = Hy.stayLow w' discR VLbar := by
  refine stayLow_unique hl hf w' discR VLbar fun s => ?_
  rw [stayLow_eq hl hf w discR VLbar s]
  congr 1
  split_ifs with h1 h2
  · rfl
  · rfl
  · exact hw s (Option.not_isSome_iff_eq_none.1 h1) (by simpa using h2)

omit [Fintype H] [Nonempty H] in
/-- The mean over the draws of a count of powerlessness is the count of the mean values.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hf`: it is lawful and has the flow law
* `discR`: the discount factor of the robot for a duration
* `VLbar`: the powerlessness at the edge
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `w`, `hw`: the random values of the stays, with a mean where one can stay (the first one implicit)
* `s`: the situation

The result has two parts: the count has a mean, and its value. -/
theorem integral_stayLow {D : Type} {Hy : Hierarchy ℝ D H A Ar ι St} (hl : Hy.Lawful)
    (hf : Hy.FlowLaw) (discR : D → ℝ) (VLbar : Sit ι St → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {w : Ω → Sit ι St → ℝ}
    (hw : ∀ s, Hy.hand s = none → Hy.atEdge s = false → Integrable (fun x => w x s) μ)
    (s : Sit ι St) :
    Integrable (fun x => Hy.stayLow (w x) discR VLbar s) μ ∧
      ∫ x, Hy.stayLow (w x) discR VLbar s ∂μ =
        Hy.stayLow (fun s => ∫ x, w x s ∂μ) discR VLbar s := by
  have key : ∀ s, Integrable (fun x => if (Hy.hand s).isSome then (0 : ℝ) else
      if Hy.atEdge s then VLbar s else w x s) μ ∧ ∫ x, (if (Hy.hand s).isSome then (0 : ℝ) else
        if Hy.atEdge s then VLbar s else w x s) ∂μ = if (Hy.hand s).isSome then 0 else
          if Hy.atEdge s then VLbar s else ∫ x, w x s ∂μ := fun s => by
    split_ifs with h1 h2
    · exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    · exact ⟨integrable_const _, by simp⟩
    · exact ⟨hw s (Option.not_isSome_iff_eq_none.1 h1) (by simpa using h2), rfl⟩
  obtain ⟨h1, h2⟩ := integral_linSolve (Hy.lowKern_rankDecreasing hl.hand hf discR)
    (fun s => (key s).1) s
  refine ⟨h1, h2.trans ?_⟩
  exact congrArg (fun c => linSolve Hy.rank c (Hy.lowKern discR) s) (funext fun s => (key s).2)

omit [Nonempty H] in
/-- Level L falls if powerlessness grows.

* `η`, `hη`: the exponent, positive (the first one implicit)
* `x`, `y`, `hx`, `hxy`: a positive value and a greater one (the first two implicit)

The result is an inequality. -/
theorem levelL_anti {η x y : ℝ} (hη : 0 < η) (hx : 0 < x) (hxy : x ≤ y) :
    levelL η y ≤ levelL η x :=
  mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le one_lt_two hx hxy)
    (neg_nonpos.2 (one_div_pos.2 hη).le)

/-- **Whoever records more events never finds less long-term power**, for every record.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `N`, `n`, `t`, `hn`, `h0`, `ht`, `hlast`: the numbers and the times of the events, as in
  `metricVL_ticks_le` (the first three implicit)
* `Vbar`, `hV`: the counts at the edge, at least 1 (the first one implicit)
* `VLbar`, `hb`: the powerlessness at the edge, positive (the first one implicit)
* `s`: the situation

The result is an inequality. -/
theorem metricL_le_ticks (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    {N : ℕ} {n : (i : ι) → St i → ℕ} {t : (i : ι) → St i → ℕ → ℝ} (hn : ∀ i x, n i x ≤ N)
    (h0 : ∀ i x, t i x 0 = 0) (ht : ∀ i x, ∀ k < n i x, t i x k ≤ t i x (k + 1))
    (hlast : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, t i x (n i x) ≤ y.1)
    {Vbar : H → Sit ι St → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s) {VLbar : Sit ι St → ℝ}
    (hb : ∀ s, 0 < VLbar s) (s : Sit ι St) :
    Hy.metricL m Vbar VLbar s ≤ (Hy.ticks N m.p₀ n t).metricL m (fun h s => Vbar h (forget s))
      (fun s => VLbar (forget s)) (label (N + 1) s) :=
  levelL_anti hu.hη (metricVL_ticks_le hl hs hf hu hn h0 ht hlast hV hb s).1
    (metricVL_ticks_le hl hs hf hu hn h0 ht hlast hV hb s).2

/-- **How far the formula with the mean count can be above the coarse model.** If the coarse count
is everywhere at least the share `1 − δ` of the mean count, then the formula finds at most
`(1/ζ) log₂(1/(1 − δ)) + ω_H ℓ'/ln 2` bits more, for stays up to the length `ℓ'`.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `ℓ`, `hℓ`, `hm`: the lengths of the stays, not negative (the first one implicit)
* `ℓ'`, `hℓ0`, `hℓ'`: no stay is longer than `ℓ'` (the first one implicit)
* `lam`, `hlam`: the rate of the events, not negative (the first one implicit)
* `W`, `hW`: the counts at the edge, at least 1 (the first one implicit)
* `δ`, `hδ0`, `hδ`: a number between 0 and 1, below 1 (the first one implicit)
* `hD`: the coarse count is at least the share `1 − δ` of the mean count wherever one can stay
* `VL'`, `hb`: the powerlessness at the edge, positive (the first one implicit)
* `s`: the situation

The result is an inequality. -/
theorem rateL_le_metricL (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x)
    {ℓ' : ℝ} (hℓ0 : 0 ≤ ℓ') (hℓ' : ∀ i x, ℓ i x ≤ ℓ') {lam : ℝ} (hlam : 0 ≤ lam)
    {W : H → Sit ι St → ℝ} (hW : ∀ h s, 1 ≤ W h s) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hD : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ h, (1 - δ) * Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up) ≤ Hy.metricV m W h (⟨i, x⟩ :: up))
    {VL' : Sit ι St → ℝ} (hb : ∀ s, 0 < VL' s) (s : Sit ι St) :
    Hy.rateL m ℓ 1 lam W VL' s ≤
      Hy.metricL m W VL' s - 1 / m.ζ * Real.logb 2 (1 - δ) + m.ωH * ℓ' / Real.log 2 := by
  have hW0 : ∀ h s, 0 ≤ W h s := fun h s => zero_le_one.trans (hW h s)
  have hd : 0 < 1 - δ := sub_pos.2 hδ
  have hv0 : ∀ i x, 0 ≤ lam * stayLen (m.ζ * m.ωH) (ℓ i x) := fun i x =>
    mul_nonneg hlam (stayLen_nonneg _ (hℓ i x))
  -- the data of every stay
  have hC : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      ∀ h, 1 ≤ Hy.metricV m W h (⟨i, x⟩ :: up) ∧
        Hy.metricV m W h (⟨i, x⟩ :: up) + lam * stayLen (m.ζ * m.ωH) (ℓ i x) ≤
          Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up) := fun i x up hh hx h => by
    have e := congrFun (stayCount_one Hy (termReal m.ζ) m.p₀ (expFactor m.ωH) W h) (⟨i, x⟩ :: up)
    have h1 := (le_stayCount hl hs hu (u := fun _ _ => 1) (fun _ _ => zero_le_one) hW0 h).2 i x up
      hh hx
    have h2 := (add_le_stayCount hl hs hu (fun _ _ => 1) hv0 W h).2 i x up hh hx
    rw [e] at h1 h2
    exact ⟨h1, h2⟩
  have hdata : ∀ i x up, Hy.hand (⟨i, x⟩ :: up) = none → (Hy.model i).terminal x = false →
      StayData (m.ζ * m.ωH) 1 lam (ℓ i x) δ fun h => Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up) :=
    fun i x up hh hx => ⟨fun h => by linarith [hC i x up hh hx h, hv0 i x],
      fun h => by linarith [hC i x up hh hx h],
      fun h => by linarith [hC i x up hh hx h, hD i x up hh hx h]⟩
  have h1 := (rateL_bounds hl hs hf hu zero_le_one hlam hℓ hm hℓ0 hℓ' hδ0 hδ hdata hb s).2
  have hpos : 0 < Hy.metricVL m W VL' s := by
    have := (metricVL_ticks_le hl hs hf hu (N := 0) (n := fun _ _ => 0) (t := fun _ _ _ => 0)
      (fun _ _ => le_rfl) (fun _ _ => rfl) (fun _ _ _ h => absurd h (by omega))
      (fun i x hx y hy => (hℓ i x).trans_eq (hm i x hx y hy).symm) hW hb s)
    exact this.1.trans_le this.2
  -- the lack of power held at the mean count against that of the coarse model
  have h2 : (1 - δ) ^ (m.η / m.ζ) * Hy.metricVL m W VL' s ≤ Hy.heldVL m ℓ 1 lam W VL' s := by
    rw [metricVL_eq hl hs hu.hp.le hW, heldVL, lowCount_eq_stayLow, lowCount_eq_stayLow,
      ← stayLow_smul hl hf]
    refine stayLow_mono hl hs hf (fun s hh he => ?_) (fun d => (expFactor_pos _ d).le)
      (fun s => mul_le_of_le_one_left (hb s).le
        (Real.rpow_le_one hd.le (sub_le_self _ hδ0) (div_pos hu.hη hu.hζ).le)) s
    rcases s with _ | ⟨⟨i, x⟩, up⟩
    · exact absurd he (by simp [atEdge])
    have hr := (hdata i x up hh he).pos
    rw [← mul_assoc, two_rpow_neg_levelP m.ζ m.ξ m.η Hy.humans _ hr
      (Finset.sum_pos (fun h _ => mul_pos (hs.humans_pos h) (Real.rpow_pos_of_pos (hr h) _))
        Finset.univ_nonempty)]
    refine mul_le_mul_of_nonneg_right ?_ (Meas.expect_nonneg ((hs.model i).move_prob x he).1
      fun y hy => ?_)
    · have h3 := lowWeight_mul (ζ := m.ζ) (η := m.η) (ω := Hy.humans) hu.hξ.ne' (inv_pos.2 hd)
        (fun h => (hs.humans_pos h).le) (V := fun h => Hy.metricV m W h (⟨i, x⟩ :: up))
        fun h => zero_le_one.trans (hC i x up hh he h).1
      rw [Real.inv_rpow hd.le, Real.rpow_neg hd.le, inv_inv] at h3
      rw [← h3]
      refine lowWeight_anti hu.hζ hu.hξ hu.hη (fun h => (hs.humans_pos h).le) hr fun h => ?_
      rw [inv_mul_eq_div, le_div_iff₀ hd, mul_comm]
      exact hD i x up hh he h
    · rw [hm i x he y hy]
      exact div_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg hu.hr.le (hℓ i x))))) hu.hr.le
  have h3 := levelL_anti hu.hη (mul_pos (Real.rpow_pos_of_pos hd _) hpos) h2
  rw [levelL_scaled hu.hη.ne' m.ζ hd hpos] at h3
  unfold metricL
  unfold heldL at h1
  linarith

/-! ### The formula with the mean count -/

omit [Fintype H] [Nonempty H] in
/-- If every stay counts something by itself, then the data of every stay are as the theorems on the
formula with the mean count need them.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `ℓ`, `hℓ`: the lengths of the stays, not negative (the first one implicit)
* `α`, `hα`: the value of a stay, positive (the first one implicit)
* `lam`, `hlam`: the rate of the events, not negative (the first one implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)

The result is a share below 1 for which the data are as needed. -/
theorem exists_stayData (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual) {ℓ : (i : ι) → St i → ℝ}
    (hℓ : ∀ i x, 0 ≤ ℓ i x) {α : ℝ} (hα : 0 < α) {lam : ℝ} (hlam : 0 ≤ lam)
    {W : H → Sit ι St → ℝ} (hW : ∀ h s, 0 ≤ W h s) {i : ι} {x : St i} {up : Sit ι St}
    (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false) :
    ∃ δ < 1, StayData (m.ζ * m.ωH) α lam (ℓ i x) δ
      fun h => Hy.rateCount m ℓ α lam W h (⟨i, x⟩ :: up) := by
  have hL : 0 ≤ lam * stayLen (m.ζ * m.ωH) (ℓ i x) := mul_nonneg hlam (stayLen_nonneg _ (hℓ i x))
  have h1 := fun h => (le_rateCount (m := m) hl hs hu hℓ hα.le hlam hW h).2 i x up hh hx
  have h2 : 0 < α + lam * stayLen (m.ζ * m.ωH) (ℓ i x) := add_pos_of_pos_of_nonneg hα hL
  refine ⟨lam * stayLen (m.ζ * m.ωH) (ℓ i x) / (α + lam * stayLen (m.ζ * m.ωH) (ℓ i x)),
    (div_lt_one h2).2 (by linarith), fun h => h2.trans_le (h1 h), h1, fun h => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ h2]
  exact mul_le_mul_of_nonneg_left (h1 h) hL

/-- The lack of power of the formula with the mean count has an integral over a stay.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`, `ℓ`, `hℓ`, `α`, `hα`, `lam`, `hlam`, `W`, `hW`, `i`, `x`, `up`, `hh`, `hx`: as
  in `exists_stayData` (those without `h` implicit)

The result has two parts: the integral exists, and it is not negative. -/
theorem intervalIntegrable_rateLow (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual)
    {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x) {α : ℝ} (hα : 0 < α) {lam : ℝ}
    (hlam : 0 ≤ lam) {W : H → Sit ι St → ℝ} (hW : ∀ h s, 0 ≤ W h s) {i : ι} {x : St i}
    {up : Sit ι St} (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false) :
    IntervalIntegrable (fun σ => expFactor m.ωr σ * Hy.rateLow m ℓ α lam W (⟨i, x⟩ :: up) σ)
        volume 0 (ℓ i x) ∧
      0 ≤ ∫ σ in (0 : ℝ)..ℓ i x, expFactor m.ωr σ * Hy.rateLow m ℓ α lam W (⟨i, x⟩ :: up) σ := by
  obtain ⟨δ, hδ, hd⟩ := exists_stayData hl hs hu hℓ hα hlam hW hh hx
  constructor
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (hℓ i x)]
    exact (continuous_expFactor _).continuousOn.mul (continuousOn_rateLow hs hu hα.le hlam hδ hd)
  · refine intervalIntegral.integral_nonneg (hℓ i x) fun σ hσ => mul_nonneg (expFactor_pos _ _).le
      (le_trans ?_ (rateLow_bounds hs hu hα.le hlam hδ hd hσ).1)
    exact mul_nonneg (Real.rpow_nonneg (expFactor_pos _ _).le _)
      (lowWeight_pos _ _ _ hs.humans_pos hd.pos).le

/-- The count of powerlessness of the formula with the mean count is positive.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `ℓ`, `hℓ`, `α`, `hα`, `lam`, `hlam`, `W`, `hW`: as in `exists_stayData` (those without `h`
  implicit)
* `VLbar`, `hb`: the powerlessness at the edge, positive (the first one implicit)
* `s`: the situation

The result is an inequality. -/
theorem rateVL_pos (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x) {α : ℝ} (hα : 0 < α) {lam : ℝ}
    (hlam : 0 ≤ lam) {W : H → Sit ι St → ℝ} (hW : ∀ h s, 0 ≤ W h s) {VLbar : Sit ι St → ℝ}
    (hb : ∀ s, 0 < VLbar s) (s : Sit ι St) : 0 < Hy.rateVL m ℓ α lam W VLbar s := by
  refine stayLow_pos hl hs hf (fun s hh he => ?_) (expFactor_pos _) hb s
  rcases s with _ | ⟨⟨i, x⟩, up⟩
  · exact absurd he (by simp [atEdge])
  · exact (intervalIntegrable_rateLow hl hs hu hℓ hα hlam hW hh he).2

/-! ### The mean over all draws -/

section Drawn

variable {Ω : Type*} [MeasurableSpace Ω] {n : (i : ι) → St i → Ω → ℕ}
  {τ : (i : ι) → St i → ℕ → Ω → ℝ}

/-- **The count of powerlessness in the model that records the events of one draw**, at the
beginning of a stay.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy`, with finitely many players (implicit)
* `Hy`, `m`: the coarse hierarchy and the parameters of the metric
* `Ω`: the space of the draws (implicit)
* `N`: a bound for the numbers of events, for each draw
* `n`, `τ`: the numbers of the events and their times, in any order, for each draw
* `W`, `VLbar`: the counts and the powerlessness at the edge
* `s`: the situation
* `ω`: the draw

The result is a real number. -/
noncomputable def drawVL {Ω : Type*} (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar) (N : Ω → ℕ)
    (n : (i : ι) → St i → Ω → ℕ) (τ : (i : ι) → St i → ℕ → Ω → ℝ) (W : H → Sit ι St → ℝ)
    (VLbar : Sit ι St → ℝ) (s : Sit ι St) (ω : Ω) : ℝ :=
  (Hy.ticks (N ω) m.p₀ (fun i x => n i x ω) fun i x =>
    sortedTimes (n i x ω) fun k => τ i x k ω).metricVL m (fun h s => W h (forget s))
      (fun s => VLbar (forget s)) (label (N ω + 1) s)

/-- **The lack of power at a time of a stay in the model that records the events of one draw.**

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy`, with finitely many players (implicit)
* `Hy`, `m`: the coarse hierarchy and the parameters of the metric
* `Ω`: the space of the draws (implicit)
* `n`, `τ`: the numbers of the events and their times, in any order, for each draw
* `W`: the counts at the edge
* `ix`, `up`: the present model and state, and the situation above it
* `ω`, `σ`: the draw, and the time since the beginning of the stay

The result is a real number. -/
noncomputable def drawLow {Ω : Type*} (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (n : (i : ι) → St i → Ω → ℕ) (τ : (i : ι) → St i → ℕ → Ω → ℝ) (W : H → Sit ι St → ℝ)
    (ix : Σ i, St i) (up : Sit ι St) (ω : Ω) (σ : ℝ) : ℝ :=
  Hy.leftLow m (fun i x => n i x ω) (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) W
    (ix :: up) (upTo (n ix.1 ix.2 ω) (sortedTimes (n ix.1 ix.2 ω) fun k => τ ix.1 ix.2 k ω) σ)

omit [Fintype H] [Nonempty H] in
/-- A count with random values of the stays is measurable in the draw.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `term`, `p₀`, `disc`: the weight of a waypoint, the unit of volume and the discount
* `Ω`, `[MeasurableSpace Ω]`: the space of the draws (implicit)
* `u`, `hu`: the values of the stays, measurable (the first one implicit)
* `W`: the counts at the edge
* `h`: the player
* `s`: the situation

The result is measurability. -/
theorem measurable_stayCount (hl : Hy.Lawful) (term : ℝ → ℝ → ℝ) (p₀ : ℝ) (disc : ℝ → ℝ)
    {u : Ω → (i : ι) → St i → ℝ} (hu : ∀ i x, Measurable fun ω => u ω i x) (W : H → Sit ι St → ℝ)
    (h : H) (s : Sit ι St) : Measurable fun ω => Hy.stayCount term p₀ disc (u ω) W h s := by
  obtain ⟨g, hg⟩ := exists_linSolve_eq_expect (V := ℝ)
    (Hy.countKern_rankDecreasing hl.hand hl.way term p₀ disc h) s
  unfold stayCount
  simp only [hg]
  refine Finset.measurable_sum _ fun s' _ => Measurable.const_mul ?_ _
  unfold stayConst
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · rcases s' with _ | ⟨ix, up⟩
    · exact measurable_const
    · exact hu _ _

omit [Fintype H] [Nonempty H] in
/-- The count of a record is measurable in the draw.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters (implicit)
* `hl`: it is lawful
* `Ω`, `[MeasurableSpace Ω]`: the space of the draws (implicit)
* `n`, `τ`, `hn`, `hτ`: the numbers and the times of the events, measurable (the first two implicit)
* `W`: the counts at the edge
* `h`: the player
* `s`: the situation

The result is that the count is measurable. -/
theorem measurable_recordCount (hl : Hy.Lawful) (hn : ∀ i x, Measurable (n i x))
    (hτ : ∀ i x k, Measurable (τ i x k)) (W : H → Sit ι St → ℝ) (h : H) (s : Sit ι St) :
    Measurable fun ω => Hy.recordCount m (fun i x => n i x ω)
      (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) W h s := by
  unfold recordCount
  simp only [sum_sortedTimes _ _ (expFactor (m.ζ * m.ωH))]
  exact measurable_stayCount hl _ _ _ (fun i x => measurable_const.add
    (measurable_sum_events (hn i x) fun k =>
      (continuous_expFactor _).measurable.comp (hτ i x k))) W h s

/-- **The lack of power at a time of a stay is measurable in the draw and the time, and bounded.**

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `Ω`, `[MeasurableSpace Ω]`: the space of the draws (implicit)
* `n`, `τ`, `hn`, `hτ`: the numbers and the times of the events, measurable (the first two implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)

The result has two parts: it is measurable, and it is at most the lack of power of the counts 1. -/
theorem drawLow_mem (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual)
    (hn : ∀ i x, Measurable (n i x)) (hτ : ∀ i x k, Measurable (τ i x k))
    {W : H → Sit ι St → ℝ} (hW : ∀ h s, 0 ≤ W h s) {i : ι} {x : St i} {up : Sit ι St}
    (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false) :
    (Measurable fun p : Ω × ℝ => Hy.drawLow m n τ W ⟨i, x⟩ up p.1 p.2) ∧
      ∀ p : Ω × ℝ, ‖Hy.drawLow m n τ W ⟨i, x⟩ up p.1 p.2‖ ≤
        lowWeight m.ζ m.ξ m.η Hy.humans fun _ => 1 := by
  refine lowWeight_mem hu.hζ hu.hξ hu.hη hs.humans_pos (fun h => ?_) fun p h => ?_
  · exact measurable_leftAfter (T := fun j ω => sortedTimes (n i x ω) (fun k => τ i x k ω) j)
      (measurable_sortedTimes (hn i x) (hτ i x))
      (measurable_recordCount hl hn hτ W h (⟨i, x⟩ :: up)) measurable_fst
      ((measurable_upTo_prod (hn i x) (hτ i x)).min ((hn i x).comp measurable_fst)) _
  · show 1 ≤ leftAfter _ _ (Hy.recordCount m _ _ W h (⟨i, x⟩ :: up)) _
    rw [leftAfter_eq (t := sortedTimes (n i x p.1) fun k => τ i x k p.1) _ rfl]
    obtain ⟨h1, h2⟩ := metricV_le_rest hl hs hu (fun i x => n i x p.1)
      (fun i x => sortedTimes (n i x p.1) fun k => τ i x k p.1) hW h hh hx
      (min_le_right (upTo (n i x p.1) (sortedTimes (n i x p.1) fun k => τ i x k p.1) p.2) _)
    exact le_add_of_nonneg_right (mul_nonneg (expFactor_pos _ _).le (by linarith))

omit [Nonempty H] in
/-- **What a stay adds, as an integral over the stay**, for almost every draw.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely many players,
  and the parameters of the metric (implicit)
* `hs`, `hu`: the hierarchy is sound, and the parameters have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its law (implicit)
* `n`, `τ`: the numbers and the times of the events (implicit)
* `ℓ`, `hℓ`, `hm`: the lengths of the stays, not negative (the first one implicit)
* `lam`, `hr`: the events come at the rate `lam` during the stay (the first one implicit)
* `W`: the counts at the edge
* `i`, `x`, `up`, `hx`: a situation where one can stay (the first three implicit)

The result holds for almost every draw. -/
theorem tickStay_draw (hs : Hy.Sound) (hu : m.Usual) {μ : Measure Ω} {ℓ : (i : ι) → St i → ℝ}
    (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) {lam : ℝ}
    {i : ι} {x : St i} {up : Sit ι St} (hr : ComesAtRate μ (n i x) (τ i x) lam (ℓ i x))
    (W : H → Sit ι St → ℝ) (hx : (Hy.model i).terminal x = false) :
    ∀ᵐ ω ∂μ, Hy.tickStay (fun i x => n i x ω) (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω)
        m.ωr (Hy.leftLow m (fun i x => n i x ω)
          (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) W) (⟨i, x⟩ :: up) =
      ∫ σ in (0 : ℝ)..ℓ i x, expFactor m.ωr σ * Hy.drawLow m n τ W ⟨i, x⟩ up ω σ := by
  filter_upwards [hr.mem] with ω hω
  exact tickStay_eq_integral hu.hr.ne' _ rfl
    (fun k hk => sortedTimes_le_succ (fun k hk => (hω k hk).1) hk)
    (sortedTimes_le (hℓ i x) (fun k hk => (hω k hk).2) _ le_rfl) (hm i x hx)
    ((hs.model i).move_prob x hx).2

variable {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The mean lack of power at a time of a stay**, over the models that record the events of one
draw.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy`, with finitely many players (implicit)
* `Hy`, `m`: the coarse hierarchy and the parameters of the metric
* `Ω`, `[MeasurableSpace Ω]`: the space of the draws (implicit)
* `μ`: its law
* `n`, `τ`: the numbers of the events and their times, in any order, for each draw
* `W`: the counts at the edge
* `ix`, `up`: the present model and state, and the situation above it
* `σ`: the time since the beginning of the stay

The result is a real number. -/
noncomputable def meanLow {Ω : Type*} [MeasurableSpace Ω] (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (m : MetricPar) (μ : Measure Ω) (n : (i : ι) → St i → Ω → ℕ) (τ : (i : ι) → St i → ℕ → Ω → ℝ)
    (W : H → Sit ι St → ℝ) (ix : Σ i, St i) (up : Sit ι St) (σ : ℝ) : ℝ :=
  ∫ ω, Hy.drawLow m n τ W ix up ω σ ∂μ

/-- What a stay adds on average.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `n`, `τ`: the numbers and the times of the events (implicit)
* `ℓ`, `hℓ`, `hm`: the lengths of the stays, not negative (the first one implicit)
* `lam`, `hr`: the events come at the rate `lam` during every stay (the first one implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)

The result has three parts: what the stay adds has a mean, its value, and the mean lack of power at
a time of the stay, weighted, has an integral over the stay. -/
theorem integral_tickStay (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual)
    {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) {lam : ℝ}
    (hr : ∀ i x, ComesAtRate μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 0 ≤ W h s) {i : ι} {x : St i} {up : Sit ι St}
    (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false) :
    Integrable (fun ω => Hy.tickStay (fun i x => n i x ω)
        (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) m.ωr
        (Hy.leftLow m (fun i x => n i x ω)
          (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) W) (⟨i, x⟩ :: up)) μ ∧
      ∫ ω, Hy.tickStay (fun i x => n i x ω)
        (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) m.ωr
        (Hy.leftLow m (fun i x => n i x ω)
          (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) W) (⟨i, x⟩ :: up) ∂μ =
        ∫ σ in (0 : ℝ)..ℓ i x, expFactor m.ωr σ * Hy.meanLow m μ n τ W ⟨i, x⟩ up σ ∧
      IntervalIntegrable (fun σ => expFactor m.ωr σ * Hy.meanLow m μ n τ W ⟨i, x⟩ up σ) volume 0
        (ℓ i x) := by
  have hae := tickStay_draw hs hu hℓ hm (up := up) (hr i x) W hx
  obtain ⟨h1, h2⟩ := drawLow_mem (up := up) hl hs hu (fun i x => (hr i x).number)
    (fun i x => (hr i x).time) hW hh hx
  have hE : Integrable (expFactor m.ωr) (volume.restrict (Set.Ioc 0 (ℓ i x))) :=
    (continuous_expFactor m.ωr).integrableOn_Ioc
  have hE2 : Integrable (fun p : Ω × ℝ => expFactor m.ωr p.2)
      (μ.prod (volume.restrict (Set.Ioc 0 (ℓ i x)))) := by
    have := (integrable_const (μ := μ) (1 : ℝ)).mul_prod hE
    simpa only [one_mul] using this
  have hF : Integrable (Function.uncurry fun (ω : Ω) (σ : ℝ) =>
      expFactor m.ωr σ * Hy.drawLow m n τ W ⟨i, x⟩ up ω σ)
        (μ.prod (volume.restrict (Set.Ioc 0 (ℓ i x)))) :=
    hE2.mul_bdd h1.aestronglyMeasurable (Eventually.of_forall h2)
  have e : ∀ f : ℝ → ℝ, ∫ σ in (0 : ℝ)..ℓ i x, f σ = ∫ σ in Set.Ioc 0 (ℓ i x), f σ := fun f =>
    intervalIntegral.integral_of_le (hℓ i x)
  have hpull : ∀ σ, ∫ ω, expFactor m.ωr σ * Hy.drawLow m n τ W ⟨i, x⟩ up ω σ ∂μ =
      expFactor m.ωr σ * Hy.meanLow m μ n τ W ⟨i, x⟩ up σ := fun σ => integral_const_mul _ _
  refine ⟨hF.integral_prod_left.congr (hae.mono fun ω hω => (e _).symm.trans hω.symm), ?_, ?_⟩
  · rw [integral_congr_ae hae]
    simp only [e]
    rw [integral_integral_swap hF]
    simp only [hpull]
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hℓ i x)]
    refine hF.integral_prod_right.congr (Eventually.of_forall fun σ => ?_)
    exact hpull σ

/-- **The mean count of powerlessness** over all models that record the events is the count with the
mean lack of power at every time of a stay.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `N`, `n`, `τ`, `hN`: the numbers of the events, at most `N`, and their times (the first three
  implicit)
* `ℓ`, `hℓ`, `hm`: the lengths of the stays, not negative (the first one implicit)
* `lam`, `hr`: the events come at the rate `lam` during every stay (the first one implicit)
* `W`, `hW`: the counts at the edge, at least 1 (the first one implicit)
* `VLbar`: the powerlessness at the edge
* `s`: the situation

The result has two parts: the count has a mean, and its value. -/
theorem integral_drawVL (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    {N : Ω → ℕ} (hN : ∀ i x ω, n i x ω ≤ N ω) {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) {lam : ℝ}
    (hr : ∀ i x, ComesAtRate μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 1 ≤ W h s) (VLbar : Sit ι St → ℝ) (s : Sit ι St) :
    Integrable (Hy.drawVL m N n τ W VLbar s) μ ∧ ∫ ω, Hy.drawVL m N n τ W VLbar s ω ∂μ =
      Hy.stayLow (fun s => match s with
        | [] => 0
        | ix :: up => ∫ σ in (0 : ℝ)..ℓ ix.1 ix.2,
            expFactor m.ωr σ * Hy.meanLow m μ n τ W ix up σ) (expFactor m.ωr) VLbar s := by
  have hW0 : ∀ h s, 0 ≤ W h s := fun h s => zero_le_one.trans (hW h s)
  have e : Hy.drawVL m N n τ W VLbar s = fun ω => Hy.stayLow (Hy.tickStay (fun i x => n i x ω)
      (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) m.ωr (Hy.leftLow m (fun i x => n i x ω)
        (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) W)) (expFactor m.ωr) VLbar s :=
    funext fun ω => metricVL_ticks hl hs hf hu.hp (fun i x => hN i x ω) (fun _ _ => rfl) hW VLbar s
  rw [e]
  obtain ⟨h1, h2⟩ := integral_stayLow hl hf (expFactor m.ωr) VLbar (μ := μ)
    (w := fun ω => Hy.tickStay (fun i x => n i x ω)
      (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) m.ωr (Hy.leftLow m (fun i x => n i x ω)
        (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) W)) (fun s hh he => by
          rcases s with _ | ⟨⟨i, x⟩, up⟩
          · exact absurd he (by simp [atEdge])
          · exact (integral_tickStay hl hs hu hℓ hm hr hW0 hh he).1) s
  refine ⟨h1, h2.trans ?_⟩
  refine congrFun (stayLow_congr hl hf (fun s hh he => ?_) (expFactor m.ωr) VLbar) s
  rcases s with _ | ⟨⟨i, x⟩, up⟩
  · exact absurd he (by simp [atEdge])
  · exact (integral_tickStay hl hs hu hℓ hm hr hW0 hh he).2.1

omit [Fintype H] [Nonempty H] in
/-- **The mean of the count at the beginning of a stay** is the count for the rate of the events.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy and the parameters of the metric (implicit)
* `hl`: the hierarchy is lawful
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `n`, `τ`: the numbers and the times of the events (implicit)
* `ℓ`, `hℓ`: the lengths of the stays, not negative (the first one implicit)
* `lam`, `hlam`, `hr`: the events come at the rate `lam`, not negative, during every stay (the first
  one implicit)
* `W`: the counts at the edge
* `h`: the player
* `s`: the situation

The result has two parts: the count has a mean, and its value. -/
theorem integral_recordCount (hl : Hy.Lawful) {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x)
    {lam : ℝ} (hlam : 0 ≤ lam) (hr : ∀ i x, ComesAtRate μ (n i x) (τ i x) lam (ℓ i x))
    (W : H → Sit ι St → ℝ) (h : H) (s : Sit ι St) :
    Integrable (fun ω => Hy.recordCount m (fun i x => n i x ω)
        (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) W h s) μ ∧
      ∫ ω, Hy.recordCount m (fun i x => n i x ω)
        (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) W h s ∂μ =
          Hy.rateCount m ℓ 1 lam W h s := by
  have h1 := fun i x => (hr i x).integral hlam (hℓ i x) (m.ζ * m.ωH)
  obtain ⟨h2, h3⟩ := integral_stayCount hl (termReal m.ζ) m.p₀ (expFactor m.ωH) W h (μ := μ)
    (u := fun ω i x => 1 + ∑ k ∈ Finset.range (n i x ω), expFactor (m.ζ * m.ωH) (τ i x k ω))
    (fun i x => (integrable_const _).add (h1 i x).1) s
  have e : ∀ ω, Hy.recordCount m (fun i x => n i x ω)
      (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) W h s =
      Hy.stayCount (termReal m.ζ) m.p₀ (expFactor m.ωH) (fun i x =>
        1 + ∑ k ∈ Finset.range (n i x ω), expFactor (m.ζ * m.ωH) (τ i x k ω)) W h s := fun ω => by
    unfold recordCount
    simp only [sum_sortedTimes _ _ (expFactor (m.ζ * m.ωH))]
  simp only [e]
  refine ⟨h2, h3.trans ?_⟩
  unfold rateCount
  congr 1
  funext i x
  rw [integral_add (integrable_const _) (h1 i x).1, (h1 i x).2, integral_const, probReal_univ,
    one_smul]

/-- **At every time of a stay the mean lack of power is at least the lack of power of the mean
count.**

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hu`: the hierarchy is lawful and sound, and the parameters have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `n`, `τ`: the numbers and the times of the events (implicit)
* `ℓ`, `hℓ`: the lengths of the stays, not negative (the first one implicit)
* `lam`, `hlam`, `hr`: the events come at the rate `lam`, not negative, during every stay (the first
  one implicit)
* `W`, `hW`: the counts at the edge, not negative (the first one implicit)
* `i`, `x`, `up`, `hh`, `hx`: a situation where one can stay (the first three implicit)
* `σ`, `hσ`: a time of the stay (the first one implicit)

The result is an inequality. -/
theorem rateLow_le_meanLow (hl : Hy.Lawful) (hs : Hy.Sound) (hu : m.Usual)
    {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x) {lam : ℝ} (hlam : 0 ≤ lam)
    (hr : ∀ i x, ComesAtRate μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 0 ≤ W h s) {i : ι} {x : St i} {up : Sit ι St}
    (hh : Hy.hand (⟨i, x⟩ :: up) = none) (hx : (Hy.model i).terminal x = false) {σ : ℝ}
    (hσ : σ ∈ Set.Icc 0 (ℓ i x)) :
    Hy.rateLow m ℓ 1 lam W (⟨i, x⟩ :: up) σ ≤ Hy.meanLow m μ n τ W ⟨i, x⟩ up σ := by
  have hn := fun i x => (hr i x).number
  have hτ := fun i x => (hr i x).time
  have hρ : 0 ≤ m.ζ * m.ωH := mul_nonneg hu.hζ.le hu.hH
  have hc := (continuous_expFactor (m.ζ * m.ωH)).measurable
  -- what would be left if the last event had just come
  set V : Ω → H → ℝ := fun ω h => Hy.recordCount m (fun i x => n i x ω)
    (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) W h (⟨i, x⟩ :: up) with hVdef
  set S : Ω → ℝ := fun ω => ∑ k ∈ Finset.range (n i x ω),
    if τ i x k ω ≤ σ then expFactor (m.ζ * m.ωH) (τ i x k ω) else 0 with hSdef
  set Z : Ω → H → ℝ := fun ω h => 1 + expFactor (m.ζ * m.ωH) (-σ) * (V ω h - 1 - S ω) with hZdef
  have hS1 : Measurable S := measurable_sum_events (hn i x) fun k => Measurable.ite
    (measurableSet_le (hτ i x k) measurable_const) (hc.comp (hτ i x k)) measurable_const
  have hrest : ∀ ω h, 0 ≤ V ω h - 1 - S ω := fun ω h => by
    obtain ⟨h1, h2⟩ := metricV_le_rest hl hs hu (fun i x => n i x ω)
      (fun i x => sortedTimes (n i x ω) fun k => τ i x k ω) hW h hh hx le_rfl
    rw [sum_sortedTimes _ _ (expFactor (m.ζ * m.ωH))] at h2
    have h3 : S ω ≤ ∑ k ∈ Finset.range (n i x ω), expFactor (m.ζ * m.ωH) (τ i x k ω) :=
      Finset.sum_le_sum fun k _ => by
        split_ifs
        exacts [le_rfl, (expFactor_pos _ _).le]
    linarith
  have hZ1 : ∀ ω h, 1 ≤ Z ω h := fun ω h =>
    le_add_of_nonneg_right (mul_nonneg (expFactor_pos _ _).le (hrest ω h))
  obtain ⟨hZm, hZb⟩ := lowWeight_mem (V := Z) hu.hζ hu.hξ hu.hη hs.humans_pos (fun h =>
    measurable_const.add (measurable_const.mul (((measurable_recordCount hl hn hτ W h _).sub
      measurable_const).sub hS1))) hZ1
  have hZi : Integrable (fun ω => lowWeight m.ζ m.ξ m.η Hy.humans (Z ω)) μ :=
    Integrable.of_bound hZm.aestronglyMeasurable _ (Eventually.of_forall hZb)
  -- its mean
  have hV := fun h => integral_recordCount (m := m) hl hℓ hlam hr W h (⟨i, x⟩ :: up)
  have hS := (hr i x).integral_upTo hlam (m.ζ * m.ωH) hσ
  have hi : ∀ h, Integrable (fun ω => Z ω h) μ := fun h => (integrable_const _).add
    ((((hV h).1.sub (integrable_const _)).sub hS.1).const_mul _)
  have hmean : ∀ h, ∫ ω, Z ω h ∂μ = 1 + expFactor (m.ζ * m.ωH) (-σ) *
      (Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up) - 1 - lam * stayLen (m.ζ * m.ωH) σ) := fun h => by
    have h0 : Integrable (fun ω => V ω h) μ := (hV h).1
    have h1 : Integrable (fun ω => V ω h - 1) μ := h0.sub (integrable_const _)
    have h2 : Integrable S μ := hS.1
    have h3 : Integrable (fun ω => expFactor (m.ζ * m.ωH) (-σ) * (V ω h - 1 - S ω)) μ :=
      (h1.sub h2).const_mul _
    have e1 : ∫ ω, V ω h ∂μ = Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up) := (hV h).2
    have e2 : ∫ ω, S ω ∂μ = lam * stayLen (m.ζ * m.ωH) σ := hS.2
    show ∫ ω, (1 + expFactor (m.ζ * m.ωH) (-σ) * (V ω h - 1 - S ω)) ∂μ = _
    rw [integral_add (integrable_const _) h3, integral_const_mul, integral_sub h1 h2,
      integral_sub h0 (integrable_const _), e1, e2, integral_const, probReal_univ, one_smul]
  have hge : ∀ h, 1 ≤ 1 + expFactor (m.ζ * m.ωH) (-σ) *
      (Hy.rateCount m ℓ 1 lam W h (⟨i, x⟩ :: up) - 1 - lam * stayLen (m.ζ * m.ωH) σ) := fun h => by
    rw [← hmean h]
    have := integral_mono (μ := μ) (integrable_const (1 : ℝ)) (hi h) fun ω => hZ1 ω h
    rwa [integral_const, probReal_univ, one_smul] at this
  refine (lowWeight_le_mean hu.hζ hu.hξ hu.hη hs.humans_pos (fun h => one_pos.trans_le (hge h))
    (Eventually.of_forall fun ω h => one_pos.trans_le (hZ1 ω h)) hi (fun h => (hmean h).le)
      hZi).trans ?_
  -- between two events power is held, so it is lower than this
  obtain ⟨h1, h2⟩ := drawLow_mem (up := up) hl hs hu hn hτ hW hh hx
  have hD : Integrable (fun ω => Hy.drawLow m n τ W ⟨i, x⟩ up ω σ) μ :=
    Integrable.of_bound (h1.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable _
      (Eventually.of_forall fun ω => h2 (ω, σ))
  refine integral_mono_ae hZi hD ?_
  filter_upwards [(hr i x).mem] with ω hω
  have h0 : ∀ k < n i x ω, 0 ≤ τ i x k ω := fun k hk => (hω k hk).1
  have hleft : ∀ h, leftAfter (m.ζ * m.ωH) (sortedTimes (n i x ω) fun k => τ i x k ω) (V ω h)
      (min (upTo (n i x ω) (sortedTimes (n i x ω) fun k => τ i x k ω) σ) (n i x ω)) =
        1 + expFactor (m.ζ * m.ωH) (-sortedTimes (n i x ω) (fun k => τ i x k ω)
          (upTo (n i x ω) (sortedTimes (n i x ω) fun k => τ i x k ω) σ)) * (V ω h - 1 - S ω) :=
    fun h => by
      rw [min_eq_left (upTo_le _ _ _), leftAfter_eq _ rfl, sum_upTo_sortedTimes h0]
  show lowWeight m.ζ m.ξ m.η Hy.humans (Z ω) ≤ lowWeight m.ζ m.ξ m.η Hy.humans fun h =>
    leftAfter (m.ζ * m.ωH) (sortedTimes (n i x ω) fun k => τ i x k ω) (V ω h)
      (min (upTo (n i x ω) (sortedTimes (n i x ω) fun k => τ i x k ω) σ) (n i x ω))
  refine lowWeight_anti hu.hζ hu.hξ hu.hη (fun h => (hs.humans_pos h).le) (fun h => ?_) fun h => ?_
  · rw [hleft]
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (expFactor_pos _ _).le (hrest ω h))
  · rw [hleft]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (hrest ω h))
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
      (neg_le_neg (sortedTimes_upTo_le h0 hσ.1)) hρ))

/-- **The formula with the mean count finds at most as much powerlessness as the mean over all
models that record the events.**

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `N`, `n`, `τ`, `hN`: the numbers of the events, at most `N`, and their times (the first three
  implicit)
* `ℓ`, `hℓ`, `hm`: the lengths of the stays, not negative (the first one implicit)
* `lam`, `hlam`, `hr`: the events come at the rate `lam`, not negative, during every stay (the first
  one implicit)
* `W`, `hW`: the counts at the edge, at least 1 (the first one implicit)
* `VLbar`: the powerlessness at the edge
* `s`: the situation

The result has two parts: the count of powerlessness of the draws has a mean, and the inequality. -/
theorem rateVL_le_mean (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    {N : Ω → ℕ} (hN : ∀ i x ω, n i x ω ≤ N ω) {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) {lam : ℝ} (hlam : 0 ≤ lam)
    (hr : ∀ i x, ComesAtRate μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 1 ≤ W h s) (VLbar : Sit ι St → ℝ) (s : Sit ι St) :
    Integrable (Hy.drawVL m N n τ W VLbar s) μ ∧
      Hy.rateVL m ℓ 1 lam W VLbar s ≤ ∫ ω, Hy.drawVL m N n τ W VLbar s ω ∂μ := by
  have hW0 : ∀ h s, 0 ≤ W h s := fun h s => zero_le_one.trans (hW h s)
  obtain ⟨h1, h2⟩ := integral_drawVL hl hs hf hu hN hℓ hm hr hW VLbar s
  refine ⟨h1, ?_⟩
  rw [h2]
  refine stayLow_mono hl hs hf (fun s hh he => ?_) (fun d => (expFactor_pos _ d).le)
    (fun _ => le_rfl) s
  rcases s with _ | ⟨⟨i, x⟩, up⟩
  · exact absurd he (by simp [atEdge])
  · have hle : ∀ σ ∈ Set.Icc 0 (ℓ i x), expFactor m.ωr σ * Hy.rateLow m ℓ 1 lam W (⟨i, x⟩ :: up) σ ≤
        expFactor m.ωr σ * Hy.meanLow m μ n τ W ⟨i, x⟩ up σ := fun σ hσ =>
      mul_le_mul_of_nonneg_left (rateLow_le_meanLow hl hs hu hℓ hlam hr hW0 hh he hσ)
        (expFactor_pos _ _).le
    exact intervalIntegral.integral_mono_on (hℓ i x)
      (intervalIntegrable_rateLow hl hs hu hℓ one_pos hlam hW0 hh he).1
      (integral_tickStay hl hs hu hℓ hm hr hW0 hh he).2.2 hle

/-- **On average whoever records the events finds at most as much powerlessness as the coarse
model.**

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `N`, `n`, `τ`, `hN`, `ℓ`, `hℓ`, `hm`, `lam`, `hr`, `W`, `hW`: the events, the lengths of the
  stays, the rate and the counts at the edge, as in `rateVL_le_mean` (those without `h` implicit)
* `VLbar`: the powerlessness at the edge
* `s`: the situation

The result is an inequality. -/
theorem mean_le_metricVL (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    {N : Ω → ℕ} (hN : ∀ i x ω, n i x ω ≤ N ω) {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) {lam : ℝ}
    (hr : ∀ i x, ComesAtRate μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 1 ≤ W h s) (VLbar : Sit ι St → ℝ) (s : Sit ι St) :
    ∫ ω, Hy.drawVL m N n τ W VLbar s ω ∂μ ≤ Hy.metricVL m W VLbar s := by
  have hW0 : ∀ h s, 0 ≤ W h s := fun h s => zero_le_one.trans (hW h s)
  rw [(integral_drawVL hl hs hf hu hN hℓ hm hr hW VLbar s).2, metricVL_eq hl hs hu.hp.le hW,
    lowCount_eq_stayLow]
  refine stayLow_mono hl hs hf (fun s hh he => ?_) (fun d => (expFactor_pos _ d).le)
    (fun _ => le_rfl) s
  rcases s with _ | ⟨⟨i, x⟩, up⟩
  · exact absurd he (by simp [atEdge])
  · obtain ⟨h1, h2, -⟩ := integral_tickStay hl hs hu hℓ hm hr hW0 hh he
    refine h2.symm.le.trans ((integral_mono_ae h1 (integrable_const _) ?_).trans_eq
      ((integral_const _).trans (by rw [probReal_univ, one_smul])))
    filter_upwards [(hr i x).mem] with ω hω
    exact (tickStay_mem hl hs hu hW hh he rfl
      (fun k hk => sortedTimes_le_succ (fun k hk => (hω k hk).1) hk) fun y hy =>
        (sortedTimes_le (hℓ i x) (fun k hk => (hω k hk).2) _ le_rfl).trans_eq
          (hm i x he y hy).symm).2

/-- **The mean lies between the coarse model and the formula with the mean count**: the mean over
all models that record the events, taken as the metric takes means, before the logarithm, finds at
least as much long-term power as the coarse model, and at most as much as the formula.

* `H`, `[Fintype H]`, `[Nonempty H]`, `A`, `Ar`, `ι`, `St`, `Hy`, `m`: the hierarchy, with finitely
  many players, at least one, and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`, `hu`: the hierarchy is lawful, sound and has the flow law, and the parameters
  have the usual signs
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `N`, `n`, `τ`, `hN`, `ℓ`, `hℓ`, `hm`, `lam`, `hlam`, `hr`, `W`, `hW`: the events, the lengths of
  the stays, the rate and the counts at the edge, as in `rateVL_le_mean` (those without `h`
  implicit)
* `VLbar`, `hb`: the powerlessness at the edge, positive (the first one implicit)
* `s`: the situation

The result has two parts, the two inequalities. -/
theorem levelL_mean_mem (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) (hu : m.Usual)
    {N : Ω → ℕ} (hN : ∀ i x ω, n i x ω ≤ N ω) {ℓ : (i : ι) → St i → ℝ} (hℓ : ∀ i x, 0 ≤ ℓ i x)
    (hm : ∀ i x, (Hy.model i).terminal x = false →
      ∀ y ∈ ((Hy.model i).moveLaw x).support, y.1 = ℓ i x) {lam : ℝ} (hlam : 0 ≤ lam)
    (hr : ∀ i x, ComesAtRate μ (n i x) (τ i x) lam (ℓ i x)) {W : H → Sit ι St → ℝ}
    (hW : ∀ h s, 1 ≤ W h s) {VLbar : Sit ι St → ℝ} (hb : ∀ s, 0 < VLbar s) (s : Sit ι St) :
    Hy.metricL m W VLbar s ≤ levelL m.η (∫ ω, Hy.drawVL m N n τ W VLbar s ω ∂μ) ∧
      levelL m.η (∫ ω, Hy.drawVL m N n τ W VLbar s ω ∂μ) ≤ Hy.rateL m ℓ 1 lam W VLbar s := by
  have h1 := rateVL_pos hl hs hf hu hℓ one_pos hlam (fun h s => zero_le_one.trans (hW h s)) hb s
  have h2 := (rateVL_le_mean hl hs hf hu hN hℓ hm hlam hr hW VLbar s).2
  exact ⟨levelL_anti hu.hη (h1.trans_le h2)
    (mean_le_metricVL hl hs hf hu hN hℓ hm hr hW VLbar s), levelL_anti hu.hη h1 h2⟩

end Drawn

end Hierarchy

end SafeAgents
