import Trial.Power.StayLength

/-!
# Many events in a stay, evenly spread in the limit

A model that records more and more events during a stay of the length `ℓ`: the `j`-th one records
`n j` events at the times `t j 1 ≤ … ≤ t j (n j)`. Nothing is random here; `EventSpreadRandom.lean`
shows that independent evenly spread times have the property below for almost every draw.

* `EvenlySpread`: up to every time `τ` in the stay about `λⱼ τ` events are recorded, that is, the
  number divided by `λⱼ` tends to `τ`.
* `upTo n t τ`, the number of events up to `τ`, is also the number of the last one (`lt_upTo_iff`).
* **Discounted numbers** (`EvenlySpread.tendsto_sum`): the sum of `e^(−ρ tₖ)` over the events up to
  `τ`, divided by `λⱼ`, tends to `∫₀^τ e^(−ρ s) ds`.
* **The last event before a time** comes near to this time (`EvenlySpread.tendsto_last`).
* `integral_steps`: a sum over the parts of a stay as an integral over the stay.
-/

open MeasureTheory Filter Topology

namespace SafeAgents

/-- The number of events up to a time.

* `n`, `t`: the number of all events, and their times (the time with the number 0 is no event)
* `τ`: the time

The result is a natural number. -/
noncomputable def upTo (n : ℕ) (t : ℕ → ℝ) (τ : ℝ) : ℕ :=
  ((Finset.range n).filter fun k => t (k + 1) ≤ τ).card

section UpTo

variable {n : ℕ} {t : ℕ → ℝ}

/-- The events up to a time are the first ones, if the times are in order.

* `n`, `t`: the events (implicit)
* `hm`: the times are in order
* `τ`: the time
* `k`: a number

The result is an equivalence. -/
theorem lt_upTo_iff (hm : ∀ k < n, t k ≤ t (k + 1)) (τ : ℝ) (k : ℕ) :
    k < upTo n t τ ↔ k < n ∧ t (k + 1) ≤ τ := by
  have hmono : ∀ a b, a ≤ b → b ≤ n → t a ≤ t b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ b _ ih => exact fun hb => (ih (by omega)).trans (hm b (by omega))
  constructor
  · intro hk
    by_contra hne
    have hsub : ((Finset.range n).filter fun k => t (k + 1) ≤ τ) ⊆ Finset.range k := fun m hm' => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm'
      have h1' := Finset.mem_range.1 h1
      refine Finset.mem_range.2 (lt_of_not_ge fun hkm => hne ⟨by omega, ?_⟩)
      exact (hmono (k + 1) (m + 1) (by omega) (by omega)).trans h2
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    exact absurd hk (not_lt.2 this)
  · rintro ⟨h1, h2⟩
    have hsub : Finset.range (k + 1) ⊆ (Finset.range n).filter fun k => t (k + 1) ≤ τ :=
      fun m hm' => by
        have h3 := Finset.mem_range.1 hm'
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
          (hmono (m + 1) (k + 1) (by omega) (by omega)).trans h2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    exact this

/-- It is at most the number of all events.

* `n`, `t`, `τ`: as in `upTo`

The result is an inequality. -/
theorem upTo_le (n : ℕ) (t : ℕ → ℝ) (τ : ℝ) : upTo n t τ ≤ n :=
  (Finset.card_filter_le _ _).trans (Finset.card_range n).le

/-- It grows with the time.

* `n`, `t`: the events
* `σ`, `τ`, `h`: the two times (the first two implicit)

The result is an inequality. -/
theorem upTo_mono (n : ℕ) (t : ℕ → ℝ) {σ τ : ℝ} (h : σ ≤ τ) : upTo n t σ ≤ upTo n t τ :=
  Finset.card_le_card fun _ hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨h1, h2.trans h⟩

/-- It is a sum over all events.

* `n`, `t`, `τ`: as in `upTo`

The result is an equality of real numbers. -/
theorem upTo_eq_sum (n : ℕ) (t : ℕ → ℝ) (τ : ℝ) :
    (upTo n t τ : ℝ) = ∑ k ∈ Finset.range n, if t (k + 1) ≤ τ then (1 : ℝ) else 0 := by
  rw [upTo, Finset.card_filter]
  push_cast
  rfl

/-- It is measurable in the time.

* `n`, `t`: the events

The result is `Measurable (upTo n t)`. -/
theorem measurable_upTo (n : ℕ) (t : ℕ → ℝ) : Measurable (upTo n t) := by
  unfold upTo
  simp only [Finset.card_filter]
  exact Finset.measurable_fun_sum _ fun k _ =>
    Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
      measurable_const

/-- **The discounted number of events by parts**: each event counts what the discount still loses
until `τ`, plus the discount at `τ`.

* `n`, `t`: the events (implicit)
* `h0`: none is before the beginning
* `ρ`: the rate
* `τ`, `hτ`: the time, not negative (the first one implicit)

The result is an equality. -/
theorem sum_upTo (h0 : ∀ k < n, 0 ≤ t (k + 1)) (ρ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∑ k ∈ Finset.range n, (if t (k + 1) ≤ τ then expFactor ρ (t (k + 1)) else 0) =
      expFactor ρ τ * upTo n t τ + ρ * ∫ s in (0 : ℝ)..τ, expFactor ρ s * upTo n t s := by
  have hc : Continuous (expFactor ρ) := continuous_expFactor ρ
  have hint : ∀ a : ℝ,
      IntervalIntegrable (fun s => if a ≤ s then expFactor ρ s else 0) volume 0 τ :=
    fun a => by
      refine ((hc.intervalIntegrable 0 τ).mono_fun ?_ ?_)
      · exact (Measurable.ite (measurableSet_le measurable_const measurable_id) hc.measurable
          measurable_const).aestronglyMeasurable
      · refine Eventually.of_forall fun s => ?_
        dsimp only
        split_ifs
        · exact le_rfl
        · rw [norm_zero]
          exact norm_nonneg _
  have hone : ∀ a : ℝ, 0 ≤ a → (if a ≤ τ then expFactor ρ a else 0) =
      expFactor ρ τ * (if a ≤ τ then 1 else 0) +
        ρ * ∫ s in (0 : ℝ)..τ, if a ≤ s then expFactor ρ s else 0 := fun a ha => by
    split_ifs with h
    · have e1 : ∫ s in (0 : ℝ)..τ, (if a ≤ s then expFactor ρ s else 0) =
          ∫ s in a..τ, expFactor ρ s := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (b := a)
          ((hint a).mono_set (by
            rw [Set.uIcc_of_le ha, Set.uIcc_of_le hτ]; exact Set.Icc_subset_Icc le_rfl h))
          ((hint a).mono_set (by
            rw [Set.uIcc_of_le h, Set.uIcc_of_le hτ]; exact Set.Icc_subset_Icc ha le_rfl))]
        have z : ∫ s in (0 : ℝ)..a, (if a ≤ s then expFactor ρ s else 0) = 0 := by
          rw [intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
          exact ite_eq_right (not_le.2 hs.2)
        rw [z, zero_add]
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le h] at hs
        exact ite_eq_left hs.1
      rw [e1]
      have hd : ∀ s ∈ Set.uIcc a τ, HasDerivAt (fun s => -expFactor ρ s) (ρ * expFactor ρ s) s :=
        fun s _ => by
          unfold expFactor
          have h1 : HasDerivAt (fun s : ℝ => -(ρ * s)) (-(ρ * 1)) s :=
            ((hasDerivAt_id s).const_mul ρ).neg
          convert h1.exp.neg using 1
          ring
      have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hc.const_smul ρ).intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul] at h2
      rw [h2]
      ring
    · have z : ∫ s in (0 : ℝ)..τ, (if a ≤ s then expFactor ρ s else 0) = 0 := by
        rw [intervalIntegral.integral_of_le hτ]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        exact ite_eq_right (not_le.2 (hs.2.trans_lt (not_le.1 h)))
      rw [z]
      ring
  rw [Finset.sum_congr rfl fun k hk => hone (t (k + 1)) (h0 k (Finset.mem_range.1 hk)),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← upTo_eq_sum,
    ← intervalIntegral.integral_finsetSum fun k _ => hint (t (k + 1))]
  congr 2
  refine intervalIntegral.integral_congr fun s _ => ?_
  rw [upTo_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

/-- **A sum over the parts of a stay is an integral over the stay**: in the part after the `k`-th
event, `k` events have come.

* `n`, `t`: the events (implicit)
* `ht`, `hm`: the times begin at 0 and are in order
* `ℓ`, `hℓ`: the length of the stay, not before the last event (the first one implicit)
* `f`, `hf`: a continuous function of the time (the first one implicit)
* `g`: a value for each number of events

The result is an equality. -/
theorem integral_steps (ht : t 0 = 0) (hm : ∀ k < n, t k ≤ t (k + 1)) {ℓ : ℝ} (hℓ : t n ≤ ℓ)
    {f : ℝ → ℝ} (hf : Continuous f) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range n, g k * (∫ s in t k..t (k + 1), f s) + g n * ∫ s in t n..ℓ, f s =
      ∫ s in (0 : ℝ)..ℓ, f s * g (upTo n t s) := by
  have hval : ∀ k ≤ n, ∀ s, t k ≤ s → (k < n → s < t (k + 1)) → upTo n t s = k :=
    fun k hk s h1 h2 => by
      refine le_antisymm (not_lt.1 fun h => ?_) ?_
      · obtain ⟨h3, h4⟩ := (lt_upTo_iff hm s k).1 h
        exact absurd h4 (not_le.2 (h2 h3))
      · cases k with
        | zero => exact Nat.zero_le _
        | succ k => exact (lt_upTo_iff hm s k).2 ⟨by omega, h1⟩
  have hpart : ∀ k ≤ n, ∀ b, t k ≤ b → (k < n → b ≤ t (k + 1)) →
      ∀ᵐ s, s ∈ Set.uIoc (t k) b → f s * g (upTo n t s) = g k * f s := fun k hk b hb h2 => by
    have hne : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with s hs hmem
    rw [Set.uIoc_of_le hb] at hmem
    rw [hval k hk s hmem.1.le fun h => lt_of_lt_of_le (lt_of_le_of_ne hmem.2 hs) (h2 h), mul_comm]
  have hint : ∀ k ≤ n, ∀ b, t k ≤ b → (k < n → b ≤ t (k + 1)) →
      IntervalIntegrable (fun s => f s * g (upTo n t s)) volume (t k) b := fun k hk b hb h2 =>
    ((hf.const_smul (g k)).intervalIntegrable _ _).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).2 ((hpart k hk b hb h2).mono fun s hs hmem =>
        (hs hmem).symm))
  have h1 : ∀ k ∈ Finset.range n, g k * (∫ s in t k..t (k + 1), f s) =
      ∫ s in t k..t (k + 1), f s * g (upTo n t s) := fun k hk => by
    have hk' := Finset.mem_range.1 hk
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_congr_ae
      (hpart k hk'.le _ (hm k hk') fun _ => le_rfl)).symm
  have h2 : g n * (∫ s in t n..ℓ, f s) = ∫ s in t n..ℓ, f s * g (upTo n t s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_congr_ae
      (hpart n le_rfl _ hℓ fun h => absurd h (lt_irrefl _))).symm
  have hint' : ∀ k < n, IntervalIntegrable (fun s => f s * g (upTo n t s)) volume (t k)
      (t (k + 1)) := fun k hk => hint k hk.le _ (hm k hk) fun _ => le_rfl
  rw [Finset.sum_congr rfl h1, h2, intervalIntegral.sum_integral_adjacent_intervals hint', ht]
  refine intervalIntegral.integral_add_adjacent_intervals ?_
    (hint n le_rfl _ hℓ fun h => absurd h (lt_irrefl _))
  have := IntervalIntegrable.trans_iterate hint'
  rwa [ht] at this

end UpTo

/-- **Events that are evenly spread in the limit**: a sequence of ever denser records of a stay.

* `I`, `l`: the records and the filter that says "in the limit" (the first one implicit)
* `lam`: the rate of each record
* `n`, `t`: the number of the events of each record, and their times
* `ℓ`: the length of the stay

The result is a proposition. -/
structure EvenlySpread {I : Type*} (l : Filter I) (lam : I → ℝ) (n : I → ℕ) (t : I → ℕ → ℝ)
    (ℓ : ℝ) : Prop where
  /-- the times begin at 0 -/
  zero : ∀ j, t j 0 = 0
  /-- the times are in order -/
  mono : ∀ j, ∀ k < n j, t j k ≤ t j (k + 1)
  /-- the last event is not after the end of the stay -/
  last : ∀ j, t j (n j) ≤ ℓ
  /-- up to each time, the number of events divided by the rate tends to this time -/
  number : ∀ τ, 0 ≤ τ → τ ≤ ℓ → Tendsto (fun j => (upTo (n j) (t j) τ : ℝ) / lam j) l (𝓝 τ)

namespace EvenlySpread

variable {I : Type*} {l : Filter I} {lam : I → ℝ} {n : I → ℕ} {t : I → ℕ → ℝ} {ℓ : ℝ}

/-- No event is before the beginning.

* `I`, `l`, `lam`, `n`, `t`, `ℓ`: the records (implicit)
* `h`: they are evenly spread
* `j`, `k`, `hk`: a record and one of its events

The result is an inequality. -/
theorem nonneg (h : EvenlySpread l lam n t ℓ) (j : I) (k : ℕ) (hk : k ≤ n j) : 0 ≤ t j k := by
  induction k with
  | zero => exact (h.zero j).ge
  | succ k ih => exact (ih (by omega)).trans (h.mono j k (by omega))

/-- **The discounted number of events up to a time**, divided by the rate, tends to the discounted
length of the time.

* `I`, `l`, `[l.IsCountablyGenerated]`, `lam`, `n`, `t`, `ℓ`: the records (implicit)
* `h`: they are evenly spread
* `hlam`: the rates are positive in the end
* `ρ`: the rate of the discount
* `τ`, `hτ`, `hτ'`: a time in the stay (the first one implicit)

The result is a limit. -/
theorem tendsto_sum [l.IsCountablyGenerated] (h : EvenlySpread l lam n t ℓ)
    (hlam : ∀ᶠ j in l, 0 < lam j) (ρ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ ℓ) :
    Tendsto (fun j => (∑ k ∈ Finset.range (n j), if t j (k + 1) ≤ τ then
      expFactor ρ (t j (k + 1)) else 0) / lam j) l (𝓝 (stayLen ρ τ)) := by
  have hc : Continuous (expFactor ρ) := continuous_expFactor ρ
  have e : ∀ j, (∑ k ∈ Finset.range (n j), if t j (k + 1) ≤ τ then
      expFactor ρ (t j (k + 1)) else 0) / lam j = expFactor ρ τ * (upTo (n j) (t j) τ / lam j) +
        ρ * ∫ s in (0 : ℝ)..τ, expFactor ρ s * (upTo (n j) (t j) s / lam j) := fun j => by
    rw [sum_upTo (fun k hk => h.nonneg j (k + 1) (by omega)) ρ hτ, add_div, mul_div_assoc,
      mul_div_assoc, ← intervalIntegral.integral_div]
    simp only [mul_div_assoc]
  have hlim : Tendsto (fun j => ∫ s in (0 : ℝ)..τ, expFactor ρ s * (upTo (n j) (t j) s / lam j)) l
      (𝓝 (∫ s in (0 : ℝ)..τ, expFactor ρ s * s)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun s => expFactor ρ s * (τ + 1)) (Eventually.of_forall fun j => ?_) ?_
      ((hc.mul continuous_const).intervalIntegrable _ _) (Eventually.of_forall fun s hs => ?_)
    · exact (hc.measurable.mul ((measurable_from_top.comp
        (measurable_upTo (n j) (t j))).div_const (lam j))).aestronglyMeasurable
    · filter_upwards [hlam, (h.number τ hτ hτ').eventually (gt_mem_nhds (lt_add_one τ))]
        with j h1 h2
      refine Eventually.of_forall fun s hs => ?_
      rw [Set.uIoc_of_le hτ] at hs
      rw [Real.norm_of_nonneg (mul_nonneg (expFactor_pos _ _).le (by positivity))]
      refine mul_le_mul_of_nonneg_left (le_trans ?_ h2.le) (expFactor_pos _ _).le
      exact div_le_div_of_nonneg_right (Nat.cast_le.2 (upTo_mono _ _ hs.2)) h1.le
    · rw [Set.uIoc_of_le hτ] at hs
      exact (h.number s hs.1.le (hs.2.trans hτ')).const_mul _
  have hval : expFactor ρ τ * τ + ρ * ∫ s in (0 : ℝ)..τ, expFactor ρ s * s = stayLen ρ τ := by
    have hd : ∀ s ∈ Set.uIcc 0 τ, HasDerivAt (fun s => expFactor ρ s * s)
        (expFactor ρ s - ρ * (expFactor ρ s * s)) s := fun s _ => by
      unfold expFactor
      have h1 : HasDerivAt (fun s : ℝ => -(ρ * s)) (-(ρ * 1)) s :=
        ((hasDerivAt_id s).const_mul ρ).neg
      exact (h1.exp.mul (hasDerivAt_id s)).congr_deriv (by simp only [id]; ring)
    have hi1 : IntervalIntegrable (fun s => expFactor ρ s) volume 0 τ := hc.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s => ρ * (expFactor ρ s * s)) volume 0 τ :=
      ((hc.mul continuous_id).const_smul ρ).intervalIntegrable _ _
    have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi1.sub hi2)
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at h2
    simp only [mul_zero, sub_zero] at h2
    rw [stayLen, ← h2]
    ring
  rw [← hval]
  exact (((h.number τ hτ hτ').const_mul _).add (hlim.const_mul ρ)).congr fun j => (e j).symm

/-- **The last event before a time comes near to it.**

* `I`, `l`, `lam`, `n`, `t`, `ℓ`: the records (implicit)
* `h`: they are evenly spread
* `hlam`: the rates are positive in the end
* `τ`, `hτ`, `hτ'`: a time in the stay (the first one implicit)

The result is a limit. -/
theorem tendsto_last (h : EvenlySpread l lam n t ℓ) (hlam : ∀ᶠ j in l, 0 < lam j) {τ : ℝ}
    (hτ : 0 ≤ τ) (hτ' : τ ≤ ℓ) : Tendsto (fun j => t j (upTo (n j) (t j) τ)) l (𝓝 τ) := by
  have hle : ∀ j, t j (upTo (n j) (t j) τ) ≤ τ := fun j => by
    cases hk : upTo (n j) (t j) τ with
    | zero => rw [h.zero j]; exact hτ
    | succ k => exact ((lt_upTo_iff (h.mono j) τ k).1 (by omega)).2
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => Eventually.of_forall fun j =>
    (hle j).trans_lt ha⟩
  rcases lt_or_ge a 0 with ha0 | ha0
  · exact Eventually.of_forall fun j => ha0.trans_le (h.nonneg j _ (upTo_le _ _ _))
  · have h1 := (h.number a ha0 (ha.le.trans hτ')).sub (h.number τ hτ hτ')
    filter_upwards [hlam, h1.eventually (gt_mem_nhds (sub_neg.2 ha))] with j hj hlt
    rw [← sub_div, div_lt_iff₀ hj, zero_mul, sub_neg, Nat.cast_lt] at hlt
    cases hk : upTo (n j) (t j) τ with
    | zero => omega
    | succ k =>
      by_contra hne
      have := (lt_upTo_iff (h.mono j) a k).2
        ⟨((lt_upTo_iff (h.mono j) τ k).1 (by omega)).1, not_lt.1 hne⟩
      omega

end EvenlySpread

end SafeAgents
