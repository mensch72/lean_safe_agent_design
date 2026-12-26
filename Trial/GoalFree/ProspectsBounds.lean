import Trial.GoalFree.ProspectsLoss

/-!
# Tools for bounds of the power of a prospect whose outcomes come within a given time

For a metric that meets the five axioms on prospects, with its two numbers `ζ` and `r`
(`HasNumbers`), and a prospect all of whose outcomes come up to the time `N`, if at all: its count
`2^(ζ X)` agrees with that of the note's metric up to a factor that grows with `N` as a power of
`N` only (`HasNumbers.count_le`, `HasNumbers.le_count` in `ProspectsSandwich.lean`). Here are the
steps that this needs:

* Above: with the best discounted chance `b_y` of the outcome `y`, no plan brings `y` up to the time
  `t` with more than the chance `e^(r t) b_y` (`measure_Iic_le`). So one plan that spreads the
  outcomes over the times `0, …, N` does no less than any plan of the prospect, up to a common
  factor.
* Below: some plan brings `y` up to some time `j + 1 ≤ N + 1` with a chance that is worth a share
  of `b_y` (`exists_measure_Iic`); so the prospect gives at least a choice among such targets, whose
  count is known (`HasNumbers.targets`).

The factors vanish if a prospect is repeated many times (`ProspectsRepeat.lean`).

**Status**: trial, all proved, no `sorry`. No new definitions.
-/

namespace SafeAgents

open Pool MeasureTheory Set

open scoped ENNReal

namespace GoalFree

open Prospect

variable {X : Prospect → ℝ} {ζ r : ℝ}

/-! ### A choice among targets -/

open Classical in
/-- the law of an outcome of `Prospect.targets`.

* `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is not empty
* `ι`: the outcomes (implicit)
* `v`, `t`, `p`: volumes, times and chances
* `i`, `j`: the plan and the outcome

The result is the equation. -/
theorem targets_law {ι : Type} [Fintype ι] [Nonempty ι] (v t p : ι → ℝ) (i j : ι) :
    (targets v t p).law i j = if i = j then ENNReal.ofReal (p j) • Measure.dirac (t j) else 0 :=
  rfl

/-- a target that is aimed at comes with its chance after its time.

* `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is not empty
* `ι`: the outcomes (implicit)
* `v`, `t`, `p`: volumes, times and chances
* `i`: the target

The result is the equation. -/
theorem targets_law_self {ι : Type} [Fintype ι] [Nonempty ι] (v t p : ι → ℝ) (i : ι) :
    (targets v t p).law i i = ENNReal.ofReal (p i) • Measure.dirac (t i) := by
  rw [targets_law, ite_eq_left rfl]

/-- a target that is not aimed at does not come.

* `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is not empty
* `h`: `i ≠ j`
* `ι`: the outcomes (implicit)
* `v`, `t`, `p`: volumes, times and chances
* `i`, `j`: the plan and the outcome (implicit), with `h`: they differ

The result is the equation. -/
theorem targets_law_ne {ι : Type} [Fintype ι] [Nonempty ι] (v t p : ι → ℝ) {i j : ι}
    (h : i ≠ j) : (targets v t p).law i j = 0 := by
  rw [targets_law, ite_eq_right h]

/-- the laws of targets under other names.

* `[Fintype ι]`, `[Nonempty ι]`, `[Fintype κ]`, `[Nonempty κ]`: `ι` is finite; `ι` is not empty; `κ`
  is finite; `κ` is not empty
* `f`: a map of the indices (implicit)
* `hf`: `Function.Injective f`
* `ι`, `κ`: the two sets of names (implicit), with the one-to-one map `f`, `hf`
* `v`, `t`, `p`: volumes, times and chances
* `i`, `j`: the plan and the outcome

The result is the equation. -/
theorem targets_law_map {ι κ : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] {f : ι → κ}
    (hf : Function.Injective f) (v t p : κ → ℝ) (i j : ι) :
    (targets (fun i => v (f i)) (fun i => t (f i)) fun i => p (f i)).law i j =
      (targets v t p).law (f i) (f j) := by
  by_cases h : i = j
  · subst h
    rw [targets_law_self, targets_law_self]
  · rw [targets_law_ne _ _ _ h, targets_law_ne _ _ _ fun h' => h (hf h')]

/-- the names of the targets do not count.

* `[Fintype ι]`, `[Nonempty ι]`, `[Fintype κ]`, `[Nonempty κ]`: `ι` is finite; `ι` is not empty; `κ`
  is finite; `κ` is not empty
* `e`: an element of `ι ≃ κ`
* `hX`, `hv`, `ht`, `hp`: `GoalFree.ProspectShared X`; `∀ (i : κ), 0 < v i`; `∀ (i : κ), 0 ≤ t i`;
  `∀ (i : κ), 0 < p i`
* `hp'`: `∀ (i : κ), p i ≤ 1`
* `X`: the metric (implicit), with `hX`: the axioms
* `ι`, `κ`: the two sets of names (implicit), with the correspondence `e`
* `v`, `t`, `p`: volumes, times and chances (implicit), with `hv`, `ht`, `hp`, `hp'` as in
  `Prospect.ok_targets`

The result is the equation. -/
theorem ProspectShared.targets_equiv (hX : ProspectShared X) {ι κ : Type} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (e : ι ≃ κ) {v t p : κ → ℝ} (hv : ∀ i, 0 < v i) (ht : ∀ i, 0 ≤ t i)
    (hp : ∀ i, 0 < p i) (hp' : ∀ i, p i ≤ 1) :
    X (targets v t p) = X (targets (fun i => v (e i)) (fun i => t (e i)) fun i => p (e i)) := by
  have k := targets_law_map e.injective v t p
  refine (hX.eq_of_equiv (ok_targets (fun i => hv (e i)) (fun i => ht (e i)) (fun i => hp (e i))
    fun i => hp' (e i)) (ok_targets hv ht hp hp') e (fun _ => rfl) (fun i => ⟨e i, k i⟩)
    fun b => ⟨e.symm b, fun j => (k (e.symm b) j).trans ?_⟩).symm
  exact congrArg (fun b => (targets v t p).law b (e j)) (e.apply_symm_apply b)

/-- **The count of a choice among targets**, each with its volume, its time and its chance to come.

* `[Finite ι]`, `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is finite; `ι` is not empty
* `h`: `GoalFree.HasNumbers X ζ r`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `ι`: the targets, finitely many and at least one
* `v`, `t`, `p`: volumes, times and chances, with the conditions of `Prospect.ok_targets`

The result is the equation. -/
theorem HasNumbers.targets (h : HasNumbers X ζ r) (ι : Type) [Finite ι] :
    ∀ [Fintype ι] [Nonempty ι] (v t p : ι → ℝ), (∀ i, 0 < v i) → (∀ i, 0 ≤ t i) →
      (∀ i, 0 < p i) → (∀ i, p i ≤ 1) → (2 : ℝ) ^ (ζ * X (Prospect.targets v t p)) =
        ∑ i, v i ^ (1 - ζ) * (p i * Real.exp (-(r * t i))) ^ ζ := by
  refine Finite.induction_empty_option (P := fun ι => ∀ [Fintype ι] [Nonempty ι] (v t p : ι → ℝ),
    (∀ i, 0 < v i) → (∀ i, 0 ≤ t i) → (∀ i, 0 < p i) → (∀ i, p i ≤ 1) →
      (2 : ℝ) ^ (ζ * X (Prospect.targets v t p)) =
        ∑ i, v i ^ (1 - ζ) * (p i * Real.exp (-(r * t i))) ^ ζ) ?_ ?_ ?_ ι
  · intro α β e ih _ _ v t p hv ht hp hp'
    let _ := Fintype.ofEquiv β e.symm
    have : Nonempty α := e.nonempty
    rw [h.ax.targets_equiv e hv ht hp hp', ih _ _ _ (fun i => hv (e i)) (fun i => ht (e i))
      (fun i => hp (e i)) fun i => hp' (e i)]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro _ hn
    exact (not_nonempty_pempty hn).elim
  · intro α _ ih _ _ v t p hv ht hp hp'
    have o1 := ok_targets hv ht hp hp'
    have o2 := ok_point (hp none) (hp' none) (hv none) (ht none)
    have pt : (2 : ℝ) ^ (ζ * X (Prospect.point (p none) (v none) (t none))) =
        v none ^ (1 - ζ) * (p none * Real.exp (-(r * t none))) ^ ζ :=
      h.point (hp none) (hp' none) (hv none) (ht none)
    rcases isEmpty_or_nonempty α with hα | hα
    · have hu : ∀ x : Option α, x = none := fun x => by
        rcases x with _ | x
        exacts [rfl, hα.elim x]
      have s : X (Prospect.point (p none) (v none) (t none)) = X (Prospect.targets v t p) := by
        have k := targets_law_self v t p none
        refine h.ax.eq_of_equiv o2 o1 ⟨fun _ => none, fun _ => (), fun _ => rfl,
          fun x => (hu x).symm⟩ (fun _ => rfl) (fun _ => ⟨none, fun _ => k.symm⟩)
          fun b => ⟨(), fun _ => ?_⟩
        rw [hu b]
        exact k.symm
      rw [← s, pt, Fintype.sum_eq_single none fun x hx => absurd (hu x) hx]
    · have o3 := ok_targets (fun i : α => hv (some i)) (fun i => ht (some i))
        (fun i => hp (some i)) fun i => hp' (some i)
      have s : X ((Prospect.targets (fun i : α => v (some i)) (fun i => t (some i))
          fun i => p (some i)).choice (Prospect.point (p none) (v none) (t none))) =
          X (Prospect.targets v t p) := by
        have k := targets_law_map (Option.some_injective α) v t p
        have k0 := targets_law_self v t p none
        have k1 : ∀ i : α, (Prospect.targets v t p).law (some i) none = 0 := fun i =>
          targets_law_ne v t p (Option.some_ne_none i)
        have k2 : ∀ i : α, (Prospect.targets v t p).law none (some i) = 0 := fun i =>
          targets_law_ne v t p (Option.some_ne_none i).symm
        refine h.ax.eq_of_equiv (o3.choice o2) o1 (Equiv.optionEquivSumPUnit α).symm ?_ ?_ ?_
        · rintro (y | y) <;> rfl
        · intro (i : α ⊕ Unit)
          refine ⟨(Equiv.optionEquivSumPUnit α).symm i, ?_⟩
          rcases i with i | i <;> rintro (y | y)
          · exact k i y
          · exact (k1 i).symm
          · exact (k2 y).symm
          · exact k0.symm
        · intro (i : Option α)
          refine ⟨Equiv.optionEquivSumPUnit α i, ?_⟩
          rcases i with _ | i <;> rintro (y | y)
          · exact (k2 y).symm
          · exact k0.symm
          · exact k i y
          · exact (k1 i).symm
      rw [← s, h.choice o3 o2, pt, ih _ _ _ (fun i => hv _) (fun i => ht _) (fun i => hp _)
        fun i => hp' _, Fintype.sum_equiv (Equiv.optionEquivSumPUnit α)
          (fun i => v i ^ (1 - ζ) * (p i * Real.exp (-(r * t i))) ^ ζ)
          (Sum.elim
            (fun i => v (some i) ^ (1 - ζ) * (p (some i) * Real.exp (-(r * t (some i)))) ^ ζ)
            fun _ : Unit => v none ^ (1 - ζ) * (p none * Real.exp (-(r * t none))) ^ ζ)
          (by rintro (_ | i) <;> rfl), Fintype.sum_sum_type]
      simp

/-! ### Chances and discounted chances -/

/-- **No plan brings an outcome up to the time `t` with more than `e^(r t)` times its discounted
chance.**

* `hr`: `0 ≤ r`
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `μ`: the law of the time
* `t`: the time

The result is the inequality. -/
theorem measure_Iic_le (hr : 0 ≤ r) (μ : Measure ℝ) (t : ℝ) :
    μ (Iic t) ≤ ENNReal.ofReal (Real.exp (r * t)) * meanDisc r μ := by
  have h1 : ENNReal.ofReal (Real.exp (-(r * t))) * μ (Iic t) ≤ meanDisc r μ := by
    refine le_trans ?_ (mul_meas_ge_le_lintegral (measurable_disc r)
      (ENNReal.ofReal (Real.exp (-(r * t)))))
    gcongr
    intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (neg_le_neg (mul_le_mul_of_nonneg_left (mem_Iic.1 hx) hr)))
  calc μ (Iic t) = ENNReal.ofReal (Real.exp (r * t)) *
        (ENNReal.ofReal (Real.exp (-(r * t))) * μ (Iic t)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by gcongr

/-- the discounted chance is at most a sum over full time steps.

* `hr`, `h0`, `hN`: `0 ≤ r`; `μ (Set.Iio 0) = 0`; `μ (Set.Ioi ↑N) = 0`
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `μ`: the law of the time (implicit), with `h0`: nothing comes before now
* `N`: the last time (implicit), with `hN`: nothing comes after it

The result is the inequality. -/
theorem meanDisc_le_sum (hr : 0 ≤ r) {μ : Measure ℝ} (h0 : μ (Iio 0) = 0) {N : ℕ}
    (hN : μ (Ioi (N : ℝ)) = 0) :
    meanDisc r μ ≤ ∑ j ∈ Finset.range (N + 1),
      ENNReal.ofReal (Real.exp (-(r * j))) * μ (Iic (j + 1)) := by
  have e : ∀ j : ℕ, ENNReal.ofReal (Real.exp (-(r * j))) * μ (Iic ((j : ℝ) + 1)) =
      ∫⁻ d, (Iic ((j : ℝ) + 1)).indicator (fun _ => ENNReal.ofReal (Real.exp (-(r * j)))) d ∂μ :=
    fun j => (lintegral_indicator_const measurableSet_Iic _).symm
  simp only [e]
  rw [← lintegral_finsetSum _ fun j _ => measurable_const.indicator measurableSet_Iic]
  refine lintegral_mono_ae ?_
  have h1 : ∀ᵐ d ∂μ, d ∉ Iio (0 : ℝ) := measure_eq_zero_iff_ae_notMem.1 h0
  have h2 : ∀ᵐ d ∂μ, d ∉ Ioi (N : ℝ) := measure_eq_zero_iff_ae_notMem.1 hN
  filter_upwards [h1, h2] with d hd hd'
  have d0 : 0 ≤ d := not_lt.1 hd
  have hj : ⌊d⌋₊ ∈ Finset.range (N + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_of_le (not_lt.1 hd')))
  refine le_trans ?_ (Finset.single_le_sum (fun j _ => zero_le) hj)
  rw [indicator_of_mem (mem_Iic.2 (Nat.lt_floor_add_one d).le)]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_left (Nat.floor_le d0) hr)))

/-- **Some plan brings a target up to some full time with a chance that is worth a share of the best
discounted one.**

* `hS`, `hr`, `hN`, `hy`: `S.Ok`; `0 ≤ r`; `∀ (a : S.Opt) (y : S.Out), (S.law a y) (Set.Ioi ↑N) =
  0`; `0 < S.best r y`
* `S`: the prospect (implicit), with `hS`: its laws
* `r`: the rate (implicit), with `hr`: `0 ≤ r`
* `N`: the last time (implicit), with `hN`: no outcome comes after it
* `y`: the outcome (implicit), with `hy`: its best discounted chance is positive

The result is the plan, the time and the inequality. -/
theorem exists_measure_Iic {S : Prospect} (hS : S.Ok) (hr : 0 ≤ r) {N : ℕ}
    (hN : ∀ a y, S.law a y (Ioi (N : ℝ)) = 0) {y : S.Out} (hy : 0 < S.best r y) :
    ∃ (a : S.Opt) (j : ℕ), j ≤ N ∧ S.best r y / (2 * (N + 1)) <
      Real.exp (-(r * j)) * (S.law a y (Iic (j + 1))).toReal := by
  have n0 : (0 : ℝ) < N + 1 := by positivity
  have h1 : ENNReal.ofReal (S.best r y / 2) < ⨆ a, meanDisc r (S.law a y) := by
    rw [← hS.ofReal_best hr, ENNReal.ofReal_lt_ofReal_iff hy]
    exact half_lt_self hy
  obtain ⟨a, ha⟩ := lt_iSup_iff.1 h1
  have h2 := ha.trans_le (meanDisc_le_sum hr (hS.later a y) (hN a y))
  have h3 : ENNReal.ofReal (S.best r y / 2) =
      ∑ _j ∈ Finset.range (N + 1), ENNReal.ofReal (S.best r y / (2 * (N + 1))) := by
    rw [Finset.sum_const, Finset.card_range, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
    congr 1
    push_cast
    field_simp
  rw [h3] at h2
  obtain ⟨j, hj, h4⟩ := Finset.exists_lt_of_sum_lt h2
  refine ⟨a, j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hj), ?_⟩
  have := hS.finite a y
  rw [← ENNReal.ofReal_toReal (measure_ne_top (S.law a y) (Iic ((j : ℝ) + 1))),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le] at h4
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).1 h4

end GoalFree

end SafeAgents
