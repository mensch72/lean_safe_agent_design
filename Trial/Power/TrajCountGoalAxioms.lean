import Trial.Power.TrajCountPower

/-!
# Trial: the axioms of the EMPO paper for a goal set with volumes (task 3.2 (b))

The individual power of a goal set with volumes is `I = lam · ld V`, `V = ∑_g μ(g) (C(g)/μ(g))^ζ`
(`GoalSet.IsIndividualPowerReal`).  This file goes through the paper's axioms (I1) to (I6) for one
goal set with fixed volumes; `Trial/Power/TrajCountAxioms.lean` applies the results to the weighted
trajectory count.

* **In place of (I1), and (I4)** (`GoalSet.IsIndividualPowerReal.eq_of_volume`): a one-to-one
  renaming of the goals that keeps volume and capability does not change the power, nor do further
  goals of capability 0.
* **(I2)** (`….lt_of_le`, `….continuous_entry`): strictly increasing and continuous in every
  capability.
* **(I3) and a part of (I6)** (`….lt_iff_of_terms`): the order depends on the differences of the
  contributions only.
* **In place of (I5)** (`….lt_of_transfer`): a transfer to a goal with at least the same density of
  capability `C(g)/μ(g)` raises power, for `ζ > 1`.

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the definitions they use are for review.
-/

namespace SafeAgents

variable {X X' Γ Γ' A A' : Type}

/-! ## Integrals over a common finite set of goals -/

/-- an integral over a goal family is the sum over every finite set of goals that contains the
goals with a value other than 0.

* `Γ`, `A`, `M`, `V`: the labels, the aims, the meanings and the values
* `[AddCommMonoid V]`: the values can be added
* `𝒢`, `f`, `v`: the goal family, the integrand and the integral (implicit)
* `h`: `v` is the integral of `f`
* `T`: the finite set of labels (implicit)
* `hT`: `T` contains only goals of the family
* `hs`: `T` contains every goal with a value other than 0

The result is `∑ g ∈ T, f g = v`. -/
theorem GoalFamily.HasIntegral.sum_eq {M V : Type} [AddCommMonoid V] {𝒢 : GoalFamily Γ A M}
    {f : Γ → V} {v : V} (h : 𝒢.HasIntegral f v) {T : Finset Γ} (hT : ∀ g ∈ T, 𝒢.carrier g)
    (hs : ∀ g, 𝒢.carrier g → f g ≠ 0 → g ∈ T) : ∑ g ∈ T, f g = v :=
  GoalFamily.HasIntegral.unique ⟨T.toList, T.nodup_toList,
    fun g hg => hT g (Finset.mem_toList.1 hg),
    fun g hc hne => Finset.mem_toList.2 (hs g hc hne), Finset.sum_map_toList T f⟩ h

/-- an integral over a goal family has a finite set of goals that contains the goals with a value
other than 0.

* `Γ`, `A`, `M`, `V`: the labels, the aims, the meanings and the values
* `[AddCommMonoid V]`: the values can be added
* `𝒢`, `f`, `v`: the goal family, the integrand and the integral (implicit)
* `h`: `v` is the integral of `f`

The result is that finite set. -/
theorem GoalFamily.HasIntegral.exists_support {M V : Type} [AddCommMonoid V]
    {𝒢 : GoalFamily Γ A M} {f : Γ → V} {v : V} (h : 𝒢.HasIntegral f v) :
    ∃ T : Finset Γ, (∀ g ∈ T, 𝒢.carrier g) ∧ ∀ g, 𝒢.carrier g → f g ≠ 0 → g ∈ T := by
  classical
  obtain ⟨l, -, hc, hs, -⟩ := h
  exact ⟨l.toFinset, fun g hg => hc g (List.mem_toFinset.1 hg),
    fun g hg hne => List.mem_toFinset.2 (hs g hg hne)⟩

/-- the difference of two integrals is the sum of the differences over the goals where the
integrands differ.

* `hD`: `∀ g ∈ D, 𝒢.carrier g`
* `Γ`, `A`, `M`: the labels, the aims and the meanings
* `𝒢`, `f`, `f'`, `v`, `v'`: the goal family, two integrands and their integrals (implicit)
* `h`, `h'`: `v` and `v'` are the integrals
* `D`: a finite set of labels (implicit), `hD`: it contains only goals of the family
* `ho`: the integrands agree at every other goal

The result is `v' - v = ∑ g ∈ D, (f' g - f g)`. -/
theorem GoalFamily.HasIntegral.sub_eq_sum {M : Type} {𝒢 : GoalFamily Γ A M} {f f' : Γ → ℝ}
    {v v' : ℝ} (h : 𝒢.HasIntegral f v) (h' : 𝒢.HasIntegral f' v') {D : Finset Γ}
    (hD : ∀ g ∈ D, 𝒢.carrier g) (ho : ∀ g, 𝒢.carrier g → g ∉ D → f' g = f g) :
    v' - v = ∑ g ∈ D, (f' g - f g) := by
  classical
  obtain ⟨T, hT, hs⟩ := GoalFamily.HasIntegral.exists_support h
  obtain ⟨T', hT', hs'⟩ := GoalFamily.HasIntegral.exists_support h'
  have hU : ∀ g ∈ D ∪ (T ∪ T'), 𝒢.carrier g := fun g hg => by
    simp only [Finset.mem_union] at hg
    rcases hg with hg | hg | hg
    exacts [hD g hg, hT g hg, hT' g hg]
  rw [← GoalFamily.HasIntegral.sum_eq h hU fun g hg hne =>
      Finset.mem_union_right _ (Finset.mem_union_left _ (hs g hg hne)),
    ← GoalFamily.HasIntegral.sum_eq h' hU fun g hg hne =>
      Finset.mem_union_right _ (Finset.mem_union_right _ (hs' g hg hne)), ← Finset.sum_sub_distrib]
  refine (Finset.sum_subset Finset.subset_union_left fun g hg hgD => ?_).symm
  rw [ho g (hU g hg) hgD, sub_self]

/-- the contribution of a goal is strictly increasing in its capability.

* `hζ`, `hμ`, `hc`, `h`: `0 < ζ`; `0 < μ`; `0 ≤ c`; `c < c'`
* `ζ`: the exponent (implicit), `hζ`: `0 < ζ`
* `μ`: the volume (implicit), `hμ`: `0 < μ`
* `c`, `c'`: the capabilities (implicit), `hc`: `0 ≤ c`, `h`: `c < c'`

The result is the strict inequality of the contributions. -/
theorem goalContributionReal_lt {ζ μ c c' : ℝ} (hζ : 0 < ζ) (hμ : 0 < μ) (hc : 0 ≤ c)
    (h : c < c') : goalContributionReal ζ μ c < goalContributionReal ζ μ c' :=
  mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (div_nonneg hc hμ.le)
    (div_lt_div_of_pos_right h hμ) hζ) hμ

/-- a common factor of the capability leaves the contribution as its power.

* `hμ`, `hγ`, `hc`: `0 < μ`; `0 ≤ γ`; `0 ≤ c`
* `ζ`, `μ`: the exponent and the volume (implicit), `hμ`: `0 < μ`
* `γ`, `c`: the factor and the capability (implicit), `hγ`: `0 ≤ γ`, `hc`: `0 ≤ c`

The result is `κ(μ, γ c) = γ^ζ · κ(μ, c)`. -/
theorem goalContributionReal_scale {ζ μ γ c : ℝ} (hμ : 0 < μ) (hγ : 0 ≤ γ) (hc : 0 ≤ c) :
    goalContributionReal ζ μ (γ * c) = γ ^ ζ * goalContributionReal ζ μ c := by
  unfold goalContributionReal
  rw [mul_div_assoc, Real.mul_rpow hγ (div_nonneg hc hμ.le)]
  ring

/-- a power with exponent above 1 lies above its tangents.

* `hζ`, `hx`, `hy`, `hxy`: `1 < ζ`; `0 ≤ x`; `0 ≤ y`; `x ≠ y`
* `ζ`: the exponent (implicit), `hζ`: `1 < ζ`
* `x`, `y`: two points (implicit), `hx`, `hy`: they are not negative, `hxy`: they differ

The result is `x^ζ + ζ x^(ζ−1) (y − x) < y^ζ`. -/
theorem rpow_tangent_lt {ζ x y : ℝ} (hζ : 1 < ζ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    x ^ ζ + ζ * x ^ (ζ - 1) * (y - x) < y ^ ζ := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), mul_zero, zero_mul, add_zero]
    exact Real.rpow_pos_of_pos (lt_of_le_of_ne hy hxy) ζ
  · have h := one_add_mul_self_lt_rpow_one_add (s := y / x - 1)
      (by linarith [div_nonneg hy hx.le])
      (fun h => hxy ((div_eq_one_iff_eq hx.ne').1 (sub_eq_zero.1 h)).symm) hζ
    have h2 := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos hx ζ)
    rw [add_sub_cancel, ← Real.mul_rpow hx.le (div_nonneg hy hx.le), mul_div_cancel₀ _ hx.ne'] at h2
    refine lt_of_eq_of_lt ?_ h2
    rw [Real.rpow_sub_one hx.ne']
    field_simp

/-- a transfer of capability towards the goal with the higher density raises the contributions.

* `hζ`, `hμ`, `hμ'`, `hδ`: `1 < ζ`; `0 < μ`; `0 < μ'`; `0 < δ`
* `hx`, `hy`: `0 ≤ x - δ`; `0 ≤ y`
* `ζ`: the exponent (implicit), `hζ`: `1 < ζ`
* `μ`, `μ'`: the volumes (implicit), `hμ`, `hμ'`: they are positive
* `x`, `y`, `δ`: the capabilities and the transfer (implicit), `hδ`: `0 < δ`, `hx`: `0 ≤ x - δ`,
  `hy`: `0 ≤ y`
* `h`: the density `x/μ` is at most `y/μ'`

The result is the strict inequality of the sums of the two contributions. -/
theorem goalContributionReal_transfer_lt {ζ μ μ' x y δ : ℝ} (hζ : 1 < ζ) (hμ : 0 < μ)
    (hμ' : 0 < μ') (hδ : 0 < δ) (hx : 0 ≤ x - δ) (hy : 0 ≤ y) (h : x / μ ≤ y / μ') :
    goalContributionReal ζ μ x + goalContributionReal ζ μ' y <
      goalContributionReal ζ μ (x - δ) + goalContributionReal ζ μ' (y + δ) := by
  have hu : 0 ≤ x / μ := div_nonneg (by linarith) hμ.le
  have h1 := rpow_tangent_lt hζ hu (div_nonneg hx hμ.le) fun he => by
    have := (div_left_inj₀ hμ.ne').1 he
    linarith
  have h2 := rpow_tangent_lt hζ (div_nonneg hy hμ'.le) (div_nonneg (by linarith : 0 ≤ y + δ) hμ'.le)
    fun he => by
      have := (div_left_inj₀ hμ'.ne').1 he
      linarith
  have h1 := mul_lt_mul_of_pos_left h1 hμ
  have h2 := mul_lt_mul_of_pos_left h2 hμ'
  have h3 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu h (by linarith : 0 ≤ ζ - 1))
    (mul_nonneg (by linarith : 0 ≤ ζ) hδ.le)
  have e1 : μ * ((x / μ) ^ ζ + ζ * (x / μ) ^ (ζ - 1) * ((x - δ) / μ - x / μ)) =
      μ * (x / μ) ^ ζ - ζ * δ * (x / μ) ^ (ζ - 1) := by
    field_simp
    ring
  have e2 : μ' * ((y / μ') ^ ζ + ζ * (y / μ') ^ (ζ - 1) * ((y + δ) / μ' - y / μ')) =
      μ' * (y / μ') ^ ζ + ζ * δ * (y / μ') ^ (ζ - 1) := by
    field_simp
    ring
  rw [e1] at h1
  rw [e2] at h2
  unfold goalContributionReal
  linarith

/-! ## The axioms for a goal set with volumes -/

/-- the order of two powers on the scale `lam > 0` is the order of the counts.

* `hv`, `hv'`: `0 < v`; `0 < v'`
* `lam`, `v`, `v'`: the scale factor and the counts (implicit)
* `hlam`: `0 < lam`, `hv`, `hv'`: the counts are positive

The result is `lam · ld v < lam · ld v' ↔ v < v'`. -/
theorem lam_logb_lt_iff {lam v v' : ℝ} (hlam : 0 < lam) (hv : 0 < v) (hv' : 0 < v') :
    lam * Real.logb 2 v < lam * Real.logb 2 v' ↔ v < v' := by
  rw [mul_lt_mul_iff_right₀ hlam, Real.logb_lt_logb_iff (by norm_num) hv hv']

section Goals

variable {𝒢 : GoalSet Γ A X ℝ} {lam ζ : ℝ}

/-- **A one-to-one renaming of the goals that keeps volume and capability does not change the
power**, nor do further goals of capability 0 in the second set, for any two goal sets with volumes:
the weighted form of (I1), and (I4).  Every goal of the first set needs a partner in the second,
also a goal of capability 0.

* `hζ`: `0 < ζ`
* `hf`: `∀ (g : Γ), 𝒢.carrier g → 𝒢'.carrier (f g) ∧ 𝒢'.volume (f g) = 𝒢.volume g ∧ C' (f g) = C g`
* `hinj`: `∀ (g₁ g₂ : Γ), 𝒢.carrier g₁ → 𝒢.carrier g₂ → f g₁ = f g₂ → g₁ = g₂`
* `X`, `Γ`, `A`, `X'`, `Γ'`, `A'`: the states, the goal labels and the aims of the two goal sets
* `𝒢`, `𝒢'`: the goal sets (implicit)
* `lam`, `ζ`: the scale factor and the exponent (implicit), `hζ`: `0 < ζ`
* `C`, `C'`, `i`, `i'`: the capabilities and the values of power (implicit)
* `h`, `h'`: `i` and `i'` are the values of power
* `f`: a correspondence of the goals, `hf`: it takes goals to goals with the same volume and the
  same capability, `hinj`: and different goals to different goals
* `h0`: a goal of the second set that is not reached has the capability 0

The result is `i = i'`. -/
theorem GoalSet.IsIndividualPowerReal.eq_of_volume {𝒢' : GoalSet Γ' A' X' ℝ} (hζ : 0 < ζ)
    {C : Γ → ℝ} {C' : Γ' → ℝ} {i i' : ℝ} (h : 𝒢.IsIndividualPowerReal lam ζ C i)
    (h' : 𝒢'.IsIndividualPowerReal lam ζ C' i') (f : Γ → Γ')
    (hf : ∀ g, 𝒢.carrier g → 𝒢'.carrier (f g) ∧ 𝒢'.volume (f g) = 𝒢.volume g ∧ C' (f g) = C g)
    (hinj : ∀ g₁ g₂, 𝒢.carrier g₁ → 𝒢.carrier g₂ → f g₁ = f g₂ → g₁ = g₂)
    (h0 : ∀ g', 𝒢'.carrier g' → (∀ g, 𝒢.carrier g → f g ≠ g') → C' g' = 0) : i = i' := by
  classical
  obtain ⟨v, hv, -, rfl⟩ := h
  obtain ⟨v', hv', -, rfl⟩ := h'
  obtain ⟨T, hT, hs⟩ := GoalFamily.HasIntegral.exists_support hv
  have hvv : v = v' := by
    rw [← GoalFamily.HasIntegral.sum_eq hv hT hs, ← GoalFamily.HasIntegral.sum_eq hv'
      (T := T.image f) (fun g' hg' => ?_) fun g' hg' hne => ?_,
      Finset.sum_image fun a ha b hb hab => hinj a b (hT a ha) (hT b hb) hab]
    · refine Finset.sum_congr rfl fun g hg => ?_
      rw [(hf g (hT g hg)).2.1, (hf g (hT g hg)).2.2]
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
      exact (hf g (hT g hg)).1
    · by_cases hex : ∃ g, 𝒢.carrier g ∧ f g = g'
      · obtain ⟨g, hg, rfl⟩ := hex
        rw [(hf g hg).2.1, (hf g hg).2.2] at hne
        exact Finset.mem_image_of_mem f (hs g hg hne)
      · refine absurd ?_ hne
        rw [h0 g' hg' fun g hg he => hex ⟨g, hg, he⟩, goalContributionReal_zero hζ.ne']
  rw [hvv]

variable (hlam : 0 < lam) (hζ : 0 < ζ) (hμ : ∀ g, 𝒢.carrier g → 0 < 𝒢.volume g)
include hlam hζ hμ

/-- **(I2), monotonicity**, for a goal set with positive volumes: if no capability falls and one
rises, power rises.

* `X`, `Γ`, `A`, `𝒢`, `lam`, `ζ`: the states, the labels, the aims, the goal set, the scale factor
  and the exponent (implicit)
* `hlam`, `hζ`, `hμ`: `0 < lam`, `0 < ζ`, and every goal has a positive volume
* `C`, `C'`, `i`, `i'`: the capabilities and the values of power (implicit)
* `h`, `h'`: `i` and `i'` are the values of power
* `h0`: no capability of `C` is negative
* `hle`, `hlt`: no goal has less capability in `C'`, and some goal has more

The result is `i < i'`. -/
theorem GoalSet.IsIndividualPowerReal.lt_of_le {C C' : Γ → ℝ} {i i' : ℝ}
    (h : 𝒢.IsIndividualPowerReal lam ζ C i) (h' : 𝒢.IsIndividualPowerReal lam ζ C' i')
    (h0 : ∀ g, 𝒢.carrier g → 0 ≤ C g) (hle : ∀ g, 𝒢.carrier g → C g ≤ C' g)
    (hlt : ∃ g, 𝒢.carrier g ∧ C g < C' g) : i < i' := by
  classical
  obtain ⟨v, hv, hpos, rfl⟩ := h
  obtain ⟨v', hv', hpos', rfl⟩ := h'
  obtain ⟨T, hT, hs⟩ := GoalFamily.HasIntegral.exists_support hv
  obtain ⟨T', hT', hs'⟩ := GoalFamily.HasIntegral.exists_support hv'
  have hU : ∀ g ∈ T ∪ T', 𝒢.carrier g := fun g hg =>
    (Finset.mem_union.1 hg).elim (hT g) (hT' g)
  rw [lam_logb_lt_iff hlam hpos hpos', ← GoalFamily.HasIntegral.sum_eq hv hU
      (fun g hg hne => Finset.mem_union_left _ (hs g hg hne)),
    ← GoalFamily.HasIntegral.sum_eq hv' hU
      (fun g hg hne => Finset.mem_union_right _ (hs' g hg hne))]
  have hterm : ∀ g, 𝒢.carrier g → goalContributionReal ζ (𝒢.volume g) (C g) ≤
      goalContributionReal ζ (𝒢.volume g) (C' g) := fun g hg => by
    rcases (hle g hg).lt_or_eq with hlt' | heq
    · exact (goalContributionReal_lt hζ (hμ g hg) (h0 g hg) hlt').le
    · rw [heq]
  obtain ⟨g, hg, hgl⟩ := hlt
  have hgs := goalContributionReal_lt hζ (hμ g hg) (h0 g hg) hgl
  have hgn : 0 ≤ goalContributionReal ζ (𝒢.volume g) (C g) :=
    mul_nonneg (hμ g hg).le (Real.rpow_nonneg (div_nonneg (h0 g hg) (hμ g hg).le) ζ)
  exact Finset.sum_lt_sum (fun g hg => hterm g (hU g hg))
    ⟨g, Finset.mem_union_right _ (hs' g hg (hgn.trans_lt hgs).ne'), hgs⟩

omit hζ hμ in
/-- the order of two powers follows from the terms: if term by term the difference of the second
pair is `r > 0` times that of the first pair, the two pairs have the same order.

* `hr`: `0 < r`
* `X`, `Γ`, `A`, `𝒢`, `lam`, `ζ`, `hlam`: as in `GoalSet.IsIndividualPowerReal.lt_of_le`
* `C₁`, `C₂`, `D₁`, `D₂`, `i₁`, `i₂`, `j₁`, `j₂`: the capabilities and the powers (implicit)
* `h₁`, `h₂`, `k₁`, `k₂`: these are the values of power
* `r`: the factor (implicit), `hr`: `0 < r`
* `hterm`: the relation of the differences, for every goal

The result is `i₁ < i₂ ↔ j₁ < j₂`. -/
theorem GoalSet.IsIndividualPowerReal.lt_iff_of_terms {C₁ C₂ D₁ D₂ : Γ → ℝ} {i₁ i₂ j₁ j₂ : ℝ}
    (h₁ : 𝒢.IsIndividualPowerReal lam ζ C₁ i₁) (h₂ : 𝒢.IsIndividualPowerReal lam ζ C₂ i₂)
    (k₁ : 𝒢.IsIndividualPowerReal lam ζ D₁ j₁) (k₂ : 𝒢.IsIndividualPowerReal lam ζ D₂ j₂)
    {r : ℝ} (hr : 0 < r) (hterm : ∀ g, 𝒢.carrier g →
      goalContributionReal ζ (𝒢.volume g) (D₂ g) - goalContributionReal ζ (𝒢.volume g) (D₁ g) =
        r * (goalContributionReal ζ (𝒢.volume g) (C₂ g) -
          goalContributionReal ζ (𝒢.volume g) (C₁ g))) : i₁ < i₂ ↔ j₁ < j₂ := by
  classical
  obtain ⟨v₁, hv₁, p₁, rfl⟩ := h₁
  obtain ⟨v₂, hv₂, p₂, rfl⟩ := h₂
  obtain ⟨u₁, hu₁, q₁, rfl⟩ := k₁
  obtain ⟨u₂, hu₂, q₂, rfl⟩ := k₂
  obtain ⟨T₁, hT₁, s₁⟩ := GoalFamily.HasIntegral.exists_support hv₁
  obtain ⟨T₂, hT₂, s₂⟩ := GoalFamily.HasIntegral.exists_support hv₂
  obtain ⟨T₃, hT₃, s₃⟩ := GoalFamily.HasIntegral.exists_support hu₁
  obtain ⟨T₄, hT₄, s₄⟩ := GoalFamily.HasIntegral.exists_support hu₂
  have hU : ∀ g ∈ T₁ ∪ T₂ ∪ (T₃ ∪ T₄), 𝒢.carrier g := fun g hg => by
    simp only [Finset.mem_union] at hg
    rcases hg with (hg | hg) | hg | hg
    exacts [hT₁ g hg, hT₂ g hg, hT₃ g hg, hT₄ g hg]
  have e₁ := GoalFamily.HasIntegral.sum_eq hv₁ hU fun g hg hne => by
    simp only [Finset.mem_union]; exact Or.inl (Or.inl (s₁ g hg hne))
  have e₂ := GoalFamily.HasIntegral.sum_eq hv₂ hU fun g hg hne => by
    simp only [Finset.mem_union]; exact Or.inl (Or.inr (s₂ g hg hne))
  have e₃ := GoalFamily.HasIntegral.sum_eq hu₁ hU fun g hg hne => by
    simp only [Finset.mem_union]; exact Or.inr (Or.inl (s₃ g hg hne))
  have e₄ := GoalFamily.HasIntegral.sum_eq hu₂ hU fun g hg hne => by
    simp only [Finset.mem_union]; exact Or.inr (Or.inr (s₄ g hg hne))
  have hd : u₂ - u₁ = r * (v₂ - v₁) := by
    rw [← e₁, ← e₂, ← e₃, ← e₄, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg => hterm g (hU g hg)
  rw [lam_logb_lt_iff hlam p₁ p₂, lam_logb_lt_iff hlam q₁ q₂, ← sub_pos, ← sub_pos (a := u₂), hd,
    mul_pos_iff_of_pos_left hr]

omit hlam hμ in
/-- **(I2), continuity**, for a goal set with volumes: power is continuous in the capability of one
goal while the others stay.

* `h`, `hg`, `hε`: `𝒢.IsIndividualPowerReal lam ζ C i`; `𝒢.carrier g₀`; `0 < ε`
* `X`, `Γ`, `A`, `𝒢`, `lam`, `ζ`: as in `GoalSet.IsIndividualPowerReal.lt_of_le` (implicit)
* `hζ`: `0 < ζ`
* `C`, `i`: the capabilities and the value of power (implicit), `h`: `i` is the value of power
* `g₀`: the goal (implicit), `hg`: it is a goal of the family
* `ε`: the tolerance (implicit), `hε`: `0 < ε`

The result is a `δ > 0` such that a change of the capability of `g₀` by less than `δ` changes power
by less than `ε`. -/
theorem GoalSet.IsIndividualPowerReal.continuous_entry {C : Γ → ℝ} {i : ℝ}
    (h : 𝒢.IsIndividualPowerReal lam ζ C i) {g₀ : Γ} (hg : 𝒢.carrier g₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (C' : Γ → ℝ) (i' : ℝ), 𝒢.IsIndividualPowerReal lam ζ C' i' →
      (∀ g, 𝒢.carrier g → g ≠ g₀ → C' g = C g) → |C' g₀ - C g₀| < δ → |i' - i| < ε := by
  obtain ⟨v, hv, hpos, rfl⟩ := h
  have hκ : Continuous (goalContributionReal ζ (𝒢.volume g₀)) :=
    continuous_const.mul ((Real.continuous_rpow_const hζ.le).comp (continuous_id.div_const _))
  have hc : ContinuousAt (fun y => lam * Real.logb 2 (v + (goalContributionReal ζ (𝒢.volume g₀) y -
      goalContributionReal ζ (𝒢.volume g₀) (C g₀)))) (C g₀) := by
    exact continuousAt_const.mul (((continuousAt_const.add (hκ.continuousAt.sub
      continuousAt_const)).log (by simpa using hpos.ne')).div_const _)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 hc ε hε
  refine ⟨δ, hδ, fun C' i' h' ho hy => ?_⟩
  obtain ⟨v', hv', -, rfl⟩ := h'
  have hvv := GoalFamily.HasIntegral.sub_eq_sum hv hv' (D := {g₀})
    (fun g hg' => by rwa [Finset.mem_singleton.1 hg'])
    fun g hg' hne => by rw [ho g hg' fun he => hne (Finset.mem_singleton.2 he)]
  rw [Finset.sum_singleton] at hvv
  have := hd (x := C' g₀) (by rwa [Real.dist_eq])
  rw [Real.dist_eq, sub_self, add_zero, ← hvv, add_sub_cancel] at this
  exact this

omit hζ in
/-- **In place of (I5)**, for a goal set with positive volumes: a transfer of capability from a goal
to one with at least the same density of capability `C(g)/μ(g)` raises power, for `ζ > 1`.

* `hg`, `hg'`, `hne`, `hδ`: `𝒢.carrier g`; `𝒢.carrier g'`; `g ≠ g'`; `0 < δ`
* `X`, `Γ`, `A`, `𝒢`, `lam`, `ζ`, `hlam`, `hμ`: as in `GoalSet.IsIndividualPowerReal.lt_of_le`
* `hζ`: `1 < ζ`
* `C`, `C'`, `i`, `i'`: the capabilities and the values of power (implicit)
* `h`, `h'`: `i` and `i'` are the values of power
* `h0`, `h0'`: no capability is negative
* `g`, `g'`: the goal that gives and the goal that receives (implicit), `hg`, `hg'`: they are goals,
  `hne`: they differ
* `δ`: the transfer (implicit), `hδ`: `0 < δ`
* `hd`: the density at `g` is at most the density at `g'`
* `he`, `he'`, `ho`: the capabilities after the transfer

The result is `i < i'`. -/
theorem GoalSet.IsIndividualPowerReal.lt_of_transfer (hζ : 1 < ζ) {C C' : Γ → ℝ} {i i' : ℝ}
    (h : 𝒢.IsIndividualPowerReal lam ζ C i) (h' : 𝒢.IsIndividualPowerReal lam ζ C' i')
    (h0 : ∀ g, 𝒢.carrier g → 0 ≤ C g) (h0' : ∀ g, 𝒢.carrier g → 0 ≤ C' g) {g g' : Γ}
    (hg : 𝒢.carrier g) (hg' : 𝒢.carrier g') (hne : g ≠ g') {δ : ℝ} (hδ : 0 < δ)
    (hd : C g / 𝒢.volume g ≤ C g' / 𝒢.volume g') (he : C' g = C g - δ) (he' : C' g' = C g' + δ)
    (ho : ∀ l, 𝒢.carrier l → l ≠ g → l ≠ g' → C' l = C l) : i < i' := by
  classical
  obtain ⟨v, hv, hpos, rfl⟩ := h
  obtain ⟨v', hv', hpos', rfl⟩ := h'
  have hvv := GoalFamily.HasIntegral.sub_eq_sum hv hv' (D := {g, g'}) (fun l hl => by
      rcases Finset.mem_insert.1 hl with rfl | hl
      · exact hg
      · rwa [Finset.mem_singleton.1 hl]) fun l hl hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [ho l hl hn.1 hn.2]
  rw [Finset.sum_pair hne, he, he'] at hvv
  have := goalContributionReal_transfer_lt hζ (hμ g hg) (hμ g' hg') hδ (he ▸ h0' g hg)
    (h0 g' hg') hd
  rw [lam_logb_lt_iff hlam hpos hpos']
  linarith

end Goals

end SafeAgents
