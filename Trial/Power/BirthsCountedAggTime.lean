import Trial.Power.BirthsCountedTime
import Trial.Power.BirthsCountedDemands

/-!
# Over-time aggregate power with situation-dependent effective weights

The present aggregate is an arbitrary `SafeAgents.Counted.Agg`.  Its powerlessness
is fed into the unchanged `Births.longLow` recursion.  The main results characterise
evaluation-independence first for an arbitrary aggregate and then for the divided
aggregate from `BirthsCountedAgg`, where the divisor is a function of total weight.
-/

namespace SafeAgents.CountedAggTime

open WholeAgg WholeLow Births

variable {S : Type}

/-- The present powerlessness associated with an aggregate power. -/
noncomputable def present (P : Counted.Agg S) (η : ℝ) {H : Type} [Fintype H]
    (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S) : ℝ :=
  lowOf η (P H w I s u)

/-- Long-term powerlessness at `u`, using the aggregate of the evaluation `s`. -/
noncomputable def lowFrom (F : Flow S) (p : LongPar) (P : Counted.Agg S)
    {H : Type} [Fintype H] (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S) : ℝ :=
  longLow F p (present P p.η w I s) u

/-- Long-term powerlessness evaluated at the same situation. -/
noncomputable def lowAt (F : Flow S) (p : LongPar) (P : Counted.Agg S)
    {H : Type} [Fintype H] (w : S → H → S → ℝ) (I : H → S → ℝ) (s : S) : ℝ :=
  lowFrom F p P w I s s

/-- The edge equation of the aggregate long-term recursion. -/
theorem lowFrom_edge (F : Flow S) (p : LongPar) (P : Counted.Agg S)
    {H : Type} [Fintype H] (w : S → H → S → ℝ) (I : H → S → ℝ) {s u : S}
    (hu : F.edge u) :
    lowFrom F p P w I s u = p.κ * present P p.η w I s u := by
  exact longLow_edge hu

/-- The discounted move equation of the aggregate long-term recursion. -/
theorem lowFrom_step (F : Flow S) (p : LongPar) (P : Counted.Agg S)
    {H : Type} [Fintype H] (w : S → H → S → ℝ) (I : H → S → ℝ) {s u : S}
    (hu : ¬ F.edge u) :
    lowFrom F p P w I s u = Meas.expect (F.next u) fun m =>
      p.κ * (1 - expFactor p.r m.1) * present P p.η w I s u +
        expFactor p.r m.1 * lowFrom F p P w I s m.2 := by
  exact longLow_step hu

/-- On the edge-only flow, long-term powerlessness is the present powerlessness. -/
theorem lowFrom_stays (p : LongPar) (P : Counted.Agg S)
    {H : Type} [Fintype H] (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S) :
    lowFrom stays p P w I s u = p.κ * present P p.η w I s u := by
  exact lowFrom_edge stays p P w I trivial

/-- **Evaluation-independence over time for an arbitrary aggregate.**  On the
domain of nonnegative power profiles used by `Counted.HasProfile`, the whole
long-term family is independent of the evaluation exactly when the present
aggregate power is independent of it.  Necessity uses the edge-only flow;
sufficiency uses the defining recursion for every flow. -/
theorem lowFrom_evalIndependent_iff_present (p : LongPar) (P : Counted.Agg S)
    {H : Type} [Fintype H] (w : S → H → S → ℝ) :
    (∀ (F : Flow S) (I : H → S → ℝ), (∀ h u, 0 ≤ I h u) →
      ∀ s s' u, lowFrom F p P w I s u = lowFrom F p P w I s' u) ↔
    (∀ (I : H → S → ℝ), (∀ h u, 0 ≤ I h u) →
      ∀ s s' u, P H w I s u = P H w I s' u) := by
  constructor
  · intro h I hI s s' u
    have e := h stays I hI s s' u
    rw [lowFrom_stays, lowFrom_stays] at e
    apply lowOf_inj p.η_pos.ne'
    exact mul_left_cancel₀ p.κ_pos.ne' e
  · intro h F I hI s s' u
    have hp : present P p.η w I s = present P p.η w I s' := by
      funext v
      exact congrArg (lowOf p.η) (h I hI s s' v)
    simp only [lowFrom, hp]

/-- The normalized coefficient when the divisor reads only the total weight. -/
noncomputable def divNormalized {H : Type} [Fintype H]
    (w : S → H → S → ℝ) (d : ℝ → ℝ) (s : S) (h : H) (u : S) : ℝ :=
  w s h u / d (∑ i, w s i u)

/-- The divided aggregate as a level of the explicit finite weighted sum. -/
theorem divided_eq_levelL (ξ : ℝ) (d : ℝ → ℝ) {H : Type} [Fintype H]
    (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S) :
    Counted.divided ξ d H w I s u =
      levelL ξ ((∑ h, w s h u * lowOf ξ (I h u)) / d (∑ h, w s h u)) := by
  unfold Counted.divided Births.dividedBy
  rw [Counted.aggLow_profile, Counted.profile_size]

/-- Move a total-weight divisor inside the weighted sum. -/
theorem divided_sum_eq_sum_divNormalized (ξ : ℝ) (d : ℝ → ℝ)
    {H : Type} [Fintype H] (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S) :
    (∑ h, w s h u * lowOf ξ (I h u)) / d (∑ h, w s h u) =
      ∑ h, divNormalized w d s h u * lowOf ξ (I h u) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  dsimp [divNormalized]
  ring

/-- A positive powerlessness at most one has nonnegative power. -/
theorem levelL_nonneg_of_le_one {ξ y : ℝ} (hξ : 0 < ξ) (hy : 0 < y) (h1 : y ≤ 1) :
    0 ≤ levelL ξ y := by
  have e : levelL ξ 1 = 0 := by rw [levelL, Real.logb_one, mul_zero]
  rwa [← e, levelL_le_iff hξ one_pos hy]

/-- Two linear forms that agree on all positive vectors with coordinates at most
one have the same coefficients.  The proof compares the constant `1/2` vector
with the vector that is one in one coordinate. -/
theorem eq_of_forall_unit_sum_mul_eq {H : Type} [Fintype H] {a b : H → ℝ}
    (h : ∀ x : H → ℝ, (∀ i, 0 < x i) → (∀ i, x i ≤ 1) →
      (∑ i, a i * x i) = ∑ i, b i * x i) (i : H) : a i = b i := by
  classical
  let x₀ : H → ℝ := fun _ => 1 / 2
  let x₁ : H → ℝ := fun j => if j = i then 1 else 1 / 2
  have hx₀ : ∀ j, 0 < x₀ j := by
    intro j
    dsimp [x₀]
    norm_num
  have hx₀1 : ∀ j, x₀ j ≤ 1 := by
    intro j
    dsimp [x₀]
    norm_num
  have hx₁ : ∀ j, 0 < x₁ j := by
    intro j
    dsimp [x₁]
    split_ifs <;> norm_num
  have hx₁1 : ∀ j, x₁ j ≤ 1 := by
    intro j
    dsimp [x₁]
    split_ifs <;> norm_num
  have h₀ := h x₀ hx₀ hx₀1
  have h₁ := h x₁ hx₁ hx₁1
  have hd : (∑ j, (a j - b j) * (x₁ j - x₀ j)) = 0 := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    linear_combination h₁ - h₀
  have hx : ∀ j, x₁ j - x₀ j = if j = i then 1 / 2 else 0 := by
    intro j
    dsimp [x₁, x₀]
    split_ifs <;> norm_num
  simp_rw [hx] at hd
  have hi : (a i - b i) * (1 / 2 : ℝ) = 0 := by simpa using hd
  exact sub_eq_zero.1 ((mul_eq_zero.1 hi).resolve_right (by norm_num))

/-- The total effective weight is positive. -/
theorem totalWeight_pos {H : Type} [Fintype H] [Nonempty H]
    {w : S → H → S → ℝ} (hw : ∀ s h u, 0 < w s h u) (s u : S) :
    0 < ∑ h, w s h u := by
  exact Finset.sum_pos (fun h _ => hw s h u) Finset.univ_nonempty

/-- The weighted powerlessness sum is positive. -/
theorem weightedSum_pos {ξ : ℝ} {H : Type} [Fintype H] [Nonempty H]
    {w : S → H → S → ℝ} (hw : ∀ s h u, 0 < w s h u)
    (I : H → S → ℝ) (s u : S) :
    0 < ∑ h, w s h u * lowOf ξ (I h u) := by
  exact Finset.sum_pos
    (fun h _ => mul_pos (hw s h u) (lowOf_pos _ _)) Finset.univ_nonempty

/-- The explicit divided sum is positive for positive weights and divisor. -/
theorem dividedSum_pos {ξ : ℝ} {H : Type} [Fintype H] [Nonempty H]
    {w : S → H → S → ℝ} (hw : ∀ s h u, 0 < w s h u)
    {d : ℝ → ℝ} (hd : ∀ N, 0 < N → 0 < d N) (I : H → S → ℝ) (s u : S) :
    0 < (∑ h, w s h u * lowOf ξ (I h u)) / d (∑ h, w s h u) := by
  exact div_pos (weightedSum_pos hw I s u) (hd _ (totalWeight_pos hw s u))

/-- **The over-time divided-aggregate characterisation.**  For positive
situation-dependent weights and a positive divisor `d` of their total weight,
the discounted long-term family is independent of the evaluation exactly when
every normalized coefficient `w s h u / d (∑ i, w s i u)` is independent of the
evaluation.  Only nonnegative power profiles are quantified, matching the domain
of `Counted.HasProfile`. -/
theorem lowFrom_divided_evalIndependent_iff_divNormalized
    (p : LongPar) {ξ : ℝ} (hξ : 0 < ξ) {H : Type} [Fintype H] [Nonempty H]
    (w : S → H → S → ℝ) (d : ℝ → ℝ)
    (hw : ∀ s h u, 0 < w s h u) (hd : ∀ N, 0 < N → 0 < d N) :
    (∀ (F : Flow S) (I : H → S → ℝ), (∀ h u, 0 ≤ I h u) →
      ∀ s s' u, lowFrom F p (Counted.divided ξ d) w I s u =
        lowFrom F p (Counted.divided ξ d) w I s' u) ↔
    ∀ s s' u h, divNormalized w d s h u = divNormalized w d s' h u := by
  constructor
  · intro h
    have hP := (lowFrom_evalIndependent_iff_present p (Counted.divided ξ d) w).1 h
    intro s s' u i
    apply eq_of_forall_unit_sum_mul_eq
      (a := fun h => divNormalized w d s h u)
      (b := fun h => divNormalized w d s' h u) ?_ i
    intro x hx hx1
    let I : H → S → ℝ := fun h _ => levelL ξ (x h)
    have hI : ∀ h v, 0 ≤ I h v := by
      intro h v
      exact levelL_nonneg_of_le_one hξ (hx h) (hx1 h)
    have e := hP I hI s s' u
    rw [divided_eq_levelL, divided_eq_levelL] at e
    have e' := congrArg (lowOf ξ) e
    rw [lowOf_levelL hξ.ne' (dividedSum_pos hw hd I s u),
      lowOf_levelL hξ.ne' (dividedSum_pos hw hd I s' u)] at e'
    rw [divided_sum_eq_sum_divNormalized, divided_sum_eq_sum_divNormalized] at e'
    have hlow (h : H) : lowOf ξ (I h u) = x h := by
      dsimp [I]
      exact lowOf_levelL hξ.ne' (hx h)
    simp_rw [hlow] at e'
    exact e'
  · intro hc
    apply (lowFrom_evalIndependent_iff_present p (Counted.divided ξ d) w).2
    intro I _ s s' u
    rw [divided_eq_levelL, divided_eq_levelL,
      divided_sum_eq_sum_divNormalized, divided_sum_eq_sum_divNormalized]
    apply congrArg (levelL ξ)
    apply Finset.sum_congr rfl
    intro h _
    rw [hc s s' u h]

end SafeAgents.CountedAggTime
