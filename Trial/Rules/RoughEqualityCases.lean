import Trial.Rules.RoughBoundedDifferences

/-!
# Equality cases for the finite-law range and Efron--Stein variance bounds

The one-coordinate results below isolate both inequalities in Popoviciu's
bound.  Equality forces the mean to be the midpoint of the range and every
point of positive mass to be an endpoint.  The final section records the
resulting equality instance for independent fair signed sums.
-/

namespace SafeAgents.Events.EqualityCases

open SafeAgents SafeAgents.Constrained Finset
open SafeAgents.Events.RangeBounds
open SafeAgents.Events.BlockProduct
open SafeAgents.Events.BoundedDifferencesSharpness

variable {Ω : Type}

/-- Centring a finite-law variance at an arbitrary point `a` leaves the
midpoint correction `(mean - a)²`. -/
theorem expect_variance_sub_midpoint {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ)
    (f : Ω → ℝ) (a : ℝ) :
    Meas.expect μ (fun ω => (f ω - Meas.expect μ f) ^ 2) =
      Meas.expect μ (fun ω => (f ω - a) ^ 2) -
        (Meas.expect μ f - a) ^ 2 := by
  let m := Meas.expect μ f
  have hcenter : Meas.expect μ (fun ω => f ω - a) = m - a := by
    dsimp [m]
    rw [expect_sub_fun, compound_expect_const, hμ.2, mul_one]
  change Meas.expect μ (fun ω => (f ω - m) ^ 2) =
    Meas.expect μ (fun ω => (f ω - a) ^ 2) - (m - a) ^ 2
  calc
    Meas.expect μ (fun ω => (f ω - m) ^ 2) =
        Meas.expect μ (fun ω => (f ω - a) ^ 2 +
          (-2 * (m - a)) * (f ω - a) + (m - a) ^ 2) := by
      apply Meas.expect_congr
      intro ω _
      ring
    _ = Meas.expect μ (fun ω => (f ω - a) ^ 2) - (m - a) ^ 2 := by
      rw [Meas.expect_add_fun, Meas.expect_add_fun, expect_mul_left,
        compound_expect_const, hμ.2, mul_one, hcenter]
      ring

/-- **Popoviciu equality case.**  For a finite probability law whose values
lie in `[lo, hi]` on its support, variance equals `(hi - lo)² / 4` exactly
when the mean is `(lo + hi) / 2` and every supported value is `lo` or `hi`.
Zero-mass points are deliberately irrelevant. -/
theorem expect_variance_eq_range_iff {μ : Meas ℝ Ω} (hμ : Meas.IsProb μ)
    {f : Ω → ℝ} {lo hi : ℝ}
    (hlo : ∀ ω ∈ μ.support, lo ≤ f ω) (hhi : ∀ ω ∈ μ.support, f ω ≤ hi) :
    Meas.expect μ (fun ω => (f ω - Meas.expect μ f) ^ 2) = (hi - lo) ^ 2 / 4 ↔
      Meas.expect μ f = (lo + hi) / 2 ∧
        ∀ ω ∈ μ.support, f ω = lo ∨ f ω = hi := by
  let a := (lo + hi) / 2
  let m := Meas.expect μ f
  let r := (hi - lo) / 2
  have hidentity : Meas.expect μ (fun ω => (f ω - m) ^ 2) =
      Meas.expect μ (fun ω => (f ω - a) ^ 2) - (m - a) ^ 2 := by
    simpa only [m, a] using expect_variance_sub_midpoint hμ f a
  have hpoint : ∀ ω ∈ μ.support, (f ω - a) ^ 2 ≤ r ^ 2 := by
    intro ω hω
    apply sq_le_sq'
    · have h₁ := hlo ω hω
      have h₂ := hhi ω hω
      dsimp [a, r]
      linarith
    · have h₁ := hlo ω hω
      have h₂ := hhi ω hω
      dsimp [a, r]
      linarith
  have hmean := Meas.expect_mono hμ.1 hpoint
  rw [compound_expect_const, hμ.2, mul_one] at hmean
  have hring : r ^ 2 = (hi - lo) ^ 2 / 4 := by
    dsimp [r]
    ring
  change Meas.expect μ (fun ω => (f ω - m) ^ 2) = (hi - lo) ^ 2 / 4 ↔
    m = a ∧ ∀ ω ∈ μ.support, f ω = lo ∨ f ω = hi
  constructor
  · intro heq
    rw [hidentity, ← hring] at heq
    have hd : (m - a) ^ 2 = 0 := by
      nlinarith [sq_nonneg (m - a)]
    have hm : m = a := by
      have hzero : m - a = 0 := sq_eq_zero_iff.mp hd
      linarith
    have hE : Meas.expect μ (fun ω => (f ω - a) ^ 2) = r ^ 2 := by
      nlinarith [sq_nonneg (m - a)]
    refine ⟨hm, fun ω hω => ?_⟩
    have hgap : Meas.expect μ (fun ω => r ^ 2 - (f ω - a) ^ 2) = 0 := by
      rw [expect_sub_fun, hE, compound_expect_const, hμ.2, mul_one, sub_self]
    have hsum : ∑ ω ∈ μ.support, μ ω * (r ^ 2 - (f ω - a) ^ 2) = 0 := by
      refine Eq.trans ?_ hgap
      apply Finset.sum_congr rfl
      intro x _
      rfl
    have hnonneg : ∀ x ∈ μ.support, 0 ≤ μ x * (r ^ 2 - (f x - a) ^ 2) := by
      intro x hx
      exact mul_nonneg (hμ.1 x) (sub_nonneg.2 (hpoint x hx))
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 hsum ω hω
    rcases mul_eq_zero.1 hzero with hμzero | hgapzero
    · exact absurd hμzero (Finsupp.mem_support_iff.1 hω)
    · have hfactor : (f ω - a - r) * (f ω - a + r) = 0 := by
        calc
          (f ω - a - r) * (f ω - a + r) = (f ω - a) ^ 2 - r ^ 2 := by ring
          _ = 0 := by linarith
      rcases mul_eq_zero.1 hfactor with h | h
      · right
        dsimp [a, r] at h
        linarith
      · left
        dsimp [a, r] at h
        linarith
  · rintro ⟨hm, hend⟩
    have hE : Meas.expect μ (fun ω => (f ω - a) ^ 2) = r ^ 2 := by
      calc
        Meas.expect μ (fun ω => (f ω - a) ^ 2) =
            Meas.expect μ (fun _ => r ^ 2) := by
          apply Meas.expect_congr
          intro ω hω
          rcases hend ω hω with h | h <;> rw [h] <;> dsimp [a, r] <;> ring
        _ = r ^ 2 := by rw [compound_expect_const, hμ.2, mul_one]
    calc
      Meas.expect μ (fun ω => (f ω - m) ^ 2) =
          Meas.expect μ (fun ω => (f ω - a) ^ 2) - (m - a) ^ 2 := hidentity
      _ = Meas.expect μ (fun ω => (f ω - a) ^ 2) := by rw [hm]; ring
      _ = r ^ 2 := hE
      _ = (hi - lo) ^ 2 / 4 := hring

variable {Ξ' : Type}

/-- **Weighted-sum Popoviciu equality case.**  This is the explicit finite-sum
version of `expect_variance_eq_range_iff`.  Values at points of zero weight do
not affect either side. -/
theorem weighted_variance_eq_range_iff {u : Finset Ξ'} {w : Ξ' → ℝ}
    (hw : w ∈ lawsOn u.toList) {f : Ξ' → ℝ} {lo hi : ℝ}
    (hlo : ∀ x ∈ u, lo ≤ f x) (hhi : ∀ x ∈ u, f x ≤ hi) :
    (∑ x ∈ u, w x * (f x - ∑ y ∈ u, w y * f y) ^ 2) = (hi - lo) ^ 2 / 4 ↔
      (∑ x ∈ u, w x * f x) = (lo + hi) / 2 ∧
        ∀ x, w x ≠ 0 → (f x = lo ∨ f x = hi) := by
  have hsupport (x : Ξ') : x ∈ (axisLaw u w hw).support ↔ w x ≠ 0 := by
    rw [axisLaw, Finsupp.mem_support_onFinset]
  have h := expect_variance_eq_range_iff (axisLaw_isProb hw) (f := f)
    (lo := lo) (hi := hi)
    (fun x hx => hlo x (Finsupp.support_onFinset_subset hx))
    (fun x hx => hhi x (Finsupp.support_onFinset_subset hx))
  simpa only [expect_axisLaw hw, hsupport, smul_eq_mul] using h

/-- Total weight assigned by a finite law to values equal to `a`. -/
noncomputable def endpointMass (u : Finset Ξ') (w : Ξ' → ℝ) (f : Ξ' → ℝ) (a : ℝ) : ℝ :=
  ∑ x ∈ u.filter (fun x => f x = a), w x

/-- If all positive-weight values are the two distinct endpoints, their masses
add to one. -/
theorem endpointMass_add_eq_one {u : Finset Ξ'} {w : Ξ' → ℝ}
    (hw : w ∈ lawsOn u.toList) {f : Ξ' → ℝ} {lo hi : ℝ} (hlt : lo < hi)
    (hend : ∀ x, w x ≠ 0 → (f x = lo ∨ f x = hi)) :
    endpointMass u w f lo + endpointMass u w f hi = 1 := by
  rw [← laws_sum hw]
  rw [endpointMass, endpointMass, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hwx : w x = 0
  · simp [hwx]
  · rcases hend x hwx with h | h
    · simp [h, hlt.ne, hlt.ne']
    · simp [h, hlt.ne, hlt.ne']

/-- If all positive-weight values are endpoints, the mean is the corresponding
two-endpoint mixture. -/
theorem weighted_mean_eq_endpointMass {u : Finset Ξ'} {w : Ξ' → ℝ}
    {f : Ξ' → ℝ} {lo hi : ℝ} (hlt : lo < hi)
    (hend : ∀ x, w x ≠ 0 → (f x = lo ∨ f x = hi)) :
    (∑ x ∈ u, w x * f x) =
      lo * endpointMass u w f lo + hi * endpointMass u w f hi := by
  let A : Ξ' → ℝ := fun x => if f x = lo then w x else 0
  let B : Ξ' → ℝ := fun x => if f x = hi then w x else 0
  have hA : (∑ x ∈ u, A x) = endpointMass u w f lo := by
    rw [endpointMass, Finset.sum_filter]
  have hB : (∑ x ∈ u, B x) = endpointMass u w f hi := by
    rw [endpointMass, Finset.sum_filter]
  calc
    (∑ x ∈ u, w x * f x) = ∑ x ∈ u, (lo * A x + hi * B x) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hwx : w x = 0
      · simp [A, B, hwx]
      · rcases hend x hwx with h | h
        · simp [A, B, h, hlt.ne, hlt.ne', mul_comm]
        · simp [A, B, h, hlt.ne, hlt.ne', mul_comm]
    _ = (∑ x ∈ u, lo * A x) + ∑ x ∈ u, hi * B x := Finset.sum_add_distrib
    _ = lo * (∑ x ∈ u, A x) + hi * (∑ x ∈ u, B x) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    _ = lo * endpointMass u w f lo + hi * endpointMass u w f hi := by rw [hA, hB]

/-- If each endpoint carries mass `1/2`, every positive-weight value is an
endpoint.  This also allows arbitrary zero-weight interior points. -/
theorem endpoint_of_endpointMass_eq_half {u : Finset Ξ'} {w : Ξ' → ℝ}
    (hw : w ∈ lawsOn u.toList) {f : Ξ' → ℝ} {lo hi : ℝ} (hlt : lo < hi)
    (hloMass : endpointMass u w f lo = 1 / 2)
    (hhiMass : endpointMass u w f hi = 1 / 2) :
    ∀ x, w x ≠ 0 → (f x = lo ∨ f x = hi) := by
  let A : Ξ' → ℝ := fun x => if f x = lo then w x else 0
  let B : Ξ' → ℝ := fun x => if f x = hi then w x else 0
  let R : Ξ' → ℝ := fun x => w x - A x - B x
  have hA : (∑ x ∈ u, A x) = endpointMass u w f lo := by
    rw [endpointMass, Finset.sum_filter]
  have hB : (∑ x ∈ u, B x) = endpointMass u w f hi := by
    rw [endpointMass, Finset.sum_filter]
  have hRnonneg : ∀ x, 0 ≤ R x := by
    intro x
    by_cases hlo : f x = lo
    · simp [R, A, B, hlo, hlt.ne, hlt.ne']
    · by_cases hhi : f x = hi
      · simp [R, A, B, hlo, hhi, hlt.ne, hlt.ne']
      · simpa [R, A, B, hlo, hhi] using hw.1 x
  have hRsum : (∑ x ∈ u, R x) = 0 := by
    calc
      (∑ x ∈ u, R x) = (∑ x ∈ u, w x) - (∑ x ∈ u, A x) - ∑ x ∈ u, B x := by
        simp only [R, Finset.sum_sub_distrib]
      _ = 1 - endpointMass u w f lo - endpointMass u w f hi := by
        rw [laws_sum hw, hA, hB]
      _ = 0 := by rw [hloMass, hhiMass]; norm_num
  intro x hwx
  have hxlist : x ∈ u.toList := by
    by_contra hx
    exact hwx (hw.2.1 x hx)
  have hx : x ∈ u := Finset.mem_toList.1 hxlist
  have hRzero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => hRnonneg y)).1 hRsum x hx
  by_cases hlo : f x = lo
  · exact Or.inl hlo
  · by_cases hhi : f x = hi
    · exact Or.inr hhi
    · have hzero : w x = 0 := by simpa [R, A, B, hlo, hhi] using hRzero
      exact absurd hzero hwx

/-- **Two-point equality case in endpoint-mass form.**  For `lo < hi`, the
Popoviciu bound is equality exactly when the total masses at `lo` and `hi` are
both `1/2`.  In particular, all other points have zero mass. -/
theorem weighted_variance_eq_range_iff_endpointMass {u : Finset Ξ'} {w : Ξ' → ℝ}
    (hw : w ∈ lawsOn u.toList) {f : Ξ' → ℝ} {lo hi : ℝ}
    (hlo : ∀ x ∈ u, lo ≤ f x) (hhi : ∀ x ∈ u, f x ≤ hi) (hlt : lo < hi) :
    (∑ x ∈ u, w x * (f x - ∑ y ∈ u, w y * f y) ^ 2) = (hi - lo) ^ 2 / 4 ↔
      endpointMass u w f lo = 1 / 2 ∧ endpointMass u w f hi = 1 / 2 := by
  rw [weighted_variance_eq_range_iff hw hlo hhi]
  constructor
  · rintro ⟨hm, hend⟩
    have hmass := endpointMass_add_eq_one hw hlt hend
    have hmean := weighted_mean_eq_endpointMass (u := u) (w := w) (f := f) hlt hend
    have hmix : lo * endpointMass u w f lo + hi * endpointMass u w f hi =
        (lo + hi) / 2 := by rw [← hmean]; exact hm
    have hfactor : (hi - lo) * (endpointMass u w f hi - 1 / 2) = 0 := by
      linear_combination hmix - lo * hmass
    have hq : endpointMass u w f hi = 1 / 2 := by
      have hzero : endpointMass u w f hi - 1 / 2 = 0 :=
        (mul_eq_zero.1 hfactor).resolve_left (sub_ne_zero.mpr hlt.ne')
      linarith
    have hp : endpointMass u w f lo = 1 / 2 := by linarith
    exact ⟨hp, hq⟩
  · rintro ⟨hp, hq⟩
    have hend := endpoint_of_endpointMass_eq_half hw hlt hp hq
    have hmean := weighted_mean_eq_endpointMass (u := u) (w := w) (f := f) hlt hend
    refine ⟨?_, hend⟩
    rw [hmean, hp, hq]
    ring

/-- If a total is decomposed into a weighted average bounded by `A` and a
second term bounded by `B`, equality with `A + B` holds exactly when both
bounds are equalities.  Only positive-weight points matter in the average. -/
theorem weighted_add_eq_iff_of_le {u : Finset Ξ'} {w : Ξ' → ℝ}
    (hw : w ∈ lawsOn u.toList) (v : Ξ' → ℝ) (A B V axis : ℝ)
    (hv : ∀ x ∈ u, v x ≤ A) (haxis : axis ≤ B)
    (hdecomp : V = (∑ x ∈ u, w x * v x) + axis) :
    V = A + B ↔ (∀ x ∈ u, w x ≠ 0 → v x = A) ∧ axis = B := by
  have hsumLe : (∑ x ∈ u, w x * v x) ≤ A := by
    calc
      (∑ x ∈ u, w x * v x) ≤ ∑ x ∈ u, w x * A := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left (hv x hx) (hw.1 x)
      _ = A := by rw [← Finset.sum_mul, laws_sum hw, one_mul]
  constructor
  · intro hV
    have hsumEq : (∑ x ∈ u, w x * v x) = A := by linarith
    have haxisEq : axis = B := by linarith
    refine ⟨?_, haxisEq⟩
    have hdefsum : (∑ x ∈ u, w x * (A - v x)) = 0 := by
      calc
        (∑ x ∈ u, w x * (A - v x)) =
            (∑ x ∈ u, w x * A) - ∑ x ∈ u, w x * v x := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro x _
          ring
        _ = A - ∑ x ∈ u, w x * v x := by
          rw [← Finset.sum_mul, laws_sum hw, one_mul]
        _ = 0 := by rw [hsumEq]; ring
    intro x hx hwx
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun y hy =>
      mul_nonneg (hw.1 y) (sub_nonneg.2 (hv y hy)))).1 hdefsum x hx
    have hsub : A - v x = 0 := (mul_eq_zero.1 hzero).resolve_left hwx
    linarith
  · rintro ⟨hvEq, haxisEq⟩
    have hsumEq : (∑ x ∈ u, w x * v x) = A := by
      calc
        (∑ x ∈ u, w x * v x) = ∑ x ∈ u, w x * A := by
          apply Finset.sum_congr rfl
          intro x hx
          by_cases hwx : w x = 0
          · simp [hwx]
          · rw [hvEq x hx hwx]
        _ = A := by rw [← Finset.sum_mul, laws_sum hw, one_mul]
    rw [hdecomp, hsumEq, haxisEq]

/-- A fair signed sum uses all coordinates (and hence satisfies the `UsesOnly`
hypothesis with `s = univ`). -/
theorem fairSignedSum_usesOnly_univ {J : Type} [Fintype J] (c : J → ℝ) :
    UsesOnly (fairSignedSum c) (Finset.univ : Finset J) := by
  intro θ θ' hθ
  have heq : θ = θ' := funext fun j => hθ j (Finset.mem_univ j)
  rw [heq]

/-- **The fair signed sum attains the sharp Efron--Stein bound.**  This is an
equality in `drawMean_variance_le_sum_sq_of_usesOnly`, with influence vector
`fun j => |c j|`, not merely a separate second-moment computation. -/
theorem fairSignedSum_attains_variance_bound {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) :
    drawMean (fairSupport J) (fairWeight J) (fun θ =>
      (fairSignedSum c θ - drawMean (fairSupport J) (fairWeight J)
        (fairSignedSum c)) ^ 2) =
      (1 / 4 : ℝ) * ∑ j ∈ (Finset.univ : Finset J), |c j| ^ 2 := by
  let d : J → ℝ := fun j => |c j|
  have hInf : CoordinateInfluence (fairSignedSum c) d := by
    intro j θ θ' h
    exact fairSignedSum_influence c h
  have hbound := drawMean_variance_le_sum_sq_of_usesOnly
    (fairWeight_mem J) (Finset.univ : Finset J) (fairSignedSum c) d
    (fairSignedSum_usesOnly_univ c) hInf
  apply le_antisymm
  · simpa only [d] using hbound
  · simpa only [d] using (fairSignedSum_variance c).symm.le

variable {J Ξ : Type} [Fintype J] [DecidableEq J]
  {t : J → Finset Ξ} {w : J → Ξ → ℝ}

/-- Mean of `f` over all coordinates after fixing coordinate `i` to `x`. -/
noncomputable def efronConditionalMean (t : J → Finset Ξ) (w : J → Ξ → ℝ)
    (i : J) (f : (J → Ξ) → ℝ) (x : Ξ) : ℝ :=
  drawMean t w fun θ => f (Function.update θ i x)

/-- Conditional variance about `efronConditionalMean` after fixing coordinate
`i` to `x`.  The remaining coordinates still have their original product law. -/
noncomputable def efronConditionalVariance (t : J → Finset Ξ) (w : J → Ξ → ℝ)
    (i : J) (f : (J → Ξ) → ℝ) (x : Ξ) : ℝ :=
  drawMean t w fun θ => (f (Function.update θ i x) -
    efronConditionalMean t w i f x) ^ 2

/-- **Exact equality criterion for one Efron--Stein insertion step.**  With
`i ∉ s`, equality in the bound on `insert i s` holds iff every positive-mass
conditional variance attains the bound on `s`, and the variance of the
conditional means attains `c i² / 4`.  Iterating this gives a precise
coordinate-by-coordinate equality analysis. -/
theorem drawMean_variance_eq_sum_sq_insert_iff [DecidableEq Ξ]
    (hw : w ∈ lawsOf t) {i : J} {s : Finset J} (hi : i ∉ s)
    {f : (J → Ξ) → ℝ} {c : J → ℝ}
    (hf : UsesOnly f (insert i s)) (hInf : CoordinateInfluence f c) :
    drawMean t w (fun θ => (f θ - drawMean t w f) ^ 2) =
        (1 / 4 : ℝ) * ∑ j ∈ insert i s, c j ^ 2 ↔
      (∀ x ∈ t i, w i x ≠ 0 →
        efronConditionalVariance t w i f x = (1 / 4 : ℝ) * ∑ j ∈ s, c j ^ 2) ∧
      (∑ x ∈ t i, w i x *
        (efronConditionalMean t w i f x - drawMean t w f) ^ 2) = c i ^ 2 / 4 := by
  let F : Ξ → (J → Ξ) → ℝ := fun x θ => f (Function.update θ i x)
  let m : Ξ → ℝ := efronConditionalMean t w i f
  let μ : ℝ := drawMean t w f
  let A : ℝ := (1 / 4 : ℝ) * ∑ j ∈ s, c j ^ 2
  change drawMean t w (fun θ => (f θ - μ) ^ 2) =
      (1 / 4 : ℝ) * ∑ j ∈ insert i s, c j ^ 2 ↔
    (∀ x ∈ t i, w i x ≠ 0 → efronConditionalVariance t w i f x = A) ∧
      (∑ x ∈ t i, w i x * (m x - μ) ^ 2) = c i ^ 2 / 4
  have hc : ∀ j, 0 ≤ c j := coordinateInfluence_nonneg hw hInf
  have hμ : μ = ∑ x ∈ t i, w i x * m x := by
    simpa only [μ, m, F, efronConditionalMean] using drawMean_split hw i f
  have hFuses (x : Ξ) : UsesOnly (F x) s := usesOnly_update_insert hi hf x
  have hFinf (x : Ξ) : CoordinateInfluence (F x) c :=
    coordinateInfluence_update hInf hc i x
  have hcond : ∀ x ∈ t i, efronConditionalVariance t w i f x ≤ A := by
    intro x _
    simpa only [efronConditionalVariance, efronConditionalMean, F, m, A] using
      (drawMean_variance_le_sum_sq_of_usesOnly hw s (F x) c (hFuses x) (hFinf x))
  have hmean_sub (x : Ξ) : drawMean t w (fun θ => F x θ - m x) = 0 := by
    rw [drawMean_sub, drawMean_const hw]
    dsimp [m, F, efronConditionalMean]
    exact sub_self _
  have hdecomp (x : Ξ) : drawMean t w (fun θ => (F x θ - μ) ^ 2) =
      efronConditionalVariance t w i f x + (m x - μ) ^ 2 := by
    change drawMean t w (fun θ => (F x θ - μ) ^ 2) =
      drawMean t w (fun θ => (F x θ - m x) ^ 2) + (m x - μ) ^ 2
    have hfun : (fun θ => (F x θ - μ) ^ 2) =
        (fun θ => (F x θ - m x) ^ 2 +
          (2 * (m x - μ)) * (F x θ - m x) + (m x - μ) ^ 2) := by
      funext θ
      ring
    rw [hfun, drawMean_add, drawMean_add, drawMean_mul, drawMean_const hw, hmean_sub]
    ring
  have hmpair : ∀ x ∈ t i, ∀ y ∈ t i, |m x - m y| ≤ c i := by
    intro x hx y hy
    have hpoint : ∀ θ ∈ Fintype.piFinset t, |F x θ - F y θ| ≤ c i := by
      intro θ hθ
      dsimp [F]
      apply hInf i
      intro k hki
      rw [Function.update_of_ne hki, Function.update_of_ne hki]
    have hlo : drawMean t w (fun _ => -c i) ≤
        drawMean t w (fun θ => F x θ - F y θ) := by
      apply drawMean_mono hw
      intro θ hθ
      exact (abs_le.mp (hpoint θ hθ)).1
    have hhi : drawMean t w (fun θ => F x θ - F y θ) ≤
        drawMean t w (fun _ => c i) := by
      apply drawMean_mono hw
      intro θ hθ
      exact (abs_le.mp (hpoint θ hθ)).2
    have hsub : drawMean t w (fun θ => F x θ - F y θ) = m x - m y := by
      rw [drawMean_sub]
      rfl
    rw [drawMean_const hw, hsub] at hlo
    rw [drawMean_const hw, hsub] at hhi
    exact abs_le.mpr ⟨hlo, hhi⟩
  have haxis : (∑ x ∈ t i, w i x * (m x - μ) ^ 2) ≤ c i ^ 2 / 4 := by
    have h := weighted_variance_le_of_pairwise (hw i) (f := m) (c := c i) hmpair
    rwa [← hμ] at h
  have hsplit : drawMean t w (fun θ => (f θ - μ) ^ 2) =
      ∑ x ∈ t i, w i x * drawMean t w (fun θ => (F x θ - μ) ^ 2) := by
    simpa only [F] using drawMean_split hw i (fun θ => (f θ - μ) ^ 2)
  have hdecompTotal : drawMean t w (fun θ => (f θ - μ) ^ 2) =
      (∑ x ∈ t i, w i x * efronConditionalVariance t w i f x) +
        ∑ x ∈ t i, w i x * (m x - μ) ^ 2 := by
    rw [hsplit]
    calc
      (∑ x ∈ t i, w i x * drawMean t w (fun θ => (F x θ - μ) ^ 2)) =
          ∑ x ∈ t i, w i x *
            (efronConditionalVariance t w i f x + (m x - μ) ^ 2) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [hdecomp]
      _ = (∑ x ∈ t i, w i x * efronConditionalVariance t w i f x) +
          ∑ x ∈ t i, w i x * (m x - μ) ^ 2 := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib]
  have htotal : (1 / 4 : ℝ) * ∑ j ∈ insert i s, c j ^ 2 = A + c i ^ 2 / 4 := by
    rw [Finset.sum_insert hi]
    dsimp [A]
    ring
  rw [htotal]
  exact weighted_add_eq_iff_of_le (hw i)
    (fun x => efronConditionalVariance t w i f x) A (c i ^ 2 / 4)
    (drawMean t w (fun θ => (f θ - μ) ^ 2))
    (∑ x ∈ t i, w i x * (m x - μ) ^ 2) hcond haxis hdecompTotal

end SafeAgents.Events.EqualityCases
