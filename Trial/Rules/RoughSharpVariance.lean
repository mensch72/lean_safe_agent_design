import Trial.Rules.RoughCommonShock

/-!
# Sharpness and scope of bounded-differences variance bounds

This file uses `SafeAgents.drawMean`, the finite product expectation from
`Trial/Rules/RoughApart.lean`, directly.  It proves that the constant `1/4` is
attained and records the common-shock obstruction to inferring a whole-play
bound from one-step discrepancies alone.
-/

namespace SafeAgents.Events.BoundedDifferencesSharpness

open Hierarchy Constrained Finset

variable {J Ξ : Type} [Fintype J] [DecidableEq J]

/-- The product expectation of a product of coordinate functions factorises.
This is the finite-product Fubini identity underlying all computations below. -/
theorem drawMean_prod (t : J → Finset Ξ) (w : J → Ξ → ℝ) (g : J → Ξ → ℝ) :
    drawMean t w (fun θ => ∏ j, g j (θ j)) =
      ∏ j, ∑ x ∈ t j, w j x * g j x := by
  unfold drawMean joint
  rw [Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro θ _
  rw [Finset.prod_mul_distrib]

/-- Factorisation over any finite subset of coordinates.  Coordinates outside
the subset contribute their total mass, which is one. -/
theorem drawMean_prod_subset {t : J → Finset Ξ} {w : J → Ξ → ℝ}
    (hw : w ∈ lawsOf t) (s : Finset J) (g : J → Ξ → ℝ) :
    drawMean t w (fun θ => ∏ j ∈ s, g j (θ j)) =
      ∏ j ∈ s, ∑ x ∈ t j, w j x * g j x := by
  let g' : J → Ξ → ℝ := fun j x => if j ∈ s then g j x else 1
  have hleft : (fun θ : J → Ξ => ∏ j, g' j (θ j)) =
      (fun θ : J → Ξ => ∏ j ∈ s, g j (θ j)) := by
    funext θ
    symm
    apply Finset.prod_subset_one_on_sdiff (Finset.subset_univ s)
    · intro j hj
      have hjs : j ∉ s := (Finset.mem_sdiff.1 hj).2
      simp [g', hjs]
    · intro j hj
      simp [g', hj]
  rw [← hleft, drawMean_prod]
  symm
  apply Finset.prod_subset_one_on_sdiff (Finset.subset_univ s)
  · intro j hj
    have hjs : j ∉ s := (Finset.mem_sdiff.1 hj).2
    simp only [g', ite_eq_right hjs, mul_one]
    exact lawsOf_sum hw j
  · intro j hj
    simp [g', hj]

/-- The product expectation of one coordinate function is its one-dimensional
weighted sum. -/
theorem drawMean_coord {t : J → Finset Ξ} {w : J → Ξ → ℝ}
    (hw : w ∈ lawsOf t) (g : J → Ξ → ℝ) (i : J) :
    drawMean t w (fun θ => g i (θ i)) = ∑ x ∈ t i, w i x * g i x := by
  simpa using drawMean_prod_subset hw ({i} : Finset J) g

/-- At two distinct coordinates, the product expectation factorises. -/
theorem drawMean_pair_of_ne {t : J → Finset Ξ} {w : J → Ξ → ℝ}
    (hw : w ∈ lawsOf t) {i j : J} (hij : i ≠ j) (u v : J → Ξ → ℝ) :
    drawMean t w (fun θ => u i (θ i) * v j (θ j)) =
      (∑ x ∈ t i, w i x * u i x) * ∑ x ∈ t j, w j x * v j x := by
  simpa [hij, Ne.symm hij] using
    (drawMean_prod_subset hw ({i, j} : Finset J)
      (fun k x => if k = i then u k x else v k x))

/-- `drawMean` is linear over a finite sum, without any probability hypothesis. -/
theorem drawMean_finset_sum (t : J → Finset Ξ) (w : J → Ξ → ℝ)
    (s : Finset J) (F : J → (J → Ξ) → ℝ) :
    drawMean t w (fun θ => ∑ j ∈ s, F j θ) =
      ∑ j ∈ s, drawMean t w (F j) := by
  unfold drawMean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Two equally likely Boolean errors for every part. -/
def fairSupport (J : Type) (_ : J) : Finset Bool := Finset.univ

/-- The fair weight on each Boolean error. -/
noncomputable def fairWeight (J : Type) (_ : J) (_ : Bool) : ℝ := 1 / 2

/-- The fair Boolean weights form an independent product law. -/
theorem fairWeight_mem (J : Type) [Fintype J] [DecidableEq J] :
    fairWeight J ∈ lawsOf (fairSupport J) := by
  intro j
  refine ⟨fun _ => by unfold fairWeight; norm_num, ?_, ?_⟩
  · intro x hx
    exact absurd (Finset.mem_toList.2 (Finset.mem_univ x)) hx
  · rw [Finset.sum_map_toList]
    show ∑ x : Bool, fairWeight J j x = 1
    rw [Fintype.sum_bool]
    unfold fairWeight
    norm_num

/-- A centred fair sign: the two values are `-1/2` and `1/2`. -/
noncomputable def fairSign (b : Bool) : ℝ := if b then 1 / 2 else -1 / 2

/-- A sum of independent centred fair signs with coordinate scales `c`. -/
noncomputable def fairSignedSum {J : Type} [Fintype J] (c : J → ℝ) (θ : J → Bool) : ℝ :=
  ∑ j, c j * fairSign (θ j)

/-- One centred fair sign has weighted mean zero. -/
theorem fairSign_weighted_mean {J : Type} [Fintype J] [DecidableEq J] (j : J) :
    ∑ x ∈ fairSupport J j, fairWeight J j x * fairSign x = 0 := by
  norm_num [fairSupport, fairWeight, fairSign, Fintype.sum_bool]

/-- One scaled centred fair sign has weighted mean zero. -/
theorem fairScaledSign_weighted_mean {J : Type} [Fintype J] [DecidableEq J]
    (c : ℝ) (j : J) :
    ∑ x ∈ fairSupport J j, fairWeight J j x * (c * fairSign x) = 0 := by
  calc
    _ = c * ∑ x ∈ fairSupport J j, fairWeight J j x * fairSign x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = 0 := by rw [fairSign_weighted_mean, mul_zero]

/-- One scaled centred fair sign has weighted second moment `c²/4`. -/
theorem fairSign_weighted_sq {J : Type} [Fintype J] [DecidableEq J]
    (c : ℝ) (j : J) :
    ∑ x ∈ fairSupport J j, fairWeight J j x * (c * fairSign x) ^ 2 = c ^ 2 / 4 := by
  norm_num [fairSupport, fairWeight, fairSign, Fintype.sum_bool]
  ring

/-- The fair signed sum is centred. -/
theorem fairSignedSum_mean {J : Type} [Fintype J] [DecidableEq J] (c : J → ℝ) :
    drawMean (fairSupport J) (fairWeight J) (fairSignedSum c) = 0 := by
  classical
  unfold fairSignedSum
  rw [drawMean_finset_sum]
  apply Finset.sum_eq_zero
  intro j _
  rw [drawMean_mul, drawMean_coord (fairWeight_mem J)
    (fun _ x => fairSign x) j, fairSign_weighted_mean, mul_zero]

/-- Expansion of the square of a fair signed sum into coordinate pairs. -/
theorem fairSignedSum_sq_expand {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) (θ : J → Bool) :
    fairSignedSum c θ ^ 2 =
      ∑ i, ∑ j, (c i * fairSign (θ i)) * (c j * fairSign (θ j)) := by
  unfold fairSignedSum
  rw [pow_two, Fintype.sum_mul_sum]

/-- A diagonal coordinate pair has expectation `c_i²/4`. -/
theorem fairSignedPair_diagonal {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) (i : J) :
    drawMean (fairSupport J) (fairWeight J)
        (fun θ => (c i * fairSign (θ i)) * (c i * fairSign (θ i))) = c i ^ 2 / 4 := by
  have h := drawMean_coord (fairWeight_mem J)
    (fun k x => (c k * fairSign x) ^ 2) i
  rw [show (fun θ : J → Bool => (c i * fairSign (θ i)) * (c i * fairSign (θ i))) =
      (fun θ => (c i * fairSign (θ i)) ^ 2) by funext θ; ring]
  rw [h]
  exact fairSign_weighted_sq (c i) i

/-- An off-diagonal coordinate pair has expectation zero by independence. -/
theorem fairSignedPair_offDiagonal {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) {i j : J} (hij : i ≠ j) :
    drawMean (fairSupport J) (fairWeight J)
        (fun θ => (c i * fairSign (θ i)) * (c j * fairSign (θ j))) = 0 := by
  rw [drawMean_pair_of_ne (fairWeight_mem J) hij
    (fun _ x => c i * fairSign x) (fun _ x => c j * fairSign x)]
  rw [fairScaledSign_weighted_mean, fairScaledSign_weighted_mean, zero_mul]

/-- **Exact second moment for arbitrarily many independent fair coordinates.**
All off-diagonal terms vanish and each diagonal term is `c_i²/4`. -/
theorem fairSignedSum_secondMoment {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) :
    drawMean (fairSupport J) (fairWeight J) (fun θ => fairSignedSum c θ ^ 2) =
      (1 / 4 : ℝ) * ∑ j, c j ^ 2 := by
  classical
  calc
    _ = drawMean (fairSupport J) (fairWeight J) (fun θ =>
        ∑ i, ∑ j, (c i * fairSign (θ i)) * (c j * fairSign (θ j))) := by
      apply drawMean_congr
      intro θ _
      exact fairSignedSum_sq_expand c θ
    _ = ∑ i, drawMean (fairSupport J) (fairWeight J) (fun θ =>
        ∑ j, (c i * fairSign (θ i)) * (c j * fairSign (θ j))) := by
      rw [drawMean_finset_sum]
    _ = ∑ i, ∑ j, drawMean (fairSupport J) (fairWeight J) (fun θ =>
        (c i * fairSign (θ i)) * (c j * fairSign (θ j))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [drawMean_finset_sum]
    _ = ∑ i, c i ^ 2 / 4 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (fun j _ hji => fairSignedPair_offDiagonal c (Ne.symm hji)),
        fairSignedPair_diagonal]
    _ = (1 / 4 : ℝ) * ∑ j, c j ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- **The bounded-differences constant `1/4` is sharp for every finite `J`
and every influence vector.**  The coordinate influences of `fairSignedSum c`
are bounded by `|c j|`, and its variance is exactly `(1/4) ∑ j, |c j|²`. -/
theorem fairSignedSum_variance {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) :
    drawMean (fairSupport J) (fairWeight J) (fun θ =>
      (fairSignedSum c θ - drawMean (fairSupport J) (fairWeight J)
        (fairSignedSum c)) ^ 2) = (1 / 4 : ℝ) * ∑ j, |c j| ^ 2 := by
  rw [fairSignedSum_mean]
  simp only [sub_zero]
  rw [fairSignedSum_secondMoment]
  simp only [sq_abs]

/-- Two centred fair signs differ by at most one. -/
theorem fairSign_sub_abs_le (x y : Bool) : |fairSign x - fairSign y| ≤ 1 := by
  cases x <;> cases y <;> norm_num [fairSign]

/-- Changing one coordinate of a fair signed sum changes it by at most the
absolute scale of that coordinate. -/
theorem fairSignedSum_update_influence {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) (θ : J → Bool) (j₀ : J) (x : Bool) :
    |fairSignedSum c (Function.update θ j₀ x) - fairSignedSum c θ| ≤ |c j₀| := by
  classical
  unfold fairSignedSum
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem j₀ (Finset.mem_univ j₀) (by
    intro j _ hj
    rw [Function.update_of_ne hj]
    ring)]
  simp only [Function.update_self]
  rw [show c j₀ * fairSign x - c j₀ * fairSign (θ j₀) =
    c j₀ * (fairSign x - fairSign (θ j₀)) by ring, abs_mul]
  calc
    |c j₀| * |fairSign x - fairSign (θ j₀)| ≤ |c j₀| * 1 :=
      mul_le_mul_of_nonneg_left (fairSign_sub_abs_le _ _) (abs_nonneg _)
    _ = |c j₀| := mul_one _

/-- The coordinate-influence hypothesis for a fair signed sum. -/
theorem fairSignedSum_influence {J : Type} [Fintype J] [DecidableEq J]
    (c : J → ℝ) {θ θ' : J → Bool} {j₀ : J}
    (h : ∀ j, j ≠ j₀ → θ j = θ' j) :
    |fairSignedSum c θ - fairSignedSum c θ'| ≤ |c j₀| := by
  have heq : θ' = Function.update θ j₀ (θ' j₀) := by
    funext j
    by_cases hj : j = j₀
    · subst j
      simp
    · rw [Function.update_of_ne hj, h j hj]
  rw [heq]
  simpa [abs_sub_comm] using fairSignedSum_update_influence c θ j₀ (θ' j₀)

/-- Sum over the two functions `Unit → Bool`. -/
theorem sum_unit_bool (F : (Unit → Bool) → ℝ) :
    ∑ θ, F θ = F (fun _ => true) + F (fun _ => false) := by
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
  rfl

/-- `drawMean` for one fair Boolean coordinate, written explicitly. -/
theorem drawMean_unit_fair (F : (Unit → Bool) → ℝ) :
    drawMean (fairSupport Unit) (fairWeight Unit) F =
      (F (fun _ => true) + F (fun _ => false)) / 2 := by
  unfold drawMean joint fairSupport fairWeight
  rw [Fintype.piFinset_univ]
  change (∑ θ, (∏ _j : Unit, (1 / 2 : ℝ)) * F θ) = _
  rw [sum_unit_bool]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_unique, pow_one]
  ring

/-- One fair Bernoulli coordinate, scaled by `c`. -/
def oneBernoulli (c : ℝ) (θ : Unit → Bool) : ℝ :=
  c * if θ () then 1 else 0

/-- The mean of one scaled fair Bernoulli coordinate. -/
theorem oneBernoulli_mean (c : ℝ) :
    drawMean (fairSupport Unit) (fairWeight Unit) (oneBernoulli c) = c / 2 := by
  rw [drawMean_unit_fair]
  simp only [oneBernoulli]
  norm_num

/-- **The constant `1/4` is attained.**  One fair Bernoulli coordinate with
influence `|c|` has variance exactly `c²/4`. -/
theorem oneBernoulli_variance (c : ℝ) :
    drawMean (fairSupport Unit) (fairWeight Unit)
        (fun θ => (oneBernoulli c θ - drawMean (fairSupport Unit) (fairWeight Unit)
          (oneBernoulli c)) ^ 2) = (1 / 4 : ℝ) * |c| ^ 2 := by
  rw [oneBernoulli_mean]
  rw [drawMean_unit_fair]
  simp only [oneBernoulli]
  norm_num
  ring

/-- Changing the sole coordinate changes `oneBernoulli c` by at most `|c|`. -/
theorem oneBernoulli_influence (c : ℝ) (θ θ' : Unit → Bool) :
    |oneBernoulli c θ - oneBernoulli c θ'| ≤ |c| := by
  cases h : θ () <;> cases h' : θ' () <;>
    simp [oneBernoulli, h, h']

end SafeAgents.Events.BoundedDifferencesSharpness
