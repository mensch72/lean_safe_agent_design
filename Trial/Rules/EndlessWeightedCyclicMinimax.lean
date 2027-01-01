import Trial.Rules.EndlessWeightedCyclicEntropicTropical
import Mathlib

set_option linter.deprecated false

/-!
# Mixed-strategy minimax semantics for weighted cyclic rooms

A local finite zero-sum game has a bilinear payoff on the two standard
simplices.  We prove existence of a mixed saddle with Sion's theorem, define
the lower and upper values as security levels, and derive determinacy.  The
result is then used for discounted Bellman operators on a finite cycle.
-/

namespace SafeAgents.OpenHier.MinimaxCyclic.M10

open Set Filter Topology Function
open SafeAgents.OpenHier.WeightedCyclicCoupling
open SafeAgents.OpenHier.WeightedCyclicOperator
open SafeAgents.OpenHier.EntropicTropicalM8
open scoped BigOperators Matrix Matrix.Norms.Operator

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The expected payoff when the maximizing player uses `x` and the minimizing
player uses `y`. -/
def gamePayoff (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : ℝ :=
  x ⬝ᵥ A *ᵥ y

@[simp] theorem gamePayoff_add_left (A : Matrix ι κ ℝ) (x₁ x₂ : ι → ℝ) (y : κ → ℝ) :
    gamePayoff A (x₁ + x₂) y = gamePayoff A x₁ y + gamePayoff A x₂ y := by
  exact add_dotProduct _ _ _

@[simp] theorem gamePayoff_add_right (A : Matrix ι κ ℝ) (x : ι → ℝ) (y₁ y₂ : κ → ℝ) :
    gamePayoff A x (y₁ + y₂) = gamePayoff A x y₁ + gamePayoff A x y₂ := by
  unfold gamePayoff
  rw [Matrix.mulVec_add, dotProduct_add]

@[simp] theorem gamePayoff_smul_left (A : Matrix ι κ ℝ) (c : ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    gamePayoff A (c • x) y = c * gamePayoff A x y := by
  unfold gamePayoff
  rw [smul_dotProduct]
  rfl

@[simp] theorem gamePayoff_smul_right (A : Matrix ι κ ℝ) (c : ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    gamePayoff A x (c • y) = c * gamePayoff A x y := by
  unfold gamePayoff
  rw [Matrix.mulVec_smul, dotProduct_smul]
  rfl

theorem continuous_gamePayoff_left (A : Matrix ι κ ℝ) (y : κ → ℝ) :
    Continuous (fun x : ι → ℝ => gamePayoff A x y) := by
  unfold gamePayoff
  fun_prop

theorem continuous_gamePayoff_right (A : Matrix ι κ ℝ) (x : ι → ℝ) :
    Continuous (fun y : κ → ℝ => gamePayoff A x y) := by
  unfold gamePayoff
  fun_prop

/-- A mixed saddle: `x` maximizes the guaranteed payoff and `y` minimizes the
largest payoff against it. -/
def IsMixedSaddle (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) : Prop :=
  x ∈ stdSimplex ℝ ι ∧ y ∈ stdSimplex ℝ κ ∧
    (∀ x' ∈ stdSimplex ℝ ι, gamePayoff A x' y ≤ gamePayoff A x y) ∧
    (∀ y' ∈ stdSimplex ℝ κ, gamePayoff A x y ≤ gamePayoff A x y')

theorem stdSimplex_nonempty (ι : Type*) [Fintype ι] [Nonempty ι] :
    (stdSimplex ℝ ι).Nonempty := by
  classical
  exact ⟨Pi.single (Classical.arbitrary ι) 1, single_mem_stdSimplex ℝ _⟩

theorem weighted_average_le_max {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a * p + b * q ≤ max p q := by
  calc
    a * p + b * q ≤ a * max p q + b * max p q :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
    _ = max p q := by rw [← add_mul, hab, one_mul]

theorem min_le_weighted_average {a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : min p q ≤ a * p + b * q := by
  calc
    min p q = a * min p q + b * min p q := by rw [← add_mul, hab, one_mul]
    _ ≤ a * p + b * q :=
      add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)

theorem quasiconvex_gamePayoff_right (A : Matrix ι κ ℝ) (x : ι → ℝ) :
    QuasiconvexOn ℝ (stdSimplex ℝ κ) (fun y => gamePayoff A x y) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_stdSimplex ℝ κ, ?_⟩
  intro y₁ _ y₂ _ a b ha hb hab
  rw [show a • y₁ + b • y₂ = a • y₁ + b • y₂ from rfl,
    gamePayoff_add_right, gamePayoff_smul_right, gamePayoff_smul_right]
  exact weighted_average_le_max ha hb hab

theorem quasiconcave_gamePayoff_right (A : Matrix ι κ ℝ) (x : ι → ℝ) :
    QuasiconcaveOn ℝ (stdSimplex ℝ κ) (fun y => gamePayoff A x y) := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨convex_stdSimplex ℝ κ, ?_⟩
  intro y₁ _ y₂ _ a b ha hb hab
  rw [gamePayoff_add_right, gamePayoff_smul_right, gamePayoff_smul_right]
  exact min_le_weighted_average ha hb hab

theorem quasiconvex_gamePayoff_left (A : Matrix ι κ ℝ) (y : κ → ℝ) :
    QuasiconvexOn ℝ (stdSimplex ℝ ι) (fun x => gamePayoff A x y) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_stdSimplex ℝ ι, ?_⟩
  intro x₁ _ x₂ _ a b ha hb hab
  rw [gamePayoff_add_left, gamePayoff_smul_left, gamePayoff_smul_left]
  exact weighted_average_le_max ha hb hab

theorem quasiconcave_gamePayoff_left (A : Matrix ι κ ℝ) (y : κ → ℝ) :
    QuasiconcaveOn ℝ (stdSimplex ℝ ι) (fun x => gamePayoff A x y) := by
  rw [quasiconcaveOn_iff_min_le]
  refine ⟨convex_stdSimplex ℝ ι, ?_⟩
  intro x₁ _ x₂ _ a b ha hb hab
  rw [gamePayoff_add_left, gamePayoff_smul_left, gamePayoff_smul_left]
  exact min_le_weighted_average ha hb hab

/-- Every finite zero-sum matrix game has a mixed-strategy saddle point. -/
theorem exists_mixed_saddle (A : Matrix ι κ ℝ) [Nonempty ι] [Nonempty κ] :
    ∃ x : ι → ℝ, ∃ y : κ → ℝ, IsMixedSaddle A x y := by
  obtain ⟨y, hy, x, hx, h⟩ := Sion.exists_isSaddlePointOn
    (X := stdSimplex ℝ κ) (Y := stdSimplex ℝ ι)
    (f := fun y x => gamePayoff A x y)
    (stdSimplex_nonempty κ) (convex_stdSimplex ℝ κ) (isCompact_stdSimplex ℝ κ)
    (fun x _ => (continuous_gamePayoff_right A x).continuousOn.lowerSemicontinuousOn)
    (fun x _ => quasiconvex_gamePayoff_right A x)
    (convex_stdSimplex ℝ ι) (stdSimplex_nonempty ι) (isCompact_stdSimplex ℝ ι)
    (fun y _ => (continuous_gamePayoff_left A y).continuousOn.upperSemicontinuousOn)
    (fun y _ => quasiconcave_gamePayoff_left A y)
  refine ⟨x, y, hx, hy, ?_, ?_⟩
  · intro x' hx'
    exact h y hy x' hx'
  · intro y' hy'
    exact h y' hy' x hx

/-- A finite uniform bound for all mixed payoffs. -/
def payoffBound (A : Matrix ι κ ℝ) : ℝ :=
  ∑ i, ∑ j, |A i j|

theorem payoffBound_nonneg (A : Matrix ι κ ℝ) : 0 ≤ payoffBound A := by
  unfold payoffBound
  positivity

theorem abs_gamePayoff_le (A : Matrix ι κ ℝ) {x : ι → ℝ} {y : κ → ℝ}
    (hx : x ∈ stdSimplex ℝ ι) (hy : y ∈ stdSimplex ℝ κ) :
    |gamePayoff A x y| ≤ payoffBound A := by
  classical
  unfold gamePayoff dotProduct
  calc
    |∑ i, x i * (A *ᵥ y) i| ≤ ∑ i, |x i * (A *ᵥ y) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, x i * |(A *ᵥ y) i| := by
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (mem_Icc_of_mem_stdSimplex hx i).1]
    _ ≤ ∑ i, x i * (∑ j, |A i j|) := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (mem_Icc_of_mem_stdSimplex hx i).1
      rw [Matrix.mulVec_apply_eq_sum]
      calc
        |∑ j, A i j * y j| ≤ ∑ j, |A i j * y j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |A i j| * y j := by
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_mul, abs_of_nonneg (mem_Icc_of_mem_stdSimplex hy j).1]
        _ ≤ ∑ j, |A i j| := by
          apply Finset.sum_le_sum
          intro j _
          simpa using mul_le_mul_of_nonneg_left
            (mem_Icc_of_mem_stdSimplex hy j).2 (abs_nonneg (A i j))
    _ ≤ payoffBound A := by
      apply Finset.sum_le_sum
      intro i _
      have hC : 0 ≤ ∑ j, |A i j| := by positivity
      simpa only [payoffBound, one_mul] using
        mul_le_mul_of_nonneg_right (mem_Icc_of_mem_stdSimplex hx i).2 hC

/-- All payoffs guaranteed by some mixed strategy of the maximizing player. -/
def lowerGuarantees (A : Matrix ι κ ℝ) : Set ℝ :=
  {v | ∃ x ∈ stdSimplex ℝ ι, ∀ y ∈ stdSimplex ℝ κ, v ≤ gamePayoff A x y}

/-- All payoff caps supplied by some mixed strategy of the minimizing player. -/
def upperCaps (A : Matrix ι κ ℝ) : Set ℝ :=
  {v | ∃ y ∈ stdSimplex ℝ κ, ∀ x ∈ stdSimplex ℝ ι, gamePayoff A x y ≤ v}

/-- The max player's security level. -/
noncomputable def lowerValue (A : Matrix ι κ ℝ) : ℝ :=
  sSup (lowerGuarantees A)

/-- The min player's security level. -/
noncomputable def upperValue (A : Matrix ι κ ℝ) : ℝ :=
  sInf (upperCaps A)

theorem lowerGuarantees_nonempty (A : Matrix ι κ ℝ) [Nonempty ι] [Nonempty κ] :
    (lowerGuarantees A).Nonempty := by
  obtain ⟨x, hx⟩ := stdSimplex_nonempty ι
  refine ⟨-payoffBound A, x, hx, ?_⟩
  intro y hy
  exact (abs_le.mp (abs_gamePayoff_le A hx hy)).1

theorem lowerGuarantees_bddAbove (A : Matrix ι κ ℝ) [Nonempty ι] [Nonempty κ] :
    BddAbove (lowerGuarantees A) := by
  rw [bddAbove_def]
  refine ⟨payoffBound A, ?_⟩
  rintro v ⟨x, hx, hv⟩
  obtain ⟨y, hy⟩ := stdSimplex_nonempty κ
  exact (hv y hy).trans (abs_le.mp (abs_gamePayoff_le A hx hy)).2

theorem upperCaps_nonempty (A : Matrix ι κ ℝ) [Nonempty ι] [Nonempty κ] :
    (upperCaps A).Nonempty := by
  obtain ⟨y, hy⟩ := stdSimplex_nonempty κ
  refine ⟨payoffBound A, y, hy, ?_⟩
  intro x hx
  exact (abs_le.mp (abs_gamePayoff_le A hx hy)).2

theorem upperCaps_bddBelow (A : Matrix ι κ ℝ) [Nonempty ι] [Nonempty κ] :
    BddBelow (upperCaps A) := by
  rw [bddBelow_def]
  refine ⟨-payoffBound A, ?_⟩
  rintro v ⟨y, hy, hv⟩
  obtain ⟨x, hx⟩ := stdSimplex_nonempty ι
  exact ((abs_le.mp (abs_gamePayoff_le A hx hy)).1.trans (hv x hx))

/-- Weak duality: no guarantee can exceed any cap. -/
theorem lowerValue_le_upperValue (A : Matrix ι κ ℝ) [Nonempty ι] [Nonempty κ] :
    lowerValue A ≤ upperValue A := by
  unfold lowerValue upperValue
  apply csSup_le (lowerGuarantees_nonempty A)
  rintro v ⟨x, hx, hv⟩
  apply le_csInf (upperCaps_nonempty A)
  rintro w ⟨y, hy, hw⟩
  exact (hv y hy).trans (hw x hx)

theorem lowerValue_eq_payoff_of_saddle {A : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ}
    [Nonempty ι] [Nonempty κ] (h : IsMixedSaddle A x y) :
    lowerValue A = gamePayoff A x y := by
  unfold lowerValue
  apply le_antisymm
  · apply csSup_le (lowerGuarantees_nonempty A)
    rintro v ⟨x', hx', hv⟩
    exact (hv y h.2.1).trans (h.2.2.1 x' hx')
  · apply le_csSup (lowerGuarantees_bddAbove A)
    exact ⟨x, h.1, h.2.2.2⟩

theorem upperValue_eq_payoff_of_saddle {A : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ}
    [Nonempty ι] [Nonempty κ] (h : IsMixedSaddle A x y) :
    upperValue A = gamePayoff A x y := by
  unfold upperValue
  apply le_antisymm
  · apply csInf_le (upperCaps_bddBelow A)
    exact ⟨y, h.2.1, h.2.2.1⟩
  · apply le_csInf (upperCaps_nonempty A)
    rintro w ⟨y', hy', hw⟩
    exact (h.2.2.2 y' hy').trans (hw x h.1)

/-- A mixed saddle makes the two security levels equal (determinacy). -/
theorem lowerValue_eq_upperValue_of_saddle {A : Matrix ι κ ℝ} {x : ι → ℝ} {y : κ → ℝ}
    [Nonempty ι] [Nonempty κ] (h : IsMixedSaddle A x y) :
    lowerValue A = upperValue A := by
  rw [lowerValue_eq_payoff_of_saddle h, upperValue_eq_payoff_of_saddle h]

theorem exists_mixed_saddle_and_determinacy (A : Matrix ι κ ℝ)
    [Nonempty ι] [Nonempty κ] :
    ∃ x : ι → ℝ, ∃ y : κ → ℝ, IsMixedSaddle A x y ∧
      lowerValue A = upperValue A ∧ lowerValue A = gamePayoff A x y := by
  obtain ⟨x, y, h⟩ := exists_mixed_saddle A
  exact ⟨x, y, h, lowerValue_eq_upperValue_of_saddle h,
    lowerValue_eq_payoff_of_saddle h⟩

/-! ### Discounted zero-sum games on a finite cycle -/

variable {n : ℕ}

/-- The local action-payoff matrix at room `i`.  `R` is the immediate stopping
reward, `a` the discount, and `P i r c` the successor row under actions `r,c`. -/
def cyclicGameMatrix (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (w : Fin n → ℝ) (i : Fin n) :
    Matrix ι κ ℝ :=
  fun r c => R i r c + a i * ∑ j, P i r c j * w j

/-- The max player's lower Bellman operator. -/
noncomputable def lowerBellman (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => lowerValue (cyclicGameMatrix R a P w i)

/-- The min player's upper Bellman operator. -/
noncomputable def upperBellman (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => upperValue (cyclicGameMatrix R a P w i)

/-- The affine Bellman operator obtained by fixing both mixed policies. -/
noncomputable def policyBellman (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (x : Fin n → ι → ℝ) (y : Fin n → κ → ℝ)
    (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => gamePayoff (cyclicGameMatrix R a P w i) (x i) (y i)

/-- A stationary mixed saddle policy together with its value fixed point. -/
def IsCyclicSaddleFixedPoint (R : Fin n → ι → κ → ℝ) (a : Fin n → ℝ)
    (P : Fin n → ι → κ → Fin n → ℝ) (x : Fin n → ι → ℝ) (y : Fin n → κ → ℝ)
    (w : Fin n → ℝ) : Prop :=
  (∀ i, IsMixedSaddle (cyclicGameMatrix R a P w i) (x i) (y i)) ∧
    IsFixedPt (policyBellman R a P x y) w

theorem isFixedPt_lowerBellman_of_cyclic_saddle
    {R : Fin n → ι → κ → ℝ} {a : Fin n → ℝ} {P : Fin n → ι → κ → Fin n → ℝ}
    {x : Fin n → ι → ℝ} {y : Fin n → κ → ℝ} {w : Fin n → ℝ}
    [Nonempty ι] [Nonempty κ]
    (hs : ∀ i, IsMixedSaddle (cyclicGameMatrix R a P w i) (x i) (y i))
    (hw : IsFixedPt (policyBellman R a P x y) w) :
    IsFixedPt (lowerBellman R a P) w := by
  funext i
  change lowerValue (cyclicGameMatrix R a P w i) = w i
  rw [lowerValue_eq_payoff_of_saddle (hs i)]
  exact congrFun hw i

theorem isFixedPt_upperBellman_of_cyclic_saddle
    {R : Fin n → ι → κ → ℝ} {a : Fin n → ℝ} {P : Fin n → ι → κ → Fin n → ℝ}
    {x : Fin n → ι → ℝ} {y : Fin n → κ → ℝ} {w : Fin n → ℝ}
    [Nonempty ι] [Nonempty κ]
    (hs : ∀ i, IsMixedSaddle (cyclicGameMatrix R a P w i) (x i) (y i))
    (hw : IsFixedPt (policyBellman R a P x y) w) :
    IsFixedPt (upperBellman R a P) w := by
  funext i
  change upperValue (cyclicGameMatrix R a P w i) = w i
  rw [upperValue_eq_payoff_of_saddle (hs i)]
  exact congrFun hw i

theorem lowerBellman_eq_upperBellman_of_cyclic_saddle
    {R : Fin n → ι → κ → ℝ} {a : Fin n → ℝ} {P : Fin n → ι → κ → Fin n → ℝ}
    {x : Fin n → ι → ℝ} {y : Fin n → κ → ℝ} {w : Fin n → ℝ}
    [Nonempty ι] [Nonempty κ]
    (hs : ∀ i, IsMixedSaddle (cyclicGameMatrix R a P w i) (x i) (y i)) :
    lowerBellman R a P w = upperBellman R a P w := by
  funext i
  exact lowerValue_eq_upperValue_of_saddle (hs i)

theorem IsCyclicSaddleFixedPoint.fixed_lower_and_upper
    {R : Fin n → ι → κ → ℝ} {a : Fin n → ℝ} {P : Fin n → ι → κ → Fin n → ℝ}
    {x : Fin n → ι → ℝ} {y : Fin n → κ → ℝ} {w : Fin n → ℝ}
    [Nonempty ι] [Nonempty κ]
    (h : IsCyclicSaddleFixedPoint R a P x y w) :
    IsFixedPt (lowerBellman R a P) w ∧ IsFixedPt (upperBellman R a P) w ∧
      lowerBellman R a P w = upperBellman R a P w := by
  exact ⟨isFixedPt_lowerBellman_of_cyclic_saddle h.1 h.2,
    isFixedPt_upperBellman_of_cyclic_saddle h.1 h.2,
    lowerBellman_eq_upperBellman_of_cyclic_saddle h.1⟩

/-! ### A finite example in which mixing strictly helps -/

/-- Matching pennies, with payoffs to the maximizing row player. -/
def matchingPennies : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -1; -1, 1]

/-- The uniform mixed strategy on two actions. -/
def half : Fin 2 → ℝ := fun _ => 1 / 2

theorem half_mem_stdSimplex : half ∈ stdSimplex ℝ (Fin 2) := by
  change (∀ i, 0 ≤ half i) ∧ ∑ i, half i = 1
  constructor
  · intro i
    norm_num [half]
  · norm_num [half, Fin.sum_univ_two]

theorem gamePayoff_matchingPennies_half_right (x : Fin 2 → ℝ) :
    gamePayoff matchingPennies x half = 0 := by
  simp [gamePayoff, dotProduct, Matrix.mulVec_apply_eq_sum,
    matchingPennies, half, Fin.sum_univ_two]

theorem gamePayoff_matchingPennies_half_left (y : Fin 2 → ℝ) :
    gamePayoff matchingPennies half y = 0 := by
  simp [gamePayoff, dotProduct, Matrix.mulVec_apply_eq_sum,
    matchingPennies, half, Fin.sum_univ_two]
  ring

theorem matchingPennies_saddle : IsMixedSaddle matchingPennies half half := by
  refine ⟨half_mem_stdSimplex, half_mem_stdSimplex, ?_, ?_⟩
  · intro x _
    rw [gamePayoff_matchingPennies_half_right, gamePayoff_matchingPennies_half_right]
  · intro y _
    rw [gamePayoff_matchingPennies_half_left, gamePayoff_matchingPennies_half_left]

theorem matchingPennies_lowerValue : lowerValue matchingPennies = 0 := by
  rw [lowerValue_eq_payoff_of_saddle matchingPennies_saddle,
    gamePayoff_matchingPennies_half_left]

theorem matchingPennies_upperValue : upperValue matchingPennies = 0 := by
  rw [upperValue_eq_payoff_of_saddle matchingPennies_saddle,
    gamePayoff_matchingPennies_half_left]

/-- The best payoff guaranteed by a pure row against all pure columns. -/
def pureGuarantee (A : Matrix ι κ ℝ) (r : ι) [Nonempty κ] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun c => A r c)

theorem pureGuarantee_fin_two (A : Matrix ι (Fin 2) ℝ) (r : ι) :
    pureGuarantee A r = min (A r 0) (A r 1) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0))
      (Finset.inf'_le _ (Finset.mem_univ 1))
  · apply Finset.le_inf' Finset.univ_nonempty
    intro c _
    fin_cases c
    · exact min_le_left _ _
    · exact min_le_right _ _

theorem pureGuarantee_matchingPennies (r : Fin 2) :
    pureGuarantee matchingPennies r = -1 := by
  rw [pureGuarantee_fin_two]
  fin_cases r <;> norm_num [matchingPennies]

theorem matchingPennies_mixing_strictly_helps (r : Fin 2) :
    pureGuarantee matchingPennies r < lowerValue matchingPennies := by
  rw [pureGuarantee_matchingPennies, matchingPennies_lowerValue]
  norm_num

/-- Immediate rewards for the one-room cyclic example. -/
def exampleReward : Fin 1 → Fin 2 → Fin 2 → ℝ :=
  fun _ => matchingPennies

/-- Every action pair moves to the unique room with probability one. -/
def exampleTransition : Fin 1 → Fin 2 → Fin 2 → Fin 1 → ℝ :=
  fun _ _ _ _ => 1

/-- The discount in the one-room example. -/
def exampleDiscount : Fin 1 → ℝ := fun _ => 1 / 2

/-- Both players use the uniform mixture in the unique room. -/
def examplePolicy : Fin 1 → Fin 2 → ℝ := fun _ => half

/-- The zero value vector on the one-room cycle. -/
def exampleValue : Fin 1 → ℝ := fun _ => 0

theorem example_cyclicGameMatrix_zero (i : Fin 1) :
    cyclicGameMatrix exampleReward exampleDiscount exampleTransition exampleValue i =
      matchingPennies := by
  funext r c
  fin_cases r <;> fin_cases c <;>
    norm_num [cyclicGameMatrix, exampleReward, exampleDiscount,
      exampleTransition, exampleValue, matchingPennies, Fin.sum_univ_one]

theorem example_saddle (i : Fin 1) :
    IsMixedSaddle (cyclicGameMatrix exampleReward exampleDiscount exampleTransition
      exampleValue i) (examplePolicy i) (examplePolicy i) := by
  rw [example_cyclicGameMatrix_zero]
  exact matchingPennies_saddle

theorem example_policy_fixed :
    IsFixedPt (policyBellman exampleReward exampleDiscount exampleTransition
      examplePolicy examplePolicy) exampleValue := by
  funext i
  change gamePayoff (cyclicGameMatrix exampleReward exampleDiscount exampleTransition
    exampleValue i) half half = 0
  rw [example_cyclicGameMatrix_zero, gamePayoff_matchingPennies_half_left]

theorem example_cyclic_saddle_fixed :
    IsCyclicSaddleFixedPoint exampleReward exampleDiscount exampleTransition
      examplePolicy examplePolicy exampleValue := by
  exact ⟨example_saddle, example_policy_fixed⟩

theorem example_lower_fixed :
    IsFixedPt (lowerBellman exampleReward exampleDiscount exampleTransition) exampleValue :=
  (example_cyclic_saddle_fixed.fixed_lower_and_upper).1

theorem example_upper_fixed :
    IsFixedPt (upperBellman exampleReward exampleDiscount exampleTransition) exampleValue :=
  (example_cyclic_saddle_fixed.fixed_lower_and_upper).2.1

theorem example_lowerBellman_zero (i : Fin 1) :
    lowerBellman exampleReward exampleDiscount exampleTransition exampleValue i = 0 := by
  change lowerValue (cyclicGameMatrix exampleReward exampleDiscount exampleTransition
    exampleValue i) = 0
  rw [example_cyclicGameMatrix_zero, matchingPennies_lowerValue]

theorem example_upperBellman_zero (i : Fin 1) :
    upperBellman exampleReward exampleDiscount exampleTransition exampleValue i = 0 := by
  change upperValue (cyclicGameMatrix exampleReward exampleDiscount exampleTransition
    exampleValue i) = 0
  rw [example_cyclicGameMatrix_zero, matchingPennies_upperValue]

theorem example_mixing_strictly_helps (i : Fin 1) (r : Fin 2) :
    pureGuarantee (cyclicGameMatrix exampleReward exampleDiscount exampleTransition
      exampleValue i) r <
        lowerBellman exampleReward exampleDiscount exampleTransition exampleValue i := by
  rw [example_cyclicGameMatrix_zero, example_lowerBellman_zero]
  simpa [matchingPennies_lowerValue] using matchingPennies_mixing_strictly_helps r

end

end SafeAgents.OpenHier.MinimaxCyclic.M10
