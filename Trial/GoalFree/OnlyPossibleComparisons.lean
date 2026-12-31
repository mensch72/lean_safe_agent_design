import Trial.GoalFree.OnlyPossibleMixedEndpoint
import Trial.GoalFree.OnlyPossibleWeightAxioms
import Trial.GoalFree.OnlyPossiblePlanBlock
import Trial.GoalFree.OnlyPossibleBlocks
import Trial.GoalFree.OnlyPossibleMono

/-!
# Comparisons of the two only-possible families on `threeWays`

At exponent two the two families reach opposite endpoints on the three-outcome,
three-plan example.  The proofs compute the relevant losses exactly.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {ρ s β : ℝ}

/-! ### A quadratic bound for three root weights -/

/-- If the smallest of three ordered nonnegative numbers is at most one, the two
square constraints involving it force their sum to be at least two. -/
theorem ordered_sum_ge_two_of_le_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hc1 : c ≤ 1) (hba : b ≤ a) (hcb : c ≤ b)
    (hac : 1 ≤ a ^ 2 + c ^ 2) (hbc : 1 ≤ b ^ 2 + c ^ 2) : 2 ≤ a + b + c := by
  by_cases hc4 : 4 / 5 ≤ c
  · linarith
  · have hc4' : c ≤ 4 / 5 := le_of_not_ge hc4
    have hK : 0 ≤ 1 - c ^ 2 := by nlinarith
    have hKa : 1 - c ^ 2 ≤ a ^ 2 := by linarith
    have hKb : 1 - c ^ 2 ≤ b ^ 2 := by linarith
    have hKa0 : 0 ≤ a ^ 2 := sq_nonneg a
    have hprod : (1 - c ^ 2) ^ 2 ≤ (a * b) ^ 2 := by
      calc
        (1 - c ^ 2) ^ 2 = (1 - c ^ 2) * (1 - c ^ 2) := by ring
        _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hKa hKb hK hKa0
        _ = (a * b) ^ 2 := by ring
    have hab : 1 - c ^ 2 ≤ a * b := by
      nlinarith [mul_nonneg ha hb]
    by_contra! h
    have hlt : a + b < 2 - c := by linarith
    have hpos : 0 < (2 - c) + (a + b) := by linarith
    have hsquare : (a + b) ^ 2 < (2 - c) ^ 2 := by
      have hp := mul_pos (sub_pos.2 hlt) hpos
      nlinarith
    have hlower : 4 * (1 - c ^ 2) ≤ (a + b) ^ 2 := by
      nlinarith
    have hsign : 0 ≤ c * (4 - 5 * c) :=
      mul_nonneg hc (by linarith)
    nlinarith

/-- The ordered quadratic bound, without an upper bound on the smallest number. -/
theorem ordered_sum_ge_two {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hba : b ≤ a) (hcb : c ≤ b)
    (hac : 1 ≤ a ^ 2 + c ^ 2) (hbc : 1 ≤ b ^ 2 + c ^ 2) : 2 ≤ a + b + c := by
  by_cases hc1 : c ≤ 1
  · exact ordered_sum_ge_two_of_le_one ha hb hc hc1 hba hcb hac hbc
  · have hc1' : 1 ≤ c := le_of_not_ge hc1
    linarith

/-- Three nonnegative numbers whose pairwise squares sum to at least one have sum at
least two. -/
theorem sum_ge_two_of_pairwise_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 1 ≤ a ^ 2 + b ^ 2) (hac : 1 ≤ a ^ 2 + c ^ 2)
    (hbc : 1 ≤ b ^ 2 + c ^ 2) : 2 ≤ a + b + c := by
  rcases le_total a b with hab' | hab'
  · rcases le_total b c with hbc' | hbc'
    · have h := ordered_sum_ge_two hc hb ha hbc' hab' (by linarith) (by linarith)
      linarith
    · rcases le_total a c with hac' | hac'
      · have h := ordered_sum_ge_two hb hc ha hbc' hac' (by linarith) (by linarith)
        linarith
      · have h := ordered_sum_ge_two hb ha hc hab' hac' (by linarith) (by linarith)
        linarith
  · rcases le_total a c with hac' | hac'
    · have h := ordered_sum_ge_two hc ha hb hac' hab' (by linarith) (by linarith)
      linarith
    · rcases le_total b c with hbc' | hbc'
      · have h := ordered_sum_ge_two ha hc hb hac' hbc' (by linarith) (by linarith)
        linarith
      · have h := ordered_sum_ge_two ha hb hc hab' hbc' (by linarith) (by linarith)
        linarith

/-! ### Power means on three outcomes -/

/-- A lower bound for the sum of powers on three outcomes, from a lower bound for
their sum. -/
theorem three_sum_rpow_lower (h0 : 0 < ρ) {b : Fin 3 → ℝ} (hb : ∀ y, 0 ≤ b y)
    {c : ℝ} (hc : 0 ≤ c) (hsum : 3 * c ≤ ∑ y, b y) :
    3 * c ^ (1 + ρ) ≤ ∑ y, b y ^ (1 + ρ) := by
  have j := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin 3 => (1 : ℝ) / 3) b (fun _ _ => by norm_num) (by simp)
    (fun y _ => hb y) (by linarith : 1 ≤ 1 + ρ)
  have j1 : ∑ y : Fin 3, 1 / 3 * b y = 1 / 3 * ∑ y, b y := (Finset.mul_sum _ _ _).symm
  rw [j1, ← Finset.mul_sum] at j
  have k : c ^ (1 + ρ) ≤ (1 / 3 * ∑ y, b y) ^ (1 + ρ) :=
    Real.rpow_le_rpow hc (by linarith) (by linarith)
  linarith

/-! ### The exact block and plan losses on `threeWays` -/

/-- On `threeWays`, every two distinct outcomes form a block. -/
theorem block_pair_threeWays {b : Fin 3 → ℝ} (hb : BlockWeights threeWays b)
    {i j : Fin 3} (hij : i ≠ j) : 1 ≤ b i + b j := by
  have hB : Blocks threeWays (show Finset (Fin 3) from {i, j}) := by
    intro k
    change Fin 3 at k
    show ∃ y : Fin 3, y ∈ ({i, j} : Finset (Fin 3)) ∧
      ¬(if y = k then (0 : ℝ) else 1 / 2) = 0
    by_cases hk : i = k
    · refine ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
      rw [ite_eq_right fun h => hij (hk.trans h.symm)]
      norm_num
    · refine ⟨i, Finset.mem_insert_self _ _, ?_⟩
      rw [ite_eq_right hk]
      norm_num
  exact (hb.2 _ hB).trans (Finset.sum_pair hij).le

/-- Block weights on `threeWays` have sum at least `3/2`. -/
theorem block_sum_threeWays {b : Fin 3 → ℝ} (hb : BlockWeights threeWays b) :
    3 * (1 / 2 : ℝ) ≤ ∑ y, b y := by
  have h01 := block_pair_threeWays hb (i := (0 : Fin 3)) (j := 1) (by decide)
  have h02 := block_pair_threeWays hb (i := (0 : Fin 3)) (j := 2) (by decide)
  have h12 := block_pair_threeWays hb (i := (1 : Fin 3)) (j := 2) (by decide)
  rw [Fin.sum_univ_three]
  linarith

/-- The lower bound for the block loss on `threeWays`. -/
theorem three_half_rpow_le_weightLoss_block (h0 : 0 < ρ) :
    3 * (1 / 2 : ℝ) ^ (1 + ρ) ≤ weightLoss BlockWeights ρ s threeWays := by
  refine blockWeights_rule.le_loss ok_threeWays fun b hb => ?_
  refine le_trans ?_ (weightSum_threeWays ρ s b).ge
  exact three_sum_rpow_lower h0 hb.1 (by norm_num) (block_sum_threeWays hb)

/-- The block loss on `threeWays` is exactly `3 * (1/2)^(1+ρ)`. -/
theorem weightLoss_block_threeWays (h0 : 0 < ρ) :
    weightLoss BlockWeights ρ s threeWays = 3 * (1 / 2 : ℝ) ^ (1 + ρ) :=
  le_antisymm (block_threeWays ρ s) (three_half_rpow_le_weightLoss_block h0)

/-- The constant weight `2/3` comes from drawing one of the three plans uniformly. -/
theorem planWeights_twoThirds_threeWays : PlanWeights threeWays (fun _ => 2 / 3) := by
  refine ⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, ?_⟩, fun y => le_of_eq ?_⟩
  · show ∑ _i : Fin 3, (1 / 3 : ℝ) = 1
    simp
  · have h : ∀ y : Fin 3, ∑ i : Fin 3,
        (if (if y = i then (0 : ℝ) else 1 / 2) = 0 then (0 : ℝ) else 1 / 3) = 2 / 3 :=
      fun y => by
        fin_cases y <;> norm_num [Fin.sum_univ_three]
    exact h y

/-- The upper bound for the plan loss on `threeWays`. -/
theorem weightLoss_plan_threeWays_le :
    weightLoss PlanWeights ρ s threeWays ≤ 3 * (2 / 3 : ℝ) ^ (1 + ρ) := by
  refine (planWeights_rule.loss_le ok_threeWays planWeights_twoThirds_threeWays).trans
    (le_of_eq ((weightSum_threeWays ρ s _).trans ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-- The plan loss on `threeWays` is exactly `3 * (2/3)^(1+ρ)`. -/
theorem weightLoss_plan_threeWays (h0 : 0 < ρ) :
    weightLoss PlanWeights ρ s threeWays = 3 * (2 / 3 : ℝ) ^ (1 + ρ) :=
  le_antisymm weightLoss_plan_threeWays_le (plan_threeWays h0 s)

/-! ### Cost weights are block weights -/

/-- Every positive-exponent cost-admissible weight is block-admissible.  For a block,
use costs one on its outcomes and zero elsewhere. -/
theorem CostWeights.block {r : ℝ} (hr : 0 < r) {S : Situation} {b : S.Out → ℝ}
    (h : CostWeights r S b) : BlockWeights S b := by
  classical
  refine ⟨h.1, fun C hC => ?_⟩
  let d : S.Out → ℝ := fun y => if y ∈ C then 1 else 0
  have hd : ∀ y, 0 ≤ d y := fun y => by
    dsimp [d]
    split_ifs <;> norm_num
  obtain ⟨i, hi⟩ := h.2 d hd
  have hterm : ∀ y, 0 ≤ if S.menu.law i y = 0 then (0 : ℝ) else d y ^ r := by
    intro y
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg (hd _) _
  have h1 : 1 ≤ planCost r S d i := by
    obtain ⟨y, hyC, hy⟩ := hC i
    unfold planCost
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun y => if S.menu.law i y = 0 then (0 : ℝ) else d y ^ r)
      (fun z _ => hterm z) (Finset.mem_univ y))
    rw [if_neg hy]
    dsimp [d]
    rw [if_pos hyC, Real.one_rpow]
  have h2 := h1.trans hi
  have hsum0 : 0 ≤ ∑ y, b y * d y :=
    Finset.sum_nonneg fun y _ => mul_nonneg (h.1 y) (hd y)
  have hsum : 1 ≤ ∑ y, b y * d y := by
    by_contra! hn
    have hlt : (∑ y, b y * d y) ^ r < 1 := Real.rpow_lt_one hsum0 hn hr
    linarith
  have e : (∑ y, b y * d y) = ∑ y ∈ C, b y := by
    classical
    simp [d, Finset.sum_filter]
  rwa [e] at hsum

/-- The numerical bound needed to make `1/2` a cost weight of exponent two. -/
theorem two_rpow_half_sub_one_le_half : (2 : ℝ) ^ (1 / (2 : ℝ)) - 1 ≤ 1 / 2 := by
  have hx0 : 0 ≤ (2 : ℝ) ^ (1 / (2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
  have hx2 : ((2 : ℝ) ^ (1 / (2 : ℝ))) ^ 2 = 2 := by
    convert Real.rpow_inv_natCast_pow (x := (2 : ℝ)) (n := 2) (by norm_num) (by norm_num) using 1 <;>
      norm_num
  have h : (2 : ℝ) ^ (1 / (2 : ℝ)) ≤ 3 / 2 :=
    (sq_le_sq₀ hx0 (by norm_num)).1 (by rw [hx2]; norm_num)
  linarith

/-- On `threeWays`, the constant weight `1/2` is admissible for exponent-two costs. -/
theorem costWeights_half_threeWays : CostWeights 2 threeWays (fun _ => 1 / 2) := by
  have h := costWeights_threeWaysWith (r := 2) (by norm_num) (1 : ℝ) (c := 1 / 2)
    (by norm_num) two_rpow_half_sub_one_le_half
  unfold threeWaysWith at h
  unfold threeWays at ⊢
  convert h using 1 <;> simp

/-- The exponent-two cost loss on `threeWays` is exactly the block loss. -/
theorem weightLoss_cost_two_threeWays (h0 : 0 < ρ) :
    weightLoss (CostWeights 2) ρ s threeWays = 3 * (1 / 2 : ℝ) ^ (1 + ρ) := by
  have hA := costWeights_rule (r := 2) (by norm_num)
  apply le_antisymm
  · refine (hA.loss_le ok_threeWays costWeights_half_threeWays).trans
      (le_of_eq ((weightSum_threeWays ρ s _).trans ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · refine hA.le_loss ok_threeWays fun b hb => ?_
    refine le_trans ?_ (weightSum_threeWays ρ s b).ge
    exact three_sum_rpow_lower h0 (hA.nonneg hb) (by norm_num)
      (block_sum_threeWays (hb.block (by norm_num : (0 : ℝ) < 2)))

/-! ### The exponent-two mixed rule on `threeWays` -/

/-- The weight that is zero at one outcome and one at the other two. -/
def threeWaysSingleZero (z : Fin 3) : Fin 3 → ℝ := fun y => if y = z then 0 else 1

/-- Each single-zero weight is a block weight on `threeWays`: among two distinct
outcomes, at least one differs from the avoided outcome. -/
theorem blockWeights_singleZero_threeWays (z : Fin 3) :
    BlockWeights threeWays (threeWaysSingleZero z) := by
  rw [blockWeights_threeWays_iff]
  refine ⟨fun y => by
    unfold threeWaysSingleZero
    split_ifs <;> norm_num, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> fin_cases z <;>
    simp [threeWaysSingleZero] at *

/-- The single-zero weights are root weights of order two. -/
theorem rootWeights_singleZero_two_threeWays (z : Fin 3) :
    threeWaysSingleZero z ∈ RootWeights BlockWeights 2 threeWays := by
  rw [rootWeights_block_threeWays_iff]
  refine ⟨(blockWeights_singleZero_threeWays z).1, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> fin_cases z <;>
    norm_num [threeWaysSingleZero, Real.rpow_two] at *

/-- Root weights of order two on `threeWays` have sum at least two. -/
theorem two_le_sum_of_rootWeights_two_threeWays {d : Fin 3 → ℝ}
    (hd : d ∈ RootWeights BlockWeights 2 threeWays) : 2 ≤ ∑ y, d y := by
  obtain ⟨hd0, hd2⟩ := rootWeights_block_threeWays_iff.1 hd
  rw [Fin.sum_univ_three]
  apply sum_ge_two_of_pairwise_sq (hd0 0) (hd0 1) (hd0 2)
  · simpa [Real.rpow_two] using hd2 0 1 (by decide)
  · simpa [Real.rpow_two] using hd2 0 2 (by decide)
  · simpa [Real.rpow_two] using hd2 1 2 (by decide)

/-- Convex averaging preserves the sum bound for order-two root weights. -/
theorem two_le_sum_of_mem_convexHull_rootWeights_two_threeWays {d : Fin 3 → ℝ}
    (hd : d ∈ convexHull ℝ (RootWeights BlockWeights 2 threeWays)) : 2 ≤ ∑ y, d y := by
  have h : convexHull ℝ (RootWeights BlockWeights 2 threeWays) ⊆
      {d : Fin 3 → ℝ | 2 ≤ ∑ y, d y} := by
    refine convexHull_min (fun d hd => two_le_sum_of_rootWeights_two_threeWays hd) ?_
    intro d hd e he x x' hx hx' hxx
    change 2 ≤ ∑ y, (x * d y + x' * e y)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    calc
      2 = (x + x') * 2 := by rw [hxx, one_mul]
      _ = x * 2 + x' * 2 := by ring
      _ ≤ x * (∑ y, d y) + x' * (∑ y, e y) :=
        add_le_add (mul_le_mul_of_nonneg_left hd hx) (mul_le_mul_of_nonneg_left he hx')
  exact h hd

/-- Mixed weights of order two on `threeWays` have sum at least two. -/
theorem two_le_sum_of_mixedWeights_two_threeWays {b : Fin 3 → ℝ}
    (hb : MixedWeights BlockWeights 2 threeWays b) : 2 ≤ ∑ y, b y := by
  obtain ⟨d, hd, hdb⟩ := hb
  have hsum : 2 ≤ ∑ y : Fin 3, d y :=
    two_le_sum_of_mem_convexHull_rootWeights_two_threeWays hd
  exact hsum.trans (Finset.sum_le_sum fun y _ => hdb y)

/-- The exponent-two mixed loss on `threeWays` is exactly the plan loss. -/
theorem weightLoss_mixed_two_threeWays (h0 : 0 < ρ) :
    weightLoss (MixedWeights BlockWeights 2) ρ s threeWays =
      3 * (2 / 3 : ℝ) ^ (1 + ρ) := by
  have hA := blockWeights_rule.mixed (q := (2 : ℝ)) (by norm_num)
  apply le_antisymm
  · refine (hA.loss_le ok_threeWays
      (planWeights_mixedWeights_block (q := (2 : ℝ)) (by norm_num)
        planWeights_twoThirds_threeWays)).trans ?_
    refine le_of_eq ((weightSum_threeWays ρ s _).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  · refine hA.le_loss ok_threeWays fun b hb => ?_
    change Fin 3 → ℝ at b
    rw [weightSum_threeWays]
    apply three_sum_rpow_lower h0 (hA.nonneg hb) (by norm_num)
    norm_num
    exact two_le_sum_of_mixedWeights_two_threeWays hb

/-- At exponent two the first family reaches the greatest endpoint on `threeWays`. -/
theorem betweenPossible_two_threeWays {β : ℝ} (hβ : β < 0) (s : ℝ) :
    betweenPossible 2 β s threeWays = mostPossible β s threeWays := by
  unfold betweenPossible mostPossible weightPower
  rw [weightLoss_cost_two_threeWays (neg_pos.2 hβ),
    weightLoss_block_threeWays (neg_pos.2 hβ)]

/-- At exponent two the second family reaches the least endpoint on `threeWays`. -/
theorem mixedPossible_two_threeWays {β : ℝ} (hβ : β < 0) (s : ℝ) :
    mixedPossible 2 β s threeWays = leastPossible β s threeWays := by
  unfold mixedPossible leastPossible weightPower
  rw [weightLoss_mixed_two_threeWays (neg_pos.2 hβ),
    weightLoss_plan_threeWays (neg_pos.2 hβ)]

/-- On `threeWays`, the order-two mixed metric is strictly below the exponent-two
cost metric: they are respectively the least and greatest endpoints. -/
theorem mixedPossible_two_lt_betweenPossible_two_threeWays {β : ℝ} (hβ : β < 0) (s : ℝ) :
    mixedPossible 2 β s threeWays < betweenPossible 2 β s threeWays := by
  rw [mixedPossible_two_threeWays hβ s, betweenPossible_two_threeWays hβ s]
  exact plan_lt_block (neg_pos.2 hβ) s

/-- The order-`3/2` mixed metric on `threeWays` lies strictly above the exponent-one
cost metric and weakly below the exponent-two cost metric. -/
theorem betweenPossible_one_lt_mixedPossible_threeHalf_le_betweenPossible_two_threeWays
    {β : ℝ} (hβ : β < 0) {s : ℝ} (hs : 0 ≤ s) :
    betweenPossible 1 β s threeWays < mixedPossible (3 / 2) β s threeWays ∧
      mixedPossible (3 / 2) β s threeWays ≤ betweenPossible 2 β s threeWays := by
  constructor
  · rw [betweenPossible_one hβ hs ok_threeWays]
    exact mixedPossible_threeWays hβ s
  · rw [betweenPossible_two_threeWays hβ s]
    exact mixedPossible_le_mostPossible (by norm_num) hβ s ok_threeWays

end GoalFree

end SafeAgents
