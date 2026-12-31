import Trial.AxiomPool.OthersAtOnce

/-!
# Infinite option spaces with independent sides

The finite minimax construction uses compact finite simplexes.  This file gives a
three-or-more-sided one-move game in which side 0 has infinitely many options and
its mixed plans are finitely supported.  The opponents still have the ordinary
finite laws and draw independently through `apart`.

For `k + 2` opponents, side 0 chooses `n : ℕ`.  If all opponents vote alike, the
payoff is `quality n = 1 - 1 / (n + 1)`; otherwise the payoff is `1`.  A pure
choice `n` therefore guarantees `quality n`.  On the other hand, when all
opponents independently choose `false` with certainty, every finitely supported
mixed plan has expectation strictly below `1`.  Since the pure guarantees approach
`1`, the set of guaranteed values has no greatest element.  In particular this
happens with three sides (`k = 0`) and with four sides (`k = 1`).
-/

namespace SafeAgents.Others.InfiniteOptions

open Finset
open SafeAgents

/-! ## Finitely supported laws on an infinite type -/

/-- A finitely supported probability law.  Weights outside `support` are irrelevant
 to the expectation, so they need not be zero. -/
structure FinLaw (α : Type) where
  support : Finset α
  weight : α → ℝ
  weight_nonneg : ∀ a, 0 ≤ weight a
  sum_weight : ∑ a ∈ support, weight a = 1

namespace FinLaw

variable {α : Type}

/-- The finite expectation associated with a finitely supported law. -/
noncomputable def expect (x : FinLaw α) (f : α → ℝ) : ℝ :=
  ∑ a ∈ x.support, x.weight a * f a

/-- A law supported at one point. -/
def pure [DecidableEq α] (a : α) : FinLaw α where
  support := {a}
  weight := fun _ => 1
  weight_nonneg := fun _ => zero_le_one
  sum_weight := by simp

@[simp] theorem expect_pure [DecidableEq α] (a : α) (f : α → ℝ) :
    expect (pure a) f = f a := by
  simp [expect, pure]

/-- Normalisation and nonnegativity make the support nonempty. -/
theorem support_nonempty (x : FinLaw α) : x.support.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hs := x.sum_weight
  rw [h] at hs
  simp at hs

/-- Some point in the support has positive weight. -/
theorem exists_positive_weight (x : FinLaw α) :
    ∃ a ∈ x.support, 0 < x.weight a := by
  have hpos : 0 < ∑ a ∈ x.support, x.weight a := by
    rw [x.sum_weight]
    norm_num
  exact (Finset.sum_pos_iff_of_nonneg
    (fun a _ => x.weight_nonneg a)).mp hpos

/-- A finite average of numbers strictly below one is strictly below one. -/
theorem expect_lt_one (x : FinLaw α) {f : α → ℝ} (hf : ∀ a, f a < 1) :
    expect x f < 1 := by
  obtain ⟨a, ha, hwa⟩ := exists_positive_weight x
  rw [expect]
  calc
    (∑ b ∈ x.support, x.weight b * f b) <
        ∑ b ∈ x.support, x.weight b * 1 := by
      apply Finset.sum_lt_sum
      · intro b hb
        exact mul_le_mul_of_nonneg_left (hf b).le (x.weight_nonneg b)
      · exact ⟨a, ha, mul_lt_mul_of_pos_left (hf a) hwa⟩
    _ = 1 := by
      simp only [mul_one]
      exact x.sum_weight

end FinLaw

open FinLaw

/-! ## The infinite-option table -/

/-- The payoff scale approaching one, but never reaching it. -/
noncomputable def quality (n : ℕ) : ℝ := 1 - 1 / (n + 1 : ℝ)

theorem quality_nonneg (n : ℕ) : 0 ≤ quality n := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hden : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hdiv : 1 / (n + 1 : ℝ) ≤ 1 := by
    apply (div_le_one hden).mpr
    linarith
  dsimp [quality]
  linarith

theorem quality_lt_one (n : ℕ) : quality n < 1 := by
  have hden : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hdiv : 0 < 1 / (n + 1 : ℝ) := one_div_pos.mpr hden
  dsimp [quality]
  linarith

theorem quality_le_one (n : ℕ) : quality n ≤ 1 := (quality_lt_one n).le

/-- All entries of a profile are equal. -/
def allEqual {k : ℕ} (r : Fin k → Bool) : Prop := ∀ i j, r i = r j

/-- The one-move payoff with `k + 2` binary opponents. -/
noncomputable def table (k n : ℕ) (r : Fin (k + 2) → Bool) : ℝ := by
  classical
  exact if allEqual r then quality n else 1

theorem quality_le_table (k n : ℕ) (r : Fin (k + 2) → Bool) :
    quality n ≤ table k n r := by
  classical
  unfold table
  split_ifs
  · exact le_rfl
  · exact quality_le_one n

theorem table_allFalse (k n : ℕ) :
    table k n (fun _ : Fin (k + 2) => false) = quality n := by
  classical
  simp [table, allEqual]

/-! ## Independent opponents and the guarantee predicate -/

/-- The expected payoff against independent opponent laws. -/
noncomputable def oppMix (k : ℕ) (q : Fin (k + 2) → Bool → ℝ) (n : ℕ) : ℝ :=
  ∑ r : Fin (k + 2) → Bool, apart q r * table k n r

/-- The expectation under a finitely supported law of side 0 and independent
 laws of all the other sides. -/
noncomputable def mix (k : ℕ) (x : FinLaw ℕ)
    (q : Fin (k + 2) → Bool → ℝ) : ℝ :=
  expect x (oppMix k q)

/-- `v` is guaranteed by one finitely supported plan of side 0 against every
 collection of independent laws of the `k + 2` opponents. -/
def Guaranteed (k : ℕ) (v : ℝ) : Prop :=
  ∃ x : FinLaw ℕ, ∀ q : Fin (k + 2) → Bool → ℝ,
    (∀ i, IsLaw (q i)) → v ≤ mix k x q

/-- Every pure natural choice guarantees its corresponding quality. -/
theorem pure_guarantees (k n : ℕ) : Guaranteed k (quality n) := by
  refine ⟨pure n, ?_⟩
  intro q hq
  rw [mix, expect_pure]
  exact le_mean (apart_law hq) (fun r => quality_le_table k n r)

/-- The independent law in which every opponent chooses `false` surely. -/
noncomputable def falseLots (k : ℕ) : Fin (k + 2) → Bool → ℝ :=
  fun _ => Pi.single false (1 : ℝ)

theorem falseLots_law (k : ℕ) : ∀ i, IsLaw (falseLots k i) := by
  intro i
  exact point_law false

/-- Against the all-false independent profile, the opponent mixture selects the
 all-false profile and hence has payoff `quality n`. -/
theorem oppMix_falseLots (k n : ℕ) :
    oppMix k (falseLots k) n = quality n := by
  classical
  unfold oppMix
  rw [Finset.sum_eq_single (fun _ : Fin (k + 2) => false)]
  · simp [falseLots, apart, table, allEqual]
  · intro r _ hr
    have hex : ∃ i, r i ≠ false := by
      by_contra h
      push Not at h
      apply hr
      funext i
      exact h i
    obtain ⟨i, hi⟩ := hex
    have hzero : apart (falseLots k) r = 0 := by
      unfold apart
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [falseLots, hi]
    rw [hzero, zero_mul]
  · intro h
    exact absurd (mem_univ _) h

/-- The all-false opponents reduce every side-0 mixture to its finite average of
 qualities. -/
theorem mix_falseLots (k : ℕ) (x : FinLaw ℕ) :
    mix k x (falseLots k) = expect x quality := by
  unfold mix
  apply congrArg (expect x)
  funext n
  exact oppMix_falseLots k n

/-- No finitely supported plan can guarantee `1` or any larger number. -/
theorem guaranteed_lt_one {k : ℕ} {v : ℝ} (h : Guaranteed k v) : v < 1 := by
  obtain ⟨x, hx⟩ := h
  have hle := hx (falseLots k) (falseLots_law k)
  rw [mix_falseLots] at hle
  exact hle.trans_lt (expect_lt_one x quality_lt_one)

/-- Pure guarantees come arbitrarily close to one. -/
theorem exists_quality_gt {v : ℝ} (hv : v < 1) :
    ∃ n : ℕ, v < quality n := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) (sub_pos.mpr hv)
  refine ⟨n, ?_⟩
  dsimp [quality]
  linarith

theorem exists_guaranteed_gt {k : ℕ} {v : ℝ} (hv : v < 1) :
    ∃ w : ℝ, Guaranteed k w ∧ v < w := by
  obtain ⟨n, hn⟩ := exists_quality_gt hv
  exact ⟨quality n, pure_guarantees k n, hn⟩

/-- **The greatest independent guarantee need not exist with infinite options.**
 For every `k`, the game with side 0 and `k + 2` independent opponents has no
 greatest guaranteed value, although it has guaranteed values arbitrarily close
 to `1`. -/
theorem no_greatest_independent_guarantee (k : ℕ) :
    ¬ ∃ v : ℝ, IsGreatest {v : ℝ | Guaranteed k v} v := by
  rintro ⟨v, hv, hmax⟩
  have hv1 : v < 1 := guaranteed_lt_one hv
  obtain ⟨w, hw, hvw⟩ := exists_guaranteed_gt (k := k) hv1
  exact (not_le_of_gt hvw) (hmax hw)

/-- The four-total-sides instance (`k = 1` means one side 0 and three opponents). -/
theorem no_greatest_independent_guarantee_four_sides :
    ¬ ∃ v : ℝ, IsGreatest {v : ℝ | Guaranteed 1 v} v :=
  no_greatest_independent_guarantee 1

end SafeAgents.Others.InfiniteOptions
