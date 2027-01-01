import Trial.AxiomPool.OthersMemorylessMeanPayoff
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Vanishing-discount proof of finite memoryless determinacy

The analytical input is an explicit Abelian limit for eventually periodic
reward streams.  The game-theoretic input is a pair of stationary greedy
strategies for the discounted Bellman equation.  Finiteness lets us freeze
such a pair along a subsequence of discounts tending to one.
-/

namespace SafeAgents.Others.DiscountedDeterminacy

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.EnergyGames
open SafeAgents.Others.MemorylessProfileEnergy
  (MaxValid MinValid action step weight rewardSum play valid_action)
open SafeAgents.Others.MemorylessMeanPayoff

/-! ## Discounted sums of bounded and periodic reward streams -/

/-- The first `n` terms of a discounted reward stream. -/
noncomputable def discountedSum (r : ℕ → ℝ) (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, δ ^ k * r k

/-- The infinite discounted reward stream. -/
noncomputable def discountedValue (r : ℕ → ℝ) (δ : ℝ) : ℝ :=
  ∑' k : ℕ, δ ^ k * r k

lemma summable_discounted {r : ℕ → ℝ} {δ C : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hC : ∀ n, |r n| ≤ C) :
    Summable (fun n => δ ^ n * r n) := by
  have hC0 : 0 ≤ C := (abs_nonneg (r 0)).trans (hC 0)
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hδ hδ1).mul_left C)
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hδ n)]
  calc
    δ ^ n * |r n| ≤ δ ^ n * C := mul_le_mul_of_nonneg_left (hC n) (pow_nonneg hδ n)
    _ = C * δ ^ n := by ring

lemma discountedValue_periodic {r : ℕ → ℝ} {p : ℕ} (hp : 0 < p)
    (hr : Function.Periodic r p) {δ C : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hC : ∀ n, |r n| ≤ C) :
    discountedValue r δ = (∑ k ∈ range p, δ ^ k * r k) / (1 - δ ^ p) := by
  let f : ℕ → ℝ := fun n => δ ^ n * r n
  letI : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hf : Summable f := summable_discounted hδ hδ1 hC
  let e := Nat.divModEquiv p
  have he : Summable (f ∘ e.symm) := (Equiv.summable_iff e.symm).2 hf
  have hδp : δ ^ p < 1 := pow_lt_one₀ hδ hδ1 (Nat.ne_of_gt hp)
  have hδp0 : 0 ≤ δ ^ p := pow_nonneg hδ p
  change (∑' n, f n) = _
  rw [← Equiv.tsum_eq e.symm f]
  change (∑' c : ℕ × Fin p, (f ∘ e.symm) c) = _
  rw [he.tsum_prod]
  let F : ℕ → Fin p → ℝ := fun k j => f (e.symm (k, j))
  have hcomm : (∑' (k : ℕ) (j : Fin p), F k j) =
      ∑' (j : Fin p) (k : ℕ), F k j := by
    exact (show Summable (Function.uncurry F) from he).tsum_comm.symm
  change (∑' (k : ℕ) (j : Fin p), F k j) = _
  rw [hcomm]
  have hterm (k : ℕ) (j : Fin p) : F k j =
      (δ ^ p) ^ k * (δ ^ (j : ℕ) * r (j : ℕ)) := by
    dsimp [F, f, e]
    rw [Nat.divModEquiv_symm_apply]
    have hper : r ((k * p + (j : ℕ))) = r (j : ℕ) := by
      rw [show k * p + (j : ℕ) = (j : ℕ) + k * p by omega]
      exact periodic_add_mul hr k (j : ℕ)
    rw [hper, show k * p + (j : ℕ) = (j : ℕ) + k * p by omega, pow_add,
      mul_comm k p, pow_mul]
    ring
  simp_rw [hterm]
  have hinner (j : Fin p) :
      (∑' k : ℕ, (δ ^ p) ^ k * (δ ^ (j : ℕ) * r (j : ℕ))) =
        (δ ^ (j : ℕ) * r (j : ℕ)) * (1 - δ ^ p)⁻¹ := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hδp0 hδp]
    ring
  simp_rw [hinner]
  rw [tsum_mul_right, tsum_fintype]
  rw [Fin.sum_univ_eq_sum_range (fun n => δ ^ n * r n) p]
  rfl

lemma tendsto_normalized_discountedValue_periodic {r : ℕ → ℝ} {p : ℕ}
    (hp : 0 < p) (hr : Function.Periodic r p) {C : ℝ}
    (hC : ∀ n, |r n| ≤ C) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 1)) (hupos : ∀ᶠ n in atTop, 0 < u n)
    (hu1 : ∀ᶠ n in atTop, u n < 1) :
    Tendsto (fun n => (1 - u n) * discountedValue r (u n)) atTop
      (𝓝 ((∑ k ∈ range p, r k) / (p : ℝ))) := by
  let N : ℝ → ℝ := fun δ => ∑ k ∈ range p, δ ^ k * r k
  let G : ℝ → ℝ := fun δ => ∑ k ∈ range p, δ ^ k
  have hN : Tendsto (fun n => N (u n)) atTop (𝓝 (∑ k ∈ range p, r k)) := by
    dsimp [N]
    apply tendsto_finsetSum
    intro k _hk
    simpa using (hu.pow k).mul_const (r k)
  have hG : Tendsto (fun n => G (u n)) atTop (𝓝 (p : ℝ)) := by
    have h : Tendsto (fun n : ℕ => G (u n)) atTop
        (𝓝 (∑ _k ∈ range p, (1 : ℝ))) := by
      dsimp [G]
      apply tendsto_finsetSum
      intro k _hk
      simpa using hu.pow k
    simpa using h
  have hmain : Tendsto (fun n => N (u n) / G (u n)) atTop
      (𝓝 ((∑ k ∈ range p, r k) / (p : ℝ))) :=
    hN.div hG (by exact_mod_cast (Nat.ne_of_gt hp))
  apply hmain.congr'
  filter_upwards [hupos, hu1] with n hn hn1
  have hn0 : 0 ≤ u n := hn.le
  have hformula := discountedValue_periodic (r := r) hp hr hn0 hn1 hC
  have hGpos : 0 < G (u n) := by
    dsimp [G]
    apply Finset.sum_pos
    · intro k _hk
      exact pow_pos hn k
    · exact nonempty_range_iff.mpr (Nat.ne_of_gt hp)
  have hfactor : 1 - u n ^ p = (1 - u n) * G (u n) := by
    have h := mul_geom_sum (u n) p
    dsimp [G]
    linarith
  dsimp [N]
  rw [hformula, hfactor]
  field_simp [ne_of_gt hn, ne_of_gt hGpos, sub_ne_zero.mpr (ne_of_lt hn1)]

lemma discountedValue_eq_prefix_add (r : ℕ → ℝ) (i : ℕ) {δ C : ℝ}
    (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hC : ∀ n, |r n| ≤ C) :
    discountedValue r δ = discountedSum r δ i +
      δ ^ i * discountedValue (fun n => r (i + n)) δ := by
  have hf : Summable (fun n => δ ^ n * r n) := summable_discounted hδ hδ1 hC
  have hsplit := hf.sum_add_tsum_nat_add i
  change (∑' n, δ ^ n * r n) = _
  rw [← hsplit]
  congr 1
  dsimp [discountedValue]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [show n + i = i + n by omega, pow_add]
  ring

lemma tendsto_normalized_discountedValue_of_periodic_tail {r : ℕ → ℝ}
    {i p : ℕ} (hp : 0 < p) (hr : Function.Periodic (fun n => r (i + n)) p)
    {C : ℝ} (hC : ∀ n, |r n| ≤ C) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 1)) (hupos : ∀ᶠ n in atTop, 0 < u n)
    (hu1 : ∀ᶠ n in atTop, u n < 1) :
    Tendsto (fun n => (1 - u n) * discountedValue r (u n)) atTop
      (𝓝 ((∑ k ∈ range p, r (i + k)) / (p : ℝ))) := by
  have htail := tendsto_normalized_discountedValue_periodic (r := fun n => r (i + n))
    hp hr (fun n => hC (i + n)) hu hupos hu1
  have hone : Tendsto (fun n => 1 - u n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.sub hu :
      Tendsto (fun n => (1 : ℝ) - u n) atTop (𝓝 (1 - 1)))
  have hsum : Tendsto (fun n => discountedSum r (u n) i) atTop
      (𝓝 (discountedSum r 1 i)) := by
    dsimp [discountedSum]
    apply tendsto_finsetSum
    intro k _hk
    simpa using (hu.pow k).mul_const (r k)
  have hprefix : Tendsto (fun n => (1 - u n) * discountedSum r (u n) i)
      atTop (𝓝 0) := by
    simpa using hone.mul hsum
  have hpow : Tendsto (fun n => u n ^ i) atTop (𝓝 1) := by
    simpa using hu.pow i
  have hsecond := hpow.mul htail
  have hadd := hprefix.add hsecond
  have hl : (fun n => (1 - u n) * discountedSum r (u n) i + u n ^ i *
      ((1 - u n) * discountedValue (fun n => r (i + n)) (u n))) =ᶠ[atTop]
      (fun n => (1 - u n) * discountedValue r (u n)) := by
    filter_upwards [hupos, hu1] with n hn hn1
    rw [discountedValue_eq_prefix_add r i hn.le hn1 hC]
    dsimp [discountedValue]
    ring
  have hadd' : Tendsto (fun x => (1 - u x) * discountedSum r (u x) i + u x ^ i *
      ((1 - u x) * discountedValue (fun n => r (i + n)) (u x))) atTop
      (𝓝 ((∑ k ∈ range p, r (i + k)) / (p : ℝ))) := by
    simpa using hadd
  exact Tendsto.congr' hl hadd' 

end SafeAgents.Others.DiscountedDeterminacy
