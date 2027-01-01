import Mathlib
import Trial.Rules.RoughCapThreeBelow661
import Trial.Rules.RoughCapThreeBelowCardFive
import Trial.Rules.RoughCapThreeBelowCardSix

/-!
# Reusable power-mean propagation and sign-case arithmetic

This file isolates the two propagation steps shared by the three-action
coefficient caps.  The first theorem turns a one-variable positive
coefficient certificate into a bound for two aggregate ratios.  The second
turns positive and negative coefficient bounds into an absolute-sum bound.
No exponent-specific polynomial certificate is assumed here.
-/

namespace SafeAgents.Rough.Cap3.PowerMeanPropagation.M9

open scoped Real

/-- The variable-exponent algebraic identity used when taking the `n`th root
in the two-ratio reduction. -/
lemma two_mul_pow_succ_pow_eq_div_two (t : ℝ) (n : ℕ) :
    (2 * t ^ (n + 1)) ^ n = (2 * t ^ n) ^ (n + 1) / 2 := by
  calc
    (2 * t ^ (n + 1)) ^ n = 2 ^ n * (t ^ (n + 1)) ^ n := by rw [mul_pow]
    _ = 2 ^ n * t ^ ((n + 1) * n) := by rw [← pow_mul]
    _ = 2 ^ n * t ^ (n * (n + 1)) := by rw [Nat.mul_comm]
    _ = 2 ^ n * (t ^ n) ^ (n + 1) := by rw [pow_mul]
    _ = (2 * t ^ n) ^ (n + 1) / 2 := by
      rw [mul_pow, pow_succ]
      ring

/-- Propagate a scalar positive-coefficient certificate through the aggregate
power-mean inequality.  Here `n` is the smaller exponent, so the menu
coefficient has exponents `n + 1` and `n`. -/
lemma ratio_pos_le_of_power_mean_general {n : ℕ} (hn : n ≠ 0)
    {X Y c : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hpow : X ^ (n + 1) ≤ 2 * Y ^ n)
    (hscalar : ∀ t : ℝ, 0 ≤ t →
      ((n + 1 : ℕ) : ℝ) / (1 + 2 * t ^ (n + 1)) -
        (n : ℝ) / (1 + 2 * t ^ n) ≤ c) :
    ((n + 1 : ℕ) : ℝ) / (1 + Y) - (n : ℝ) / (1 + X) ≤ c := by
  let t : ℝ := (X / 2) ^ ((n : ℝ)⁻¹)
  have ht : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have htn : t ^ n = X / 2 := by
    dsimp [t]
    exact Real.rpow_inv_natCast_pow (by linarith) hn
  have htX : 2 * t ^ n = X := by rw [htn]; ring
  have hpow' : (2 * t ^ n) ^ (n + 1) ≤ 2 * Y ^ n := by rwa [htX]
  have hpow_n : (2 * t ^ (n + 1)) ^ n ≤ Y ^ n := by
    calc
      (2 * t ^ (n + 1)) ^ n = (2 * t ^ n) ^ (n + 1) / 2 :=
        two_mul_pow_succ_pow_eq_div_two t n
      _ ≤ Y ^ n := by linarith
  have htY : 2 * t ^ (n + 1) ≤ Y :=
    (pow_le_pow_iff_left₀ (by positivity : 0 ≤ 2 * t ^ (n + 1)) hY hn).mp hpow_n
  have hcompare : ((n + 1 : ℕ) : ℝ) / (1 + Y) ≤
      ((n + 1 : ℕ) : ℝ) / (1 + 2 * t ^ (n + 1)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  calc
    ((n + 1 : ℕ) : ℝ) / (1 + Y) - (n : ℝ) / (1 + X) ≤
        ((n + 1 : ℕ) : ℝ) / (1 + 2 * t ^ (n + 1)) - (n : ℝ) / (1 + X) :=
      sub_le_sub_right hcompare _
    _ = ((n + 1 : ℕ) : ℝ) / (1 + 2 * t ^ (n + 1)) -
        (n : ℝ) / (1 + 2 * t ^ n) := by rw [htX]
    _ ≤ c := hscalar t ht

/-- Propagate a scalar certificate and the two-term power-mean inequality to
two nonnegative ratios. -/
lemma two_ratio_pos_le_of_power_mean_general {n : ℕ} (hn : n ≠ 0)
    {u v c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hpow : (u ^ n + v ^ n) ^ (n + 1) ≤
      2 * (u ^ (n + 1) + v ^ (n + 1)) ^ n)
    (hscalar : ∀ t : ℝ, 0 ≤ t →
      ((n + 1 : ℕ) : ℝ) / (1 + 2 * t ^ (n + 1)) -
        (n : ℝ) / (1 + 2 * t ^ n) ≤ c) :
    ((n + 1 : ℕ) : ℝ) / (1 + (u ^ (n + 1) + v ^ (n + 1))) -
      (n : ℝ) / (1 + (u ^ n + v ^ n)) ≤ c := by
  exact ratio_pos_le_of_power_mean_general hn (by positivity) (by positivity)
    hpow hscalar

/-- The general positive-coefficient propagation theorem for a sum of at most
two nonnegative ratios.  Both the power-mean inequality and the scalar
certificate are hypotheses, so this lemma is independent of any particular
exponent or rational cap. -/
lemma normalized_pos_sum_le_of_power_mean_general {A : Type} [DecidableEq A]
    {n : ℕ} (hn : n ≠ 0) {s : Finset A} (hcard : s.card ≤ 2)
    {f : A → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) {c : ℝ}
    (hpow : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      (u ^ n + v ^ n) ^ (n + 1) ≤
        2 * (u ^ (n + 1) + v ^ (n + 1)) ^ n)
    (hscalar : ∀ t : ℝ, 0 ≤ t →
      ((n + 1 : ℕ) : ℝ) / (1 + 2 * t ^ (n + 1)) -
        (n : ℝ) / (1 + 2 * t ^ n) ≤ c) :
    ((n + 1 : ℕ) : ℝ) / (1 + ∑ a ∈ s, f a ^ (n + 1)) -
      (n : ℝ) / (1 + ∑ a ∈ s, f a ^ n) ≤ c := by
  have htwo : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
      ((n + 1 : ℕ) : ℝ) / (1 + (u ^ (n + 1) + v ^ (n + 1))) -
        (n : ℝ) / (1 + (u ^ n + v ^ n)) ≤ c :=
    fun u v hu hv => two_ratio_pos_le_of_power_mean_general hn hu hv
      (hpow u v hu hv) hscalar
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h | h | h
  · have hs : s = ∅ := Finset.card_eq_zero.mp h
    subst s
    have hzero := hscalar 0 (by norm_num)
    norm_num [hn] at hzero ⊢
    linarith
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
    simpa [hn] using htwo (f x) 0 (hf x (by simp)) (by norm_num)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h
    simpa only [Finset.sum_pair hxy] using
      htwo (f x) (f y) (hf x (by simp)) (hf y (by simp))

/-- Exact sign-case arithmetic for three numbers summing to one.  If every
number is at most `P` and every negative part is at most `N`, then
`1 ≤ P` and `1 + N ≤ P` give the absolute-sum cap `2 * P - 1`. -/
lemma abs_sum_three_le_two_mul_sub_one {x y z P N : ℝ}
    (hsum : x + y + z = 1)
    (hx : x ≤ P) (hy : y ≤ P) (hz : z ≤ P)
    (hxneg : -x ≤ N) (hyneg : -y ≤ N) (hzneg : -z ≤ N)
    (hP : 1 ≤ P) (hPN : 1 + N ≤ P) :
    |x| + |y| + |z| ≤ 2 * P - 1 := by
  rcases abs_cases x with ⟨hxabs, hxsign⟩ | ⟨hxabs, hxsign⟩ <;>
    rcases abs_cases y with ⟨hyabs, hysign⟩ | ⟨hyabs, hysign⟩ <;>
    rcases abs_cases z with ⟨hzabs, hzsign⟩ | ⟨hzabs, hzsign⟩ <;>
    rw [hxabs, hyabs, hzabs] <;> nlinarith

/-- Cross-check of the general propagation theorem against the exact
exponent-four rational certificate already in the repository. -/
lemma normalized_pos_four_sum_via_general {A : Type} [DecidableEq A]
    {s : Finset A} (hcard : s.card ≤ 2) {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    4 / (1 + ∑ a ∈ s, f a ^ 4) - 3 / (1 + ∑ a ∈ s, f a ^ 3) ≤
      116023 / 100000 := by
  simpa using
    (normalized_pos_sum_le_of_power_mean_general (A := A) (s := s) (f := f)
      (n := 3) (c := 116023 / 100000) (by norm_num) hcard hf
      (fun u v hu hv => SafeAgents.Rough.Cap3.Below661.power_mean_four_two hu hv)
      (fun t ht =>
        SafeAgents.Rough.Cap3.Below661.normalized_pos_four_le_116023_100000 ht))

/-- Cross-check against the exact exponent-five rational certificate. -/
lemma normalized_pos_five_sum_via_general {A : Type} [DecidableEq A]
    {s : Finset A} (hcard : s.card ≤ 2) {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    5 / (1 + ∑ a ∈ s, f a ^ 5) - 4 / (1 + ∑ a ∈ s, f a ^ 4) ≤
      581 / 500 := by
  simpa using
    (normalized_pos_sum_le_of_power_mean_general (A := A) (s := s) (f := f)
      (n := 4) (c := 581 / 500) (by norm_num) hcard hf
      (fun u v hu hv =>
        SafeAgents.Rough.Cap3.BelowCardFive.M8.power_mean_five_two hu hv)
      (fun t ht =>
        SafeAgents.Rough.Cap3.BelowCardFive.M8.normalized_pos_five_le_581_500 ht))

/-- Cross-check against the exact exponent-six rational certificate. -/
lemma normalized_pos_six_sum_via_general {A : Type} [DecidableEq A]
    {s : Finset A} (hcard : s.card ≤ 2) {f : A → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) :
    6 / (1 + ∑ a ∈ s, f a ^ 6) - 5 / (1 + ∑ a ∈ s, f a ^ 5) ≤
      6 / 5 := by
  simpa using
    (normalized_pos_sum_le_of_power_mean_general (A := A) (s := s) (f := f)
      (n := 5) (c := 6 / 5) (by norm_num) hcard hf
      (fun u v hu hv =>
        SafeAgents.Rough.Cap3.BelowCardSix.M9.power_mean_six_two hu hv)
      (fun t ht =>
        SafeAgents.Rough.Cap3.BelowCardSix.M9.normalized_pos_six_le_six_fifths ht))

/-- The general sign-case theorem recovers the exact exponent-four cap;
the side conditions are discharged by rational arithmetic. -/
lemma abs_sum_three_le_66023_50000_via_general {x y z : ℝ}
    (hsum : x + y + z = 1)
    (hx : x ≤ 116023 / 100000) (hy : y ≤ 116023 / 100000)
    (hz : z ≤ 116023 / 100000)
    (hxneg : -x ≤ 3 / 28) (hyneg : -y ≤ 3 / 28) (hzneg : -z ≤ 3 / 28) :
    |x| + |y| + |z| ≤ 66023 / 50000 := by
  have h := abs_sum_three_le_two_mul_sub_one (P := 116023 / 100000) (N := 3 / 28)
    hsum hx hy hz hxneg hyneg hzneg (by norm_num) (by norm_num)
  norm_num at h
  exact h

end SafeAgents.Rough.Cap3.PowerMeanPropagation.M9
