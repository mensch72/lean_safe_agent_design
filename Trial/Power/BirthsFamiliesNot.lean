import Trial.Power.BirthsFamilies
import Mathlib.NumberTheory.Real.Irrational

/-!
# No axiom of the two lists can be dropped

For each axiom of `level_family` and of `power_family` (`Trial/Power/BirthsFamilies.lean`) there is
a ranking that meets the others and not this one (**`level_needed`**, **`power_needed`**).

| dropped | in the family with a level | in the family with a power of the number |
|---|---|---|
| `RankEqual` | all groups are equally good | all groups are equally good |
| `AxiomNoCompRank` | the sum of the powers | the mean of the powers |
| `AxiomSeparable` | the mean for `ξ = 1` | |
| `AxiomShiftAll` | | the level `c = 1` for `ξ = 1` |
| `AxiomCopies` | | the mean plus the number of humans |
| `AxiomFewMore` | the total plus a wild function of the number | the mean plus one of its log |

The last line uses an additive function that is not linear (`exists_wild`; it needs the axiom of
choice). Nobody would propose these rankings; they only show that the axiom of regularity is not a
consequence of the others.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

/-- **There is an additive function that is not linear.** -/
theorem exists_wild : ∃ f : ℝ → ℝ, (∀ x y, f (x + y) = f x + f y) ∧ ∃ N, 0 < N ∧ f N ≠ f 1 * N := by
  have h1 : √2 ∉ Submodule.span ℚ {(1 : ℝ)} := fun h => by
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 h
    refine irrational_sqrt_two ⟨q, ?_⟩
    rw [← hq, Rat.smul_def, mul_one]
  obtain ⟨g, hg, hg1⟩ := Submodule.exists_le_ker_of_notMem h1
  have h2 : g 1 = 0 := hg1 (Submodule.mem_span_singleton_self 1)
  refine ⟨fun x => (g x : ℝ), fun x y => by simp only [map_add, Rat.cast_add], √2,
    by positivity, ?_⟩
  simp only [h2, Rat.cast_zero, zero_mul]
  exact_mod_cast hg

/-- A mean plus any function of the number of humans meets the axioms for equal numbers.

* `lam`: the order of the mean
* `g`: the function of the number of humans

The result is `RankEqual` for this value. -/
theorem rankEqual_mean (lam : ℝ) (g : ℝ → ℝ) : RankEqual fun m => meanOf lam m + g (size m) := by
  refine (rankEqual_iff _).2 ⟨fun N x y hN _ hxy => ?_, lam, fun m hm => ?_⟩
  · simp only [(isMean_meanOf lam).one _ _ hN, size_one]
    linarith
  · simp only [(isMean_meanOf lam).one _ _ hm.size_pos, size_one]

/-- If no gain of one player compensates everything for such a value, the order of the mean is
positive.

* `lam`: the order of the mean (implicit)
* `g`: the function of the number of humans (implicit)
* `h`: no gain of one player compensates everything for the mean plus `g`

The result is `0 < lam`. -/
theorem noComp_mean {lam : ℝ} {g : ℝ → ℝ}
    (h : AxiomNoCompRank fun m => meanOf lam m + g (size m)) : 0 < lam := by
  obtain ⟨ω, y, m, hω, hy, hm, hB⟩ := h
  exact lam_pos_of_noComp (Φ := fun m => meanOf lam m + g (size m)) (fun _ _ => rfl)
    ⟨ω, _, m, hω, hm, hB⟩

/-- For a mean of positive order no gain of one player compensates everything.

* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `g`: the function of the number of humans

The result is `AxiomNoCompRank` for this value. -/
theorem noCompRank_mean {ξ : ℝ} (hξ : 0 < ξ) (g : ℝ → ℝ) :
    AxiomNoCompRank fun m => meanOf ξ m + g (size m) :=
  noCompRank_of hξ fun m m' hm hm' e e' => by
    have h1 : meanOf ξ m ≤ meanOf ξ m' := by
      rw [← lowOf_le_iff hξ, ← mul_le_mul_iff_right₀ hm.size_pos]
      nth_rw 1 [e]
      rwa [size_mul_lowOf hξ hm', size_mul_lowOf hξ hm]
    simp only [e]
    linarith

/-- For a mean plus a function of the number a common shift does not matter.

* `lam`: the order of the mean
* `g`: the function of the number of humans

The result is `AxiomShiftAll` for this value. -/
theorem shiftAll_mean (lam : ℝ) (g : ℝ → ℝ) : AxiomShiftAll fun m => meanOf lam m + g (size m) :=
  fun t m m' _ hm hm' => by
    simp only [(isMean_meanOf lam).raise t m hm.ne_zero hm.allPos,
      (isMean_meanOf lam).raise t m' hm'.ne_zero hm'.allPos, size_raise]
    constructor <;> intro h <;> linarith

/-! ### The family with a level -/

/-- **Every axiom is needed for the family with a level.** -/
theorem level_needed :
    (∃ Φ, ¬ RankEqual Φ ∧ AxiomNoCompRank Φ ∧ AxiomSeparable Φ ∧ AxiomFewMore Φ) ∧
    (∃ Φ, RankEqual Φ ∧ ¬ AxiomNoCompRank Φ ∧ AxiomSeparable Φ ∧ AxiomFewMore Φ) ∧
    (∃ Φ, RankEqual Φ ∧ AxiomNoCompRank Φ ∧ ¬ AxiomSeparable Φ ∧ AxiomFewMore Φ) ∧
    (∃ Φ, RankEqual Φ ∧ AxiomNoCompRank Φ ∧ AxiomSeparable Φ ∧ ¬ AxiomFewMore Φ) := by
  have p0 : IsProfile {((1 : ℝ), (0 : ℝ))} := isProfile_one one_pos le_rfl
  refine ⟨⟨fun _ => 0, fun h => lt_irrefl _ (h.more 1 0 1 one_pos le_rfl one_pos),
      ⟨1, 0, _, one_pos, le_rfl, p0, fun _ _ => le_rfl⟩, fun _ _ _ _ _ _ _ => Iff.rfl,
      ⟨1, 0, 1, one_pos, le_rfl, one_pos, fun _ _ _ => ⟨0, le_rfl, rfl⟩⟩⟩, ?_, ?_, ?_⟩
  · -- the sum of the powers
    have h0 : ∀ m, IsProfile m → genSum 0 m = size m * meanOf 0 m := fun m hm => by
      have := certGen_meanOf 0 hm.ne_zero hm.allPos
      rw [certGen, ite_eq_left rfl, mul_comm] at this
      exact this.symm
    refine ⟨genSum 0, (rankEqual_iff _).2 ⟨fun N x y hN hx hxy => ?_, 0, fun m hm => ?_⟩,
      fun ⟨ω, y, m, hω, hy, hm, hB⟩ => ?_, fun q m m' _ _ _ _ => ?_,
      1, 1, 1, one_pos, zero_le_one, one_pos, fun ω hω _ => ⟨1 / (1 + ω), by positivity, ?_⟩⟩
    · rw [genSum_one, genSum_one]
      exact mul_lt_mul_of_pos_left ((certGen_strictMono 0) hxy) hN
    · rw [h0 m hm, genSum_one, certGen, ite_eq_left rfl]
    · have hN := hm.size_pos
      have h1 := hB (((ω + size m) * y - genSum 0 m + 1) / ω) (by
        have h2 := hB 0 le_rfl
        rw [genSum_cons, genSum_one, certGen, ite_eq_left rfl, certGen, ite_eq_left rfl] at h2
        exact div_nonneg (by linarith) hω.le)
      rw [genSum_cons, genSum_one, certGen, ite_eq_left rfl, certGen, ite_eq_left rfl,
        mul_div_cancel₀ _ hω.ne'] at h1
      linarith
    · obtain ⟨ω, x⟩ := q
      rw [genSum_cons, genSum_cons, add_le_add_iff_left]
    · rw [genSum_one, genSum_one, certGen, ite_eq_left rfl, certGen, ite_eq_left rfl]
      field_simp
  · -- the mean
    have h := rankEqual_mean 1 fun _ => 0
    refine ⟨_, h, noCompRank_mean one_pos fun _ => 0, fun hs => ?_,
      1, 0, 1, one_pos, le_rfl, one_pos, fun ω hω _ => ⟨0, le_rfl, ?_⟩⟩
    · have p1 : IsProfile {((2 : ℝ), (0 : ℝ))} := isProfile_one two_pos le_rfl
      have h1 := (hs (1, 1) _ _ one_pos zero_le_one p0 p1).2
        (by simp only [(isMean_meanOf 1).one _ _ one_pos, (isMean_meanOf 1).one _ _ two_pos]; rfl)
      have q1 := p0.others.cons one_pos (zero_le_one (α := ℝ))
      have q2 := p1.others.cons one_pos (zero_le_one (α := ℝ))
      simp only [add_zero] at h1
      have e1 := size_mul_lowOf one_pos q1
      have e2 := size_mul_lowOf one_pos q2
      have e3 := (lowOf_le_iff one_pos).2 h1
      rw [size_cons, size_one, aggLow_cons', aggLow_one', lowOf_zero] at e1 e2
      have e5 : lowOf 1 1 = 1 / 2 := by
        rw [lowOf, one_mul, Real.rpow_neg_one, one_div]
      rw [e5] at e1 e2
      linarith
    · simp only [(isMean_meanOf 1).one _ _ one_pos,
        (isMean_meanOf 1).one _ _ (add_pos one_pos hω)]
  · -- an additive function that is not linear
    obtain ⟨f, hf, N, hN, hfN⟩ := exists_wild
    refine ⟨fun m => -aggLow 1 m + f (size m), (rankEqual_iff _).2
      ⟨fun N x y hN _ hxy => ?_, 1, fun m hm => ?_⟩, noCompRank_of one_pos fun m m' _ _ e e' => ?_,
      fun q m m' _ _ _ _ => ?_, fun ⟨n, x, δ, hn, hx, hδ, h⟩ => hfN ?_⟩
    · simp only [aggLow_one', size_one]
      have := mul_lt_mul_of_pos_left ((lowOf_lt_iff one_pos).2 hxy) hN
      linarith
    · simp only [aggLow_one', size_one, size_mul_lowOf one_pos hm]
    · simp only [e]
      linarith
    · obtain ⟨ω, x⟩ := q
      simp only [aggLow_cons', size_cons, hf]
      constructor <;> intro h <;> linarith
    · refine linear_of_bounded (B := n * lowOf 1 x) (fun M N _ _ => hf M N) hδ
        (fun ω hω hωδ => ?_) hN
      obtain ⟨x', hx', e⟩ := h ω hω hωδ
      simp only [aggLow_one', size_one, hf] at e
      have := mul_pos (add_pos hn hω) (lowOf_pos 1 x')
      linarith

/-! ### The family with a power of the number -/

/-- **Every axiom is needed for the family with a power of the number.** -/
theorem power_needed :
    (∃ Φ, ¬ RankEqual Φ ∧ AxiomNoCompRank Φ ∧ AxiomShiftAll Φ ∧ AxiomCopies Φ ∧ AxiomFewMore Φ) ∧
    (∃ Φ, RankEqual Φ ∧ ¬ AxiomNoCompRank Φ ∧ AxiomShiftAll Φ ∧ AxiomCopies Φ ∧ AxiomFewMore Φ) ∧
    (∃ Φ, RankEqual Φ ∧ AxiomNoCompRank Φ ∧ ¬ AxiomShiftAll Φ ∧ AxiomCopies Φ ∧ AxiomFewMore Φ) ∧
    (∃ Φ, RankEqual Φ ∧ AxiomNoCompRank Φ ∧ AxiomShiftAll Φ ∧ ¬ AxiomCopies Φ ∧ AxiomFewMore Φ) ∧
    (∃ Φ, RankEqual Φ ∧ AxiomNoCompRank Φ ∧ AxiomShiftAll Φ ∧ AxiomCopies Φ ∧
      ¬ AxiomFewMore Φ) := by
  have p0 : IsProfile {((1 : ℝ), (0 : ℝ))} := isProfile_one one_pos le_rfl
  refine ⟨⟨fun _ => 0, fun h => lt_irrefl _ (h.more 1 0 1 one_pos le_rfl one_pos),
      ⟨1, 0, _, one_pos, le_rfl, p0, fun _ _ => le_rfl⟩, fun _ _ _ _ _ _ => Iff.rfl,
      fun _ _ _ _ _ _ => Iff.rfl,
      ⟨1, 0, 1, one_pos, le_rfl, one_pos, fun _ _ _ => ⟨0, le_rfl, rfl⟩⟩⟩, ?_, ?_, ?_, ?_⟩
  · -- the mean of the powers
    refine ⟨_, rankEqual_mean 0 fun _ => 0, fun h => lt_irrefl _ (noComp_mean (g := fun _ => 0) h),
      shiftAll_mean 0 fun _ => 0, fun t m m' ht hm hm' => ?_,
      1, 0, 1, one_pos, le_rfl, one_pos, fun ω hω _ => ⟨0, le_rfl, ?_⟩⟩
    · simp only [(isMean_meanOf 0).scaled ht hm.ne_zero hm.allPos,
        (isMean_meanOf 0).scaled ht hm'.ne_zero hm'.allPos]
    · simp only [(isMean_meanOf 0).one _ _ one_pos,
        (isMean_meanOf 0).one _ _ (add_pos one_pos hω)]
  · -- a level
    obtain ⟨h1, h2, h3, h4⟩ := (level_family fun m => -loss 1 (1 / 2) m).2
      ⟨1, 1 / 2, one_pos, fun m m' _ _ => neg_le_neg_iff⟩
    refine ⟨_, h1, h2, fun h => ?_, fun t m m' ht _ _ => ?_, h4⟩
    · obtain ⟨ξ, hξ, h5⟩ := (both_families _).1 ⟨h1, h2, h3, h, h4⟩
      -- more powerless humans are worse, and more humans with power `2` are better
      have q : ∀ N x : ℝ, 0 < N → 0 ≤ x → IsProfile {(N, x)} := fun N x hN hx => isProfile_one hN hx
      have h6 := (h5 _ _ (q 1 2 one_pos two_pos.le) (q 2 2 two_pos two_pos.le)).1 (by
        simp only [loss_one, lowOf]
        rw [show (2 : ℝ) ^ (-(1 * 2) : ℝ) = 1 / 4 by
          rw [show (-(1 * 2) : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num]
        norm_num)
      rw [aggLow_one', aggLow_one'] at h6
      linarith [lowOf_pos ξ 2]
    · have h5 : ∀ m, loss 1 (1 / 2) (scaled t m) = t * loss 1 (1 / 2) m := fun m => by
        rw [loss_eq, loss_eq, aggLow_scaled, size_scaled]
        ring
      simp only [h5, neg_le_neg_iff, mul_le_mul_iff_right₀ ht]
  · -- the mean plus the number
    refine ⟨_, rankEqual_mean 1 fun N => N, noCompRank_mean one_pos fun N => N,
      shiftAll_mean 1 fun N => N, fun h => ?_,
      1, 1, 1, one_pos, zero_le_one, one_pos, fun ω hω hω1 => ⟨1 - ω, by linarith, ?_⟩⟩
    · have p1 : IsProfile {((1 : ℝ), (1 : ℝ))} := isProfile_one one_pos zero_le_one
      have p2 : IsProfile {((2 : ℝ), (0 : ℝ))} := isProfile_one two_pos le_rfl
      have h1 := (h 2 _ _ two_pos p2 p1).2 (by
        simp only [(isMean_meanOf 1).one _ _ one_pos, (isMean_meanOf 1).one _ _ two_pos, size_one]
        norm_num)
      simp only [(isMean_meanOf 1).scaled two_pos p1.ne_zero p1.allPos,
        (isMean_meanOf 1).scaled two_pos p2.ne_zero p2.allPos, size_scaled, size_one,
        (isMean_meanOf 1).one _ _ one_pos, (isMean_meanOf 1).one _ _ two_pos] at h1
      norm_num at h1
    · simp only [(isMean_meanOf 1).one _ _ one_pos,
        (isMean_meanOf 1).one _ _ (add_pos one_pos hω), size_one]
      ring
  · -- an additive function of the logarithm that is not linear
    obtain ⟨f, hf, N, hN, hfN⟩ := exists_wild
    have hlog : ∀ {t N : ℝ}, 0 < t → 0 < N → f (Real.logb 2 (t * N)) =
        f (Real.logb 2 t) + f (Real.logb 2 N) := fun ht hN => by
      rw [Real.logb_mul ht.ne' hN.ne', hf]
    refine ⟨_, rankEqual_mean 1 fun N => f (Real.logb 2 N),
      noCompRank_mean one_pos fun N => f (Real.logb 2 N),
      shiftAll_mean 1 fun N => f (Real.logb 2 N), fun t m m' ht hm hm' => ?_,
      fun ⟨n, x, δ, hn, hx, hδ, h⟩ => hfN ?_⟩
    · simp only [(isMean_meanOf 1).scaled ht hm.ne_zero hm.allPos,
        (isMean_meanOf 1).scaled ht hm'.ne_zero hm'.allPos, size_scaled, hlog ht hm.size_pos,
        hlog ht hm'.size_pos]
      constructor <;> intro h <;> linarith
    · have hδ' : 0 < 1 + δ / n := by positivity
      have h1 := linear_of_bounded (f := fun s => -f s) (B := x)
        (fun M N _ _ => by simp only [hf]; ring)
        (Real.logb_pos (b := 2) (by norm_num) (by linarith [div_pos hδ hn] : 1 < 1 + δ / n))
        (fun s hs hs' => by
          have h3 : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
          have h4 : (2 : ℝ) ^ s < 1 + δ / n := by
            have := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hs'
            rwa [Real.rpow_logb two_pos (by norm_num) hδ'] at this
          have h5 : 0 < n * (2 ^ s - 1) := mul_pos hn (by linarith)
          obtain ⟨x', hx', e⟩ := h (n * (2 ^ s - 1)) h5 (by
            have := mul_lt_mul_of_pos_left h4 hn
            rw [mul_add, mul_div_cancel₀ _ hn.ne'] at this
            linarith)
          simp only [(isMean_meanOf 1).one _ _ (add_pos hn h5), (isMean_meanOf 1).one _ _ hn,
            size_one] at e
          rw [show n + n * ((2 : ℝ) ^ s - 1) = 2 ^ s * n by ring, hlog (by linarith) hn,
            Real.logb_rpow two_pos (by norm_num)] at e
          linarith) hN
      linarith

end Births

end SafeAgents
