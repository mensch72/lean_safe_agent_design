import SafeAgents.GoalFree.Prospects
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Order.Monotone

/-!
# Any lot among plans is nearly an even lot among a fixed number of them

A plan gives each outcome the law of the time at which it comes. Here any lot among any number of
plans is compared with even lots: `n` plans, each drawn with the chance `1/n`.

**Main result** (`exists_even_lot`). For each error `δ > 0` there is one number `n` such that for
every lot there are `n` plans (repetitions allowed) for which this holds: by each time, each outcome
has come under the lot with at most `δ` more chance than under the even lot of these `n` plans. The
number does not depend on the lot. (In the proof it depends on `δ` and on the number of outcomes
only.)

**Proof.** For each outcome, finitely many times tell its chances up to a small error
(`exists_quantiles`). For finitely many numbers that are read off a plan, the `n` plans are chosen
one after the other, each such that it does not add to the error so far (`exists_sample`); then the
sum of the squares of the errors grows with `n` only, and not with its square.
-/

namespace SafeAgents

open MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

/-! ### Plans that are chosen one after the other -/

/-- **A plan that does not add to the error**: for each linear function of the numbers read off a
plan there is a plan whose value is at most the mean over the lot.

* `[Fintype M]`: `M` is finite
* `B`, `M`: the plans; the names of the numbers (implicit)
* `q`: the lot
* `g`: the numbers read off each plan (implicit)
* `h0`, `h1`: they lie between 0 and 1
* `D`: the weights of the linear function

The result is the plan. -/
theorem exists_le_mean {B M : Type} [Fintype M] (q : PMF B) {g : B → M → ℝ}
    (h0 : ∀ b k, 0 ≤ g b k) (h1 : ∀ b k, g b k ≤ 1) (D : M → ℝ) :
    ∃ b, ∑ k, D k * g b k ≤ ∑ k, D k * ∑' b, (q b).toReal * g b k := by
  let _ : MeasurableSpace B := ⊤
  have : MeasurableSingletonClass B := ⟨fun _ => trivial⟩
  have hi : ∀ k, Integrable (fun b => g b k) q.toMeasure := fun k =>
    Integrable.of_bound measurable_from_top.aestronglyMeasurable 1 (Eventually.of_forall fun b => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 b k)]
      exact h1 b k)
  have hs : Integrable (fun b => ∑ k, D k * g b k) q.toMeasure :=
    integrable_finsetSum _ fun k _ => (hi k).const_mul (D k)
  obtain ⟨b, hb⟩ := exists_le_integral hs
  refine ⟨b, hb.trans (le_of_eq ?_)⟩
  rw [integral_finsetSum _ fun k _ => (hi k).const_mul (D k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, PMF.integral_eq_tsum _ _ (hi k)]
  simp only [smul_eq_mul]

/-- **`n` plans whose errors add up slowly**: the sum of the squares of the summed errors is at most
`n` times the number of the numbers that are read off.

* `[Fintype M]`: `M` is finite
* `B`, `M`: the plans; the names of the numbers (implicit)
* `q`: the lot
* `g`: the numbers read off each plan (implicit)
* `h0`, `h1`: they lie between 0 and 1
* `n`: how many plans are drawn

The result is the choice of the plans, repetitions allowed. -/
theorem exists_sample {B M : Type} [Fintype M] (q : PMF B) {g : B → M → ℝ}
    (h0 : ∀ b k, 0 ≤ g b k) (h1 : ∀ b k, g b k ≤ 1) :
    ∀ n : ℕ, ∃ f : Fin n → B, ∑ k, (∑ i, (g (f i) k - ∑' b, (q b).toReal * g b k)) ^ 2
      ≤ n * Fintype.card M
  | 0 => ⟨fun i => i.elim0, by simp⟩
  | n + 1 => by
      obtain ⟨f, hf⟩ := exists_sample q h0 h1 n
      set G : M → ℝ := fun k => ∑' b, (q b).toReal * g b k with hG
      have s1 : ∑' b, (q b).toReal = 1 := by
        rw [← ENNReal.tsum_toReal_eq fun b => q.apply_ne_top b, q.tsum_coe, ENNReal.toReal_one]
      have sq : Summable fun b => (q b).toReal := by
        by_contra hn
        rw [tsum_eq_zero_of_not_summable hn] at s1
        exact zero_ne_one s1
      have G0 : ∀ k, 0 ≤ G k := fun k =>
        tsum_nonneg fun b => mul_nonneg ENNReal.toReal_nonneg (h0 b k)
      have G1 : ∀ k, G k ≤ 1 := fun k => by
        rw [← s1]
        exact Summable.tsum_le_tsum
          (fun b => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 b k))
          (sq.of_nonneg_of_le (fun b => mul_nonneg ENNReal.toReal_nonneg (h0 b k))
            fun b => mul_le_of_le_one_right ENNReal.toReal_nonneg (h1 b k)) sq
      set D : M → ℝ := fun k => ∑ i, (g (f i) k - G k) with hD
      obtain ⟨b, hb⟩ := exists_le_mean q h0 h1 D
      refine ⟨Fin.cons b f, ?_⟩
      have e : ∀ k, ∑ i : Fin (n + 1), (g ((Fin.cons b f : Fin (n + 1) → B) i) k - G k)
          = (g b k - G k) + D k := fun k => by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hD]
      have p : ∀ k, ((g b k - G k) + D k) ^ 2
          ≤ D k ^ 2 + 2 * (D k * g b k - D k * G k) + 1 := fun k => by
        have a1 : g b k - G k ≤ 1 := by linarith [h1 b k, G0 k]
        have a2 : -1 ≤ g b k - G k := by linarith [h0 b k, G1 k]
        nlinarith
      calc ∑ k, (∑ i : Fin (n + 1), (g ((Fin.cons b f : Fin (n + 1) → B) i) k - G k)) ^ 2
          = ∑ k, ((g b k - G k) + D k) ^ 2 := Finset.sum_congr rfl fun k _ => by rw [e k]
        _ ≤ ∑ k, (D k ^ 2 + 2 * (D k * g b k - D k * G k) + 1) := Finset.sum_le_sum fun k _ => p k
        _ = ∑ k, D k ^ 2 + 2 * (∑ k, D k * g b k - ∑ k, D k * G k) + Fintype.card M := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
              Finset.sum_sub_distrib]
            simp
        _ ≤ n * Fintype.card M + 0 + Fintype.card M := by
            have h3 : ∑ k, D k * g b k ≤ ∑ k, D k * G k := hb
            have h4 : ∑ k, D k ^ 2 ≤ n * Fintype.card M := hf
            linarith
        _ = ((n + 1 : ℕ) : ℝ) * Fintype.card M := by push_cast; ring

/-! ### Finitely many times -/

/-- **`K` times tell a law of the time up to `1/K`**: for each time `t` either at most `1/K` has
come by `t`, or one of the `K` times is not later than `t` and at most `1/K` comes between them.

* `[IsFiniteMeasure μ]`: the mass is finite
* `μ`: the law of the time
* `h1`, `h0`: its mass is at most 1; nothing comes before now
* `K`: how many times (implicit)
* `hK`: there is at least one

The result is the choice of the times. -/
theorem exists_quantiles (μ : Measure ℝ) [IsFiniteMeasure μ] (h1 : μ univ ≤ 1)
    (h0 : μ (Iio 0) = 0) {K : ℕ} (hK : 0 < K) : ∃ s : Fin K → ℝ, ∀ t,
      μ (Iic t) ≤ ENNReal.ofReal (1 / K) ∨
        ∃ k, s k ≤ t ∧ μ (Iic t) ≤ μ (Iic (s k)) + ENNReal.ofReal (1 / K) := by
  have K0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  set A : ℕ → Set ℝ := fun k => {t | ENNReal.ofReal ((k + 1) / K) ≤ μ (Iic t)} with hA
  have bdd : ∀ k, BddBelow (A k) := fun k => ⟨0, fun t ht => by
    by_contra hn
    have h2 : μ (Iic t) = 0 :=
      measure_mono_null (fun x hx => mem_Iio.2 ((mem_Iic.1 hx).trans_lt (not_le.1 hn))) h0
    have h3 : ENNReal.ofReal ((k + 1) / K) ≤ 0 := h2 ▸ ht
    rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h3
    have : (0 : ℝ) < (k + 1) / K := by positivity
    linarith⟩
  -- the least time by which the share has come
  have least : ∀ k, (A k).Nonempty → ENNReal.ofReal ((k + 1) / K) ≤ μ (Iic (sInf (A k))) :=
    fun k hk => by
      obtain ⟨u, u1, u2, u3⟩ := exists_seq_tendsto_sInf hk (bdd k)
      have e : ⋂ n, Iic (u n) = Iic (sInf (A k)) := by
        ext x
        simp only [mem_iInter, mem_Iic]
        exact ⟨fun h => ge_of_tendsto' u2 h, fun h n => h.trans (csInf_le (bdd k) (u3 n))⟩
      have l := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => Iic (u n))
        (fun n => measurableSet_Iic.nullMeasurableSet)
        (fun a b hab => Iic_subset_Iic.2 (u1 hab)) ⟨0, measure_ne_top _ _⟩
      rw [e] at l
      exact ge_of_tendsto' l u3
  refine ⟨fun k => sInf (A k), fun t => ?_⟩
  have fin : μ (Iic t) ≠ ⊤ := measure_ne_top _ _
  set x : ℝ := (μ (Iic t)).toReal with hx
  have x0 : 0 ≤ x := ENNReal.toReal_nonneg
  have x1 : x ≤ 1 := by
    have h2 := ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (subset_univ (Iic t))).trans h1)
    rwa [ENNReal.toReal_one] at h2
  have ex : μ (Iic t) = ENNReal.ofReal x := (ENNReal.ofReal_toReal fin).symm
  by_cases hs : x ≤ 1 / K
  · exact Or.inl (ex ▸ ENNReal.ofReal_le_ofReal hs)
  · right
    rw [not_le, div_lt_iff₀ K0] at hs
    obtain ⟨m, hm⟩ : ∃ m, ⌊x * K⌋₊ = m + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 (Nat.floor_pos.2 hs.le))
    have m1 : (m : ℝ) + 1 ≤ x * K := by
      have := Nat.floor_le (mul_nonneg x0 K0.le)
      rw [hm] at this
      exact_mod_cast this
    have m2 : x * K < (m : ℝ) + 1 + 1 := by
      have := Nat.lt_floor_add_one (x * K)
      rw [hm] at this
      exact_mod_cast this
    have mK : m < K := by
      have : (m : ℝ) + 1 ≤ K := m1.trans (mul_le_of_le_one_left K0.le x1)
      exact_mod_cast this
    have ht : t ∈ A m := by
      show ENNReal.ofReal ((m + 1) / K) ≤ μ (Iic t)
      rw [ex]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ K0).2 m1)
    refine ⟨⟨m, mK⟩, csInf_le (bdd m) ht, ?_⟩
    refine le_trans ?_ (add_le_add_left (least m ⟨t, ht⟩) _)
    rw [ex, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← add_div, le_div_iff₀ K0]
    exact m2.le

/-! ### Even lots -/

/-- **Any lot is nearly an even lot among a fixed number of plans.** One number `n` serves all lots.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`, `B`: the outcomes; the plans, any number of them (implicit)
* `Q`: the law of the time of each outcome under each plan (implicit)
* `h1`: each outcome comes with at most the chance 1
* `h0`: nothing comes before now
* `δ`: the error (implicit)
* `hδ`: it is positive

The result is the number `n`, and for each lot `q` the choice `f` of the `n` plans. -/
theorem exists_even_lot {Ω B : Type} [Fintype Ω] {Q : B → Ω → Measure ℝ}
    (h1 : ∀ b y, Q b y univ ≤ 1) (h0 : ∀ b y, Q b y (Iio 0) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∀ q : PMF B, ∃ f : Fin n → B, ∀ y t, ∑' b, q b * Q b y (Iic t)
      ≤ ∑ i, ENNReal.ofReal (1 / n) * Q (f i) y (Iic t) + ENNReal.ofReal δ := by
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / δ)
  have K0' : (0 : ℝ) < K := (div_pos two_pos hδ).trans hK
  have K0 : 0 < K := Nat.cast_pos.1 K0'
  have K1 : 1 / (K : ℝ) ≤ δ / 2 := by
    rw [div_lt_iff₀ hδ] at hK
    rw [div_le_div_iff₀ K0' two_pos]
    linarith
  set m : ℝ := (Fintype.card (Ω × Fin K) : ℝ) with hm
  obtain ⟨n, hn⟩ := exists_nat_gt (m / (δ / 2) ^ 2)
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have n0' : (0 : ℝ) < n := (div_nonneg m0 (by positivity)).trans_lt hn
  refine ⟨n, Nat.cast_pos.1 n0', fun q => ?_⟩
  -- the law of each outcome under the lot
  set μ : Ω → Measure ℝ := fun y => Measure.sum fun b => q b • Q b y with hμ
  have eμ : ∀ y {s : Set ℝ}, MeasurableSet s → μ y s = ∑' b, q b * Q b y s := fun y s hs => by
    rw [hμ, Measure.sum_apply _ hs]
    exact tsum_congr fun b => by rw [_root_.smul_apply, smul_eq_mul]
  have μ1 : ∀ y, μ y univ ≤ 1 := fun y => by
    rw [eμ y MeasurableSet.univ, ← q.tsum_coe]
    exact tsum_le_tsum fun b => mul_le_of_le_one_right zero_le (h1 b y)
  have μ0 : ∀ y, μ y (Iio 0) = 0 := fun y => by
    rw [eμ y measurableSet_Iio]
    simp [h0]
  have μf : ∀ y, IsFiniteMeasure (μ y) := fun y => ⟨(μ1 y).trans_lt ENNReal.one_lt_top⟩
  choose s hs using fun y => exists_quantiles (μ y) (μ1 y) (μ0 y) K0
  -- the numbers read off a plan
  set g : B → Ω × Fin K → ℝ := fun b z => (Q b z.1 (Iic (s z.1 z.2))).toReal with hg
  have qle : ∀ b y (A : Set ℝ), Q b y A ≤ 1 := fun b y A => (measure_mono (subset_univ _)).trans
    (h1 b y)
  have g1 : ∀ b z, g b z ≤ 1 := fun b z => by
    have := ENNReal.toReal_mono ENNReal.one_ne_top (qle b z.1 (Iic (s z.1 z.2)))
    rwa [ENNReal.toReal_one] at this
  obtain ⟨f, hf⟩ := exists_sample q (fun b z => ENNReal.toReal_nonneg) g1 n
  refine ⟨f, fun y t => ?_⟩
  -- at the chosen times the error is at most `δ / 2`
  have key : ∀ k, μ y (Iic (s y k)) ≤
      ∑ i, ENNReal.ofReal (1 / n) * Q (f i) y (Iic (s y k)) + ENNReal.ofReal (δ / 2) := fun k => by
    have e1 : ∑' b, (q b).toReal * g b (y, k) = (μ y (Iic (s y k))).toReal := by
      rw [eμ y measurableSet_Iic, ENNReal.tsum_toReal_eq fun b =>
        ENNReal.mul_ne_top (q.apply_ne_top b) ((qle b y _).trans_lt ENNReal.one_lt_top).ne]
      exact tsum_congr fun b => ENNReal.toReal_mul.symm
    have h2 := (Finset.single_le_sum (f := fun z => (∑ i, (g (f i) z -
      ∑' b, (q b).toReal * g b z)) ^ 2) (fun z _ => sq_nonneg _)
      (Finset.mem_univ (y, k))).trans hf
    have h3 : (∑ i, (g (f i) (y, k) - ∑' b, (q b).toReal * g b (y, k))) ^ 2 ≤
        (n * (δ / 2)) ^ 2 := by
      refine h2.trans ?_
      rw [div_lt_iff₀ (by positivity)] at hn
      calc (n : ℝ) * m ≤ n * (n * (δ / 2) ^ 2) := mul_le_mul_of_nonneg_left hn.le n0'.le
        _ = (n * (δ / 2)) ^ 2 := by ring
    have h4 := (abs_le.1 (abs_le_of_sq_le_sq h3 (by positivity))).1
    rw [e1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h4
    have h5 : (μ y (Iic (s y k))).toReal ≤ ∑ i, 1 / n * g (f i) (y, k) + δ / 2 := by
      rw [← Finset.mul_sum, one_div, ← sub_le_iff_le_add, le_inv_mul_iff₀ n0']
      linarith
    have fin : μ y (Iic (s y k)) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal fin]
    refine (ENNReal.ofReal_le_ofReal h5).trans (le_of_eq ?_)
    have g0 : ∀ i, 0 ≤ 1 / (n : ℝ) * g (f i) (y, k) := fun i =>
      mul_nonneg (by positivity) ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => g0 i) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun i _ => g0 i]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_toReal ((qle (f i) y _).trans_lt ENNReal.one_lt_top).ne]
  have hd : ENNReal.ofReal (1 / K) ≤ ENNReal.ofReal (δ / 2) := ENNReal.ofReal_le_ofReal K1
  have h22 : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  rw [← eμ y measurableSet_Iic]
  rcases hs y t with h2 | ⟨k, hk, h2⟩
  · refine (h2.trans (hd.trans (ENNReal.ofReal_le_ofReal (half_le_self hδ.le)))).trans le_add_self
  · calc μ y (Iic t) ≤ μ y (Iic (s y k)) + ENNReal.ofReal (1 / K) := h2
      _ ≤ (∑ i, ENNReal.ofReal (1 / n) * Q (f i) y (Iic (s y k)) + ENNReal.ofReal (δ / 2))
          + ENNReal.ofReal (δ / 2) := add_le_add (key k) hd
      _ = ∑ i, ENNReal.ofReal (1 / n) * Q (f i) y (Iic (s y k)) + ENNReal.ofReal δ := by
          rw [add_assoc, h22]
      _ ≤ _ := by
          gcongr

end GoalFree

end SafeAgents
