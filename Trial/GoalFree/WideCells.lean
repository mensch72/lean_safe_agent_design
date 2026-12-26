import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.Topology.Order.IsLUB

/-!
# Power without goals: finite descriptions of a space of outcomes (trial, for review)

The tool for prospects with infinitely many outcomes (`Wide.lean`). Let `v` be a measure on the
outcomes, the volume, and let each plan `a` have a measure `q a` on the outcomes. A *finite
description* names finitely many separate sets of outcomes with positive and finite volumes
(`IsCells`). A set `B` adds `v(B)^(1−ζ) (sup_a q_a(B))^ζ` (`cellTerm`), as an outcome does in the
count of a prospect.

* `sum_cellTerm_le`: for `ζ ≥ 1` no finite description gives more than `∫ F^ζ dv`, if the density of
  each plan is at most `F`.
* `exists_cells`: finite descriptions come as close as one likes to `∫ (sup_a f_a)^ζ dv`, for
  countably many plans with the densities `f_a`.
* `lintegral_iSup_rpow_eq`: so for `ζ ≥ 1` this integral is the supremum over all finite
  descriptions.
* `exists_iSup_withDensity`: with any number of plans, the least measure that lies above the
  measures of all plans has a density, and it is the supremum of the densities of countably many of
  the plans.

**Status**: definitions for review; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set

open scoped ENNReal NNReal

namespace GoalFree

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **A finite description of a space of outcomes**: finitely many separate sets of outcomes, each
measurable, with a positive and finite volume. They need not cover all outcomes.

* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `Ω`: the outcomes (implicit)
* `v`: the volume, a measure on the outcomes
* `T`: the sets, finitely many

The result is a proposition, the conjunction of the fields. -/
structure IsCells (v : Measure Ω) (T : Finset (Set Ω)) : Prop where
  /-- each set is measurable -/
  meas : ∀ B ∈ T, MeasurableSet B
  /-- no two of them share an outcome -/
  apart : (T : Set (Set Ω)).PairwiseDisjoint id
  /-- each has a positive volume -/
  pos : ∀ B ∈ T, v B ≠ 0
  /-- each has a finite volume -/
  fin : ∀ B ∈ T, v B ≠ ∞

/-- **What one set of outcomes adds to the count**: `v(B)^(1−ζ) (sup_a q_a(B))^ζ`.

* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `Ω`: the outcomes (implicit)
* `ζ`: the exponent
* `v`: the volume
* `ι`: the plans (implicit)
* `q`: for each plan a measure on the outcomes
* `B`: the set

The result is an extended nonnegative real. -/
noncomputable def cellTerm (ζ : ℝ) (v : Measure Ω) {ι : Type*} (q : ι → Measure Ω) (B : Set Ω) :
    ℝ≥0∞ :=
  v B ^ (1 - ζ) * (⨆ a, q a B) ^ ζ

variable {ζ : ℝ} {v : Measure Ω} {ι : Type*} {q : ι → Measure Ω}

/-- **The mean of a power is at least the power of the mean**, for a measure `w` with any finite
mass: `w(Ω)^(1−ζ) (∫ F dw)^ζ ≤ ∫ F^ζ dw`.

* `Ω`: the outcomes (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hζ`, `hF`, `h0`, `h1`: `1 ≤ ζ`; `AEMeasurable F w`; `w Set.univ ≠ 0`; `w Set.univ ≠ ⊤`
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `F`: a function on the outcomes (implicit), with `hF`: it is measurable
* `w`: the measure (implicit), with `h0` and `h1`: its mass is not 0, and it is finite

The result is the inequality. -/
theorem rpow_lintegral_le (hζ : 1 ≤ ζ) {w : Measure Ω} {F : Ω → ℝ≥0∞} (hF : AEMeasurable F w)
    (h0 : w univ ≠ 0) (h1 : w univ ≠ ∞) :
    w univ ^ (1 - ζ) * (∫⁻ y, F y ∂w) ^ ζ ≤ ∫⁻ y, F y ^ ζ ∂w := by
  have hζ0 : (0 : ℝ) < ζ := lt_of_lt_of_le one_pos hζ
  have key := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := w) one_pos hζ
    hF.aestronglyMeasurable
  simp only [eLpNorm', eNorm_eq_self, ENNReal.rpow_one, div_one, one_div] at key
  have h2 : (∫⁻ y, F y ∂w) ^ ζ ≤ (∫⁻ y, F y ^ ζ ∂w) * w univ ^ (ζ - 1) := by
    refine (ENNReal.rpow_le_rpow key hζ0.le).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hζ0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hζ0.ne', ENNReal.rpow_one]
    congr 2
    field_simp
  calc w univ ^ (1 - ζ) * (∫⁻ y, F y ∂w) ^ ζ
      ≤ w univ ^ (1 - ζ) * ((∫⁻ y, F y ^ ζ ∂w) * w univ ^ (ζ - 1)) := mul_le_mul' le_rfl h2
    _ = (w univ ^ (1 - ζ) * w univ ^ (ζ - 1)) * ∫⁻ y, F y ^ ζ ∂w := by ring
    _ = ∫⁻ y, F y ^ ζ ∂w := by
        rw [← ENNReal.rpow_add _ _ h0 h1, show (1 - ζ) + (ζ - 1) = 0 by ring, ENNReal.rpow_zero,
          one_mul]

/-- **One set adds at most the integral of `F^ζ` over it**, if `F` bounds the densities.

* `Ω`, `ι`: the outcomes, the plans (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hζ`, `hF`, `hq`, `h0`: `1 ≤ ζ`; `AEMeasurable F v`; `∀ (a : ι), (q a) B ≤ ∫⁻ (y : Ω) in B, F y
  ∂v`; `v B ≠ 0`
* `h1`: `v B ≠ ⊤`
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `v`: the volume (implicit)
* `q`: for each plan the measure of the outcome (implicit)
* `F`: a function on the outcomes (implicit), with `hF`: it is measurable
* `B`: the set (implicit), with `hq`: no plan has more than the integral of `F` over it, `h0`: its
  volume is not 0, and `h1`: its volume is finite

The result is the inequality. -/
theorem cellTerm_le (hζ : 1 ≤ ζ) {F : Ω → ℝ≥0∞} (hF : AEMeasurable F v) {B : Set Ω}
    (hq : ∀ a, q a B ≤ ∫⁻ y in B, F y ∂v) (h0 : v B ≠ 0) (h1 : v B ≠ ∞) :
    cellTerm ζ v q B ≤ ∫⁻ y in B, F y ^ ζ ∂v := by
  refine le_trans (mul_le_mul' le_rfl
    (ENNReal.rpow_le_rpow (iSup_le hq) (one_pos.le.trans hζ))) ?_
  have := rpow_lintegral_le hζ (w := v.restrict B) hF.restrict
    (by rwa [Measure.restrict_apply_univ]) (by rwa [Measure.restrict_apply_univ])
  rwa [Measure.restrict_apply_univ] at this

/-- **No finite description gives more than the integral.**

* `Ω`, `ι`: the outcomes, the plans (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hζ`, `hF`, `hT`: `1 ≤ ζ`; `AEMeasurable F v`; `GoalFree.IsCells v T`
* `hq`: `∀ (a : ι) (B : Set Ω), MeasurableSet B → (q a) B ≤ ∫⁻ (y : Ω) in B, F y ∂v`
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `v`: the volume (implicit)
* `q`: for each plan the measure of the outcome (implicit)
* `F`: a function on the outcomes (implicit), with `hF`: it is measurable, and `hq`: on each set no
  plan has more than its integral
* `T`: the sets of the description (implicit), with `hT`: they are one

The result is the inequality. -/
theorem sum_cellTerm_le (hζ : 1 ≤ ζ) {F : Ω → ℝ≥0∞} (hF : AEMeasurable F v)
    (hq : ∀ a B, MeasurableSet B → q a B ≤ ∫⁻ y in B, F y ∂v) {T : Finset (Set Ω)}
    (hT : IsCells v T) : ∑ B ∈ T, cellTerm ζ v q B ≤ ∫⁻ y, F y ^ ζ ∂v := by
  calc ∑ B ∈ T, cellTerm ζ v q B ≤ ∑ B ∈ T, ∫⁻ y in id B, F y ^ ζ ∂v :=
        Finset.sum_le_sum fun B hB =>
          cellTerm_le hζ hF (fun a => hq a B (hT.meas B hB)) (hT.pos B hB) (hT.fin B hB)
    _ = ∫⁻ y in ⋃ B ∈ T, id B, F y ^ ζ ∂v :=
        (lintegral_biUnion_finset hT.apart hT.meas _).symm
    _ ≤ ∫⁻ y, F y ^ ζ ∂v := setLIntegral_le_lintegral _ _

/-- **A set on which one plan has at least the density `c^(1/ζ)` adds at least `c v(B)`.**

* `Ω`, `ι`: the outcomes, the plans (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `f`: an element of `Ω → ENNReal`
* `hζ`, `hB`, `hq`, `hc`: `0 < ζ`; `MeasurableSet B`; `(q a) B = ∫⁻ (y : Ω) in B, f y ∂v`; `∀ y ∈ B,
  c ≤ f y ^ ζ`
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `v`: the volume (implicit)
* `q`: for each plan the measure of the outcome (implicit)
* `a`: the plan, and `f`: its density (both implicit)
* `B`: the set (implicit), with `hB`: it is measurable, and `hq`: the plan has the integral of `f`
  over it
* `c`: the bound (implicit), with `hc`: on `B` it is at most `f^ζ`
* `h0`, `h1`: the volume of `B` is not 0, and it is finite

The result is the inequality. -/
theorem le_cellTerm (hζ : 0 < ζ) {f : Ω → ℝ≥0∞} {a : ι} {B : Set Ω} (hB : MeasurableSet B)
    (hq : q a B = ∫⁻ y in B, f y ∂v) {c : ℝ≥0∞} (hc : ∀ y ∈ B, c ≤ f y ^ ζ) (h0 : v B ≠ 0)
    (h1 : v B ≠ ∞) : c * v B ≤ cellTerm ζ v q B := by
  have h2 : c ^ ζ⁻¹ * v B ≤ q a B := by
    rw [hq, ← setLIntegral_const]
    refine setLIntegral_mono' hB fun y hy => ?_
    have := ENNReal.rpow_le_rpow (hc y hy) (inv_nonneg.2 hζ.le)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hζ.ne', ENNReal.rpow_one] at this
  have h3 : c * v B ^ ζ ≤ (⨆ a, q a B) ^ ζ := by
    refine le_trans (le_of_eq ?_) (ENNReal.rpow_le_rpow (h2.trans (le_iSup (fun a => q a B) a))
      hζ.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hζ.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hζ.ne',
      ENNReal.rpow_one]
  calc c * v B = v B ^ (1 - ζ) * (c * v B ^ ζ) := by
        rw [mul_left_comm, ← ENNReal.rpow_add _ _ h0 h1, sub_add_cancel, ENNReal.rpow_one]
    _ ≤ cellTerm ζ v q B := by unfold cellTerm; gcongr

/-- **Finite descriptions come as close as one likes to the integral**, for countably many plans
with densities.

* `Ω`, `ι`: the outcomes, the plans (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.SigmaFinite v]`, `[Countable ι]`, `[Nonempty ι]`: the
  measurable sets of `Ω`; the measure is σ-finite; `ι` is countable; `ι` is not empty
* `hζ`, `hf`, `hL`: `0 < ζ`; `∀ (a : ι), Measurable (f a)`; `L < ∫⁻ (y : Ω), (⨆ a, f a y) ^ ζ ∂v`
* `hq`: `∀ (a : ι) (B : Set Ω), MeasurableSet B → (q a) B = ∫⁻ (y : Ω) in B, f a y ∂v`
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `v`: the volume (implicit)
* `q`: for each plan the measure of the outcome (implicit)
* `f`: the densities of the plans (implicit), with `hf`: they are measurable, and `hq`: each plan
  has the integral of its density over each measurable set
* `L`: a bound (implicit), with `hL`: it is less than the integral

The result is the existence of a finite description that gives more than `L`. -/
theorem exists_cells [SigmaFinite v] [Countable ι] [Nonempty ι] (hζ : 0 < ζ)
    {f : ι → Ω → ℝ≥0∞} (hf : ∀ a, Measurable (f a))
    (hq : ∀ a B, MeasurableSet B → q a B = ∫⁻ y in B, f a y ∂v) {L : ℝ≥0∞}
    (hL : L < ∫⁻ y, (⨆ a, f a y) ^ ζ ∂v) :
    ∃ T : Finset (Set Ω), IsCells v T ∧ L < ∑ B ∈ T, cellTerm ζ v q B := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  -- a function with finitely many values, below the integrand, with a finite integral
  obtain ⟨g, hg, hgfin, hgL⟩ : ∃ g : SimpleFunc Ω ℝ≥0,
      (∀ y, (g y : ℝ≥0∞) ≤ (⨆ a, f a y) ^ ζ) ∧ ∫⁻ y, g y ∂v < ∞ ∧ L < ∫⁻ y, g y ∂v := by
    rw [lintegral_eq_nnreal] at hL
    obtain ⟨φ, hφ⟩ := lt_iSup_iff.1 hL
    obtain ⟨hle, hφL⟩ := lt_iSup_iff.1 hφ
    have h' : L < ∫⁻ y, φ y ∂v := by
      refine hφL.trans_le (le_of_eq ?_)
      rw [← SimpleFunc.lintegral_eq_lintegral]
      rfl
    obtain ⟨g, hg, h1, h2⟩ := SimpleFunc.exists_lt_lintegral_simpleFunc_of_lt_lintegral h'
    exact ⟨g, fun y => (ENNReal.coe_le_coe.2 (hg y)).trans (hle y), h1, h2⟩
  -- shrunk a little
  obtain ⟨θ, hθ, hθL⟩ : ∃ θ : ℝ≥0∞, θ < 1 ∧ L < θ * ∫⁻ y, g y ∂v := by
    obtain ⟨K, hLK, hK⟩ := exists_between hgL
    have h0 : ∫⁻ y, (g y : ℝ≥0∞) ∂v ≠ 0 := (bot_le.trans_lt hK).ne'
    refine ⟨K / ∫⁻ y, g y ∂v, (ENNReal.div_lt_iff (Or.inl h0) (Or.inl hgfin.ne)).2 ?_, ?_⟩
    · rwa [one_mul]
    · rwa [ENNReal.div_mul_cancel h0 hgfin.ne]
  -- where `g` has the value `c`, and the plan `e k` is the first one that is good enough
  let A : ℝ≥0 → ℕ → Set Ω := fun c k => {y | θ * c < f (e k) y ^ ζ}
  let E : ℝ≥0 × ℕ → Set Ω := fun p => g ⁻¹' {p.1} ∩ disjointed (A p.1) p.2
  have hA : ∀ c k, MeasurableSet (A c k) := fun c k =>
    measurableSet_lt measurable_const ((hf (e k)).pow_const ζ)
  have hE : ∀ p, MeasurableSet (E p) := fun p =>
    (g.measurableSet_preimage _).inter (MeasurableSet.disjointed (hA p.1) p.2)
  have hdis : ∀ p p' y, y ∈ E p → y ∈ E p' → p = p' := by
    rintro ⟨c, k⟩ ⟨c', k'⟩ y ⟨h1, h2⟩ ⟨h1', h2'⟩
    have hc : c = c' := (show g y = c from h1).symm.trans h1'
    subst hc
    by_contra hne
    exact (disjoint_disjointed (A c) (show k ≠ k' from fun h => hne (by rw [h]))).le_bot ⟨h2, h2'⟩
  have hcover : ∀ c : ℝ≥0, c ≠ 0 → ⋃ k, E (c, k) = g ⁻¹' {c} := by
    intro c hc
    show ⋃ k, g ⁻¹' {c} ∩ disjointed (A c) k = _
    rw [← inter_iUnion, iUnion_disjointed, inter_eq_left]
    intro y hy
    have hy' : g y = c := hy
    have h1 : θ * c < (⨆ a, f a y) ^ ζ := by
      refine lt_of_lt_of_le ?_ (hy' ▸ hg y)
      calc θ * (c : ℝ≥0∞) < 1 * c :=
            ENNReal.mul_lt_mul_left (by exact_mod_cast hc) ENNReal.coe_ne_top hθ
        _ = c := one_mul _
    have h2 : (⨆ a, f a y) ^ ζ = ⨆ a, f a y ^ ζ :=
      (ENNReal.orderIsoRpow ζ hζ).map_iSup _
    rw [h2] at h1
    obtain ⟨a, ha⟩ := lt_iSup_iff.1 h1
    obtain ⟨k, rfl⟩ := he a
    exact mem_iUnion.2 ⟨k, ha⟩
  have hvol : ∀ c : ℝ≥0, c ≠ 0 → v (g ⁻¹' {c}) = ∑' k, v (E (c, k)) := by
    intro c hc
    rw [← hcover c hc, measure_iUnion ?_ fun k => hE (c, k)]
    intro k k' hk
    refine Set.disjoint_left.2 fun y h1 h2 => hk ?_
    exact congrArg Prod.snd (hdis _ _ y h1 h2)
  have hfin : ∀ c : ℝ≥0, c ≠ 0 → v (g ⁻¹' {c}) ≠ ∞ := by
    intro c hc h
    have h1 := mul_meas_ge_le_lintegral (μ := v) (g.measurable.coe_nnreal_ennreal) (c : ℝ≥0∞)
    have h2 : v (g ⁻¹' {c}) ≤ v {y | (c : ℝ≥0∞) ≤ g y} :=
      measure_mono fun y hy => by simp [show g y = c from hy]
    rw [h, top_le_iff] at h2
    rw [h2, ENNReal.mul_top (by exact_mod_cast hc)] at h1
    exact absurd hgfin (not_lt.2 h1)
  -- the integral of `g` as a sum over these sets
  have hsum : θ * ∫⁻ y, g y ∂v = ⨆ K : ℕ, ∑ p ∈ g.range ×ˢ Finset.range K,
      θ * p.1 * v (E p) := by
    have h1 : ∫⁻ y, (g y : ℝ≥0∞) ∂v = ∑ c ∈ g.range, (c : ℝ≥0∞) * v (g ⁻¹' {c}) := by
      have := SimpleFunc.map_lintegral (μ := v) (fun c : ℝ≥0 => (c : ℝ≥0∞)) g
      rw [← this, ← SimpleFunc.lintegral_eq_lintegral]
      rfl
    have h2 : ∀ c ∈ g.range, θ * ((c : ℝ≥0∞) * v (g ⁻¹' {c})) = ∑' k, θ * c * v (E (c, k)) := by
      intro c _
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · rw [hvol c hc, ENNReal.tsum_mul_left, mul_assoc]
    rw [h1, Finset.mul_sum, Finset.sum_congr rfl h2,
      ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ENNReal.tsum_eq_iSup_nat]
    refine iSup_congr fun K => ?_
    rw [Finset.sum_product_right]
  rw [hsum] at hθL
  obtain ⟨K, hK⟩ := lt_iSup_iff.1 hθL
  -- the sets with a positive volume
  let J : Finset (ℝ≥0 × ℕ) := (g.range ×ˢ Finset.range K).filter fun p => p.1 ≠ 0 ∧ v (E p) ≠ 0
  have hJ : ∀ p ∈ J, p.1 ≠ 0 ∧ v (E p) ≠ 0 := fun p hp => (Finset.mem_filter.1 hp).2
  have hinj : Set.InjOn E J := by
    intro p hp p' _ h
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero (hJ p hp).2
    exact hdis p p' y hy (h ▸ hy)
  have hsub : ∀ p, E p ⊆ g ⁻¹' {p.1} := fun p => inter_subset_left
  have hfin' : ∀ p ∈ J, v (E p) ≠ ∞ := fun p hp =>
    ne_top_of_le_ne_top (hfin p.1 (hJ p hp).1) (measure_mono (hsub p))
  refine ⟨J.image E, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [Finset.mem_image]
    rintro _ ⟨p, -, rfl⟩
    exact hE p
  · intro B hB B' hB' hne
    simp only [Finset.coe_image, mem_image] at hB hB'
    obtain ⟨p, -, rfl⟩ := hB
    obtain ⟨p', -, rfl⟩ := hB'
    refine Set.disjoint_left.2 fun y h1 h2 => hne ?_
    rw [hdis p p' y h1 h2]
  · simp only [Finset.mem_image]
    rintro _ ⟨p, hp, rfl⟩
    exact (hJ p hp).2
  · simp only [Finset.mem_image]
    rintro _ ⟨p, hp, rfl⟩
    exact hfin' p hp
  · rw [Finset.sum_image hinj]
    refine hK.trans_le ?_
    rw [← Finset.sum_filter_add_sum_filter_not _ fun p : ℝ≥0 × ℕ => p.1 ≠ 0 ∧ v (E p) ≠ 0]
    have hz : ∑ p ∈ (g.range ×ˢ Finset.range K).filter
        (fun p : ℝ≥0 × ℕ => ¬ (p.1 ≠ 0 ∧ v (E p) ≠ 0)), θ * p.1 * v (E p) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have := (Finset.mem_filter.1 hp).2
      rw [not_and_or, not_not, not_not] at this
      rcases this with h | h <;> simp [h]
    rw [hz, add_zero]
    refine Finset.sum_le_sum fun p hp => ?_
    refine le_cellTerm hζ (hE p) (hq (e p.2) _ (hE p)) (fun y hy => ?_) (hJ p hp).2 (hfin' p hp)
    exact le_of_lt (disjointed_subset (A p.1) p.2 hy.2)

/-- **The supremum over all finite descriptions is the integral** of `(sup_a f_a)^ζ`, for countably
many plans with the densities `f_a`.

* `Ω`, `ι`: the outcomes, the plans (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.SigmaFinite v]`, `[Countable ι]`, `[Nonempty ι]`: the
  measurable sets of `Ω`; the measure is σ-finite; `ι` is countable; `ι` is not empty
* `hζ`, `hf`: `1 ≤ ζ`; `∀ (a : ι), Measurable (f a)`
* `hq`: `∀ (a : ι) (B : Set Ω), MeasurableSet B → (q a) B = ∫⁻ (y : Ω) in B, f a y ∂v`
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `v`: the volume (implicit)
* `q`: for each plan the measure of the outcome (implicit)
* `f`: the densities (implicit), with `hf`: they are measurable, and `hq`: each plan has the
  integral of its density over each measurable set

The result is the equation. -/
theorem lintegral_iSup_rpow_eq [SigmaFinite v] [Countable ι] [Nonempty ι] (hζ : 1 ≤ ζ)
    {f : ι → Ω → ℝ≥0∞} (hf : ∀ a, Measurable (f a))
    (hq : ∀ a B, MeasurableSet B → q a B = ∫⁻ y in B, f a y ∂v) :
    ∫⁻ y, (⨆ a, f a y) ^ ζ ∂v =
      ⨆ (T : Finset (Set Ω)) (_ : IsCells v T), ∑ B ∈ T, cellTerm ζ v q B := by
  refine le_antisymm (le_of_forall_lt fun L hL => ?_) (iSup₂_le fun T hT => ?_)
  · obtain ⟨T, hT, h⟩ := exists_cells (one_pos.trans_le hζ) hf hq hL
    exact h.trans_le (le_iSup₂_of_le T hT le_rfl)
  · refine sum_cellTerm_le hζ (Measurable.iSup hf).aemeasurable (fun a B hB => ?_) hT
    rw [hq a B hB]
    exact lintegral_mono fun y => le_iSup (fun a => f a y) a

/-! ### The greatest of many densities -/

/-- **Countably many functions suffice for the greatest of them**, up to sets of volume 0.

* `Ω`: the outcomes (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.SigmaFinite v]`, `[Nonempty ι]`: the measurable sets of
  `Ω`; the measure is σ-finite; `ι` is not empty
* `hf`: `∀ (a : ι), Measurable (f a)`
* `v`: the volume (implicit)
* `ι`: the index of the functions, any number of them (implicit)
* `f`: the functions (implicit), with `hf`: they are measurable

The result is the existence of a sequence of indices such that almost everywhere the supremum over
the sequence is at least each of the functions. -/
theorem exists_seq_ae_le [SigmaFinite v] [Nonempty ι] {f : ι → Ω → ℝ≥0∞}
    (hf : ∀ a, Measurable (f a)) : ∃ e : ℕ → ι, ∀ a, ∀ᵐ y ∂v, f a y ≤ ⨆ n, f (e n) y := by
  -- a bounded number that falls when the supremum rises, for a finite measure with the same null
  -- sets
  let J : (ℕ → ι) → ℝ≥0∞ := fun e => ∫⁻ y, (1 + ⨆ n, f (e n) y)⁻¹ ∂v.toFinite
  have hmeas : ∀ e : ℕ → ι, Measurable fun y => (1 + ⨆ n, f (e n) y)⁻¹ := fun e =>
    (measurable_const.add (Measurable.iSup fun n => hf (e n))).inv
  obtain ⟨u, -, hu, hmem⟩ := exists_seq_tendsto_sInf (range_nonempty J) (OrderBot.bddBelow _)
  choose E hE using hmem
  -- all members of all these sequences
  let e : ℕ → ι := fun n => E n.unpair.1 n.unpair.2
  have hle : ∀ k, J e ≤ J (E k) := fun k => by
    refine lintegral_mono fun y => ENNReal.inv_le_inv.2 (add_le_add le_rfl (iSup_le fun n => ?_))
    refine le_iSup_of_le (Nat.pair k n) (le_of_eq ?_)
    simp [e]
  have hmin : ∀ e', J e ≤ J e' := fun e' =>
    (ge_of_tendsto' hu fun k => (hle k).trans (le_of_eq (hE k))).trans (sInf_le ⟨e', rfl⟩)
  refine ⟨e, fun a => ?_⟩
  -- one more member changes nothing
  let e' : ℕ → ι := fun n => Nat.casesOn n a e
  have hsup : ∀ y, ⨆ n, f (e' n) y = f a y ⊔ ⨆ n, f (e n) y := fun y =>
    (sup_iSup_nat_succ fun n => f (e' n) y).symm
  have hfin : J e' ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_ne_top v.toFinite univ) ?_
    calc J e' ≤ ∫⁻ _, 1 ∂v.toFinite := lintegral_mono fun y =>
          (ENNReal.inv_le_inv.2 le_self_add).trans (le_of_eq inv_one)
      _ = v.toFinite univ := lintegral_one
  have h1 := ae_eq_of_ae_le_of_lintegral_le (μ := v.toFinite)
    (f := fun y => (1 + ⨆ n, f (e' n) y)⁻¹) (g := fun y => (1 + ⨆ n, f (e n) y)⁻¹)
    (ae_of_all _ fun y => ENNReal.inv_le_inv.2 (add_le_add le_rfl
      (le_sup_right.trans (le_of_eq (hsup y).symm)))) hfin (hmeas e).aemeasurable (hmin e')
  refine (absolutelyContinuous_toFinite v).ae_le ?_
  filter_upwards [h1] with y hy
  have h2 := (ENNReal.add_right_inj ENNReal.one_ne_top).1 (inv_injective hy)
  exact (le_sup_left.trans (le_of_eq (hsup y).symm)).trans (le_of_eq h2)

/-- **A measure that lies above two measures with densities lies above the one with the greater
density.**

* `Ω`: the outcomes (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hf`, `hg`, `h1`, `h2`: `Measurable f`; `Measurable g`; `v.withDensity f ≤ m`; `v.withDensity g ≤
  m`
* `v`: the volume (implicit)
* `f`, `g`: the two densities (implicit), with `hf` and `hg`: they are measurable
* `m`: the measure (implicit), with `h1` and `h2`: it lies above both

The result is the inequality between measures. -/
theorem withDensity_sup_le {f g : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {m : Measure Ω} (h1 : v.withDensity f ≤ m) (h2 : v.withDensity g ≤ m) :
    v.withDensity (f ⊔ g) ≤ m := by
  refine Measure.le_iff.2 fun B hB => ?_
  have hA : MeasurableSet {y | f y ≤ g y} := measurableSet_le hf hg
  rw [withDensity_apply _ hB, ← lintegral_inter_add_sdiff _ B hA, ← measure_inter_add_sdiff B hA]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) (h2 (B ∩ {y | f y ≤ g y}))
    rw [withDensity_apply _ (hB.inter hA)]
    exact setLIntegral_congr_fun (hB.inter hA) fun y hy => sup_eq_right.2 hy.2
  · refine le_trans (le_of_eq ?_) (h1 (B \ {y | f y ≤ g y}))
    rw [withDensity_apply _ (hB.diff hA)]
    exact setLIntegral_congr_fun (hB.diff hA) fun y hy => sup_eq_left.2 (not_le.1 hy.2).le

/-- **The same for a sequence of densities**: a measure that lies above all of them lies above the
measure with their supremum as the density.

* `Ω`: the outcomes (implicit)
* `[MeasurableSpace Ω]`: the measurable sets of `Ω`
* `hf`, `h`: `∀ (n : ℕ), Measurable (f n)`; `∀ (n : ℕ), v.withDensity (f n) ≤ m`
* `v`: the volume (implicit)
* `f`: the densities (implicit), with `hf`: they are measurable
* `m`: the measure (implicit), with `h`: it lies above each of them

The result is the inequality between measures. -/
theorem withDensity_iSup_le {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) {m : Measure Ω}
    (h : ∀ n, v.withDensity (f n) ≤ m) : v.withDensity (fun y => ⨆ n, f n y) ≤ m := by
  have hg : ∀ N, Measurable (partialSups f N) ∧ v.withDensity (partialSups f N) ≤ m := by
    intro N
    induction N with
    | zero => rw [partialSups_zero]; exact ⟨hf 0, h 0⟩
    | succ N ih =>
        rw [partialSups_add_one]
        exact ⟨ih.1.sup (hf _), withDensity_sup_le ih.1 (hf _) ih.2 (h _)⟩
  refine Measure.le_iff.2 fun B hB => ?_
  have h1 : (fun y => ⨆ n, f n y) = fun y => ⨆ N, partialSups f N y := by
    funext y
    have := congrFun (iSup_partialSups_eq f) y
    rw [iSup_apply, iSup_apply] at this
    exact this.symm
  rw [withDensity_apply _ hB, h1, lintegral_iSup (fun N => (hg N).1)
    fun N N' hN y => (partialSups f).monotone hN y]
  refine iSup_le fun N => ?_
  rw [← withDensity_apply _ hB]
  exact (hg N).2 B

/-- **The least measure above many measures with densities has the greatest density.**

* `Ω`: the outcomes (implicit)
* `[MeasurableSpace Ω]`, `[MeasureTheory.SigmaFinite v]`, `[Nonempty ι]`: the measurable sets of
  `Ω`; the measure is σ-finite; `ι` is not empty
* `hf`: `∀ (a : ι), Measurable (f a)`
* `v`: the volume (implicit)
* `ι`: the index of the densities, any number of them (implicit)
* `f`: the densities (implicit), with `hf`: they are measurable

The result is the existence of a sequence of indices such that the supremum of its densities is the
density of the least measure above all of them. -/
theorem exists_iSup_withDensity [SigmaFinite v] [Nonempty ι] {f : ι → Ω → ℝ≥0∞}
    (hf : ∀ a, Measurable (f a)) :
    ∃ e : ℕ → ι, ⨆ a, v.withDensity (f a) = v.withDensity fun y => ⨆ n, f (e n) y := by
  obtain ⟨e, he⟩ := exists_seq_ae_le (v := v) hf
  exact ⟨e, le_antisymm (iSup_le fun a => withDensity_mono (he a))
    (withDensity_iSup_le (fun n => hf (e n)) fun n => le_iSup (fun a => v.withDensity (f a)) (e n))⟩

end GoalFree

end SafeAgents
