import Trial.GoalFree.WideIff

/-!
# Power without goals: where five axioms are not enough (trial, for review)

`WideIff.lean` shows that five axioms suffice on wide prospects with a finite volume and bounded
densities. Here neither of the two conditions can be dropped.

* `topElsewhere ζ r`: the metric on bounded prospects, and infinite power on all others. It meets
  the five axioms on every class of wide prospects (`topElsewhere_five`). For one prospect after
  another, a lot, a choice and a coin are bounded exactly if their parts are; and the axioms on
  noise and on further plans only ask that a prospect that is not bounded has no less power.
* `manyOutcomes`: infinitely many outcomes of the volume 1, of which the outcome number `n` comes by
  itself with the chance `2 ^ -n`, for `n = 1, 2, …`. The densities are bounded, the volume is not
  finite, and the power is finite by every metric of the family.
* `steepOutcomes`: outcome number `n` has the volume `4 ^ -n` and comes with the chance
  `n * 4 ^ -n`. The volume is finite, the densities are not bounded, and the power is finite.
* `finiteVol_needed`, `dense_needed`, `wide_needs_more`: so the five axioms do not suffice on wide
  prospects with bounded densities, on those with a finite volume, and on all of them.

On all wide prospects a sixth axiom does (`wideAxioms_iff` in `WideForm.lean`): power is what finite
descriptions show.

**Status**: definitions for review; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set ProbabilityTheory

open scoped ENNReal NNReal

namespace GoalFree

variable {D : WideProspect → Prop}

open Classical in
/-- **The metric on bounded prospects, and infinite power elsewhere.**

* `ζ`: the exponent
* `r`: the rate
* `S`: the wide prospect

The result is an extended real number. -/
noncomputable def topElsewhere (ζ r : ℝ) (S : WideProspect) : EReal :=
  if S.Bounded then widePower ζ r S else ⊤

/-- Its value on a bounded prospect.

* `h`: `S.Bounded`
* `ζ`, `r`: the exponent and the rate (implicit)
* `S`: the wide prospect (implicit), with `h`: it is bounded

The result is the equation. -/
theorem topElsewhere_of {ζ r : ℝ} {S : WideProspect} (h : S.Bounded) :
    topElsewhere ζ r S = widePower ζ r S := ite_eq_left h

/-- Its value on any other prospect.

* `h`: `¬S.Bounded`
* `ζ`, `r`: the exponent and the rate (implicit)
* `S`: the wide prospect (implicit), with `h`: it is not bounded

The result is the equation. -/
theorem topElsewhere_not {ζ r : ℝ} {S : WideProspect} (h : ¬ S.Bounded) :
    topElsewhere ζ r S = ⊤ := ite_eq_right h

/-- Something can always be reached, so the metric is never `⊥`.

* `hS`, `hζ`, `hr`: `S.Ok`; `1 ≤ ζ`; `0 ≤ r`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate (implicit), with `hr`: it is not negative

The result is this fact. -/
theorem WideProspect.Ok.widePower_ne_bot {S : WideProspect} (hS : S.Ok) {ζ r : ℝ} (hζ : 1 ≤ ζ)
    (hr : 0 ≤ r) : widePower ζ r S ≠ ⊥ := by
  obtain ⟨T, hT⟩ := hS.exists_cells
  rw [hS.power_eq hζ hr]
  exact ((EReal.bot_lt_coe _).trans_le (le_iSup₂_of_le (f := fun (T : Finset (Set S.Out))
    (_ : S.Cells T) => ((prospectPower ζ r (S.seen T) : ℝ) : EReal)) T hT le_rfl)).ne'

/-- The same for the metric with infinite power elsewhere.

* `hS`, `hζ`, `hr`: `S.Ok`; `1 ≤ ζ`; `0 ≤ r`
* `S`: the wide prospect (implicit), with `hS`: its laws
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate (implicit), with `hr`: it is not negative

The result is this fact. -/
theorem topElsewhere_ne_bot {S : WideProspect} (hS : S.Ok) {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) :
    topElsewhere ζ r S ≠ ⊥ := by
  by_cases h : S.Bounded
  · rw [topElsewhere_of h]
    exact hS.widePower_ne_bot hζ hr
  · rw [topElsewhere_not h]
    exact top_ne_bot

/-- **It meets the five axioms on every class of wide prospects.**

* `hζ`, `hr`, `hD`: `1 ≤ ζ`; `0 ≤ r`; `∀ (S : GoalFree.WideProspect), D S → S.Ok`
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate (implicit), with `hr`: it is not negative
* `D`: the class of wide prospects (implicit), with `hD`: the laws hold in it

The result is the five axioms on this class. -/
theorem topElsewhere_five {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) (hD : ∀ S, D S → S.Ok) :
    FiveOn D (topElsewhere ζ r) := by
  have h0 : 0 < ζ := one_pos.trans_le hζ
  have hB : FiveOn WideProspect.Bounded (widePower ζ r) :=
    widePower_five hζ hr fun _ h => h.toOk
  refine ⟨fun S hS => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [topElsewhere_of hS.wide_bounded]
    exact hB.real S hS
  · intro S Ω _ κ _ hS hN
    by_cases h : S.Bounded
    · rw [topElsewhere_of h, topElsewhere_of (h.noise κ)]
      exact hB.unsteered S Ω κ h (h.noise κ)
    · rw [topElsewhere_not h]
      exact le_top
  · intro Ω _ v A B _ _ P Q hP hQ hle
    by_cases h : WideProspect.Bounded ⟨Ω, B, Q, v⟩
    · have hP' : WideProspect.Bounded ⟨Ω, A, P, v⟩ := by
        obtain ⟨C, hC⟩ := h.dense
        refine ⟨hD _ hP, h.finite, C, fun a E hE => ?_⟩
        obtain ⟨q, hq⟩ := hle a
        have h1 : ∀ n : ℕ, P a (E ×ˢ Iic (n : ℝ)) ≤ C * v E := fun n =>
          calc P a (E ×ˢ Iic (n : ℝ)) ≤ ∑' b, q b * Q b (E ×ˢ Iic (n : ℝ)) := hq E hE n
            _ ≤ ∑' b, q b * (C * v E) := tsum_le_tsum fun b => by
                gcongr
                exact (measure_mono (prod_mono_right (subset_univ _))).trans (hC b E hE)
            _ = C * v E := by rw [ENNReal.tsum_mul_right, q.tsum_coe, one_mul]
        have h2 : (E ×ˢ univ : Set (Ω × ℝ)) = ⋃ n : ℕ, E ×ˢ Iic (n : ℝ) := by
          rw [← prod_iUnion]
          congr 1
          ext t
          simpa using exists_nat_ge t
        have h3 : Monotone fun n : ℕ => (E ×ˢ Iic (n : ℝ) : Set (Ω × ℝ)) := fun m n hmn =>
          prod_mono_right (Iic_subset_Iic.2 (Nat.cast_le.2 hmn))
        change P a (E ×ˢ univ) ≤ C * v E
        rw [h2, h3.measure_iUnion]
        exact iSup_le h1
      rw [topElsewhere_of h, topElsewhere_of hP']
      exact hB.morePlans Ω v A B P Q hP' h hle
    · rw [topElsewhere_not h]
      exact le_top
  · intro S T hS hT
    by_cases h1 : S.Bounded
    · by_cases h2 : T.Bounded
      · rw [topElsewhere_of h1, topElsewhere_of h2, topElsewhere_of (h1.andThen h2)]
        exact hB.oneAfterOther S T h1 h2
      · rw [topElsewhere_not h2, EReal.add_top_of_ne_bot (topElsewhere_ne_bot (hD _ hS) hζ hr),
          topElsewhere_not fun h => h2 (WideProspect.Bounded.of_andThen (hD _ hS) (hD _ hT) h).2]
    · rw [topElsewhere_not h1, EReal.top_add_of_ne_bot (topElsewhere_ne_bot (hD _ hT) hζ hr),
        topElsewhere_not fun h => h1 (WideProspect.Bounded.of_andThen (hD _ hS) (hD _ hT) h).1]
  · refine ⟨fun x => (((bitsIso h0).symm x : ℝ≥0∞) : EReal), fun x y hxy =>
      EReal.coe_ennreal_strictMono ((bitsIso h0).symm.strictMono hxy), ?_⟩
    intro C _ γ U hγ h1 hU
    by_cases h : ∀ c, (U c).Bounded
    · simp only [topElsewhere_of (h _), topElsewhere_of (WideProspect.Bounded.lot hγ h1 h)]
      exact widePower_lot h0 hr hγ fun c => (h c).toOk
    · obtain ⟨c, hc⟩ := not_forall.1 h
      rw [topElsewhere_not fun h' =>
          hc (WideProspect.Bounded.of_lot hγ (fun c => hD _ (hU c)) h' c),
        ← coe_mean hγ]
      refine congrArg _ ((bitsIso h0).symm.map_top.trans
        (ENNReal.sum_eq_top.2 ⟨c, Finset.mem_univ c, ?_⟩).symm)
      rw [topElsewhere_not hc, (bitsIso h0).symm.map_top]
      exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (hγ c)).ne'
  · intro S T hS hT
    by_cases h : S.Bounded ∧ T.Bounded
    · rw [topElsewhere_of (h.1.coin h.2), topElsewhere_of (h.1.choice h.2)]
      exact hB.lotForChoice S T h.1 h.2
    · rw [topElsewhere_not fun h' => h (WideProspect.Bounded.of_coin (hD _ hS) (hD _ hT) h'),
        topElsewhere_not fun h' => h (WideProspect.Bounded.of_choice (hD _ hS) (hD _ hT) h')]
      exact (EReal.top_sub_coe 1).symm

/-- **When five axioms do not suffice**: as soon as the class has one prospect that is not bounded
and has a finite power by every metric of the family.

* `hD`, `h₀`, `hb`, `hfin`: `∀ (S : GoalFree.WideProspect), D S → S.Ok`; `D S₀`; `¬S₀.Bounded`; `∀
  (ζ r : ℝ), 1 ≤ ζ → 0 ≤ r → GoalFree.widePower ζ r S₀ ≠ ⊤`
* `D`: the class of wide prospects (implicit), with `hD`: the laws hold in it
* `S₀`: the prospect (implicit), with `h₀`: it belongs to the class, `hb`: it is not bounded, and
  `hfin`: its power is finite for every exponent `ζ ≥ 1` and every rate `r ≥ 0`

The result is something else that meets the five axioms on this class. -/
theorem five_not_enough (hD : ∀ S, D S → S.Ok) {S₀ : WideProspect} (h₀ : D S₀)
    (hb : ¬ S₀.Bounded) (hfin : ∀ ζ r : ℝ, 1 ≤ ζ → 0 ≤ r → widePower ζ r S₀ ≠ ⊤) :
    ∃ Y, FiveOn D Y ∧
      ¬ ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : WideProspect, D S → Y S = widePower ζ r S :=
  ⟨topElsewhere 1 0, topElsewhere_five le_rfl le_rfl hD, fun ⟨ζ, r, hζ, hr, h⟩ =>
    hfin ζ r hζ hr ((h S₀ h₀).symm.trans (topElsewhere_not hb))⟩

/-! ### Two examples -/

/-- The laws of a wide prospect, and a finite volume.

* `S`: the wide prospect

The result is this condition. -/
def WideProspect.FiniteVol (S : WideProspect) : Prop := S.Ok ∧ S.vol univ ≠ ∞

/-- The laws of a wide prospect, and one bound for the densities of all plans.

* `S`: the wide prospect

The result is this condition. -/
def WideProspect.Dense (S : WideProspect) : Prop :=
  S.Ok ∧ ∃ C : ℝ≥0, ∀ a B, MeasurableSet B → S.law a (B ×ˢ univ) ≤ C * S.vol B

/-- Bounded means both.

* `S`: the wide prospect

The result is the equivalence. -/
theorem bounded_iff_both (S : WideProspect) : S.Bounded ↔ S.FiniteVol ∧ S.Dense :=
  ⟨fun h => ⟨⟨h.toOk, h.finite⟩, h.toOk, h.dense⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩

/-- The halves `1/2, 1/4, 1/8, …` add up to 1.

The result is the equation. -/
theorem lintegral_halves : ∫⁻ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) ∂Measure.count = 1 := by
  rw [lintegral_count, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- A finite value gives a finite power.

* `hζ`, `h`: `0 < ζ`; `GoalFree.wideValue ζ r S ≠ ⊤`
* `ζ`: the exponent (implicit), with `hζ`: it is positive
* `r`: the rate (implicit)
* `S`: the wide prospect (implicit), with `h`: its value is finite

The result is this fact. -/
theorem widePower_ne_top {ζ r : ℝ} (hζ : 0 < ζ) {S : WideProspect} (h : wideValue ζ r S ≠ ∞) :
    widePower ζ r S ≠ ⊤ := by
  rw [widePower_eq_bitsIso hζ]
  exact fun h' => h ((bitsIso hζ).injective (h'.trans (bitsIso hζ).map_top.symm))

/-- **Infinitely many outcomes of the volume 1**, `0, 1, 2, …`, of which the outcome `n` comes by
itself and at once with the chance `2 ^ -(n + 1)`.

The result is a wide prospect with one plan. -/
noncomputable def manyOutcomes : WideProspect :=
  nowAlone (Measure.count : Measure ℕ) fun n => 2⁻¹ ^ (n + 1)

/-- The volumes of the second example: `4 ^ -(n + 1)` for the outcome `n`.

The result is a measure on the natural numbers. -/
noncomputable def quarters : Measure ℕ := Measure.count.withDensity fun n => 4⁻¹ ^ (n + 1)

/-- **Volumes that fall faster than the chances**: the outcomes are `0, 1, 2, …`; the outcome `n`
has the volume `4 ^ -(n + 1)` and comes by itself and at once with the chance `(n + 1) * 4 ^ -(n +
1)`.

The result is a wide prospect with one plan. -/
noncomputable def steepOutcomes : WideProspect :=
  nowAlone quarters fun n => n + 1

/-- The densities of the first example are bounded by 1.

The result is the laws of the example and this bound. -/
theorem manyOutcomes_dense : manyOutcomes.Dense := by
  have h1 : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ 1 := fun n =>
    pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two)
  refine ⟨nowAlone_ok lintegral_halves.le (by rw [lintegral_halves]; exact one_ne_zero), 1,
    fun _ B hB => ?_⟩
  refine (nowAlone_apply (v := (Measure.count : Measure ℕ)) (d := fun n => 2⁻¹ ^ (n + 1)) hB
    MeasurableSet.univ).trans_le ?_
  rw [indicator_of_mem (mem_univ _)]
  exact (lintegral_mono h1).trans (le_of_eq (setLIntegral_const _ _))

/-- Its volume is not finite.

The result is that it is not bounded. -/
theorem manyOutcomes_not : ¬ manyOutcomes.Bounded := fun h =>
  h.finite (Measure.count_apply_infinite infinite_univ)

/-- Its power is finite.

* `hζ`: `1 ≤ ζ`
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate

The result is this fact. -/
theorem manyOutcomes_power {ζ : ℝ} (hζ : 1 ≤ ζ) (r : ℝ) :
    widePower ζ r manyOutcomes ≠ ⊤ := by
  refine widePower_ne_top (one_pos.trans_le hζ) ?_
  have h1 : ∀ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) ≤ 1 := fun n =>
    pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two)
  rw [manyOutcomes, nowAlone_value Measurable.of_discrete]
  refine ((lintegral_mono fun n => ENNReal.rpow_le_self_of_le_one (h1 n) hζ).trans_lt ?_).ne
  rw [lintegral_halves]
  exact ENNReal.one_lt_top

/-- An integral for the volumes of the second example is a sum.

* `g`: the integrand

The result is the equation. -/
theorem lintegral_quarters (g : ℕ → ℝ≥0∞) :
    ∫⁻ n, g n ∂quarters = ∑' n : ℕ, 4⁻¹ ^ (n + 1) * g n := by
  rw [quarters, lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete
    Measurable.of_discrete, lintegral_count]
  rfl

/-- The chances of the second example are at most `1/2, 1/4, 1/8, …`.

* `n`: the outcome

The result is the inequality. -/
theorem quarter_le (n : ℕ) : (4⁻¹ : ℝ≥0∞) ^ (n + 1) * (n + 1) ≤ 2⁻¹ ^ (n + 1) := by
  have h1 : ((n : ℝ≥0∞) + 1) ≤ 2 ^ (n + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
  have h2 : (4⁻¹ : ℝ≥0∞) * 2 = 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl two_ne_zero)
      (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
  calc (4⁻¹ : ℝ≥0∞) ^ (n + 1) * (n + 1) ≤ 4⁻¹ ^ (n + 1) * 2 ^ (n + 1) := by gcongr
    _ = 2⁻¹ ^ (n + 1) := by rw [← mul_pow, h2]

/-- The volume of the second example is finite.

The result is this fact. -/
theorem quarters_univ : quarters univ ≠ ∞ := by
  have h1 : quarters univ = ∫⁻ _, 1 ∂quarters := by simp
  have h2 : ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1) = 1 := by
    rw [← lintegral_count, lintegral_halves]
  rw [h1, lintegral_quarters]
  refine ((tsum_le_tsum fun n => ?_).trans_lt (h2.trans_lt ENNReal.one_lt_top)).ne
  refine le_trans ?_ (quarter_le n)
  gcongr
  exact le_add_self

/-- The laws of the second example hold, and its volume is finite.

The result is both facts. -/
theorem steepOutcomes_finite : steepOutcomes.FiniteVol := by
  have : IsFiniteMeasure quarters := ⟨quarters_univ.lt_top⟩
  refine ⟨nowAlone_ok (v := quarters) ?_ ?_, quarters_univ⟩
  · rw [lintegral_quarters]
    refine (tsum_le_tsum quarter_le).trans ?_
    rw [← lintegral_count, lintegral_halves]
  · rw [lintegral_quarters]
    refine fun h => ?_
    have h1 := tsum_eq_zero_iff.1 h 0
    simp at h1

/-- Its densities `1, 2, 3, …` are not bounded.

The result is that it is not bounded. -/
theorem steepOutcomes_not : ¬ steepOutcomes.Bounded := by
  rintro ⟨-, -, C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have h1 : quarters {n} = 4⁻¹ ^ (n + 1) := by
    rw [quarters, withDensity_apply _ (measurableSet_singleton n), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, Measure.count_singleton, one_smul]
  have h2 : (4⁻¹ : ℝ≥0∞) ^ (n + 1) ≠ 0 ∧ (4⁻¹ : ℝ≥0∞) ^ (n + 1) ≠ ∞ :=
    ⟨pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top),
      ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 four_ne_zero)⟩
  have h3 : (nowAlone quarters fun n => (n : ℝ≥0∞) + 1).law () ({n} ×ˢ univ) =
      (n + 1) * 4⁻¹ ^ (n + 1) := by
    refine (nowAlone_apply (v := quarters) (d := fun n => (n : ℝ≥0∞) + 1)
      (measurableSet_singleton n) MeasurableSet.univ).trans ?_
    rw [indicator_of_mem (mem_univ _), Measure.restrict_singleton, lintegral_smul_measure,
      lintegral_dirac, h1, smul_eq_mul, mul_comm]
  have h4 : ((n : ℝ≥0∞) + 1) * 4⁻¹ ^ (n + 1) ≤ C * 4⁻¹ ^ (n + 1) := by
    refine (h3.symm.trans_le (hC () {n} (measurableSet_singleton n))).trans_eq ?_
    exact congrArg _ h1
  have h5 : ((n : ℝ≥0∞) + 1) ≤ C := (ENNReal.mul_le_mul_iff_left h2.1 h2.2).1 h4
  have h6 : ((n : ℝ≥0) + 1) ≤ C := by exact_mod_cast h5
  exact absurd ((le_self_add).trans h6) (not_le.2 hn)

/-- Its power is finite, since a power of `n` is small against `4 ^ n`.

* `hζ`: `1 ≤ ζ`
* `ζ`: the exponent (implicit), with `hζ`: it is at least 1
* `r`: the rate

The result is this fact. -/
theorem steepOutcomes_power {ζ : ℝ} (hζ : 1 ≤ ζ) (r : ℝ) :
    widePower ζ r steepOutcomes ≠ ⊤ := by
  have : IsFiniteMeasure quarters := ⟨quarters_univ.lt_top⟩
  refine widePower_ne_top (one_pos.trans_le hζ) ?_
  have h1 := nowAlone_value (v := quarters) (d := fun n => (n : ℝ≥0∞) + 1)
    Measurable.of_discrete ζ r
  refine ne_of_eq_of_ne h1 ?_
  rw [lintegral_quarters]
  set k := ⌈ζ⌉₊
  have h2 : Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ)) ^ k * (4⁻¹ : ℝ) ^ (n + 1) :=
    (summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one k (r := (4⁻¹ : ℝ))
      (by norm_num))
  refine ((tsum_le_tsum fun n => ?_).trans_lt h2.tsum_ofReal_ne_top.lt_top).ne
  have h3 : ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ k * (4⁻¹ : ℝ) ^ (n + 1)) =
      ((n : ℝ≥0∞) + 1) ^ k * 4⁻¹ ^ (n + 1) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    norm_cast
  rw [h3, mul_comm]
  gcongr
  rw [← ENNReal.rpow_natCast]
  exact ENNReal.rpow_le_rpow_of_exponent_le le_add_self (Nat.le_ceil ζ)

/-- **Bounded densities alone are not enough**: something else than the metric meets the five axioms
on all wide prospects with bounded densities.

The result is such a metric. -/
theorem finiteVol_needed : ∃ Y, FiveOn WideProspect.Dense Y ∧
    ¬ ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : WideProspect, S.Dense → Y S = widePower ζ r S :=
  five_not_enough (fun _ h => h.1) manyOutcomes_dense manyOutcomes_not
    fun _ r hζ _ => manyOutcomes_power hζ r

/-- **A finite volume alone is not enough**: something else than the metric meets the five axioms on
all wide prospects with a finite volume.

The result is such a metric. -/
theorem dense_needed : ∃ Y, FiveOn WideProspect.FiniteVol Y ∧
    ¬ ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : WideProspect, S.FiniteVol → Y S = widePower ζ r S :=
  five_not_enough (fun _ h => h.1) steepOutcomes_finite steepOutcomes_not
    fun _ r hζ _ => steepOutcomes_power hζ r

/-- **On all wide prospects the five axioms are not enough.**

The result is something else that meets them there. -/
theorem wide_needs_more : ∃ Y, FiveOn WideProspect.Ok Y ∧
    ¬ ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : WideProspect, S.Ok → Y S = widePower ζ r S :=
  five_not_enough (fun _ h => h) manyOutcomes_dense.1 manyOutcomes_not
    fun _ r hζ _ => manyOutcomes_power hζ r

end GoalFree

end SafeAgents
