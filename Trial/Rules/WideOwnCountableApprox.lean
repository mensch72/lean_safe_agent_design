import Trial.Rules.WideOwnCountableRisk
import Mathlib.Order.PartialSups
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Finite and sequential approximation of countable risk readings

The supremum in `CountableRisk.supReading` is over a countable response family.  This module
makes the finite-response approximation explicit: a nonempty finite set of indices gives a
finite maximum, and a per-response approximation hypothesis gives a one-sided error bound.
The same estimate is propagated through the minimum over a robot menu, hence through negligence.
For a sequence of responses, the partial maxima converge to the countable supremum; dominated
convergence then gives the corresponding convergence of integrals under explicit hypotheses.
-/

namespace SafeAgents.WideProposal.CountableRisk.Approx

open MeasureTheory Set Filter
open Responsibility (lmin lmin_le exists_lmin_eq lmin_nonneg)
open scoped Topology

variable {ι X A : Type}

/-- The maximum of a real reading on a nonempty finite set of response indices. -/
noncomputable def finiteReading (f : ι → ℝ) (s : Finset ι) (hs : s.Nonempty) : ℝ :=
  s.sup' hs f

/-- A finite maximum is below the countable supremum when the latter is bounded above. -/
theorem finiteReading_le_iSup {f : ι → ℝ} {s : Finset ι} (hs : s.Nonempty)
    (hb : BddAbove (range f)) : finiteReading f s hs ≤ ⨆ i, f i := by
  unfold finiteReading
  apply (Finset.sup'_le_iff hs f).2
  intro i hi
  exact le_ciSup hb i

/-- If every response is approximated from below by a member of a finite set, the countable
supremum exceeds the finite maximum by at most the approximation error. -/
theorem iSup_le_finiteReading_add [Nonempty ι] {f : ι → ℝ} {s : Finset ι} (hs : s.Nonempty)
    {ε : ℝ} (happrox : ∀ i, ∃ j ∈ s, f i ≤ f j + ε) :
    (⨆ i, f i) ≤ finiteReading f s hs + ε := by
  apply ciSup_le
  intro i
  obtain ⟨j, hj, hij⟩ := happrox i
  have hjs : f j ≤ finiteReading f s hs := by
    unfold finiteReading
    exact Finset.le_sup' f hj
  linarith

/-- The one-sided error between a countable supremum and a finite maximum. -/
theorem iSup_sub_finiteReading_le [Nonempty ι] {f : ι → ℝ} {s : Finset ι} (hs : s.Nonempty)
    {ε : ℝ} (happrox : ∀ i, ∃ j ∈ s, f i ≤ f j + ε) :
    (⨆ i, f i) - finiteReading f s hs ≤ ε := by
  have h := iSup_le_finiteReading_add hs happrox
  linarith

/-- The absolute error between a bounded countable supremum and an approximating finite maximum. -/
theorem abs_iSup_sub_finiteReading_le [Nonempty ι] {f : ι → ℝ} {s : Finset ι} (hs : s.Nonempty)
    (hb : BddAbove (range f)) {ε : ℝ} (happrox : ∀ i, ∃ j ∈ s, f i ≤ f j + ε) :
    |(⨆ i, f i) - finiteReading f s hs| ≤ ε := by
  rw [abs_of_nonneg (sub_nonneg.2 (finiteReading_le_iSup hs hb))]
  exact iSup_sub_finiteReading_le hs happrox

/-- Finite-maximum lower bound for `supReading`. -/
theorem finiteReading_le_supReading {f : ι → X → A → ℝ} {s : Finset ι} (hs : s.Nonempty)
    {x : X} {a : A} (hb : BddAbove (range fun i => f i x a)) :
    finiteReading (fun i => f i x a) s hs ≤ supReading f x a := by
  exact finiteReading_le_iSup hs hb

/-- Finite-maximum upper approximation for `supReading`. -/
theorem supReading_le_finiteReading_add [Nonempty ι] {f : ι → X → A → ℝ} {s : Finset ι}
    (hs : s.Nonempty) {x : X} {a : A} {ε : ℝ}
    (happrox : ∀ i, ∃ j ∈ s, f i x a ≤ f j x a + ε) :
    supReading f x a ≤ finiteReading (fun i => f i x a) s hs + ε := by
  exact iSup_le_finiteReading_add hs happrox

/-- Absolute finite-maximum error for `supReading`. -/
theorem abs_supReading_sub_finiteReading_le [Nonempty ι] {f : ι → X → A → ℝ} {s : Finset ι}
    (hs : s.Nonempty) {x : X} {a : A} (hb : BddAbove (range fun i => f i x a)) {ε : ℝ}
    (happrox : ∀ i, ∃ j ∈ s, f i x a ≤ f j x a + ε) :
    |supReading f x a - finiteReading (fun i => f i x a) s hs| ≤ ε := by
  exact abs_iSup_sub_finiteReading_le hs hb happrox

/-- Negligence computed with the same finite response set at every robot action. -/
noncomputable def finiteNegReading (f : ι → X → A → ℝ) (s : Finset ι) (hs : s.Nonempty)
    (menu : List A) (x : X) (a : A) : ℝ :=
  finiteReading (fun i => f i x a) s hs -
    lmin (fun b => finiteReading (fun i => f i x b) s hs) menu

/-- The finite menu minimum is below the full menu minimum. -/
theorem lmin_finiteReading_le_lmin_supReading {f : ι → X → A → ℝ} {s : Finset ι}
    (hs : s.Nonempty) {menu : List A} (hmenu : menu ≠ []) {x : X}
    (hb : ∀ b ∈ menu, BddAbove (range fun i => f i x b)) :
    lmin (fun b => finiteReading (fun i => f i x b) s hs) menu ≤
      lmin (fun b => supReading f x b) menu := by
  obtain ⟨a, ha, hmin⟩ := exists_lmin_eq (fun b => supReading f x b) hmenu
  calc
    lmin (fun b => finiteReading (fun i => f i x b) s hs) menu ≤
        finiteReading (fun i => f i x a) s hs := lmin_le _ ha
    _ ≤ supReading f x a := finiteReading_le_supReading hs (hb a ha)
    _ = lmin (fun b => supReading f x b) menu := hmin.symm

/-- The full menu minimum exceeds the finite menu minimum by at most the common error. -/
theorem lmin_supReading_le_lmin_finiteReading_add [Nonempty ι] {f : ι → X → A → ℝ}
    {s : Finset ι} (hs : s.Nonempty) {menu : List A} (hmenu : menu ≠ []) {x : X} {ε : ℝ}
    (happrox : ∀ b ∈ menu, ∀ i, ∃ j ∈ s, f i x b ≤ f j x b + ε) :
    lmin (fun b => supReading f x b) menu ≤
      lmin (fun b => finiteReading (fun i => f i x b) s hs) menu + ε := by
  obtain ⟨a, ha, hmin⟩ := exists_lmin_eq
    (fun b => finiteReading (fun i => f i x b) s hs) hmenu
  calc
    lmin (fun b => supReading f x b) menu ≤ supReading f x a := lmin_le _ ha
    _ ≤ finiteReading (fun i => f i x a) s hs + ε :=
      supReading_le_finiteReading_add hs (happrox a ha)
    _ = lmin (fun b => finiteReading (fun i => f i x b) s hs) menu + ε := by rw [hmin]

/-- Full negligence exceeds finite-response negligence by at most the common response error. -/
theorem negReading_le_finiteNegReading_add [Nonempty ι] {f : ι → X → A → ℝ} {s : Finset ι}
    (hs : s.Nonempty) {menu : List A} (hmenu : menu ≠ []) {x : X} {a : A} (ha : a ∈ menu)
    {ε : ℝ} (hb : ∀ b ∈ menu, BddAbove (range fun i => f i x b))
    (happrox : ∀ b ∈ menu, ∀ i, ∃ j ∈ s, f i x b ≤ f j x b + ε) :
    negReading f menu x a ≤ finiteNegReading f s hs menu x a + ε := by
  have hm := lmin_finiteReading_le_lmin_supReading hs hmenu hb
  have ha' := supReading_le_finiteReading_add hs (happrox a ha)
  unfold negReading finiteNegReading
  linarith

/-- Finite-response negligence exceeds full negligence by at most the common response error. -/
theorem finiteNegReading_le_negReading_add [Nonempty ι] {f : ι → X → A → ℝ} {s : Finset ι}
    (hs : s.Nonempty) {menu : List A} (hmenu : menu ≠ []) {x : X} {a : A} (ha : a ∈ menu)
    {ε : ℝ} (hb : ∀ b ∈ menu, BddAbove (range fun i => f i x b))
    (happrox : ∀ b ∈ menu, ∀ i, ∃ j ∈ s, f i x b ≤ f j x b + ε) :
    finiteNegReading f s hs menu x a ≤ negReading f menu x a + ε := by
  have hm := lmin_supReading_le_lmin_finiteReading_add hs hmenu happrox
  have ha' := finiteReading_le_supReading hs (hb a ha)
  unfold negReading finiteNegReading
  linarith

/-- The absolute negligence error is the same as the response-reading error, not twice it. -/
theorem abs_negReading_sub_finiteNegReading_le [Nonempty ι] {f : ι → X → A → ℝ} {s : Finset ι}
    (hs : s.Nonempty) {menu : List A} (hmenu : menu ≠ []) {x : X} {a : A} (ha : a ∈ menu)
    {ε : ℝ} (hb : ∀ b ∈ menu, BddAbove (range fun i => f i x b))
    (happrox : ∀ b ∈ menu, ∀ i, ∃ j ∈ s, f i x b ≤ f j x b + ε) :
    |negReading f menu x a - finiteNegReading f s hs menu x a| ≤ ε := by
  rw [abs_le]
  constructor
  · have h := finiteNegReading_le_negReading_add hs hmenu ha hb happrox
    linarith
  · have h := negReading_le_finiteNegReading_add hs hmenu ha hb happrox
    linarith

/-! ## Wide countable risk and negligence -/

section Wide

variable {H A Ar J S Y Θ Γ B C₀ K : Type} [MeasurableSpace Y]

/-- The maximum fixed-response after-action harm on a finite response set. -/
noncomputable def finiteHarmRiskAfter {ι : Type}
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    (s : Finset ι) (hs : s.Nonempty) (x : S) (b : Ar) : ℝ :=
  finiteReading (fun i => fixedHarmAfter D (k i) (w i) x b) s hs

/-- The maximum fixed-response rise on a finite response set. -/
noncomputable def finiteHarmRisk {ι : Type}
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    (s : Finset ι) (hs : s.Nonempty) (x : S) (b : Ar) : ℝ :=
  finiteReading (fun i => fixedHarmRise D (k i) (w i) x b) s hs

/-- Negligence computed from the maximum fixed-response rises on a finite response set. -/
noncomputable def finiteHarmNegligence {ι : Type} [Fintype Ar]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    (s : Finset ι) (hs : s.Nonempty) (x : S) (b : Ar) : ℝ :=
  finiteNegReading (fun i x b => fixedHarmRise D (k i) (w i) x b) s hs
    Finset.univ.toList x b

/-- A finite response maximum is below the wide after-action risk supremum. -/
theorem finiteHarmRiskAfter_le_harmRiskAfter {ι : Type} [Countable ι]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    {s : Finset ι} (hs : s.Nonempty) {x : S} {b : Ar}
    (hb : BddAbove (range fun i => fixedHarmAfter D (k i) (w i) x b)) :
    finiteHarmRiskAfter D k w s hs x b ≤ harmRiskAfter D k w x b := by
  exact finiteReading_le_supReading hs hb

/-- A finite response set approximates the wide after-action risk supremum from below. -/
theorem harmRiskAfter_le_finiteHarmRiskAfter_add {ι : Type} [Countable ι] [Nonempty ι]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    {s : Finset ι} (hs : s.Nonempty) {x : S} {b : Ar} {ε : ℝ}
    (happrox : ∀ i, ∃ j ∈ s, fixedHarmAfter D (k i) (w i) x b ≤
      fixedHarmAfter D (k j) (w j) x b + ε) :
    harmRiskAfter D k w x b ≤ finiteHarmRiskAfter D k w s hs x b + ε := by
  exact supReading_le_finiteReading_add hs happrox

/-- Absolute finite-response error for the wide after-action risk supremum. -/
theorem abs_harmRiskAfter_sub_finiteHarmRiskAfter_le {ι : Type} [Countable ι] [Nonempty ι]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    {s : Finset ι} (hs : s.Nonempty) {x : S} {b : Ar}
    (hb : BddAbove (range fun i => fixedHarmAfter D (k i) (w i) x b)) {ε : ℝ}
    (happrox : ∀ i, ∃ j ∈ s, fixedHarmAfter D (k i) (w i) x b ≤
      fixedHarmAfter D (k j) (w j) x b + ε) :
    |harmRiskAfter D k w x b - finiteHarmRiskAfter D k w s hs x b| ≤ ε := by
  exact abs_supReading_sub_finiteReading_le hs hb happrox

/-- A finite response maximum is below the wide risk supremum of rises. -/
theorem finiteHarmRisk_le_harmRisk {ι : Type} [Countable ι]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    {s : Finset ι} (hs : s.Nonempty) {x : S} {b : Ar}
    (hb : BddAbove (range fun i => fixedHarmRise D (k i) (w i) x b)) :
    finiteHarmRisk D k w s hs x b ≤ harmRisk D k w x b := by
  exact finiteReading_le_supReading hs hb

/-- A finite response set approximates the wide risk supremum of rises from below. -/
theorem harmRisk_le_finiteHarmRisk_add {ι : Type} [Countable ι] [Nonempty ι]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    {s : Finset ι} (hs : s.Nonempty) {x : S} {b : Ar} {ε : ℝ}
    (happrox : ∀ i, ∃ j ∈ s, fixedHarmRise D (k i) (w i) x b ≤
      fixedHarmRise D (k j) (w j) x b + ε) :
    harmRisk D k w x b ≤ finiteHarmRisk D k w s hs x b + ε := by
  exact supReading_le_finiteReading_add hs happrox

/-- Absolute finite-response error for the wide risk supremum of rises. -/
theorem abs_harmRisk_sub_finiteHarmRisk_le {ι : Type} [Countable ι] [Nonempty ι]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    {s : Finset ι} (hs : s.Nonempty) {x : S} {b : Ar}
    (hb : BddAbove (range fun i => fixedHarmRise D (k i) (w i) x b)) {ε : ℝ}
    (happrox : ∀ i, ∃ j ∈ s, fixedHarmRise D (k i) (w i) x b ≤
      fixedHarmRise D (k j) (w j) x b + ε) :
    |harmRisk D k w x b - finiteHarmRisk D k w s hs x b| ≤ ε := by
  exact abs_supReading_sub_finiteReading_le hs hb happrox

/-- **Finite-response error for wide negligence.**  If every response rise at every robot action
is approximated within `ε` by a response in `s`, and all the suprema are bounded above, then full
and finite-response negligence differ by at most `ε` in absolute value. -/
theorem abs_harmNegligence_sub_finiteHarmNegligence_le {ι : Type} [Countable ι] [Nonempty ι]
    [Fintype Ar] [Nonempty Ar] (D : WideProposal H A Ar J S Y Θ Γ B C₀ K)
    (k : ι → S → Ar → K) (w : ι → S → ℝ) {s : Finset ι} (hs : s.Nonempty)
    {x : S} {b : Ar} {ε : ℝ}
    (hb : ∀ c, BddAbove (range fun i => fixedHarmRise D (k i) (w i) x c))
    (happrox : ∀ c i, ∃ j ∈ s, fixedHarmRise D (k i) (w i) x c ≤
      fixedHarmRise D (k j) (w j) x c + ε) :
    |harmNegligence D k w x b - finiteHarmNegligence D k w s hs x b| ≤ ε := by
  classical
  have hmenu : (Finset.univ : Finset Ar).toList ≠ [] :=
    List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_univ (Classical.arbitrary Ar)))
  exact abs_negReading_sub_finiteNegReading_le hs hmenu
    (Finset.mem_toList.mpr (Finset.mem_univ b)) (fun c _ => hb c) (fun c _ => happrox c)

end Wide

/-! ## Sequential partial maxima -/

/-- The partial maxima of a bounded sequence converge to its supremum. -/
theorem tendsto_partialSups_iSup {f : ℕ → ℝ} (hb : BddAbove (range f)) :
    Tendsto (partialSups f) atTop (𝓝 (⨆ i, f i)) := by
  have h := tendsto_atTop_ciSup (partialSups_monotone f) (bddAbove_range_partialSups.mpr hb)
  rwa [ciSup_partialSups_eq hb] at h

/-- Partial maxima are exactly finite maxima on the initial finite grid. -/
theorem partialSups_eq_finiteReading_range (f : ℕ → ℝ) (n : ℕ) :
    partialSups f n = finiteReading f (Finset.range (n + 1)) Finset.nonempty_range_add_one := by
  rw [partialSups_eq_sup'_range]
  rfl

/-- The finite initial-grid maxima converge to the supremum of a bounded sequence. -/
theorem tendsto_finiteReading_range_iSup {f : ℕ → ℝ} (hb : BddAbove (range f)) :
    Tendsto (fun n => finiteReading f (Finset.range (n + 1)) Finset.nonempty_range_add_one)
      atTop (𝓝 (⨆ i, f i)) := by
  exact (tendsto_partialSups_iSup hb).congr fun n =>
    (partialSups_eq_finiteReading_range f n)

/-- Partial maxima of the readings converge pointwise to `supReading`. -/
theorem tendsto_partialSups_supReading {f : ℕ → X → A → ℝ} {x : X} {a : A}
    (hb : BddAbove (range fun i => f i x a)) :
    Tendsto (fun n => partialSups (fun i => f i x a) n) atTop (𝓝 (supReading f x a)) := by
  exact tendsto_partialSups_iSup hb

/-! ## Measurability and bounds of partial maxima -/

/-- A partial maximum of measurable real readings is measurable. -/
theorem measurable_partialSups [MeasurableSpace X] {f : ℕ → X → ℝ}
    (hf : ∀ i, Measurable (f i)) (n : ℕ) :
    Measurable (fun x => partialSups (fun i => f i x) n) := by
  simp only [partialSups_eq_ciSup_Iic]
  exact Measurable.iSup fun i => hf i

/-- A uniform norm bound on a sequence is inherited by all its partial maxima. -/
theorem norm_partialSups_le {f : ℕ → X → ℝ} {C : ℝ}
    (hf : ∀ i x, ‖f i x‖ ≤ C) (n : ℕ) (x : X) :
    ‖partialSups (fun i => f i x) n‖ ≤ C := by
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have h0 := hf 0 x
    rw [Real.norm_eq_abs] at h0
    exact (abs_le.mp h0).1.trans
      (le_partialSups_of_le (fun i => f i x) (Nat.zero_le n))
  · apply partialSups_le
    intro j hj
    have h := hf j x
    rw [Real.norm_eq_abs] at h
    exact (abs_le.mp h).2

/-- Partial maxima are integrable on a finite measure space under a uniform norm bound. -/
theorem integrable_partialSups [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : ℕ → X → ℝ} {C : ℝ} (hfmeas : ∀ i, Measurable (f i))
    (hfbound : ∀ i x, ‖f i x‖ ≤ C) (n : ℕ) :
    Integrable (fun x => partialSups (fun i => f i x) n) μ := by
  apply Integrable.of_bound (measurable_partialSups hfmeas n).aestronglyMeasurable C
  exact Eventually.of_forall fun x => norm_partialSups_le hfbound n x

/-- Dominated convergence for the integrals of sequential partial maxima.  Measurability and the
uniform bound are stated for the partial maxima themselves, so no uncountable-supremum assumption
is hidden in the theorem. -/
theorem tendsto_integral_partialSups {f : ℕ → X → ℝ} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {C : ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (fun x => partialSups (fun i => f i x) n) μ)
    (hbound : ∀ n x, ‖partialSups (fun i => f i x) n‖ ≤ C)
    (hb : ∀ x, BddAbove (range fun i => f i x)) :
    Tendsto (fun n => ∫ x, partialSups (fun i => f i x) n ∂μ) atTop
      (𝓝 (∫ x, (⨆ i, f i x) ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · exact hmeas
  · exact integrable_const C
  · intro n
    exact Eventually.of_forall (hbound n)
  · filter_upwards [] with x
    exact tendsto_partialSups_iSup (hb x)

/-- Dominated convergence for partial maxima, with measurability and the uniform bound
required only for the original sequence. -/
theorem tendsto_integral_partialSups_of_measurable {f : ℕ → X → ℝ} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {C : ℝ}
    (hfmeas : ∀ i, Measurable (f i)) (hfbound : ∀ i x, ‖f i x‖ ≤ C)
    (hb : ∀ x, BddAbove (range fun i => f i x)) :
    Tendsto (fun n => ∫ x, partialSups (fun i => f i x) n ∂μ) atTop
      (𝓝 (∫ x, (⨆ i, f i x) ∂μ)) := by
  apply tendsto_integral_partialSups
  · intro n
    exact (measurable_partialSups hfmeas n).aestronglyMeasurable
  · exact fun n x => norm_partialSups_le hfbound n x
  · exact hb

/-! ## Sequential wide risk -/

section SequentialWide

variable {H A Ar J S Y Θ Γ B C₀ K : Type} [MeasurableSpace Y]

/-- Partial maxima of fixed-response rises converge pointwise to wide risk. -/
theorem tendsto_partialSups_harmRisk (D : WideProposal H A Ar J S Y Θ Γ B C₀ K)
    (k : ℕ → S → Ar → K) (w : ℕ → S → ℝ) {x : S} {b : Ar}
    (hb : BddAbove (range fun i => fixedHarmRise D (k i) (w i) x b)) :
    Tendsto (fun n => partialSups (fun i => fixedHarmRise D (k i) (w i) x b) n) atTop
      (𝓝 (harmRisk D k w x b)) := by
  exact tendsto_partialSups_supReading hb

/-- The integrals of partial maxima of fixed-response rises converge to the integral of wide risk. -/
theorem tendsto_integral_partialSups_harmRisk [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] (D : WideProposal H A Ar J S Y Θ Γ B C₀ K)
    (k : ℕ → S → Ar → K) (w : ℕ → S → ℝ) {b : Ar} {C : ℝ}
    (hfmeas : ∀ i, Measurable fun x => fixedHarmRise D (k i) (w i) x b)
    (hfbound : ∀ i x, ‖fixedHarmRise D (k i) (w i) x b‖ ≤ C)
    (hb : ∀ x, BddAbove (range fun i => fixedHarmRise D (k i) (w i) x b)) :
    Tendsto (fun n => ∫ x, partialSups (fun i => fixedHarmRise D (k i) (w i) x b) n ∂μ) atTop
      (𝓝 (∫ x, harmRisk D k w x b ∂μ)) := by
  exact tendsto_integral_partialSups_of_measurable hfmeas hfbound hb

end SequentialWide

end SafeAgents.WideProposal.CountableRisk.Approx
