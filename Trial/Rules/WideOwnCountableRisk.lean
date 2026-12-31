import Trial.Rules.WideOwnPlay

/-!
# Countable risk and negligence readings on a continuum

For each fixed response of the people, `fixedHarmAfter` is the mean harm after a robot action and
`fixedHarmRise` subtracts the backward harm value at the present state.  `harmRisk` is the supremum
of these rises over a countable family of responses, exactly as `Constrained.Proposal.harmRisk` is
the supremum of `harmWorst` over fixed answers.  `harmNegligence` subtracts the least risk over the
finite robot menu.

The analytic results are deliberately explicit about their hypotheses.  Measurability of a
countable supremum follows from measurability of every response's rise.  Integrability additionally
uses a finite measure on the state space and one uniform bound for all responses, states and actions.
No measurability is asserted for an uncountable supremum.
-/

namespace SafeAgents.WideProposal.CountableRisk

open MeasureTheory Set Filter
open Responsibility (lmin lmin_le lmin_nonneg exists_lmin_eq)

/-! ## Countable suprema of real-valued readings -/

section Generic

variable {ι X A : Type}

/-- The pointwise supremum of a family of readings. -/
noncomputable def supReading (f : ι → X → A → ℝ) (x : X) (a : A) : ℝ :=
  ⨆ i, f i x a

/-- One member of a bounded family is at most its supremum. -/
theorem le_supReading {f : ι → X → A → ℝ} {x : X} {a : A}
    (hb : BddAbove (range fun i => f i x a)) (i : ι) :
    f i x a ≤ supReading f x a := by
  exact le_ciSup hb i

/-- A common upper bound for all members bounds their supremum. -/
theorem supReading_le [Nonempty ι] {f : ι → X → A → ℝ} {x : X} {a : A} {c : ℝ}
    (h : ∀ i, f i x a ≤ c) : supReading f x a ≤ c := by
  exact ciSup_le h

/-- A countable supremum of measurable real-valued readings is measurable. -/
theorem measurable_supReading [Countable ι] [MeasurableSpace X] {f : ι → X → A → ℝ} {a : A}
    (hf : ∀ i, Measurable fun x => f i x a) :
    Measurable fun x => supReading f x a := by
  exact Measurable.iSup hf

/-- A uniform norm bound for all members is also a norm bound for their supremum. -/
theorem norm_supReading_le [Nonempty ι] {f : ι → X → A → ℝ} {a : A} {C : ℝ}
    (hf : ∀ i x, ‖f i x a‖ ≤ C) (x : X) : ‖supReading f x a‖ ≤ C := by
  have hupper : BddAbove (range fun i => f i x a) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hi := hf i x
    rw [Real.norm_eq_abs] at hi
    exact (abs_le.mp hi).2
  rw [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · let i : ι := Classical.arbitrary ι
    have hi := hf i x
    rw [Real.norm_eq_abs] at hi
    exact (abs_le.mp hi).1.trans (le_ciSup hupper i)
  · apply ciSup_le
    intro i
    have hi := hf i x
    rw [Real.norm_eq_abs] at hi
    exact (abs_le.mp hi).2

/-- On a finite measure space, measurable readings with one uniform norm bound have an integrable
countable supremum. -/
theorem integrable_supReading [Countable ι] [MeasurableSpace X] [Nonempty ι] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ι → X → A → ℝ} {a : A} {C : ℝ}
    (hfmeas : ∀ i, Measurable fun x => f i x a)
    (hfbound : ∀ i x, ‖f i x a‖ ≤ C) :
    Integrable (fun x => supReading f x a) μ := by
  apply Integrable.of_bound (measurable_supReading hfmeas).aestronglyMeasurable C
  exact Eventually.of_forall fun x => norm_supReading_le hfbound x

/-! ## The minimum over a fixed finite menu -/

/-- A finite fold of minima of measurable functions is measurable. -/
theorem measurable_foldr_min [MeasurableSpace X] (f : A → X → ℝ)
    (hf : ∀ a, Measurable (f a)) (xs : List A) (g : X → ℝ) (hg : Measurable g) :
    Measurable fun x => xs.foldr (fun b m => min (f b x) m) (g x) := by
  induction xs generalizing g with
  | nil => exact hg
  | cons b xs ih =>
    simp only [List.foldr_cons]
    exact (hf b).min (ih g hg)

/-- The minimum of finitely many measurable functions is measurable (`0` on the empty list). -/
theorem measurable_lmin [MeasurableSpace X] (f : A → X → ℝ)
    (hf : ∀ a, Measurable (f a)) (menu : List A) :
    Measurable fun x => lmin (fun a => f a x) menu := by
  cases menu with
  | nil => exact measurable_const
  | cons a menu => exact measurable_foldr_min f hf menu (f a) (hf a)

/-- A finite fold of minima of integrable functions is integrable. -/
theorem integrable_foldr_min [MeasurableSpace X] {μ : Measure X} (f : A → X → ℝ)
    (hf : ∀ a, Integrable (f a) μ) (xs : List A) (g : X → ℝ) (hg : Integrable g μ) :
    Integrable (fun x => xs.foldr (fun b m => min (f b x) m) (g x)) μ := by
  induction xs generalizing g with
  | nil => exact hg
  | cons b xs ih =>
    simp only [List.foldr_cons]
    exact (hf b).inf (ih g hg)

/-- The minimum of finitely many integrable functions is integrable (`0` on the empty list). -/
theorem integrable_lmin [MeasurableSpace X] {μ : Measure X} (f : A → X → ℝ)
    (hf : ∀ a, Integrable (f a) μ) (menu : List A) :
    Integrable (fun x => lmin (fun a => f a x) menu) μ := by
  cases menu with
  | nil => exact integrable_zero _ _ _
  | cons a menu => exact integrable_foldr_min f hf menu (f a) (hf a)

/-- Risk less the least risk on a fixed finite menu. -/
noncomputable def negReading (f : ι → X → A → ℝ) (menu : List A) (x : X) (a : A) : ℝ :=
  supReading f x a - lmin (fun b => supReading f x b) menu

/-- Negligence is measurable when every response and every action gives a measurable reading. -/
theorem measurable_negReading [Countable ι] [MeasurableSpace X] {f : ι → X → A → ℝ} {menu : List A} {a : A}
    (hf : ∀ i b, Measurable fun x => f i x b) :
    Measurable fun x => negReading f menu x a := by
  apply Measurable.sub
  · exact measurable_supReading fun i => hf i a
  · exact measurable_lmin (fun b x => supReading f x b)
      (fun b => measurable_supReading fun i => hf i b) menu

/-- Negligence is integrable under the same uniform-bound hypotheses as risk. -/
theorem integrable_negReading [Countable ι] [MeasurableSpace X] [Nonempty ι] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ι → X → A → ℝ} {menu : List A} {a : A} {C : ℝ}
    (hfmeas : ∀ i b, Measurable fun x => f i x b)
    (hfbound : ∀ i x b, ‖f i x b‖ ≤ C) :
    Integrable (fun x => negReading f menu x a) μ := by
  apply Integrable.sub
  · exact integrable_supReading (fun i => hfmeas i a) (fun i x => hfbound i x a)
  · exact integrable_lmin (fun b x => supReading f x b)
      (fun b => integrable_supReading (fun i => hfmeas i b) (fun i x => hfbound i x b)) menu

/-- Negligence is at most risk when all menu risks are nonnegative. -/
theorem negReading_le_supReading {f : ι → X → A → ℝ} {menu : List A} {x : X} {a : A}
    (hmenu : menu ≠ []) (hnonneg : ∀ b ∈ menu, 0 ≤ supReading f x b) :
    negReading f menu x a ≤ supReading f x a := by
  exact sub_le_self _ (lmin_nonneg _ hmenu hnonneg)

/-- An action on the menu has nonnegative negligence. -/
theorem negReading_nonneg {f : ι → X → A → ℝ} {menu : List A} {x : X} {a : A}
    (ha : a ∈ menu) : 0 ≤ negReading f menu x a := by
  exact sub_nonneg.mpr (lmin_le _ ha)

/-- The integral of negligence is at most the integral of risk. -/
theorem integral_negReading_le [Countable ι] [MeasurableSpace X] [Nonempty ι] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ι → X → A → ℝ} {menu : List A} {a : A} {C : ℝ}
    (hfmeas : ∀ i b, Measurable fun x => f i x b)
    (hfbound : ∀ i x b, ‖f i x b‖ ≤ C) (hmenu : menu ≠ [])
    (hnonneg : ∀ x, ∀ b ∈ menu, 0 ≤ supReading f x b) :
    (∫ x, negReading f menu x a ∂μ) ≤ ∫ x, supReading f x a ∂μ := by
  apply integral_mono
  · exact integrable_negReading hfmeas hfbound
  · exact integrable_supReading (fun i => hfmeas i a) (fun i x => hfbound i x a)
  · exact fun x => negReading_le_supReading hmenu (hnonneg x)

/-- The exact integral formula for negligence. -/
theorem integral_negReading_eq [Countable ι] [MeasurableSpace X] [Nonempty ι] {μ : Measure X}
    [IsFiniteMeasure μ] {f : ι → X → A → ℝ} {menu : List A} {a : A} {C : ℝ}
    (hfmeas : ∀ i b, Measurable fun x => f i x b)
    (hfbound : ∀ i x b, ‖f i x b‖ ≤ C) :
    (∫ x, negReading f menu x a ∂μ) =
      (∫ x, supReading f x a ∂μ) - ∫ x, lmin (fun b => supReading f x b) menu ∂μ := by
  apply integral_sub
  · exact integrable_supReading (fun i => hfmeas i a) (fun i x => hfbound i x a)
  · exact integrable_lmin (fun b x => supReading f x b)
      (fun b => integrable_supReading (fun i => hfmeas i b) (fun i x => hfbound i x b)) menu

end Generic

/-! ## Fixed responses in the wide continuum model -/

variable {H A Ar J S Y Θ Γ B C₀ K : Type} [MeasurableSpace Y]

/-- The mean harm after an action when the people use one fixed response `k` and the backward harm
value is `w`. -/
noncomputable def fixedHarmAfter (D : WideProposal H A Ar J S Y Θ Γ B C₀ K)
    (k : S → Ar → K) (w : S → ℝ) (x : S) (b : Ar) : ℝ :=
  ∫ z, D.may (k x b) b x z * w (D.model.next x z) ∂D.model.vol x

/-- The rise of the fixed-response backward harm value after an action. -/
noncomputable def fixedHarmRise (D : WideProposal H A Ar J S Y Θ Γ B C₀ K)
    (k : S → Ar → K) (w : S → ℝ) (x : S) (b : Ar) : ℝ :=
  fixedHarmAfter D k w x b - w x

open Classical in
/-- The backward equation for the least harm when the robot knows one fixed human response. -/
def IsFixedHarm [Fintype Ar] (D : WideProposal H A Ar J S Y Θ Γ B C₀ K)
    (k : S → Ar → K) (w : S → ℝ) : Prop :=
  ∀ x, w x = if x ∈ D.model.terminal then (if x ∈ D.harmful then 1 else 0) else
    lmin (fun b => fixedHarmAfter D k w x b) Finset.univ.toList

/-- The raw after-action harm, maximized over a countable family of fixed responses. -/
noncomputable def harmRiskAfter {ι : Type} [Countable ι]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    (x : S) (b : Ar) : ℝ :=
  supReading (fun i x b => fixedHarmAfter D (k i) (w i) x b) x b

/-- **Risk on the continuum**: the supremum of the fixed-response rises `after - current`.  The
backward value belongs to the same response as the after-action mean; it is not a common baseline.
-/
noncomputable def harmRisk {ι : Type} [Countable ι]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    (x : S) (b : Ar) : ℝ :=
  supReading (fun i x b => fixedHarmRise D (k i) (w i) x b) x b

/-- **Negligence on the continuum**: risk less the least risk over all finitely many robot actions.
-/
noncomputable def harmNegligence {ι : Type} [Countable ι] [Fintype Ar]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    (x : S) (b : Ar) : ℝ :=
  negReading (fun i x b => fixedHarmRise D (k i) (w i) x b) Finset.univ.toList x b

/-- The defining subtraction formula for negligence. -/
theorem harmNegligence_eq {ι : Type} [Countable ι] [Fintype Ar]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    (x : S) (b : Ar) :
    harmNegligence D k w x b = harmRisk D k w x b -
      lmin (harmRisk D k w x) Finset.univ.toList := by
  rfl

/-- One fixed response's rise is at most risk, given boundedness at the present state and action. -/
theorem fixedHarmRise_le_harmRisk {ι : Type} [Countable ι]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    {x : S} {b : Ar} (hb : BddAbove (range fun i => fixedHarmRise D (k i) (w i) x b)) (i : ι) :
    fixedHarmRise D (k i) (w i) x b ≤ harmRisk D k w x b := by
  exact le_supReading hb i

/-- A common upper bound for all fixed-response rises bounds wide risk. -/
theorem harmRisk_le {ι : Type} [Countable ι] [Nonempty ι]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    {x : S} {b : Ar} {c : ℝ} (h : ∀ i, fixedHarmRise D (k i) (w i) x b ≤ c) :
    harmRisk D k w x b ≤ c := by
  exact supReading_le h

/-- A fixed response's rise is nonnegative at a nonterminal state when `w` satisfies its backward
equation. -/
theorem fixedHarmRise_nonneg [Fintype Ar]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : S → Ar → K) (w : S → ℝ)
    (hw : IsFixedHarm D k w) {x : S} (hx : x ∉ D.model.terminal) (b : Ar) :
    0 ≤ fixedHarmRise D k w x b := by
  rw [fixedHarmRise, hw x, ite_eq_right hx]
  exact sub_nonneg.mpr (lmin_le _ (Finset.mem_toList.mpr (Finset.mem_univ b)))

/-- Wide risk is nonnegative at a nonterminal state if every response has its backward value and
each action's family of rises is bounded above. -/
theorem harmRisk_nonneg {ι : Type} [Countable ι] [Nonempty ι] [Fintype Ar]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    (hw : ∀ i, IsFixedHarm D (k i) (w i)) {x : S} (hx : x ∉ D.model.terminal)
    (hb : ∀ b, BddAbove (range fun i => fixedHarmRise D (k i) (w i) x b)) (b : Ar) :
    0 ≤ harmRisk D k w x b := by
  let i : ι := Classical.arbitrary ι
  exact (fixedHarmRise_nonneg D (k i) (w i) (hw i) hx b).trans
    (fixedHarmRise_le_harmRisk D k w (hb b) i)

/-- Negligence is nonnegative for every action in the full finite robot menu. -/
theorem harmNegligence_nonneg {ι : Type} [Countable ι] [Fintype Ar]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    (x : S) (b : Ar) : 0 ≤ harmNegligence D k w x b := by
  exact negReading_nonneg (Finset.mem_toList.mpr (Finset.mem_univ b))

/-- **Negligence is at most risk** at a nonterminal state, under the backward-value and boundedness
 hypotheses that make every action's risk nonnegative. -/
theorem harmNegligence_le_harmRisk {ι : Type} [Countable ι] [Nonempty ι] [Fintype Ar]
    [Nonempty Ar] (D : WideProposal H A Ar J S Y Θ Γ B C₀ K)
    (k : ι → S → Ar → K) (w : ι → S → ℝ)
    (hw : ∀ i, IsFixedHarm D (k i) (w i)) {x : S} (hx : x ∉ D.model.terminal)
    (hb : ∀ b, BddAbove (range fun i => fixedHarmRise D (k i) (w i) x b)) (b : Ar) :
    harmNegligence D k w x b ≤ harmRisk D k w x b := by
  have hmenu : (Finset.univ : Finset Ar).toList ≠ [] :=
    List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_univ (Classical.arbitrary Ar)))
  exact negReading_le_supReading hmenu (fun c _ => harmRisk_nonneg D k w hw hx hb c)

/-- Some action has zero negligence on the full nonempty finite menu. -/
theorem exists_harmNegligence_eq_zero {ι : Type} [Countable ι] [Fintype Ar] [Nonempty Ar]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ) (x : S) :
    ∃ b : Ar, harmNegligence D k w x b = 0 := by
  have hmenu : (Finset.univ : Finset Ar).toList ≠ [] :=
    List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_univ (Classical.arbitrary Ar)))
  obtain ⟨b, -, hb⟩ := exists_lmin_eq (harmRisk D k w x) hmenu
  exact ⟨b, sub_eq_zero.mpr hb.symm⟩

/-! ## Measurability, integrability and expectations of the wide readings -/

/-- Wide risk is measurable if every fixed response's rise is measurable in the state. -/
theorem measurable_harmRisk {ι : Type} [Countable ι] [MeasurableSpace S]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    {b : Ar} (hf : ∀ i, Measurable fun x => fixedHarmRise D (k i) (w i) x b) :
    Measurable fun x => harmRisk D k w x b := by
  exact measurable_supReading hf

/-- Wide risk is integrable on a finite state measure under a uniform bound on all response rises. -/
theorem integrable_harmRisk {ι : Type} [Countable ι] [Nonempty ι] [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    {b : Ar} {C : ℝ} (hfmeas : ∀ i, Measurable fun x => fixedHarmRise D (k i) (w i) x b)
    (hfbound : ∀ i x, ‖fixedHarmRise D (k i) (w i) x b‖ ≤ C) :
    Integrable (fun x => harmRisk D k w x b) μ := by
  exact integrable_supReading hfmeas hfbound

/-- Wide negligence is measurable under the corresponding hypothesis for every robot action. -/
theorem measurable_harmNegligence {ι : Type} [Countable ι] [Fintype Ar] [MeasurableSpace S]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    {b : Ar} (hf : ∀ i c, Measurable fun x => fixedHarmRise D (k i) (w i) x c) :
    Measurable fun x => harmNegligence D k w x b := by
  exact measurable_negReading hf

/-- Wide negligence is integrable under a uniform bound for every response, state and action. -/
theorem integrable_harmNegligence {ι : Type} [Countable ι] [Nonempty ι] [Fintype Ar]
    [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    {b : Ar} {C : ℝ} (hfmeas : ∀ i c, Measurable fun x => fixedHarmRise D (k i) (w i) x c)
    (hfbound : ∀ i x c, ‖fixedHarmRise D (k i) (w i) x c‖ ≤ C) :
    Integrable (fun x => harmNegligence D k w x b) μ := by
  exact integrable_negReading hfmeas hfbound

/-- The expectation of wide negligence is at most the expectation of wide risk. -/
theorem integral_harmNegligence_le {ι : Type} [Countable ι] [Nonempty ι] [Fintype Ar]
    [Nonempty Ar] [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    (hw : ∀ i, IsFixedHarm D (k i) (w i))
    (hterminal : ∀ᵐ x ∂μ, x ∉ D.model.terminal)
    (hb : ∀ x, x ∉ D.model.terminal →
      ∀ b, BddAbove (range fun i => fixedHarmRise D (k i) (w i) x b))
    {b : Ar} {C : ℝ} (hfmeas : ∀ i c, Measurable fun x => fixedHarmRise D (k i) (w i) x c)
    (hfbound : ∀ i x c, ‖fixedHarmRise D (k i) (w i) x c‖ ≤ C) :
    (∫ x, harmNegligence D k w x b ∂μ) ≤ ∫ x, harmRisk D k w x b ∂μ := by
  apply integral_mono_ae
  · exact integrable_harmNegligence D k w hfmeas hfbound
  · exact integrable_harmRisk D k w (fun i => hfmeas i b) (fun i x => hfbound i x b)
  · filter_upwards [hterminal] with x hx
    have hmenu : (Finset.univ : Finset Ar).toList ≠ [] :=
      List.ne_nil_of_mem (Finset.mem_toList.mpr (Finset.mem_univ (Classical.arbitrary Ar)))
    exact negReading_le_supReading hmenu (fun c _ => harmRisk_nonneg D k w hw hx (hb x hx) c)

/-- The exact expectation formula for wide negligence. -/
theorem integral_harmNegligence_eq {ι : Type} [Countable ι] [Nonempty ι] [Fintype Ar]
    [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    (D : WideProposal H A Ar J S Y Θ Γ B C₀ K) (k : ι → S → Ar → K) (w : ι → S → ℝ)
    {b : Ar} {C : ℝ} (hfmeas : ∀ i c, Measurable fun x => fixedHarmRise D (k i) (w i) x c)
    (hfbound : ∀ i x c, ‖fixedHarmRise D (k i) (w i) x c‖ ≤ C) :
    (∫ x, harmNegligence D k w x b ∂μ) = (∫ x, harmRisk D k w x b ∂μ) -
      ∫ x, lmin (harmRisk D k w x) Finset.univ.toList ∂μ := by
  exact integral_negReading_eq hfmeas hfbound

end SafeAgents.WideProposal.CountableRisk
