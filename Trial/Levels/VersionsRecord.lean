import SafeAgents.Core.Fin

/-!
# Weights that remember how a coarse state was entered

In the library a coarse state stands for fixed weights on its fine states, and the main theorem
assumes that every option leads back to these weights.  Here a coarse state records all options and
coarse states so far, and its weights are the chances of the fine states given this record
(`recordWeights`).

* Then every option leads back to the weights, without any further assumption
  (`option_leads_back`).
* So the coarse value of every rule that chooses options by the record is exactly the mean of the
  fine values (`coarseValue_eq_mean`).
* Example (`Survive`): who has lived through a danger is more likely to be robust.  The weights of
  the coarse state "alive" change from 1/2 to 2/3 for the robust, and the chance to live through two
  dangers is 5/8; with fixed weights a coarse model gives 9/16.

An option is given by what it brings in the mean until it ends (`gain`) and by the law of the fine
state in which it ends, times the discount (`exit`).  For options that run until a cell is left
these are `elimConst` and `elimKernel` of the core.  At the end of the play no exit is left, and the
gain is the value of the end.
-/

namespace SafeAgents

namespace RecordModel

variable {K V X Y O : Type}

section Defs

variable [Field K] [AddCommGroup V] [Module K V] [DecidableEq Y] (p : X → Y) (exit : O → Kern K X X)

/-- One step of the weights: the option runs, and the coarse state in which it ends is seen.

* `K`, `X`, `Y`, `O`: the scalars, the fine states, the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq Y]`: equality of the coarse states can be decided
* `p`: the coarse state of each fine state
* `exit`: the discounted law of the fine state in which each option ends
* `μ`: the weights before
* `s`: the option and the coarse state in which it ended

The result is the part of the law of the ends that fits, not divided by its mass. -/
noncomputable def recordStep (μ : Meas K X) (s : O × Y) : Meas K X :=
  (Meas.bind μ (exit s.1)).filter fun y => p y = s.2

/-- The weights of the fine states given the record, before they are divided by their sum.

* `K`, `X`, `Y`, `O`: the scalars, the fine states, the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq Y]`: equality of the coarse states can be decided
* `p`: the coarse state of each fine state
* `exit`: the discounted law of the fine state in which each option ends
* `μ₀`: the weights at the start
* `r`: the record of options and coarse states

The result is a measure. -/
noncomputable def recordMass (μ₀ : Meas K X) (r : List (O × Y)) : Meas K X :=
  r.foldl (recordStep p exit) μ₀

/-- **The weights that remember**: the chances of the fine states given the record.

* `K`, `X`, `Y`, `O`: the scalars, the fine states, the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq Y]`: equality of the coarse states can be decided
* `p`: the coarse state of each fine state
* `exit`: the discounted law of the fine state in which each option ends
* `μ₀`: the weights at the start
* `r`: the record of options and coarse states

The result is a measure, with sum 1 where the record is possible. -/
noncomputable def recordWeights (μ₀ : Meas K X) (r : List (O × Y)) : Meas K X :=
  (Meas.mass (recordMass p exit μ₀ r))⁻¹ • recordMass p exit μ₀ r

variable (gain : O → X → V) (ρ : List (O × Y) → FinDist K O)

/-- The fine value of a rule that chooses options by the record.

* `K`, `V`, `X`, `Y`, `O`: the scalars, the values, the fine states, the coarse states and the
  options
* `[Field K]`: the arithmetic of the scalars
* `[AddCommGroup V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `p`: the coarse state of each fine state
* `exit`: the discounted law of the fine state in which each option ends
* `gain`: what each option brings until it ends
* `ρ`: the rule: the law of the next option for each record

The further arguments are the number of options still to be chosen, the record and the fine state;
the result is the value. -/
noncomputable def fineValue : ℕ → List (O × Y) → X → V
  | 0, _, _ => 0
  | n + 1, r, x => (ρ r).expect fun o => gain o x
      + Meas.expect (exit o x) fun y => fineValue n (r ++ [(o, p y)]) y

/-- The coarse value of the same rule: what an option brings and where it leads is averaged with the
weights of the record.

* `K`, `V`, `X`, `Y`, `O`: the scalars, the values, the fine states, the coarse states and the
  options
* `[Field K]`: the arithmetic of the scalars
* `[AddCommGroup V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `[DecidableEq Y]`: equality of the coarse states can be decided
* `p`: the coarse state of each fine state
* `exit`: the discounted law of the fine state in which each option ends
* `gain`: what each option brings until it ends
* `ρ`: the rule: the law of the next option for each record
* `μ₀`: the weights at the start

The further arguments are the number of options still to be chosen and the record, which is the
coarse state; the result is the value. -/
noncomputable def coarseValue (μ₀ : Meas K X) : ℕ → List (O × Y) → V
  | 0, _ => 0
  | n + 1, r => (ρ r).expect fun o => Meas.expect (recordWeights p exit μ₀ r) (gain o)
      + Meas.expect (Meas.map p (Meas.bind (recordWeights p exit μ₀ r) (exit o)))
          fun y => coarseValue μ₀ n (r ++ [(o, y)])

end Defs

section Exact

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq Y]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The mass of the part of a measure in one coarse state.

* `K`, `X`, `Y`: the scalars, the fine states and the coarse states
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq Y]`: equality of the coarse states can be decided
* `p`: the coarse state of each fine state
* `ν`: the measure
* `y`: the coarse state

The result is the weight of the coarse state under the image. -/
theorem mass_filter_eq (p : X → Y) (ν : Meas K X) (y : Y) :
    Meas.mass (ν.filter fun x => p x = y) = Meas.map p ν y := by
  classical
  rw [Meas.mass, Finsupp.sum_filter_index, Finsupp.support_filter, Meas.map, Finsupp.mapDomain,
    Finsupp.sum_apply, Finsupp.sum, Finset.sum_filter]
  exact Finset.sum_congr rfl fun x _ => by simp [Finsupp.single_apply]

/-- A measure without negative weights and with mass 0 is 0.

* `K`, `X`: the scalars and the fine states
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `ν`: the measure
* `h`: the hypothesis that it has no negative weights
* `h0`: the hypothesis that its mass is 0

The result is `ν = 0`. -/
theorem eq_zero_of_mass {ν : Meas K X} (h : Meas.NonNeg ν) (h0 : Meas.mass ν = 0) : ν = 0 := by
  ext x
  by_contra hx
  have h1 : ν x ≤ Meas.mass ν := by
    rw [Meas.mass, Finsupp.sum]
    exact Finset.single_le_sum (f := fun x => ν x) (fun y _ => h y) (Finsupp.mem_support_iff.2 hx)
  exact hx (le_antisymm (h1.trans h0.le) (h x))

omit [IsStrictOrderedRing K] in
/-- A part of a measure without negative weights has none.

* `K`, `X`: the scalars and the fine states
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[DecidablePred P]`: whether a state is in the part can be decided
* `ν`: the measure
* `h`: the hypothesis that it has no negative weights
* `P`: the part

The result is that the restricted measure has none. -/
theorem nonNeg_filter {ν : Meas K X} (h : Meas.NonNeg ν) (P : X → Prop) [DecidablePred P] :
    Meas.NonNeg (ν.filter P) := fun x => by
  by_cases hx : P x
  · rw [Finsupp.filter_apply_pos P ν hx]; exact h x
  · rw [Finsupp.filter_apply_neg P ν hx]; rfl

variable (p : X → Y) (exit : O → Kern K X X) (hexit : ∀ o x, Meas.NonNeg (exit o x)) {μ₀ : Meas K X}
  (hμ : Meas.NonNeg μ₀)
include hexit hμ

/-- The weights of a record are not negative.

* `K`, `X`, `Y`, `O`: the scalars, the fine states, the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[DecidableEq Y]`: equality of the coarse states can be decided
* `p`: the coarse state of each fine state
* `exit`: the discounted law of the fine state in which each option ends
* `hexit`: the hypothesis that it has no negative weights
* `μ₀`: the weights at the start
* `hμ`: the hypothesis that they are not negative
* `r`: the record

The result is this fact. -/
theorem recordMass_nonNeg (r : List (O × Y)) : Meas.NonNeg (recordMass p exit μ₀ r) := by
  induction r using List.reverseRecOn with
  | nil => exact hμ
  | append_singleton r s ih =>
    rw [recordMass, List.foldl_append]
    exact nonNeg_filter (ih.bind fun x _ => hexit _ x) _

/-- **Every option leads back to the weights of the record.**  Of the ends of an option that starts
from the weights of a record, the part in one coarse state is a multiple of the weights of the
longer record.

* `K`, `X`, `Y`, `O`: the scalars, the fine states, the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[DecidableEq Y]`: equality of the coarse states can be decided
* `p`: the coarse state of each fine state
* `exit`: the discounted law of the fine state in which each option ends
* `hexit`: the hypothesis that it has no negative weights
* `μ₀`: the weights at the start
* `hμ`: the hypothesis that they are not negative
* `r`: the record
* `o`: the option
* `y`: the coarse state in which it ends

The result is the equation; the factor is the discounted chance of this coarse state. -/
theorem option_leads_back (r : List (O × Y)) (o : O) (y : Y) :
    (Meas.bind (recordWeights p exit μ₀ r) (exit o)).filter (fun x => p x = y)
      = Meas.map p (Meas.bind (recordWeights p exit μ₀ r) (exit o)) y
        • recordWeights p exit μ₀ (r ++ [(o, y)]) := by
  have h1 : recordMass p exit μ₀ (r ++ [(o, y)])
      = (Meas.bind (recordMass p exit μ₀ r) (exit o)).filter fun x => p x = y := by
    rw [recordMass, List.foldl_append]; rfl
  have h2 : Meas.bind (recordWeights p exit μ₀ r) (exit o)
      = (Meas.mass (recordMass p exit μ₀ r))⁻¹ • Meas.bind (recordMass p exit μ₀ r) (exit o) := by
    rw [recordWeights, Meas.bind_eq_expect, Meas.expect_smul, ← Meas.bind_eq_expect]
  have h3 : (Meas.bind (recordWeights p exit μ₀ r) (exit o)).filter (fun x => p x = y)
      = (Meas.mass (recordMass p exit μ₀ r))⁻¹ • recordMass p exit μ₀ (r ++ [(o, y)]) := by
    rw [h1, h2, Finsupp.filter_smul]
  rw [← mass_filter_eq, h3, recordWeights]
  by_cases h0 : Meas.mass (recordMass p exit μ₀ (r ++ [(o, y)])) = 0
  · rw [eq_zero_of_mass (recordMass_nonNeg p exit hexit hμ _) h0]; simp
  · rw [smul_smul, show Meas.mass ((Meas.mass (recordMass p exit μ₀ r))⁻¹
        • recordMass p exit μ₀ (r ++ [(o, y)]))
      = (Meas.mass (recordMass p exit μ₀ r))⁻¹ * Meas.mass (recordMass p exit μ₀ (r ++ [(o, y)]))
      from by rw [Meas.mass_eq_expect, Meas.expect_smul, ← Meas.mass_eq_expect, smul_eq_mul],
      mul_assoc, mul_inv_cancel₀ h0, mul_one]

omit [LinearOrder K] [IsStrictOrderedRing K] hexit hμ in
/-- A mean, taken coarse state by coarse state.

* `K`, `X`, `Y`: the scalars, the fine states and the coarse states
* `[Field K]`: the arithmetic of the scalars
* `[DecidableEq Y]`: equality of the coarse states can be decided
* `V`: the values
* `[AddCommGroup V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `p`: the coarse state of each fine state
* `ν`: a measure on fine states
* `w`: weights for each coarse state
* `h`: the hypothesis that the part of the measure in each coarse state is a multiple of them
* `f`: what is counted

The result is that the mean is the mean over the coarse states of the means under the weights. -/
theorem expect_by_state {V : Type} [AddCommGroup V] [Module K V] (ν : Meas K X) (w : Y → Meas K X)
    (h : ∀ y, ν.filter (fun x => p x = y) = Meas.map p ν y • w y) (f : Y → X → V) :
    Meas.expect ν (fun x => f (p x) x)
      = Meas.expect (Meas.map p ν) fun y => Meas.expect (w y) (f y) := by
  classical
  have h1 : ∀ g : X → V, Meas.expect ν g = ∑ y ∈ ν.support.image p,
      Meas.expect (ν.filter fun x => p x = y) g := fun g => by
    rw [Meas.expect, Finsupp.sum, ← Finset.sum_fiberwise_of_maps_to
      (g := p) (t := ν.support.image p) fun x hx => Finset.mem_image_of_mem p hx]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Meas.expect, Finsupp.sum_filter_index, Finsupp.support_filter]
  have h2 : ∀ (g : Y → X → V) y, Meas.expect (ν.filter fun x => p x = y) (fun x => g (p x) x)
      = Meas.expect (ν.filter fun x => p x = y) (g y) := fun g y => by
    refine Meas.expect_congr fun x hx => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hx
    rw [hx.2]
  rw [Meas.expect_map, h1, h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h3 : ∀ c : V, Meas.expect (ν.filter fun x => p x = y) (fun _ => c) = Meas.map p ν y • c :=
    fun c => by rw [← mass_filter_eq, Meas.expect, Meas.mass, Finsupp.sum, Finsupp.sum,
      Finset.sum_smul]
  rw [h2 f, h2 fun y _ => Meas.expect (w y) (f y), h3, h y, Meas.expect_smul]

/-- **With weights that remember the coarse value is the mean of the fine ones**, for every rule
that chooses options by the record, for every number of options and at every record.

* `K`, `X`, `Y`, `O`: the scalars, the fine states, the coarse states and the options
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[DecidableEq Y]`: equality of the coarse states can be decided
* `V`: the values
* `[AddCommGroup V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `p`: the coarse state of each fine state
* `exit`: the discounted law of the fine state in which each option ends
* `hexit`: the hypothesis that it has no negative weights
* `μ₀`: the weights at the start
* `hμ`: the hypothesis that they are not negative
* `gain`: what each option brings until it ends
* `ρ`: the rule: the law of the next option for each record
* `n`: the number of options still to be chosen
* `r`: the record

The result is the equality. -/
theorem coarseValue_eq_mean {V : Type} [AddCommGroup V] [Module K V] (gain : O → X → V)
    (ρ : List (O × Y) → FinDist K O) (n : ℕ) : ∀ r, coarseValue p exit gain ρ μ₀ n r
      = Meas.expect (recordWeights p exit μ₀ r) (fineValue p exit gain ρ n r) := by
  induction n with
  | zero => intro r; simp [coarseValue, fineValue, Meas.expect]
  | succ n ih =>
    intro r
    have h1 : Meas.expect (recordWeights p exit μ₀ r) (fineValue p exit gain ρ (n + 1) r)
        = (ρ r).expect fun o => Meas.expect (recordWeights p exit μ₀ r) fun x => gain o x
          + Meas.expect (exit o x) fun y => fineValue p exit gain ρ n (r ++ [(o, p y)]) y := by
      simp only [fineValue, ← FinDist.expect_toFinsupp, Meas.expect, Finsupp.smul_sum]
      rw [Finsupp.sum_comm]
      refine Finsupp.sum_congr fun o _ => Finsupp.sum_congr fun x _ => ?_
      rw [smul_comm]
    rw [h1, coarseValue]
    refine congrArg _ (funext fun o => ?_)
    rw [Meas.expect_add_fun, ← Meas.expect_bind]
    congr 1
    rw [expect_by_state p _ (fun y => recordWeights p exit μ₀ (r ++ [(o, y)]))
      (option_leads_back p exit hexit hμ r o) fun y => fineValue p exit gain ρ n (r ++ [(o, y)])]
    exact congrArg _ (funext fun y => ih _)

end Exact

/-! ## Who has lived through a danger is more likely to be robust -/

namespace Survive

/-- The fine states: alive and robust, alive and frail, dead. -/
inductive St | robust | frail | dead
  deriving DecidableEq

/-- The coarse state: alive or not. -/
def alive : St → Bool
  | .dead => false
  | _ => true

/-- One option, to face the danger: the robust always live, the frail with chance 1/2. -/
noncomputable def danger : Unit → Kern ℚ St St := fun _ => fun
  | .robust => Meas.pure .robust
  | .frail => (1 / 2 : ℚ) • Meas.pure .frail + (1 / 2 : ℚ) • Meas.pure .dead
  | .dead => Meas.pure .dead

/-- At the start both kinds are alike likely. -/
noncomputable def start : Meas ℚ St :=
  (1 / 2 : ℚ) • Meas.pure .robust + (1 / 2 : ℚ) • Meas.pure .frail

/-- The weights after having lived through some dangers, not divided by their sum.

* `n`: the number of dangers

The result is 1/2 for the robust and 1/2 times (1/2)^n for the frail. -/
theorem mass_eq (n : ℕ) : recordMass alive danger start (List.replicate n ((), true))
    = (1 / 2 : ℚ) • Meas.pure St.robust + (1 / 2 * (1 / 2) ^ n : ℚ) • Meas.pure St.frail := by
  induction n with
  | zero => simp [recordMass, start]
  | succ n ih =>
    rw [List.replicate_succ', recordMass, List.foldl_append]
    change recordStep alive danger (recordMass alive danger start _) ((), true) = _
    rw [ih, recordStep]
    ext x
    rw [Finsupp.filter_apply, Meas.bind_apply, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
      Meas.expect_pure, Meas.expect_pure]
    cases x <;> simp [alive, danger, Meas.pure]
    ring

/-- **The weights of "alive" change with the record**: 1/2 for the robust at the start, 2/3 after
one danger, 4/5 after two. -/
theorem weights_change :
    recordWeights alive danger start [] .robust = 1 / 2 ∧
      recordWeights alive danger start [((), true)] .robust = 2 / 3 ∧
      recordWeights alive danger start [((), true), ((), true)] .robust = 4 / 5 := by
  have h : ∀ n, recordWeights alive danger start (List.replicate n ((), true)) .robust
      = (1 / 2 + 1 / 2 * (1 / 2) ^ n)⁻¹ * (1 / 2 : ℚ) := fun n => by
    rw [recordWeights, mass_eq, Meas.mass_eq_expect, Meas.expect_add, Meas.expect_smul,
      Meas.expect_smul, Meas.expect_pure, Meas.expect_pure]
    simp [Meas.pure]
  exact ⟨by have := h 0; norm_num at this ⊢; exact this,
    by have := h 1; norm_num at this ⊢; exact this,
    by have := h 2; norm_num at this ⊢; exact this⟩

/-- What is left after `n` dangers: the chance to be alive.

* `n`: the number of dangers

The result is the mass of the weights: 1, 3/4, 5/8, and so on; a coarse model with the fixed weights
of the start would give (3/4)^n, so 9/16 for two dangers in place of 5/8. -/
theorem chance_alive (n : ℕ) :
    Meas.mass (recordMass alive danger start (List.replicate n ((), true)))
      = 1 / 2 + 1 / 2 * (1 / 2) ^ n := by
  rw [mass_eq, Meas.mass_eq_expect, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
    Meas.expect_pure, Meas.expect_pure]
  simp

end Survive

end RecordModel

end SafeAgents
