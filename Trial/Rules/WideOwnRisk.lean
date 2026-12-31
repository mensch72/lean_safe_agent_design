import Trial.Rules.WideOwnPlay

/-!
# Risk and negligence in a finite one-step harm model

A fixed human response has its own backward value: the robot knows that response and minimizes
over its actions.  The risk of an action is the greatest rise of that value over the responses.
Negligence subtracts the least risk over the actions.  The lists in `Table` make the finite
maxima computable; `Table.ofFinite` identifies them with the `Harm.after` and `Harm.now` readings
on `WideProposal`.
-/

namespace SafeAgents.WideProposal

open Responsibility (lmin lmax lmin_le le_lmin exists_lmin_eq le_lmax lmax_le exists_lmax_eq
  lmin_nonneg)

/-- A finite one-step model.  `answered k b` is the harm after action `b` when the humans use the
fixed response `k`, and `known k` is the least harm reachable by a robot that knows `k`.
`predicted` is the harm after an action under the robot's prediction, used by the `.least` reading. -/
structure RiskTable (Ar K : Type) where
  actions : List Ar
  responses : List K
  predicted : Ar → ℝ
  answered : K → Ar → ℝ
  known : K → ℝ

namespace RiskTable

variable {Ar K : Type} (T : RiskTable Ar K)

/-- The backward-value equation for every fixed response. -/
def Known : Prop := ∀ k, T.known k = lmin (T.answered k) T.actions

/-- The rise of the known-response value after one action. -/
def harmRiskAfter (k : K) (b : Ar) : ℝ := T.answered k b - T.known k

/-- The greatest rise over the fixed responses. -/
noncomputable def harmRisk (b : Ar) : ℝ := lmax (fun k => T.harmRiskAfter k b) T.responses

/-- The least risk over the robot's actions. -/
noncomputable def leastRisk : ℝ := lmin T.harmRisk T.actions

/-- Negligence is raw risk less the least raw risk at the same choice. -/
noncomputable def harmNegligence (b : Ar) : ℝ := T.harmRisk b - T.leastRisk

/-- The after-action value in the wide `.worst` reading. -/
noncomputable def harmWorstAfter (b : Ar) : ℝ := lmax (fun k => T.answered k b) T.responses

/-- The backward value in the wide `.worst` reading. -/
noncomputable def harmWorstNow : ℝ := lmin T.harmWorstAfter T.actions

/-- The contribution in the wide `.worst` reading. -/
noncomputable def harmWorst (b : Ar) : ℝ := T.harmWorstAfter b - T.harmWorstNow

/-- The after-action value in the wide `.least` reading. -/
def harmLeastAfter (b : Ar) : ℝ := T.predicted b

/-- The backward value in the wide `.least` reading. -/
noncomputable def harmLeastNow : ℝ := lmin T.harmLeastAfter T.actions

/-- The contribution in the wide `.least` reading. -/
noncomputable def harmLeast (b : Ar) : ℝ := T.harmLeastAfter b - T.harmLeastNow

/-- The expectation of a function under the finite action weights. -/
def mean (φ f : Ar → ℝ) : ℝ := (T.actions.map fun b => φ b * f b).sum

/-- The finite table obtained from the enumerations used by `WideProposal`. -/
noncomputable def ofFinite [Fintype Ar] [Fintype K] (predicted : Ar → ℝ) (answered : K → Ar → ℝ)
    (known : K → ℝ) : RiskTable Ar K where
  actions := Finset.univ.toList
  responses := Finset.univ.toList
  predicted := predicted
  answered := answered
  known := known

/-- On a finite type, the table's worst after-value is exactly `Harm.after .worst`. -/
theorem ofFinite_harmWorstAfter [Fintype Ar] [Fintype K] (predicted : Ar → ℝ)
    (answered : K → Ar → ℝ) (known : K → ℝ) (b : Ar) :
    (ofFinite predicted answered known).harmWorstAfter b =
      Harm.after .worst predicted answered b := rfl

/-- On a finite type, the table's worst backward value is exactly `Harm.now .worst`. -/
theorem ofFinite_harmWorstNow [Fintype Ar] [Fintype K] (predicted : Ar → ℝ)
    (answered : K → Ar → ℝ) (known : K → ℝ) :
    (ofFinite predicted answered known).harmWorstNow =
      Harm.now .worst (ofFinite predicted answered known).harmWorstAfter (fun _ => 0) := rfl

/-- On a finite type, the table's least after-value is exactly `Harm.after .least`. -/
theorem ofFinite_harmLeastAfter [Fintype Ar] [Fintype K] (predicted : Ar → ℝ)
    (answered : K → Ar → ℝ) (known : K → ℝ) (b : Ar) :
    (ofFinite predicted answered known).harmLeastAfter b =
      Harm.after .least predicted answered b := rfl

/-- On a finite type, the table's least backward value is exactly `Harm.now .least`. -/
theorem ofFinite_harmLeastNow [Fintype Ar] [Fintype K] (predicted : Ar → ℝ)
    (answered : K → Ar → ℝ) (known : K → ℝ) :
    (ofFinite predicted answered known).harmLeastNow =
      Harm.now .least (ofFinite predicted answered known).harmLeastAfter (fun _ => 0) := rfl

/-- A known-response value is no greater than the value after any listed action. -/
theorem known_le_answered (hT : T.Known) (k : K) {b : Ar} (hb : b ∈ T.actions) :
    T.known k ≤ T.answered k b := by
  rw [hT k]
  exact lmin_le _ hb

/-- Each fixed-response rise is nonnegative when the backward-value equation holds. -/
theorem harmRiskAfter_nonneg (hT : T.Known) (k : K) {b : Ar} (hb : b ∈ T.actions) :
    0 ≤ T.harmRiskAfter k b :=
  sub_nonneg.2 (T.known_le_answered hT k hb)

/-- One fixed response's rise is at most the risk. -/
theorem harmRiskAfter_le_harmRisk {k : K} (hk : k ∈ T.responses) (b : Ar) :
    T.harmRiskAfter k b ≤ T.harmRisk b :=
  le_lmax _ hk

/-- Raw risk is nonnegative on every listed action. -/
theorem harmRisk_nonneg (hT : T.Known) (hK : T.responses ≠ []) {b : Ar}
    (hb : b ∈ T.actions) : 0 ≤ T.harmRisk b := by
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hK
  exact (T.harmRiskAfter_nonneg hT k hb).trans (T.harmRiskAfter_le_harmRisk hk b)

/-- The least raw risk is nonnegative. -/
theorem leastRisk_nonneg (hT : T.Known) (hA : T.actions ≠ []) (hK : T.responses ≠ []) :
    0 ≤ T.leastRisk :=
  lmin_nonneg _ hA fun _ hb => T.harmRisk_nonneg hT hK hb

/-- **Negligence is at most raw risk**, pointwise. -/
theorem harmNegligence_le_harmRisk (hT : T.Known) (hA : T.actions ≠ [])
    (hK : T.responses ≠ []) (b : Ar) : T.harmNegligence b ≤ T.harmRisk b := by
  exact sub_le_self _ (T.leastRisk_nonneg hT hA hK)

/-- **The exact negligence formula**, with the subtraction exposed. -/
theorem harmNegligence_eq (b : Ar) :
    T.harmNegligence b = T.harmRisk b - lmin T.harmRisk T.actions := rfl

/-- Raw risk is the least risk plus negligence. -/
theorem harmRisk_eq_leastRisk_add_harmNegligence (b : Ar) :
    T.harmRisk b = T.leastRisk + T.harmNegligence b := by
  rw [harmNegligence]
  ring

/-- Negligence is nonnegative on every listed action. -/
theorem harmNegligence_nonneg {b : Ar} (hb : b ∈ T.actions) : 0 ≤ T.harmNegligence b :=
  sub_nonneg.2 (lmin_le _ hb)

/-- Some listed action has zero negligence. -/
theorem exists_harmNegligence_eq_zero (hA : T.actions ≠ []) :
    ∃ b ∈ T.actions, T.harmNegligence b = 0 := by
  obtain ⟨b, hb, h⟩ := exists_lmin_eq T.harmRisk hA
  exact ⟨b, hb, sub_eq_zero.2 h.symm⟩

/-- One fixed response's after-value is at most its known value plus the raw risk. -/
theorem answered_le_known_add_harmRisk {k : K} (hk : k ∈ T.responses) (b : Ar) :
    T.answered k b ≤ T.known k + T.harmRisk b := by
  have h := T.harmRiskAfter_le_harmRisk hk b
  unfold harmRiskAfter at h
  linarith

/-- Monotonicity of a finite weighted sum. -/
theorem mean_mono {l : List Ar} {φ f g : Ar → ℝ} (hφ : ∀ b ∈ l, 0 ≤ φ b)
    (h : ∀ b ∈ l, f b ≤ g b) :
    (l.map fun b => φ b * f b).sum ≤ (l.map fun b => φ b * g b).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h a List.mem_cons_self) (hφ a List.mem_cons_self)
    · exact ih (fun b hb => hφ b (List.mem_cons_of_mem _ hb))
        (fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The expectation of a sum splits. -/
theorem mean_add (φ f g : Ar → ℝ) :
    T.mean φ (fun b => f b + g b) = T.mean φ f + T.mean φ g := by
  simp only [mean, mul_add]
  exact List.sum_map_add

/-- The expectation of a constant is the total weight times that constant. -/
theorem mean_const (φ : Ar → ℝ) (c : ℝ) :
    T.mean φ (fun _ => c) = (T.actions.map φ).sum * c := by
  exact List.sum_map_mul_right T.actions φ c

/-- **The one-step regret bound for a fixed human response.**  The actual expected harm is at
most the value known to a robot that knows the response, plus the expected raw risk. -/
theorem mean_answered_le_known_add_mean_harmRisk {k : K} (hk : k ∈ T.responses)
    (φ : Ar → ℝ) (hφ : ∀ b ∈ T.actions, 0 ≤ φ b)
    (hφ1 : (T.actions.map φ).sum = 1) :
    T.mean φ (T.answered k) ≤ T.known k + T.mean φ T.harmRisk := by
  have h : T.mean φ (T.answered k) ≤ T.mean φ (fun b => T.known k + T.harmRisk b) :=
    mean_mono (l := T.actions) (φ := φ) (f := T.answered k)
      (g := fun b => T.known k + T.harmRisk b) hφ fun b _ =>
        T.answered_le_known_add_harmRisk hk b
  rw [mean_add, mean_const, hφ1, one_mul] at h
  exact h

/-- The expected raw risk is the least risk plus the expected negligence. -/
theorem mean_harmRisk_eq (φ : Ar → ℝ) (hφ1 : (T.actions.map φ).sum = 1) :
    T.mean φ T.harmRisk = T.leastRisk + T.mean φ T.harmNegligence := by
  have h : T.mean φ T.harmRisk =
      T.mean φ (fun b => T.leastRisk + T.harmNegligence b) := by
    apply congrArg (T.mean φ)
    funext b
    exact T.harmRisk_eq_leastRisk_add_harmNegligence b
  rw [h, mean_add, mean_const, hφ1, one_mul]

/-- **The one-step negligence bound.**  Adding back the least risk to the expected negligence
gives the same fixed-response regret bound as raw risk. -/
theorem mean_answered_le_known_add_leastRisk_add_mean_harmNegligence {k : K}
    (hk : k ∈ T.responses) (φ : Ar → ℝ) (hφ : ∀ b ∈ T.actions, 0 ≤ φ b)
    (hφ1 : (T.actions.map φ).sum = 1) :
    T.mean φ (T.answered k) ≤
      T.known k + T.leastRisk + T.mean φ T.harmNegligence := by
  have h := T.mean_answered_le_known_add_mean_harmRisk hk φ hφ hφ1
  rw [T.mean_harmRisk_eq φ hφ1] at h
  linarith

end RiskTable

/-- The three fixed responses in the explicit example. -/
def exampleResponses : List (Fin 3) := [0, 1, 2]

/-- The two robot actions in the explicit example. -/
def exampleActions : List Bool := [false, true]

/-- Harm after each action and fixed response in the explicit example. -/
def exampleAnswered : Fin 3 → Bool → ℝ
  | 0, false => 0
  | 0, true => 0
  | 1, false => 4
  | 1, true => 2
  | 2, false => 4
  | 2, true => 1

/-- The known-response backward values in the explicit example. -/
def exampleKnown : Fin 3 → ℝ
  | 0 => 0
  | 1 => 2
  | 2 => 1

/-- A one-step table for which all four readings are explicit. -/
def exampleTable : RiskTable Bool (Fin 3) where
  actions := exampleActions
  responses := exampleResponses
  predicted := fun _ => 0
  answered := exampleAnswered
  known := exampleKnown

namespace RiskTable

/-- The explicit table satisfies the known-response backward equations. -/
theorem exampleTable_known : exampleTable.Known := by
  intro k
  fin_cases k <;> norm_num [exampleTable, exampleActions, exampleAnswered, exampleKnown, lmin]

/-- In the explicit table the raw risks are `3` and `0`. -/
theorem exampleTable_harmRisk_false : exampleTable.harmRisk false = 3 := by
  norm_num [exampleTable, exampleResponses, exampleAnswered, exampleKnown, harmRisk,
    harmRiskAfter, lmax]

/-- In the explicit table the second raw risk is zero. -/
theorem exampleTable_harmRisk_true : exampleTable.harmRisk true = 0 := by
  norm_num [exampleTable, exampleResponses, exampleAnswered, exampleKnown, harmRisk,
    harmRiskAfter, lmax]

/-- The least raw risk in the explicit table is zero. -/
theorem exampleTable_leastRisk : exampleTable.leastRisk = 0 := by
  change lmin exampleTable.harmRisk [false, true] = 0
  norm_num [lmin, exampleTable_harmRisk_false, exampleTable_harmRisk_true]

/-- The negligences in the explicit table are `3` and `0`. -/
theorem exampleTable_harmNegligence_false : exampleTable.harmNegligence false = 3 := by
  norm_num [harmNegligence, exampleTable_harmRisk_false, exampleTable_leastRisk]

/-- The second negligence in the explicit table is zero. -/
theorem exampleTable_harmNegligence_true : exampleTable.harmNegligence true = 0 := by
  norm_num [harmNegligence, exampleTable_harmRisk_true, exampleTable_leastRisk]

/-- The `.worst` contributions in the explicit table are `2` and `0`, not the raw risks. -/
theorem exampleTable_harmWorst_false : exampleTable.harmWorst false = 2 := by
  norm_num [exampleTable, exampleActions, exampleResponses, exampleAnswered, harmWorst,
    harmWorstAfter, harmWorstNow, lmin, lmax]

/-- The second `.worst` contribution in the explicit table is zero. -/
theorem exampleTable_harmWorst_true : exampleTable.harmWorst true = 0 := by
  norm_num [exampleTable, exampleActions, exampleResponses, exampleAnswered, harmWorst,
    harmWorstAfter, harmWorstNow, lmin, lmax]

/-- The `.least` contributions in the explicit table are both zero. -/
theorem exampleTable_harmLeast_false : exampleTable.harmLeast false = 0 := by
  norm_num [exampleTable, exampleActions, harmLeast, harmLeastAfter, harmLeastNow, lmin]

/-- The second `.least` contribution in the explicit table is zero. -/
theorem exampleTable_harmLeast_true : exampleTable.harmLeast true = 0 := by
  norm_num [exampleTable, exampleActions, harmLeast, harmLeastAfter, harmLeastNow, lmin]

/-- At the first action, risk `3`, negligence `3`, worst `2`, and least `0` are pairwise
different wherever the corresponding values differ. -/
theorem exampleTable_readings_differ :
    exampleTable.harmRisk false ≠ exampleTable.harmWorst false ∧
      exampleTable.harmNegligence false ≠ exampleTable.harmWorst false ∧
        exampleTable.harmRisk false ≠ exampleTable.harmLeast false ∧
          exampleTable.harmNegligence false ≠ exampleTable.harmLeast false := by
  rw [exampleTable_harmRisk_false, exampleTable_harmNegligence_false,
    exampleTable_harmWorst_false, exampleTable_harmLeast_false]
  norm_num

end RiskTable

end SafeAgents.WideProposal
