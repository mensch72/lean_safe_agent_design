import Trial.Rules.WideOwnPlay

/-!
# Risk and negligence readings on the wide continuum, through their path sums

For a fixed response `k : S → Ar → K` of the people, `responseHarm` is the least chance of harm
that the robot can guarantee when it knows `k`.  The risk reading is the supremum, over a specified
set of responses, of the rise of this value after an action.  Negligence subtracts the least risk of
an action at the present state.  The development is in a separate namespace so that it does not
change the four-constructor `WideProposal.Harm` inductive or any repository file.
-/

namespace SafeAgents

open MeasureTheory WideGrid Constrained Set Filter
open Responsibility (lmin lmax lmin_le le_lmin lmin_congr exists_lmin_eq lmin_nonneg)

namespace WideProposal

namespace OwnPathReadings

variable {H A Ar J S Y Θ Γ B C K : Type} [MeasurableSpace Y]

/-- The mean of a value at the next state under one fixed response of the people. -/
noncomputable def responseAfter (D : WideProposal H A Ar J S Y Θ Γ B C K)
    (k : S → Ar → K) (v : S → ℝ) (x : S) (b : Ar) : ℝ :=
  ∫ z, D.may (k x b) b x z * v (D.model.next x z) ∂D.model.vol x

open Classical in
/-- One step of the backward least-harm recursion for a known response. -/
noncomputable def responseStep (D : WideProposal H A Ar J S Y Θ Γ B C K) [Fintype Ar]
    (k : S → Ar → K) (x : S) (v : S → ℝ) : ℝ :=
  if x ∈ D.model.terminal then (if x ∈ D.harmful then 1 else 0) else
    lmin (fun b => responseAfter D k v x b) Finset.univ.toList

/-- The least chance of harm when the robot knows the people's fixed response `k`. -/
noncomputable def responseHarm (D : WideProposal H A Ar J S Y Θ Γ B C K) [Fintype Ar]
    (k : S → Ar → K) : S → ℝ :=
  rankFix D.model.rank (responseStep D k) fun _ => 0

/-- The rise of the known-response least-harm value after one robot action. -/
noncomputable def responseRise (D : WideProposal H A Ar J S Y Θ Γ B C K) [Fintype Ar]
    (k : S → Ar → K) (x : S) (b : Ar) : ℝ :=
  responseAfter D k (responseHarm D k) x b - responseHarm D k x

/-- **Risk after an action**: the supremum of the known-response rises over the possible responses.
No measurability is needed for this definition.  Measurability and integrability are needed only
when a response is used as a landing law in a play, and are stated explicitly in those theorems. -/
noncomputable def harmRiskAfter (D : WideProposal H A Ar J S Y Θ Γ B C K) [Fintype Ar]
    (R : Set (S → Ar → K)) (x : S) (b : Ar) : ℝ :=
  sSup ((fun k => responseRise D k x b) '' R)

/-- The least risk among all robot actions at a state. -/
noncomputable def leastRisk (D : WideProposal H A Ar J S Y Θ Γ B C K) [Fintype Ar]
    (R : Set (S → Ar → K)) (x : S) : ℝ :=
  lmin (harmRiskAfter D R x) Finset.univ.toList

/-- **Negligence**: risk less the least risk of an action at the same state. -/
noncomputable def harmNegligence (D : WideProposal H A Ar J S Y Θ Γ B C K) [Fintype Ar]
    (R : Set (S → Ar → K)) (x : S) (b : Ar) : ℝ :=
  harmRiskAfter D R x b - leastRisk D R x

/-- The landing law obtained by fixing the people's response. -/
def responseLaw (D : WideProposal H A Ar J S Y Θ Γ B C K) (k : S → Ar → K) :
    S → Ar → Y → ℝ :=
  fun x b z => D.may (k x b) b x z

variable (D : WideProposal H A Ar J S Y Θ Γ B C K) [Fintype Ar]

/-- The backward step reads only values at states of strictly lower rank.  Landings that do not
lower the rank have zero density, which is precisely the wide model's `may_rank` hypothesis. -/
theorem responseStep_local {k : S → Ar → K}
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → D.may j b x z = 0) :
    RankLocal D.model.rank (responseStep D k) := by
  classical
  intro x v v' h
  unfold responseStep
  by_cases hx : x ∈ D.model.terminal
  · rw [ite_eq_left hx, ite_eq_left hx]
  · rw [ite_eq_right hx, ite_eq_right hx]
    apply lmin_congr
    intro b _
    unfold responseAfter
    apply integral_congr_ae
    filter_upwards [] with z
    by_cases hz : D.model.rank (D.model.next x z) < D.model.rank x
    · rw [h _ hz]
    · have hzero := hrank (k x b) b x hx z (le_of_not_gt hz)
      rw [hzero, zero_mul, zero_mul]

/-- The defining equation of the known-response backward value. -/
theorem responseHarm_eq {k : S → Ar → K}
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → D.may j b x z = 0) (x : S) :
    responseHarm D k x = responseStep D k x (responseHarm D k) :=
  rankFix_eq (responseStep_local D hrank) _ x

open Classical in
/-- At a terminal state the known-response value is the harm indicator. -/
theorem responseHarm_end {k : S → Ar → K}
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → D.may j b x z = 0)
    {x : S} (hx : x ∈ D.model.terminal) :
    responseHarm D k x = if x ∈ D.harmful then 1 else 0 := by
  rw [responseHarm_eq D hrank]
  unfold responseStep
  exact ite_eq_left hx

/-- Before the end, the known-response value is the least after-action mean over the robot menu. -/
theorem responseHarm_step {k : S → Ar → K}
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → D.may j b x z = 0)
    {x : S} (hx : x ∉ D.model.terminal) :
    responseHarm D k x =
      lmin (fun b => responseAfter D k (responseHarm D k) x b) Finset.univ.toList := by
  rw [responseHarm_eq D hrank]
  unfold responseStep
  exact ite_eq_right hx

/-- The after-action mean is exactly the present value plus the response's rise. -/
theorem responseAfter_eq_add_responseRise (k : S → Ar → K) (x : S) (b : Ar) :
    responseAfter D k (responseHarm D k) x b =
      responseHarm D k x + responseRise D k x b := by
  unfold responseRise
  ring

/-- A known-response rise is nonnegative before the end. -/
theorem responseRise_nonneg {k : S → Ar → K}
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → D.may j b x z = 0)
    {x : S} (hx : x ∉ D.model.terminal) (b : Ar) :
    0 ≤ responseRise D k x b := by
  have h := lmin_le (fun b => responseAfter D k (responseHarm D k) x b)
    (Finset.mem_toList.2 (Finset.mem_univ b))
  rw [← responseHarm_step D hrank hx] at h
  unfold responseRise
  linarith

/-- Some action has zero known-response rise before the end. -/
theorem exists_responseRise_eq_zero [Nonempty Ar] {k : S → Ar → K}
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → D.may j b x z = 0)
    {x : S} (hx : x ∉ D.model.terminal) :
    ∃ b : Ar, responseRise D k x b = 0 := by
  classical
  obtain ⟨b, _, hb⟩ := exists_lmin_eq
    (fun b => responseAfter D k (responseHarm D k) x b)
    (List.ne_nil_of_mem (Finset.mem_toList.2 (Finset.mem_univ (Classical.arbitrary Ar))))
  refine ⟨b, ?_⟩
  unfold responseRise
  rw [responseHarm_step D hrank hx, hb, sub_self]

/-- One possible response's rise is at most the risk supremum, given boundedness above. -/
theorem responseRise_le_harmRiskAfter {R : Set (S → Ar → K)} {x : S} {b : Ar}
    (hBdd : BddAbove ((fun k => responseRise D k x b) '' R)) {k : S → Ar → K}
    (hk : k ∈ R) : responseRise D k x b ≤ harmRiskAfter D R x b := by
  exact le_csSup hBdd ⟨k, hk, rfl⟩

/-- An upper bound for every possible response bounds the risk supremum. -/
theorem harmRiskAfter_le {R : Set (S → Ar → K)} (hR : R.Nonempty) {x : S} {b : Ar} {c : ℝ}
    (h : ∀ k ∈ R, responseRise D k x b ≤ c) : harmRiskAfter D R x b ≤ c := by
  apply csSup_le (hR.image _)
  rintro _ ⟨k, hk, rfl⟩
  exact h k hk

/-- Risk is nonnegative before the end when the response set is nonempty and bounded above. -/
theorem harmRiskAfter_nonneg {R : Set (S → Ar → K)} (hR : R.Nonempty) {x : S} {b : Ar}
    (hBdd : BddAbove ((fun k => responseRise D k x b) '' R))
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → D.may j b x z = 0)
    (hx : x ∉ D.model.terminal) : 0 ≤ harmRiskAfter D R x b := by
  obtain ⟨k, hk⟩ := hR
  exact (responseRise_nonneg D hrank hx b).trans
    (responseRise_le_harmRiskAfter D hBdd hk)

/-- The exact subtraction formula for negligence. -/
theorem harmNegligence_eq (R : Set (S → Ar → K)) (x : S) (b : Ar) :
    harmNegligence D R x b = harmRiskAfter D R x b -
      lmin (harmRiskAfter D R x) Finset.univ.toList :=
  rfl

/-- Negligence is nonnegative, and some action has negligence zero. -/
theorem harmNegligence_nonneg [Nonempty Ar] (R : Set (S → Ar → K)) {x : S} :
    (∀ b : Ar, 0 ≤ harmNegligence D R x b) ∧
      ∃ b : Ar, harmNegligence D R x b = 0 := by
  classical
  constructor
  · intro b
    exact sub_nonneg.2 (lmin_le _ (Finset.mem_toList.2 (Finset.mem_univ b)))
  · obtain ⟨b, _, hb⟩ := exists_lmin_eq (harmRiskAfter D R x)
      (List.ne_nil_of_mem (Finset.mem_toList.2 (Finset.mem_univ (Classical.arbitrary Ar))))
    exact ⟨b, sub_eq_zero.2 hb.symm⟩

/-- **Negligence is at most risk pointwise.**  The hypotheses say that every action's risk
supremum is bounded above, that at least one response is possible, and that people's landings lower
the rank. -/
theorem harmNegligence_le_harmRiskAfter [Nonempty Ar] {R : Set (S → Ar → K)}
    (hR : R.Nonempty) {x : S}
    (hBdd : ∀ b : Ar, BddAbove ((fun k => responseRise D k x b) '' R))
    (hrank : ∀ j b, ∀ x ∉ D.model.terminal, ∀ z,
      D.model.rank x ≤ D.model.rank (D.model.next x z) → D.may j b x z = 0)
    (hx : x ∉ D.model.terminal) (b : Ar) :
    harmNegligence D R x b ≤ harmRiskAfter D R x b := by
  rw [harmNegligence_eq]
  apply sub_le_self
  apply lmin_nonneg _ (List.ne_nil_of_mem (Finset.mem_toList.2
    (Finset.mem_univ (Classical.arbitrary Ar))))
  intro c _
  exact harmRiskAfter_nonneg D hR (hBdd c) hrank hx

end OwnPathReadings

end WideProposal

end SafeAgents
