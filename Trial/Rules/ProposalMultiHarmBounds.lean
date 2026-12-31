import SafeAgents.Rules.ProposalKnownDegree
import Trial.Rules.ProposalHarmReadings

/-!
# Aggregating contribution readings and responsibility degrees over harms

A family member is obtained by replacing only `Proposal.harmful`. Thus all family members have
the same model, menus, transitions, people tree and owners. `readingFamily` keeps the separate
readings as a list, while `readingSum` and `readingMax` aggregate them. The maximum of the empty
family is zero. `degreeSum` and `degreeMax` do the same for backward degrees.
-/

namespace SafeAgents.Constrained

open Responsibility (Path OwnerMap InfoModel Rb_odquws)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

/-- The same proposal with one specified harmful-end-state predicate. -/
abbrev withHarmful (D : Proposal n St Ar Ah Γ Θ) (h : St → Bool) :
    Proposal n St Ar Ah Γ Θ := { D with harmful := h }

/-- Changing only the harmful predicate preserves all the laws of the proposal. -/
theorem ok_withHarmful {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok) (h : St → Bool) :
    (D.withHarmful h).Ok := by
  cases hD with
  | mk wf nodup ne_nil belief_prob given_joint mixture goal_mem =>
    exact ⟨wf, nodup, ne_nil, belief_prob, given_joint, mixture, goal_mem⟩

/-- Changing only the harmful predicate preserves what the humans may do. -/
theorem may_withHarmful {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}
    (hC : D.May could) (h : St → Bool) : (D.withHarmful h).May could := by
  cases hC with
  | mk ne_nil joint => exact ⟨ne_nil, joint⟩

/-- A finite list of pairwise distinct harm predicates. -/
def DistinctHarms (harms : List (St → Bool)) : Prop := harms.Nodup

/-! ### Finite real families -/

/-- The sum of a finite real family. -/
def familySum : List ℝ → ℝ
  | [] => 0
  | x :: xs => x + familySum xs

/-- The maximum of a finite real family, with the empty maximum equal to zero. -/
def familyMax : List ℝ → ℝ
  | [] => 0
  | x :: xs => max x (familyMax xs)

theorem familySum_eq_sum (xs : List ℝ) : familySum xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [familySum, ih]

theorem familySum_nonneg {xs : List ℝ} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ familySum xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact add_nonneg (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem familyMax_nonneg {xs : List ℝ} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ familyMax xs := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs => exact (h x List.mem_cons_self).trans (le_max_left _ _)

/-- Every member is at most the sum of a nonnegative family. -/
theorem le_familySum_of_mem {xs : List ℝ} (hn : ∀ y ∈ xs, 0 ≤ y) {x : ℝ} (hx : x ∈ xs) :
    x ≤ familySum xs := by
  induction xs generalizing x with
  | nil => simp at hx
  | cons y ys ih =>
    rw [familySum]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_add_of_nonneg_right
        (familySum_nonneg fun z hz => hn z (List.mem_cons_of_mem _ hz))
    · exact (ih (fun z hz => hn z (List.mem_cons_of_mem _ hz)) hx).trans
        (le_add_of_nonneg_left (hn y List.mem_cons_self))

/-- Every member is at most the maximum. -/
theorem le_familyMax_of_mem {xs : List ℝ} {x : ℝ} (hx : x ∈ xs) : x ≤ familyMax xs := by
  induction xs generalizing x with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

/-- The maximum is at most the sum of a nonnegative family. -/
theorem familyMax_le_familySum {xs : List ℝ} (hn : ∀ x ∈ xs, 0 ≤ x) :
    familyMax xs ≤ familySum xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [familyMax, familySum]
    apply max_le
    · exact le_add_of_nonneg_right
        (familySum_nonneg fun y hy => hn y (List.mem_cons_of_mem _ hy))
    · exact (ih fun y hy => hn y (List.mem_cons_of_mem _ hy)).trans
        (le_add_of_nonneg_left (hn x List.mem_cons_self))

theorem familyMax_le {xs : List ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ x ∈ xs, x ≤ B) :
    familyMax xs ≤ B := by
  induction xs with
  | nil => exact hB
  | cons x xs ih =>
    exact max_le (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem familySum_le_length_mul {xs : List ℝ} {B : ℝ} (h : ∀ x ∈ xs, x ≤ B) :
    familySum xs ≤ (xs.length : ℝ) * B := by
  induction xs with
  | nil => simp [familySum]
  | cons x xs ih =>
    calc
      familySum (x :: xs) = x + familySum xs := rfl
      _ ≤ B + (xs.length : ℝ) * B :=
        add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
      _ = ((x :: xs).length : ℝ) * B := by simp [add_mul]; ring

theorem familySum_map_mono {ι : Type} (xs : List ι) {f g : ι → ℝ}
    (h : ∀ x ∈ xs, f x ≤ g x) : familySum (xs.map f) ≤ familySum (xs.map g) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem familyMax_map_mono {ι : Type} (xs : List ι) {f g : ι → ℝ}
    (h : ∀ x ∈ xs, f x ≤ g x) : familyMax (xs.map f) ≤ familyMax (xs.map g) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    exact max_le_max (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-! ### Families of contribution readings -/

/-- A contribution reading, with the proposal as its first explicit argument. -/
abbrev ContributionReader (n : ℕ) (St Ar Ah Γ Θ : Type) :=
  Proposal n St Ar Ah Γ Θ → (St → List (List Ah)) → (St → FinDist ℝ Ar) → St → Ar → ℝ

/-- The separate readings for a finite list of harm predicates. -/
def readingFamily (D : Proposal n St Ar Ah Γ Θ) (could : St → List (List Ah))
    (π : St → FinDist ℝ Ar) (r : ContributionReader n St Ar Ah Γ Θ)
    (harms : List (St → Bool)) (s : St) (a : Ar) : List ℝ :=
  harms.map fun h => r (D.withHarmful h) could π s a

/-- The sum of the readings over a finite family of harms. -/
def readingSum (D : Proposal n St Ar Ah Γ Θ) (could : St → List (List Ah))
    (π : St → FinDist ℝ Ar) (r : ContributionReader n St Ar Ah Γ Θ)
    (harms : List (St → Bool)) (s : St) (a : Ar) : ℝ :=
  familySum (readingFamily D could π r harms s a)

/-- The maximum of the readings over a finite family of harms (zero for no harms). -/
def readingMax (D : Proposal n St Ar Ah Γ Θ) (could : St → List (List Ah))
    (π : St → FinDist ℝ Ar) (r : ContributionReader n St Ar Ah Γ Θ)
    (harms : List (St → Bool)) (s : St) (a : Ar) : ℝ :=
  familyMax (readingFamily D could π r harms s a)

theorem readingSum_mono {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}
    {π : St → FinDist ℝ Ar} {r₁ r₂ : ContributionReader n St Ar Ah Γ Θ}
    {harms : List (St → Bool)} {s : St} {a : Ar}
    (h : ∀ harm ∈ harms, r₁ (D.withHarmful harm) could π s a ≤
      r₂ (D.withHarmful harm) could π s a) :
    readingSum D could π r₁ harms s a ≤ readingSum D could π r₂ harms s a :=
  familySum_map_mono harms h

theorem readingMax_mono {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}
    {π : St → FinDist ℝ Ar} {r₁ r₂ : ContributionReader n St Ar Ah Γ Θ}
    {harms : List (St → Bool)} {s : St} {a : Ar}
    (h : ∀ harm ∈ harms, r₁ (D.withHarmful harm) could π s a ≤
      r₂ (D.withHarmful harm) could π s a) :
    readingMax D could π r₁ harms s a ≤ readingMax D could π r₂ harms s a :=
  familyMax_map_mono harms h

theorem readingSum_nonneg {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}
    {π : St → FinDist ℝ Ar} {r : ContributionReader n St Ar Ah Γ Θ}
    {harms : List (St → Bool)} {s : St} {a : Ar}
    (h : ∀ harm ∈ harms, 0 ≤ r (D.withHarmful harm) could π s a) :
    0 ≤ readingSum D could π r harms s a := by
  apply familySum_nonneg
  intro x hx
  obtain ⟨harm, hharm, rfl⟩ := List.mem_map.1 hx
  exact h harm hharm

theorem readingMax_nonneg {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}
    {π : St → FinDist ℝ Ar} {r : ContributionReader n St Ar Ah Γ Θ}
    {harms : List (St → Bool)} {s : St} {a : Ar}
    (h : ∀ harm ∈ harms, 0 ≤ r (D.withHarmful harm) could π s a) :
    0 ≤ readingMax D could π r harms s a := by
  apply familyMax_nonneg
  intro x hx
  obtain ⟨harm, hharm, rfl⟩ := List.mem_map.1 hx
  exact h harm hharm

theorem readingMax_le_readingSum {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}
    {π : St → FinDist ℝ Ar} {r : ContributionReader n St Ar Ah Γ Θ}
    {harms : List (St → Bool)} {s : St} {a : Ar}
    (h : ∀ harm ∈ harms, 0 ≤ r (D.withHarmful harm) could π s a) :
    readingMax D could π r harms s a ≤ readingSum D could π r harms s a := by
  apply familyMax_le_familySum
  intro x hx
  obtain ⟨harm, hharm, rfl⟩ := List.mem_map.1 hx
  exact h harm hharm

theorem le_readingSum_of_mem {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}
    {π : St → FinDist ℝ Ar} {r : ContributionReader n St Ar Ah Γ Θ}
    {harms : List (St → Bool)} {s : St} {a : Ar}
    (hn : ∀ harm ∈ harms, 0 ≤ r (D.withHarmful harm) could π s a)
    {harm : St → Bool} (hharm : harm ∈ harms) :
    r (D.withHarmful harm) could π s a ≤ readingSum D could π r harms s a := by
  apply le_familySum_of_mem _ (List.mem_map.2 ⟨harm, hharm, rfl⟩)
  intro x hx
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
  exact hn h hh

theorem readingSum_le_length_mul {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}
    {π : St → FinDist ℝ Ar} {r : ContributionReader n St Ar Ah Γ Θ}
    {harms : List (St → Bool)} {s : St} {a : Ar} {B : ℝ}
    (h : ∀ harm ∈ harms, r (D.withHarmful harm) could π s a ≤ B) :
    readingSum D could π r harms s a ≤ (harms.length : ℝ) * B := by
  have h' := familySum_le_length_mul (xs := readingFamily D could π r harms s a) (B := B) ?_
  · simpa [readingSum, readingFamily] using h'
  · intro x hx
    obtain ⟨harm, hharm, rfl⟩ := List.mem_map.1 hx
    exact h harm hharm

theorem readingMax_le {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}
    {π : St → FinDist ℝ Ar} {r : ContributionReader n St Ar Ah Γ Θ}
    {harms : List (St → Bool)} {s : St} {a : Ar} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ harm ∈ harms, r (D.withHarmful harm) could π s a ≤ B) :
    readingMax D could π r harms s a ≤ B := by
  apply familyMax_le hB
  intro x hx
  obtain ⟨harm, hharm, rfl⟩ := List.mem_map.1 hx
  exact h harm hharm

/-! ### Families of backward degrees -/

/-- The separate backward degrees assigned to a finite list of harms. -/
def degreeFamily (harms : List (St → Bool)) (d : (St → Bool) → ℝ) : List ℝ := harms.map d

/-- The sum of backward degrees over a finite family of harms. -/
def degreeSum (harms : List (St → Bool)) (d : (St → Bool) → ℝ) : ℝ :=
  familySum (degreeFamily harms d)

/-- The maximum backward degree over a finite family of harms (zero for no harms). -/
def degreeMax (harms : List (St → Bool)) (d : (St → Bool) → ℝ) : ℝ :=
  familyMax (degreeFamily harms d)

theorem degreeSum_mono {harms : List (St → Bool)} {d₁ d₂ : (St → Bool) → ℝ}
    (h : ∀ harm ∈ harms, d₁ harm ≤ d₂ harm) : degreeSum harms d₁ ≤ degreeSum harms d₂ :=
  familySum_map_mono harms h

theorem degreeMax_mono {harms : List (St → Bool)} {d₁ d₂ : (St → Bool) → ℝ}
    (h : ∀ harm ∈ harms, d₁ harm ≤ d₂ harm) : degreeMax harms d₁ ≤ degreeMax harms d₂ :=
  familyMax_map_mono harms h

theorem degreeSum_nonneg {harms : List (St → Bool)} {d : (St → Bool) → ℝ}
    (h : ∀ harm ∈ harms, 0 ≤ d harm) : 0 ≤ degreeSum harms d := by
  apply familySum_nonneg
  intro x hx
  obtain ⟨harm, hharm, rfl⟩ := List.mem_map.1 hx
  exact h harm hharm

theorem degreeMax_le_degreeSum {harms : List (St → Bool)} {d : (St → Bool) → ℝ}
    (h : ∀ harm ∈ harms, 0 ≤ d harm) : degreeMax harms d ≤ degreeSum harms d := by
  apply familyMax_le_familySum
  intro x hx
  obtain ⟨harm, hharm, rfl⟩ := List.mem_map.1 hx
  exact h harm hharm

theorem le_degreeSum_of_mem {harms : List (St → Bool)} {d : (St → Bool) → ℝ}
    (hn : ∀ harm ∈ harms, 0 ≤ d harm) {harm : St → Bool} (hharm : harm ∈ harms) :
    d harm ≤ degreeSum harms d := by
  apply le_familySum_of_mem _ (List.mem_map.2 ⟨harm, hharm, rfl⟩)
  intro x hx
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hx
  exact hn h hh

end Proposal

end SafeAgents.Constrained


namespace SafeAgents.Constrained

open Responsibility (lmax_le)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}

/-- The worst-case contribution of one action is at most one. -/
theorem harmWorst_le_one (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar)
    {s : St} (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    D.harmWorst could π s a ≤ 1 := by
  rw [harmWorst]
  have h1 : D.afterWorst could (D.worstHarm could) s a ≤ 1 := by
    apply lmax_le _ (hC.ne_nil s hs)
    intro as has
    exact expect_le_of_charged
      (hD.wf.form.trans_prob s hs a ha as (hC.joint s hs as has)) fun s' _ =>
        (worstHarm_unit hD hC s').2
  have h2 := (worstHarm_unit hD hC s).1
  linarith

/-- The risk contribution of one action is at most one. -/
theorem harmRisk_le_one (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar)
    {s : St} (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    D.harmRisk could π s a ≤ 1 := by
  refine csSup_le ((answers_nonempty hC).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hC' := hC.single hx
  have h1 : D.afterWorst (fun s => [x s]) (D.worstHarm fun s => [x s]) s a ≤ 1 :=
    lmax_le _ (List.cons_ne_nil _ _) fun as has => expect_le_of_charged
      (hD.wf.form.trans_prob s hs a ha as (hC'.joint s hs as has)) fun s' _ =>
        (worstHarm_unit hD hC' s').2
  have h2 := (worstHarm_unit hD hC' s).1
  show D.afterWorst _ _ s a - D.worstHarm _ s ≤ 1
  linarith

/-- The helped contribution of one action is at most one. -/
theorem harmHelped_le_one (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar)
    {s : St} (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    D.harmHelped could π s a ≤ 1 :=
  (harmHelped_le_harmRisk hD hC π hs ha).trans (harmRisk_le_one hD hC π hs ha)

/-- The negligence contribution of one action is at most one. -/
theorem harmNegligence_le_one (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar)
    {s : St} (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    D.harmNegligence could π s a ≤ 1 :=
  (harmNegligence_le_harmRisk hD hC π hs a).trans (harmRisk_le_one hD hC π hs ha)

/-- The helped contribution of one action lies between zero and one. -/
theorem harmHelped_range (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar)
    {s : St} (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    0 ≤ D.harmHelped could π s a ∧ D.harmHelped could π s a ≤ 1 :=
  ⟨(harmHelped_nonneg hD hC π hs).1 a ha, harmHelped_le_one hD hC π hs ha⟩

/-- The worst-case contribution of one action lies between zero and one. -/
theorem harmWorst_range (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar)
    {s : St} (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    0 ≤ D.harmWorst could π s a ∧ D.harmWorst could π s a ≤ 1 :=
  ⟨(harmWorst_nonneg hD hC π hs).1 a ha, harmWorst_le_one hD hC π hs ha⟩

/-- The risk contribution of one action lies between zero and one. -/
theorem harmRisk_range (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar)
    {s : St} (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    0 ≤ D.harmRisk could π s a ∧ D.harmRisk could π s a ≤ 1 :=
  ⟨(harmRisk_nonneg hD hC π hs).1 a ha, harmRisk_le_one hD hC π hs ha⟩

/-- The negligence contribution of one action lies between zero and one. -/
theorem harmNegligence_range (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar)
    {s : St} (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    0 ≤ D.harmNegligence could π s a ∧ D.harmNegligence could π s a ≤ 1 :=
  ⟨(harmRisk_nonneg hD hC π hs).2.1 a ha, harmNegligence_le_one hD hC π hs ha⟩

/-- If every member reading lies in `[0,1]`, their sum lies between zero and the number of harms. -/
theorem readingSum_unit_range {π : St → FinDist ℝ Ar}
    {r : ContributionReader n St Ar Ah Γ Θ} {harms : List (St → Bool)} {s : St} {a : Ar}
    (h0 : ∀ harm ∈ harms, 0 ≤ r (D.withHarmful harm) could π s a)
    (h1 : ∀ harm ∈ harms, r (D.withHarmful harm) could π s a ≤ 1) :
    0 ≤ readingSum D could π r harms s a ∧
      readingSum D could π r harms s a ≤ (harms.length : ℝ) := by
  constructor
  · exact readingSum_nonneg h0
  · simpa using readingSum_le_length_mul (D := D) (could := could) (π := π)
      (r := r) (harms := harms) (s := s) (a := a) (B := 1) h1

/-- If every member reading lies in `[0,1]`, their maximum also lies in `[0,1]`. -/
theorem readingMax_unit_range {π : St → FinDist ℝ Ar}
    {r : ContributionReader n St Ar Ah Γ Θ} {harms : List (St → Bool)} {s : St} {a : Ar}
    (h0 : ∀ harm ∈ harms, 0 ≤ r (D.withHarmful harm) could π s a)
    (h1 : ∀ harm ∈ harms, r (D.withHarmful harm) could π s a ≤ 1) :
    0 ≤ readingMax D could π r harms s a ∧ readingMax D could π r harms s a ≤ 1 :=
  ⟨readingMax_nonneg h0, readingMax_le zero_le_one h1⟩

/-- The summed risk readings over any finite harm family lie between zero and its cardinality. -/
theorem risk_readingSum_unit_range (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar)
    (harms : List (St → Bool)) {s : St} (hs : D.model.terminal s = false)
    {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    0 ≤ readingSum D could π harmRisk harms s a ∧
      readingSum D could π harmRisk harms s a ≤ (harms.length : ℝ) := by
  apply readingSum_unit_range
  · intro harm _
    exact (harmRisk_range (ok_withHarmful hD harm) (may_withHarmful hC harm) π hs ha).1
  · intro harm _
    exact (harmRisk_range (ok_withHarmful hD harm) (may_withHarmful hC harm) π hs ha).2

/-- The maximum risk reading over any finite harm family lies between zero and one. -/
theorem risk_readingMax_unit_range (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar)
    (harms : List (St → Bool)) {s : St} (hs : D.model.terminal s = false)
    {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    0 ≤ readingMax D could π harmRisk harms s a ∧
      readingMax D could π harmRisk harms s a ≤ 1 := by
  apply readingMax_unit_range
  · intro harm _
    exact (harmRisk_range (ok_withHarmful hD harm) (may_withHarmful hC harm) π hs ha).1
  · intro harm _
    exact (harmRisk_range (ok_withHarmful hD harm) (may_withHarmful hC harm) π hs ha).2

end Proposal

end SafeAgents.Constrained


namespace SafeAgents.Constrained

open Responsibility (Path OwnerMap InfoModel Group Rb_odquws)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

theorem familySum_map_zero {ι : Type} (xs : List ι) :
    familySum (xs.map fun _ => (0 : ℝ)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 0 + familySum (xs.map fun _ => (0 : ℝ)) = 0
    rw [ih, add_zero]

theorem familySum_map_add {ι : Type} (xs : List ι) (f g : ι → ℝ) :
    familySum (xs.map fun x => f x + g x) =
      familySum (xs.map f) + familySum (xs.map g) := by
  induction xs with
  | nil => simp only [List.map_nil, familySum, add_zero]
  | cons x xs ih => simp only [List.map_cons, familySum, ih]; ring

/-- Finite sums over two lists commute. -/
theorem familySum_map_comm {ι κ : Type} (xs : List ι) (ys : List κ) (f : ι → κ → ℝ) :
    familySum (xs.map fun x => familySum (ys.map fun y => f x y)) =
      familySum (ys.map fun y => familySum (xs.map fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, familySum]
    exact (familySum_map_zero ys).symm
  | cons x xs ih =>
    simp only [List.map_cons, familySum]
    rw [familySum_map_add, ih]

variable {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}

/-! ### Aggregate bounds and ordering

These results use only the single-harm reading theorems. In particular, the path bound below
does not depend on transporting a path between proposals with different harmful predicates. -/

/-- The sum of backward degrees is bounded by the number of harms times a common bound. -/
theorem degreeSum_le_length_mul {harms : List (St → Bool)} {d : (St → Bool) → ℝ} {B : ℝ}
    (h : ∀ harm ∈ harms, d harm ≤ B) :
    degreeSum harms d ≤ (harms.length : ℝ) * B := by
  unfold degreeSum degreeFamily
  have hbound := familySum_le_length_mul (xs := harms.map d) (B := B) (by
    intro x hx
    obtain ⟨harm, hharm, rfl⟩ := List.mem_map.1 hx
    exact h harm hharm)
  simpa using hbound

/-- If every backward degree lies in `[0,1]`, their sum lies between zero and the number of harms. -/
theorem degreeSum_unit_range {harms : List (St → Bool)} {d : (St → Bool) → ℝ}
    (h0 : ∀ harm ∈ harms, 0 ≤ d harm) (h1 : ∀ harm ∈ harms, d harm ≤ 1) :
    0 ≤ degreeSum harms d ∧ degreeSum harms d ≤ (harms.length : ℝ) := by
  refine ⟨degreeSum_nonneg h0, ?_⟩
  simpa using (degreeSum_le_length_mul (harms := harms) (d := d) (B := 1) h1)

/-- The maximum of a nonnegative family of backward degrees is nonnegative. -/
theorem degreeMax_nonneg {harms : List (St → Bool)} {d : (St → Bool) → ℝ}
    (h : ∀ harm ∈ harms, 0 ≤ d harm) : 0 ≤ degreeMax harms d := by
  unfold degreeMax degreeFamily
  apply familyMax_nonneg
  intro x hx
  obtain ⟨harm, hharm, rfl⟩ := List.mem_map.1 hx
  exact h harm hharm

/-- Every backward degree in the family is at most its maximum. -/
theorem le_degreeMax_of_mem {harms : List (St → Bool)} {d : (St → Bool) → ℝ}
    {harm : St → Bool} (hharm : harm ∈ harms) : d harm ≤ degreeMax harms d := by
  unfold degreeMax degreeFamily
  exact le_familyMax_of_mem (List.mem_map.2 ⟨harm, hharm, rfl⟩)

/-- A common nonnegative upper bound for all backward degrees bounds their maximum. -/
theorem degreeMax_le {harms : List (St → Bool)} {d : (St → Bool) → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ harm ∈ harms, d harm ≤ B) : degreeMax harms d ≤ B := by
  unfold degreeMax degreeFamily
  apply familyMax_le hB
  intro x hx
  obtain ⟨harm, hharm, rfl⟩ := List.mem_map.1 hx
  exact h harm hharm

/-- If every backward degree lies in `[0,1]`, their maximum also lies in `[0,1]`. -/
theorem degreeMax_unit_range {harms : List (St → Bool)} {d : (St → Bool) → ℝ}
    (h0 : ∀ harm ∈ harms, 0 ≤ d harm) (h1 : ∀ harm ∈ harms, d harm ≤ 1) :
    0 ≤ degreeMax harms d ∧ degreeMax harms d ≤ 1 :=
  ⟨degreeMax_nonneg h0, degreeMax_le zero_le_one h1⟩

/-- Summing over harms preserves the pointwise ordering of helped readings by risk readings. -/
theorem helped_readingSum_le_risk_readingSum (hD : D.Ok) (hC : D.May could)
    (π : St → FinDist ℝ Ar) (harms : List (St → Bool)) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    readingSum D could π harmHelped harms s a ≤ readingSum D could π harmRisk harms s a := by
  apply readingSum_mono
  intro harm _
  exact harmHelped_le_harmRisk (ok_withHarmful hD harm) (may_withHarmful hC harm) π hs ha

/-- Summing over harms preserves the pointwise ordering of negligence readings by risk readings. -/
theorem negligence_readingSum_le_risk_readingSum (hD : D.Ok) (hC : D.May could)
    (π : St → FinDist ℝ Ar) (harms : List (St → Bool)) {s : St}
    (hs : D.model.terminal s = false) (a : Ar) :
    readingSum D could π harmNegligence harms s a ≤ readingSum D could π harmRisk harms s a := by
  apply readingSum_mono
  intro harm _
  exact harmNegligence_le_harmRisk (ok_withHarmful hD harm) (may_withHarmful hC harm) π hs a

/-- The helped reading sum over any finite harm family lies between zero and its cardinality. -/
theorem helped_readingSum_unit_range (hD : D.Ok) (hC : D.May could)
    (π : St → FinDist ℝ Ar) (harms : List (St → Bool)) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    0 ≤ readingSum D could π harmHelped harms s a ∧
      readingSum D could π harmHelped harms s a ≤ (harms.length : ℝ) := by
  apply readingSum_unit_range
  · intro harm _
    exact (harmHelped_range (ok_withHarmful hD harm) (may_withHarmful hC harm) π hs ha).1
  · intro harm _
    exact (harmHelped_range (ok_withHarmful hD harm) (may_withHarmful hC harm) π hs ha).2

/-- The worst-case reading sum over any finite harm family lies between zero and its cardinality. -/
theorem worst_readingSum_unit_range (hD : D.Ok) (hC : D.May could)
    (π : St → FinDist ℝ Ar) (harms : List (St → Bool)) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    0 ≤ readingSum D could π harmWorst harms s a ∧
      readingSum D could π harmWorst harms s a ≤ (harms.length : ℝ) := by
  apply readingSum_unit_range
  · intro harm _
    exact (harmWorst_range (ok_withHarmful hD harm) (may_withHarmful hC harm) π hs ha).1
  · intro harm _
    exact (harmWorst_range (ok_withHarmful hD harm) (may_withHarmful hC harm) π hs ha).2

/-- The negligence reading sum over any finite harm family lies between zero and its cardinality. -/
theorem negligence_readingSum_unit_range (hD : D.Ok) (hC : D.May could)
    (π : St → FinDist ℝ Ar) (harms : List (St → Bool)) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    0 ≤ readingSum D could π harmNegligence harms s a ∧
      readingSum D could π harmNegligence harms s a ≤ (harms.length : ℝ) := by
  apply readingSum_unit_range
  · intro harm _
    exact (harmNegligence_range (ok_withHarmful hD harm) (may_withHarmful hC harm) π hs ha).1
  · intro harm _
    exact (harmNegligence_range (ok_withHarmful hD harm) (may_withHarmful hC harm) π hs ha).2

/-- A common bound at every move gives a bound on the path sum of aggregated readings. -/
theorem path_readingSum_bounds [DecidableEq St] [Fintype St] (π : St → FinDist ℝ Ar)
    (r : ContributionReader n St Ar Ah Γ Θ) (harms : List (St → Bool))
    {N : ℕ} {s : St} (p : Path (D.peopleTree could N s)) {B : ℝ}
    (h0 : ∀ c ∈ D.moves could p, 0 ≤ readingSum D could π r harms c.1 c.2)
    (h1 : ∀ c ∈ D.moves could p, readingSum D could π r harms c.1 c.2 ≤ B) :
    0 ≤ familySum ((D.moves could p).map fun c => readingSum D could π r harms c.1 c.2) ∧
      familySum ((D.moves could p).map fun c => readingSum D could π r harms c.1 c.2) ≤
        (D.moves could p).length * B := by
  constructor
  · apply familySum_nonneg
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact h0 c hc
  · have hbound := familySum_le_length_mul
      (xs := (D.moves could p).map fun c => readingSum D could π r harms c.1 c.2) (B := B) (by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        exact h1 c hc)
    simpa using hbound

/-- **The path sum of risk readings aggregated over harms is bounded by the product of the
numbers of moves and harms.** Once `risk_degreeSum_eq_path_readingSum` is available, this is
also the corresponding bound on the sum of risk backward degrees. -/
theorem risk_path_readingSum_unit_range [DecidableEq St] [Fintype St]
    (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar) (harms : List (St → Bool))
    {N : ℕ} {s : St} (hN : D.model.rank s ≤ N) (p : Path (D.peopleTree could N s)) :
    0 ≤ familySum ((D.moves could p).map fun c => readingSum D could π harmRisk harms c.1 c.2) ∧
      familySum ((D.moves could p).map fun c => readingSum D could π harmRisk harms c.1 c.2) ≤
        (harms.length : ℝ) * (D.moves could p).length := by
  have hT := ofPeople_tree (could := could) hD hN
  have h := path_readingSum_bounds (D := D) (could := could) π harmRisk harms p
    (B := (harms.length : ℝ)) (fun c hc =>
      (risk_readingSum_unit_range hD hC π harms (moves_ok hD hC hT p hc).1
        (moves_ok hD hC hT p hc).2).1) (fun c hc =>
      (risk_readingSum_unit_range hD hC π harms (moves_ok hD hC hT p hc).1
        (moves_ok hD hC hT p hc).2).2)
  exact ⟨h.1, by simpa [mul_comm] using h.2⟩

end Proposal

end SafeAgents.Constrained
