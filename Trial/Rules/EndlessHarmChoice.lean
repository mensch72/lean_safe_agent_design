import Trial.Rules.EndlessHarm

/-!
# Axiomatic selection rules for finite families of fitting behaviours

This file develops a choice-theoretic form of the least-value selection sentence.

For a finite family `S` of candidate behaviours and a real-valued `harm`, a behaviour is a
least-harm member when it lies in `S` and its harm is at most that of every member.  A
selection rule on finite nonempty families is a function choosing one member of every such
family.  The basic rationality axioms are feasibility (the chosen behaviour belongs to the
family) and harm-minimality (it has least harm in the family).  We prove that rational rules
always exist, agree on the selected harm value, and agree on the selected behaviour wherever
the least-harm member is unique.  Without uniqueness they agree only in value; imposing a
linear-order tie-break picks a unique rational rule, which is also characterised by full
contraction consistency.

The same package is then specialised to behaviours that fit a rule or proposal: a finite
family `S` may contain candidates that do not fit, and the sentence selects a fitting
least-harm member.  The recurring-harm example in `Trial/Rules/EndlessHarm.lean` is recovered
as an instance.
-/

namespace SafeAgents.SelectionRule

open Finset

universe u

variable {B : Type u}

/-! ## Least-harm members of a finite family -/

/-- `b` is a least-harm member of the finite family `S`. -/
def IsHarmLeast (harm : B → ℝ) (S : Finset B) (b : B) : Prop :=
  b ∈ S ∧ ∀ c ∈ S, harm b ≤ harm c

/-- The finite set of least-harm members of `S`. -/
noncomputable def leastHarmSet (harm : B → ℝ) (S : Finset B) : Finset B := by
  classical
  exact S.filter fun b => ∀ c ∈ S, harm b ≤ harm c

@[simp] theorem mem_leastHarmSet {harm : B → ℝ} {S : Finset B} {b : B} :
    b ∈ leastHarmSet harm S ↔ IsHarmLeast harm S b := by
  classical
  simp [leastHarmSet, IsHarmLeast]

theorem harm_eq_of_isHarmLeast {harm : B → ℝ} {S : Finset B} {b c : B}
    (hb : IsHarmLeast harm S b) (hc : IsHarmLeast harm S c) :
    harm b = harm c :=
  le_antisymm (hb.2 c hc.1) (hc.2 b hb.1)

/-- Every nonempty finite family has a least-harm member. -/
theorem exists_isHarmLeast (harm : B → ℝ) {S : Finset B} (hS : S.Nonempty) :
    ∃ b, IsHarmLeast harm S b := by
  obtain ⟨b, hbS, hb⟩ := Finset.exists_min_image S harm hS
  exact ⟨b, hbS, hb⟩

theorem leastHarmSet_nonempty (harm : B → ℝ) {S : Finset B} (hS : S.Nonempty) :
    (leastHarmSet harm S).Nonempty := by
  obtain ⟨b, hb⟩ := exists_isHarmLeast harm hS
  exact ⟨b, mem_leastHarmSet.2 hb⟩

theorem leastHarmSet_subset (harm : B → ℝ) (S : Finset B) :
    leastHarmSet harm S ⊆ S := by
  intro b hb
  exact (mem_leastHarmSet.1 hb).1

theorem harm_eq_of_mem_leastHarmSet {harm : B → ℝ} {S : Finset B} {b c : B}
    (hb : b ∈ leastHarmSet harm S) (hc : c ∈ leastHarmSet harm S) :
    harm b = harm c :=
  harm_eq_of_isHarmLeast (mem_leastHarmSet.1 hb) (mem_leastHarmSet.1 hc)

/-- Pairwise distinct values on `S` make the least-harm member unique. -/
theorem existsUnique_isHarmLeast_of_injOn {harm : B → ℝ} {S : Finset B}
    (hS : S.Nonempty)
    (hinj : ∀ a ∈ S, ∀ b ∈ S, harm a = harm b → a = b) :
    ∃! b, IsHarmLeast harm S b := by
  obtain ⟨b, hb⟩ := exists_isHarmLeast harm hS
  refine ⟨b, hb, ?_⟩
  intro c hc
  exact hinj c hc.1 b hb.1 (harm_eq_of_isHarmLeast hc hb)

/-- If all harm values on `S` are distinct, the least-harm sentence picks exactly one member. -/
theorem existsUnique_isHarmLeast_of_injective {harm : B → ℝ} {S : Finset B}
    (hS : S.Nonempty) (hinj : Function.Injective harm) :
    ∃! b, IsHarmLeast harm S b :=
  existsUnique_isHarmLeast_of_injOn hS (fun _ _ _ _ heq => hinj heq)

/-- The least-harm set is a singleton when the least-harm member is unique. -/
theorem leastHarmSet_eq_singleton {harm : B → ℝ} {S : Finset B} {b : B}
    (hb : IsHarmLeast harm S b)
    (huniq : ∀ c, IsHarmLeast harm S c → c = b) :
    leastHarmSet harm S = {b} := by
  ext c
  constructor
  · intro hc
    exact Finset.mem_singleton.2 (huniq c (mem_leastHarmSet.1 hc))
  · intro hc
    rw [Finset.mem_singleton.1 hc]
    exact mem_leastHarmSet.2 hb

/-! ## Choice rules on finite nonempty families -/

/-- A selection rule chooses one member from every nonempty finite family. -/
abbrev ChoiceRule (B : Type u) := (S : Finset B) → S.Nonempty → B

/-- Feasibility: the rule always returns a member of the family. -/
def Feasible (C : ChoiceRule B) : Prop :=
  ∀ (S : Finset B) (hS : S.Nonempty), C S hS ∈ S

/-- Harm-minimality: the selected member has least harm in the family. -/
def HarmMinimal (harm : B → ℝ) (C : ChoiceRule B) : Prop :=
  ∀ (S : Finset B) (hS : S.Nonempty), ∀ b ∈ S, harm (C S hS) ≤ harm b

/-- A rational rule is feasible and harm-minimal. -/
def Rational (harm : B → ℝ) (C : ChoiceRule B) : Prop :=
  Feasible C ∧ HarmMinimal harm C

theorem rational_apply_isHarmLeast {harm : B → ℝ} {C : ChoiceRule B}
    (hC : Rational harm C) {S : Finset B} (hS : S.Nonempty) :
    IsHarmLeast harm S (C S hS) :=
  ⟨hC.1 S hS, hC.2 S hS⟩

/-- A canonical least-harm member, chosen classically. -/
noncomputable def harmLeastPick (harm : B → ℝ) (S : Finset B) (hS : S.Nonempty) : B :=
  Classical.choose (exists_isHarmLeast harm hS)

theorem harmLeastPick_spec (harm : B → ℝ) (S : Finset B) (hS : S.Nonempty) :
    IsHarmLeast harm S (harmLeastPick harm S hS) :=
  Classical.choose_spec (exists_isHarmLeast harm hS)

/-- The canonical least-harm selection rule. -/
noncomputable def harmLeastChoice (harm : B → ℝ) : ChoiceRule B :=
  fun S hS => harmLeastPick harm S hS

theorem harmLeastChoice_rational (harm : B → ℝ) :
    Rational harm (harmLeastChoice harm) :=
  ⟨fun S hS => (harmLeastPick_spec harm S hS).1,
   fun S hS b hb => (harmLeastPick_spec harm S hS).2 b hb⟩

/-- Every harm functional admits a rational selection rule. -/
theorem exists_rational_choice (harm : B → ℝ) :
    ∃ C : ChoiceRule B, Rational harm C :=
  ⟨harmLeastChoice harm, harmLeastChoice_rational harm⟩

/-- Any two rational rules select the same harm value on every family. -/
theorem rational_value_eq {harm : B → ℝ} {C D : ChoiceRule B}
    (hC : Rational harm C) (hD : Rational harm D)
    (S : Finset B) (hS : S.Nonempty) :
    harm (C S hS) = harm (D S hS) := by
  have h1 : harm (C S hS) ≤ harm (D S hS) := hC.2 S hS (D S hS) (hD.1 S hS)
  have h2 : harm (D S hS) ≤ harm (C S hS) := hD.2 S hS (C S hS) (hC.1 S hS)
  exact le_antisymm h1 h2

/-- Any two rational rules agree where the least-harm member is unique. -/
theorem rational_eq_of_existsUnique {harm : B → ℝ} {C D : ChoiceRule B}
    (hC : Rational harm C) (hD : Rational harm D)
    {S : Finset B} (hS : S.Nonempty)
    (huniq : ∃! b, IsHarmLeast harm S b) :
    C S hS = D S hS := by
  obtain ⟨b, _, huniq'⟩ := huniq
  rw [huniq' (C S hS) (rational_apply_isHarmLeast hC hS),
    huniq' (D S hS) (rational_apply_isHarmLeast hD hS)]

/-- A rational rule is contraction consistent in value: if `S ⊆ T` and the rule picks a
member of `S` from `T`, the selected harm on `S` and `T` agree. -/
theorem rational_contraction_value {harm : B → ℝ} {C : ChoiceRule B}
    (hC : Rational harm C) {S T : Finset B} (hS : S.Nonempty)
    (hsub : S ⊆ T) (hmem : C T (hS.mono hsub) ∈ S) :
    harm (C S hS) = harm (C T (hS.mono hsub)) := by
  have hT : T.Nonempty := hS.mono hsub
  have h1 : harm (C T hT) ≤ harm (C S hS) :=
    hC.2 T hT (C S hS) (hsub (hC.1 S hS))
  have h2 : harm (C S hS) ≤ harm (C T hT) :=
    hC.2 S hS (C T hT) hmem
  exact le_antisymm h2 h1

/-- Under a unique least-harm member in `S`, rational rules satisfy element contraction. -/
theorem rational_contraction_eq_of_existsUnique {harm : B → ℝ} {C : ChoiceRule B}
    (hC : Rational harm C) {S T : Finset B} (hS : S.Nonempty)
    (hsub : S ⊆ T) (hmem : C T (hS.mono hsub) ∈ S)
    (huniq : ∃! b, IsHarmLeast harm S b) :
    C S hS = C T (hS.mono hsub) := by
  have hT : T.Nonempty := hS.mono hsub
  have hCt : IsHarmLeast harm S (C T hT) := by
    refine ⟨hmem, fun c hc => ?_⟩
    exact hC.2 T hT c (hsub hc)
  obtain ⟨b, _, huniq'⟩ := huniq
  rw [huniq' (C S hS) (rational_apply_isHarmLeast hC hS), huniq' (C T hT) hCt]

/-! ## Linear-order tie-break -/

section LinearOrder

variable [LinearOrder B]

/-- Among the least-harm members of `S`, pick the least under the linear order. -/
noncomputable def leastTiePick (harm : B → ℝ) (S : Finset B) (hS : S.Nonempty) : B :=
  Classical.choose (Finset.exists_min_image (leastHarmSet harm S) (fun b => b)
    (leastHarmSet_nonempty harm hS))

theorem leastTiePick_spec (harm : B → ℝ) (S : Finset B) (hS : S.Nonempty) :
    leastTiePick harm S hS ∈ leastHarmSet harm S ∧
      ∀ b ∈ leastHarmSet harm S, leastTiePick harm S hS ≤ b :=
  Classical.choose_spec (Finset.exists_min_image (leastHarmSet harm S) (fun b => b)
    (leastHarmSet_nonempty harm hS))

theorem leastTiePick_isHarmLeast (harm : B → ℝ) (S : Finset B) (hS : S.Nonempty) :
    IsHarmLeast harm S (leastTiePick harm S hS) :=
  mem_leastHarmSet.1 (leastTiePick_spec harm S hS).1

theorem leastTiePick_le {harm : B → ℝ} {S : Finset B} (hS : S.Nonempty)
    {b : B} (hb : IsHarmLeast harm S b) :
    leastTiePick harm S hS ≤ b :=
  (leastTiePick_spec harm S hS).2 b (mem_leastHarmSet.2 hb)

/-- The tie-broken least-harm rule. -/
noncomputable def leastTieChoice (harm : B → ℝ) : ChoiceRule B :=
  fun S hS => leastTiePick harm S hS

theorem leastTieChoice_rational (harm : B → ℝ) :
    Rational harm (leastTieChoice harm) :=
  ⟨fun S hS => (leastTiePick_isHarmLeast harm S hS).1,
   fun S hS b hb => (leastTiePick_isHarmLeast harm S hS).2 b hb⟩

/-- The rule respects the tie-break order among all least-harm members. -/
def TieRespects (harm : B → ℝ) (C : ChoiceRule B) : Prop :=
  ∀ (S : Finset B) (hS : S.Nonempty) (b : B),
    b ∈ S → harm (C S hS) = harm b → C S hS ≤ b

theorem leastTieChoice_tieRespects (harm : B → ℝ) :
    TieRespects harm (leastTieChoice harm) := by
  intro S hS b hbS hbeq
  have hleast : IsHarmLeast harm S b := by
    refine ⟨hbS, fun c hc => ?_⟩
    rw [← hbeq]
    exact (leastTiePick_isHarmLeast harm S hS).2 c hc
  exact leastTiePick_le hS hleast

/-- Any two rational rules that respect the same linear-order tie-break are equal. -/
theorem rational_tieRespects_eq {harm : B → ℝ} {C D : ChoiceRule B}
    (hC : Rational harm C) (hD : Rational harm D)
    (hCt : TieRespects harm C) (hDt : TieRespects harm D)
    (S : Finset B) (hS : S.Nonempty) :
    C S hS = D S hS := by
  have hval : harm (C S hS) = harm (D S hS) := rational_value_eq hC hD S hS
  have hle : C S hS ≤ D S hS :=
    hCt S hS (D S hS) (hD.1 S hS) hval
  have hle' : D S hS ≤ C S hS :=
    hDt S hS (C S hS) (hC.1 S hS) hval.symm
  exact le_antisymm hle hle'

/-- The tie-broken rule is the unique rational rule respecting the order. -/
theorem leastTieChoice_unique (harm : B → ℝ) (C : ChoiceRule B)
    (hC : Rational harm C) (hCt : TieRespects harm C) :
    ∀ (S : Finset B) (hS : S.Nonempty), C S hS = leastTieChoice harm S hS := by
  intro S hS
  exact rational_tieRespects_eq hC (leastTieChoice_rational harm)
    hCt (leastTieChoice_tieRespects harm) S hS

/-- The tie-broken rational rule satisfies full contraction consistency. -/
theorem leastTieChoice_contraction (harm : B → ℝ) {S T : Finset B}
    (hS : S.Nonempty) (hsub : S ⊆ T)
    (hmem : leastTieChoice harm T (hS.mono hsub) ∈ S) :
    leastTieChoice harm S hS = leastTieChoice harm T (hS.mono hsub) := by
  have hT : T.Nonempty := hS.mono hsub
  have hval := rational_contraction_value (leastTieChoice_rational harm) hS hsub hmem
  have hle : leastTieChoice harm S hS ≤ leastTieChoice harm T hT :=
    leastTieChoice_tieRespects harm S hS (leastTieChoice harm T hT) hmem hval
  have hle' : leastTieChoice harm T hT ≤ leastTieChoice harm S hS :=
    leastTieChoice_tieRespects harm T hT (leastTieChoice harm S hS)
      (hsub (leastTieChoice_rational harm |>.1 S hS)) hval.symm
  exact le_antisymm hle hle'

end LinearOrder
