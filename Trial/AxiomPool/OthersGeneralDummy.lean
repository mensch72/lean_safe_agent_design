import Trial.AxiomPool.OthersDummySides

/-!
# Arbitrary payoff-irrelevant sides in a finite one-move game

`OthersDummySides` proves invariance for the binary XOR projection table. This
file proves the general finite-table statement. The designated opponent has
action type `B`; each of `k` further opponents has its own finite action type
`D i`, and none of those further actions enters the payoff. Both independent
and correlated opponent values are exactly the value of the original table.
-/

namespace SafeAgents.Others.GeneralDummy

open Finset
open scoped BigOperators

noncomputable section

local instance (α : Type*) : DecidableEq α := Classical.decEq α

variable {A B : Type} [Fintype A] [Fintype B]
variable {k : ℕ} {D : Fin k → Type} [∀ i, Fintype (D i)]

/-- The joint action profile of the payoff-irrelevant sides. -/
abbrev Tail (D : Fin k → Type) := ∀ i, D i

/-- One local law for each payoff-irrelevant side. -/
abbrev TailLaws (D : Fin k → Type) := ∀ i, D i → ℝ

/-- The independent product law on dummy action profiles. -/
def tailLot (z : TailLaws D) (r : Tail D) : ℝ :=
  ManyContest.piLot z r

/-- A product of local laws is a law on the dummy profiles. -/
lemma tailLot_law (z : TailLaws D) (hz : ∀ i, IsLaw (z i)) :
    IsLaw (tailLot z) := by
  exact ManyContest.piLot_law z hz

/-- Summing out every dummy side gives total weight one. -/
lemma sum_tailLot (z : TailLaws D) (hz : ∀ i, IsLaw (z i)) :
    ∑ r : Tail D, tailLot z r = 1 :=
  (tailLot_law z hz).2

/-- Expectation in the original two-side table. -/
def baseMix (M : A → B → ℝ) (x : A → ℝ) (y : B → ℝ) : ℝ :=
  ∑ a, x a * ∑ b, y b * M a b

/-- Expectation after adjoining independent payoff-irrelevant opponents. -/
def extendedMix (M : A → B → ℝ) (x : A → ℝ) (y : B → ℝ)
    (z : TailLaws D) : ℝ :=
  ∑ a, x a * ∑ b, y b * ∑ r : Tail D, tailLot z r * M a b

/-- Write the base expectation as a mean over designated opponent actions. -/
lemma baseMix_eq_sum_own (M : A → B → ℝ) (x : A → ℝ) (y : B → ℝ) :
    baseMix M x y = ∑ b, y b * ownMix x M b := by
  simpa only [baseMix, ownMix, otherMix] using (mix_swap x y M).symm

/-- Write the base expectation as a mean over own actions. -/
lemma baseMix_eq_sum_other (M : A → B → ℝ) (x : A → ℝ) (y : B → ℝ) :
    baseMix M x y = ∑ a, x a * otherMix y M a := by
  rfl

/-- A pure designated opponent action recovers the corresponding column mean. -/
lemma baseMix_point_right (M : A → B → ℝ) (x : A → ℝ) (b : B) :
    baseMix M x (Pi.single b (1 : ℝ)) = ownMix x M b := by
  rw [baseMix_eq_sum_own]
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc])
    (fun hb => absurd (mem_univ b) hb), Pi.single_eq_same, one_mul]

/-- A pure own action recovers the corresponding row mean. -/
lemma baseMix_point_left (M : A → B → ℝ) (y : B → ℝ) (a : A) :
    baseMix M (Pi.single a (1 : ℝ)) y = otherMix y M a := by
  unfold baseMix otherMix
  rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc])
    (fun ha => absurd (mem_univ a) ha), Pi.single_eq_same, one_mul]

/-- **Independent dummy-side factorization.** The extended expectation is
literally the base expectation; no property of the payoff entries is needed. -/
lemma extendedMix_eq_baseMix (M : A → B → ℝ) (x : A → ℝ) (y : B → ℝ)
    (z : TailLaws D) (hz : ∀ i, IsLaw (z i)) :
    extendedMix (D := D) M x y z = baseMix M x y := by
  unfold extendedMix baseMix
  have h (a : A) (b : B) :
      (∑ r : Tail D, tailLot z r * M a b) = M a b := by
    rw [← Finset.sum_mul, sum_tailLot z hz, one_mul]
  simp_rw [h]

/-- A value guaranteed in the base game against every pure opponent action. -/
def BaseGuaranteed (M : A → B → ℝ) (v : ℝ) : Prop :=
  ∃ x : A → ℝ, IsLaw x ∧ ∀ b, v ≤ ownMix x M b

/-- A value guaranteed with arbitrary independent dummy opponents. -/
def Guaranteed (M : A → B → ℝ) (v : ℝ) : Prop :=
  ∃ x : A → ℝ, IsLaw x ∧ ∀ (y : B → ℝ), IsLaw y →
    ∀ z : TailLaws D, (∀ i, IsLaw (z i)) → v ≤ extendedMix M x y z

/-- A value imposed by a base opponent law on every pure own action. -/
def BasePrevented (M : A → B → ℝ) (v : ℝ) : Prop :=
  ∃ y : B → ℝ, IsLaw y ∧ ∀ a, otherMix y M a ≤ v

/-- A value imposed by independent designated and dummy opponent laws. -/
def Prevented (M : A → B → ℝ) (v : ℝ) : Prop :=
  ∃ (y : B → ℝ) (z : TailLaws D), IsLaw y ∧ (∀ i, IsLaw (z i)) ∧
    ∀ x : A → ℝ, IsLaw x → extendedMix M x y z ≤ v

/-- Choose a pure law on every dummy action type. -/
def pureTailLaws [∀ i, Nonempty (D i)] : TailLaws D :=
  fun i => Pi.single (Classical.choice (inferInstance : Nonempty (D i))) (1 : ℝ)

lemma pureTailLaws_law [∀ i, Nonempty (D i)] :
    ∀ i, IsLaw (pureTailLaws (D := D) i) := by
  intro i
  exact point_law _

/-- **Guarantee invariance.** Adjoining any finite number of nonempty dummy
action types changes neither the guaranteeing law nor the guaranteed value. -/
lemma guaranteed_iff_base [∀ i, Nonempty (D i)] (M : A → B → ℝ) (v : ℝ) :
    Guaranteed (D := D) M v ↔ BaseGuaranteed M v := by
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, fun b => ?_⟩
    have hh := h (Pi.single b (1 : ℝ)) (point_law b)
      (pureTailLaws (D := D)) (pureTailLaws_law (D := D))
    rwa [extendedMix_eq_baseMix M x _ _ (pureTailLaws_law (D := D)),
      baseMix_point_right] at hh
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, fun y hy z hz => ?_⟩
    rw [extendedMix_eq_baseMix M x y z hz, baseMix_eq_sum_own]
    exact le_mean hy h

/-- **Prevention invariance.** A designated opponent law prevents exactly the
same values after arbitrary independent dummy sides are adjoined. -/
lemma prevented_iff_base [∀ i, Nonempty (D i)] (M : A → B → ℝ) (v : ℝ) :
    Prevented (D := D) M v ↔ BasePrevented M v := by
  constructor
  · rintro ⟨y, z, hy, hz, h⟩
    refine ⟨y, hy, fun a => ?_⟩
    have hh := h (Pi.single a (1 : ℝ)) (point_law a)
    rwa [extendedMix_eq_baseMix M _ y z hz, baseMix_point_left] at hh
  · rintro ⟨y, hy, h⟩
    refine ⟨y, pureTailLaws (D := D), hy, pureTailLaws_law (D := D), ?_⟩
    intro x hx
    rw [extendedMix_eq_baseMix M x y _ (pureTailLaws_law (D := D)),
      baseMix_eq_sum_other]
    exact mean_le hx h

/-- A base saddle value. -/
def BaseValue (M : A → B → ℝ) (v : ℝ) : Prop :=
  BaseGuaranteed M v ∧ BasePrevented M v

/-- An independent saddle value after adjoining dummy sides. -/
def IndependentValue (M : A → B → ℝ) (v : ℝ) : Prop :=
  Guaranteed (D := D) M v ∧ Prevented (D := D) M v

/-- The complete independent saddle predicate is invariant. -/
lemma independentValue_iff_base [∀ i, Nonempty (D i)] (M : A → B → ℝ) (v : ℝ) :
    IndependentValue (D := D) M v ↔ BaseValue M v :=
  and_congr (guaranteed_iff_base M v) (prevented_iff_base M v)

/-- The original minimax value remains an independent saddle value. -/
theorem independent_value_sureHidden [Nonempty A] [Nonempty B]
    [∀ i, Nonempty (D i)] (M : A → B → ℝ) :
    IndependentValue (D := D) M (sureHidden M) := by
  apply (independentValue_iff_base M (sureHidden M)).2
  exact sureHidden_spec M

/-- Every independent saddle value after adding dummies equals the base value. -/
theorem independentValue_eq_sureHidden [Nonempty A] [Nonempty B]
    [∀ i, Nonempty (D i)] {M : A → B → ℝ} {v : ℝ}
    (h : IndependentValue (D := D) M v) : v = sureHidden M := by
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := (independentValue_iff_base M v).1 h
  exact le_antisymm (le_sureHidden hx h1) (sureHidden_le hy h2)

/-- **The greatest independent guarantee is unchanged by dummy sides.** -/
theorem independent_greatest_guarantee [Nonempty A] [Nonempty B]
    [∀ i, Nonempty (D i)] (M : A → B → ℝ) :
    IsGreatest {v : ℝ | Guaranteed (D := D) M v} (sureHidden M) := by
  refine ⟨(independent_value_sureHidden (D := D) M).1, ?_⟩
  rintro v hv
  obtain ⟨x, hx, h⟩ := (guaranteed_iff_base M v).1 hv
  exact le_sureHidden hx h

/-- **The least independent prevented value is unchanged by dummy sides.** -/
theorem independent_minimax_eq [Nonempty A] [Nonempty B]
    [∀ i, Nonempty (D i)] (M : A → B → ℝ) :
    IsLeast {v : ℝ | Prevented (D := D) M v} (sureHidden M) := by
  refine ⟨(independent_value_sureHidden (D := D) M).2, ?_⟩
  rintro v hv
  obtain ⟨y, hy, h⟩ := (prevented_iff_base M v).1 hv
  exact sureHidden_le hy h

/-! ## Arbitrarily correlated opponents -/

/-- The payoff table when all opponents, including the dummy sides, may
correlate their actions. -/
def jointTable (M : A → B → ℝ) (a : A) (p : B × Tail D) : ℝ :=
  M a p.1

/-- A product law on the designated action and the whole dummy profile. -/
def jointLaw (y : B → ℝ) (z : TailLaws D) (p : B × Tail D) : ℝ :=
  y p.1 * tailLot z p.2

lemma jointLaw_law (y : B → ℝ) (z : TailLaws D)
    (hy : IsLaw y) (hz : ∀ i, IsLaw (z i)) : IsLaw (jointLaw y z) := by
  refine ⟨?_, ?_⟩
  · intro p
    exact mul_nonneg (hy.1 p.1) ((tailLot_law z hz).1 p.2)
  · rw [Fintype.sum_prod_type]
    simp only [jointLaw]
    simp_rw [← Finset.mul_sum, sum_tailLot z hz, mul_one]
    exact hy.2

/-- A dummy coordinate does not change a column mean. -/
lemma ownMix_jointTable (M : A → B → ℝ) (x : A → ℝ) (p : B × Tail D) :
    ownMix x (jointTable (D := D) M) p = ownMix x M p.1 := by
  rfl

/-- Summing a product joint law over dummy profiles recovers the base row mean. -/
lemma otherMix_jointLaw (M : A → B → ℝ) (y : B → ℝ) (z : TailLaws D)
    (hz : ∀ i, IsLaw (z i)) (a : A) :
    otherMix (jointLaw y z) (jointTable (D := D) M) a = otherMix y M a := by
  unfold otherMix jointLaw jointTable
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro b _
  calc
    (∑ r : Tail D, (y b * tailLot z r) * M a b) =
        (y b * M a b) * ∑ r : Tail D, tailLot z r := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      ring
    _ = y b * M a b := by rw [sum_tailLot z hz, mul_one]

/-- **Correlated-value invariance.** Even when every opponent may correlate
with every other opponent, payoff-irrelevant actions do not change `sureHidden`. -/
theorem sureHidden_jointTable [Nonempty A] [Nonempty B]
    [∀ i, Nonempty (D i)] (M : A → B → ℝ) :
    sureHidden (jointTable (D := D) M) = sureHidden M := by
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := sureHidden_spec M
  refine sureHidden_eq hx (jointLaw_law y (pureTailLaws (D := D)) hy
    (pureTailLaws_law (D := D))) ?_ ?_
  · intro p
    rw [ownMix_jointTable]
    exact h1 p.1
  · intro a
    rw [otherMix_jointLaw M y _ (pureTailLaws_law (D := D)) a]
    exact h2 a

/-- All four invariance statements, with the same base value throughout. -/
theorem dummy_projection_main [Nonempty A] [Nonempty B]
    [∀ i, Nonempty (D i)] (M : A → B → ℝ) :
    IsGreatest {v : ℝ | Guaranteed (D := D) M v} (sureHidden M) ∧
      IsLeast {v : ℝ | Prevented (D := D) M v} (sureHidden M) ∧
      IndependentValue (D := D) M (sureHidden M) ∧
      sureHidden (jointTable (D := D) M) = sureHidden M :=
  ⟨independent_greatest_guarantee M, independent_minimax_eq M,
    independent_value_sureHidden M, sureHidden_jointTable M⟩

/-! ## A nontrivial three-dummy matching-pennies example -/

/-- The fair binary law gives every column of XOR mean one half. -/
lemma ownMix_uniform_xor (b : Bool) :
    ownMix DummySides.uniform DummySides.xorTable b = 1 / 2 := by
  cases b <;> norm_num [ownMix, DummySides.uniform, DummySides.xorTable,
    Fintype.sum_bool]

/-- The fair binary law gives every row of XOR mean one half. -/
lemma otherMix_uniform_xor (a : Bool) :
    otherMix DummySides.uniform DummySides.xorTable a = 1 / 2 := by
  cases a <;> norm_num [otherMix, DummySides.uniform, DummySides.xorTable,
    Fintype.sum_bool]

/-- The base matching-pennies value is one half. -/
lemma sureHidden_xorTable : sureHidden DummySides.xorTable = 1 / 2 := by
  refine sureHidden_eq DummySides.uniform_law DummySides.uniform_law ?_ ?_
  · intro b
    rw [ownMix_uniform_xor]
  · intro a
    rw [otherMix_uniform_xor]

/-- Three five-action dummy opponents preserve both the independent saddle and
the correlated value of matching pennies. -/
theorem matchingPennies_three_dummy_example :
    IndependentValue (D := fun _ : Fin 3 => Fin 5) DummySides.xorTable (1 / 2) ∧
      sureHidden (jointTable (D := fun _ : Fin 3 => Fin 5)
        DummySides.xorTable) = 1 / 2 := by
  have h := independent_value_sureHidden
    (D := fun _ : Fin 3 => Fin 5) DummySides.xorTable
  rw [sureHidden_xorTable] at h
  refine ⟨h, ?_⟩
  rw [sureHidden_jointTable, sureHidden_xorTable]

end
end SafeAgents.Others.GeneralDummy
