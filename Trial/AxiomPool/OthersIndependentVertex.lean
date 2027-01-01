import Trial.AxiomPool.OthersManyPlay

/-!
# The pure-profile vertex principle for independent one-move opponents

For an arbitrary finite one-move table, fixing the person's mixture makes the
expected payoff a mean over joint opponent profiles.  A product of independent
opponent laws is in particular a law on those profiles.  Consequently its
expectation is bounded below by the least pure-profile value.  Conversely,
every pure joint profile is itself a product of independent point laws.

This file proves both directions.  In particular, independence does not change
the person's greatest one-move guarantee: it is exactly `sureHidden M`, also
when the opponents have different finite action types.  No assumption about
the payoff table is needed.
-/

namespace SafeAgents.Others.IndependentVertex

open Finset

noncomputable section

variable {A : Type} [Fintype A] [Nonempty A]
variable {k : ℕ} {B : Fin k → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]

/-- Expected payoff under an own law and independent opponent laws. -/
noncomputable def expectation (M : A → (∀ i, B i) → ℝ) (x : A → ℝ)
    (y : ∀ i, B i → ℝ) : ℝ :=
  ∑ a, x a * ∑ r, ManyContest.piLot y r * M a r

/-- The independent law concentrated on one joint opponent profile. -/
noncomputable def pureOpponents (r : ∀ i, B i) : ∀ i, B i → ℝ := by
  classical
  exact fun i => Pi.single (r i) (1 : ℝ)

omit [∀ i, Nonempty (B i)] in
lemma pureOpponents_law (r : ∀ i, B i) : ∀ i, IsLaw (pureOpponents r i) := by
  classical
  intro i
  exact point_law (r i)

/-- The point mass at a joint profile, with classical equality hidden inside the
definition so theorem statements need no decidability assumption. -/
noncomputable def profilePoint (r s : ∀ i, B i) : ℝ := by
  classical
  exact if s = r then 1 else 0

omit [∀ i, Nonempty (B i)] in
/-- The product of the point laws at `r` is the point law at the profile `r`. -/
lemma piLot_pureOpponents (r s : ∀ i, B i) :
    ManyContest.piLot (pureOpponents r) s = profilePoint r s := by
  classical
  simp only [ManyContest.piLot, profilePoint]
  by_cases h : s = r
  · subst s
    simp [pureOpponents]
  · simp only [h, ↓reduceIte]
    have h' : ¬ ∀ i, s i = r i := by
      intro hr
      exact h (funext hr)
    push Not at h'
    obtain ⟨i, hi⟩ := h'
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [pureOpponents, hi]

omit [Nonempty A] [∀ i, Nonempty (B i)] in
/-- Against a pure joint opponent profile, independent expectation is `ownMix`. -/
lemma expectation_pure (M : A → (∀ i, B i) → ℝ) (x : A → ℝ) (r : ∀ i, B i) :
    expectation M x (pureOpponents r) = ownMix x M r := by
  classical
  simp [expectation, piLot_pureOpponents, profilePoint, ownMix]

omit [Nonempty A] [∀ i, Nonempty (B i)] in
/-- Swap the own-action and opponent-profile sums. -/
lemma expectation_eq_mean (M : A → (∀ i, B i) → ℝ) (x : A → ℝ)
    (y : ∀ i, B i → ℝ) :
    expectation M x y = ∑ r, ManyContest.piLot y r * ownMix x M r := by
  simp only [expectation, ownMix, mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [Nonempty A] [∀ i, Nonempty (B i)] in
/-- A lower bound at every pure joint profile persists under every independent
opponent product law. -/
lemma expectation_ge_of_pure_ge {M : A → (∀ i, B i) → ℝ} {x : A → ℝ} {v : ℝ}
    (y : ∀ i, B i → ℝ) (hy : ∀ i, IsLaw (y i))
    (h : ∀ r, v ≤ ownMix x M r) : v ≤ expectation M x y := by
  rw [expectation_eq_mean]
  exact le_mean (ManyContest.piLot_law y hy) h

omit [Nonempty A] [∀ i, Nonempty (B i)] in
/-- Restriction to pure joint profiles loses no lower bound, because those
profiles are independent point products. -/
lemma pure_ge_of_expectation_ge {M : A → (∀ i, B i) → ℝ} {x : A → ℝ} {v : ℝ}
    (h : ∀ y : ∀ i, B i → ℝ, (∀ i, IsLaw (y i)) → v ≤ expectation M x y)
    (r : ∀ i, B i) : v ≤ ownMix x M r := by
  have hr := h (pureOpponents r) (pureOpponents_law r)
  rwa [expectation_pure] at hr

omit [Nonempty A] [∀ i, Nonempty (B i)] in
/-- **Vertex principle, equivalence form.**  For a fixed own mixture, a value
is guaranteed against all independent opponent laws exactly when it is below
every pure joint-profile value. -/
lemma guarantee_iff_pure (M : A → (∀ i, B i) → ℝ) (x : A → ℝ) (v : ℝ) :
    (∀ y : ∀ i, B i → ℝ, (∀ i, IsLaw (y i)) → v ≤ expectation M x y) ↔
      ∀ r, v ≤ ownMix x M r := by
  constructor
  · exact pure_ge_of_expectation_ge
  · intro h y hy
    exact expectation_ge_of_pure_ge y hy h

omit [Nonempty A] in
/-- **Vertex principle, attainment form.**  Some pure joint profile minimizes
the expectation over all independent opponent mixtures. -/
lemma exists_pure_minimizer (M : A → (∀ i, B i) → ℝ) (x : A → ℝ) :
    ∃ r : ∀ i, B i, (∀ s, ownMix x M r ≤ ownMix x M s) ∧
      ∀ y : ∀ i, B i → ℝ, (∀ i, IsLaw (y i)) →
        expectation M x (pureOpponents r) ≤ expectation M x y := by
  classical
  obtain ⟨r, hr⟩ := Finite.exists_min (fun r : ∀ i, B i => ownMix x M r)
  refine ⟨r, hr, fun y hy => ?_⟩
  rw [expectation_pure, expectation_eq_mean]
  exact le_mean (ManyContest.piLot_law y hy) hr

/-- A value guaranteed by one own law against all independent opponent laws. -/
def Guaranteed (M : A → (∀ i, B i) → ℝ) (v : ℝ) : Prop :=
  ∃ x : A → ℝ, IsLaw x ∧
    ∀ y : ∀ i, B i → ℝ, (∀ i, IsLaw (y i)) → v ≤ expectation M x y

omit [Nonempty A] [∀ i, Nonempty (B i)] in
/-- Independent and pure-profile guarantees define exactly the same set. -/
lemma guaranteed_iff_pure (M : A → (∀ i, B i) → ℝ) (v : ℝ) :
    Guaranteed M v ↔ ∃ x : A → ℝ, IsLaw x ∧ ∀ r, v ≤ ownMix x M r := by
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, (guarantee_iff_pure M x v).1 h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, (guarantee_iff_pure M x v).2 h⟩

omit [Nonempty A] [∀ i, Nonempty (B i)] in
lemma guaranteed_set_eq (M : A → (∀ i, B i) → ℝ) :
    {v | Guaranteed M v} =
      {v | ∃ x : A → ℝ, IsLaw x ∧ ∀ r, v ≤ ownMix x M r} := by
  ext v
  exact guaranteed_iff_pure M v

/-- **The greatest independent guarantee is the ordinary table value.**  This
holds for every finite table and arbitrarily many dependent finite opponent
action types; no all-agree, majority, parity, or other payoff assumption is
used. -/
theorem independent_greatest_guarantee (M : A → (∀ i, B i) → ℝ) :
    IsGreatest {v | Guaranteed M v} (sureHidden M) := by
  rw [guaranteed_set_eq]
  exact sureHidden_isGreatest M

/-- Every independent guarantee is at most the ordinary table value. -/
lemma guaranteed_le_sureHidden {M : A → (∀ i, B i) → ℝ} {v : ℝ}
    (h : Guaranteed M v) : v ≤ sureHidden M :=
  (independent_greatest_guarantee M).2 h

/-- The ordinary table value is guaranteed against all independent opponents. -/
lemma sureHidden_guaranteed (M : A → (∀ i, B i) → ℝ) :
    Guaranteed M (sureHidden M) :=
  (independent_greatest_guarantee M).1

end
end SafeAgents.Others.IndependentVertex
