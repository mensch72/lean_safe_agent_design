import Trial.AxiomPool.OthersManyPlay

/-!
# Strict-majority tables with independent binary sides

There are `k` independent opponents and one distinguished side, all with two
actions.  The distinguished side wins exactly when its action is in a strict
majority of all `k + 1` actions.  This file computes the independent value for
an even number of sides.  The argument is a complement symmetry, not a
binomial-coefficient optimisation.
-/

namespace SafeAgents.Others.Majority

open Finset

/-- The number of `true` actions in an opponent profile. -/
def tally {k : ℕ} (r : Fin k → Bool) : ℕ :=
  (univ.filter fun i => r i = true).card

/-- Flip every action in a profile. -/
def complement {k : ℕ} (r : Fin k → Bool) : Fin k → Bool :=
  fun i => !(r i)

/-- The equivalence given by flipping every action. -/
def complementEquiv (k : ℕ) : (Fin k → Bool) ≃ (Fin k → Bool) where
  toFun := complement
  invFun := complement
  left_inv r := by
    funext i
    simp [complement]
  right_inv r := by
    funext i
    simp [complement]

/-- The strict-majority payoff to the distinguished side.  If its action is
`true`, there are `tally r + 1` true actions; if it is `false`, there are
`tally r` true actions. -/
noncomputable def strictTable (k : ℕ) (a : Bool) (r : Fin k → Bool) : ℝ :=
  if a then
    if 2 * (tally r + 1) > k + 1 then 1 else 0
  else
    if 2 * tally r < k + 1 then 1 else 0

/-- The product lot of independent opponent laws. -/
noncomputable def profileLot {k : ℕ} (q : Fin k → Bool → ℝ) (r : Fin k → Bool) : ℝ :=
  ∏ i, q i (r i)

/-- The expected payoff of a pure distinguished action. -/
noncomputable def pureMix (k : ℕ) (a : Bool) (q : Fin k → Bool → ℝ) : ℝ :=
  ∑ r, profileLot q r * strictTable k a r

/-- The expected payoff under an own law and independent opponent laws. -/
noncomputable def mix (k : ℕ) (x : Bool → ℝ) (q : Fin k → Bool → ℝ) : ℝ :=
  ∑ a, x a * ∑ r, profileLot q r * strictTable k a r

/-- The fair own law. -/
noncomputable def ownUniform : Bool → ℝ := fun _ => 1 / 2

/-- Every opponent uses the fair law. -/
noncomputable def uniformLaw (k : ℕ) : Fin k → Bool → ℝ := fun _ _ => 1 / 2

lemma tally_complement {k : ℕ} (r : Fin k → Bool) :
    tally (complement r) + tally r = k := by
  simpa [tally, complement, add_comm] using
    (Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin k)))
      (fun i => r i = true))

lemma profileLot_law {k : ℕ} {q : Fin k → Bool → ℝ}
    (hq : ∀ i, IsLaw (q i)) : IsLaw (profileLot q) := by
  change IsLaw (ManyContest.piLot q)
  exact ManyContest.piLot_law q hq

lemma ownUniform_law : IsLaw ownUniform := by
  refine ⟨fun _ => by norm_num [ownUniform], ?_⟩
  rw [Fintype.sum_bool]
  norm_num [ownUniform]

lemma uniformLaw_law (k : ℕ) (i : Fin k) : IsLaw (uniformLaw k i) := by
  refine ⟨fun _ => by norm_num [uniformLaw], ?_⟩
  rw [Fintype.sum_bool]
  norm_num [uniformLaw]

lemma profileLot_uniform {k : ℕ} (r : Fin k → Bool) :
    profileLot (uniformLaw k) r = (1 / 2 : ℝ) ^ k := by
  simp [profileLot, uniformLaw]

lemma mix_eq_sum_pure (k : ℕ) (x : Bool → ℝ) (q : Fin k → Bool → ℝ) :
    mix k x q = ∑ a, x a * pureMix k a q := by
  rfl

lemma mix_bool (k : ℕ) (x : Bool → ℝ) (q : Fin k → Bool → ℝ) :
    mix k x q = x true * pureMix k true q + x false * pureMix k false q := by
  rw [mix_eq_sum_pure, Fintype.sum_bool]

/-- With an odd number of opponents (hence an even total number of sides),
exactly one of the two distinguished actions is a strict majority. -/
lemma strictTable_add_even (m : ℕ) (r : Fin (2 * m + 1) → Bool) :
    strictTable (2 * m + 1) false r + strictTable (2 * m + 1) true r = 1 := by
  by_cases h0 : 2 * tally r < 2 * m + 1 + 1
  · have h1 : ¬2 * (tally r + 1) > 2 * m + 1 + 1 := by omega
    simp [strictTable, h0, h1]
  · have h1 : 2 * (tally r + 1) > 2 * m + 1 + 1 := by omega
    simp [strictTable, h0, h1]

/-- Flipping all opponent actions exchanges the two pure payoffs when the
total number of sides is even. -/
lemma strictTable_complement_even (m : ℕ) (r : Fin (2 * m + 1) → Bool) :
    strictTable (2 * m + 1) false (complement r) =
      strictTable (2 * m + 1) true r := by
  have h := tally_complement r
  by_cases h0 : 2 * tally (complement r) < 2 * m + 1 + 1
  · have h1 : 2 * (tally r + 1) > 2 * m + 1 + 1 := by omega
    simp [strictTable, h0, h1]
  · have h1 : ¬2 * (tally r + 1) > 2 * m + 1 + 1 := by omega
    simp [strictTable, h0, h1]

lemma pureMix_add_of_table_add {k : ℕ} {q : Fin k → Bool → ℝ}
    (hq : ∀ i, IsLaw (q i))
    (h : ∀ r, strictTable k false r + strictTable k true r = 1) :
    pureMix k false q + pureMix k true q = 1 := by
  rw [pureMix, pureMix, ← sum_add_distrib]
  calc
    (∑ r, (profileLot q r * strictTable k false r +
        profileLot q r * strictTable k true r)) =
        ∑ r, profileLot q r * (strictTable k false r + strictTable k true r) := by
      apply sum_congr rfl
      intro r _
      ring
    _ = ∑ r, profileLot q r := by
      apply sum_congr rfl
      intro r _
      rw [h r, mul_one]
    _ = 1 := (profileLot_law hq).2

lemma pureMix_add_even (m : ℕ) {q : Fin (2 * m + 1) → Bool → ℝ}
    (hq : ∀ i, IsLaw (q i)) :
    pureMix (2 * m + 1) false q + pureMix (2 * m + 1) true q = 1 :=
  pureMix_add_of_table_add hq (strictTable_add_even m)

lemma pureMix_uniform_even (m : ℕ) :
    pureMix (2 * m + 1) false (uniformLaw (2 * m + 1)) = 1 / 2 ∧
      pureMix (2 * m + 1) true (uniformLaw (2 * m + 1)) = 1 / 2 := by
  have hsum := pureMix_add_even m (fun i => uniformLaw_law (2 * m + 1) i)
  have hba : pureMix (2 * m + 1) true (uniformLaw (2 * m + 1)) =
      pureMix (2 * m + 1) false (uniformLaw (2 * m + 1)) := by
    simp only [pureMix, profileLot_uniform]
    apply Fintype.sum_equiv (complementEquiv (2 * m + 1))
    intro r
    simp only [complementEquiv, Equiv.coe_fn_mk]
    rw [strictTable_complement_even]
  constructor <;> linarith

/-- A constant opponent profile. -/
def constProfile (k : ℕ) (b : Bool) : Fin k → Bool := fun _ => b

/-- A point law on a binary action type. -/
noncomputable def pureLaw (b : Bool) : Bool → ℝ := Pi.single b 1

/-- Every opponent uses the same point law. -/
noncomputable def pureOpponents (k : ℕ) (b : Bool) : Fin k → Bool → ℝ :=
  fun _ => pureLaw b

lemma pureLaw_law (b : Bool) : IsLaw (pureLaw b) := by
  exact point_law b

lemma profileLot_pure {k : ℕ} (b : Bool) (r : Fin k → Bool) :
    profileLot (pureOpponents k b) r = if r = constProfile k b then 1 else 0 := by
  classical
  by_cases h : r = constProfile k b
  · subst r
    simp [profileLot, pureOpponents, pureLaw, constProfile]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ b := by
      by_contra hn
      apply h
      funext i
      by_contra hi
      exact hn ⟨i, hi⟩
    unfold profileLot
    apply Finset.prod_eq_zero (i := i) (mem_univ i)
    change pureLaw b (r i) = 0
    simp [pureLaw, hi]

lemma pureMix_pure (k : ℕ) (a b : Bool) :
    pureMix k a (pureOpponents k b) = strictTable k a (constProfile k b) := by
  classical
  unfold pureMix
  refine (Fintype.sum_eq_single (constProfile k b) ?_).trans ?_
  · intro r hr
    simp [profileLot_pure, hr]
  · simp [profileLot_pure]

lemma tally_constProfile_false (k : ℕ) :
    tally (constProfile k false) = 0 := by
  simp [tally, constProfile]

lemma tally_constProfile_true (k : ℕ) :
    tally (constProfile k true) = k := by
  simp [tally, constProfile]

lemma strictTable_false_false {k : ℕ} :
    strictTable k false (constProfile k false) = 1 := by
  have h0 : 2 * tally (constProfile k false) < k + 1 := by
    rw [tally_constProfile_false]
    omega
  simp [strictTable, h0]

lemma strictTable_true_false {k : ℕ} (hk : 1 ≤ k) :
    strictTable k true (constProfile k false) = 0 := by
  have h1 : ¬2 * (tally (constProfile k false) + 1) > k + 1 := by
    rw [tally_constProfile_false]
    omega
  simp [strictTable, h1]

lemma strictTable_false_true {k : ℕ} (hk : 1 ≤ k) :
    strictTable k false (constProfile k true) = 0 := by
  have h0 : ¬2 * tally (constProfile k true) < k + 1 := by
    rw [tally_constProfile_true]
    omega
  simp [strictTable, h0]

lemma strictTable_true_true {k : ℕ} :
    strictTable k true (constProfile k true) = 1 := by
  have h1 : 2 * (tally (constProfile k true) + 1) > k + 1 := by
    rw [tally_constProfile_true]
    omega
  simp [strictTable, h1]

lemma mix_pureOpponents_false {k : ℕ} (hk : 1 ≤ k) (x : Bool → ℝ) :
    mix k x (pureOpponents k false) = x false := by
  rw [mix_bool, pureMix_pure, pureMix_pure,
    strictTable_true_false hk, strictTable_false_false]
  ring

lemma mix_pureOpponents_true {k : ℕ} (hk : 1 ≤ k) (x : Bool → ℝ) :
    mix k x (pureOpponents k true) = x true := by
  rw [mix_bool, pureMix_pure, pureMix_pure,
    strictTable_true_true, strictTable_false_true hk]
  ring

lemma guarantee_le_half {k : ℕ} (hk : 1 ≤ k) {x : Bool → ℝ} (hx : IsLaw x)
    {v : ℝ} (h : ∀ q : Fin k → Bool → ℝ, (∀ i, IsLaw (q i)) → v ≤ mix k x q) :
    v ≤ 1 / 2 := by
  have h0 := h (pureOpponents k false) (fun _ => pureLaw_law false)
  have h1 := h (pureOpponents k true) (fun _ => pureLaw_law true)
  rw [mix_pureOpponents_false hk] at h0
  rw [mix_pureOpponents_true hk] at h1
  have hs := hx.2
  rw [Fintype.sum_bool] at hs
  linarith

lemma mix_ownUniform_even (m : ℕ) (q : Fin (2 * m + 1) → Bool → ℝ)
    (hq : ∀ i, IsLaw (q i)) :
    mix (2 * m + 1) ownUniform q = 1 / 2 := by
  rw [mix_bool]
  have h := pureMix_add_even m hq
  simp only [ownUniform]
  linarith

lemma mix_uniformLaw_even (m : ℕ) (x : Bool → ℝ) (hx : IsLaw x) :
    mix (2 * m + 1) x (uniformLaw (2 * m + 1)) = 1 / 2 := by
  rw [mix_bool]
  rcases pureMix_uniform_even m with ⟨hf, ht⟩
  rw [hf, ht]
  have hs := hx.2
  rw [Fintype.sum_bool] at hs
  linarith

/-- A saddle value for the strict-majority game with independent opponents. -/
def IsMajorityValue (k : ℕ) (v : ℝ) : Prop :=
  (∃ x : Bool → ℝ, IsLaw x ∧
    ∀ q : Fin k → Bool → ℝ, (∀ i, IsLaw (q i)) → v ≤ mix k x q) ∧
  (∃ q : Fin k → Bool → ℝ, (∀ i, IsLaw (q i)) ∧
    ∀ x : Bool → ℝ, IsLaw x → mix k x q ≤ v)

/-- For `2 * m + 2` total sides, the greatest independent guarantee is `1 / 2`. -/
theorem independent_greatest_guarantee_even (m : ℕ) :
    IsGreatest
      {v : ℝ | ∃ x : Bool → ℝ, IsLaw x ∧
        ∀ q : Fin (2 * m + 1) → Bool → ℝ, (∀ i, IsLaw (q i)) →
          v ≤ mix (2 * m + 1) x q}
      (1 / 2) := by
  refine ⟨⟨ownUniform, ownUniform_law, ?_⟩, ?_⟩
  · intro q hq
    rw [mix_ownUniform_even m q hq]
  · rintro v ⟨x, hx, h⟩
    exact guarantee_le_half (by omega) hx h

/-- For `2 * m + 2` total sides, the least independent prevention bound is
`1 / 2`, attained when every opponent is fair. -/
theorem independent_least_prevention_even (m : ℕ) :
    IsLeast
      {v : ℝ | ∃ q : Fin (2 * m + 1) → Bool → ℝ, (∀ i, IsLaw (q i)) ∧
        ∀ x : Bool → ℝ, IsLaw x → mix (2 * m + 1) x q ≤ v}
      (1 / 2) := by
  refine ⟨⟨uniformLaw (2 * m + 1), fun i => uniformLaw_law _ i, ?_⟩, ?_⟩
  · intro x hx
    rw [mix_uniformLaw_even m x hx]
  · rintro v ⟨q, hq, h⟩
    have hu := h ownUniform ownUniform_law
    rwa [mix_ownUniform_even m q hq] at hu

/-- Every even total number of sides has an independent strict-majority value. -/
theorem isMajorityValue_even (m : ℕ) :
    IsMajorityValue (2 * m + 1) (1 / 2) :=
  ⟨(independent_greatest_guarantee_even m).1,
    (independent_least_prevention_even m).1⟩

/-- The four-sided strict-majority game has exact independent value `1 / 2`. -/
theorem four_sided_strict_majority_value : IsMajorityValue 3 (1 / 2) := by
  simpa using isMajorityValue_even 1

/-- The four-sided greatest independent guarantee is exactly `1 / 2`. -/
theorem independent_greatest_guarantee_four :
    IsGreatest
      {v : ℝ | ∃ x : Bool → ℝ, IsLaw x ∧
        ∀ q : Fin 3 → Bool → ℝ, (∀ i, IsLaw (q i)) → v ≤ mix 3 x q}
      (1 / 2) := by
  simpa using independent_greatest_guarantee_even 1

/-- The four-sided least independent prevention bound is exactly `1 / 2`. -/
theorem independent_least_prevention_four :
    IsLeast
      {v : ℝ | ∃ q : Fin 3 → Bool → ℝ, (∀ i, IsLaw (q i)) ∧
        ∀ x : Bool → ℝ, IsLaw x → mix 3 x q ≤ v}
      (1 / 2) := by
  simpa using independent_least_prevention_even 1

end SafeAgents.Others.Majority
