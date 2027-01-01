import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Trial.AxiomPool.OthersAtOnce

/-!
# Correlated and independent opponents with arbitrarily many binary sides

The table `hiddenTable k` has one distinguished binary action and `k` binary
opponent actions.  Its payoff is zero exactly when all `k + 1` actions agree.
A correlated opponent can randomize between the two unanimous profiles; an
independent opponent is a product law `apart q`.  We compute both readings and
show that they separate as soon as there are at least two opponents.
-/

namespace SafeAgents.Others.CorrelatedMany

open Finset

/-- The action profile of `k` binary opponents. -/
abbrev Profile (k : ℕ) := Fin k → Bool

/-- The unanimous opponent profile. -/
def unanimous (k : ℕ) (b : Bool) : Profile k := fun _ => b

/-- The all-agree hidden table: zero on unanimity, one otherwise. -/
noncomputable def hiddenTable (k : ℕ) (a : Bool) (r : Profile k) : ℝ :=
  if (∀ i, r i = a) then 0 else 1

/-- The uniform law on the two distinguished actions. -/
noncomputable def halfLaw : Bool → ℝ := fun _ => 1 / 2

lemma halfLaw_law : IsLaw halfLaw := by
  refine ⟨fun _ => by norm_num [halfLaw], ?_⟩
  norm_num [halfLaw, Fintype.sum_bool]

/-- A law supported with equal weight at two points of a finite type. -/
noncomputable def halfPoints {α : Type} [Fintype α] [DecidableEq α] (a b : α) : α → ℝ :=
  fun x => (1 / 2 : ℝ) * (Pi.single a (1 : ℝ) : α → ℝ) x +
    (1 / 2 : ℝ) * (Pi.single b (1 : ℝ) : α → ℝ) x

/-- Summing a point mass against a function selects its value. -/
lemma point_sum {α : Type} [Fintype α] [DecidableEq α] (a : α) (f : α → ℝ) :
    ∑ x : α, (Pi.single a (1 : ℝ) : α → ℝ) x * f x = f a := by
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (mem_univ a) h

/-- Summing the equal two-point law against a function. -/
lemma halfPoints_sum {α : Type} [Fintype α] [DecidableEq α] (a b : α) (f : α → ℝ) :
    ∑ x : α, halfPoints a b x * f x = (1 / 2 : ℝ) * f a + (1 / 2 : ℝ) * f b := by
  calc
    ∑ x : α, halfPoints a b x * f x =
        ∑ x : α, ((1 / 2 : ℝ) * ((Pi.single a (1 : ℝ) : α → ℝ) x * f x) +
          (1 / 2 : ℝ) * ((Pi.single b (1 : ℝ) : α → ℝ) x * f x)) := by
      refine sum_congr rfl fun x _ => by simp only [halfPoints]; ring
    _ = (1 / 2 : ℝ) * ∑ x : α, (Pi.single a (1 : ℝ) : α → ℝ) x * f x +
          (1 / 2 : ℝ) * ∑ x : α, (Pi.single b (1 : ℝ) : α → ℝ) x * f x := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ = (1 / 2 : ℝ) * f a + (1 / 2 : ℝ) * f b := by rw [point_sum, point_sum]

lemma halfPoints_law {α : Type} [Fintype α] [DecidableEq α] (a b : α) :
    IsLaw (halfPoints a b) := by
  refine ⟨fun x => ?_, ?_⟩
  · unfold halfPoints
    exact add_nonneg
      (mul_nonneg (by norm_num) ((point_law a).1 x))
      (mul_nonneg (by norm_num) ((point_law b).1 x))
  · have h := halfPoints_sum a b (fun _ => (1 : ℝ))
    norm_num at h
    exact h

/-- The correlated law putting half its mass on each unanimous profile. -/
noncomputable def correlatedLaw (k : ℕ) : Profile k → ℝ :=
  halfPoints (unanimous k false) (unanimous k true)

lemma correlatedLaw_law (k : ℕ) : IsLaw (correlatedLaw k) := by
  exact halfPoints_law _ _

lemma all_eq_unanimous_iff {k : ℕ} (a : Bool) (r : Profile k) :
    (∀ i, r i = a) ↔ r = unanimous k a := by
  constructor
  · intro h
    funext i
    exact h i
  · intro h i
    rw [h]
    rfl

lemma hiddenTable_eq_one_sub {k : ℕ} (a : Bool) (r : Profile k) :
    hiddenTable k a r = 1 - (if (∀ i, r i = a) then (1 : ℝ) else 0) := by
  unfold hiddenTable
  split_ifs <;> norm_num

/-- The expected payoff of a pure distinguished action under independent opponents. -/
lemma independent_pure {k : ℕ} (q : Fin k → Bool → ℝ) (hq : ∀ i, IsLaw (q i))
    (a : Bool) :
    otherMix (apart q) (hiddenTable k) a = 1 - ∏ i, q i a := by
  unfold otherMix
  simp_rw [hiddenTable_eq_one_sub, mul_sub, mul_one, sum_sub_distrib]
  rw [(apart_law hq).2]
  congr 1
  rw [Finset.sum_eq_single (unanimous k a)]
  · simp [apart, unanimous]
  · intro r _ hr
    have hnot : ¬ (∀ i, r i = a) := by
      intro h
      exact hr ((all_eq_unanimous_iff a r).mp h)
    simp [hnot]
  · intro h
    exact absurd (mem_univ _) h

/-- For a nonempty index type, a unanimous profile agrees with `a` exactly
when its common vote is `a`. -/
lemma unanimous_agree_iff {k : ℕ} (hk : 0 < k) (a b : Bool) :
    (∀ i, (unanimous k b) i = a) ↔ b = a := by
  constructor
  · intro h
    simpa [unanimous] using h ⟨0, hk⟩
  · intro h i
    simp [unanimous, h]

lemma hiddenTable_unanimous {k : ℕ} (hk : 0 < k) (a b : Bool) :
    hiddenTable k a (unanimous k b) = if b = a then 0 else 1 := by
  by_cases h : b = a
  · subst b
    simp [hiddenTable, unanimous]
  · have h' : ¬ (∀ i, (unanimous k b) i = a) := by
      intro hall
      exact h ((unanimous_agree_iff hk a b).mp hall)
    simp [hiddenTable, h, h']

/-- The correlated unanimous law holds every pure distinguished action to
exactly one half (when there is at least one opponent). -/
lemma correlated_otherMix {k : ℕ} (hk : 0 < k) (a : Bool) :
    otherMix (correlatedLaw k) (hiddenTable k) a = 1 / 2 := by
  unfold otherMix correlatedLaw
  rw [halfPoints_sum]
  rw [hiddenTable_unanimous hk, hiddenTable_unanimous hk]
  cases a <;> norm_num

lemma hiddenTable_eq_zero_of_all {k : ℕ} {a : Bool} {r : Profile k}
    (h : ∀ i, r i = a) : hiddenTable k a r = 0 := by
  simp [hiddenTable, h]

lemma hiddenTable_eq_one_of_not_all {k : ℕ} {a : Bool} {r : Profile k}
    (h : ¬ (∀ i, r i = a)) : hiddenTable k a r = 1 := by
  simp [hiddenTable, h]

/-- The uniform distinguished law guarantees one half against every joint
opponent profile. -/
lemma half_guarantees {k : ℕ} (hk : 0 < k) (r : Profile k) :
    (1 / 2 : ℝ) ≤ ownMix halfLaw (hiddenTable k) r := by
  unfold ownMix halfLaw
  rw [Fintype.sum_bool]
  by_cases hf : ∀ i, r i = false
  · by_cases ht : ∀ i, r i = true
    · let i : Fin k := ⟨0, hk⟩
      have e : false = true := (hf i).symm.trans (ht i)
      norm_num at e
    · rw [hiddenTable_eq_one_of_not_all ht, hiddenTable_eq_zero_of_all hf] <;> norm_num
  · by_cases ht : ∀ i, r i = true
    · rw [hiddenTable_eq_zero_of_all ht, hiddenTable_eq_one_of_not_all hf] <;> norm_num
    · rw [hiddenTable_eq_one_of_not_all ht, hiddenTable_eq_one_of_not_all hf] <;> norm_num

/-- With a correlated joint opponent, the all-agree table has the ordinary
two-sided value one half for every positive number of opponents. -/
theorem correlated_sureHidden_eq_half {k : ℕ} (hk : 0 < k) :
    sureHidden (hiddenTable k) = 1 / 2 := by
  refine sureHidden_eq (M := hiddenTable k) halfLaw_law (correlatedLaw_law k) ?_ ?_
  · intro r
    exact half_guarantees hk r
  · intro a
    rw [correlated_otherMix hk a]

/-- The two Boolean weights of a law sum to one, in the order used by
`Fintype.sum_bool`. -/
lemma law_bool_sum {q : Bool → ℝ} (hq : IsLaw q) : q true + q false = 1 := by
  simpa only [Fintype.sum_bool] using hq.2

lemma law_bool_mul_le_quarter {q : Bool → ℝ} (hq : IsLaw q) :
    q false * q true ≤ 1 / 4 := by
  have h := law_bool_sum hq
  nlinarith [sq_nonneg (q false - q true), hq.1 false, hq.1 true]

/-- The product of the two unanimous-profile probabilities is at most
`(1/4)^k` for independent Boolean laws. -/
lemma product_mul_product_le {k : ℕ} (q : Fin k → Bool → ℝ)
    (hq : ∀ i, IsLaw (q i)) :
    (∏ i, q i false) * (∏ i, q i true) ≤ (1 / 4 : ℝ) ^ k := by
  rw [← Finset.prod_mul_distrib]
  have hx : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ q i false * q i true := by
    intro i _
    exact mul_nonneg ((hq i).1 false) ((hq i).1 true)
  have hy : ∀ i ∈ (Finset.univ : Finset (Fin k)), q i false * q i true ≤ 1 / 4 := by
    intro i _
    exact law_bool_mul_le_quarter (hq i)
  calc
    ∏ i, (q i false * q i true) ≤ ∏ _i : Fin k, (1 / 4 : ℝ) :=
      Finset.prod_le_prod₀ hx hy
    _ = (1 / 4 : ℝ) ^ k := by simp

/-- At least one of the two unanimous-profile probabilities is at most
`(1/2)^k`. -/
lemma exists_product_le_half_pow {k : ℕ} (q : Fin k → Bool → ℝ)
    (hq : ∀ i, IsLaw (q i)) :
    (∏ i, q i false) ≤ (1 / 2 : ℝ) ^ k ∨
      (∏ i, q i true) ≤ (1 / 2 : ℝ) ^ k := by
  have hprod := product_mul_product_le q hq
  have hsquare : (1 / 4 : ℝ) ^ k =
      ((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) ^ k) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num, mul_pow]
  rw [hsquare] at hprod
  have hA : 0 ≤ ∏ i, q i false :=
    Finset.prod_nonneg fun i _ => (hq i).1 false
  have hB : 0 ≤ ∏ i, q i true :=
    Finset.prod_nonneg fun i _ => (hq i).1 true
  have hc : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) _
  by_cases hA' : (∏ i, q i false) ≤ (1 / 2 : ℝ) ^ k
  · exact Or.inl hA'
  · right
    by_contra hB'
    have hAlt : (1 / 2 : ℝ) ^ k < ∏ i, q i false := lt_of_not_ge hA'
    have hBlt : (1 / 2 : ℝ) ^ k < ∏ i, q i true := lt_of_not_ge hB'
    have hpos : 0 < ((∏ i, q i false) - (1 / 2 : ℝ) ^ k) *
        ((∏ i, q i true) - (1 / 2 : ℝ) ^ k) :=
      mul_pos (sub_pos.mpr hAlt) (sub_pos.mpr hBlt)
    have hcA : 0 ≤ (1 / 2 : ℝ) ^ k * ((∏ i, q i false) - (1 / 2 : ℝ) ^ k) :=
      mul_nonneg hc (sub_nonneg.mpr hAlt.le)
    have hcB : 0 ≤ (1 / 2 : ℝ) ^ k * ((∏ i, q i true) - (1 / 2 : ℝ) ^ k) :=
      mul_nonneg hc (sub_nonneg.mpr hBlt.le)
    nlinarith

/-- Every independent opponent profile leaves a pure reply worth at least
`1 - (1/2)^k`. -/
lemma independent_response {k : ℕ} (q : Fin k → Bool → ℝ)
    (hq : ∀ i, IsLaw (q i)) :
    ∃ a : Bool, 1 - (1 / 2 : ℝ) ^ k ≤ otherMix (apart q) (hiddenTable k) a := by
  rcases exists_product_le_half_pow q hq with h | h
  · refine ⟨false, ?_⟩
    rw [independent_pure q hq]
    linarith
  · refine ⟨true, ?_⟩
    rw [independent_pure q hq]
    linarith

/-- The fair independent law on every opponent coordinate. -/
noncomputable def fairLaws (k : ℕ) : Fin k → Bool → ℝ := fun _ _ => 1 / 2

lemma fairLaws_law (k : ℕ) : ∀ i, IsLaw (fairLaws k i) := by
  intro i
  exact halfLaw_law

lemma fairLaws_product (k : ℕ) (a : Bool) :
    ∏ i, fairLaws k i a = (1 / 2 : ℝ) ^ k := by
  simp [fairLaws]

/-- Against fair independent opponents, every own law has exactly the
independent dual value. -/
lemma fair_independent_mix {k : ℕ} (x : Bool → ℝ) (hx : IsLaw x) :
    ∑ a, x a * otherMix (apart (fairLaws k)) (hiddenTable k) a =
      1 - (1 / 2 : ℝ) ^ k := by
  rw [Fintype.sum_bool]
  have ht := independent_pure (fairLaws k) (fairLaws_law k) true
  have hf := independent_pure (fairLaws k) (fairLaws_law k) false
  rw [ht, hf]
  simp only [fairLaws_product]
  have hsum : x true + x false = 1 := by
    simpa only [Fintype.sum_bool] using hx.2
  rw [← add_mul, hsum, one_mul]

/-- The exact independent dual value: every product law permits a pure reply
at least `1 - (1/2)^k`, and fair independent laws attain that bound for every
own mixture. -/
theorem independent_minimax_eq (k : ℕ) :
    (∀ q : Fin k → Bool → ℝ, (∀ i, IsLaw (q i)) →
      ∃ a : Bool, 1 - (1 / 2 : ℝ) ^ k ≤ otherMix (apart q) (hiddenTable k) a) ∧
    (∃ q : Fin k → Bool → ℝ, (∀ i, IsLaw (q i)) ∧
      ∀ x : Bool → ℝ, IsLaw x →
        ∑ a, x a * otherMix (apart q) (hiddenTable k) a = 1 - (1 / 2 : ℝ) ^ k) := by
  constructor
  · intro q hq
    exact independent_response q hq
  · refine ⟨fairLaws k, fairLaws_law k, ?_⟩
    intro x hx
    exact fair_independent_mix x hx

end SafeAgents.Others.CorrelatedMany
