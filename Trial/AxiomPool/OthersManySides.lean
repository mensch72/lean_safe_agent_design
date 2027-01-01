import Trial.AxiomPool.OthersPlay
import Trial.AxiomPool.OthersCorrelatedMany

/-!
# Many independent sides in one move

This file generalises `Trial/AxiomPool/OthersThreeSides.lean` and
`Trial/AxiomPool/OthersFourSides.lean` from two/three opponents to an arbitrary
finite number `k` of independent binary opponents on the all-agree table.

The table `agreeTable a b` is `0` when the own action `a : Bool` and every
opponent action `b i : Bool` agree, and `1` otherwise.  Opponent `i` uses a law
`p i : Bool → ℝ`; the independent product law on profiles is `prodLaw p`, and
`mixK x p` is the expected payoff when the own law is `x`.

Main results (with `k` opponents, `k ≥ 2`):

* `independent_greatest_guarantee`: the greatest guarantee of one own law
  against all independent opponent tuples is `1/2`;
* `independent_minimax_eq_one_sub_half_pow`: the independent dual bound is
  `1 - (1/2)^k` (that is, `1 - 2^{-k}`);
* `no_independent_prevention`: no product of `k` independent laws holds every
  pure own reply to the correlated value `1/2`;
* `sureHidden_jointTable_eq_half`: if the opponents may correlate jointly, the
  two-sided value `sureHidden (jointTable k)` is again `1/2`;
* `no_many_sided_value`: consequently there is no independent-lot saddle value.

The key arithmetic is
`(∏ p_i(false)) * (∏ p_i(true)) = ∏ (p_i(false) * p_i(true)) ≤ (1/4)^k`,
so `min (∏ p_i(false)) (∏ p_i(true)) ≤ (1/2)^k`.
-/

namespace SafeAgents.Others.ManySides

open Finset

/-- The fair coin on `Bool`. -/
noncomputable def fairCoin : Bool → ℝ := fun _ => 1 / 2

lemma fairCoin_law : IsLaw fairCoin := by
  refine ⟨fun _ => by norm_num [fairCoin], ?_⟩
  norm_num [fairCoin, Fintype.sum_bool]

/-- A law on `Bool` has entries at most `1`. -/
lemma law_le_one {p : Bool → ℝ} (hp : IsLaw p) (b : Bool) : p b ≤ 1 := by
  have hsum : p true + p false = 1 := by simpa using hp.2
  have ht := hp.1 true
  have hf := hp.1 false
  cases b <;> simp <;> linarith

/-- The all-agree table on `Bool × (Fin k → Bool)`: `0` on unanimous profiles
and `1` otherwise. -/
noncomputable def agreeTable {k : ℕ} (a : Bool) (b : Fin k → Bool) : ℝ :=
  if (∀ i, b i = a) then 0 else 1

/-- The product law on opponent profiles induced by independent laws `p i`. -/
noncomputable def prodLaw {k : ℕ} (p : Fin k → Bool → ℝ) : (Fin k → Bool) → ℝ :=
  fun b => ∏ i, p i (b i)

/-- Expected payoff of own law `x` against independent opponent laws `p`. -/
noncomputable def mixK {k : ℕ} (x : Bool → ℝ) (p : Fin k → Bool → ℝ) : ℝ :=
  ∑ a : Bool, x a * ∑ b : Fin k → Bool, prodLaw p b * agreeTable a b

/-- The same table viewed as a two-sided table with the whole profile of
opponents as the single opponent action. -/
noncomputable def jointTable (k : ℕ) : Bool → (Fin k → Bool) → ℝ :=
  fun a b => agreeTable (k := k) a b

/-- The constant profile with value `a`. -/
def constProfile (k : ℕ) (a : Bool) : Fin k → Bool := fun _ => a

/-- The all-false opponent profile. -/
def allFalseProfile (k : ℕ) : Fin k → Bool := fun _ => false

/-- The all-true opponent profile. -/
def allTrueProfile (k : ℕ) : Fin k → Bool := fun _ => true

lemma allFalseProfile_ne_allTrueProfile {k : ℕ} (hk : 0 < k) :
    allFalseProfile k ≠ allTrueProfile k := by
  intro h
  have := congrFun h (⟨0, hk⟩ : Fin k)
  simp [allFalseProfile, allTrueProfile] at this

lemma agreeTable_eq_indicator {k : ℕ} (a : Bool) (b : Fin k → Bool) :
    agreeTable (k := k) a b = if b = constProfile k a then 0 else 1 := by
  unfold agreeTable constProfile
  have h : (∀ i, b i = a) ↔ b = (fun _ : Fin k => a) := by
    constructor
    · intro h; funext i; exact h i
    · intro h i; exact congrFun h i
  simp only [h]

/-! ## Multiplicative facts and law arithmetic -/

lemma prodLaw_law {k : ℕ} {p : Fin k → Bool → ℝ} (hp : ∀ i, IsLaw (p i)) :
    IsLaw (prodLaw p) := by
  refine ⟨fun b => ?_, ?_⟩
  · exact Finset.prod_nonneg fun i _ => (hp i).1 (b i)
  · unfold prodLaw
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (hp i).2

lemma prodLaw_constProfile {k : ℕ} (p : Fin k → Bool → ℝ) (a : Bool) :
    prodLaw p (constProfile k a) = ∏ i, p i a := by
  rfl

lemma prodLaw_allFalse {k : ℕ} (p : Fin k → Bool → ℝ) :
    prodLaw p (allFalseProfile k) = ∏ i, p i false := by
  rfl

lemma prodLaw_allTrue {k : ℕ} (p : Fin k → Bool → ℝ) :
    prodLaw p (allTrueProfile k) = ∏ i, p i true := by
  rfl

/-- A law on `Bool` has opposite-action product at most `1/4`. -/
lemma bool_law_mul_le_quarter {p : Bool → ℝ} (hp : IsLaw p) :
    p false * p true ≤ (1 / 4 : ℝ) := by
  have hsum : p true + p false = 1 := by simpa using hp.2
  nlinarith [sq_nonneg (p false - p true), hp.1 false, hp.1 true, hsum]

/-- `(∏ p_i(false)) * (∏ p_i(true)) ≤ (1/4)^k`. -/
lemma prod_mul_prod_le_quarter_pow {k : ℕ} {p : Fin k → Bool → ℝ}
    (hp : ∀ i, IsLaw (p i)) :
    (∏ i, p i false) * (∏ i, p i true) ≤ (1 / 4 : ℝ) ^ k := by
  have hmul : (∏ i, p i false) * (∏ i, p i true) =
      ∏ i : Fin k, p i false * p i true := by
    rw [Finset.prod_mul_distrib]
  rw [hmul]
  calc
    ∏ i : Fin k, p i false * p i true ≤ ∏ _i : Fin k, (1 / 4 : ℝ) := by
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro i _
        exact mul_nonneg ((hp i).1 false) ((hp i).1 true)
      · intro i _
        exact bool_law_mul_le_quarter (hp i)
    _ = (1 / 4 : ℝ) ^ k := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The key bound `min (∏ p_i(false)) (∏ p_i(true)) ≤ 2^{-k}`. -/
lemma min_prod_le_half_pow {k : ℕ} {p : Fin k → Bool → ℝ}
    (hp : ∀ i, IsLaw (p i)) :
    min (∏ i, p i false) (∏ i, p i true) ≤ (1 / 2 : ℝ) ^ k := by
  set A : ℝ := ∏ i, p i false
  set B : ℝ := ∏ i, p i true
  have hquarter : A * B ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
    have h := prod_mul_prod_le_quarter_pow hp
    have hpow : (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by
      rw [← mul_pow]
      norm_num
    rw [hpow] at h
    simpa [A, B] using h
  by_contra h
  have hlt : (1 / 2 : ℝ) ^ k < min A B := lt_of_not_ge h
  have hA : (1 / 2 : ℝ) ^ k < A := lt_of_lt_of_le hlt (min_le_left A B)
  have hB : (1 / 2 : ℝ) ^ k < B := lt_of_lt_of_le hlt (min_le_right A B)
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
  have hhalf_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := le_of_lt hhalf_pos
  have hApos : (0 : ℝ) < A := lt_of_le_of_lt hhalf_nonneg hA
  have h1 : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k < A * (1 / 2 : ℝ) ^ k :=
    mul_lt_mul_of_pos_right hA hhalf_pos
  have h2 : A * (1 / 2 : ℝ) ^ k < A * B :=
    mul_lt_mul_of_pos_left hB hApos
  have hAB : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k < A * B := h1.trans h2
  linarith

/-- Each product entry is at most any one factor. -/
lemma prod_apply_le_entry {k : ℕ} {p : Fin k → Bool → ℝ} (hp : ∀ i, IsLaw (p i))
    (i₀ : Fin k) (a : Bool) : (∏ i, p i a) ≤ p i₀ a := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i => p i a) (Finset.mem_univ i₀)]
  have hrem : (∏ x ∈ Finset.univ.erase i₀, p x a) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun x _ => (hp x).1 a) (fun x _ => law_le_one (hp x) a)
  have hnonneg : (0 : ℝ) ≤ p i₀ a := (hp i₀).1 a
  calc
    p i₀ a * (∏ x ∈ Finset.univ.erase i₀, p x a) ≤ p i₀ a * 1 :=
      mul_le_mul_of_nonneg_left hrem hnonneg
    _ = p i₀ a := by ring

/-! ## The main theorems for arbitrary `k` -/

lemma prodLaw_law_sum {k : ℕ} {p : Fin k → Bool → ℝ} (hp : ∀ i, IsLaw (p i)) :
    ∑ b : Fin k → Bool, prodLaw p b = 1 :=
  (prodLaw_law hp).2

lemma sum_prodLaw_mul_agree {k : ℕ} {p : Fin k → Bool → ℝ} (hp : ∀ i, IsLaw (p i))
    (a : Bool) :
    ∑ b : Fin k → Bool, prodLaw p b * agreeTable a b = 1 - ∏ i, p i a := by
  classical
  let c := constProfile k a
  have hc : prodLaw p c * agreeTable a c = 0 := by
    have h0 : agreeTable (k := k) a c = 0 := by
      simp [agreeTable, c, constProfile]
    rw [h0, mul_zero]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin k → Bool))
    (fun b => prodLaw p b * agreeTable a b) (Finset.mem_univ c)
  rw [← hsplit, hc, zero_add]
  have herase : ∑ b ∈ Finset.univ.erase c, prodLaw p b * agreeTable a b =
      ∑ b ∈ Finset.univ.erase c, prodLaw p b := by
    apply Finset.sum_congr rfl
    intro b hb
    have hne : b ≠ c := Finset.ne_of_mem_erase hb
    have hne' : b ≠ constProfile k a := hne
    rw [agreeTable_eq_indicator (k := k) a b, if_neg hne', mul_one]
  rw [herase]
  have hsplit2 := Finset.add_sum_erase (Finset.univ : Finset (Fin k → Bool))
    (fun b => prodLaw p b) (Finset.mem_univ c)
  have hsum : ∑ b : Fin k → Bool, prodLaw p b = 1 := prodLaw_law_sum hp
  have hcval : prodLaw p c = ∏ i, p i a := prodLaw_constProfile p a
  rw [hsum, hcval] at hsplit2
  linarith

/-- The independent expectation in terms of the two unanimous probabilities. -/
lemma mixK_eq {k : ℕ} (x : Bool → ℝ) (p : Fin k → Bool → ℝ) (hp : ∀ i, IsLaw (p i)) :
    mixK x p = x false * (1 - ∏ i, p i false) + x true * (1 - ∏ i, p i true) := by
  unfold mixK
  rw [Fintype.sum_bool]
  rw [sum_prodLaw_mul_agree hp false, sum_prodLaw_mul_agree hp true]
  ring

lemma mixK_pure_false {k : ℕ} (p : Fin k → Bool → ℝ) (hp : ∀ i, IsLaw (p i)) :
    mixK (Pi.single false (1 : ℝ)) p = 1 - ∏ i, p i false := by
  rw [mixK_eq (Pi.single false (1 : ℝ)) p hp]
  have hf : (Pi.single false (1 : ℝ) : Bool → ℝ) false = 1 := by simp
  have ht : (Pi.single false (1 : ℝ) : Bool → ℝ) true = 0 := by simp
  rw [hf, ht]
  ring

lemma mixK_pure_true {k : ℕ} (p : Fin k → Bool → ℝ) (hp : ∀ i, IsLaw (p i)) :
    mixK (Pi.single true (1 : ℝ)) p = 1 - ∏ i, p i true := by
  rw [mixK_eq (Pi.single true (1 : ℝ)) p hp]
  have hf : (Pi.single true (1 : ℝ) : Bool → ℝ) false = 0 := by simp
  have ht : (Pi.single true (1 : ℝ) : Bool → ℝ) true = 1 := by simp
  rw [hf, ht]
  ring

/-- The two unanimous probabilities sum to at most one. -/
lemma prod_false_add_prod_true_le_one {k : ℕ} (hk : 0 < k) {p : Fin k → Bool → ℝ}
    (hp : ∀ i, IsLaw (p i)) :
    (∏ i, p i false) + (∏ i, p i true) ≤ 1 := by
  let i₀ : Fin k := ⟨0, hk⟩
  have hA := prod_apply_le_entry hp i₀ false
  have hB := prod_apply_le_entry hp i₀ true
  have hsum : p i₀ false + p i₀ true = 1 := by
    have h := (hp i₀).2
    simpa only [Fintype.sum_bool, add_comm] using h
  linarith

lemma half_le_mixK_fairCoin {k : ℕ} (hk : 0 < k) {p : Fin k → Bool → ℝ}
    (hp : ∀ i, IsLaw (p i)) :
    (1 / 2 : ℝ) ≤ mixK fairCoin p := by
  have h := prod_false_add_prod_true_le_one hk hp
  rw [mixK_eq fairCoin p hp]
  have hf : fairCoin false = 1 / 2 := rfl
  have ht : fairCoin true = 1 / 2 := rfl
  rw [hf, ht]
  linarith

lemma prodLaw_constPoint {k : ℕ} (b : Bool) (c : Fin k → Bool) :
    prodLaw (fun _ : Fin k => (Pi.single b (1 : ℝ) : Bool → ℝ)) c =
      if c = constProfile k b then 1 else 0 := by
  unfold prodLaw
  by_cases hc : c = constProfile k b
  · subst hc
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro i _
    simp [constProfile]
  · simp only [hc, ite_false]
    have hne : ∃ i, c i ≠ b := by
      by_contra h
      push_neg at h
      exact hc (funext fun i => h i)
    obtain ⟨i, hi⟩ := hne
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [Pi.single_eq_of_ne hi]

lemma agreeTable_constProfile_false {k : ℕ} (hk : 0 < k) (a : Bool) :
    agreeTable (k := k) a (constProfile k false) = if a = false then 0 else 1 := by
  unfold agreeTable
  cases a with
  | false => simp [constProfile]
  | true =>
      have hnot : ¬ (∀ i : Fin k, constProfile k false i = true) := by
        intro h
        have h0 := h ⟨0, hk⟩
        simp [constProfile] at h0
      simp [hnot]

lemma agreeTable_constProfile_true {k : ℕ} (hk : 0 < k) (a : Bool) :
    agreeTable (k := k) a (constProfile k true) = if a = true then 0 else 1 := by
  unfold agreeTable
  cases a with
  | false =>
      have hnot : ¬ (∀ i : Fin k, constProfile k true i = false) := by
        intro h
        have h0 := h ⟨0, hk⟩
        simp [constProfile] at h0
      simp [hnot]
  | true => simp [constProfile]

lemma mixK_point_allFalse {k : ℕ} (hk : 0 < k) (x : Bool → ℝ) :
    mixK x (fun _ : Fin k => (Pi.single false (1 : ℝ) : Bool → ℝ)) = x true := by
  classical
  have hsingle : ∀ a : Bool,
      ∑ c : Fin k → Bool,
        prodLaw (fun _ : Fin k => (Pi.single false (1 : ℝ) : Bool → ℝ)) c *
          agreeTable a c = if a = false then 0 else 1 := by
    intro a
    let c0 := allFalseProfile k
    have hc0 : c0 = constProfile k false := rfl
    have h : ∑ c : Fin k → Bool,
        prodLaw (fun _ : Fin k => (Pi.single false (1 : ℝ) : Bool → ℝ)) c *
          agreeTable a c = agreeTable a c0 := by
      rw [Finset.sum_eq_single c0]
      · rw [prodLaw_constPoint false c0]
        simp [hc0]
      · intro c _ hc
        rw [prodLaw_constPoint false c]
        have hne : c ≠ constProfile k false := by
          intro h'; apply hc; rw [h']; rfl
        rw [if_neg hne, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ c0) h
    rw [h, hc0]
    exact agreeTable_constProfile_false hk a
  calc
    mixK x (fun _ : Fin k => (Pi.single false (1 : ℝ) : Bool → ℝ)) =
        ∑ a : Bool, x a * (if a = false then 0 else 1) := by
      unfold mixK
      apply Finset.sum_congr rfl
      intro a _
      rw [hsingle a]
    _ = x true := by
      rw [Fintype.sum_bool]
      simp

lemma mixK_point_allTrue {k : ℕ} (hk : 0 < k) (x : Bool → ℝ) :
    mixK x (fun _ : Fin k => (Pi.single true (1 : ℝ) : Bool → ℝ)) = x false := by
  classical
  have hsingle : ∀ a : Bool,
      ∑ c : Fin k → Bool,
        prodLaw (fun _ : Fin k => (Pi.single true (1 : ℝ) : Bool → ℝ)) c *
          agreeTable a c = if a = true then 0 else 1 := by
    intro a
    let c0 := allTrueProfile k
    have hc0 : c0 = constProfile k true := rfl
    have h : ∑ c : Fin k → Bool,
        prodLaw (fun _ : Fin k => (Pi.single true (1 : ℝ) : Bool → ℝ)) c *
          agreeTable a c = agreeTable a c0 := by
      rw [Finset.sum_eq_single c0]
      · rw [prodLaw_constPoint true c0]
        simp [hc0]
      · intro c _ hc
        rw [prodLaw_constPoint true c]
        have hne : c ≠ constProfile k true := by
          intro h'; apply hc; rw [h']; rfl
        rw [if_neg hne, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ c0) h
    rw [h, hc0]
    exact agreeTable_constProfile_true hk a
  calc
    mixK x (fun _ : Fin k => (Pi.single true (1 : ℝ) : Bool → ℝ)) =
        ∑ a : Bool, x a * (if a = true then 0 else 1) := by
      unfold mixK
      apply Finset.sum_congr rfl
      intro a _
      rw [hsingle a]
    _ = x false := by
      rw [Fintype.sum_bool]
      simp

/-- A value guaranteed by one own law against all independent opponent laws. -/
def Guaranteed {k : ℕ} (v : ℝ) : Prop :=
  ∃ x : Bool → ℝ, IsLaw x ∧
    ∀ p : Fin k → Bool → ℝ, (∀ i, IsLaw (p i)) → v ≤ mixK x p

theorem guarantee_le_half {k : ℕ} (hk : 0 < k) {x : Bool → ℝ} (hx : IsLaw x) {v : ℝ}
    (h : ∀ p : Fin k → Bool → ℝ, (∀ i, IsLaw (p i)) → v ≤ mixK x p) : v ≤ 1 / 2 := by
  have h1 := h (fun _ : Fin k => (Pi.single false (1 : ℝ) : Bool → ℝ))
    (fun _ => point_law false)
  have h2 := h (fun _ : Fin k => (Pi.single true (1 : ℝ) : Bool → ℝ))
    (fun _ => point_law true)
  rw [mixK_point_allFalse hk x] at h1
  rw [mixK_point_allTrue hk x] at h2
  have hsum : x true + x false = 1 := by
    simpa only [Fintype.sum_bool] using hx.2
  linarith

/-- **Greatest independent guarantee for `k` binary all-agree sides.** -/
theorem independent_greatest_guarantee {k : ℕ} (hk : 0 < k) :
    IsGreatest {v : ℝ | Guaranteed (k := k) v} (1 / 2 : ℝ) := by
  refine ⟨⟨fairCoin, fairCoin_law, fun p hp => half_le_mixK_fairCoin hk hp⟩, ?_⟩
  rintro v ⟨x, hx, h⟩
  exact guarantee_le_half hk hx h

/-- **Independent dual bound `1 - (1/2)^k` for `k` binary all-agree sides.** -/
theorem independent_minimax_eq_one_sub_half_pow {k : ℕ} (_hk : 0 < k) :
    (∀ p : Fin k → Bool → ℝ, (∀ i, IsLaw (p i)) →
      ∃ a : Bool, 1 - (1 / 2 : ℝ) ^ k ≤ mixK (Pi.single a (1 : ℝ)) p) ∧
    (∃ p : Fin k → Bool → ℝ, (∀ i, IsLaw (p i)) ∧
      ∀ x : Bool → ℝ, IsLaw x → mixK x p = 1 - (1 / 2 : ℝ) ^ k) := by
  constructor
  · intro p hp
    have hmin := min_prod_le_half_pow hp
    by_cases hA : (∏ i, p i false) ≤ (1 / 2 : ℝ) ^ k
    · refine ⟨false, ?_⟩
      rw [mixK_pure_false p hp]
      linarith
    · refine ⟨true, ?_⟩
      rw [mixK_pure_true p hp]
      have hB : (∏ i, p i true) ≤ (1 / 2 : ℝ) ^ k := by
        by_contra hB'
        have h1 : (1 / 2 : ℝ) ^ k < ∏ i, p i false := lt_of_not_ge hA
        have h2 : (1 / 2 : ℝ) ^ k < ∏ i, p i true := lt_of_not_ge hB'
        have hlt : (1 / 2 : ℝ) ^ k <
            min (∏ i, p i false) (∏ i, p i true) := lt_min h1 h2
        linarith
      linarith
  · refine ⟨fun _ => fairCoin, fun _ => fairCoin_law, ?_⟩
    intro x hx
    rw [mixK_eq x (fun _ : Fin k => fairCoin) (fun _ => fairCoin_law)]
    have hA : (∏ i : Fin k, fairCoin false) = (1 / 2 : ℝ) ^ k := by
      simp [fairCoin]
    have hB : (∏ i : Fin k, fairCoin true) = (1 / 2 : ℝ) ^ k := by
      simp [fairCoin]
    rw [hA, hB]
    have hsum : x false + x true = 1 := by
      have h := hx.2
      simpa only [Fintype.sum_bool, add_comm] using h
    have hring : x false * (1 - (1 / 2 : ℝ) ^ k) + x true * (1 - (1 / 2 : ℝ) ^ k) =
        (x false + x true) * (1 - (1 / 2 : ℝ) ^ k) := by ring
    rw [hring, hsum, one_mul]

/-- **No independent prevention at the correlated value `1/2` for `k ≥ 2`.** -/
theorem no_independent_prevention {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ p : Fin k → Bool → ℝ, (∀ i, IsLaw (p i)) ∧
      ∀ a : Bool, mixK (Pi.single a (1 : ℝ)) p ≤ (1 / 2 : ℝ) := by
  rintro ⟨p, hp, h⟩
  have hk0 : 0 < k := by omega
  obtain ⟨a, ha⟩ := (independent_minimax_eq_one_sub_half_pow hk0).1 p hp
  have hpow_lt : (1 / 2 : ℝ) ^ k < (1 / 2 : ℝ) := by
    have hle : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    norm_num at hle
    linarith
  have hle := h a
  linarith

/-- **With a correlated joint opponent the value is again `1/2`.** -/
theorem sureHidden_jointTable_eq_half {k : ℕ} (hk : 0 < k) :
    sureHidden (jointTable k) = 1 / 2 := by
  have h : jointTable k = SafeAgents.Others.CorrelatedMany.hiddenTable k := by
    funext a b
    rfl
  rw [h]
  exact SafeAgents.Others.CorrelatedMany.correlated_sureHidden_eq_half hk

/-- A saddle value for the `k`-sided all-agree game with independent opponent lots. -/
def IsManySidedValue (k : ℕ) (v : ℝ) : Prop :=
  (∃ x : Bool → ℝ, IsLaw x ∧
    ∀ p : Fin k → Bool → ℝ, (∀ i, IsLaw (p i)) → v ≤ mixK x p) ∧
  (∃ p : Fin k → Bool → ℝ, (∀ i, IsLaw (p i)) ∧
    ∀ x : Bool → ℝ, IsLaw x → mixK x p ≤ v)

/-- **No independent-lot saddle value for `k ≥ 2`.** -/
theorem no_many_sided_value {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ v : ℝ, IsManySidedValue k v := by
  rintro ⟨v, ⟨x, hx, hguar⟩, ⟨p, hp, hprev⟩⟩
  have hvle : v ≤ 1 / 2 := guarantee_le_half (by omega) hx hguar
  obtain ⟨a, ha⟩ := (independent_minimax_eq_one_sub_half_pow (by omega : 0 < k)).1 p hp
  have hpow_lt : (1 / 2 : ℝ) ^ k < (1 / 2 : ℝ) := by
    have hle : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    norm_num at hle
    linarith
  have hle := hprev (Pi.single a (1 : ℝ)) (point_law a)
  linarith

end SafeAgents.Others.ManySides
