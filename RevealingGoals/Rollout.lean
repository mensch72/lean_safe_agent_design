import RevealingGoals.Channel

/-!
# Rollouts of a controlled Markov chain under a history-dependent policy

Time is 0-indexed. Over a window of `T` steps the human chooses actions `a 0, …, a (T-1)`
and the states after each step are `x 0, …, x (T-1)`; the initial state `s₀` is fixed.
In the paper's 1-indexed notation `a t` is `A_{h,t+1}` and `x t` is `S_{t+1}`.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

variable {S Ah Ar : Type*} [Fintype S] [Fintype Ah] [Fintype Ar] {T : ℕ}

/-- The prefix `v_{<t}` of a tuple, kept as a tuple of the same length with the entries at
positions `≥ t` hidden. Two tuples have the same `mask t` iff they agree before `t`. -/
def mask {α : Type*} {T : ℕ} (t : ℕ) (v : Fin T → α) : Fin T → Option α :=
  fun i => if i.val < t then some (v i) else none

/-- A causally conditioned input distribution, `p(a ‖ ξ)` in the paper: at step `t` the
action law may depend on the past actions `a_{<t}` and on the states seen so far
(`s₀` and `x_{<t}`), and on nothing later, because the policy is only ever shown the
masked tuples. -/
abbrev Policy (S Ah : Type*) [Fintype Ah] (T : ℕ) :=
  Fin T → (Fin T → Option Ah) → (Fin T → Option S) → FinProb Ah

/-- The state occupied when the `t`-th action is chosen. -/
def prevState (s₀ : S) (x : Fin T → S) (t : Fin T) : S :=
  if h : t.val = 0 then s₀ else x ⟨t.val - 1, by omega⟩

/-- The induced channel (Equation induced-channel): the environment kernel with the
action of a Markov robot policy marginalised out. -/
def induced (P : S → Ah → Ar → FinProb S) (πr : S → FinProb Ar) (s : S) (a : Ah) : FinProb S where
  p := fun s' => ∑ ar, (πr s).p ar * (P s a ar).p s'
  nonneg := fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg ((πr s).nonneg _) ((P s a _).nonneg _)
  sum_one := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, FinProb.sum_one]

/-- Probability weight of an (actions, states) pair under policy `q` and channel `κ`. -/
def rollW (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T)
    (ax : (Fin T → Ah) × (Fin T → S)) : ℝ :=
  ∏ t : Fin T, (q t (mask t ax.1) (mask t ax.2)).p (ax.1 t) *
    (κ (prevState s₀ ax.2 t) (ax.1 t)).p (ax.2 t)

/-- The same weight with the robot's actions kept explicit: the robot plays the Markov
policy `πr` and the state moves by the full kernel `P`. -/
def rollW3 (P : S → Ah → Ar → FinProb S) (πr : S → FinProb Ar) (s₀ : S) (q : Policy S Ah T)
    (ax : (Fin T → Ah) × (Fin T → S)) (ar : Fin T → Ar) : ℝ :=
  ∏ t : Fin T, (q t (mask t ax.1) (mask t ax.2)).p (ax.1 t) *
    ((πr (prevState s₀ ax.2 t)).p (ar t) * (P (prevState s₀ ax.2 t) (ax.1 t) (ar t)).p (ax.2 t))

theorem rollW_nonneg (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T)
    (ax : (Fin T → Ah) × (Fin T → S)) : 0 ≤ rollW κ s₀ q ax :=
  Finset.prod_nonneg fun _ _ => mul_nonneg (FinProb.nonneg _ _) (FinProb.nonneg _ _)

/-! ### Helper lemmas: masks, the one-step factor, partial products -/

/-- Two tuples have the same `mask t` iff they agree at every position before `t`. -/
theorem mask_eq_mask_iff {α : Type*} {t : ℕ} {v v' : Fin T → α} :
    mask t v = mask t v' ↔ ∀ i : Fin T, i.val < t → v i = v' i := by
  constructor
  · intro h i hi
    have := congrFun h i
    simpa [mask, hi] using this
  · intro h
    funext i
    simp only [mask]
    split_ifs with hi
    · rw [h i hi]
    · rfl

/-- `mask 0` hides everything. -/
theorem mask_zero {α : Type*} (v v' : Fin T → α) : mask 0 v = mask 0 v' :=
  mask_eq_mask_iff.2 fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- Past the horizon, equal masks means equal tuples. -/
theorem mask_eq_mask_iff_of_le {α : Type*} {t : ℕ} (ht : T ≤ t) {v v' : Fin T → α} :
    mask t v = mask t v' ↔ v = v' := by
  rw [mask_eq_mask_iff]
  constructor
  · intro h; funext i; exact h i (lt_of_lt_of_le i.isLt ht)
  · rintro rfl _ _; rfl

/-- Changing a tuple at position `k` does not change its prefix before `k`. -/
theorem mask_update_of_le {α : Type*} {t : ℕ} (v : Fin T → α) (k : Fin T) (ht : t ≤ k.val)
    (a : α) : mask t (Function.update v k a) = mask t v :=
  mask_eq_mask_iff.2 fun i hi =>
    Function.update_of_ne (Fin.ne_of_val_ne (by omega)) a v

/-- The prefix through position `k` of `v` equals that of `v₀` with position `k` set to `a`
iff `v` agrees with `v₀` before `k` and `v k = a`. -/
theorem mask_succ_eq_update_iff {α : Type*} (k : ℕ) (hk : k < T) (v v₀ : Fin T → α) (a : α) :
    mask (k + 1) v = mask (k + 1) (Function.update v₀ ⟨k, hk⟩ a) ↔
      mask k v = mask k v₀ ∧ v ⟨k, hk⟩ = a := by
  simp only [mask_eq_mask_iff]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h i (by omega)
      rwa [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))] at this
    · have := h ⟨k, hk⟩ (by simp)
      rwa [Function.update_self] at this
  · rintro ⟨h1, h2⟩ i hi
    by_cases hik : i.val < k
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega))]
      exact h1 i hik
    · have : i = ⟨k, hk⟩ := Fin.ext (by simp; omega)
      subst this
      rw [Function.update_self]
      exact h2

/-- `prevState s₀ x t` reads only positions before `t`. -/
theorem prevState_congr (s₀ : S) {x x' : Fin T → S} (t : Fin T)
    (h : ∀ i : Fin T, i.val < t.val → x i = x' i) : prevState s₀ x t = prevState s₀ x' t := by
  unfold prevState
  split_ifs with h0
  · rfl
  · exact h _ (by simp; omega)

/-- The factor of step `t` in the rollout weight: the policy's probability of the action
times the channel's probability of the next state. -/
def rollFactor (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (t : Fin T)
    (ax : (Fin T → Ah) × (Fin T → S)) : ℝ :=
  (q t (mask t ax.1) (mask t ax.2)).p (ax.1 t) * (κ (prevState s₀ ax.2 t) (ax.1 t)).p (ax.2 t)

theorem rollFactor_nonneg (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (t : Fin T)
    (ax : (Fin T → Ah) × (Fin T → S)) : 0 ≤ rollFactor κ s₀ q t ax :=
  mul_nonneg (FinProb.nonneg _ _) (FinProb.nonneg _ _)

theorem rollW_eq_prod_rollFactor (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T)
    (ax : (Fin T → Ah) × (Fin T → S)) : rollW κ s₀ q ax = ∏ t, rollFactor κ s₀ q t ax := rfl

/-- The factor of step `t` reads only positions `≤ t`. -/
theorem rollFactor_congr (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (t : Fin T)
    {ax ax' : (Fin T → Ah) × (Fin T → S)}
    (h1 : ∀ i : Fin T, i.val ≤ t.val → ax.1 i = ax'.1 i)
    (h2 : ∀ i : Fin T, i.val ≤ t.val → ax.2 i = ax'.2 i) :
    rollFactor κ s₀ q t ax = rollFactor κ s₀ q t ax' := by
  unfold rollFactor
  rw [mask_eq_mask_iff.2 fun i hi => h1 i hi.le, mask_eq_mask_iff.2 fun i hi => h2 i hi.le,
    prevState_congr s₀ t fun i hi => h2 i hi.le, h1 t le_rfl, h2 t le_rfl]

/-- Summing the factor of step `k` over the action and state at step `k` gives `1`. -/
theorem sum_rollFactor_update (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (k : Fin T)
    (ax₀ : (Fin T → Ah) × (Fin T → S)) :
    ∑ p : Ah × S, rollFactor κ s₀ q k
      (Function.update ax₀.1 k p.1, Function.update ax₀.2 k p.2) = 1 := by
  unfold rollFactor
  simp only [mask_update_of_le _ k le_rfl, Function.update_self]
  have hprev : ∀ s : S, prevState s₀ (Function.update ax₀.2 k s) k = prevState s₀ ax₀.2 k :=
    fun s => prevState_congr s₀ k fun i hi =>
      Function.update_of_ne (Fin.ne_of_val_ne (by omega)) s ax₀.2
  simp only [hprev]
  rw [Fintype.sum_prod_type]
  simp [← Finset.mul_sum, FinProb.sum_one]

/-- Splitting off the factor at `k` from a truncated product. -/
theorem prod_ite_lt_succ {M : Type*} [CommMonoid M] (F : Fin T → M) (k : ℕ) (hk : k < T) :
    (∏ t : Fin T, if t.val < k + 1 then F t else 1) =
      (∏ t : Fin T, if t.val < k then F t else 1) * F ⟨k, hk⟩ := by
  have key : ∀ t : Fin T, (if t.val < k + 1 then F t else 1) =
      (if t.val < k then F t else 1) * (if t = ⟨k, hk⟩ then F t else 1) := by
    intro t
    by_cases h1 : t.val < k
    · have hne : t ≠ ⟨k, hk⟩ := fun h => by subst h; simp at h1
      simp [h1, hne, show t.val < k + 1 by omega]
    · by_cases h2 : t = ⟨k, hk⟩
      · subst h2; simp
      · have h3 : ¬ t.val < k + 1 := fun h => h2 (Fin.ext (by simp; omega))
        simp [h1, h2, h3]
  rw [Finset.prod_congr rfl (fun t _ => key t), Finset.prod_mul_distrib, Finset.prod_ite_eq']
  simp

/-- The prefix marginal past the horizon (`T ≤ k`): the class of `ax₀` is `{ax₀}`. -/
theorem sum_class_rollFactor_of_le (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T)
    (k : ℕ) (hk : T ≤ k) (ax₀ : (Fin T → Ah) × (Fin T → S)) :
    (∑ ax : (Fin T → Ah) × (Fin T → S),
        if mask k ax.1 = mask k ax₀.1 ∧ mask k ax.2 = mask k ax₀.2 then
          ∏ t, rollFactor κ s₀ q t ax else 0) =
      ∏ t : Fin T, if t.val < k then rollFactor κ s₀ q t ax₀ else 1 := by
  have hc : ∀ ax : (Fin T → Ah) × (Fin T → S),
      (mask k ax.1 = mask k ax₀.1 ∧ mask k ax.2 = mask k ax₀.2) ↔ ax = ax₀ := by
    intro ax
    rw [mask_eq_mask_iff_of_le hk, mask_eq_mask_iff_of_le hk, Prod.ext_iff]
  simp only [hc, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [ite_eq_left (lt_of_lt_of_le t.isLt hk)]

/-- The prefix marginal, by downward induction on the number `n = T - k` of free steps:
the class of `ax₀` up to `k` splits by the action and state at step `k` into classes up to
`k + 1`, and summing the step-`k` factor over that pair gives `1`. -/
theorem sum_class_rollFactor_aux (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) :
    ∀ n k : ℕ, k + n = T → ∀ ax₀ : (Fin T → Ah) × (Fin T → S),
    (∑ ax : (Fin T → Ah) × (Fin T → S),
        if mask k ax.1 = mask k ax₀.1 ∧ mask k ax.2 = mask k ax₀.2 then
          ∏ t, rollFactor κ s₀ q t ax else 0) =
      ∏ t : Fin T, if t.val < k then rollFactor κ s₀ q t ax₀ else 1 := by
  intro n
  induction n with
  | zero =>
    intro k hk ax₀
    exact sum_class_rollFactor_of_le κ s₀ q k (by omega) ax₀
  | succ n ih =>
    intro k hkn ax₀
    have hk : k < T := by omega
    -- the completion of `ax₀` with the step-`k` pair `p`
    let upd : Ah × S → (Fin T → Ah) × (Fin T → S) := fun p =>
      (Function.update ax₀.1 ⟨k, hk⟩ p.1, Function.update ax₀.2 ⟨k, hk⟩ p.2)
    -- the class of `ax₀` up to `k` splits by the value at `k`
    have hsplit : ∀ ax : (Fin T → Ah) × (Fin T → S),
        (if mask k ax.1 = mask k ax₀.1 ∧ mask k ax.2 = mask k ax₀.2 then
          ∏ t, rollFactor κ s₀ q t ax else 0) =
        ∑ p : Ah × S, if mask (k + 1) ax.1 = mask (k + 1) (upd p).1 ∧
            mask (k + 1) ax.2 = mask (k + 1) (upd p).2 then
          ∏ t, rollFactor κ s₀ q t ax else 0 := by
      intro ax
      simp only [upd, mask_succ_eq_update_iff k hk]
      by_cases hc : mask k ax.1 = mask k ax₀.1 ∧ mask k ax.2 = mask k ax₀.2
      · rw [ite_eq_left hc]
        simp only [hc.1, hc.2, true_and]
        rw [Finset.sum_eq_single (ax.1 ⟨k, hk⟩, ax.2 ⟨k, hk⟩)]
        · simp
        · rintro ⟨a, s⟩ _ hne
          rw [ite_eq_right]
          rintro ⟨h1, h2⟩
          exact hne (Prod.ext h1.symm h2.symm)
        · simp
      · rw [ite_eq_right hc]
        refine (Finset.sum_eq_zero fun p _ => ?_).symm
        rw [ite_eq_right]
        rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
        exact hc ⟨h1, h2⟩
    rw [Finset.sum_congr rfl (fun ax _ => hsplit ax), Finset.sum_comm]
    simp only [ih (k + 1) (by omega)]
    -- each completion's truncated product splits off the step-`k` factor
    have hfac : ∀ p : Ah × S,
        (∏ t : Fin T, if t.val < k + 1 then rollFactor κ s₀ q t (upd p) else 1) =
        (∏ t : Fin T, if t.val < k then rollFactor κ s₀ q t ax₀ else 1) *
          rollFactor κ s₀ q ⟨k, hk⟩ (upd p) := by
      intro p
      rw [prod_ite_lt_succ (fun t => rollFactor κ s₀ q t (upd p)) k hk]
      congr 1
      refine Finset.prod_congr rfl fun t _ => ?_
      split_ifs with ht
      · refine rollFactor_congr κ s₀ q t (fun i hi => ?_) (fun i hi => ?_)
        · exact Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)) _ _
        · exact Function.update_of_ne (Fin.ne_of_val_ne (by simp; omega)) _ _
      · rfl
    simp only [hfac, ← Finset.mul_sum]
    rw [sum_rollFactor_update κ s₀ q ⟨k, hk⟩ ax₀, mul_one]

/-- The rollout weights form a probability distribution. -/
theorem rollW_sum_one (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) :
    ∑ ax, rollW κ s₀ q ax = 1 := by
  -- the sample space is nonempty: `s₀` gives a state, and a policy gives an action
  have hA : Nonempty (Fin T → Ah) := by
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT; exact ⟨Fin.elim0⟩
    · have : Nonempty Ah := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        have h1 := (q ⟨0, hT⟩ (fun _ => none) (fun _ => none)).sum_one
        simp at h1
      exact ⟨fun _ => Classical.arbitrary Ah⟩
  obtain ⟨a₀⟩ := hA
  have h := sum_class_rollFactor_aux κ s₀ q T 0 (by simp) (a₀, fun _ => s₀)
  simp only [mask_zero _ (a₀ : Fin T → Ah), mask_zero _ (fun _ : Fin T => s₀), and_self,
    ite_true, Nat.not_lt_zero, ite_false, Finset.prod_const_one] at h
  exact h

/-- Marginalising the robot's actions out of the explicit rollout gives the rollout
against the induced channel. This is why the robot can be folded into the channel. -/
theorem rollW3_sum_robot (P : S → Ah → Ar → FinProb S) (πr : S → FinProb Ar) (s₀ : S)
    (q : Policy S Ah T) (ax : (Fin T → Ah) × (Fin T → S)) :
    ∑ ar : Fin T → Ar, rollW3 P πr s₀ q ax ar = rollW (induced P πr) s₀ q ax := by
  unfold rollW3 rollW induced
  simp only [Finset.mul_sum]
  exact (Fintype.prod_sum (fun (t : Fin T) (a : Ar) =>
    (q t (mask t ax.1) (mask t ax.2)).p (ax.1 t) *
      ((πr (prevState s₀ ax.2 t)).p a * (P (prevState s₀ ax.2 t) (ax.1 t) a).p (ax.2 t)))).symm

/-- The weight of the first `k` steps only. -/
def rollWk (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (k : ℕ)
    (ax : (Fin T → Ah) × (Fin T → S)) : ℝ :=
  ∏ t : Fin T, if t.val < k then (q t (mask t ax.1) (mask t ax.2)).p (ax.1 t) *
    (κ (prevState s₀ ax.2 t) (ax.1 t)).p (ax.2 t) else 1

theorem rollWk_eq_prod_rollFactor (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (k : ℕ)
    (ax : (Fin T → Ah) × (Fin T → S)) :
    rollWk κ s₀ q k ax = ∏ t : Fin T, if t.val < k then rollFactor κ s₀ q t ax else 1 := rfl

theorem rollWk_nonneg (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (k : ℕ)
    (ax : (Fin T → Ah) × (Fin T → S)) : 0 ≤ rollWk κ s₀ q k ax :=
  Finset.prod_nonneg fun t _ => by
    split_ifs
    · exact rollFactor_nonneg κ s₀ q t ax
    · exact zero_le_one

theorem rollWk_zero (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T)
    (ax : (Fin T → Ah) × (Fin T → S)) : rollWk κ s₀ q 0 ax = 1 := by
  simp [rollWk]

theorem rollWk_of_le (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) {k : ℕ} (h : T ≤ k)
    (ax : (Fin T → Ah) × (Fin T → S)) : rollWk κ s₀ q k ax = rollW κ s₀ q ax :=
  Finset.prod_congr rfl fun t _ => ite_eq_left (lt_of_lt_of_le t.isLt h)

theorem rollWk_succ (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (k : ℕ) (hk : k < T)
    (ax : (Fin T → Ah) × (Fin T → S)) :
    rollWk κ s₀ q (k + 1) ax = rollWk κ s₀ q k ax *
      ((q ⟨k, hk⟩ (mask k ax.1) (mask k ax.2)).p (ax.1 ⟨k, hk⟩) *
        (κ (prevState s₀ ax.2 ⟨k, hk⟩) (ax.1 ⟨k, hk⟩)).p (ax.2 ⟨k, hk⟩)) :=
  prod_ite_lt_succ (fun t => rollFactor κ s₀ q t ax) k hk

/-- `rollWk κ s₀ q k ax` depends on `ax` only through its first `k` actions and states. -/
theorem rollWk_congr (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (k : ℕ)
    {ax ax' : (Fin T → Ah) × (Fin T → S)} (h1 : mask k ax.1 = mask k ax'.1)
    (h2 : mask k ax.2 = mask k ax'.2) : rollWk κ s₀ q k ax = rollWk κ s₀ q k ax' := by
  rw [mask_eq_mask_iff] at h1 h2
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs with ht
  · exact rollFactor_congr κ s₀ q t (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega))
  · rfl

/-- Marginalising the future: the total weight of the rollouts that share the first `k`
actions and states with `ax₀` is the weight of those `k` steps. -/
theorem rollW_sum_prefix (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (k : ℕ)
    (ax₀ : (Fin T → Ah) × (Fin T → S)) :
    (∑ ax : (Fin T → Ah) × (Fin T → S),
        if mask k ax.1 = mask k ax₀.1 ∧ mask k ax.2 = mask k ax₀.2 then rollW κ s₀ q ax else 0) =
      rollWk κ s₀ q k ax₀ := by
  by_cases hk : k ≤ T
  · exact sum_class_rollFactor_aux κ s₀ q (T - k) k (by omega) ax₀
  · exact sum_class_rollFactor_of_le κ s₀ q k (by omega) ax₀

/-- The rollout law on (actions, states). -/
def roll (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) :
    FinProb ((Fin T → Ah) × (Fin T → S)) where
  p := rollW κ s₀ q
  nonneg := rollW_nonneg κ s₀ q
  sum_one := rollW_sum_one κ s₀ q

/-- `rollW_sum_prefix` as a probability: the rollout law gives the prefix event of `ax₀`
up to `k` the weight of its first `k` steps. -/
theorem roll_prob_prefix (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (k : ℕ)
    (ax₀ : (Fin T → Ah) × (Fin T → S)) :
    (roll κ s₀ q).prob (fun ax => mask k ax.1 = mask k ax₀.1 ∧ mask k ax.2 = mask k ax₀.2) =
      rollWk κ s₀ q k ax₀ := by
  unfold FinProb.prob
  rw [← rollW_sum_prefix κ s₀ q k ax₀]
  refine Finset.sum_congr rfl fun ax _ => ?_
  split_ifs <;> rfl

end RevealingGoals
