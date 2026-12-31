import Trial.Power.Axioms.TwoRatesAccountFinite

/-!
# Accounts on finite directed graphs with cycles

This file develops the unboundedness side of the two-rates account on `FinitePlay`.
A closed play acts on an incoming account by an affine map: its edge-factor product
multiplies the incoming account and its **cycle gain** is added. Iterating a reachable
cycle therefore gives exponential growth when the product is greater than one and
linear growth when the product is one and the gain is positive.
-/

namespace SafeAgents.TwoRates.CycleAccountUnbounded

open SafeAgents.TwoRates.FiniteHeightAccount
open SafeAgents.TwoRates.FiniteHeightAccount.FinitePlay

universe u

variable {σ : Type u}
variable {step : σ → σ → Prop}

/-- The product of the edge factors along a finite play. -/
noncomputable def prod (ρ : σ → σ → ℝ) {s t : σ} (p : FinitePlay step s t) : ℝ :=
  FinitePlay.recOn p (motive := fun _ _ => ℝ) 1
    (fun {t v} _ _ ih => ρ t v * ih)

@[simp] theorem prod_start (ρ : σ → σ → ℝ) (s : σ) :
    prod ρ (FinitePlay.start (step := step) s) = 1 := rfl

@[simp] theorem prod_extend (ρ : σ → σ → ℝ) {s t v : σ}
    (p : FinitePlay step s t) (h : step t v) :
    prod ρ (p.extend h) = ρ t v * prod ρ p := rfl

/-- Concatenate two finite plays. Recursion is on the second play, whose source is
the target of the first play. -/
def append {s t : σ} (p : FinitePlay step s t) {r : σ}
    (q : FinitePlay step t r) : FinitePlay step s r :=
  match q with
  | .start _ => p
  | .extend q h => (append p q).extend h

@[simp] theorem append_start {s t : σ} (p : FinitePlay step s t) :
    append p (FinitePlay.start (step := step) t) = p := rfl

@[simp] theorem append_extend {s t r w : σ} (p : FinitePlay step s t)
    (q : FinitePlay step t r) (h : step r w) :
    append p (q.extend h) = (append p q).extend h := rfl

/-- Transfer an arbitrary incoming account through a play, rather than starting
with the increment at the play's source. -/
noncomputable def transfer (u : σ → ℝ) (ρ : σ → σ → ℝ) {s t : σ}
    (p : FinitePlay step s t) (x : ℝ) : ℝ :=
  FinitePlay.recOn p (motive := fun _ _ => ℝ) x
    (fun {t v} _ _ ih => u v + ρ t v * ih)

@[simp] theorem transfer_start (u : σ → ℝ) (ρ : σ → σ → ℝ) (s : σ) (x : ℝ) :
    transfer u ρ (FinitePlay.start (step := step) s) x = x := rfl

@[simp] theorem transfer_extend (u : σ → ℝ) (ρ : σ → σ → ℝ) {s t v : σ}
    (p : FinitePlay step s t) (h : step t v) (x : ℝ) :
    transfer u ρ (p.extend h) x = u v + ρ t v * transfer u ρ p x := rfl

theorem account_eq_transfer (u : σ → ℝ) (ρ : σ → σ → ℝ) {s t : σ}
    (p : FinitePlay step s t) : FinitePlay.account u ρ p = transfer u ρ p (u s) := by
  induction p with
  | start => rfl
  | extend p h ih => simp only [FinitePlay.account_extend, transfer_extend, ih]

theorem account_append (u : σ → ℝ) (ρ : σ → σ → ℝ) {s t r : σ}
    (p : FinitePlay step s t) (q : FinitePlay step t r) :
    FinitePlay.account u ρ (append p q) = transfer u ρ q (FinitePlay.account u ρ p) := by
  induction q with
  | start => rfl
  | extend q h ih => simp only [append_extend, FinitePlay.account_extend, transfer_extend, ih]

theorem prod_append (ρ : σ → σ → ℝ) {s t r : σ}
    (p : FinitePlay step s t) (q : FinitePlay step t r) :
    prod ρ (append p q) = prod ρ q * prod ρ p := by
  induction q with
  | start => simp
  | extend q h ih => simp only [append_extend, prod_extend, ih, mul_assoc]

/-- The transfer through a play is its standalone account plus the product times
the difference between the incoming account and the source increment. -/
theorem transfer_eq_account_add_prod_mul_sub (u : σ → ℝ) (ρ : σ → σ → ℝ)
    {s t : σ} (p : FinitePlay step s t) (x : ℝ) :
    transfer u ρ p x = FinitePlay.account u ρ p + prod ρ p * (x - u s) := by
  induction p generalizing x with
  | start => simp only [transfer_start, FinitePlay.account_start, prod_start]; ring
  | extend p h ih =>
      simp only [transfer_extend, FinitePlay.account_extend, prod_extend, ih]
      ring

/-- The new contribution made by a closed play, after removing the propagated
source increment. -/
noncomputable def cycleGain (u : σ → ℝ) (ρ : σ → σ → ℝ) {v : σ}
    (c : FinitePlay step v v) : ℝ :=
  FinitePlay.account u ρ c - prod ρ c * u v

/-- Appending a closed play multiplies the old account by the cycle product and
adds the cycle gain. -/
theorem account_append_cycle (u : σ → ℝ) (ρ : σ → σ → ℝ) {s v : σ}
    (p : FinitePlay step s v) (c : FinitePlay step v v) :
    FinitePlay.account u ρ (append p c) = prod ρ c * FinitePlay.account u ρ p + cycleGain u ρ c := by
  rw [account_append, transfer_eq_account_add_prod_mul_sub]
  unfold cycleGain
  ring

theorem prod_nonneg (ρ : σ → σ → ℝ) (hρ : ∀ s t, 0 ≤ ρ s t) {s t : σ}
    (p : FinitePlay step s t) : 0 ≤ prod ρ p := by
  induction p with
  | start => simp
  | extend p h ih => exact mul_nonneg (hρ _ _) ih

/-- The standalone account contains the source increment propagated by the whole
product, plus a nonnegative contribution from all later increments. -/
theorem account_sub_prod_mul_source_nonneg (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) {s t : σ}
    (p : FinitePlay step s t) : 0 ≤ FinitePlay.account u ρ p - prod ρ p * u s := by
  induction p with
  | start => simp
  | @extend t v p h ih =>
      rw [FinitePlay.account_extend, prod_extend]
      have hnon : 0 ≤ ρ t v * (FinitePlay.account u ρ p - prod ρ p * u s) :=
        mul_nonneg (hρ _ _) ih
      nlinarith [hu v]

theorem cycleGain_nonneg (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) {v : σ}
    (c : FinitePlay step v v) : 0 ≤ cycleGain u ρ c :=
  account_sub_prod_mul_source_nonneg u ρ hu hρ c

/-- A positive-length closed play. -/
def IsCycle {v : σ} (c : FinitePlay step v v) : Prop :=
  0 < c.length

/-- Reachability by a finite play, including the length-zero play. -/
def Reachable (s₀ v : σ) : Prop :=
  Nonempty (FinitePlay step s₀ v)

theorem reachable_of_play {s₀ v : σ} (p : FinitePlay step s₀ v) :
    Reachable (step := step) s₀ v :=
  ⟨p⟩

theorem length_append {s t r : σ} (p : FinitePlay step s t)
    (q : FinitePlay step t r) : (append p q).length = p.length + q.length := by
  induction q with
  | start => simp
  | extend q h ih =>
      simp only [append_extend, FinitePlay.length_extend, ih]
      omega

/-- A reaching play followed by `n` copies of a closed play. -/
def repeatCycle {s v : σ} (p : FinitePlay step s v) (c : FinitePlay step v v) :
    ℕ → FinitePlay step s v
  | 0 => p
  | n + 1 => append (repeatCycle p c n) c

@[simp] theorem repeatCycle_zero {s v : σ} (p : FinitePlay step s v)
    (c : FinitePlay step v v) : repeatCycle p c 0 = p := rfl

@[simp] theorem repeatCycle_succ {s v : σ} (p : FinitePlay step s v)
    (c : FinitePlay step v v) (n : ℕ) :
    repeatCycle p c (n + 1) = append (repeatCycle p c n) c := rfl

theorem length_repeatCycle {s v : σ} (p : FinitePlay step s v)
    (c : FinitePlay step v v) (n : ℕ) :
    (repeatCycle p c n).length = p.length + n * c.length := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [repeatCycle_succ, length_append, ih, Nat.succ_mul]
      omega

theorem prod_repeatCycle (ρ : σ → σ → ℝ) {s v : σ}
    (p : FinitePlay step s v) (c : FinitePlay step v v) (n : ℕ) :
    prod ρ (repeatCycle p c n) = (prod ρ c) ^ n * prod ρ p := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [repeatCycle_succ, prod_append, ih, pow_succ]
      ring

theorem account_repeatCycle_succ (u : σ → ℝ) (ρ : σ → σ → ℝ) {s v : σ}
    (p : FinitePlay step s v) (c : FinitePlay step v v) (n : ℕ) :
    FinitePlay.account u ρ (repeatCycle p c (n + 1)) =
      prod ρ c * FinitePlay.account u ρ (repeatCycle p c n) + cycleGain u ρ c := by
  exact account_append_cycle u ρ (repeatCycle p c n) c

/-- At product one, repeated cycles add exactly the same gain each time. -/
theorem account_repeatCycle_of_prod_eq_one (u : σ → ℝ) (ρ : σ → σ → ℝ)
    {s v : σ} (p : FinitePlay step s v) (c : FinitePlay step v v)
    (hP : prod ρ c = 1) (n : ℕ) :
    FinitePlay.account u ρ (repeatCycle p c n) =
      FinitePlay.account u ρ p + (n : ℝ) * cycleGain u ρ c := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [account_repeatCycle_succ, hP, one_mul, ih]
      push_cast
      ring

/-- Every play's account contains the increment at its target. -/
theorem increment_target_le_account (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) {s t : σ}
    (p : FinitePlay step s t) : u t ≤ FinitePlay.account u ρ p := by
  cases p with
  | start => simp
  | extend p h =>
      rw [FinitePlay.account_extend]
      exact le_add_of_nonneg_right
        (mul_nonneg (hρ _ _) (FinitePlay.account_nonneg u ρ hu hρ p))

/-- After one appended cycle, the account is at least the cycle's standalone account. -/
theorem cycle_account_le_repeatCycle_one (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) {s v : σ}
    (p : FinitePlay step s v) (c : FinitePlay step v v) :
    FinitePlay.account u ρ c ≤ FinitePlay.account u ρ (repeatCycle p c 1) := by
  have hdiff : 0 ≤ FinitePlay.account u ρ p - u v :=
    sub_nonneg.mpr (increment_target_le_account u ρ hu hρ p)
  have hmul : 0 ≤ prod ρ c * (FinitePlay.account u ρ p - u v) :=
    mul_nonneg (prod_nonneg ρ hρ c) hdiff
  change FinitePlay.account u ρ c ≤ FinitePlay.account u ρ (append p c)
  rw [account_append, transfer_eq_account_add_prod_mul_sub]
  exact le_add_of_nonneg_right hmul

/-- Exponential lower bound after the first cycle. -/
theorem pow_mul_account_one_le_account_repeatCycle (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) {s v : σ}
    (p : FinitePlay step s v) (c : FinitePlay step v v)
    (hP : 1 < prod ρ c) (n : ℕ) :
    (prod ρ c) ^ n * FinitePlay.account u ρ (repeatCycle p c 1) ≤
      FinitePlay.account u ρ (repeatCycle p c (n + 1)) := by
  have hP0 : 0 ≤ prod ρ c := zero_le_one.trans hP.le
  have hgain : 0 ≤ cycleGain u ρ c := cycleGain_nonneg u ρ hu hρ c
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        (prod ρ c) ^ (n + 1) * FinitePlay.account u ρ (repeatCycle p c 1) =
            prod ρ c * ((prod ρ c) ^ n *
              FinitePlay.account u ρ (repeatCycle p c 1)) := by
                rw [pow_succ]
                ring
        _ ≤ prod ρ c * FinitePlay.account u ρ (repeatCycle p c (n + 1)) :=
          mul_le_mul_of_nonneg_left ih hP0
        _ ≤ prod ρ c * FinitePlay.account u ρ (repeatCycle p c (n + 1)) +
            cycleGain u ρ c := le_add_of_nonneg_right hgain
        _ = FinitePlay.account u ρ (repeatCycle p c (n + 1 + 1)) :=
          (account_repeatCycle_succ u ρ p c (n + 1)).symm

/-- **Exponential unboundedness.** A reachable cycle of product greater than one
and positive standalone account makes the accounts of plays unbounded above. -/
theorem unbounded_of_one_lt_prod (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) {s₀ v : σ}
    (p : FinitePlay step s₀ v) (c : FinitePlay step v v)
    (hP : 1 < prod ρ c) (hc : 0 < FinitePlay.account u ρ c) :
    ∀ B : ℝ, ∃ t, ∃ q : FinitePlay step s₀ t, B < FinitePlay.account u ρ q := by
  have hA1 : 0 < FinitePlay.account u ρ (repeatCycle p c 1) :=
    hc.trans_le (cycle_account_le_repeatCycle_one u ρ hu hρ p c)
  intro B
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / FinitePlay.account u ρ (repeatCycle p c 1)) hP
  refine ⟨v, repeatCycle p c (n + 1), ?_⟩
  have hB : B < (prod ρ c) ^ n * FinitePlay.account u ρ (repeatCycle p c 1) :=
    (div_lt_iff₀ hA1).mp hn
  exact hB.trans_le (pow_mul_account_one_le_account_repeatCycle u ρ hu hρ p c hP n)

/-- **Critical linear unboundedness.** At product one, a positive cycle gain gives
the exact arithmetic progression `A₀ + n * gain`, hence unbounded accounts. -/
theorem unbounded_of_prod_eq_one (u : σ → ℝ) (ρ : σ → σ → ℝ) {s₀ v : σ}
    (p : FinitePlay step s₀ v) (c : FinitePlay step v v)
    (hP : prod ρ c = 1) (hg : 0 < cycleGain u ρ c) :
    ∀ B : ℝ, ∃ t, ∃ q : FinitePlay step s₀ t, B < FinitePlay.account u ρ q := by
  intro B
  obtain ⟨n, hn⟩ := exists_nat_gt
    ((B - FinitePlay.account u ρ p) / cycleGain u ρ c)
  refine ⟨v, repeatCycle p c n, ?_⟩
  rw [account_repeatCycle_of_prod_eq_one u ρ p c hP]
  have hn' := (div_lt_iff₀ hg).mp hn
  linarith

theorem cycleGain_extend (u : σ → ℝ) (ρ : σ → σ → ℝ) {v t : σ}
    (q : FinitePlay step v t) (h : step t v) :
    cycleGain u ρ (q.extend h) =
      u v + ρ t v * (FinitePlay.account u ρ q - prod ρ q * u v) := by
  unfold cycleGain
  rw [FinitePlay.account_extend, prod_extend]
  ring

/-- On a positive-length closed play, the final return to `v` contributes `u v`
to the gain. In particular, a positive increment at the cycle base gives positive gain. -/
theorem cycleGain_pos_of_base_increment (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) {v : σ}
    (c : FinitePlay step v v) (hc : IsCycle c) (hv : 0 < u v) :
    0 < cycleGain u ρ c := by
  cases c with
  | start => simp [IsCycle] at hc
  | extend q h =>
      rename_i t
      rw [cycleGain_extend]
      have hn := account_sub_prod_mul_source_nonneg u ρ hu hρ q
      have hmul : 0 ≤ ρ t v * (FinitePlay.account u ρ q - prod ρ q * u v) :=
        mul_nonneg (hρ t v) hn
      linarith

/-- The usual critical-case corollary: product one and `u v > 0` at the base of a
reachable positive-length cycle imply unboundedness. -/
theorem unbounded_of_prod_eq_one_of_base_increment (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) {s₀ v : σ}
    (p : FinitePlay step s₀ v) (c : FinitePlay step v v)
    (hc : IsCycle c) (hP : prod ρ c = 1) (hv : 0 < u v) :
    ∀ B : ℝ, ∃ t, ∃ q : FinitePlay step s₀ t, B < FinitePlay.account u ρ q :=
  unbounded_of_prod_eq_one u ρ p c hP (cycleGain_pos_of_base_increment u ρ hu hρ c hc hv)

/-- Vertices occurring as the source or as the target of an edge of a play. -/
def Visits (w : σ) {s t : σ} (p : FinitePlay step s t) : Prop :=
  FinitePlay.recOn p (motive := fun _ _ => Prop) (w = s)
    (fun {_t v} _ _ ih => ih ∨ w = v)

@[simp] theorem visits_start (w s : σ) :
    Visits (step := step) w (FinitePlay.start (step := step) s) = (w = s) := rfl

@[simp] theorem visits_extend (w : σ) {s t v : σ}
    (p : FinitePlay step s t) (h : step t v) :
    Visits w (p.extend h) = (Visits w p ∨ w = v) := rfl

/-- Vertices occurring as the target of at least one edge of a play. -/
def TargetVisits (w : σ) {s t : σ} (p : FinitePlay step s t) : Prop :=
  FinitePlay.recOn p (motive := fun _ _ => Prop) False
    (fun {_t v} _ _ ih => ih ∨ w = v)

@[simp] theorem targetVisits_start (w s : σ) :
    TargetVisits (step := step) w (FinitePlay.start (step := step) s) = False := rfl

@[simp] theorem targetVisits_extend (w : σ) {s t v : σ}
    (p : FinitePlay step s t) (h : step t v) :
    TargetVisits w (p.extend h) = (TargetVisits w p ∨ w = v) := rfl

/-- Strict positivity of every edge factor occurring in a play. -/
def EdgeFactorsPos (ρ : σ → σ → ℝ) {s t : σ} (p : FinitePlay step s t) : Prop :=
  FinitePlay.recOn p (motive := fun _ _ => Prop) True
    (fun {t v} _ _ ih => 0 < ρ t v ∧ ih)

@[simp] theorem edgeFactorsPos_start (ρ : σ → σ → ℝ) (s : σ) :
    EdgeFactorsPos (step := step) ρ (FinitePlay.start (step := step) s) = True := rfl

@[simp] theorem edgeFactorsPos_extend (ρ : σ → σ → ℝ) {s t v : σ}
    (p : FinitePlay step s t) (h : step t v) :
    EdgeFactorsPos ρ (p.extend h) = (0 < ρ t v ∧ EdgeFactorsPos ρ p) := rfl

theorem eq_source_or_targetVisits_of_visits {w s t : σ}
    {p : FinitePlay step s t} (h : Visits w p) :
    w = s ∨ TargetVisits w p := by
  induction p with
  | start => exact Or.inl h
  | @extend t v p edge ih =>
      rw [visits_extend] at h
      rw [targetVisits_extend]
      rcases h with hp | hw
      · rcases ih hp with hs | ht
        · exact Or.inl hs
        · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr hw)

/-- On a positive-length closed play every visited vertex is also the target of
an edge: a visit only to the initial source is revisited by the final edge. -/
theorem targetVisits_of_visits_of_isCycle {v w : σ} {c : FinitePlay step v v}
    (hc : IsCycle c) (h : Visits w c) : TargetVisits w c := by
  cases c with
  | start => simp [IsCycle] at hc
  | extend q edge =>
      rw [visits_extend] at h
      rw [targetVisits_extend]
      rcases h with hq | hw
      · rcases eq_source_or_targetVisits_of_visits hq with hs | ht
        · exact Or.inr hs
        · exact Or.inl ht
      · exact Or.inr hw

theorem account_sub_prod_mul_source_nonneg_of_edgeFactorsPos (u : σ → ℝ)
    (ρ : σ → σ → ℝ) (hu : ∀ s, 0 ≤ u s) {s t : σ}
    (p : FinitePlay step s t) (hρ : EdgeFactorsPos ρ p) :
    0 ≤ FinitePlay.account u ρ p - prod ρ p * u s := by
  induction p with
  | start => simp
  | @extend t v p h ih =>
      rw [edgeFactorsPos_extend] at hρ
      rw [FinitePlay.account_extend, prod_extend]
      have hnon : 0 ≤ ρ t v * (FinitePlay.account u ρ p - prod ρ p * u s) :=
        mul_nonneg hρ.1.le (ih hρ.2)
      nlinarith [hu v]

/-- A positive increment at any edge target, with all factors on the play
positive, makes the new contribution strictly positive. -/
theorem account_sub_prod_mul_source_pos_of_targetVisits (u : σ → ℝ)
    (ρ : σ → σ → ℝ) (hu : ∀ s, 0 ≤ u s) {s t : σ}
    (p : FinitePlay step s t) {w : σ} (hρ : EdgeFactorsPos ρ p)
    (hw : TargetVisits w p) (huw : 0 < u w) :
    0 < FinitePlay.account u ρ p - prod ρ p * u s := by
  induction p generalizing w with
  | start => simp at hw
  | @extend t v p h ih =>
      rw [edgeFactorsPos_extend] at hρ
      rw [targetVisits_extend] at hw
      rw [FinitePlay.account_extend, prod_extend]
      have heq : u v + ρ t v * FinitePlay.account u ρ p -
          (ρ t v * prod ρ p) * u s =
          u v + ρ t v * (FinitePlay.account u ρ p - prod ρ p * u s) := by ring
      rw [heq]
      rcases hw with hw | hw
      · have hpos := ih hρ.2 hw huw
        exact add_pos_of_nonneg_of_pos (hu v) (mul_pos hρ.1 hpos)
      · subst w
        have hn := account_sub_prod_mul_source_nonneg_of_edgeFactorsPos u ρ hu p hρ.2
        have hmul := mul_nonneg hρ.1.le hn
        linarith

/-- **Positive gain from any visited vertex.** On a positive-length cycle, if all
its factors are positive and some visited vertex has positive increment, then its
gain is positive. -/
theorem cycleGain_pos_of_visits (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) {v w : σ} (c : FinitePlay step v v)
    (hc : IsCycle c) (hρ : EdgeFactorsPos ρ c)
    (hw : Visits w c) (huw : 0 < u w) : 0 < cycleGain u ρ c := by
  unfold cycleGain
  exact account_sub_prod_mul_source_pos_of_targetVisits u ρ hu c hρ
    (targetVisits_of_visits_of_isCycle hc hw) huw

theorem account_pos_of_cycleGain_pos (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) {v : σ}
    (c : FinitePlay step v v) (hg : 0 < cycleGain u ρ c) :
    0 < FinitePlay.account u ρ c := by
  have hsource : 0 ≤ prod ρ c * u v := mul_nonneg (prod_nonneg ρ hρ c) (hu v)
  unfold cycleGain at hg
  linarith

/-- Product greater than one with a positive increment at the cycle base. -/
theorem unbounded_of_one_lt_prod_of_base_increment (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) {s₀ v : σ}
    (p : FinitePlay step s₀ v) (c : FinitePlay step v v)
    (hc : IsCycle c) (hP : 1 < prod ρ c) (hv : 0 < u v) :
    ∀ B : ℝ, ∃ t, ∃ q : FinitePlay step s₀ t, B < FinitePlay.account u ρ q :=
  unbounded_of_one_lt_prod u ρ hu hρ p c hP
    (hv.trans_le (increment_target_le_account u ρ hu hρ c))

/-- Critical product-one unboundedness from a positive increment at any visited
vertex, assuming every factor on the cycle is positive. -/
theorem unbounded_of_prod_eq_one_of_visits (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) {s₀ v w : σ}
    (p : FinitePlay step s₀ v) (c : FinitePlay step v v)
    (hc : IsCycle c) (hP : prod ρ c = 1) (hρ : EdgeFactorsPos ρ c)
    (hw : Visits w c) (huw : 0 < u w) :
    ∀ B : ℝ, ∃ t, ∃ q : FinitePlay step s₀ t, B < FinitePlay.account u ρ q :=
  unbounded_of_prod_eq_one u ρ p c hP (cycleGain_pos_of_visits u ρ hu c hc hρ hw huw)

/-- Product greater than one from a positive increment at any visited vertex. -/
theorem unbounded_of_one_lt_prod_of_visits (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ0 : ∀ s t, 0 ≤ ρ s t) {s₀ v w : σ}
    (p : FinitePlay step s₀ v) (c : FinitePlay step v v)
    (hc : IsCycle c) (hP : 1 < prod ρ c) (hρ : EdgeFactorsPos ρ c)
    (hw : Visits w c) (huw : 0 < u w) :
    ∀ B : ℝ, ∃ t, ∃ q : FinitePlay step s₀ t, B < FinitePlay.account u ρ q :=
  unbounded_of_one_lt_prod u ρ hu hρ0 p c hP
    (account_pos_of_cycleGain_pos u ρ hu hρ0 c (cycleGain_pos_of_visits u ρ hu c hc hρ hw huw))

/-- **Reachable-cycle formulation, supercritical case.** -/
theorem unbounded_of_reachable_cycle_one_lt_prod (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t) {s₀ v : σ}
    (hr : Reachable (step := step) s₀ v) (c : FinitePlay step v v)
    (hc : IsCycle c) (hP : 1 < prod ρ c) (hpos : 0 < FinitePlay.account u ρ c) :
    ∀ B : ℝ, ∃ t, ∃ q : FinitePlay step s₀ t, B < FinitePlay.account u ρ q := by
  obtain ⟨p⟩ := hr
  exact unbounded_of_one_lt_prod u ρ hu hρ p c hP hpos

/-- **Reachable-cycle formulation, critical case.** The exact positive-gain
hypothesis is implied by a positive increment at any visited vertex when all
factors on the cycle are positive. -/
theorem unbounded_of_reachable_cycle_prod_eq_one_of_visits (u : σ → ℝ)
    (ρ : σ → σ → ℝ) (hu : ∀ s, 0 ≤ u s) {s₀ v w : σ}
    (hr : Reachable (step := step) s₀ v) (c : FinitePlay step v v)
    (hc : IsCycle c) (hP : prod ρ c = 1) (hρ : EdgeFactorsPos ρ c)
    (hw : Visits w c) (huw : 0 < u w) :
    ∀ B : ℝ, ∃ t, ∃ q : FinitePlay step s₀ t, B < FinitePlay.account u ρ q := by
  obtain ⟨p⟩ := hr
  exact unbounded_of_prod_eq_one_of_visits u ρ hu p c hc hP hρ hw huw

end SafeAgents.TwoRates.CycleAccountUnbounded
