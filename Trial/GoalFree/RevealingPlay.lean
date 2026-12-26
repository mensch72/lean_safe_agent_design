import RevealingGoals.Game
import RevealingGoals.InfoBasic

/-!
# Plays of the goal-revelation paper: the first round, and a formula for directed information

The library `RevealingGoals/` is the Lean development of Ruiz-Serra, Gavenčiak and Heitzig (2026,
arXiv:2611.07247). There a play has `T` rounds; the person draws each act with chances that may
depend on the acts and states so far (`Policy`), and the state moves by a channel `κ` (`roll`). This
file proves two facts on such plays that are not in the library. `RevealingGame.lean` uses them to
link its capacity with the one of this folder.

* `sum_rollW_succ`: a mean over a play is a mean over the first round of means over the rest;
* `dirInfo_roll`: the directed information from the acts to the states is the mean of the logarithms
  of all chances of the channel along the play, plus the entropy of the course of the states.

**Status**: proved with the standard axioms only; no `sorry`. The definition `restPolicy` is for
review.
-/

namespace SafeAgents

open RevealingGoals (FinProb Policy roll rollW rollWk mask prevState log2 pair)

namespace GoalFree

variable {S Ah : Type} [Fintype S] [Fintype Ah] {T : ℕ}

/-! ### The first round of a play -/

/-- **How a person goes on after the first round**: the policy with the first act and the first
state filled in.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype Ah]`: `Ah` is finite
* `T`: a natural number (implicit)
* `q`: the policy for `T + 1` rounds
* `a`: the first act
* `x`: the state after it

The result is a policy for `T` rounds. -/
def restPolicy (q : Policy S Ah (T + 1)) (a : Ah) (x : S) : Policy S Ah T := fun t ma mx =>
  q t.succ (Fin.cons (some a) ma) (Fin.cons (some x) mx)

/-- the prefix of a tuple with one more entry in front.

* `α`: the things (implicit)
* `T`: a natural number (implicit)
* `t`: the length of the prefix
* `a`: the entry in front
* `v`: the tuple

The result is the equation. -/
theorem mask_cons {α : Type} (t : ℕ) (a : α) (v : Fin T → α) :
    mask (t + 1) (Fin.cons a v : Fin (T + 1) → α) = Fin.cons (some a) (mask t v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [mask]
  · simp [mask]

omit [Fintype S] in
/-- the state before a later round, if the first state is split off.

* `S`: the states (implicit)
* `T`: a natural number (implicit)
* `s₀`: the state before the first round
* `x`: the state after it
* `v`: the later states
* `t`: the round, counted without the first

The result is the equation. -/
theorem prevState_cons_succ (s₀ x : S) (v : Fin T → S) (t : Fin T) :
    prevState s₀ (Fin.cons x v : Fin (T + 1) → S) t.succ = prevState x v t := by
  unfold prevState
  rw [dite_eq_right (by simp)]
  by_cases h : t.val = 0
  · rw [dite_eq_left h]
    have : (⟨t.succ.val - 1, by simp⟩ : Fin (T + 1)) = 0 := Fin.ext (by simp [h])
    rw [this, Fin.cons_zero]
  · rw [dite_eq_right h]
    have : (⟨t.succ.val - 1, by simp⟩ : Fin (T + 1)) = Fin.succ ⟨t.val - 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [this, Fin.cons_succ]

/-- **the chance of a play is the chance of its first round times that of the rest.**

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`: `S` is finite; `Ah` is finite
* `T`: a natural number (implicit)
* `κ`: the channel from state and act to the next state
* `s₀`: the first state
* `q`: the policy
* `a`, `x`: the first act and the state after it
* `ω`: the acts and states of the rest

The result is the equation. -/
theorem rollW_cons (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah (T + 1)) (a : Ah) (x : S)
    (ω : (Fin T → Ah) × (Fin T → S)) :
    rollW κ s₀ q (Fin.cons a ω.1, Fin.cons x ω.2)
      = (q 0 (fun _ => none) fun _ => none).p a * ((κ s₀ a).p x * rollW κ x (restPolicy q a x) ω)
      := by
  unfold rollW
  rw [Fin.prod_univ_succ, ← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun t _ => ?_)
  · have m : ∀ {α : Type} (v : Fin (T + 1) → α), mask (0 : Fin (T + 1)) v = fun _ => none :=
      fun v => by funext i; simp [mask]
    simp only [m, Fin.cons_zero]
    rfl
  · simp only [Fin.val_succ, mask_cons, Fin.cons_succ, prevState_cons_succ]
    rfl

/-- **a mean over a play is a mean over the first round of means over the rest.**

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`: `S` is finite; `Ah` is finite
* `T`: a natural number (implicit)
* `κ`: the channel from state and act to the next state
* `s₀`: the first state
* `q`: the policy
* `f`: the number to average, for all acts and states

The result is the equation. -/
theorem sum_rollW_succ (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah (T + 1))
    (f : (Fin (T + 1) → Ah) × (Fin (T + 1) → S) → ℝ) :
    ∑ ω, rollW κ s₀ q ω * f ω = ∑ a, (q 0 (fun _ => none) fun _ => none).p a
      * ∑ x, (κ s₀ a).p x * ∑ ω, rollW κ x (restPolicy q a x) ω
        * f (Fin.cons a ω.1, Fin.cons x ω.2) := by
  rw [Fintype.sum_prod_type, ← (Fin.consEquiv fun _ => Ah).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∀ v : Fin T → Ah, ∑ u, rollW κ s₀ q (Fin.consEquiv (fun _ => Ah) (a, v), u)
      * f (Fin.consEquiv (fun _ => Ah) (a, v), u)
      = ∑ x, ∑ u : Fin T → S, rollW κ s₀ q (Fin.cons a v, Fin.cons x u)
        * f (Fin.cons a v, Fin.cons x u) := fun v => by
    rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
    rfl
  rw [Finset.sum_congr rfl fun v _ => h v, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [rollW_cons κ s₀ q a x (v, u)]
  ring

/-! ### Directed information -/

open scoped Classical in
/-- the chance to see given acts up to a round and given states before it, and then a given state.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`: `S` is finite; `Ah` is finite
* `T`: a natural number (implicit)
* `κ`, `s₀`, `q`: the channel, the first state and the policy
* `t`: the round
* `ω`: a play that has these acts and states
* `s`: the state after the round

The result: the chance is a factor that does not depend on `s`, times the chance of `s` under the
channel. -/
theorem law_roll_step (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (t : Fin T)
    (ω : (Fin T → Ah) × (Fin T → S)) (s : S) :
    (roll κ s₀ q).law (pair (fun ω => mask (t.val + 1) ω.1)
        (pair (fun ω => ω.2 t) fun ω => mask t.val ω.2)) (mask (t.val + 1) ω.1, (s, mask t.val ω.2))
      = rollWk κ s₀ q t.val ω * (q t (mask t.val ω.1) (mask t.val ω.2)).p (ω.1 t)
        * (κ (prevState s₀ ω.2 t) (ω.1 t)).p s := by
  have h1 := RevealingGoals.rollW_sum_prefix κ s₀ q (t.val + 1) (ω.1, Function.update ω.2 t s)
  have h2 := RevealingGoals.rollWk_succ κ s₀ q t.val t.isLt (ω.1, Function.update ω.2 t s)
  have m := RevealingGoals.mask_update_of_le ω.2 t le_rfl s
  have e : prevState s₀ (Function.update ω.2 t s) t = prevState s₀ ω.2 t :=
    RevealingGoals.prevState_congr s₀ t fun i hi =>
      Function.update_of_ne (Fin.ne_of_val_ne (by omega)) s ω.2
  simp only [Fin.eta, m, e, Function.update_self] at h2
  rw [RevealingGoals.rollWk_congr κ s₀ q t.val (ax := (ω.1, Function.update ω.2 t s)) (ax' := ω)
    rfl m] at h2
  rw [mul_assoc, ← h2, ← h1]
  refine Finset.sum_congr rfl fun ω' _ => ?_
  have iff : pair (fun ω => mask (t.val + 1) ω.1) (pair (fun ω => ω.2 t) fun ω => mask t.val ω.2) ω'
      = (mask (t.val + 1) ω.1, (s, mask t.val ω.2)) ↔ mask (t.val + 1) ω'.1 = mask (t.val + 1) ω.1
        ∧ mask (t.val + 1) ω'.2 = mask (t.val + 1) (Function.update ω.2 t s) := by
    rw [RevealingGoals.mask_succ_eq_update_iff t.val t.isLt]
    simp only [pair, Prod.mk.injEq, Fin.eta]
    tauto
  by_cases h : mask (t.val + 1) ω'.1 = mask (t.val + 1) ω.1
      ∧ mask (t.val + 1) ω'.2 = mask (t.val + 1) (Function.update ω.2 t s)
  · rw [ite_eq_left h, ite_eq_left (iff.2 h)]
    rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h (iff.1 h')]

/-- **directed information along a play**: the mean of the logarithms of all chances of the channel,
plus the entropy of the course of the states.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`: `S` is finite; `Ah` is finite
* `T`: a natural number (implicit)
* `κ`, `s₀`, `q`: the channel, the first state and the policy

The result is the equation. -/
theorem dirInfo_roll (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) :
    RevealingGoals.dirInfo (roll κ s₀ q) Prod.fst Prod.snd
      = ∑ ω, rollW κ s₀ q ω * ∑ t, log2 ((κ (prevState s₀ ω.2 t) (ω.1 t)).p (ω.2 t))
        + (roll κ s₀ q).H Prod.snd := by
  classical
  set μ := roll κ s₀ q with hμ
  have step : ∀ t : Fin T,
      μ.condMI (fun ω => mask (t.val + 1) ω.1) (fun ω => ω.2 t) (fun ω => mask t.val ω.2)
        = ∑ ω, rollW κ s₀ q ω * log2 ((κ (prevState s₀ ω.2 t) (ω.1 t)).p (ω.2 t))
          + (μ.H (fun ω => mask (t.val + 1) ω.2) - μ.H fun ω => mask t.val ω.2) := by
    intro t
    have e2 : μ.H (pair (fun ω => ω.2 t) fun ω => mask t.val ω.2)
        = μ.H fun ω => mask (t.val + 1) ω.2 := by
      refine μ.H_eq_of_fiber_iff fun ω ω' => ?_
      have h := RevealingGoals.mask_succ_eq_update_iff t.val t.isLt ω'.2 ω.2 (ω.2 t)
      rw [Fin.eta, Function.update_eq_self] at h
      rw [h]
      simp only [pair, Prod.mk.injEq]
      tauto
    have e1 : μ.H (pair (fun ω => mask (t.val + 1) ω.1) fun ω => mask t.val ω.2)
        - μ.H (pair (fun ω => mask (t.val + 1) ω.1)
          (pair (fun ω => ω.2 t) fun ω => mask t.val ω.2))
        = ∑ ω, rollW κ s₀ q ω * log2 ((κ (prevState s₀ ω.2 t) (ω.1 t)).p (ω.2 t)) := by
      rw [μ.H_eq_neg_expect_log, μ.H_eq_neg_expect_log, neg_sub_neg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      show rollW κ s₀ q ω * _ - rollW κ s₀ q ω * _ = _
      rcases (RevealingGoals.rollW_nonneg κ s₀ q ω).eq_or_lt with h0 | h0
      · rw [← h0]
        ring
      rw [← mul_sub]
      congr 1
      have l3 := law_roll_step κ s₀ q t ω
      have l2 := μ.law_triple_sum_mid (fun ω => mask (t.val + 1) ω.1) (fun ω => ω.2 t)
        (fun ω => mask t.val ω.2) (mask (t.val + 1) ω.1) (mask t.val ω.2)
      simp only [hμ, l3, ← Finset.mul_sum, FinProb.sum_one, mul_one] at l2
      have p3 : 0 < μ.law (pair (fun ω => mask (t.val + 1) ω.1)
          (pair (fun ω => ω.2 t) fun ω => mask t.val ω.2)) (pair (fun ω => mask (t.val + 1) ω.1)
          (pair (fun ω => ω.2 t) fun ω => mask t.val ω.2) ω) := μ.law_apply_pos_of_pos _ h0
      have l3' := l3 (ω.2 t)
      have p3' := p3
      rw [show pair (fun ω : (Fin T → Ah) × (Fin T → S) => mask (t.val + 1) ω.1)
          (pair (fun ω => ω.2 t) fun ω => mask t.val ω.2) ω
          = (mask (t.val + 1) ω.1, (ω.2 t, mask t.val ω.2)) from rfl, hμ, l3'] at p3' ⊢
      rw [show pair (fun ω : (Fin T → Ah) × (Fin T → S) => mask (t.val + 1) ω.1)
          (fun ω => mask t.val ω.2) ω = (mask (t.val + 1) ω.1, mask t.val ω.2) from rfl, ← l2]
      have k0 := right_ne_zero_of_mul p3'.ne'
      have w0 := left_ne_zero_of_mul p3'.ne'
      rw [log2, Real.logb_mul w0 k0, add_sub_cancel_left]
    unfold FinProb.condMI
    rw [e2]
    linarith
  unfold RevealingGoals.dirInfo
  rw [Finset.sum_congr rfl fun t _ => step t, Finset.sum_add_distrib, Finset.sum_comm]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun ω _ => (Finset.mul_sum _ _ _).symm) ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => μ.H (fun ω => mask (i + 1) ω.2)
    - μ.H fun ω => mask i ω.2) T, Finset.sum_range_sub fun i => μ.H fun ω => mask i ω.2]
  have h0 : μ.H (fun ω => mask 0 ω.2) = 0 := by
    have : (fun ω : (Fin T → Ah) × (Fin T → S) => mask 0 ω.2) = fun _ _ => none :=
      funext fun ω => funext fun i => by simp [mask]
    rw [this]
    exact μ.H_const _
  have hT : μ.H (fun ω => mask T ω.2) = μ.H Prod.snd := μ.H_eq_of_fiber_iff fun ω ω' =>
    RevealingGoals.mask_eq_mask_iff_of_le le_rfl
  rw [h0, hT, sub_zero]

end GoalFree

end SafeAgents
