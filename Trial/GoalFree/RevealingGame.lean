import RevealingGoals.Bridge
import Trial.GoalFree.RevealingPlay
import Trial.GoalFree.RoundsCapacity

/-!
# The capacity of the goal-revelation paper is the one of the whole play (trial, for review)

The library `RevealingGoals/` is the Lean development of Ruiz-Serra, Gavenčiak and Heitzig (2026,
arXiv:2611.07247). Its measure `empow κ s₀ T` for plays of `T` rounds is the greatest directed
information from the acts to the states, over all ways to draw the acts at random; each act may
depend on all that was seen before. In this folder a play of several rounds is a tree, whose
outcomes are the whole courses and whose plans are policies (`untilEnd`), and `klyubin` is the
capacity from plans to outcomes.

* `empow_eq_klyubin`: the two agree, for the play as a tree (`playTree`);
* `game_chain`: so the chain of the paper, from the capabilities for disjoint goals through goal
  revelation and directed information to its capacity, ends in `klyubin` of the play, and this is at
  most the individual power that counts all courses as goals.

**Status**: proved with the standard axioms only; no `sorry`. The definitions `stepMenu` and
`playTree` are for review.
-/

namespace SafeAgents

open Pool
open RevealingGoals (FinProb Policy roll rollW prevState log2)

namespace GoalFree

variable {S Ah : Type} [Fintype S] [Fintype Ah] {T : ℕ}

/-! ### The play as a tree -/

/-- **One round as a menu**: the plans are the acts, the outcomes the next states.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `κ`: the channel from state and act to the next state
* `s`: the state

The result is a menu. -/
noncomputable abbrev stepMenu [Nonempty Ah] (κ : S → Ah → FinProb S) (s : S) : Menu S :=
  ⟨Ah, fun a x => (κ s a).p x⟩

/-- **A play of the paper as a tree**: `T` rounds; the waypoints are the states, all volumes are 1
and all times 0.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `κ`: the channel from state and act to the next state
* the last arguments: the number of rounds, and the state at the start

The result is a tree. -/
noncomputable def playTree [Nonempty Ah] (κ : S → Ah → FinProb S) : ℕ → S → Tree
  | 0, _ => .stop
  | T + 1, s => .round S (stepMenu κ s) (fun _ => 1) (fun _ => 0) (playTree κ T)

variable [Nonempty Ah] (κ : S → Ah → FinProb S)

/-- the laws of one round.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `κ`: the channel
* `s`: the state

The result is the property. -/
theorem stepMenu_ok (s : S) : (stepMenu κ s).Ok := fun a => ⟨(κ s a).nonneg, (κ s a).sum_one⟩

/-- the laws of the play.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `T`: a natural number
* `s`: a situation
* `κ`: the channel
* the last arguments: the number of rounds, and the state at the start

The result is the property. -/
theorem playTree_ok : ∀ (T : ℕ) (s : S), (playTree κ T s).Ok
  | 0, _ => trivial
  | T + 1, s => ⟨stepMenu_ok κ s, fun _ => one_pos, fun _ => le_rfl, playTree_ok T⟩

/-- the capacity of the play by its recursion over the rounds.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `κ`: the channel
* `T`: the number of rounds
* `s`: the state at the start

The result is a real, in bits. -/
noncomputable def playValue (T : ℕ) (s : S) : ℝ := roundsCapacity 1 0 1 (playTree κ T s)

/-- it is Klyubin's empowerment of the play as one situation.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `κ`: the channel
* `T`: the number of rounds
* `s`: the state at the start

The result is the equation. -/
theorem playValue_eq (T : ℕ) (s : S) : playValue κ T s = klyubin (untilEnd (playTree κ T s)) := by
  rw [playValue, roundsCapacity_one 1 0 (playTree_ok κ T s), regKlyubin_one]

/-- one round of the recursion.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `κ`: the channel
* `T`: the number of rounds after this one
* `s`: the state

The result is the equation. -/
theorem playValue_succ (T : ℕ) (s : S) : playValue κ (T + 1) s
    = planCapacity (stepMenu κ s) fun a => ∑ x, (κ s a).p x * playValue κ T x := by
  show planCapacity (stepMenu κ s) _ = _
  refine congrArg _ (funext fun a => ?_)
  show planWorth 1 0 ⟨S, stepMenu κ s, fun _ => 1, fun _ => 0⟩ a
    + 1 * ∑ x, (κ s a).p x * playValue κ T x = _
  simp [planWorth]

/-! ### Laws on the course of the states -/

/-- the law on the courses that draws each state by a law that depends on the state before it and on
the number of rounds that are left.

* `S`: the states (implicit)
* `T`: a natural number
* `c`: these laws: `c T s x` is the chance of `x` after `s`, if `T` rounds follow
* the last arguments: the number of rounds, the state at the start and the course

The result is a chance. -/
def courseLaw (c : ℕ → S → S → ℝ) : (T : ℕ) → S → (Fin T → S) → ℝ
  | 0, _, _ => 1
  | T + 1, s, x => c T s (x 0) * courseLaw c T (x 0) (Fin.tail x)

/-- the sum of the logarithms of the chances along a course; the arguments are those of
`courseLaw`. The result is a real, in bits.

* `S`: the states (implicit)
* `c`: an element of `ℕ → S → S → ℝ`
* `T`: a natural number -/
noncomputable def courseBits (c : ℕ → S → S → ℝ) : (T : ℕ) → S → (Fin T → S) → ℝ
  | 0, _, _ => 0
  | T + 1, s, x => log2 (c T s (x 0)) + courseBits c T (x 0) (Fin.tail x)

variable {c : ℕ → S → S → ℝ}

/-- it is a law.

* `S`: the states (implicit)
* `[Fintype S]`: `S` is finite
* `T`: a natural number
* `s`: a situation
* `hc`: `∀ (T : ℕ) (s : S), GoalFree.IsLaw (c T s)`
* `c`: the laws of the steps (implicit), with `hc`: they are laws
* the last arguments: the number of rounds, and the state at the start

The result is the property. -/
theorem courseLaw_isLaw (hc : ∀ T s, IsLaw (c T s)) : ∀ (T : ℕ) (s : S), IsLaw (courseLaw c T s)
  | 0, _ => ⟨fun _ => zero_le_one, by simp [courseLaw]⟩
  | T + 1, s => by
    refine ⟨fun x => mul_nonneg ((hc T s).1 _) ((courseLaw_isLaw hc T _).1 _), ?_⟩
    rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
    have h : ∀ (x : S) (u : Fin T → S), courseLaw c (T + 1) s (Fin.consEquiv (fun _ => S) (x, u))
        = c T s x * courseLaw c T x u := fun _ _ => rfl
    simp only [h, ← Finset.mul_sum, (courseLaw_isLaw hc T _).2, mul_one, (hc T s).2]

omit [Fintype S] in
/-- the sum of the logarithms is the logarithm of the chance, where this is not 0.

* `S`: the states (implicit)
* `T`: a natural number
* `s`: a situation (implicit)
* `x`: the course (implicit)
* `c`: the laws of the steps (implicit)
* the last arguments: the number of rounds, the state at the start (implicit), the course (implicit)
  and the condition

The result is the equation. -/
theorem courseBits_eq : ∀ (T : ℕ) {s : S} {x : Fin T → S}, courseLaw c T s x ≠ 0 →
    courseBits c T s x = log2 (courseLaw c T s x)
  | 0, _, _, _ => Real.logb_one.symm
  | T + 1, s, x, h => by
    have h1 : c T s (x 0) * courseLaw c T (x 0) (Fin.tail x) ≠ 0 := h
    show log2 (c T s (x 0)) + courseBits c T (x 0) (Fin.tail x)
      = Real.logb 2 (c T s (x 0) * courseLaw c T (x 0) (Fin.tail x))
    rw [courseBits_eq T (right_ne_zero_of_mul h1),
      Real.logb_mul (left_ne_zero_of_mul h1) (right_ne_zero_of_mul h1)]

omit [Nonempty Ah] in
/-- what can happen in the play has a positive chance under the law on courses, if the laws of the
steps cover the channel.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`: `S` is finite; `Ah` is finite
* `T`: a natural number
* `s`: a situation (implicit)
* `q`: the policy (implicit)
* `ω`: an element of `(Fin T → Ah) × (Fin T → S)`
* `hc`: `∀ (T : ℕ) (s : S), GoalFree.IsLaw (c T s)`
* `hcov`: `∀ (T : ℕ) (s : S) (a : Ah) (x : S), c T s x = 0 → (κ s a).p x = 0`
* `κ`: the channel
* `c`: the laws of the steps (implicit), with `hc`: they are laws, `hcov`: they cover the channel
* the last arguments: the number of rounds, the state at the start (implicit), the policy
  (implicit), the play (implicit), and the condition that the play has a positive chance

The result is the inequality. -/
theorem courseLaw_pos (hc : ∀ T s, IsLaw (c T s))
    (hcov : ∀ T s a x, c T s x = 0 → (κ s a).p x = 0) : ∀ (T : ℕ) {s : S} {q : Policy S Ah T}
    {ω : (Fin T → Ah) × (Fin T → S)}, rollW κ s q ω ≠ 0 → 0 < courseLaw c T s ω.2
  | 0, _, _, _, _ => one_pos
  | T + 1, s, q, ω, h => by
    have e : ω = (Fin.cons (ω.1 0) (Fin.tail ω.1), Fin.cons (ω.2 0) (Fin.tail ω.2)) := by
      rw [Fin.cons_self_tail, Fin.cons_self_tail]
    rw [e, rollW_cons κ s q (ω.1 0) (ω.2 0) (Fin.tail ω.1, Fin.tail ω.2)] at h
    have h1 := right_ne_zero_of_mul h
    exact mul_pos (lt_of_le_of_ne ((hc T s).1 _) fun h0 => left_ne_zero_of_mul h1
      (hcov T s _ _ h0.symm)) (courseLaw_pos hc hcov T (right_ne_zero_of_mul h1))

/-! ### The two bounds -/

omit [Nonempty Ah] in
/-- **one round of the mean of the logarithms** of the chances of the channel over those of a law on
courses: the relative entropy of the round, and the mean of the same number for the rest.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`: `S` is finite; `Ah` is finite
* `κ`: the channel
* `c`: the laws of the steps (implicit)
* `T`: the number of rounds after the first
* `s`: the state at the start
* `q`: the policy
* `hcov`: the law of the first step covers every act that the policy can draw first

The result is the equation. -/
theorem sum_bits_succ (T : ℕ) (s : S) (q : Policy S Ah (T + 1))
    (hcov : ∀ a, (q 0 (fun _ => none) fun _ => none).p a ≠ 0 →
      ∀ x, c T s x = 0 → (κ s a).p x = 0) :
    ∑ ω, rollW κ s q ω * (∑ t, log2 ((κ (prevState s ω.2 t) (ω.1 t)).p (ω.2 t))
      - courseBits c (T + 1) s ω.2)
      = ∑ a, (q 0 (fun _ => none) fun _ => none).p a
        * (relEnt (fun x => (κ s a).p x) (c T s) + ∑ x, (κ s a).p x
          * ∑ ω, rollW κ x (restPolicy q a x) ω
            * (∑ t, log2 ((κ (prevState x ω.2 t) (ω.1 t)).p (ω.2 t)) - courseBits c T x ω.2)) := by
  rw [sum_rollW_succ]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : (q 0 (fun _ => none) fun _ => none).p a = 0
  · rw [ha, zero_mul, zero_mul]
  refine congrArg _ ?_
  rw [relEnt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_add]
  by_cases h : (κ s a).p x = 0
  · rw [h, zero_mul, zero_mul]
  refine congrArg _ ?_
  have e : ∀ ω : (Fin T → Ah) × (Fin T → S),
      ∑ t : Fin (T + 1), log2 ((κ (prevState s (Fin.cons x ω.2 : Fin (T + 1) → S) t)
          ((Fin.cons a ω.1 : Fin (T + 1) → Ah) t)).p ((Fin.cons x ω.2 : Fin (T + 1) → S) t))
        - courseBits c (T + 1) s (Fin.cons x ω.2)
      = Real.logb 2 ((κ s a).p x / c T s x)
        + (∑ t, log2 ((κ (prevState x ω.2 t) (ω.1 t)).p (ω.2 t)) - courseBits c T x ω.2) := by
    intro ω
    have b : courseBits c (T + 1) s (Fin.cons x ω.2) = log2 (c T s x) + courseBits c T x ω.2 := rfl
    rw [Fin.sum_univ_succ, b, Real.logb_div h fun h0 => h (hcov a ha x h0)]
    simp only [Fin.cons_succ, prevState_cons_succ, Fin.cons_zero]
    show log2 ((κ s a).p x) + _ - _ = _
    ring
  simp only [e, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [RevealingGoals.rollW_sum_one, one_mul]

omit [Nonempty Ah] in
/-- if each round is worth at most `v`, by the recursion of the play, then so is the whole play.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`: `S` is finite; `Ah` is finite
* `T`: a natural number
* `s`: a situation
* `q`: the policy
* `h0`: `∀ (s : S), v 0 s = 0`
* `hcov`: `∀ (T : ℕ) (s : S) (a : Ah) (x : S), c T s x = 0 → (κ s a).p x = 0`
* `κ`: the channel
* `c`: the laws of the steps (implicit), with `hcov`: they cover the channel
* `v`: the values (implicit): `v T s` for `T` rounds from the state `s`, with `h0`: 0 at the end
* `hstep`: for every act, relative entropy and mean later value are at most the value
* the last arguments: the number of rounds, the state at the start, the policy

The result is the inequality. -/
theorem sum_bits_le {v : ℕ → S → ℝ} (hcov : ∀ T s a x, c T s x = 0 → (κ s a).p x = 0)
    (h0 : ∀ s, v 0 s = 0) (hstep : ∀ T s a, relEnt (fun x => (κ s a).p x) (c T s)
      + ∑ x, (κ s a).p x * v T x ≤ v (T + 1) s) : ∀ (T : ℕ) (s : S) (q : Policy S Ah T),
    ∑ ω, rollW κ s q ω * (∑ t, log2 ((κ (prevState s ω.2 t) (ω.1 t)).p (ω.2 t))
      - courseBits c T s ω.2) ≤ v T s
  | 0, s, q => by
    rw [h0]
    refine le_of_eq (Finset.sum_eq_zero fun ω _ => ?_)
    simp [courseBits]
  | T + 1, s, q => by
    rw [sum_bits_succ κ T s q fun a _ => hcov T s a]
    have le : ∀ a, relEnt (fun x => (κ s a).p x) (c T s) + ∑ x, (κ s a).p x
        * ∑ ω, rollW κ x (restPolicy q a x) ω
          * (∑ t, log2 ((κ (prevState x ω.2 t) (ω.1 t)).p (ω.2 t)) - courseBits c T x ω.2)
        ≤ v (T + 1) s := fun a =>
      (add_le_add le_rfl (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (sum_bits_le hcov h0 hstep T x _) ((κ s a).nonneg x))).trans (hstep T s a)
    refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (le a)
      ((q 0 _ _).nonneg a)).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, FinProb.sum_one, one_mul]

/-- **no policy gets more directed information than the recursion of the play gives.**

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `κ`: the channel
* `T`: the number of rounds
* `s`: the state at the start
* `q`: the policy

The result is the inequality. -/
theorem dirInfo_le_playValue (T : ℕ) (s : S) (q : Policy S Ah T) :
    RevealingGoals.dirInfo (roll κ s q) Prod.fst Prod.snd ≤ playValue κ T s := by
  classical
  choose c hc hcov hle using fun (T : ℕ) (s : S) => exists_planCenter (stepMenu_ok κ s)
    fun a => ∑ x, (κ s a).p x * playValue κ T x
  have hcov' : ∀ T s a x, c T s x = 0 → (κ s a).p x = 0 := fun T s a => hcov T s a
  have up := sum_bits_le κ hcov' (v := playValue κ) (fun _ => rfl)
    (fun T s a => (hle T s a).trans (playValue_succ κ T s).ge) T s q
  refine le_trans ?_ up
  set μ := roll κ s q with hμ
  have pos : ∀ ω, 0 < μ.p ω → 0 < courseLaw c T s ω.2 := fun ω h =>
    courseLaw_pos κ hc hcov' T h.ne'
  have posl : ∀ ω, 0 < μ.p ω → 0 < μ.law Prod.snd ω.2 := fun ω h =>
    μ.law_apply_pos_of_pos Prod.snd h
  have gibbs := μ.gibbs_expect (fun ω => courseLaw c T s ω.2 / μ.law Prod.snd ω.2)
    (fun ω h => div_pos (pos ω h) (posl ω h)) (by
      rw [← μ.sum_law_mul Prod.snd fun x => courseLaw c T s x / μ.law Prod.snd x]
      refine (Finset.sum_le_sum fun x _ => ?_).trans (courseLaw_isLaw hc T s).2.le
      by_cases h0 : μ.law Prod.snd x = 0
      · rw [h0, zero_mul]
        exact (courseLaw_isLaw hc T s).1 x
      · exact (mul_div_cancel₀ _ h0).le)
  have e : ∀ ω, μ.p ω * log2 (courseLaw c T s ω.2 / μ.law Prod.snd ω.2)
      = rollW κ s q ω * courseBits c T s ω.2 - μ.p ω * log2 (μ.law Prod.snd ω.2) := by
    intro ω
    rcases (μ.nonneg ω).eq_or_lt with h0 | h0
    · have h1 : rollW κ s q ω = 0 := h0.symm
      rw [← h0, h1]
      ring
    · rw [courseBits_eq T (pos ω h0).ne', log2, Real.logb_div (pos ω h0).ne' (posl ω h0).ne',
        mul_sub]
      rfl
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_sub_distrib] at gibbs
  rw [dirInfo_roll, ← hμ, μ.H_eq_neg_expect_log]
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith

/-! ### A policy that attains the value -/

/-- **a best way to draw the next act**, for a given number of rounds that follow: one that attains
the capacity in the recursion of the play.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `κ`: the channel
* `T`: the number of rounds after this one
* `s`: the state

The result is a probability law on the acts. -/
noncomputable def bestDraw (T : ℕ) (s : S) : FinProb Ah :=
  let h := exists_planCapacity (stepMenu_ok κ s) fun a => ∑ x, (κ s a).p x * playValue κ T x
  ⟨h.choose, h.choose_spec.1.1, h.choose_spec.1.2⟩

/-- it attains the value of the play.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `κ`: the channel
* `T`: the number of rounds after this one
* `s`: the state

The result is the equation. -/
theorem playValue_bestDraw (T : ℕ) (s : S) : playValue κ (T + 1) s
    = info (stepMenu κ s) (bestDraw κ T s).p
      + ∑ a, (bestDraw κ T s).p a * ∑ x, (κ s a).p x * playValue κ T x :=
  (playValue_succ κ T s).trans (exists_planCapacity (stepMenu_ok κ s)
    fun a => ∑ x, (κ s a).p x * playValue κ T x).choose_spec.2

/-- **the policy that draws every act in this way**. It reads the present state and the number of
rounds that are left, and nothing else.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `T`: a natural number
* `κ`: the channel
* the last arguments: the number of rounds, and the state at the start

The result is a policy. -/
noncomputable def bestPolicy : (T : ℕ) → S → Policy S Ah T
  | 0, _ => fun t => t.elim0
  | T + 1, s => fun t ma mx => Fin.cases (motive := fun _ => FinProb Ah) (bestDraw κ T s)
      (fun t' => bestPolicy T ((mx 0).getD s) t' (Fin.tail ma) (Fin.tail mx)) t

/-- the law of the next state under it.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `κ`: the channel
* `T`: the number of rounds after this one
* `s`: the state
* `x`: the next state

The result is a chance. -/
noncomputable def bestStep (T : ℕ) (s x : S) : ℝ := play (stepMenu κ s) (bestDraw κ T s).p x

/-- a mean over the course of the states under this policy.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `T`: a natural number
* `s`: a situation
* `f`: an element of `(Fin T → S) → ℝ`
* `κ`: the channel
* the last arguments: the number of rounds, the state at the start, and the number to average

The result is the equation. -/
theorem sum_bestPolicy : ∀ (T : ℕ) (s : S) (f : (Fin T → S) → ℝ),
    ∑ ω, rollW κ s (bestPolicy κ T s) ω * f ω.2 = ∑ x, courseLaw (bestStep κ) T s x * f x
  | 0, s, f => by
    rw [Fintype.sum_prod_type]
    simp [rollW, courseLaw]
  | T + 1, s, f => by
    rw [sum_rollW_succ κ s _ fun ω => f ω.2, ← (Fin.consEquiv fun _ => S).sum_comp,
      Fintype.sum_prod_type]
    have h1 : ∀ (a : Ah) (x : S), ∑ ω, rollW κ x (restPolicy (bestPolicy κ (T + 1) s) a x) ω
        * f (Fin.cons x ω.2) = ∑ u, courseLaw (bestStep κ) T x u * f (Fin.cons x u) := fun a x =>
      sum_bestPolicy T x fun u => f (Fin.cons x u)
    have h2 : ∀ (x : S) (u : Fin T → S),
        courseLaw (bestStep κ) (T + 1) s (Fin.consEquiv (fun _ => S) (x, u))
          * f (Fin.consEquiv (fun _ => S) (x, u))
        = bestStep κ T s x * (courseLaw (bestStep κ) T x u * f (Fin.cons x u)) := fun x u =>
      mul_assoc _ _ _
    simp only [h1, h2, ← Finset.mul_sum]
    show ∑ a, (bestDraw κ T s).p a * _ = ∑ x, (∑ a, (bestDraw κ T s).p a * (κ s a).p x) * _
    simp only [Finset.sum_mul, Finset.mul_sum (s := (Finset.univ : Finset S)), ← mul_assoc]
    exact Finset.sum_comm

/-- so the course of the states has this law.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `κ`: the channel
* `T`: the number of rounds
* `s`: the state at the start
* `x`: the course

The result is the equation. -/
theorem law_bestPolicy (T : ℕ) (s : S) (x : Fin T → S) :
    (roll κ s (bestPolicy κ T s)).law Prod.snd x = courseLaw (bestStep κ) T s x := by
  classical
  have h := sum_bestPolicy κ T s fun u => if u = x then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  refine Eq.trans (Finset.sum_congr rfl fun ω _ => ?_) h
  by_cases hx : ω.2 = x
  · rw [ite_eq_left hx, ite_eq_left hx]
    rfl
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- the mean of the logarithms under this policy is the value of the play.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `T`: a natural number
* `s`: a situation
* `κ`: the channel
* the last arguments: the number of rounds, and the state at the start

The result is the equation. -/
theorem sum_bits_bestPolicy : ∀ (T : ℕ) (s : S), ∑ ω, rollW κ s (bestPolicy κ T s) ω
    * (∑ t, log2 ((κ (prevState s ω.2 t) (ω.1 t)).p (ω.2 t)) - courseBits (bestStep κ) T s ω.2)
      = playValue κ T s
  | 0, s => Finset.sum_eq_zero fun ω _ => by simp [courseBits]
  | T + 1, s => by
    rw [sum_bits_succ κ T s, playValue_bestDraw, info, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_add]
      refine congrArg _ (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun x _ => congrArg _ ?_))
      exact sum_bits_bestPolicy T x
    · intro a ha x hx
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        mul_nonneg ((bestDraw κ T s).nonneg a) ((κ s a).nonneg x)).1 hx a (Finset.mem_univ a)
      exact (mul_eq_zero.1 h).resolve_left ha

/-- **the directed information under this policy is the value of the play.**

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `κ`: the channel
* `T`: the number of rounds
* `s`: the state at the start

The result is the equation. -/
theorem dirInfo_bestPolicy (T : ℕ) (s : S) :
    RevealingGoals.dirInfo (roll κ s (bestPolicy κ T s)) Prod.fst Prod.snd = playValue κ T s := by
  classical
  rw [← sum_bits_bestPolicy κ T s, dirInfo_roll, FinProb.H_eq_neg_expect_log, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [mul_sub]
  refine congrArg₂ (· - ·) rfl ?_
  rcases (RevealingGoals.rollW_nonneg κ s (bestPolicy κ T s) ω).eq_or_lt with h0 | h0
  · have h1 : (roll κ s (bestPolicy κ T s)).p ω = 0 := h0.symm
    rw [h1, ← h0, zero_mul, zero_mul]
  · have h1 : 0 < (roll κ s (bestPolicy κ T s)).law Prod.snd ω.2 :=
      FinProb.law_apply_pos_of_pos _ Prod.snd h0
    rw [law_bestPolicy] at h1 ⊢
    rw [courseBits_eq T h1.ne']
    rfl

/-! ### The two capacities agree -/

/-- **the capacity of the goal-revelation paper is Klyubin's empowerment of the whole play**: the
greatest directed information from the acts to the states, over all policies, is the capacity from
the plans for the whole play to its courses.

* `S`, `Ah`: the states, the human's actions (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`: `S` is finite; `Ah` is finite; `Ah` is not empty
* `κ`: the channel from state and act to the next state
* `T`: the number of rounds
* `s`: the state at the start

The result is the equation. -/
theorem empow_eq_klyubin (T : ℕ) (s : S) :
    RevealingGoals.empow κ s T = klyubin (untilEnd (playTree κ T s)) := by
  rw [← playValue_eq]
  have : Nonempty (Policy S Ah T) := ⟨bestPolicy κ T s⟩
  exact le_antisymm (ciSup_le fun q => dirInfo_le_playValue κ T s q)
    ((dirInfo_bestPolicy κ T s).ge.trans (le_ciSup (f := fun q : Policy S Ah T =>
      RevealingGoals.dirInfo (roll κ s q) Prod.fst Prod.snd)
      ⟨playValue κ T s, by rintro _ ⟨q, rfl⟩; exact dirInfo_le_playValue κ T s q⟩ _))

/-- **the chain of the paper, up to the individual power that counts courses.** For goals that are
disjoint sets of courses, with equal prior chances: a bound from the capabilities is at most the
revelation of the goal by the course; this is at most the directed information; this is at most
Klyubin's empowerment of the play; and this is at most the individual power of the play, for the
exponent 1 and no discount.

* `S`, `Ah`, `𝒢`: the states, the human's actions, the goals (implicit)
* `[Fintype S]`, `[Fintype Ah]`, `[Nonempty Ah]`, `[Fintype 𝒢]`, `[Nonempty 𝒢]`: `S` is finite; `Ah`
  is finite; `Ah` is not empty; `𝒢` is finite; `𝒢` is not empty
* `T`: a natural number (implicit)
* `hdisj`, `hγ0`, `hγ1`, `hζ`: `∀ (g g' : 𝒢), g ≠ g' → Disjoint (sat g) (sat g')`; `0 ≤ γ`; `γ ≤ 1`;
  `1 ≤ ζ`
* `G`: the game of the paper (channel, first state, prior law of the goal, policy for each goal)
* `hprior`: all goals have the same prior chance
* `sat`: the set of courses that satisfy each goal, with `hdisj`: they are disjoint
* `γ`: the discount in the capabilities (implicit), with `hγ0`, `hγ1`: it lies between 0 and 1
* `ζ`: the exponent in the capabilities (implicit), with `hζ`: at least 1

The result consists of the four inequalities. -/
theorem game_chain {𝒢 : Type} [Fintype 𝒢] [Nonempty 𝒢] (G : RevealingGoals.Game S Ah 𝒢 T)
    (hprior : G.prior = RevealingGoals.uniform 𝒢) (sat : 𝒢 → Finset (Fin (T + 1) → S))
    (hdisj : ∀ g g', g ≠ g' → Disjoint (sat g) (sat g')) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {ζ : ℝ} (hζ : 1 ≤ ζ) :
    RevealingGoals.floorB ζ (G.capability sat γ) ≤ G.rev ∧ G.rev ≤ G.dirInfo
      ∧ G.dirInfo ≤ klyubin (untilEnd (playTree G.κ T G.s₀))
      ∧ klyubin (untilEnd (playTree G.κ T G.s₀)) ≤ power 1 0 (untilEnd (playTree G.κ T G.s₀)) := by
  obtain ⟨h1, h2, h3⟩ := G.bridge_chain hprior sat hdisj hγ0 hγ1 hζ
  refine ⟨h1, h2, h3.trans (empow_eq_klyubin G.κ T G.s₀).le, ?_⟩
  have h := regKlyubin_le one_pos 0 (ok_untilEnd (playTree_ok G.κ T G.s₀))
  rwa [regKlyubin_one, one_mul] at h

end GoalFree

end SafeAgents
