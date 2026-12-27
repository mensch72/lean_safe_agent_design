import Trial.Rules.PrincipalsPlayGain
import Trial.Rules.VersionsHint

/-!
# Uncertain wishes over a whole play: the mean, and what a hint can cost

A **play with signs** (`Quest`) is a finite tree of choices of the robot and of events that it sees.
How probable an event is may depend on the type of the principal. So an event, for example something
that the principal does, can tell the robot something about the type.

`Quest.meanWay` is the way in which the proposed rule helps: in each choice an action has a
probability proportional to `exp(α q)`, where `q` is the mean, over the belief at that moment, of
how good the end will be, given how the robot goes on, with what it will have seen by then. The
belief changes by Bayes' rule. The definition works with weights that need not add up to 1. After an
event each weight is multiplied by the probability of the event for this type. So nobody has to
divide, except in the exponent.

* **`Quest.mean_near_most`**: on average over the belief the robot stays at most `steps T / α` below
  the most that it could do for the principal with what it knows and will see (`Quest.most`). Here
  `steps T` is the greatest sum of the numbers `log N` on a way through the play, for choices
  between `N` actions.
* **`Quest.hint_loss_le`**: so a hint before the play lowers the mean by at most `steps T / α`. For
  a robot that always did the best it could never lower it (`Quest.most_mix`). `WishesAsk.lean`
  shows that it can for a soft one.

Definitions: `Quest`, `Quest.Ok`, `Quest.meanWay`, `Quest.most`, `Quest.steps`.
-/

namespace SafeAgents.Constrained

open Finset

/-- **a play with signs**: a finite tree of choices of the robot and of events that it sees and
whose probabilities may depend on the type of the principal.

* `Θ`: the types of the principal
* `Ω`: the ends of the play

The result is a type. -/
inductive Quest (Θ Ω : Type) : Type
  /-- the play has ended.

  * `ω`: the end that has been reached -/
  | done (ω : Ω) : Quest Θ Ω
  /-- the robot chooses an action.

  * `n`: one less than the number of actions
  * `next`: the rest of the play after each action -/
  | robot (n : ℕ) (next : Fin (n + 1) → Quest Θ Ω) : Quest Θ Ω
  /-- something happens that the robot sees. How probable it is may depend on the type.

  * `n`: one less than the number of events
  * `p`: for each type, the probability of each event
  * `next`: the rest of the play after each event -/
  | sign (n : ℕ) (p : Θ → Fin (n + 1) → ℝ) (next : Fin (n + 1) → Quest Θ Ω) : Quest Θ Ω

namespace Quest

open Course (soft soft_law soft_pos soft_loss soft_one alone)

variable {Θ Ω : Type}

/-- for each type the probabilities of the events in the play are laws.

* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)

The result is a proposition about a play. -/
def Ok : Quest Θ Ω → Prop
  | done _ => True
  | robot _ next => ∀ k, (next k).Ok
  | sign _ p next => (∀ θ, IsLaw (p θ)) ∧ ∀ k, (next k).Ok

/-- **the robot helps by the mean over its belief**: in each choice an action has a probability
proportional to `exp(α q)`, where `q` is the mean over the belief of how good the end is, given how
the robot goes on. A belief is given by weights; their sum need not be 1.

* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength of the help
* `x`: for each type, how good each end is

The result: for a play, the weights `b` of the types and a number `u` for each type and end, the sum
over the types of `b` times the mean of `u` at the end. If the weights add up to 1, this is the mean
over the belief. -/
noncomputable def meanWay [Fintype Θ] (α : ℝ) (x : Θ → Ω → ℝ) :
    Quest Θ Ω → (Θ → ℝ) → (Θ → Ω → ℝ) → ℝ
  | done ω, b, u => ∑ θ, b θ * u θ ω
  | robot _ next, b, u =>
      ∑ k, soft (α / ∑ θ, b θ) (fun j => meanWay α x (next j) b x) k * meanWay α x (next k) b u
  | sign _ p next, b, u => ∑ k, meanWay α x (next k) (fun θ => b θ * p θ k) u

/-- **the most that the robot can do for the principal** with what it knows and will see: in each
choice it takes an action that is best on average over the belief.

* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Θ]`: finitely many types
* `x`: for each type, how good each end is

The result: for a play and the weights of the types, the greatest sum over the types of weight times
mean of `x` at the end. -/
noncomputable def most [Fintype Θ] (x : Θ → Ω → ℝ) : Quest Θ Ω → (Θ → ℝ) → ℝ
  | done ω, b => ∑ θ, b θ * x θ ω
  | robot _ next, b => univ.sup' univ_nonempty fun k => most x (next k) b
  | sign _ p next, b => ∑ k, most x (next k) fun θ => b θ * p θ k

/-- how much choice there is in a play: the greatest sum of the numbers `log N` on a way through it,
for choices between `N` actions.

* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)

The result is a number for each play. -/
noncomputable def steps : Quest Θ Ω → ℝ
  | done _ => 0
  | robot n next => Real.log (n + 1) + univ.sup' univ_nonempty fun k => steps (next k)
  | sign _ _ next => univ.sup' univ_nonempty fun k => steps (next k)

/-- the number `steps` is not negative.

* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `T`: the play

The result is the inequality. -/
theorem steps_nonneg : ∀ T : Quest Θ Ω, 0 ≤ steps T
  | done _ => le_rfl
  | robot n next => by
      have h1 : steps (next 0) ≤ univ.sup' univ_nonempty fun k => steps (next k) :=
        le_sup' (fun k => steps (next k)) (mem_univ 0)
      have h2 : (0 : ℝ) ≤ Real.log (n + 1) := Real.log_nonneg (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
      have h3 := steps_nonneg (next 0)
      show 0 ≤ Real.log (n + 1) + _
      linarith
  | sign n p next => (steps_nonneg (next 0)).trans
      (le_sup' (fun k => steps (next k)) (mem_univ 0))

/-- **a hint cannot lower the most that the robot can do**, on average over what the hint may say.

* `hw`: `∀ (σ : S), 0 ≤ w σ`
* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Θ]`: finitely many types
* `S`: what the hint may say (implicit)
* `[Fintype S]`: finitely many hints
* `x`: for each type, how good each end is
* `w`: the chance of each hint (implicit), with `hw`: not negative
* `T`: the play
* `b`: the weights of the types after each hint

The result: without the hint the most is at most the mean of what it is after the hint. -/
theorem most_mix [Fintype Θ] {S : Type} [Fintype S] (x : Θ → Ω → ℝ) {w : S → ℝ}
    (hw : ∀ σ, 0 ≤ w σ) : ∀ (T : Quest Θ Ω) (b : S → Θ → ℝ),
      most x T (fun θ => ∑ σ, w σ * b σ θ) ≤ ∑ σ, w σ * most x T (b σ)
  | done ω, b => by
      simp only [most, sum_mul, mul_sum]
      rw [sum_comm]
      exact le_of_eq (sum_congr rfl fun σ _ => sum_congr rfl fun θ _ => by ring)
  | robot n next, b => sup'_le _ _ fun k _ => (most_mix x hw (next k) b).trans
      (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
        (le_sup' (fun k => most x (next k) (b σ)) (mem_univ k)) (hw σ))
  | sign n p next, b => by
      show ∑ k, most x (next k) (fun θ => (∑ σ, w σ * b σ θ) * p θ k) ≤
        ∑ σ, w σ * ∑ k, most x (next k) fun θ => b σ θ * p θ k
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun k _ => ?_
      have e : (fun θ => (∑ σ, w σ * b σ θ) * p θ k) = fun θ => ∑ σ, w σ * (b σ θ * p θ k) :=
        funext fun θ => by
          rw [sum_mul]
          exact sum_congr rfl fun σ _ => by ring
      rw [e]
      exact most_mix x hw (next k) fun σ θ => b σ θ * p θ k

/-- the soft robot does at most as much for the principal as the best one.

* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength of the help
* `x`: for each type, how good each end is
* `T`: the play
* `b`: the belief, as a weight for each type

The result is the inequality. -/
theorem meanWay_le_most [Fintype Θ] (α : ℝ) (x : Θ → Ω → ℝ) :
    ∀ (T : Quest Θ Ω) (b : Θ → ℝ), meanWay α x T b x ≤ most x T b
  | done ω, b => le_rfl
  | robot n next, b => by
      have h := soft_law (α / ∑ θ, b θ) fun j => meanWay α x (next j) b x
      calc ∑ k, soft (α / ∑ θ, b θ) (fun j => meanWay α x (next j) b x) k * meanWay α x (next k) b x
          ≤ ∑ k, soft (α / ∑ θ, b θ) (fun j => meanWay α x (next j) b x) k *
              univ.sup' univ_nonempty fun k => most x (next k) b :=
            sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ((meanWay_le_most α x (next k) b).trans
              (le_sup' (fun k => most x (next k) b) (mem_univ k))) (h.1 k)
        _ = most x (robot n next) b := by rw [← sum_mul, h.2, one_mul, most]
  | sign n p next, b => sum_le_sum fun k _ => meanWay_le_most α x (next k) _

/-- without any weight both sums are 0.

* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength of the help
* `x`: for each type, how good each end is
* `T`: the play

The result is the two equations. -/
theorem zero_belief [Fintype Θ] (α : ℝ) (x : Θ → Ω → ℝ) :
    ∀ T : Quest Θ Ω, meanWay α x T 0 x = 0 ∧ most x T 0 = 0
  | done ω => by simp [meanWay, most]
  | robot n next => by
      constructor
      · show ∑ k, _ * meanWay α x (next k) 0 x = 0
        exact sum_eq_zero fun k _ => by rw [(zero_belief α x (next k)).1, mul_zero]
      · show (univ.sup' univ_nonempty fun k => most x (next k) 0) = 0
        simp only [fun k => (zero_belief α x (next k)).2, sup'_const]
  | sign n p next => by
      have e : ∀ k, (fun θ => (0 : Θ → ℝ) θ * p θ k) = 0 := fun k => funext fun θ => zero_mul _
      constructor
      · show ∑ k, meanWay α x (next k) (fun θ => (0 : Θ → ℝ) θ * p θ k) x = 0
        exact sum_eq_zero fun k _ => by rw [e, (zero_belief α x (next k)).1]
      · show ∑ k, most x (next k) (fun θ => (0 : Θ → ℝ) θ * p θ k) = 0
        exact sum_eq_zero fun k _ => by rw [e, (zero_belief α x (next k)).2]

/-- **how near the soft robot comes to the best one.**

* `hα`: `0 < α`
* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Θ]`: finitely many types
* `α`: the strength of the help (implicit), with `hα`: positive
* `x`: for each type, how good each end is
* `T`: the play (implicit); its probabilities have to be laws

The result: for weights that are not negative, the robot stays below the most by at most the sum of
the weights times `steps T / α`. -/
theorem mean_near_most [Fintype Θ] {α : ℝ} (hα : 0 < α) (x : Θ → Ω → ℝ) :
    ∀ {T : Quest Θ Ω}, T.Ok → ∀ {b : Θ → ℝ}, (∀ θ, 0 ≤ b θ) →
      most x T b - (∑ θ, b θ) * (steps T / α) ≤ meanWay α x T b x
  | done ω, _, b, _ => by simp [most, steps, meanWay]
  | robot n next, h, b, hb => by
      rcases (sum_nonneg fun θ _ => hb θ).eq_or_lt with ht | ht
      · have hb0 : b = 0 := funext fun θ =>
          (sum_eq_zero_iff_of_nonneg fun θ _ => hb θ).1 ht.symm θ (mem_univ θ)
        rw [hb0, (zero_belief α x _).1, (zero_belief α x _).2]
        simp
      · obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' (univ_nonempty (α := Fin (n + 1)))
          fun k => most x (next k) b
        have ih := mean_near_most hα x (h j) hb
        have h1 : steps (next j) ≤ univ.sup' univ_nonempty fun k => steps (next k) :=
          le_sup' (fun k => steps (next k)) (mem_univ j)
        have h2 := soft_loss (fun k => α / (∑ θ, b θ) * meanWay α x (next k) b x) j
        set t := ∑ θ, b θ with htdef
        have e : meanWay α x (robot n next) b x = t / α * ∑ k, soft 1
            (fun k => α / t * meanWay α x (next k) b x) k * (α / t * meanWay α x (next k) b x) := by
          rw [meanWay, ← htdef, soft_one, mul_sum]
          exact sum_congr rfl fun k _ => by field_simp
        have h3 := mul_le_mul_of_nonneg_left h2 (div_pos ht hα).le
        rw [← e] at h3
        have e2 : t / α * (α / t * meanWay α x (next j) b x - Real.log (n + 1)) =
            meanWay α x (next j) b x - t * (Real.log (n + 1) / α) := by field_simp
        rw [e2] at h3
        have h4 : t * (steps (next j) / α) ≤
            t * ((univ.sup' univ_nonempty fun k => steps (next k)) / α) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hα.le) ht.le
        rw [most, hj, steps, add_div, mul_add]
        linarith
  | sign n p next, h, b, hb => by
      have key : ∀ k, most x (next k) (fun θ => b θ * p θ k) -
          (∑ θ, b θ * p θ k) * (steps (sign n p next) / α) ≤
            meanWay α x (next k) (fun θ => b θ * p θ k) x := fun k => by
        have hn : ∀ θ, 0 ≤ b θ * p θ k := fun θ => mul_nonneg (hb θ) ((h.1 θ).1 k)
        have ih := mean_near_most hα x (h.2 k) hn
        have h1 : steps (next k) ≤ steps (sign n p next) :=
          le_sup' (fun k => steps (next k)) (mem_univ k)
        have h2 : (∑ θ, b θ * p θ k) * (steps (next k) / α) ≤
            (∑ θ, b θ * p θ k) * (steps (sign n p next) / α) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 hα.le)
            (sum_nonneg fun θ _ => hn θ)
        linarith
      have e : ∑ k, ∑ θ, b θ * p θ k = ∑ θ, b θ := by
        rw [sum_comm]
        exact sum_congr rfl fun θ _ => by rw [← mul_sum, (h.1 θ).2, mul_one]
      calc most x (sign n p next) b - (∑ θ, b θ) * (steps (sign n p next) / α)
          = ∑ k, (most x (next k) (fun θ => b θ * p θ k) -
              (∑ θ, b θ * p θ k) * (steps (sign n p next) / α)) := by
            rw [sum_sub_distrib, ← sum_mul, e, most]
        _ ≤ meanWay α x (sign n p next) b x := sum_le_sum fun k _ => key k

/-- **what a hint can cost.** A hint before the play lowers the mean of how good the end is by at
most `steps T / α`.

* `hα`, `hT`, `h`: `0 < α`; `T.Ok`; `IsHint b w after`
* `Θ`: the types of the principal (implicit)
* `Ω`: the ends of the play (implicit)
* `[Fintype Θ]`: finitely many types
* `S`: what the hint may say (implicit)
* `[Fintype S]`: finitely many hints
* `α`: the strength of the help (implicit), with `hα`: positive
* `x`: for each type, how good each end is
* `T`: the play (implicit), with `hT`: its probabilities are laws
* `b`: the belief before the hint (implicit)
* `w`: the chance of each hint (implicit)
* `after`: the belief after each hint (implicit), with `h`: this is a hint for `b`

The result: the value without the hint is at most the mean of the values after it, plus `steps T /
α`. -/
theorem hint_loss_le [Fintype Θ] {S : Type} [Fintype S] {α : ℝ} (hα : 0 < α) (x : Θ → Ω → ℝ)
    {T : Quest Θ Ω} (hT : T.Ok) {b : Θ → ℝ} {w : S → ℝ} {after : S → Θ → ℝ}
    (h : IsHint b w after) :
    meanWay α x T b x ≤ ∑ σ, w σ * meanWay α x T (after σ) x + steps T / α := by
  have e : b = fun θ => ∑ σ, w σ * after σ θ := funext fun θ => (h.mean θ).symm
  have h1 : meanWay α x T b x ≤ ∑ σ, w σ * most x T (after σ) :=
    (meanWay_le_most α x T b).trans (by
      rw [e]
      exact most_mix x h.chance.1 T after)
  have h2 : ∀ σ, w σ * most x T (after σ) ≤
      w σ * meanWay α x T (after σ) x + w σ * (steps T / α) := fun σ => by
    have := mean_near_most hα x hT (h.belief σ).1
    rw [(h.belief σ).2, one_mul] at this
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (h.chance.1 σ)
  refine h1.trans ((sum_le_sum fun σ _ => h2 σ).trans (le_of_eq ?_))
  rw [sum_add_distrib, ← sum_mul, h.chance.2, one_mul]

end Quest

end SafeAgents.Constrained
