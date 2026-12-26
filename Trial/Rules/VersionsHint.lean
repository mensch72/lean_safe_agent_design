import SafeAgents.CIRL.Belief
import SafeAgents.Models.Basics
import SafeAgents.Rules.HierProposal

/-!
# A hint that the robot is about to see: the mean over the belief, or the best guess

The robot of the proposed rule does not know what the principal wants. It has a belief about their
type, and the value of an action is the mean over this belief. Another version takes the best guess
for true: the value of an action is its value for the type that the robot thinks most likely. This
file says what separates the two: a *hint* that the robot is about to see, before it acts.

* **`IsHint`**: signals with chances, and the belief after each signal. On average over the signals
  the belief is the one before. `IsHint.of_bayes`: Bayes' rule gives this, for any chances of the
  signals under each type.
* **`mean_iff_neutral`**: suppose that a principal whose type is known for sure keeps the value of
  this type. Then a hint changes the value by 0 on average, for every belief and every hint, if and
  only if the value is the mean over the belief.
* **`guess_neutral_iff`**: with the best guess this holds only if all types have the same value.
* **`Proposal.assist_hint`**, **`HierProposal.assist_hint`**: the statement for the value `Q(s,a)`
  of the proposed rule, in rounds and on hierarchies of models. `Proposal.assistGuess` and
  `HierProposal.assistGuess` are the versions with a guess.

`Trial/Rules/VersionsHintExample.lean` has an example with numbers.
-/

namespace SafeAgents

open Hierarchy Constrained

namespace Constrained

/-! ### Hints -/

variable {Θ S : Type} [Fintype Θ] [Fintype S]

/-- What is sure is a law.

* `X`: the elements (implicit)
* `[Fintype X]`, `[DecidableEq X]`: finitely many that can be told apart
* `x`: the element that is sure

The result is that the numbers 1 at `x` and 0 elsewhere are a probability law. -/
theorem isLaw_single {X : Type} [Fintype X] [DecidableEq X] (x : X) :
    IsLaw (Pi.single x 1 : X → ℝ) := by
  refine ⟨fun y => ?_, ?_⟩
  · by_cases h : y = x
    · rw [h, Pi.single_eq_same]
      exact zero_le_one
    · rw [Pi.single_eq_of_ne h]
  · rw [Finset.sum_eq_single x (fun y _ h => Pi.single_eq_of_ne h _)
      fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same]

/-- **What a hint does to a belief.**

* `Θ`, `[Fintype Θ]`: the types of the principal, finitely many (implicit)
* `S`, `[Fintype S]`: the signals, finitely many (implicit)
* `b`: the belief before the hint
* `w`: the chance of each signal
* `after`: the belief after each signal

The result is a proposition: the chances and the beliefs are probabilities, and the mean of the
beliefs after the hint is the belief before it. -/
structure IsHint (b : Θ → ℝ) (w : S → ℝ) (after : S → Θ → ℝ) : Prop where
  /-- the chances of the signals are probabilities -/
  chance : IsLaw w
  /-- the belief after each signal is a probability

  * `σ`: the signal -/
  belief : ∀ σ, IsLaw (after σ)
  /-- on average the belief stays as it is

  * `θ`: the type -/
  mean : ∀ θ, ∑ σ, w σ * after σ θ = b θ

/-- **Bayes' rule gives a hint.** Each type gives the signals with some chances, and the robot
learns from the signal by Bayes' rule. After a signal that never comes the belief may stay as it is.

* `Θ`, `S`: the types and the signals (implicit)
* `[Fintype Θ]`, `[Fintype S]`: finitely many of each
* `b`, `hb`: the belief before the hint, a probability
* `ℓ`, `hℓ`: the chance of each signal under each type, a probability on the signals

The result is that the chances `∑ θ, b θ · ℓ θ σ` of the signals and the beliefs
`b θ · ℓ θ σ / ∑ θ, b θ · ℓ θ σ` are a hint for `b`. -/
theorem IsHint.of_bayes {b : Θ → ℝ} (hb : IsLaw b) {ℓ : Θ → S → ℝ}
    (hℓ : ∀ θ, IsLaw (ℓ θ)) :
    IsHint b (fun σ => ∑ θ, b θ * ℓ θ σ) fun σ θ =>
      if ∑ θ, b θ * ℓ θ σ = 0 then b θ else b θ * ℓ θ σ / ∑ θ, b θ * ℓ θ σ := by
  have h0 : ∀ σ θ, 0 ≤ b θ * ℓ θ σ := fun σ θ => mul_nonneg (hb.1 θ) ((hℓ θ).1 σ)
  refine ⟨⟨fun σ => Finset.sum_nonneg fun θ _ => h0 σ θ, ?_⟩, fun σ => ?_, fun θ => ?_⟩
  · rw [Finset.sum_comm, ← hb.2]
    exact Finset.sum_congr rfl fun θ _ => by rw [← Finset.mul_sum, (hℓ θ).2, mul_one]
  · by_cases h : ∑ θ, b θ * ℓ θ σ = 0
    · simp only [h, ite_true]
      exact hb
    · simp only [h, ite_false]
      exact ⟨fun θ => div_nonneg (h0 σ θ) (Finset.sum_nonneg fun θ _ => h0 σ θ), by
        rw [← Finset.sum_div, div_self h]⟩
  · have e : ∀ σ, (∑ θ, b θ * ℓ θ σ) * (if ∑ θ, b θ * ℓ θ σ = 0 then b θ else
        b θ * ℓ θ σ / ∑ θ, b θ * ℓ θ σ) = b θ * ℓ θ σ := fun σ => by
      by_cases h : ∑ θ, b θ * ℓ θ σ = 0
      · simp only [h, ite_true, zero_mul]
        exact ((Finset.sum_eq_zero_iff_of_nonneg fun θ _ => h0 σ θ).1 h θ
          (Finset.mem_univ _)).symm
      · simp only [h, ite_false]
        exact mul_div_cancel₀ _ h
    rw [Finset.sum_congr rfl fun σ _ => e σ, ← Finset.mul_sum, (hℓ θ).2, mul_one]

/-- **A hint that the robot is about to see changes the value by 0 on average**, for every belief
and every hint with finitely many signals.

* `Θ`: the types (implicit)
* `[Fintype Θ]`: finitely many types
* `F`: the value of one action, as a function of the belief

The result is a proposition. -/
def HintNeutral (F : (Θ → ℝ) → ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] (b : Θ → ℝ) (w : S → ℝ) (after : S → Θ → ℝ), IsHint b w after →
    ∑ σ, w σ * F (after σ) = F b

/-- **The hint that tells the type for sure.** Its signals are the types, with the chances of the
belief.

* `Θ`: the types (implicit)
* `[Fintype Θ]`, `[DecidableEq Θ]`: finitely many types that can be told apart
* `b`, `hb`: the belief

The result is that this is a hint for `b`. -/
theorem IsHint.full [DecidableEq Θ] {b : Θ → ℝ} (hb : IsLaw b) :
    IsHint b b fun σ => Pi.single σ 1 := by
  refine ⟨hb, fun σ => isLaw_single σ, fun θ => ?_⟩
  rw [Finset.sum_eq_single θ (fun σ _ h => by rw [Pi.single_eq_of_ne h.symm, mul_zero])
    fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, mul_one]

/-- **Only the mean over the belief is not moved by hints on average.** Let `v θ` be the value of an
action for a principal whose type `θ` is known for sure.

* `Θ`: the types (implicit)
* `[Fintype Θ]`, `[DecidableEq Θ]`: finitely many types that can be told apart
* `F`: the value of the action, as a function of the belief
* `v`: its value for each type

The result is an equivalence: `F` keeps the value of each sure type and is not moved by any hint on
average, if and only if `F` is the mean of `v` over the belief. -/
theorem mean_iff_neutral [DecidableEq Θ] (F : (Θ → ℝ) → ℝ) (v : Θ → ℝ) :
    ((∀ θ, F (Pi.single θ 1) = v θ) ∧ HintNeutral F) ↔
      ∀ b, IsLaw b → F b = ∑ θ, b θ * v θ := by
  constructor
  · rintro ⟨h1, h2⟩ b hb
    rw [← h2 Θ b b _ (IsHint.full hb)]
    exact Finset.sum_congr rfl fun θ _ => by rw [h1 θ]
  · intro h
    refine ⟨fun θ => ?_, fun S _ b w after hh => ?_⟩
    · rw [h _ (isLaw_single θ), Finset.sum_eq_single θ
        (fun σ _ h => by rw [Pi.single_eq_of_ne h, zero_mul])
        fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, one_mul]
    · have hb : IsLaw b := (funext hh.mean : (fun θ => ∑ σ, w σ * after σ θ) = b) ▸
        hh.chance.mix hh.belief
      rw [h b hb, Finset.sum_congr rfl fun σ _ => by rw [h _ (hh.belief σ), Finset.mul_sum],
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [← hh.mean θ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun σ _ => (mul_assoc _ _ _).symm

/-- **With the best guess, hints move the value on average**, unless the type does not matter.

* `Θ`: the types (implicit)
* `[Fintype Θ]`, `[DecidableEq Θ]`: finitely many types that can be told apart
* `g`, `hg`: a best guess: for every belief a type that it thinks most likely; ties may be broken in
  any way
* `v`: the value of the action for each type

The result is an equivalence: the value of the best guess is not moved by any hint on average, if
and only if the action has the same value for all types. -/
theorem guess_neutral_iff [DecidableEq Θ] {g : (Θ → ℝ) → Θ}
    (hg : ∀ b, IsLaw b → ∀ θ, b θ ≤ b (g b)) (v : Θ → ℝ) :
    HintNeutral (fun b => v (g b)) ↔ ∀ θ θ', v θ = v θ' := by
  constructor
  · intro h θ θ'
    by_contra hv
    have hne : θ' ≠ θ := fun e => hv (e ▸ rfl)
    -- a sure type is guessed, so the value would be the mean
    have h1 : ∀ θ, v (g (Pi.single θ 1)) = v θ := fun θ => by
      have h2 := hg _ (isLaw_single θ) θ
      rw [Pi.single_eq_same] at h2
      by_cases e : g (Pi.single θ 1) = θ
      · rw [e]
      · rw [Pi.single_eq_of_ne e] at h2
        exact absurd h2 (by norm_num)
    have h2 := (mean_iff_neutral (fun b => v (g b)) v).1 ⟨h1, h⟩
    -- a belief that thinks `θ` more likely than `θ'`
    let b : Θ → ℝ := (3 / 5 : ℝ) • Pi.single θ 1 + (2 / 5 : ℝ) • Pi.single θ' 1
    have b1 : b θ = 3 / 5 := by
      simp only [b, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hne.symm, smul_eq_mul, mul_one, mul_zero, add_zero]
    have b2 : ∀ x, x ≠ θ → b x ≤ 2 / 5 := fun x hx => by
      simp only [b, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hx, smul_eq_mul, mul_zero,
        zero_add]
      by_cases e : x = θ'
      · rw [e, Pi.single_eq_same, mul_one]
      · rw [Pi.single_eq_of_ne e, mul_zero]
        norm_num
    have b4 : ∀ v : Θ → ℝ, ∑ x, b x * v x = 3 / 5 * v θ + 2 / 5 * v θ' := fun v => by
      simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single θ (fun x _ h => by rw [Pi.single_eq_of_ne h, mul_zero, zero_mul])
          fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, mul_one]
      · rw [Finset.sum_eq_single θ' (fun x _ h => by rw [Pi.single_eq_of_ne h, mul_zero, zero_mul])
          fun h => absurd (Finset.mem_univ _) h, Pi.single_eq_same, mul_one]
    have hb : IsLaw b := by
      refine ⟨fun x => ?_, ?_⟩
      · exact add_nonneg (mul_nonneg (by norm_num) ((isLaw_single θ).1 x))
          (mul_nonneg (by norm_num) ((isLaw_single θ').1 x))
      · have h := b4 fun _ => 1
        simp only [mul_one] at h
        rw [h]
        norm_num
    have b3 : g b = θ := by
      by_contra e
      have := (hg b hb θ).trans (b2 _ e)
      rw [b1] at this
      norm_num at this
    have h3 := h2 b hb
    rw [b3, b4 v] at h3
    exact hv (by linarith)
  · intro h S _ b w after hh
    show ∑ σ, w σ * v (g (after σ)) = v (g b)
    rw [Finset.sum_congr rfl fun σ _ => congrArg (w σ * ·) (h (g (after σ)) (g b)),
      ← Finset.sum_mul, hh.chance.2, one_mul]

/-! ### In rounds -/

namespace Proposal

variable {n : ℕ} {St Ar Ah Γ Θ : Type} (D : Proposal n St Ar Ah Γ Θ)

/-- **The value of an action for a principal of a known type.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `D`: the data
* `π`: the robot's policy; only the later choices are read
* `θ`: the type
* `s`: the state
* `a`: the action

The result is the expected utility on landing and from there on, if the humans behave as they do
for this type. -/
noncomputable def typeValue (π : St → FinDist ℝ Ar) (θ : Θ) (s : St) (a : Ar) : ℝ :=
  (nextLaw D.model (D.given θ) s a).expect fun s' => D.gain θ s' + D.discount * D.utility π θ s'

/-- **The version with a guess**: the value of an action for the type that the robot guesses.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `D`: the data
* `g`: the guess in each state
* `π`: the robot's policy; only the later choices are read
* `s`: the state
* `a`: the action

The result is a real number. -/
noncomputable def assistGuess (g : St → Θ) (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : ℝ :=
  D.typeValue π (g s) s a

variable {D}

/-- **A hint that the robot is about to see changes `Q(s,a)` by 0 on average**, in rounds. In the
state `s` the robot has not seen the hint; in the state `t σ` it has seen the signal `σ`, and
nothing else is different.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal` (implicit)
* `S`: the signals (implicit)
* `D`: the data (implicit)
* `π`: the robot's policy
* `w`: the law of the signals
* `s`, `t`: the state before the hint, and the state after each signal
* `a`: the action
* `hb`: the belief before the hint is the mean of the beliefs after it
* `hv`: the hint does not change the value of the action for a principal of a known type

The result is that the mean of `Q(t σ, a)` over the signals is `Q(s, a)`. -/
theorem assist_hint {S : Type} (π : St → FinDist ℝ Ar) (w : FinDist ℝ S) {s : St} (t : S → St)
    (a : Ar) (hb : (D.belief s).toFinsupp = (w.bind fun σ => D.belief (t σ)).toFinsupp)
    (hv : ∀ σ, w.Charges σ → ∀ θ, (D.belief (t σ)).Charges θ →
      D.typeValue π θ (t σ) a = D.typeValue π θ s a) :
    w.expect (fun σ => D.assist π (t σ) a) = D.assist π s a := by
  have h : D.assist π s a = (w.bind fun σ => D.belief (t σ)).expect fun θ =>
      D.typeValue π θ s a := CIRL.expect_eq_of_toFinsupp hb _
  rw [h, FinDist.expect_bind]
  exact FinDist.expect_congr _ _ _ fun σ hσ h0 => FinDist.expect_congr _ _ _ fun θ hθ h1 =>
    hv σ.1 ⟨σ.2, hσ, h0⟩ θ.1 ⟨θ.2, hθ, h1⟩

end Proposal

end Constrained

/-! ### On a hierarchy of models -/

namespace HierProposal

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type} (D : HierProposal H A Ar B Γ Θ ι St)

/-- **The value of an action for a principal of a known type.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `p`: the policy; only the later choices are read
* `θ`: the type
* `s`: the situation
* `a`: the action

The result is the mean over the move of the discounted sum of the gain on landing and the utility
from there. -/
noncomputable def typeValue (p : Sit ι St → Ar → ℝ) (θ : Θ) (s : Sit ι St) (a : Ar) : ℝ :=
  OpenHier.mean (fun i x => D.given θ i x a)
    (fun d s' => expFactor D.rate d * (D.gain θ s' + D.utility θ p s')) s

/-- **The version with a guess**: the value of an action for the type that the robot guesses.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `g`: the guess in each situation
* `p`: the policy; only the later choices are read
* `s`: the situation
* `a`: the action

The result is a number. -/
noncomputable def assistGuess (g : Sit ι St → Θ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) :
    ℝ := D.typeValue p (g s) s a

variable {D}

/-- **A hint that the robot is about to see changes `Q(s,a)` by 0 on average**, on a hierarchy of
models. In the situation `s` the robot has not seen the hint; in the situation `t σ` it has seen the
signal `σ`, and nothing else is different.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `S`: the signals (implicit)
* `[Fintype S]`: finitely many signals
* `D`: the data (implicit)
* `p`: the policy
* `w`: the chance of each signal
* `s`, `t`: the situation before the hint, and the situation after each signal
* `a`: the action
* `hb`: the belief before the hint is the mean of the beliefs after it
* `hv`: the hint does not change the value of the action for a principal of a known type

The result is that the mean of `Q(t σ, a)` over the signals is `Q(s, a)`. -/
theorem assist_hint {S : Type} [Fintype S] (p : Sit ι St → Ar → ℝ) (w : S → ℝ) {s : Sit ι St}
    (t : S → Sit ι St) (a : Ar)
    (hb : ∀ θ ∈ D.types, D.belief s θ = ∑ σ, w σ * D.belief (t σ) θ)
    (hv : ∀ σ, ∀ θ ∈ D.types, D.typeValue p θ (t σ) a = D.typeValue p θ s a) :
    ∑ σ, w σ * D.assist p (t σ) a = D.assist p s a := by
  have e : ∀ s', D.assist p s' a = ∑ θ ∈ D.types, D.belief s' θ * D.typeValue p θ s' a :=
    fun _ => rfl
  rw [e s, Finset.sum_congr rfl fun σ _ => by rw [e (t σ), Finset.mul_sum], Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ hθ => ?_
  rw [hb θ hθ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun σ _ => by rw [hv σ θ hθ, mul_assoc]

end HierProposal

end SafeAgents
