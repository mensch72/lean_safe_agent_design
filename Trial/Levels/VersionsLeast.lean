import SafeAgents.Core.Fin

/-!
# Least values taken step by step

If it is not known what others will do, a value may be bounded from below by taking, in each step,
the least that their next action can lead to (`leastValue`).  This file says when this is the least
value of the whole play.

* If the others may choose anew in each step, it is: no behaviour of theirs leads to less, also none
  that draws lots and depends on all that has happened (`leastValue_le`), and some behaviour that
  reads only the state and the number of steps left leads to exactly this value (`exists_least`).
* If the others are bound to one of some behaviours for several steps, it is a bound, no more
  (`leastValue_le_of_bound`).  In the example `Bound` somebody does the same in both steps: the true
  least value is 1, the one taken step by step is 0.
* So the claim that both agree for every set of behaviours (`StepwiseIsLeast`) is false
  (`not_StepwiseIsLeast`).

The policy of all whose behaviour is known is a part of the data `gain` and `next`.
-/

namespace SafeAgents

namespace OpenOthers

variable {X K A : Type}

section Defs

variable [Field K] [LinearOrder K] (menu : X → Finset A) (hne : ∀ x, (menu x).Nonempty)
  (gain : X → A → K) (next : X → A → Meas K X)

/-- **The least value, taken step by step.**

* `X`, `K`, `A`: the states, the scalars and what the others may do
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `menu`: what the others may do in each state
* `hne`: the hypothesis that they may always do something
* `gain`: what a step brings in the mean
* `next`: the law of the next state, times the discount

The further arguments are the number of steps left and the state; the result is a number. -/
def leastValue : ℕ → X → K
  | 0, _ => 0
  | n + 1, x => (menu x).inf' (hne x) fun a => gain x a + Meas.expect (next x a) (leastValue n)

/-- The value for one behaviour of the others, which may draw lots and depend on all states and
actions so far.

* `X`, `K`, `A`: the states, the scalars and what the others may do
* `[Field K]`: the arithmetic of the scalars
* `gain`: what a step brings in the mean
* `next`: the law of the next state, times the discount
* `π`: the law of the action for each past and state

The further arguments are the number of steps left, the past and the state; the result is a
number. -/
def playValue (π : List (X × A) → X → FinDist K A) : ℕ → List (X × A) → X → K
  | 0, _, _ => 0
  | n + 1, h, x => (π h x).expect fun a =>
      gain x a + Meas.expect (next x a) (playValue π n (h ++ [(x, a)]))

/-- A behaviour of the others: laws over what they may do.

* `X`, `K`, `A`: the states, the scalars and what the others may do
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `menu`: what the others may do in each state
* `π`: the law of the action for each past and state

The result is a statement. -/
def IsBehaviour (π : List (X × A) → X → FinDist K A) : Prop :=
  ∀ h x, (π h x).IsProb ∧ ∀ a, (π h x).Charges a → a ∈ menu x

end Defs

section Bounds

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {menu : X → Finset A}
  (hne : ∀ x, (menu x).Nonempty) (gain : X → A → K) (next : X → A → Meas K X)

/-- A mean is at least a number that no charged point falls below.

* `K`, `A`: the scalars and what the others may do
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `d`: the law
* `hd`: the hypothesis that it is a probability
* `f`: the function
* `c`: the number
* `h`: the hypothesis that the function is at least this number at each charged point

The result is the inequality. -/
theorem le_expect_of_charges {d : FinDist K A} (hd : d.IsProb) {f : A → K} {c : K}
    (h : ∀ a, d.Charges a → c ≤ f a) : c ≤ d.expect f := by
  have h1 : (d.expect fun _ => c) = c := by
    have : (d.expect fun _ => c) = d.mass * c := by
      simp only [FinDist.mass, FinDist.expect, smul_eq_mul]
      exact List.sum_map_mul_right (l := d.entries) (f := Prod.snd) (r := c)
    rw [this, hd.2, one_mul]
  rw [← h1, FinDist.expect, FinDist.expect]
  refine List.sum_le_sum fun p hp => ?_
  by_cases h0 : p.2 = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (h p.1 ⟨p.2, hp, h0⟩) (hd.1 p hp)

/-- **No behaviour of the others leads to less than the least value taken step by step.**

* `X`, `K`, `A`: the states, the scalars and what the others may do
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `menu`: what the others may do in each state
* `hne`: the hypothesis that the others may always do something
* `gain`: what a step brings in the mean
* `next`: the law of the next state, times the discount
* `hnext`: the hypothesis that it has no negative weights
* `π`: the behaviour
* `hπ`: the hypothesis that it is one
* `n`: the number of steps left
* `h`: the past
* `x`: the state

The result is the inequality. -/
theorem leastValue_le (hnext : ∀ x a, Meas.NonNeg (next x a)) {π : List (X × A) → X → FinDist K A}
    (hπ : IsBehaviour menu π) (n : ℕ) :
    ∀ h x, leastValue menu hne gain next n x ≤ playValue gain next π n h x := by
  induction n with
  | zero => exact fun _ _ => le_rfl
  | succ n ih =>
    intro h x
    refine le_expect_of_charges (hπ h x).1 fun a ha => ?_
    exact (Finset.inf'_le _ ((hπ h x).2 a ha)).trans (add_le_add_right
      (Meas.expect_mono (hnext x a) fun y _ => ih _ y) _)

omit [IsStrictOrderedRing K] in
/-- **Some behaviour leads to exactly the least value**: one without lots that reads only the state
and the number of steps left.

* `X`, `K`, `A`: the states, the scalars and what the others may do
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `menu`: what the others may do in each state
* `hne`: the hypothesis that the others may always do something
* `gain`: what a step brings in the mean
* `next`: the law of the next state, times the discount
* `N`: the number of steps of the play

The result is such a rule; its value is the least one from every past and state with `n` steps
left. -/
theorem exists_least (N : ℕ) : ∃ f : ℕ → X → A, (∀ n x, f n x ∈ menu x) ∧
    ∀ n h x, h.length + n = N → playValue gain next
      (fun h x => FinDist.pure (f (N - h.length - 1) x)) n h x
        = leastValue menu hne gain next n x := by
  choose f hf hmin using fun n x => (menu x).exists_mem_eq_inf' (hne x)
    fun a => gain x a + Meas.expect (next x a) (leastValue menu hne gain next n)
  refine ⟨f, hf, fun n => ?_⟩
  induction n with
  | zero => intro h x _; rfl
  | succ n ih =>
    intro h x hN
    rw [playValue, FinDist.expect_pure, leastValue, show N - h.length - 1 = n by omega, hmin]
    congr 2
    exact funext fun y => ih _ y (by simp; omega)

/-- **The least value of the whole play is the one taken step by step**, if the others may choose
anew in each step.

* `X`, `K`, `A`: the states, the scalars and what the others may do
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `menu`: what the others may do in each state
* `hne`: the hypothesis that the others may always do something
* `gain`: what a step brings in the mean
* `next`: the law of the next state, times the discount
* `hnext`: the hypothesis that it has no negative weights
* `N`: the number of steps
* `x`: the first state

The result is that it is the least of the values of all behaviours. -/
theorem leastValue_isLeast (hnext : ∀ x a, Meas.NonNeg (next x a)) (N : ℕ) (x : X) :
    IsLeast ((fun π => playValue gain next π N [] x) '' {π | IsBehaviour menu π})
      (leastValue menu hne gain next N x) := by
  obtain ⟨f, hf, hval⟩ := exists_least hne gain next N
  refine ⟨⟨_, fun h x => ⟨FinDist.isProb_pure _, fun a ha => ?_⟩, hval N [] x (by simp)⟩, ?_⟩
  · rw [FinDist.Charges.of_pure ha]; exact hf _ x
  · rintro _ ⟨π, hπ, rfl⟩
    exact leastValue_le hne gain next hnext hπ N [] x

/-- **If the others are bound to one of some behaviours, the value taken step by step is a bound.**

* `X`, `K`, `A`: the states, the scalars and what the others may do
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `menu`: what the others may do in each state
* `hne`: the hypothesis that the others may always do something
* `gain`: what a step brings in the mean
* `next`: the law of the next state, times the discount
* `hnext`: the hypothesis that it has no negative weights
* `P`: the behaviours of which they follow one
* `hP`: the hypothesis that all are behaviours
* `N`: the number of steps
* `x`: the first state
* `v`: the least value over these behaviours
* `hv`: the hypothesis that it is one

The result is that the value taken step by step is at most the true least value. -/
theorem leastValue_le_of_bound (hnext : ∀ x a, Meas.NonNeg (next x a))
    {P : Set (List (X × A) → X → FinDist K A)} (hP : ∀ π ∈ P, IsBehaviour menu π) (N : ℕ) (x : X)
    {v : K} (hv : IsLeast ((fun π => playValue gain next π N [] x) '' P) v) :
    leastValue menu hne gain next N x ≤ v := by
  obtain ⟨π, hπ, rfl⟩ := hv.1
  exact leastValue_le hne gain next hnext (hP π hπ) N [] x

end Bounds

/-- The claim that the least value taken step by step is the least value of the whole play for every
set of behaviours that the others may follow, if each action of the menus is taken by some of them.
It is false (`not_StepwiseIsLeast`). -/
def StepwiseIsLeast : Prop :=
  ∀ (X A : Type) (menu : X → Finset A) (hne : ∀ x, (menu x).Nonempty) (gain : X → A → ℚ)
    (next : X → A → Meas ℚ X) (P : Set (List (X × A) → X → FinDist ℚ A)) (N : ℕ) (x : X) (v : ℚ),
    (∀ x a, Meas.NonNeg (next x a)) → (∀ π ∈ P, IsBehaviour menu π) →
    (∀ x, ∀ a ∈ menu x, ∃ π ∈ P, ∀ h, π h x = FinDist.pure a) →
    IsLeast ((fun π => playValue gain next π N [] x) '' P) v →
    v = leastValue menu hne gain next N x

namespace Bound

/-- What a step brings: action `false` 0 in the first step (`false`) and 1 in the second one
(`true`), and action `true` the other way round.

* `second`: the step
* `a`: the action

The result is 0 or 1. -/
def gain (second a : Bool) : ℚ := if a = second then 0 else 1

/-- After the first step comes the second.

The arguments are the step and the action; the result is the law of the next step. -/
noncomputable def next : Bool → Bool → Meas ℚ Bool := fun _ _ => Meas.pure true

/-- Somebody who does the same in both steps.

* `a`: what they do

The result is the behaviour. -/
def same (a : Bool) : List (Bool × Bool) → Bool → FinDist ℚ Bool := fun _ _ => FinDist.pure a

/-- **Who does the same in both steps leads to 1**, whatever it is.

* `a`: what they do

The result is the value of two steps. -/
theorem value_same (a : Bool) : playValue gain next (same a) 2 [] false = 1 := by
  simp only [playValue, same, FinDist.expect_pure, next, Meas.expect_pure]
  cases a <;> simp [gain]

/-- **Taken step by step the least value is 0.** -/
theorem least_steps : leastValue (fun _ : Bool => (Finset.univ : Finset Bool))
    (fun _ => Finset.univ_nonempty) gain next 2 false = 0 := by
  have h1 : ∀ i, leastValue (fun _ : Bool => (Finset.univ : Finset Bool))
      (fun _ => Finset.univ_nonempty) gain next 1 i = 0 := fun i => by
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ i)).trans ?_)
      (Finset.le_inf' _ _ fun a _ => ?_)
    · simp [gain, leastValue, Meas.expect]
    · simp only [gain, leastValue]
      split_ifs <;> simp [Meas.expect]
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ false)).trans ?_)
    (Finset.le_inf' _ _ fun a _ => ?_)
  · rw [next, Meas.expect_pure, h1]; simp [gain]
  · rw [next, Meas.expect_pure, h1, add_zero, gain]
    split_ifs <;> norm_num

end Bound

/-- **If the others are bound to one behaviour, the true least value may be greater**: 1 against 0
in the example `Bound`. -/
theorem not_StepwiseIsLeast : ¬ StepwiseIsLeast := fun h => by
  have h1 := h Bool Bool (fun _ => Finset.univ) (fun _ => Finset.univ_nonempty) Bound.gain
    Bound.next (Set.range Bound.same) 2 false 1 (fun _ _ => (Meas.isProb_pure _).1)
    (by rintro _ ⟨a, rfl⟩ h x; exact ⟨FinDist.isProb_pure _, fun _ _ => Finset.mem_univ _⟩)
    (fun _ a _ => ⟨_, ⟨a, rfl⟩, fun _ => rfl⟩)
    ⟨⟨_, ⟨true, rfl⟩, Bound.value_same true⟩, by
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact (Bound.value_same a).ge⟩
  rw [Bound.least_steps] at h1
  exact one_ne_zero h1

end OpenOthers

end SafeAgents
