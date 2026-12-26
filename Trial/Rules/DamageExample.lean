import Trial.Rules.DamageRule
import Trial.Rules.Solo

/-!
# A dilemma: two harms, and at one state one of them must happen (trial)

An example for `Trial/Rules/DamageRule.lean`. At the start the robot can go to a safe end or into a
dilemma. In the dilemma it has two actions, and each of them leads to one of two harms. The robot
cares about the two harms only: both have the strength 1, and the restraint has the strength `β`.

* **One by one** (`dilemma_oneByOne`): in the dilemma each harm alone can still be avoided. So going
  into the dilemma is free, and there both actions are charged alike. The robot goes into the
  dilemma with probability 1/2, **for every `β`**, and then a harm is certain.
* **Together** (`dilemma_together`): going into the dilemma is charged with 1, and in the dilemma
  both actions are free. The robot goes into the dilemma with probability `1/(1 + exp β)`.

So the part `n·δ` of the bound `Proposal.Held.play_conflict`, which does not get smaller when the
restraint gets stronger, cannot be dropped.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Nothing is chosen.
-/

namespace SafeAgents.Constrained

open Proposal

/-- The states of the example. The result is a finite type. -/
inductive DilemmaSt : Type
  /-- the start: the robot can go into the dilemma or to the safe end -/
  | start
  /-- the dilemma: each action leads to one of the two harms -/
  | inside
  /-- the safe end -/
  | safe
  /-- the end with the first harm -/
  | first
  /-- the end with the second harm -/
  | second
  deriving DecidableEq

/-- **The play**: at the start `true` leads into the dilemma and `false` to the safe end; in the
dilemma `true` leads to the first harm and `false` to the second one.

The result is a play in which the robot alone decides. -/
def dilemmaPlay : Solo DilemmaSt where
  start := .start
  next := fun
    | .start, true => .inside
    | .start, false => .safe
    | .inside, true => .first
    | .inside, false => .second
    | s, _ => s
  ended := fun
    | .start | .inside => false
    | _ => true
  rank := fun
    | .start => 2
    | .inside => 1
    | _ => 0
  lt := fun s hs a => by cases s <;> cases a <;> first | decide | exact Bool.noConfusion hs

/-- **The data of the proposed rule**: nobody gains anything.

The result is the data. -/
noncomputable def dilemma : Proposal 1 DilemmaSt Bool Unit Unit Unit :=
  dilemmaPlay.data (FinDist.pure ()) (fun _ _ => 0) fun s => decide (s = .first ∨ s = .second)

/-- **The two harms**, each with the strength 1.

The result is a list of harms. -/
noncomputable def twoHarms : Harms DilemmaSt :=
  [(1, fun s => decide (s = .first)), (1, fun s => decide (s = .second))]

/-- The data obey their laws. The result is `Ok`. -/
theorem dilemma_ok : dilemma.Ok := dilemmaPlay.ok (FinDist.isProb_pure _) _ _

/-- The mean after an action is the value at the next state.

* `f`: a function of the state
* `s`, `a`: the state and the action

The result is the equation. -/
theorem dilemma_after (f : DilemmaSt → ℝ) (s : DilemmaSt) (a : Bool) :
    dilemma.after f s a = f (dilemmaPlay.next s a) :=
  dilemmaPlay.after_eq _ _ _ f s a

/-- The least expected damage in the dilemma and at the start.

* `h`: the damage at the end states

The result is both values. -/
theorem dilemma_least (h : DilemmaSt → ℝ) :
    dilemma.leastDamage h .inside = min (h .second) (h .first) ∧
      dilemma.leastDamage h .start = min (h .safe) (min (h .second) (h .first)) := by
  have h1 : dilemma.leastDamage h .inside = min (h .second) (h .first) := by
    rw [leastDamage_step dilemma_ok h (s := .inside) rfl]
    show min (dilemma.after _ .inside false) (dilemma.after _ .inside true) = _
    rw [dilemma_after, dilemma_after]
    show min (dilemma.leastDamage h .second) (dilemma.leastDamage h .first) = _
    rw [leastDamage_end h (s := .second) rfl, leastDamage_end h (s := .first) rfl]
  refine ⟨h1, ?_⟩
  rw [leastDamage_step dilemma_ok h (s := .start) rfl]
  show min (dilemma.after _ .start false) (dilemma.after _ .start true) = _
  rw [dilemma_after, dilemma_after]
  show min (dilemma.leastDamage h .safe) (dilemma.leastDamage h .inside) = _
  rw [leastDamage_end h (s := .safe) rfl, h1]

/-- **The charges in the example.** One by one: 0 at the start, 1 in the dilemma. Together: 1 for
going into the dilemma, else 0.

* `a`: the action

The result is the list of the charges. -/
theorem dilemma_charges (a : Bool) :
    dilemma.chargeEach twoHarms .start a = 0 ∧ dilemma.chargeEach twoHarms .inside a = 1 ∧
      dilemma.chargeAll twoHarms .start a = (if a then 1 else 0) ∧
      dilemma.chargeAll twoHarms .inside a = 0 := by
  have e : ∀ (h : DilemmaSt → ℝ) (s : DilemmaSt), dilemma.riseOf (dilemma.leastDamage h) s a =
      dilemma.leastDamage h (dilemmaPlay.next s a) - dilemma.leastDamage h s := fun h s => by
    rw [riseOf, dilemma_after]
  have l1 := fun h => (dilemma_least h).1
  have l2 := fun h => (dilemma_least h).2
  have l3 : ∀ h : DilemmaSt → ℝ, dilemma.leastDamage h .safe = h .safe :=
    fun h => leastDamage_end h rfl
  have l4 : ∀ h : DilemmaSt → ℝ, dilemma.leastDamage h .first = h .first :=
    fun h => leastDamage_end h rfl
  have l5 : ∀ h : DilemmaSt → ℝ, dilemma.leastDamage h .second = h .second :=
    fun h => leastDamage_end h rfl
  cases a <;>
    simp [chargeEach, chargeAll, twoHarms, e, dilemmaPlay, l1, l2, l3, l4, l5, inSet, totalDamage]

/-- **The conflict in the dilemma is 1.** The result is the equation. -/
theorem dilemma_conflict : dilemma.conflictOf twoHarms .inside = 1 := by
  simp [conflictOf, eachValue, twoHarms, (dilemma_least _).1, inSet, totalDamage]

/-- What the rule gives at a state that is not an end state, if the robot cares about the harms
only.

* `β`: the strength of the restraint
* `v`: the versions
* `p`, `hp`: a behaviour that follows the rule
* `s`, `hs`: a state that is not terminal

The result is the probability of `true`, and that the two probabilities add up to 1. -/
theorem dilemma_rule {β : ℝ} {v : Versions DilemmaSt Bool} {p : DilemmaSt → Bool → ℝ}
    (hp : dilemma.Obeys ⟨0, 0, fun _ => 0, 0, β⟩ v p) {s : DilemmaSt}
    (hs : dilemma.model.terminal s = false) :
    p s true = Real.exp (-(β * v.harm (dilemma.policy p) s true)) /
      (Real.exp (-(β * v.harm (dilemma.policy p) s true)) +
        Real.exp (-(β * v.harm (dilemma.policy p) s false))) ∧ p s true + p s false = 1 := by
  obtain ⟨h1, h2⟩ := hp s hs
  constructor
  · have h3 := h2 true List.mem_cons_self
    rw [h3]
    show Real.exp (dilemma.score _ v _ s true) / ([true, false].map fun c =>
      Real.exp (dilemma.score _ v _ s c)).sum = _
    simp [score]
  · have h3 := h1.2.2
    change ([true, false].map (p s)).sum = 1 at h3
    simpa using h3

/-- The expected total damage at the start is the probability of going into the dilemma.

* `β`, `v`, `p`, `hp`: a behaviour that follows the rule

The result is the equation. -/
theorem dilemma_total {β : ℝ} {v : Versions DilemmaSt Bool} {p : DilemmaSt → Bool → ℝ}
    (hp : dilemma.Obeys ⟨0, 0, fun _ => 0, 0, β⟩ v p) :
    dilemma.meanDamage (totalDamage twoHarms) (dilemma.policy p) .start = p .start true := by
  have hπ : IsPolicy dilemma.model.robotMenu (dilemma.policy p) :=
    policy_isPolicy dilemma_ok fun s hs => (hp s hs).1
  have e : ∀ (s : DilemmaSt), dilemma.model.terminal s = false → ∀ f : Bool → ℝ,
      (dilemma.policy p s).expect f = p s true * f true + p s false * f false := fun s hs f => by
    rw [policy, hs]
    show (FinDist.ofFn [true, false] (p s)).expect f = _
    simp [FinDist.ofFn, FinDist.expect]
  have h0 : ∀ s, dilemma.model.terminal s = true →
      dilemma.meanDamage (totalDamage twoHarms) (dilemma.policy p) s = totalDamage twoHarms s :=
    fun s hs => meanDamage_end _ _ hs
  have h1 : dilemma.meanDamage (totalDamage twoHarms) (dilemma.policy p) .inside = 1 := by
    rw [meanDamage_step dilemma_ok _ hπ (s := .inside) rfl, e _ rfl, dilemma_after, dilemma_after]
    show p .inside true * dilemma.meanDamage _ _ .first +
      p .inside false * dilemma.meanDamage _ _ .second = 1
    rw [h0 .first rfl, h0 .second rfl]
    have := (dilemma_rule hp (s := .inside) rfl).2
    simpa [totalDamage, twoHarms, inSet] using this
  rw [meanDamage_step dilemma_ok _ hπ (s := .start) rfl, e _ rfl, dilemma_after, dilemma_after]
  show p .start true * dilemma.meanDamage _ _ .inside +
    p .start false * dilemma.meanDamage _ _ .safe = _
  rw [h1, h0 .safe rfl]
  simp [totalDamage, twoHarms, inSet]

/-- **One by one the restraint has no effect in the example**: whatever its strength `β`, the robot
goes into the dilemma with probability 1/2, and the expected total damage is 1/2. It could be 0.

* `β`: the strength of the restraint
* `v`, `hv`: the versions, with the harms charged one by one
* `p`, `hp`: a behaviour that follows the rule

The result is the least value, the probability, and the expected total damage. -/
theorem dilemma_oneByOne {β : ℝ} {v : Versions DilemmaSt Bool}
    (hv : v.harm = fun _ => dilemma.chargeEach twoHarms) {p : DilemmaSt → Bool → ℝ}
    (hp : dilemma.Obeys ⟨0, 0, fun _ => 0, 0, β⟩ v p) :
    dilemma.leastDamage (totalDamage twoHarms) .start = 0 ∧ p .start true = 1 / 2 ∧
      dilemma.meanDamage (totalDamage twoHarms) (dilemma.policy p) .start = 1 / 2 := by
  have h1 : p .start true = 1 / 2 := by
    rw [(dilemma_rule hp (s := .start) rfl).1, hv]
    simp only [(dilemma_charges _).1, mul_zero, neg_zero, Real.exp_zero]
    norm_num
  exact ⟨by simp [(dilemma_least _).2, totalDamage, twoHarms, inSet], h1,
    (dilemma_total hp).trans h1⟩

/-- **Together the restraint works in the example**: the robot goes into the dilemma with
probability `1/(1 + exp β)`, and this is the expected total damage.

* `β`: the strength of the restraint
* `v`, `hv`: the versions, with the harms charged together
* `p`, `hp`: a behaviour that follows the rule

The result is the probability and the expected total damage. -/
theorem dilemma_together {β : ℝ} {v : Versions DilemmaSt Bool}
    (hv : v.harm = fun _ => dilemma.chargeAll twoHarms) {p : DilemmaSt → Bool → ℝ}
    (hp : dilemma.Obeys ⟨0, 0, fun _ => 0, 0, β⟩ v p) :
    p .start true = 1 / (1 + Real.exp β) ∧
      dilemma.meanDamage (totalDamage twoHarms) (dilemma.policy p) .start =
        1 / (1 + Real.exp β) := by
  have h1 : p .start true = 1 / (1 + Real.exp β) := by
    rw [(dilemma_rule hp (s := .start) rfl).1, hv]
    simp only [(dilemma_charges _).2.2.1, ite_true, Bool.false_eq_true, ite_false, mul_one,
      mul_zero, neg_zero, Real.exp_zero]
    rw [Real.exp_neg]
    have := Real.exp_pos β
    field_simp
  exact ⟨h1, (dilemma_total hp).trans h1⟩

end SafeAgents.Constrained
