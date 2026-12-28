import Trial.Rules.HierTeamPlay
import Trial.Rules.TeamWeak

/-!
# Several robots on a hierarchy of models: when exactly one behaviour fits

Several robots choose at the same time, each by the rule that assists within limits and with a right
forecast of the others. If their choices bear little on one another at each moment, exactly one
behaviour of all of them fits, on every hierarchy of models (`Team.obeys_exactly_one_of_weak`). The
references of the limits must not read the present choice.

* `Links`, `Team.Linked`: how much one robot can move, by its present action, what another one
  weighs: the help, the chance of the present goal, long-term power, what the overseer cannot
  prevent, and the contribution to harm. `Links.total` adds them up with the strengths of the
  limits.
* `Team.answers_score`: this sum bounds what a score answers.
* `Team.linked_power`: the number for long-term power from the values after the choice.
* `Team.linked_now`, `Team.linked_joined`, `Team.linked_arranged`: the number for the three ways to
  count the contribution to harm. Counted with help or by an arrangement it is 0.

The condition is `∑ j, total i j < 4` for each robot `i`, or the same with weights for the robots,
as in `Trial/Rules/TeamWeak.lean`.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)

/-- **What links the robots at one choice**: five numbers for each robot `i` and each robot `j`.
Each says how much `j` can move, by its own present action, something that `i` weighs.

* `Rb`: the robots

The result is the type of such lists of numbers. -/
structure Links (Rb : Type) where
  /-- the difference that two actions of robot `i` make to its help -/
  help : Rb → Rb → ℝ
  /-- the chance that robot `i`'s principal reaches the present goal -/
  goal : Rb → Rb → ℝ
  /-- the level of long-term power that robot `i` expects after its action -/
  power : Rb → Rb → ℝ
  /-- what the overseer of robot `i` cannot prevent after the choice -/
  steer : Rb → Rb → ℝ
  /-- the difference between what robot `i` is charged for harm after two of its actions -/
  harm : Rb → Rb → ℝ

/-- **All links together, each times its strength.** A limit that charges a shortfall counts twice.

* `Rb`: the robots (implicit)
* `K`: the five numbers
* `b`: the strengths of the limits of each robot
* `r`: the level of long-term power from which each robot counts a shortfall
* `i`: the robot that answers
* `j`: the robot that is answered

The result is a number for each two robots. -/
noncomputable def Links.total {Rb : Type} (K : Links Rb) (b : Rb → Strengths) (r : Rb → ℝ)
    (i j : Rb) : ℝ :=
  (b i).alpha * K.help i j + ((b i).aspire * (2 * K.goal i j) +
    (b i).power (r i) * (2 * K.power i j) + (b i).steer * (2 * K.steer i j) +
      (b i).harm * K.harm i j)

namespace Team

variable {H A Rb Act B Γ Θ ι : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]

/-- **The five numbers hold at a situation**, if the robots choose by `P` later.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of a robot, the parts of a proposal (outcomes to be helped with, present goals, tasks of
  an overseer), the names of the models, the states of each model (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `[DecidableEq Act]`: equality of actions is decided
* `[Fintype H]`: finitely many players
* `T`: the robots, what each of them wants to keep, and their common hierarchy
* `κ`: how many steps the present goal is looked ahead for
* `ε`: how likely a player is to err when it goes for its present goal
* `harm`: how harm is counted
* `P`: what the robots do together later on
* `s`: the situation
* `K`: the five numbers for each two robots

The result is the statement that the numbers hold. -/
structure Linked [Fintype H] (T : Team H A Rb Act B Γ Θ ι St) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ)
    (P : Sit ι St → (Rb → Act) → ℝ) (s : Sit ι St) (K : Links Rb) : Prop where
  /-- the difference that two actions make to the help -/
  help : ∀ i j, j ≠ i → Interplay (T.menu s) ((T.robot i).assist P s) i j (K.help i j)
  /-- the chance of the present goal -/
  goal : ∀ i j, j ≠ i → Sway (T.menu s) ((T.robot i).reach P s) i j (K.goal i j)
  /-- the level of long-term power after an action -/
  power : Sways (T.menu s) (T.ownQ P s) K.power
  /-- what the overseer cannot prevent -/
  steer : ∀ i j, j ≠ i → Sway (T.menu s) ((T.robot i).unpreventedAfter κ ε P s) i j (K.steer i j)
  /-- the difference between the charges for harm -/
  harm : Answers (T.menu s) (harm P s) K.harm
  /-- no number is negative -/
  nonneg : ∀ i j, 0 ≤ K.help i j ∧ 0 ≤ K.goal i j ∧ 0 ≤ K.power i j ∧ 0 ≤ K.steer i j ∧
    0 ≤ K.harm i j

/-- **What the score of a robot answers** is at most the sum of the links, each times its strength.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of a robot, the parts of a proposal (outcomes to be helped with, present goals, tasks of
  an overseer), the names of the models, the states of each model (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `T`: the robots, what each of them wants to keep, and their common hierarchy (implicit)
* `[DecidableEq Act]`: equality of actions is decided
* `[Fintype H]`: finitely many players
* `κ`: how many steps the present goal is looked ahead for (implicit)
* `ε`: how likely a player is to err when it goes for its present goal (implicit)
* `harm`: how harm is counted (implicit)
* `r`: the reference of each robot for long-term power
* `m`: the reference of each robot for what an overseer cannot prevent
* `P`: what the robots do together later on (implicit)
* `s`: the situation (implicit)
* `K`: the five numbers for each two robots (implicit)
* `h`: the five numbers hold at the situation
* `hb`: no strength is negative

The result says what the score answers. -/
theorem answers_score [Fintype H] {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    (r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ) {P : Sit ι St → (Rb → Act) → ℝ}
    {s : Sit ι St} {K : Links Rb} (h : T.Linked κ ε harm P s K)
    (hb : ∀ i, NonnegStrengths (T.strengths i)) :
    Answers (T.menu s) (T.score κ ε harm r m P s) (K.total T.strengths fun i => r i P s) := by
  have h1 := (answers_mean h.help fun i => (h.nonneg i i).1).smul fun i => (hb i).alpha
  have h2 := ((sways_mean h.goal fun i => (h.nonneg i i).2.1).short
    fun i => (T.robot i).enough s).smul fun i => (hb i).aspire
  have h3 := (h.power.short fun i => r i P s).smul fun i => (hb i).power (r i P s)
  have h4 := ((sways_mean h.steer fun i => (h.nonneg i i).2.2.2.1).over
    fun i => m i P s).smul fun i => (hb i).steer
  have h5 := h.harm.smul fun i => (hb i).harm
  have h6 := h1.add (((h2.add h3).add h4).add h5).neg
  intro q hq q' hq' i x hx y hy
  have h7 := h6 q hq q' hq' i x hx y hy
  unfold score cost Links.total
  simp only [← sub_eq_add_neg] at h7
  exact h7

/-- All links together are not negative.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of a robot, the parts of a proposal (outcomes to be helped with, present goals, tasks of
  an overseer), the names of the models, the states of each model (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `T`, `[DecidableEq Act]`, `[Fintype H]`, `κ`, `ε`, `harm`, `P`, `s`, `K`, `h`, `hb`: as in
  `answers_score`
* `r`: the level of long-term power from which each robot counts a shortfall
* `i`, `j`: two robots

The result is the inequality. -/
theorem Linked.total_nonneg [Fintype H] {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    {P : Sit ι St → (Rb → Act) → ℝ} {s : Sit ι St} {K : Links Rb} (h : T.Linked κ ε harm P s K)
    (hb : ∀ i, NonnegStrengths (T.strengths i)) (r : Rb → ℝ) (i j : Rb) :
    0 ≤ K.total T.strengths r i j := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.nonneg i j
  unfold Links.total
  have h6 := mul_nonneg (hb i).alpha h1
  have h7 := mul_nonneg (hb i).aspire (mul_nonneg zero_le_two h2)
  have h8 := mul_nonneg ((hb i).power (r i)) (mul_nonneg zero_le_two h3)
  have h9 := mul_nonneg (hb i).steer (mul_nonneg zero_le_two h4)
  have h10 := mul_nonneg (hb i).harm h5
  linarith

variable [DecidableEq (Sit ι St)]

/-- **Weak interplay leaves exactly one behaviour, on every hierarchy of models**: let several
robots choose at the same time, each by the rule that assists within limits, with references that do
not read the present choice. If at each choice the links of each robot, each times its strength, add
up to less than 4 (or the same with weights for the robots), exactly one behaviour of all robots
fits, up to what they do where there is no choice.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of a robot, the parts of a proposal (outcomes to be helped with, present goals, tasks of
  an overseer), the names of the models, the states of each model (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `T`: the robots, what each of them wants to keep, and their common hierarchy (implicit)
* `[DecidableEq Act]`: equality of actions is decided
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a player
* `hT`: the hierarchy and the robots are well formed
* `hS`: all chances are chances
* `κ`: how many steps the present goal is looked ahead for
* `ε`: how likely a player is to err when it goes for its present goal
* `harm`: how harm is counted (implicit)
* `hh`: the way in which harm is counted is one of the admissible ones
* `hc`: the strength for long-term power depends continuously on the reference
* `hb`: no strength is negative
* `r`: the reference of each robot for long-term power (implicit)
* `m`: the reference of each robot for what an overseer cannot prevent (implicit)
* `hr`, `hm`: the references read what the robots do later only, not their present choice
* `h4`: whatever the robots do later, at each choice there are such numbers, and positive weights
  with which they add up to less than 4

The result is existence and uniqueness, for every situation in which the robots have a move. -/
theorem obeys_exactly_one_of_weak [Fintype H] [Nonempty H] (hT : T.Ok) (hS : T.hier.Sound) (κ : ℕ)
    (ε : ℝ) {harm : (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → (Rb → Act → ℝ) → Rb → Act → ℝ}
    (hh : T.IsCharge harm) (hc : ∀ i, Continuous (T.strengths i).power)
    (hb : ∀ i, NonnegStrengths (T.strengths i))
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ}
    (hr : ∀ i, T.hier.LaterOnly fun p s _ => r i p s)
    (hm : ∀ i, T.hier.LaterOnly fun p s _ => m i p s)
    (h4 : ∀ P, T.hier.Laws P → ∀ s, T.hier.Moves s → ∃ (K : Links Rb) (w : Rb → ℝ),
      T.Linked κ ε harm P s K ∧ (∀ i, 0 < w i) ∧
        ∀ i, ∑ j, K.total T.strengths (fun i => r i P s) i j * w j < 4 * w i) :
    ∃ p, T.Obeys κ ε harm r m p ∧
      ∀ p', T.Obeys κ ε harm r m p' → ∀ s, T.hier.Moves s → p' s = p s := by
  refine TeamRule.exactly_one_of_weak (rule_ok hT hS κ ε hh hc
    (fun i => isLevel_of_later hT.hier (hr i)) fun i => isLevel_of_later hT.hier (hm i)) ?_
  intro P hP s hs
  have hP1 : T.hier.Laws P := fun s hs => by
    rw [hT.menu s hs]
    exact hP s hs
  obtain ⟨K, w, hK, hw, h5⟩ := h4 P hP1 s hs
  refine ⟨_, w, ?_, hK.total_nonneg hb fun i => r i P s, hw, h5⟩
  -- the references do not read the present choice, so the score is the one with `P`
  have h6 : ∀ q ∈ lawsOf (T.menu s), ∀ i, ∀ x ∈ T.menu s i,
      (T.theRule κ ε harm r m).score P s q i x = T.score κ ε harm r m P s q i x := by
    intro q hq i x hx
    have h2 := hP1.update (hT.laws hs hq)
    have hl : ∀ s', T.hier.Moves s' → T.hier.base.rank s' < T.hier.base.rank s →
        Function.update P s (joint q) s' = P s' := fun s' _ h =>
      Function.update_of_ne (fun e => absurd (e ▸ h) (lt_irrefl _)) _ _
    obtain ⟨a, ha⟩ := hT.hier.menu s hs.1 hs.2
    exact score_reads hT κ ε hh h2 hP1 hs hl (hr _ _ _ h2 hP1 s hs hl a ha)
      (hm _ _ _ h2 hP1 s hs hl a ha) hq hx
  intro q hq q' hq' i x hx y hy
  rw [h6 q hq i x hx, h6 q' hq' i x hx, h6 q hq i y hy, h6 q' hq' i y hy]
  exact answers_score r m hK hb q hq q' hq' i x hx y hy

/-! ### The numbers for long-term power and for harm -/

omit [DecidableEq (Sit ι St)] in
/-- **The number for long-term power**: if the values `V_L` after a joint action are at least `lo`,
and robot `j` can move them by at most `k i j`, it can move the level of long-term power by at most
`k i j / (η ln 2 · lo)`.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of a robot, the parts of a proposal (outcomes to be helped with, present goals, tasks of
  an overseer), the names of the models, the states of each model (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `T`: the robots, what each of them wants to keep, and their common hierarchy (implicit)
* `[DecidableEq Act]`: equality of actions is decided
* `[Fintype H]`: finitely many players
* `hη`: the exponent for the time is positive
* `P`: what the robots do together later on (implicit)
* `s`: the situation (implicit)
* `lo`, `hlo`: a positive number
* `hf`: no value after a joint action is below this number
* `k`: how much each robot can move the number of each other one (implicit)
* `h`: by its own action no robot moves the value after a joint action by more
* `h0`: the number of a robot for itself is not negative

The result is the statement on the levels of all robots. -/
theorem linked_power [Fintype H] (hη : 0 < T.hier.par.η) {P : Sit ι St → (Rb → Act) → ℝ}
    {s : Sit ι St} {lo : ℝ} (hlo : 0 < lo)
    (hf : ∀ a ∈ Fintype.piFinset (T.menu s), lo ≤ T.hier.after (T.hier.VL P) s a)
    {k : Rb → Rb → ℝ}
    (h : ∀ i j, j ≠ i → Sway (T.menu s) (T.hier.after (T.hier.VL P) s) i j (k i j))
    (h0 : ∀ i, 0 ≤ k i i) :
    Sways (T.menu s) (T.ownQ P s) fun i j => k i j / (T.hier.par.η * Real.log 2 * lo) :=
  sways_level (f := fun _ => T.hier.after (T.hier.VL P) s) hη (lo := fun _ => lo) (fun _ => hlo)
    (fun _ => hf) h h0

omit [DecidableEq (Sit ι St)] in
/-- **The number for harm counted by the forecast**: how much robot `j` can move the difference that
two actions of robot `i` make to the least chance of harm that is left.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of a robot, the parts of a proposal (outcomes to be helped with, present goals, tasks of
  an overseer), the names of the models, the states of each model (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `T`: the robots, what each of them wants to keep, and their common hierarchy (implicit)
* `[DecidableEq Act]`: equality of actions is decided
* `P`: what the robots do together later on (implicit)
* `s`: the situation (implicit)
* `k`: how much each robot can move the number of each other one (implicit)
* `h`: by its own action no robot moves by more the difference that two actions of another one make
  to the chance of harm
* `h0`: the number of a robot for itself is not negative

The result says what the charge for harm answers. -/
theorem linked_now {P : Sit ι St → (Rb → Act) → ℝ} {s : Sit ι St} {k : Rb → Rb → ℝ}
    (h : ∀ i j, j ≠ i → Interplay (T.menu s) (T.table i s) i j (k i j)) (h0 : ∀ i, 0 ≤ k i i) :
    Answers (T.menu s) (T.harmNow P s) k :=
  answers_given (V := fun i => T.table i s) h h0

omit [DecidableEq (Sit ι St)] in
/-- **Counted with help, harm links nobody.**

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of a robot, the parts of a proposal (outcomes to be helped with, present goals, tasks of
  an overseer), the names of the models, the states of each model (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `T`: the robots, what each of them wants to keep, and their common hierarchy (implicit)
* `[DecidableEq Act]`: equality of actions is decided
* `P`: what the robots do together later on (implicit)
* `s`: the situation (implicit)

The result says what the charge for harm answers. -/
theorem linked_joined {P : Sit ι St → (Rb → Act) → ℝ} {s : Sit ι St} :
    Answers (T.menu s) (T.harmJoined P s) fun _ _ => 0 :=
  answers_fixed (T.menu s) fun i x => chargeHelped (T.menu s) (T.table i s) i x

omit [DecidableEq (Sit ι St)] in
/-- **Counted by an arrangement, harm links nobody.**

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of a robot, the parts of a proposal (outcomes to be helped with, present goals, tasks of
  an overseer), the names of the models, the states of each model (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `T`: the robots, what each of them wants to keep, and their common hierarchy (implicit)
* `[DecidableEq Act]`: equality of actions is decided
* `c`: the arranged joint action for each situation
* `P`: what the robots do together later on (implicit)
* `s`: the situation (implicit)

The result says what the charge for harm answers. -/
theorem linked_arranged (c : Sit ι St → Rb → Act) {P : Sit ι St → (Rb → Act) → ℝ} {s : Sit ι St} :
    Answers (T.menu s) (T.harmArranged c P s) fun _ _ => 0 :=
  answers_fixed (T.menu s) fun i x => chargeArranged (T.menu s)
    (T.hier.after ((T.robot i).harmChance (arranged c)) s) (c s) i x

end Team

end SafeAgents
