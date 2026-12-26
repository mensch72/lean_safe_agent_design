import Trial.Rules.ProposalHarm

/-!
# Small plays in which the robot alone decides (trial)

A tool for examples of the proposed rule (`Trial/Rules/Proposal.lean`). The robot has two actions,
`true` and `false`, at each state, and each action leads to one next state. One human waits. What
the humans care about is given by a utility for each type.

* **`Solo`**: the next state, the end states, and a rank that falls in each step.
* **`Solo.data`**: the data of the proposed rule for such a play, for a law on types of the
  principal, their gains, and a set of harmful end states. They obey their laws (`Solo.ok`).
* **`Solo.after_eq`**: the mean of a function after an action is its value at the next state.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

/-- **A small play in which the robot alone decides**, with the two actions `true` and `false` at
every state.

* `S`: the states -/
structure Solo (S : Type) where
  /-- the start state -/
  start : S
  /-- the next state after an action -/
  next : S → Bool → S
  /-- the end states -/
  ended : S → Bool
  /-- a number that falls in each step -/
  rank : S → ℕ
  /-- the rank falls

  * `s`, `h`: a state that is not an end state
  * `a`: the action -/
  lt : ∀ s, ended s = false → ∀ a, rank (next s a) < rank s

namespace Solo

variable {S Θ : Type} (P : Solo S)

/-- **The model of the play**: the robot has both actions at every state; one human waits.

* `S`: the states (implicit)
* `P`: the play

The result is a model of the Round domain. -/
noncomputable def model : RoundModel 1 S Bool Unit Unit ℝ where
  terminal := P.ended
  robotMenu := fun _ => [true, false]
  humanMenu := fun _ _ => [()]
  trans := fun s a _ => FinDist.pure (P.next s a)
  rank := P.rank
  goals := fun _ => [()]
  target := fun _ _ => true
  cond := fun _ _ _ => FinDist.pure [()]
  joint := fun _ => FinDist.pure [()]
  weight := FinDist.pure P.start

/-- **The data of the proposed rule for the play.** The robot does not know the type of the
principal; its belief is the same at every state. There is nothing that the overseer wants to
prevent, and the present goal is always met.

* `S`, `Θ`: the states, the types that the principal may have (implicit)
* `P`: the play
* `w`: the belief on the types
* `gain`: the utility that each type gains on landing in a state
* `harmful`: the harmful end states

The result is the data. -/
noncomputable def data (w : FinDist ℝ Θ) (gain : Θ → S → ℝ) (harmful : S → Bool) :
    Proposal 1 S Bool Unit Unit Θ where
  model := P.model
  who := [0]
  belief := fun _ => w
  given := fun _ _ => FinDist.pure [()]
  gain := gain
  discount := 1
  principal := 0
  goal := fun _ => ()
  enough := fun _ => 0
  patience := 1
  overseer := 0
  cells := []
  harmful := harmful

/-- The one joint action of the human is a joint law.

* `S`: the states (implicit)
* `P`: the play
* `s`: the state

The result is that `pure [()]` is a probability on joint actions. -/
theorem joint_ok (s : S) : (FinDist.pure [()] : FinDist ℝ (List Unit)).IsProb ∧
    ∀ as, (FinDist.pure [()] : FinDist ℝ (List Unit)).Charges as →
      P.model.toRoundForm.JointAction s as :=
  ⟨FinDist.isProb_pure _, fun as h => by
    obtain rfl : as = [()] := FinDist.Charges.of_pure h
    exact ⟨rfl, le_rfl, fun _ _ _ => List.mem_singleton.2 rfl⟩⟩

/-- **The data obey their laws.**

* `S`, `Θ`: the states, the types that the principal may have (implicit)
* `P`: the play
* `w`, `hw`: the belief, a probability
* `gain`, `harmful`: the gains and the harmful end states

The result is `Ok`. -/
theorem ok {w : FinDist ℝ Θ} (hw : w.IsProb) (gain : Θ → S → ℝ) (harmful : S → Bool) :
    (P.data w gain harmful).Ok where
  wf := {
    form := {
      robotMenu_ok := fun _ _ => by
        show [true, false] ≠ [] ∧ [true, false].Nodup
        decide
      humanMenu_ok := fun _ _ _ => by
        show [()] ≠ [] ∧ [()].Nodup
        decide
      trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
      rank_lt := fun s hs a _ as _ s' h => by
        obtain rfl : s' = P.next s a := FinDist.Charges.of_pure h
        exact P.lt s hs a }
    goals_nodup := fun _ => List.nodup_singleton _
    cond_joint := fun _ _ _ s _ => P.joint_ok s
    joint_joint := fun s _ => P.joint_ok s
    coverage := fun _ _ => ⟨(), List.mem_singleton.2 rfl, rfl⟩ }
  nodup := List.nodup_singleton _
  ne_nil := List.cons_ne_nil _ _
  belief_prob := fun _ _ => hw
  given_joint := fun _ s _ => P.joint_ok s
  mixture := fun _ _ => by
    show (FinDist.pure [()] : FinDist ℝ (List Unit)).toFinsupp =
      (w.bind fun _ => FinDist.pure [()]).toFinsupp
    rw [FinDist.toFinsupp_bind, FinDist.toFinsupp_pure]
    refine Finsupp.ext fun x => ?_
    rw [Meas.bind_apply]
    have e : ∀ (d : Meas ℝ Θ) (r : ℝ), Meas.expect d (fun _ => r) = Meas.mass d * r := fun d r => by
      simp [Meas.expect, Meas.mass, Finsupp.sum, Finset.sum_mul, smul_eq_mul]
    rw [e, FinDist.mass_toFinsupp, hw.2, one_mul]
  goal_mem := fun _ _ => List.mem_singleton.2 rfl

/-- **The mean after an action is the value at the next state.**

* `S`, `Θ`: the states, the types that the principal may have (implicit)
* `P`: the play
* `w`, `gain`, `harmful`: the data
* `f`: a function of the state
* `s`, `a`: the state and the action

The result is the equation. -/
theorem after_eq (w : FinDist ℝ Θ) (gain : Θ → S → ℝ) (harmful : S → Bool) (f : S → ℝ) (s : S)
    (a : Bool) : (P.data w gain harmful).after f s a = f (P.next s a) := by
  show ((FinDist.pure [()] : FinDist ℝ (List Unit)).bind fun _ =>
    (FinDist.pure (P.next s a) : FinDist ℝ S)).expect f = _
  rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure]

end Solo

end SafeAgents.Constrained
