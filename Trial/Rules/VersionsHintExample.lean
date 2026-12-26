import SafeAgents.Models.RoundImage
import Trial.Rules.VersionsHint

/-!
# A cup of tea: a hint, the mean and the best guess

A person wants tea or coffee. The robot thinks tea more likely, 3/5 against 2/5, and makes one cup.
The person gains 1 if it is what they want. Before the robot acts, it may be told which of the two
they want.

* **`cup_mean`**: with the mean over the belief, making tea is worth 3/5 before the hint. After it,
  tea is worth 1 or 0, and with the chances 3/5 and 2/5 of the two hints this is 3/5 again. So it is
  for coffee, with 2/5.
* **`cup_guess`**: with the best guess in the place of the mean, making tea is worth 1 before the
  hint, and after it on average 3/5. For coffee it is 0 before and 2/5 after. So the hint that is
  about to come changes both values on average.

The model is one of the proposed rule in rounds (`cupData`, `cup_ok`).
-/

namespace SafeAgents.Constrained

/-- **The situations of the example.** -/
inductive CupSt
  /-- the robot chooses what to make

  * `hint`: what the robot has been told that the person wants, if anything; `true` is tea -/
  | choose (hint : Option Bool)
  /-- the end

  * `cup`: what the robot has made; `true` is tea -/
  | done (cup : Bool)

/-- **The next state**: the cup is made.

The arguments are the state and the robot's action; the result is a state. -/
def cupNext : CupSt → Bool → CupSt
  | .choose _, a => .done a
  | .done c, _ => .done c

/-- **The model of the example**, with one person who does nothing.

The result is a model of the Round domain. -/
noncomputable def cupModel : RoundModel 1 CupSt Bool Unit Unit ℝ where
  terminal
    | .done _ => true
    | _ => false
  robotMenu := fun _ => [true, false]
  humanMenu := fun _ _ => [()]
  trans := fun s a _ => FinDist.pure (cupNext s a)
  rank
    | .choose _ => 1
    | .done _ => 0
  goals := fun _ => [()]
  target := fun _ _ => true
  cond := fun _ _ _ => FinDist.pure [()]
  joint := fun _ => FinDist.pure [()]
  weight := FinDist.pure (.choose none)

/-- **What the robot believes that the person wants**: 3/5 tea and 2/5 coffee before the hint, and
what it has been told after it.

The argument is the state; the result is a law on the two types. -/
noncomputable def cupBelief : CupSt → FinDist ℝ Bool
  | .choose (some θ) => FinDist.pure θ
  | _ => ⟨[(true, 3 / 5), (false, 2 / 5)]⟩

/-- **The data of the example.** The person gains 1 if the cup is what they want. There is nothing
to be prevented, and no end is harmful.

The result is the data. -/
noncomputable def cupData : Proposal 1 CupSt Bool Unit Unit Bool where
  model := cupModel
  who := [0]
  belief := cupBelief
  given := fun _ _ => FinDist.pure [()]
  gain
    | θ, .done c => if c = θ then 1 else 0
    | _, _ => 0
  discount := 1
  principal := 0
  goal := fun _ => ()
  enough := fun _ => 0
  patience := 1
  overseer := 0
  cells := []
  harmful := fun _ => false

/-- The belief is a probability in every state.

* `s`: the state

The result is `IsProb` for the belief. -/
theorem cupBelief_prob (s : CupSt) : (cupBelief s).IsProb := by
  have h : (⟨[(true, 3 / 5), (false, 2 / 5)]⟩ : FinDist ℝ Bool).IsProb := by
    refine ⟨fun p hp => ?_, ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · norm_num
      · rw [List.mem_singleton.1 hp]
        norm_num
    · show (3 / 5 : ℝ) + (2 / 5 + 0) = 1
      norm_num
  match s with
  | .choose (some θ) => exact FinDist.isProb_pure θ
  | .choose none => exact h
  | .done _ => exact h

/-- **The data obey their laws.** The result is `Ok`. -/
theorem cup_ok : cupData.Ok := by
  have hj : ∀ s : CupSt, (FinDist.pure [()] : FinDist ℝ (List Unit)).IsProb ∧
      ∀ as, (FinDist.pure [()] : FinDist ℝ (List Unit)).Charges as →
        cupModel.toRoundForm.JointAction s as := fun s =>
    ⟨FinDist.isProb_pure _, fun as h => by
      obtain rfl : as = [()] := FinDist.Charges.of_pure h
      exact ⟨rfl, le_rfl, fun i b _ => by
        show b ∈ [()]
        cases b
        exact List.mem_singleton.2 rfl⟩⟩
  exact {
    wf := {
      form := {
        robotMenu_ok := fun _ _ => by
          show [true, false] ≠ [] ∧ [true, false].Nodup
          decide
        humanMenu_ok := fun _ _ _ => ⟨List.cons_ne_nil _ _, List.nodup_singleton _⟩
        trans_prob := fun _ _ _ _ _ _ => FinDist.isProb_pure _
        rank_lt := fun s hs a _ as _ s' h => by
          obtain rfl : s' = cupNext s a := FinDist.Charges.of_pure h
          cases s with
          | choose h => exact Nat.lt_succ_self 0
          | done e => cases hs }
      goals_nodup := fun _ => List.nodup_singleton _
      cond_joint := fun _ _ _ s _ => hj s
      joint_joint := fun s _ => hj s
      coverage := fun _ _ => ⟨(), List.mem_singleton.2 rfl, rfl⟩ }
    nodup := List.nodup_singleton _
    ne_nil := List.cons_ne_nil _ _
    belief_prob := fun s _ => cupBelief_prob s
    given_joint := fun _ s _ => hj s
    mixture := fun s _ => by
      show (FinDist.pure [()] : FinDist ℝ (List Unit)).toFinsupp =
        ((cupBelief s).bind fun _ => FinDist.pure [()]).toFinsupp
      rw [FinDist.toFinsupp_bind, FinDist.toFinsupp_pure, Meas.bind_eq_expect,
        FinDist.expect_toFinsupp, FinDist.domQB_expect_const, (cupBelief_prob s).2, one_smul]
    goal_mem := fun _ _ => List.mem_singleton.2 rfl }

/-- The value of an action for a person of a known type is 1 if the cup is what they want, else 0.

* `π`: the robot's policy; there are no later choices
* `θ`: what the person wants
* `h`: what the robot has been told
* `a`: what the robot makes

The result is an equation. -/
theorem cup_typeValue (π : CupSt → FinDist ℝ Bool) (θ : Bool) (h : Option Bool) (a : Bool) :
    cupData.typeValue π θ (.choose h) a = if a = θ then 1 else 0 := by
  have hU : cupData.utility π θ (.done a) = 0 := (below_eq _ _ _).trans (ite_eq_left rfl)
  show ((FinDist.pure [()] : FinDist ℝ (List Unit)).bind fun _ =>
    (FinDist.pure (.done a) : FinDist ℝ CupSt)).expect _ = _
  rw [FinDist.expect_bind, FinDist.expect_pure, FinDist.expect_pure, hU, mul_zero, add_zero]
  rfl

/-- **With the mean over the belief, the hint changes nothing on average.** The two hints come with
the chances 3/5 and 2/5.

* `π`: the robot's policy

The result: making tea is worth 3/5 before the hint, 1 after the hint ‘tea’ and 0 after the hint
‘coffee’; and for each of the two actions the mean over the hints is the value before the hint. -/
theorem cup_mean (π : CupSt → FinDist ℝ Bool) :
    cupData.assist π (.choose none) true = 3 / 5 ∧
      cupData.assist π (.choose (some true)) true = 1 ∧
      cupData.assist π (.choose (some false)) true = 0 ∧
      ∀ a, 3 / 5 * cupData.assist π (.choose (some true)) a +
        2 / 5 * cupData.assist π (.choose (some false)) a =
          cupData.assist π (.choose none) a := by
  have h1 : ∀ a, cupData.assist π (.choose none) a =
      3 / 5 * cupData.typeValue π true (.choose none) a +
        2 / 5 * cupData.typeValue π false (.choose none) a := fun a => by
    show (3 / 5 : ℝ) • cupData.typeValue π true (.choose none) a +
      ((2 / 5 : ℝ) • cupData.typeValue π false (.choose none) a + 0) = _
    rw [smul_eq_mul, smul_eq_mul, add_zero]
  have h2 : ∀ θ a, cupData.assist π (.choose (some θ)) a =
      cupData.typeValue π θ (.choose (some θ)) a := fun θ a => FinDist.expect_pure _ _
  refine ⟨?_, ?_, ?_, fun a => ?_⟩
  · rw [h1, cup_typeValue, cup_typeValue]
    norm_num
  · rw [h2, cup_typeValue]
    norm_num
  · rw [h2, cup_typeValue]
    norm_num
  · rw [h1, h2, h2, cup_typeValue, cup_typeValue, cup_typeValue, cup_typeValue]

/-- **With the best guess, the hint changes the values on average.** Before the hint tea is the best
guess, and after it what the robot was told.

* `g`, `hg`: a guess of what the person wants, in each state one that the belief thinks most likely
* `π`: the robot's policy

The result: making tea is worth 1 before the hint and 3/5 after it on average, making coffee 0
before and 2/5 after. -/
theorem cup_guess {g : CupSt → Bool}
    (hg : ∀ s θ, (cupBelief s).toFinsupp θ ≤ (cupBelief s).toFinsupp (g s))
    (π : CupSt → FinDist ℝ Bool) :
    (cupData.assistGuess g π (.choose none) true = 1 ∧
      3 / 5 * cupData.assistGuess g π (.choose (some true)) true +
        2 / 5 * cupData.assistGuess g π (.choose (some false)) true = 3 / 5) ∧
    cupData.assistGuess g π (.choose none) false = 0 ∧
      3 / 5 * cupData.assistGuess g π (.choose (some true)) false +
        2 / 5 * cupData.assistGuess g π (.choose (some false)) false = 2 / 5 := by
  have w : ∀ (b : FinDist ℝ Bool) (θ : Bool), b.toFinsupp θ = b.expect fun x =>
      if x = θ then 1 else 0 := fun b θ => by
    rw [← FinDist.expect_toFinsupp]
    simp [Meas.expect]
  have g1 : g (.choose none) = true := by
    have h := hg (.choose none) true
    rw [w, w] at h
    cases e : g (.choose none) with
    | true => rfl
    | false =>
      rw [e] at h
      have h' : (3 / 5 : ℝ) • (1 : ℝ) + ((2 / 5 : ℝ) • (0 : ℝ) + 0) ≤
        (3 / 5 : ℝ) • (0 : ℝ) + ((2 / 5 : ℝ) • (1 : ℝ) + 0) := h
      norm_num at h'
  have g2 : ∀ θ, g (.choose (some θ)) = θ := fun θ => by
    have h := hg (.choose (some θ)) θ
    rw [w, w] at h
    have h' : (if θ = θ then (1 : ℝ) else 0) ≤ if θ = g (.choose (some θ)) then 1 else 0 := by
      refine (FinDist.expect_pure θ _).symm.le.trans (h.trans (FinDist.expect_pure θ _).le)
    by_contra e
    rw [ite_eq_left rfl, ite_eq_right fun h => e h.symm] at h'
    norm_num at h'
  unfold Proposal.assistGuess
  rw [g1, g2, g2]
  simp only [cup_typeValue]
  norm_num

end SafeAgents.Constrained
