import SafeAgents.Models.Discount
import Trial.Analyst.VersionsErrorModel

/-!
# A family of ways home, for the bounds with a number for each state

One family of game forms, with two lists of chances `h` and `t`.  A person is on the way home.  At
`leg (i + 1)` at most `i + 1` legs are to come; the next one brings them home at once with chance
`h i`, into a trap with chance `t i`, and to `leg i` otherwise.  At `leg 0` they are at home too.
The goal is to come home.

* `gac_leg`: the capability of coming home is one minus the chance of the trap (`risk`).
* `expect_sum_leg`: the mean sum of numbers met on the way (`met`).
* `near_leg`: two members of the family with the same `h` differ at `leg (i + 1)` by the difference
  of the chances of the trap.

`VersionsErrorEx.lean` draws the conclusions.
-/

namespace SafeAgents.ErrorByState

/-- The signature: one person with one action, to go on.

The result is a signature. -/
def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [()]

/-- The states of the way home. -/
inductive St
  /-- At most `i` legs are to come.

  * `i`: the number of legs -/
  | leg (i : ℕ)
  /-- The person came home early. -/
  | home
  /-- The person is in a trap. -/
  | trap

/-- **The family of ways home.**

* `h`: the chance to come home at once, for each number of legs that would remain
* `t`: the chance of the trap, for each number of legs that would remain

The result is an event game form over `ℚ`; one leg takes one unit of time. -/
def game (h t : ℕ → ℚ) : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .leg (i + 1) => ⟨[(((), .leg (i + 1)), 1)]⟩
    | _ => ⟨[]⟩
  land := fun _ y _ =>
    match y with
    | .leg (i + 1) => ⟨[(.home, h i), (.trap, t i), (.leg i, 1 - h i - t i)]⟩
    | _ => FinDist.pure .trap
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .leg i => i
    | _ => 0

/-- What the person does: they go on.

The result is a behaviour at each state. -/
def goOn : StatePolicy sig St ℚ := fun _ _ => FinDist.pure ()

/-- The goal: to be at home, early or after the last leg.  Applied to a state (the unnamed argument)
the result is a truth value. -/
def goal : St → Bool
  | .leg 0 => true
  | .home => true
  | _ => false

/-- The chances of a way home: none is negative, and the two chances of a leg add up to at most 1.

* `h`: the chances to come home at once
* `t`: the chances of the trap

The result is a proposition about the two lists. -/
def Chances (h t : ℕ → ℚ) : Prop := ∀ i, 0 ≤ h i ∧ 0 ≤ t i ∧ h i + t i ≤ 1

variable {h t t' : ℕ → ℚ}

/-- Each way home is well formed.

* `h`, `t`: the chances to come home at once, and of the trap
* `hc`: the hypothesis that they are chances

The result is `(game h t).WF`. -/
theorem game_wf (hc : Chances h t) : (game h t).WF where
  pre_nonneg := by
    rintro ((_ | i) | _ | _) p hp <;> simp [game] at hp
    subst hp
    exact zero_le_one
  pre_mass := by
    rintro ((_ | i) | _ | _) <;> simp [game, EventGameForm.isTerminal, FinDist.mass]
  menu_ok := fun x p _ => ⟨by simp [EventGameForm.menuAt, sig], List.nodup_singleton _⟩
  chance_forced := fun _ _ _ h => by simp [sig] at h
  land_prob := by
    rintro ((_ | i) | _ | _) p ⟨w, hp, -⟩ a - <;> simp [game] at hp
    obtain ⟨rfl, -⟩ := hp
    refine ⟨fun r hr => ?_, by simp [game, FinDist.mass]⟩
    simp only [game, List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨h1, h2, h3⟩ := hc i
    rcases hr with rfl | rfl | rfl
    · exact h1
    · exact h2
    · show 0 ≤ 1 - h i - t i
      linarith
  rank_lt := by
    rintro ⟨x, e, y, a, z⟩ ⟨⟨w, hp, -⟩, -, ⟨w', hl, -⟩⟩
    rcases x with (_ | i) | _ | _ <;> simp [game] at hp
    obtain ⟨⟨-, rfl⟩, -⟩ := hp
    simp only [game, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [game]
  hold_wf := fun _ _ => WaitLaw.fixed_wf zero_le_one

/-- To go on is a policy.

* `h`, `t`: the chances to come home at once, and of the trap

The result is `goOn.IsPolicyAtDraws (game h t)`. -/
theorem goOn_isPolicy : goOn.IsPolicyAtDraws (game h t) where
  onMenu := fun _ _ _ _ => List.mem_singleton.2 rfl
  prob := fun _ _ _ _ => FinDist.isProb_pure _

/-- The mean of a function of the next move at `leg (i + 1)`.

* `h`, `t`: the chances to come home at once, and of the trap
* `i`: the number of legs that remain after the next one
* `F`: the function of the move

The result is the sum over the three landings. -/
theorem moveLaw_expect (i : ℕ) (F : Move sig St → ℚ) :
    ((game h t).moveLaw goOn (.leg (i + 1))).expect F
      = h i * F ⟨.leg (i + 1), (), .leg (i + 1), (), .home⟩
        + (t i * F ⟨.leg (i + 1), (), .leg (i + 1), (), .trap⟩
          + (1 - h i - t i) * F ⟨.leg (i + 1), (), .leg (i + 1), (), .leg i⟩) := by
  simp only [EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
  simp [game, goOn, FinDist.pure, FinDist.expect]

/-- The chance of the trap on the way home.

* `h`, `t`: the chances to come home at once, and of the trap

Applied to the number of legs (the unnamed argument) the result is a number. -/
def risk (h t : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i + 1 => t i + (1 - h i - t i) * risk h t i

/-- **The capability of coming home** is one minus the chance of the trap.

* `h`, `t`: the chances to come home at once, and of the trap
* `hc`: the hypothesis that they are chances
* `n`: the number of legs

The result is the equation for the capability at `leg n`, without discounting. -/
theorem gac_leg (hc : Chances h t) (n : ℕ) :
    (game h t).gac (fun _ => 1) goOn goal (fun _ => 0) (.leg n) = 1 - risk h t n := by
  have hG := (game_wf hc).rank_lt
  have hσ := (goOn_isPolicy (h := h) (t := t)).onMenu
  induction n with
  | zero => simp [EventGameForm.gac, goal, risk]
  | succ n ih =>
    have h1 : (game h t).gacBelow (fun _ => 1) goOn goal (fun _ => 0) .trap = 0 :=
      (game h t).gacBelow_of_terminal hG hσ _ _ _ rfl
    have h2 : ∀ z, (game h t).hit goal ⟨.leg (n + 1), (), .leg (n + 1), (), z⟩ = goal z :=
      fun z => by simp [EventGameForm.hit, game]
    have h3 : (game h t).gac (fun _ => 1) goOn goal (fun _ => 0) (.leg (n + 1))
        = (game h t).gacBelow (fun _ => 1) goOn goal (fun _ => 0) (.leg (n + 1)) := by
      simp [EventGameForm.gac, goal]
    rw [h3, (game h t).gacBelow_of_not_terminal hG hσ _ _ _ rfl, moveLaw_expect, h2, h2, h2]
    have h4 : (if goal (.leg n) = true then (1 : ℚ)
        else (game h t).gacBelow (fun _ => 1) goOn goal (fun _ => 0) (.leg n))
        = 1 - risk h t n := ih
    rw [h4]
    simp only [goal, ↓reduceIte, Bool.false_eq_true, h1, risk]
    ring

/-- The numbers of the states: at `leg (i + 1)` the number `e i`, elsewhere 0.

* `e`: the list of the numbers

Applied to a state (the unnamed argument) the result is a number. -/
def num (e : ℕ → ℚ) : St → ℚ
  | .leg (i + 1) => e i
  | _ => 0

/-- The mean sum of the numbers met on the way home, by recursion.

* `h`, `t`: the chances to come home at once, and of the trap
* `e`: the list of the numbers

Applied to the number of legs (the unnamed argument) the result is a number. -/
def met (h t e : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | i + 1 => e i + (1 - h i - t i) * met h t e i

/-- **The mean sum of the numbers met on the plays from `leg n`** follows the recursion `met`.

* `h`, `t`: the chances to come home at once, and of the trap
* `hc`: the hypothesis that they are chances
* `e`: the list of the numbers
* `n`: the number of legs

The result is the equation of the mean over the plays with `met h t e n`. -/
theorem expect_sum_leg (hc : Chances h t) (e : ℕ → ℚ) (n : ℕ) :
    ((game h t).pathLawFrom goOn (.leg n)).expect (fun l => (l.map fun m => num e m.src).sum)
      = met h t e n := by
  have hend : ∀ (n : ℕ) (x : St), (game h t).isTerminal x = true →
      ((game h t).pathLaw goOn n x).expect (fun l => (l.map fun m => num e m.src).sum) = 0 := by
    intro n x hx
    cases n <;> simp [EventGameForm.pathLaw, hx, FinDist.pure, FinDist.expect]
  change ((game h t).pathLaw goOn n (.leg n)).expect _ = _
  induction n with
  | zero => exact hend 0 _ rfl
  | succ n ih =>
    have h0 : (game h t).isTerminal (.leg (n + 1)) = false := rfl
    rw [EventGameForm.pathLaw, h0]
    simp only [Bool.false_eq_true, ↓reduceIte, FinDist.expect_bind, FinDist.expect_map,
      List.map_cons, List.sum_cons]
    have h1 : ∀ (c : ℚ) (x : St), (((game h t).pathLaw goOn n x).expect fun l =>
        c + (l.map fun m => num e m.src).sum)
        = c + ((game h t).pathLaw goOn n x).expect fun l => (l.map fun m => num e m.src).sum := by
      intro c x
      simp only [add_comm c]
      exact FinDist.expect_add_const
        ((game h t).pathLaw_isProb (game_wf hc) goOn goOn_isPolicy n x).2 _ _
    simp only [h1]
    rw [moveLaw_expect, hend n .home rfl, hend n .trap rfl, ih, met]
    simp only [num]
    ring

/-- The interpretation map between two ways home: everything stands for itself.

The result is an interpretation map. -/
def same : InterpMap sig sig St St := ⟨id, id, id⟩

/-- **Two ways home with the same `h` differ at `leg (i + 1)` by the difference of the chances of
the trap.**

* `h`: the chances to come home at once, in both
* `t`, `t'`: the chances of the trap in reality and in the model
* `x`: the state
* `hx`: the hypothesis that it is no end

The result is that the laws of the next move are near, with the number `|t i - t' i|`. -/
theorem near_leg (x : St) (hx : (game h t).isTerminal x = false) :
    FinDist.Near (num (fun i => |t i - t' i|) x) (((game h t).moveLaw goOn x).map same.move)
      ((game h t').moveLaw goOn (same.st x)) := by
  rcases x with (_ | i) | _ | _
  · exact absurd hx (by simp [game, EventGameForm.isTerminal])
  · intro R f hR hf
    rw [FinDist.expect_map]
    change |((game h t).moveLaw goOn (.leg (i + 1))).expect f
      - ((game h t').moveLaw goOn (.leg (i + 1))).expect f| ≤ _
    rw [moveLaw_expect, moveLaw_expect]
    set a := f ⟨.leg (i + 1), (), .leg (i + 1), (), .trap⟩ with ha
    set b := f ⟨.leg (i + 1), (), .leg (i + 1), (), .leg i⟩ with hb
    have h1 : h i * f ⟨.leg (i + 1), (), .leg (i + 1), (), .home⟩
          + (t i * a + (1 - h i - t i) * b)
        - (h i * f ⟨.leg (i + 1), (), .leg (i + 1), (), .home⟩
          + (t' i * a + (1 - h i - t' i) * b)) = (t i - t' i) * (a - b) := by ring
    rw [h1, abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _)
    · linarith [(hf ⟨.leg (i + 1), (), .leg (i + 1), (), .trap⟩).1,
        (hf ⟨.leg (i + 1), (), .leg (i + 1), (), .leg i⟩).2]
    · linarith [(hf ⟨.leg (i + 1), (), .leg (i + 1), (), .trap⟩).2,
        (hf ⟨.leg (i + 1), (), .leg (i + 1), (), .leg i⟩).1]
  · exact absurd hx (by simp [game, EventGameForm.isTerminal])
  · exact absurd hx (by simp [game, EventGameForm.isTerminal])

end SafeAgents.ErrorByState
