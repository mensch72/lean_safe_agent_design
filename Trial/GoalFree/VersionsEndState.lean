import Trial.GoalFree.VersionsActsFixed

/-!
# Only the state at the end counts

In a play of several rounds an outcome is the whole course up to the end. Klyubin and co-authors
read only the state at the end, and they let the person fix the acts in advance. This file defines
both changes, one by one and together, for a world in which the same acts are open in every state
and lead to a next state by chance (`worldPlay`). Klyubin's empowerment over `n` steps has four
versions:

| | strategies | acts fixed in advance |
|---|---|---|
| **whole courses** | `klyubin (untilEnd …)` | `klyubin (actsFixed …)` |
| **state at the end** | that of `endMenu (untilEnd …) …` | that of `openLoop …` |

* The last one is the original definition: `max_p I(acts; state after n steps)` for `n` acts that
  are fixed in advance. It comes out if both changes are made (`klyubin_openLoop`).
* To read only the end merges courses, and what merges outcomes adds nothing; so each change can
  only lower the value (`openLoop_le`). If the end shows the whole course, nothing is lost
  (`klyubin_endMenu_of_injective`).

Examples in which the four differ are in `Trial/GoalFree/VersionsEndStateExamples.lean`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### To read only the end -/

section
variable {E : Type} [Fintype E]

/-- **What the plans bring about if only one feature of the outcome counts**, for example the state
at the end of a course.

* `[Fintype E]`: `E` is finite
* `E`: the values of the feature (implicit)
* `S`: the situation
* `o`: the feature of each outcome

The result is a menu on the values of the feature, with the same plans. -/
noncomputable def endMenu (S : Situation) (o : S.Out → E) : Menu E := S.menu.garble (mergeBy o)

/-- the plans have probability laws on the values of the feature.

* `[Fintype E]`: `E` is finite
* `E`: the values of the feature (implicit)
* `S`: the situation (implicit)
* `hS`: its laws hold
* `o`: the feature of each outcome

The result is the statement. -/
theorem ok_endMenu {S : Situation} (hS : S.Ok) (o : S.Out → E) : (endMenu S o).Ok :=
  Menu.Ok.garble (mergeBy_channel o).1 (mergeBy_channel o).2 hS.menu

/-- **if only the end counts, Klyubin's empowerment is at most as large as for whole courses.**

* `[Fintype E]`: `E` is finite
* `E`: the values of the feature (implicit)
* `S`: the situation (implicit)
* `hS`: its laws hold
* `o`: the feature of each outcome

The result is the inequality. -/
theorem klyubin_endMenu_le {S : Situation} (hS : S.Ok) (o : S.Out → E) :
    klyubinEmpowerment (endMenu S o) ≤ klyubin S :=
  klyubin_garble_le hS.menu (mergeBy_channel o)

/-- **nothing is lost if the end shows the whole course.**

* `[Fintype E]`: `E` is finite
* `E`: the values of the feature (implicit)
* `S`: the situation (implicit)
* `hS`: its laws hold
* `o`: the feature of each outcome (implicit)
* `ho`: different outcomes have different values

The result is the equation. -/
theorem klyubin_endMenu_of_injective {S : Situation} (hS : S.Ok) {o : S.Out → E}
    (ho : Function.Injective o) : klyubinEmpowerment (endMenu S o) = klyubin S := by
  classical
  refine le_antisymm (klyubin_endMenu_le hS o) ?_
  obtain ⟨-, y, -⟩ := exists_reached hS.menu
  have : Nonempty S.Out := ⟨y⟩
  refine le_trans (klyubin_within_le hS.menu ((ok_endMenu hS o).garble
    (mergeBy_channel (Function.invFun o)).1 (mergeBy_channel (Function.invFun o)).2)
      (Menu.Sub.within fun i => ⟨i, funext fun z => ?_⟩))
    (klyubin_garble_le (ok_endMenu hS o) (mergeBy_channel (Function.invFun o)))
  show ∑ e, (∑ y, S.menu.law i y * mergeBy o y e) * mergeBy (Function.invFun o) e z = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ y, ∑ e, S.menu.law i y * mergeBy o y e * mergeBy (Function.invFun o) e z
      = S.menu.law i y * if y = z then 1 else 0 := fun y => by
    rw [Finset.sum_eq_single (o y) (fun e _ he => ?_) fun h => absurd (Finset.mem_univ _) h]
    · rw [mergeBy, mergeBy, ite_eq_left rfl, mul_one, Function.leftInverse_invFun ho y]
    · rw [mergeBy, ite_eq_right he.symm, mul_zero, zero_mul]
  simp only [h]
  rw [Finset.sum_eq_single z (fun y _ hy => by rw [ite_eq_right hy, mul_zero])
    fun h => absurd (Finset.mem_univ _) h, ite_eq_left rfl, mul_one]

end

/-! ### A world with the same acts in every state -/

section
variable {W A : Type} [Fintype W] [Fintype A] [Nonempty A]

/-- **The play over `n` steps in a world with the same acts in every state.** All states have the
volume 1, and nothing takes time.

* `[Fintype W]`: there are finitely many states
* `W`, `A`: the states and the acts (implicit)
* `K`: the chance of each next state after each state and act

The other two arguments are the number of steps and the present state. The result is a play. -/
noncomputable def worldPlay (K : W → A → W → ℝ) : ℕ → W → SameActs A
  | 0, _ => .stop
  | n + 1, w => .round W (K w) (fun _ => 1) (fun _ => 0) fun w' => worldPlay K n w'

/-- **The state at the end of a course.**

* `[Fintype W]`, `[Fintype A]`, `[Nonempty A]`: finitely many states and acts, at least one act
* `W`, `A`: the states and the acts (implicit)
* `K`: the chance of each next state after each state and act
* `n`, `w`: the number of steps, and the state at the start

The other arguments are the number of steps, the first state and the course. The result is a
state. -/
noncomputable def lastState (K : W → A → W → ℝ) :
    (n : ℕ) → (w : W) → (untilEnd (worldPlay K n w).tree).Out → W
  | 0, w, _ => w
  | n + 1, _, z => lastState K n z.1 z.2

/-- **The law of the state after `n` steps** in which the person takes acts that are fixed in
advance.

* `[Fintype W]`: there are finitely many states
* `W`, `A`: the states and the acts (implicit)
* `K`: the chance of each next state after each state and act
* `n`: the number of steps

The other arguments are the number of steps, the first state and the acts. The result is a function
on the states. -/
noncomputable def runLaw (K : W → A → W → ℝ) : (n : ℕ) → W → (Fin n → A) → W → ℝ
  | 0, w, _ => mergeBy id w
  | n + 1, w, f => fun e => ∑ w', K w (f 0) w' * runLaw K n w' (fun k => f k.succ) e

/-- **The original channel of Klyubin and co-authors**: from the sequences of `n` acts, fixed in
advance, to the state after `n` steps. Its capacity is their empowerment.

* `[Fintype W]`, `[Fintype A]`, `[Nonempty A]`: finitely many states and acts, at least one act
* `W`, `A`: the states and the acts (implicit)
* `K`: the chance of each next state after each state and act
* `n`: the number of steps
* `w`: the first state

The result is a menu on the states. -/
noncomputable def openLoop (K : W → A → W → ℝ) (n : ℕ) (w : W) : Menu W where
  Opt := Fin n → A
  law := runLaw K n w

/-- a play in such a world has its laws.

* `[Fintype W]`, `[Fintype A]`, `[Nonempty A]`: finitely many states and acts, at least one act
* `W`, `A`: the states and the acts (implicit)
* `K`: the chances (implicit)
* `hK`: they are probability laws
* `n`: the number of steps
* `w`: the first state

The result is the statement. -/
theorem ok_worldPlay {K : W → A → W → ℝ} (hK : ∀ w a, IsLaw (K w a)) (n : ℕ) :
    ∀ w, (worldPlay K n w).tree.Ok := by
  induction n with
  | zero => exact fun _ => trivial
  | succ n ih =>
    exact fun w => ⟨fun a => hK w a, fun _ => one_pos, fun _ => le_rfl, fun w' => ih w'⟩

/-- if the acts are fixed in advance, the state at the end of the whole course has the law `runLaw`.

* `[Fintype W]`, `[Fintype A]`, `[Nonempty A]`: finitely many states and acts, at least one act
* `W`, `A`: the states and the acts (implicit)
* `K`: the chance of each next state after each state and act
* `n`: the number of steps
* `w`: the first state
* `f`: the acts
* `e`: the state at the end

The result is the equation. -/
theorem end_fixedPlan (K : W → A → W → ℝ) (n : ℕ) : ∀ (w : W) (f : ℕ → A) (e : W),
    ∑ z, (untilEnd (worldPlay K n w).tree).menu.law (fixedPlan (worldPlay K n w) f) z
      * mergeBy (lastState K n w) z e = runLaw K n w (fun k => f k) e := by
  induction n with
  | zero =>
    intro w f e
    show ∑ _z : Unit, (1 : ℝ) * mergeBy (fun _ : Unit => w) () e = mergeBy id w e
    rw [Fintype.sum_unique, one_mul]
    rfl
  | succ n ih =>
    intro w f e
    have h : ∀ w', ∑ z : (untilEnd (worldPlay K n w').tree).Out, K w (f 0) w'
        * (untilEnd (worldPlay K n w').tree).menu.law
            (fixedPlan (worldPlay K n w') fun k => f (k + 1)) z
          * mergeBy (lastState K n w') z e
        = K w (f 0) w' * runLaw K n w' (fun k => f (k + 1)) e := fun w' => by
      rw [← ih w' (fun k => f (k + 1)) e, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => mul_assoc _ _ _
    refine (Fintype.sum_sigma _).trans ((Finset.sum_congr rfl fun w' _ => ?_).trans
      (Finset.sum_congr rfl fun w' _ => h w'))
    rfl

/-- **both changes together give the original definition**: whole courses, with acts that are fixed
in advance and with only the state at the end read, have the capacity of `openLoop`.

* `[Fintype W]`, `[Fintype A]`, `[Nonempty A]`: finitely many states and acts, at least one act
* `W`, `A`: the states and the acts (implicit)
* `K`: the chances (implicit)
* `hK`: they are probability laws
* `n`: the number of steps
* `w`: the first state

The result: the original channel has probability laws, and the two capacities are equal. -/
theorem klyubin_openLoop {K : W → A → W → ℝ} (hK : ∀ w a, IsLaw (K w a)) (n : ℕ) (w : W) :
    (openLoop K n w).Ok ∧ klyubinEmpowerment (endMenu (actsFixed (worldPlay K n w))
      (lastState K n w)) = klyubinEmpowerment (openLoop K n w) := by
  have ok := ok_endMenu (ok_actsFixed (ok_worldPlay hK n w)) (lastState K n w)
  -- each sequence of `n` acts is the beginning of an infinite one
  have ext : ∀ g : Fin n → A, ∃ f : ℕ → A, (fun k : Fin n => f k) = g := fun g =>
    ⟨fun k => if h : k < n then g ⟨k, h⟩ else Classical.arbitrary A,
      funext fun k => dite_eq_left k.2⟩
  have s1 : (endMenu (actsFixed (worldPlay K n w)) (lastState K n w)).Sub (openLoop K n w) := by
    rintro ⟨_, f, rfl⟩
    exact ⟨fun k => f k, funext fun e => (end_fixedPlan K n w f e).symm⟩
  have s2 : (openLoop K n w).Sub (endMenu (actsFixed (worldPlay K n w)) (lastState K n w)) := by
    intro g
    obtain ⟨f, rfl⟩ := ext g
    exact ⟨⟨_, f, rfl⟩, funext fun e => end_fixedPlan K n w f e⟩
  have ok2 : (openLoop K n w).Ok := fun g => by
    obtain ⟨p, hp⟩ := s2 g
    rw [← hp]
    exact ok p
  exact ⟨ok2, le_antisymm (klyubin_within_le ok ok2 s1.within) (klyubin_within_le ok2 ok s2.within)⟩

/-- **each of the two changes can only lower Klyubin's empowerment.**

* `[Fintype W]`, `[Fintype A]`, `[Nonempty A]`: finitely many states and acts, at least one act
* `W`, `A`: the states and the acts (implicit)
* `K`: the chances (implicit)
* `hK`: they are probability laws
* `n`: the number of steps
* `w`: the first state

The result is the conjunction of four inequalities: the original definition is at most the version
with strategies and the end, and at most the version with fixed acts and whole courses; both are at
most the version with strategies and whole courses. -/
theorem openLoop_le {K : W → A → W → ℝ} (hK : ∀ w a, IsLaw (K w a)) (n : ℕ) (w : W) :
    (klyubinEmpowerment (openLoop K n w)
        ≤ klyubinEmpowerment (endMenu (untilEnd (worldPlay K n w).tree) (lastState K n w)) ∧
      klyubinEmpowerment (endMenu (untilEnd (worldPlay K n w).tree) (lastState K n w))
        ≤ klyubin (untilEnd (worldPlay K n w).tree)) ∧
    klyubinEmpowerment (openLoop K n w) ≤ klyubin (actsFixed (worldPlay K n w)) ∧
      klyubin (actsFixed (worldPlay K n w)) ≤ klyubin (untilEnd (worldPlay K n w).tree) := by
  have ok := ok_worldPlay hK n w
  obtain ⟨-, e⟩ := klyubin_openLoop hK n w
  refine ⟨⟨?_, klyubin_endMenu_le (ok_untilEnd ok) _⟩, ?_, klyubin_actsFixed_le ok⟩
  · rw [← e]
    exact klyubin_within_le (ok_endMenu (ok_actsFixed ok) _) (ok_endMenu (ok_untilEnd ok) _)
      (Menu.Sub.within fun p => ⟨p.1, rfl⟩)
  · rw [← e]
    exact klyubin_endMenu_le (ok_actsFixed ok) _

end

end GoalFree

end SafeAgents
