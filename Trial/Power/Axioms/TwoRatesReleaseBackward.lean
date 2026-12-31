import Trial.Power.Axioms.TwoRatesGeneralHorizonBellman
import Trial.Power.Axioms.StockChainTerminalLoss

/-!
# Backward induction for a finite-horizon release/wait asset

The state is a positive current count and a Boolean recording whether the asset
is still available.  With count discount `a > 0`, an action with bonus `b`
changes the current count `x` and the next count `y` according to `x = b + a * y`.
Waiting has bonus zero and preserves the asset; releasing adds `Δ` once and
clears it.  Thus a release affects the current count and all earlier counts,
but not later counts.

The value recursion below compares the two actions at every positive state.
Its horizon `K` means `K` actions followed by the terminal date, so its cost is
exactly `roundLossThrough g θ K` of the induced count profile.  The main results
prove that the structural recursion returns a feasible optimal action list and
that its value bounds every other feasible release/wait list of the same length.
-/

namespace SafeAgents.TwoRates

/-- The two actions available for a once-released asset. -/
inductive AssetReleaseAction where
  | wait
  | release
  deriving DecidableEq

/-- A current capability count and whether the asset can still be released. -/
structure AssetReleaseState where
  count : ℝ
  available : Bool

namespace AssetRelease

open AssetReleaseAction

/-- The count increment caused by an action. -/
def bonus (Δ : ℝ) : AssetReleaseAction → ℝ
  | .wait => 0
  | .release => Δ

/-- The next state, using `x = bonus + a * y`.  The menu below excludes a
release for which the resulting next count would not be positive. -/
noncomputable def next (a Δ : ℝ) (s : AssetReleaseState) (act : AssetReleaseAction) :
    AssetReleaseState where
  count := (s.count - bonus Δ act) / a
  available := match act with
    | .wait => s.available
    | .release => false

/-- The finite action menu.  Waiting is always available; releasing requires
an available asset and a strictly positive resulting next count. -/
noncomputable def menu (Δ : ℝ) (s : AssetReleaseState) : List AssetReleaseAction :=
  if s.available then
    if Δ < s.count then [.wait, .release] else [.wait]
  else [.wait]

/-- Membership in the release/wait menu, explicitly. -/
theorem mem_menu_iff {Δ : ℝ} {s : AssetReleaseState} {act : AssetReleaseAction} :
    act ∈ menu Δ s ↔
      act = .wait ∨ (act = .release ∧ s.available = true ∧ Δ < s.count) := by
  cases s with
  | mk x available =>
      cases available <;> cases act <;> simp [menu] <;> split_ifs <;> simp_all

/-- Waiting belongs to every menu. -/
theorem wait_mem_menu (Δ : ℝ) (s : AssetReleaseState) : .wait ∈ menu Δ s := by
  rw [mem_menu_iff]
  exact Or.inl rfl

/-- Every menu is nonempty. -/
theorem menu_ne_nil (Δ : ℝ) (s : AssetReleaseState) : menu Δ s ≠ [] := by
  intro h
  have := wait_mem_menu Δ s
  rw [h] at this
  simp at this

/-- An action in the menu leads to a positive next count. -/
theorem next_count_pos {a Δ : ℝ} {s : AssetReleaseState} {act : AssetReleaseAction}
    (ha : 0 < a) (hs : 0 < s.count) (hact : act ∈ menu Δ s) :
    0 < (next a Δ s act).count := by
  rw [mem_menu_iff] at hact
  rcases hact with rfl | ⟨rfl, hav, hΔx⟩
  · simp only [next, bonus, sub_zero]
    exact div_pos hs ha
  · simp only [next, bonus]
    exact div_pos (sub_pos.mpr hΔx) ha

/-- Releasing clears the asset; waiting preserves its availability flag. -/
@[simp] theorem next_available_release (a Δ : ℝ) (s : AssetReleaseState) :
    (next a Δ s .release).available = false := rfl

@[simp] theorem next_available_wait (a Δ : ℝ) (s : AssetReleaseState) :
    (next a Δ s .wait).available = s.available := rfl

end AssetRelease

/-- A tagged minimum over a nonempty list.  Ties are won by the earlier action.
The second component is cached so that the value and policy recursions use
exactly the same comparison. -/
noncomputable def bestTagged {α : Type} (q : α → ℝ) : List α → Option (α × ℝ)
  | [] => none
  | a :: as =>
      match bestTagged q as with
      | none => some (a, q a)
      | some p => if q a ≤ p.2 then some (a, q a) else some p

/-- Specification of `bestTagged`: it returns a member with its tagged cost,
and that cost is below the cost of every list member. -/
theorem bestTagged_spec {α : Type} (q : α → ℝ) : ∀ (l : List α), l ≠ [] →
    ∃ p : α × ℝ, bestTagged q l = some p ∧ p.1 ∈ l ∧ p.2 = q p.1 ∧
      ∀ b ∈ l, p.2 ≤ q b
  | [], h => (h rfl).elim
  | [a], _ => by
      refine ⟨(a, q a), by simp [bestTagged], by simp, rfl, ?_⟩
      intro b hb
      simp only [List.mem_singleton] at hb
      subst b
      exact le_rfl
  | a :: b :: as, _ => by
      obtain ⟨p, hp, hpmem, hpq, hmin⟩ := bestTagged_spec q (b :: as) (by simp)
      by_cases h : q a ≤ p.2
      · refine ⟨(a, q a), ?_, by simp, rfl, ?_⟩
        · change (match bestTagged q (b :: as) with
            | none => some (a, q a)
            | some p => if q a ≤ p.2 then some (a, q a) else some p) = some (a, q a)
          rw [hp]
          simp [h]
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact le_rfl
          · exact h.trans (hmin c hc)
      · refine ⟨p, ?_, by simp [hpmem], hpq, ?_⟩
        · change (match bestTagged q (b :: as) with
            | none => some (a, q a)
            | some p => if q a ≤ p.2 then some (a, q a) else some p) = some p
          rw [hp]
          simp [h]
        · intro c hc
          rcases List.mem_cons.mp hc with hca | hc
          · have hlt : p.2 < q a := lt_of_not_ge h
            rw [hca]
            exact hlt.le
          · exact hmin c hc

end SafeAgents.TwoRates

namespace SafeAgents.TwoRates
namespace AssetRelease

/-- The optimal terminal-inclusive loss with `K` actions still to take. -/
noncomputable def value (a g θ Δ : ℝ) : ℕ → AssetReleaseState → ℝ
  | 0, s => s.count ^ (-θ)
  | K + 1, s =>
      let q := fun act => s.count ^ (-θ) +
        g * value a g θ Δ K (next a Δ s act)
      ((bestTagged q (menu Δ s)).map Prod.snd).getD 0

/-- The cost of an action followed by an optimal `K`-action continuation. -/
noncomputable def actionCost (a g θ Δ : ℝ) (K : ℕ)
    (s : AssetReleaseState) (act : AssetReleaseAction) : ℝ :=
  s.count ^ (-θ) + g * value a g θ Δ K (next a Δ s act)

/-- The action selected by backward induction.  Horizon zero has no action, so
its conventional policy value is `wait`. -/
noncomputable def policy (a g θ Δ : ℝ) : ℕ → AssetReleaseState → AssetReleaseAction
  | 0, _ => .wait
  | K + 1, s =>
      ((bestTagged (actionCost a g θ Δ K s) (menu Δ s)).map Prod.fst).getD .wait

/-- The combined value/policy specification at a positive state.  The selected
action belongs to the menu, attains the recursive value, and has minimum cost
among all currently admissible actions. -/
theorem policy_spec (a g θ Δ : ℝ) (K : ℕ) (s : AssetReleaseState) :
    ∃ act ∈ menu Δ s,
      policy a g θ Δ (K + 1) s = act ∧
      value a g θ Δ (K + 1) s = actionCost a g θ Δ K s act ∧
      ∀ b ∈ menu Δ s, actionCost a g θ Δ K s act ≤ actionCost a g θ Δ K s b := by
  let q := actionCost a g θ Δ K s
  obtain ⟨p, hp, hpmem, hpq, hmin⟩ :=
    bestTagged_spec q (menu Δ s) (menu_ne_nil Δ s)
  refine ⟨p.1, hpmem, ?_, ?_, ?_⟩
  · simp only [policy, q] at *
    rw [hp]
    rfl
  · change ((bestTagged q (menu Δ s)).map Prod.snd).getD 0 = q p.1
    rw [hp]
    simpa using hpq
  · intro b hb
    change q p.1 ≤ q b
    rw [← hpq]
    exact hmin b hb

/-- The selected action is always admissible. -/
theorem policy_mem_menu (a g θ Δ : ℝ) (K : ℕ) (s : AssetReleaseState) :
    policy a g θ Δ (K + 1) s ∈ menu Δ s := by
  obtain ⟨act, hact, hpolicy, hvalue, hmin⟩ := policy_spec a g θ Δ K s
  rw [hpolicy]
  exact hact

/-- The one-step Bellman equation evaluated at the selected action. -/
theorem value_succ_eq_actionCost_policy (a g θ Δ : ℝ) (K : ℕ)
    (s : AssetReleaseState) :
    value a g θ Δ (K + 1) s =
      actionCost a g θ Δ K s (policy a g θ Δ (K + 1) s) := by
  obtain ⟨act, hact, hpolicy, hvalue, hmin⟩ := policy_spec a g θ Δ K s
  rw [hpolicy]
  exact hvalue

/-- Backward induction selects a minimum-cost admissible action. -/
theorem actionCost_policy_le (a g θ Δ : ℝ) (K : ℕ) (s : AssetReleaseState)
    {act : AssetReleaseAction} (hact : act ∈ menu Δ s) :
    actionCost a g θ Δ K s (policy a g θ Δ (K + 1) s) ≤
      actionCost a g θ Δ K s act := by
  obtain ⟨b, hb, hpolicy, hvalue, hmin⟩ := policy_spec a g θ Δ K s
  rw [hpolicy]
  exact hmin act hact

end AssetRelease
end SafeAgents.TwoRates

namespace SafeAgents.TwoRates
namespace AssetRelease

/-- An action list is feasible when every action belongs to the menu at the
state reached by its prefix. -/
def Feasible (a Δ : ℝ) (s : AssetReleaseState) : List AssetReleaseAction → Prop
  | [] => True
  | act :: as => act ∈ menu Δ s ∧ Feasible a Δ (next a Δ s act) as

/-- The terminal-inclusive discounted loss of an action list. -/
noncomputable def pathCost (a g θ Δ : ℝ) (s : AssetReleaseState) :
    List AssetReleaseAction → ℝ
  | [] => s.count ^ (-θ)
  | act :: as => s.count ^ (-θ) +
      g * pathCost a g θ Δ (next a Δ s act) as

/-- The complete action list generated by the backward policy. -/
noncomputable def actions (a g θ Δ : ℝ) : ℕ → AssetReleaseState → List AssetReleaseAction
  | 0, _ => []
  | K + 1, s =>
      let act := policy a g θ Δ (K + 1) s
      act :: actions a g θ Δ K (next a Δ s act)

/-- The generated list is feasible from every positive state. -/
theorem actions_feasible (a g θ Δ : ℝ) (ha : 0 < a)
    (K : ℕ) (s : AssetReleaseState) (hs : 0 < s.count) :
    Feasible a Δ s (actions a g θ Δ K s) := by
  induction K generalizing s with
  | zero => trivial
  | succ K ih =>
      let act := policy a g θ Δ (K + 1) s
      have hact : act ∈ menu Δ s := policy_mem_menu a g θ Δ K s
      have hnext : 0 < (next a Δ s act).count := next_count_pos ha hs hact
      change act ∈ menu Δ s ∧
        Feasible a Δ (next a Δ s act) (actions a g θ Δ K (next a Δ s act))
      exact ⟨hact, ih (next a Δ s act) hnext⟩

/-- Following the generated list attains the backward-recursion value. -/
theorem pathCost_actions (a g θ Δ : ℝ) (K : ℕ) (s : AssetReleaseState) :
    pathCost a g θ Δ s (actions a g θ Δ K s) = value a g θ Δ K s := by
  induction K generalizing s with
  | zero => rfl
  | succ K ih =>
      let act := policy a g θ Δ (K + 1) s
      change s.count ^ (-θ) + g *
        pathCost a g θ Δ (next a Δ s act) (actions a g θ Δ K (next a Δ s act)) = _
      rw [ih]
      simpa only [act, actionCost] using
        (value_succ_eq_actionCost_policy a g θ Δ K s).symm

/-- **Global finite-horizon optimality.**  For every feasible list of `K`
actions, the backward value is no greater than its terminal-inclusive path
cost.  The proof uses the one-step minimum and the induction hypothesis for
the residual list. -/
theorem value_le_pathCost (a g θ Δ : ℝ) (ha : 0 < a) (hg : 0 ≤ g)
    (K : ℕ) (s : AssetReleaseState) (hs : 0 < s.count)
    (as : List AssetReleaseAction) (hlen : as.length = K)
    (hfeas : Feasible a Δ s as) :
    value a g θ Δ K s ≤ pathCost a g θ Δ s as := by
  induction K generalizing s as with
  | zero =>
      cases as with
      | nil => exact le_rfl
      | cons act as => simp at hlen
  | succ K ih =>
      cases as with
      | nil => simp at hlen
      | cons act as =>
          change act ∈ menu Δ s ∧ Feasible a Δ (next a Δ s act) as at hfeas
          have hact : act ∈ menu Δ s := hfeas.1
          have hnext : 0 < (next a Δ s act).count := next_count_pos ha hs hact
          have hlenTail : as.length = K := by
            simp only [List.length_cons] at hlen
            omega
          have hIH := ih (next a Δ s act) hnext as hlenTail hfeas.2
          calc
            value a g θ Δ (K + 1) s =
                actionCost a g θ Δ K s (policy a g θ Δ (K + 1) s) :=
              value_succ_eq_actionCost_policy a g θ Δ K s
            _ ≤ actionCost a g θ Δ K s act :=
              actionCost_policy_le a g θ Δ K s hact
            _ = s.count ^ (-θ) + g * value a g θ Δ K (next a Δ s act) := rfl
            _ ≤ s.count ^ (-θ) + g * pathCost a g θ Δ (next a Δ s act) as :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hIH hg)
            _ = pathCost a g θ Δ s (act :: as) := rfl

/-- The generated list has exactly the requested number of actions. -/
theorem length_actions (a g θ Δ : ℝ) (K : ℕ) (s : AssetReleaseState) :
    (actions a g θ Δ K s).length = K := by
  induction K generalizing s with
  | zero => rfl
  | succ K ih =>
      let act := policy a g θ Δ (K + 1) s
      change (act :: actions a g θ Δ K (next a Δ s act)).length = K + 1
      rw [List.length_cons, ih]

end AssetRelease
end SafeAgents.TwoRates
