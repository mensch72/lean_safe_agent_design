import SafeAgents.Steer.SequentialBounds

/-!
# The exact capability satisfies the note's recursions (task 4.5 (B), question C11)

`notes/steerability.md`, Section 3; the objects are those of `SafeAgents/Steer/Sequential.lean`.
Proved as stated there, under `SuccIndepRobot` or `RobotDeterministic`: `capExact_eq_capNote`
(the exact capability is that of (11)) and `capExactGreedy_eq_capGreedy` (the same for the greedy
overseer and (12)).

The step that uses the hypothesis is `expect_filter_joint`: conditioning on the robot's current
action being outside the cell `c` multiplies the expectation over the successor by `avoid s c`.
-/

namespace SafeAgents

namespace Steerability

/-- the maximum over a list commutes with a non-negative factor.

* `K`: the values
* `α`: the points of the list
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `a`: the factor
* `ha`: the hypothesis `0 ≤ a`
* `l`: the list
* `f`: the values

The result is `maxD 0 (l.map (a · f)) = a * maxD 0 (l.map f)`. -/
theorem maxD_map_const_mul {K α : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (a : K)
    (ha : 0 ≤ a) (l : List α) (f : α → K) :
    maxD 0 (l.map fun b => a * f b) = a * maxD 0 (l.map f) := by
  by_cases hl : l = []
  · subst hl
    exact (mul_zero a).symm
  refine le_antisymm (maxD_le_of_forall _ _ _ (fun h => absurd (List.map_eq_nil_iff.1 h) hl)
    fun x hx => ?_) ?_
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    exact mul_le_mul_of_nonneg_left (le_maxD_of_mem 0 _ (List.mem_map_of_mem hb)) ha
  · obtain ⟨b, hb, h⟩ := List.mem_map.1 (maxD_mem 0 (l.map f) (by simpa using hl))
    rw [← h]
    exact le_maxD_of_mem 0 _ (List.mem_map_of_mem (f := fun b => a * f b) hb)

/-- the expectation under a restricted law.

* `K`: the scalars
* `α`: the points
* `[Semiring K]`: the sums and products of the weights
* `d`: the finitely supported weights
* `p`: the event
* `f`: the integrand

The result is `E_{d restricted to p} f = E_d [f; p]`. -/
theorem expect_filter_eq {K α : Type} [Semiring K] (d : FinDist K α) (p : α → Bool) (f : α → K) :
    (d.filter p).expect f = d.expect fun a => if p a then f a else 0 := by
  obtain ⟨l⟩ := d
  simp only [FinDist.filter, FinDist.expect, smul_eq_mul, mul_ite, mul_zero]
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a.1 <;> simp [h, ih]

namespace LayeredModel

variable {K C St Ah Ar : Type}

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq C]

omit [IsStrictOrderedRing K] in
/-- `avoid s c` as an expectation under the robot's policy.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `s`: the state
* `c`: the cell

The result is `avoid s c = E_{a_r ∼ π_r(s)} 1[cell a_r ≠ c]`. -/
theorem avoid_eq_expect (M : LayeredModel K St Ah Ar C) (hM : M.WF) (s : St) (c : C) :
    M.avoid s c = (M.pol s).expect fun ar => if M.cellOf ar = c then 0 else 1 := by
  have h : ((M.pol s).expect fun ar => if M.cellOf ar = c then (0 : K) else 1)
      + ((M.pol s).expect fun ar => if decide (M.cellOf ar = c) then (1 : K) else 0) = 1 := by
    rw [← FinDist.expect_add_fun, ← expect_const_of_mass _ (hM.pol_prob s).2 (1 : K)]
    refine expect_congr_of_charges _ _ _ fun ar _ => ?_
    rw [expect_const_of_mass _ (hM.pol_prob s).2]
    by_cases h : M.cellOf ar = c <;> simp [h]
  rw [avoid, mass_filter_eq_expect]
  exact (eq_sub_of_add_eq h).symm

omit [IsStrictOrderedRing K] in
/-- **conditioning on the robot's current action** multiplies the expectation over the successor
by `avoid s c`, if the successor does not depend on the robot's action or the robot is
deterministic.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `h`: the hypothesis `SuccIndepRobot` or `RobotDeterministic`
* `s`: the state
* `hs`: the hypothesis that a step is left
* `ah`: the overseer's action
* `ha`: the hypothesis that `ah` is on the menu
* `c`: the cell
* `f`: the integrand

The result is
`E_{a_r ∼ π_r(s); cell a_r ≠ c} E_{joint s a_h a_r} f = avoid s c · E_{succ s a_h} f`. -/
theorem expect_filter_joint (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (h : M.SuccIndepRobot ∨ M.RobotDeterministic) {s : St} (hs : 0 < M.T s) {ah : Ah}
    (ha : ah ∈ M.menuH s) (c : C) (f : St → K) :
    (((M.pol s).filter fun ar => !decide (M.cellOf ar = c)).expect fun ar =>
      (M.joint s ah ar).expect f) = M.avoid s c * (M.succ s ah).expect f := by
  rw [expect_filter_eq, avoid_eq_expect M hM, succ, FinDist.expect_bind]
  rcases h with h | h
  · obtain ⟨a₀, -⟩ := List.exists_mem_of_ne_nil _ hM.acts_ne
    have hc : ∀ ar, (M.joint s ah ar).expect f = (M.joint s ah a₀).expect f := fun ar => by
      rw [← FinDist.expect_toFinsupp, h s hs ah ha ar a₀, FinDist.expect_toFinsupp]
    simp only [hc]
    rw [expect_const_of_mass _ (hM.pol_prob s).2, ← FinDist.expect_mul_const]
    congr 1
    funext ar
    by_cases h' : M.cellOf ar = c <;> simp [h']
  · obtain ⟨a, h'⟩ := h s
    have hE : ∀ F : Ar → K, (M.pol s).expect F = F a := fun F => by
      rw [← FinDist.expect_toFinsupp, h', FinDist.expect_toFinsupp, FinDist.expect_pure]
    rw [hE, hE, hE]
    by_cases h'' : M.cellOf a = c <;> simp [h'']

/-- the goal event counted from the robot's action at `s`: `E^{c::g}(s) = avoid s c · C^g(s)`.

* `g`: the goal
* `c`: the cell
* `s`: the state
* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `h`: the hypothesis `SuccIndepRobot` or `RobotDeterministic`

The leading ∀ binds the rest `g` of the goal, its first cell `c` and the state `s`; the unnamed
hypothesis is `g.length ≤ T s`.  The result is the displayed equation. -/
theorem capExactE_cons (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (h : M.SuccIndepRobot ∨ M.RobotDeterministic) : ∀ (g : List C) (c : C) (s : St),
    g.length ≤ M.T s → M.capExactE (c :: g) s = M.avoid s c * M.capNote g s
  | [], c, s, _ => by rw [capExactE, capNote, mul_one]
  | d :: g, c, s, hl => by
      rw [List.length_cons] at hl
      have hs : 0 < M.T s := by omega
      rw [capExactE, capNote, ← maxD_map_const_mul _ (avoid_bounds M hM s c).1]
      congr 1
      refine List.map_congr_left fun ah ha => ?_
      rw [expect_filter_joint M hM h hs ha]
      congr 1
      refine expect_congr_of_charges _ _ _ fun s' hs' => ?_
      have hT := succ_T M hM hs ha hs'
      exact capExactE_cons M hM h g d s' (by omega)

/-- **C11.**  Under either hypothesis the exact capability satisfies (11).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `h`: the hypothesis `SuccIndepRobot` or `RobotDeterministic`
* `g`: the goal
* `s`: the state
* `hg`: the hypothesis that `g` has at most `T s` cells

The result is `M.capExact g s = M.capNote g s`. -/
theorem capExact_eq_capNote (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (h : M.SuccIndepRobot ∨ M.RobotDeterministic) (g : List C) (s : St)
    (hg : g.length ≤ M.T s) : M.capExact g s = M.capNote g s := by
  cases g with
  | nil => rfl
  | cons c g =>
    rw [List.length_cons] at hg
    have hs : 0 < M.T s := by omega
    rw [capExact, capNote]
    congr 1
    refine List.map_congr_left fun ah ha => ?_
    refine expect_congr_of_charges _ _ _ fun s' hs' => ?_
    have hT := succ_T M hM hs ha hs'
    exact capExactE_cons M hM h g c s' (by omega)

omit [IsStrictOrderedRing K] in
/-- the goal event counted from the robot's action at `s`, for the greedy overseer:
`E^{c::g}(s) = avoid s c · Ĉ^g(s)`.

* `g`: the goal
* `c`: the cell
* `s`: the state
* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` wherever a step is left
* `h`: the hypothesis `SuccIndepRobot` or `RobotDeterministic`

The leading ∀ binds the rest `g` of the goal, its first cell `c` and the state `s`; the unnamed
hypothesis is `g.length ≤ T s`.  The result is the displayed equation. -/
theorem capExactGreedyE_cons (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c, 0 < M.prevCap s c)
    (h : M.SuccIndepRobot ∨ M.RobotDeterministic) : ∀ (g : List C) (c : C) (s : St),
    g.length ≤ M.T s →
      M.capExactGreedyE greedy (c :: g) s = M.avoid s c * M.capGreedy greedy g s
  | [], c, s, _ => by rw [capExactGreedyE, capGreedy, mul_one]
  | d :: g, c, s, hl => by
      rw [List.length_cons] at hl
      have hs : 0 < M.T s := by omega
      have ha := (hgr s hs d).1
      rw [capExactGreedyE, expect_filter_joint M hM h hs ha,
        capGreedy_cons M greedy d g s (hq s hs d).ne']
      congr 1
      refine expect_congr_of_charges _ _ _ fun s' hs' => ?_
      have hT := succ_T M hM hs ha hs'
      exact capExactGreedyE_cons M hM greedy hgr hq h g d s' (by omega)

/-- **C11.**  Under either hypothesis the exact capability of the greedy overseer satisfies (12).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` wherever a step is left
* `h`: the hypothesis `SuccIndepRobot` or `RobotDeterministic`
* `g`: the goal
* `s`: the state
* `hg`: the hypothesis that `g` has at most `T s` cells

The result is `M.capExactGreedy greedy g s = M.capGreedy greedy g s`. -/
theorem capExactGreedy_eq_capGreedy (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (greedy : St → C → Ah) (hgr : M.IsGreedy greedy)
    (hq : ∀ s, 0 < M.T s → ∀ c, 0 < M.prevCap s c)
    (h : M.SuccIndepRobot ∨ M.RobotDeterministic) (g : List C) (s : St)
    (hg : g.length ≤ M.T s) : M.capExactGreedy greedy g s = M.capGreedy greedy g s := by
  cases g with
  | nil => rfl
  | cons c g =>
    rw [List.length_cons] at hg
    have hs : 0 < M.T s := by omega
    have ha := (hgr s hs c).1
    rw [capExactGreedy, capGreedy_cons M greedy c g s (hq s hs c).ne']
    refine expect_congr_of_charges _ _ _ fun s' hs' => ?_
    have hT := succ_T M hM hs ha hs'
    exact capExactGreedyE_cons M hM greedy hgr hq h g c s' (by omega)

end LayeredModel

end Steerability

end SafeAgents
