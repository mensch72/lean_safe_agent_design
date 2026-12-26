import Trial.Rules.VersionsPlansBook

/-!
# On a hierarchy: the note's rule if the robot chooses plans

In the note the robot chooses one action for one move. Here it chooses a plan, which binds it until
the plan ends. The model with plans is again a hierarchy (`OpenHier.withPlans`), so the note's rule
in this hierarchy is the rule for a robot that chooses plans.

* **`plans_exactly_one`**: exactly one policy over plans fits the note's rule.
* `plans_bind`: where a plan binds, this policy follows it for certain.
* `withPlans_ok`, `withPlans_sound`: the hierarchy with plans obeys the laws that the former one
  obeys. So what is proved for all hierarchies holds also if the robot chooses plans.

The plans that repeat an action, and the check that plans of one move give back the former rule,
stand in `Trial/Rules/VersionsPlansRepeat.lean`.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar Pl ι : Type} {St : ι → Type}

namespace OpenHier

variable {N : OpenHier H A Ar ι St} {B : PlanBook Ar Pl ι St}

/-- **Every play ends, also if the robot chooses plans.**

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `N`, `B`, `hN`, `hB`: the data of the hierarchy, the plans, and their laws (the first two
  implicit)

The result is `Ok` for the hierarchy with plans. -/
theorem withPlans_ok (hN : N.Ok) (hB : B.Ok N) : (N.withPlans B).Ok where
  hand s μ hμ s' hs' := by
    obtain ⟨μ₀, h1, h2⟩ := withPlans_support hμ
    exact hN.hand _ _ h1 _ (h2 _ hs')
  way i q up hs ht h y hy := by
    obtain ⟨y₀, hy', _, _, rfl⟩ := mem_withPlans_ways.1 hy
    exact hN.way i q.1 (withoutPlans up) (withPlans_none hs) ht h y₀ hy'
  act i q up hs ht π hπ m hm := by
    obtain ⟨m₀, hm₀, rfl⟩ := exists_of_mem_support_map' hm
    exact hN.act i q.1 (withoutPlans up) (withPlans_none hs) ht _ (PlanBook.act_open hB hπ) m₀ hm₀
  menu s hs he := by
    match s with
    | [] => exact absurd he (by simp [atEdge])
    | ⟨i, q⟩ :: up =>
      have h1 := withPlans_moves ⟨hs, he⟩
      have h2 : ((N.base.model i).robotMenu q.1).Nonempty := hN.menu _ h1.1 h1.2
      show (B.openPlans N i q).Nonempty
      unfold PlanBook.openPlans
      split_ifs
      · exact Finset.singleton_nonempty _
      · exact hB.some_plan _ _ h2

/-- **Exactly one policy over plans fits the note's rule.**

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `[Fintype H]`: there are finitely many players
* `N`, `B`, `hN`, `hB`: the data of the hierarchy, the plans, and their laws (the first two
  implicit)

The result: a policy fits, and each other one that fits is the same wherever the robot chooses. -/
theorem plans_exactly_one [Fintype H] (hN : N.Ok) (hB : B.Ok N) :
    ∃ p, (N.withPlans B).Consistent p ∧ ∀ p', (N.withPlans B).Consistent p' →
      ∀ s, (N.withPlans B).Moves s → p' s = p s :=
  consistent_exactly_one (withPlans_ok hN hB)

/-- **A plan binds**: where the action of the plan that is going on is available, a policy that fits
the rule follows this plan for certain.

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `[Fintype H]`: there are finitely many players
* `N`, `B`, `hN`, `hB`: the data of the hierarchy, the plans, and their laws (the first two
  implicit)
* `p`, `hp`: a policy that fits the rule (the first implicit)
* `i`, `x`, `π`, `up`, `hs`, `ha`: a situation where the robot chooses, while the plan `π` is going
  on and its action is available (the first four implicit)

The result is an equation. -/
theorem plans_bind [Fintype H] (hN : N.Ok) (hB : B.Ok N)
    {p : (Sit ι fun i => St i × Option Pl) → Pl → ℝ} (hp : (N.withPlans B).Consistent p)
    {i : ι} {x : St i} {π : Pl} {up : Sit ι fun i => St i × Option Pl}
    (hs : (N.withPlans B).Moves (⟨i, x, some π⟩ :: up))
    (ha : B.act π i x ∈ (N.base.model i).robotMenu x) : p (⟨i, x, some π⟩ :: up) π = 1 := by
  have h1 := ((consistent_iff (withPlans_ok hN hB) p).1 hp).laws _ hs
  have h2 : (N.withPlans B).base.menuAt (⟨i, x, some π⟩ :: up) = {π} := PlanBook.openPlans_bound ha
  have h3 := h1.2.2
  rw [show (N.withPlans B).noteRule.menu (⟨i, x, some π⟩ :: up) = [π] from
    (congrArg Finset.toList h2).trans (Finset.toList_singleton π)] at h3
  simpa using h3

/-- **If the data are sound, the data with plans are.**

* `H`, `A`, `Ar`, `Pl`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  robot's plans, the names of the models, the states of each model (implicit)
* `N`, `B`, `hB`, `hS`: the data of the hierarchy, the plans, the laws of plans, and the soundness
  of the data (the first two implicit)

The result is `Sound` for the hierarchy with plans. -/
theorem withPlans_sound (hB : B.Ok N) (hS : N.Sound) : (N.withPlans B).Sound where
  stateW i q := hS.stateW i q.1
  actW := hS.actW
  unit := hS.unit
  zeta := hS.zeta
  humans := hS.humans
  aim i h q y π := by
    by_cases h1 : y.2 = B.landed i π y.2.1
    · rw [show (N.withPlans B).aimOf i h q y π = _ from ite_eq_left h1]
      exact hS.aim _ _ _ _ _
    · rw [show (N.withPlans B).aimOf i h q y π = _ from ite_eq_right h1]
      exact fun _ => le_rfl
  move i q ht π hπ := (hS.move i q.1 ht _ (PlanBook.act_open hB hπ)).map _
  dur i q ht π hπ m hm := by
    obtain ⟨m₀, hm₀, rfl⟩ := exists_of_mem_support_map' hm
    exact hS.dur i q.1 ht _ (PlanBook.act_open hB hπ) m₀ hm₀
  handed s μ hμ := by
    match s with
    | [] => exact absurd hμ (by simp [hand])
    | ⟨i, q⟩ :: up =>
      cases ht : (N.base.model i).terminal q.1 with
      | true =>
        match up with
        | [] => exact absurd ((hand_single (N := N.withPlans B) ht).symm.trans hμ) (by simp)
        | jy :: up =>
          rw [withPlans_exit ht] at hμ
          obtain rfl := Option.some.inj hμ
          exact (isProb_of_map (cons_injective _ (withoutPlans up))
            (hS.handed (withoutPlans (⟨i, q⟩ :: jy :: up)) _ (hand_exit ht))).map _
      | false =>
        rw [withPlans_enter ht] at hμ
        obtain ⟨cμ, hc, rfl⟩ := Option.map_eq_some_iff.1 hμ
        exact (isProb_of_map (cons_injective cμ.1 (withoutPlans (⟨i, q⟩ :: up))) (hS.handed
          (withoutPlans (⟨i, q⟩ :: up)) _ ((hand_enter ht).trans
            (congrArg (Option.map _) hc)))).map _
  rate := hS.rate
  one_le_edge h s := hS.one_le_edge h _
  edge_pos s := hS.edge_pos _

end OpenHier

end SafeAgents
