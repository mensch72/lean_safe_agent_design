import Trial.Rules.HierActual

/-!
# One behaviour for the actualist view

In the actualist view a person counts as far as he or she will really live, given what the robot
will do. Several behaviours can fit this (`actual_either` in `Trial/Rules/HierActual.lean`): each
brings one of two persons about and is then right by its own standard. A further sentence can pick
one of them.

* **`OpenHier.actual_picked`**: go backwards from the end. In each situation compare the choices
  that fit by any list of standards, the first one first, and break the last ties by the chance that
  each person will live, person by person (`OpenHier.livesInTurn`). Then exactly one behaviour is
  picked. A standard may read the present and all later choices.
* **`OpenHier.actual_picked_power`**: for example the greatest long-term power in which everybody
  counts.

Which standard to take is a normative question: it says whose power decides if both choices can
justify themselves.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type}

/-- **For each person in turn, the chance that this person will live.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `N`: the hierarchy of models
* `alive`: who lives in which situation

The result is a list of standards. -/
noncomputable def livesInTurn [Fintype H] (N : OpenHier H A Ar ι St)
    (alive : H → Sit ι St → Bool) : List ((Sit ι St → Ar → ℝ) → Sit ι St → ℝ) :=
  univ.toList.map fun h p s => N.lives alive h p s

variable {N : OpenHier H A Ar ι St}

/-- **Exactly one behaviour is picked** among those that fit the actualist view, if the choices that
fit are compared by any list of standards, and the last ties are broken by the chance that each
person will live.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `[Fintype H]`: finitely many players
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `hξ`, `hη`: the signs of the exponents of the metric
* `alive`: who lives in which situation (implicit)
* `ha`: in each situation in which the robot moves somebody lives
* `len`, `hl`: how long the last situation counts
* `crit`, `hc`: the standards by which behaviours that fit are compared, the first one first; each
  reads the present and later choices and is continuous in the present one

The result says that exactly one behaviour is picked. -/
theorem actual_picked [Fintype H] [DecidableEq (Sit ι St)] (hN : N.Ok) (hS : N.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) {alive : H → Sit ι St → Bool}
    (ha : ∀ s, N.Moves s → ∃ g, alive g s = true) {len : Sit ι St → ℝ} (hl : ∀ u, 0 < len u)
    {crit : List ((Sit ι St → Ar → ℝ) → Sit ι St → ℝ)} (hc : ∀ c ∈ crit, N.IsLevel c) :
    ∃ p, (N.actualRule hN alive len).Picked (crit ++ N.livesInTurn alive) p ∧
      ∀ p', (N.actualRule hN alive len).Picked (crit ++ N.livesInTurn alive) p' →
        ∀ s, N.Moves s → p' s = p s := by
  have hall : ∀ c ∈ crit ++ N.livesInTurn alive, N.IsLevel c := fun c h =>
    (List.mem_append.1 h).elim (hc c) fun h => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 h
      exact lives_level hN alive g
  refine StepRule.picked_exactly_one (actualRule_ok hN hS hξ hη ha hl)
    (fun c h => (hall c h).now) (fun c h => (hall c h).cont) ?_
  intro p p' hp hp' s hs h h' a hm
  have hg : ∀ g, N.lives alive g p s = N.lives alive g p' s := fun g =>
    h' (fun p s => N.lives alive g p s) (List.mem_append.2 (Or.inr
      (List.mem_map.2 ⟨g, Finset.mem_toList.2 (Finset.mem_univ g), rfl⟩)))
  refine congrArg (fun x => Real.log 2 * (N.par.β * levelL N.par.η x)) ?_
  rw [actual_after hN alive len p s a (W := fun h => N.base.humans h * N.lives alive h p' s)
      fun g => congrArg _ (hg g).symm,
    actual_after hN alive len p' s a (W := fun h => N.base.humans h * N.lives alive h p' s)
      fun _ => rfl]
  exact after_later hN hs h (Finset.mem_toList.1 hm)

/-- **For example by long-term power**: among the behaviours that fit the actualist view exactly one
has in each situation the greatest long-term power in which everybody counts, with ties broken by
the chance that each person will live.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `[DecidableEq (Sit ι St)]`, `hN`, `hS`, `hξ`, `hη`, `alive`, `ha`, `len`,
  `hl`: as in `actual_picked`
* `[Nonempty H]`: finitely many players, at least one

The result is a behaviour that fits the actualist view and is picked, and that it is the only one.
-/
theorem actual_picked_power [Fintype H] [Nonempty H] [DecidableEq (Sit ι St)] (hN : N.Ok)
    (hS : N.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) {alive : H → Sit ι St → Bool}
    (ha : ∀ s, N.Moves s → ∃ g, alive g s = true) {len : Sit ι St → ℝ} (hl : ∀ u, 0 < len u) :
    ∃ p, N.FitsActual hN alive len p ∧
      (N.actualRule hN alive len).Picked (N.L :: N.livesInTurn alive) p ∧
      ∀ p', (N.actualRule hN alive len).Picked (N.L :: N.livesInTurn alive) p' →
        ∀ s, N.Moves s → p' s = p s := by
  obtain ⟨p, hp, h⟩ := actual_picked hN hS hξ hη ha hl (crit := [N.L]) fun c hc =>
    List.mem_singleton.1 hc ▸ isLevel_L hN hS
  exact ⟨p, (fitsActual_iff hN alive len p).2 hp.1, hp, h⟩

end OpenHier

end SafeAgents
