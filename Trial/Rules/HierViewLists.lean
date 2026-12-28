import Trial.Power.BirthsViewLists
import Trial.Rules.HierActual

/-!
# The lists for the necessitarian and the actualist view on a hierarchy

On a hierarchy of models a person need not live surely or surely not: there is a chance that they
will live at some time. `Trial/Rules/HierViews.lean` counts each person with the least chance over
all behaviours of the robot (the necessitarian view), and `Trial/Rules/HierActual.lean` with the
chance under the robot's own behaviour (the actualist view).

* **`chance_low`**: the list of axioms with weights (`ChanceAxioms`,
  `Trial/Power/BirthsViewLists.lean`) leaves exactly the metric in which every person counts with
  their chance, whatever these chances are.
* **`lives_unique`**, **`surelyLives_unique`**: which chances? Who lives counts fully. Everybody
  else counts with what comes next: with the mean over the robot's own choice, which leaves the
  chance under its behaviour, or with the least value over its actions, which leaves the least
  chance.
-/

namespace SafeAgents

open WholeAgg WholeLow Births Constrained Lives
open HierProposal (meanAct)
open Responsibility (lmin)

variable {H A Ar ι : Type} {St : ι → Type}

namespace OpenHier

variable {N : OpenHier H A Ar ι St}

/-- The weight of a player who carries a chance: this chance.

* `k`: whether the player lives now, whether they live there, and the chance

The result is a number. -/
def chanceWeight (k : SeenKind × NNReal) : ℝ := k.2

/-- **The players as they are seen from `s`, at `u`**: whether they live in `s` and in `u`, the
chance `W h s`, their weight in the metric, and their power in `u`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: there are finitely many players
* `N`: the data
* `alive`: who lives in which situation
* `W`: the chance with which each player counts, in each situation
* `p`: the robot's behaviour
* `s`, `u`: the situation from which one looks, and the one where the sum is taken

The result is a group of players of these kinds. -/
noncomputable def chanceGroup [Fintype H] (N : OpenHier H A Ar ι St)
    (alive : H → Sit ι St → Bool) (W : H → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ)
    (s u : Sit ι St) : Multiset ((SeenKind × NNReal) × ℝ × ℝ) :=
  Finset.univ.val.map fun h => (((alive h s, alive h u), (W h s).toNNReal), N.base.humans h,
    levelI N.par.ζ (N.V p h u))

/-- **The list with weights leaves, on a hierarchy, the metric in which every player counts with
their chance.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype H]`: there are finitely many players
* `hN`: the hierarchy is lawful
* `len`: the discounted time that is left at each end
* `hξ`: the exponent of the metric over persons
* `alive`: who lives in which situation (implicit)
* `W`: the chance with which each player counts, in each situation (implicit)
* `Φ`: the value of a group of players with chances (implicit)
* `hΦ`: the value meets the list with the chances as weights
* `p`: the robot's behaviour (implicit)
* `s`, `u`: the situation from which one looks, and the one where the sum is taken (implicit)
* `hW`: no chance is negative
* `hω`: every player has a positive weight in the metric
* `hI`: no power is negative
* `hg`: somebody lives in both situations and counts fully

The result is an equation. -/
theorem chance_low [Fintype H] (hN : N.Ok) (len : Sit ι St → ℝ) (hξ : 0 < N.par.ξ)
    {alive : H → Sit ι St → Bool} {W : H → Sit ι St → ℝ}
    {Φ : Multiset ((SeenKind × NNReal) × ℝ × ℝ) → ℝ}
    (hΦ : ChanceAxioms chanceWeight ((true, true), 1) N.par.ξ Φ) {p : Sit ι St → Ar → ℝ}
    {s u : Sit ι St} (hW : ∀ h, 0 ≤ W h s) (hω : ∀ h, 0 < N.base.humans h)
    (hI : ∀ h, 0 ≤ levelI N.par.ζ (N.V p h u))
    (hg : ∃ g, alive g s = true ∧ alive g u = true ∧ W g s = 1) :
    (N.byTerm hN (fun s h _ x => N.base.humans h * W h s * lowOf N.par.ξ x) len).low p s u =
      lowOf N.par.η (Φ (N.chanceGroup alive W p s u)) := by
  have hG : IsKindGroup ((true, true), 1) (N.chanceGroup alive W p s u) := by
    obtain ⟨g, h1, h2, h3⟩ := hg
    refine ⟨⟨_, Multiset.mem_map_of_mem _ (Finset.mem_univ g), ?_⟩, fun r hr => ?_,
      fun r hr => ?_⟩
    · simp only [h1, h2, h3, Real.toNNReal_one]
    · obtain ⟨h, -, rfl⟩ := Multiset.mem_map.1 hr
      exact hω h
    · obtain ⟨h, -, rfl⟩ := Multiset.mem_map.1 hr
      exact hI h
  have h1 := (chanceAxioms_iff hξ (fun k => k.2.coe_nonneg)
    (show chanceWeight ((true, true), 1) = 1 from NNReal.coe_one)).1 hΦ
  have e : kindSum (chanceTerm N.par.ξ chanceWeight) (N.chanceGroup alive W p s u) =
      ∑ h, N.base.humans h * W h s * lowOf N.par.ξ (levelI N.par.ζ (N.V p h u)) := by
    rw [kindSum, chanceGroup, Multiset.map_map]
    refine Finset.sum_congr rfl fun h _ => ?_
    show ((W h s).toNNReal : ℝ) * N.base.humans h * _ = _
    rw [Real.coe_toNNReal _ (hW h), mul_comm (W h s)]
  rw [h1.form _ hG, lowOf_levelL_rpow _ _ (h1.sum_pos hG), e]
  rfl

/-- **The chance to live, step by step**: who lives counts fully, and everybody else with the mean
of what comes next. Only the chance to live at some time under the robot's behaviour has this
property.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the hierarchy is lawful
* `alive`: who lives in which situation
* `h`: the player
* `p`: the robot's behaviour (implicit)
* `W`: a number for each situation (implicit)
* `h1`: where a hand-over is under way it is the mean over what follows
* `h2`: at the end it is 1 or 0, as the player lives or not
* `h3`: where the robot chooses it is 1 if the player lives, and else the mean of what comes next
* `s`: the situation

The result is an equation. -/
theorem lives_unique (hN : N.Ok) (alive : H → Sit ι St → Bool) (h : H) {p : Sit ι St → Ar → ℝ}
    {W : Sit ι St → ℝ}
    (h1 : ∀ s μ, N.base.hand s = some μ → W s = Meas.expect μ W)
    (h2 : ∀ s, N.base.hand s = none → N.base.atEdge s = true →
      W s = if alive h s = true then 1 else 0)
    (h3 : ∀ s, N.Moves s →
      W s = if alive h s = true then 1 else meanAct (N.base.menuAt s) (p s) (N.after W s))
    (s : Sit ι St) : W s = N.lives alive h p s := by
  refine hier_induction hN (T := fun s => W s = N.lives alive h p s) (fun s μ hμ ih => ?_)
    (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [h1 s μ hμ]
    unfold lives
    rw [back_hand hN _ _ _ hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs'
  · rw [h2 s hs he]
    have := back_edge (N := N) (fun s => if alive h s = true then (1 : ℝ) else 0)
      (fun q s v => if alive h s = true then 1 else meanAct (N.base.menuAt s) q (N.after v s)) p
      hs he
    exact this.symm
  · rw [h3 s hs, lives_move hN alive h p hs]
    split_ifs
    · rfl
    · refine Finset.sum_congr rfl fun a ha => congrArg _ ?_
      exact mean_congr (leads_move hN hs ha) fun _ s' h => ih s' h

/-- **The least chance to live, step by step**: who lives counts fully, and everybody else with the
least value over the robot's actions of what comes next. Only the least chance over all behaviours
has this property.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the hierarchy is lawful
* `alive`: who lives in which situation
* `h`: the player
* `W`: a number for each situation (implicit)
* `h1`: where a hand-over is under way it is the mean over what follows
* `h2`: at the end it is 1 or 0, as the player lives or not
* `h3`: where the robot chooses it is 1 if the player lives, and else the least value over the
  actions of what comes next
* `s`: the situation

The result is an equation. -/
theorem surelyLives_unique (hN : N.Ok) (alive : H → Sit ι St → Bool) (h : H)
    {W : Sit ι St → ℝ}
    (h1 : ∀ s μ, N.base.hand s = some μ → W s = Meas.expect μ W)
    (h2 : ∀ s, N.base.hand s = none → N.base.atEdge s = true →
      W s = if alive h s = true then 1 else 0)
    (h3 : ∀ s, N.Moves s →
      W s = if alive h s = true then 1 else lmin (N.after W s) (N.base.menuAt s).toList)
    (s : Sit ι St) : W s = N.surelyLives alive h s := by
  refine hier_induction hN (T := fun s => W s = N.surelyLives alive h s) (fun s μ hμ ih => ?_)
    (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [h1 s μ hμ]
    unfold surelyLives
    rw [back_hand hN _ _ _ hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs'
  · rw [h2 s hs he]
    have := back_edge (N := N) (Ar := Ar) (fun s => if alive h s = true then (1 : ℝ) else 0)
      (fun _ s v => if alive h s = true then 1 else
        lmin (N.after v s) (N.base.menuAt s).toList) (fun _ _ => 0) hs he
    exact this.symm
  · rw [h3 s hs, surelyLives_move hN alive h hs]
    split_ifs
    · rfl
    · refine Responsibility.lmin_congr _ fun a ha => ?_
      exact mean_congr (leads_move hN hs (Finset.mem_toList.1 ha)) fun _ s' h => ih s' h

end OpenHier

end SafeAgents
