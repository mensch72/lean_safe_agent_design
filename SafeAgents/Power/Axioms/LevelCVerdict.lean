import SafeAgents.Power.Axioms.TickFirstGAC
import SafeAgents.Power.Axioms.LevelCRt

/-!
# Level C: the gadgets read for the verdicts of the selection of the level-C form

The parts of the verdicts of `Trial/Power/LevelCSelection.lean` that need only the library: in the
gadgets of `SafeAgents/Power/Axioms/SMGadgets.lean` and
`SafeAgents/Power/Axioms/TickFirstGACGadgets.lean`, every event ends at a start state, so the law
of the next start state is that at the end of the event; it is read at each state
(`SMGadget.levelCV_nextLaw_root`, `SMGadget.levelCV_nextLaw_mid`, `TickGadget.levelCV_nextLaw_root`,
`TickGadget.levelCV_nextLaw_node_zero`, `TickGadget.levelCV_nextLaw_node_succ`), and with it the
relation "the next start state is `x` for sure" of a sure wait (`TimedSit.levelCV_charges_eq`,
`TickSit.levelCV_charges_eq`).  The mean discount `E[e^(−ω τ)]` of the hitting time of the goal
`main` is read at the states of the gadgets (`SMGadget.levelCV_disc_mid`,
`SMGadget.levelCV_disc_root`, `SMGadget.levelCV_disc_goal`, `TickGadget.levelCV_disc_node`,
`TickGadget.levelCV_disc_root`, `TickGadget.levelCV_disc_goal`).  The names carry the prefix
`levelCV`.
-/

namespace SafeAgents

/-- The mean under a finite sum of measures is the sum of the means.

* `α`, `V`, `ι`: the points, the values and the indices (implicit)
* `[AddCommMonoid V]`, `[Module ℝ V]`: `V` is a real vector space
* `s`: the finite set of indices
* `μ`: the measures
* `f`: the integrand

The result is `Meas.expect (∑ j ∈ s, μ j) f = ∑ j ∈ s, Meas.expect (μ j) f`. -/
theorem levelCV_meas_expect_sum {α V ι : Type} [AddCommMonoid V] [Module ℝ V] (s : Finset ι)
    (μ : ι → Meas ℝ α) (f : α → V) :
    Meas.expect (∑ j ∈ s, μ j) f = ∑ j ∈ s, Meas.expect (μ j) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Meas.expect_add, ih]

namespace TimedSit

/-- **A next start state charged by a law with one point is that point**, in an admissible timed
situation over ℝ, for a goal of a counted human: the law of the next start state is a probability,
so its charged points are those of its denotation.

* `y`: an element of `σ.X`
* `σ`: the timed situation over ℝ (implicit)
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x₀`: the state whose next start state is read (implicit)
* `x`: the point (implicit)
* `c`: the weight at `x` (implicit)
* `hN`: the denotation of the law of the next start state from `x₀` is `c` at `x`

The result is that every state charged by that law is `x`. -/
theorem levelCV_charges_eq {σ : TimedSit ℝ} (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {x₀ x : σ.X} {c : ℝ}
    (hN : (σ.nextLaw h g x₀).toFinsupp = Finsupp.single x c) :
    ∀ y, (σ.nextLaw h g x₀).Charges y → y = x := by
  intro y hy
  have hσ := (SemiMarkovSit.levelCEnd_goal hA.1 hg x₀).2.2
  have hP := (σ.W.pathLaw_isProb hA.1.1.gameWF _ hσ (σ.W.rank x₀) x₀).map
    (fun hist => ((hist.find? fun m => σ.W.wp m.e m.y).map Move.dst).getD x₀)
  have hs : y ∈ (σ.nextLaw h g x₀).toFinsupp.support :=
    (FinDist.mem_support_toFinsupp_iff _ hP.1 y).2 hy
  rw [hN] at hs
  exact Finset.mem_singleton.1 (Finsupp.support_single_subset hs)

end TimedSit

namespace TickSit

/-- **A next start state charged by a law with one point is that point**, in an admissible
situation of the Tick domain over ℝ, for a goal of a counted human: as
`TimedSit.levelCV_charges_eq`.

* `y`: an element of `σ.X`
* `σ`: the situation of the Tick domain over ℝ (implicit)
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x₀`: the state whose next start state is read (implicit)
* `x`: the point (implicit)
* `c`: the weight at `x` (implicit)
* `hN`: the denotation of the law of the next start state from `x₀` is `c` at `x`

The result is that every state charged by that law is `x`. -/
theorem levelCV_charges_eq {σ : TickSit ℝ} (hA : σ.Adm) {h : σ.S.M} {g : σ.Γ}
    (hg : σ.IsGoal h g) {x₀ x : σ.X} {c : ℝ}
    (hN : (σ.nextLaw h g x₀).toFinsupp = Finsupp.single x c) :
    ∀ y, (σ.nextLaw h g x₀).Charges y → y = x := by
  intro y hy
  have hσ := (levelCEnd_goal hA hg x₀).2.2
  have hP := (σ.W.pathLaw_isProb hA.1.gameWF _ hσ (σ.W.rank x₀) x₀).map
    (fun hist => ((hist.find? fun m => σ.W.wp m.e m.y).map Move.dst).getD x₀)
  have hs : y ∈ (σ.nextLaw h g x₀).toFinsupp.support :=
    (FinDist.mem_support_toFinsupp_iff _ hP.1 y).2 hy
  rw [hN] at hs
  exact Finset.mem_singleton.1 (Finsupp.support_single_subset hs)

end TickSit

namespace SMGadget

open Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The law of the next start state at `root`** of a gadget: `mid j` with the probability
`s.p j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal

The result is `((sit s).nextLaw h g root).toFinsupp = ∑ j, δ_(mid j)` with the weights `s.p j`. -/
theorem levelCV_nextLaw_root (s : Spec ι) (h : Mv) (g : Gl) :
    ((sit s).nextLaw h g St.root).toFinsupp = ∑ j, Finsupp.single (St.mid j) (s.p j) := by
  rw [← TimedSit.nextLawEnd_toFinsupp _ h g _ (sit_eventsEndAtStart s h g St.root rfl),
    TimedSit.nextLawEnd, FinDist.toFinsupp, FinDist.expect_map, law_eq, expect_pathLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [EventGameForm.eventEnd, mRoot, mGoal, mDead, List.find?, sit, world]
  simp only [Option.map_some, Option.getD_some]
  rw [← add_smul, add_sub_cancel, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The law of the next start state at `mid j`** of a gadget: `goal j` with the probability
`s.q j`, `dead j` with the probability `1 − s.q j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal
* `j`: the branch

The result is `((sit s).nextLaw h g (mid j)).toFinsupp = s.q j δ_(goal j) +
(1 − s.q j) δ_(dead j)`. -/
theorem levelCV_nextLaw_mid (s : Spec ι) (h : Mv) (g : Gl) (j : ι) :
    ((sit s).nextLaw h g (St.mid j)).toFinsupp =
      Finsupp.single (St.goal j) (s.q j) + Finsupp.single (St.dead j) (1 - s.q j) := by
  rw [← TimedSit.nextLawEnd_toFinsupp _ h g _ (sit_eventsEndAtStart s h g (St.mid j) rfl),
    TimedSit.nextLawEnd, FinDist.toFinsupp, FinDist.expect_map, law_eq, expect_pathLaw_mid]
  simp [EventGameForm.eventEnd, mGoal, mDead, sit, world, Finsupp.smul_single]

/-- **The mean discount of the hitting time of `main` at `mid j`**: `s.q j e^(−ω s.d j)`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `ω`: the rate of discount
* `j`: the branch

The result is `E[e^(−ω τ)] = s.q j · expFactor ω (s.d j)` under the law of the hitting time of
`main` at `mid j`, no hit counting 0. -/
theorem levelCV_disc_mid (s : Spec ι) (ω : ℝ) (j : ι) :
    ((sit s).hitTimeLaw Mv.human Gl.main (St.mid j)).expect
      (fun o => (o.map (expFactor ω)).getD 0) = s.q j * expFactor ω (s.d j) := by
  rw [← FinDist.expect_toFinsupp, hitTimeLaw_mid, Meas.expect_add, levelCRt_meas_expect_single,
    levelCRt_meas_expect_single]
  simp

/-- **The mean discount of the hitting time of `main` at `root`**:
`∑ j, s.p j s.q j e^(−ω (s.d₀ + s.d j))`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `ω`: the rate of discount

The result is `E[e^(−ω τ)] = ∑ j, s.p j · s.q j · expFactor ω (s.d₀ + s.d j)` under the law of
the hitting time of `main` at `root`, no hit counting 0. -/
theorem levelCV_disc_root (s : Spec ι) (ω : ℝ) :
    ((sit s).hitTimeLaw Mv.human Gl.main St.root).expect
      (fun o => (o.map (expFactor ω)).getD 0) =
      ∑ j, s.p j * s.q j * expFactor ω (s.d₀ + s.d j) := by
  rw [← FinDist.expect_toFinsupp, hitTimeLaw_root, levelCV_meas_expect_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Meas.expect_add, levelCRt_meas_expect_single, levelCRt_meas_expect_single]
  simp

/-- **The mean discount of the hitting time of `main` at `goal j`** is 1.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `ω`: the rate of discount
* `j`: the branch

The result is `E[e^(−ω τ)] = 1` under the law of the hitting time of `main` at `goal j`. -/
theorem levelCV_disc_goal (s : Spec ι) (ω : ℝ) (j : ι) :
    ((sit s).hitTimeLaw Mv.human Gl.main (St.goal j)).expect
      (fun o => (o.map (expFactor ω)).getD 0) = 1 := by
  rw [hitTimeLaw_goal, FinDist.expect_pure]
  simp [expFactor]

end SMGadget

namespace TickGadget

open Finset SMGadget

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The law of the next start state at `root`** of a gadget with chains: `node j (s.k j)` with
the probability `s.p j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal

The result is `((sit s).nextLaw h g root).toFinsupp = ∑ j, δ_(node j (s.k j))` with the weights
`s.p j`. -/
theorem levelCV_nextLaw_root (s : Spec ι) (h : Mv) (g : Gl) :
    ((sit s).nextLaw h g St.root).toFinsupp =
      ∑ j, Finsupp.single (St.node j (s.k j)) (s.p j) := by
  rw [← TickSit.nextLawEnd_toFinsupp _ h g _ (sit_eventsEndAtStart s h g St.root rfl),
    TickSit.nextLawEnd, FinDist.toFinsupp, FinDist.expect_map, law_eq, expect_pathLaw_root]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [EventGameForm.eventEnd, mRoot, List.find?, sit, world]
  simp only [Option.map_some, Option.getD_some]
  rw [← add_smul, add_sub_cancel, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **The law of the next start state at `node j 0`** of a gadget with chains: `goal j` with the
probability `s.q j`, `dead j` with the probability `1 − s.q j`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal
* `j`: the branch

The result is `((sit s).nextLaw h g (node j 0)).toFinsupp = s.q j δ_(goal j) +
(1 − s.q j) δ_(dead j)`. -/
theorem levelCV_nextLaw_node_zero (s : Spec ι) (h : Mv) (g : Gl) (j : ι) :
    ((sit s).nextLaw h g (St.node j 0)).toFinsupp =
      Finsupp.single (St.goal j) (s.q j) + Finsupp.single (St.dead j) (1 - s.q j) := by
  rw [← TickSit.nextLawEnd_toFinsupp _ h g _ (sit_eventsEndAtStart s h g (St.node j 0) rfl),
    TickSit.nextLawEnd, FinDist.toFinsupp, FinDist.expect_map, law_eq, expect_pathLawFrom_node]
  simp [EventGameForm.eventEnd, chain, mGoal, mDead, sit, world, Finsupp.smul_single]

/-- **The law of the next start state at `node j (n + 1)`** of a gadget with chains: `node j n`,
surely.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `h`: the mover
* `g`: the goal
* `j`: the branch
* `n`: the index of the landing state

The result is `((sit s).nextLaw h g (node j (n + 1))).toFinsupp = δ_(node j n)`. -/
theorem levelCV_nextLaw_node_succ (s : Spec ι) (h : Mv) (g : Gl) (j : ι) (n : ℕ) :
    ((sit s).nextLaw h g (St.node j (n + 1))).toFinsupp = Finsupp.single (St.node j n) 1 := by
  rw [← TickSit.nextLawEnd_toFinsupp _ h g _
      (sit_eventsEndAtStart s h g (St.node j (n + 1)) rfl),
    TickSit.nextLawEnd, FinDist.toFinsupp, FinDist.expect_map, law_eq, expect_pathLawFrom_node]
  simp only [chain, List.cons_append, EventGameForm.eventEnd, mStep, List.find?, sit, world]
  simp only [Option.map_some, Option.getD_some]
  rw [← add_smul, add_sub_cancel, one_smul]

/-- **The mean discount of the hitting time of `main` at `node j n`**: `s.q j e^(−ω n)`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `ω`: the rate of discount
* `j`: the branch
* `n`: the index of the state

The result is `E[e^(−ω τ)] = s.q j · expFactor ω n` under the law of the hitting time of `main`
at `node j n`, no hit counting 0. -/
theorem levelCV_disc_node (s : Spec ι) (ω : ℝ) (j : ι) (n : ℕ) :
    ((sit s).hitTimeLaw Mv.human Gl.main (St.node j n)).expect
      (fun o => (o.map fun k : ℤ => expFactor ω k).getD 0) = s.q j * expFactor ω n := by
  rw [← FinDist.expect_toFinsupp, hitTimeLaw_node, Meas.expect_add, levelCRt_meas_expect_single,
    levelCRt_meas_expect_single]
  simp

/-- **The mean discount of the hitting time of `main` at `root`** of a gadget with chains:
`∑ j, s.p j s.q j e^(−ω s.k j)`.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `ω`: the rate of discount

The result is `E[e^(−ω τ)] = ∑ j, s.p j · s.q j · expFactor ω (s.k j)` under the law of the
hitting time of `main` at `root`, no hit counting 0. -/
theorem levelCV_disc_root (s : Spec ι) (ω : ℝ) :
    ((sit s).hitTimeLaw Mv.human Gl.main St.root).expect
      (fun o => (o.map fun k : ℤ => expFactor ω k).getD 0) =
      ∑ j, s.p j * s.q j * expFactor ω (s.k j) := by
  rw [← FinDist.expect_toFinsupp, hitTimeLaw_root, levelCV_meas_expect_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Meas.expect_add, levelCRt_meas_expect_single, levelCRt_meas_expect_single]
  simp

/-- **The mean discount of the hitting time of `main` at `goal j`** of a gadget with chains is 1.

* `ι`: the type of the branches (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: finitely many branches, with decidable equality
* `s`: the specification
* `ω`: the rate of discount
* `j`: the branch

The result is `E[e^(−ω τ)] = 1` under the law of the hitting time of `main` at `goal j`. -/
theorem levelCV_disc_goal (s : Spec ι) (ω : ℝ) (j : ι) :
    ((sit s).hitTimeLaw Mv.human Gl.main (St.goal j)).expect
      (fun o => (o.map fun k : ℤ => expFactor ω k).getD 0) = 1 := by
  rw [hitTimeLaw_goal, FinDist.expect_pure]
  simp [expFactor]

end TickGadget

end SafeAgents
