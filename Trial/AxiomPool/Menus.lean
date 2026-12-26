import Trial.AxiomPool.Orders

/-!
# The pool of axioms: what one person can bring about (trial, for review)

The common setting of the axioms of the pool on **freedom of choice** and of those that **name no
goals**. It has one decision of one person; `Trial/AxiomPool/Trees.lean` has several in a row.

**The data.** A person has finitely many options. The outcome of an option is random: the behaviour
of the others, as it is believed, and chance are folded into its law. So a **menu** (`Menu Ω`) is a
non-empty finite family of probability laws on the outcomes `Ω`. An outcome is everything that a
goal of the person can read. It may contain the person's own act; then no two options have the same
law. Two options may have the same law, so that "a second copy of an option adds nothing" is a
statement about metrics and not true by the definition.

**The person aims well**: for each goal it takes the option that serves this goal best. The
capability for a goal `u : Ω → ℝ` (how far the outcome attains it) is `Menu.best M u`, the greatest
mean of `u` over the options. Behaviour that aims less well is no property of a menu; the axioms
about it say so.

**The metrics.** For a finite family of goals with volumes `μ_g` (`Goals Ω`) the count is
`∑_g μ_g^(1−ζ) C_g^ζ` (`goalCount`), and power is `(1/ζ) log₂` of it (`goalPower`). **The metric of
the published note** is the case in which the goals are to stay and to reach one of the waypoints
(`stepGoals w t`; `w y` is the volume of the waypoint `y`, that is its weight over the yardstick
`p₀`, and `t y ∈ (0, 1]` the discount factor of the time until then): `noteMenu`. By
`goalCount_step` its count is

`V = 1 + ∑_y w_y^(1−ζ) (t_y max_a P(y | a))^ζ`,

the formula of the note for one round after which nothing comes. A theorem about `goalPower` for all
goals therefore holds for the note's metric, and for several rounds as well (`Trees.lean`).

**Several humans**: a player stands for a number of humans; `groupPower ξ X m`
(`Trial/Power/WholeAggRule.lean`) is the power of all humans, `−(1/ξ) log₂ ∑ ω_h 2^(−ξ X(M_h))`, for
a population `m` of menus.

**Operations**: `single`, `add` (one more option), `or` (the options of both menus), `mix` (chance
decides which menu comes, and the person sees it), `prod` (two menus at once), `garble` (the outcome
passes through a noisy channel that nobody steers), and the two orders `Sub` (every option of the
first is one of the second) and `Within` (every option of the first is a mixture of options of the
second). For each there is the formula of the capability.

**Two variants of the reading.** `Menu.recorded` makes the own act a part of the outcome, as the
waypoints of the note do. `aimedCount` is the count for a person whose behaviour for each goal is
given and need not be the best (`aimedCount_le`: it is never more).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Menu`, `Menu.best`, `Menu.reach`, the operations, `Menu.recorded`, `Goals` with
`Goals.HasSure`, `Goals.prod` and `staying`, `goalCount`, `goalPower`, `aimedCount`, `stepGoals`,
`noteMenu`, `MenuMetric`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

/-! ### Menus -/

/-- **A menu**: what one person can bring about by one decision.

* `Ω`: the outcomes: everything that a goal of the person can read, the own act included if goals
  read it -/
structure Menu (Ω : Type) where
  /-- the options -/
  Opt : Type
  /-- there are finitely many options -/
  [fin : Fintype Opt]
  /-- there is at least one: to do nothing is an option too -/
  [ne : Nonempty Opt]
  /-- the probability of each outcome under each option -/
  law : Opt → Ω → ℝ

attribute [instance] Menu.fin Menu.ne

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

namespace Menu

/-- every option is a probability law.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu

The result is a proposition. -/
def Ok (M : Menu Ω) : Prop := ∀ i, (∀ ω, 0 ≤ M.law i ω) ∧ ∑ ω, M.law i ω = 1

/-- **the capability for a goal**: the greatest mean of the goal over the options.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu
* `u`: the goal: how far each outcome attains it

The result is a real number. -/
noncomputable def best (M : Menu Ω) (u : Ω → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => ∑ ω, M.law i ω * u ω

omit [Fintype Ω] in
/-- **the greatest probability of one outcome** over the options.

* `Ω`: the outcomes
* `M`: the menu
* `ω`: the outcome

The result is a real number. -/
noncomputable def reach (M : Menu Ω) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => M.law i ω

/-- the mean of a goal under one option is at most the capability.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu
* `u`: the goal
* `i`: the option

The result is the inequality. -/
theorem le_best (M : Menu Ω) (u : Ω → ℝ) (i : M.Opt) : ∑ ω, M.law i ω * u ω ≤ M.best u :=
  Finset.le_sup' (fun i => ∑ ω, M.law i ω * u ω) (Finset.mem_univ i)

/-- a bound of the mean of a goal under every option bounds the capability.

* `[Fintype Ω]`: `Ω` is finite
* `h`: `∀ (i : M.Opt), ∑ ω, M.law i ω * u ω ≤ c`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu
* `u`: the goal
* `c`: the bound, with `h`: it holds for every option

The result is the inequality. -/
theorem best_le {M : Menu Ω} {u : Ω → ℝ} {c : ℝ} (h : ∀ i, ∑ ω, M.law i ω * u ω ≤ c) :
    M.best u ≤ c := Finset.sup'_le _ _ fun i _ => h i

/-- some option attains the capability.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu
* `u`: the goal

The result is such an option with the equation. -/
theorem exists_best (M : Menu Ω) (u : Ω → ℝ) : ∃ i, M.best u = ∑ ω, M.law i ω * u ω := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := M.Opt))
    fun i => ∑ ω, M.law i ω * u ω
  exact ⟨i, h⟩

omit [Fintype Ω] in
/-- the probability of an outcome under one option is at most its greatest probability.

* `Ω`: the outcomes
* `M`: the menu
* `ω`: the outcome
* `i`: the option

The result is the inequality. -/
theorem le_reach (M : Menu Ω) (ω : Ω) (i : M.Opt) : M.law i ω ≤ M.reach ω :=
  Finset.le_sup' (fun i => M.law i ω) (Finset.mem_univ i)

omit [Fintype Ω] in
/-- some option attains the greatest probability of an outcome.

* `Ω`: the outcomes
* `M`: the menu
* `ω`: the outcome

The result is such an option with the equation. -/
theorem exists_reach (M : Menu Ω) (ω : Ω) : ∃ i, M.reach ω = M.law i ω := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := M.Opt))
    fun i => M.law i ω
  exact ⟨i, h⟩

omit [Fintype Ω] in
/-- a bound of the probability of an outcome under every option bounds its greatest probability.

* `h`: `∀ (i : M.Opt), M.law i ω ≤ c`
* `Ω`: the outcomes
* `M`: the menu
* `ω`: the outcome
* `c`: the bound, with `h`: it holds for every option

The result is the inequality. -/
theorem reach_le {M : Menu Ω} {ω : Ω} {c : ℝ} (h : ∀ i, M.law i ω ≤ c) : M.reach ω ≤ c :=
  Finset.sup'_le _ _ fun i _ => h i

/-- a goal that is attained to a degree of at least 0 has a capability of at least 0.

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hu`: `M.Ok`; `∀ (ω : Ω), 0 ≤ u ω`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu, with `hM`: its options are probability laws
* `u`: the goal, with `hu`: it is nowhere negative

The result is the inequality. -/
theorem best_nonneg {M : Menu Ω} (hM : M.Ok) {u : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω) : 0 ≤ M.best u :=
  let i : M.Opt := Classical.arbitrary _
  (Finset.sum_nonneg fun ω _ => mul_nonneg ((hM i).1 ω) (hu ω)).trans (M.le_best u i)

/-- a constant goal has this constant as its capability.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu, with `hM`: its options are probability laws
* `c`: the constant

The result is the equation. -/
theorem best_const {M : Menu Ω} (hM : M.Ok) (c : ℝ) : M.best (fun _ => c) = c := by
  obtain ⟨i, hi⟩ := M.exists_best fun _ => c
  rw [hi, ← Finset.sum_mul, (hM i).2, one_mul]

/-- **a less demanding goal has at least the capability** of a more demanding one.

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h`: `M.Ok`; `∀ (ω : Ω), u ω ≤ v ω`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu, with `hM`: its options are probability laws
* `u`, `v`: the goals, with `h`: every outcome attains `v` at least as far as `u`

The result is the inequality. -/
theorem best_mono {M : Menu Ω} (hM : M.Ok) {u v : Ω → ℝ} (h : ∀ ω, u ω ≤ v ω) :
    M.best u ≤ M.best v :=
  best_le fun i => (Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω)
    ((hM i).1 ω)).trans (M.le_best v i)

/-- a goal that is attained to a degree of at most 1 has a capability of at most 1.

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hu`: `M.Ok`; `∀ (ω : Ω), u ω ≤ 1`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu, with `hM`: its options are probability laws
* `u`: the goal, with `hu`: it is at most 1

The result is the inequality. -/
theorem best_le_one {M : Menu Ω} (hM : M.Ok) {u : Ω → ℝ} (hu : ∀ ω, u ω ≤ 1) : M.best u ≤ 1 :=
  (best_mono hM hu).trans (best_const hM 1).le

/-- a factor of the goal is a factor of the capability.

* `[Fintype Ω]`: `Ω` is finite
* `hc`: `0 ≤ c`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu
* `c`: the factor, with `hc`: it is not negative
* `u`: the goal

The result is the equation. -/
theorem best_smul (M : Menu Ω) {c : ℝ} (hc : 0 ≤ c) (u : Ω → ℝ) :
    M.best (fun ω => c * u ω) = c * M.best u := by
  have hs : ∀ i, ∑ ω, M.law i ω * (c * u ω) = c * ∑ ω, M.law i ω * u ω := fun i => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω _ => by ring
  refine le_antisymm (best_le fun i => ?_) ?_
  · rw [hs]; exact mul_le_mul_of_nonneg_left (M.le_best u i) hc
  · obtain ⟨i, hi⟩ := M.exists_best u
    rw [hi, ← hs]; exact M.le_best _ i

/-- the capability for reaching one outcome, which counts `t`, is `t` times its greatest
probability.

* `[Fintype Ω]`, `[DecidableEq Ω]`: `Ω` is finite; equality in `Ω` can be decided
* `ht`: `0 ≤ t`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many, and `[DecidableEq Ω]`
* `M`: the menu
* `t`: what the outcome counts, with `ht`: not negative
* `y`: the outcome

The result is the equation. -/
theorem best_point [DecidableEq Ω] (M : Menu Ω) {t : ℝ} (ht : 0 ≤ t) (y : Ω) :
    M.best (fun ω => if ω = y then t else 0) = t * M.reach y := by
  have hs : ∀ i, ∑ ω, M.law i ω * (if ω = y then t else 0) = t * M.law i y := fun i => by
    rw [Finset.sum_eq_single y (fun ω _ h => by rw [ite_eq_right h, mul_zero])
      (fun h => absurd (Finset.mem_univ y) h), ite_eq_left rfl, mul_comm]
  refine le_antisymm (best_le fun i => ?_) ?_
  · rw [hs]; exact mul_le_mul_of_nonneg_left (M.le_reach y i) ht
  · obtain ⟨i, hi⟩ := M.exists_reach y
    rw [hi, ← hs]; exact M.le_best _ i

omit [Fintype Ω] in
/-- a greatest probability is at least 0.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu, with `hM`: its options are probability laws
* `ω`: the outcome

The result is the inequality. -/
theorem reach_nonneg [Fintype Ω] {M : Menu Ω} (hM : M.Ok) (ω : Ω) : 0 ≤ M.reach ω :=
  let i : M.Opt := Classical.arbitrary _
  ((hM i).1 ω).trans (M.le_reach ω i)

/-- a greatest probability is at most 1.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu, with `hM`: its options are probability laws
* `ω`: the outcome

The result is the inequality. -/
theorem reach_le_one {M : Menu Ω} (hM : M.Ok) (ω : Ω) : M.reach ω ≤ 1 :=
  reach_le fun i => (hM i).2 ▸ Finset.single_le_sum (fun ω _ => (hM i).1 ω) (Finset.mem_univ ω)

/-! ### The two orders of menus -/

omit [Fintype Ω] in
/-- **every option of the first menu is one of the second**, up to its name: the options have the
same laws.

* `Ω`: the outcomes
* `M`, `L`: the menus

The result is a proposition. -/
def Sub (M L : Menu Ω) : Prop := ∀ i, ∃ j, L.law j = M.law i

omit [Fintype Ω] in
/-- **every option of the first menu is a mixture of options of the second**: the person could
have it by tossing a coin between options of the second.

* `Ω`: the outcomes
* `M`, `L`: the menus

The result is a proposition. -/
def Within (M L : Menu Ω) : Prop :=
  ∀ i, ∃ r : L.Opt → ℝ, (∀ j, 0 ≤ r j) ∧ ∑ j, r j = 1 ∧ ∀ ω, M.law i ω = ∑ j, r j * L.law j ω

omit [Fintype Ω] in
/-- an option of the second menu is a mixture of its options.

* `h`: `M.Sub L`
* `Ω`: the outcomes
* `M`, `L`: the menus, with `h`: every option of `M` is one of `L`

The result is the weaker relation. -/
theorem Sub.within {M L : Menu Ω} (h : M.Sub L) : M.Within L := fun i => by
  classical
  obtain ⟨j, hj⟩ := h i
  refine ⟨fun k => if k = j then 1 else 0, fun k => ?_, by simp, fun ω => ?_⟩
  · beta_reduce
    split_ifs <;> norm_num
  · simp [← hj]

/-- **a menu within another has no greater capability for any goal.**

* `[Fintype Ω]`: `Ω` is finite
* `h`: `M.Within L`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`, `L`: the menus, with `h`: every option of `M` is a mixture of options of `L`
* `u`: the goal

The result is the inequality. -/
theorem Within.best_le {M L : Menu Ω} (h : M.Within L) (u : Ω → ℝ) : M.best u ≤ L.best u :=
  Menu.best_le fun i => by
    obtain ⟨r, hr, hr1, hl⟩ := h i
    have hs : ∑ ω, M.law i ω * u ω = ∑ j, r j * ∑ ω, L.law j ω * u ω := by
      simp only [hl, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ => by ring
    rw [hs]
    calc ∑ j, r j * ∑ ω, L.law j ω * u ω ≤ ∑ j, r j * L.best u :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (L.le_best u j) (hr j)
      _ = L.best u := by rw [← Finset.sum_mul, hr1, one_mul]

/-! ### Operations -/

omit [Fintype Ω] in
/-- **no choice**: the menu with one option.

* `Ω`: the outcomes
* `p`: the law of the outcome

The result is a menu. -/
def single (p : Ω → ℝ) : Menu Ω where
  Opt := Unit
  law := fun _ => p

omit [Fintype Ω] in
/-- **one more option.**

* `Ω`: the outcomes
* `M`: the menu
* `p`: the law of the outcome under the new option

The result is a menu. -/
def add (M : Menu Ω) (p : Ω → ℝ) : Menu Ω where
  Opt := Option M.Opt
  law := fun i => i.elim p M.law

omit [Fintype Ω] in
/-- **the options of both menus**: the person chooses, in the same move, from either.

* `Ω`: the outcomes
* `M`, `L`: the menus

The result is a menu. -/
def or (M L : Menu Ω) : Menu Ω where
  Opt := M.Opt ⊕ L.Opt
  law := Sum.elim M.law L.law

omit [Fintype Ω] in
/-- **chance decides which of two menus comes, and the person sees it**: an option of the whole is
a plan with one option for each case.

* `Ω`: the outcomes
* `c`: the probability of the first menu
* `M`, `L`: the menus

The result is a menu. -/
def mix (c : ℝ) (M L : Menu Ω) : Menu Ω where
  Opt := M.Opt × L.Opt
  law := fun i ω => c * M.law i.1 ω + (1 - c) * L.law i.2 ω

omit [Fintype Ω] [Fintype Ω'] in
/-- **two menus at once**, whose outcomes are independent of each other.

* `Ω`, `Ω'`: the outcomes of the two
* `M`, `L`: the menus

The result is a menu on the pairs of outcomes. -/
def prod (M : Menu Ω) (L : Menu Ω') : Menu (Ω × Ω') where
  Opt := M.Opt × L.Opt
  law := fun i ω => M.law i.1 ω.1 * L.law i.2 ω.2

omit [Fintype Ω'] in
/-- **the outcome passes through a noisy channel** that nobody steers and nobody sees before the
end. To identify outcomes, to split one by an independent coin and to lose one with some probability
are special cases.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `Ω`, with `[Fintype Ω]`: the outcomes, finitely many
* `Ω'`: the new outcomes
* `κ`: the channel: the probability of each new outcome given the old one
* `M`: the menu

The result is a menu on the new outcomes. -/
def garble (κ : Ω → Ω' → ℝ) (M : Menu Ω) : Menu Ω' where
  Opt := M.Opt
  law := fun i y => ∑ ω, M.law i ω * κ ω y

/-- without a choice the capability for a goal is its mean.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `p`: the law of the outcome
* `u`: the goal

The result is the equation. -/
theorem best_single (p u : Ω → ℝ) : (single p).best u = ∑ ω, p ω * u ω := by
  obtain ⟨_, hi⟩ := (single p).exists_best u
  exact hi

/-- the capability with one more option is the greater of the old one and the mean under the new
option.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu
* `p`: the law of the outcome under the new option
* `u`: the goal

The result is the equation. -/
theorem best_add (M : Menu Ω) (p u : Ω → ℝ) :
    (M.add p).best u = max (M.best u) (∑ ω, p ω * u ω) := by
  refine le_antisymm (best_le fun i => ?_) (max_le (best_le fun i => ?_) ?_)
  · cases i with
    | none => exact le_max_right _ _
    | some i => exact (M.le_best u i).trans (le_max_left _ _)
  · exact (M.add p).le_best u (some i)
  · exact (M.add p).le_best u none

/-- the capability with the options of both menus is the greater of the two.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`, `L`: the menus
* `u`: the goal

The result is the equation. -/
theorem best_or (M L : Menu Ω) (u : Ω → ℝ) : (M.or L).best u = max (M.best u) (L.best u) := by
  refine le_antisymm (best_le fun i => ?_) (max_le (best_le fun i => ?_) (best_le fun i => ?_))
  · cases i with
    | inl i => exact (M.le_best u i).trans (le_max_left _ _)
    | inr i => exact (L.le_best u i).trans (le_max_right _ _)
  · exact (M.or L).le_best u (Sum.inl i)
  · exact (M.or L).le_best u (Sum.inr i)

/-- **before chance decides which menu comes, the capability is the mean of the two.**

* `[Fintype Ω]`: `Ω` is finite
* `h0`, `h1`: `0 ≤ c`; `c ≤ 1`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `c`: the probability of the first menu, with `h0`, `h1`: it lies in [0, 1]
* `M`, `L`: the menus
* `u`: the goal

The result is the equation. -/
theorem best_mix {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (M L : Menu Ω) (u : Ω → ℝ) :
    (mix c M L).best u = c * M.best u + (1 - c) * L.best u := by
  have hs : ∀ i j, ∑ ω, (c * M.law i ω + (1 - c) * L.law j ω) * u ω
      = c * (∑ ω, M.law i ω * u ω) + (1 - c) * ∑ ω, L.law j ω * u ω := fun i j => by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  have h2 : 0 ≤ 1 - c := by linarith
  refine le_antisymm (best_le fun i => ?_) ?_
  · exact (hs i.1 i.2).le.trans (add_le_add (mul_le_mul_of_nonneg_left (M.le_best u i.1) h0)
      (mul_le_mul_of_nonneg_left (L.le_best u i.2) h2))
  · obtain ⟨i, hi⟩ := M.exists_best u
    obtain ⟨j, hj⟩ := L.exists_best u
    rw [hi, hj, ← hs i j]
    exact (mix c M L).le_best u (i, j)

/-- **the capability for attaining both of two independent goals is the product.**

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hM`, `hL`, `hu`, `hv`: `M.Ok`; `L.Ok`; `∀ (ω : Ω), 0 ≤ u ω`; `∀ (ω : Ω'), 0 ≤ v ω`
* `Ω`, `Ω'`: the outcomes of the two menus, finitely many
* `M`, `L`: the menus, with `hM`, `hL`: their options are probability laws
* `u`, `v`: the goals, with `hu`, `hv`: nowhere negative

The result is the equation. -/
theorem best_prod {M : Menu Ω} {L : Menu Ω'} (hM : M.Ok) (hL : L.Ok) {u : Ω → ℝ} {v : Ω' → ℝ}
    (hu : ∀ ω, 0 ≤ u ω) (hv : ∀ ω, 0 ≤ v ω) :
    (M.prod L).best (fun ω => u ω.1 * v ω.2) = M.best u * L.best v := by
  have hs : ∀ i j, ∑ ω : Ω × Ω', M.law i ω.1 * L.law j ω.2 * (u ω.1 * v ω.2)
      = (∑ ω, M.law i ω * u ω) * ∑ ω, L.law j ω * v ω := fun i j => by
    rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun ω' _ => by ring
  refine le_antisymm (best_le fun i => ?_) ?_
  · exact (hs i.1 i.2).le.trans (mul_le_mul (M.le_best u i.1) (L.le_best v i.2)
      (Finset.sum_nonneg fun ω _ => mul_nonneg ((hL i.2).1 ω) (hv ω)) (best_nonneg hM hu))
  · obtain ⟨i, hi⟩ := M.exists_best u
    obtain ⟨j, hj⟩ := L.exists_best v
    rw [hi, hj, ← hs i j]
    exact (M.prod L).le_best (fun ω => u ω.1 * v ω.2) (i, j)

/-- **behind a noisy channel the capability is that for the mean of the goal over the noise.**

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `Ω`, `Ω'`: the old and the new outcomes, finitely many
* `κ`: the channel
* `M`: the menu
* `v`: the goal on the new outcomes

The result is the equation. -/
theorem best_garble (κ : Ω → Ω' → ℝ) (M : Menu Ω) (v : Ω' → ℝ) :
    (M.garble κ).best v = M.best fun ω => ∑ y, κ ω y * v y := by
  have hs : ∀ i, ∑ y, (∑ ω, M.law i ω * κ ω y) * v y = ∑ ω, M.law i ω * ∑ y, κ ω y * v y :=
    fun i => by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun y _ => by ring
  refine le_antisymm (best_le fun i => ?_) (best_le fun i => ?_)
  · exact (hs i).le.trans (M.le_best (fun ω => ∑ y, κ ω y * v y) i)
  · rw [← hs i]; exact (M.garble κ).le_best v i

/-- one option that is a probability law is a menu of probability laws.

* `[Fintype Ω]`: `Ω` is finite
* `h0`, `h1`: `∀ (ω : Ω), 0 ≤ p ω`; `∑ ω, p ω = 1`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `p`: the law, with `h0`, `h1`: not negative, with sum 1

The result is the property. -/
theorem ok_single {p : Ω → ℝ} (h0 : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) : (single p).Ok :=
  fun _ => ⟨h0, h1⟩

/-- a menu stays one of probability laws if a probability law is added.

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h0`, `h1`: `M.Ok`; `∀ (ω : Ω), 0 ≤ p ω`; `∑ ω, p ω = 1`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu, with `hM`: its options are probability laws
* `p`: the law, with `h0`, `h1`: not negative, with sum 1

The result is the property. -/
theorem Ok.add {M : Menu Ω} (hM : M.Ok) {p : Ω → ℝ} (h0 : ∀ ω, 0 ≤ p ω) (h1 : ∑ ω, p ω = 1) :
    (M.add p).Ok := fun i => by
  cases i with
  | none => exact ⟨h0, h1⟩
  | some i => exact hM i

/-- the options of both menus are probability laws.

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hL`: `M.Ok`; `L.Ok`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`, `L`: the menus, with `hM`, `hL`: their options are probability laws

The result is the property. -/
theorem Ok.or {M L : Menu Ω} (hM : M.Ok) (hL : L.Ok) : (M.or L).Ok := fun i => by
  cases i with
  | inl i => exact hM i
  | inr i => exact hL i

/-- plans for a chance move before two menus are probability laws.

* `[Fintype Ω]`: `Ω` is finite
* `h0`, `h1`, `hM`, `hL`: `0 ≤ c`; `c ≤ 1`; `M.Ok`; `L.Ok`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `c`: the probability of the first menu, with `h0`, `h1`: it lies in [0, 1]
* `M`, `L`: the menus, with `hM`, `hL`: their options are probability laws

The result is the property. -/
theorem Ok.mix {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) {M L : Menu Ω} (hM : M.Ok) (hL : L.Ok) :
    (mix c M L).Ok := fun i =>
  ⟨fun ω => add_nonneg (mul_nonneg h0 ((hM i.1).1 ω)) (mul_nonneg (by linarith) ((hL i.2).1 ω)), by
    simp only [Menu.mix]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (hM i.1).2, (hL i.2).2]; ring⟩

/-- pairs of options are probability laws on the pairs of outcomes.

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hM`, `hL`: `M.Ok`; `L.Ok`
* `Ω`, `Ω'`: the outcomes of the two menus, finitely many
* `M`, `L`: the menus, with `hM`, `hL`: their options are probability laws

The result is the property. -/
theorem Ok.prod {M : Menu Ω} {L : Menu Ω'} (hM : M.Ok) (hL : L.Ok) : (M.prod L).Ok := fun i =>
  ⟨fun ω => mul_nonneg ((hM i.1).1 ω.1) ((hL i.2).1 ω.2), by
    simp only [Menu.prod]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, (hL i.2).2, mul_one, (hM i.1).2]⟩

/-- behind a noisy channel the options are probability laws.

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `h0`, `h1`, `hM`: `∀ (ω : Ω) (y : Ω'), 0 ≤ κ ω y`; `∀ (ω : Ω), ∑ y, κ ω y = 1`; `M.Ok`
* `Ω`, `Ω'`: the old and the new outcomes, finitely many
* `κ`: the channel, with `h0`, `h1`: a probability law for every old outcome
* `M`: the menu, with `hM`: its options are probability laws

The result is the property. -/
theorem Ok.garble {κ : Ω → Ω' → ℝ} (h0 : ∀ ω y, 0 ≤ κ ω y) (h1 : ∀ ω, ∑ y, κ ω y = 1)
    {M : Menu Ω} (hM : M.Ok) : (M.garble κ).Ok := fun i =>
  ⟨fun y => Finset.sum_nonneg fun ω _ => mul_nonneg ((hM i).1 ω) (h0 ω y), by
    simp only [Menu.garble]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, h1, mul_one, (hM i).2]⟩

/-! ### The own act as a part of the outcome -/

omit [Fintype Ω] in
open Classical in
/-- **the own act is a part of the outcome**, so that goals can read it. In the published note a
waypoint is such a pair of the own act and the landing.

* `Ω`: the outcomes without the act
* `M`: the menu

The result is a menu on the pairs of an option and an outcome. -/
noncomputable def recorded (M : Menu Ω) : Menu (M.Opt × Ω) where
  Opt := M.Opt
  law := fun i ω => if ω.1 = i then M.law i ω.2 else 0

/-- **each act with its landing has its own probability as the greatest one**: nobody can reach the
pair but by this act.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu, with `hM`: its options are probability laws
* `i`: the option
* `ω`: the outcome

The result is the equation. -/
theorem reach_recorded {M : Menu Ω} (hM : M.Ok) (i : M.Opt) (ω : Ω) :
    M.recorded.reach (i, ω) = M.law i ω := by
  classical
  refine le_antisymm (reach_le fun j => ?_) ?_
  · by_cases h : i = j
    · subst h
      exact (ite_eq_left rfl).le
    · exact (ite_eq_right h).le.trans ((hM i).1 ω)
  · exact (ite_eq_left (α := ℝ) (c := i = i) rfl).ge.trans (M.recorded.le_reach (i, ω) i)

/-- with the own act recorded the options are probability laws.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `M`: the menu, with `hM`: its options are probability laws

The result is the property. -/
theorem Ok.recorded {M : Menu Ω} (hM : M.Ok) : M.recorded.Ok := by
  classical
  intro (i : M.Opt)
  refine ⟨fun ω => ?_, ?_⟩
  · simp only [Menu.recorded]
    split_ifs
    · exact (hM i).1 ω.2
    · exact le_rfl
  · have h : ∑ ω : M.Opt × Ω, (if ω.1 = i then M.law i ω.2 else 0) = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simpa using (hM i).2
      · intro j _ h
        simp [h]
      · exact fun h => absurd (Finset.mem_univ i) h
    exact h

end Menu

/-! ### Goals, and power as a count of goals -/

/-- **a finite family of goals with volumes.**

* `Ω`: the outcomes -/
structure Goals (Ω : Type) where
  /-- the names of the goals -/
  Goal : Type
  /-- there are finitely many goals -/
  [fin : Fintype Goal]
  /-- the volume of each goal: how many goals of volume 1 it counts for -/
  vol : Goal → ℝ
  /-- how far each outcome attains each goal, with the discount for time -/
  util : Goal → Ω → ℝ

attribute [instance] Goals.fin

/-- **some goal is attained in any case**, as to stay where one is. In the published note this is
the empty itinerary; it keeps the count positive.

* `Ω`: the outcomes (implicit)
* `G`: the goals

The result is a proposition. -/
def Goals.HasSure {Ω : Type} (G : Goals Ω) : Prop := ∃ g, ∀ ω, G.util g ω = 1

/-- **the pairs of goals of two families**, for the pairs of outcomes: the volumes multiply, and so
do the degrees to which the goals are attained.

* `Ω`, `Ω'`: the outcomes of each (implicit)
* `G`, `G'`: the families

The result is a family of goals on the pairs of outcomes. -/
def Goals.prod {Ω Ω' : Type} (G : Goals Ω) (G' : Goals Ω') : Goals (Ω × Ω') where
  Goal := G.Goal × G'.Goal
  vol := fun g => G.vol g.1 * G'.vol g.2
  util := fun g ω => G.util g.1 ω.1 * G'.util g.2 ω.2

/-- **the goal to stay alone**: one goal of volume 1, which is attained in any case.

* `Ω`: the outcomes

The result is a family of goals. -/
def staying (Ω : Type) : Goals Ω where
  Goal := Unit
  vol := fun _ => 1
  util := fun _ _ => 1

omit [Fintype Ω] in
/-- the volumes are positive, and the degree to which a goal is attained lies in [0, 1].

* `Ω`: the outcomes
* `G`: the goals

The result is a proposition. -/
def Goals.Ok (G : Goals Ω) : Prop :=
  (∀ g, 0 < G.vol g) ∧ ∀ g ω, 0 ≤ G.util g ω ∧ G.util g ω ≤ 1

/-- **the count of goals**: `∑_g μ_g^(1−ζ) C_g^ζ`.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `ζ`: the exponent of capabilities
* `G`: the goals
* `M`: the menu

The result is a real number. -/
noncomputable def goalCount (ζ : ℝ) (G : Goals Ω) (M : Menu Ω) : ℝ :=
  ∑ g, G.vol g ^ (1 - ζ) * M.best (G.util g) ^ ζ

/-- **individual power** in bits: `(1/ζ) log₂` of the count of goals.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `ζ`: the exponent of capabilities
* `G`: the goals
* `M`: the menu

The result is a real number. -/
noncomputable def goalPower (ζ : ℝ) (G : Goals Ω) (M : Menu Ω) : ℝ :=
  1 / ζ * Real.logb 2 (goalCount ζ G M)

/-- the count is not negative.

* `[Fintype Ω]`: `Ω` is finite
* `hG`, `hM`: `G.Ok`; `M.Ok`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `ζ`: the exponent of capabilities
* `G`: the goals, with `hG`: positive volumes, degrees in [0, 1]
* `M`: the menu, with `hM`: its options are probability laws

The result is the inequality. -/
theorem goalCount_nonneg (ζ : ℝ) {G : Goals Ω} (hG : G.Ok) {M : Menu Ω} (hM : M.Ok) :
    0 ≤ goalCount ζ G M :=
  Finset.sum_nonneg fun g _ => mul_nonneg (Real.rpow_nonneg (hG.1 g).le _)
    (Real.rpow_nonneg (Menu.best_nonneg hM fun ω => (hG.2 g ω).1) _)

/-- **a menu that is no worse for any goal has at least the count**: the count reads only the
capabilities and increases with each.

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hM`, `h`: `0 ≤ ζ`; `G.Ok`; `M.Ok`; `∀ (g : G.Goal), M.best (G.util g) ≤ L.best
  (G.util g)`
* `Ω`, `Ω'`: the outcomes of the two menus, finitely many
* `ζ`: the exponent of capabilities, with `hζ`: not negative
* `G`: the goals on the outcomes of the first menu, with `hG`: positive volumes, degrees in [0, 1]
* `M`, `L`: the menus, with `hM`: the options of the first are probability laws, and `h`: no
  capability of `M` exceeds that of `L`

The result is the inequality. -/
theorem goalCount_mono {ζ : ℝ} (hζ : 0 ≤ ζ) {G : Goals Ω} (hG : G.Ok) {M L : Menu Ω} (hM : M.Ok)
    (h : ∀ g, M.best (G.util g) ≤ L.best (G.util g)) : goalCount ζ G M ≤ goalCount ζ G L :=
  Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Menu.best_nonneg hM fun ω => (hG.2 g ω).1) (h g) hζ)
    (Real.rpow_nonneg (hG.1 g).le _)

/-- with a positive exponent, power ranks menus as the count does.

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hζ`, `hM`, `hL`: `0 < ζ`; `0 < Pool.goalCount ζ G M`; `0 < Pool.goalCount ζ G' L`
* `Ω`, `Ω'`: the outcomes of the two menus, finitely many
* `ζ`: the exponent, with `hζ`: positive
* `G`, `G'`: the goals of the two
* `M`, `L`: the menus, with `hM`, `hL`: their counts are positive

The result is the equivalence. -/
theorem goalPower_le_iff {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} {G' : Goals Ω'} {M : Menu Ω}
    {L : Menu Ω'} (hM : 0 < goalCount ζ G M) (hL : 0 < goalCount ζ G' L) :
    goalPower ζ G M ≤ goalPower ζ G' L ↔ goalCount ζ G M ≤ goalCount ζ G' L := by
  rw [goalPower, goalPower, mul_le_mul_iff_right₀ (one_div_pos.2 hζ),
    Real.logb_le_logb one_lt_two hM hL]

/-- the count is `2` to the power `ζ` times individual power.

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hM`: `ζ ≠ 0`; `0 < Pool.goalCount ζ G M`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `ζ`: the exponent, with `hζ`: not 0
* `G`: the goals
* `M`: the menu, with `hM`: its count is positive

The result is the equation. -/
theorem two_rpow_goalPower {ζ : ℝ} (hζ : ζ ≠ 0) {G : Goals Ω} {M : Menu Ω}
    (hM : 0 < goalCount ζ G M) : (2 : ℝ) ^ (ζ * goalPower ζ G M) = goalCount ζ G M := by
  rw [goalPower, ← mul_assoc, mul_one_div_cancel hζ, one_mul,
    Real.rpow_logb two_pos (by norm_num) hM]

/-! ### Behaviour that aims less well -/

/-- **the count of goals under a given behaviour**: for each goal the person chooses at random by a
law that may depend on the goal. This is the reading in which capabilities rest on how a person is
believed to act when it aims at a goal.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `ζ`: the exponent of capabilities
* `G`: the goals
* `M`: the menu
* `α`: the behaviour: the probability of each option for each goal

The result is a real number. -/
noncomputable def aimedCount (ζ : ℝ) (G : Goals Ω) (M : Menu Ω) (α : G.Goal → M.Opt → ℝ) : ℝ :=
  ∑ g, G.vol g ^ (1 - ζ) * (∑ i, α g i * ∑ ω, M.law i ω * G.util g ω) ^ ζ

/-- **no behaviour counts more than the one that aims well.**

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hM`, `h0`: `0 ≤ ζ`; `G.Ok`; `M.Ok`; `∀ (g : G.Goal) (i : M.Opt), 0 ≤ α g i`
* `h1`: `∀ (g : G.Goal), ∑ i, α g i = 1`
* `Ω`: the outcomes, with `[Fintype Ω]`: finitely many
* `ζ`: the exponent of capabilities, with `hζ`: not negative
* `G`: the goals, with `hG`: positive volumes, degrees in [0, 1]
* `M`: the menu, with `hM`: its options are probability laws
* `α`: the behaviour, with `h0`, `h1`: a probability law for each goal

The result is the inequality. -/
theorem aimedCount_le {ζ : ℝ} (hζ : 0 ≤ ζ) {G : Goals Ω} (hG : G.Ok) {M : Menu Ω} (hM : M.Ok)
    {α : G.Goal → M.Opt → ℝ} (h0 : ∀ g i, 0 ≤ α g i) (h1 : ∀ g, ∑ i, α g i = 1) :
    aimedCount ζ G M α ≤ goalCount ζ G M :=
  Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => mul_nonneg (h0 g i)
        (Finset.sum_nonneg fun ω _ => mul_nonneg ((hM i).1 ω) (hG.2 g ω).1))
      ((Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (M.le_best (G.util g) i) (h0 g i)).trans
        (by rw [← Finset.sum_mul, h1, one_mul])) hζ)
    (Real.rpow_nonneg (hG.1 g).le _)

/-! ### The metric of the published note on one round -/

open Classical in
/-- **the goals of the published note after one round**: to stay (`none`: volume 1, attained in any
case) and to reach one of the waypoints.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the waypoints that can come next, with `[Fintype Ω]`: finitely many
* `w`: the volume of each waypoint: its weight over the yardstick `p₀`
* `t`: the discount factor of the time until each waypoint

The result is a family of goals. -/
noncomputable def stepGoals (w t : Ω → ℝ) : Goals Ω where
  Goal := Option Ω
  vol := fun g => g.elim 1 w
  util := fun g ω => g.elim 1 fun y => if ω = y then t y else 0

/-- the goals of the note are a proper family if the volumes are positive and the discount factors
lie in [0, 1].

* `[Fintype Ω]`: `Ω` is finite
* `hw`, `ht`: `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y ∧ t y ≤ 1`
* `Ω`: the waypoints, with `[Fintype Ω]`: finitely many
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: in [0, 1]

The result is the property. -/
theorem stepGoals_ok {w t : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 ≤ t y ∧ t y ≤ 1) :
    (stepGoals w t).Ok := by
  classical
  refine ⟨fun g => ?_, fun g ω => ?_⟩
  · cases g with
    | none => exact one_pos
    | some y => exact hw y
  · cases g with
    | none => exact ⟨zero_le_one, le_rfl⟩
    | some y =>
      simp only [stepGoals, Option.elim]
      split_ifs
      · exact ht y
      · exact ⟨le_rfl, zero_le_one⟩

/-- **the formula of the published note** for one round after which nothing comes:
`V = 1 + ∑_y w_y^(1−ζ) (t_y max_a P(y | a))^ζ`.

* `[Fintype Ω]`: `Ω` is finite
* `ht`, `hM`: `∀ (y : Ω), 0 ≤ t y`; `M.Ok`
* `Ω`: the waypoints, with `[Fintype Ω]`: finitely many
* `ζ`: the exponent of capabilities
* `w`: the volumes
* `t`: the discount factors, with `ht`: not negative
* `M`: the menu, with `hM`: its options are probability laws

The result is the equation. -/
theorem goalCount_step (ζ : ℝ) (w : Ω → ℝ) {t : Ω → ℝ} (ht : ∀ y, 0 ≤ t y) {M : Menu Ω}
    (hM : M.Ok) :
    goalCount ζ (stepGoals w t) M = 1 + ∑ y, w y ^ (1 - ζ) * (t y * M.reach y) ^ ζ := by
  classical
  have h : goalCount ζ (stepGoals w t) M
      = ∑ g : Option Ω, (g.elim 1 w : ℝ) ^ (1 - ζ)
        * M.best (fun ω => g.elim 1 fun y => if ω = y then t y else 0) ^ ζ := by
    unfold goalCount stepGoals
    refine Finset.sum_congr (by congr!) fun g _ => ?_
    cases g with
    | none => rfl
    | some y => simp only [Option.elim]
  rw [h, Fintype.sum_option]
  simp only [Option.elim]
  rw [Menu.best_const hM, Real.one_rpow, Real.one_rpow, mul_one]
  exact congrArg _ (Finset.sum_congr rfl fun y _ => by rw [M.best_point (ht y)])

/-- the note's count is at least 1: to stay is always possible.

* `[Fintype Ω]`: `Ω` is finite
* `hw`, `ht`, `hM`: `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y`; `M.Ok`
* `Ω`: the waypoints, with `[Fintype Ω]`: finitely many
* `ζ`: the exponent of capabilities
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: not negative
* `M`: the menu, with `hM`: its options are probability laws

The result is the inequality. -/
theorem one_le_goalCount_step (ζ : ℝ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 ≤ t y)
    {M : Menu Ω} (hM : M.Ok) : 1 ≤ goalCount ζ (stepGoals w t) M := by
  rw [goalCount_step ζ w ht hM]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => mul_nonneg
    (Real.rpow_nonneg (hw y).le _) (Real.rpow_nonneg (mul_nonneg (ht y) (M.reach_nonneg hM y)) _))

/-- **the metric of the published note for one round**: individual power in bits.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the waypoints, with `[Fintype Ω]`: finitely many
* `ζ`: the exponent of capabilities
* `w`: the volume of each waypoint
* `t`: the discount factor of the time until each waypoint
* `M`: the menu

The result is a real number. -/
noncomputable def noteMenu (ζ : ℝ) (w t : Ω → ℝ) (M : Menu Ω) : ℝ := goalPower ζ (stepGoals w t) M

/-- **a metric on menus**, for all sets of outcomes at once: it reads the volumes of the outcomes,
the discount factors of the times until them, and the menu. An axiom that speaks of menus with
different outcomes is a property of such a family; an axiom about one set of outcomes is a property
of a function `Menu Ω → ℝ`. -/
def MenuMetric : Type 1 := ∀ (Ω : Type) [Fintype Ω], (Ω → ℝ) → (Ω → ℝ) → Menu Ω → ℝ

/-- the metric of the published note for one round, as a metric for all sets of outcomes.

* `ζ`: the exponent of capabilities

The result is a metric on menus. -/
noncomputable def noteMetric (ζ : ℝ) : MenuMetric := fun _ _ w t M => noteMenu ζ w t M

/-! ### Several humans -/

end Pool

end SafeAgents
