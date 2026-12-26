import Trial.GoalFree.Guess
import Trial.GoalFree.RegularisedLots

/-!
# How well the outcome predicts the goal (trial, for review)

Ruiz-Serra, Gavenčiak and Heitzig ("Goal Revelation as a Bridge Between Information-Theoretic
Empowerment and Capability-Based Human Power", 2026, arXiv:2611.07247) compare Klyubin's empowerment
with what an observer learns about a person's goal. Their own Lean development is in this repository
as the library `RevealingGoals/`. This file states the comparison for situations, where it meets the
individual power of the published note and the regularised version of Klyubin's empowerment.

A person has one of finitely many goals, and draws a plan with chances that depend on the goal
(`pursuit`). `goalInfo` is the mutual information between the goal and the outcome.

* `floor_le_goalInfo`: With `N` equally likely goals, attained with the chances `c_g` and by
  disjoint sets of outcomes: `log₂ N − f(min(1 − (∑_g c_g^ζ)/N, 1 − 1/N)) ≤ goalInfo`, for `ζ ≥ 1`.
* `goalInfo_le_info`, `goalInfo_split`: The outcome tells at most as much about the goal as about
  the plan. The difference is what it tells about the plan once the goal is known.
* `goalInfo_le`: Whatever the goals are and however they are pursued: `goalInfo ≤
  klyubinEmpowerment`.
* `goalInfo_sub_le`, `exists_goalInfo_sub_eq`: `goalInfo` minus `ζ − 1` times the entropy of the
  outcome given the goal is at most the regularised version.

`f` is Fano's function (`fanoBits`). The last row gives the regularised version a meaning in terms
of goals: it is the greatest value, over all goals and ways to pursue them, of how well the outcome
predicts the goal, minus `ζ − 1` times how badly the goal predicts the outcome.

**Several rounds.** The play of a tree is a situation whose plans are whole policies (`Rounds.lean`,
`untilEnd` in `RoundsCapacity.lean`). So the theorems hold for plays too.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `pursuit`, `goalInfo`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω G : Type} [Fintype Ω] [Fintype G]

/-! ### Goals and how they are pursued -/

/-- **Goals and how they are pursued, as a menu**: one plan for each goal, namely the way in which
the person draws their plan if they have this goal.

* `[Fintype G]`, `[Nonempty G]`: `G` is finite; `G` is not empty
* `Ω`: the outcomes (implicit)
* `G`: the goals (implicit), finitely many and at least one
* `M`: the menu of the plans
* `σ`: the chance of each plan, for each goal

The result is a menu whose plans are the goals. -/
noncomputable abbrev pursuit [Nonempty G] (M : Menu Ω) (σ : G → M.Opt → ℝ) : Menu Ω where
  Opt := G
  law := fun g => play M (σ g)

/-- **How well the outcome predicts the goal**: the mutual information between the goal and the
outcome. It is 0 if the outcome says nothing about the goal, and the entropy of the goal if it tells
which goal it was.

* `[Fintype Ω]`, `[Fintype G]`, `[Nonempty G]`: `Ω` is finite; `G` is finite; `G` is not empty
* `Ω`: the outcomes (implicit)
* `G`: the goals (implicit), finitely many and at least one
* `M`: the menu of the plans
* `σ`: the chance of each plan, for each goal
* `p`: the chance of each goal

The result is a real, in bits. -/
noncomputable def goalInfo [Nonempty G] (M : Menu Ω) (σ : G → M.Opt → ℝ) (p : G → ℝ) : ℝ :=
  info (pursuit M σ) p

/-- if each goal is pursued by a probability law on the plans, the menu of the goals has its laws.

* `Ω`, `G`: the outcomes, the goals (implicit)
* `[Fintype Ω]`, `[Fintype G]`, `[Nonempty G]`: `Ω` is finite; `G` is finite; `G` is not empty
* `hM`, `hσ`: `M.Ok`; `∀ (g : G), GoalFree.IsLaw (σ g)`
* `M`: the menu of the plans (implicit), with `hM`: its laws are probability laws
* `σ`: the chance of each plan, for each goal (implicit), with `hσ`: probability laws

The result is the property. -/
theorem ok_pursuit [Nonempty G] {M : Menu Ω} (hM : M.Ok) {σ : G → M.Opt → ℝ}
    (hσ : ∀ g, IsLaw (σ g)) : (pursuit M σ).Ok := fun g => play_law hM (hσ g)

omit [Fintype Ω] in
/-- pursuing a goal is a mixture of plans.

* `Ω`, `G`: the outcomes, the goals (implicit)
* `[Fintype G]`, `[Nonempty G]`: `G` is finite; `G` is not empty
* `hσ`: `∀ (g : G), GoalFree.IsLaw (σ g)`
* `M`: the menu of the plans (implicit)
* `σ`: the chance of each plan, for each goal (implicit), with `hσ`: probability laws

The result is the relation between the two menus. -/
theorem pursuit_within [Nonempty G] {M : Menu Ω} {σ : G → M.Opt → ℝ} (hσ : ∀ g, IsLaw (σ g)) :
    (pursuit M σ).Within M := fun g => ⟨σ g, (hσ g).1, (hσ g).2, fun _ => rfl⟩

/-! ### At most Klyubin's empowerment -/

omit [Fintype Ω] in
/-- to draw a goal and then a plan is to draw a plan.

* `Ω`, `G`: the outcomes, the goals (implicit)
* `[Fintype G]`, `[Nonempty G]`: `G` is finite; `G` is not empty
* `M`: the menu of the plans
* `σ`: the chance of each plan, for each goal
* `p`: the chance of each goal

The result is that the outcome has the same law in both descriptions. -/
theorem play_pursuit [Nonempty G] (M : Menu Ω) (σ : G → M.Opt → ℝ) (p : G → ℝ) :
    play M (fun i => ∑ g, p g * σ g i) = play (pursuit M σ) p := by
  funext y
  show ∑ i, (∑ g, p g * σ g i) * M.law i y = ∑ g, p g * ∑ i, σ g i * M.law i y
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _

/-- **what the outcome tells about the plan is what it tells about the goal, plus the mean of what
it tells about the plan once the goal is known.**

* `Ω`, `G`: the outcomes, the goals (implicit)
* `[Fintype Ω]`, `[Fintype G]`, `[Nonempty G]`: `Ω` is finite; `G` is finite; `G` is not empty
* `hM`, `hσ`, `hp`: `M.Ok`; `∀ (g : G), GoalFree.IsLaw (σ g)`; `GoalFree.IsLaw p`
* `M`: the menu of the plans (implicit), with `hM`: its laws are probability laws
* `σ`: the chance of each plan, for each goal (implicit), with `hσ`: probability laws
* `p`: the chance of each goal (implicit), with `hp`: a probability law

The result is the equation. -/
theorem goalInfo_split [Nonempty G] {M : Menu Ω} (hM : M.Ok) {σ : G → M.Opt → ℝ}
    (hσ : ∀ g, IsLaw (σ g)) {p : G → ℝ} (hp : IsLaw p) :
    info M (fun i => ∑ g, p g * σ g i) = goalInfo M σ p + ∑ g, p g * info M (σ g) := by
  have hP := ok_pursuit hM hσ
  have h : ∀ g, p g * ∑ i, σ g i * relEnt (M.law i) (play (pursuit M σ) p)
      = p g * relEnt ((pursuit M σ).law g) (play (pursuit M σ) p) + p g * info M (σ g) :=
    fun g => by
      by_cases hg : p g = 0
      · rw [hg, zero_mul, zero_mul, zero_mul, zero_add]
      · rw [compensation hM (hσ g).1 (q := play (pursuit M σ) p) fun i hi y hy =>
          play_covers hM (hσ g).1 hi y (play_covers hP hp.1 (i := g) hg y hy)]
        show p g * (info M (σ g) + relEnt (play M (σ g)) _) = _
        rw [mul_add, add_comm]
  have e : info M (fun i => ∑ g, p g * σ g i)
      = ∑ g, p g * ∑ i, σ g i * relEnt (M.law i) (play (pursuit M σ) p) := by
    unfold info
    rw [play_pursuit]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [e, Finset.sum_congr rfl fun g _ => h g, Finset.sum_add_distrib]
  rfl

/-- the outcome tells at most as much about the goal as about the plan.

* `Ω`, `G`: the outcomes, the goals (implicit)
* `[Fintype Ω]`, `[Fintype G]`, `[Nonempty G]`: `Ω` is finite; `G` is finite; `G` is not empty
* `hM`, `hσ`, `hp`: `M.Ok`; `∀ (g : G), GoalFree.IsLaw (σ g)`; `GoalFree.IsLaw p`
* `M`: the menu of the plans (implicit), with `hM`: its laws are probability laws
* `σ`: the chance of each plan, for each goal (implicit), with `hσ`: probability laws
* `p`: the chance of each goal (implicit), with `hp`: a probability law

The result is the inequality. -/
theorem goalInfo_le_info [Nonempty G] {M : Menu Ω} (hM : M.Ok) {σ : G → M.Opt → ℝ}
    (hσ : ∀ g, IsLaw (σ g)) {p : G → ℝ} (hp : IsLaw p) :
    goalInfo M σ p ≤ info M (fun i => ∑ g, p g * σ g i) := by
  rw [goalInfo_split hM hσ hp]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun g _ =>
    mul_nonneg (hp.1 g) (info_nonneg hM (hσ g)))

/-- **The outcome never predicts the goal better than Klyubin's empowerment allows**, whatever the
goals are and however they are pursued.

* `Ω`, `G`: the outcomes, the goals (implicit)
* `[Fintype Ω]`, `[Fintype G]`, `[Nonempty G]`: `Ω` is finite; `G` is finite; `G` is not empty
* `hM`, `hσ`, `hp`: `M.Ok`; `∀ (g : G), GoalFree.IsLaw (σ g)`; `GoalFree.IsLaw p`
* `M`: the menu of the plans (implicit), with `hM`: its laws are probability laws
* `σ`: the chance of each plan, for each goal (implicit), with `hσ`: probability laws
* `p`: the chance of each goal (implicit), with `hp`: a probability law

The result is the inequality. -/
theorem goalInfo_le [Nonempty G] {M : Menu Ω} (hM : M.Ok) {σ : G → M.Opt → ℝ}
    (hσ : ∀ g, IsLaw (σ g)) {p : G → ℝ} (hp : IsLaw p) :
    goalInfo M σ p ≤ klyubinEmpowerment M :=
  (info_le_klyubin (ok_pursuit hM hσ) hp).trans
    (klyubin_within_le (ok_pursuit hM hσ) hM (pursuit_within hσ))

/-- **What the regularised version weighs**: how well the outcome predicts the goal, minus `ζ − 1`
times how badly the goal predicts the outcome. No goals and no way to pursue them give more than
`regKlyubinEmpowerment ζ M`; the bound is attained (`exists_goalInfo_sub_eq`).

* `Ω`, `G`: the outcomes, the goals (implicit)
* `[Fintype Ω]`, `[Fintype G]`, `[Nonempty G]`: `Ω` is finite; `G` is finite; `G` is not empty
* `hζ`, `hM`, `hσ`, `hp`: `0 ≤ ζ`; `M.Ok`; `∀ (g : G), GoalFree.IsLaw (σ g)`; `GoalFree.IsLaw p`
* `ζ`: the number of the metric (implicit), with `hζ`: not negative
* `M`: the menu of the plans (implicit), with `hM`: its laws are probability laws
* `σ`: the chance of each plan, for each goal (implicit), with `hσ`: probability laws
* `p`: the chance of each goal (implicit), with `hp`: a probability law

The result is the inequality. -/
theorem goalInfo_sub_le [Nonempty G] {ζ : ℝ} (hζ : 0 ≤ ζ) {M : Menu Ω} (hM : M.Ok)
    {σ : G → M.Opt → ℝ} (hσ : ∀ g, IsLaw (σ g)) {p : G → ℝ} (hp : IsLaw p) :
    goalInfo M σ p - (ζ - 1) * ∑ g, p g * bitsEntropy (play M (σ g))
      ≤ regKlyubinEmpowerment ζ M := by
  have hP := ok_pursuit hM hσ
  have h1 := regKlyubin_morePlans hζ 0 Ω (fun _ => 1) (fun _ => 0) (pursuit M σ) M
    (fun _ => one_pos) (fun _ => le_rfl) hP hM (pursuit_within hσ)
  have h2 := le_planCapacity hP (planWorth ζ 0 ⟨Ω, pursuit M σ, fun _ => 1, fun _ => 0⟩) hp
  rw [regKlyubinEmpowerment_eq]
  refine le_trans (le_of_eq ?_) (h2.trans h1)
  have h3 : ∀ g, planWorth ζ 0 ⟨Ω, pursuit M σ, fun _ => 1, fun _ => 0⟩ g
      = -(ζ - 1) * bitsEntropy (play M (σ g)) := fun g => by
    simp only [planWorth, relEnt, bitsEntropy, div_one, mul_zero, Finset.sum_const_zero, add_zero,
      neg_mul_neg]
  show _ = goalInfo M σ p + ∑ g, p g * _
  simp only [h3]
  rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  ring

/-- **The bound is attained**, with the plans themselves as the goals: so the regularised version is
the greatest value of `goalInfo` minus `ζ − 1` times the entropy of the outcome given the goal.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `ζ`: the number of the metric
* `M`: the menu of the plans (implicit), with `hM`: its laws are probability laws

The result: some law on the plans attains the value, if each plan is a goal, pursued by itself. -/
theorem exists_goalInfo_sub_eq (ζ : ℝ) {M : Menu Ω} (hM : M.Ok) : ∃ (σ : M.Opt → M.Opt → ℝ)
    (p : M.Opt → ℝ), (∀ g, IsLaw (σ g)) ∧ IsLaw p ∧
      goalInfo M σ p - (ζ - 1) * ∑ g, p g * bitsEntropy (play M (σ g))
        = regKlyubinEmpowerment ζ M := by
  classical
  obtain ⟨p, hp, h⟩ := exists_planCapacity hM (planWorth ζ 0 ⟨Ω, M, fun _ => 1, fun _ => 0⟩)
  have e : ∀ g, play M (fun i => if i = g then 1 else 0) = M.law g := fun g => by
    funext y
    simp [play]
  refine ⟨fun g i => if i = g then 1 else 0, p, fun g => ⟨fun i => ?_, by simp⟩, hp, ?_⟩
  · beta_reduce
    split_ifs <;> norm_num
  have h1 : goalInfo M (fun g i => if i = g then 1 else 0) p = info M p := by
    have e' : (fun g => play M fun i => if i = g then (1 : ℝ) else 0) = M.law := funext e
    show info (Menu.mk M.Opt fun g => play M fun i => if i = g then (1 : ℝ) else 0) p = info M p
    rw [e']
  rw [regKlyubinEmpowerment_eq, regKlyubin, h1]
  refine Eq.trans ?_ h.symm
  simp only [e]
  rw [sub_eq_add_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  simp only [planWorth, relEnt, bitsEntropy, div_one, mul_zero, Finset.sum_const_zero, add_zero]
  ring

/-! ### At least a floor -/

/-- **Whoever mostly attains their goals reveals them** (the floor of Ruiz-Serra, Gavenčiak and
Heitzig 2026, Theorem 4.1, here for situations). There are `N` equally likely goals, each a set of
outcomes, and no outcome belongs to two of them. With `c_g` for the chance to attain the goal `g` if
it is pursued, the outcome tells at least `log₂ N − f(min(1 − (∑_g c_g^ζ) / N, 1 − 1 / N))` bits
about the goal.

* `Ω`, `G`: the outcomes, the goals (implicit)
* `[Fintype Ω]`, `[Fintype G]`, `[Nonempty G]`: `Ω` is finite; `G` is finite; `G` is not empty
* `hM`, `hσ`, `hB`, `hζ`: `M.Ok`; `∀ (g : G), GoalFree.IsLaw (σ g)`; `∀ (g g' : G), g ≠ g' →
  Disjoint (B g) (B g')`; `1 ≤ ζ`
* `M`: the menu of the plans (implicit), with `hM`: its laws are probability laws
* `σ`: the chance of each plan, for each goal (implicit), with `hσ`: probability laws
* `hN`: there are at least two goals
* `B`: the outcomes that attain each goal (implicit), with `hB`: pairwise disjoint
* `ζ`: the exponent of the count (implicit), with `hζ`: at least 1

The result is the inequality. -/
theorem floor_le_goalInfo [Nonempty G] {M : Menu Ω} (hM : M.Ok) {σ : G → M.Opt → ℝ}
    (hσ : ∀ g, IsLaw (σ g)) (hN : 2 ≤ Fintype.card G) {B : G → Finset Ω}
    (hB : ∀ g g', g ≠ g' → Disjoint (B g) (B g')) {ζ : ℝ} (hζ : 1 ≤ ζ) :
    Real.logb 2 (Fintype.card G) - fanoBits (Fintype.card G)
        (min (1 - (∑ g, (∑ y ∈ B g, play M (σ g) y) ^ ζ) / Fintype.card G)
          (1 - 1 / Fintype.card G))
      ≤ goalInfo M σ fun _ => 1 / (Fintype.card G : ℝ) := by
  classical
  have hN' : (2 : ℝ) ≤ Fintype.card G := by exact_mod_cast hN
  have hNp : (0 : ℝ) < Fintype.card G := by linarith
  have hP := ok_pursuit hM hσ
  rcases le_total (1 - (∑ g, (∑ y ∈ B g, play M (σ g) y) ^ ζ) / (Fintype.card G : ℝ))
    (1 - 1 / Fintype.card G) with h | h
  swap
  · rw [min_eq_right h, fanoBits_even hN', sub_self]
    exact info_nonneg hP (evenLaw G)
  rw [min_eq_left h]
  -- the observer guesses the goal to which the outcome belongs
  let t : Ω → G := fun y => if h : ∃ g, y ∈ B g then h.choose else Classical.arbitrary G
  have ht : ∀ g, ∀ y ∈ B g, t y = g := fun g y hy => by
    have h1 : ∃ g, y ∈ B g := ⟨g, hy⟩
    have h2 : t y = h1.choose := dite_eq_left h1
    rw [h2]
    by_contra h3
    exact Finset.disjoint_left.1 (hB _ _ h3) h1.choose_spec hy
  have hκ : IsChannel fun y g => if t y = g then (1 : ℝ) else 0 :=
    ⟨fun y g => by beta_reduce; split_ifs <;> norm_num, fun y => by simp⟩
  have h1 := info_garble_le hP (evenLaw G) hκ
  refine le_trans (fano_le_info (hP.garble hκ.1 hκ.2) hN ?_ h) h1
  refine sub_le_sub_left (div_le_div_of_nonneg_right (Finset.sum_le_sum fun g _ => ?_) hNp.le) _
  have hc0 : 0 ≤ ∑ y ∈ B g, play M (σ g) y := Finset.sum_nonneg fun y _ => (hP g).1 y
  have hc1 : ∑ y ∈ B g, play M (σ g) y ≤ 1 := by
    rw [← (hP g).2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => (hP g).1 y
  calc (∑ y ∈ B g, play M (σ g) y) ^ ζ ≤ (∑ y ∈ B g, play M (σ g) y) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' hc0 hc1 zero_le_one hζ
    _ = ∑ y ∈ B g, play M (σ g) y := Real.rpow_one _
    _ = ∑ y ∈ B g, play M (σ g) y * (if t y = g then 1 else 0) :=
        Finset.sum_congr rfl fun y hy => by rw [ite_eq_left (ht g y hy), mul_one]
    _ ≤ ∑ y, play M (σ g) y * (if t y = g then 1 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ =>
          mul_nonneg ((hP g).1 y) (hκ.1 y g)

end GoalFree

end SafeAgents
