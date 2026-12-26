import Trial.AxiomPool.Menus

/-!
# Klyubin's empowerment of a menu (trial, for review)

Klyubin's empowerment of a menu is the capacity, in bits, of the channel from the plans to the
outcomes: the greatest mutual information between plan and outcome over all ways to draw the plan at
random. This file defines it by finite sums, for finitely many plans and outcomes, and proves what
the comparison of metrics of power without goals needs (`Situations.lean`, `Capacity.lean`).

**Definitions:**

* `relEnt p q`: the relative entropy of `p` to `q`, `∑_y p_y log₂ (p_y / q_y)`; below also `D`.
* `play M p`: the law of the outcome, if the plan is drawn with the chances `p`.
* `info M p`: the mutual information between plan and outcome, `∑_i p_i D(M_i ‖ play M p)`, with
  `M_i` the law of the plan `i`.
* `klyubinEmpowerment M`: the supremum of `info M p` over all `p`.

**Results:**

* `relEnt_nonneg`, `relEnt_garble`: relative entropy is not negative, and it does not rise if both
  laws pass through the same channel.
* `compensation`: `∑_i p_i D(M_i ‖ q) = info M p + D(play M p ‖ q)`, for each `q` that covers the
  plans.
* `exists_klyubin`, `klyubin_nonneg`: the supremum is attained, and it is not negative.
* `klyubin_le`: if every plan has a relative entropy of at most `c` to one law, then
  `klyubinEmpowerment M ≤ c`.
* `exists_center`: some law, the *centre*, attains this bound with `c = klyubinEmpowerment M`. So
  Klyubin's empowerment is the least such bound, and `Capacity.lean` computes with this form.

**A convention of Lean**: a division by 0 gives 0, and so does the logarithm of 0. So an outcome
with `q_y = 0 < p_y` adds 0 to `relEnt p q`, where the usual relative entropy is infinite. The
theorems on `relEnt p q` with a given `q` assume `Covers q p`, which excludes this case; in
`info M p` it does not occur for a plan that is drawn with a positive chance (`play_covers`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `IsLaw`, `Covers`, `relEnt`, `play`, `info`, `klyubinEmpowerment`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω Ω' ι : Type} [Fintype Ω] [Fintype Ω'] [Fintype ι]

/-! ### Laws and relative entropy -/

/-- **A probability law on finitely many things**: the numbers are not negative, their sum is 1.

* `ι`: the points of the law, finitely many (implicit)
* `[Fintype ι]`: `ι` is finite
* `p`: the numbers

The result is a proposition. -/
def IsLaw (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- **`q` covers `p`**: where `q` is 0, `p` is 0 too.

* `Ω`: the outcomes, finitely many (implicit)
* `q`: the law that covers
* `p`: the law that is covered

The result is a proposition. -/
def Covers (q p : Ω → ℝ) : Prop := ∀ y, q y = 0 → p y = 0

/-- **The relative entropy** of `p` to `q`: `∑_y p_y log₂ (p_y / q_y)`. It tells how much `p` stands
out against `q`. An outcome with `p_y = 0` adds 0. An outcome with `q_y = 0 < p_y` adds 0 too, by
the conventions of Lean; the theorems exclude this case by `Covers q p`.

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `p`: the law, or any finite measure
* `q`: the law that it is compared with, or any finite measure

The result is a real, in bits. -/
noncomputable def relEnt (p q : Ω → ℝ) : ℝ := ∑ y, p y * Real.logb 2 (p y / q y)

/-- the natural logarithm of 2 is positive.

The result is the inequality. -/
theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- **the function `p ↦ p log₂ (p/q)` lies above its tangent at `p = q r`.** Every inequality on
relative entropy in this file comes from this one.

* `hp`, `hq`, `hpq`, `hr`: `0 ≤ p`; `0 ≤ q`; `q = 0 → p = 0`; `0 < r`
* `p`, `q`: the two numbers (implicit), with `hp`, `hq`: not negative, `hpq`: if `q` is 0, so is `p`
* `r`: the ratio at which the tangent touches (implicit), with `hr`: positive

The result is the inequality; its left side is the tangent. -/
theorem tangent {p q r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : q = 0 → p = 0) (hr : 0 < r) :
    p * Real.logb 2 r + (p - q * r) / Real.log 2 ≤ p * Real.logb 2 (p / q) := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · have : 0 ≤ q * r / Real.log 2 := by have := log_two_pos; positivity
    simp only [zero_mul, zero_add, zero_sub, neg_div]
    linarith
  · have hq' : 0 < q := lt_of_le_of_ne hq fun h => hp'.ne' (hpq h.symm)
    have hx : 0 < p / q / r := by positivity
    have h1 := Real.one_sub_inv_le_log_of_pos hx
    have h2 : Real.log (p / q / r) = Real.log (p / q) - Real.log r :=
      Real.log_div (by positivity) hr.ne'
    have h3 : p * (1 - (p / q / r)⁻¹) = p - q * r := by field_simp
    have h4 : p - q * r ≤ p * (Real.log (p / q) - Real.log r) := by
      rw [← h3, ← h2]; exact mul_le_mul_of_nonneg_left h1 hp
    have h5 := div_le_div_of_nonneg_right h4 log_two_pos.le
    have h6 : p * (Real.log (p / q) - Real.log r) / Real.log 2
        = p * Real.logb 2 (p / q) - p * Real.logb 2 r := by
      simp only [Real.logb]; ring
    linarith

/-- **relative entropy is not negative** (Gibbs' inequality).

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hp`, `hq`, `hc`: `GoalFree.IsLaw p`; `GoalFree.IsLaw q`; `GoalFree.Covers q p`
* `p`, `q`: the laws (implicit), with `hp`, `hq`: probability laws, `hc`: `q` covers `p`

The result is the inequality. -/
theorem relEnt_nonneg {p q : Ω → ℝ} (hp : IsLaw p) (hq : IsLaw q) (hc : Covers q p) :
    0 ≤ relEnt p q := by
  have h : ∑ y, (p y - q y) / Real.log 2 ≤ relEnt p q := Finset.sum_le_sum fun y _ => by
    have := tangent (hp.1 y) (hq.1 y) (hc y) one_pos
    simpa using this
  have h0 : ∑ y, (p y - q y) / Real.log 2 = 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hp.2, hq.2]; simp
  linarith

/-- **relative entropy does not rise if both laws pass through the same channel** (the data
processing inequality).

* `Ω`, `Ω'`: the outcomes, finitely many; the new outcomes (implicit)
* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hp`, `hq`, `hc`, `h0`: `∀ (y : Ω), 0 ≤ p y`; `∀ (y : Ω), 0 ≤ q y`; `GoalFree.Covers q p`; `∀ (y :
  Ω) (z : Ω'), 0 ≤ κ y z`
* `h1`: `∀ (y : Ω), ∑ z, κ y z = 1`
* `p`, `q`: the laws (implicit), with `hp`, `hq`: not negative (their sums need not be 1), `hc`: `q`
  covers `p`
* `κ`: the chance of each new outcome after each old one (implicit), with `h0`: not negative, `h1`:
  the sum is 1 for each old outcome

The result is the inequality. -/
theorem relEnt_garble {p q : Ω → ℝ} (hp : ∀ y, 0 ≤ p y) (hq : ∀ y, 0 ≤ q y) (hc : Covers q p)
    {κ : Ω → Ω' → ℝ} (h0 : ∀ y z, 0 ≤ κ y z) (h1 : ∀ y, ∑ z, κ y z = 1) :
    relEnt (fun z => ∑ y, p y * κ y z) (fun z => ∑ y, q y * κ y z) ≤ relEnt p q := by
  have e : relEnt p q = ∑ z, ∑ y, κ y z * (p y * Real.logb 2 (p y / q y)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, h1, one_mul]
  rw [e]
  refine Finset.sum_le_sum fun z _ => ?_
  set a := ∑ y, p y * κ y z with ha
  set b := ∑ y, q y * κ y z with hb
  have a0 : 0 ≤ a := Finset.sum_nonneg fun y _ => mul_nonneg (hp y) (h0 y z)
  have b0 : 0 ≤ b := Finset.sum_nonneg fun y _ => mul_nonneg (hq y) (h0 y z)
  have gen : ∀ L r : ℝ, ∑ y, κ y z * (p y * L + (p y - q y * r) / Real.log 2)
      = a * L + (a - b * r) / Real.log 2 := fun L r => by
    rw [ha, hb, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  show a * Real.logb 2 (a / b) ≤ _
  rcases eq_or_lt_of_le a0 with ha' | ha'
  · have hz : ∀ y, p y * κ y z = 0 := fun y =>
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hp y) (h0 y z)).1
        (ha.symm.trans ha'.symm) y (Finset.mem_univ y)
    rw [← ha', zero_mul]
    refine le_of_eq (Finset.sum_eq_zero fun y _ => ?_).symm
    rw [← mul_assoc, mul_comm (κ y z), hz, zero_mul]
  · have hb' : 0 < b := by
      refine lt_of_le_of_ne b0 fun hb0 => ha'.ne' ?_
      refine Finset.sum_eq_zero fun y _ => ?_
      have := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hq y) (h0 y z)).1
        (hb.symm.trans hb0.symm) y (Finset.mem_univ y)
      rcases mul_eq_zero.1 this with h | h
      · rw [hc y h, zero_mul]
      · rw [h, mul_zero]
    have hr : 0 < a / b := by positivity
    have key : ∑ y, κ y z * (p y * Real.logb 2 (a / b) + (p y - q y * (a / b)) / Real.log 2)
        ≤ ∑ y, κ y z * (p y * Real.logb 2 (p y / q y)) :=
      Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (tangent (hp y) (hq y) (hc y) hr) (h0 y z)
    refine le_trans (le_of_eq ?_) key
    rw [gen, mul_div_cancel₀ a hb'.ne', sub_self, zero_div, add_zero]

/-! ### Information and capacity -/

/-- **The law of the outcome, if the plan is drawn at random**: `∑_i p_i M_i(y)`.

* `Ω`: the outcomes (implicit)
* `M`: the menu
* `p`: the chance with which each plan is drawn
* `y`: the outcome

The result is a real, the chance of the outcome. -/
noncomputable def play (M : Menu Ω) (p : M.Opt → ℝ) (y : Ω) : ℝ := ∑ i, p i * M.law i y

/-- **The mutual information between the plan and the outcome**, if the plan is drawn at random: the
mean, over the plans, of the relative entropy of the law of the plan to the law of the outcome.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `M`: the menu
* `p`: the chance with which each plan is drawn

The result is a real, in bits. -/
noncomputable def info (M : Menu Ω) (p : M.Opt → ℝ) : ℝ := ∑ i, p i * relEnt (M.law i) (play M p)

/-- **Klyubin's empowerment of a menu**: the capacity of the channel from the plans to the outcomes,
that is the greatest mutual information over all ways to draw the plan at random. The supremum is
attained (`exists_klyubin`).

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `M`: the menu

The result is a real, in bits. -/
noncomputable def klyubinEmpowerment (M : Menu Ω) : ℝ :=
  ⨆ p : {p : M.Opt → ℝ // IsLaw p}, info M p.1

/-- if the plan is drawn at random, the law of the outcome is a probability law.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`: `M.Ok`; `GoalFree.IsLaw p`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law

The result is the property. -/
theorem play_law {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ} (hp : IsLaw p) : IsLaw (play M p) := by
  refine ⟨fun y => Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) ((hM i).1 y), ?_⟩
  unfold play
  rw [Finset.sum_comm, ← hp.2]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, (hM i).2, mul_one]

/-- the law of the outcome covers each plan that is drawn with a positive chance.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`, `hi`: `M.Ok`; `∀ (i : M.Opt), 0 ≤ p i`; `p i ≠ 0`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: not negative
* `i`: the plan (implicit), with `hi`: its chance is not 0

The result is the property. -/
theorem play_covers {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ} (hp : ∀ i, 0 ≤ p i) {i : M.Opt}
    (hi : p i ≠ 0) : Covers (play M p) (M.law i) := fun y hy => by
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hp i) ((hM i).1 y)).1 hy i
    (Finset.mem_univ i)
  exact (mul_eq_zero.1 this).resolve_left hi

/-- **the mean relative entropy of the plans to any measure `q` is the mutual information plus the
relative entropy of the law of the outcome to `q`** (the compensation identity).

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`, `hc`: `M.Ok`; `∀ (i : M.Opt), 0 ≤ p i`; `∀ (i : M.Opt), p i ≠ 0 → GoalFree.Covers q
  (M.law i)`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: not negative
* `q`: the measure (implicit), with `hc`: it covers each plan that is drawn

The result is the equation. -/
theorem compensation {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ} (hp : ∀ i, 0 ≤ p i) {q : Ω → ℝ}
    (hc : ∀ i, p i ≠ 0 → Covers q (M.law i)) :
    ∑ i, p i * relEnt (M.law i) q = info M p + relEnt (play M p) q := by
  have e : relEnt (play M p) q
      = ∑ i, p i * ∑ y, M.law i y * Real.logb 2 (play M p y / q y) := by
    unfold relEnt
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    conv_lhs => rw [play, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]; rfl
  rw [e, info, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i = 0
  · simp [hi]
  rw [← mul_add]
  congr 1
  unfold relEnt
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : M.law i y = 0
  · simp [hy]
  have h1 : q y ≠ 0 := fun h => hy (hc i hi y h)
  have h2 : play M p y ≠ 0 := fun h => hy (play_covers hM hp hi y h)
  rw [← mul_add, ← Real.logb_mul (div_ne_zero hy h2) (div_ne_zero h2 h1), div_mul_div_cancel₀ h2]

/-- **if every plan has a relative entropy of at most `c` to one law, no way to draw the plan gives
more than `c` bits of mutual information.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`, `hq`, `hc`: `M.Ok`; `GoalFree.IsLaw p`; `GoalFree.IsLaw q`; `∀ (i : M.Opt),
  GoalFree.Covers q (M.law i)`
* `h`: `∀ (i : M.Opt), GoalFree.relEnt (M.law i) q ≤ c`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law
* `q`: the law to compare with (implicit), with `hq`: a probability law, `hc`: it covers every plan
* `c`: the bound (implicit), with `h`: it holds for every plan

The result is the inequality. -/
theorem info_le {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ} (hp : IsLaw p) {q : Ω → ℝ} (hq : IsLaw q)
    (hc : ∀ i, Covers q (M.law i)) {c : ℝ} (h : ∀ i, relEnt (M.law i) q ≤ c) : info M p ≤ c := by
  have h1 := compensation hM hp.1 (q := q) fun i _ => hc i
  have h2 : 0 ≤ relEnt (play M p) q := relEnt_nonneg (play_law hM hp) hq fun y hy =>
    Finset.sum_eq_zero fun i _ => by rw [hc i y hy, mul_zero]
  have h3 : ∑ i, p i * relEnt (M.law i) q ≤ ∑ i, p i * c :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)
  rw [← Finset.sum_mul, hp.2, one_mul] at h3
  linarith

omit [Fintype Ω] in
/-- there is a way to draw the plan at random, since a menu has at least one plan.

* `Ω`: the outcomes (implicit)
* `M`: the menu

The result is that the probability laws on its plans are not an empty set. -/
theorem exists_law (M : Menu Ω) : Nonempty {p : M.Opt → ℝ // IsLaw p} := by
  classical
  obtain ⟨i⟩ := M.ne
  refine ⟨⟨Pi.single i 1, fun j => ?_, by simp⟩⟩
  by_cases h : j = i
  · subst h; simp
  · simp [h]

/-- **some way to draw the plan gives the greatest mutual information**: the probability laws on the
plans form a compact set, on which the mutual information is continuous.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `M`: the menu (implicit), with `hM`: its laws are probability laws

The result is such a way `p`, with the inequality for every other one. -/
theorem exists_max {M : Menu Ω} (hM : M.Ok) :
    ∃ p, IsLaw p ∧ ∀ p', IsLaw p' → info M p' ≤ info M p := by
  have hcomp : IsCompact {p : M.Opt → ℝ | IsLaw p} := isCompact_stdSimplex ℝ M.Opt
  have hne : {p : M.Opt → ℝ | IsLaw p}.Nonempty := let ⟨p⟩ := exists_law M; ⟨p.1, p.2⟩
  have e : ∀ p ∈ {p : M.Opt → ℝ | IsLaw p}, info M p
      = ∑ i, p i * relEnt (M.law i) (fun _ => 1) - ∑ y, play M p y * Real.logb 2 (play M p y) := by
    intro p hp
    have := compensation hM hp.1 (q := fun _ => 1) fun i _ y h => absurd h one_ne_zero
    rw [this, relEnt]
    simp
  have hcont : ContinuousOn (info M) {p : M.Opt → ℝ | IsLaw p} := by
    refine ContinuousOn.congr (Continuous.continuousOn ?_) e
    have hplay : ∀ y, Continuous fun p : M.Opt → ℝ => play M p y := fun y => by
      unfold play
      exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
    refine Continuous.sub (continuous_finsetSum _ fun i _ =>
      (continuous_apply i).mul continuous_const) (continuous_finsetSum _ fun y _ => ?_)
    have h := (Real.continuous_mul_log.comp (hplay y)).div_const (Real.log 2)
    exact h.congr fun p => by simp only [Function.comp, Real.logb, mul_div_assoc]
  obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨p, hp, fun p' hp' => hmax hp'⟩

/-- the mutual information is at most Klyubin's empowerment, however the plan is drawn.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`: `M.Ok`; `GoalFree.IsLaw p`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law

The result is the inequality. -/
theorem info_le_klyubin {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ} (hp : IsLaw p) :
    info M p ≤ klyubinEmpowerment M := by
  obtain ⟨p0, _, hmax⟩ := exists_max hM
  exact le_ciSup (f := fun p : {p : M.Opt → ℝ // IsLaw p} => info M p.1)
    ⟨info M p0, by rintro _ ⟨p, rfl⟩; exact hmax p.1 p.2⟩ ⟨p, hp⟩

/-- **some way to draw the plan attains Klyubin's empowerment.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `M`: the menu (implicit), with `hM`: its laws are probability laws

The result is such a way `p`, with the equation. -/
theorem exists_klyubin {M : Menu Ω} (hM : M.Ok) :
    ∃ p, IsLaw p ∧ klyubinEmpowerment M = info M p := by
  obtain ⟨p, hp, hmax⟩ := exists_max hM
  have := exists_law M
  exact ⟨p, hp, le_antisymm (ciSup_le fun p' => hmax p'.1 p'.2) (info_le_klyubin hM hp)⟩

/-- **if every plan has a relative entropy of at most `c` to one law, Klyubin's empowerment is at
most `c`.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hq`, `hc`, `h`: `M.Ok`; `GoalFree.IsLaw q`; `∀ (i : M.Opt), GoalFree.Covers q (M.law i)`;
  `∀ (i : M.Opt), GoalFree.relEnt (M.law i) q ≤ c`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `q`: the law to compare with (implicit), with `hq`: a probability law, `hc`: it covers every plan
* `c`: the bound (implicit), with `h`: it holds for every plan

The result is the inequality. -/
theorem klyubin_le {M : Menu Ω} (hM : M.Ok) {q : Ω → ℝ} (hq : IsLaw q)
    (hc : ∀ i, Covers q (M.law i)) {c : ℝ} (h : ∀ i, relEnt (M.law i) q ≤ c) :
    klyubinEmpowerment M ≤ c := by
  have := exists_law M
  exact ciSup_le fun p => info_le hM p.2 hq hc h

/-- the mutual information is not negative.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`: `M.Ok`; `GoalFree.IsLaw p`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law

The result is the inequality. -/
theorem info_nonneg {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ} (hp : IsLaw p) : 0 ≤ info M p :=
  Finset.sum_nonneg fun i _ => by
    by_cases hi : p i = 0
    · simp [hi]
    · exact mul_nonneg (hp.1 i) (relEnt_nonneg (hM i) (play_law hM hp) (play_covers hM hp.1 hi))

/-- Klyubin's empowerment is not negative.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `M`: the menu (implicit), with `hM`: its laws are probability laws

The result is the inequality. -/
theorem klyubin_nonneg {M : Menu Ω} (hM : M.Ok) : 0 ≤ klyubinEmpowerment M := by
  obtain ⟨p⟩ := exists_law M
  exact (info_nonneg hM p.2).trans (info_le_klyubin hM p.2)

omit [Fintype Ω] in
/-- if one plan gets a little more weight, the law of the outcome moves towards the law of this
plan.

* `Ω`: the outcomes (implicit)
* `[DecidableEq M.Opt]`: equality in `M.Opt` can be decided
* `M`: the menu
* `p`: the chance with which each plan is drawn
* `x`: the plan that gets more weight
* `t`: the weight that it gets, while the old chances are multiplied by `1 − t`

The result is the equation. -/
theorem play_shift (M : Menu Ω) [DecidableEq M.Opt] (p : M.Opt → ℝ) (x : M.Opt) (t : ℝ) :
    play M (fun i => (1 - t) * p i + if i = x then t else 0)
      = fun y => (1 - t) * play M p y + t * M.law x y := by
  funext y
  simp only [play, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]

/-- the chances stay a probability law if one plan gets a little more weight.

* `ι`: the points of the law, finitely many (implicit)
* `[Fintype ι]`, `[DecidableEq ι]`: `ι` is finite; equality in `ι` can be decided
* `hp`, `h0`, `h1`: `GoalFree.IsLaw p`; `0 ≤ t`; `t ≤ 1`
* `p`: the old chances (implicit), with `hp`: a probability law
* `x`: the plan that gets more weight
* `t`: the weight that it gets (implicit), with `h0`, `h1`: it lies between 0 and 1

The result is the property. -/
theorem shift_law {p : ι → ℝ} [DecidableEq ι] (hp : IsLaw p) (x : ι) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : IsLaw fun i => (1 - t) * p i + if i = x then t else 0 := by
  refine ⟨fun i => ?_, ?_⟩
  · have := mul_nonneg (sub_nonneg.2 h1) (hp.1 i)
    by_cases h : i = x
    · simp only [h, ite_true] at this ⊢; linarith
    · simp only [h, ite_false, add_zero]; exact this
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2]

/-- **near a best way to draw the plan no plan stands out by more than Klyubin's empowerment.** For
if one did, a little more weight for it would give more mutual information.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`, `hE`, `h0`: `M.Ok`; `GoalFree.IsLaw p`; `GoalFree.klyubinEmpowerment M = GoalFree.info
  M p`; `0 < t`
* `h1`: `t < 1`
* `M`: the menu (implicit), with `hM`: its laws are probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law, `hE`: it
  attains Klyubin's empowerment
* `x`: the plan
* `t`: the weight by which the law of the outcome is moved towards the plan (implicit), with `h0`,
  `h1`: it lies strictly between 0 and 1

The result is the inequality. -/
theorem relEnt_shift_le {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ} (hp : IsLaw p)
    (hE : klyubinEmpowerment M = info M p) (x : M.Opt) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    relEnt (M.law x) (fun y => (1 - t) * play M p y + t * M.law x y) ≤ klyubinEmpowerment M := by
  classical
  have hp' := shift_law hp x h0.le h1.le
  have h2 := info_le_klyubin hM hp'
  have hq' := play_law hM hp'
  have hcov : Covers (play M fun i => (1 - t) * p i + if i = x then t else 0) (play M p) := by
    intro y hy
    rw [play_shift] at hy
    have a1 := mul_nonneg (sub_pos.2 h1).le ((play_law hM hp).1 y)
    have a2 := mul_nonneg h0.le ((hM x).1 y)
    have : (1 - t) * play M p y = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_pos.2 h1).ne'
  have h4 := compensation hM hp.1 (q := play M fun i => (1 - t) * p i + if i = x then t else 0)
    fun i hi y hy => play_covers hM hp.1 hi y (hcov y hy)
  have h5 := relEnt_nonneg (play_law hM hp) hq' hcov
  have h3 : info M (fun i => (1 - t) * p i + if i = x then t else 0)
      = (1 - t) * ∑ i, p i * relEnt (M.law i)
          (play M fun i => (1 - t) * p i + if i = x then t else 0)
        + t * relEnt (M.law x) (play M fun i => (1 - t) * p i + if i = x then t else 0) := by
    simp only [info, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
  rw [play_shift] at h3 h4 h5
  have h6 := mul_nonneg (sub_pos.2 h1).le h5
  have h7 : t * relEnt (M.law x) (fun y => (1 - t) * play M p y + t * M.law x y)
      ≤ t * klyubinEmpowerment M := by
    rw [h3, h4, ← hE] at h2
    linarith
  exact le_of_mul_le_mul_left h7 h0

/-- **the centre**: there is a law to which every plan has a relative entropy of at most Klyubin's
empowerment. It is the law of the outcome under a best way to draw the plan; the bound comes from
`relEnt_shift_le`, with the weight going to 0.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `M`: the menu (implicit), with `hM`: its laws are probability laws

The result is such a law `q`: it is a probability law, it covers every plan, and the inequality
holds for every plan. -/
theorem exists_center {M : Menu Ω} (hM : M.Ok) : ∃ q, IsLaw q ∧ (∀ i, Covers q (M.law i)) ∧
    ∀ i, relEnt (M.law i) q ≤ klyubinEmpowerment M := by
  classical
  obtain ⟨p, hp, hE⟩ := exists_klyubin hM
  have hq := play_law hM hp
  have l2 := log_two_pos
  have hcov : ∀ i, Covers (play M p) (M.law i) := by
    intro x y0 hy0
    by_contra ha
    have ha' : 0 < M.law x y0 := lt_of_le_of_ne ((hM x).1 y0) (Ne.symm ha)
    have hE0 := klyubin_nonneg hM
    set s := (klyubinEmpowerment M + 1 / Real.log 2 + 1) / M.law x y0 with hs
    have hs0 : 0 < s := by positivity
    have t0 : (0 : ℝ) < 2 ^ (-s) := by positivity
    have t1 : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have h := relEnt_shift_le hM hp hE x t0 t1
    rw [relEnt, ← Finset.add_sum_erase _ _ (Finset.mem_univ y0)] at h
    have e0 : M.law x y0 * Real.logb 2 (M.law x y0
        / ((1 - (2 : ℝ) ^ (-s)) * play M p y0 + 2 ^ (-s) * M.law x y0)) = M.law x y0 * s := by
      rw [hy0, mul_zero, zero_add, div_mul_cancel_right₀ ha, ← Real.rpow_neg two_pos.le, neg_neg,
        Real.logb_rpow two_pos (by norm_num)]
    have e1 : -(1 / Real.log 2) ≤ ∑ y ∈ Finset.univ.erase y0, M.law x y * Real.logb 2 (M.law x y
        / ((1 - (2 : ℝ) ^ (-s)) * play M p y + 2 ^ (-s) * M.law x y)) := by
      have b0 : ∀ y, 0 ≤ (1 - (2 : ℝ) ^ (-s)) * play M p y + 2 ^ (-s) * M.law x y := fun y =>
        add_nonneg (mul_nonneg (sub_pos.2 t1).le (hq.1 y)) (mul_nonneg t0.le ((hM x).1 y))
      have b1 : ∑ y ∈ Finset.univ.erase y0,
          -(((1 - (2 : ℝ) ^ (-s)) * play M p y + 2 ^ (-s) * M.law x y) / Real.log 2)
          ≤ ∑ y ∈ Finset.univ.erase y0, M.law x y * Real.logb 2 (M.law x y
        / ((1 - (2 : ℝ) ^ (-s)) * play M p y + 2 ^ (-s) * M.law x y)) :=
        Finset.sum_le_sum fun y _ => by
          have := tangent ((hM x).1 y) (b0 y) (r := 1) (fun h => by
            have a1 := mul_nonneg (sub_pos.2 t1).le (hq.1 y)
            have a2 := mul_nonneg t0.le ((hM x).1 y)
            have : (2 : ℝ) ^ (-s) * M.law x y = 0 := by linarith
            exact (mul_eq_zero.1 this).resolve_left t0.ne') one_pos
          rw [Real.logb_one, mul_zero, zero_add, mul_one, sub_div] at this
          have a3 := div_nonneg ((hM x).1 y) l2.le
          linarith
      have b2 : ∑ y ∈ Finset.univ.erase y0,
          ((1 - (2 : ℝ) ^ (-s)) * play M p y + 2 ^ (-s) * M.law x y) / Real.log 2
          ≤ 1 / Real.log 2 := by
        rw [← Finset.sum_div]
        refine div_le_div_of_nonneg_right ?_ l2.le
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset y0 Finset.univ)
          fun y _ _ => b0 y).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq.2, (hM x).2]
        ring
      rw [Finset.sum_neg_distrib] at b1
      linarith
    rw [e0, hs, mul_div_cancel₀ _ ha] at h
    linarith
  refine ⟨play M p, hq, hcov, fun x => ?_⟩
  have lim : Filter.Tendsto
      (fun t : ℝ => relEnt (M.law x) fun y => (1 - t) * play M p y + t * M.law x y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (relEnt (M.law x) (play M p))) := by
    refine tendsto_finsetSum _ fun y _ => ?_
    by_cases hy : M.law x y = 0
    · simp [hy]
    have hy' : play M p y ≠ 0 := fun h => hy (hcov x y h)
    have c : ContinuousAt (fun t : ℝ => M.law x y
        * Real.logb 2 (M.law x y / ((1 - t) * play M p y + t * M.law x y))) 0 := by
      have c1 : ContinuousAt (fun t : ℝ => (1 - t) * play M p y + t * M.law x y) 0 := by fun_prop
      have c2 : (fun t : ℝ => (1 - t) * play M p y + t * M.law x y) 0 ≠ 0 := by simpa using hy'
      have c3 : ContinuousAt (fun t : ℝ => M.law x y / ((1 - t) * play M p y + t * M.law x y)) 0 :=
        continuousAt_const.div c1 c2
      exact continuousAt_const.mul ((c3.log (div_ne_zero hy c2)).div_const _)
    have := c.tendsto
    simp only [sub_zero, one_mul, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  exact relEnt_shift_le hM hp hE x ht.1 ht.2

end GoalFree

end SafeAgents
