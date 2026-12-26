import Trial.GoalFree.Rounds
import Trial.GoalFree.RegularisedLots
import Trial.AxiomPool.GeneralRoundsNumbers

/-!
# Klyubin's empowerment over several rounds, also entropy-regularised (trial, for review)

The note's metric has a recursion over the rounds of a play (`Rounds.lean`). This file gives the
recursion of the entropy-regularised version of Klyubin's empowerment for the same plays, and
compares the two. Klyubin's own version is the case `ζ = 1`, `r = 0`.

**Every place offers "stop here".** `courses T` is the situation of a play `T` in which the person
may stop at every place, as in the note.

* `regKlyubin_goOn`: if after each outcome of a situation another one follows, the value of the
  whole is the greatest sum of the information on the first outcome, the worth of the first plan,
  and the mean of the value after it. `regKlyubin_round`: with "stop here", `2^E = 1 + 2^(…)`.
* `planCapacity_tells`: if the outcome tells the plan (`TellsPlan`; for example, because the
  waypoint records the person's own act), the greatest sum is `log₂ ∑_a 2^(c_a)`, with `c_a` the
  worth of `a`.
* **`regKlyubin_courses`, `count_tells`: two recursions that differ in one mean.** If every waypoint
  tells the act, `2^E` is the number `bitsCount`, with
  `N = 1 + ∑_a 2^(∑_y P(y|a) log₂ (g_ay N_y))`, and the note's count is
  `V = 1 + ∑_a ∑_y P(y|a) (g_ay V_y)`, with the same factor `g_ay = (P(y|a)/v_y)^(ζ−1) e^(−ζ r d_y)`
  (`wayGain`). Over the chance move the one takes the geometric mean, the other the arithmetic mean.
* `bitsCount_le`: so the first is at most the second. `regKlyubin_courses_le` is this inequality for
  every play, whether or not the waypoints tell the act.
* **`regKlyubin_eq_of_sure`: without chance the two metrics are the same.**

**A recursion with a discount for each round, and without "stop here"**: `roundsCapacity ζ r γ`,
with `E = max_p (I(p) + ∑_a p_a (worth of a + γ ∑_y P(y|a) E_y))` and `E = 0` at the end.

* **`roundsCapacity_le`: for `0 ≤ γ ≤ 1` it is at most `log₂` of the note's count**, for every `ζ ≥
  0` and every number of rounds.
* `roundsCapacity_one`: with `γ = 1` it is the regularised version of whole courses to the end
  (`untilEnd`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `TellsPlan`, `TellsActs`, `wayGain`, `bitsCount`, `untilEnd`, `roundsCapacity`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω : Type} [Fintype Ω]

/-! ### A situation that goes on -/

/-- the worth of a plan for a situation after each of whose outcomes another one follows: the worth
of its first part, and the mean worth of what it does after each outcome.

* `hS`, `hT`: `S.Ok`; `∀ (y : S.Out), (T y).Ok`
* `ζ`, `r`: the two numbers of the metric
* `S`: the first situation (implicit), with `hS`: its laws
* `T`: the situation after each outcome (implicit), with `hT`: their laws
* `i`: the plan for the first
* `f`: the plan after each outcome

The result is the equation. -/
theorem planWorth_goOn (ζ r : ℝ) {S : Situation} {T : S.Out → Situation} (hS : S.Ok)
    (hT : ∀ y, (T y).Ok) (i : S.menu.Opt) (f : ∀ y, (T y).menu.Opt) :
    planWorth ζ r (S.goOn T) ((i, f) : S.menu.Opt × ∀ y, (T y).menu.Opt)
      = planWorth ζ r S i + ∑ y, S.menu.law i y * planWorth ζ r (T y) (f y) := by
  have h1 : relEnt ((S.goOn T).menu.law ((i, f) : S.menu.Opt × ∀ y, (T y).menu.Opt))
      (S.goOn T).vol = relEnt (S.menu.law i) S.vol
        + ∑ y, S.menu.law i y * relEnt ((T y).menu.law (f y)) (T y).vol := by
    have e : relEnt ((S.goOn T).menu.law ((i, f) : S.menu.Opt × ∀ y, (T y).menu.Opt))
        (S.goOn T).vol = ∑ y, relEnt (fun z => S.menu.law i y * (T y).menu.law (f y) z)
          fun z => S.vol y * (T y).vol z := Fintype.sum_sigma _
    rw [e, relEnt, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [relEnt_scale ((hT y).menu (f y)).2 (fun _ z hz => absurd hz ((hT y).vol z).ne')
      fun h => absurd h (hS.vol y).ne', mul_add]
  have h2 : ∑ z, (S.goOn T).menu.law ((i, f) : S.menu.Opt × ∀ y, (T y).menu.Opt) z
        * (-(ζ * r / Real.log 2) * (S.goOn T).delay z)
      = ∑ y, S.menu.law i y * (-(ζ * r / Real.log 2) * S.delay y)
        + ∑ y, S.menu.law i y
          * ∑ z, (T y).menu.law (f y) z * (-(ζ * r / Real.log 2) * (T y).delay z) := by
    have e : ∑ z, (S.goOn T).menu.law ((i, f) : S.menu.Opt × ∀ y, (T y).menu.Opt) z
        * (-(ζ * r / Real.log 2) * (S.goOn T).delay z) = ∑ y, ∑ z, S.menu.law i y
          * (T y).menu.law (f y) z * (-(ζ * r / Real.log 2) * (S.delay y + (T y).delay z)) :=
      Fintype.sum_sigma _
    rw [e, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h3 := ((hT y).menu (f y)).2
    calc _ = S.menu.law i y * (-(ζ * r / Real.log 2) * S.delay y)
            * ∑ z, (T y).menu.law (f y) z
          + S.menu.law i y
            * ∑ z, (T y).menu.law (f y) z * (-(ζ * r / Real.log 2) * (T y).delay z) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
      _ = _ := by rw [h3, mul_one]
  refine (congrArg₂ (· + ·) (congrArg ((ζ - 1) * ·) h1) h2).trans ?_
  have h4 : ∑ y, S.menu.law i y * planWorth ζ r (T y) (f y)
      = (ζ - 1) * ∑ y, S.menu.law i y * relEnt ((T y).menu.law (f y)) (T y).vol
        + ∑ y, S.menu.law i y
          * ∑ z, (T y).menu.law (f y) z * (-(ζ * r / Real.log 2) * (T y).delay z) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by unfold planWorth; ring
  rw [h4]
  unfold planWorth
  ring

/-- **the regularised version for a situation after each of whose outcomes another one follows**:
the greatest sum of the information on the first outcome, the worth of the first plan, and the mean
of the value after it.

* `hS`, `hT`: `S.Ok`; `∀ (y : S.Out), (T y).Ok`
* `ζ`, `r`: the two numbers of the metric, any reals
* `S`: the first situation (implicit), with `hS`: its laws
* `T`: the situation after each outcome (implicit), with `hT`: their laws

The result is the equation. -/
theorem regKlyubin_goOn (ζ r : ℝ) {S : Situation} {T : S.Out → Situation} (hS : S.Ok)
    (hT : ∀ y, (T y).Ok) : regKlyubin ζ r (S.goOn T) = planCapacity S.menu fun i =>
      planWorth ζ r S i + ∑ y, S.menu.law i y * regKlyubin ζ r (T y) := by
  classical
  have hL := (hS.goOn hT).menu
  have split : ∀ (i : S.menu.Opt) (f : ∀ y, (T y).menu.Opt) (Q : (Σ y, (T y).Out) → ℝ),
      relEnt ((S.goOn T).menu.law ((i, f) : S.menu.Opt × ∀ y, (T y).menu.Opt)) Q
        = ∑ y, relEnt (fun z => S.menu.law i y * (T y).menu.law (f y) z) fun z => Q ⟨y, z⟩ :=
    fun i f Q => Fintype.sum_sigma _
  apply le_antisymm
  · obtain ⟨q, hq, hc, hb⟩ := exists_planCenter hS.menu fun i =>
      planWorth ζ r S i + ∑ y, S.menu.law i y * regKlyubin ζ r (T y)
    choose q' hq' hc' hb' using fun y => exists_planCenter (hT y).menu (planWorth ζ r (T y))
    refine planCapacity_le hL (q := fun z => q z.1 * q' z.1 z.2)
      ⟨fun z => mul_nonneg (hq.1 _) ((hq' _).1 _), ?_⟩ ?_ ?_
    · refine (Fintype.sum_sigma _).trans ?_
      simp only [← Finset.mul_sum, (hq' _).2, mul_one, hq.2]
    · rintro ⟨i, f⟩ ⟨y, z⟩ h
      show S.menu.law i y * (T y).menu.law (f y) z = 0
      rcases mul_eq_zero.1 h with h | h
      · rw [hc i y h, zero_mul]
      · rw [hc' y (f y) z h, mul_zero]
    · rintro ⟨i, f⟩
      refine (add_le_add (split i f _).le (planWorth_goOn ζ r hS hT i f).le).trans ?_
      have h1 : ∀ y, relEnt (fun z => S.menu.law i y * (T y).menu.law (f y) z)
            (fun z => q y * q' y z) + S.menu.law i y * planWorth ζ r (T y) (f y)
          ≤ S.menu.law i y * Real.logb 2 (S.menu.law i y / q y)
            + S.menu.law i y * regKlyubin ζ r (T y) := fun y => by
        rw [relEnt_scale ((hT y).menu (f y)).2 (fun _ => hc' y (f y)) (hc i y), mul_add,
          add_assoc, ← mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb' y (f y)) ((hS.menu i).1 y))
      have h2 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h1 y
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
      have h3 : ∑ y, S.menu.law i y * Real.logb 2 (S.menu.law i y / q y)
          + (planWorth ζ r S i + ∑ y, S.menu.law i y * regKlyubin ζ r (T y)) ≤ _ := hb i
      show ∑ y, relEnt (fun z => S.menu.law i y * (T y).menu.law (f y) z)
        (fun z => q y * q' y z) + _ ≤ _
      linarith
  · obtain ⟨Q, hQ, hc, hb⟩ := exists_planCenter hL (planWorth ζ r (S.goOn T))
    choose f hf using fun y => exists_part_worth (hT y).menu (planWorth ζ r (T y))
      (q := fun z => Q ⟨y, z⟩) fun z => hQ.1 _
    have cT : ∀ i y, S.menu.law i y ≠ 0 → ∀ j, Covers (fun z => Q ⟨y, z⟩) ((T y).menu.law j) :=
      fun i y hy j z hz => by
        have h := hc ((i, Function.update f y j) : S.menu.Opt × ∀ y, (T y).menu.Opt) ⟨y, z⟩ hz
        have e : (S.goOn T).menu.law ((i, Function.update f y j) :
            S.menu.Opt × ∀ y, (T y).menu.Opt) ⟨y, z⟩ = S.menu.law i y * (T y).menu.law j z := by
          show S.menu.law i y * (T y).menu.law (Function.update f y j y) z = _
          rw [Function.update_self]
        exact (mul_eq_zero.1 (e.symm.trans h)).resolve_left hy
    have cS : ∀ i, Covers (fun y => ∑ z, Q ⟨y, z⟩) (S.menu.law i) := fun i y hy =>
      by_contra fun h => (mass_pos (hT y).menu (fun z => hQ.1 _) (cT i y h)).ne' hy
    refine planCapacity_le hS.menu (q := fun y => ∑ z, Q ⟨y, z⟩)
      ⟨fun y => Finset.sum_nonneg fun z _ => hQ.1 _, (Fintype.sum_sigma Q).symm.trans hQ.2⟩ cS
      fun i => ?_
    have h1 := (add_le_add (split i f Q).ge (planWorth_goOn ζ r hS hT i f).ge).trans
      (hb ((i, f) : S.menu.Opt × ∀ y, (T y).menu.Opt))
    have h2 : ∑ y, S.menu.law i y * (Real.logb 2 (S.menu.law i y / ∑ z, Q ⟨y, z⟩)
          + regKlyubin ζ r (T y))
        ≤ ∑ y, (relEnt (fun z => S.menu.law i y * (T y).menu.law (f y) z) (fun z => Q ⟨y, z⟩)
          + S.menu.law i y * planWorth ζ r (T y) (f y)) :=
      Finset.sum_le_sum fun y _ => hf y _ ((hS.menu i).1 y) (cT i y)
    simp only [mul_add, Finset.sum_add_distrib] at h2
    have h3 : relEnt (S.menu.law i) (fun y => ∑ z, Q ⟨y, z⟩)
      = ∑ y, S.menu.law i y * Real.logb 2 (S.menu.law i y / ∑ z, Q ⟨y, z⟩) := rfl
    rw [h3]
    have h4 : planCapacity (S.goOn T).menu (planWorth ζ r (S.goOn T))
      = regKlyubin ζ r (S.goOn T) := rfl
    rw [h4] at h1
    linarith

/-- **Klyubin's empowerment for a situation after each of whose outcomes another one follows.**

* `hS`, `hT`: `S.Ok`; `∀ (y : S.Out), (T y).Ok`
* `S`: the first situation (implicit), with `hS`: its laws
* `T`: the situation after each outcome (implicit), with `hT`: their laws

The result is the equation. -/
theorem klyubin_goOn {S : Situation} {T : S.Out → Situation} (hS : S.Ok) (hT : ∀ y, (T y).Ok) :
    klyubin (S.goOn T)
      = planCapacity S.menu fun i => ∑ y, S.menu.law i y * klyubin (T y) := by
  have h : ∀ i, planWorth 1 0 S i = 0 := fun i => by simp [planWorth]
  rw [← regKlyubin_one, regKlyubin_goOn 1 0 hS hT]
  simp only [h, zero_add, regKlyubin_one]

/-! ### Outcomes that tell the plan -/

/-- **the outcome tells the plan**: no outcome is possible under two different plans. (For example,
because the waypoint records the person's own act.)

* `Ω`: the outcomes (implicit)
* `M`: the menu

The result is a proposition. -/
def TellsPlan {Ω : Type} (M : Menu Ω) : Prop := ∀ i j y, M.law i y ≠ 0 → M.law j y ≠ 0 → i = j

omit [Fintype Ω] in
/-- if the outcome tells the plan, only one plan adds to its chance.

* `Ω`: the outcomes (implicit)
* `h`, `hy`: `GoalFree.TellsPlan M`; `M.law i y ≠ 0`
* `M`: the menu (implicit), with `h`: the outcome tells the plan
* `p`: the chances of the plans
* `i`, `y`: a plan and an outcome (implicit), with `hy`: the outcome is possible under the plan

The result is the equation. -/
theorem play_tells {M : Menu Ω} (h : TellsPlan M) (p : M.Opt → ℝ) {i : M.Opt} {y : Ω}
    (hy : M.law i y ≠ 0) : play M p y = p i * M.law i y :=
  Fintype.sum_eq_single i fun j hj => by
    by_cases h' : M.law j y = 0
    · rw [h', mul_zero]
    · exact absurd (h j i y h' hy) hj

omit [Fintype Ω] in
/-- if the outcome tells the plan, the best chances are the sums of the chances.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h`: `M.Ok`; `GoalFree.TellsPlan M`
* `M`: the menu (implicit), with `hM`: its laws are probability laws, `h`: the outcome tells the
  plan
* `y`: the outcome

The result is the equation. -/
theorem reach_tells {M : Menu Ω} [Fintype Ω] (hM : M.Ok) (h : TellsPlan M) (y : Ω) :
    M.reach y = ∑ i, M.law i y := by
  refine le_antisymm (Menu.reach_le fun i =>
    Finset.single_le_sum (f := fun i => M.law i y) (fun i _ => (hM i).1 y) (Finset.mem_univ i)) ?_
  by_cases h0 : ∃ i, M.law i y ≠ 0
  · obtain ⟨i, hi⟩ := h0
    rw [Fintype.sum_eq_single i fun j hj => by_contra fun h' => hj (h j i y h' hi)]
    exact M.le_reach y i
  · rw [Finset.sum_eq_zero fun i _ => by_contra fun h' => h0 ⟨i, h'⟩]
    exact Menu.reach_nonneg hM y

/-- if the outcome tells the plan, the information is the entropy of the law of the plan.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h`: `M.Ok`; `GoalFree.TellsPlan M`
* `M`: the menu (implicit), with `hM`: its laws are probability laws, `h`: the outcome tells the
  plan
* `p`: the chances of the plans

The result is the equation. -/
theorem info_tells {M : Menu Ω} (hM : M.Ok) (h : TellsPlan M) (p : M.Opt → ℝ) :
    info M p = ∑ i, p i * Real.logb 2 (1 / p i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i = 0
  · rw [hi, zero_mul, zero_mul]
  congr 1
  unfold relEnt
  refine (Finset.sum_congr rfl fun y _ => ?_).trans
    ((Finset.sum_mul _ _ (Real.logb 2 (1 / p i))).symm.trans (by rw [(hM i).2, one_mul]))
  by_cases hy : M.law i y = 0
  · rw [hy, zero_mul, zero_mul]
  · rw [play_tells h p hy, show M.law i y / (p i * M.law i y) = 1 / p i by field_simp]

/-- **if the outcome tells the plan, the capacity with a worth of plans is a sum over the plans**:
`2^C = ∑_a 2^(c_a)`.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h`: `M.Ok`; `GoalFree.TellsPlan M`
* `M`: the menu (implicit), with `hM`: its laws are probability laws, `h`: the outcome tells the
  plan
* `c`: the worth of each plan

The result is the equation. -/
theorem planCapacity_tells {M : Menu Ω} (hM : M.Ok) (h : TellsPlan M) (c : M.Opt → ℝ) :
    (2 : ℝ) ^ planCapacity M c = ∑ i, (2 : ℝ) ^ c i := by
  obtain ⟨i0⟩ := M.ne
  let Z : ℝ := ∑ i, (2 : ℝ) ^ c i
  have hZ : 0 < Z := Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos two_pos _)
    ⟨i0, Finset.mem_univ _⟩
  let r : M.Opt → ℝ := fun i => 2 ^ c i / Z
  have hr0 : ∀ i, 0 < r i := fun i => div_pos (Real.rpow_pos_of_pos two_pos _) hZ
  have hr : IsLaw r := ⟨fun i => (hr0 i).le, by
    show ∑ i, 2 ^ c i / Z = 1
    rw [← Finset.sum_div]
    exact div_self hZ.ne'⟩
  have key : ∀ p, IsLaw p → info M p + ∑ i, p i * c i = Real.logb 2 Z - relEnt p r := by
    intro p hp
    rw [info_tells hM h, ← Finset.sum_add_distrib, relEnt, eq_sub_iff_add_eq,
      ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((Finset.sum_mul _ p (Real.logb 2 Z)).symm.trans (by rw [hp.2, one_mul]))
    by_cases hi : p i = 0
    · rw [hi]; ring
    have h1 : Real.logb 2 (p i / r i) = Real.logb 2 (p i) - (c i - Real.logb 2 Z) := by
      rw [Real.logb_div hi (hr0 i).ne', Real.logb_div (Real.rpow_pos_of_pos two_pos _).ne' hZ.ne',
        Real.logb_rpow two_pos (by norm_num)]
    rw [h1, one_div, Real.logb_inv]
    ring
  have h1 : planCapacity M c = Real.logb 2 Z := by
    refine le_antisymm ?_ ?_
    · have := exists_law M
      refine ciSup_le fun p => ?_
      rw [key p.1 p.2]
      exact sub_le_self _ (relEnt_nonneg p.2 hr fun i hi => absurd hi (hr0 i).ne')
    · have h2 := le_planCapacity hM c hr
      rw [key r hr, relEnt_self, sub_zero] at h2
      exact h2
  rw [h1, Real.rpow_logb two_pos (by norm_num) hZ]

/-! ### Without chance the two metrics are the same -/

/-- **if every plan leads to one outcome for sure, the regularised version is `ζ` times the
individual power.**

* `hζ`, `hS`, `h`: `0 < ζ`; `S.Ok`; `S.menu.Certain`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate of time, any real
* `S`: the situation (implicit), with `hS`: its laws, `h`: nothing is random

The result is the equation. -/
theorem regKlyubin_eq_of_certain {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {S : Situation} (hS : S.Ok)
    (h : S.menu.Certain) : regKlyubin ζ r S = ζ * power ζ r S := by
  classical
  refine le_antisymm (regKlyubin_le hζ r hS) ?_
  obtain ⟨q, hq, hc, hb⟩ := exists_planCenter hS.menu (planWorth ζ r S)
  have key : ∀ y, S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * S.menu.reach y) ^ ζ
      ≤ 2 ^ regKlyubin ζ r S * q y := fun y => by
    by_cases h0 : S.menu.reach y = 0
    · rw [h0, mul_zero, Real.zero_rpow hζ.ne', mul_zero]
      exact mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (hq.1 y)
    obtain ⟨i, hi⟩ := S.menu.exists_reach y
    obtain ⟨z, hz⟩ := h i
    have h1 : ∀ x, x ≠ z → S.menu.law i x = 0 := fun x hx => by
      have h2 := Finset.add_sum_erase Finset.univ (S.menu.law i) (Finset.mem_univ z)
      rw [(hS.menu i).2, hz, add_eq_left] at h2
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => (hS.menu i).1 x).1 h2 x
        (Finset.mem_erase.2 ⟨hx, Finset.mem_univ x⟩)
    have hy : y = z := by_contra fun h3 => h0 (hi.trans (h1 y h3))
    subst hy
    have hq0 : 0 < q y := (hq.1 y).lt_of_ne fun h3 => one_ne_zero (hz.symm.trans (hc i y h3.symm))
    have e : ∀ u : S.Out → ℝ, relEnt (S.menu.law i) u = -Real.logb 2 (u y) := fun u => by
      rw [relEnt, Fintype.sum_eq_single y fun x hx => by rw [h1 x hx, zero_mul], hz, one_mul,
        one_div, Real.logb_inv]
    have h4 : relEnt (S.menu.law i) q + ((ζ - 1) * relEnt (S.menu.law i) S.vol
        + ∑ y, S.menu.law i y * (-(ζ * r / Real.log 2) * S.delay y)) ≤ regKlyubin ζ r S := hb i
    rw [e, e, Fintype.sum_eq_single y fun x hx => by rw [h1 x hx, zero_mul], hz, one_mul] at h4
    have hE : (0 : ℝ) < Real.exp (-(r * S.delay y)) := Real.exp_pos _
    have hV : 0 < S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * 1) ^ ζ := by
      have := hS.vol y
      positivity
    rw [hi, hz, ← Real.logb_le_logb one_lt_two hV
      (mul_pos (Real.rpow_pos_of_pos two_pos _) hq0),
      Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hq0.ne',
      Real.logb_rpow two_pos (by norm_num), mul_one,
      Real.logb_mul (Real.rpow_pos_of_pos (hS.vol y) _).ne' (Real.rpow_pos_of_pos hE _).ne',
      Real.logb_rpow_eq_mul_logb_of_pos (hS.vol y), Real.logb_rpow_eq_mul_logb_of_pos hE,
      show Real.logb 2 (Real.exp (-(r * S.delay y))) = -(r * S.delay y) / Real.log 2 by
        rw [Real.logb, Real.log_exp]]
    have h5 : ζ * (-(r * S.delay y) / Real.log 2) = -(ζ * r / Real.log 2) * S.delay y := by ring
    rw [h5]
    linarith
  have h7 : value ζ r S ≤ 2 ^ regKlyubin ζ r S := by
    refine (Finset.sum_le_sum fun y _ => key y).trans ?_
    rw [← Finset.mul_sum, hq.2, mul_one]
  rw [← two_rpow_power hζ r hS] at h7
  exact (Real.rpow_le_rpow_left_iff one_lt_two).1 h7

/-! ### Plays over several rounds, with "stop here" at every place -/

/-- **the regularised version of a play, from that of what follows the first round**: `2^E = 1 +
2^(…)`; the 1 is for "stop here".

* `[Fintype Y]`: `Y` is finite
* `hT`: `(Pool.Tree.round Y M w d next).Ok`
* `ζ`, `r`: the two numbers of the metric, any reals
* `Y`: the waypoints of the first round, finitely many (implicit)
* `M`, `w`, `d`: the menu of the round, the volumes and the times of the waypoints (implicit)
* `next`: how it goes on after each waypoint (implicit), with `hT`: the tree has its laws

The result is the equation. -/
theorem regKlyubin_round (ζ r : ℝ) {Y : Type} [Fintype Y] {M : Menu Y} {w d : Y → ℝ}
    {next : Y → Tree} (hT : (Tree.round Y M w d next).Ok) :
    (2 : ℝ) ^ regKlyubin ζ r (courses (Tree.round Y M w d next))
      = 1 + 2 ^ planCapacity M fun i => planWorth ζ r ⟨Y, M, w, d⟩ i
        + ∑ y, M.law i y * regKlyubin ζ r (courses (next y)) := by
  have hS : (⟨Y, M, w, d⟩ : Situation).Ok := ⟨hT.1, hT.2.1, hT.2.2.1⟩
  have hN : ∀ y, (courses (next y)).Ok := fun y => ok_courses (hT.2.2.2 y)
  have h0 : regKlyubin ζ r (sure 1 0) = 0 := regKlyubin_sureWorld ζ r
  show (2 : ℝ) ^ regKlyubin ζ r ((sure 1 0).choice ((⟨Y, M, w, d⟩ : Situation).goOn
    fun y => courses (next y))) = _
  rw [regKlyubin_choice ζ r _ _ (ok_sure one_pos le_rfl) (hS.goOn hN), regKlyubin_goOn ζ r hS hN,
    h0, Real.rpow_zero]

/-- **for every play the regularised version is at most `log₂` of the note's count.**

* `hζ`, `hT`: `0 < ζ`; `T.Ok`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate of time, any real
* `T`: the tree (implicit), with `hT`: it has its laws

The result is the inequality. -/
theorem regKlyubin_courses_le {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T : Tree} (hT : T.Ok) :
    regKlyubin ζ r (courses T) ≤ Real.logb 2 (T.count ζ r) := by
  have h := regKlyubin_le hζ r (ok_courses hT)
  rwa [power_courses ζ r hT, Tree.power, ← mul_assoc, mul_one_div, div_self hζ.ne', one_mul] at h

/-- in a play without chance each plan leads to one course for sure.

* `T`: the tree (implicit); the argument says that nothing is random in it

The result is the property. -/
theorem courses_certain : ∀ {T : Tree}, T.Sure → (courses T).menu.Certain
  | .stop, _ => fun _ => ⟨(), rfl⟩
  | @Tree.round Y _ M w d next, h => by
    rintro (i | ⟨i, f⟩)
    · exact ⟨Sum.inl (), rfl⟩
    · obtain ⟨y, hy⟩ := h.1 i
      obtain ⟨z, hz⟩ := courses_certain (h.2 y) (f y)
      refine ⟨Sum.inr ⟨y, z⟩, ?_⟩
      show M.law i y * (courses (next y)).menu.law (f y) z = 1
      rw [hy, hz, one_mul]

/-- **without chance the regularised version of a play is `log₂` of the note's count.**

* `hζ`, `hT`, `h`: `0 < ζ`; `T.Ok`; `T.Sure`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate of time, any real
* `T`: the tree (implicit), with `hT`: it has its laws, `h`: nothing is random in it

The result is the equation. -/
theorem regKlyubin_eq_of_sure {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T : Tree} (hT : T.Ok) (h : T.Sure) :
    regKlyubin ζ r (courses T) = Real.logb 2 (T.count ζ r) := by
  rw [regKlyubin_eq_of_certain hζ r (ok_courses hT) (courses_certain h), power_courses ζ r hT,
    Tree.power, ← mul_assoc, mul_one_div, div_self hζ.ne', one_mul]

/-- **in every round the waypoint tells the act.** This is so if the waypoints record the person's
own act.

The argument is the tree. The result is a proposition. -/
def TellsActs : Tree → Prop
  | .stop => True
  | @Tree.round _ _ M _ _ next => TellsPlan M ∧ ∀ y, TellsActs (next y)

/-- **the factor of a waypoint**: `(p/v)^(ζ−1) (e^(−r δ))^ζ`.

* `ζ`, `r`: the two numbers of the metric
* `p`: the chance of the waypoint under the act
* `v`: its volume
* `δ`: the time until it is reached

The result is a real. -/
noncomputable def wayGain (ζ r p v δ : ℝ) : ℝ := (p / v) ^ (ζ - 1) * expFactor r δ ^ ζ

/-- the factor of a possible waypoint is positive.

* `hp`, `hv`: `0 < p`; `0 < v`
* `ζ`, `r`: the two numbers
* `p`: the chance (implicit), with `hp`: positive
* `v`: the volume (implicit), with `hv`: positive
* `δ`: the time

The result is the inequality. -/
theorem wayGain_pos (ζ r : ℝ) {p v : ℝ} (hp : 0 < p) (hv : 0 < v) (δ : ℝ) :
    0 < wayGain ζ r p v δ :=
  mul_pos (Real.rpow_pos_of_pos (div_pos hp hv) _) (Real.rpow_pos_of_pos (Real.exp_pos _) _)

/-- **the count whose logarithm is the regularised version**, if every waypoint tells the act: 1 for
"stop here", and for each act the geometric mean, over the waypoints, of the factor of the waypoint
times the count after it.

* `ζ`, `r`: the two numbers of the metric
* the last argument is the tree

The result is a real. -/
noncomputable def bitsCount (ζ r : ℝ) : Tree → ℝ
  | .stop => 1
  | @Tree.round _ _ M w d next => 1 + ∑ i, (2 : ℝ) ^ (∑ y, M.law i y
      * Real.logb 2 (wayGain ζ r (M.law i y) (w y) (d y) * bitsCount ζ r (next y)))

/-- it is positive.

* `T`: an element of `Pool.Tree`
* `ζ`, `r`: the two numbers
* the last argument is the tree

The result is the inequality. -/
theorem bitsCount_pos (ζ r : ℝ) : ∀ T : Tree, 0 < bitsCount ζ r T
  | .stop => one_pos
  | @Tree.round _ _ M w d next => add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun (i : M.Opt) _ => (Real.rpow_pos_of_pos two_pos (∑ y, M.law i y
        * Real.logb 2 (wayGain ζ r (M.law i y) (w y) (d y) * bitsCount ζ r (next y)))).le)

/-- the worth of an act and the mean logarithm of what follows it, as one mean logarithm.

* `hS`, `hN`: `S.Ok`; `∀ (y : S.Out), 0 < N y`
* `ζ`, `r`: the two numbers of the metric
* `S`: the situation of the round (implicit), with `hS`: its laws
* `N`: the count after each waypoint (implicit), with `hN`: positive
* `i`: the act

The result is the equation. -/
theorem planWorth_add_mean (ζ r : ℝ) {S : Situation} (hS : S.Ok) {N : S.Out → ℝ}
    (hN : ∀ y, 0 < N y) (i : S.menu.Opt) :
    planWorth ζ r S i + ∑ y, S.menu.law i y * Real.logb 2 (N y) = ∑ y, S.menu.law i y
      * Real.logb 2 (wayGain ζ r (S.menu.law i y) (S.vol y) (S.delay y) * N y) := by
  unfold planWorth
  rw [relEnt, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases (hS.menu i).1 y |>.eq_or_lt with h | h
  · rw [← h]; ring
  have hp := div_pos h (hS.vol y)
  have hE : (0 : ℝ) < Real.exp (-(r * S.delay y)) := Real.exp_pos _
  rw [Real.logb_mul (wayGain_pos ζ r h (hS.vol y) _).ne' (hN y).ne', wayGain, expFactor,
    Real.logb_mul (Real.rpow_pos_of_pos hp _).ne' (Real.rpow_pos_of_pos hE _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos hp, Real.logb_rpow_eq_mul_logb_of_pos hE,
    show Real.logb 2 (Real.exp (-(r * S.delay y))) = -(r * S.delay y) / Real.log 2 by
      rw [Real.logb, Real.log_exp]]
  ring

/-- **if every waypoint tells the act, the regularised version of a play is the logarithm of a
count** with the recursion `N = 1 + ∑_a 2^(∑_y P(y|a) log₂ (g_ay N_y))`.

* `ζ`, `r`: the two numbers of the metric, any reals
* `T`: the tree (implicit); the next argument says that it has its laws, the last that every
  waypoint tells the act

The result is the equation. -/
theorem regKlyubin_courses (ζ r : ℝ) : ∀ {T : Tree}, T.Ok → TellsActs T →
    regKlyubin ζ r (courses T) = Real.logb 2 (bitsCount ζ r T)
  | .stop, _, _ => by
    show regKlyubin ζ r (sure 1 0) = Real.logb 2 1
    rw [Real.logb_one]
    exact regKlyubin_sureWorld ζ r
  | @Tree.round Y _ M w d next, hT, h => by
    have hS : (⟨Y, M, w, d⟩ : Situation).Ok := ⟨hT.1, hT.2.1, hT.2.2.1⟩
    have h1 := regKlyubin_round ζ r hT
    have h2 : ∀ i : M.Opt, planWorth ζ r ⟨Y, M, w, d⟩ i
        + ∑ y, M.law i y * regKlyubin ζ r (courses (next y)) = ∑ y, M.law i y
          * Real.logb 2 (wayGain ζ r (M.law i y) (w y) (d y) * bitsCount ζ r (next y)) :=
        fun i => by
      rw [← planWorth_add_mean ζ r hS (fun y => bitsCount_pos ζ r (next y)) i]
      exact congrArg _ (Finset.sum_congr rfl fun y _ => by
        rw [regKlyubin_courses ζ r (hT.2.2.2 y) (h.2 y)])
    rw [planCapacity_tells hT.1 h.1, Finset.sum_congr rfl fun i _ => by rw [h2 i]] at h1
    rw [← Real.logb_rpow (b := 2) (x := regKlyubin ζ r _) two_pos (by norm_num), h1]
    rfl

/-- **the note's count, if the waypoint tells the act**: `V = 1 + ∑_a ∑_y P(y|a) (g_ay V_y)`, the
arithmetic mean, over the waypoints, of the same factor times the count after the waypoint.

* `[Fintype Y]`: `Y` is finite
* `hζ`, `hT`, `h`: `0 < ζ`; `(Pool.Tree.round Y M w d next).Ok`; `GoalFree.TellsPlan M`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate of time, any real
* `Y`: the waypoints of the first round, finitely many (implicit)
* `M`, `w`, `d`: the menu of the round, the volumes and the times of the waypoints (implicit)
* `next`: how it goes on after each waypoint (implicit), with `hT`: the tree has its laws, `h`: the
  waypoint tells the act

The result is the equation. -/
theorem count_tells {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {Y : Type} [Fintype Y] {M : Menu Y} {w d : Y → ℝ}
    {next : Y → Tree} (hT : (Tree.round Y M w d next).Ok) (h : TellsPlan M) :
    (Tree.round Y M w d next).count ζ r = 1 + ∑ i, ∑ y, M.law i y
      * (wayGain ζ r (M.law i y) (w y) (d y) * (next y).count ζ r) := by
  rw [Finset.sum_comm]
  refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_)
  by_cases h0 : ∃ i, M.law i y ≠ 0
  · obtain ⟨i, hi⟩ := h0
    have h1 : ∀ j, j ≠ i → M.law j y = 0 := fun j hj => by_contra fun h' => hj (h j i y h' hi)
    have hp : 0 < M.law i y := ((hT.1 i).1 y).lt_of_ne hi.symm
    have hw := hT.2.1 y
    have hE : 0 < expFactor r (d y) := Real.exp_pos _
    rw [reach_tells hT.1 h y, Fintype.sum_eq_single i h1,
      Fintype.sum_eq_single i fun j hj => by rw [h1 j hj, zero_mul], wayGain,
      Real.mul_rpow hE.le hp.le, Real.div_rpow hp.le hw.le, Real.rpow_sub_one hp.ne',
      show 1 - ζ = -(ζ - 1) by ring, Real.rpow_neg hw.le]
    field_simp
  · have h1 : ∀ i, M.law i y = 0 := fun i => by_contra fun h' => h0 ⟨i, h'⟩
    rw [reach_tells hT.1 h y, Finset.sum_eq_zero fun i _ => h1 i,
      Finset.sum_eq_zero fun i _ => by rw [h1 i, zero_mul], mul_zero, Real.zero_rpow hζ.ne',
      mul_zero, zero_mul]

/-- **the count for the regularised version is at most the note's count.**

* `hζ`, `hT`, `h`: `0 < ζ`; `T.Ok`; `GoalFree.TellsActs T`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the rate of time, any real
* `T`: the tree (implicit), with `hT`: it has its laws, `h`: every waypoint tells the act

The result is the inequality. -/
theorem bitsCount_le {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T : Tree} (hT : T.Ok) (h : TellsActs T) :
    bitsCount ζ r T ≤ T.count ζ r := by
  have h1 := regKlyubin_courses_le hζ r hT
  rw [regKlyubin_courses ζ r hT h] at h1
  exact (Real.logb_le_logb one_lt_two (bitsCount_pos ζ r T) (Tree.count_pos ζ r hT)).1 h1

/-! ### Klyubin's own version -/

/-- **Klyubin's empowerment is at most `log₂` of the sum of the best chances**, the metric `power 1
0`.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem klyubin_le_power {S : Situation} (hS : S.Ok) : klyubin S ≤ power 1 0 S := by
  have h := regKlyubin_le one_pos 0 hS
  rwa [regKlyubin_one, one_mul] at h

/-- **if every waypoint tells the act, Klyubin's empowerment of a play is the logarithm of a count**
with the recursion `N = 1 + ∑_a 2^(∑_y P(y|a) log₂ N_y)`.

* `hT`, `h`: `T.Ok`; `GoalFree.TellsActs T`
* `T`: the tree (implicit), with `hT`: it has its laws, `h`: every waypoint tells the act

The result is the equation. -/
theorem klyubin_courses {T : Tree} (hT : T.Ok) (h : TellsActs T) :
    klyubin (courses T) = Real.logb 2 (bitsCount 1 0 T) := by
  rw [← regKlyubin_one, regKlyubin_courses 1 0 hT h]

/-! ### A discount for each round -/

/-- **the recursion with a discount for each round, without "stop here"**: 0 at the end; before it
the greatest sum, over all ways to draw the act at random, of the information between act and
waypoint, the mean worth of the act, and `γ` times the mean value after the waypoint. With volumes 1
and times 0 the worth of an act is minus `ζ − 1` times the entropy of the waypoint given the act
(`planWorth_unit`).

* `ζ`, `r`: the two numbers of the metric
* `γ`: the discount for each round
* the last argument is the tree

The result is a real, in bits. -/
noncomputable def roundsCapacity (ζ r γ : ℝ) : Tree → ℝ
  | .stop => 0
  | @Tree.round Y _ M w d next => planCapacity M fun i => planWorth ζ r ⟨Y, M, w, d⟩ i
      + γ * ∑ y, M.law i y * roundsCapacity ζ r γ (next y)

/-- with volumes 1 and times 0 the worth of a plan is minus `ζ − 1` times its entropy.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `ζ`, `r`: the two numbers of the metric
* `M`: the menu
* `i`: the plan

The result is the equation. -/
theorem planWorth_unit (ζ r : ℝ) (M : Menu Ω) (i : M.Opt) :
    planWorth ζ r ⟨Ω, M, fun _ => 1, fun _ => 0⟩ i = -((ζ - 1) * bitsEntropy (M.law i)) := by
  simp only [planWorth, relEnt, bitsEntropy, div_one, mul_zero, Finset.sum_const_zero, add_zero,
    mul_neg, neg_neg]

/-- **for every discount between 0 and 1 the recursion is at most `log₂` of the note's count**, for
every number of rounds and every `ζ ≥ 0`.

* `T`: an element of `Pool.Tree`
* `hζ`, `h0`, `h1`: `0 ≤ ζ`; `0 ≤ γ`; `γ ≤ 1`
* `ζ`: the exponent (implicit), with `hζ`: not negative
* `r`: the rate of time, any real
* `γ`: the discount (implicit), with `h0`: not negative, `h1`: at most 1
* the last argument says that the tree (implicit) has its laws

The result is the inequality. -/
theorem roundsCapacity_le {ζ : ℝ} (hζ : 0 ≤ ζ) (r : ℝ) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) :
    ∀ {T : Tree}, T.Ok → roundsCapacity ζ r γ T ≤ Real.logb 2 (T.count ζ r)
  | .stop, _ => by
    show (0 : ℝ) ≤ Real.logb 2 1
    rw [Real.logb_one]
  | @Tree.round Y _ M w d next, hT => by
    have hN : ∀ y, 1 ≤ (next y).count ζ r := fun y => Tree.one_le_count ζ r (hT.2.2.2 y)
    have h2 : ∀ y, γ * roundsCapacity ζ r γ (next y) ≤ Real.logb 2 ((next y).count ζ r) :=
      fun y => (mul_le_mul_of_nonneg_left (roundsCapacity_le hζ r h0 h1 (hT.2.2.2 y)) h0).trans
        (mul_le_of_le_one_left (Real.logb_nonneg one_lt_two (hN y)) h1)
    have h3 := planCapacity_le_logb hT.1 hT.2.1 hζ fun y =>
      -(ζ * r / Real.log 2) * d y + γ * roundsCapacity ζ r γ (next y)
    have h4 : roundsCapacity ζ r γ (Tree.round Y M w d next) = planCapacity M fun i =>
        (ζ - 1) * relEnt (M.law i) w + ∑ y, M.law i y
          * (-(ζ * r / Real.log 2) * d y + γ * roundsCapacity ζ r γ (next y)) := by
      refine congrArg (planCapacity M) (funext fun i => ?_)
      show (ζ - 1) * relEnt (M.law i) w + ∑ y, M.law i y * (-(ζ * r / Real.log 2) * d y)
        + γ * ∑ y, M.law i y * roundsCapacity ζ r γ (next y) = _
      rw [Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun y _ => by ring)
    rw [h4]
    refine h3.trans (Real.logb_le_logb_of_le one_lt_two ?_ ?_)
    · obtain ⟨i, y, hy⟩ := exists_reached hT.1
      refine Finset.sum_pos' (fun y _ => mul_nonneg (mul_nonneg
        (Real.rpow_pos_of_pos (hT.2.1 y) _).le (Real.rpow_nonneg (Menu.reach_nonneg hT.1 y) _))
        (Real.rpow_pos_of_pos two_pos _).le) ⟨y, Finset.mem_univ y, mul_pos (mul_pos
          (Real.rpow_pos_of_pos (hT.2.1 y) _)
          (Real.rpow_pos_of_pos (hy.trans_le (M.le_reach y i)) _))
          (Real.rpow_pos_of_pos two_pos _)⟩
    · refine le_trans (Finset.sum_le_sum fun y _ => ?_) (le_add_of_nonneg_left zero_le_one)
      have hE : 0 < expFactor r (d y) := Real.exp_pos _
      have h5 : (2 : ℝ) ^ (-(ζ * r / Real.log 2) * d y) = expFactor r (d y) ^ ζ := by
        rw [expFactor, ← Real.exp_mul, Real.rpow_def_of_pos two_pos]
        congr 1
        have := log_two_pos.ne'
        field_simp
      rw [Real.rpow_add two_pos, h5, Real.mul_rpow hE.le (Menu.reach_nonneg hT.1 y)]
      have h6 : (2 : ℝ) ^ (γ * roundsCapacity ζ r γ (next y)) ≤ (next y).count ζ r :=
        (Real.le_logb_iff_rpow_le one_lt_two (one_pos.trans_le (hN y))).1 (h2 y)
      calc w y ^ (1 - ζ) * M.reach y ^ ζ
            * (expFactor r (d y) ^ ζ * 2 ^ (γ * roundsCapacity ζ r γ (next y)))
          = w y ^ (1 - ζ) * (expFactor r (d y) ^ ζ * M.reach y ^ ζ)
            * 2 ^ (γ * roundsCapacity ζ r γ (next y)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (mul_nonneg (Real.rpow_pos_of_pos (hT.2.1 y) _).le
            (mul_nonneg (Real.rpow_pos_of_pos hE _).le
              (Real.rpow_nonneg (Menu.reach_nonneg hT.1 y) _)))

/-- **the situation of a play that the person does not stop**: an outcome is a whole course to the
end.

The argument is the tree. The result is a situation. -/
noncomputable def untilEnd : Tree → Situation
  | .stop => sure 1 0
  | @Tree.round Y _ M w d next => (⟨Y, M, w, d⟩ : Situation).goOn fun y => untilEnd (next y)

/-- it is a situation with its laws.

* `T`: the tree (implicit); the argument says that it has its laws

The result is the property. -/
theorem ok_untilEnd : ∀ {T : Tree}, T.Ok → (untilEnd T).Ok
  | .stop, _ => ok_sure one_pos le_rfl
  | @Tree.round Y _ M w d _, h => Situation.Ok.goOn (S := ⟨Y, M, w, d⟩) ⟨h.1, h.2.1, h.2.2.1⟩
      fun y => ok_untilEnd (h.2.2.2 y)

/-- **without discount the recursion is the regularised version of whole courses**: it is the same
whether the act is drawn at random round by round or a plan for the whole play at the beginning.

* `T`: an element of `Pool.Tree`
* `ζ`, `r`: the two numbers of the metric, any reals
* the last argument says that the tree (implicit) has its laws

The result is the equation. -/
theorem roundsCapacity_one (ζ r : ℝ) : ∀ {T : Tree}, T.Ok →
    roundsCapacity ζ r 1 T = regKlyubin ζ r (untilEnd T)
  | .stop, _ => (regKlyubin_sureWorld ζ r).symm
  | @Tree.round Y _ M w d next, hT => by
    have hS : (⟨Y, M, w, d⟩ : Situation).Ok := ⟨hT.1, hT.2.1, hT.2.2.1⟩
    refine Eq.trans ?_ (regKlyubin_goOn ζ r hS fun y => ok_untilEnd (hT.2.2.2 y)).symm
    refine congrArg (planCapacity M) (funext fun i => congrArg _ ?_)
    rw [one_mul]
    exact Finset.sum_congr rfl fun y _ => by rw [roundsCapacity_one ζ r (hT.2.2.2 y)]

end GoalFree

end SafeAgents
