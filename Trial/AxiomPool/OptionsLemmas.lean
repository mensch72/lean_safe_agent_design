import Trial.AxiomPool.Others
import Trial.AxiomPool.Trees

/-!
# The pool of axioms: freedom of choice, lemmas (trial, for review)

What the files `Options*.lean` share: sure outcomes and the greatest probability of an outcome under
each operation on menus, goals that contain to stay, and three other metrics that some axioms
exclude.

* `options_eq_goalwise`: a menu that is no worse for any goal has equal power only if it is equally
  good for each goal. Most verdicts on redundant options rest on it.
* `optionCount`, `lawCount`, `blind`: the number of options, the number of different options, and a
  metric for a human who takes each option with the same probability whatever the goal.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `sureOf`, `Goals.Stays`, `optionCount`, `lawCount`, `blind`.
-/

namespace SafeAgents

namespace Pool

variable {Ω : Type}

/-! ### Sure outcomes, and the greatest probability of an outcome -/

open Classical in
/-- **the law of a sure outcome.**

* `Ω`: the outcomes (implicit)
* `y`: the outcome that comes for sure

The result is a law on the outcomes: 1 at `y`, else 0. -/
noncomputable def sureOf (y : Ω) : Ω → ℝ := fun ω => if ω = y then 1 else 0

/-- the sure outcome has the probability 1.

* `Ω`: the outcomes (implicit)
* `y`: the outcome

The result is the equation. -/
theorem sureOf_self (y : Ω) : sureOf y y = 1 := ite_eq_left rfl

/-- another outcome has the probability 0.

* `Ω`: the outcomes (implicit)
* `z`: an outcome (implicit)
* `h`: `z ≠ y`
* `y`: the sure outcome, `z`: another one, with `h`: they differ

The result is the equation. -/
theorem sureOf_ne {y z : Ω} (h : z ≠ y) : sureOf y z = 0 := ite_eq_right h

/-- without a choice the greatest probability is the probability.

* `Ω`: the outcomes (implicit)
* `p`: the law of the outcome
* `y`: the outcome

The result is the equation. -/
theorem reach_single (p : Ω → ℝ) (y : Ω) : (Menu.single p).reach y = p y :=
  le_antisymm (Menu.reach_le fun _ => le_rfl) ((Menu.single p).le_reach y ())

/-- the greatest probability after one more option.

* `Ω`: the outcomes (implicit)
* `M`: the menu
* `p`: the law of the new option
* `y`: the outcome

The result is the equation. -/
theorem reach_add (M : Menu Ω) (p : Ω → ℝ) (y : Ω) : (M.add p).reach y = max (M.reach y) (p y) := by
  refine le_antisymm (Menu.reach_le fun i => ?_) (max_le (Menu.reach_le fun i => ?_) ?_)
  · cases i with
    | none => exact le_max_right _ _
    | some i => exact (M.le_reach y i).trans (le_max_left _ _)
  · exact (M.add p).le_reach y (some i)
  · exact (M.add p).le_reach y none

variable [Fintype Ω]

/-- the mean of a goal at a sure outcome.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `y`: the outcome
* `u`: the goal

The result is the equation. -/
theorem sum_sureOf (y : Ω) (u : Ω → ℝ) : ∑ ω, sureOf y ω * u ω = u y := by
  classical
  simp [sureOf]

/-- a sure outcome is a probability law.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `y`: the outcome

The result is the property, for the menu with this one option. -/
theorem ok_sureOf (y : Ω) : (Menu.single (sureOf y)).Ok :=
  Menu.ok_single (fun ω => by unfold sureOf; split_ifs <;> norm_num)
    (by simpa using sum_sureOf y fun _ => (1 : ℝ))

/-- the greatest probability of an outcome is the capability for the goal to reach it.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `M`: the menu
* `y`: the outcome

The result is the equation. -/
theorem reach_eq_best (M : Menu Ω) (y : Ω) : M.reach y = M.best (sureOf y) := by
  classical
  have h := M.best_point zero_le_one y
  rw [one_mul] at h
  rw [← h]
  exact congrArg M.best (funext fun ω => by simp only [sureOf])

/-- the greatest probability for the options of two menus.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `M`, `L`: the menus
* `y`: the outcome

The result is the equation. -/
theorem reach_or (M L : Menu Ω) (y : Ω) : (M.or L).reach y = max (M.reach y) (L.reach y) := by
  rw [reach_eq_best, reach_eq_best, reach_eq_best, Menu.best_or]

/-- the greatest probability if chance decides which menu comes and the human sees it.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `h0`, `h1`: `0 ≤ c`; `c ≤ 1`
* `c`: the probability of the first menu, with `h0`, `h1`: between 0 and 1
* `M`, `L`: the menus
* `y`: the outcome

The result is the equation. -/
theorem reach_mix {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (M L : Menu Ω) (y : Ω) :
    (Menu.mix c M L).reach y = c * M.reach y + (1 - c) * L.reach y := by
  rw [reach_eq_best, reach_eq_best, reach_eq_best, Menu.best_mix h0 h1]

/-- of two different laws the second gives some outcome a greater probability.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hp`, `hq`, `h`: `(Pool.Menu.single p).Ok`; `(Pool.Menu.single q).Ok`; `p ≠ q`
* `p`, `q`: the laws, with `hp`, `hq`: they are probability laws, and `h`: they differ

The result is the existence of the outcome. -/
theorem exists_lt_law {p q : Ω → ℝ} (hp : (Menu.single p).Ok) (hq : (Menu.single q).Ok)
    (h : p ≠ q) : ∃ y, p y < q y := by
  by_contra hn
  simp only [not_exists, not_lt] at hn
  exact h (funext fun y => ((Finset.sum_eq_sum_iff_of_le fun y _ => hn y).1
    (((hq ()).2).trans ((hp ()).2).symm) y (Finset.mem_univ y)).symm)

/-- a law between two laws is a probability law.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hp`, `hq`, `h0`, `h1`: `(Pool.Menu.single p).Ok`; `(Pool.Menu.single q).Ok`; `0 ≤ c`; `c ≤ 1`
* `p`, `q`: the laws, with `hp`, `hq`: they are probability laws
* `c`: the weight of the first, with `h0`, `h1`: between 0 and 1

The result is the property. -/
theorem ok_between {p q : Ω → ℝ} (hp : (Menu.single p).Ok) (hq : (Menu.single q).Ok) {c : ℝ}
    (h0 : 0 ≤ c) (h1 : c ≤ 1) : (Menu.single fun ω => c * p ω + (1 - c) * q ω).Ok := by
  have hp1 : ∑ ω, p ω = 1 := (hp ()).2
  have hq1 : ∑ ω, q ω = 1 := (hq ()).2
  exact Menu.ok_single (fun ω => add_nonneg (mul_nonneg h0 ((hp ()).1 ω))
    (mul_nonneg (sub_nonneg.2 h1) ((hq ()).1 ω))) (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hq1]; ring)

/-- a menu with one more option that is a probability law is in order.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`: `M.Ok`; `(Pool.Menu.single p).Ok`
* `M`: the menu, with `hM`: its options are probability laws
* `p`: the new option, with `hp`: it is a probability law

The result is the property. -/
theorem ok_add {M : Menu Ω} (hM : M.Ok) {p : Ω → ℝ} (hp : (Menu.single p).Ok) : (M.add p).Ok :=
  hM.add (hp ()).1 (hp ()).2

/-! ### Goals that contain to stay -/

omit [Fintype Ω] in
/-- **to stay is one of the goals**: some goal is attained in any case. In the published note this
is the empty itinerary; it keeps the count positive.

* `Ω`: the outcomes (implicit)
* `G`: the goals

The result is a proposition. -/
def Goals.Stays (G : Goals Ω) : Prop := ∃ g, ∀ ω, G.util g ω = 1

/-- the goals of the note after one round contain to stay.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `w`, `t`: the volumes and the discount factors of the waypoints

The result is the property. -/
theorem options_stays_step (w t : Ω → ℝ) : (stepGoals w t).Stays := ⟨none, fun _ => rfl⟩

/-- the goals of the note on a tree contain to stay.

* `r`: the discount rate
* `T`: the tree

The result is the property. -/
theorem options_stays_itins (r : ℝ) (T : Tree) : (T.itins r).Stays := by
  cases T with
  | stop => exact ⟨(), fun _ => rfl⟩
  | round Y M w d next => exact ⟨none, fun _ => rfl⟩

/-- the count is positive if to stay is one of the goals.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hG`, `hS`, `hM`: `G.Ok`; `G.Stays`; `M.Ok`
* `ζ`: the exponent
* `G`: the goals, with `hG`: positive volumes, degrees in [0, 1], and `hS`: to stay is one of them
* `M`: the menu, with `hM`: its options are probability laws

The result is the inequality. -/
theorem options_count_pos (ζ : ℝ) {G : Goals Ω} (hG : G.Ok) (hS : G.Stays) {M : Menu Ω}
    (hM : M.Ok) : 0 < goalCount ζ G M := by
  obtain ⟨g, hg⟩ := hS
  refine Finset.sum_pos' (fun k _ => mul_nonneg (Real.rpow_nonneg (hG.1 k).le _)
    (Real.rpow_nonneg (Menu.best_nonneg hM fun ω => (hG.2 k ω).1) _)) ⟨g, Finset.mem_univ g, ?_⟩
  have h : G.util g = fun _ => 1 := funext hg
  rw [h, Menu.best_const hM, Real.one_rpow, mul_one]
  exact Real.rpow_pos_of_pos (hG.1 g) _

/-- power ranks menus as the count does.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hS`, `hM`: `0 < ζ`; `G.Ok`; `G.Stays`; `M.Ok`
* `hL`: `L.Ok`
* `ζ`: the exponent, with `hζ`: positive
* `G`: the goals, with `hG`, `hS`: a proper family that contains to stay
* `M`, `L`: the menus, with `hM`, `hL`: their options are probability laws

The result is the equivalence. -/
theorem options_le_iff {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) (hS : G.Stays) {M L : Menu Ω}
    (hM : M.Ok) (hL : L.Ok) :
    goalPower ζ G M ≤ goalPower ζ G L ↔ goalCount ζ G M ≤ goalCount ζ G L :=
  goalPower_le_iff hζ (options_count_pos ζ hG hS hM) (options_count_pos ζ hG hS hL)

/-- two menus have equal power exactly if their counts are equal.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hS`, `hM`: `0 < ζ`; `G.Ok`; `G.Stays`; `M.Ok`
* `hL`: `L.Ok`
* `ζ`, `G`, `M`, `L`: as in `options_le_iff`

The result is the equivalence. -/
theorem options_eq_iff {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) (hS : G.Stays) {M L : Menu Ω}
    (hM : M.Ok) (hL : L.Ok) :
    goalPower ζ G M = goalPower ζ G L ↔ goalCount ζ G M = goalCount ζ G L := by
  rw [le_antisymm_iff, options_le_iff hζ hG hS hM hL, options_le_iff hζ hG hS hL hM,
    ← le_antisymm_iff]

/-- the strict form of `options_le_iff`.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hS`, `hM`: `0 < ζ`; `G.Ok`; `G.Stays`; `M.Ok`
* `hL`: `L.Ok`
* `ζ`, `G`, `M`, `L`: as in `options_le_iff`

The result is the equivalence. -/
theorem options_lt_iff {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) (hS : G.Stays) {M L : Menu Ω}
    (hM : M.Ok) (hL : L.Ok) :
    goalPower ζ G M < goalPower ζ G L ↔ goalCount ζ G M < goalCount ζ G L := by
  rw [← not_le, options_le_iff hζ hG hS hL hM, not_le]

/-- **a menu that is no worse for any goal has equal power only if it is equally good for each
goal**: the count increases strictly with each capability.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hS`, `hM`: `0 < ζ`; `G.Ok`; `G.Stays`; `M.Ok`
* `hL`, `h`: `L.Ok`; `∀ (g : G.Goal), M.best (G.util g) ≤ L.best (G.util g)`
* `ζ`: the exponent, with `hζ`: positive
* `G`: the goals, with `hG`, `hS`: a proper family that contains to stay
* `M`, `L`: the menus, with `hM`, `hL`: their options are probability laws, and `h`: no capability
  of `M` exceeds that of `L`

The result is the equivalence. -/
theorem options_eq_goalwise {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) (hS : G.Stays)
    {M L : Menu Ω} (hM : M.Ok) (hL : L.Ok) (h : ∀ g, M.best (G.util g) ≤ L.best (G.util g)) :
    goalPower ζ G M = goalPower ζ G L ↔ ∀ g, M.best (G.util g) = L.best (G.util g) := by
  have h0 : ∀ g, 0 ≤ M.best (G.util g) := fun g => Menu.best_nonneg hM fun ω => (hG.2 g ω).1
  rw [options_eq_iff hζ hG hS hM hL]
  refine ⟨fun e g => ?_, fun e => Finset.sum_congr rfl fun g _ => by rw [e g]⟩
  have h1 := (Finset.sum_eq_sum_iff_of_le fun k _ => mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (h0 k) (h k) hζ.le) (Real.rpow_nonneg (hG.1 k).le _)).1 e g
      (Finset.mem_univ g)
  exact (Real.rpow_left_inj (h0 g) ((h0 g).trans (h g)) hζ.ne').1
    (mul_left_cancel₀ (Real.rpow_pos_of_pos (hG.1 g) _).ne' h1)

/-- the count of the note if all waypoints have volume 1 and take no time: 1 for to stay, and the
powers of the greatest probabilities.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `ζ`: the exponent
* `M`: the menu, with `hM`: its options are probability laws

The result is the equation. -/
theorem options_count_plain (ζ : ℝ) {M : Menu Ω} (hM : M.Ok) :
    goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) M = 1 + ∑ y, M.reach y ^ ζ := by
  rw [goalCount_step ζ _ (fun _ => zero_le_one) hM]
  simp only [Real.one_rpow, one_mul]

/-! ### Three other metrics -/

omit [Fintype Ω] in
/-- **the number of options**, as a logarithm: two options with the same law count twice.

* `Ω`: the outcomes (implicit)
* `M`: the menu

The result is a real number, in bits. -/
noncomputable def optionCount (M : Menu Ω) : ℝ := Real.logb 2 (Fintype.card M.Opt)

omit [Fintype Ω] in
/-- **the number of different options**, as a logarithm: options with the same law count once. It
does not read how different they are.

* `Ω`: the outcomes (implicit)
* `M`: the menu

The result is a real number, in bits. -/
noncomputable def lawCount (M : Menu Ω) : ℝ := Real.logb 2 (Set.range M.law).ncard

omit [Fintype Ω] in
/-- **a metric for a human who chooses blindly**: whatever the goal, it takes each option with the
same probability, so that what remains is one lottery.

* `Ω`: the outcomes (implicit)
* `X`: the metric for a human who aims well
* `M`: the menu

The result is the value of `X` at the average of the options. -/
noncomputable def blind (X : Menu Ω → ℝ) (M : Menu Ω) : ℝ :=
  X (Menu.single fun ω => (∑ i, M.law i ω) / Fintype.card M.Opt)

omit [Fintype Ω] in
/-- a new option adds one to the number of different options.

* `Ω`: the outcomes (implicit)
* `h`: `∀ (i : M.Opt), M.law i ≠ p`
* `M`: the menu
* `p`: the law of the new option, with `h`: no option has it yet

The result is the equation. -/
theorem lawCount_add {M : Menu Ω} {p : Ω → ℝ} (h : ∀ i, M.law i ≠ p) :
    lawCount (M.add p) = Real.logb 2 ((Set.range M.law).ncard + 1) := by
  have h1 : Set.range (M.add p).law = insert p (Set.range M.law) := by
    ext q
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | none => exact Set.mem_insert _ _
      | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
  have h2 : p ∉ Set.range M.law := fun ⟨i, hi⟩ => h i hi
  rw [lawCount, h1, Set.ncard_insert_of_notMem h2 (Set.finite_range _)]
  push_cast
  rfl

omit [Fintype Ω] in
/-- a new option raises the number of different options.

* `Ω`: the outcomes (implicit)
* `h`: `∀ (i : M.Opt), M.law i ≠ p`
* `M`: the menu
* `p`: the law of the new option, with `h`: no option has it yet

The result is the inequality. -/
theorem lawCount_lt {M : Menu Ω} {p : Ω → ℝ} (h : ∀ i, M.law i ≠ p) :
    lawCount M < lawCount (M.add p) := by
  rw [lawCount_add h]
  exact Real.logb_lt_logb one_lt_two (Nat.cast_pos.2 ((Set.ncard_pos (Set.finite_range _)).2
    (Set.range_nonempty _))) (lt_add_one _)

omit [Fintype Ω] in
/-- the metric of a human who chooses blindly between two options is the value of the average.

* `Ω`: the outcomes (implicit)
* `X`: the metric for a human who aims well
* `p`, `q`: the laws of the two options

The result is the equation. -/
theorem blind_two (X : Menu Ω → ℝ) (p q : Ω → ℝ) :
    blind X ((Menu.single p).add q) = X (Menu.single fun ω => (q ω + p ω) / 2) := by
  have h : ∀ ω, ∑ i, ((Menu.single p).add q).law i ω = q ω + p ω := fun ω =>
    (Fintype.sum_equiv (Equiv.refl (Option Unit)) _ (fun i => (i.elim q fun _ => p : Ω → ℝ) ω)
      fun _ => rfl).trans (by simp)
  have hc : Fintype.card ((Menu.single p).add q).Opt = 2 :=
    (Fintype.card_congr (Equiv.refl (Option Unit))).trans (by simp)
  unfold blind
  simp only [h, hc, Nat.cast_ofNat]

end Pool

end SafeAgents
