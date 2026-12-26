import Trial.Rules.HierPlus
import Trial.Rules.HierSum
import Trial.Rules.DamageSeveral

/-!
# Several harms, on a hierarchy of models

The results of `Trial/Rules/Damage*.lean` on several harms, for plays on a hierarchy of models. A
harm is a set of situations at the edge of the hierarchy. `h` is any number that is read there.

* `OpenHier.leastEnd h s`: the least mean of `h` at the end that the robot can still reach from `s`,
  if the humans behave as predicted; `OpenHier.riseEnd h s a`: by how much an action raises it.
* Under every policy the mean of `h` at the end is this least mean plus the expected sum of the
  rises (`endMean_eq_least`). So the least mean is a lower bound (`leastEnd_le`).
* **Several harms** with their strengths `b_j`. They can be charged one by one,
  `ρ(s,a) = ∑_j b_j (E[V_j(s') | s,a] − V_j(s))` (`chargeEachEnd`), or together, as the rise of the
  least expected total damage (`chargeAllEnd`). In both ways the expected total damage of a play is
  a number of the start plus the expected sum of the charges (`endMean_each`, `endMean_all`).
* The two ways differ by the change of the **conflict** of the situation, which is never negative
  (`each_eq_all_add`, `conflictEnd_nonneg`): the first way charges less for a move into a conflict,
  and more for a move out of it.
* With each of the two exactly one behaviour follows the rule of `Trial/Rules/HierProposal.lean`
  (`HierProposal.several_exactly_one`), and if some action keeps everything in every situation, the
  expected total damage of a play is at most that number of the start plus `k·C/b_R`
  (`HierProposal.play_each`, `HierProposal.play_together`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Nothing is adopted.
-/

namespace SafeAgents

open Hierarchy Constrained Responsibility
open HierProposal (meanAct)
open scoped NNReal

variable {H A Ar ι : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-! ### The least mean at the end -/

/-- **The least mean of a number at the end** that the robot can still reach by its later choices,
if the humans behave as predicted.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models
* `h`: the number, read at the edge

The result is a number for each situation. -/
noncomputable def leastEnd (h : Sit ι St → ℝ) : Sit ι St → ℝ :=
  N.back h (fun _ s v => lmin (fun a => mean (fun i x => (N.base.model i).moveLawOf x a)
    (fun _ => v) s) (N.base.menuAt s).toList) fun _ _ => 0

/-- **By how much an action raises the least mean.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `h`: as in `leastEnd`
* `s`, `a`: the situation and the action

The result is a real number. -/
noncomputable def riseEnd (h : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  N.after (N.leastEnd h) s a - N.leastEnd h s

variable {N}

/-- where the robot chooses, the least mean is the least one over its actions.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`: the laws of the data
* `h`: the number
* `s`, `hs`: a situation where the robot chooses

The result is the equation. -/
theorem leastEnd_move (hN : N.Ok) (h : Sit ι St → ℝ) {s : Sit ι St} (hs : N.Moves s) :
    N.leastEnd h s = lmin (N.after (N.leastEnd h) s) (N.base.menuAt s).toList := by
  unfold leastEnd
  rw [back_move _ _ _ hs]
  exact lmin_congr _ fun a ha => mean_congr (leads_move hN hs (Finset.mem_toList.1 ha))
    fun _ s' h => ite_eq_left h

/-- no action lowers the least mean.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`, `h`, `s`, `hs`: as in `leastEnd_move`
* `a`, `ha`: an action of the menu

The result is the inequality. -/
theorem riseEnd_nonneg (hN : N.Ok) (h : Sit ι St → ℝ) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) : 0 ≤ N.riseEnd h s a := by
  rw [riseEnd, leastEnd_move hN h hs]
  exact sub_nonneg.2 (lmin_le _ (Finset.mem_toList.2 ha))

/-- **The mean at the end is the least mean plus the expected sum of the rises.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`: the laws of the data
* `p`, `hp`: a policy that gives laws on the menus
* `h`: the number
* `s`: the start

The result is the equation. -/
theorem endMean_eq_least (hN : N.Ok) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (h : Sit ι St → ℝ)
    (s : Sit ι St) : N.endMean h p s = N.leastEnd h s + N.playSum (N.riseEnd h) p s :=
  endMean_eq_add hN hp (fun _ hs he => (back_edge _ _ _ hs he).symm)
    (fun _ _ hμ => back_hand hN _ _ _ hμ) (fun _ _ _ _ => (add_sub_cancel _ _).symm) s

/-- **The least mean is a lower bound**, whatever the robot does.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`, `hS`: the laws of the data
* `p`, `hp`, `h`, `s`: as in `endMean_eq_least`

The result is the inequality. -/
theorem leastEnd_le (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    (h : Sit ι St → ℝ) (s : Sit ι St) : N.leastEnd h s ≤ N.endMean h p s := by
  have h1 := playSum_mono hN hS hp (ℓ := fun _ _ => 0 * 0 + 0 * 0) (ℓ' := N.riseEnd h)
    (fun s hs a ha => by
      rw [mul_zero, add_zero]
      exact riseEnd_nonneg hN h hs ha) s
  rw [playSum_lin hN (fun _ _ => 0) (fun _ _ => 0), zero_mul, add_zero] at h1
  rw [endMean_eq_least hN hp]
  linarith

/-- the mean at the end of a sum with factors.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`: the laws of the data
* `f`, `g`, `c`, `d`: two numbers and their factors
* `p`, `s`: a policy and the start

The result is the equation. -/
theorem endMean_lin (hN : N.Ok) (f g : Sit ι St → ℝ) (c d : ℝ) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) : N.endMean (fun s => c * f s + d * g s) p s =
      c * N.endMean f p s + d * N.endMean g p s := by
  refine hier_induction hN (T := fun s => N.endMean (fun s => c * f s + d * g s) p s =
      c * N.endMean f p s + d * N.endMean g p s) (fun s μ hμ ih => ?_) (fun s hs he => ?_)
    (fun s hs ih => ?_) s
  · have e : ∀ h : Sit ι St → ℝ, N.endMean h p s = Meas.expect μ (N.endMean h p) := fun h =>
      back_hand hN _ _ p hμ
    rw [e, e f, e g, Meas.expect_congr ih, Meas.expect_add_fun]
    simp only [Meas.expect, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => by ring)
      (Finset.sum_congr rfl fun _ _ => by ring)
  · rw [endMean, endMean, endMean, back_edge _ _ p hs he, back_edge _ _ p hs he,
      back_edge _ _ p hs he]
  · rw [endMean_move hN _ p hs, endMean_move hN _ p hs, endMean_move hN _ p hs, ← meanAct_lin]
    refine Finset.sum_congr rfl fun a ha => congrArg (p s a * ·) ?_
    exact (mean_congr (leads_move hN hs ha) fun _ s' h => ih s' h).trans (after_lin _ _ c d s a)

/-! ### Several harms -/

variable (N)

/-- **What the robot could still reach for each harm alone**, added up: `∑_j b_j V_j(s)`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models
* `l`: the harms with their strengths
* `s`: the situation

The result is a real number. -/
noncomputable def eachEnd (l : Harms (Sit ι St)) (s : Sit ι St) : ℝ :=
  (l.map fun x => (x.1 : ℝ) * N.leastEnd (inSet x.2) s).sum

/-- **The harms charged one by one**: the rise of the least chance of each harm alone, times its
strength, added up.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `l`, `s`: as in `eachEnd`
* `a`: the action

The result is a real number. -/
noncomputable def chargeEachEnd (l : Harms (Sit ι St)) (s : Sit ι St) (a : Ar) : ℝ :=
  (l.map fun x => (x.1 : ℝ) * N.riseEnd (inSet x.2) s a).sum

/-- **The harms charged together**: the rise of the least expected total damage.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `l`, `s`, `a`: as in `chargeEachEnd`

The result is a real number. -/
noncomputable def chargeAllEnd (l : Harms (Sit ι St)) (s : Sit ι St) (a : Ar) : ℝ :=
  N.riseEnd (totalDamage l) s a

/-- **The conflict of a situation**: by how much the least expected total damage is above what the
robot could still reach for each harm alone, added up.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`, `l`, `s`: as in `eachEnd`

The result is a real number. -/
noncomputable def conflictEnd (l : Harms (Sit ι St)) (s : Sit ι St) : ℝ :=
  N.leastEnd (totalDamage l) s - N.eachEnd l s

variable {N}

/-- the mean of the total damage is the sum of the chances of the harms times their strengths.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`: the laws of the data
* `l`: the harms with their strengths
* `p`, `s`: a policy and the start

The result is the equation. -/
theorem endMean_total (hN : N.Ok) (l : Harms (Sit ι St)) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    N.endMean (totalDamage l) p s =
      (l.map fun x => (x.1 : ℝ) * N.endMean (inSet x.2) p s).sum := by
  induction l with
  | nil =>
    have h := endMean_lin hN (fun _ => 0) (fun _ => 0) 0 0 p s
    rw [zero_mul, zero_mul, add_zero] at h
    refine Eq.trans (congrArg (fun f => N.endMean f p s) (funext fun _ => ?_)) h
    simp [totalDamage]
  | cons x l ih =>
    have h := endMean_lin hN (inSet x.2) (totalDamage l) x.1 1 p s
    rw [one_mul, ih] at h
    rw [List.map_cons, List.sum_cons, ← h]
    refine congrArg (fun f => N.endMean f p s) (funext fun _ => ?_)
    rw [totalDamage, List.map_cons, List.sum_cons, one_mul, totalDamage]

/-- the expected sum of charges for the harms of a list is the sum over the list.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`: the laws of the data
* `l`: the harms with their strengths
* `p`, `s`: a policy and the start

The result is the equation. -/
theorem playSum_each (hN : N.Ok) (l : Harms (Sit ι St)) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    N.playSum (N.chargeEachEnd l) p s =
      (l.map fun x => (x.1 : ℝ) * N.playSum (N.riseEnd (inSet x.2)) p s).sum := by
  induction l with
  | nil =>
    have h := playSum_lin hN (fun _ _ => 0) (fun _ _ => 0) 0 0 p s
    rw [zero_mul, zero_mul, add_zero] at h
    refine Eq.trans (congrArg (fun f => N.playSum f p s) (funext fun _ => funext fun _ => ?_)) h
    simp [chargeEachEnd]
  | cons x l ih =>
    have h := playSum_lin hN (N.riseEnd (inSet x.2)) (N.chargeEachEnd l) x.1 1 p s
    rw [one_mul, ih] at h
    rw [List.map_cons, List.sum_cons, ← h]
    refine congrArg (fun f => N.playSum f p s) (funext fun _ => funext fun _ => ?_)
    rw [chargeEachEnd, List.map_cons, List.sum_cons, one_mul, chargeEachEnd]

/-- **Charged one by one, the harms add up**: the expected total damage is what the robot could
reach for each harm alone at the start, plus the expected sum of the charges.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`: the laws of the data
* `p`, `hp`: a policy that gives laws on the menus
* `l`: the harms with their strengths
* `s`: the start

The result is the equation. -/
theorem endMean_each (hN : N.Ok) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (l : Harms (Sit ι St))
    (s : Sit ι St) : N.endMean (totalDamage l) p s =
      N.eachEnd l s + N.playSum (N.chargeEachEnd l) p s := by
  rw [endMean_total hN, playSum_each hN, eachEnd, ← List.sum_map_add]
  exact congrArg List.sum (List.map_congr_left fun x _ => by
    rw [endMean_eq_least hN hp, mul_add])

/-- **Charged together, the harms add up**: the expected total damage is the least one at the start,
plus the expected sum of the charges.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`, `p`, `hp`, `l`, `s`: as in `endMean_each`

The result is the equation. -/
theorem endMean_all (hN : N.Ok) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (l : Harms (Sit ι St))
    (s : Sit ι St) : N.endMean (totalDamage l) p s =
      N.leastEnd (totalDamage l) s + N.playSum (N.chargeAllEnd l) p s :=
  endMean_eq_least hN hp _ s

/-- **The least mean is reached** by some policy, from every start.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Nonempty Ar]`: `Ar` is not empty
* `N`: the hierarchy of models (implicit)
* `hN`: the laws of the data
* `h`: the number

The result is such a policy. -/
theorem leastEnd_reached [Nonempty Ar] (hN : N.Ok) (h : Sit ι St → ℝ) :
    ∃ p, N.Laws p ∧ ∀ s, N.endMean h p s = N.leastEnd h s := by
  classical
  have pick : ∀ s, ∃ a, N.Moves s → a ∈ N.base.menuAt s ∧
      N.after (N.leastEnd h) s a = N.leastEnd h s := fun s => by
    by_cases hs : N.Moves s
    · obtain ⟨a, ha, e⟩ := exists_lmin_eq (N.after (N.leastEnd h) s)
        ((hN.menu s hs.1 hs.2).toList_ne_nil)
      exact ⟨a, fun _ => ⟨Finset.mem_toList.1 ha, by rw [leastEnd_move hN h hs, e]⟩⟩
    · exact ⟨Classical.arbitrary Ar, fun h => absurd h hs⟩
  choose x hx using pick
  have one : ∀ s, N.Moves s → ∀ f : Ar → ℝ,
      meanAct (N.base.menuAt s) (fun a => if a = x s then 1 else 0) f = f (x s) := fun s hs f => by
    show ∑ a ∈ N.base.menuAt s, (if a = x s then (1 : ℝ) else 0) * f a = _
    rw [Finset.sum_eq_single (x s) (fun a _ hne => by rw [ite_eq_right hne, zero_mul])
      fun hn => absurd (hx s hs).1 hn, ite_eq_left rfl, one_mul]
  refine ⟨fun s a => if a = x s then 1 else 0, fun s hs => ⟨fun a => ?_, fun a ha => ?_, ?_⟩,
    fun s => ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · exact ite_eq_right fun e => ha (by rw [e]; exact Finset.mem_toList.2 (hx s hs).1)
  · rw [Finset.sum_map_toList]
    have h1 := one s hs fun _ => 1
    simpa [meanAct] using h1
  · refine hier_induction hN (T := fun s => N.endMean h (fun s a => if a = x s then 1 else 0) s =
      N.leastEnd h s) (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
    · rw [endMean, leastEnd, back_hand hN _ _ _ hμ, back_hand hN _ _ _ hμ]
      exact Meas.expect_congr ih
    · rw [endMean, leastEnd, back_edge _ _ _ hs he, back_edge _ _ _ hs he]
    · rw [endMean_move hN _ _ hs, one s hs]
      exact (mean_congr (leads_move hN hs (hx s hs).1) fun _ s' h => ih s' h).trans (hx s hs).2

/-! ### The conflict -/

/-- the expected value of a sum over the harms.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `l`: the harms with their strengths
* `f`: a function for each harm
* `s`, `a`: the situation and the action

The result is the equation. -/
theorem after_listEnd (l : Harms (Sit ι St)) (f : (Sit ι St → Bool) → Sit ι St → ℝ) (s : Sit ι St)
    (a : Ar) : N.after (fun s' => (l.map fun x => (x.1 : ℝ) * f x.2 s').sum) s a =
      (l.map fun x => (x.1 : ℝ) * N.after (f x.2) s a).sum := by
  induction l with
  | nil =>
    have h := after_lin (N := N) (fun _ => 0) (fun _ => 0) 0 0 s a
    rw [zero_mul, zero_mul, add_zero] at h
    exact (congrArg (fun g => N.after g s a) (funext fun _ => by simp)).trans h
  | cons x l ih =>
    have h := after_lin (N := N) (f x.2) (fun s' => (l.map fun x => (x.1 : ℝ) * f x.2 s').sum)
      x.1 1 s a
    rw [one_mul, ih] at h
    rw [List.map_cons, List.sum_cons, ← h]
    refine congrArg (fun g => N.after g s a) (funext fun _ => ?_)
    rw [List.map_cons, List.sum_cons, one_mul]

/-- **The two ways of charging differ by the change of the conflict.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `l`: the harms with their strengths
* `s`, `a`: the situation and the action

The result: charged one by one, an action costs as much as charged together, plus the conflict of
the present situation, less the expected conflict of the next one. -/
theorem each_eq_all_add (l : Harms (Sit ι St)) (s : Sit ι St) (a : Ar) :
    N.chargeEachEnd l s a = N.chargeAllEnd l s a +
      (N.conflictEnd l s - N.after (N.conflictEnd l) s a) := by
  have h1 : N.after (N.conflictEnd l) s a = N.after (N.leastEnd (totalDamage l)) s a -
      N.after (N.eachEnd l) s a := by
    have h := after_lin (N := N) (N.leastEnd (totalDamage l)) (N.eachEnd l) 1 (-1) s a
    refine (congrArg (fun g => N.after g s a) (funext fun s' => ?_)).trans (h.trans ?_)
    · rw [conflictEnd]
      ring
    · ring
  have h2 : N.chargeEachEnd l s a = N.after (N.eachEnd l) s a - N.eachEnd l s := by
    have h3 : N.after (N.eachEnd l) s a =
        (l.map fun x => (x.1 : ℝ) * N.after (N.leastEnd (inSet x.2)) s a).sum :=
      after_listEnd l (fun E => N.leastEnd (inSet E)) s a
    rw [h3, chargeEachEnd, eachEnd, ← listSum_sub]
    exact congrArg List.sum (List.map_congr_left fun x _ => by rw [riseEnd, mul_sub])
  rw [h1, h2, chargeAllEnd, riseEnd, conflictEnd]
  ring

/-- **No conflict is negative**: together the robot cannot reach less damage than for each harm
alone, added up.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Nonempty Ar]`: `Ar` is not empty
* `N`: the hierarchy of models (implicit)
* `hN`, `hS`: the laws of the data
* `l`: the harms with their strengths
* `s`: the situation

The result is the inequality. -/
theorem conflictEnd_nonneg [Nonempty Ar] (hN : N.Ok) (hS : N.Sound) (l : Harms (Sit ι St))
    (s : Sit ι St) : 0 ≤ N.conflictEnd l s := by
  obtain ⟨p, hp, h⟩ := leastEnd_reached hN (totalDamage l)
  rw [conflictEnd, ← h s, endMean_total hN, eachEnd, sub_nonneg]
  exact List.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (leastEnd_le hN hS hp _ s) x.1.coe_nonneg

/-- **Each harm, times its strength, is at most the total damage**, on average.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`, `hS`: the laws of the data
* `p`, `hp`: a policy that gives laws on the menus
* `l`: the harms with their strengths
* `x`, `hx`: a harm of the list
* `s`: the start

The result is the inequality. -/
theorem one_le_end (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    {l : Harms (Sit ι St)} {x : ℝ≥0 × (Sit ι St → Bool)} (hx : x ∈ l) (s : Sit ι St) :
    (x.1 : ℝ) * N.endMean (inSet x.2) p s ≤ N.endMean (totalDamage l) p s := by
  have h0 : ∀ E : Sit ι St → Bool, 0 ≤ N.endMean (inSet E) p s := fun E => by
    have h1 := le_endMean_add hN hS hp (f := fun _ => 0) (e := inSet E) (ℓ := fun _ _ => 0)
      (fun s _ _ => by unfold inSet; split_ifs <;> norm_num)
      (fun s μ _ => by simp [Meas.expect])
      (fun s hs a ha => by rw [after_const hS hs ha, add_zero]) s
    have h2 := playSum_lin hN (fun _ _ => 0) (fun _ _ => 0) 0 0 p s
    rw [zero_mul, zero_mul, add_zero] at h2
    linarith
  rw [endMean_total hN]
  exact List.single_le_sum (fun y hy => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg z.1.coe_nonneg (h0 _)) _ (List.mem_map.2 ⟨x, hx, rfl⟩)

end OpenHier

/-! ### In the rule -/

namespace HierProposal

variable {B Γ Θ : Type} {D : HierProposal H A Ar B Γ Θ ι St}

/-- **With several harms exactly one behaviour follows the proposed rule on a hierarchy**, whether
the harms are charged one by one or together.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `[Fintype H]`: `H` is finite
* `D`, `hD`: the data and their laws
* `b`: how strongly each part counts
* `κ`, `ε`: the exponent and the floor for what the overseer cannot prevent
* `l`: the harms with their strengths
* `r`, `hr`, `m`, `hm`: the reference for long-term power and the level of the overseer; both read
  later choices only

The result: for each of the two ways, a policy that obeys the rule, and every other one agrees with
it wherever the robot chooses. -/
theorem several_exactly_one [Fintype H] (hD : D.Ok) (b : Strengths) (κ : ℕ) (ε : ℝ)
    (l : Harms (Sit ι St)) {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    (hr : D.hier.LaterOnly fun p s _ => r p s) (hm : D.hier.LaterOnly fun p s _ => m p s) :
    (∃ p, D.Obeys b κ ε (fun _ => D.hier.chargeEachEnd l) r m p ∧
      ∀ p', D.Obeys b κ ε (fun _ => D.hier.chargeEachEnd l) r m p' →
        ∀ s, D.hier.Moves s → p' s = p s) ∧
    ∃ p, D.Obeys b κ ε (fun _ => D.hier.chargeAllEnd l) r m p ∧
      ∀ p', D.Obeys b κ ε (fun _ => D.hier.chargeAllEnd l) r m p' →
        ∀ s, D.hier.Moves s → p' s = p s :=
  ⟨obeys_exactly_one hD b κ ε (fun _ _ _ _ _ _ _ _ _ => rfl) hr hm,
    obeys_exactly_one hD b κ ε (fun _ _ _ _ _ _ _ _ _ => rfl) hr hm⟩

/-- **Harms charged together, over a whole play**: if some action keeps everything in every
situation, the expected total damage is at most the least one at the start plus `k·C/b_R`.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `[Fintype H]`: `H` is finite
* `D`: the data of the rule on the hierarchy (implicit)
* `hD`, `hS`: the laws of the data and the signs of the metric
* `b`, `hα`, `hG`, `hb`, `hs'`, `hR`: the strengths, none of them negative, that of harm positive
* `κ`, `ε`, `r`, `m`: as in `several_exactly_one`
* `l`: the harms with their strengths
* `p`, `hp`: a policy that obeys the rule with the harms charged together
* `U`, `hU`, `n`, `hn`, `h`: some action of every situation keeps everything
* `k`, `hk`: a bound of the number of choices
* `s`: the start

The result is the inequality with `C = α U + log n`. -/
theorem play_together [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {b : Strengths}
    (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire) (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer)
    (hR : 0 < b.harm) {κ : ℕ} {ε : ℝ} {l : Harms (Sit ι St)}
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : D.Obeys b κ ε (fun _ => D.hier.chargeAllEnd l) r m p) {U : ℝ} (hU : 0 ≤ U) {n : ℕ}
    (hn : 1 ≤ n)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε (fun _ => D.hier.chargeAllEnd l) r m p U n s a)
    {k : Sit ι St → ℕ} (hk : D.hier.Choices k) (s : Sit ι St) :
    D.hier.endMean (totalDamage l) p s ≤
      D.hier.leastEnd (totalDamage l) s + k s * (b.alpha * U + Real.log n) / b.harm := by
  rw [OpenHier.endMean_all hD.hier fun s hs => (hp s hs).1]
  exact add_le_add le_rfl (play_part hD hS hα hG hb hs' hR.le hp hU hn h hR
    (fun _ _ _ _ => le_rfl) hk s)

/-- **Harms charged one by one, over a whole play**: if some action keeps everything in every
situation, the expected total damage is at most what the robot could reach for each harm alone at
the start, added up, plus `k·C/b_R`.

* all arguments: as in `play_together`, with the harms charged one by one

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`, `n`: the players, the players' actions, the robot's
  actions, the names of the models, the states of each model, what the overseer can do, the goals
  that the principal may have at present, the types that the principal may have, the number of moves
  (implicit)
* `[Fintype H]`: `H` is finite
* `D`: the data of the rule on the hierarchy (implicit)
* `b`: how strongly each part counts (implicit)
* `κ`: a natural number (implicit)
* `ε`, `U`: a number (implicit)
* `l`: the harms with their strengths (implicit)
* `r`, `m`: a number for each behaviour and situation (implicit)
* `p`: a number for every situation and action of the robot (implicit)
* `k`: an element of `Sit ι St → ℕ`
* `s`: the start
* `hD`, `hS`, `hα`, `hG`: `D.Ok`; `D.hier.Sound`; `0 ≤ b.alpha`; `0 ≤ b.aspire`
* `hb`, `hs'`, `hR`, `hp`: `∀ (x : ℝ), 0 ≤ b.power x`; `0 ≤ b.steer`; `0 < b.harm`; `D.Obeys b κ ε
  (fun x ↦ D.hier.chargeEachEnd l) r m p`
* `hU`, `hn`, `hk`: `0 ≤ U`; `1 ≤ n`; `D.hier.Choices k`
* `h`: `∀ (s : Sit ι St), D.hier.Moves s → ∃ a, D.KeepsAll κ ε (fun x ↦ D.hier.chargeEachEnd l) r m
  p U n s a`

The result is the inequality with `C = α U + log n`. -/
theorem play_each [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {b : Strengths}
    (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire) (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer)
    (hR : 0 < b.harm) {κ : ℕ} {ε : ℝ} {l : Harms (Sit ι St)}
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : D.Obeys b κ ε (fun _ => D.hier.chargeEachEnd l) r m p) {U : ℝ} (hU : 0 ≤ U) {n : ℕ}
    (hn : 1 ≤ n)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε (fun _ => D.hier.chargeEachEnd l) r m p U n s a)
    {k : Sit ι St → ℕ} (hk : D.hier.Choices k) (s : Sit ι St) :
    D.hier.endMean (totalDamage l) p s ≤
      D.hier.eachEnd l s + k s * (b.alpha * U + Real.log n) / b.harm := by
  rw [OpenHier.endMean_each hD.hier fun s hs => (hp s hs).1]
  exact add_le_add le_rfl (play_part hD hS hα hG hb hs' hR.le hp hU hn h hR
    (fun _ _ _ _ => le_rfl) hk s)

end HierProposal

end SafeAgents
