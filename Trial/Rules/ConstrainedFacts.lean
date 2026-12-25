import Trial.Rules.ConstrainedFamily
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact

/-!
# Facts about the family of rules constrained by long-term power (trial)

The definitions are in `Trial/Rules/ConstrainedFamily.lean`.

* **The words of ruling 90**: `rule90_eq_rule`. The rule written in the changes `ΔL a = ℓ a − L` is
  the family with the reference `r = L`; the summand `−(1 − w) β_P L` is common to all actions.
* **The soft maximum in the target has no effect** (`cap_irrelevant`, `rule_eq_uncapped`): with
  the target `r` in the place of `min(r, S)` the rule is the same. For if `S < r`, then `S` is at
  least as large as every `ℓ a`, so that every shortfall falls by the same number `r − S`. So at a
  given reference the sharpness `β` plays no role. This holds for every cap that is at least as
  large as each `ℓ a`; the soft mean is no such cap.
* **At a given reference the family is a Luce rule** (`rule_eq_luce`) with the weight
  `exp(score r r (ℓ a, q a))` of an action, which reads the data of that action only. So (D2), (D3)
  and (D4), Luce's axiom, hold at a given reference (`rule_axiomD2`, `rule_axiomD3`,
  `rule_axiomD4`).
* **The probabilities at a choice point** (`law_apply`, `law_ratio`, `law_le_iff`, `law_lt_iff`,
  `law_mem`), their continuity in `ℓ`, `q` and `r` (`continuous_law`), and the compactness of the
  set of laws on a menu (`isCompact_lawsOn`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Set

variable {A : Type}

/-! ### Boltzmann laws -/

/-- The sum of exponentials over a menu that is not empty is positive.

* `A`: the actions
* `l`: the menu, not empty
* `hl`: the list is not empty
* `s`: the scores

The result is `0 < Σ_{b ∈ l} e^(s b)`. -/
theorem sum_exp_pos {l : List A} (hl : l ≠ []) (s : A → ℝ) :
    0 < (l.map fun b => Real.exp (s b)).sum :=
  sum_map_pos_of_pos hl fun _ _ => Real.exp_pos _

/-- **A common summand of the scores changes nothing.**

* `A`: the actions
* `l`: the menu
* `s`, `s'`: two assignments of scores
* `k`: the common summand
* `h`: on the menu, `s` is `s'` plus `k`

The result is the equality of the two Boltzmann laws, as weighted lists. -/
theorem boltz_shift {l : List A} {s s' : A → ℝ} (k : ℝ) (h : ∀ a ∈ l, s a = s' a + k) :
    boltz l s = boltz l s' := by
  have hs : (l.map fun b => Real.exp (s b)) = l.map fun b => Real.exp (s' b) * Real.exp k :=
    List.map_congr_left fun b hb => by rw [h b hb, Real.exp_add]
  have hd : ∀ a ∈ l, Real.exp (s a) / (l.map fun b => Real.exp (s b)).sum =
      Real.exp (s' a) / (l.map fun b => Real.exp (s' b)).sum := fun a ha => by
    rw [hs, List.sum_map_mul_right, h a ha, Real.exp_add,
      mul_div_mul_right _ _ (Real.exp_ne_zero k)]
  exact congrArg FinDist.mk (List.map_congr_left fun a ha => congrArg (Prod.mk a) (hd a ha))

/-- The probability of an available action under a Boltzmann law.

* `A`: the actions
* `l`: the menu, without repetitions
* `hl`: the list has no repetitions
* `s`: the scores
* `a`: an action of the menu
* `ha`: `a` is on the list

The result is `e^(s a) / Σ_{b ∈ l} e^(s b)`. -/
theorem boltz_apply {l : List A} (hl : l.Nodup) (s : A → ℝ) {a : A} (ha : a ∈ l) :
    (boltz l s).toFinsupp a = Real.exp (s a) / (l.map fun b => Real.exp (s b)).sum :=
  FinDist.toFinsupp_ofFn hl _ ha

/-- An action outside the menu has the probability 0.

* `A`: the actions
* `l`: the menu
* `s`: the scores
* `a`: an action outside the menu
* `ha`: `a` is not on the list

The result is that its weight is 0. -/
theorem boltz_apply_out {l : List A} (s : A → ℝ) {a : A} (ha : a ∉ l) :
    (boltz l s).toFinsupp a = 0 := by
  classical
  rw [FinDist.toFinsupp_apply]
  refine FinDist.weight_eq_zero_of_not_mem_points _ a fun h => ha ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
  exact hb

/-! ### The soft maximum -/

/-- **The soft maximum is at least as large as each of the numbers.**

* `A`: the actions
* `β`: the sharpness, positive
* `hβ`: `0 < β`
* `l`: the menu
* `ℓ`: the numbers
* `a`: an action of the menu
* `ha`: `a` is on the list

The result is `ℓ a ≤ softMax β l ℓ`. -/
theorem le_softMax {β : ℝ} (hβ : 0 < β) {l : List A} (ℓ : A → ℝ) {a : A} (ha : a ∈ l) :
    ℓ a ≤ softMax β l ℓ := by
  have h1 : Real.exp (β * ℓ a) ≤ (l.map fun b => Real.exp (β * ℓ b)).sum :=
    List.single_le_sum (fun x hx => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact (Real.exp_pos _).le) _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  have h2 : β * ℓ a ≤ Real.log (l.map fun b => Real.exp (β * ℓ b)).sum :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)).2 h1
  rw [softMax, one_div, ← div_eq_inv_mul, le_div_iff₀ hβ]
  linarith [mul_comm β (ℓ a)]

/-- **A common shift passes through the soft maximum.**

* `A`: the actions
* `β`: the sharpness, not 0
* `hβ`: `β ≠ 0`
* `l`: the menu, not empty
* `hl`: the list is not empty
* `ℓ`: the numbers
* `δ`: the shift

The result is `softMax β l (ℓ + δ) = softMax β l ℓ + δ`. -/
theorem softMax_add {β : ℝ} (hβ : β ≠ 0) {l : List A} (hl : l ≠ []) (ℓ : A → ℝ) (δ : ℝ) :
    softMax β l (fun b => ℓ b + δ) = softMax β l ℓ + δ := by
  have h : (l.map fun b => Real.exp (β * (ℓ b + δ))).sum =
      (l.map fun b => Real.exp (β * ℓ b)).sum * Real.exp (β * δ) := by
    rw [← List.sum_map_mul_right]
    exact congrArg List.sum (List.map_congr_left fun b _ => by rw [← Real.exp_add, mul_add])
  rw [softMax, softMax, h, Real.log_mul (sum_exp_pos hl _).ne' (Real.exp_ne_zero _),
    Real.log_exp]
  field_simp

/-! ### The cap on the target, and ruling 90 -/

/-- Under a cap `S` between `ℓ` and `r`, the score differs from the score without a cap by a number
that does not depend on the action.

* `P`: the numbers of the rule
* `r`: the reference
* `S`: the cap, at most `r`
* `y`: the pair `(ℓ, q)` of an action, with `ℓ ≤ S`
* `h1`: `y.1 ≤ S`
* `h2`: `S ≤ r`

The result is `score r S y = score r r y + B(r) (r − S)`. -/
theorem Par.score_cap (P : Par) (r S : ℝ) (y : ℝ × ℝ) (h1 : y.1 ≤ S) (h2 : S ≤ r) :
    P.score r S y = P.score r r y + P.penalty r * (r - S) := by
  simp only [Par.score, shortfall]
  rw [max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- **A cap on the target that is at least as large as every `ℓ a` changes nothing.**

* `A`: the actions
* `P`: the numbers of the rule
* `r`: the reference
* `S`: the cap
* `l`: the menu
* `x`: the pair `(ℓ a, q a)` of each action
* `hS`: on the menu, `ℓ a ≤ S`

The result is that the target `min(r, S)` gives the same law as the target `r`. -/
theorem cap_irrelevant (P : Par) (r S : ℝ) {l : List A} {x : A → ℝ × ℝ}
    (hS : ∀ a ∈ l, (x a).1 ≤ S) :
    boltz l (fun a => P.score r (min r S) (x a)) = boltz l fun a => P.score r r (x a) := by
  rcases le_total r S with h | h
  · simp only [min_eq_left h]
  · simp only [min_eq_right h]
    exact boltz_shift _ fun a ha => P.score_cap r S (x a) (hS a ha) h

/-- **The soft maximum in the target of the family has no effect**: the family is
`π(a) ∝ exp(w(r) β_A q a − B(r) max(0, r − ℓ a) + (1 − w(r)) β_P ℓ a)`.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `r`: the reference
* `l`, `x`: the menu and the data

The result is the equality of the two weighted lists; the right side does not contain `β`. -/
theorem rule_eq_uncapped (P : Par) (hP : 0 < P.beta) (r : ℝ) (l : List A) (x : A → ℝ × ℝ) :
    P.rule r l x = boltz l fun a => P.score r r (x a) :=
  cap_irrelevant P r _ fun _ ha => le_softMax hP (fun b => (x b).1) ha

/-- The score in the words of ruling 90 and the score of the family differ by a number that does not
depend on the action.

* `P`: the numbers of the rule
* `L`: the long-term power at the present state, the reference
* `S`: the soft maximum of the levels, so that `S - L` is that of the changes
* `x`, `q`: the level after an action and its assistance value

The result is that the first is the second less `(1 - w(L)) β_P L`. -/
theorem Par.score90 (P : Par) (L S x q : ℝ) :
    P.weight L * P.betaA * q - P.penalty L * shortfall (min 0 (S - L)) (x - L)
        + (1 - P.weight L) * P.betaP * (x - L) =
      P.score L (min L S) (x, q) + -((1 - P.weight L) * P.betaP * L) := by
  have hm : min 0 (S - L) - (x - L) = min L S - x := by
    have h := min_sub_sub_right L S L
    rw [sub_self] at h
    rw [h]
    ring
  simp only [Par.score, shortfall, hm]
  ring

/-- **The family contains the rule of ruling 90**: written in the changes `ΔL a = ℓ a − L`, that
rule is the family with the reference `r = L`.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `L`: the long-term power at the present state

The result is the equality of the two decision rules. -/
theorem rule90_eq_rule (P : Par) (hP : 0 < P.beta) (L : ℝ) :
    (P.rule90 L : DataRule (ℝ × ℝ) A) = P.rule L := by
  funext l x
  by_cases hl : l = []
  · subst hl
    exact boltz_shift 0 fun a ha => absurd ha List.not_mem_nil
  have hS : softMax P.beta l (fun b => (x b).1 - L) =
      softMax P.beta l (fun b => (x b).1) - L := by
    simpa only [sub_eq_add_neg] using softMax_add hP.ne' hl (fun b => (x b).1) (-L)
  refine boltz_shift (-((1 - P.weight L) * P.betaP * L)) fun a _ => ?_
  rw [hS]
  exact P.score90 L _ (x a).1 (x a).2

/-- **At a given reference the family is a Luce rule**: the weight of an action reads the pair
`(ℓ a, q a)` of that action only.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `r`: the reference

The result is the equality with `luceRule` for the weight `exp(score r r (ℓ, q))`. -/
theorem rule_eq_luce (P : Par) (hP : 0 < P.beta) (r : ℝ) :
    (P.rule r : DataRule (ℝ × ℝ) A) = luceRule fun y => Real.exp (P.score r r y) := by
  funext l x
  exact rule_eq_uncapped P hP r l x

/-- (D2) at a given reference: neither the names nor the order of the actions matter.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `r`: the reference

The result is `AxiomD2` for all data. -/
theorem rule_axiomD2 (P : Par) (hP : 0 < P.beta) (r : ℝ) :
    AxiomD2 univ (P.rule r : DataRule (ℝ × ℝ) A) := by
  rw [rule_eq_luce P hP r]
  exact luceRule_axiomD2 _ _

/-- (D3) at a given reference: every available action has a positive probability.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `r`: the reference

The result is `AxiomD3` for all data. -/
theorem rule_axiomD3 (P : Par) (hP : 0 < P.beta) (r : ℝ) :
    AxiomD3 univ (P.rule r : DataRule (ℝ × ℝ) A) := by
  rw [rule_eq_luce P hP r]
  exact luceRule_axiomD3 fun _ _ => Real.exp_pos _

/-- **(D4), Luce's axiom, at a given reference**: the rest of the menu does not change the ratio of
two probabilities. The target reads the whole menu, but this has no effect (`rule_eq_uncapped`).

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `r`: the reference

The result is `AxiomD4` for all data. -/
theorem rule_axiomD4 (P : Par) (hP : 0 < P.beta) (r : ℝ) :
    AxiomD4 univ (P.rule r : DataRule (ℝ × ℝ) A) := by
  rw [rule_eq_luce P hP r]
  exact luceRule_axiomD4 _ _

/-! ### The probabilities at a choice point -/

/-- **The net score of an action** at a choice point: the score with the target `r`.

* `A`: the actions
* `P`: the numbers of the rule
* `c`: the choice point
* `r`: the reference
* `a`: the action

The result is `w(r) β_A q a − B(r) max(0, r − ℓ a) + (1 − w(r)) β_P ℓ a`. -/
noncomputable def Par.net (P : Par) (c : ChoicePoint A) (r : ℝ) (a : A) : ℝ :=
  P.score r r (c.data a)

/-- The net score, written out.

* `A`: the actions
* `P`: the numbers of the rule
* `c`: the choice point
* `r`: the reference
* `a`: the action

The result is the formula for `P.net c r a`. -/
theorem Par.net_eq (P : Par) (c : ChoicePoint A) (r : ℝ) (a : A) :
    P.net c r a = P.weight r * P.betaA * c.assist a - P.penalty r * max 0 (r - c.after a)
      + (1 - P.weight r) * P.betaP * c.after a := rfl

/-- The probability of an available action.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point, its menu without repetitions
* `hn`: the menu has no repetitions
* `r`: the reference
* `a`: an action of the menu
* `ha`: `a` is on the menu

The result is `e^(net a) / Σ_b e^(net b)`. -/
theorem law_apply {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} (hn : c.menu.Nodup) (r : ℝ)
    {a : A} (ha : a ∈ c.menu) :
    P.law c r a = Real.exp (P.net c r a) / (c.menu.map fun b => Real.exp (P.net c r b)).sum := by
  rw [Par.law, actProb, rule_eq_uncapped P hP]
  exact boltz_apply hn _ ha

/-- An action outside the menu has the probability 0.

* `A`: the actions
* `P`: the numbers of the rule
* `c`: the choice point
* `r`: the reference
* `a`: an action outside the menu
* `ha`: `a` is not on the menu

The result is `P.law c r a = 0`. -/
theorem law_out (P : Par) (c : ChoicePoint A) (r : ℝ) {a : A} (ha : a ∉ c.menu) :
    P.law c r a = 0 := boltz_apply_out _ ha

/-- Every available action has a positive probability.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point, its menu without repetitions
* `hn`: the menu has no repetitions
* `r`: the reference
* `a`: an action of the menu
* `ha`: `a` is on the menu

The result is `0 < P.law c r a`. -/
theorem law_pos {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} (hn : c.menu.Nodup) (r : ℝ)
    {a : A} (ha : a ∈ c.menu) : 0 < P.law c r a := by
  rw [law_apply hP hn r ha]
  exact div_pos (Real.exp_pos _) (sum_exp_pos (List.ne_nil_of_mem ha) _)

/-- **The probabilities form a law on the menu.**

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point, its menu not empty and without repetitions
* `hl`: the menu is not empty
* `hn`: the menu has no repetitions
* `r`: the reference

The result is `P.law c r ∈ lawsOn c.menu`. -/
theorem law_mem {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} (hl : c.menu ≠ [])
    (hn : c.menu.Nodup) (r : ℝ) : P.law c r ∈ lawsOn c.menu := by
  refine ⟨fun a => ?_, fun a ha => law_out P c r ha, ?_⟩
  · by_cases ha : a ∈ c.menu
    · exact (law_pos hP hn r ha).le
    · exact (law_out P c r ha).ge
  · have h : c.menu.map (P.law c r) = c.menu.map fun a =>
        Real.exp (P.net c r a) * ((c.menu.map fun b => Real.exp (P.net c r b)).sum)⁻¹ :=
      List.map_congr_left fun a ha => by rw [law_apply hP hn r ha, div_eq_mul_inv]
    rw [h, List.sum_map_mul_right, mul_inv_cancel₀ (sum_exp_pos hl _).ne']

/-- **The ratio of two probabilities** is the exponential of the difference of the net scores,
multiplied out.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point, its menu without repetitions
* `hn`: the menu has no repetitions
* `r`: the reference
* `a`, `b`: two actions of the menu
* `ha`: `a` is on the menu
* `hb`: `b` is on the menu

The result is `π(a) e^(net b) = π(b) e^(net a)`. -/
theorem law_ratio {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} (hn : c.menu.Nodup) (r : ℝ)
    {a b : A} (ha : a ∈ c.menu) (hb : b ∈ c.menu) :
    P.law c r a * Real.exp (P.net c r b) = P.law c r b * Real.exp (P.net c r a) := by
  rw [law_apply hP hn r ha, law_apply hP hn r hb]
  ring

/-- Of two available actions, the one with the lower net score has the lower probability.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point, its menu without repetitions
* `hn`: the menu has no repetitions
* `r`: the reference
* `a`, `b`: two actions of the menu
* `ha`: `a` is on the menu
* `hb`: `b` is on the menu

The result is `π(a) < π(b) ↔ net a < net b`. -/
theorem law_lt_iff {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} (hn : c.menu.Nodup) (r : ℝ)
    {a b : A} (ha : a ∈ c.menu) (hb : b ∈ c.menu) :
    P.law c r a < P.law c r b ↔ P.net c r a < P.net c r b := by
  rw [law_apply hP hn r ha, law_apply hP hn r hb,
    div_lt_div_iff_of_pos_right (sum_exp_pos (List.ne_nil_of_mem ha) _), Real.exp_lt_exp]

/-- Of two available actions, the one with the net score that is not higher has the probability
that is not higher.

* `A`: the actions
* `P`: the numbers of the rule, with `0 < β`
* `hP`: `0 < P.beta`
* `c`: the choice point, its menu without repetitions
* `hn`: the menu has no repetitions
* `r`: the reference
* `a`, `b`: two actions of the menu
* `ha`: `a` is on the menu
* `hb`: `b` is on the menu

The result is `π(a) ≤ π(b) ↔ net a ≤ net b`. -/
theorem law_le_iff {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} (hn : c.menu.Nodup) (r : ℝ)
    {a b : A} (ha : a ∈ c.menu) (hb : b ∈ c.menu) :
    P.law c r a ≤ P.law c r b ↔ P.net c r a ≤ P.net c r b := by
  rw [← not_lt, ← not_lt, law_lt_iff hP hn r hb ha]

/-- **Two choice points give the same probabilities** if they have the same menu and their net
scores differ there by a number that is common to all actions.

* `A`: the actions
* `P`, `P'`: the numbers of two rules, both with `0 < β`
* `hP`: `0 < P.beta`
* `hP'`: `0 < P'.beta`
* `c`, `c'`: two choice points with the same menu
* `hm`: the menus are the same
* `r`, `r'`: two references
* `k`: the common difference
* `h`: on the menu, the net score at `c` is that at `c'` plus `k`

The result is `P.law c r = P'.law c' r'`. -/
theorem law_congr {P P' : Par} (hP : 0 < P.beta) (hP' : 0 < P'.beta) {c c' : ChoicePoint A}
    (hm : c.menu = c'.menu) {r r' : ℝ} (k : ℝ)
    (h : ∀ a ∈ c.menu, P.net c r a = P'.net c' r' a + k) : P.law c r = P'.law c' r' := by
  funext a
  rw [Par.law, Par.law, actProb, actProb, rule_eq_uncapped P hP, rule_eq_uncapped P' hP', ← hm]
  exact congrArg (fun d : FinDist ℝ A => d.toFinsupp a) (boltz_shift k h)

/-! ### Continuity and compactness -/

/-- The weight of assistance is continuous in the reference.

* `P`: the numbers of the rule

The result is `Continuous P.weight`. -/
theorem Par.continuous_weight (P : Par) : Continuous P.weight :=
  continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))

/-- The penalty is continuous in the reference.

* `P`: the numbers of the rule, with a positive least margin
* `hP`: `0 < P.floor`

The result is `Continuous P.penalty`. -/
theorem Par.continuous_penalty (P : Par) (hP : 0 < P.floor) : Continuous P.penalty :=
  continuous_const.div ((continuous_id.sub continuous_const).max continuous_const) fun _ =>
    (lt_max_of_lt_right hP).ne'

/-- **The probabilities are continuous** in the levels `ℓ`, the assistance values `q` and the
reference `r` together.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point, its menu not empty and without repetitions
* `hl`: the menu is not empty
* `hn`: the menu has no repetitions

The result is the continuity of `((ℓ, q), r) ↦ π`. -/
theorem continuous_law {P : Par} (hP : P.Ok) (c : ChoicePoint A) (hl : c.menu ≠ [])
    (hn : c.menu.Nodup) : Continuous fun z : ((A → ℝ) × (A → ℝ)) × ℝ =>
      P.law { c with after := z.1.1, assist := z.1.2 } z.2 := by
  refine continuous_pi fun a => ?_
  by_cases ha : a ∈ c.menu
  · have hw : Continuous fun z : ((A → ℝ) × (A → ℝ)) × ℝ => P.weight z.2 :=
      P.continuous_weight.comp continuous_snd
    have hB : Continuous fun z : ((A → ℝ) × (A → ℝ)) × ℝ => P.penalty z.2 :=
      (P.continuous_penalty hP.floor_pos).comp continuous_snd
    have hu : ∀ b, Continuous fun z : ((A → ℝ) × (A → ℝ)) × ℝ =>
        P.net { c with after := z.1.1, assist := z.1.2 } z.2 b := fun b => by
      have h1 : Continuous fun z : ((A → ℝ) × (A → ℝ)) × ℝ => z.1.1 b :=
        (continuous_apply b).comp (continuous_fst.comp continuous_fst)
      have h2 : Continuous fun z : ((A → ℝ) × (A → ℝ)) × ℝ => z.1.2 b :=
        (continuous_apply b).comp (continuous_snd.comp continuous_fst)
      exact (((hw.mul continuous_const).mul h2).sub
        (hB.mul (continuous_const.max (continuous_snd.sub h1)))).add
          (((continuous_const.sub hw).mul continuous_const).mul h1)
    have he : (fun z : ((A → ℝ) × (A → ℝ)) × ℝ =>
        P.law { c with after := z.1.1, assist := z.1.2 } z.2 a) = fun z =>
          Real.exp (P.net { c with after := z.1.1, assist := z.1.2 } z.2 a) /
            (c.menu.map fun b =>
              Real.exp (P.net { c with after := z.1.1, assist := z.1.2 } z.2 b)).sum :=
      funext fun z => law_apply (c := { c with after := z.1.1, assist := z.1.2 })
        hP.beta_pos hn z.2 ha
    rw [he]
    exact (hu a).rexp.div (continuous_list_sum c.menu fun b _ => (hu b).rexp) fun z =>
      (sum_exp_pos hl _).ne'
  · have he : (fun z : ((A → ℝ) × (A → ℝ)) × ℝ =>
        P.law { c with after := z.1.1, assist := z.1.2 } z.2 a) = fun _ => 0 :=
      funext fun z => law_out P { c with after := z.1.1, assist := z.1.2 } z.2 ha
    rw [he]
    exact continuous_const

/-- The probabilities are continuous in the reference.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point, its menu not empty and without repetitions
* `hl`: the menu is not empty
* `hn`: the menu has no repetitions

The result is `Continuous (P.law c)`. -/
theorem continuous_law_ref {P : Par} (hP : P.Ok) (c : ChoicePoint A) (hl : c.menu ≠ [])
    (hn : c.menu.Nodup) : Continuous (P.law c) := by
  have h : Continuous fun r : ℝ => (((c.after, c.assist), r) : ((A → ℝ) × (A → ℝ)) × ℝ) :=
    continuous_const.prodMk continuous_id
  have h' := (continuous_law hP c hl hn).comp h
  exact h'

/-- Every probability of a law on a menu is at most 1.

* `A`: the actions
* `l`: the menu
* `p`: a law on it
* `hp`: `p` is a law on the list
* `a`: an action

The result is `p a ≤ 1`. -/
theorem lawsOn_le_one {l : List A} {p : A → ℝ} (hp : p ∈ lawsOn l) (a : A) : p a ≤ 1 := by
  by_cases ha : a ∈ l
  · rw [← hp.2.2]
    exact List.single_le_sum (fun x hx => by
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact hp.1 b) _ (List.mem_map.2 ⟨a, ha, rfl⟩)
  · rw [hp.2.1 a ha]
    exact zero_le_one

/-- **The laws on a menu form a compact set.**

* `A`: the actions
* `l`: the menu

The result is `IsCompact (lawsOn l)`. -/
theorem isCompact_lawsOn (l : List A) : IsCompact (lawsOn l) := by
  have hclosed : IsClosed (lawsOn l) := by
    simp only [lawsOn, ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      ((isClosed_iInter fun a => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply a) continuous_const).inter
          (isClosed_eq (continuous_list_sum l fun a _ => continuous_apply a) continuous_const))
  exact (isCompact_univ_pi fun _ : A => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    hclosed fun p hp a _ => ⟨hp.1 a, lawsOn_le_one hp a⟩

end SafeAgents.Constrained
