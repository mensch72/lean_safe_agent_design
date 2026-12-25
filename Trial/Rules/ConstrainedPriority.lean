import Trial.Rules.ConstrainedFormIndep

/-!
# Strict priority of long-term power, continuity, and assistance (trial)

Ruling 90 (c) names the claim that strict priority of long-term power and continuity exclude each
other when assistance matters among the actions that meet the target. This file states it at a given
target `t`, for a rule that reads the pair `(ℓ a, q a)` of every action: the long-term power after
it, and its assistance value. An action *meets* the target if `t ≤ ℓ a`, and else falls below it.

**Priority**, in three strengths:

* `HardPriority`: where some action meets the target, the actions below it have probability 0;
* `LexPriority`: of two actions the one with the smaller shortfall is more probable;
* `StrictPriority`: an action that meets the target is more probable than one below it.
  `LexPriority` implies it (`strict_of_lex`), and so does `HardPriority` if the actions that meet
  the target have positive probabilities (`strict_of_hard`).

**What is proved.**

| conditions beside continuity (`ContRule`) | possible together | theorem |
|---|---|---|
| `HardPriority`, two actions | no | `hardPriority_excl` |
| `StrictPriority`, and assistance decides at the target | no | `strictPriority_excl` |
| `StrictPriority`, and assistance matters at the target | no | `strictPriority_excl_at` |
| `StrictPriority`, (K7), assistance matters at or above the target | no | `lexicographic_excl` |
| `LexPriority`, and assistance matters at or above the target | yes | `gateRule_facts` |

* The last row is the claim of ruling 90 (c) read literally: it is false (`not_literalPriority`). In
  the example the effect of assistance fades out as the levels come down to the target.
* The reason for the rows with "no": by continuity an action exactly at the target is at most as
  probable as every action that meets it (`strict_cont_le`). So where all levels equal the target
  all probabilities are equal (`strict_cont_uniform`).
* Each two of the three conditions of `strictPriority_excl` can be met together
  (`priority_each_two`).
* **The exponential form** `kinkRule t α b c`, which is continuous, has strict priority exactly if
  `α = 0` and `0 < b` (`kinkRule_strict_iff`). So the family `Par.rule` has strict priority at the
  reference `r` exactly if `r ≤ L_crit` (`rule_strict_iff`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions are
for review (plan rule 37).
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### Priority, continuity, and what assistance does -/

/-- **Hard priority of the target**: where some action meets the target, the actions below it are
not used, whatever their assistance values.

* `A`: the actions
* `t`: the target
* `R`: the rule at this target

The result is a proposition. -/
def HardPriority (t : ℝ) (R : DataRule (ℝ × ℝ) A) : Prop :=
  ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, (x b).1 < t → t ≤ (x a).1 → actProb R l x b = 0

/-- **Strict priority of the target**: an action that meets the target is more probable than one
below it, whatever their assistance values.

* `A`, `t`, `R`: as in `HardPriority`

The result is a proposition. -/
def StrictPriority (t : ℝ) (R : DataRule (ℝ × ℝ) A) : Prop :=
  ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, (x b).1 < t → t ≤ (x a).1 →
    actProb R l x b < actProb R l x a

/-- **Lexicographic priority**: of two actions the one with the smaller shortfall below the target
is more probable, whatever their assistance values.

* `A`, `t`, `R`: as in `HardPriority`

The result is a proposition. -/
def LexPriority (t : ℝ) (R : DataRule (ℝ × ℝ) A) : Prop :=
  ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l,
    max 0 (t - (x a).1) < max 0 (t - (x b).1) → actProb R l x b < actProb R l x a

/-- **The rule is continuous in the data**: at every menu the probability of each action depends
continuously on the levels and the assistance values.

* `A`: the actions
* `R`: the rule

The result is a proposition. -/
def ContRule (R : DataRule (ℝ × ℝ) A) : Prop :=
  ∀ l : List A, l ≠ [] → l.Nodup → ∀ a ∈ l, Continuous fun x : A → ℝ × ℝ => actProb R l x a

/-- **Assistance decides at the target**: for some data an action exactly at the target is more
probable than one that also meets the target.

* `A`, `t`, `R`: as in `HardPriority`

The result is a proposition. -/
def AssistDecidesAt (t : ℝ) (R : DataRule (ℝ × ℝ) A) : Prop :=
  ∃ l x, IsMenu Set.univ l x ∧ ∃ a ∈ l, ∃ b ∈ l, (x b).1 = t ∧ t ≤ (x a).1 ∧
    actProb R l x a < actProb R l x b

/-- **Assistance matters at the target**: at some menu whose levels all equal the target a
probability changes with the assistance values.

* `A`, `t`, `R`: as in `HardPriority`

The result is a proposition. -/
def AssistMattersAt (t : ℝ) (R : DataRule (ℝ × ℝ) A) : Prop :=
  ∃ l x x', IsMenu Set.univ l x ∧ IsMenu Set.univ l x' ∧ (∀ a ∈ l, (x a).1 = t ∧ (x' a).1 = t) ∧
    ∃ a ∈ l, actProb R l x a ≠ actProb R l x' a

/-- **Assistance matters somewhere among the actions that meet the target**: at some menu on which
all actions meet the target a probability changes with the assistance values, at the same levels.

* `A`, `t`, `R`: as in `HardPriority`

The result is a proposition. -/
def AssistMattersFrom (t : ℝ) (R : DataRule (ℝ × ℝ) A) : Prop :=
  ∃ l x x', IsMenu Set.univ l x ∧ IsMenu Set.univ l x' ∧
    (∀ a ∈ l, t ≤ (x a).1 ∧ (x' a).1 = (x a).1) ∧ ∃ a ∈ l, actProb R l x a ≠ actProb R l x' a

/-- **(K7) at a given target, without the exponential form**: where all actions meet the target, the
probabilities depend on the assistance values only, not on the levels.

* `A`, `t`, `R`: as in `HardPriority`

The result is a proposition. -/
def LevelsSilentFrom (t : ℝ) (R : DataRule (ℝ × ℝ) A) : Prop :=
  ∀ l x x', IsMenu Set.univ l x → IsMenu Set.univ l x' →
    (∀ a ∈ l, t ≤ (x a).1 ∧ t ≤ (x' a).1 ∧ (x a).2 = (x' a).2) →
      ∀ a ∈ l, actProb R l x a = actProb R l x' a

/-- Lexicographic priority implies strict priority.

* `A`, `t`, `R`: as in `HardPriority`
* `h`: lexicographic priority

The result is `StrictPriority`. -/
theorem strict_of_lex {t : ℝ} {R : DataRule (ℝ × ℝ) A} (h : LexPriority t R) :
    StrictPriority t R := fun l x hm a ha b hb h1 h2 => h l x hm a ha b hb (by
  rw [max_eq_left (sub_nonpos.2 h2)]
  exact lt_max_of_lt_right (sub_pos.2 h1))

/-- Hard priority implies strict priority, if the actions that meet the target have positive
probabilities.

* `A`, `t`, `R`: as in `HardPriority`
* `h`: hard priority
* `hp`: every available action that meets the target has a positive probability

The result is `StrictPriority`. -/
theorem strict_of_hard {t : ℝ} {R : DataRule (ℝ × ℝ) A} (h : HardPriority t R)
    (hp : ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, t ≤ (x a).1 → 0 < actProb R l x a) :
    StrictPriority t R := fun l x hm a ha b hb h1 h2 => by
  rw [h l x hm a ha b hb h1 h2]
  exact hp l x hm a ha h2

/-! ### The claims -/

/-- **Claim**: with two different actions hard priority and continuity exclude each other. It has no
parameters; the result is a closed proposition. -/
def HardPriorityClaim : Prop :=
  ∀ (A : Type) (t : ℝ) (R : DataRule (ℝ × ℝ) A), (∃ a b : A, a ≠ b) → R.IsRuleOn Set.univ →
    ¬ (HardPriority t R ∧ ContRule R)

/-- **Claim**: strict priority, continuity, and "assistance decides at the target" exclude each
other. It has no parameters; the result is a closed proposition. -/
def StrictPriorityClaim : Prop :=
  ∀ (A : Type) (t : ℝ) (R : DataRule (ℝ × ℝ) A),
    ¬ (StrictPriority t R ∧ ContRule R ∧ AssistDecidesAt t R)

/-- **Claim**: strict priority, continuity, (K7) at the target, and "assistance matters somewhere
among the actions that meet the target" exclude each other. It has no parameters; the result is a
closed proposition. -/
def LexicographicClaim : Prop :=
  ∀ (A : Type) (t : ℝ) (R : DataRule (ℝ × ℝ) A), R.IsRuleOn Set.univ →
    ¬ (StrictPriority t R ∧ ContRule R ∧ LevelsSilentFrom t R ∧ AssistMattersFrom t R)

/-- **The claim of ruling 90 (c), read literally**: with two different actions strict priority,
continuity, and "assistance matters somewhere among the actions that meet the target" exclude each
other. It has no parameters; the result is a closed proposition, which is false. -/
def LiteralPriorityClaim : Prop :=
  ∀ (A : Type) (t : ℝ) (R : DataRule (ℝ × ℝ) A), (∃ a b : A, a ≠ b) → R.IsRuleOn Set.univ →
    ¬ (StrictPriority t R ∧ ContRule R ∧ AssistMattersFrom t R)

/-! ### From below the target to the target -/

/-- **A closed set of data that contains all data with a lower level of one action contains the data
themselves.**

* `A`: the actions
* `x`: the data
* `b`: the action
* `S`: the set
* `hS`: it is closed
* `h`: it contains all data that agree with `x` off `b` and have a lower level at `b`

The result is `x ∈ S`. -/
theorem mem_of_below {x : A → ℝ × ℝ} {b : A} {S : Set (A → ℝ × ℝ)} (hS : IsClosed S)
    (h : ∀ x' : A → ℝ × ℝ, (∀ c, c ≠ b → x' c = x c) → (x' b).1 < (x b).1 → x' ∈ S) : x ∈ S := by
  classical
  let y : ℝ → A → ℝ × ℝ := fun ε => Function.update x b ((x b).1 - ε, (x b).2)
  have hy : Continuous y := continuous_const.update b
    ((continuous_const.sub continuous_id).prodMk continuous_const)
  have h0 : y 0 = x := by
    show Function.update x b ((x b).1 - 0, (x b).2) = x
    rw [sub_zero]
    exact Function.update_eq_self b x
  have h1 : Set.Ioi (0 : ℝ) ⊆ y ⁻¹' S := fun ε hε => by
    refine h (y ε) (fun c hc => Function.update_of_ne hc _ _) ?_
    show (Function.update x b ((x b).1 - ε, (x b).2) b).1 < (x b).1
    rw [Function.update_self]
    exact sub_lt_self _ hε
  have h2 : (0 : ℝ) ∈ y ⁻¹' S :=
    (hS.preimage hy).closure_subset_iff.2 h1 (by rw [closure_Ioi]; exact Set.self_mem_Ici)
  rw [← h0]
  exact h2

/-- **With strict priority and continuity an action exactly at the target is at most as probable as
every action that meets it.**

* `A`, `t`, `R`: the actions, the target and the rule
* `hs`, `hc`: strict priority and continuity
* `l`, `x`, `hm`: a menu with its data
* `a`, `b`: two actions
* `ha`, `hb`: they are available
* `hbt`: `b` lies exactly at the target
* `hat`: `a` meets it

The result compares the probabilities. -/
theorem strict_cont_le {t : ℝ} {R : DataRule (ℝ × ℝ) A} (hs : StrictPriority t R)
    (hc : ContRule R) {l : List A} {x : A → ℝ × ℝ} (hm : IsMenu Set.univ l x) {a b : A}
    (ha : a ∈ l) (hb : b ∈ l) (hbt : (x b).1 = t) (hat : t ≤ (x a).1) :
    actProb R l x b ≤ actProb R l x a := by
  by_cases hab : a = b
  · rw [hab]
  exact mem_of_below (S := {x | actProb R l x b ≤ actProb R l x a})
    (isClosed_le (hc l hm.ne_nil hm.nodup b hb) (hc l hm.ne_nil hm.nodup a ha))
    fun x' h1 h2 => (hs l x' ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩ a ha b hb
      (h2.trans_eq hbt) (by rw [h1 a hab]; exact hat)).le

/-- **With strict priority and continuity all probabilities are equal where all levels equal the
target.**

* `A`, `t`, `R`, `hs`, `hc`, `l`, `x`, `hm`: as in `strict_cont_le`
* `hR`: `R` obeys the laws of a rule
* `ht`: all levels equal the target
* `a`, `ha`: an available action

The result: the probability of `a` times the number of actions is one. -/
theorem strict_cont_uniform {t : ℝ} {R : DataRule (ℝ × ℝ) A} (hR : R.IsRuleOn Set.univ)
    (hs : StrictPriority t R) (hc : ContRule R) {l : List A} {x : A → ℝ × ℝ}
    (hm : IsMenu Set.univ l x) (ht : ∀ a ∈ l, (x a).1 = t) {a : A} (ha : a ∈ l) :
    l.length * actProb R l x a = 1 := by
  have h : ∀ b ∈ l, actProb R l x b = actProb R l x a := fun b hb =>
    le_antisymm (strict_cont_le hs hc hm ha hb (ht b hb) (ht a ha).ge)
      (strict_cont_le hs hc hm hb ha (ht a ha) (ht b hb).ge)
  have h1 := hR.sum_actProb hm
  rw [List.map_congr_left h, List.map_const', List.sum_replicate, nsmul_eq_mul] at h1
  exact h1

/-! ### What excludes each other -/

/-- **Hard priority and continuity exclude each other.** The result is `HardPriorityClaim`: at two
actions exactly at the target both would have probability 0. -/
theorem hardPriority_excl : HardPriorityClaim := by
  rintro A t R ⟨a, b, hab⟩ hR ⟨hh, hc⟩
  have hm : ∀ x : A → ℝ × ℝ, IsMenu Set.univ [a, b] x := fun x =>
    isMenu_pair hab (Set.mem_univ _) (Set.mem_univ _)
  have ha : a ∈ [a, b] := List.mem_cons_self
  have hb : b ∈ [a, b] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have key : ∀ c ∈ [a, b], ∀ d ∈ [a, b], d ≠ c →
      actProb R [a, b] (fun _ => (t, 0)) c = 0 := fun c hc' d hd hdc =>
    mem_of_below (S := {x | actProb R [a, b] x c = 0})
      (isClosed_eq (hc _ (hm fun _ => (t, 0)).ne_nil (hm fun _ => (t, 0)).nodup c hc')
        continuous_const)
      fun x' h1 h2 => hh _ x' (hm x') d hd c hc' h2 (by rw [h1 d hdc])
  have h := hR.sum_actProb (hm fun _ => (t, 0))
  rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil,
    key a ha b hb hab.symm, key b hb a ha hab] at h
  norm_num at h

/-- **Strict priority, continuity, and "assistance decides at the target" exclude each other.** The
result is `StrictPriorityClaim`. -/
theorem strictPriority_excl : StrictPriorityClaim := by
  rintro A t R ⟨hs, hc, l, x, hm, a, ha, b, hb, hbt, hat, h⟩
  exact absurd (strict_cont_le hs hc hm ha hb hbt hat) (not_le.2 h)

/-- **Strict priority, continuity, and "assistance matters at the target" exclude each other.**

* `A`, `t`, `R`: the actions, the target and the rule
* `hR`: `R` obeys the laws of a rule

The result is that not all three hold. -/
theorem strictPriority_excl_at {t : ℝ} {R : DataRule (ℝ × ℝ) A} (hR : R.IsRuleOn Set.univ) :
    ¬ (StrictPriority t R ∧ ContRule R ∧ AssistMattersAt t R) := by
  rintro ⟨hs, hc, l, x, x', hm, hm', ht, a, ha, h⟩
  have hl : (l.length : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 fun e => hm.ne_nil (List.length_eq_zero_iff.1 e)
  exact h (mul_left_cancel₀ hl
    ((strict_cont_uniform hR hs hc hm (fun a ha => (ht a ha).1) ha).trans
      (strict_cont_uniform hR hs hc hm' (fun a ha => (ht a ha).2) ha).symm))

/-- **With (K7) at the target the literal claim holds.** The result is `LexicographicClaim`: by (K7)
the levels can be lowered to the target without a change, and there `strictPriority_excl_at`
applies. -/
theorem lexicographic_excl : LexicographicClaim := by
  rintro A t R hR ⟨hs, hc, h7, l, x, x', hm, hm', ht, a, ha, h⟩
  have hu : ∀ z : A → ℝ × ℝ, IsMenu Set.univ l z := fun z =>
    ⟨hm.ne_nil, hm.nodup, fun _ _ => Set.mem_univ _⟩
  refine strictPriority_excl_at hR ⟨hs, hc, l, fun c => (t, (x c).2), fun c => (t, (x' c).2), hu _,
    hu _, fun _ _ => ⟨rfl, rfl⟩, a, ha, fun e => h ?_⟩
  rw [h7 l x _ hm (hu fun c => (t, (x c).2)) (fun c hc => ⟨(ht c hc).1, le_refl t, rfl⟩) a ha, e,
    h7 l x' _ hm' (hu fun c => (t, (x' c).2))
      (fun c hc => ⟨(ht c hc).1.trans_eq (ht c hc).2.symm, le_refl t, rfl⟩) a ha]

/-! ### The literal claim is false -/

/-- A Luce rule with a continuous positive weight is continuous.

* `A`: the actions
* `v`: the weight
* `hv`: it is positive
* `hc`: it is continuous

The result is `ContRule`. -/
theorem luce_cont {v : ℝ × ℝ → ℝ} (hv : ∀ y, 0 < v y) (hc : Continuous v) :
    ContRule (luceRule v : DataRule (ℝ × ℝ) A) := fun l hl hn a ha => by
  rw [funext fun x : A → ℝ × ℝ => actProb_luceRule v hn x ha]
  refine (hc.comp (continuous_apply a)).div
    (continuous_list_sum l fun b _ => hc.comp (continuous_apply b)) fun x => ?_
  refine (List.sum_pos _ (fun z hz => ?_) (by simpa using hl)).ne'
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
  exact hv _

/-- Under a Luce rule with positive weights the order of two probabilities is that of the weights.

* `A`: the actions
* `v`, `hv`: a positive weight
* `l`, `x`, `hm`: a menu with its data
* `a`, `b`, `ha`, `hb`: two available actions

The result is the equivalence. -/
theorem luce_lt_iff {v : ℝ × ℝ → ℝ} (hv : ∀ y, 0 < v y) {l : List A} {x : A → ℝ × ℝ}
    (hm : IsMenu Set.univ l x) {a b : A} (ha : a ∈ l) (hb : b ∈ l) :
    actProb (luceRule v) l x b < actProb (luceRule v) l x a ↔ v (x b) < v (x a) := by
  rw [actProb_luceRule _ hm.nodup _ ha, actProb_luceRule _ hm.nodup _ hb]
  refine div_lt_div_iff_of_pos_right (List.sum_pos _ (fun z hz => ?_) (by simpa using hm.ne_nil))
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hz
  exact hv _

/-- **The weight whose assistance term fades out at the target**:
`exp(min(0, ℓ − t) + max(0, ℓ − t) e^q)` for the datum `(ℓ, q)`.

* `t`: the target
* `y`: the datum `(ℓ, q)`

The result is a positive number: at most 1 below the target, and at least 1 from the target on. -/
noncomputable def gateWeight (t : ℝ) (y : ℝ × ℝ) : ℝ :=
  Real.exp (min 0 (y.1 - t) + max 0 (y.1 - t) * Real.exp y.2)

/-- **The rule of the counterexample**: the Luce rule with `gateWeight`.

* `A`: the actions
* `t`: the target

The result is a rule that reads pairs of reals. -/
noncomputable def gateRule (t : ℝ) : DataRule (ℝ × ℝ) A := luceRule (gateWeight t)

/-- **Continuity, lexicographic priority, and assistance that matters above the target go
together.**

* `A`: the actions
* `hA`: there are two different actions
* `t`: the target

The result: `gateRule t` obeys the laws of a rule, is continuous, has lexicographic and strict
priority, is Pareto monotone, and assistance matters somewhere among the actions that meet the
target. -/
theorem gateRule_facts (hA : ∃ a b : A, a ≠ b) (t : ℝ) :
    (gateRule t : DataRule (ℝ × ℝ) A).IsRuleOn Set.univ ∧
    ContRule (gateRule t : DataRule (ℝ × ℝ) A) ∧
    LexPriority t (gateRule t : DataRule (ℝ × ℝ) A) ∧
    StrictPriority t (gateRule t : DataRule (ℝ × ℝ) A) ∧
    ParetoMono (gateRule t : DataRule (ℝ × ℝ) A) ∧
    AssistMattersFrom t (gateRule t : DataRule (ℝ × ℝ) A) := by
  have hv : ∀ y, 0 < gateWeight t y := fun _ => Real.exp_pos _
  have hcont : Continuous (gateWeight t) := by
    unfold gateWeight
    fun_prop
  have hlex : LexPriority t (gateRule t : DataRule (ℝ × ℝ) A) := fun l x hm a ha b hb h => by
    refine (luce_lt_iff hv hm ha hb).2 (Real.exp_lt_exp.2 ?_)
    have hb0 : (x b).1 < t := by
      by_contra hn
      rw [max_eq_left (sub_nonpos.2 (not_lt.1 hn))] at h
      exact absurd h (not_lt.2 (le_max_left _ _))
    rw [max_eq_right (sub_pos.2 hb0).le] at h
    have h1 : t - (x a).1 < t - (x b).1 := (le_max_right _ _).trans_lt h
    have h2 : 0 ≤ max 0 ((x a).1 - t) * Real.exp (x a).2 :=
      mul_nonneg (le_max_left _ _) (Real.exp_pos _).le
    rw [min_eq_right (sub_neg.2 hb0).le, max_eq_left (sub_neg.2 hb0).le, zero_mul, add_zero]
    refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right h2)
    exact lt_min (sub_neg.2 hb0) (by linarith)
  refine ⟨luceRule_isRuleOn fun y _ => hv y, luce_cont hv hcont, hlex, strict_of_lex hlex, ?_, ?_⟩
  · refine luce_pareto hv fun y z h1 h2 => Real.exp_le_exp.2 (add_le_add ?_ ?_)
    · exact min_le_min_left 0 (sub_le_sub_right h1 t)
    · exact mul_le_mul (max_le_max_left 0 (sub_le_sub_right h1 t)) (Real.exp_le_exp.2 h2)
        (Real.exp_pos _).le (le_max_left _ _)
  · obtain ⟨a, b, hab⟩ := hA
    obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab ((t + 1, 0) : ℝ × ℝ) (t + 1, 0)
    obtain ⟨x', hxa', hxb'⟩ := exists_pair_data hab ((t + 1, Real.log 2) : ℝ × ℝ) (t + 1, 0)
    have hm := fun z : A → ℝ × ℝ => isMenu_pair (D := Set.univ) hab (x := z) (Set.mem_univ _)
      (Set.mem_univ _)
    refine ⟨[a, b], x, x', hm x, hm x', fun c hc => ?_, a, List.mem_cons_self, fun e => ?_⟩
    · rcases List.mem_pair.1 hc with rfl | rfl
      · rw [hxa, hxa']
        exact ⟨by linarith, rfl⟩
      · rw [hxb, hxb']
        exact ⟨by linarith, rfl⟩
    · have hw : ∀ q : ℝ, gateWeight t (t + 1, q) = Real.exp (Real.exp q) := fun q => by
        show Real.exp (min 0 (t + 1 - t) + max 0 (t + 1 - t) * Real.exp q) = _
        rw [add_sub_cancel_left, min_eq_left zero_le_one, max_eq_right zero_le_one, zero_add,
          one_mul]
      rw [gateRule, (actProb_luceRule_pair _ hab x).1, (actProb_luceRule_pair _ hab x').1, hxa, hxb,
        hxa', hxb', hw, hw, Real.exp_log two_pos, Real.exp_zero,
        div_eq_div_iff (by positivity) (by positivity)] at e
      have h1 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.2 one_lt_two
      nlinarith [Real.exp_pos 1, Real.exp_pos 2]

/-- **The literal claim is false.** The result is that `LiteralPriorityClaim` does not hold. -/
theorem not_literalPriority : ¬ LiteralPriorityClaim := fun h => by
  have hA : ∃ a b : Bool, a ≠ b := ⟨true, false, by decide⟩
  obtain ⟨h1, h2, -, h3, -, h4⟩ := gateRule_facts hA 0
  exact h Bool 0 _ hA h1 ⟨h3, h2, h4⟩

/-! ### The exponential form and the family -/

/-- **The exponential form is continuous.**

* `A`: the actions
* `t`, `α`, `b`, `c`: the target and the factors of `kinkRule`

The result is `ContRule`. -/
theorem kinkRule_cont (t α b c : ℝ) : ContRule (kinkRule t α b c : DataRule (ℝ × ℝ) A) :=
  luce_cont (fun _ => Real.exp_pos _) (by unfold kinkWeight; fun_prop)

/-- **In the exponential form with `0 < α` assistance decides at the target.**

* `A`: the actions
* `hA`: there are two different actions
* `t`, `α`, `b`, `c`: the target and the factors of `kinkRule`
* `hα`: `0 < α`

The result is `AssistDecidesAt`. -/
theorem kinkRule_decides (hA : ∃ a b : A, a ≠ b) (t : ℝ) {α : ℝ} (hα : 0 < α) (b c : ℝ) :
    AssistDecidesAt t (kinkRule t α b c : DataRule (ℝ × ℝ) A) := by
  obtain ⟨a, a', hab⟩ := hA
  obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab ((t, 0) : ℝ × ℝ) (t, 1)
  have hm := isMenu_pair (D := Set.univ) hab (x := x) (Set.mem_univ _) (Set.mem_univ _)
  have ha : a ∈ [a, a'] := List.mem_cons_self
  have hb : a' ∈ [a, a'] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  refine ⟨[a, a'], x, hm, a, ha, a', hb, by rw [hxb], by rw [hxa], ?_⟩
  refine (luce_lt_iff (fun _ => Real.exp_pos _) hm hb ha).2 (Real.exp_lt_exp.2 ?_)
  rw [hxa, hxb]
  simpa using hα

/-- **The exponential form with `0 < α` has no strict priority**, whatever the factors of shortfall
and surplus are: a corollary of `strictPriority_excl`.

* `A`, `hA`, `t`, `α`, `hα`, `b`, `c`: as in `kinkRule_decides`

The result is that `StrictPriority` fails. -/
theorem kinkRule_not_strict (hA : ∃ a b : A, a ≠ b) (t : ℝ) {α : ℝ} (hα : 0 < α) (b c : ℝ) :
    ¬ StrictPriority t (kinkRule t α b c : DataRule (ℝ × ℝ) A) := fun h =>
  strictPriority_excl A t _ ⟨h, kinkRule_cont t α b c, kinkRule_decides hA t hα b c⟩

/-- **When the exponential form has strict priority**: exactly if assistance has no effect and a
shortfall has one.

* `A`: the actions
* `hA`: there are two different actions
* `t`, `α`, `b`, `c`: the target and the factors of `kinkRule`
* `hα`, `hc`: `α` and `c` are not negative

The result is the equivalence. -/
theorem kinkRule_strict_iff (hA : ∃ a b : A, a ≠ b) (t : ℝ) {α b c : ℝ} (hα : 0 ≤ α)
    (hc : 0 ≤ c) : StrictPriority t (kinkRule t α b c : DataRule (ℝ × ℝ) A) ↔ α = 0 ∧ 0 < b := by
  have hv : ∀ y, 0 < kinkWeight t α b c y := fun _ => Real.exp_pos _
  constructor
  · intro h
    have h0 : α = 0 := by
      by_contra hn
      exact kinkRule_not_strict hA t (lt_of_le_of_ne hα (Ne.symm hn)) b c h
    refine ⟨h0, ?_⟩
    obtain ⟨a, a', hab⟩ := hA
    obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab ((t, 0) : ℝ × ℝ) (t - 1, 0)
    have hm := isMenu_pair (D := Set.univ) hab (x := x) (Set.mem_univ _) (Set.mem_univ _)
    have h1 := (luce_lt_iff hv hm List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_singleton_self _))).1
      (h _ x hm a List.mem_cons_self a' (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        (by rw [hxb]; exact sub_one_lt t) (by rw [hxa]))
    rw [hxa, hxb] at h1
    have h2 := Real.exp_lt_exp.1 h1
    have e1 : t - (t - 1) = 1 := by ring
    have e2 : t - 1 - t = -1 := by ring
    simp only [mul_zero, e1, e2, sub_self, max_self, zero_sub, add_zero,
      max_eq_right (zero_le_one' ℝ), max_eq_left (neg_nonpos.2 (zero_le_one' ℝ)), mul_one] at h2
    linarith
  · rintro ⟨rfl, hb⟩ l x hm a ha a' ha' h1 h2
    refine (luce_lt_iff hv hm ha ha').2 (Real.exp_lt_exp.2 ?_)
    rw [zero_mul, zero_mul, max_eq_right (sub_pos.2 h1).le, max_eq_left (sub_neg.2 h1).le,
      max_eq_left (sub_nonpos.2 h2), max_eq_right (sub_nonneg.2 h2)]
    have h3 := mul_pos hb (sub_pos.2 h1)
    have h4 := mul_nonneg hc (sub_nonneg.2 h2)
    linarith

/-- **When the family has strict priority at its reference**: exactly at references at or below
`L_crit`, where the assistance values have weight zero.

* `A`: the actions
* `hA`: there are two different actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `r`: the reference

The result is the equivalence. -/
theorem rule_strict_iff (hA : ∃ a b : A, a ≠ b) {P : Par} (hP : P.Ok) (r : ℝ) :
    StrictPriority r (P.rule r : DataRule (ℝ × ℝ) A) ↔ r ≤ P.crit := by
  have hs := rule_sameOn_kinkRule (A := A) P hP.beta_pos r
  have ht : StrictPriority r (P.rule r : DataRule (ℝ × ℝ) A) ↔
      StrictPriority r (kinkRule r (P.weight r * P.betaA) (P.penalty r + (1 - P.weight r) * P.betaP)
        ((1 - P.weight r) * P.betaP) : DataRule (ℝ × ℝ) A) := by
    constructor <;> intro h l x hm a ha b hb h1 h2
    · rw [← hs l x hm a ha, ← hs l x hm b hb]
      exact h l x hm a ha b hb h1 h2
    · rw [hs l x hm a ha, hs l x hm b hb]
      exact h l x hm a ha b hb h1 h2
  have hw0 : 0 ≤ P.weight r := le_min zero_le_one (le_max_left _ _)
  have hw1 : 0 ≤ (1 - P.weight r) * P.betaP :=
    mul_nonneg (sub_nonneg.2 (min_le_left _ _)) hP.betaP_pos.le
  have hB : 0 < P.penalty r := div_pos (mul_pos hP.betaL_pos hP.scale_pos)
    (lt_max_of_lt_right hP.floor_pos)
  rw [ht, kinkRule_strict_iff hA r (mul_nonneg hw0 hP.betaA_pos.le) hw1]
  constructor
  · rintro ⟨h, -⟩
    by_contra hn
    have h1 : 0 < P.weight r := lt_min one_pos
      (lt_max_of_lt_right (div_pos (sub_pos.2 (not_le.1 hn)) hP.band_pos))
    exact (mul_pos h1 hP.betaA_pos).ne' h
  · intro h
    refine ⟨?_, add_pos_of_pos_of_nonneg hB hw1⟩
    rw [Par.weight, max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) hP.band_pos.le),
      min_eq_right zero_le_one, zero_mul]

/-! ### Each two of the three conditions -/

/-- **A weight that jumps at the target**: `1 + e^q` where the target is met, and 1 below it.

* `t`: the target
* `y`: the datum `(ℓ, q)`

The result is a positive number. -/
noncomputable def jumpWeight (t : ℝ) (y : ℝ × ℝ) : ℝ := if t ≤ y.1 then 1 + Real.exp y.2 else 1

/-- **Each two of strict priority, continuity, and "assistance decides at the target" can be met
together.**

* `A`: the actions
* `hA`: there are two different actions
* `t`: the target

The result is three rules that obey the laws of a rule: `gateRule t` has strict priority and is
continuous; the Luce rule with `jumpWeight t` has strict priority, and assistance decides at the
target; `kinkRule t 1 0 0` is continuous, and assistance decides at the target. -/
theorem priority_each_two (hA : ∃ a b : A, a ≠ b) (t : ℝ) :
    ((gateRule t : DataRule (ℝ × ℝ) A).IsRuleOn Set.univ ∧
      StrictPriority t (gateRule t : DataRule (ℝ × ℝ) A) ∧
      ContRule (gateRule t : DataRule (ℝ × ℝ) A)) ∧
    ((luceRule (jumpWeight t) : DataRule (ℝ × ℝ) A).IsRuleOn Set.univ ∧
      StrictPriority t (luceRule (jumpWeight t) : DataRule (ℝ × ℝ) A) ∧
      AssistDecidesAt t (luceRule (jumpWeight t) : DataRule (ℝ × ℝ) A)) ∧
    ((kinkRule t 1 0 0 : DataRule (ℝ × ℝ) A).IsRuleOn Set.univ ∧
      ContRule (kinkRule t 1 0 0 : DataRule (ℝ × ℝ) A) ∧
      AssistDecidesAt t (kinkRule t 1 0 0 : DataRule (ℝ × ℝ) A)) := by
  obtain ⟨h1, h2, -, h3, -⟩ := gateRule_facts hA t
  have hup : ∀ y : ℝ × ℝ, t ≤ y.1 → jumpWeight t y = 1 + Real.exp y.2 := fun _ h => ite_eq_left h
  have hlow : ∀ y : ℝ × ℝ, y.1 < t → jumpWeight t y = 1 := fun _ h => ite_eq_right (not_le.2 h)
  have hv : ∀ y, 0 < jumpWeight t y := fun y => by
    rcases le_or_gt t y.1 with h | h
    · rw [hup y h]
      exact add_pos one_pos (Real.exp_pos _)
    · rw [hlow y h]
      exact one_pos
  refine ⟨⟨h1, h3, h2⟩, ⟨luceRule_isRuleOn fun y _ => hv y, ?_, ?_⟩,
    luceRule_isRuleOn fun _ _ => Real.exp_pos _, kinkRule_cont t 1 0 0,
    kinkRule_decides hA t one_pos 0 0⟩
  · intro l x hm a ha b hb h h'
    refine (luce_lt_iff hv hm ha hb).2 ?_
    rw [hup _ h', hlow _ h]
    exact lt_add_of_pos_right 1 (Real.exp_pos _)
  · obtain ⟨a, b, hab⟩ := hA
    obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab ((t, 0) : ℝ × ℝ) (t, 1)
    have hm := isMenu_pair (D := Set.univ) hab (x := x) (Set.mem_univ _) (Set.mem_univ _)
    have ha : a ∈ [a, b] := List.mem_cons_self
    have hb : b ∈ [a, b] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
    refine ⟨[a, b], x, hm, a, ha, b, hb, by rw [hxb], by rw [hxa], ?_⟩
    refine (luce_lt_iff hv hm hb ha).2 ?_
    rw [hxa, hxb, hup _ le_rfl, hup _ le_rfl]
    exact add_lt_add_right (Real.exp_lt_exp.2 zero_lt_one) 1

end SafeAgents.Constrained
