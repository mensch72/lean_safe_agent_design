import Trial.Rules.ConstrainedGuarantee
import Trial.Rules.ConstrainedVerdictsNoFun

/-!
# Two more axioms on the constrained rule: lost levels and expected declines (trial, for review)

The versions of the reference (`Trial/Rules/ReferenceVersions.lean`) differ in what they do after a
loss of long-term power, and in how large an expected decline can be. Two candidate axioms say so.
None is required.

* **(K18) A loss against the level that was set earlier counts** (`AxiomK18`). Of two actions with
  the same assistance value, one that keeps or restores the level that was set earlier is more
  probable than one that stays below it.
* **(K19) With a strong penalty the expected decline is small** (`AxiomK19`). For bounded levels,
  assistance values and numbers of actions, and for every `ε > 0`: if the penalty `β_L` is large
  enough, the mean of the long-term power after the choice is at least `min(level at s, ℓ b) − ε` for
  every available action `b`. As for (K7), (K9) and (K10), "the level at `s`" is the reference that
  the rule uses, or the actual long-term power under the law that results.

| axiom | own | greatest | least | power only | soft max | soft mean | level |
|---|---|---|---|---|---|---|---|
| (K18) | no | no | no | no | yes | no | yes |
| (K19), used | yes | yes | yes | yes | yes | yes | yes |
| (K19), actual | yes | yes | yes | no | yes | no | no |

(`K18_verdicts`, `family_K19_used`, `K19_actual_verdicts`.) "Yes" holds for every type of actions and
all numbers of the rule with the signs of `Par.Ok`, "no" for a type of three actions and all these
numbers.

Why (K18) fails for the own version: its reference is the present level, so after a loss it asks for
no more than the present, lower level. From `L_crit + h` on nothing pulls the robot back to the level
before the loss. This holds for every rule, not only for this family: a rule that is defined everywhere and
meets (K7) for the actual level fails (K18) (`not_K1_K7_K18`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `AxiomK18`, `AxiomK19`, `threePoint`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### The two axioms -/

/-- **(K18) A loss against the level that was set earlier counts.** If two available actions have the
same assistance value, one leads below the level `c.level` that was set earlier and the other one to
this level or above it, then the second one is more probable.

* `A`: the actions
* `T`: the rule

The result is a proposition. -/
def AxiomK18 (T : RuleAt A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → ∀ r p, T c r p → ∀ a ∈ c.menu, ∀ b ∈ c.menu,
    c.assist a = c.assist b → c.after a < c.level → c.level ≤ c.after b → p a < p b

/-- **(K19) With a strong penalty the expected decline is small.** For all numbers of the rule, all
bounds `U`, `H`, `N` and every `ε > 0` there is a strength `B₀` of the penalty such that for every
larger one: at every choice point with at most `N` actions, differences of assistance values of at
most `U` and levels of at most `H`, the mean of the long-term power after the choice is at least
`min(x, ℓ b) − ε` for every available action `b`. Here `x` is the level at `s` in the reading `k`, at
most `H`.

* `A`: the actions
* `k`: which level at `s` is meant, the reference used or the actual level
* `T`: the rule, for all its numbers

The result is a proposition. -/
def AxiomK19 (k : LevelKind) (T : Par → RuleAt A) : Prop :=
  ∀ P : Par, P.Ok → ∀ (U H : ℝ) (N : ℕ) (ε : ℝ), 0 < ε → ∃ B₀ : ℝ, ∀ β : ℝ, B₀ ≤ β →
    ∀ c : ChoicePoint A, c.Ok → c.menu.length ≤ N →
      (∀ a ∈ c.menu, ∀ b ∈ c.menu, c.assist a - c.assist b ≤ U) → (∀ a ∈ c.menu, c.after a ≤ H) →
      ∀ r p, T { P with betaL := β } c r p → k.read c r p ≤ H →
        ∀ b ∈ c.menu, min (k.read c r p) (c.after b) - ε ≤ meanOn c.menu p c.after

/-! ### (K19): the positive part -/

/-- The numbers of the rule keep their signs with another positive penalty.

* `P`, `hP`: the numbers of the rule, with the right signs
* `β`, `hβ`: a positive number

The result is `Par.Ok` for the numbers with `β_L = β`. -/
theorem Par.Ok.withPenalty {P : Par} (hP : P.Ok) {β : ℝ} (hβ : 0 < β) :
    ({ P with betaL := β } : Par).Ok :=
  ⟨hP.beta_pos, hP.betaA_pos, hβ, hP.betaP_pos, hP.band_pos, hP.floor_pos, hP.scale_pos⟩

/-- **With a strong penalty the loss of `mean_level_ge_share` is at most `ε`**, for all references of
at most `H`.

* `A`: the actions
* `P`, `hP`: the numbers of the rule, with the right signs
* `U`, `H`, `N`: the bounds of the differences of assistance values, of the reference and of the
  number of actions
* `ε`, `hε`: a positive number

The result is a strength `B₀ ≥ 1` of the penalty from which on the bound holds. -/
theorem loss_small (A : Type) {P : Par} (hP : P.Ok) (U H : ℝ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, 1 ≤ B₀ ∧ ∀ β : ℝ, B₀ ≤ β → ∀ c : ChoicePoint A, c.Ok → c.menu.length ≤ N →
      (∀ a ∈ c.menu, ∀ b ∈ c.menu, c.assist a - c.assist b ≤ U) → ∀ r, r ≤ H → ∀ b ∈ c.menu,
        min r (c.after b) - ε ≤ meanOn c.menu (Par.law { P with betaL := β } c r) c.after := by
  have hW : 0 < max (H - P.crit) P.floor := lt_max_of_lt_right hP.floor_pos
  refine ⟨max 1 ((P.betaA * max U 0 + Real.log N) * max (H - P.crit) P.floor / P.scale / ε),
    le_max_left _ _, fun β hβ c hc hN hU r hr b hb => ?_⟩
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hβ)
  have hn : 0 < c.menu.length := List.length_pos_iff.2 hc.ne_nil
  have hX : P.betaA * U + Real.log c.menu.length ≤ P.betaA * max U 0 + Real.log N :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hP.betaA_pos.le)
      (Real.log_le_log (Nat.cast_pos.2 hn) (Nat.cast_le.2 hN))
  have hX0 : 0 ≤ P.betaA * max U 0 + Real.log N :=
    add_nonneg (mul_nonneg hP.betaA_pos.le (le_max_right _ _)) (Real.log_natCast_nonneg N)
  have hs : 0 < β * P.scale := mul_pos hβ0 hP.scale_pos
  have h1 := mean_level_ge_share (hP.withPenalty hβ0) hc.nodup r hU hb
  have h2 : Par.share { P with betaL := β } U c.menu.length *
      max (r - P.crit) P.floor ≤ ε := by
    have h3 : (P.betaA * max U 0 + Real.log N) * max (H - P.crit) P.floor / P.scale ≤ ε * β := by
      have := (div_le_iff₀ hε).1 ((le_max_right _ _).trans hβ)
      linarith
    calc Par.share { P with betaL := β } U c.menu.length * max (r - P.crit) P.floor
        ≤ (P.betaA * max U 0 + Real.log N) / (β * P.scale) * max (H - P.crit) P.floor :=
          mul_le_mul (div_le_div_of_nonneg_right hX hs.le) (max_le_max_right _ (by linarith))
            (le_max_of_le_right hP.floor_pos.le) (div_nonneg hX0 hs.le)
      _ = (P.betaA * max U 0 + Real.log N) * max (H - P.crit) P.floor / P.scale / β := by
          rw [div_mul_eq_mul_div, div_div, mul_comm β]
      _ ≤ ε := (div_le_iff₀ hβ0).2 h3
  linarith

/-- **Every version meets (K19) for the reference that it uses.**

* `A`: the actions
* `V`: the version of the reference

The result is (K19) in the reading `used`. -/
theorem family_K19_used (V : Version A) : AxiomK19 .used (familyRule V) := by
  intro P hP U H N ε hε
  obtain ⟨B₀, -, h⟩ := loss_small A hP U H N hε
  refine ⟨B₀, fun β hβ c hc hN hU _ r p hp hr b hb => ?_⟩
  obtain ⟨-, rfl⟩ := hp
  exact h β hβ c hc hN hU r hr b hb

/-- Where the reference is the true level (K4), the two readings of (K19) agree.

* `A`: the actions
* `T`: the rule, for all its numbers
* `h4`: (K4) for all numbers with the right signs
* `h`: (K19) for the reference that is used

The result is (K19) for the actual level. -/
theorem K19_actual_of_K4 {T : Par → RuleAt A} (h4 : ∀ P : Par, P.Ok → AxiomK4 (T P))
    (h : AxiomK19 .used T) : AxiomK19 .actual T := by
  intro P hP U H N ε hε
  obtain ⟨B₀, h⟩ := h P hP U H N ε hε
  refine ⟨max B₀ 1, fun β hβ c hc hN hU hH r p hp hr b hb => ?_⟩
  have e : c.present p = r := h4 _ (hP.withPenalty
    (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hβ))) c hc r p hp
  have hr' : c.present p ≤ H := hr
  have h1 := h β ((le_max_left _ _).trans hβ) c hc hN hU hH r p hp (e ▸ hr') b hb
  show min (c.present p) (c.after b) - ε ≤ _
  rw [e]
  exact h1

/-- The soft maximum is at most `H + (log N)/β` if no number is above `H`.

* `A`: the actions
* `β`, `hβ`: the sharpness, positive
* `l`, `hl`: the menu, not empty
* `ℓ`, `H`, `h`: the numbers, none above `H`

The result is the upper bound. -/
theorem softMax_le {β : ℝ} (hβ : 0 < β) {l : List A} (hl : l ≠ []) {ℓ : A → ℝ} {H : ℝ}
    (h : ∀ a ∈ l, ℓ a ≤ H) : softMax β l ℓ ≤ H + Real.log l.length / β := by
  have hN : (0 : ℝ) < l.length := Nat.cast_pos.2 (List.length_pos_iff.2 hl)
  have h1 : (l.map fun b => Real.exp (β * ℓ b)).sum ≤ l.length * Real.exp (β * H) := by
    have := List.sum_le_length_nsmul (l.map fun b => Real.exp (β * ℓ b)) (Real.exp (β * H))
      (fun x hx => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (h a ha) hβ.le))
    rwa [List.length_map, nsmul_eq_mul] at this
  have h2 := Real.log_le_log (sum_exp_pos hl fun b => β * ℓ b) h1
  rw [Real.log_mul hN.ne' (Real.exp_ne_zero _), Real.log_exp] at h2
  rw [softMax, one_div, inv_mul_eq_div, div_le_iff₀ hβ, add_mul, div_mul_cancel₀ _ hβ.ne']
  linarith

/-- **The soft maximum as the reference meets (K19) for the actual level**: it is at least as high as
every level that can be reached.

* `A`: the actions

The result is (K19) in the reading `actual`. -/
theorem softMaxRef_K19_actual : AxiomK19 .actual (familyRule (A := A) softMaxRef) := by
  intro P hP U H N ε hε
  obtain ⟨B₀, -, h⟩ := loss_small A hP U (H + Real.log N / P.beta) N hε
  refine ⟨B₀, fun β hβ c hc hN hU hH r p hp _ b hb => ?_⟩
  obtain ⟨hr, rfl⟩ := hp
  have hn : 0 < c.menu.length := List.length_pos_iff.2 hc.ne_nil
  have e : r = softMax P.beta c.menu c.after := hr
  have h1 : r ≤ H + Real.log N / P.beta := by
    rw [e]
    exact (softMax_le hP.beta_pos hc.ne_nil hH).trans (add_le_add_right
      (div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.2 hn) (Nat.cast_le.2 hN))
        hP.beta_pos.le) _)
  have h2 := h β hβ c hc hN hU r h1 b hb
  have h3 : c.after b ≤ r := by
    rw [e]
    exact le_softMax hP.beta_pos _ hb
  rw [min_eq_right h3] at h2
  exact (sub_le_sub_right (min_le_right _ _) _).trans h2

/-! ### (K18): the positive part -/

/-- If one action leads below the reference and another one further up, with the same assistance
value, the second one is more probable.

* `A`: the actions
* `P`, `hP`: the numbers of the rule, with the right signs
* `c`, `hn`: the choice point; no action is listed twice
* `r`: the reference
* `a`, `b`, `ha`, `hb`: two available actions
* `hq`: they have the same assistance value
* `h1`: `a` leads below the reference
* `h2`: `b` leads further up than `a`

The result is that `b` is more probable. -/
theorem law_lt_of_below {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hn : c.menu.Nodup) {r : ℝ}
    {a b : A} (ha : a ∈ c.menu) (hb : b ∈ c.menu) (hq : c.assist a = c.assist b)
    (h1 : c.after a < r) (h2 : c.after a < c.after b) : P.law c r a < P.law c r b := by
  refine (law_lt_iff hP.beta_pos hn r ha hb).2 ?_
  have hs : 0 ≤ (1 - P.weight r) * P.betaP * (c.after b - c.after a) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 (weight_mem P r).2) hP.betaP_pos.le) (by linarith)
  have hB : P.penalty r * max 0 (r - c.after b) < P.penalty r * max 0 (r - c.after a) :=
    mul_lt_mul_of_pos_left (by
      rw [max_eq_right (sub_nonneg.2 h1.le)]
      exact max_lt (by linarith) (by linarith)) (penalty_pos hP r)
  rw [Par.net_eq, Par.net_eq, hq]
  linarith

/-- **The level that was set earlier, as the reference, meets (K18).**

* `A`: the actions
* `P`, `hP`: the numbers of the rule, with the right signs

The result is (K18). -/
theorem stateLevel_K18 {P : Par} (hP : P.Ok) : AxiomK18 (familyRule (A := A) stateLevel P) := by
  intro c hc r p hp a ha b hb hq h1 h2
  obtain ⟨hr, rfl⟩ := hp
  have e : r = c.level := hr
  exact law_lt_of_below hP hc.nodup ha hb hq (e ▸ h1) (h1.trans_le h2)

/-- **The soft maximum as the reference meets (K18).**

* `A`: the actions
* `P`, `hP`: the numbers of the rule, with the right signs

The result is (K18). -/
theorem softMaxRef_K18 {P : Par} (hP : P.Ok) : AxiomK18 (familyRule (A := A) softMaxRef P) := by
  intro c hc r p hp a ha b hb hq h1 h2
  obtain ⟨hr, rfl⟩ := hp
  have e : r = softMax P.beta c.menu c.after := hr
  have h3 : c.after b ≤ r := by
    rw [e]
    exact le_softMax hP.beta_pos _ hb
  exact law_lt_of_below hP hc.nodup ha hb hq ((h1.trans_le h2).trans_le h3) (h1.trans_le h2)

/-! ### (K18): exclusions -/

/-- **(K7) for the actual level excludes (K18).** No rule is defined at every choice point, chooses
by the assistance values alone as soon as every available action keeps the present long-term power
(from `L_crit + h` on), and prefers the actions that restore a higher level that was set earlier.

* `A`: the actions
* `a`, `b`, `hab`: two different actions
* `P`: the numbers of the rule, read for `L_crit + h` and `β_A`
* `T`: the rule
* `h1`: (K1)
* `h7`: (K7) for the actual level

The result is that (K18) fails. -/
theorem not_K1_K7_K18 {a b : A} (hab : a ≠ b) {P : Par} {T : RuleAt A} (h1 : AxiomK1 T)
    (h7 : AxiomK7 P .actual T) : ¬ AxiomK18 T := by
  classical
  intro h18
  let c : ChoicePoint A :=
    { menu := [a, b], after := fun x => if x = a then P.crit + P.band else P.crit + P.band + 1
      assist := fun _ => 0, present := fun _ => P.crit + P.band, level := P.crit + P.band + 1 }
  have hc : c.Ok := ⟨List.cons_ne_nil _ _, by simp [c, hab], continuousOn_const⟩
  obtain ⟨r, p, hT⟩ := h1 c hc
  have ha : c.after a = P.crit + P.band := ite_eq_left rfl
  have hb : c.after b = P.crit + P.band + 1 := ite_eq_right hab.symm
  have hma : a ∈ c.menu := by simp [c]
  have hmb : b ∈ c.menu := by simp [c]
  have e1 := h7 c hc r p hT le_rfl (fun x hx => by
    show P.crit + P.band ≤ c.after x
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha.ge
    · rw [List.mem_singleton.1 hx, hb]
      exact (lt_add_one _).le) a hma b hmb
  have e2 : p a = p b := mul_right_cancel₀ (Real.exp_ne_zero (P.betaA * 0)) e1
  have e3 := h18 c hc r p hT a hma b hmb rfl (by rw [ha]; exact lt_add_one _) (by rw [hb])
  linarith

/-- **Own, its greatest and its least solution fail (K18).**

* `P`, `hP`: the numbers of the rule, with the right signs

The result is the list of the three statements. -/
theorem own_not_K18 {P : Par} (hP : P.Ok) :
    ¬ AxiomK18 (familyRule (A := Fin 3) own P) ∧
    ¬ AxiomK18 (familyRule (A := Fin 3) ownGreatest P) ∧
    ¬ AxiomK18 (familyRule (A := Fin 3) ownLeast P) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨g1, -, g7, -⟩ := own_meets (A := Fin 3) hP
  obtain ⟨k1, -, -, k7, -⟩ := ownGreatest_meets (A := Fin 3) hP
  obtain ⟨l1, -, -, l7, -⟩ := ownLeast_meets (A := Fin 3) hP
  exact ⟨not_K1_K7_K18 h01 g1 (g7 _), not_K1_K7_K18 h01 k1 (k7 _), not_K1_K7_K18 h01 l1 (l7 _)⟩

/-- **Power only fails (K18)**: with a constant present function its reference is that constant.

* `P`, `hP`: the numbers of the rule, with the right signs

The result is the negated statement. -/
theorem powerOnly_not_K18 {P : Par} (hP : P.Ok) :
    ¬ AxiomK18 (familyRule (A := Fin 3) powerOnly P) := by
  intro h
  have hb := (base_ge hP).1
  have h1 := h (pairPoint P.base (P.base + 1) 0 0 (fun _ => P.base) (P.base + 1))
    (pairPoint_ok continuous_const) P.base _ ⟨rfl, rfl⟩ 0 List.mem_cons_self 1
    (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) rfl (lt_add_one P.base) le_rfl
  rw [pair_law_one hP, pair_law hP _ _ _ _ _ _ hb, max_eq_left (by linarith : P.base - P.base ≤ 0),
    max_eq_left (by linarith : P.base - (P.base + 1) ≤ 0), sub_zero, mul_zero, mul_zero, sub_zero,
    Real.sigmoid_zero] at h1
  norm_num at h1

/-! ### A point whose soft mean is one of its levels -/

/-- **A choice point with three actions whose soft mean is the level after the action 0.** The numbers
`exp(β ℓ)` are `1`, `3/2` and `1/2` times that of the action 0, so their mean is that of the action 0.

* `P`: the numbers of the rule, read for `Par.base` and for `β`

The result is the choice point: the assistance values are 0, and both the present long-term power and
the level that was set earlier are the level after the action 1. -/
noncomputable def threePoint (P : Par) : ChoicePoint (Fin 3) where
  menu := [0, 1, 2]
  after := ![P.base, P.base + Real.log (3 / 2) / P.beta, P.base - Real.log 2 / P.beta]
  assist := fun _ => 0
  present := fun _ => P.base + Real.log (3 / 2) / P.beta
  level := P.base + Real.log (3 / 2) / P.beta

/-- `threePoint` meets `ChoicePoint.Ok`.

* `P`: the numbers of the rule

The result is `ChoicePoint.Ok`. -/
theorem threePoint_ok (P : Par) : (threePoint P).Ok :=
  ⟨List.cons_ne_nil _ _, by show [(0 : Fin 3), 1, 2].Nodup; decide, continuousOn_const⟩

/-- **The soft mean of `threePoint` is the level after the action 0.**

* `P`, `hP`: the numbers of the rule, with the right signs

The result is that value. -/
theorem threePoint_softMean {P : Par} (hP : P.Ok) :
    softMean P.beta (threePoint P).menu (threePoint P).after = P.base := by
  have hβ := hP.beta_pos
  have e1 : P.beta * (P.base + Real.log (3 / 2) / P.beta) = P.beta * P.base + Real.log (3 / 2) := by
    rw [mul_add, mul_div_cancel₀ _ hβ.ne']
  have e2 : P.beta * (P.base - Real.log 2 / P.beta) = P.beta * P.base - Real.log 2 := by
    rw [mul_sub, mul_div_cancel₀ _ hβ.ne']
  have h : ((threePoint P).menu.map fun b => Real.exp (P.beta * (threePoint P).after b)).sum =
      3 * Real.exp (P.beta * P.base) := by
    show Real.exp (P.beta * P.base) + (Real.exp (P.beta * (P.base + Real.log (3 / 2) / P.beta)) +
      (Real.exp (P.beta * (P.base - Real.log 2 / P.beta)) + 0)) = _
    rw [e1, e2, Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    ring
  have hl : ((threePoint P).menu.length : ℝ) = 3 := by
    show ((3 : ℕ) : ℝ) = 3
    norm_num
  rw [softMean, h, hl, mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0), Real.log_exp, one_div,
    inv_mul_cancel_left₀ hβ.ne']

/-- At `threePoint` with the reference `Par.base` the first two actions are equally probable.

* `P`, `hP`: the numbers of the rule, with the right signs

The result is that equation. -/
theorem threePoint_same {P : Par} (hP : P.Ok) :
    P.law (threePoint P) P.base 0 = P.law (threePoint P) P.base 1 := by
  have hb := (base_ge hP).1
  have h : 0 < Real.log (3 / 2) / P.beta := div_pos (Real.log_pos (by norm_num)) hP.beta_pos
  refine (law_eq_iff hP.beta_pos (threePoint_ok P).nodup P.base (by show (0 : Fin 3) ∈ [0, 1, 2]; decide)
    (by show (1 : Fin 3) ∈ [0, 1, 2]; decide)).2 ?_
  rw [net_high hP _ hb, net_high hP _ hb]
  show P.betaA * 0 - P.penalty P.base * max 0 (P.base - P.base) =
    P.betaA * 0 - P.penalty P.base * max 0 (P.base - (P.base + Real.log (3 / 2) / P.beta))
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]

/-- **The soft mean as the reference fails (K18).**

* `P`, `hP`: the numbers of the rule, with the right signs

The result is the negated statement. -/
theorem softMeanRef_not_K18 {P : Par} (hP : P.Ok) :
    ¬ AxiomK18 (familyRule (A := Fin 3) softMeanRef P) := by
  intro h
  have hg : 0 < Real.log (3 / 2) / P.beta := div_pos (Real.log_pos (by norm_num)) hP.beta_pos
  have h1 := h (threePoint P) (threePoint_ok P) P.base _ ⟨(threePoint_softMean hP).symm, rfl⟩ 0
    (by show (0 : Fin 3) ∈ [0, 1, 2]; decide) 1 (by show (1 : Fin 3) ∈ [0, 1, 2]; decide) rfl
    (by show P.base < P.base + _; linarith) le_rfl
  exact h1.ne (threePoint_same hP)

/-! ### (K19) for the actual level: the negative part -/

/-- Finitely many numbers have a lower and an upper bound.

* `A`: the actions
* `l`: the menu
* `f`: the numbers

The result is a pair of bounds. -/
theorem exists_bounds {A : Type} (l : List A) (f : A → ℝ) :
    ∃ m M : ℝ, ∀ a ∈ l, m ≤ f a ∧ f a ≤ M := by
  induction l with
  | nil => exact ⟨0, 0, fun a ha => absurd ha List.not_mem_nil⟩
  | cons b l ih =>
    obtain ⟨m, M, h⟩ := ih
    refine ⟨min m (f b), max M (f b), fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · exact ⟨(min_le_left _ _).trans (h a ha).1, (h a ha).2.trans (le_max_left _ _)⟩

/-- **A version that uses a lower reference than the actual level fails (K19) for the actual level.**

* `A`: the actions (implicit)
* `P`, `hP`: the numbers of the rule, with the right signs
* `V`: the version
* `c`, `hc`: a choice point
* `r`: a reference that the version allows at `c` for every strength of the penalty
* `b`, `hb`: an available action
* `g`, `hg`: a positive number
* `hV`: the version allows `r` for every strength of the penalty
* `h`: for every strength the mean is at least `g` below `min(level, ℓ b)`

The result is the negated statement. -/
theorem not_K19_actual {A : Type} {P : Par} (hP : P.Ok) {V : Version A} {c : ChoicePoint A}
    (hc : c.Ok) {r : ℝ} {b : A} (hb : b ∈ c.menu) {g : ℝ} (hg : 0 < g)
    (hV : ∀ β : ℝ, 0 < β → V { P with betaL := β } c r)
    (h : ∀ β : ℝ, 0 < β → meanOn c.menu (Par.law { P with betaL := β } c r) c.after + g ≤
      min (c.present (Par.law { P with betaL := β } c r)) (c.after b)) :
    ¬ AxiomK19 .actual (familyRule V) := by
  intro hK
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ a ∈ c.menu, ∀ b ∈ c.menu, c.assist a - c.assist b ≤ U := by
    obtain ⟨m, M, hM⟩ := exists_bounds c.menu c.assist
    exact ⟨M - m, fun a ha b hb => sub_le_sub (hM a ha).2 (hM b hb).1⟩
  obtain ⟨_, H1, hH1⟩ := exists_bounds c.menu c.after
  obtain ⟨m, H2, hH2⟩ := present_bounded hc
  obtain ⟨B₀, hB⟩ := hK P hP U (max H1 H2) c.menu.length (g / 2) (half_pos hg)
  have hβ : 0 < max B₀ 1 := lt_max_of_lt_right one_pos
  have h1 := hB (max B₀ 1) (le_max_left _ _) c hc le_rfl hU
    (fun a ha => (hH1 a ha).2.trans (le_max_left _ _)) r _ ⟨hV _ hβ, rfl⟩
    ((hH2 _ (law_mem (P := { P with betaL := max B₀ 1 }) hP.beta_pos hc.ne_nil hc.nodup r)).2.trans
      (le_max_right _ _)) b hb
  have h2 := h _ hβ
  have h3 : LevelKind.actual.read c r (Par.law { P with betaL := max B₀ 1 } c r) =
      c.present (Par.law { P with betaL := max B₀ 1 } c r) := rfl
  rw [h3] at h1
  linarith

/-- At a point with two actions the mean of the levels reads the probability of the first one.

* `P`, `hP`: the numbers of the rule, with the right signs
* `x`, `y`, `q`, `q'`, `Λ`, `v`: the data of the point
* `r`: the reference
* `h`: the first action has the probability 1/2

The result is the mean `(x + y)/2`. -/
theorem pair_mean_half {P : Par} (hP : P.Ok) {x y q q' v r : ℝ} {Λ : (Fin 3 → ℝ) → ℝ}
    (h : P.law (pairPoint x y q q' Λ v) r 0 = 1 / 2) :
    meanOn (pairPoint x y q q' Λ v).menu (P.law (pairPoint x y q q' Λ v) r)
      (pairPoint x y q q' Λ v).after = (x + y) / 2 := by
  show P.law (pairPoint x y q q' Λ v) r 0 * x + (P.law (pairPoint x y q q' Λ v) r 1 * y + 0) = _
  rw [pair_law_one hP, h]
  ring

/-- At a point with the levels `Par.base` and `Par.base + 1` and equal assistance values, the
reference `Par.base` gives both actions the probability 1/2.

* `P`, `hP`: the numbers of the rule, with the right signs
* `Λ`, `v`: the present function and the level that was set earlier

The result is the probability 1/2 of the action 0. -/
theorem pair_base_half {P : Par} (hP : P.Ok) (Λ : (Fin 3 → ℝ) → ℝ) (v : ℝ) :
    P.law (pairPoint P.base (P.base + 1) 0 0 Λ v) P.base 0 = 1 / 2 := by
  rw [pair_law hP _ _ _ _ _ _ (base_ge hP).1, max_eq_left (by linarith : P.base - P.base ≤ 0),
    max_eq_left (by linarith : P.base - (P.base + 1) ≤ 0), sub_zero, mul_zero, mul_zero, sub_zero,
    Real.sigmoid_zero]
  norm_num

/-- **The level that was set earlier, as the reference, fails (K19) for the actual level.**

* `P`, `hP`: the numbers of the rule, with the right signs

The result is the negated statement. -/
theorem stateLevel_not_K19_actual {P : Par} (hP : P.Ok) :
    ¬ AxiomK19 .actual (familyRule (A := Fin 3) stateLevel) := by
  refine not_K19_actual hP (V := stateLevel)
    (c := pairPoint P.base (P.base + 1) 0 0 (fun _ => P.base + 1) P.base)
    (pairPoint_ok continuous_const) (r := P.base) (b := 1)
    (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) one_half_pos (fun _ _ => rfl)
    fun β hβ => ?_
  have e1 : Par.law { P with betaL := β }
      (pairPoint P.base (P.base + 1) 0 0 (fun _ => P.base + 1) P.base) P.base 0 = 1 / 2 :=
    pair_base_half (hP.withPenalty hβ) _ _
  rw [pair_mean_half (hP.withPenalty hβ) e1]
  show (P.base + (P.base + 1)) / 2 + 1 / 2 ≤ min (P.base + 1) (P.base + 1)
  rw [min_self]
  linarith

/-- **Power only fails (K19) for the actual level.** The present function of the example is
`Par.base` at the law of the choice for power alone, and `Par.base + 1` where both actions have the
probability 1/2.

* `P`, `hP`: the numbers of the rule, with the right signs

The result is the negated statement. -/
theorem powerOnly_not_K19_actual {P : Par} (hP : P.Ok) :
    ¬ AxiomK19 .actual (familyRule (A := Fin 3) powerOnly) := by
  have hz := sigmoid_lt_half (neg_neg_of_pos hP.betaP_pos)
  let Λ : (Fin 3 → ℝ) → ℝ := fun p =>
    P.base + (p 0 - Real.sigmoid (-P.betaP)) / (1 / 2 - Real.sigmoid (-P.betaP))
  have hΛ : Continuous Λ :=
    continuous_const.add (((continuous_apply 0).sub continuous_const).div_const _)
  refine not_K19_actual hP (V := powerOnly) (c := pairPoint P.base (P.base + 1) 0 0 Λ 0)
    (pairPoint_ok hΛ) (r := P.base) (b := 1)
    (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)) one_half_pos (fun β _ => ?_)
    fun β hβ => ?_
  · have e0 : powerChoice { P with betaL := β } (pairPoint P.base (P.base + 1) 0 0 Λ 0) 0 =
        Real.sigmoid (-P.betaP) := by
      rw [powerChoice_two _ (by decide : (0 : Fin 3) ≠ 1) rfl]
      refine congrArg Real.sigmoid ?_
      show P.betaP * P.base - P.betaP * (P.base + 1) = _
      ring
    show P.base = P.base + (powerChoice { P with betaL := β } _ 0 - Real.sigmoid (-P.betaP)) / _
    rw [e0, sub_self, zero_div, add_zero]
  · have e1 : Par.law { P with betaL := β } (pairPoint P.base (P.base + 1) 0 0 Λ 0) P.base 0 =
        1 / 2 := pair_base_half (hP.withPenalty hβ) Λ 0
    rw [pair_mean_half (hP.withPenalty hβ) e1]
    show (P.base + (P.base + 1)) / 2 + 1 / 2 ≤ min (P.base + (Par.law { P with betaL := β }
      (pairPoint P.base (P.base + 1) 0 0 Λ 0) P.base 0 - Real.sigmoid (-P.betaP)) / _) (P.base + 1)
    rw [e1, div_self (by linarith), min_self]
    linarith

/-- **The soft mean as the reference fails (K19) for the actual level.**

* `P`, `hP`: the numbers of the rule, with the right signs

The result is the negated statement. -/
theorem softMeanRef_not_K19_actual {P : Par} (hP : P.Ok) :
    ¬ AxiomK19 .actual (familyRule (A := Fin 3) softMeanRef) := by
  have hg : 0 < Real.log (3 / 2) / P.beta := div_pos (Real.log_pos (by norm_num)) hP.beta_pos
  have hd : 0 < Real.log 2 / P.beta := div_pos (Real.log_pos (by norm_num)) hP.beta_pos
  refine not_K19_actual hP (V := softMeanRef) (threePoint_ok P) (r := P.base) (b := 1)
    (by show (1 : Fin 3) ∈ [0, 1, 2]; decide) (half_pos hg)
    (fun β hβ => (threePoint_softMean hP).symm) fun β hβ => ?_
  have e := threePoint_same (hP.withPenalty hβ)
  have hm := law_mem (P := { P with betaL := β }) hP.beta_pos (threePoint_ok P).ne_nil
    (threePoint_ok P).nodup P.base
  have h2 : 0 ≤ Par.law { P with betaL := β } (threePoint P) P.base 2 := hm.1 2
  have h3 : Par.law { P with betaL := β } (threePoint P) P.base 0 +
      (Par.law { P with betaL := β } (threePoint P) P.base 1 +
        (Par.law { P with betaL := β } (threePoint P) P.base 2 + 0)) = 1 := hm.2.2
  have e' : Par.law { P with betaL := β } (threePoint P) P.base 0 =
      Par.law { P with betaL := β } (threePoint P) P.base 1 := e
  show Par.law { P with betaL := β } (threePoint P) P.base 0 * P.base +
      (Par.law { P with betaL := β } (threePoint P) P.base 1 *
        (P.base + Real.log (3 / 2) / P.beta) +
        (Par.law { P with betaL := β } (threePoint P) P.base 2 * (P.base - Real.log 2 / P.beta) +
          0)) + Real.log (3 / 2) / P.beta / 2 ≤
    min (P.base + Real.log (3 / 2) / P.beta) (P.base + Real.log (3 / 2) / P.beta)
  rw [min_self]
  generalize Real.log (3 / 2) / P.beta = g at *
  generalize Real.log 2 / P.beta = d at *
  generalize Par.law { P with betaL := β } (threePoint P) P.base 0 = x at *
  generalize Par.law { P with betaL := β } (threePoint P) P.base 1 = y at *
  generalize Par.law { P with betaL := β } (threePoint P) P.base 2 = z at *
  subst e'
  have hz : z = 1 - 2 * x := by linarith
  have hx : 2 * x ≤ 1 := by linarith
  have h5 : 0 ≤ z * d := mul_nonneg h2 hd.le
  have h6 : x * g ≤ g / 2 := by
    have := mul_le_mul_of_nonneg_right hx hg.le
    linarith
  have h7 : x * P.base + (x * (P.base + g) + (z * (P.base - d) + 0)) =
      P.base + x * g - z * d := by
    rw [hz]
    ring
  linarith

/-! ### The verdicts together -/

/-- **The verdicts on (K18).** For all numbers of the rule: yes for the soft maximum and for the
level that was set earlier, on every type of actions; no for the other five versions, on a type of
three actions.

* `P`, `hP`: the numbers of the rule, with the right signs

The result is the list of the verdicts. -/
theorem K18_verdicts {P : Par} (hP : P.Ok) :
    (∀ A : Type, AxiomK18 (familyRule (A := A) softMaxRef P)) ∧
    (∀ A : Type, AxiomK18 (familyRule (A := A) stateLevel P)) ∧
    ¬ AxiomK18 (familyRule (A := Fin 3) own P) ∧
    ¬ AxiomK18 (familyRule (A := Fin 3) ownGreatest P) ∧
    ¬ AxiomK18 (familyRule (A := Fin 3) ownLeast P) ∧
    ¬ AxiomK18 (familyRule (A := Fin 3) powerOnly P) ∧
    ¬ AxiomK18 (familyRule (A := Fin 3) softMeanRef P) :=
  ⟨fun _ => softMaxRef_K18 hP, fun _ => stateLevel_K18 hP, (own_not_K18 hP).1, (own_not_K18 hP).2.1,
    (own_not_K18 hP).2.2, powerOnly_not_K18 hP, softMeanRef_not_K18 hP⟩

/-- **The verdicts on (K19) for the actual level.** Yes for the own version, its greatest and its
least solution and for the soft maximum, on every type of actions; no for the other three versions,
on a type of three actions. For the reference that is used every version meets it
(`family_K19_used`).

The result is the list of the verdicts. -/
theorem K19_actual_verdicts :
    (∀ A : Type, AxiomK19 .actual (familyRule (A := A) own)) ∧
    (∀ A : Type, AxiomK19 .actual (familyRule (A := A) ownGreatest)) ∧
    (∀ A : Type, AxiomK19 .actual (familyRule (A := A) ownLeast)) ∧
    (∀ A : Type, AxiomK19 .actual (familyRule (A := A) softMaxRef)) ∧
    ¬ AxiomK19 .actual (familyRule (A := Fin 3) powerOnly) ∧
    ¬ AxiomK19 .actual (familyRule (A := Fin 3) softMeanRef) ∧
    ¬ AxiomK19 .actual (familyRule (A := Fin 3) stateLevel) := by
  have hP : (⟨1, 1, 1, 1, 0, 1, 1, 1⟩ : Par).Ok :=
    ⟨one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, one_pos⟩
  exact ⟨fun _ => K19_actual_of_K4 (fun _ h => (own_meets h).2.1) (family_K19_used _),
    fun _ => K19_actual_of_K4 (fun _ h => (ownGreatest_meets h).2.2.1) (family_K19_used _),
    fun _ => K19_actual_of_K4 (fun _ h => (ownLeast_meets h).2.2.1) (family_K19_used _),
    fun _ => softMaxRef_K19_actual, powerOnly_not_K19_actual hP, softMeanRef_not_K19_actual hP,
    stateLevel_not_K19_actual hP⟩

end SafeAgents.Constrained
