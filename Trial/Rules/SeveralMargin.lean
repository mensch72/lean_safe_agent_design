import Trial.Rules.SeveralFormIff
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Trial: Several constraints: how their weights may depend on the margin above the critical level

`SeveralForm.lean` gives the form of a rule at one reference. This file asks how its factors may
depend on the **margin** `m`: how far the long-term power at the present state lies above the
critical level `L_crit`. The first question is the open point of ruling 91: does another constraint,
as steerability, keep its weight when the margin goes to 0, or does it give way to long-term power?

One constraint `p` is long-term power. The level of `p` after an action is counted from `L_crit`, so
it is the margin that the action leaves, and its target is the present margin `m` (`aimAt`). A rule
that reads the margin is a family of rules, one for each `m > 0`; in `marginRule` each has the form
`exp(α(m) q + ∑_i (c_i(m) max(0, x_i − t_i) − b_i(m) max(0, t_i − x_i)))`.

**Axioms on the family, and what each asks of the factors** (`F`, functions of the margin)

| axiom | in words | exact condition |
|---|---|---|
| `OnlyShares p` | only the share of the margin that an action leaves counts | `onlyShares_iff` |
| `Protects p Δ` | the last of the margin outweighs `Δ` units of all else | `protects_iff` |
| `FinitePenalty p` | the odds against a loss of one unit are bounded | `finitePenalty_iff` |
| `Stays j` | the constraint `j` keeps its weight at every margin | `stays_iff` |
| `AssistStays` | assistance keeps its weight at every margin | `assistStays_iff` |

* `onlyShares_iff`: all factors are constant but those of long-term power, which are `b_p(1)/m` and
  `c_p(1)/m`.
* `protects_iff`: `Δ (α(m) + ∑_{j ≠ p} max(b_j(m), c_j(m))) ≤ m b_p(m)` for all `m > 0`.
* `finitePenalty_iff`: `b_p` is bounded. `stays_iff`, `assistStays_iff`: `b_j`, or `α`, has a
  positive lower bound.

`SeveralVersions.lean` draws the consequences: three of the axioms exclude each other, and two
versions with their verdicts.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `aimAt`, `Factors`, `Factors.Ok`, `Factors.others`, `marginRule`, `scaleAt`, `OnlyShares`,
`Protects`, `FinitePenalty`, `Stays`, `AssistStays`.
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-! ### Rules that read the margin -/

/-- **The targets at the margin `m`**: the target of `p` is the present margin, the others are
fixed.

* `I`, `[DecidableEq I]`: the constraints
* `p`: the constraint that stands for long-term power
* `t`: the targets of the others (the value at `p` is not read)
* `m`: the margin

The result gives each constraint its target. -/
def aimAt [DecidableEq I] (p : I) (t : I → ℝ) (m : ℝ) : I → ℝ := Function.update t p m

/-- **The factors of a rule as functions of the margin.**

* `I`: the constraints -/
structure Factors (I : Type) where
  /-- `α(m)`: the factor of assistance -/
  assist : ℝ → ℝ
  /-- `b_i(m)`: the factor of the shortfall of the constraint `i` -/
  short : ℝ → I → ℝ
  /-- `c_i(m)`: the factor of the surplus of the constraint `i` -/
  surplus : ℝ → I → ℝ

/-- **No factor is negative** at a positive margin.

* `I`: the constraints
* `F`: the factors

The result is a proposition. -/
structure Factors.Ok (F : Factors I) : Prop where
  /-- the factor of assistance

  * `I`, `F`: as in `Factors.Ok`
  * `self`: the proof of the signs
  * `m`: the margin -/
  assist_nonneg : ∀ m, 0 < m → 0 ≤ F.assist m
  /-- the factors of the shortfalls

  * `I`, `F`: as in `Factors.Ok`
  * `self`: the proof of the signs
  * `m`, `i`: the margin and the constraint -/
  short_nonneg : ∀ m, 0 < m → ∀ i, 0 ≤ F.short m i
  /-- the factors of the surpluses

  * `I`, `F`: as in `Factors.Ok`
  * `self`: the proof of the signs
  * `m`, `i`: the margin and the constraint -/
  surplus_nonneg : ∀ m, 0 < m → ∀ i, 0 ≤ F.surplus m i

/-- **The rule at the margin `m`** with given factors.

* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `p`: the constraint that stands for long-term power
* `t`: the targets of the others
* `F`: the factors
* `m`: the margin

The result is a rule on the data of the actions; the level of `p` is the margin that an action
leaves. -/
noncomputable def marginRule [Fintype I] [DecidableEq I] (p : I) (t : I → ℝ) (F : Factors I)
    (m : ℝ) : DataRule (ManyData I) A :=
  severalRule (aimAt p t m) (F.assist m) (F.short m) (F.surplus m)

/-- **The margin that an action leaves, multiplied by `s`**; the other data unchanged.

* `I`, `[DecidableEq I]`: the constraints
* `p`: the constraint that stands for long-term power
* `s`: the factor
* `y`: the data of an action

The result is the changed data. -/
def scaleAt [DecidableEq I] (p : I) (s : ℝ) (y : ManyData I) : ManyData I :=
  (Function.update y.1 p (s * y.1 p), y.2)

/-! ### The axioms -/

/-- **Only the share of the margin counts**: if the present margin and all margins that the actions
leave are multiplied by the same factor, the probabilities stay the same.

* `I`, `[DecidableEq I]`, `A`: the constraints and the actions
* `p`: the constraint that stands for long-term power
* `R`: the rule at each margin

The result is a proposition. -/
def OnlyShares [DecidableEq I] (p : I) (R : ℝ → DataRule (ManyData I) A) : Prop :=
  ∀ m s : ℝ, 0 < m → 0 < s → ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l,
    actProb (R (s * m)) l (fun a => scaleAt p s (x a)) a = actProb (R m) l x a

/-- **The last of the margin outweighs `Δ` units of everything else**: an action that leaves no
margin is at most as probable as one that keeps the margin, if it brings at most `Δ` units more of
assistance and of the level of every other constraint.

* `I`, `A`: the constraints and the actions
* `p`: the constraint that stands for long-term power
* `Δ`: the number of units
* `R`: the rule at each margin

The result is a proposition. -/
def Protects (p : I) (Δ : ℝ) (R : ℝ → DataRule (ManyData I) A) : Prop :=
  ∀ m : ℝ, 0 < m → ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, (x a).1 p ≤ 0 → m ≤ (x b).1 p →
    (∀ j, j ≠ p → (x a).1 j ≤ (x b).1 j + Δ) → (x a).2 ≤ (x b).2 + Δ →
      actProb (R m) l x a ≤ actProb (R m) l x b

/-- **The penalty stays finite**: of two actions that differ only in long-term power, the one that
keeps the margin is at most `B` times as probable as the one that takes one unit from it, for all
margins.

* `I`, `A`: the constraints and the actions
* `p`: the constraint that stands for long-term power
* `R`: the rule at each margin

The result is a proposition. -/
def FinitePenalty (p : I) (R : ℝ → DataRule (ManyData I) A) : Prop :=
  ∃ B : ℝ, ∀ m : ℝ, 0 < m → ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, (x a).1 p = m - 1 →
    (x b).1 p = m → (∀ j, j ≠ p → (x a).1 j = (x b).1 j) → (x a).2 = (x b).2 →
      actProb (R m) l x b ≤ B * actProb (R m) l x a

/-- **The constraint `j` keeps its weight at every margin**: of two actions that differ only in the
level of `j`, the one that meets the target of `j` is at least `ρ > 1` times as probable as the one
that lies one unit below it.

* `I`, `A`: the constraints and the actions
* `t`: the targets
* `j`: the constraint
* `R`: the rule at each margin

The result is a proposition. -/
def Stays (t : I → ℝ) (j : I) (R : ℝ → DataRule (ManyData I) A) : Prop :=
  ∃ ρ : ℝ, 1 < ρ ∧ ∀ m : ℝ, 0 < m → ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l,
    (x a).1 j = t j - 1 → (x b).1 j = t j → (∀ i, i ≠ j → (x a).1 i = (x b).1 i) →
      (x a).2 = (x b).2 → ρ * actProb (R m) l x a ≤ actProb (R m) l x b

/-- **Assistance keeps its weight at every margin**: of two actions with the same levels, the one
that gives one unit more of assistance is at least `ρ > 1` times as probable.

* `I`, `A`: the constraints and the actions
* `R`: the rule at each margin

The result is a proposition. -/
def AssistStays (R : ℝ → DataRule (ManyData I) A) : Prop :=
  ∃ ρ : ℝ, 1 < ρ ∧ ∀ m : ℝ, 0 < m → ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l,
    (x a).1 = (x b).1 → (x b).2 = (x a).2 + 1 → ρ * actProb (R m) l x a ≤ actProb (R m) l x b

/-! ### Comparing two actions -/

/-- of two actions of a Luce rule, one is at most `B` times as probable as the other exactly if its
weight is at most `B` times the other weight.

* `hv`, `hm`, `ha`, `hb`: `∀ (y : V), 0 < v y`; `IsMenu Set.univ l x`; `a ∈ l`; `b ∈ l`
* `V`, `A`: the data and the actions (implicit)
* `v`: the weights (implicit), with `hv`: positive
* `l`, `x`: the menu (implicit), with `hm`: it is one
* `a`, `b`: two of its actions (implicit), with `ha`, `hb`
* `B`: the factor

The result is the equivalence. -/
theorem luce_le_iff {V : Type} {v : V → ℝ} (hv : ∀ y, 0 < v y) {l : List A} {x : A → V}
    (hm : IsMenu Set.univ l x) {a b : A} (ha : a ∈ l) (hb : b ∈ l) (B : ℝ) :
    actProb (luceRule v) l x b ≤ B * actProb (luceRule v) l x a ↔ v (x b) ≤ B * v (x a) := by
  rw [actProb_luceRule v hm.nodup x ha, actProb_luceRule v hm.nodup x hb, ← mul_div_assoc]
  exact div_le_div_iff_of_pos_right (sum_map_pos_of_pos hm.ne_nil fun c _ => hv _)

/-- the weights of two data that differ in one level only.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `h`, `h2`: `∀ (j : I), j ≠ i → z.1 j = y.1 j`; `z.2 = y.2`
* `t`, `α`, `b`, `c`: the targets and the factors
* `y`, `z`: the data (implicit)
* `i`: the constraint in which they may differ (implicit), with `h`: elsewhere the levels are equal,
  `h2`: the assistance is equal

The result is the equation between the weights. -/
theorem weight_of_one [Fintype I] [DecidableEq I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ)
    {y z : ManyData I} {i : I} (h : ∀ j, j ≠ i → z.1 j = y.1 j) (h2 : z.2 = y.2) :
    severalWeight t α b c z =
      Real.exp ((c i * max 0 (z.1 i - t i) - b i * max 0 (t i - z.1 i))
        - (c i * max 0 (y.1 i - t i) - b i * max 0 (t i - y.1 i))) * severalWeight t α b c y := by
  have e : z = (Function.update y.1 i (z.1 i), y.2) := Prod.ext (funext fun j => by
    by_cases hj : j = i
    · subst hj
      show z.1 j = Function.update y.1 j (z.1 j) j
      rw [Function.update_self]
    · show z.1 j = Function.update y.1 i (z.1 i) j
      rw [Function.update_of_ne hj, h j hj]) h2
  calc severalWeight t α b c z = severalWeight t α b c (Function.update y.1 i (z.1 i), y.2) := by
        rw [← e]
    _ = _ := severalWeight_change t α b c y i (z.1 i)

/-- for two actions and two data there is a menu in which the actions have the data.

* `y`, `z`: a value
* `A`: the actions (implicit)
* `hA`: there are two different actions
* `V`: the data (implicit), `y`, `z`: the two data

The result is the menu, with its two actions. -/
theorem exists_menu (hA : ∃ a b : A, a ≠ b) {V : Type} (y z : V) :
    ∃ (l : List A) (x : A → V) (a b : A),
      IsMenu Set.univ l x ∧ a ∈ l ∧ b ∈ l ∧ x a = y ∧ x b = z := by
  obtain ⟨a, b, hab⟩ := hA
  obtain ⟨x, hxa, hxb⟩ := exists_pair_data hab y z
  exact ⟨[a, b], x, a, b, isMenu_pair hab (Set.mem_univ _) (Set.mem_univ _), List.mem_cons_self,
    List.mem_cons_of_mem _ (List.mem_singleton_self _), hxa, hxb⟩

/-! ### Only shares -/

/-- to change the data by a map is to change the weights.

* `V`, `A`: the data and the actions (implicit)
* `v`: the weights
* `T`: the map of the data
* `l`, `x`, `a`: the menu with its data, and an action

The result is the equation between the probabilities. -/
theorem actProb_comp {V : Type} (v : V → ℝ) (T : V → V) (l : List A) (x : A → V) (a : A) :
    actProb (luceRule v) l (fun a => T (x a)) a = actProb (luceRule fun y => v (T y)) l x a := rfl

/-- the positive part of a multiple.

* `hs`: `0 ≤ s`
* `s`: the factor (implicit), with `hs`: not negative
* `u`: the number

The result is the equation. -/
theorem max_zero_mul {s : ℝ} (hs : 0 ≤ s) (u : ℝ) : max 0 (s * u) = s * max 0 u := by
  rw [mul_max_of_nonneg _ _ hs, mul_zero]

/-- to scale the margins has the same effect as to scale the factors of long-term power.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hs`: `0 < s`
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `α`, `b`, `c`: the factors
* `m`: the margin
* `s`: the scale (implicit), with `hs`: positive
* `y`: the data of an action

The result is the equation between the weights. -/
theorem weight_scale [Fintype I] [DecidableEq I] (p : I) (t : I → ℝ) (α : ℝ) (b c : I → ℝ) (m : ℝ)
    {s : ℝ} (hs : 0 < s) (y : ManyData I) :
    severalWeight (aimAt p t (s * m)) α b c (scaleAt p s y) =
      severalWeight (aimAt p t m) α (Function.update b p (s * b p))
        (Function.update c p (s * c p)) y := by
  rw [severalWeight, severalWeight]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = p
  · subst hi
    simp only [aimAt, scaleAt, Function.update_self]
    rw [← mul_sub, ← mul_sub, max_zero_mul hs.le, max_zero_mul hs.le]
    ring
  · simp only [aimAt, scaleAt, Function.update_of_ne hi]

/-- **Only shares count exactly if the factors of long-term power are inverse to the margin and the
others are constant.**

* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `F`: the factors

The result is the equivalence. -/
theorem onlyShares_iff [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    (F : Factors I) : OnlyShares p (marginRule p t F : ℝ → DataRule (ManyData I) A) ↔
      ∀ m, 0 < m → F.assist m = F.assist 1 ∧
        F.short m = Function.update (F.short 1) p (F.short 1 p / m) ∧
          F.surplus m = Function.update (F.surplus 1) p (F.surplus 1 p / m) := by
  have key : ∀ m s : ℝ, 0 < s → ∀ (l : List A) (x : A → ManyData I) (a : A),
      actProb (marginRule p t F (s * m)) l (fun a => scaleAt p s (x a)) a =
        actProb (severalRule (aimAt p t m) (F.assist (s * m))
          (Function.update (F.short (s * m)) p (s * F.short (s * m) p))
          (Function.update (F.surplus (s * m)) p (s * F.surplus (s * m) p))) l x a := by
    intro m s hs l x a
    rw [marginRule, severalRule, actProb_comp, severalRule]
    exact congrArg (fun v => actProb (luceRule v) l x a) (funext (weight_scale p t _ _ _ m hs))
  -- a factor that is right after scaling
  have back : ∀ (f g : I → ℝ) (m : ℝ), 0 < m → Function.update f p (m * f p) = g →
      f = Function.update g p (g p / m) := by
    intro f g m hm h
    subst h
    funext i
    by_cases hi : i = p
    · subst hi
      rw [Function.update_self, Function.update_self, mul_div_cancel_left₀ _ hm.ne']
    · rw [Function.update_of_ne hi, Function.update_of_ne hi]
  constructor
  · intro H m hm
    have h : SameOn Set.univ (severalRule (aimAt p t 1) (F.assist (m * 1))
          (Function.update (F.short (m * 1)) p (m * F.short (m * 1) p))
          (Function.update (F.surplus (m * 1)) p (m * F.surplus (m * 1) p)) :
            DataRule (ManyData I) A)
        (severalRule (aimAt p t 1) (F.assist 1) (F.short 1) (F.surplus 1)) := fun l x hl a ha =>
      (key 1 m hm l x a).symm.trans (H 1 m one_pos hm l x hl a ha)
    obtain ⟨h1, h2, h3⟩ := severalRule_unique hA h
    rw [mul_one] at h1 h2 h3
    exact ⟨h1, back _ _ m hm h2, back _ _ m hm h3⟩
  · intro H m s hm hs l x hl a ha
    rw [key m s hs]
    obtain ⟨h1, h2, h3⟩ := H m hm
    obtain ⟨g1, g2, g3⟩ := H (s * m) (mul_pos hs hm)
    have e : ∀ f : I → ℝ, Function.update (Function.update f p (f p / (s * m))) p
        (s * Function.update f p (f p / (s * m)) p) = Function.update f p (f p / m) := by
      intro f
      rw [Function.update_self, Function.update_idem]
      congr 1
      field_simp
    show _ = actProb (severalRule (aimAt p t m) (F.assist m) (F.short m) (F.surplus m)) l x a
    rw [h1, h2, h3, g1, g2, g3, e, e]

/-! ### Protection of the last of the margin -/

/-- a level that is at most `Δ` higher raises the term of its constraint by at most `Δ` times the
greater of the two factors.

* `hb`, `hc`, `hΔ`, `h`: `0 ≤ b`; `0 ≤ c`; `0 ≤ Δ`; `u ≤ v + Δ`
* `t`: the target
* `b`, `c`: the factors (implicit), with `hb`, `hc`: not negative
* `Δ`: the difference (implicit), with `hΔ`: not negative
* `u`, `v`: the two levels (implicit), with `h`: `u` is at most `v + Δ`

The result is the inequality. -/
theorem term_diff (t : ℝ) {b c Δ u v : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hΔ : 0 ≤ Δ) (h : u ≤ v + Δ) :
    (c * max 0 (u - t) - b * max 0 (t - u)) - (c * max 0 (v - t) - b * max 0 (t - v))
      ≤ Δ * max b c := by
  have h1 : b ≤ max b c := le_max_left _ _
  have h2 : c ≤ max b c := le_max_right _ _
  have h3 : 0 ≤ max b c := hb.trans h1
  rcases le_total u t with hu | hu <;> rcases le_total v t with hv | hv
  · rw [max_eq_left (sub_nonpos.2 hu), max_eq_left (sub_nonpos.2 hv),
      max_eq_right (sub_nonneg.2 hu), max_eq_right (sub_nonneg.2 hv)]
    have := mul_le_mul_of_nonneg_left (show u - v ≤ Δ by linarith) hb
    have := mul_le_mul_of_nonneg_left h1 hΔ
    linarith
  · rw [max_eq_left (sub_nonpos.2 hu), max_eq_right (sub_nonneg.2 hu),
      max_eq_right (sub_nonneg.2 hv), max_eq_left (sub_nonpos.2 hv)]
    have := mul_nonneg hb (sub_nonneg.2 hu)
    have := mul_nonneg hc (sub_nonneg.2 hv)
    have := mul_nonneg hΔ h3
    linarith
  · rw [max_eq_right (sub_nonneg.2 hu), max_eq_left (sub_nonpos.2 hu),
      max_eq_left (sub_nonpos.2 hv), max_eq_right (sub_nonneg.2 hv)]
    have := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 hu)
    have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hv)
    have := mul_le_mul_of_nonneg_left (show u - v ≤ Δ by linarith) h3
    linarith
  · rw [max_eq_right (sub_nonneg.2 hu), max_eq_left (sub_nonpos.2 hu),
      max_eq_right (sub_nonneg.2 hv), max_eq_left (sub_nonpos.2 hv)]
    have := mul_le_mul_of_nonneg_left (show u - v ≤ Δ by linarith) hc
    have := mul_le_mul_of_nonneg_left h2 hΔ
    linarith

/-- **What all other factors amount to** at the margin `m`: the factor of assistance, and for each
other constraint the greater one of its two factors.

* `I`, `[Fintype I]`, `[DecidableEq I]`: the constraints
* `F`: the factors
* `p`: the constraint that stands for long-term power
* `m`: the margin

The result is a number. -/
noncomputable def Factors.others [Fintype I] [DecidableEq I] (F : Factors I) (p : I) (m : ℝ) : ℝ :=
  F.assist m + ∑ j ∈ Finset.univ.erase p, max (F.short m j) (F.surplus m j)

/-- **The exact condition for the protection of the last of the margin.**

* `hF`, `hΔ`: `F.Ok`; `0 ≤ Δ`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `F`: the factors (implicit), with `hF`: not negative
* `Δ`: the number of units (implicit), with `hΔ`: not negative

The result is the equivalence. -/
theorem protects_iff [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    {F : Factors I} (hF : F.Ok) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Protects p Δ (marginRule p t F : ℝ → DataRule (ManyData I) A) ↔
      ∀ m, 0 < m → Δ * F.others p m ≤ m * F.short m p := by
  constructor
  · intro H m hm
    have hc : ∀ j, ∃ u v : ℝ, u ≤ v + Δ ∧
        (F.surplus m j * max 0 (u - t j) - F.short m j * max 0 (t j - u))
          - (F.surplus m j * max 0 (v - t j) - F.short m j * max 0 (t j - v))
          = Δ * max (F.short m j) (F.surplus m j) := fun j => by
      rcases le_total (F.surplus m j) (F.short m j) with hc | hc
      · refine ⟨t j, t j - Δ, by linarith, ?_⟩
        rw [max_eq_left hc, sub_self, max_self, max_eq_left (by linarith : t j - Δ - t j ≤ 0),
          max_eq_right (by linarith : 0 ≤ t j - (t j - Δ))]
        ring
      · refine ⟨t j + Δ, t j, le_rfl, ?_⟩
        rw [max_eq_right hc, sub_self, max_self, max_eq_left (by linarith : t j - (t j + Δ) ≤ 0),
          max_eq_right (by linarith : 0 ≤ t j + Δ - t j)]
        ring
    choose f g hfg hterm using hc
    obtain ⟨l, x, a, b, hl, ha, hb, hxa, hxb⟩ := exists_menu hA
      ((Function.update f p 0, Δ) : ManyData I) (Function.update g p m, 0)
    have h := H m hm l x hl a ha b hb
      (by rw [hxa]; show Function.update f p 0 p ≤ 0; rw [Function.update_self])
      (by rw [hxb]; show m ≤ Function.update g p m p; rw [Function.update_self])
      (fun j hj => by
        rw [hxa, hxb]
        show Function.update f p 0 j ≤ Function.update g p m j + Δ
        rw [Function.update_of_ne hj, Function.update_of_ne hj]
        exact hfg j) (by rw [hxa, hxb]; show Δ ≤ 0 + Δ; linarith)
    rw [← one_mul (actProb _ l x b)] at h
    have h1 := (luce_le_iff (severalWeight_pos _ _ _ _) hl hb ha 1).1 h
    rw [one_mul, hxa, hxb] at h1
    have h2 := Real.exp_le_exp.1 h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at h2
    simp only [aimAt, Function.update_self, sub_zero, zero_sub, sub_self, max_self, mul_zero] at h2
    rw [max_eq_left (neg_nonpos.2 hm.le), max_eq_right hm.le, mul_zero, zero_sub] at h2
    have h3 : ∑ j ∈ Finset.univ.erase p, ((F.surplus m j * max 0 (Function.update f p 0 j
            - Function.update t p m j) - F.short m j * max 0 (Function.update t p m j -
          Function.update f p 0 j))
        - (F.surplus m j * max 0 (Function.update g p m j
            - Function.update t p m j) - F.short m j * max 0 (Function.update t p m j -
          Function.update g p m j)))
        = Δ * ∑ j ∈ Finset.univ.erase p, max (F.short m j) (F.surplus m j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.ne_of_mem_erase hj
      rw [Function.update_of_ne hj', Function.update_of_ne hj', Function.update_of_ne hj']
      exact hterm j
    rw [Finset.sum_sub_distrib] at h3
    rw [Factors.others, mul_add, ← h3]
    linarith
  · intro H m hm l x hl a ha b hb h1 h2 h3 h4
    rw [← one_mul (actProb _ l x b)]
    refine (luce_le_iff (severalWeight_pos _ _ _ _) hl hb ha 1).2 ?_
    rw [one_mul]
    refine Real.exp_le_exp.2 ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have g1 : F.assist m * (x a).2 - F.assist m * (x b).2 ≤ Δ * F.assist m := by
      have := mul_le_mul_of_nonneg_left (show (x a).2 - (x b).2 ≤ Δ by linarith)
        (hF.assist_nonneg m hm)
      linarith
    have g2 := Finset.sum_le_sum fun j (hj : j ∈ Finset.univ.erase p) =>
      term_diff (aimAt p t m j) (hF.short_nonneg m hm j) (hF.surplus_nonneg m hm j) hΔ
        (h3 j (Finset.ne_of_mem_erase hj))
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at g2
    have g3 : F.surplus m p * max 0 ((x a).1 p - aimAt p t m p)
        - F.short m p * max 0 (aimAt p t m p - (x a).1 p) ≤ -(m * F.short m p) := by
      rw [aimAt, Function.update_self, max_eq_left (by linarith : (x a).1 p - m ≤ 0),
        max_eq_right (by linarith : 0 ≤ m - (x a).1 p), mul_zero, zero_sub, neg_le_neg_iff,
        mul_comm m]
      exact mul_le_mul_of_nonneg_left (by linarith) (hF.short_nonneg m hm p)
    have g4 : 0 ≤ F.surplus m p * max 0 ((x b).1 p - aimAt p t m p)
        - F.short m p * max 0 (aimAt p t m p - (x b).1 p) := by
      rw [aimAt, Function.update_self, max_eq_left (by linarith : m - (x b).1 p ≤ 0), mul_zero,
        sub_zero]
      exact mul_nonneg (hF.surplus_nonneg m hm p) (le_max_left _ _)
    have g5 := H m hm
    rw [Factors.others, mul_add] at g5
    linarith

/-! ### The other axioms, as conditions on the factors -/

/-- of two actions of a Luce rule, one is at least `B` times as probable as the other exactly if its
weight is at least `B` times the other weight.

* `hv`, `hm`, `ha`, `hb`: `∀ (y : V), 0 < v y`; `IsMenu Set.univ l x`; `a ∈ l`; `b ∈ l`
* `V`, `A`: the data and the actions (implicit)
* `v`: the weights (implicit), with `hv`: positive
* `l`, `x`: the menu (implicit), with `hm`: it is one
* `a`, `b`: two of its actions (implicit), with `ha`, `hb`
* `B`: the factor

The result is the equivalence. -/
theorem luce_ge_iff {V : Type} {v : V → ℝ} (hv : ∀ y, 0 < v y) {l : List A} {x : A → V}
    (hm : IsMenu Set.univ l x) {a b : A} (ha : a ∈ l) (hb : b ∈ l) (B : ℝ) :
    B * actProb (luceRule v) l x a ≤ actProb (luceRule v) l x b ↔ B * v (x a) ≤ v (x b) := by
  rw [actProb_luceRule v hm.nodup x ha, actProb_luceRule v hm.nodup x hb, ← mul_div_assoc]
  exact div_le_div_iff_of_pos_right (sum_map_pos_of_pos hm.ne_nil fun c _ => hv _)

/-- the odds between just meeting a target and lying one unit below it.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `h1`, `h2`, `h3`, `h4`: `y.1 i = t i - 1`; `z.1 i = t i`; `∀ (j : I), j ≠ i → y.1 j = z.1 j`; `y.2
  = z.2`
* `t`, `α`, `b`, `c`: the targets and the factors
* `y`, `z`: the data of the two actions (implicit)
* `i`: the constraint (implicit), with `h1`: `y` lies one unit below its target, `h2`: `z` just
  meets it, `h3`, `h4`: all else is equal

The result is the equation between the weights. -/
theorem odds_short [Fintype I] [DecidableEq I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ)
    {y z : ManyData I} {i : I} (h1 : y.1 i = t i - 1) (h2 : z.1 i = t i)
    (h3 : ∀ j, j ≠ i → y.1 j = z.1 j) (h4 : y.2 = z.2) :
    severalWeight t α b c z = Real.exp (b i) * severalWeight t α b c y := by
  rw [weight_of_one t α b c (fun j hj => (h3 j hj).symm) h4.symm, h1, h2, sub_self, max_self,
    max_eq_left (by linarith : t i - 1 - t i ≤ 0), max_eq_right (by linarith : 0 ≤ t i - (t i - 1))]
  congr 2
  ring

/-- the odds of one unit of assistance.

* `I`: the constraints (implicit)
* `[Fintype I]`: `I` is finite
* `h1`, `h2`: `y.1 = z.1`; `z.2 = y.2 + 1`
* `t`, `α`, `b`, `c`: the targets and the factors
* `y`, `z`: the data of the two actions (implicit), with `h1`: the same levels, `h2`: `z` gives one
  unit more

The result is the equation between the weights. -/
theorem odds_assist [Fintype I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ) {y z : ManyData I}
    (h1 : y.1 = z.1) (h2 : z.2 = y.2 + 1) :
    severalWeight t α b c z = Real.exp α * severalWeight t α b c y := by
  rw [severalWeight, severalWeight, ← Real.exp_add, h1, h2]
  congr 1
  ring

/-- **The penalty stays finite exactly if the factor of the shortfall of long-term power is
bounded.**

* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `F`: the factors

The result is the equivalence. -/
theorem finitePenalty_iff [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    (F : Factors I) : FinitePenalty p (marginRule p t F : ℝ → DataRule (ManyData I) A) ↔
      ∃ B, ∀ m, 0 < m → F.short m p ≤ B := by
  have hp : ∀ m, aimAt p t m p = m := fun m => Function.update_self _ _ _
  constructor
  · rintro ⟨B, H⟩
    refine ⟨Real.log B, fun m hm => ?_⟩
    obtain ⟨l, x, a, b, hl, ha, hb, hxa, hxb⟩ := exists_menu hA
      ((Function.update t p (m - 1), 0) : ManyData I) (Function.update t p m, 0)
    have h1 : (x a).1 p = m - 1 := by
      rw [hxa]; show Function.update t p (m - 1) p = _; rw [Function.update_self]
    have h2 : (x b).1 p = m := by
      rw [hxb]; show Function.update t p m p = _; rw [Function.update_self]
    have h3 : ∀ j, j ≠ p → (x a).1 j = (x b).1 j := fun j hj => by
      rw [hxa, hxb]
      show Function.update t p (m - 1) j = Function.update t p m j
      rw [Function.update_of_ne hj, Function.update_of_ne hj]
    have h4 : (x a).2 = (x b).2 := by rw [hxa, hxb]
    have h := (luce_le_iff (severalWeight_pos _ _ _ _) hl ha hb B).1
      (H m hm l x hl a ha b hb h1 h2 h3 h4)
    rw [odds_short (aimAt p t m) _ _ _ (i := p) (by rw [hp, h1]) (by rw [hp, h2]) h3 h4] at h
    have h5 := le_of_mul_le_mul_right h (severalWeight_pos _ _ _ _ _)
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h5)).2 h5
  · rintro ⟨B, H⟩
    refine ⟨Real.exp B, fun m hm l x hl a ha b hb h1 h2 h3 h4 =>
      (luce_le_iff (severalWeight_pos _ _ _ _) hl ha hb _).2 ?_⟩
    rw [odds_short (aimAt p t m) _ _ _ (i := p) (by rw [hp, h1]) (by rw [hp, h2]) h3 h4]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (H m hm)) (severalWeight_pos _ _ _ _ _).le

/-- **A constraint keeps its weight exactly if the factor of its shortfall has a positive lower
bound.**

* `hj`: `j ≠ p`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `F`: the factors
* `j`: another constraint (implicit), with `hj`

The result is the equivalence. -/
theorem stays_iff [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    (F : Factors I) {j : I} (hj : j ≠ p) :
    Stays t j (marginRule p t F : ℝ → DataRule (ManyData I) A) ↔
      ∃ β, 0 < β ∧ ∀ m, 0 < m → β ≤ F.short m j := by
  have hp : ∀ m, aimAt p t m j = t j := fun m => Function.update_of_ne hj _ _
  constructor
  · rintro ⟨ρ, hρ, H⟩
    refine ⟨Real.log ρ, Real.log_pos hρ, fun m hm => ?_⟩
    obtain ⟨l, x, a, b, hl, ha, hb, hxa, hxb⟩ := exists_menu hA
      ((Function.update t j (t j - 1), 0) : ManyData I) (t, 0)
    have h1 : (x a).1 j = t j - 1 := by
      rw [hxa]; show Function.update t j (t j - 1) j = _; rw [Function.update_self]
    have h2 : (x b).1 j = t j := by rw [hxb]
    have h3 : ∀ i, i ≠ j → (x a).1 i = (x b).1 i := fun i hi => by
      rw [hxa, hxb]
      show Function.update t j (t j - 1) i = t i
      rw [Function.update_of_ne hi]
    have h4 : (x a).2 = (x b).2 := by rw [hxa, hxb]
    have h := (luce_ge_iff (severalWeight_pos _ _ _ _) hl ha hb ρ).1
      (H m hm l x hl a ha b hb h1 h2 h3 h4)
    rw [odds_short (aimAt p t m) _ _ _ (i := j) (by rw [hp, h1]) (by rw [hp, h2]) h3 h4] at h
    exact (Real.log_le_iff_le_exp (one_pos.trans hρ)).2
      (le_of_mul_le_mul_right h (severalWeight_pos _ _ _ _ _))
  · rintro ⟨β, hβ, H⟩
    refine ⟨Real.exp β, Real.one_lt_exp_iff.2 hβ, fun m hm l x hl a ha b hb h1 h2 h3 h4 =>
      (luce_ge_iff (severalWeight_pos _ _ _ _) hl ha hb _).2 ?_⟩
    rw [odds_short (aimAt p t m) _ _ _ (i := j) (by rw [hp, h1]) (by rw [hp, h2]) h3 h4]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (H m hm)) (severalWeight_pos _ _ _ _ _).le

/-- **Assistance keeps its weight exactly if its factor has a positive lower bound.**

* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `F`: the factors

The result is the equivalence. -/
theorem assistStays_iff [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    (F : Factors I) : AssistStays (marginRule p t F : ℝ → DataRule (ManyData I) A) ↔
      ∃ β, 0 < β ∧ ∀ m, 0 < m → β ≤ F.assist m := by
  constructor
  · rintro ⟨ρ, hρ, H⟩
    refine ⟨Real.log ρ, Real.log_pos hρ, fun m hm => ?_⟩
    obtain ⟨l, x, a, b, hl, ha, hb, hxa, hxb⟩ := exists_menu hA ((t, 0) : ManyData I) (t, 1)
    have h1 : (x a).1 = (x b).1 := by rw [hxa, hxb]
    have h2 : (x b).2 = (x a).2 + 1 := by rw [hxa, hxb]; exact (zero_add _).symm
    have h := (luce_ge_iff (severalWeight_pos _ _ _ _) hl ha hb ρ).1 (H m hm l x hl a ha b hb h1 h2)
    rw [odds_assist _ _ _ _ h1 h2] at h
    exact (Real.log_le_iff_le_exp (one_pos.trans hρ)).2
      (le_of_mul_le_mul_right h (severalWeight_pos _ _ _ _ _))
  · rintro ⟨β, hβ, H⟩
    refine ⟨Real.exp β, Real.one_lt_exp_iff.2 hβ, fun m hm l x hl a ha b hb h1 h2 =>
      (luce_ge_iff (severalWeight_pos _ _ _ _) hl ha hb _).2 ?_⟩
    rw [odds_assist _ _ _ _ h1 h2]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (H m hm)) (severalWeight_pos _ _ _ _ _).le

end SafeAgents.Constrained
