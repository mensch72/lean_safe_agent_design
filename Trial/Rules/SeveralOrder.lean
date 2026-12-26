import Trial.Rules.SeveralVersions

/-!
# Trial: Rules for which only the share of the margin that an action leaves counts

`SeveralVersions.lean` has two versions of a rule with several constraints near the critical level.
In the first the factors of assistance and of the other constraints are constant and the penalty on
a loss of long-term power is `K/m`, where `m` is the margin (`stayFactors`); it is the only one in
which only the share of the margin counts that an action leaves (`stay_iff`). In the second
everything else gives way and the penalty stays finite (`yieldFactors`). This file has the axioms
that single out the second, each with its exact condition on the factors; the characterisation is in
`SeveralOrderForm.lean`.

| axiom | in words | exact condition |
|---|---|---|
| `SharesOrder p` | which of two actions is likelier reads only the shares | `sharesOrder_iff` |
| `SamePenalty p k` | below `k` each unit of long-term power counts alike | `samePenalty_iff` |
| `SameOthers p k` | from `k` on, the margin does not matter where all keep it | `sameOthers_iff` |
| `AssistCounts` | more assistance makes an action more probable | `assistCounts_iff` |
| `PowerCounts p` | a loss of long-term power makes an action less probable | `powerCounts_iff` |

**`sharesOrder_iff`**: the first axiom holds exactly if the factors are those of a first version
times some positive function `τ` of the margin (`shareFactors`). So long-term power, the other
constraints and assistance are exchanged at the same rates at every margin, a share of the margin
for so many units; `τ(m)` says how strict the rule is, and the axiom leaves it open. The proof rests
on `factors_of_order`: if assistance counts, the order of the scores of all actions fixes the
factors up to a common multiple.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `scoreOf`, `shareFactors`, `SharesOrder`, `SamePenalty`, `SameOthers`, `AssistCounts`,
`PowerCounts`.
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-! ### Scores -/

/-- **The score of an action**: the exponent of its weight.

* `I`, `[Fintype I]`: the constraints
* `t`, `α`, `b`, `c`: the targets and the factors, as in `severalWeight`
* `y`: the data of the action

The result is a real number, and `severalWeight` is its exponential. -/
noncomputable def scoreOf [Fintype I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ) (y : ManyData I) : ℝ :=
  α * y.2 + ∑ i, (c i * max 0 (y.1 i - t i) - b i * max 0 (t i - y.1 i))

/-- the score of an action that meets all targets but one exactly.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `t`, `α`, `b`, `c`: the targets and the factors
* `i`, `u`: the constraint and the level of the action there
* `q`: the assistance value

The result is the equation. -/
theorem scoreOf_one [Fintype I] [DecidableEq I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ) (i : I)
    (u q : ℝ) :
    scoreOf t α b c (Function.update t i u, q) =
      α * q + (c i * max 0 (u - t i) - b i * max 0 (t i - u)) := by
  rw [scoreOf, Finset.sum_eq_single i]
  · simp only [Function.update_self]
  · intro j _ hj
    simp only [Function.update_of_ne hj, sub_self, max_self, mul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- the score of an action that meets all targets exactly.

* `I`: the constraints (implicit)
* `[Fintype I]`: `I` is finite
* `t`, `α`, `b`, `c`: the targets and the factors
* `q`: the assistance value

The result is `α q`. -/
theorem scoreOf_self [Fintype I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ) (q : ℝ) :
    scoreOf t α b c (t, q) = α * q := by
  simp [scoreOf]

/-- a common multiple of all factors is a multiple of the score.

* `I`: the constraints (implicit)
* `[Fintype I]`: `I` is finite
* `t`, `α`, `b`, `c`: the targets and the factors
* `τ`: the multiple
* `y`: the data of an action

The result is the equation. -/
theorem scoreOf_mul [Fintype I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ) (τ : ℝ) (y : ManyData I) :
    scoreOf t (τ * α) (fun i => τ * b i) (fun i => τ * c i) y = τ * scoreOf t α b c y := by
  rw [scoreOf, scoreOf, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- **The order of the scores fixes the factors up to a common multiple**, if assistance counts.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hα`: `0 < α`
* `t`: the targets
* `α`, `b`, `c` and `α'`, `b'`, `c'`: two triples of factors (implicit), with `hα`: `α > 0`
* `h`: they order all pairs of data in the same way

The result: `α' > 0`, and the second triple is `α'/α` times the first. -/
theorem factors_of_order [Fintype I] [DecidableEq I] (t : I → ℝ) {α α' : ℝ} {b c b' c' : I → ℝ}
    (hα : 0 < α) (h : ∀ y z, scoreOf t α b c y ≤ scoreOf t α b c z ↔
      scoreOf t α' b' c' y ≤ scoreOf t α' b' c' z) :
    0 < α' ∧ (∀ i, b' i = α' / α * b i) ∧ ∀ i, c' i = α' / α * c i := by
  have h1 : 0 < α' := by
    by_contra hn
    have := (h (t, 1) (t, 0)).2 (by
      rw [scoreOf_self, scoreOf_self]
      linarith [not_lt.1 hn])
    rw [scoreOf_self, scoreOf_self] at this
    linarith
  -- data with equal scores under the first triple have equal scores under the second
  have eq : ∀ y z, scoreOf t α b c y = scoreOf t α b c z →
      scoreOf t α' b' c' y = scoreOf t α' b' c' z := fun y z e =>
    le_antisymm ((h y z).1 e.le) ((h z y).1 e.ge)
  refine ⟨h1, fun i => ?_, fun i => ?_⟩
  · have := eq (Function.update t i (t i - 1), b i / α) (t, 0) (by
      rw [scoreOf_one, scoreOf_self, show t i - 1 - t i = -1 by ring,
        show t i - (t i - 1) = 1 by ring, max_eq_left (by norm_num), max_eq_right (by norm_num)]
      field_simp
      ring)
    rw [scoreOf_one, scoreOf_self, show t i - 1 - t i = -1 by ring,
      show t i - (t i - 1) = 1 by ring, max_eq_left (by norm_num),
      max_eq_right (by norm_num)] at this
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith
  · have := eq (Function.update t i (t i + 1), -(c i / α)) (t, 0) (by
      rw [scoreOf_one, scoreOf_self, show t i + 1 - t i = 1 by ring,
        show t i - (t i + 1) = -1 by ring, max_eq_right (by norm_num), max_eq_left (by norm_num)]
      field_simp
      ring)
    rw [scoreOf_one, scoreOf_self, show t i + 1 - t i = 1 by ring,
      show t i - (t i + 1) = -1 by ring, max_eq_right (by norm_num),
      max_eq_left (by norm_num)] at this
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith

/-! ### The axioms -/

/-- **Which of two actions is more probable depends only on the shares of the margin** that the
actions leave: if the present margin and all margins that the actions leave are multiplied by the
same factor, the order stays. How much more probable it is may change.

* `I`, `[DecidableEq I]`, `A`: the constraints and the actions
* `p`: the constraint that stands for long-term power
* `R`: the rule at each margin

The result is a proposition. -/
def SharesOrder [DecidableEq I] (p : I) (R : ℝ → DataRule (ManyData I) A) : Prop :=
  ∀ m s : ℝ, 0 < m → 0 < s → ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l,
    (actProb (R (s * m)) l (fun a => scaleAt p s (x a)) a ≤
        actProb (R (s * m)) l (fun a => scaleAt p s (x a)) b ↔
      actProb (R m) l x a ≤ actProb (R m) l x b)

/-- **Below the margin `h` each unit of long-term power counts alike**: among actions that differ
only in long-term power, the probabilities depend on how far the actions lie from the present
margin, and not on this margin.

* `I`, `[DecidableEq I]`, `A`: the constraints and the actions
* `p`: the constraint that stands for long-term power
* `h`: the margin
* `R`: the rule at each margin

The result is a proposition. -/
def SamePenalty [DecidableEq I] (p : I) (h : ℝ) (R : ℝ → DataRule (ManyData I) A) : Prop :=
  ∀ m m' : ℝ, 0 < m → m ≤ h → 0 < m' → m' ≤ h → ∀ l x, IsMenu Set.univ l x →
    (∀ a ∈ l, ∀ b ∈ l, (∀ j, j ≠ p → (x a).1 j = (x b).1 j) ∧ (x a).2 = (x b).2) → ∀ a ∈ l,
      actProb (R m') l (fun a => shiftAt p (m' - m) (x a)) a = actProb (R m) l x a

/-- **From the margin `h` on, the margin does not matter where all actions keep it.**

* `I`, `[DecidableEq I]`, `A`: the constraints and the actions
* `p`: the constraint that stands for long-term power
* `h`: the margin
* `R`: the rule at each margin

The result is a proposition. -/
def SameOthers [DecidableEq I] (p : I) (h : ℝ) (R : ℝ → DataRule (ManyData I) A) : Prop :=
  ∀ m m' : ℝ, 0 < m → h ≤ m → 0 < m' → h ≤ m' → ∀ l x, IsMenu Set.univ l x →
    (∀ a ∈ l, (x a).1 p = m) → ∀ a ∈ l,
      actProb (R m') l (fun a => shiftAt p (m' - m) (x a)) a = actProb (R m) l x a

/-- **Assistance counts** at every margin: of two actions with the same levels, the one that gives a
unit more of assistance is more probable. (`AssistStays` asks in addition for a fixed factor between
the probabilities at all margins.)

* `I`, `A`: the constraints and the actions
* `R`: the rule at each margin

The result is a proposition. -/
def AssistCounts (R : ℝ → DataRule (ManyData I) A) : Prop :=
  ∀ m : ℝ, 0 < m → ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, (x a).1 = (x b).1 →
    (x b).2 = (x a).2 + 1 → actProb (R m) l x a < actProb (R m) l x b

/-- **Long-term power counts** at every margin: of two actions that differ only in long-term power,
the one that keeps the margin is more probable than the one that takes a unit from it.

* `I`, `A`: the constraints and the actions
* `p`: the constraint that stands for long-term power
* `R`: the rule at each margin

The result is a proposition. -/
def PowerCounts (p : I) (R : ℝ → DataRule (ManyData I) A) : Prop :=
  ∀ m : ℝ, 0 < m → ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, (x a).1 p = m - 1 →
    (x b).1 p = m → (∀ j, j ≠ p → (x a).1 j = (x b).1 j) → (x a).2 = (x b).2 →
      actProb (R m) l x a < actProb (R m) l x b

/-- **The first version times a function `τ` of the margin.** The rates at which long-term power,
the other constraints and assistance are exchanged are those of the first version; `τ` says how
strict the rule is.

* `I`, `[DecidableEq I]`: the constraints
* `p`: the constraint that stands for long-term power
* `τ`: the function of the margin
* `α`, `b`, `c`: the factors at `τ = 1`; those of `p` are taken at the margin 1

The result is a family of factors. -/
noncomputable def shareFactors [DecidableEq I] (p : I) (τ : ℝ → ℝ) (α : ℝ) (b c : I → ℝ) :
    Factors I where
  assist m := τ m * α
  short m i := τ m * Function.update b p (b p / m) i
  surplus m i := τ m * Function.update c p (c p / m) i

/-! ### Facts on Luce rules -/

/-- weights with a common multiple give the same probabilities.

* `A`: the actions (implicit)
* `hn`, `hk`, `h`, `ha`: `l.Nodup`; `0 < k`; `∀ a ∈ l, v' (x' a) = k * v (x a)`; `a ∈ l`
* `V`, `W`: two kinds of data (implicit)
* `v`, `v'`: two weights (implicit)
* `l`: the menu (implicit), with `hn`: no action is listed twice
* `x`, `x'`: the data of the actions (implicit)
* `k`: the multiple (implicit), with `hk`: positive, and `h`: it is the same for all actions
* `a`: an available action (implicit), with `ha`

The result is the equation. -/
theorem actProb_of_mul {V W : Type} {v : V → ℝ} {v' : W → ℝ} {l : List A} (hn : l.Nodup)
    {x : A → V} {x' : A → W} {k : ℝ} (hk : 0 < k) (h : ∀ a ∈ l, v' (x' a) = k * v (x a)) {a : A}
    (ha : a ∈ l) : actProb (luceRule v') l x' a = actProb (luceRule v) l x a := by
  rw [actProb_luceRule v' hn x' ha, actProb_luceRule v hn x ha, h a ha,
    show (l.map fun b => v' (x' b)).sum = k * (l.map fun b => v (x b)).sum from by
      rw [← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left h)]
  exact mul_div_mul_left _ _ hk.ne'

/-- if two actions have the same probabilities under two Luce rules, the quotients of their weights
agree.

* `A`: the actions (implicit)
* `hv`, `hv'`, `hn`, `ha`: `∀ (y : V), 0 < v y`; `∀ (y : W), 0 < v' y`; `l.Nodup`; `a ∈ l`
* `hb`: `b ∈ l`
* `V`, `W`: two kinds of data (implicit)
* `v`, `v'`: two weights (implicit), with `hv`, `hv'`: positive
* `l`: the menu (implicit), with `hn`: no action is listed twice
* `x`, `x'`: the data of the actions (implicit)
* `a`, `b`: two available actions (implicit), with `ha`, `hb`
* `h1`, `h2`: the probabilities of `a`, and of `b`, are the same

The result is the equation without quotients. -/
theorem cross_of_same {V W : Type} {v : V → ℝ} (hv : ∀ y, 0 < v y) {v' : W → ℝ}
    (hv' : ∀ y, 0 < v' y) {l : List A} (hn : l.Nodup) {x : A → V} {x' : A → W} {a b : A}
    (ha : a ∈ l) (hb : b ∈ l) (h1 : actProb (luceRule v') l x' a = actProb (luceRule v) l x a)
    (h2 : actProb (luceRule v') l x' b = actProb (luceRule v) l x b) :
    v' (x' a) * v (x b) = v (x a) * v' (x' b) := by
  have hne : l ≠ [] := List.ne_nil_of_mem ha
  have hs : 0 < (l.map fun c => v (x c)).sum := sum_map_pos_of_pos hne fun c _ => hv _
  have hs' : 0 < (l.map fun c => v' (x' c)).sum := sum_map_pos_of_pos hne fun c _ => hv' _
  rw [actProb_luceRule v' hn x' ha, actProb_luceRule v hn x ha, div_eq_div_iff hs'.ne' hs.ne'] at h1
  rw [actProb_luceRule v' hn x' hb, actProb_luceRule v hn x hb, div_eq_div_iff hs'.ne' hs.ne'] at h2
  have h3 : (v' (x' a) * v (x b)) * (l.map fun c => v (x c)).sum =
      (v (x a) * v' (x' b)) * (l.map fun c => v (x c)).sum := by
    calc (v' (x' a) * v (x b)) * (l.map fun c => v (x c)).sum
        = (v' (x' a) * (l.map fun c => v (x c)).sum) * v (x b) := by ring
      _ = v (x a) * (v (x b) * (l.map fun c => v' (x' c)).sum) := by rw [h1]; ring
      _ = _ := by rw [← h2]; ring
  exact mul_right_cancel₀ hs.ne' h3

/-- of two actions under the exponential rule, the order of the probabilities is that of the scores.

* `I`, `A`: the constraints, the actions (implicit)
* `[Fintype I]`: `I` is finite
* `hm`, `h1`, `h2`: `IsMenu Set.univ l x`; `a₁ ∈ l`; `a₂ ∈ l`
* `t`, `α`, `b`, `c`: the targets and the factors
* `l`, `x`: the menu (implicit), with `hm`: it is one
* `a₁`, `a₂`: two available actions (implicit), with `h1`, `h2`

The result is the equivalence. -/
theorem prob_le_iff_score [Fintype I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ) {l : List A}
    {x : A → ManyData I} (hm : IsMenu Set.univ l x) {a₁ a₂ : A} (h1 : a₁ ∈ l) (h2 : a₂ ∈ l) :
    actProb (severalRule t α b c) l x a₁ ≤ actProb (severalRule t α b c) l x a₂ ↔
      scoreOf t α b c (x a₁) ≤ scoreOf t α b c (x a₂) := by
  have h := luce_le_iff (severalWeight_pos t α b c) hm h2 h1 1
  rw [one_mul, one_mul] at h
  exact h.trans Real.exp_le_exp

/-! ### The order that reads shares only -/

/-- to scale the margins has the same effect as to scale the factors of long-term power.

* `I`, `A`: the constraints, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hs`: `0 < s`
* `p`, `t`, `F`: the constraint that stands for long-term power, the targets of the others and the
  factors
* `m`, `s`: the margin and the scale, with `hs`: positive
* `l`, `x`, `a`: the menu with the data, and an action

The result is the equation between the probabilities. -/
theorem scaled_rule [Fintype I] [DecidableEq I] (p : I) (t : I → ℝ) (F : Factors I) (m : ℝ) {s : ℝ}
    (hs : 0 < s) (l : List A) (x : A → ManyData I) (a : A) :
    actProb (marginRule p t F (s * m)) l (fun a => scaleAt p s (x a)) a =
      actProb (severalRule (aimAt p t m) (F.assist (s * m))
        (Function.update (F.short (s * m)) p (s * F.short (s * m) p))
        (Function.update (F.surplus (s * m)) p (s * F.surplus (s * m) p))) l x a := by
  rw [marginRule, severalRule, actProb_comp, severalRule]
  exact congrArg (fun v => actProb (luceRule v) l x a) (funext (weight_scale p t _ _ _ m hs))

/-- **The first version times a positive function of the margin has an order that reads shares
only.**

* `I`, `A`: the constraints, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hτ`: `∀ (m : ℝ), 0 < m → 0 < τ m`
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `τ`: the function (implicit), with `hτ`: positive at positive margins
* `α`, `b`, `c`: the factors

The result is the axiom. -/
theorem sharesOrder_of_share [Fintype I] [DecidableEq I] (p : I) (t : I → ℝ) {τ : ℝ → ℝ}
    (hτ : ∀ m, 0 < m → 0 < τ m) (α : ℝ) (b c : I → ℝ) :
    SharesOrder p (marginRule p t (shareFactors p τ α b c) : ℝ → DataRule (ManyData I) A) := by
  intro m s hm hs l x hl a₁ h1 a₂ h2
  have hms := mul_pos hs hm
  -- a factor of long-term power, scaled back
  have e : ∀ f : I → ℝ, Function.update
      (fun i => τ (s * m) * Function.update f p (f p / (s * m)) i) p
        (s * (τ (s * m) * Function.update f p (f p / (s * m)) p)) =
        fun i => τ (s * m) * Function.update f p (f p / m) i := fun f => funext fun i => by
    by_cases hi : i = p
    · subst hi
      simp only [Function.update_self]
      field_simp
    · simp only [Function.update_of_ne hi]
  have e1 : Function.update ((shareFactors p τ α b c).short (s * m)) p
      (s * (shareFactors p τ α b c).short (s * m) p) =
        fun i => τ (s * m) * Function.update b p (b p / m) i := e b
  have e2 : Function.update ((shareFactors p τ α b c).surplus (s * m)) p
      (s * (shareFactors p τ α b c).surplus (s * m) p) =
        fun i => τ (s * m) * Function.update c p (c p / m) i := e c
  have h3 := prob_le_iff_score (aimAt p t m) (τ (s * m) * α)
    (fun i => τ (s * m) * Function.update b p (b p / m) i)
    (fun i => τ (s * m) * Function.update c p (c p / m) i) hl h1 h2
  have h4 := prob_le_iff_score (aimAt p t m) (τ m * α)
    (fun i => τ m * Function.update b p (b p / m) i)
    (fun i => τ m * Function.update c p (c p / m) i) hl h1 h2
  rw [scoreOf_mul, scoreOf_mul, mul_le_mul_iff_right₀ (hτ _ hms)] at h3
  rw [scoreOf_mul, scoreOf_mul, mul_le_mul_iff_right₀ (hτ _ hm)] at h4
  rw [scaled_rule p t _ m hs, scaled_rule p t _ m hs, e1, e2]
  exact h3.trans h4.symm

/-- **The order reads shares only exactly if the factors are those of the first version times a
positive function of the margin.**

* `h1`: `0 < F.assist 1`
* `I`, `[Fintype I]`, `[DecidableEq I]`, `A`: the constraints and the actions
* `hA`: there are two different actions
* `p`, `t`: the constraint that stands for long-term power, and the targets of the others
* `F`: the factors (implicit), with `h1`: assistance counts at the margin 1

The result is the equivalence; `τ(m)` is the quotient of the factors of assistance at `m` and at 1.
-/
theorem sharesOrder_iff [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    {F : Factors I} (h1 : 0 < F.assist 1) :
    SharesOrder p (marginRule p t F : ℝ → DataRule (ManyData I) A) ↔
      ∃ τ : ℝ → ℝ, ∀ m, 0 < m → 0 < τ m ∧ F.assist m = τ m * F.assist 1 ∧
        (F.short m = fun i => τ m * Function.update (F.short 1) p (F.short 1 p / m) i) ∧
          F.surplus m = fun i => τ m * Function.update (F.surplus 1) p (F.surplus 1 p / m) i := by
  constructor
  · intro H
    refine ⟨fun m => F.assist m / F.assist 1, fun m hm => ?_⟩
    have key : ∀ y z, scoreOf (aimAt p t 1) (F.assist 1) (F.short 1) (F.surplus 1) y ≤
        scoreOf (aimAt p t 1) (F.assist 1) (F.short 1) (F.surplus 1) z ↔
          scoreOf (aimAt p t 1) (F.assist m) (Function.update (F.short m) p (m * F.short m p))
            (Function.update (F.surplus m) p (m * F.surplus m p)) y ≤
          scoreOf (aimAt p t 1) (F.assist m) (Function.update (F.short m) p (m * F.short m p))
            (Function.update (F.surplus m) p (m * F.surplus m p)) z := fun y z => by
      obtain ⟨l, x, a₁, a₂, hl, m1, m2, e1, e2⟩ := exists_menu hA y z
      have h := H 1 m one_pos hm l x hl a₁ m1 a₂ m2
      rw [scaled_rule p t F 1 hm, scaled_rule p t F 1 hm, prob_le_iff_score _ _ _ _ hl m1 m2,
        mul_one, e1, e2] at h
      refine Iff.trans ?_ h.symm
      have g := prob_le_iff_score (aimAt p t 1) (F.assist 1) (F.short 1) (F.surplus 1) hl m1 m2
      rw [e1, e2] at g
      exact g.symm
    obtain ⟨g1, g2, g3⟩ := factors_of_order _ h1 key
    -- a factor that is right after scaling
    have back : ∀ f g : I → ℝ,
        (∀ i, Function.update f p (m * f p) i = F.assist m / F.assist 1 * g i) →
          f = fun i => F.assist m / F.assist 1 * Function.update g p (g p / m) i := fun f g h =>
      funext fun i => by
        by_cases hi : i = p
        · subst hi
          have := h i
          rw [Function.update_self] at this
          rw [Function.update_self, ← mul_div_assoc, ← this, mul_div_cancel_left₀ _ hm.ne']
        · have := h i
          rw [Function.update_of_ne hi] at this
          rw [Function.update_of_ne hi, this]
    exact ⟨div_pos g1 h1, (div_mul_cancel₀ _ h1.ne').symm, back _ _ g2, back _ _ g3⟩
  · rintro ⟨τ, h⟩ m s hm hs l x hl a₁ m1 a₂ m2
    have h2 := sharesOrder_of_share (A := A) p t (fun m hm => (h m hm).1) (F.assist 1) (F.short 1)
      (F.surplus 1) m s hm hs l x hl a₁ m1 a₂ m2
    have e : ∀ m, 0 < m → (marginRule p t F m : DataRule (ManyData I) A) =
        marginRule p t (shareFactors p τ (F.assist 1) (F.short 1) (F.surplus 1)) m := fun m hm => by
      rw [marginRule, (h m hm).2.1, (h m hm).2.2.1, (h m hm).2.2.2]
      rfl
    rw [e m hm, e _ (mul_pos hs hm)]
    exact h2

/-! ### The axioms on strictness -/

/-- the score at a margin, split into the term of long-term power and the rest.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `p`, `t`, `F`: the constraint that stands for long-term power, the targets of the others and the
  factors
* `m`: the margin
* `y`: the data of an action

The result is the equation. -/
theorem score_split [Fintype I] [DecidableEq I] (p : I) (t : I → ℝ) (F : Factors I) (m : ℝ)
    (y : ManyData I) : scoreOf (aimAt p t m) (F.assist m) (F.short m) (F.surplus m) y =
      (F.surplus m p * max 0 (y.1 p - m) - F.short m p * max 0 (m - y.1 p)) +
        (F.assist m * y.2 + ∑ j ∈ Finset.univ.erase p,
          (F.surplus m j * max 0 (y.1 j - t j) - F.short m j * max 0 (t j - y.1 j))) := by
  rw [scoreOf, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  have e : aimAt p t m p = m := Function.update_self _ _ _
  have e2 : ∑ j ∈ Finset.univ.erase p, (F.surplus m j * max 0 (y.1 j - aimAt p t m j) -
      F.short m j * max 0 (aimAt p t m j - y.1 j)) = ∑ j ∈ Finset.univ.erase p,
        (F.surplus m j * max 0 (y.1 j - t j) - F.short m j * max 0 (t j - y.1 j)) :=
    Finset.sum_congr rfl fun j hj => by
      rw [show aimAt p t m j = t j from Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
  rw [e, e2]
  ring

/-- the score of an action that leaves the margin `m + u` and meets the other targets exactly.

* `I`: the constraints (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `p`, `t`, `α`, `b`, `c`: the constraint that stands for long-term power, the targets and the
  factors
* `m`, `u`, `q`: the margin, the change of the margin and the assistance value

The result is the equation. -/
theorem score_near [Fintype I] [DecidableEq I] (p : I) (t : I → ℝ) (α : ℝ) (b c : I → ℝ)
    (m u q : ℝ) : scoreOf (aimAt p t m) α b c (Function.update t p (m + u), q) =
      α * q + (c p * max 0 u - b p * max 0 (-u)) := by
  have h := scoreOf_one (aimAt p t m) α b c p (m + u) q
  rw [aimAt, Function.update_idem, Function.update_self, add_sub_cancel_left,
    show m - (m + u) = -u by ring] at h
  rw [aimAt]
  exact h

/-- of two actions under the exponential rule, one is less probable exactly if its score is less.

* `I`, `A`: the constraints, the actions (implicit)
* `[Fintype I]`: `I` is finite
* `t`, `α`, `b`, `c`, `l`, `x`, `hm`, `a₁`, `a₂`, `h1`, `h2`: as in `prob_le_iff_score`

The result is the equivalence. -/
theorem prob_lt_iff_score [Fintype I] (t : I → ℝ) (α : ℝ) (b c : I → ℝ) {l : List A}
    {x : A → ManyData I} (hm : IsMenu Set.univ l x) {a₁ a₂ : A} (h1 : a₁ ∈ l) (h2 : a₂ ∈ l) :
    actProb (severalRule t α b c) l x a₁ < actProb (severalRule t α b c) l x a₂ ↔
      scoreOf t α b c (x a₁) < scoreOf t α b c (x a₂) := by
  rw [← not_le, ← not_le, prob_le_iff_score t α b c hm h2 h1]

/-- **Assistance counts exactly if its factor is positive at every margin.**

* `I`, `A`: the constraints, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`: there are two different actions
* `p`, `t`, `F`: the constraint that stands for long-term power, the targets of the others and the
  factors

The result is the equivalence. -/
theorem assistCounts_iff [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    (F : Factors I) : AssistCounts (marginRule p t F : ℝ → DataRule (ManyData I) A) ↔
      ∀ m, 0 < m → 0 < F.assist m := by
  constructor
  · intro H m hm
    obtain ⟨l, x, a, b, hl, ha, hb, e1, e2⟩ :=
      exists_menu hA ((aimAt p t m, 0) : ManyData I) (aimAt p t m, 1)
    have h := (prob_lt_iff_score _ _ _ _ hl ha hb).1
      (H m hm l x hl a ha b hb (by rw [e1, e2]) (by rw [e1, e2, zero_add]))
    rw [e1, e2, scoreOf_self, scoreOf_self] at h
    linarith
  · intro H m hm l x hl a ha b hb h1 h2
    refine (prob_lt_iff_score _ _ _ _ hl ha hb).2 ?_
    rw [scoreOf, scoreOf, h1, h2]
    linarith [H m hm]

/-- **Long-term power counts exactly if the factor of its shortfall is positive at every margin.**

* `I`, `A`: the constraints, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`, `p`, `t`, `F`: as in `assistCounts_iff`

The result is the equivalence. -/
theorem powerCounts_iff [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    (F : Factors I) : PowerCounts p (marginRule p t F : ℝ → DataRule (ManyData I) A) ↔
      ∀ m, 0 < m → 0 < F.short m p := by
  constructor
  · intro H m hm
    obtain ⟨l, x, a, b, hl, ha, hb, e1, e2⟩ := exists_menu hA
      ((Function.update t p (m + -1), 0) : ManyData I) (Function.update t p (m + 0), 0)
    have h := (prob_lt_iff_score _ _ _ _ hl ha hb).1 (H m hm l x hl a ha b hb
      (by rw [e1]; exact Function.update_self _ _ _)
      (by rw [e2]; exact (Function.update_self _ _ _).trans (add_zero m))
      (fun j hj => by
        rw [e1, e2]
        exact (Function.update_of_ne hj _ _).trans (Function.update_of_ne hj _ _).symm)
      (by rw [e1, e2]))
    rw [e1, e2, score_near, score_near, neg_neg, neg_zero, max_self,
      max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), max_eq_right zero_le_one] at h
    linarith
  · intro H m hm l x hl a ha b hb h1 h2 h3 h4
    refine (prob_lt_iff_score _ _ _ _ hl ha hb).2 ?_
    rw [score_split p t F m, score_split p t F m, h1, h2, h4,
      Finset.sum_congr rfl fun j hj => by rw [h3 j (Finset.ne_of_mem_erase hj)],
      show m - 1 - m = -1 by ring, show m - (m - 1) = 1 by ring, sub_self, max_self,
      max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), max_eq_right zero_le_one]
    linarith [H m hm]

/-- a shift of the margin that an action leaves.

* `I`: the constraints (implicit)
* `[DecidableEq I]`: equality in `I` can be decided
* `p`, `t`: the constraint that stands for long-term power, and the levels of the others
* `m`, `m'`, `u`, `q`: two margins, the change of the margin and the assistance value

The result is the equation between the data. -/
theorem shift_near [DecidableEq I] (p : I) (t : I → ℝ) (m m' u q : ℝ) :
    shiftAt p (m' - m) ((Function.update t p (m + u), q) : ManyData I) =
      (Function.update t p (m' + u), q) := by
  show ((Function.update (Function.update t p (m + u)) p (Function.update t p (m + u) p + (m' - m)),
    q) : ManyData I) = _
  rw [Function.update_idem, Function.update_self, show m + u + (m' - m) = m' + u by ring]

/-- **Each unit of long-term power counts alike below `k` exactly if both factors of long-term power
are constant there.**

* `I`, `A`: the constraints, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`, `p`, `t`, `F`: as in `assistCounts_iff`
* `k`: the margin

The result is the equivalence. -/
theorem samePenalty_iff [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    (F : Factors I) (k : ℝ) :
    SamePenalty p k (marginRule p t F : ℝ → DataRule (ManyData I) A) ↔
      ∀ m m', 0 < m → m ≤ k → 0 < m' → m' ≤ k →
        F.short m' p = F.short m p ∧ F.surplus m' p = F.surplus m p := by
  constructor
  · intro H m m' hm hmk hm' hmk'
    -- the term of long-term power after a change `u` of the margin
    have key : ∀ u : ℝ, F.surplus m' p * max 0 u - F.short m' p * max 0 (-u) =
        F.surplus m p * max 0 u - F.short m p * max 0 (-u) := fun u => by
      obtain ⟨a, b, hab⟩ := hA
      obtain ⟨x, e1, e2⟩ := exists_pair_data hab ((Function.update t p (m + u), 0) : ManyData I)
        (Function.update t p (m + 0), 0)
      have hl : IsMenu Set.univ [a, b] x := isMenu_pair hab (Set.mem_univ _) (Set.mem_univ _)
      have ha : a ∈ [a, b] := List.mem_cons_self
      have hb : b ∈ [a, b] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
      have like : ∀ c ∈ [a, b], (∀ j, j ≠ p → (x c).1 j = t j) ∧ (x c).2 = 0 := fun c hc => by
        rcases List.mem_cons.1 hc with rfl | hc
        · rw [e1]
          exact ⟨fun j hj => Function.update_of_ne hj _ _, rfl⟩
        · rw [List.mem_singleton.1 hc, e2]
          exact ⟨fun j hj => Function.update_of_ne hj _ _, rfl⟩
      have h := H m m' hm hmk hm' hmk' _ x hl fun c hc d hd =>
        ⟨fun j hj => ((like c hc).1 j hj).trans ((like d hd).1 j hj).symm,
          (like c hc).2.trans (like d hd).2.symm⟩
      have h2 := cross_of_same (severalWeight_pos _ _ _ _) (severalWeight_pos _ _ _ _) hl.nodup
        ha hb (h a ha) (h b hb)
      simp only [e1, e2, shift_near] at h2
      have h3 : Real.exp (scoreOf (aimAt p t m') (F.assist m') (F.short m') (F.surplus m')
          (Function.update t p (m' + u), 0)) * Real.exp (scoreOf (aimAt p t m) (F.assist m)
            (F.short m) (F.surplus m) (Function.update t p (m + 0), 0)) =
          Real.exp (scoreOf (aimAt p t m) (F.assist m) (F.short m) (F.surplus m)
            (Function.update t p (m + u), 0)) * Real.exp (scoreOf (aimAt p t m') (F.assist m')
              (F.short m') (F.surplus m') (Function.update t p (m' + 0), 0)) := h2
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_exp, score_near, score_near, score_near,
        score_near, neg_zero, max_self] at h3
      linarith
    have h1 := key (-1)
    have h2 := key 1
    rw [neg_neg, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), max_eq_right zero_le_one] at h1
    rw [max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), max_eq_right zero_le_one] at h2
    exact ⟨by linarith, by linarith⟩
  · intro H m m' hm hmk hm' hmk' l x hl like a ha
    obtain ⟨h1, h2⟩ := H m m' hm hmk hm' hmk'
    -- everything but long-term power, at a margin
    let rest : ℝ → A → ℝ := fun m c => F.assist m * (x c).2 + ∑ j ∈ Finset.univ.erase p,
      (F.surplus m j * max 0 ((x c).1 j - t j) - F.short m j * max 0 (t j - (x c).1 j))
    have hr : ∀ m, ∀ c ∈ l, rest m c = rest m a := fun m c hc => by
      obtain ⟨g1, g2⟩ := like c hc a ha
      show _ + _ = _ + _
      rw [g2, Finset.sum_congr rfl fun j hj => by rw [g1 j (Finset.ne_of_mem_erase hj)]]
    refine actProb_of_mul hl.nodup (Real.exp_pos (rest m' a - rest m a)) (fun c hc => ?_) ha
    show Real.exp (scoreOf _ _ _ _ _) = Real.exp _ * Real.exp (scoreOf _ _ _ _ _)
    rw [← Real.exp_add, Real.exp_eq_exp, score_split p t F m', score_split p t F m]
    have e1 : (shiftAt p (m' - m) (x c)).1 p = (x c).1 p + (m' - m) := Function.update_self _ _ _
    have e2 : ∑ j ∈ Finset.univ.erase p,
        (F.surplus m' j * max 0 ((shiftAt p (m' - m) (x c)).1 j - t j) -
          F.short m' j * max 0 (t j - (shiftAt p (m' - m) (x c)).1 j)) =
          ∑ j ∈ Finset.univ.erase p, (F.surplus m' j * max 0 ((x c).1 j - t j)
            - F.short m' j * max 0 (t j - (x c).1 j)) := Finset.sum_congr rfl fun j hj => by
      rw [show (shiftAt p (m' - m) (x c)).1 j = (x c).1 j from
        Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _]
    rw [e1, e2, h1, h2, show (x c).1 p + (m' - m) - m' = (x c).1 p - m by ring,
      show m' - ((x c).1 p + (m' - m)) = m - (x c).1 p by ring]
    have g1 := hr m c hc
    have g2 := hr m' c hc
    simp only [rest] at g1 g2 ⊢
    have g3 : (shiftAt p (m' - m) (x c)).2 = (x c).2 := rfl
    rw [g3]
    linarith

/-- **From the margin `k` on the margin does not matter where all actions keep it, exactly if the
factors of assistance and of the other constraints are constant there.**

* `I`, `A`: the constraints, the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`, `p`, `t`, `F`: as in `assistCounts_iff`
* `k`: the margin

The result is the equivalence. -/
theorem sameOthers_iff [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (p : I) (t : I → ℝ)
    (F : Factors I) (k : ℝ) :
    SameOthers p k (marginRule p t F : ℝ → DataRule (ManyData I) A) ↔
      ∀ m m', 0 < m → k ≤ m → 0 < m' → k ≤ m' → F.assist m' = F.assist m ∧
        ∀ j, j ≠ p → F.short m' j = F.short m j ∧ F.surplus m' j = F.surplus m j := by
  constructor
  · intro H m m' hm hmk hm' hmk'
    -- an action that changes one other level, or only assistance, and keeps the margin
    have key : ∀ (y : ℝ → ManyData I), (∀ m, (y m).1 p = m) →
        (∀ m m', shiftAt p (m' - m) (y m) = y m') →
          scoreOf (aimAt p t m') (F.assist m') (F.short m') (F.surplus m') (y m') =
            scoreOf (aimAt p t m) (F.assist m) (F.short m) (F.surplus m) (y m) := fun y hy hs => by
      obtain ⟨a, b, hab⟩ := hA
      obtain ⟨x, e1, e2⟩ := exists_pair_data hab (y m) ((aimAt p t m, 0) : ManyData I)
      have hl : IsMenu Set.univ [a, b] x := isMenu_pair hab (Set.mem_univ _) (Set.mem_univ _)
      have ha : a ∈ [a, b] := List.mem_cons_self
      have hb : b ∈ [a, b] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
      have h := H m m' hm hmk hm' hmk' _ x hl fun c hc => by
        rcases List.mem_cons.1 hc with rfl | hc
        · rw [e1]
          exact hy m
        · rw [List.mem_singleton.1 hc, e2]
          exact Function.update_self _ _ _
      have h2 := cross_of_same (severalWeight_pos _ _ _ _) (severalWeight_pos _ _ _ _) hl.nodup
        ha hb (h a ha) (h b hb)
      have e3 : shiftAt p (m' - m) ((aimAt p t m, 0) : ManyData I) = (aimAt p t m', 0) := by
        show ((Function.update (Function.update t p m) p (Function.update t p m p + (m' - m)), 0) :
          ManyData I) = _
        rw [Function.update_idem, Function.update_self, add_sub_cancel]
        rfl
      simp only [e1, e2, hs, e3] at h2
      have h3 : Real.exp (scoreOf (aimAt p t m') (F.assist m') (F.short m') (F.surplus m') (y m')) *
          Real.exp (scoreOf (aimAt p t m) (F.assist m) (F.short m) (F.surplus m) (aimAt p t m, 0)) =
            Real.exp (scoreOf (aimAt p t m) (F.assist m) (F.short m) (F.surplus m) (y m)) *
              Real.exp (scoreOf (aimAt p t m') (F.assist m') (F.short m') (F.surplus m')
                (aimAt p t m', 0)) := h2
      rw [scoreOf_self, scoreOf_self, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one,
        Real.exp_eq_exp] at h3
      exact h3
    have other : ∀ j, j ≠ p → ∀ u : ℝ,
        F.surplus m' j * max 0 u - F.short m' j * max 0 (-u) =
          F.surplus m j * max 0 u - F.short m j * max 0 (-u) := fun j hj u => by
      have h := key (fun m => (Function.update (aimAt p t m) j (t j + u), 0))
        (fun m => (Function.update_of_ne hj.symm _ _).trans (Function.update_self _ _ _))
        (fun m m' => by
          show ((Function.update (Function.update (Function.update t p m) j (t j + u)) p
            (Function.update (Function.update t p m) j (t j + u) p + (m' - m)), 0) : ManyData I) = _
          rw [Function.update_of_ne hj.symm, Function.update_self, add_sub_cancel,
            Function.update_comm hj, Function.update_idem]
          rfl)
      rw [scoreOf_one, scoreOf_one, show aimAt p t m' j = t j from Function.update_of_ne hj _ _,
        show aimAt p t m j = t j from Function.update_of_ne hj _ _, add_sub_cancel_left,
        show t j - (t j + u) = -u by ring] at h
      linarith
    refine ⟨?_, fun j hj => ?_⟩
    · have h := key (fun m => (aimAt p t m, 1)) (fun m => Function.update_self _ _ _) fun m m' => by
        show ((Function.update (Function.update t p m) p (Function.update t p m p + (m' - m)), 1) :
          ManyData I) = _
        rw [Function.update_idem, Function.update_self, add_sub_cancel]
        rfl
      simp only [scoreOf_self, mul_one] at h
      exact h
    · have h1 := other j hj (-1)
      have h2 := other j hj 1
      rw [neg_neg, max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), max_eq_right zero_le_one] at h1
      rw [max_eq_left (by norm_num : (-1 : ℝ) ≤ 0), max_eq_right zero_le_one] at h2
      exact ⟨by linarith, by linarith⟩
  · intro H m m' hm hmk hm' hmk' l x hl keep a ha
    obtain ⟨h1, h2⟩ := H m m' hm hmk hm' hmk'
    refine actProb_of_mul hl.nodup one_pos (fun c hc => ?_) ha
    show Real.exp (scoreOf _ _ _ _ _) = 1 * Real.exp (scoreOf _ _ _ _ _)
    rw [one_mul, Real.exp_eq_exp, score_split p t F m', score_split p t F m]
    have e1 : (shiftAt p (m' - m) (x c)).1 p = m' := by
      rw [show (shiftAt p (m' - m) (x c)).1 p = (x c).1 p + (m' - m) from
        Function.update_self _ _ _, keep c hc, add_sub_cancel]
    have e2 : ∑ j ∈ Finset.univ.erase p,
        (F.surplus m' j * max 0 ((shiftAt p (m' - m) (x c)).1 j - t j) -
          F.short m' j * max 0 (t j - (shiftAt p (m' - m) (x c)).1 j)) =
          ∑ j ∈ Finset.univ.erase p, (F.surplus m j * max 0 ((x c).1 j - t j)
            - F.short m j * max 0 (t j - (x c).1 j)) := Finset.sum_congr rfl fun j hj => by
      have hj' := Finset.ne_of_mem_erase hj
      rw [show (shiftAt p (m' - m) (x c)).1 j = (x c).1 j from Function.update_of_ne hj' _ _,
        (h2 j hj').1, (h2 j hj').2]
    rw [e1, e2, keep c hc, h1]
    simp only [sub_self, max_self, mul_zero]
    rfl

end SafeAgents.Constrained
