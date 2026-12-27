import SafeAgents.Models.Basics
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Only the mean does not see how two drawn numbers go together

A number `X` is drawn: finitely many cases with probabilities. A rule `e` gives for each drawn
number a sure number that is as good. Here are three demands on such a rule (`Exchange`), for
numbers in an interval `T` and a share `0 < β < 1`:

* a number that is sure is its own equivalent;
* what is at least as great in every case has at least as great an equivalent;
* the equivalent of `(1 − β) X + β Y` depends only on the law of `X` and the law of `Y`, each taken
  alone, and not on how the two go together.

`exchange_iff_mean`: these demands hold exactly for the mean `∑ p(m) X(m)`. No continuity is asked.

The idea. By the third demand `Y` may be replaced by a copy of `X` that is drawn apart. So `X` has
the same equivalent as `(1 − β) X + β X′`, with two independent copies, and the variance of this
mixture is less by a fixed factor (`Exchange.copy`, `copy_moments`). After many such steps the
number is near its mean, but for an event with a small probability. Such an event moves the
equivalent only a little (`Exchange.rare`): a difference on an event of probability `q` can be split
into smaller differences on two events of probability `q` that exclude each other.

`UncertainModels.lean` uses this for the powers of several persons in each of several models.

Definitions: `SameLaw`, `Equivalent`, `Exchange`.
-/

namespace SafeAgents

open Finset

namespace Uncertain

/-! ### Drawn numbers and their sure equivalents -/

/-- two drawn numbers have the same law: every function of them has the same mean.

* `M`, `M'`: the cases on the two sides (implicit)
* `[Fintype M]`: finitely many cases
* `[Fintype M']`: finitely many cases on the other side
* `p`, `p'`: the probabilities of the cases
* `X`, `X'`: the numbers drawn

The result is a proposition. -/
def SameLaw {M M' : Type} [Fintype M] [Fintype M'] (p : M → ℝ) (X : M → ℝ) (p' : M' → ℝ)
    (X' : M' → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, ∑ m, p m * f (X m) = ∑ m, p' m * f (X' m)

/-- the type of the rules that give a sure number for each drawn number: finitely many cases, their
probabilities and the number in each case. -/
abbrev Equivalent : Type 1 := ∀ (M : Type) [Fintype M], (M → ℝ) → (M → ℝ) → ℝ

/-- **three demands on a rule that gives a sure number for each drawn number**: a sure number is its
own equivalent, more in every case is not less, and of two parts with the shares `1 − β` and `β`
only their laws count, not how they go together.

* `T`: the numbers that can be drawn
* `β`: the share of the second part
* `e`: the rule

The result is a proposition. -/
structure Exchange (T : Set ℝ) (β : ℝ) (e : Equivalent) : Prop where
  /-- a number that is sure is its own equivalent -/
  sure : ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ a ∈ T, e M p (fun _ => a) = a
  /-- what is at least as great in every case has at least as great an equivalent -/
  mono : ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ X Y : M → ℝ, (∀ m, X m ∈ T) →
    (∀ m, Y m ∈ T) → (∀ m, X m ≤ Y m) → e M p X ≤ e M p Y
  /-- of a mixture with the shares `1 − β` and `β` only the laws of the two parts count -/
  swap : ∀ (M M' : Type) [Fintype M] [Fintype M'] (p : M → ℝ) (p' : M' → ℝ), IsLaw p → IsLaw p' →
    ∀ (X Y : M → ℝ) (X' Y' : M' → ℝ), (∀ m, X m ∈ T) → (∀ m, Y m ∈ T) → (∀ m, X' m ∈ T) →
    (∀ m, Y' m ∈ T) → SameLaw p X p' X' → SameLaw p Y p' Y' →
    e M p (fun m => (1 - β) * X m + β * Y m) = e M' p' (fun m => (1 - β) * X' m + β * Y' m)

variable {T : Set ℝ} {β : ℝ} {e : Equivalent}

/-- the demands stay when all signs are changed: the rule `X ↦ −e(−X)` meets them for the numbers
`−T`.

* `he`: `Exchange T β e`
* `T`: the numbers that can be drawn (implicit)
* `β`: the share of the second part (implicit)
* `e`: the rule (implicit), with `he`: it meets the three demands

The result is the property. -/
theorem Exchange.mirror (he : Exchange T β e) :
    Exchange (Neg.neg ⁻¹' T) β (fun M _ p X => -e M p (fun m => -X m)) where
  sure M _ p hp a ha := by
    have h := he.sure M p hp (-a) ha
    simp only [h, neg_neg]
  mono M _ p hp X Y hX hY h := by
    have h' := he.mono M p hp (fun m => -Y m) (fun m => -X m) hY hX fun m => neg_le_neg (h m)
    exact neg_le_neg h'
  swap M M' _ _ p p' hp hp' X Y X' Y' hX hY hX' hY' h1 h2 := by
    have h' := he.swap M M' p p' hp hp' (fun m => -X m) (fun m => -Y m) (fun m => -X' m)
      (fun m => -Y' m) hX hY hX' hY' (fun f => h1 fun x => f (-x)) (fun f => h2 fun x => f (-x))
    have e1 : (fun m => -((1 - β) * X m + β * Y m)) = fun m => (1 - β) * -X m + β * -Y m :=
      funext fun m => by ring
    have e2 : (fun m => -((1 - β) * X' m + β * Y' m)) = fun m => (1 - β) * -X' m + β * -Y' m :=
      funext fun m => by ring
    simp only [e1, e2, h']

/-! ### A rare difference counts little -/

open Classical in
/-- **a difference on an event with a small probability counts little**: if the event has at most
the probability `2^(−j)`, then `a`, with `t` more on the event, has at most the equivalent `a +
max(β, 1 − β)^j t`.

* `hT`, `h0`, `h1`, `he`: `T.OrdConnected`; `0 < β`; `β < 1`; `Exchange T β e`
* `T`: the numbers that can be drawn (implicit), with `hT`: with two numbers it contains all between
  them
* `β`: the share of the second part (implicit), with `h0`, `h1`: strictly between 0 and 1
* `e`: the rule that gives a sure number for a drawn one (implicit), with `he`: it meets the three
  demands
* `j`: the number of halvings
* `M`: the cases
* `[Fintype M]`: finitely many cases
* `p`: the probabilities

The result is the inequality, for each event `E` and all numbers `a` (outside the event) and `t ≥ 0`
(the difference on the event) with `a` and `a + t` in `T`, if `p` is a law and the event is rare
enough. -/
theorem Exchange.rare (hT : T.OrdConnected) (h0 : 0 < β) (h1 : β < 1) (he : Exchange T β e)
    (j : ℕ) : ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ (E : M → Prop) (a t : ℝ), 0 ≤ t →
      a ∈ T → a + t ∈ T → (∑ m, if E m then p m else 0) * 2 ^ j ≤ 1 →
      e M p (fun m => if E m then a + t else a) ≤ a + max β (1 - β) ^ j * t := by
  induction j with
  | zero =>
    intro M _ p hp E a t ht ha hat _
    have h := he.mono M p hp (fun m => if E m then a + t else a) (fun _ => a + t)
      (fun m => by split_ifs <;> assumption) (fun _ => hat)
      (fun m => by split_ifs <;> linarith)
    rw [he.sure M p hp _ hat] at h
    simpa using h
  | succ j ih =>
    intro M _ p hp E a t ht ha hat hq
    set r := max β (1 - β) with hr
    have r0 : 0 < r := lt_max_of_lt_left h0
    have r1 : r ≤ 1 := max_le h1.le (by linarith)
    obtain ⟨q, hqe⟩ : ∃ q, q = ∑ m, if E m then p m else 0 := ⟨_, rfl⟩
    rw [← hqe] at hq
    have q0 : 0 ≤ q := by
      rw [hqe]
      exact sum_nonneg fun m _ => by split_ifs; exacts [hp.1 m, le_rfl]
    have q2 : 2 * q ≤ 1 := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      rw [pow_succ] at hq
      nlinarith
    have hart : a + r * t ∈ T := hT.out ha hat ⟨by nlinarith, by nlinarith⟩
    have hlaw : IsLaw (![q, q, 1 - 2 * q] : Fin 3 → ℝ) := by
      refine ⟨fun i => ?_, by simp [Fin.sum_univ_three]; ring⟩
      fin_cases i
      · exact q0
      · exact q0
      · change 0 ≤ 1 - 2 * q
        linarith
    have hE : ∀ f : ℝ → ℝ, ∑ m, p m * f (if E m then a + t else a) =
        q * f (a + t) + (1 - q) * f a := by
      intro f
      have e1 : ∀ m, p m * f (if E m then a + t else a) =
          (if E m then p m else 0) * (f (a + t) - f a) + p m * f a := by
        intro m
        split_ifs <;> ring
      rw [sum_congr rfl fun m _ => e1 m, sum_add_distrib, ← sum_mul, ← sum_mul, ← hqe, hp.2]
      ring
    have h := he.swap M (Fin 3) p ![q, q, 1 - 2 * q] hp hlaw
      (fun m => if E m then a + t else a) (fun m => if E m then a + t else a)
      ![a + t, a, a] ![a, a + t, a]
      (fun m => by split_ifs <;> assumption)
      (fun m => by split_ifs <;> assumption)
      (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
      (fun f => by rw [hE f]; simp [Fin.sum_univ_three]; ring)
      (fun f => by rw [hE f]; simp [Fin.sum_univ_three]; ring)
    have e2 : (fun m => (1 - β) * (if E m then a + t else a) + β * (if E m then a + t else a)) =
        fun m => if E m then a + t else a := funext fun m => by ring
    rw [e2] at h
    rw [h]
    obtain ⟨E', hE'⟩ : ∃ E' : Fin 3 → Prop, E' = fun i => i ≠ 2 := ⟨_, rfl⟩
    have p0 : E' 0 := by rw [hE']; decide
    have p1 : E' 1 := by rw [hE']; decide
    have p2 : ¬ E' 2 := by rw [hE']; decide
    have h3 := ih (Fin 3) ![q, q, 1 - 2 * q] hlaw E' a (r * t) (by positivity) ha hart
      (by
        rw [Fin.sum_univ_three, ite_eq_left p0, ite_eq_left p1, ite_eq_right p2]
        change (q + q + 0) * 2 ^ j ≤ 1
        calc (q + q + 0) * 2 ^ j = q * 2 ^ (j + 1) := by ring
          _ ≤ 1 := hq)
    refine (he.mono (Fin 3) _ hlaw _ (fun i => if E' i then a + r * t else a) ?_ ?_ ?_).trans
      (h3.trans (le_of_eq (by ring : a + r ^ j * (r * t) = a + r ^ (j + 1) * t)))
    · have b1 : a + (1 - β) * t ∈ T := hT.out ha hat ⟨by nlinarith, by nlinarith⟩
      have b2 : a + β * t ∈ T := hT.out ha hat ⟨by nlinarith, by nlinarith⟩
      intro i
      fin_cases i
      · change (1 - β) * (a + t) + β * a ∈ T
        convert b1 using 1; ring
      · change (1 - β) * a + β * (a + t) ∈ T
        convert b2 using 1; ring
      · change (1 - β) * a + β * a ∈ T
        convert ha using 1; ring
    · intro i
      split_ifs <;> assumption
    · have b1 : (1 - β) * t ≤ r * t := mul_le_mul_of_nonneg_right (le_max_right _ _) ht
      have b2 : β * t ≤ r * t := mul_le_mul_of_nonneg_right (le_max_left _ _) ht
      intro i
      fin_cases i
      · change (1 - β) * (a + t) + β * a ≤ if E' 0 then a + r * t else a
        rw [ite_eq_left p0]
        linarith
      · change (1 - β) * a + β * (a + t) ≤ if E' 1 then a + r * t else a
        rw [ite_eq_left p1]
        linarith
      · change (1 - β) * a + β * a ≤ if E' 2 then a + r * t else a
        rw [ite_eq_right p2]
        linarith

/-! ### Two copies drawn apart -/

/-- **two copies drawn apart have the same equivalent as one**: the pairs of cases with the product
of the probabilities are a law, and `(1 − β) X + β X′` for two independent copies has the equivalent
of `X`.

* `he`, `hp`, `hX`: `Exchange T β e`; `IsLaw p`; `∀ (m : M), X m ∈ T`
* `T`: the numbers that can be drawn (implicit)
* `β`: the share of the second part (implicit)
* `e`: the rule (implicit), with `he`: it meets the three demands
* `M`: the cases (implicit)
* `[Fintype M]`: finitely many cases
* `p`: the probabilities (implicit), with `hp`: a law
* `X`: the number drawn (implicit), with `hX`: in `T`

The result: the law of the pairs, and the equation. -/
theorem Exchange.copy (he : Exchange T β e) {M : Type} [Fintype M] {p : M → ℝ} (hp : IsLaw p)
    {X : M → ℝ} (hX : ∀ m, X m ∈ T) :
    IsLaw (fun k : M × M => p k.1 * p k.2) ∧
      e (M × M) (fun k => p k.1 * p k.2) (fun k => (1 - β) * X k.1 + β * X k.2) = e M p X := by
  have h1 : ∀ f : M → ℝ, ∑ k : M × M, p k.1 * p k.2 * f k.1 = ∑ m, p m * f m := by
    intro f
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun m _ => ?_
    dsimp only
    rw [← sum_mul, ← mul_sum, hp.2, mul_one]
  have h2 : ∀ f : M → ℝ, ∑ k : M × M, p k.1 * p k.2 * f k.2 = ∑ m, p m * f m := by
    intro f
    rw [Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl fun m _ => ?_
    dsimp only
    rw [← sum_mul, ← sum_mul, hp.2, one_mul]
  have hl : IsLaw (fun k : M × M => p k.1 * p k.2) := by
    refine ⟨fun k => mul_nonneg (hp.1 _) (hp.1 _), ?_⟩
    have := h1 fun _ => 1
    simpa [hp.2] using this
  refine ⟨hl, ?_⟩
  have h := he.swap (M × M) M _ p hl hp (fun k => X k.1) (fun k => X k.2) X X (fun _ => hX _)
    (fun _ => hX _) hX hX (fun f => h1 fun m => f (X m)) (fun f => h2 fun m => f (X m))
  rw [h]
  congr 1
  funext m
  ring

/-- the mixture of two copies drawn apart has the same mean and a variance that is less by the
factor `(1 − β)² + β²`.

* `hp`, `hμ`: `IsLaw p`; `∑ m, p m * X m = μ`
* `M`: the cases (implicit)
* `[Fintype M]`: finitely many cases
* `p`: the probabilities (implicit), with `hp`: a law
* `X`: the number drawn (implicit)
* `μ`: its mean (implicit), with `hμ`: the equation for it
* `β`: the share of the second copy

The result: the two equations. -/
theorem copy_moments {M : Type} [Fintype M] {p : M → ℝ} (hp : IsLaw p) {X : M → ℝ} {μ : ℝ}
    (hμ : ∑ m, p m * X m = μ) (β : ℝ) :
    ∑ k : M × M, p k.1 * p k.2 * ((1 - β) * X k.1 + β * X k.2) = μ ∧
    ∑ k : M × M, p k.1 * p k.2 * ((1 - β) * X k.1 + β * X k.2 - μ) ^ 2 =
      ((1 - β) ^ 2 + β ^ 2) * ∑ m, p m * (X m - μ) ^ 2 := by
  have hz : ∑ m, p m * (X m - μ) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.2, hμ]; ring
  constructor
  · rw [Fintype.sum_prod_type]
    have : ∀ m, ∑ k, p m * p k * ((1 - β) * X m + β * X k) =
        (1 - β) * (p m * X m) + β * μ * p m := by
      intro m
      have : ∀ k, p m * p k * ((1 - β) * X m + β * X k) =
          (1 - β) * (p m * X m) * p k + β * p m * (p k * X k) := fun k => by ring
      rw [sum_congr rfl fun k _ => this k, sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hμ]
      ring
    rw [sum_congr rfl fun m _ => this m, sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, hμ]
    ring
  · rw [Fintype.sum_prod_type]
    set V := ∑ m, p m * (X m - μ) ^ 2 with hV
    have : ∀ m, ∑ k, p m * p k * ((1 - β) * X m + β * X k - μ) ^ 2 =
        (1 - β) ^ 2 * (p m * (X m - μ) ^ 2) + β ^ 2 * V * p m := by
      intro m
      have : ∀ k, p m * p k * ((1 - β) * X m + β * X k - μ) ^ 2 =
          (1 - β) ^ 2 * (p m * (X m - μ) ^ 2) * p k + β ^ 2 * p m * (p k * (X k - μ) ^ 2) +
          2 * (1 - β) * β * (p m * (X m - μ)) * (p k * (X k - μ)) := fun k => by ring
      rw [sum_congr rfl fun k _ => this k, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
        ← mul_sum, hp.2, hz, ← hV]
      ring
    rw [sum_congr rfl fun m _ => this m, sum_add_distrib, ← mul_sum, ← mul_sum, hp.2, ← hV]
    ring

/-! ### Only the mean is left -/

open Classical in
/-- **a drawn number with a small variance has an equivalent near its mean**: for each bound above
the mean there is a variance from which on downwards the equivalent is at most the bound.

* `hT`, `h0`, `h1`, `he`: `T.OrdConnected`; `0 < β`; `β < 1`; `Exchange T β e`
* `hlo`, `hhi`, `hlμ`, `hb`: `lo ∈ T`; `hi ∈ T`; `lo ≤ μ`; `μ < b`
* `T`: the numbers that can be drawn (implicit), with `hT`: with two numbers it contains all between
  them
* `β`: the share of the second part (implicit), with `h0`, `h1`: strictly between 0 and 1
* `e`: the rule that gives a sure number for a drawn one (implicit), with `he`: it meets the three
  demands
* `lo`: the least number that is drawn (implicit), with `hlo`: in `T`
* `hi`: the greatest number that is drawn (implicit), with `hhi`: in `T`
* `μ`: the mean (implicit), with `hlμ`: not below `lo`
* `b`: the bound (implicit), with `hb`: above the mean

The result: there is such a variance `v > 0`, the same for all drawn numbers between `lo` and `hi`.
-/
theorem Exchange.near (hT : T.OrdConnected) (h0 : 0 < β) (h1 : β < 1) (he : Exchange T β e)
    {lo hi μ b : ℝ} (hlo : lo ∈ T) (hhi : hi ∈ T) (hlμ : lo ≤ μ) (hb : μ < b) :
    ∃ v > 0, ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ X : M → ℝ,
      (∀ m, X m ∈ Set.Icc lo hi) → ∑ m, p m * (X m - μ) ^ 2 ≤ v → e M p X ≤ b := by
  obtain ⟨c, hc⟩ : ∃ c, c = (μ + b) / 2 := ⟨_, rfl⟩
  have hμc : μ < c := by rw [hc]; linarith
  have hcb : c < b := by rw [hc]; linarith
  rcases le_or_gt hi c with h | h
  · refine ⟨1, one_pos, fun M _ p hp X hX _ => ?_⟩
    have := he.mono M p hp X (fun _ => hi) (fun m => hT.out hlo hhi (hX m)) (fun _ => hhi)
      fun m => (hX m).2
    rw [he.sure M p hp hi hhi] at this
    linarith
  · have hcT : c ∈ T := hT.out hlo hhi ⟨by linarith, h.le⟩
    have r1 : max β (1 - β) < 1 := max_lt h1 (by linarith)
    have r0 : 0 ≤ max β (1 - β) := le_max_of_le_left h0.le
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.2 hcb) (sub_pos.2 h)) r1
    rw [lt_div_iff₀ (sub_pos.2 h)] at hj
    refine ⟨(c - μ) ^ 2 / 2 ^ j, by have := sub_pos.2 hμc; positivity,
      fun M _ p hp X hX hV => ?_⟩
    have hch : (∑ m, if c ≤ X m then p m else 0) * (c - μ) ^ 2 ≤ ∑ m, p m * (X m - μ) ^ 2 := by
      rw [sum_mul]
      refine sum_le_sum fun m _ => ?_
      split_ifs with hm
      · refine mul_le_mul_of_nonneg_left ?_ (hp.1 m)
        have := sub_pos.2 hμc
        nlinarith
      · rw [zero_mul]
        exact mul_nonneg (hp.1 m) (sq_nonneg _)
    have hq : (∑ m, if c ≤ X m then p m else 0) * 2 ^ j ≤ 1 := by
      have hs : 0 < (c - μ) ^ 2 := by have := sub_pos.2 hμc; positivity
      have := hch.trans hV
      rw [le_div_iff₀ (by positivity)] at this
      by_contra hn
      push Not at hn
      nlinarith
    have h3 := he.rare hT h0 h1 j M p hp (fun m => c ≤ X m) c (hi - c) (sub_nonneg.2 h.le) hcT
      (by rw [add_sub_cancel]; exact hhi) hq
    have h4 := he.mono M p hp X (fun m => if c ≤ X m then c + (hi - c) else c)
      (fun m => hT.out hlo hhi (hX m))
      (fun m => by
        split_ifs
        · rw [add_sub_cancel]; exact hhi
        · exact hcT)
      (fun m => by
        split_ifs with hm
        · rw [add_sub_cancel]; exact (hX m).2
        · exact (not_le.1 hm).le)
    linarith

/-- the equivalent is at most the mean.

* `hT`, `h0`, `h1`, `he`, `hp`, `hX`: `T.OrdConnected`; `0 < β`; `β < 1`; `Exchange T β e`; `IsLaw
  p`; `∀ (m : M), X m ∈ T`
* `T`: the numbers that can be drawn (implicit), with `hT`: with two numbers it contains all between
  them
* `β`: the share of the second part (implicit), with `h0`, `h1`: strictly between 0 and 1
* `e`: the rule that gives a sure number for a drawn one (implicit), with `he`: it meets the three
  demands
* `M`: the cases (implicit)
* `[Fintype M]`: finitely many cases
* `p`: the probabilities (implicit), with `hp`: a law
* `X`: the number drawn (implicit), with `hX`: in `T`

The result is the inequality. -/
theorem Exchange.le_mean (hT : T.OrdConnected) (h0 : 0 < β) (h1 : β < 1) (he : Exchange T β e)
    {M : Type} [Fintype M] {p : M → ℝ} (hp : IsLaw p) {X : M → ℝ} (hX : ∀ m, X m ∈ T) :
    e M p X ≤ ∑ m, p m * X m := by
  have hne : Nonempty M := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := hp.2
    simp at this
  obtain ⟨m0, hm0⟩ := Finite.exists_min X
  obtain ⟨m1, hm1⟩ := Finite.exists_max X
  obtain ⟨μ, hμ⟩ : ∃ μ, ∑ m, p m * X m = μ := ⟨_, rfl⟩
  rw [hμ]
  have hlμ : X m0 ≤ μ := by
    rw [← hμ]
    calc X m0 = ∑ m, p m * X m0 := by rw [← sum_mul, hp.2, one_mul]
      _ ≤ _ := sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hm0 m) (hp.1 m)
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  obtain ⟨v, hv, hn⟩ := he.near hT h0 h1 (hX m0) (hX m1) hlμ hb
  have θ1 : (1 - β) ^ 2 + β ^ 2 < 1 := by nlinarith
  have θ0 : 0 ≤ (1 - β) ^ 2 + β ^ 2 := by positivity
  have key : ∀ (n : ℕ) (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ Y : M → ℝ,
      (∀ m, Y m ∈ Set.Icc (X m0) (X m1)) → ∑ m, p m * Y m = μ →
      ((1 - β) ^ 2 + β ^ 2) ^ n * ∑ m, p m * (Y m - μ) ^ 2 ≤ v → e M p Y ≤ b := by
    intro n
    induction n with
    | zero =>
      intro M _ p hp Y hY _ hV
      exact hn M p hp Y hY (by simpa using hV)
    | succ n ih =>
      intro M _ p hp Y hY hm hV
      obtain ⟨hl, hc⟩ := he.copy hp fun m => hT.out (hX m0) (hX m1) (hY m)
      obtain ⟨c1, c2⟩ := copy_moments hp hm β
      rw [← hc]
      refine ih (M × M) _ hl _ (fun k => ?_) c1 ?_
      · obtain ⟨a1, a2⟩ := hY k.1
        obtain ⟨b1, b2⟩ := hY k.2
        have := sub_pos.2 h1
        exact ⟨by nlinarith, by nlinarith⟩
      · rw [c2, ← mul_assoc, ← pow_succ]
        exact hV
  obtain ⟨n, hnn⟩ : ∃ n : ℕ, ((1 - β) ^ 2 + β ^ 2) ^ n * ∑ m, p m * (X m - μ) ^ 2 ≤ v := by
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one θ0 θ1).mul_const
      (∑ m, p m * (X m - μ) ^ 2)
    rw [zero_mul] at hl
    exact ((hl.eventually (gt_mem_nhds hv)).exists).imp fun _ h => h.le
  exact key n M p hp X (fun m => ⟨hm0 m, hm1 m⟩) hμ hnn

/-- **the equivalent is the mean.**

* `hT`, `h0`, `h1`, `he`, `hp`, `hX`: `T.OrdConnected`; `0 < β`; `β < 1`; `Exchange T β e`; `IsLaw
  p`; `∀ (m : M), X m ∈ T`
* `T`: the numbers that can be drawn (implicit), with `hT`: with two numbers it contains all between
  them
* `β`: the share of the second part (implicit), with `h0`, `h1`: strictly between 0 and 1
* `e`: the rule that gives a sure number for a drawn one (implicit), with `he`: it meets the three
  demands
* `M`: the cases (implicit)
* `[Fintype M]`: finitely many cases
* `p`: the probabilities (implicit), with `hp`: a law
* `X`: the number drawn (implicit), with `hX`: in `T`

The result is the equation. -/
theorem Exchange.eq_mean (hT : T.OrdConnected) (h0 : 0 < β) (h1 : β < 1) (he : Exchange T β e)
    {M : Type} [Fintype M] {p : M → ℝ} (hp : IsLaw p) {X : M → ℝ} (hX : ∀ m, X m ∈ T) :
    e M p X = ∑ m, p m * X m := by
  refine le_antisymm (he.le_mean hT h0 h1 hp hX) ?_
  have hT' : (Neg.neg ⁻¹' T).OrdConnected :=
    hT.preimage_anti fun _ _ h => neg_le_neg h
  have h := he.mirror.le_mean hT' h0 h1 hp (X := fun m => -X m)
    (fun m => by simpa using hX m)
  simp only [neg_neg, mul_neg, sum_neg_distrib] at h
  exact neg_le_neg_iff.1 h

/-- **the three demands hold exactly for the mean.**

* `hT`, `h0`, `h1`: `T.OrdConnected`; `0 < β`; `β < 1`
* `T`: the numbers that can be drawn (implicit), with `hT`: with two numbers it contains all between
  them
* `β`: the share of the second part (implicit), with `h0`, `h1`: strictly between 0 and 1
* `e`: the rule that gives a sure number for a drawn one (implicit)

The result is the equivalence. -/
theorem exchange_iff_mean (hT : T.OrdConnected) (h0 : 0 < β) (h1 : β < 1) :
    Exchange T β e ↔ ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ X : M → ℝ,
      (∀ m, X m ∈ T) → e M p X = ∑ m, p m * X m := by
  refine ⟨fun he M _ p hp X hX => he.eq_mean hT h0 h1 hp hX, fun h => ⟨?_, ?_, ?_⟩⟩
  · intro M _ p hp a ha
    rw [h M p hp _ fun _ => ha, ← sum_mul, hp.2, one_mul]
  · intro M _ p hp X Y hX hY hXY
    rw [h M p hp X hX, h M p hp Y hY]
    exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hXY m) (hp.1 m)
  · intro M M' _ _ p p' hp hp' X Y X' Y' hX hY hX' hY' e1 e2
    have hin : ∀ {x y : ℝ}, x ∈ T → y ∈ T → (1 - β) * x + β * y ∈ T := by
      intro x y hx hy
      have := sub_pos.2 h1
      rcases le_total x y with hl | hl
      · exact hT.out hx hy ⟨by nlinarith, by nlinarith⟩
      · exact hT.out hy hx ⟨by nlinarith, by nlinarith⟩
    rw [h M p hp _ fun m => hin (hX m) (hY m), h M' p' hp' _ fun m => hin (hX' m) (hY' m)]
    have s : ∀ (N : Type) [Fintype N] (q : N → ℝ) (A B : N → ℝ),
        ∑ m, q m * ((1 - β) * A m + β * B m) = (1 - β) * ∑ m, q m * A m + β * ∑ m, q m * B m := by
      intro N _ q A B
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun m _ => by ring
    rw [s, s, e1 fun x => x, e2 fun x => x]

end Uncertain

end SafeAgents
