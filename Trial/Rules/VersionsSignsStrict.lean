import Trial.Rules.SeveralOrder
import Trial.Rules.VersionsSigns

/-!
# Strictly better, strictly more probable

‘Better in everything is at least as probable’ is an axiom of the proposed rule with several limits.
It could also be meant strictly. This file has three ways to say it, and for each of them the
numbers of the rule `π(a) ∝ exp(α q(a) + ∑_i (c_i max(0, x_i(a) − t_i) − b_i max(0, t_i − x_i(a))))`
for which it holds. In each of them the first action is nowhere worse than the second one.

1. *At least as probable*, never asked strictly: all numbers are `≥ 0` (`pareto_iff_signs`).
2. *Strictly more probable as soon as it is better in something*: `α`, all `b_i` and all `c_i` are
   positive (`betterSomewhere_iff`).
3. *Strictly more probable as soon as it is better in something that still counts*, that is in
   assistance or in a level that the second action has below its target: `α` and all `b_i` are
   positive, and all `c_i ≥ 0` (`betterUpTo_iff`).
4. *Strictly more probable if it is better in everything at once*, for numbers `≥ 0`: `α > 0`, or
   `b_i` and `c_i` are positive for some limit `i` (`betterEverywhere_iff`).

So the second version excludes the rule without a reward for more than enough (`c = 0`), if there is
a limit at all; the third and the fourth do not. This does not depend on the form of the rule:
‘above its target a higher level changes nothing’ (`EnoughAt`) and the second version exclude each
other for every rule (`enough_excl`).
-/

namespace SafeAgents.Constrained

variable {I A : Type}

/-! ### The three versions -/

/-- **Strictly more probable as soon as it is better in something**, and worse in nothing.

* `I`, `A`: the constraints and the actions (implicit)
* `R`: the rule

The result is a proposition on every two actions of a menu. -/
def BetterSomewhere (R : DataRule (ManyData I) A) : Prop :=
  ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, (x b).1 ≤ (x a).1 → (x b).2 ≤ (x a).2 →
    x a ≠ x b → actProb R l x b < actProb R l x a

/-- **Strictly more probable as soon as it is better in something that still counts**, and worse in
nothing: it gives more assistance, or more of a level that the other action has below its target.

* `I`, `A`: the constraints and the actions (implicit)
* `t`: the targets
* `R`: the rule

The result is a proposition on every two actions of a menu. -/
def BetterUpTo (t : I → ℝ) (R : DataRule (ManyData I) A) : Prop :=
  ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, (x b).1 ≤ (x a).1 → (x b).2 ≤ (x a).2 →
    ((x b).2 < (x a).2 ∨ ∃ i, (x b).1 i < (x a).1 i ∧ (x b).1 i < t i) →
      actProb R l x b < actProb R l x a

/-- **Strictly more probable if it is better in everything at once.**

* `I`, `A`: the constraints and the actions (implicit)
* `R`: the rule

The result is a proposition on every two actions of a menu. -/
def BetterEverywhere (R : DataRule (ManyData I) A) : Prop :=
  ∀ l x, IsMenu Set.univ l x → ∀ a ∈ l, ∀ b ∈ l, (∀ i, (x b).1 i < (x a).1 i) →
    (x b).2 < (x a).2 → actProb R l x b < actProb R l x a

/-! ### One level -/

/-- The part of the score that belongs to one level grows with the level.

* `b`, `c`, `hb`, `hc`: the factors of the shortfall and of the surplus, not negative (the first two
  implicit)
* `t`, `u`, `w`, `h`: the target and two levels, the second at least as high (the first three
  implicit)

The result is an inequality. -/
theorem kink_mono {b c t u w : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (h : u ≤ w) :
    c * max 0 (u - t) - b * max 0 (t - u) ≤ c * max 0 (w - t) - b * max 0 (t - w) :=
  sub_le_sub (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_right h _)) hc)
    (mul_le_mul_of_nonneg_left (max_le_max le_rfl (sub_le_sub_left h _)) hb)

/-- From below the target it grows strictly, if the factor of the shortfall is positive.

* `b`, `c`, `hb`, `hc`: the two factors, the first positive (the first two implicit)
* `t`, `u`, `w`, `h`, `hu`: the target and two levels; the second is higher, and the first is below
  the target (the first three implicit)

The result is a strict inequality. -/
theorem kink_lt_below {b c t u w : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (h : u < w) (hu : u < t) :
    c * max 0 (u - t) - b * max 0 (t - u) < c * max 0 (w - t) - b * max 0 (t - w) := by
  rw [max_eq_left (by linarith : u - t ≤ 0), max_eq_right (by linarith : 0 ≤ t - u)]
  have h1 : max 0 (t - w) < t - u := max_lt (by linarith) (by linarith)
  have h2 := mul_lt_mul_of_pos_left h1 hb
  have h3 := mul_nonneg hc (le_max_left 0 (w - t))
  linarith

/-- From the target on it grows strictly, if the factor of the surplus is positive.

* `b`, `c`, `hc`: the two factors, the second positive (the first two implicit)
* `t`, `u`, `w`, `h`, `hu`: the target and two levels; the second is higher, and the first is not
  below the target (the first three implicit)

The result is a strict inequality. -/
theorem kink_lt_above {b c t u w : ℝ} (hc : 0 < c) (h : u < w) (hu : t ≤ u) :
    c * max 0 (u - t) - b * max 0 (t - u) < c * max 0 (w - t) - b * max 0 (t - w) := by
  rw [max_eq_right (by linarith : 0 ≤ u - t), max_eq_left (by linarith : t - u ≤ 0),
    max_eq_right (by linarith : 0 ≤ w - t), max_eq_left (by linarith : t - w ≤ 0)]
  have h2 := mul_lt_mul_of_pos_left (sub_lt_sub_right h t) hc
  linarith

/-- The score is strictly greater, if one level or assistance is strictly better for it.

* `I`: the constraints (implicit)
* `[Fintype I]`: `I` is finite
* `t`, `α`, `b`, `c`, `hα`, `hb`, `hc`: the targets and the numbers, not negative (the first four
  implicit)
* `y`, `z`, `h1`, `h2`: two data; the second is nowhere worse (the first two implicit)
* `h`: more assistance, which counts, or a level whose part of the score is strictly greater

The result is a strict inequality. -/
theorem score_lt [Fintype I] {t : I → ℝ} {α : ℝ} {b c : I → ℝ} (hα : 0 ≤ α) (hb : ∀ i, 0 ≤ b i)
    (hc : ∀ i, 0 ≤ c i) {y z : ManyData I} (h1 : y.1 ≤ z.1) (h2 : y.2 ≤ z.2)
    (h : (0 < α ∧ y.2 < z.2) ∨ ∃ i, c i * max 0 (y.1 i - t i) - b i * max 0 (t i - y.1 i) <
      c i * max 0 (z.1 i - t i) - b i * max 0 (t i - z.1 i)) :
    scoreOf t α b c y < scoreOf t α b c z := by
  unfold scoreOf
  have h3 : ∀ i ∈ Finset.univ, c i * max 0 (y.1 i - t i) - b i * max 0 (t i - y.1 i) ≤
      c i * max 0 (z.1 i - t i) - b i * max 0 (t i - z.1 i) := fun i _ =>
    kink_mono (hb i) (hc i) (h1 i)
  rcases h with ⟨h4, h5⟩ | ⟨i, h4⟩
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h5 h4) (Finset.sum_le_sum h3)
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h2 hα)
      (Finset.sum_lt_sum h3 ⟨i, Finset.mem_univ i, h4⟩)

/-! ### The numbers -/

section

variable [Fintype I] [DecidableEq I] (hA : ∃ a b : A, a ≠ b) (t : I → ℝ) (α : ℝ) (b c : I → ℝ)

include hA

/-- **‘At least as probable’ holds exactly if no number is negative.**

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`: there are two different actions
* `t`, `α`, `b`, `c`: the targets and the numbers, of any sign

The result is the equivalence. -/
theorem pareto_iff_signs :
    SeveralAxiom.pareto.Holds t (severalRule t α b c : DataRule (ManyData I) A) ↔
      0 ≤ α ∧ (∀ i, 0 ≤ b i) ∧ ∀ i, 0 ≤ c i := by
  refine ⟨fun H => ?_, fun h => severalRule_holds t h.1 h.2.1 h.2.2 .pareto⟩
  -- of two data the better one has at least the same score
  have key : ∀ y z : ManyData I, y.1 ≤ z.1 → y.2 ≤ z.2 →
      scoreOf t α b c y ≤ scoreOf t α b c z := fun y z h1 h2 => by
    obtain ⟨l, x, a, e, hl, ha, he, e1, e2⟩ := exists_menu hA y z
    have h := (prob_le_iff_score t α b c hl ha he).1
      (H l x hl e he a ha (by rw [e1, e2]; exact h1) (by rw [e1, e2]; exact h2))
    rwa [e1, e2] at h
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · have h := key (t, 0) (t, 1) le_rfl zero_le_one
    rw [scoreOf_self, scoreOf_self] at h
    linarith
  · have h := key (Function.update t i (t i - 1), 0) (t, 0)
      (update_le_self_iff.2 (by linarith)) le_rfl
    rw [scoreOf_one, scoreOf_self] at h
    norm_num at h
    exact h
  · have h := key (t, 0) (Function.update t i (t i + 1), 0)
      (le_update_self_iff.2 (by linarith)) le_rfl
    rw [scoreOf_one, scoreOf_self] at h
    norm_num at h
    exact h

/-- **‘Strictly more probable as soon as it is better in something’ holds exactly if all numbers are
positive**, those of the surpluses included.

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`: there are two different actions
* `t`, `α`, `b`, `c`: the targets and the numbers, of any sign

The result is the equivalence. -/
theorem betterSomewhere_iff : BetterSomewhere (severalRule t α b c : DataRule (ManyData I) A) ↔
    0 < α ∧ ∀ i, 0 < b i ∧ 0 < c i := by
  constructor
  · intro H
    have key : ∀ y z : ManyData I, y.1 ≤ z.1 → y.2 ≤ z.2 → z ≠ y →
        scoreOf t α b c y < scoreOf t α b c z := fun y z h1 h2 h3 => by
      obtain ⟨l, x, a, e, hl, ha, he, e1, e2⟩ := exists_menu hA y z
      have h := (prob_lt_iff_score t α b c hl ha he).1 (H l x hl e he a ha
        (by rw [e1, e2]; exact h1) (by rw [e1, e2]; exact h2) (by rw [e1, e2]; exact h3))
      rwa [e1, e2] at h
    refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · have h := key (t, 0) (t, 1) le_rfl zero_le_one (by simp)
      rw [scoreOf_self, scoreOf_self] at h
      linarith
    · have h := key (Function.update t i (t i - 1), 0) (t, 0)
        (update_le_self_iff.2 (by linarith)) le_rfl
        (fun e => by
          have h := congrFun (congrArg Prod.fst e) i
          simp only [Function.update_self] at h
          linarith)
      rw [scoreOf_one, scoreOf_self] at h
      norm_num at h
      exact h
    · have h := key (t, 0) (Function.update t i (t i + 1), 0)
        (le_update_self_iff.2 (by linarith)) le_rfl
        (fun e => by simpa using congrFun (congrArg Prod.fst e) i)
      rw [scoreOf_one, scoreOf_self] at h
      norm_num at h
      exact h
  · rintro ⟨hα, hbc⟩ l x hl a ha e he h1 h2 h3
    refine (prob_lt_iff_score t α b c hl he ha).2
      (score_lt hα.le (fun i => (hbc i).1.le) (fun i => (hbc i).2.le) h1 h2 ?_)
    rcases h2.lt_or_eq with h4 | h4
    · exact Or.inl ⟨hα, h4⟩
    · obtain ⟨i, hi⟩ : ∃ i, (x e).1 i ≠ (x a).1 i := by
        by_contra hc
        exact h3 (Prod.ext (funext fun i => (by_contra fun hi => hc ⟨i, fun e' => hi e'.symm⟩))
          h4.symm)
      have h5 : (x e).1 i < (x a).1 i := (h1 i).lt_of_ne hi
      refine Or.inr ⟨i, ?_⟩
      rcases lt_or_ge ((x e).1 i) (t i) with h6 | h6
      · exact kink_lt_below (hbc i).1 (hbc i).2.le h5 h6
      · exact kink_lt_above (hbc i).2 h5 h6

/-- **‘Strictly more probable as soon as it is better in something that still counts’ holds exactly
if assistance and all shortfalls count, and no surplus counts against an action.** So the rule
without a reward for more than enough (`c = 0`) can have this property.

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`, `[DecidableEq I]`: `I` is finite; equality in `I` can be decided
* `hA`: there are two different actions
* `t`, `α`, `b`, `c`: the targets and the numbers, of any sign

The result is the equivalence. -/
theorem betterUpTo_iff : BetterUpTo t (severalRule t α b c : DataRule (ManyData I) A) ↔
    0 < α ∧ ∀ i, 0 < b i ∧ 0 ≤ c i := by
  constructor
  · intro H
    have key : ∀ y z : ManyData I, y.1 ≤ z.1 → y.2 ≤ z.2 →
        (y.2 < z.2 ∨ ∃ i, y.1 i < z.1 i ∧ y.1 i < t i) →
        scoreOf t α b c y < scoreOf t α b c z := fun y z h1 h2 h3 => by
      obtain ⟨l, x, a, e, hl, ha, he, e1, e2⟩ := exists_menu hA y z
      have h := (prob_lt_iff_score t α b c hl ha he).1 (H l x hl e he a ha
        (by rw [e1, e2]; exact h1) (by rw [e1, e2]; exact h2) (by rw [e1, e2]; exact h3))
      rwa [e1, e2] at h
    -- one level goes from `t i - k` to `t i + m`
    have lev : ∀ i, ∀ k m : ℝ, 0 < k → 0 ≤ m → 0 < c i * m + b i * k := fun i k m hk hm => by
      have h := key (Function.update t i (t i - k), 0) (Function.update t i (t i + m), 0)
        (update_le_update_iff.2 ⟨by linarith, fun _ _ => le_rfl⟩) le_rfl
        (Or.inr ⟨i, by simp only [Function.update_self]; constructor <;> linarith⟩)
      rw [scoreOf_one, scoreOf_one, show t i - k - t i = -k by ring,
        show t i - (t i - k) = k by ring, show t i + m - t i = m by ring,
        show t i - (t i + m) = -m by ring, max_eq_left (by linarith : -k ≤ 0), max_eq_right hk.le,
        max_eq_right hm, max_eq_left (by linarith : -m ≤ 0)] at h
      linarith
    refine ⟨?_, fun i => ?_⟩
    · have h := key (t, 0) (t, 1) le_rfl zero_le_one (Or.inl zero_lt_one)
      rw [scoreOf_self, scoreOf_self] at h
      linarith
    · have h1 : 0 < b i := by simpa using lev i 1 0 one_pos le_rfl
      refine ⟨h1, not_lt.1 fun h2 => ?_⟩
      have h3 := lev i (-c i / (2 * b i)) 1 (div_pos (by linarith) (by linarith)) zero_le_one
      have h4 : b i * (-c i / (2 * b i)) = -c i / 2 := by
        field_simp
      rw [h4] at h3
      linarith
  · rintro ⟨hα, hbc⟩ l x hl a ha e he h1 h2 h3
    refine (prob_lt_iff_score t α b c hl he ha).2
      (score_lt hα.le (fun i => (hbc i).1.le) (fun i => (hbc i).2) h1 h2 ?_)
    rcases h3 with h4 | ⟨i, h4, h5⟩
    · exact Or.inl ⟨hα, h4⟩
    · exact Or.inr ⟨i, kink_lt_below (hbc i).1 (hbc i).2 h4 h5⟩

omit [DecidableEq I] in
/-- **‘Strictly more probable if it is better in everything at once’ asks much less**: assistance
counts, or some limit counts on both sides of its target.

* `I`, `A`: the constraints and the actions (implicit)
* `[Fintype I]`: `I` is finite
* `hA`: there are two different actions
* `t`, `α`, `b`, `c`, `hα`, `hb`, `hc`: the targets and the numbers, not negative

The result is the equivalence. -/
theorem betterEverywhere_iff (hα : 0 ≤ α) (hb : ∀ i, 0 ≤ b i) (hc : ∀ i, 0 ≤ c i) :
    BetterEverywhere (severalRule t α b c : DataRule (ManyData I) A) ↔
      0 < α ∨ ∃ i, 0 < b i ∧ 0 < c i := by
  constructor
  · intro H
    by_contra hn
    have h0 : α = 0 := le_antisymm (not_lt.1 fun h => hn (Or.inl h)) hα
    have h1 : ∀ i, b i ≠ 0 → c i = 0 := fun i h => le_antisymm
      (not_lt.1 fun h' => hn (Or.inr ⟨i, (hb i).lt_of_ne' h, h'⟩)) (hc i)
    -- where the shortfall does not count both levels are below the target, elsewhere above it
    let s : I → ℝ := fun i => if b i = 0 then t i - 2 else t i + 1
    obtain ⟨l, x, a, e, hl, ha, he, e1, e2⟩ :=
      exists_menu hA ((s, 0) : ManyData I) (fun i => s i + 1, 1)
    have h := (prob_lt_iff_score t α b c hl ha he).1 (H l x hl e he a ha
      (fun i => by rw [e1, e2]; exact lt_add_one _) (by rw [e1, e2]; exact zero_lt_one))
    have hz : ∀ (d : ℝ), 0 ≤ d → d ≤ 1 → ∀ q, scoreOf t α b c (fun i => s i + d, q) = 0 := by
      intro d hd hd' q
      rw [scoreOf, h0, zero_mul, zero_add]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : b i = 0
      · have e3 : s i = t i - 2 := ite_eq_left hi
        rw [show (fun i => s i + d, q).1 i = s i + d from rfl, e3, hi,
          max_eq_left (by linarith : t i - 2 + d - t i ≤ 0)]
        ring
      · have e3 : s i = t i + 1 := ite_eq_right hi
        rw [show (fun i => s i + d, q).1 i = s i + d from rfl, e3, h1 i hi,
          max_eq_left (by linarith : t i - (t i + 1 + d) ≤ 0)]
        ring
    have h2 := hz 0 le_rfl zero_le_one 0
    simp only [add_zero] at h2
    rw [e1, e2, hz 1 zero_le_one le_rfl 1, show ((s, 0) : ManyData I) = (fun i => s i, 0) from rfl,
      h2] at h
    exact lt_irrefl _ h
  · intro h l x hl a ha e he h1 h2
    refine (prob_lt_iff_score t α b c hl he ha).2
      (score_lt hα hb hc (fun i => (h1 i).le) h2.le ?_)
    rcases h with h | ⟨i, h3, h4⟩
    · exact Or.inl ⟨h, h2⟩
    · refine Or.inr ⟨i, ?_⟩
      rcases lt_or_ge ((x e).1 i) (t i) with h6 | h6
      · exact kink_lt_below h3 h4.le (h1 i) h6
      · exact kink_lt_above h4 (h1 i) h6

omit [Fintype I]

/-- **‘Above its target a higher level changes nothing’ and ‘strictly more probable as soon as it is
better in something’ exclude each other**, for every rule.

* `I`, `A`: the constraints and the actions (implicit)
* `[DecidableEq I]`: equality in `I` can be decided
* `hA`: there are two different actions
* `t`, `i`: the targets, and a constraint
* `R`: any rule on the data (implicit)

The result is that the rule does not have both properties. -/
theorem enough_excl (i : I) {R : DataRule (ManyData I) A} :
    ¬ (EnoughAt t i R ∧ BetterSomewhere R) := by
  rintro ⟨h1, h2⟩
  obtain ⟨l, x, a, e, hl, ha, he, e1, e2⟩ :=
    exists_menu hA ((t, 0) : ManyData I) (Function.update t i (t i + 1), 0)
  refine (h2 l x hl e he a ha ?_ ?_ ?_).ne (h1 l x hl a ha e he ?_ ?_ ?_ ?_)
  · rw [e1, e2]
    exact le_update_self_iff.2 (by linarith)
  · rw [e1, e2]
  · rw [e1, e2]
    exact fun e' => by simpa using congrFun (congrArg Prod.fst e') i
  · intro j hj
    rw [e1, e2]
    exact (Function.update_of_ne hj _ _).symm
  · rw [e1, e2]
  · rw [e1]
  · rw [e2]
    simp

end

end SafeAgents.Constrained
