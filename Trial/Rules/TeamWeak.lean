import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Trial.Rules.TeamExcuse

/-!
# Several robots that choose at the same time: when exactly one behaviour fits

If several robots choose at the same time and each forecasts the others rightly, a behaviour that
follows their rules always exists (`Trial/Rules/TeamRule.lean`), but there can be several. Here is a
condition under which there is only one: the choice of one robot must change little of what another
one weighs.

* `apart`: how far two lists of chances are apart, the most by which the chance of an event differs.
  **A soft choice moves by at most a quarter of what the scores move against each other**
  (`soft_apart`).
* `Answers t σ K`: if the robots `j` change their choices by `d j`, the difference between two
  scores of robot `i` changes by at most `∑ j, K i j * d j`.
* **Weak interplay leaves one behaviour** (`once_unique`): it is enough that `∑ j, K i j < 4` for
  each robot `i`, or the same with weights for the robots (`Weak`). The number 4 cannot be replaced
  by a larger one (`four_is_sharp` in `Trial/Power/RampLimits.lean`).
* If the robots have an order such that the choice of each one bears only on the scores of later
  ones, the condition always holds, however strong the limits are (`weak_of_order`).
* `Interplay`, `Sway`: how to find the numbers `K i j` from a table with one number for each joint
  action. For a mean, such as the help, or for harm counted by the forecast, only the interplay
  counts: by how much robot `j` can change the *difference* that two actions of robot `i` make
  (`answers_mean`, `answers_given`; the condition for harm alone is `once_unique_given`). For a
  limit that charges a shortfall it is twice what robot `j` can change in the number itself
  (`Sways.short`, `Sways.over`). A charge that does not read what the others do at the moment adds
  nothing (`answers_fixed`).
* `TeamRule.exactly_one_of_weak`: the same for whole plays. The theorem for hierarchies of models is
  in `Trial/Rules/HierTeamWeak.lean`.
-/

namespace SafeAgents.Constrained

open Finset

variable {Rb A : Type}

/-! ### How far two lists of chances are apart -/

/-- **How far two lists of chances are apart**: half the sum of the differences. This is the most by
which the chance of an event differs.

* `A`: the actions (implicit)
* `u`: the menu
* `w`, `w'`: lists of numbers for the actions

The result is a number. -/
noncomputable def apart (u : Finset A) (w w' : A → ℝ) : ℝ := (∑ x ∈ u, |w x - w' x|) / 2

/-- This number is not negative.

* `A`, `u`, `w`, `w'`: as in `apart`

The result is the inequality. -/
theorem apart_nonneg (u : Finset A) (w w' : A → ℝ) : 0 ≤ apart u w w' :=
  div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) zero_le_two

/-- The order of the two lists does not matter.

* `A`, `u`, `w`, `w'`: as in `apart`

The result is the equation. -/
theorem apart_comm (u : Finset A) (w w' : A → ℝ) : apart u w w' = apart u w' w := by
  unfold apart
  exact congrArg (· / 2) (sum_congr rfl fun x _ => abs_sub_comm _ _)

/-- Chances add up to 1.

* `A`: the actions (implicit)
* `u`: the menu (implicit)
* `w`: lists of numbers for the actions (implicit)
* `hw`: they are lists of chances on the menu

The result is the equation. -/
theorem laws_sum {u : Finset A} {w : A → ℝ} (hw : w ∈ lawsOn u.toList) : ∑ x ∈ u, w x = 1 := by
  rw [← Finset.sum_map_toList]
  exact hw.2.2

/-- There are chances on a menu only if it is not empty.

* `A`, `u`, `w`, `hw`: as in `laws_sum`

The result is that the menu is not empty. -/
theorem laws_nonempty {u : Finset A} {w : A → ℝ} (hw : w ∈ lawsOn u.toList) : u.Nonempty := by
  by_contra h
  have h1 := laws_sum hw
  rw [Finset.not_nonempty_iff_eq_empty.1 h, sum_empty] at h1
  exact zero_ne_one h1

/-- Two lists of chances that are not apart are the same.

* `A`, `u`, `w`, `w'`: as in `apart`
* `hw`, `hw'`: they are lists of chances on the menu
* `h`: they are not apart

The result is that the two are equal. -/
theorem eq_of_apart {u : Finset A} {w w' : A → ℝ} (hw : w ∈ lawsOn u.toList)
    (hw' : w' ∈ lawsOn u.toList) (h : apart u w w' = 0) : w = w' := by
  have h1 : ∑ x ∈ u, |w x - w' x| = 0 := by
    unfold apart at h
    linarith
  have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => abs_nonneg _).1 h1
  funext x
  by_cases hx : x ∈ u
  · exact sub_eq_zero.1 (abs_eq_zero.1 (h2 x hx))
  · rw [hw.2.1 x (by simpa using hx), hw'.2.1 x (by simpa using hx)]

/-- **A mean moves by at most this number times the range of what is averaged.**

* `A`: the actions (implicit)
* `u`: the menu (implicit)
* `w`, `w'`: lists of numbers for the actions (implicit)
* `hw`, `hw'`: they are lists of chances on the menu
* `g`: what is averaged (implicit)
* `k`, `hg`: a bound on the difference of any two of its values

The result is the inequality. -/
theorem mean_apart {u : Finset A} {w w' : A → ℝ} (hw : w ∈ lawsOn u.toList)
    (hw' : w' ∈ lawsOn u.toList) {g : A → ℝ} {k : ℝ} (hg : ∀ x ∈ u, ∀ y ∈ u, g x - g y ≤ k) :
    ∑ x ∈ u, w x * g x - ∑ x ∈ u, w' x * g x ≤ k * apart u w w' := by
  obtain ⟨x₀, hx₀, h0⟩ := u.exists_min_image g (laws_nonempty hw)
  obtain ⟨x₁, hx₁, h1⟩ := u.exists_max_image g (laws_nonempty hw)
  obtain ⟨c, hc⟩ : ∃ c, c = (g x₀ + g x₁) / 2 := ⟨_, rfl⟩
  have h2 : ∑ x ∈ u, (w x - w' x) * (g x - c) = ∑ x ∈ u, w x * g x - ∑ x ∈ u, w' x * g x -
      c * (∑ x ∈ u, w x - ∑ x ∈ u, w' x) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, Finset.mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [laws_sum hw, laws_sum hw', sub_self, mul_zero, sub_zero] at h2
  rw [← h2]
  have h3 : ∑ x ∈ u, (w x - w' x) * (g x - c) ≤ ∑ x ∈ u, |w x - w' x| * (k / 2) :=
    sum_le_sum fun x hx => by
      have h4 := hg x₁ hx₁ x₀ hx₀
      have h5 : |g x - c| ≤ k / 2 :=
        abs_le.2 ⟨by linarith [h0 x hx], by linarith [h1 x hx]⟩
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)
  rw [← Finset.sum_mul] at h3
  unfold apart
  linarith

/-! ### A soft choice moves by at most a quarter of what the scores move -/

/-- The logistic function changes by at most a quarter of the change of its argument.

* `x`, `y`: two arguments

The result is the inequality. -/
theorem sigmoid_near (x y : ℝ) : |Real.sigmoid x - Real.sigmoid y| ≤ |x - y| / 4 := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.sigmoid)
    (f' := fun x => Real.sigmoid x * (1 - Real.sigmoid x)) (s := Set.univ) (C := 1 / 4) (x := y)
    (y := x) (fun z _ => (Real.hasDerivAt_sigmoid z).hasDerivWithinAt) (fun z _ => by
      have h1 := Real.sigmoid_nonneg z
      have h2 := Real.sigmoid_le_one z
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1 (sub_nonneg.2 h2))]
      nlinarith [sq_nonneg (Real.sigmoid z - 1 / 2)]) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  linarith

/-- If the odds of an event rise by at most the factor `e^D`, its chance rises by at most `D/4`.

* `a`, `b`, `a'`, `b'`, `ha`, `hb`, `ha'`, `hb'`: positive numbers: an event has the chance
  `a/(a + b)` before and `a'/(a' + b')` after a change
* `D`, `hD`, `h`: the odds change by at most the factor `e^D`, with `D ≥ 0`

The result is the inequality. -/
theorem odds_near {a b a' b' D : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a') (hb' : 0 < b')
    (hD : 0 ≤ D) (h : a * b' ≤ Real.exp D * (a' * b)) :
    a / (a + b) - a' / (a' + b') ≤ D / 4 := by
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → x / (x + y) = Real.sigmoid (Real.log (x / y)) :=
    fun hx hy => by
      rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos hx hy)]
      field_simp
  have h1 : Real.log (a / b) ≤ D + Real.log (a' / b') := by
    have h2 : a / b ≤ Real.exp D * (a' / b') := by
      rw [div_le_iff₀ hb, mul_assoc, div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ hb']
      exact h
    have h3 := Real.log_le_log (div_pos ha hb) h2
    rwa [Real.log_mul (Real.exp_pos D).ne' (div_pos ha' hb').ne', Real.log_exp] at h3
  have h2 := Real.sigmoid_le h1
  have h3 := (abs_le.1 (sigmoid_near (D + Real.log (a' / b')) (Real.log (a' / b')))).2
  rw [add_sub_cancel_right, abs_of_nonneg hD] at h3
  rw [key ha hb, key ha' hb']
  linarith

/-- **A soft choice moves by at most a quarter of what the scores move against each other.**

* `A`: the actions (implicit)
* `u`: the menu (implicit)
* `σ`, `σ'`: two lists of scores (implicit)
* `p`, `p'`, `hp`, `hp'`, `h`, `h'`: the soft choices for them
* `D`, `hD`: a bound on how much the scores of two actions move against each other

The result is the inequality. -/
theorem soft_apart {u : Finset A} {σ σ' p p' : A → ℝ} (hp : p ∈ lawsOn u.toList)
    (hp' : p' ∈ lawsOn u.toList)
    (h : ∀ x ∈ u, p x = Real.exp (σ x) / ∑ c ∈ u, Real.exp (σ c))
    (h' : ∀ x ∈ u, p' x = Real.exp (σ' x) / ∑ c ∈ u, Real.exp (σ' c)) {D : ℝ}
    (hD : ∀ x ∈ u, ∀ y ∈ u, σ x - σ' x - (σ y - σ' y) ≤ D) : apart u p p' ≤ D / 4 := by
  classical
  have s1 := laws_sum hp
  have s2 := laws_sum hp'
  have hD0 : 0 ≤ D := by
    obtain ⟨x, hx⟩ := laws_nonempty hp
    linarith [hD x hx x hx]
  have hsum : ∑ x ∈ u with p' x < p x, (p x - p' x) +
      ∑ x ∈ u with ¬p' x < p x, (p x - p' x) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_sub_distrib, s1, s2, sub_self]
  have h1 : apart u p p' = ∑ x ∈ u with p' x < p x, (p x - p' x) := by
    have h2 : ∑ x ∈ u, |p x - p' x| = ∑ x ∈ u with p' x < p x, (p x - p' x) -
        ∑ x ∈ u with ¬p' x < p x, (p x - p' x) := by
      rw [← Finset.sum_filter_add_sum_filter_not u (fun x => p' x < p x), sub_eq_add_neg,
        ← sum_neg_distrib]
      refine congrArg₂ _ (sum_congr rfl fun x hx => ?_) (sum_congr rfl fun x hx => ?_)
      · exact abs_of_pos (sub_pos.2 (mem_filter.1 hx).2)
      · exact abs_of_nonpos (sub_nonpos.2 (not_lt.1 (mem_filter.1 hx).2))
    unfold apart
    linarith
  rw [h1]
  obtain hS | hS := (u.filter fun x => p' x < p x).eq_empty_or_nonempty
  · rw [hS, sum_empty]
    linarith
  obtain hR | hR := (u.filter fun x => ¬p' x < p x).eq_empty_or_nonempty
  · rw [hR, sum_empty, add_zero] at hsum
    rw [hsum]
    linarith
  have hpos : ∀ (τ : A → ℝ) {V : Finset A}, V.Nonempty → 0 < ∑ x ∈ V, Real.exp (τ x) :=
    fun τ V hV => sum_pos (fun x _ => Real.exp_pos _) hV
  have h6 : ∀ {τ w : A → ℝ}, (∀ x ∈ u, w x = Real.exp (τ x) / ∑ c ∈ u, Real.exp (τ c)) →
      ∑ x ∈ u with p' x < p x, w x = (∑ x ∈ u with p' x < p x, Real.exp (τ x)) /
        (∑ x ∈ u with p' x < p x, Real.exp (τ x) + ∑ x ∈ u with ¬p' x < p x, Real.exp (τ x)) := by
    intro τ w hw
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_div]
    exact sum_congr rfl fun x hx => hw x (mem_filter.1 hx).1
  rw [sum_sub_distrib, h6 h, h6 h']
  refine odds_near (hpos σ hS) (hpos σ hR) (hpos σ' hS) (hpos σ' hR) hD0 ?_
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine sum_le_sum fun x hx => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun y hy => ?_
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith [hD x (mem_filter.1 hx).1 y (mem_filter.1 hy).1])

/-! ### Weak interplay leaves one behaviour -/

variable [Fintype Rb] {t : Rb → Finset A} {σ σ' : (Rb → A → ℝ) → Rb → A → ℝ}
  {K K' : Rb → Rb → ℝ} {q q' : Rb → A → ℝ}

/-- **How much each robot answers to the others.** If the choices of the robots change from `q'` to
`q`, the difference between two scores of robot `i` changes by at most `K i j` times what the choice
of robot `j` changes, summed over `j`.

* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `[Fintype Rb]`: finitely many robots
* `t`: the menu of each robot
* `σ`: the score of each robot, given what all robots do
* `K`: how much each robot answers to each other one

The result is the statement that the numbers hold. -/
def Answers (t : Rb → Finset A) (σ : (Rb → A → ℝ) → Rb → A → ℝ) (K : Rb → Rb → ℝ) : Prop :=
  ∀ q ∈ lawsOf t, ∀ q' ∈ lawsOf t, ∀ i, ∀ x ∈ t i, ∀ y ∈ t i,
    σ q i x - σ q' i x - (σ q i y - σ q' i y) ≤ ∑ j, K i j * apart (t j) (q j) (q' j)

/-- **The interplay is weak**: with some positive weights `w` for the robots, what robot `i` answers
to all robots together is less than `4 w i`. With equal weights this says that the numbers `K i j`
of each robot `i` add up to less than 4.

* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `[Fintype Rb]`: finitely many robots
* `t`: the menu of each robot
* `σ`: the score of each robot, given what all robots do

The result is the statement that the numbers hold. -/
def Weak (t : Rb → Finset A) (σ : (Rb → A → ℝ) → Rb → A → ℝ) : Prop :=
  ∃ (K : Rb → Rb → ℝ) (w : Rb → ℝ), Answers t σ K ∧ (∀ i j, 0 ≤ K i j) ∧ (∀ i, 0 < w i) ∧
    ∀ i, ∑ j, K i j * w j < 4 * w i

/-- **Weak interplay leaves one behaviour**: if the interplay is weak, at most one list of choices
follows the rules of all robots.

* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `[Fintype Rb]`: finitely many robots
* `t`: the menu of each robot (implicit)
* `σ`: the score of each robot, given what all robots do (implicit)
* `q`, `q'`, `hq`, `hq'`: two solutions
* `h`: the interplay is weak

The result is that the two are equal. -/
theorem once_unique (h : Weak t σ) (hq : SolvesOnce t σ q) (hq' : SolvesOnce t σ q') : q = q' := by
  obtain ⟨K, w, hA, hK, hw, h4⟩ := h
  obtain _ | _ := isEmpty_or_nonempty Rb
  · exact funext fun i => (IsEmpty.false i).elim
  obtain ⟨i, -, hi⟩ := univ.exists_max_image (fun i => apart (t i) (q i) (q' i) / w i)
    univ_nonempty
  obtain ⟨M, hM⟩ : ∃ M, M = apart (t i) (q i) (q' i) / w i := ⟨_, rfl⟩
  have h1 : ∀ j, apart (t j) (q j) (q' j) ≤ M * w j := fun j => by
    rw [← div_le_iff₀ (hw j), hM]
    exact hi j (mem_univ j)
  have hM0 : 0 ≤ M := hM ▸ div_nonneg (apart_nonneg _ _ _) (hw i).le
  have h2 := soft_apart (hq.1 i) (hq'.1 i) (hq.2 i) (hq'.2 i) (hA q hq.1 q' hq'.1 i)
  have h3 : ∑ j, K i j * apart (t j) (q j) (q' j) ≤ M * ∑ j, K i j * w j := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (h1 j) (hK i j)).trans_eq (by ring)
  have h5 : apart (t i) (q i) (q' i) = M * w i := by rw [hM, div_mul_cancel₀ _ (hw i).ne']
  have h6 : M = 0 := by
    by_contra h7
    have h9 := mul_lt_mul_of_pos_left (h4 i) (lt_of_le_of_ne hM0 (Ne.symm h7))
    rw [h5] at h2
    linarith
  refine funext fun j => eq_of_apart (hq.1 j) (hq'.1 j) (le_antisymm ?_ (apart_nonneg _ _ _))
  have h7 := h1 j
  rwa [h6, zero_mul] at h7

/-- **Without a circle the interplay is always weak**: if the robots have an order such that each
one answers only to earlier ones, however strongly.

* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `[Fintype Rb]`: finitely many robots
* `t`: the menu of each robot (implicit)
* `σ`: the score of each robot, given what all robots do (implicit)
* `K`, `hA`, `hK`: how much each robot answers to each other one, which is not negative
* `r`, `h`: an order of the robots such that each one answers to earlier ones only

The result is that the interplay is weak. -/
theorem weak_of_order (hA : Answers t σ K) (hK : ∀ i j, 0 ≤ K i j) (r : Rb → ℕ)
    (h : ∀ i j, K i j ≠ 0 → r j < r i) : Weak t σ := by
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + ∑ i, ∑ j, K i j := ⟨_, rfl⟩
  have hs : ∀ i, 0 ≤ ∑ j, K i j := fun i => sum_nonneg fun j _ => hK i j
  have h1 : 1 ≤ M := by linarith [sum_nonneg fun i (_ : i ∈ univ) => hs i]
  have h2 : ∀ i, ∑ j, K i j < M := fun i => by
    linarith [single_le_sum (fun i _ => hs i) (mem_univ i)]
  have h0 : 0 < M := by linarith
  refine ⟨K, fun i => M ^ r i, hA, hK, fun i => pow_pos h0 _, fun i => ?_⟩
  have h3 : ∀ j, K i j * M ^ r j * M ≤ K i j * M ^ r i := fun j => by
    by_cases h5 : K i j = 0
    · rw [h5, zero_mul, zero_mul, zero_mul]
    · rw [mul_assoc, ← pow_succ]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (h i j h5)) (hK i j)
  have h4 : (∑ j, K i j * M ^ r j) * M < M ^ r i * M := by
    rw [Finset.sum_mul]
    calc ∑ j, K i j * M ^ r j * M ≤ ∑ j, K i j * M ^ r i := sum_le_sum fun j _ => h3 j
      _ = (∑ j, K i j) * M ^ r i := (Finset.sum_mul ..).symm
      _ < M * M ^ r i := mul_lt_mul_of_pos_right (h2 i) (pow_pos h0 _)
      _ = _ := mul_comm _ _
  have h5 := lt_of_mul_lt_mul_right h4 h0.le
  linarith [pow_pos h0 (r i)]

/-! ### How to find the numbers -/

/-- What two parts of a score answer adds up.

* `Rb`, `A`, `[Fintype Rb]`, `t`, `σ`, `K`: as in `Answers`
* `σ'`, `K'`, `h'`: the other part of the score, and what it answers
* `h`: what the part answers

The result says what the sum answers. -/
theorem Answers.add (h : Answers t σ K) (h' : Answers t σ' K') :
    Answers t (fun q i x => σ q i x + σ' q i x) fun i j => K i j + K' i j :=
  fun q hq q' hq' i x hx y hy => by
    have h1 := h q hq q' hq' i x hx y hy
    have h2 := h' q hq q' hq' i x hx y hy
    simp only [add_mul, sum_add_distrib]
    linarith

/-- A number that is subtracted answers as much as one that is added.

* `Rb`, `A`, `[Fintype Rb]`, `t`, `σ`, `K`: as in `Answers`
* `h`: what the part answers

The result says what the part answers. -/
theorem Answers.neg (h : Answers t σ K) : Answers t (fun q i x => -σ q i x) K :=
  fun q hq q' hq' i x hx y hy => by
    have h1 := h q hq q' hq' i y hy x hx
    linarith

/-- A part of the score that is weighed answers in proportion to its weight.

* `Rb`, `A`, `[Fintype Rb]`, `t`, `σ`, `K`: as in `Answers`
* `h`: what the part answers
* `c`, `hc`: the weight for each robot, which is not negative

The result says what the part answers. -/
theorem Answers.smul (h : Answers t σ K) {c : Rb → ℝ} (hc : ∀ i, 0 ≤ c i) :
    Answers t (fun q i x => c i * σ q i x) fun i j => c i * K i j :=
  fun q hq q' hq' i x hx y hy => by
    have h1 := mul_le_mul_of_nonneg_left (h q hq q' hq' i x hx y hy) (hc i)
    rw [Finset.mul_sum] at h1
    simp only [mul_assoc]
    linarith

/-- What does not read the present choices answers nothing.

* `t`, `w`: for each part the possible errors and their chances
* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `[Fintype Rb]`: finitely many robots

The result says what the part answers. -/
theorem answers_fixed (t : Rb → Finset A) (w : Rb → A → ℝ) :
    Answers t (fun _ i x => w i x) fun _ _ => 0 :=
  fun q _ q' _ i x _ y _ => by
    simp only [zero_mul, sum_const_zero, sub_self, le_refl]

/-- **How much what a robot reads can move**: if the choices of the robots change from `q'` to `q`,
the number `σ q i x` changes by at most `K i j` times what the choice of robot `j` changes, summed
over `j`.

* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `[Fintype Rb]`: finitely many robots
* `t`: the menu of each robot
* `σ`: the number that each robot reads, given what all robots do
* `K`: how much each robot can move what each other one reads

The result is the statement that the numbers hold. -/
def Sways (t : Rb → Finset A) (σ : (Rb → A → ℝ) → Rb → A → ℝ) (K : Rb → Rb → ℝ) : Prop :=
  ∀ q ∈ lawsOf t, ∀ q' ∈ lawsOf t, ∀ i, ∀ x ∈ t i,
    |σ q i x - σ q' i x| ≤ ∑ j, K i j * apart (t j) (q j) (q' j)

/-- What exceeds 0 moves by at most as much as the number itself.

* `a`, `b`: two numbers

The result is the inequality. -/
theorem pos_part_near (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]
  exact abs_max_sub_max_le_abs a b 0

/-- **A charge for a shortfall answers twice what the number itself moves.**

* `Rb`, `A`, `[Fintype Rb]`, `t`, `σ`, `K`: as in `Answers`
* `h`: what the number read by each robot moves
* `r`: the number from which each robot counts

The result says what the part answers. -/
theorem Sways.short (h : Sways t σ K) (r : Rb → ℝ) :
    Answers t (fun q i x => max 0 (r i - σ q i x)) fun i j => 2 * K i j :=
  fun q hq q' hq' i x hx y hy => by
    have h1 := (pos_part_near (r i - σ q i x) (r i - σ q' i x)).trans_eq
      (by rw [sub_sub_sub_cancel_left, abs_sub_comm])
    have h2 := (pos_part_near (r i - σ q i y) (r i - σ q' i y)).trans_eq
      (by rw [sub_sub_sub_cancel_left, abs_sub_comm])
    have h3 := (abs_le.1 (h1.trans (h q hq q' hq' i x hx))).2
    have h4 := (abs_le.1 (h2.trans (h q hq q' hq' i y hy))).1
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    linarith

/-- **A charge for what is above a number answers twice what the number itself moves.**

* `Rb`, `A`, `[Fintype Rb]`, `t`, `σ`, `K`: as in `Answers`
* `h`: what the number read by each robot moves
* `r`: the number from which each robot counts

The result says what the part answers. -/
theorem Sways.over (h : Sways t σ K) (r : Rb → ℝ) :
    Answers t (fun q i x => max 0 (σ q i x - r i)) fun i j => 2 * K i j :=
  fun q hq q' hq' i x hx y hy => by
    have h1 := (pos_part_near (σ q i x - r i) (σ q' i x - r i)).trans_eq
      (by rw [sub_sub_sub_cancel_right])
    have h2 := (pos_part_near (σ q i y - r i) (σ q' i y - r i)).trans_eq
      (by rw [sub_sub_sub_cancel_right])
    have h3 := (abs_le.1 (h1.trans (h q hq q' hq' i x hx))).2
    have h4 := (abs_le.1 (h2.trans (h q hq q' hq' i y hy))).1
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    linarith

variable [DecidableEq Rb]

/-- **How much robot `j` can move a difference**: by its own action it changes the difference that
two actions of robot `i` make to the number `f` by at most `k`.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `t`: the menu of each robot
* `f`: the number for each joint action
* `i`: the robot that reads the number
* `j`: the robot that moves it
* `k`: the bound

The result is the statement that the numbers hold. -/
def Interplay (t : Rb → Finset A) (f : (Rb → A) → ℝ) (i j : Rb) (k : ℝ) : Prop :=
  ∀ a ∈ Fintype.piFinset t, ∀ x ∈ t i, ∀ y ∈ t i, ∀ c ∈ t j, ∀ d ∈ t j,
    f (Function.update (Function.update a j c) i x) -
        f (Function.update (Function.update a j c) i y) -
      (f (Function.update (Function.update a j d) i x) -
        f (Function.update (Function.update a j d) i y)) ≤ k

/-- **How much robot `j` can move a number**: by its own action it changes the number `f` after an
action of robot `i` by at most `k`.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `t`: the menu of each robot
* `f`: the number for each joint action
* `i`: the robot that reads the number
* `j`: the robot that moves it
* `k`: the bound

The result is the statement that the numbers hold. -/
def Sway (t : Rb → Finset A) (f : (Rb → A) → ℝ) (i j : Rb) (k : ℝ) : Prop :=
  ∀ a ∈ Fintype.piFinset t, ∀ x ∈ t i, ∀ c ∈ t j, ∀ d ∈ t j,
    f (Function.update (Function.update a j c) i x) -
      f (Function.update (Function.update a j d) i x) ≤ k

variable [DecidableEq A]

/-- The mean if one robot takes a given action is the mean over what all robots do of the number
after this robot's action is put in the place of its own choice.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `Rb`, `A`, `t`, `i`, `f`: as in `Interplay`
* `q`, `hq`: what the robots do
* `[DecidableEq A]`: equality of actions is decided
* `x`, `hx`: its action, from its menu

The result is the equation. -/
theorem meanIf_eq_mean (hq : q ∈ lawsOf t) {i : Rb} {x : A} (hx : x ∈ t i) (f : (Rb → A) → ℝ) :
    meanIf t q i x f = ∑ a ∈ Fintype.piFinset t, joint q a * f (Function.update a i x) := by
  rw [← sum_meanIf t q i, sum_congr rfl fun y hy => by rw [meanIf_update q hy hx f],
    ← Finset.sum_mul, lawsOf_sum hq, one_mul]

/-- **The mean over what all robots do moves by at most the sum of what each of them can move.**

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `t`: the menu of each robot (implicit)
* `q`, `q'`, `hq`, `hq'`: what the robots do, before and after a change
* `[DecidableEq A]`: equality of actions is decided
* `g`: what is averaged (implicit)
* `k`, `hk`: how much each robot can move it by its own action

The result is the inequality. -/
theorem joint_apart (hq : q ∈ lawsOf t) (hq' : q' ∈ lawsOf t) {g : (Rb → A) → ℝ} {k : Rb → ℝ}
    (hk : ∀ j, ∀ a ∈ Fintype.piFinset t, ∀ c ∈ t j, ∀ d ∈ t j,
      g (Function.update a j c) - g (Function.update a j d) ≤ k j) :
    ∑ a ∈ Fintype.piFinset t, joint q a * g a - ∑ a ∈ Fintype.piFinset t, joint q' a * g a ≤
      ∑ j, k j * apart (t j) (q j) (q' j) := by
  have key : ∀ S : Finset Rb, ∑ a ∈ Fintype.piFinset t, joint (S.piecewise q q') a * g a -
      ∑ a ∈ Fintype.piFinset t, joint q' a * g a ≤ ∑ j ∈ S, k j * apart (t j) (q j) (q' j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty, sub_self, sum_empty]
    | insert j S hj ih =>
      have hr : S.piecewise q q' ∈ lawsOf t := fun i => by
        by_cases h : i ∈ S
        · rw [Finset.piecewise_eq_of_mem _ _ _ h]
          exact hq i
        · rw [Finset.piecewise_eq_of_notMem _ _ _ h]
          exact hq' i
      have h1 := sum_meanIf t (Function.update (S.piecewise q q') j (q j)) j g
      have h2 := sum_meanIf t (S.piecewise q q') j g
      have h3 : ∀ c, meanIf t (Function.update (S.piecewise q q') j (q j)) j c g =
          meanIf t (S.piecewise q q') j c g := fun c => by
        unfold meanIf withAct
        rw [Function.update_idem]
      rw [Function.update_self] at h1
      rw [Finset.piecewise_eq_of_notMem _ _ _ hj] at h2
      simp only [h3] at h1
      have h4 := mean_apart (hq j) (hq' j) (g := fun c => meanIf t (S.piecewise q q') j c g)
        (k := k j) fun c hc d hd => by
          show meanIf t _ j c g - meanIf t _ j d g ≤ _
          rw [meanIf_eq_mean hr hc, meanIf_eq_mean hr hd, ← sum_sub_distrib]
          calc _ ≤ ∑ a ∈ Fintype.piFinset t, joint (S.piecewise q q') a * k j :=
                sum_le_sum fun a ha => by
                  rw [← mul_sub]
                  exact mul_le_mul_of_nonneg_left (hk j a ha c hc d hd) ((joint_mem hr).1 a)
            _ = k j := by rw [← Finset.sum_mul, laws_sum (joint_mem hr), one_mul]
      rw [h1, h2] at h4
      rw [Finset.piecewise_insert, sum_insert hj]
      linarith
  have h := key univ
  rwa [Finset.piecewise_univ] at h

/-- **For a mean only the interplay counts.**

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `t`: the menu of each robot (implicit)
* `K`, `h`, `h0`: by its own action robot `j` changes the difference between two actions of robot
  `i` by at most `K i j`; `K i i` is not negative
* `[DecidableEq A]`: equality of actions is decided
* `f`: for each robot the number for each joint action (implicit)

The result says what the part answers. -/
theorem answers_mean {f : Rb → (Rb → A) → ℝ} (h : ∀ i j, j ≠ i → Interplay t (f i) i j (K i j))
    (h0 : ∀ i, 0 ≤ K i i) : Answers t (fun q i x => meanIf t q i x (f i)) K :=
  fun q hq q' hq' i x hx y hy => by
    show meanIf t q i x (f i) - meanIf t q' i x (f i) -
      (meanIf t q i y (f i) - meanIf t q' i y (f i)) ≤ _
    have h1 := joint_apart hq hq' (g := fun a => f i (Function.update a i x) -
      f i (Function.update a i y)) (k := K i) fun j a ha c hc d hd => by
        obtain rfl | hj := eq_or_ne j i
        · simp only [Function.update_idem, sub_self]
          exact h0 j
        · exact h i j hj a ha x hx y hy c hc d hd
    simp only [mul_sub, sum_sub_distrib] at h1
    rw [meanIf_eq_mean hq hx, meanIf_eq_mean hq' hx, meanIf_eq_mean hq hy, meanIf_eq_mean hq' hy]
    linarith

/-- **Harm counted by the forecast answers as the chance of harm does.**

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `t`: the menu of each robot (implicit)
* `K`, `h`, `h0`: by its own action robot `j` changes the difference between two actions of robot
  `i` by at most `K i j`; `K i i` is not negative
* `[DecidableEq A]`: equality of actions is decided
* `V`: for each robot the chance of harm after each joint action (implicit)

The result says what the charge for harm answers. -/
theorem answers_given {V : Rb → (Rb → A) → ℝ} (h : ∀ i j, j ≠ i → Interplay t (V i) i j (K i j))
    (h0 : ∀ i, 0 ≤ K i i) : Answers t (fun q i x => chargeGiven t (V i) q i x) K :=
  fun q hq q' hq' i x hx y hy => by
    have h1 := answers_mean h h0 q hq q' hq' i x hx y hy
    unfold chargeGiven
    linarith

/-- **Harm counted by the forecast, with a weak interplay**: let robot `i` weigh its contribution to
harm with the strength `b i`, and let nobody else change the difference that two of its actions make
to the chance of harm by more than `d`. If `b i * d` times the number of the other robots is less
than 4 for each robot, at most one list of choices follows the rules.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `t`, `w`: for each part the possible errors and their chances (implicit)
* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `q`, `q'`, `hq`, `hq'`: two solutions
* `[DecidableEq A]`: equality of actions is decided
* `V`: for each robot the chance of harm after each joint action (implicit)
* `b`, `hb`: how much each robot weighs its contribution to harm, not negative
* `d`, `hd`, `h`: by its own action no robot changes the difference between two actions of another
  one by more than `d ≥ 0`
* `h4`: the interplay is weak

The result is that the two are equal. -/
theorem once_unique_given {V : Rb → (Rb → A) → ℝ} {w : Rb → A → ℝ} {b : Rb → ℝ}
    (hb : ∀ i, 0 ≤ b i) {d : ℝ} (hd : 0 ≤ d) (h : ∀ i j, j ≠ i → Interplay t (V i) i j d)
    (h4 : ∀ i, b i * d * (Fintype.card Rb - 1) < 4)
    (hq : SolvesOnce t (fun q i x => w i x - b i * chargeGiven t (V i) q i x) q)
    (hq' : SolvesOnce t (fun q i x => w i x - b i * chargeGiven t (V i) q i x) q') : q = q' := by
  have h1 : Answers t (fun q i x => chargeGiven t (V i) q i x) fun i j => if j = i then 0 else d :=
    answers_given (fun i j hj => by
      rw [ite_eq_right hj]
      exact h i j hj) fun i => by rw [ite_eq_left rfl]
  refine once_unique ⟨fun i j => b i * if j = i then 0 else d, fun _ => 1, ?_, fun i j => ?_,
    fun _ => one_pos, fun i => ?_⟩ hq hq'
  · have h2 := (answers_fixed t w).add (h1.smul hb).neg
    intro q hq q' hq' i x hx y hy
    have h3 := h2 q hq q' hq' i x hx y hy
    simp only [zero_add] at h3
    linarith
  · refine mul_nonneg (hb i) ?_
    split_ifs
    · exact le_refl 0
    · exact hd
  · have h2 : ∑ j, (if j = i then 0 else d) = d * (Fintype.card Rb - 1) := by
      have h3 : ∀ j, (if j = i then 0 else d) = d - if j = i then d else 0 := fun j => by
        split_ifs
        · rw [sub_self]
        · rw [sub_zero]
      rw [sum_congr rfl fun j _ => h3 j, sum_sub_distrib, Finset.sum_ite_eq' univ i,
        ite_eq_left (mem_univ i), sum_const, card_univ, nsmul_eq_mul]
      ring
    simp only [mul_one]
    rw [← Finset.mul_sum, h2, ← mul_assoc]
    exact h4 i

/-- What a robot expects after its action moves by at most what the others can move.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `t`: the menu of each robot (implicit)
* `K`, `h`, `h0`: by its own action robot `j` changes the number of robot `i` by at most `K i j`;
  `K i i` is not negative
* `[DecidableEq A]`: equality of actions is decided
* `f`: for each robot the number for each joint action (implicit)

The result says how far the numbers can move. -/
theorem sways_mean {f : Rb → (Rb → A) → ℝ} (h : ∀ i j, j ≠ i → Sway t (f i) i j (K i j))
    (h0 : ∀ i, 0 ≤ K i i) : Sways t (fun q i x => meanIf t q i x (f i)) K := by
  have key : ∀ q ∈ lawsOf t, ∀ q' ∈ lawsOf t, ∀ i, ∀ x ∈ t i,
      meanIf t q i x (f i) - meanIf t q' i x (f i) ≤ ∑ j, K i j * apart (t j) (q j) (q' j) :=
    fun q hq q' hq' i x hx => by
      have h1 := joint_apart hq hq' (g := fun a => f i (Function.update a i x)) (k := K i)
        fun j a ha c hc d hd => by
          obtain rfl | hj := eq_or_ne j i
          · simp only [Function.update_idem, sub_self]
            exact h0 j
          · exact h i j hj a ha x hx c hc d hd
      rw [meanIf_eq_mean hq hx, meanIf_eq_mean hq' hx]
      exact h1
  intro q hq q' hq' i x hx
  have h1 := key q' hq' q hq i x hx
  simp only [apart_comm (t _) (q' _)] at h1
  exact abs_le.2 ⟨by linarith, key q hq q' hq' i x hx⟩

/-- **A level of a mean**: if the numbers averaged are at least `lo i > 0` and robot `j` can move
them by at most `K i j`, the level `−(1/η) log₂` of the mean moves by at most
`K i j / (η ln 2 · lo i)`.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `t`: the menu of each robot (implicit)
* `K`, `h`, `h0`: by its own action robot `j` changes the number of robot `i` by at most `K i j`;
  `K i i` is not negative
* `[DecidableEq A]`: equality of actions is decided
* `f`: for each robot the number for each joint action (implicit)
* `η`, `hη`: the exponent of the level, which is positive
* `lo`, `hlo`, `hf`: a positive bound below the numbers of each robot

The result is the statement on the levels of all robots. -/
theorem sways_level {f : Rb → (Rb → A) → ℝ} {η : ℝ} (hη : 0 < η) {lo : Rb → ℝ}
    (hlo : ∀ i, 0 < lo i) (hf : ∀ i, ∀ a ∈ Fintype.piFinset t, lo i ≤ f i a)
    (h : ∀ i j, j ≠ i → Sway t (f i) i j (K i j)) (h0 : ∀ i, 0 ≤ K i i) :
    Sways t (fun q i x => levelL η (meanIf t q i x (f i)))
      fun i j => K i j / (η * Real.log 2 * lo i) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have low : ∀ q ∈ lawsOf t, ∀ i, ∀ x ∈ t i, lo i ≤ meanIf t q i x (f i) := fun q hq i x hx => by
    have h1 := joint_mem (withAct_mem hq hx)
    calc lo i = ∑ a ∈ Fintype.piFinset t, joint (withAct q i x) a * lo i := by
          rw [← Finset.sum_mul, laws_sum h1, one_mul]
      _ ≤ _ := sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hf i a ha) (h1.1 a)
  have key : ∀ {m m' l s : ℝ}, 0 < l → l ≤ m → l ≤ m' → |m - m'| ≤ s →
      levelL η m - levelL η m' ≤ s / (η * Real.log 2 * l) := by
    intro m m' l s hl' h1 h2 h3
    have hm : 0 < m := hl'.trans_le h1
    have hm' : 0 < m' := hl'.trans_le h2
    have h4 : Real.log m' - Real.log m ≤ s / l := by
      rw [← Real.log_div hm'.ne' hm.ne']
      have h5 := Real.log_le_sub_one_of_pos (div_pos hm' hm)
      have h6 : m' / m - 1 = (m' - m) / m := by
        rw [sub_div, div_self hm.ne']
      have h7 : (m' - m) / m ≤ s / l := by
        have hs : 0 ≤ s := (abs_nonneg _).trans h3
        rw [div_le_div_iff₀ hm hl']
        have h8 : m' - m ≤ s := by linarith [(abs_le.1 h3).1]
        nlinarith
      linarith
    have h5 : levelL η m - levelL η m' = (Real.log m' - Real.log m) / (η * Real.log 2) := by
      unfold levelL Real.logb
      field_simp
      ring
    rw [h5, div_le_iff₀ (mul_pos hη hl)]
    refine h4.trans_eq ?_
    field_simp
  intro q hq q' hq' i x hx
  have h1 := sways_mean h h0 q hq q' hq' i x hx
  have h2 := key (hlo i) (low q hq i x hx) (low q' hq' i x hx) h1
  have h3 := key (hlo i) (low q' hq' i x hx) (low q hq i x hx) ((abs_sub_comm _ _).trans_le h1)
  have h4 : ∑ j, K i j / (η * Real.log 2 * lo i) * apart (t j) (q j) (q' j) =
      (∑ j, K i j * apart (t j) (q j) (q' j)) / (η * Real.log 2 * lo i) := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun j _ => by ring
  show |levelL η (meanIf t q i x (f i)) - levelL η (meanIf t q' i x (f i))| ≤ _
  rw [h4]
  exact abs_le.2 ⟨by linarith, h2⟩

/-! ### Whole plays -/

namespace TeamRule

variable {X : Type} {R : TeamRule X Rb A}

omit [DecidableEq A] in
/-- **If the interplay is weak at each choice, only one behaviour follows the rule**, up to what the
robots do where there is no choice.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `X`: the situations (implicit)
* `R`, `hR`: the rule of the robots, which is in order
* `h`: whatever the robots do later, the interplay is weak at each choice
* `p`, `p'`, `hp`, `hp'`: two behaviours that follow the rule
* `s`: the situation

The result is that the two behaviours agree where the robots have a move. -/
theorem follows_unique_of_weak (hR : R.Ok)
    (h : ∀ P, R.whole.Laws P → ∀ s, R.moves s → Weak (R.menu s) (R.score P s))
    {p p' : X → Rb → A → ℝ} (hp : R.Follows p) (hp' : R.Follows p') :
    ∀ s, R.moves s → p' s = p s :=
  same_of fun s hs hl => once_unique (h _ hp.laws s hs)
    ((hp' s hs).congr hR hp'.laws hp.laws hs fun s' h1 h2 => (hl s' h1 h2).symm) (hp s hs)

omit [DecidableEq A] in
/-- **If the interplay is weak at each choice, exactly one behaviour follows the rule**, up to what
the robots do where there is no choice.

* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots, whose equality is decided
* `Rb`: the robots (implicit)
* `A`: the actions (implicit)
* `X`: the situations (implicit)
* `R`, `hR`: the rule of the robots, which is in order
* `h`: whatever the robots do later, the interplay is weak at each choice

The result is existence and uniqueness, for every situation in which the robots have a move. -/
theorem exactly_one_of_weak (hR : R.Ok)
    (h : ∀ P, R.whole.Laws P → ∀ s, R.moves s → Weak (R.menu s) (R.score P s)) :
    ∃ p, R.Follows p ∧ ∀ p', R.Follows p' → ∀ s, R.moves s → p' s = p s := by
  obtain ⟨p, hp⟩ := exists_follows hR
  exact ⟨p, hp, fun p' hp' => follows_unique_of_weak hR h hp hp'⟩

end TeamRule

end SafeAgents.Constrained
