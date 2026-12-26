import Trial.GoalFree.Revelation

/-!
# Goals that may overlap: how much the course tells about the goal

A person has one of finitely many goals. A goal is a set of courses, and the person attains it if
the course lies in the set. The paper of Ruiz-Serra, Gavenčiak and Heitzig (arXiv:2611.07247) bounds
from below how much the course tells about the goal, if the goals are disjoint and equally likely
(`floor_le_goalInfo`). Here the goals may overlap: a course may lie in up to `k` of the `N` goals.

* **The bound** (`coinBits_le_goalInfo_even`). If the goals are attained with the mean chance
  `c ≥ k/N`, the course tells at least `d(c ‖ k/N)` bits about the goal. This is the relative
  entropy of two coins (`coinBits`): one shows heads with the chance `c`, the other with the chance
  `k/N`. The bound is at least `c · log₂(N/k) − h(c)`, where `h` is the entropy of the first coin
  (`le_coinBits`).
* **Unequal chances of the goals** are allowed, too: then `k/N` is replaced by a number `t` such
  that the goals of which one course is a part have together at most the chance `t`
  (`coinBits_le_goalInfo`).
* **Disjoint goals.** For `k = 1` the bound is the one of the paper (`coinBits_one_div`).
* **It cannot be improved**: `Trial/GoalFree/VersionsOverlapSharp.lean`.

With `goalInfo_le` the bound also holds for Klyubin's empowerment, whatever the goals are
(`coinBits_le_klyubin`).
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω G : Type} [Fintype Ω] [Fintype G]

/-! ### The relative entropy of two coins -/

/-- **the relative entropy of two coins**, in bits, with `0 · log₂ 0 = 0`.

* `c`: the chance of heads of the first coin
* `t`: the chance of heads of the second coin

The result is `c log₂ (c/t) + (1 − c) log₂ ((1 − c)/(1 − t))`, a real. -/
noncomputable def coinBits (c t : ℝ) : ℝ :=
  c * Real.logb 2 (c / t) + (1 - c) * Real.logb 2 ((1 - c) / (1 - t))

/-- **a simpler bound from below**: `c log₂ (1/t)` minus the entropy of the first coin.

* `c`: the chance of heads of the first coin
* `h0`, `h1`: it lies between 0 and 1
* `t`: the chance of heads of the second coin
* `ht`, `ht'`: it is positive and at most 1

The result is the inequality; the entropy is `−(c log₂ c + (1 − c) log₂ (1 − c))`. -/
theorem le_coinBits {c t : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (ht : 0 < t) (ht' : t ≤ 1) :
    c * Real.logb 2 (1 / t) - -(c * Real.logb 2 c + (1 - c) * Real.logb 2 (1 - c))
      ≤ coinBits c t := by
  have e1 : c * Real.logb 2 (c / t) = c * Real.logb 2 (1 / t) + c * Real.logb 2 c := by
    rcases h0.eq_or_lt with h | h
    · simp [← h]
    · rw [Real.logb_div h.ne' ht.ne', one_div, Real.logb_inv]
      ring
  have e2 : (1 - c) * Real.logb 2 (1 - c) ≤ (1 - c) * Real.logb 2 ((1 - c) / (1 - t)) := by
    rcases h1.eq_or_lt with h | h
    · simp [h]
    · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 h1)
      rcases ht'.eq_or_lt with h' | h'
      · rw [h', sub_self, div_zero, Real.logb_zero]
        exact Real.logb_nonpos one_lt_two (sub_nonneg.2 h1) (by linarith)
      · refine Real.logb_le_logb_of_le one_lt_two (sub_pos.2 h) ?_
        rw [le_div_iff₀ (sub_pos.2 h')]
        nlinarith [sub_pos.2 h]
  unfold coinBits
  linarith

/-- **for disjoint goals the bound is the one of the paper**, written with the relative entropy of
two coins.

* `N`: the number of goals
* `hN`: it is at least 2
* `c`: the mean chance with which the goals are attained
* `h0`, `h1`: it lies between 0 and 1

The result is the equation. -/
theorem coinBits_one_div {N c : ℝ} (hN : 2 ≤ N) (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    coinBits c (1 / N) = Real.logb 2 N - fanoBits N (1 - c) := by
  have hN0 : N ≠ 0 := by positivity
  have hN1 : N - 1 ≠ 0 := by linarith
  have e1 : c * Real.logb 2 (c / (1 / N)) = c * Real.logb 2 N + c * Real.logb 2 c := by
    rcases h0.eq_or_lt with h | h
    · simp [← h]
    · rw [div_div_eq_mul_div, div_one, Real.logb_mul h.ne' hN0]
      ring
  have e2 : (1 - c) * Real.logb 2 ((1 - c) / (1 - 1 / N))
      = (1 - c) * Real.logb 2 N + (1 - c) * Real.logb 2 ((1 - c) / (N - 1)) := by
    rcases h1.eq_or_lt with h | h
    · simp [h]
    · have e3 : (1 - c) / (1 - 1 / N) = N * ((1 - c) / (N - 1)) := by
        field_simp
      rw [e3, Real.logb_mul hN0 (div_ne_zero (sub_pos.2 h).ne' hN1)]
      ring
  unfold coinBits fanoBits
  rw [e1, e2, sub_sub_cancel]
  ring

/-! ### The bound -/

/-- the mean of a number that depends only on whether the outcome lies in a set.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`, `[DecidableEq Ω]`: `Ω` is finite; equality in `Ω` can be decided
* `w`: the chance of each outcome
* `hw`: their sum is 1
* `B`: the set
* `a`, `b`: the number on the set and the number off it

The result is the equation for the mean. -/
theorem sum_in_set [DecidableEq Ω] {w : Ω → ℝ} (hw : ∑ y, w y = 1) (B : Finset Ω) (a b : ℝ) :
    ∑ y, w y * (if y ∈ B then a else b) = (∑ y ∈ B, w y) * a + (1 - ∑ y ∈ B, w y) * b := by
  have h1 : ∑ y ∈ B, w y * (if y ∈ B then a else b) = (∑ y ∈ B, w y) * a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => by rw [ite_eq_left hy]
  have h2 : ∑ y ∈ Bᶜ, w y * (if y ∈ B then a else b) = (∑ y ∈ Bᶜ, w y) * b := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => by rw [ite_eq_right (Finset.mem_compl.1 hy)]
  have h3 : ∑ y ∈ Bᶜ, w y = 1 - ∑ y ∈ B, w y := by
    rw [← hw, ← Finset.sum_add_sum_compl B]
    ring
  rw [← Finset.sum_add_sum_compl B, h1, h2, h3]

/-- the mean of an affine function.

* `G`: the goals (implicit)
* `[Fintype G]`: `G` is finite
* `p`: the chance of each goal (implicit)
* `hp`: it is a probability law
* `c`: a number for each goal
* `a`, `b`: the values at 1 and at 0

The result is the equation: the mean of the values is the value at the mean. -/
theorem mean_affine {p : G → ℝ} (hp : IsLaw p) (c : G → ℝ) (a b : ℝ) :
    ∑ g, p g * (c g * a + (1 - c g) * b)
      = (∑ g, p g * c g) * a + (1 - ∑ g, p g * c g) * b := by
  have e : ∀ g, p g * (c g * a + (1 - c g) * b) = p g * c g * (a - b) + p g * b := fun g => by ring
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2]
  ring

/-- **the course tells at least `d(x ‖ t)` bits about the goal.** The goals may overlap and may have
unequal chances.

* `Ω`, `G`: the courses; the goals, finitely many and at least one (implicit)
* `[Fintype Ω]`, `[Fintype G]`, `[Nonempty G]`, `[DecidableEq Ω]`: both sets are finite; there is a
  goal; equality of courses can be decided
* `M`: the menu of the plans (implicit)
* `hM`: its laws are probability laws
* `σ`: the chance of each plan for each goal (implicit)
* `hσ`: they are probability laws
* `p`: the chance of each goal (implicit)
* `hp`: it is a probability law
* `B`: the courses in which each goal is attained (implicit)
* `t`, `ht`: a positive number (implicit)
* `hB`: the goals in which one course lies have together at most the chance `t`
* `x`: a number (implicit)
* `hx`: it is at least `t`
* `hc`: it is at most the mean chance with which the goals are attained

The result is the inequality; with the mean chance itself in the place of `x` it is the strongest.
-/
theorem coinBits_le_goalInfo [Nonempty G] [DecidableEq Ω] {M : Menu Ω} (hM : M.Ok)
    {σ : G → M.Opt → ℝ} (hσ : ∀ g, IsLaw (σ g)) {p : G → ℝ} (hp : IsLaw p) {B : G → Finset Ω}
    {t : ℝ} (ht : 0 < t) (hB : ∀ y, ∑ g, (if y ∈ B g then p g else 0) ≤ t) {x : ℝ} (hx : t ≤ x)
    (hc : x ≤ ∑ g, p g * ∑ y ∈ B g, play M (σ g) y) :
    coinBits x t ≤ goalInfo M σ p := by
  have hP := ok_pursuit hM hσ
  have hx0 : 0 < x := ht.trans_le hx
  -- the chances with which the goals are attained
  have c0 : ∀ g, 0 ≤ ∑ y ∈ (B g)ᶜ, play M (σ g) y :=
    fun g => Finset.sum_nonneg fun y _ => (hP g).1 y
  have c1 : ∀ g, ∑ y ∈ B g, play M (σ g) y = 1 - ∑ y ∈ (B g)ᶜ, play M (σ g) y := fun g => by
    rw [eq_sub_iff_add_eq, Finset.sum_add_sum_compl]
    exact (hP g).2
  have c2 : ∑ g, p g * ∑ y ∈ B g, play M (σ g) y
      = 1 - ∑ g, p g * ∑ y ∈ (B g)ᶜ, play M (σ g) y := by
    simp only [c1, mul_sub, mul_one, Finset.sum_sub_distrib, hp.2]
  have c3 : 0 ≤ ∑ g, p g * ∑ y ∈ (B g)ᶜ, play M (σ g) y :=
    Finset.sum_nonneg fun g _ => mul_nonneg (hp.1 g) (c0 g)
  have hx1 : x ≤ 1 := by linarith
  have ha : 1 ≤ x / t := (one_le_div ht).2 hx
  have hb : 0 ≤ (1 - x) / (1 - t) := div_nonneg (sub_nonneg.2 hx1) (sub_nonneg.2 (hx.trans hx1))
  -- if the goals are always attained, the course lies in the goal
  have hsure : x = 1 → ∀ g y, p g ≠ 0 → play M (σ g) y ≠ 0 → y ∈ B g := fun h g y hg hy => by
    by_contra h'
    have h1 : ∑ g, p g * ∑ y ∈ (B g)ᶜ, play M (σ g) y = 0 := le_antisymm (by linarith) c3
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun g _ => mul_nonneg (hp.1 g) (c0 g)).1 h1 g
      (Finset.mem_univ g)
    have h3 := (mul_eq_zero.1 h2).resolve_left hg
    exact hy ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => (hP g).1 y).1 h3 y
      (Finset.mem_compl.2 h'))
  -- what the observer believes: goals in which the course lies are more likely than before
  have h1 := le_info hP hp (q := fun y g => p g * if y ∈ B g then x / t else (1 - x) / (1 - t))
    (fun y g => mul_nonneg (hp.1 g) (by split_ifs; exacts [zero_le_one.trans ha, hb]))
    (fun y => by
      have e : ∀ g, p g * (if y ∈ B g then x / t else (1 - x) / (1 - t))
          = p g * ((1 - x) / (1 - t))
            + (if y ∈ B g then p g else 0) * (x / t - (1 - x) / (1 - t)) := fun g => by
        split_ifs <;> ring
      simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul]
      have hd : 0 ≤ x / t - (1 - x) / (1 - t) := by
        have : (1 - x) / (1 - t) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
        linarith
      refine (add_le_add_right (mul_le_mul_of_nonneg_right (hB y) hd) _).trans ?_
      have e2 : t * (x / t) = x := mul_div_cancel₀ x ht.ne'
      have e3 : (1 - t) * ((1 - x) / (1 - t)) = 1 - x := by
        rcases (hx.trans hx1).eq_or_lt with h | h
        · have : x = 1 := le_antisymm hx1 (h ▸ hx)
          simp [h, this]
        · exact mul_div_cancel₀ _ (sub_pos.2 h).ne'
      nlinarith)
    (fun g y hg hy => by
      refine mul_ne_zero hg ?_
      split_ifs with h
      · exact (zero_lt_one.trans_le ha).ne'
      · have h2 : x < 1 := lt_of_le_of_ne hx1 fun h' => h (hsure h' g y hg hy)
        exact (div_pos (sub_pos.2 h2) (sub_pos.2 (hx.trans_lt h2))).ne')
  refine le_trans ?_ h1
  have e4 : ∀ g, p g * ∑ y, play M (σ g) y * Real.logb 2
        (p g * (if y ∈ B g then x / t else (1 - x) / (1 - t)) / p g)
      = p g * ((∑ y ∈ B g, play M (σ g) y) * Real.logb 2 (x / t)
        + (1 - ∑ y ∈ B g, play M (σ g) y) * Real.logb 2 ((1 - x) / (1 - t))) := fun g => by
    by_cases hg : p g = 0
    · rw [hg, zero_mul, zero_mul]
    · rw [← sum_in_set (hP g).2 (B g)]
      refine congrArg (p g * ·) (Finset.sum_congr rfl fun y _ => ?_)
      rw [mul_div_cancel_left₀ _ hg]
      split_ifs <;> rfl
  refine le_trans ?_ (Finset.sum_congr rfl fun g _ => e4 g).symm.le
  rw [mean_affine hp fun g => ∑ y ∈ B g, play M (σ g) y]
  unfold coinBits
  have h5 : 0 ≤ Real.logb 2 (x / t) := Real.logb_nonneg one_lt_two ha
  have h6 : Real.logb 2 ((1 - x) / (1 - t)) ≤ 0 :=
    Real.logb_nonpos one_lt_two hb (div_le_one_of_le₀ (by linarith) (by linarith))
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (sub_nonneg.2 (h6.trans h5))]

omit [Fintype Ω] in
/-- the chances of the goals in which one course lies, if the goals are equally likely and the
course lies in at most `k` of them.

* `Ω`, `G`: the courses; the goals (implicit)
* `[Fintype G]`, `[DecidableEq Ω]`: `G` is finite; equality of courses can be decided
* `B`: the courses in which each goal is attained (implicit)
* `k`: a number (implicit)
* `y`: the course (implicit)
* `h`: it lies in at most `k` goals

The result is the inequality: together they have at most the chance `k/N`. -/
theorem sum_even_le {B : G → Finset Ω} [DecidableEq Ω] {k : ℕ} {y : Ω}
    (h : (Finset.univ.filter fun g => y ∈ B g).card ≤ k) :
    ∑ g, (if y ∈ B g then 1 / (Fintype.card G : ℝ) else 0) ≤ k / Fintype.card G := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- **`N` equally likely goals, of which each course attains at most `k`.** The course tells at
least `d(x ‖ k/N)` bits about the goal.

* `Ω`, `G`: the courses; the goals, finitely many and at least one (implicit)
* `[Fintype Ω]`, `[Fintype G]`, `[Nonempty G]`, `[DecidableEq Ω]`: both sets are finite; there is a
  goal; equality of courses can be decided
* `M`: the menu of the plans (implicit)
* `hM`: its laws are probability laws
* `σ`: the chance of each plan for each goal (implicit)
* `hσ`: they are probability laws
* `B`: the courses in which each goal is attained (implicit)
* `k`, `hk`: a positive number (implicit)
* `hB`: each course lies in at most `k` goals
* `ζ`: an exponent (implicit)
* `hζ`: it is at least 1
* `hc`: the mean of the capabilities, each to the power `ζ`, is at least `k/N`

The result is the inequality for `x`, the mean of the capabilities to the power `ζ`. With `ζ = 1`
it is the strongest. -/
theorem coinBits_le_goalInfo_even [Nonempty G] [DecidableEq Ω] {M : Menu Ω} (hM : M.Ok)
    {σ : G → M.Opt → ℝ} (hσ : ∀ g, IsLaw (σ g)) {B : G → Finset Ω} {k : ℕ} (hk : 0 < k)
    (hB : ∀ y, (Finset.univ.filter fun g => y ∈ B g).card ≤ k) {ζ : ℝ} (hζ : 1 ≤ ζ)
    (hc : (k : ℝ) / Fintype.card G ≤ (∑ g, (∑ y ∈ B g, play M (σ g) y) ^ ζ) / Fintype.card G) :
    coinBits ((∑ g, (∑ y ∈ B g, play M (σ g) y) ^ ζ) / Fintype.card G) (k / Fintype.card G)
      ≤ goalInfo M σ fun _ => 1 / (Fintype.card G : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hP := ok_pursuit hM hσ
  refine coinBits_le_goalInfo hM hσ (evenLaw G) (div_pos (by exact_mod_cast hk) hN)
    (fun y => sum_even_le (hB y)) hc ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun g _ => ?_
  have hc0 : 0 ≤ ∑ y ∈ B g, play M (σ g) y := Finset.sum_nonneg fun y _ => (hP g).1 y
  have hc1 : ∑ y ∈ B g, play M (σ g) y ≤ 1 := by
    rw [← (hP g).2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => (hP g).1 y
  rw [div_eq_mul_one_div, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.2 hN).le
  exact (Real.rpow_le_rpow_of_exponent_ge' hc0 hc1 zero_le_one hζ).trans (Real.rpow_one _).le

/-- **the bound holds for Klyubin's empowerment, too**, for every choice of goals and of ways to
pursue them.

* `Ω`, `G`: the courses; the goals, finitely many and at least one (implicit)
* `[Fintype Ω]`, `[Fintype G]`, `[Nonempty G]`, `[DecidableEq Ω]`: both sets are finite; there is a
  goal; equality of courses can be decided
* `M`: the menu of the plans (implicit)
* `hM`: its laws are probability laws
* `σ`: the chance of each plan for each goal (implicit)
* `hσ`: they are probability laws
* `p`: the chance of each goal (implicit)
* `hp`: it is a probability law
* `B`: the courses in which each goal is attained (implicit)
* `t`, `ht`: a positive number (implicit)
* `hB`: the goals in which one course lies have together at most the chance `t`
* `x`: a number (implicit)
* `hx`: it is at least `t`
* `hc`: it is at most the mean chance with which the goals are attained

The result is the inequality. -/
theorem coinBits_le_klyubin [Nonempty G] [DecidableEq Ω] {M : Menu Ω} (hM : M.Ok)
    {σ : G → M.Opt → ℝ} (hσ : ∀ g, IsLaw (σ g)) {p : G → ℝ} (hp : IsLaw p) {B : G → Finset Ω}
    {t : ℝ} (ht : 0 < t) (hB : ∀ y, ∑ g, (if y ∈ B g then p g else 0) ≤ t) {x : ℝ} (hx : t ≤ x)
    (hc : x ≤ ∑ g, p g * ∑ y ∈ B g, play M (σ g) y) :
    coinBits x t ≤ klyubinEmpowerment M :=
  (coinBits_le_goalInfo hM hσ hp ht hB hx hc).trans (goalInfo_le hM hσ hp)

end GoalFree

end SafeAgents
