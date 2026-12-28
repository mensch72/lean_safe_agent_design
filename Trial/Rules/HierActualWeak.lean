import Trial.Rules.HierActual
import Trial.Rules.TeamWeak

/-!
# Exactly one behaviour for the actualist view, if the robot chooses softly

In the actualist view a person counts with the chance to live that the robot's own behaviour leaves.
So the choice of the robot enters its own standard, and several behaviours can fit (`actual_either`
in `Trial/Rules/HierActual.lean`). This happens only if the robot is decided enough.

* **`OpenHier.fitsActual_exactly_one`**: exactly one behaviour fits if in each situation
  `β * U < 4 * ξ * ℓ`. Here `U` adds up, over those who do not live in this situation, the weight of
  the person times the most by which the next action can change the chance that the person will
  live. And `ℓ` is a lower bound for what those who live now lack: the sum of their weights times
  `2 ^ (-(ξ * m))`, if nobody ever has more than `m` bits of power.
* **`OpenHier.fitsActual_few_unborn`**: a simple form in which `U` is the weight of all who do not
  live in this situation.
* **`OpenHier.weak_sharp`**: the number 4 cannot be replaced by a larger one. For each larger number
  there is an example with two behaviours that fit.

Why this is so (`OpenHier.choice_near`): let two choices in one situation be `d` apart, with the
same behaviour later on. Then the weights of the persons differ by at most `d * U` in all. So the
odds between two actions differ at most by the factor `exp (β * U * d / (ξ * ℓ))`, and two soft
choices with such odds are at most `β * U * d / (4 * ξ * ℓ)` apart (`soft_apart` in
`Trial/Rules/TeamWeak.lean`). If this is less than `d`, then `d = 0`.
-/

namespace SafeAgents

open Constrained (lawsOn apart mean_apart soft_apart eq_of_apart apart_nonneg)
open Hierarchy (atEdge hand)
open HierProposal (meanAct)
open WholeLow (lowOf lowOf_pos)

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- Nobody lacks more than somebody without power, who lacks 1.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hξ`, `hζ`: the signs of the exponents
* `V`, `hV`: the number behind the power of a person, at least 1

The result is an inequality. -/
theorem low_le_one (hξ : 0 ≤ N.par.ξ) (hζ : 0 < N.par.ζ) {V : ℝ} (hV : 1 ≤ V) :
    lowOf N.par.ξ (levelI N.par.ζ V) ≤ 1 := by
  rw [lowOf]
  refine Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 (mul_nonneg hξ ?_))
  rw [levelI]
  exact mul_nonneg (one_div_nonneg.2 hζ.le) (Real.logb_nonneg one_lt_two hV)

/-- If the lack of all in each situation is at most `c` times as large with the weights `W` as with
the weights `W'`, then the lack over a whole play is at most `c ^ (η / ξ)` times as large.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `hr`: the quotient of the exponents for times and for persons is not negative
* `len`, `hl`: how long the last situation counts
* `p`, `hp`: the robot's behaviour, by lotteries over its menu
* `lo`, `hlo`: each person lacks at least `lo` in every situation, and at most 1
* `c`, `hc`, `hW`: the factor, not negative: the lack of all with the weights `W` is at most `c`
  times the one with the weights `W'`, whatever each person lacks between `lo` and 1
* `W`, `W'`: two ways to weigh the persons (implicit)
* `s`, `u`: the situation of the judgement, and the one that is judged

The result is an inequality. -/
theorem weighed_long_le [Fintype H] (hN : N.Ok) (hS : N.Sound) (hr : 0 ≤ N.par.η / N.par.ξ)
    {len : Sit ι St → ℝ} (hl : ∀ u, 0 ≤ len u) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    {lo c : ℝ} (hc : 0 ≤ c) {W W' : H → ℝ}
    (hlo : ∀ h u, lo ≤ lowOf N.par.ξ (levelI N.par.ζ (N.V p h u)) ∧
      lowOf N.par.ξ (levelI N.par.ζ (N.V p h u)) ≤ 1)
    (hW : ∀ y : H → ℝ, (∀ h, lo ≤ y h ∧ y h ≤ 1) →
      0 ≤ ∑ h, W h * y h ∧ 0 ≤ ∑ h, W' h * y h ∧ ∑ h, W h * y h ≤ c * ∑ h, W' h * y h)
    (s u : Sit ι St) : (N.weighed hN len W).long p s u ≤
      c ^ (N.par.η / N.par.ξ) * (N.weighed hN len W').long p s u := by
  have key : ∀ y : H → ℝ, (∀ h, lo ≤ y h ∧ y h ≤ 1) →
      (∑ h, W h * y h) ^ (N.par.η / N.par.ξ) ≤
        c ^ (N.par.η / N.par.ξ) * (∑ h, W' h * y h) ^ (N.par.η / N.par.ξ) := fun y hy => by
    obtain ⟨h1, h2, h3⟩ := hW y hy
    rw [← Real.mul_rpow hc h2]
    exact Real.rpow_le_rpow h1 h3 hr
  refine hier_induction hN (T := fun u => (N.weighed hN len W).long p s u ≤
      c ^ (N.par.η / N.par.ξ) * (N.weighed hN len W').long p s u)
    (fun u μ hμ ih => ?_) (fun u hu he => ?_) (fun u hu ih => ?_) u
  · rw [(N.weighed hN len W).long_hand hN p s hμ, (N.weighed hN len W').long_hand hN p s hμ]
    have h2 := Meas.expect_smul_fun μ (c ^ (N.par.η / N.par.ξ))
      fun u' => (N.weighed hN len W').long p s u'
    simp only [smul_eq_mul] at h2
    rw [← h2]
    exact Meas.expect_mono (hS.handed u μ hμ).1 ih
  · rw [(N.weighed hN len W).long_edge p s hu he, (N.weighed hN len W').long_edge p s hu he,
      weighed_edge, weighed_edge, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (key _ fun h => ?_) (hl u)
    have h1 := hlo h u
    rwa [V_edge p h hu he] at h1
  · cases u with
    | nil => exact absurd hu.2 (by simp [atEdge])
    | cons ix up =>
      rw [(N.weighed hN len W).long_move hN p s hu.1 hu.2,
        (N.weighed hN len W').long_move hN p s hu.1 hu.2]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ ((hp _ hu).1 a)
      have h2 := Meas.expect_smul_fun ((N.base.model ix.1).moveLawOf ix.2 a)
        (c ^ (N.par.η / N.par.ξ)) fun m =>
          (N.weighed hN len W').low p s (ix :: up) * stayExp N.par.ωr m.1 + expFactor N.par.ωr m.1 *
            (N.weighed hN len W').long p s ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)
      simp only [smul_eq_mul] at h2
      refine le_trans ?_ (le_of_eq h2)
      refine Meas.expect_mono (hS.move ix.1 ix.2 hu.2 a ha).1 fun m hm => ?_
      rw [mul_add, mul_left_comm _ (expFactor N.par.ωr m.1)]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left
        (ih _ (hN.act ix.1 ix.2 up hu.1 hu.2 a ha m hm)) (Real.exp_pos _).le)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_
          (stayExp_nonneg hS.rate (hS.dur ix.1 ix.2 hu.2 a ha m hm))
      rw [weighed_low, weighed_low]
      exact key _ fun h => hlo h _

/-- If the lack of all in each situation is at most `c` times as large with the weights `W` as with
the weights `W'`, then the lack expected after an action is at most `c ^ (η / ξ)` times as large.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `hN`, `hS`, `hr`, `len`, `hl`, `p`, `hp`, `lo`, `c`, `hc`, `W`, `W'`, `hlo`,
  `hW`: as in `weighed_long_le`
* `s`, `hs`: a situation in which the robot moves
* `a`, `ha`: an action on its menu

The result is an inequality. -/
theorem weighed_after_le [Fintype H] (hN : N.Ok) (hS : N.Sound) (hr : 0 ≤ N.par.η / N.par.ξ)
    {len : Sit ι St → ℝ} (hl : ∀ u, 0 ≤ len u) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    {lo c : ℝ} (hc : 0 ≤ c) {W W' : H → ℝ}
    (hlo : ∀ h u, lo ≤ lowOf N.par.ξ (levelI N.par.ζ (N.V p h u)) ∧
      lowOf N.par.ξ (levelI N.par.ζ (N.V p h u)) ≤ 1)
    (hW : ∀ y : H → ℝ, (∀ h, lo ≤ y h ∧ y h ≤ 1) →
      0 ≤ ∑ h, W h * y h ∧ 0 ≤ ∑ h, W' h * y h ∧ ∑ h, W h * y h ≤ c * ∑ h, W' h * y h)
    {s : Sit ι St} (hs : N.Moves s) {a : Ar} (ha : a ∈ N.base.menuAt s) :
    (N.weighed hN len W).after p s a ≤
      c ^ (N.par.η / N.par.ξ) * (N.weighed hN len W').after p s a := by
  cases s with
  | nil => exact absurd hs.2 (by simp [atEdge])
  | cons ix up =>
    have h2 := Meas.expect_smul_fun ((N.base.model ix.1).moveLawOf ix.2 a)
      (c ^ (N.par.η / N.par.ξ)) fun m =>
        (N.weighed hN len W').long p (ix :: up) ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)
    simp only [smul_eq_mul] at h2
    exact (Meas.expect_mono (hS.move ix.1 ix.2 hs.2 a ha).1 fun m _ =>
      weighed_long_le hN hS hr hl hp hc hlo hW _ _).trans (le_of_eq h2)

/-- The lack expected after an action is positive if somebody counts.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `[Fintype H]`, `hN`, `hS`, `len`, `hl`, `p`, `hp`: as in `weighed_long_le`
* `W`, `h0`, `g`, `hg`: the weight of each person, not negative, and a person who counts
* `s`, `hs`: a situation in which the robot moves
* `a`, `ha`: an action on its menu

The result is an inequality. -/
theorem weighed_after_pos [Fintype H] (hN : N.Ok) (hS : N.Sound) {len : Sit ι St → ℝ}
    (hl : ∀ u, 0 < len u) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) {W : H → ℝ} (h0 : ∀ h, 0 ≤ W h)
    {g : H} (hg : 0 < W g) {s : Sit ι St} (hs : N.Moves s) {a : Ar} (ha : a ∈ N.base.menuAt s) :
    0 < (N.weighed hN len W).after p s a := by
  cases s with
  | nil => exact absurd hs.2 (by simp [atEdge])
  | cons ix up =>
    exact WholeLow.expect_pos_on (hS.move ix.1 ix.2 hs.2 a ha) fun m _ =>
      weighed_long_pos hN hS hl hp h0 hg _ _

/-- What speaks for an action changes little if the lack changes by a factor near 1.

* `β`, `hβ`: how decided the robot is, not negative
* `η`, `ξ`, `hη`, `hξ`: the exponents for times and for persons, positive
* `c`, `V`, `V'`, `hc`, `hV`, `hV'`, `h`: two numbers for the lack of power, positive; the first one
  is at most `c ^ (η / ξ)` times the second one

The result is an inequality. -/
theorem score_near {β η ξ c V V' : ℝ} (hβ : 0 ≤ β) (hη : 0 < η) (hξ : 0 < ξ) (hc : 0 < c)
    (hV : 0 < V) (hV' : 0 < V') (h : V ≤ c ^ (η / ξ) * V') :
    Real.log 2 * (β * levelL η V') - Real.log 2 * (β * levelL η V) ≤ β / ξ * Real.log c := by
  have h1 : Real.log V ≤ η / ξ * Real.log c + Real.log V' := by
    have h2 := Real.log_le_log hV h
    rwa [Real.log_mul (Real.rpow_pos_of_pos hc _).ne' hV'.ne', Real.log_rpow hc] at h2
  have h2 := (Real.log_pos one_lt_two).ne'
  have e : Real.log 2 * (β * levelL η V') - Real.log 2 * (β * levelL η V) =
      β / η * (Real.log V - Real.log V') := by
    rw [levelL, levelL, Real.logb, Real.logb]
    field_simp
    ring
  rw [e]
  calc _ ≤ β / η * (η / ξ * Real.log c) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hβ hη.le)
    _ = _ := by field_simp

/-- A small change of the weights changes the lack by a factor near 1.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many players
* `W`, `W'`: two ways to weigh the persons (implicit)
* `y`, `hy`: what each person lacks, between 0 and 1
* `l`, `hl`, `h`: a positive number that is at most the lack of all with the weights `W'`

The result is an inequality. -/
theorem weights_near [Fintype H] {W W' y : H → ℝ} (hy : ∀ h, 0 ≤ y h ∧ y h ≤ 1) {l : ℝ}
    (hl : 0 < l) (h : l ≤ ∑ h, W' h * y h) : ∑ h, W h * y h ≤
      (1 + (∑ h, max 0 (W h - W' h)) / l) * ∑ h, W' h * y h := by
  have h1 : ∑ h, W h * y h ≤ ∑ h, W' h * y h + ∑ h, max 0 (W h - W' h) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 0 (W g - W' g)) (hy g).1
    have h3 := mul_le_of_le_one_right (le_max_left 0 (W g - W' g)) (hy g).2
    linarith [sub_mul (W g) (W' g) (y g)]
  have h2 : ∑ h, max 0 (W h - W' h) ≤ (∑ h, max 0 (W h - W' h)) / l * ∑ h, W' h * y h := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    exact mul_le_mul_of_nonneg_left h (Finset.sum_nonneg fun _ _ => le_max_left _ _)
  rw [add_mul, one_mul]
  linarith

/-- **Two choices for two ways to weigh the persons** are near each other: if the weights differ by
`D` in all, and the lack in each situation is at least `l`, then the soft choices are at most
`β * D / (4 * ξ * l)` apart.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `hξ`, `hη`, `hβ`: the signs of the parameters of the metric
* `len`, `hl`: how long the last situation counts
* `p`, `hp`: the robot's behaviour, by lotteries over its menu
* `lo`, `h0`, `hlo`: each person lacks at least `lo` in every situation, and at most 1; `lo` is not
  negative
* `l`, `hl0`, `hW`, `hW'`: a positive number that is at most the lack of all, in both ways to weigh,
  whatever each person lacks between `lo` and 1
* `W`, `W'`: two ways to weigh the persons (implicit)
* `hW0`, `hW0'`, `g`, `hg`, `hg'`: the weights are not negative, and somebody counts in both ways
* `s`, `hs`: a situation in which the robot moves
* `q`, `q'`, `hq`, `hq'`: the soft choices for the two ways to weigh

The result is an inequality. -/
theorem choice_near [Fintype H] (hN : N.Ok) (hS : N.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η)
    (hβ : 0 ≤ N.par.β) {len : Sit ι St → ℝ} (hl : ∀ u, 0 < len u) {p : Sit ι St → Ar → ℝ}
    (hp : N.Laws p) {lo l : ℝ} (h0 : 0 ≤ lo) (hl0 : 0 < l) {W W' : H → ℝ}
    (hlo : ∀ h u, lo ≤ lowOf N.par.ξ (levelI N.par.ζ (N.V p h u)) ∧
      lowOf N.par.ξ (levelI N.par.ζ (N.V p h u)) ≤ 1)
    (hW : ∀ y : H → ℝ, (∀ h, lo ≤ y h ∧ y h ≤ 1) → l ≤ ∑ h, W h * y h)
    (hW' : ∀ y : H → ℝ, (∀ h, lo ≤ y h ∧ y h ≤ 1) → l ≤ ∑ h, W' h * y h)
    (hW0 : ∀ h, 0 ≤ W h) (hW0' : ∀ h, 0 ≤ W' h) {g : H} (hg : 0 < W g) (hg' : 0 < W' g)
    {s : Sit ι St} (hs : N.Moves s) {q q' : Ar → ℝ}
    (hq : ∀ a, q a = softRule (N.base.menuAt s) N.par.β
      (fun a => levelL N.par.η ((N.weighed hN len W).after p s a)) a)
    (hq' : ∀ a, q' a = softRule (N.base.menuAt s) N.par.β
      (fun a => levelL N.par.η ((N.weighed hN len W').after p s a)) a) :
    apart (N.base.menuAt s) q q' ≤ N.par.β * (∑ h, |W h - W' h|) / (N.par.ξ * l) / 4 := by
  have hr : 0 ≤ N.par.η / N.par.ξ := (div_pos hη hξ).le
  obtain ⟨m1, m2⟩ := (soft_iff (hN.menu s hs.1 hs.2) _ _ _).1 hq
  obtain ⟨m1', m2'⟩ := (soft_iff (hN.menu s hs.1 hs.2) _ _ _).1 hq'
  -- one direction, for any two ways to weigh
  have one : ∀ {W W' : H → ℝ}, (∀ h, 0 ≤ W h) → (∀ h, 0 ≤ W' h) → 0 < W g → 0 < W' g →
      (∀ y : H → ℝ, (∀ h, lo ≤ y h ∧ y h ≤ 1) → l ≤ ∑ h, W' h * y h) →
      ∀ a ∈ N.base.menuAt s,
      Real.log 2 * (N.par.β * levelL N.par.η ((N.weighed hN len W').after p s a)) -
        Real.log 2 * (N.par.β * levelL N.par.η ((N.weighed hN len W).after p s a)) ≤
        N.par.β / N.par.ξ * ((∑ h, max 0 (W h - W' h)) / l) := by
    intro W W' hW0 hW0' hg hg' hW' a ha
    have h1 : 0 ≤ (∑ h, max 0 (W h - W' h)) / l :=
      div_nonneg (Finset.sum_nonneg fun _ _ => le_max_left _ _) hl0.le
    have h2 : (0 : ℝ) < 1 + (∑ h, max 0 (W h - W' h)) / l := by linarith
    refine (score_near hβ hη hξ h2 (weighed_after_pos hN hS hl hp hW0 hg hs ha)
      (weighed_after_pos hN hS hl hp hW0' hg' hs ha) (weighed_after_le hN hS hr
        (fun u => (hl u).le) hp h2.le hlo (fun y hy => ?_) hs ha)).trans
      (mul_le_mul_of_nonneg_left ?_ (div_nonneg hβ hξ.le))
    · have hy0 : ∀ h, 0 ≤ y h ∧ y h ≤ 1 := fun h => ⟨h0.trans (hy h).1, (hy h).2⟩
      exact ⟨Finset.sum_nonneg fun h _ => mul_nonneg (hW0 h) (hy0 h).1,
        Finset.sum_nonneg fun h _ => mul_nonneg (hW0' h) (hy0 h).1,
        weights_near hy0 hl0 (hW' y hy)⟩
    · have h3 := Real.log_le_sub_one_of_pos h2
      linarith
  have e : ∀ f : Ar → ℝ, (((N.base.menuAt s).toList.map f).sum) = ∑ c ∈ N.base.menuAt s, f c :=
    fun f => Finset.sum_map_toList _ _
  simp only [e] at m2 m2'
  have h4 := soft_apart m1 m1' (fun x hx => m2 x (Finset.mem_toList.2 hx))
    (fun x hx => m2' x (Finset.mem_toList.2 hx))
    (D := N.par.β * (∑ h, |W h - W' h|) / (N.par.ξ * l)) fun x hx y hy => ?_
  · exact h4
  · have h5 := one hW0' hW0 hg' hg hW x hx
    have h6 := one hW0 hW0' hg hg' hW' y hy
    have h7 : ∑ h, |W h - W' h| = ∑ h, max 0 (W' h - W h) + ∑ h, max 0 (W h - W' h) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      rcases le_total (W h) (W' h) with h' | h'
      · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
    have h8 : N.par.β * (∑ h, |W h - W' h|) / (N.par.ξ * l) =
        N.par.β / N.par.ξ * ((∑ h, max 0 (W' h - W h)) / l) +
          N.par.β / N.par.ξ * ((∑ h, max 0 (W h - W' h)) / l) := by
      rw [h7]
      field_simp
    rw [h8]
    linarith

/-- The soft rule reads what speaks for the actions on the menu only.

* `B`, `t`: the actions, and those on the menu (implicit)
* `β`: how decided the robot is (implicit)
* `Q`, `Q'`, `h`: what speaks for each action, twice; both agree on the menu
* `a`: the action

The result is an equation. -/
theorem soft_congr {B : Type} {t : Finset B} {β : ℝ} {Q Q' : B → ℝ} (h : ∀ a ∈ t, Q a = Q' a)
    (a : B) : softRule t β Q a = softRule t β Q' a := by
  unfold softRule
  split_ifs with ha
  · rw [h a ha, Finset.sum_congr rfl fun c hc => by rw [h c hc]]
  · rfl

/-- **Exactly one behaviour fits the actualist view**, if the robot chooses softly enough: in each
situation `β` times the influence of the choice on who will live is less than `4 * ξ` times the
least lack of those who live.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `hξ`, `hη`, `hβ`: the signs of the parameters of the metric
* `alive`, `ha`: who lives in which situation; whenever the robot moves, somebody lives
* `len`, `hl`: how long the last situation counts
* `m`, `hm`: nobody ever has more than `m` bits of power
* `k`, `hk`: the most by which the robot's next action can change the chance that a person will live
  who does not live now
* `hw`: the robot chooses softly enough

The result is a behaviour that fits, and that it is the only one. -/
theorem fitsActual_exactly_one [Fintype H] (hN : N.Ok) (hS : N.Sound) (hξ : 0 < N.par.ξ)
    (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β) {alive : H → Sit ι St → Bool}
    (ha : ∀ s, N.Moves s → ∃ g, alive g s = true) {len : Sit ι St → ℝ} (hl : ∀ u, 0 < len u)
    {m : ℝ} (hm : ∀ p, N.Laws p → ∀ h u, levelI N.par.ζ (N.V p h u) ≤ m) {k : Sit ι St → H → ℝ}
    (hk : ∀ p, N.Laws p → ∀ s, N.Moves s → ∀ h, alive h s = false → ∀ a ∈ N.base.menuAt s,
      ∀ b ∈ N.base.menuAt s,
        N.after (N.lives alive h p) s a - N.after (N.lives alive h p) s b ≤ k s h)
    (hw : ∀ s, N.Moves s →
      N.par.β * ∑ h, (if alive h s = true then 0 else N.base.humans h * k s h) <
        4 * N.par.ξ * (lowOf N.par.ξ m * ∑ h, if alive h s = true then N.base.humans h else 0)) :
    ∃ p, N.FitsActual hN alive len p ∧
      ∀ p', N.FitsActual hN alive len p' → ∀ s, N.Moves s → p' s = p s := by
  classical
  obtain ⟨p, hp⟩ := fitsActual_exists hN hS hξ hη ha hl
  refine ⟨p, hp, fun p' hp' => ?_⟩
  have law : ∀ {p}, N.FitsActual hN alive len p → N.Laws p := fun hp s hs =>
    ((soft_iff (hN.menu s hs.1 hs.2) _ _ _).1 (hp s hs)).1
  have L := law hp
  have L' := law hp'
  have main : ∀ n s, N.base.rank s = n → N.Moves s → p' s = p s := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s hn hs
      have later : ∀ s', N.Moves s' → N.base.rank s' < N.base.rank s → p' s' = p s' :=
        fun s' h1 h2 => ih _ (hn ▸ h2) s' rfl h1
      obtain ⟨g, hg⟩ := ha s hs
      have hmenu := hN.menu s hs.1 hs.2
      have hd := apart_nonneg (N.base.menuAt s) (p' s) (p s)
      obtain ⟨d, hd'⟩ : ∃ d, d = apart (N.base.menuAt s) (p' s) (p s) := ⟨_, rfl⟩
      have pos : ∀ h, 0 < N.base.humans h := hS.humans
      have hlow : 0 < lowOf N.par.ξ m := lowOf_pos _ _
      -- the weights of the living do not depend on the choice
      have hw1 : ∀ {p}, ∀ h, alive h s = true → N.lives alive h p s = 1 := fun {p} h h1 => by
        rw [lives_move hN alive h p hs, ite_eq_left h1]
      -- the weights of the others change little
      have hw2 : ∀ h, |N.base.humans h * N.lives alive h p' s -
          N.base.humans h * N.lives alive h p s| ≤
          (if alive h s = true then 0 else N.base.humans h * k s h) * d := by
        intro h
        by_cases h1 : alive h s = true
        · rw [hw1 h h1, hw1 h h1, sub_self, abs_zero, ite_eq_left h1, zero_mul]
        · rw [ite_eq_right h1, ← mul_sub, abs_mul, abs_of_pos (pos h), mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (pos h).le
          have h2 : ∀ a ∈ N.base.menuAt s,
              N.after (N.lives alive h p') s a = N.after (N.lives alive h p) s a := fun a ha =>
            mean_congr (leads_move hN hs ha) fun _ s' h3 => back_congr hN _ _
              (n := N.base.rank s) later s' h3
          rw [lives_move hN alive h p' hs, lives_move hN alive h p hs, ite_eq_right h1,
            ite_eq_right h1, meanAct, meanAct, Finset.sum_congr rfl fun a ha => by rw [h2 a ha]]
          have h3 := hk p L s hs h (Bool.eq_false_iff.2 h1)
          rw [abs_le]
          constructor
          · have h4 := mean_apart (L s hs) (L' s hs) h3
            rw [Constrained.apart_comm, ← hd'] at h4
            linarith
          · have h4 := mean_apart (L' s hs) (L s hs) h3
            rwa [← hd'] at h4
      -- so the two choices are nearer to each other than they are, unless they are equal
      have h0 : ∀ {p}, N.Laws p → ∀ h, 0 ≤ N.base.humans h * N.lives alive h p s := fun hp h =>
        mul_nonneg (pos h).le (lives_mem hN hS alive h hp s).1
      have hlo : ∀ h u, lowOf N.par.ξ m ≤ lowOf N.par.ξ (levelI N.par.ζ (N.V p h u)) ∧
          lowOf N.par.ξ (levelI N.par.ζ (N.V p h u)) ≤ 1 := fun h u =>
        ⟨not_lt.1 fun h1 => not_lt.2 (hm p L h u) ((WholeLow.lowOf_lt_iff hξ).1 h1),
          low_le_one hξ.le hS.zeta (one_le_V hN hS L h u)⟩
      have hsum : ∀ {p}, N.Laws p → ∀ y : H → ℝ, (∀ h, lowOf N.par.ξ m ≤ y h ∧ y h ≤ 1) →
          lowOf N.par.ξ m * ∑ h, (if alive h s = true then N.base.humans h else 0) ≤
            ∑ h, N.base.humans h * N.lives alive h p s * y h := by
        intro p hp y hy
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun h _ => ?_
        by_cases h1 : alive h s = true
        · rw [ite_eq_left h1, hw1 h h1, mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_left (hy h).1 (pos h).le
        · rw [ite_eq_right h1, mul_zero]
          exact mul_nonneg (h0 hp h) (hlow.le.trans (hy h).1)
      have hsp : 0 < ∑ h, (if alive h s = true then N.base.humans h else 0) :=
        Finset.sum_pos' (fun h _ => by split_ifs; exacts [(pos h).le, le_rfl])
          ⟨g, Finset.mem_univ g, by rw [ite_eq_left hg]; exact pos g⟩
      have hg1 : ∀ {p}, 0 < N.base.humans g * N.lives alive g p s := fun {p} => by
        rw [hw1 g hg, mul_one]
        exact pos g
      have near := choice_near hN hS hξ hη hβ hl L hlow.le (mul_pos hlow hsp) hlo
        (hsum L') (hsum L) (h0 L') (h0 L) (g := g) hg1 hg1 hs (q := p' s) (q' := p s)
        (fun a => ?_) (fun a => ?_)
      · rw [← hd'] at near
        have h1 : ∑ h, |N.base.humans h * N.lives alive h p' s -
            N.base.humans h * N.lives alive h p s| ≤
            (∑ h, if alive h s = true then 0 else N.base.humans h * k s h) * d := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun h _ => hw2 h
        refine eq_of_apart (L' s hs) (L s hs) (hd' ▸ ?_)
        by_contra hne
        have hdpos : 0 < d := lt_of_le_of_ne (hd' ▸ hd) (Ne.symm hne)
        have h2 := mul_le_mul_of_nonneg_left h1 hβ
        have h3 := hw s hs
        have hD := mul_pos hξ (mul_pos hlow hsp)
        rw [div_div, le_div_iff₀ (mul_pos hD four_pos)] at near
        have h4 := mul_lt_mul_of_pos_right h3 hdpos
        nlinarith
      · rw [hp' s hs a]
        refine soft_congr (fun a ha => ?_) a
        rw [actual_after hN alive len p' s a fun _ => rfl, after_later hN hs later ha]
      · rw [hp s hs a]
        refine soft_congr (fun a _ => ?_) a
        rw [actual_after hN alive len p s a fun _ => rfl]
  exact fun s hs => main _ s rfl hs

/-- **Exactly one behaviour fits the actualist view, if there are few who do not live yet**: in each
situation `β` times their weight is less than `4 * ξ * 2 ^ (-(ξ * m))` times the weight of those who
live, where nobody ever has more than `m` bits of power.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `hξ`, `hη`, `hβ`: the signs of the parameters of the metric
* `alive`, `ha`: who lives in which situation; whenever the robot moves, somebody lives
* `len`, `hl`: how long the last situation counts
* `m`, `hm`: nobody ever has more than `m` bits of power
* `hw`: the robot chooses softly enough

The result is a behaviour that fits, and that it is the only one. -/
theorem fitsActual_few_unborn [Fintype H] (hN : N.Ok) (hS : N.Sound) (hξ : 0 < N.par.ξ)
    (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β) {alive : H → Sit ι St → Bool}
    (ha : ∀ s, N.Moves s → ∃ g, alive g s = true) {len : Sit ι St → ℝ} (hl : ∀ u, 0 < len u)
    {m : ℝ} (hm : ∀ p, N.Laws p → ∀ h u, levelI N.par.ζ (N.V p h u) ≤ m)
    (hw : ∀ s, N.Moves s →
      N.par.β * ∑ h, (if alive h s = true then 0 else N.base.humans h) <
        4 * N.par.ξ * (lowOf N.par.ξ m * ∑ h, if alive h s = true then N.base.humans h else 0)) :
    ∃ p, N.FitsActual hN alive len p ∧
      ∀ p', N.FitsActual hN alive len p' → ∀ s, N.Moves s → p' s = p s := by
  refine fitsActual_exactly_one hN hS hξ hη hβ ha hl hm (k := fun _ _ => 1)
    (fun p hp s hs h _ a ha b hb => ?_) (by simpa only [mul_one] using hw)
  have h1 : ∀ c ∈ N.base.menuAt s, 0 ≤ N.after (N.lives alive h p) s c ∧
      N.after (N.lives alive h p) s c ≤ 1 := fun c hc =>
    ⟨(after_const hS hs hc 0).symm.le.trans (after_mono hS hs hc fun _ _ _ _ _ =>
        (lives_mem hN hS alive h hp _).1),
      (after_mono hS hs hc fun _ _ _ _ _ => (lives_mem hN hS alive h hp _).2).trans
        (after_const hS hs hc 1).le⟩
  linarith [(h1 a ha).2, (h1 b hb).1]

/-- In the example of one choice no person can choose from more than at one of the two ends.

* `H`: the persons (implicit)
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `hS`: the signs of the parameters
* `x`, `hx`, `hv`: a number that is at least 1 and at least what each person can choose from after
  each action
* `p`: the robot's behaviour
* `h`: the person
* `u`: the situation

The result is an inequality. -/
theorem choice_V_le {m : MetricPar} {ω : H → ℝ} {v : Bool → H → ℝ} (hS : (choice m ω v).Sound)
    {x : ℝ} (hx : 1 ≤ x) (hv : ∀ a h, v a h ≤ x) (p : Sit Unit Fork → Bool → ℝ) (h : H)
    (u : Sit Unit Fork) : (choice m ω v).V p h u ≤ x := by
  have hN := choice_ok m ω v
  refine hier_induction hN (T := fun u => (choice m ω v).V p h u ≤ x)
    (fun u μ hμ ih => ?_) (fun u hu he => ?_) (fun u hu _ => ?_) u
  · rw [V_hand hN p h hμ]
    refine (Meas.expect_mono (hS.handed u μ hμ).1 ih).trans ?_
    rw [compound_expect_const, (hS.handed u μ hμ).2, mul_one]
  · rw [V_edge p h hu he]
    rcases u with _ | ⟨⟨_, _ | a⟩, up⟩
    · exact hx
    · exact hx
    · exact hv a h
  · cases u with
    | nil => exact absurd hu.2 (by simp [atEdge])
    | cons ix up =>
      rw [V_move hN p h hu.1 hu.2]
      exact (add_zero (1 : ℝ)).le.trans hx

/-- When the soft rule with the strength `B` turns a small advantage into larger odds.

* `A`, `D`, `hA`, `hD`: two positive numbers
* `t`, `ht`, `ht'`, `h1`: the advantage, positive and small
* `B`, `hB`, `h`: the strength, not negative and great enough

The result is an inequality. -/
theorem pow_le_odds {A D t B : ℝ} (hA : 0 < A) (hD : 0 < D) (ht : 0 < t) (ht' : t < 1 / 2)
    (hB : 0 ≤ B) (h1 : D * t < A) (h : A + D * t ≤ B * D * (1 / 2 - t)) :
    ((A - D * t) / (A + D * t)) ^ B ≤ (1 - (1 / 2 + t)) / (1 / 2 + t) := by
  have hDt := mul_pos hD ht
  have h2 : 0 < A + D * t := add_pos hA hDt
  have h3 : 0 < 1 / 2 - t := sub_pos.2 ht'
  have h4 : 0 < 1 / 2 + t := by linarith
  have hx : 0 < (A - D * t) / (A + D * t) := div_pos (sub_pos.2 h1) h2
  have e : 1 - (1 / 2 + t) = 1 / 2 - t := by ring
  rw [e]
  have hy : 0 < (1 / 2 - t) / (1 / 2 + t) := div_pos h3 h4
  refine (Real.log_le_log_iff (Real.rpow_pos_of_pos hx B) hy).1 ?_
  rw [Real.log_rpow hx]
  refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hB).trans
    (le_trans ?_ (Real.one_sub_inv_le_log_of_pos hy))
  have e1 : (A - D * t) / (A + D * t) - 1 = -(2 * (D * t) / (A + D * t)) := by
    field_simp
    ring
  have e2 : 1 - ((1 / 2 - t) / (1 / 2 + t))⁻¹ = -(2 * t / (1 / 2 - t)) := by
    have e3 : 1 / 2 + t = 1 / 2 - t + 2 * t := by ring
    rw [inv_div, e3, add_div, div_self h3.ne']
    ring
  rw [e1, e2, mul_neg, neg_le_neg_iff, ← mul_div_assoc, div_le_div_iff₀ h3 h2]
  nlinarith [mul_le_mul_of_nonneg_left h (mul_pos two_pos ht).le]

/-- Who lives after each choice in the example that shows how good the constant 4 is: one person in
any case, and one of two others, as the robot decides.

* `a`: the choice

The result says who lives. -/
def newborn (a : Bool) : Option Bool → Bool
  | none => true
  | some b => b == a

/-- What each person can choose from at the end in this example: `x` for who lives, and 1 for who
was not born.

* `x`: what a person who lives can choose from
* `a`: the choice

The result is a number for each person. -/
def rich (x : ℝ) (a : Bool) : Option Bool → ℝ
  | none => x
  | some b => if b = a then x else 1

/-- The weights of the persons in this example: 1 for who lives in any case, and `w` for each of the
two others.

* `w`: the weight of each of the two others

The result is a number for each person. -/
def few (w : ℝ) : Option Bool → ℝ
  | none => 1
  | some _ => w

/-- **The number 4 cannot be replaced by a larger one**: for each `C > 4` there is an example that
meets the condition of `fitsActual_few_unborn` with `C` in the place of 4, and in which two
behaviours fit the actualist view.

* `C`, `hC`: a number greater than 4

The result is the example with its properties. -/
theorem weak_sharp {C : ℝ} (hC : 4 < C) : ∃ (m : MetricPar) (w x : ℝ),
    (choice m (few w) (rich x)).Sound ∧ 0 < m.ξ ∧ 0 < m.η ∧ 0 < m.β ∧
    (∀ p, (choice m (few w) (rich x)).Laws p → ∀ h u,
      levelI m.ζ ((choice m (few w) (rich x)).V p h u) ≤ levelI m.ζ x) ∧
    (∀ s, (choice m (few w) (rich x)).Moves s →
      m.β * ∑ h, (if aliveAt Option.isNone newborn h s = true then 0 else few w h) <
        C * m.ξ * (lowOf m.ξ (levelI m.ζ x) *
          ∑ h, if aliveAt Option.isNone newborn h s = true then few w h else 0)) ∧
    ∃ p p', (choice m (few w) (rich x)).FitsActual (choice_ok _ _ _)
        (aliveAt Option.isNone newborn) (fun _ => 1) p ∧
      (choice m (few w) (rich x)).FitsActual (choice_ok _ _ _)
        (aliveAt Option.isNone newborn) (fun _ => 1) p' ∧ p start ≠ p' start := by
  obtain ⟨s, hs⟩ : ∃ s, s = min 1 ((C - 4) / 8) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ lt_min one_pos (by linarith)
  have hs1 : s ≤ 1 := hs ▸ min_le_left _ _
  have hsC : 4 * (1 + s) < C := by
    have := hs ▸ min_le_right 1 ((C - 4) / 8)
    linarith
  let m : MetricPar :=
    { ζ := 1, ξ := 1, η := 1, β := 8 * (1 + s) / s, p₀ := 0, ωH := 1, ωr := 1 }
  obtain ⟨w, hw⟩ : ∃ w, w = s ^ 2 / 16 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = 4 / s := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ by positivity
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ hs0]
    linarith
  have hω : ∀ h, 0 < few w h := fun h => by cases h <;> simp [few, hw0]
  have hv : ∀ a h, 1 ≤ rich x a h := fun a h => by
    cases h with
    | none => exact hx1
    | some b =>
      show 1 ≤ if b = a then x else 1
      split_ifs
      exacts [hx1, le_rfl]
  have hv' : ∀ a h, rich x a h ≤ x := fun a h => by
    cases h with
    | none => exact le_rfl
    | some b =>
      show (if b = a then x else 1) ≤ x
      split_ifs
      exacts [le_rfl, hx1]
  have hS : (choice m (few w) (rich x)).Sound :=
    choice_sound (m := m) le_rfl one_pos one_pos hω hv
  have low : ∀ y : ℝ, 0 < y → lowOf 1 (levelI 1 y) = y⁻¹ := fun y hy => by
    rw [lowOf, levelI, one_div_one, one_mul, one_mul, Real.rpow_neg zero_le_two,
      Real.rpow_logb two_pos (by norm_num) hy]
  have lx : lowOf 1 (levelI 1 x) = s / 4 := by
    rw [low x (by linarith), hx, inv_div]
  have l1 : lowOf 1 (levelI 1 1) = 1 := by rw [low 1 one_pos, inv_one]
  have hO : Only {some true, some false} (few w) (rich x) Option.isNone newborn :=
    { pos := hω
      same := fun h hh a a' => by
        rcases h with _ | _ | _
        · exact ⟨rfl, rfl⟩
        · exact absurd (by simp) hh
        · exact absurd (by simp) hh
      other := ⟨none, rfl, fun _ => rfl⟩ }
  -- the lack after each choice, if the chance of the choice `b` is `y`
  have L : ∀ b y, lackAt 1 1 (few w) (rich x) Option.isNone newborn (coin b y) b =
        s / 4 + w * (y * (s / 4) + (1 - y)) ∧
      lackAt 1 1 (few w) (rich x) Option.isNone newborn (coin b y) (!b) =
        s / 4 + w * (y + (1 - y) * (s / 4)) := fun b y => by
    constructor <;> cases b <;>
      simp [lackAt, Fintype.sum_option, counts, coin, newborn, few, rich, lx, l1] <;> ring
  have fit : ∀ b, ∃ p, (choice m (few w) (rich x)).FitsActual (choice_ok _ _ _)
      (aliveAt Option.isNone newborn) (fun _ => 1) p ∧ 1 / 2 + s / 16 ≤ p start b := fun b => by
    refine actual_beyond (c := some) hO hv one_pos one_pos one_pos le_rfl one_pos one_pos b
      (by linarith) (by linarith) ?_
    show (lackAt 1 1 (few w) (rich x) Option.isNone newborn (coin b (1 / 2 + s / 16)) b /
      lackAt 1 1 (few w) (rich x) Option.isNone newborn (coin b (1 / 2 + s / 16)) (!b)) ^
        (8 * (1 + s) / s / 1) ≤ _
    have hD : 0 < w * (1 - s / 4) := mul_pos hw0 (by linarith)
    have e1 : s / 4 + w * ((1 / 2 + s / 16) * (s / 4) + (1 - (1 / 2 + s / 16))) =
        s / 4 + w * (1 + s / 4) / 2 - w * (1 - s / 4) * (s / 16) := by ring
    have e2 : s / 4 + w * (1 / 2 + s / 16 + (1 - (1 / 2 + s / 16)) * (s / 4)) =
        s / 4 + w * (1 + s / 4) / 2 + w * (1 - s / 4) * (s / 16) := by ring
    rw [(L b _).1, (L b _).2, e1, e2, div_one]
    refine pow_le_odds (by positivity) hD (by positivity) (by linarith) (by positivity) ?_ ?_
    · have h1 : w * (1 - s / 4) * (s / 16) ≤ w * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hw0.le) (by linarith) (by linarith)
          (by linarith)
      have h2 : w ≤ s / 16 := by rw [hw]; nlinarith
      nlinarith [mul_pos hw0 hs0]
    · have h1 : 8 * (1 + s) / s * (w * (1 - s / 4)) * (1 / 2 - s / 16) -
          (s / 4 + w * (1 + s / 4) / 2 + w * (1 - s / 4) * (s / 16)) =
          s ^ 2 / 4 * (1 / 2 - 25 * s / 64 + 9 * s ^ 2 / 256) := by
        rw [hw]
        field_simp
        ring
      have h2 : 0 < s ^ 2 / 4 * (1 / 2 - 25 * s / 64 + 9 * s ^ 2 / 256) :=
        mul_pos (by positivity) (by nlinarith [sq_nonneg s])
      linarith
  refine ⟨m, w, x, hS, one_pos, one_pos, by show 0 < 8 * (1 + s) / s; positivity, ?_, ?_, ?_⟩
  · intro p hp h u
    exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two
      (zero_lt_one.trans_le (one_le_V (choice_ok _ _ _) hS hp h u))
      (choice_V_le hS hx1 hv' p h u)) (by norm_num)
  · rintro (_ | ⟨⟨_, _ | a⟩, up⟩) hu
    · exact absurd hu.2 (by simp [atEdge])
    · show 8 * (1 + s) / s * _ < C * 1 * (lowOf 1 (levelI 1 x) * _)
      rw [lx]
      simp only [Fintype.sum_option, Fintype.sum_bool, aliveAt, few, Option.isNone]
      have h1 : 8 * (1 + s) / s * (0 + (w + w)) = s * (1 + s) := by
        rw [hw]
        field_simp
        ring
      have h2 : s * (1 + s) < C * (s / 4) := by nlinarith
      simp only [ite_true, Bool.false_eq_true, ite_false, zero_add, add_zero, mul_one] at h1 ⊢
      rw [h1]
      exact h2
    · exact absurd hu.2 (by simp [atEdge, choice])
  · obtain ⟨p, hp, h1⟩ := fit true
    obtain ⟨p', hp', h2⟩ := fit false
    refine ⟨p, p', hp, hp', fun e => ?_⟩
    have h3 := (fits_law hp').2
    rw [← e] at h2 h3
    linarith

end OpenHier

end SafeAgents
