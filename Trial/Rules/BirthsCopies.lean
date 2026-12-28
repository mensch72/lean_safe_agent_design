import SafeAgents.Power.Axioms.DecisionRuleChain
import Trial.Rules.HierBirths

/-!
# A soft rule for a critical level

With a critical level the long-term lack of power has both signs, so that the soft rule of the
published note, which takes a power of it, does not apply; and a rule that reads only this number
sees nothing but its sign, if copies of all persons are to change nothing (`Births.weigh_copies`).
Here the weight `φ N x` of an action may read two numbers: the long-term lack `x` that is expected
after it, and the number `N` of persons who live now.

* **`weigh_level_iff`**: let `φ` be positive and not increase with the lack. The odds of two actions
  stay the same (i) if every person is replaced by the same number of persons with the same life,
  which multiplies `N` by `t` and all lacks by `t^r`, and (ii) if the same lack is added after both
  actions, exactly if

  `φ N x = φ N 0 · 2^(−β x / N^r)` with a number `β ≥ 0`.

* `weigh_unaffected`: no such rule but the one with `β = 0`, by which the robot does not care, keeps
  the odds also if persons are added who live now and whom the actions do not affect.
* `per_head_exactly_one`: on a hierarchy of models exactly one behaviour follows the rule with
  `−x/N^r` as the value of an action, whoever counts and whatever the level is. `per_head_copies`:
  it stays the same if every person is replaced by `t` persons with the same life.
-/

namespace SafeAgents

/-- a weight that keeps the odds if the same lack is added after all actions is exponential.

* `f`: the weight (implicit)
* `h0`: it is positive
* `hm`: it does not increase
* `h`: the odds stay

The result: `f x = f 0 · 2^(−b x)` for one number `b ≥ 0`. -/
theorem exp_of_common {f : ℝ → ℝ} (h0 : ∀ x, 0 < f x) (hm : Antitone f)
    (h : ∀ c x y, f (x + c) / f (y + c) = f x / f y) :
    ∃ b, 0 ≤ b ∧ ∀ x, f x = f 0 * (2 : ℝ) ^ (-(b * x)) := by
  obtain ⟨hb, hl⟩ := additive_monotone_linear (fun x => -Real.logb 2 (f x / f 0))
    (fun x y hxy => neg_le_neg (Real.logb_le_logb_of_le one_lt_two (div_pos (h0 y) (h0 0))
      ((div_le_div_iff_of_pos_right (h0 0)).2 (hm hxy)))) (fun x c => by
      have e : f (x + c) / f 0 = f x / f 0 * (f c / f 0) := by
        have e1 := h c x 0
        rw [zero_add] at e1
        rw [← e1, div_mul_div_cancel₀ (h0 c).ne']
      show -Real.logb 2 (f (x + c) / f 0) = _
      rw [e, Real.logb_mul (div_pos (h0 _) (h0 _)).ne' (div_pos (h0 _) (h0 _)).ne', neg_add])
  refine ⟨_, hb, fun x => ?_⟩
  rw [← hl x, neg_neg, Real.rpow_logb two_pos (by norm_num) (div_pos (h0 x) (h0 0)),
    mul_div_cancel₀ _ (h0 0).ne']

/-- **The soft rules for a critical level that copies of all persons and a common lack do not
change.**

* `φ`: the weight of an action, as a function of the number of persons who live now and of the
  long-term lack that is expected after the action (implicit)
* `r`: the exponent by which copies multiply the long-term lack
* `h0`, `hm`: for each number of persons it is positive and does not increase with the lack

The result is the equivalence of the two conditions with the formula. -/
theorem weigh_level_iff {φ : ℝ → ℝ → ℝ} (r : ℝ) (h0 : ∀ N x, 0 < N → 0 < φ N x)
    (hm : ∀ N, 0 < N → Antitone (φ N)) :
    ((∀ t N x y, 0 < t → 0 < N →
        φ (t * N) (t ^ r * x) / φ (t * N) (t ^ r * y) = φ N x / φ N y) ∧
      ∀ N c x y, 0 < N → φ N (x + c) / φ N (y + c) = φ N x / φ N y) ↔
      ∃ β, 0 ≤ β ∧ ∀ N x, 0 < N → φ N x = φ N 0 * (2 : ℝ) ^ (-(β * (x / N ^ r))) := by
  constructor
  · rintro ⟨hc, ha⟩
    have key : ∀ N, 0 < N → ∃ b, 0 ≤ b ∧ ∀ x, φ N x = φ N 0 * (2 : ℝ) ^ (-(b * x)) := fun N hN =>
      exp_of_common (fun x => h0 N x hN) (hm N hN) fun c x y => ha N c x y hN
    obtain ⟨β, hβ, h1⟩ := key 1 one_pos
    refine ⟨β, hβ, fun N x hN => ?_⟩
    obtain ⟨b, -, h2⟩ := key N hN
    have hNr := Real.rpow_pos_of_pos hN r
    have e := hc N 1 1 0 hN one_pos
    rw [mul_one, mul_one, mul_zero, h2, h1 1, mul_div_cancel_left₀ _ (h0 N 0 hN).ne',
      mul_div_cancel_left₀ _ (h0 1 0 one_pos).ne'] at e
    have e2 : b * N ^ r = β := by
      have := (Real.rpow_right_inj two_pos (by norm_num)).1 e
      linarith
    rw [h2 x, ← e2]
    congr 3
    field_simp
  · rintro ⟨β, -, h⟩
    have key : ∀ N x y, 0 < N → φ N x / φ N y = (2 : ℝ) ^ (β * ((y - x) / N ^ r)) :=
      fun N x y hN => by
        rw [h N x hN, h N y hN, mul_div_mul_left _ _ (h0 N 0 hN).ne', ← Real.rpow_sub two_pos]
        congr 1
        ring
    refine ⟨fun t N x y ht hN => ?_, fun N c x y hN => ?_⟩
    · rw [key _ _ _ (mul_pos ht hN), key _ _ _ hN, Real.mul_rpow ht.le hN.le, ← mul_sub,
        mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht r).ne']
    · rw [key _ _ _ hN, key _ _ _ hN, add_sub_add_right_eq_sub]

/-- **Copies and persons who are not affected.** If the odds of two actions also stay the same when
persons are added who live now and to whom the actions make no difference, the robot does not care.

* `φ`, `r`, `h0`: as in `weigh_level_iff` (`φ` and `r` implicit)
* `hr`: the exponent is not 0
* `β`, `h`: the number of the rule, and its formula (`β` implicit)
* `ha`: the odds stay the same if one person with the lack `z` is added

The result: `β = 0`, so the weight does not depend on the lack. -/
theorem weigh_unaffected {φ : ℝ → ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) (h0 : ∀ N x, 0 < N → 0 < φ N x)
    {β : ℝ} (h : ∀ N x, 0 < N → φ N x = φ N 0 * (2 : ℝ) ^ (-(β * (x / N ^ r))))
    (ha : ∀ N z x y, 0 < N → φ (N + 1) (x + z) / φ (N + 1) (y + z) = φ N x / φ N y) :
    β = 0 ∧ ∀ N x, 0 < N → φ N x = φ N 0 := by
  have e := ha 1 0 1 0 one_pos
  rw [add_zero, add_zero, h _ 1 (by norm_num), h 1 1 one_pos,
    mul_div_cancel_left₀ _ (h0 _ 0 (by norm_num)).ne',
    mul_div_cancel_left₀ _ (h0 1 0 one_pos).ne', Real.one_rpow] at e
  have e1 := (Real.rpow_right_inj two_pos (by norm_num)).1 e
  have hβ : β = 0 := by
    by_contra hb
    have e2 := mul_left_cancel₀ hb (neg_injective e1)
    rw [div_one, one_div, inv_eq_one] at e2
    have e3 : (1 + 1 : ℝ) ^ r = (1 + 1 : ℝ) ^ (0 : ℝ) := by rw [e2, Real.rpow_zero]
    exact hr ((Real.rpow_right_inj (by norm_num) (by norm_num)).1 e3)
  exact ⟨hβ, fun N x hN => by rw [h N x hN, hβ, zero_mul, neg_zero, Real.rpow_zero, mul_one]⟩

namespace OpenHier

open Hierarchy

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- **The value of an action per head**: less long-term lack is better, and it is divided by a power
of the number of persons who live now.

* `ι`, `St`: the models and their states (implicit)
* `r`: the exponent
* `n`: how many persons live in a situation
* `s`, `x`: the situation and the long-term lack

The result is a real. -/
noncomputable def perHead (r : ℝ) (n : Sit ι St → ℝ) (s : Sit ι St) (x : ℝ) : ℝ := -(x / n s ^ r)

/-- **On a hierarchy of models exactly one behaviour follows the soft rule for a critical level.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many players
* `hN`: the laws of the hierarchy
* `c`, `b`, `w`, `edge`: the level, how much a surplus counts, with how many persons a player
  counts, and the values at the edge, as in `countingLevel`
* `n`: how many persons live in a situation

The result is a behaviour that follows the rule, and every other one agrees with it in every
situation where the robot chooses. -/
theorem per_head_exactly_one [Fintype H] (hN : N.Ok) (c b : ℝ) (w : Sit ι St → H → Sit ι St → ℝ)
    (edge : Sit ι St → Sit ι St → ℝ) (n : Sit ι St → ℝ) :
    ∃ p, (N.countingLevel hN c b w edge).FollowsBy (perHead (N.par.η / N.par.ξ) n) p ∧
      ∀ p', (N.countingLevel hN c b w edge).FollowsBy (perHead (N.par.η / N.par.ξ) n) p' →
        ∀ s, N.Moves s → p' s = p s :=
  level_exactly_one hN c b w edge _

/-- **Copies of all persons do not change it.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many players
* `hN`, `c`, `b`, `w`, `edge`, `n`: as in `per_head_exactly_one`
* `hn`: no situation has a negative number of persons
* `t`, `ht`: the number of persons by which each one is replaced, which is positive (`t` implicit)
* `p`: a behaviour of the robot

The result: the behaviour follows the rule with the copies exactly if it does so without. -/
theorem per_head_copies [Fintype H] (hN : N.Ok) (c b : ℝ) (w : Sit ι St → H → Sit ι St → ℝ)
    (edge : Sit ι St → Sit ι St → ℝ) (n : Sit ι St → ℝ) (hn : ∀ s, 0 ≤ n s) {t : ℝ} (ht : 0 < t)
    (p : Sit ι St → Ar → ℝ) :
    (N.countingLevel hN c b (fun s h u => t * w s h u)
        fun s u => t ^ (N.par.η / N.par.ξ) * edge s u).FollowsBy
          (perHead (N.par.η / N.par.ξ) fun s => t * n s) p ↔
      (N.countingLevel hN c b w edge).FollowsBy (perHead (N.par.η / N.par.ξ) n) p := by
  have hl : ∀ p s u, (N.countingLevel hN c b (fun s h u => t * w s h u)
      fun s u => t ^ (N.par.η / N.par.ξ) * edge s u).low p s u =
        t ^ (N.par.η / N.par.ξ) * (N.countingLevel hN c b w edge).low p s u := fun p s u => by
    show Births.signedPow _ b (∑ h, t * w s h u * _) = _ * Births.signedPow _ b _
    rw [← Births.signedPow_mul _ _ ht, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun h _ => mul_assoc _ _ _)
  refine forall_congr' fun s => forall_congr' fun _ => forall_congr' fun a => ?_
  have e : (fun a => perHead (N.par.η / N.par.ξ) (fun s => t * n s) s
      ((N.countingLevel hN c b (fun s h u => t * w s h u)
        fun s u => t ^ (N.par.η / N.par.ξ) * edge s u).after p s a)) =
      fun a => perHead (N.par.η / N.par.ξ) n s
        ((N.countingLevel hN c b w edge).after p s a) := funext fun a => by
    rw [perHead, perHead, Lack.after_scale hN hl (fun _ _ => rfl), Real.mul_rpow ht.le (hn s),
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht _).ne']
  rw [e]

end OpenHier

end SafeAgents
