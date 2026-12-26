import Trial.GoalFree.BitsRatio

/-!
# Power without goals, in bits: a way to draw the plan so that it stands out (trial, for review)

If the plan is drawn at random, each outcome has a chance on average, `play M p`. This file bounds
the chance that the drawn plan makes its outcome not much more likely than that, for many copies of
a situation. It uses no axiom on power. `W_i` is the law of the plan `i`, `E` Klyubin's empowerment,
and `ratioMean θ p q = ∑_y p_y (p_y / q_y)^θ` as in `BitsRatio.lean`.

* `exists_spread`: for each `τ > 0` there are a way `p` to draw the plan and `θ > 0` with
  `∑_i p_i ratioMean (−θ) (W_i) (play M p) ≤ 2^(−θ (E − τ))`.
* `copies_spread`: the same with the `n`-th power for the situation `n` times, with plans that
  ignore the earlier outcomes.
* `tail_play_le`: the bound on the chance (Markov's inequality).

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω : Type} [Fintype Ω]

/-- **a way to draw the plan under which the plan stands out by almost Klyubin's empowerment.**

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hτ`: `M.Ok`; `0 < τ`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws
* `τ`: how much less (implicit), with `hτ`: positive

The result is a law `p` on the plans and an exponent `θ > 0`, such that the mean of the power `−θ`
of the ratio to the law of the outcome is at most `2^(θ (τ − E))`, with `E` Klyubin's
empowerment. -/
theorem exists_spread {M : Menu Ω} (hM : M.Ok) {τ : ℝ} (hτ : 0 < τ) :
    ∃ p : M.Opt → ℝ, IsLaw p ∧ ∃ θ : ℝ, 0 < θ ∧
      ∑ i, p i * ratioMean (-θ) (M.law i) (play M p)
        ≤ 2 ^ (θ * (τ - klyubinEmpowerment M)) := by
  obtain ⟨p, hp, hE⟩ := exists_klyubin hM
  have hw : IsLaw fun z : M.Opt × Ω => p z.1 * M.law z.1 z.2 :=
    ⟨fun z => mul_nonneg (hp.1 _) ((hM _).1 _), by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, (hM _).2, mul_one, hp.2]⟩
  have mean : ∑ z : M.Opt × Ω, p z.1 * M.law z.1 z.2
      * -Real.logb 2 (M.law z.1 z.2 / play M p z.2) = -info M p := by
    rw [Fintype.sum_prod_type, info, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [relEnt, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  obtain ⟨θ, h0, h1⟩ := exists_moment hw
    (x := fun z => -Real.logb 2 (M.law z.1 z.2 / play M p z.2)) (m := τ - klyubinEmpowerment M)
    (by rw [mean, hE]; linarith)
  refine ⟨p, hp, θ, h0, le_trans (le_of_eq ?_) (h1 θ h0 le_rfl)⟩
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ratioMean, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_assoc]
  by_cases hz : p i * M.law i y = 0
  · rw [hz, zero_mul, zero_mul]
  · have hy := right_ne_zero_of_mul hz
    have hq : play M p y ≠ 0 := fun h => hy (play_covers hM hp.1 (left_ne_zero_of_mul hz) y h)
    have pos : 0 < M.law i y / play M p y := div_pos (lt_of_le_of_ne ((hM i).1 y) (Ne.symm hy))
      (lt_of_le_of_ne ((play_law hM hp).1 y) (Ne.symm hq))
    rw [← two_rpow_mul_logb pos, neg_mul, mul_neg]

/-- **the same for the situation `n` times**, with plans that ignore the earlier outcomes.

* `hS`, `hp`: `S.Ok`; `GoalFree.IsLaw p`
* `h`: `∑ i, p i * GoalFree.ratioMean θ (S.menu.law i) (GoalFree.play S.menu p) ≤ b`
* `S`: the situation (implicit), with `hS`: its laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law
* `θ`: the exponent (implicit)
* `b`: the bound (implicit), with `h`: it holds for the mean over the plans
* `n`: how often

The result is a menu `L` of some of the plans for the situation `n` times, with a way to draw them,
and with the bound `b^n`. -/
theorem copies_spread {S : Situation} (hS : S.Ok) {p : S.menu.Opt → ℝ} (hp : IsLaw p) {θ b : ℝ}
    (h : ∑ i, p i * ratioMean θ (S.menu.law i) (play S.menu p) ≤ b) (n : ℕ) :
    ∃ (L : Menu (copies S n).Out) (r : L.Opt → ℝ), L.Ok ∧ L.Sub (copies S n).menu ∧ IsLaw r ∧
      ∑ i, r i * ratioMean θ (L.law i) (play L r) ≤ b ^ n := by
  have mean0 : ∀ {Ω : Type} [Fintype Ω] {L : Menu Ω} {r : L.Opt → ℝ}, L.Ok → IsLaw r →
      0 ≤ ∑ i, r i * ratioMean θ (L.law i) (play L r) := fun hL hr =>
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (hr.1 i) (ratioMean_nonneg θ (hL i).1 (play_law hL hr).1)
  have b0 : 0 ≤ b := (mean0 hS.menu hp).trans h
  induction n with
  | zero =>
    refine ⟨(copies S 0).menu, fun _ => 1, (ok_copies hS 0).menu, fun i => ⟨i, rfl⟩,
      ⟨fun _ => zero_le_one, ?_⟩, ?_⟩
    · show ∑ _ : Unit, (1 : ℝ) = 1
      simp
    · show ∑ _ : Unit, (1 : ℝ) * ∑ _ : Unit, (1 : ℝ) * (1 / ∑ _ : Unit, (1 : ℝ) * 1) ^ θ ≤ b ^ 0
      simp
  | succ n ih =>
    obtain ⟨L, r, hL, hs, hr, hb⟩ := ih
    have hq := play_law hL hr
    have hq' := play_law hS.menu hp
    have e : ∀ z : (copies S n).Out × S.Out,
        play (L.prod S.menu) (fun i : L.Opt × S.menu.Opt => r i.1 * p i.2) z
          = play L r z.1 * play S.menu p z.2 := fun z => by
      refine (Fintype.sum_prod_type _).trans ?_
      rw [play, play, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
    refine ⟨L.prod S.menu, fun i : L.Opt × S.menu.Opt => r i.1 * p i.2, hL.prod hS.menu,
      fun (i : L.Opt × S.menu.Opt) => ?_, ⟨fun i => mul_nonneg (hr.1 _) (hp.1 _), ?_⟩, ?_⟩
    · obtain ⟨j, hj⟩ := hs i.1
      exact ⟨(j, fun _ => i.2), funext fun z =>
        congrArg (fun g : (copies S n).Out → ℝ => g z.1 * S.menu.law i.2 z.2) hj⟩
    · refine (Fintype.sum_prod_type _).trans ?_
      simp only [← Finset.mul_sum, hp.2, mul_one, hr.2]
    · refine le_trans (le_of_eq ?_) (mul_le_mul hb h (mean0 hS.menu hp) (pow_nonneg b0 n))
      rw [Finset.sum_mul_sum]
      refine (Fintype.sum_prod_type _).trans ?_
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      refine (congrArg (fun g => r i * p j * ratioMean θ ((L.prod S.menu).law (i, j)) g)
        (funext e)).trans ?_
      have e1 := ratioMean_prod θ (p := L.law i) (q := play L r) (p' := fun _ => S.menu.law j)
        (q' := play S.menu p) (hL i).1 hq.1 (fun _ => (hS.menu j).1) hq'.1
      rw [← Finset.sum_mul] at e1
      refine (congrArg (r i * p j * ·) e1).trans ?_
      exact mul_mul_mul_comm _ _ _ _

/-- **the chance that the drawn plan stands out little** (Markov's inequality).

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`, `hθ`, `ht`: `M.Ok`; `GoalFree.IsLaw p`; `0 < θ`; `0 < t`
* `h`: `∑ i, p i * GoalFree.ratioMean (-θ) (M.law i) (GoalFree.play M p) ≤ t ^ (-θ) * ε`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws
* `p`: the chance with which each plan is drawn (implicit), with `hp`: a probability law
* `θ`: the exponent (implicit), with `hθ`: positive
* `t`: the threshold (implicit), with `ht`: positive
* `ε`: the bound (implicit), with `h`: the mean of the power `−θ` of the ratio is at most
  `t^(−θ) ε`

The result is the inequality; the inner sum runs over the outcomes where the law of the plan is at
most `t` times the law of the outcome. -/
theorem tail_play_le {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ} (hp : IsLaw p) {θ : ℝ} (hθ : 0 < θ)
    {t ε : ℝ} (ht : 0 < t)
    (h : ∑ i, p i * ratioMean (-θ) (M.law i) (play M p) ≤ t ^ (-θ) * ε) :
    ∑ i, p i * ∑ y, (if t * play M p y < M.law i y then 0 else M.law i y) ≤ ε := by
  refine le_of_mul_le_mul_left (le_trans ?_ h) (Real.rpow_pos_of_pos ht (-θ))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  by_cases hi : p i = 0
  · rw [hi, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hp.1 i)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have q0 := (play_law hM hp).1 y
  split_ifs with hy
  · rw [mul_zero]
    exact mul_nonneg ((hM i).1 y) (Real.rpow_nonneg (div_nonneg ((hM i).1 y) q0) _)
  · rcases ((hM i).1 y).eq_or_lt with e | e
    · rw [← e, mul_zero, zero_mul]
    · have q1 : 0 < play M p y := q0.lt_of_ne fun h' =>
        e.ne' (play_covers hM hp.1 hi y h'.symm)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (div_pos e q1)
        ((div_le_iff₀ q1).2 (not_lt.1 hy)) (neg_nonpos.2 hθ.le)) e.le

end GoalFree

end SafeAgents
