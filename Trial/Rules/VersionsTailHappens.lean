import Trial.Rules.VersionsTail
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# What the rule reads and what happens in one play

`Trial/Rules/VersionsTail.lean` bounds the chance that the losses of one play exceed the average
bound. These are the losses as the rule reads them: the level that an action leads to is the mean
over the landings. What happens after the action may lie below this mean. This file says what then
holds for the losses that happen.

* `not_HappenedTail`: the same bound does not hold for them. A lottery that keeps the mean costs
  nothing; it may lower the level by 1 with probability 1/2, and `1/2 > e^(−1)`.
* **`fall_tail`**: if no landing differs from its mean by more than `d`, the level after `k` choices
  lies at least `k (C + d²/2) + t` below the present one with a chance of at most `e^(−t)`. The part
  `d²/2` per choice is the price for the lotteries (Hoeffding's lemma, `exp_mean_zero_le`).
* **`Proposal.Held.power_tail`**: so for the proposed rule in rounds. Let `β` be the strength of the
  limit for long-term power `L`, and `C = α U + log N`. Then `L` lies after `k` choices at least
  `(k (C + (β d)²/2) + t)/β` below its present value with a chance of at most `e^(−t)`.

Definitions: `HappenedTail`.
-/

namespace SafeAgents.Constrained

/-! ### The claim without a bound for the lotteries -/

/-- **A claim that is false**: what holds for the losses that the rule reads holds for the losses
that happen, too. The level is `f`. What is read is `(f(s) − E f(s'))⁺`, what happens is
`(f(s) − f(s'))⁺`; the first enters the hypothesis, the second the conclusion.

The result is a proposition; it is refuted by `not_HappenedTail`. -/
def HappenedTail : Prop := ∀ (S A : Type) (ended : S → Bool) (act : S → FinDist ℝ A)
  (next : S → A → FinDist ℝ S) (f : S → ℝ) (C t : ℝ) (k : ℕ) (s : S),
  (∀ s, ended s = false → (act s).IsProb) →
  (∀ s, ended s = false → ∀ a, (act s).Charges a → (next s a).IsProb) → 0 ≤ C →
  (∀ s, ended s = false → ((act s).expect fun a =>
    Real.exp (max 0 (f s - (next s a).expect f))) ≤ Real.exp C) →
  lossChance ended act next (fun s _ s' => max 0 (f s - f s')) k s (k * C + t) ≤ Real.exp (-t)

/-- **The claim is false.** One choice, one action: the level is 0 now, and 1 or −1 afterwards, each
with probability 1/2. The loss that is read is 0, so `C = 0` will do; the loss that happens is 1
with probability 1/2, and `1/2 > e^(−1)`.

The result is the negation. -/
theorem not_HappenedTail : ¬ HappenedTail := fun h => by
  let next : Option Bool → Unit → FinDist ℝ (Option Bool) :=
    fun _ _ => ⟨[(some true, 1 / 2), (some false, 1 / 2)]⟩
  let f : Option Bool → ℝ := fun s => match s with
    | none => 0
    | some true => 1
    | some false => -1
  have hp : (FinDist.pure () : FinDist ℝ Unit).IsProb := FinDist.isProb_pure ()
  have hn : (next none ()).IsProb := by
    refine ⟨fun q hq => ?_, ?_⟩
    · simp only [next, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> norm_num
    · simp only [next, FinDist.mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      norm_num
  have h1 := h (Option Bool) Unit Option.isSome (fun _ => FinDist.pure ()) next f 0 1 1 none
    (fun _ _ => hp) (fun _ _ _ _ => hn) le_rfl (fun s hs => by
      cases s with
      | some b => simp at hs
      | none =>
        rw [FinDist.expect_pure]
        simp [next, f, FinDist.expect])
  have h2 : lossChance (S := Option Bool) (A := Unit) Option.isSome (fun _ => FinDist.pure ()) next
      (fun s _ s' => max 0 (f s - f s')) 1 none ((1 : ℕ) * 0 + 1) = 1 / 2 := by
    simp only [lossChance, lossMean, Option.isSome_none, Bool.false_eq_true, ite_false,
      FinDist.expect_pure]
    simp only [next, f, FinDist.expect, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      smul_eq_mul]
    norm_num
  rw [h2] at h1
  exact absurd h1 (not_le.2 Real.exp_neg_one_lt_half)

/-! ### With a bound for the lotteries -/

/-- **A number with mean 0 that is at most `r` in size** has a mean of `exp` of at most `e^(r²/2)`.

* `α`: the points (implicit)
* `d`, `hd`: a probability (the first implicit)
* `g`: the number at each point (implicit)
* `h0`: its mean is 0
* `r`, `hr`, `h`: the bound of its size (the first implicit)

The result is the inequality. -/
theorem exp_mean_zero_le {α : Type} {d : FinDist ℝ α} (hd : d.IsProb) {g : α → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (h0 : d.expect g = 0) (h : ∀ a, d.Charges a → |g a| ≤ r) :
    (d.expect fun a => Real.exp (g a)) ≤ Real.exp (r ^ 2 / 2) := by
  refine le_trans ?_ (Real.cosh_le_exp_half_sq r)
  have key : ∀ a, d.Charges a → Real.exp (g a) ≤ Real.sinh r / r * g a + Real.cosh r := fun a ha =>
    by
    have hg := abs_le.1 (h a ha)
    rcases hr.eq_or_lt with rfl | hr
    · have : g a = 0 := le_antisymm hg.2 (by linarith [hg.1])
      simp [this]
    · have h1 := convexOn_exp.2 (Set.mem_univ r) (Set.mem_univ (-r))
        (show 0 ≤ (r + g a) / (2 * r) from div_nonneg (by linarith [hg.1]) (by linarith))
        (show 0 ≤ (r - g a) / (2 * r) from div_nonneg (by linarith [hg.2]) (by linarith))
        (by field_simp; ring)
      simp only [smul_eq_mul] at h1
      rw [show (r + g a) / (2 * r) * r + (r - g a) / (2 * r) * -r = g a by field_simp; ring] at h1
      refine h1.trans (le_of_eq ?_)
      rw [Real.sinh_eq, Real.cosh_eq]
      field_simp
      ring
  have h1 := FinDist.domQB_expect_mono d hd.1 _ _ key
  rwa [expect_add_const hd, FinDist.expect_const_mul, h0, mul_zero, zero_add] at h1

/-- **How far a level falls in one play.** If the mean of `exp` of the fall that is read is at most
`e^C` at each choice, and no landing differs from its mean by more than `d`, then the level is after
`k` choices at most `y` with a chance of at most `exp (y − f(s) + k (C + d²/2))`.

* `S`, `A`: the states and the actions (implicit)
* `ended`, `act`, `next`: whether the play is over, the law of the action and that of the next state
  (implicit)
* `ha`, `hn`: these laws are probabilities
* `f`: the level (implicit)
* `C`, `hC`, `h`: the bound of one choice (the first implicit)
* `d`, `hd`, `hfar`: the bound of the lotteries (the first implicit)
* `k`, `s`, `y`: the number of choices, the state and the last argument

The result is the inequality; with `y = f(s) − (k (C + d²/2) + t)` the right side is `e^(−t)`. -/
theorem fall_tail {S A : Type} {ended : S → Bool} {act : S → FinDist ℝ A}
    {next : S → A → FinDist ℝ S} (ha : ∀ s, ended s = false → (act s).IsProb)
    (hn : ∀ s, ended s = false → ∀ a, (act s).Charges a → (next s a).IsProb) {f : S → ℝ} {C d : ℝ}
    (hC : 0 ≤ C) (h : ∀ s, ended s = false → ((act s).expect fun a =>
      Real.exp (f s - (next s a).expect f)) ≤ Real.exp C) (hd : 0 ≤ d)
    (hfar : ∀ s, ended s = false → ∀ a, (act s).Charges a → ∀ s', (next s a).Charges s' →
      |(next s a).expect f - f s'| ≤ d) :
    ∀ (k : ℕ) (s : S) (y : ℝ), laterOf ended (fun s => (act s).bind (next s))
      (fun s' => if f s' ≤ y then 1 else 0) k s ≤ Real.exp (y - f s + k * (C + d ^ 2 / 2)) := by
  have hc : 0 ≤ C + d ^ 2 / 2 := by positivity
  have stop : ∀ (k : ℕ) (s : S) (y : ℝ), (if f s ≤ y then (1 : ℝ) else 0) ≤
      Real.exp (y - f s + k * (C + d ^ 2 / 2)) := fun k s y => by
    split
    · refine Real.one_le_exp ?_
      have : 0 ≤ (k : ℝ) * (C + d ^ 2 / 2) := by positivity
      linarith
    · exact (Real.exp_pos _).le
  intro k
  induction k with
  | zero => exact fun s y => stop 0 s y
  | succ k ih =>
    intro s y
    cases ho : ended s with
    | true => simpa [laterOf, ho] using stop (k + 1) s y
    | false =>
      simp only [laterOf, ho, Bool.false_eq_true, ite_false]
      rw [FinDist.expect_bind]
      -- the mean over the next state, for a fixed action
      have one : ∀ a, (act s).Charges a → ((next s a).expect
          (laterOf ended (fun s => (act s).bind (next s))
            (fun s' => if f s' ≤ y then 1 else 0) k)) ≤
          Real.exp (y - f s + k * (C + d ^ 2 / 2) + d ^ 2 / 2) *
            Real.exp (f s - (next s a).expect f) := fun a hac => by
        have hp := hn s ho a hac
        have h1 := FinDist.domQB_expect_mono _ hp.1 _ (fun s' =>
          Real.exp (y - (next s a).expect f + k * (C + d ^ 2 / 2)) *
            Real.exp ((next s a).expect f - f s')) fun s' _ => (ih s' y).trans (le_of_eq (by
              rw [← Real.exp_add]; congr 1; ring))
        rw [FinDist.expect_const_mul] at h1
        have h0 : ((next s a).expect fun s' => (next s a).expect f - f s') = 0 := by
          have h2 := expect_add_const hp (fun s' => -1 * f s') ((next s a).expect f)
          rw [FinDist.expect_const_mul] at h2
          rw [show (fun s' => (next s a).expect f - f s') =
            fun s' => -1 * f s' + (next s a).expect f from funext fun s' => by ring, h2]
          ring
        refine h1.trans ((mul_le_mul_of_nonneg_left (exp_mean_zero_le hp hd h0 fun s' hs' =>
          hfar s ho a hac s' hs') (Real.exp_pos _).le).trans (le_of_eq ?_))
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      refine (FinDist.domQB_expect_mono _ (ha s ho).1 _ _ one).trans ?_
      rw [FinDist.expect_const_mul]
      refine (mul_le_mul_of_nonneg_left (h s ho) (Real.exp_pos _).le).trans (le_of_eq ?_)
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring

namespace Proposal

variable {n : ℕ} {St Ar Ah Γ Θ : Type} {D : Proposal n St Ar Ah Γ Θ} {b : Strengths}
  {v : Versions St Ar} {p : St → Ar → ℝ}

/-- **How far long-term power falls in one play under the proposed rule.** The reference is at least
the present value, the strength `β` of the limit is the same at every reference, at every state some
action keeps everything, and no landing gives a value of `L` that differs by more than `d` from the
mean after the action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `b`, `v`, `p`: the data, the strengths, the versions and the behaviour (implicit)
* `hH`: the setting
* `U`, `hU0`, `N`, `hN1`, `h`: as in `Held.play_tail` (`U`, `N` implicit)
* `β`, `hβ0`, `hβ`: the strength for long-term power, positive (the first implicit)
* `hr`: the reference is at least the present long-term power
* `d`, `hd`, `hfar`: the bound of the lotteries (the first implicit)
* `k`, `s`, `t`: the number of choices, the start state and the excess

The result: `L` lies after `k` choices at least `(k (α U + log N + (β d)²/2) + t)/β` below its
present value with a chance of at most `e^(−t)`. -/
theorem Held.power_tail (hH : D.Held b v p) {U : ℝ} (hU0 : 0 ≤ U) {N : ℕ} (hN1 : 1 ≤ N)
    (h : ∀ s, D.model.terminal s = false → ∃ a, D.KeepsAll v (D.policy p) U N s a) {β : ℝ}
    (hβ0 : 0 < β) (hβ : ∀ r, b.power r = β)
    (hr : ∀ s, v.lp.val D.model (D.policy p) D.who s ≤ v.ref (D.policy p) s) {d : ℝ} (hd : 0 ≤ d)
    (hfar : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      ∀ s', (nextLaw D.model D.model.joint s a).Charges s' →
        |D.after (v.lp.val D.model (D.policy p) D.who) s a -
          v.lp.val D.model (D.policy p) D.who s'| ≤ d) (k : ℕ) (s : St) (t : ℝ) :
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint) (fun s' =>
      if v.lp.val D.model (D.policy p) D.who s' ≤ v.lp.val D.model (D.policy p) D.who s -
        (k * (b.alpha * U + Real.log N + (β * d) ^ 2 / 2) + t) / β then 1 else 0) k s ≤
          Real.exp (-t) := by
  set L := v.lp.val D.model (D.policy p) D.who with hL
  have hq : ∀ s, D.model.terminal s = false → (D.policy p s).IsProb := fun s hs =>
    (hH.isPolicy s).2 (hH.ok.wf.form.robotMenu_ok s hs).1
  have h1 := fall_tail (f := fun s => β * L s) (C := b.alpha * U + Real.log N) (d := β * d) hq
    (fun _ hs a ha => nextLaw_isProb hH.ok hs ((hH.isPolicy _).1 a ha))
    (add_nonneg (mul_nonneg hH.alpha hU0) (Real.log_nonneg (by exact_mod_cast hN1)))
    (fun s hs => by
      obtain ⟨a, ha⟩ := h s hs
      refine le_trans (FinDist.domQB_expect_mono _ (hq s hs).1 _ _ fun c hc => ?_)
        (hH.exp_excess_le hs ha.mem ha.assist ha.card)
      refine Real.exp_le_exp.2 ?_
      rw [FinDist.expect_const_mul]
      have hc' := (hH.isPolicy s).1 c hc
      have e1 : β * (L s - (nextLaw D.model D.model.joint s c).expect L) ≤
          b.power (v.ref (D.policy p) s) * max 0 (v.ref (D.policy p) s - D.after L s c) := by
        rw [hβ]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_max_right _ _)) hβ0.le
        exact sub_le_sub_right (hr s) _
      have e2 : D.cost b v (D.policy p) s c =
          b.aspire * max 0 (D.enough s - D.reach (D.policy p) s c)
          + b.power (v.ref (D.policy p) s) * max 0 (v.ref (D.policy p) s - D.after L s c)
          + b.steer * max 0 (D.after (v.steer (D.policy p)) s c - v.cap (D.policy p) s)
          + b.harm * v.harm (D.policy p) s c := rfl
      have e3 := mul_nonneg hH.aspire (le_max_left 0 (D.enough s - D.reach (D.policy p) s c))
      have e4 := mul_nonneg hH.steer
        (le_max_left 0 (D.after (v.steer (D.policy p)) s c - v.cap (D.policy p) s))
      have e5 := mul_nonneg hH.harm (hH.nonneg s hs c hc')
      linarith [hH.cost_kept ha]) (mul_nonneg hβ0.le hd)
    (fun s hs a ha s' hs' => by
      rw [FinDist.expect_const_mul, ← mul_sub, abs_mul, abs_of_pos hβ0]
      exact mul_le_mul_of_nonneg_left (hfar s hs a ((hH.isPolicy s).1 a ha) s' hs') hβ0.le) k s
    (β * L s - (k * (b.alpha * U + Real.log N + (β * d) ^ 2 / 2) + t))
  have e : ∀ s', (β * L s' ≤ β * L s - (k * (b.alpha * U + Real.log N + (β * d) ^ 2 / 2) + t)) ↔
      L s' ≤ L s - (k * (b.alpha * U + Real.log N + (β * d) ^ 2 / 2) + t) / β := fun s' => by
    rw [← mul_le_mul_iff_right₀ hβ0 (b := L s'), mul_sub, mul_div_cancel₀ _ hβ0.ne']
  simp only [e] at h1
  exact h1.trans (Real.exp_le_exp.2 (by linarith))

end Proposal

end SafeAgents.Constrained
