import Trial.AxiomPool.ChannelsSplit

/-!
# The pool of axioms without goals: lost outcomes and noise (trial, for review)

With a probability `ε` that nobody influences, the outcome is lost, or it is replaced by a draw from
a fixed law.

| Axiom | the note's metric, for `ζ > 0` | another version |
|---|---|---|
| `AxiomLoss` | holds exactly for `ζ ≥ 1` | fails for the number of reachable outcomes |
| `AxiomLossNoGoal` | holds | fails for the number of reachable outcomes |
| `AxiomLossMean` | holds | fails for the number of reachable outcomes |
| `AxiomLossMeanBits` | fails | |
| `AxiomNoise` | holds exactly for `ζ ≥ 1` | fails for the number of reachable outcomes |
| `AxiomNoiseAny` | holds exactly for `ζ = 1` | |

* `AxiomLoss`: **a chance that the outcome is lost does not raise power.** To be lost is an outcome
  like the others; it takes over the volume of what is lost (`ε` times the volume of each outcome).
  In `AxiomLossNoGoal` it belongs to no goal, and the other outcomes keep their volumes.
* `AxiomLossMean`: **losing the outcome with probability `ε` scales power in a fixed way.** The
  reading: on one fixed scale the power is the mean of the power without a loss and of the power
  when all is lost. For the note's metric this is the scale of the count, `2^(ζ X)`.
  `AxiomLossMeanBits` asks for it on the scale of bits. `count_loss_noGoal`: if to be lost belongs
  to no goal, the count above 1 is multiplied by `(1 − ε)^ζ`.
* `AxiomNoise`: **noise from a fixed source in the last round does not raise power.** The reading:
  the noise spreads over the outcomes in proportion to their volumes. `AxiomNoiseAny` allows every
  law of the noise, also one that makes a favoured outcome surer.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `pickOne`, `lossChannel`, `noiseChannel`, the axioms.
-/

namespace SafeAgents

namespace Pool

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-! ### The scale of the count -/

/-- the scale of the count is strictly increasing.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result: `x ↦ 2^(ζ x)` is strictly increasing. -/
theorem scale_strict {ζ : ℝ} (hζ : 0 < ζ) : StrictMono fun x : ℝ => (2 : ℝ) ^ (ζ * x) :=
  fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_left h hζ)

/-- on this scale the note's metric is its count.

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`, `hM`: `0 < ζ`; `∀ (y : Ω), 0 ≤ w y`; `∀ (y : Ω), 0 ≤ t y`; `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: not negative
* `t`: the discount factors, with `ht`: not negative
* `M`: the menu, with `hM`: its laws are probability laws

The result is the equation. -/
theorem scale_note {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 ≤ w y) (ht : ∀ y, 0 ≤ t y)
    {M : Menu Ω} (hM : M.Ok) :
    (2 : ℝ) ^ (ζ * noteMenu ζ w t M) = goalCount ζ (stepGoals w t) M :=
  two_rpow_goalPower hζ.ne' (zero_lt_one.trans_le (one_le_count_of_nonneg ζ hw ht hM))

/-- two numbers whose mean has the mean of their logarithms are equal.

* `ha`, `hb`: `0 < a`; `0 < b`
* `h`: `Real.logb 2 ((a + b) / 2) = (Real.logb 2 a + Real.logb 2 b) / 2`
* `a`, `b`: the numbers, with `ha`, `hb`: positive, and `h`: the equation for the logarithms

The result is their equality. -/
theorem eq_of_log_mid {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : Real.logb 2 ((a + b) / 2) = (Real.logb 2 a + Real.logb 2 b) / 2) : a = b := by
  have h1 : Real.logb 2 (((a + b) / 2) ^ 2) = Real.logb 2 (a * b) := by
    rw [Real.logb_pow, Real.logb_mul ha.ne' hb.ne', h]
    push_cast
    ring
  have h2 : ((a + b) / 2) ^ 2 = a * b := Real.logb_injOn_pos one_lt_two
    (show 0 < ((a + b) / 2) ^ 2 by positivity)
    (show 0 < a * b by positivity) h1
  have h3 : (a - b) ^ 2 = 0 := by
    rw [show (a - b) ^ 2 = 4 * (((a + b) / 2) ^ 2 - a * b) by ring, h2, sub_self, mul_zero]
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3)

open Classical in
/-- **the choice among sure outcomes**: each option leads to an outcome of its own.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `B`: the options, which are the outcomes too: finite and not empty

The result is a menu on `B`. -/
noncomputable def pickOne (B : Type) [Fintype B] [Nonempty B] : Menu B :=
  acts fun b y => if y = b then 1 else 0

/-- the choice among sure outcomes is a menu, and reaches each outcome for sure.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `B`: the options

The result is the pair of the two properties. -/
theorem pickOne_ok (B : Type) [Fintype B] [Nonempty B] :
    (pickOne B).Ok ∧ ∀ b, (pickOne B).reach b = 1 := by
  classical
  have h : (pickOne B).Ok := fun (b : B) => by
    refine ⟨fun y => ?_, ?_⟩
    · show (0 : ℝ) ≤ if y = b then 1 else 0
      split_ifs <;> norm_num
    · show ∑ y, (if y = b then (1 : ℝ) else 0) = 1
      rw [Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)]
      simp
  exact ⟨h, fun b => reach_eq_one h ⟨b, by
    show (if b = b then (1 : ℝ) else 0) = 1
    simp⟩⟩

/-- the count of the choice among sure outcomes of volume 1 without waiting is 1 plus their number.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `ζ`: the exponent
* `B`: the options

The result is the equation. -/
theorem count_pickOne (ζ : ℝ) (B : Type) [Fintype B] [Nonempty B] :
    goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) (pickOne B) = 1 + Fintype.card B := by
  rw [count_even ζ (pickOne_ok B).1 (pickOne_ok B).2, Real.one_rpow, mul_one]

/-! ### Lost outcomes -/

open Classical in
/-- **the channel that loses the outcome** with probability `ε`.

* `Ω`: the outcomes, finitely many (implicit)
* `ε`: the probability of the loss

The result: after `y` comes `none`, the loss, with probability `ε`, and `y` with `1 − ε`. -/
noncomputable def lossChannel (ε : ℝ) : Ω → Option Ω → ℝ := fun y z =>
  z.elim ε fun x => if x = y then 1 - ε else 0

/-- a loss is a channel.

* `[Fintype Ω]`: `Ω` is finite
* `h0`, `h1`: `0 ≤ ε`; `ε ≤ 1`
* `Ω`: the outcomes, finitely many (implicit)
* `ε`: the probability of the loss, with `h0`, `h1`: between 0 and 1

The result is the property. -/
theorem loss_channel {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : IsChannel (lossChannel (Ω := Ω) ε) := by
  classical
  refine ⟨fun y z => ?_, fun y => ?_⟩
  · cases z with
    | none => exact h0
    | some x =>
      show 0 ≤ if x = y then 1 - ε else 0
      split_ifs
      exacts [sub_nonneg.2 h1, le_rfl]
  · rw [Fintype.sum_option]
    show ε + ∑ x, (if x = y then 1 - ε else 0) = 1
    rw [Finset.sum_eq_single y (fun x _ hx => by simp [hx]) (by simp)]
    simp

/-- **the count after a chance of a loss**, for any volumes and discount factors.

* `[Fintype Ω]`: `Ω` is finite
* `h0`, `h1`, `hs`, `hM`: `0 ≤ ε`; `ε ≤ 1`; `∀ (z : Option Ω), 0 ≤ s z`; `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent
* `ε`: the probability of the loss, with `h0`, `h1`: between 0 and 1
* `v`, `s`: the volumes and the discount factors of the outcomes and of the loss, with `hs`: not
  negative
* `M`: the menu, with `hM`: its laws are probability laws

The result is the equation. -/
theorem count_loss (ζ : ℝ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (v : Option Ω → ℝ) {s : Option Ω → ℝ}
    (hs : ∀ z, 0 ≤ s z) {M : Menu Ω} (hM : M.Ok) :
    goalCount ζ (stepGoals v s) (M.garble (lossChannel ε))
      = 1 + (v none ^ (1 - ζ) * (s none * ε) ^ ζ
        + ∑ x, v (some x) ^ (1 - ζ) * (s (some x) * M.reach x * (1 - ε)) ^ ζ) := by
  classical
  have hc := loss_channel (Ω := Ω) h0 h1
  have e0 : (M.garble (lossChannel ε)).reach none = ε := by
    have : ∀ i : M.Opt, (M.garble (lossChannel ε)).law i none = ε := fun i => by
      show ∑ y, M.law i y * ε = ε
      rw [← Finset.sum_mul, (hM i).2, one_mul]
    obtain ⟨i, hi⟩ := (M.garble (lossChannel ε)).exists_reach none
    rw [hi]
    exact this i
  have e1 : ∀ x, (M.garble (lossChannel ε)).reach (some x) = M.reach x * (1 - ε) := fun x => by
    have hl : ∀ i : M.Opt, (M.garble (lossChannel ε)).law i (some x) = M.law i x * (1 - ε) :=
      fun i => by
        show ∑ y, M.law i y * (if x = y then 1 - ε else 0) = _
        rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
        simp
    refine le_antisymm (Menu.reach_le fun (i : M.Opt) => ?_) ?_
    · exact (hl i).le.trans (mul_le_mul_of_nonneg_right (M.le_reach x i) (sub_nonneg.2 h1))
    · obtain ⟨i, hi⟩ := M.exists_reach x
      rw [hi, ← hl]
      exact (M.garble (lossChannel ε)).le_reach (some x) i
  rw [goalCount_step ζ v hs (hM.garble hc.1 hc.2), Fintype.sum_option, e0]
  simp only [e1, mul_assoc]

/-- **a chance that the outcome is lost does not raise power.** The reading: to be lost is an
outcome like the others, which takes over the volume of what is lost, and it does not come earlier
than the outcomes.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, their volumes `w` and discount factors `t`, the discount
factor `t₀` of the loss, its probability `ε`, and the menu `M`. The result is a proposition. -/
def AxiomLoss (X : MenuMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (t₀ ε : ℝ)
  (M : Menu Ω), (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → 0 < t₀ → (∀ y, t₀ ≤ t y) → 0 < ε →
    ε < 1 → M.Ok → X (Option Ω) (through (lossChannel ε) w) (fun z => z.elim t₀ t)
      (M.garble (lossChannel ε)) ≤ X Ω w t M

/-- the reading in which to be lost belongs to no goal (its discount factor is 0, as if it never
came), and the other outcomes keep their volumes.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, their volumes `w` and discount factors `t`, any volume
`v` of the loss, its probability `ε`, and the menu `M`. The result is a proposition. -/
def AxiomLossNoGoal (X : MenuMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (v ε : ℝ)
  (M : Menu Ω), (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → 0 < v → 0 < ε → ε < 1 → M.Ok →
    X (Option Ω) (fun z => z.elim v w) (fun z => z.elim 0 t) (M.garble (lossChannel ε)) ≤ X Ω w t M

/-- **losing the outcome with probability `ε` scales power in a fixed way.** The reading: there is
one strictly increasing scale on which power is the mean, with the weights `1 − ε` and `ε`, of the
power without a loss and of the power of one who has lost all: one sure outcome that has the volume
of all outcomes together.

* `X`: the metric

The axiom asks for the scale `φ`, and quantifies over the outcomes `Ω`, their volumes `w` and
discount factors `t`, the discount factor `t₀` of the loss, its probability `ε`, and the menu `M`.
The result is a proposition. -/
def AxiomLossMean (X : MenuMetric) : Prop := ∃ φ : ℝ → ℝ, StrictMono φ ∧ ∀ (Ω : Type) [Fintype Ω]
  (w t : Ω → ℝ) (t₀ ε : ℝ) (M : Menu Ω), (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → 0 < t₀ →
    (∀ y, t₀ ≤ t y) → 0 < ε → ε < 1 → M.Ok →
      φ (X (Option Ω) (through (lossChannel ε) w) (fun z => z.elim t₀ t) (M.garble (lossChannel ε)))
        = (1 - ε) * φ (X Ω w t M) + ε * φ (X Unit (fun _ => ∑ y, w y) (fun _ => t₀) sureUnit)

/-- the reading on the scale of bits: power itself is the mean.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, their volumes `w` and discount factors `t`, the discount
factor `t₀` of the loss, its probability `ε`, and the menu `M`. The result is a proposition. -/
def AxiomLossMeanBits (X : MenuMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (t₀ ε : ℝ)
  (M : Menu Ω), (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → 0 < t₀ → (∀ y, t₀ ≤ t y) → 0 < ε →
    ε < 1 → M.Ok →
      X (Option Ω) (through (lossChannel ε) w) (fun z => z.elim t₀ t) (M.garble (lossChannel ε))
        = (1 - ε) * X Ω w t M + ε * X Unit (fun _ => ∑ y, w y) (fun _ => t₀) sureUnit

omit [Fintype Ω'] in
/-- **the count after a chance of a loss is the mean of the two counts**, if the volumes go through
the channel.

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `h0`, `h1`, `hw`: `0 < ζ`; `0 ≤ ε`; `ε ≤ 1`; `∀ (y : Ω), 0 ≤ w y`
* `ht`, `ht₀`, `hM`: `∀ (y : Ω), 0 ≤ t y`; `0 ≤ t₀`; `M.Ok`
* `Ω`: the outcomes (implicit)
* `ζ`: the exponent, with `hζ`: positive
* `ε`: the probability of the loss, with `h0`, `h1`: between 0 and 1
* `w`: the volumes, with `hw`: not negative
* `t`: the discount factors, with `ht`: not negative
* `t₀`: the discount factor of the loss, with `ht₀`: not negative
* `M`: the menu, with `hM`: its laws are probability laws

The result is the equation. -/
theorem count_loss_mean {ζ : ℝ} (hζ : 0 < ζ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {w t : Ω → ℝ}
    (hw : ∀ y, 0 ≤ w y) (ht : ∀ y, 0 ≤ t y) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {M : Menu Ω} (hM : M.Ok) :
    goalCount ζ (stepGoals (through (lossChannel ε) w) fun z => z.elim t₀ t)
        (M.garble (lossChannel ε))
      = (1 - ε) * goalCount ζ (stepGoals w t) M
        + ε * goalCount ζ (stepGoals (fun _ => ∑ y, w y) fun _ => t₀) sureUnit := by
  classical
  have e0 : through (lossChannel ε) w none = (∑ y, w y) * ε := by
    show ∑ y, w y * ε = _
    rw [Finset.sum_mul]
  have e1 : ∀ x, through (lossChannel ε) w (some x) = w x * (1 - ε) := fun x => by
    show ∑ y, w y * (if x = y then 1 - ε else 0) = _
    rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp
  have e2 : sureUnit.reach () = 1 := reach_eq_one sureUnit_ok ⟨(), rfl⟩
  rw [count_loss ζ h0 h1 _ (fun z => by cases z; exacts [ht₀, ht _]) hM, goalCount_step ζ w ht hM,
    goalCount_step ζ _ (fun _ => ht₀) sureUnit_ok, e0]
  simp only [e1, Option.elim, Finset.univ_unique, Finset.sum_singleton]
  rw [share_term hζ h0 (Finset.sum_nonneg fun y _ => hw y) ht₀,
    show sureUnit.reach default = 1 from e2,
    mul_one, Finset.sum_congr rfl fun x _ => share_term hζ (sub_nonneg.2 h1) (hw x)
      (mul_nonneg (ht x) (Menu.reach_nonneg hM x)), ← Finset.mul_sum]
  ring

/-- **if to be lost belongs to no goal, the count above 1 is multiplied by `(1 − ε)^ζ`.**

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `h0`, `h1`, `ht`: `0 < ζ`; `0 ≤ ε`; `ε ≤ 1`; `∀ (y : Ω), 0 ≤ t y`
* `hM`: `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent, with `hζ`: positive
* `ε`: the probability of the loss, with `h0`, `h1`: between 0 and 1
* `w`: the volumes
* `t`: the discount factors, with `ht`: not negative
* `v`: the volume of the loss
* `M`: the menu, with `hM`: its laws are probability laws

The result is the equation. -/
theorem count_loss_noGoal {ζ : ℝ} (hζ : 0 < ζ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (w : Ω → ℝ)
    {t : Ω → ℝ} (ht : ∀ y, 0 ≤ t y) (v : ℝ) {M : Menu Ω} (hM : M.Ok) :
    goalCount ζ (stepGoals (fun z => z.elim v w) fun z => z.elim 0 t) (M.garble (lossChannel ε)) - 1
      = (1 - ε) ^ ζ * (goalCount ζ (stepGoals w t) M - 1) := by
  rw [count_loss ζ h0 h1 _ (fun z => by cases z; exacts [le_rfl, ht _]) hM,
    goalCount_step ζ w ht hM]
  simp only [Option.elim, zero_mul, Real.zero_rpow hζ.ne', mul_zero, zero_add, add_sub_cancel_left]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Real.mul_rpow (mul_nonneg (ht x) (Menu.reach_nonneg hM x)) (sub_nonneg.2 h1)]
  ring

/-- **a chance of a loss does not raise the note's metric exactly if `ζ ≥ 1`; if to be lost belongs
to no goal, it never does.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the pair of the two verdicts. -/
theorem loss_iff {ζ : ℝ} (hζ : 0 < ζ) :
    (AxiomLoss (noteMetric ζ) ↔ 1 ≤ ζ) ∧ AxiomLossNoGoal (noteMetric ζ) := by
  refine ⟨⟨fun H => ?_, fun h Ω _ w t t₀ ε M hw ht h0 h1 he0 he1 hM => ?_⟩,
    fun Ω _ w t v ε M hw ht hv he0 he1 hM => ?_⟩
  · have h := H Bool (fun _ => 1) (fun _ => 1) 1 (1 / 2) sureTrue (fun _ => one_pos)
      (fun _ => ⟨one_pos, le_rfl⟩) one_pos (fun _ => le_rfl) (by norm_num) (by norm_num) sureTrue_ok
    have hs : ∀ z : Option Bool, (0 : ℝ) ≤ z.elim 1 fun _ => 1 := fun z => by cases z <;> simp
    have hc := loss_channel (Ω := Bool) (ε := 1 / 2) (by norm_num) (by norm_num)
    rw [show ∀ (Ω : Type) [Fintype Ω] w t (M : Menu Ω), noteMetric ζ Ω w t M = noteMenu ζ w t M from
      fun _ _ _ _ _ => rfl, show ∀ (Ω : Type) [Fintype Ω] w t (M : Menu Ω),
        noteMetric ζ Ω w t M = noteMenu ζ w t M from fun _ _ _ _ _ => rfl,
      channels_le_iff hζ (through_nonneg hc.1 fun _ => one_pos) hs (fun _ => zero_le_one)
        (fun _ => zero_le_one) (sureTrue_ok.garble hc.1 hc.2) sureTrue_ok,
      count_loss_mean hζ (by norm_num) (by norm_num) (fun _ => zero_le_one) (fun _ => zero_le_one)
        zero_le_one sureTrue_ok, (count_luck hζ).1, goalCount_step ζ _ (fun _ => zero_le_one)
        sureUnit_ok] at h
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    rw [show sureUnit.reach default = 1 from reach_eq_one sureUnit_ok ⟨(), rfl⟩] at h
    have h2 : (2 : ℝ) ^ (1 - ζ) ≤ 1 := by
      simp at h
      norm_num at h
      linarith
    by_contra hc'
    exact absurd h2 (not_le.2 (Real.one_lt_rpow one_lt_two (by linarith [not_le.1 hc'])))
  · refine (channel_iff hζ).2 h Ω (Option Ω) _ w t _ M (loss_channel he0.le he1.le) hw ht
      (fun z => ?_) (fun y z hz => ?_) hM
    · cases z with
      | none =>
        obtain ⟨i⟩ := M.ne
        obtain ⟨y, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
          (by rw [(hM i).2]; exact one_ne_zero : ∑ y, M.law i y ≠ 0)
        exact ⟨h0, (h1 y).trans (ht y).2⟩
      | some x => exact ht x
    · cases z with
      | none => exact h1 y
      | some x =>
        have : x = y := by
          by_contra hc
          exact hz (by simp [lossChannel, hc])
        exact this ▸ le_rfl
  · have ht' : ∀ z : Option Ω, 0 ≤ z.elim 0 t := fun z => by cases z; exacts [le_rfl, (ht _).1.le]
    have hv' : ∀ z : Option Ω, 0 ≤ z.elim v w := fun z => by cases z; exacts [hv.le, (hw _).le]
    have hc := loss_channel (Ω := Ω) he0.le he1.le
    refine (channels_le_iff hζ hv' ht' (fun y => (hw y).le) (fun y => (ht y).1.le)
      (hM.garble hc.1 hc.2) hM).2 (sub_le_sub_iff_right 1 |>.1 ?_)
    rw [count_loss_noGoal hζ he0.le he1.le w (fun y => (ht y).1.le) v hM]
    exact mul_le_of_le_one_left
      (sub_nonneg.2 (one_le_count_of_nonneg ζ (fun y => (hw y).le) (fun y => (ht y).1.le) hM))
      (Real.rpow_le_one (sub_nonneg.2 he1.le) (by linarith) hζ.le)

/-- **a chance of a loss scales the note's metric in a fixed way**, for every positive `ζ`: on the
scale of the count it is the mean. On the scale of bits it is not, for any `ζ`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the pair of the two verdicts. -/
theorem note_lossMean {ζ : ℝ} (hζ : 0 < ζ) :
    AxiomLossMean (noteMetric ζ) ∧ ¬ AxiomLossMeanBits (noteMetric ζ) := by
  have hs : ∀ (Ω : Type) (t : Ω → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ y, 0 ≤ t y) →
      ∀ z : Option Ω, 0 ≤ z.elim t₀ t := fun _ _ _ h0 h z => by cases z; exacts [h0, h _]
  constructor
  · refine ⟨_, scale_strict hζ, fun Ω _ w t t₀ ε M hw ht h0 h1 he0 he1 hM => ?_⟩
    have hc := loss_channel (Ω := Ω) he0.le he1.le
    show (2 : ℝ) ^ (ζ * noteMenu ζ _ _ _) = (1 - ε) * 2 ^ (ζ * noteMenu ζ _ _ _)
      + ε * 2 ^ (ζ * noteMenu ζ _ _ _)
    rw [scale_note hζ (through_nonneg hc.1 hw) (hs Ω t t₀ h0.le fun y => (ht y).1.le)
      (hM.garble hc.1 hc.2), scale_note hζ (fun y => (hw y).le) (fun y => (ht y).1.le) hM,
      scale_note hζ (fun _ => Finset.sum_nonneg fun y _ => (hw y).le) (fun _ => h0.le) sureUnit_ok]
    exact count_loss_mean hζ he0.le he1.le (fun y => (hw y).le) (fun y => (ht y).1.le) h0.le hM
  · intro H
    have h := H Bool (fun _ => 1) (fun _ => 1) 1 (1 / 2) (pickOne Bool) (fun _ => one_pos)
      (fun _ => ⟨one_pos, le_rfl⟩) one_pos (fun _ => le_rfl) (by norm_num) (by norm_num)
      (pickOne_ok Bool).1
    change 1 / ζ * Real.logb 2 (goalCount ζ _ _) = (1 - 1 / 2) * (1 / ζ * Real.logb 2
      (goalCount ζ _ _)) + 1 / 2 * (1 / ζ * Real.logb 2 (goalCount ζ _ _)) at h
    rw [count_loss_mean hζ (by norm_num) (by norm_num) (fun _ => zero_le_one) (fun _ => zero_le_one)
      zero_le_one (pickOne_ok Bool).1, count_pickOne, goalCount_step ζ _ (fun _ => zero_le_one)
      sureUnit_ok] at h
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    rw [show sureUnit.reach default = 1 from reach_eq_one sureUnit_ok ⟨(), rfl⟩] at h
    set V : ℝ := 1 + (∑ _ : Bool, (1 : ℝ)) ^ (1 - ζ) * (1 * 1) ^ ζ with hV
    have hV' : V = 1 + 2 ^ (1 - ζ) := by rw [hV]; simp
    have h3 : (2 : ℝ) ^ (1 - ζ) < 2 := by
      have := Real.rpow_lt_rpow_of_exponent_lt (one_lt_two (α := ℝ)) (show 1 - ζ < 1 by linarith)
      rwa [Real.rpow_one] at this
    have hp : 0 < V := by rw [hV']; positivity
    have e := eq_of_log_mid (a := 1 + (Fintype.card Bool : ℝ)) (b := V) (by positivity) hp (by
      have hz : 1 / ζ ≠ 0 := by positivity
      refine mul_left_cancel₀ hz ?_
      rw [show (1 + (Fintype.card Bool : ℝ) + V) / 2
        = (1 - 1 / 2) * (1 + (Fintype.card Bool : ℝ)) + 1 / 2 * V by ring, h]
      ring)
    rw [hV', Fintype.card_bool] at e
    push_cast at e
    linarith

/-- **the number of reachable outcomes rises with a chance of a loss**, and in a way that does not
depend on the chance. It fails the axioms on losses.

The result is the triple of the negations. -/
theorem not_reach_loss : ¬ AxiomLoss reachMetric ∧ ¬ AxiomLossNoGoal reachMetric ∧
    ¬ AxiomLossMean reachMetric := by
  classical
  have hr : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (coinMenu.garble (lossChannel ε)).reachable = Finset.univ := fun ε h0 h1 => by
    ext z
    rw [Menu.reachable, Finset.mem_filter_univ]
    simp only [Finset.mem_univ, iff_true]
    have hz : 0 < (coinMenu.garble (lossChannel ε)).law () z := by
      show 0 < ∑ y : Bool, (1 / 2 : ℝ) * lossChannel ε y z
      rw [← Finset.mul_sum]
      refine mul_pos (by norm_num) (Finset.sum_pos' (fun y _ =>
        (loss_channel h0.le h1.le).1 y z) ?_)
      cases z with
      | none => exact ⟨true, Finset.mem_univ _, h0⟩
      | some x => exact ⟨x, Finset.mem_univ _, by simp [lossChannel, h1]⟩
    exact hz.trans_le ((coinMenu.garble (lossChannel ε)).le_reach z ())
  have h3 : ∀ (ε : ℝ) (w t : Option Bool → ℝ), 0 < ε → ε < 1 →
      reachMetric (Option Bool) w t (coinMenu.garble (lossChannel ε)) = Real.logb 2 3 :=
    fun ε w t h0 h1 => by
      show Real.logb 2 (coinMenu.garble (lossChannel ε)).reachable.card = _
      rw [hr ε h0 h1, Finset.card_univ, Fintype.card_option, Fintype.card_bool]
      norm_num
  have hlt : (1 : ℝ) < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two (by norm_num)]
    norm_num
  refine ⟨fun H => ?_, fun H => ?_, fun ⟨φ, hφ, H⟩ => ?_⟩
  · have h := H Bool (fun _ => 1) (fun _ => 1) 1 (1 / 2) coinMenu (fun _ => one_pos)
      (fun _ => ⟨one_pos, le_rfl⟩) one_pos (fun _ => le_rfl) (by norm_num) (by norm_num) coinMenu_ok
    rw [h3 _ _ _ (by norm_num) (by norm_num), (reachMetric_coin_sure _ _).1] at h
    linarith
  · have h := H Bool (fun _ => 1) (fun _ => 1) 1 (1 / 2) coinMenu (fun _ => one_pos)
      (fun _ => ⟨one_pos, le_rfl⟩) one_pos (by norm_num) (by norm_num) coinMenu_ok
    rw [h3 _ _ _ (by norm_num) (by norm_num), (reachMetric_coin_sure _ _).1] at h
    linarith
  · have h := fun ε h0 h1 => H Bool (fun _ => 1) (fun _ => 1) 1 ε coinMenu (fun _ => one_pos)
      (fun _ => ⟨one_pos, le_rfl⟩) one_pos (fun _ => le_rfl) h0 h1 coinMenu_ok
    have h1 := h (1 / 2) (by norm_num) (by norm_num)
    have h2 := h (1 / 4) (by norm_num) (by norm_num)
    rw [h3 _ _ _ (by norm_num) (by norm_num), (reachMetric_coin_sure _ _).1] at h1 h2
    have h4 : reachMetric Unit (fun _ => ∑ _ : Bool, (1 : ℝ)) (fun _ => 1) sureUnit < 1 := by
      have : sureUnit.reachable.card ≤ 1 := by
        simpa using Finset.card_le_univ sureUnit.reachable
      show Real.logb 2 sureUnit.reachable.card < 1
      interval_cases sureUnit.reachable.card <;> simp
    have := hφ h4
    linarith

/-! ### Noise from a fixed source -/

open Classical in
/-- **the channel of noise from a fixed source**: with probability `ε` the outcome is replaced by a
draw from the law `ν`.

* `Ω`: the outcomes, finitely many (implicit)
* `ε`: the probability of the noise
* `ν`: the law of the noise

The result is the chance of `z` after `y`. -/
noncomputable def noiseChannel (ε : ℝ) (ν : Ω → ℝ) : Ω → Ω → ℝ := fun y z =>
  (1 - ε) * (if z = y then 1 else 0) + ε * ν z

/-- noise is a channel.

* `[Fintype Ω]`: `Ω` is finite
* `h0`, `h1`, `hν`, `hν'`: `0 ≤ ε`; `ε ≤ 1`; `∀ (y : Ω), 0 ≤ ν y`; `∑ y, ν y = 1`
* `Ω`: the outcomes, finitely many (implicit)
* `ε`: the probability of the noise, with `h0`, `h1`: between 0 and 1
* `ν`: the law of the noise, with `hν`, `hν'`: it is a probability law

The result is the property. -/
theorem noise_channel {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {ν : Ω → ℝ} (hν : ∀ y, 0 ≤ ν y)
    (hν' : ∑ y, ν y = 1) : IsChannel (noiseChannel ε ν) := by
  classical
  refine ⟨fun y z => add_nonneg (mul_nonneg (sub_nonneg.2 h1) (by split_ifs <;> norm_num))
    (mul_nonneg h0 (hν z)), fun y => ?_⟩
  show ∑ z, ((1 - ε) * (if z = y then 1 else 0) + ε * ν z) = 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hν',
    Finset.sum_eq_single y (fun z _ hz => by simp [hz]) (by simp)]
  simp

omit [Fintype Ω] in
/-- noise that replaces every outcome forgets the outcome.

* `Ω`: the outcomes (implicit)
* `ν`: the law of the noise

The result is the equation. -/
theorem noise_one (ν : Ω → ℝ) : noiseChannel 1 ν = fun _ => ν := by
  funext y z
  simp [noiseChannel]

/-- **noise from a fixed source in the last round does not raise power.** The reading: the noise
spreads over the outcomes in proportion to their volumes; so the volumes stay as they are. All
outcomes come after the same time.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, their volumes `w`, the discount factor `c` of the time
until they come, the probability `ε` of the noise, and the menu `M`. The result is a proposition. -/
def AxiomNoise (X : MenuMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (c ε : ℝ)
  (M : Menu Ω), (∀ y, 0 < w y) → 0 < c → c ≤ 1 → 0 ≤ ε → ε ≤ 1 → M.Ok →
    X Ω w (fun _ => c) (M.garble (noiseChannel ε fun z => w z / ∑ y, w y)) ≤ X Ω w (fun _ => c) M

/-- the reading in which the noise can have any law.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, their volumes `w`, the discount factor `c` of the time
until they come, the probability `ε` of the noise, its law `ν`, and the menu `M`. The result is a
proposition. -/
def AxiomNoiseAny (X : MenuMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (c ε : ℝ)
  (ν : Ω → ℝ) (M : Menu Ω), (∀ y, 0 < w y) → 0 < c → c ≤ 1 → 0 ≤ ε → ε ≤ 1 → (∀ y, 0 ≤ ν y) →
    ∑ y, ν y = 1 → M.Ok →
      X Ω w (fun _ => c) (M.garble (noiseChannel ε ν)) ≤ X Ω w (fun _ => c) M

/-- **noise in proportion to the volumes does not raise the note's metric exactly if `ζ ≥ 1`; noise
of any law does not raise it exactly if `ζ = 1`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the pair of equivalences. -/
theorem noise_iff {ζ : ℝ} (hζ : 0 < ζ) :
    (AxiomNoise (noteMetric ζ) ↔ 1 ≤ ζ) ∧ (AxiomNoiseAny (noteMetric ζ) ↔ ζ = 1) := by
  classical
  have key : ∀ (Ω : Type) [Fintype Ω] (w : Ω → ℝ) (c ε : ℝ) (ν : Ω → ℝ) (M : Menu Ω), 1 ≤ ζ →
      (∀ y, 0 < w y) → 0 < c → c ≤ 1 → 0 ≤ ε → ε ≤ 1 → (∀ y, 0 ≤ ν y) → ∑ y, ν y = 1 → M.Ok →
        noteMenu ζ (through (noiseChannel ε ν) w) (fun _ => c) (M.garble (noiseChannel ε ν))
          ≤ noteMenu ζ w (fun _ => c) M := fun Ω _ w c ε ν M h hw h0 h1 he0 he1 hν hν' hM =>
    (channel_iff hζ).2 h Ω Ω _ w _ _ M (noise_channel he0 he1 hν hν') hw (fun _ => ⟨h0, h1⟩)
      (fun _ => ⟨h0, h1⟩) (fun _ _ _ => le_rfl) hM
  refine ⟨⟨fun H => ?_, fun h Ω _ w c ε M hw h0 h1 he0 he1 hM => ?_⟩, ⟨fun H => ?_, ?_⟩⟩
  · have h := H Bool (fun _ => 1) 1 1 sureTrue (fun _ => one_pos) one_pos le_rfl zero_le_one le_rfl
      sureTrue_ok
    rw [noise_one, sureTrue, single_forget (by simp)] at h
    have e : (fun _ : Bool => (1 : ℝ) / ∑ _ : Bool, 1) = fun _ => 1 / 2 := by simp
    rw [e] at h
    exact (coin_sure_iff hζ).1.1 h
  · obtain ⟨i⟩ := M.ne
    obtain ⟨y₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [(hM i).2]; exact one_ne_zero : ∑ y, M.law i y ≠ 0)
    have hW : 0 < ∑ y, w y := Finset.sum_pos (fun y _ => hw y) ⟨y₀, Finset.mem_univ _⟩
    have h2 := key Ω w c ε (fun z => w z / ∑ y, w y) M h hw h0 h1 he0 he1
      (fun y => (div_pos (hw y) hW).le) (by rw [← Finset.sum_div, div_self hW.ne']) hM
    have e : through (noiseChannel ε fun z => w z / ∑ y, w y) w = w := by
      funext z
      show ∑ y, w y * ((1 - ε) * (if z = y then 1 else 0) + ε * (w z / ∑ y, w y)) = w z
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, Finset.sum_eq_single z (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
      simp only [ite_true, mul_one]
      field_simp
      ring
    rw [e] at h2
    exact h2
  · have h2 := H Bool (fun _ => 1) 1 1 (fun _ => 1 / 2) sureTrue (fun _ => one_pos) one_pos le_rfl
      zero_le_one le_rfl (fun _ => by norm_num) (by simp) sureTrue_ok
    have h3 := H Bool (fun _ => 1) 1 1 (fun y => if y then 1 else 0) coinMenu (fun _ => one_pos)
      one_pos le_rfl zero_le_one le_rfl (fun y => by cases y <;> simp) (by simp) coinMenu_ok
    rw [noise_one, sureTrue, single_forget (by simp)] at h2
    rw [noise_one, coinMenu, single_forget (by simp)] at h3
    exact le_antisymm ((coin_sure_iff hζ).2.1 h3) ((coin_sure_iff hζ).1.1 h2)
  · rintro rfl Ω _ w c ε ν M hw h0 h1 he0 he1 hν hν' hM
    show noteMenu 1 _ _ _ ≤ noteMenu 1 _ _ _
    rw [channels_one w (through (noiseChannel ε ν) w)]
    exact key Ω w c ε ν M le_rfl hw h0 h1 he0 he1 hν hν' hM

/-- **the number of reachable outcomes rises by noise**: noise in proportion to the volumes makes
every outcome reachable.

The result is the negation of the axiom. -/
theorem not_reach_noise : ¬ AxiomNoise reachMetric := by
  intro H
  have h := H Bool (fun _ => 1) 1 1 sureTrue (fun _ => one_pos) one_pos le_rfl zero_le_one le_rfl
    sureTrue_ok
  have e : (fun _ : Bool => (1 : ℝ) / ∑ _ : Bool, 1) = fun _ => 1 / 2 := by simp
  have e2 : sureTrue.garble (fun _ _ => 1 / 2) = coinMenu := single_forget (by simp) _
  rw [noise_one, e, e2, (reachMetric_coin_sure _ _).1, (reachMetric_coin_sure _ _).2] at h
  exact absurd h (by norm_num)

end Pool

end SafeAgents
