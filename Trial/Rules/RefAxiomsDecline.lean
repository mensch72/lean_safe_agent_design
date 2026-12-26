import Trial.Rules.ReferenceDecline
import Trial.Rules.ReferenceStartExist

/-!
# The total decline with any reference (trial)

`Trial/Rules/ReferenceDecline.lean` bounds the total decline of long-term power in whole models for
the own version and for the soft maximum. This file has a bound for every reference. It has one more
term: how far the reference lies below the present level (or below what the action that is compared
leaves, if this is less).

* **`Whole.total_by`**: whatever the references `r s` are, the mean of the long-term power after `k`
  choices is at least the present one less the expected sum of three losses per choice:
  the forced loss `max(0, L(s) − ℓ b)`, for any available action `b`;
  **the gap of the reference** `max(0, min(L(s), ℓ b) − r s)`;
  and the loss that the softness allows, `δ max(r s − L_crit, m_min)`, which vanishes with a strong
  penalty.
* `softMean_total`: for the soft mean the gap is at most `(log N)/β` per choice.
* `powerOnly_total`: for power only the reference is the present level under the choice
  `∝ exp(β_P ℓ a)`.
* **`startRef_total`**: for the start version the gap is at most `max(0, L(s) − x)`, with `x` the
  long-term power at the start. `startRef_total_below`: so if the level never rises above `x`, then
  the only loss beside the forced one vanishes with a strong penalty.

The gap cannot be left out: at one choice by `K19_actual_verdicts` of
`Trial/Rules/ConstrainedDecline.lean` (power only, the soft mean and the level fail (K19) for the
actual level), and in a whole model with the paper's metric by
`Trial/Rules/RefAxiomsGateStays.lean`.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **The loss of one choice, whatever the reference is.** The mean of the long-term power at the
next state is at least the present one less the forced loss, the gap of the reference and the loss
that the softness allows.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.step_mean`
* `P`, `hP`: the numbers of the rule, with the right signs
* `L`, `hL`: the object of long-term power, with `LPFits`
* `W`, `hW`: the situation, with its laws
* `p`, `hp`: the behaviour
* `s`, `hs`: a state that is not terminal
* `U`, `hU`: a bound of the differences of the assistance values there
* `N`, `hN`: a bound of the number of actions there
* `b`, `hb`: an available action
* `r`, `e`: the reference there: `p s` is the law of the family at `r`

The result is the bound. -/
theorem Whole.one_choice_by [DecidableEq St] {P : Par} (hP : P.Ok) {L : RoundLPObject ℝ}
    (hL : LPFits L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) {p : St → Ar → ℝ} (hp : W.Behaviour p)
    {s : St} (hs : W.model.terminal s = false) {U : ℝ}
    (hU : ∀ a ∈ W.model.robotMenu s, ∀ b ∈ W.model.robotMenu s,
      W.assist (W.policy p) s a - W.assist (W.policy p) s b ≤ U)
    {N : ℕ} (hN : (W.model.robotMenu s).length ≤ N) {b : Ar} (hb : b ∈ W.model.robotMenu s) {r : ℝ}
    (e : p s = P.law (W.point L p s) r) :
    L.val W.model (W.policy p) W.who s -
        (max 0 (L.val W.model (W.policy p) W.who s - (W.point L p s).after b) +
          max 0 (min (L.val W.model (W.policy p) W.who s) ((W.point L p s).after b) - r) +
          P.share U N * max (r - P.crit) P.floor) ≤
      (W.step p s).expect fun s' => L.val W.model (W.policy p) W.who s' := by
  have hc : (W.point L p s).Ok :=
    hL.ok (W.policy_adm hW.wf hp) hW.nodup hW.ne_nil _ _ hs
  have hn : 0 < (W.point L p s).menu.length := List.length_pos_iff.2 hc.ne_nil
  have h3 := mean_level_ge_share (c := W.point L p s) hP hc.nodup r hU hb
  rw [W.step_mean p L hs, e]
  have h4 : P.share U (W.point L p s).menu.length * max (r - P.crit) P.floor ≤
      P.share U N * max (r - P.crit) P.floor :=
    mul_le_mul_of_nonneg_right (share_mono hP U hn hN) (le_max_of_le_right hP.floor_pos.le)
  have h5 : L.val W.model (W.policy p) W.who s -
      max 0 (L.val W.model (W.policy p) W.who s - (W.point L p s).after b) =
        min (L.val W.model (W.policy p) W.who s) ((W.point L p s).after b) := by
    rcases le_total (L.val W.model (W.policy p) W.who s) ((W.point L p s).after b) with h | h
    · rw [max_eq_left (by linarith), min_eq_left h, sub_zero]
    · rw [max_eq_right (by linarith), min_eq_right h]
      ring
  have h6 : min (L.val W.model (W.policy p) W.who s) ((W.point L p s).after b) -
      max 0 (min (L.val W.model (W.policy p) W.who s) ((W.point L p s).after b) - r) ≤
        min r ((W.point L p s).after b) := by
    refine le_min ?_ ?_
    · have := le_max_right 0
        (min (L.val W.model (W.policy p) W.who s) ((W.point L p s).after b) - r)
      linarith
    · have h7 := le_max_left 0
        (min (L.val W.model (W.policy p) W.who s) ((W.point L p s).after b) - r)
      have h8 := min_le_right (L.val W.model (W.policy p) W.who s) ((W.point L p s).after b)
      linarith
  linarith

/-- **The total decline, whatever the references are.** The mean of the long-term power after `k`
choices is at least the present one less the expected sum, over these choices, of the forced loss,
the gap of the reference and the loss that the softness allows.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `P`, `hP`, `L`, `hL`, `W`, `hW`, `p`, `hp`: as in
  `Whole.one_choice_by`
* `U`, `hU`: a bound of the differences of the assistance values, at every state
* `N`, `hN`: a bound of the number of actions, at every state
* `b`, `hb`: an available action at every state that is not terminal
* `r`, `e`: the references: at every state that is not terminal `p s` is the law of the family at
  `r s`
* `k`, `s`: the number of choices and the present state

The result is the bound. -/
theorem Whole.total_by [DecidableEq St] {P : Par} (hP : P.Ok) {L : RoundLPObject ℝ}
    (hL : LPFits L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) {p : St → Ar → ℝ} (hp : W.Behaviour p)
    {U : ℝ}
    (hU : ∀ s, W.model.terminal s = false → ∀ a ∈ W.model.robotMenu s, ∀ b ∈ W.model.robotMenu s,
      W.assist (W.policy p) s a - W.assist (W.policy p) s b ≤ U)
    {N : ℕ} (hN : ∀ s, W.model.terminal s = false → (W.model.robotMenu s).length ≤ N) {b : St → Ar}
    (hb : ∀ s, W.model.terminal s = false → b s ∈ W.model.robotMenu s) {r : St → ℝ}
    (e : ∀ s, W.model.terminal s = false → p s = P.law (W.point L p s) (r s)) (k : ℕ) (s : St) :
    L.val W.model (W.policy p) W.who s -
        W.summed p (fun s => max 0 (L.val W.model (W.policy p) W.who s -
            (W.point L p s).after (b s)) +
          max 0 (min (L.val W.model (W.policy p) W.who s) ((W.point L p s).after (b s)) - r s) +
          P.share U N * max (r s - P.crit) P.floor) k s ≤
      W.laterMean p (fun s => L.val W.model (W.policy p) W.who s) k s :=
  Whole.laterMean_ge hW.wf hp (fun s hs => Whole.one_choice_by hP hL hW hp hs (hU s hs) (hN s hs)
    (hb s hs) (e s hs)) k s

/-- **The total decline with the soft mean as the reference**: the gap of the reference is at most
`(log N)/β` per choice.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `P`, `hP`, `L`, `hL`, `W`, `hW`: as in
  `Whole.one_choice_by`
* `p`, `hp`: a behaviour that follows the version with the soft mean
* `U`, `hU`, `N`, `hN`, `b`, `hb`, `k`, `s`: as in `Whole.total_by`

The result is the bound. -/
theorem softMean_total [DecidableEq St] {P : Par} (hP : P.Ok) {L : RoundLPObject ℝ}
    (hL : LPFits L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) {p : St → Ar → ℝ}
    (hp : Follows (familyRule softMeanRef P) L W p) {U : ℝ}
    (hU : ∀ s, W.model.terminal s = false → ∀ a ∈ W.model.robotMenu s, ∀ b ∈ W.model.robotMenu s,
      W.assist (W.policy p) s a - W.assist (W.policy p) s b ≤ U)
    {N : ℕ} (hN : ∀ s, W.model.terminal s = false → (W.model.robotMenu s).length ≤ N) {b : St → Ar}
    (hb : ∀ s, W.model.terminal s = false → b s ∈ W.model.robotMenu s) (k : ℕ) (s : St) :
    L.val W.model (W.policy p) W.who s -
        W.summed p (fun s => max 0 (L.val W.model (W.policy p) W.who s -
            (W.point L p s).after (b s)) + Real.log N / P.beta +
          P.share U N * max (softMean P.beta (W.point L p s).menu (W.point L p s).after - P.crit)
            P.floor) k s ≤
      W.laterMean p (fun s => L.val W.model (W.policy p) W.who s) k s := by
  refine Whole.laterMean_ge hW.wf hp.1 (fun s hs => ?_) k s
  obtain ⟨r, hr, e⟩ := hp.2 s hs
  have hr' : r = softMean P.beta (W.point L p s).menu (W.point L p s).after := hr
  have hc : (W.point L p s).Ok :=
    hL.ok (W.policy_adm hW.wf hp.1) hW.nodup hW.ne_nil _ _ hs
  have h := Whole.one_choice_by hP hL hW hp.1 hs (hU s hs) (hN s hs) (hb s hs) (r := r) e
  have hb' : b s ∈ (W.point L p s).menu := hb s hs
  have h1 := le_softMax hP.beta_pos (W.point L p s).after hb'
  have hn : (0 : ℝ) < (W.point L p s).menu.length :=
    Nat.cast_pos.2 (List.length_pos_iff.2 hc.ne_nil)
  have hN' : ((W.point L p s).menu.length : ℝ) ≤ N := Nat.cast_le.2 (hN s hs)
  have h2 : Real.log (W.point L p s).menu.length / P.beta ≤ Real.log N / P.beta :=
    div_le_div_of_nonneg_right (Real.log_le_log hn hN') hP.beta_pos.le
  have hN1 : 0 ≤ Real.log N / P.beta :=
    div_nonneg (Real.log_natCast_nonneg _) hP.beta_pos.le
  have h3 : max 0 (min (L.val W.model (W.policy p) W.who s) ((W.point L p s).after (b s)) - r) ≤
      Real.log N / P.beta := by
    refine max_le hN1 ?_
    rw [hr', softMean_eq _ hc.ne_nil]
    have := min_le_right (L.val W.model (W.policy p) W.who s) ((W.point L p s).after (b s))
    linarith
  rw [← hr']
  linarith

/-- **The total decline with power only as the reference**: the reference is the present level under
the choice `∝ exp(β_P ℓ a)`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `P`, `hP`, `L`, `hL`, `W`, `hW`: as in
  `Whole.one_choice_by`
* `p`, `hp`: a behaviour that follows the power only version
* `U`, `hU`, `N`, `hN`, `b`, `hb`, `k`, `s`: as in `Whole.total_by`

The result is the bound. -/
theorem powerOnly_total [DecidableEq St] {P : Par} (hP : P.Ok) {L : RoundLPObject ℝ}
    (hL : LPFits L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) {p : St → Ar → ℝ}
    (hp : Follows (familyRule powerOnly P) L W p) {U : ℝ}
    (hU : ∀ s, W.model.terminal s = false → ∀ a ∈ W.model.robotMenu s, ∀ b ∈ W.model.robotMenu s,
      W.assist (W.policy p) s a - W.assist (W.policy p) s b ≤ U)
    {N : ℕ} (hN : ∀ s, W.model.terminal s = false → (W.model.robotMenu s).length ≤ N) {b : St → Ar}
    (hb : ∀ s, W.model.terminal s = false → b s ∈ W.model.robotMenu s) (k : ℕ) (s : St) :
    L.val W.model (W.policy p) W.who s -
        W.summed p (fun s => max 0 (L.val W.model (W.policy p) W.who s -
            (W.point L p s).after (b s)) +
          max 0 (min (L.val W.model (W.policy p) W.who s) ((W.point L p s).after (b s)) -
            (W.point L p s).present (powerChoice P (W.point L p s))) +
          P.share U N * max ((W.point L p s).present (powerChoice P (W.point L p s)) - P.crit)
            P.floor) k s ≤
      W.laterMean p (fun s => L.val W.model (W.policy p) W.who s) k s :=
  Whole.total_by hP hL hW hp.1 hU hN hb (fun s hs => by
    obtain ⟨r, hr, e⟩ := hp.2 s hs
    have hr' : r = (W.point L p s).present (powerChoice P (W.point L p s)) := hr
    rw [← hr']
    exact e) k s

/-- **The total decline with the start value as the reference**: the gap of the reference is at most
the height of the present level above the start value.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `P`, `hP`, `L`, `hL`, `W`, `hW`: as in
  `Whole.one_choice_by`
* `s₀`: the start state
* `p`, `x`, `hp`: the behaviour and the long-term power at the start, which solve `startRef`
* `U`, `hU`, `N`, `hN`, `b`, `hb`, `k`, `s`: as in `Whole.total_by`

The result is the bound. -/
theorem startRef_total [DecidableEq St] {P : Par} (hP : P.Ok) {L : RoundLPObject ℝ}
    (hL : LPFits L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) {s₀ : St} {p : St → Ar → ℝ} {x : ℝ}
    (hp : startRef P L W s₀ p x) {U : ℝ}
    (hU : ∀ s, W.model.terminal s = false → ∀ a ∈ W.model.robotMenu s, ∀ b ∈ W.model.robotMenu s,
      W.assist (W.policy p) s a - W.assist (W.policy p) s b ≤ U)
    {N : ℕ} (hN : ∀ s, W.model.terminal s = false → (W.model.robotMenu s).length ≤ N) {b : St → Ar}
    (hb : ∀ s, W.model.terminal s = false → b s ∈ W.model.robotMenu s) (k : ℕ) (s : St) :
    L.val W.model (W.policy p) W.who s -
        W.summed p (fun s => max 0 (L.val W.model (W.policy p) W.who s -
            (W.point L p s).after (b s)) + max 0 (L.val W.model (W.policy p) W.who s - x) +
          P.share U N * max (x - P.crit) P.floor) k s ≤
      W.laterMean p (fun s => L.val W.model (W.policy p) W.who s) k s := by
  have hB : W.Behaviour p := hp.1.1
  refine Whole.laterMean_ge hW.wf hB (fun s hs => ?_) k s
  have e : p s = P.law (W.point L p s) x := (startRef_state hp hs).2
  have h := Whole.one_choice_by hP hL hW hB hs (hU s hs) (hN s hs) (hb s hs) e
  have h1 : max 0 (min (L.val W.model (W.policy p) W.who s) ((W.point L p s).after (b s)) - x) ≤
      max 0 (L.val W.model (W.policy p) W.who s - x) :=
    max_le_max le_rfl (sub_le_sub_right (min_le_left _ _) x)
  linarith

/-- The expected sum of a constant over `k` choices is at most `k` times it.

* `k`: the number of choices
* `s`: a state
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole.step`
* `W`, `hW`, `p`, `hp`: the situation and the behaviour
* `g`: the number for a choice at a state
* `e`, `h0`, `h`: a number that is not negative and at least `g`, where the play has not ended

The result is the bound for every number `k` of choices and every state. -/
theorem Whole.summed_le {W : Whole n St Ar Ah Γ} (hW : W.model.WF) {p : St → Ar → ℝ}
    (hp : W.Behaviour p) {g : St → ℝ} {e : ℝ} (h0 : 0 ≤ e)
    (h : ∀ s, W.model.terminal s = false → g s ≤ e) : ∀ k s, W.summed p g k s ≤ k * e := by
  intro k
  induction k with
  | zero => exact fun s => by simp [Whole.summed]
  | succ k ih =>
    intro s
    rw [Whole.summed]
    cases ht : W.model.terminal s with
    | true =>
      rw [ite_eq_left rfl]
      positivity
    | false =>
      rw [ite_eq_right (by simp)]
      have hd := Whole.step_isProb hW hp ht
      have h1 := FinDist.domQB_expect_mono (W.step p s) hd.1 (W.summed p g k) (fun _ => 0 + k * e)
        fun s' _ => by
          rw [zero_add]
          exact ih s'
      rw [expect_add_const hd fun _ => 0] at h1
      have h3 : (W.step p s).expect (fun _ => (0 : ℝ)) = 0 := by simp [FinDist.expect]
      rw [h3, zero_add] at h1
      push_cast
      have h2 := h s ht
      linarith

/-- **The start version where the level never rises above the start value and some action always
keeps it**: after `k` choices the mean of the long-term power is at least the start value less
`k δ max(x − L_crit, m_min)`, and `δ = (β_A U + log N)/(β_L m₀)` vanishes with a strong penalty.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `P`, `hP`, `L`, `hL`, `W`, `hW`, `s₀`, `p`, `x`,
  `hp`, `U`, `hU`, `N`, `hN`, `b`, `hb`: as in `startRef_total`
* `hU0`: the bound `U` is not negative
* `hx`: at every state that is not terminal the level is at most `x`
* `hk`: there the action `b s` keeps the level
* `k`: the number of choices

The result is the bound. -/
theorem startRef_total_below [DecidableEq St] {P : Par} (hP : P.Ok) {L : RoundLPObject ℝ}
    (hL : LPFits L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) {s₀ : St} {p : St → Ar → ℝ} {x : ℝ}
    (hp : startRef P L W s₀ p x) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ s, W.model.terminal s = false → ∀ a ∈ W.model.robotMenu s, ∀ b ∈ W.model.robotMenu s,
      W.assist (W.policy p) s a - W.assist (W.policy p) s b ≤ U)
    {N : ℕ} (hN : ∀ s, W.model.terminal s = false → (W.model.robotMenu s).length ≤ N) {b : St → Ar}
    (hb : ∀ s, W.model.terminal s = false → b s ∈ W.model.robotMenu s)
    (hx : ∀ s, W.model.terminal s = false → L.val W.model (W.policy p) W.who s ≤ x)
    (hk : ∀ s, W.model.terminal s = false →
      L.val W.model (W.policy p) W.who s ≤ (W.point L p s).after (b s)) (k : ℕ) :
    x - k * (P.share U N * max (x - P.crit) P.floor) ≤
      W.laterMean p (fun s => L.val W.model (W.policy p) W.who s) k s₀ := by
  have h := startRef_total hP hL hW hp hU hN hb k s₀
  have h1 := Whole.summed_le hW.wf hp.1.1 (p := p)
    (g := fun s => max 0 (L.val W.model (W.policy p) W.who s - (W.point L p s).after (b s)) +
      max 0 (L.val W.model (W.policy p) W.who s - x) + P.share U N * max (x - P.crit) P.floor)
    (e := P.share U N * max (x - P.crit) P.floor)
    (mul_nonneg (share_nonneg hP hU0 N) (le_max_of_le_right hP.floor_pos.le)) (fun s hs => by
      show max 0 _ + max 0 _ + _ ≤ _
      rw [max_eq_left (sub_nonpos.2 (hk s hs)), max_eq_left (sub_nonpos.2 (hx s hs)), add_zero,
        zero_add]) k s₀
  have h2 : L.val W.model (W.policy p) W.who s₀ = x := hp.2
  linarith

end SafeAgents.Constrained
