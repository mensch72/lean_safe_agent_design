import SafeAgents.Power.Axioms.BasesMin
import Trial.Rules.ConstrainedDecline
import Trial.Rules.ReferenceWholeVersions

/-!
# The expected decline of long-term power over a whole play (trial, for review)

`Trial/Rules/ConstrainedGuarantee.lean` bounds the expected decline of long-term power per choice.
This file adds the bounds up over a play of a whole model in which the robot follows a rule of the
family (`Follows`, `Trial/Rules/ReferenceWhole.lean`).

Let `δ = (β_A U + log N)/(β_L c)` (`Par.share`), where `U` bounds the differences of the assistance
values of two available actions and `N` the number of available actions, and let `m = L − L_crit` be
the margin.

* **The total** (`Follows.total_decline`). The mean of the long-term power after `k` choices is at
  least the present one less the expected sum, over these choices, of two losses:
  * the forced one, `max(0, L(s) − ℓ(b))`: what is lost even with the available action `b`;
  * the one that the softness allows, `δ max(r − L_crit, m_min)`, where `r` is the reference used.

  This holds for the own version, where `r = L(s)` (`Follows.own_total`), and for the soft maximum
  as the reference (`Follows.softMax_total`).
* **A geometric bound** (`Follows.own_margin`). If at every state some available action keeps the
  long-term power, and the margin is at least `m_min` everywhere, then the mean margin after `k`
  choices is at least `(1 − δ)^k` times the present one. With margins below `m_min` the same holds
  for `m + e`, where `e` is such that `m + e ≥ m_min` everywhere.
* **A probability** (`Follows.own_prob`). If moreover no margin is above `M`, the probability that the
  long-term power is above `L_crit` after `k` choices is at least `((1 − δ)^k (m + e) − e)/M`.
  With `e = 0` every margin is positive, and there is nothing to show.

For the other three versions (power only, soft mean, level) nothing is claimed here: at a single
choice point they allow an expected decline that does not vanish as `β_L` grows
(`K19_actual_verdicts`).

The state may contain the past, so `W.level` can be any function of it; the bounds do not read it.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Whole.step`, `Whole.laterMean`, `Whole.summed`.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ : Type}

/-! ### Means and expected sums over a play -/

/-- **The law of the next state under a behaviour**, when the humans behave as they do when no goal
is given.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goal labels
* `W`: the situation
* `p`: the behaviour of the robot
* `s`: the state

The result is a weighted list of states. -/
noncomputable def Whole.step (W : Whole n St Ar Ah Γ) (p : St → Ar → ℝ) (s : St) : FinDist ℝ St :=
  W.model.toRoundForm.stepLaw (W.policy p) W.model.joint s

/-- **The mean of a function of the state after `k` choices of the robot.** A play that has ended
stays where it is.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole.step`
* `W`, `p`: the situation and the behaviour
* `f`: the function of the state
* the number: `k`
* `s`: the present state

The result is the mean, a real number. -/
noncomputable def Whole.laterMean (W : Whole n St Ar Ah Γ) (p : St → Ar → ℝ) (f : St → ℝ) :
    ℕ → St → ℝ
  | 0, s => f s
  | k + 1, s => if W.model.terminal s then f s else (W.step p s).expect (W.laterMean p f k)

/-- **The expected sum of a number per choice over the next `k` choices.** Nothing is added after
the play has ended.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole.step`
* `W`, `p`: the situation and the behaviour
* `g`: the number for a choice at a state
* the number: `k`
* `s`: the present state

The result is the expected sum, a real number. -/
noncomputable def Whole.summed (W : Whole n St Ar Ah Γ) (p : St → Ar → ℝ) (g : St → ℝ) :
    ℕ → St → ℝ
  | 0, _ => 0
  | k + 1, s => if W.model.terminal s then 0 else g s + (W.step p s).expect (W.summed p g k)

/-- The law of the next state is a probability.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole.step`
* `W`, `hW`: the situation, whose model lies in the Round domain
* `p`, `hp`: the behaviour
* `s`, `hs`: a state that is not terminal

The result is `FinDist.IsProb`. -/
theorem Whole.step_isProb {W : Whole n St Ar Ah Γ} (hW : W.model.WF) {p : St → Ar → ℝ}
    (hp : W.Behaviour p) {s : St} (hs : W.model.terminal s = false) : (W.step p s).IsProb :=
  RoundModel.stepLaw_isProb hW (W.policy_adm hW hp).2 hW.joint_joint hs

/-- A mean of a function plus a constant, for a probability.

* `α`: the points
* `d`, `hd`: a weighted list, a probability
* `f`, `e`: the function and the constant

The result is `E[f + e] = E[f] + e`. -/
theorem expect_add_const {α : Type} {d : FinDist ℝ α} (hd : d.IsProb) (f : α → ℝ) (e : ℝ) :
    (d.expect fun a => f a + e) = d.expect f + e := by
  have h1 : (d.expect fun _ => e) = e := by
    have h2 := FinDist.expect_const_mul d (fun _ => (1 : ℝ)) e
    rw [← FinDist.mass_eq_expect, hd.2, mul_one] at h2
    simpa using h2
  rw [FinDist.expect_add_fun, h1]

/-- **The mean of the long-term power at the next state** is the mean, over the robot's action, of the
levels after the actions at the choice point.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole.step`
* `[DecidableEq St]`: states can be compared
* `W`, `p`, `L`: the situation, the behaviour and the object of long-term power
* `s`, `hs`: a state that is not terminal

The result is that equation. -/
theorem Whole.step_mean [DecidableEq St] (W : Whole n St Ar Ah Γ) (p : St → Ar → ℝ)
    (L : RoundLPObject ℝ) {s : St} (hs : W.model.terminal s = false) :
    (W.step p s).expect (fun s' => L.val W.model (W.policy p) W.who s') =
      meanOn (W.point L p s).menu (p s) (W.point L p s).after := by
  have e : W.policy p s = FinDist.ofFn (W.model.robotMenu s) (p s) := by simp [Whole.policy, hs]
  show ((W.policy p s).bind fun a => nextLaw W.model W.model.joint s a).expect _ = _
  rw [FinDist.expect_bind, e]
  simp only [FinDist.ofFn, FinDist.expect, List.map_map, Function.comp_def, smul_eq_mul]
  rfl

/-- **From one choice to a play.** If at every state that is not terminal the mean of `f` at the next
state is at least `f(s) − g(s)`, then its mean after `k` choices is at least `f` less the expected
sum of `g`.

* `k`: a natural number
* `s`: the state
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole.step`
* `W`, `hW`, `p`, `hp`: the situation and the behaviour
* `f`, `g`: the function of the state and the loss per choice
* `h`: the bound for one choice

The result is the bound for every number `k` of choices and every state. -/
theorem Whole.laterMean_ge {W : Whole n St Ar Ah Γ} (hW : W.model.WF) {p : St → Ar → ℝ}
    (hp : W.Behaviour p) {f g : St → ℝ}
    (h : ∀ s, W.model.terminal s = false → f s - g s ≤ (W.step p s).expect f) :
    ∀ k s, f s - W.summed p g k s ≤ W.laterMean p f k s := by
  intro k
  induction k with
  | zero => exact fun s => (sub_zero (f s)).le
  | succ k ih =>
    intro s
    cases hs : W.model.terminal s with
    | true => simp [Whole.laterMean, Whole.summed, hs]
    | false =>
      have hd := Whole.step_isProb hW hp hs
      have h1 := FinDist.domQB_expect_mono (W.step p s) hd.1 f
        (fun s' => W.laterMean p f k s' + W.summed p g k s') fun s' _ => by linarith [ih s']
      rw [FinDist.expect_add_fun] at h1
      simp only [Whole.laterMean, Whole.summed, hs, Bool.false_eq_true, ite_false]
      linarith [h s hs]

/-! ### The loss of one choice -/

/-- The share grows with the number of actions.

* `P`, `hP`: the numbers of the rule, with the right signs
* `U`: the bound of the differences of assistance values
* `k`, `N`, `h1`, `h`: two numbers of actions, `1 ≤ k ≤ N`

The result is the inequality. -/
theorem share_mono {P : Par} (hP : P.Ok) (U : ℝ) {k N : ℕ} (h1 : 0 < k) (h : k ≤ N) :
    P.share U k ≤ P.share U N :=
  div_le_div_of_nonneg_right (add_le_add_right
    (Real.log_le_log (Nat.cast_pos.2 h1) (Nat.cast_le.2 h)) _)
    (mul_pos hP.betaL_pos hP.scale_pos).le

/-- **The loss of one choice.** Let the reference that is used be at least `min(L(s), ℓ b)` for the
available action `b`. Then the mean of the long-term power at the next state is at least
`L(s) − max(0, L(s) − ℓ b) − δ max(ρ − L_crit, m_min)`, where `ρ` is an upper bound of the reference.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.step_mean`
* `P`, `hP`: the numbers of the rule, with the right signs
* `L`, `hL`: the object of long-term power, with `LPFits`
* `W`, `hW`: the situation, with its laws
* `V`: the version of the reference
* `p`, `hp`: the behaviour, which follows the version
* `s`, `hs`: a state that is not terminal
* `U`, `hU`: a bound of the differences of the assistance values there
* `N`, `hN`: a bound of the number of actions there
* `b`, `hb`: an available action
* `ρ`, `hr`: every reference that the version allows there and that gives the law `p s` is at least
  `min(L(s), ℓ b)` and at most `ρ`

The result is the bound. -/
theorem Follows.one_choice [DecidableEq St] {P : Par} (hP : P.Ok) {L : RoundLPObject ℝ}
    (hL : LPFits L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) {V : Version Ar} {p : St → Ar → ℝ}
    (hp : Follows (familyRule V P) L W p) {s : St} (hs : W.model.terminal s = false) {U : ℝ}
    (hU : ∀ a ∈ W.model.robotMenu s, ∀ b ∈ W.model.robotMenu s,
      W.assist (W.policy p) s a - W.assist (W.policy p) s b ≤ U)
    {N : ℕ} (hN : (W.model.robotMenu s).length ≤ N) {b : Ar} (hb : b ∈ W.model.robotMenu s) {ρ : ℝ}
    (hr : ∀ r, V P (W.point L p s) r → p s = P.law (W.point L p s) r →
      min (L.val W.model (W.policy p) W.who s) ((W.point L p s).after b) ≤ r ∧ r ≤ ρ) :
    L.val W.model (W.policy p) W.who s -
        (max 0 (L.val W.model (W.policy p) W.who s - (W.point L p s).after b) +
          P.share U N * max (ρ - P.crit) P.floor) ≤
      (W.step p s).expect fun s' => L.val W.model (W.policy p) W.who s' := by
  have hc : (W.point L p s).Ok :=
    hL.ok (W.policy_adm hW.wf hp.1) hW.nodup hW.ne_nil _ _ hs
  obtain ⟨r, hV, e⟩ := hp.2 s hs
  obtain ⟨h1, h2⟩ := hr r hV e
  have hn : 0 < (W.point L p s).menu.length := List.length_pos_iff.2 hc.ne_nil
  have h3 := mean_level_ge_share (c := W.point L p s) hP hc.nodup r hU hb
  rw [W.step_mean p L hs, e]
  have h4 : P.share U (W.point L p s).menu.length * max (r - P.crit) P.floor ≤
      P.share U N * max (ρ - P.crit) P.floor := by
    have hU0 : 0 ≤ U := by
      have := hU b hb b hb
      rwa [sub_self] at this
    exact mul_le_mul (share_mono hP U hn hN) (max_le_max_right _ (by linarith))
      (le_max_of_le_right hP.floor_pos.le) (share_nonneg hP hU0 N)
  have h5 : L.val W.model (W.policy p) W.who s -
      max 0 (L.val W.model (W.policy p) W.who s - (W.point L p s).after b) ≤
      min r ((W.point L p s).after b) := by
    refine le_trans (le_of_eq ?_) (le_min h1 (min_le_right _ _))
    rcases le_total (L.val W.model (W.policy p) W.who s) ((W.point L p s).after b) with h | h
    · rw [max_eq_left (by linarith), min_eq_left h, sub_zero]
    · rw [max_eq_right (by linarith), min_eq_right h]
      ring
  linarith

/-! ### The total over a play -/

/-- **The total decline over a play.** For a version whose references are never below
`min(L(s), ℓ(b s))`, where `b s` is an available action at `s`: the mean of the long-term power after
`k` choices is at least the present one less the expected sum of the forced loss and of the loss that
the softness allows.

* `k`: a natural number
* `s`: the state
* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `P`, `hP`, `L`, `hL`, `W`, `hW`, `V`, `p`, `hp`: as
  in `Follows.one_choice`
* `U`, `hU`: a bound of the differences of the assistance values, at every state
* `N`, `hN`: a bound of the number of actions, at every state
* `b`, `hb`: an available action at every state that is not terminal
* `ρ`, `hr`: at every state every reference that the version allows and that gives the law `p s` is at
  least `min(L(s), ℓ(b s))` and at most `ρ s`

The result is the bound for every number `k` of choices and every state. -/
theorem Follows.total_decline [DecidableEq St] {P : Par} (hP : P.Ok) {L : RoundLPObject ℝ}
    (hL : LPFits L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) {V : Version Ar} {p : St → Ar → ℝ}
    (hp : Follows (familyRule V P) L W p) {U : ℝ}
    (hU : ∀ s, W.model.terminal s = false → ∀ a ∈ W.model.robotMenu s, ∀ b ∈ W.model.robotMenu s,
      W.assist (W.policy p) s a - W.assist (W.policy p) s b ≤ U)
    {N : ℕ} (hN : ∀ s, W.model.terminal s = false → (W.model.robotMenu s).length ≤ N) {b : St → Ar}
    (hb : ∀ s, W.model.terminal s = false → b s ∈ W.model.robotMenu s) {ρ : St → ℝ}
    (hr : ∀ s, W.model.terminal s = false → ∀ r, V P (W.point L p s) r →
      p s = P.law (W.point L p s) r →
      min (L.val W.model (W.policy p) W.who s) ((W.point L p s).after (b s)) ≤ r ∧ r ≤ ρ s)
    (k : ℕ) (s : St) :
    L.val W.model (W.policy p) W.who s -
        W.summed p (fun s => max 0 (L.val W.model (W.policy p) W.who s -
          (W.point L p s).after (b s)) + P.share U N * max (ρ s - P.crit) P.floor) k s ≤
      W.laterMean p (fun s => L.val W.model (W.policy p) W.who s) k s :=
  Whole.laterMean_ge hW.wf hp.1 (fun s hs =>
    Follows.one_choice hP hL hW hp hs (hU s hs) (hN s hs) (hb s hs) (hr s hs)) k s

/-- **The total decline for the own version**, `r = L(s)`. This also covers its greatest and its least
solution, which follow the own version.

* `k`: a natural number
* `s`: the state
* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `P`, `hP`, `L`, `hL`, `W`, `hW`: as in
  `Follows.one_choice`
* `p`, `hp`: a behaviour that follows the own version
* `U`, `hU`, `N`, `hN`, `b`, `hb`: as in `Follows.total_decline`

The result is the bound for every number `k` of choices and every state. -/
theorem Follows.own_total [DecidableEq St] {P : Par} (hP : P.Ok) {L : RoundLPObject ℝ}
    (hL : LPFits L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) {p : St → Ar → ℝ}
    (hp : Follows (familyRule own P) L W p) {U : ℝ}
    (hU : ∀ s, W.model.terminal s = false → ∀ a ∈ W.model.robotMenu s, ∀ b ∈ W.model.robotMenu s,
      W.assist (W.policy p) s a - W.assist (W.policy p) s b ≤ U)
    {N : ℕ} (hN : ∀ s, W.model.terminal s = false → (W.model.robotMenu s).length ≤ N) {b : St → Ar}
    (hb : ∀ s, W.model.terminal s = false → b s ∈ W.model.robotMenu s) (k : ℕ) (s : St) :
    L.val W.model (W.policy p) W.who s -
        W.summed p (fun s => max 0 (L.val W.model (W.policy p) W.who s -
          (W.point L p s).after (b s)) +
          P.share U N * max (L.val W.model (W.policy p) W.who s - P.crit) P.floor) k s ≤
      W.laterMean p (fun s => L.val W.model (W.policy p) W.who s) k s :=
  Follows.total_decline hP hL hW hp hU hN hb (fun s hs r hr e => by
    have h1 : (W.point L p s).present (P.law (W.point L p s) r) = r := hr
    rw [← e, W.present_self L p hs] at h1
    exact ⟨(min_le_left _ _).trans h1.le, h1.ge⟩) k s

/-- **The total decline with the soft maximum as the reference.** The forced loss is as for the own
version; the other one reads the soft maximum of the levels after the actions instead of the present
level.

* `k`: a natural number
* `s`: the state
* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `P`, `hP`, `L`, `hL`, `W`, `hW`: as in
  `Follows.one_choice`
* `p`, `hp`: a behaviour that follows the version with the soft maximum
* `U`, `hU`, `N`, `hN`, `b`, `hb`: as in `Follows.total_decline`

The result is the bound for every number `k` of choices and every state. -/
theorem Follows.softMax_total [DecidableEq St] {P : Par} (hP : P.Ok) {L : RoundLPObject ℝ}
    (hL : LPFits L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) {p : St → Ar → ℝ}
    (hp : Follows (familyRule softMaxRef P) L W p) {U : ℝ}
    (hU : ∀ s, W.model.terminal s = false → ∀ a ∈ W.model.robotMenu s, ∀ b ∈ W.model.robotMenu s,
      W.assist (W.policy p) s a - W.assist (W.policy p) s b ≤ U)
    {N : ℕ} (hN : ∀ s, W.model.terminal s = false → (W.model.robotMenu s).length ≤ N) {b : St → Ar}
    (hb : ∀ s, W.model.terminal s = false → b s ∈ W.model.robotMenu s) (k : ℕ) (s : St) :
    L.val W.model (W.policy p) W.who s -
        W.summed p (fun s => max 0 (L.val W.model (W.policy p) W.who s -
          (W.point L p s).after (b s)) + P.share U N *
            max (softMax P.beta (W.point L p s).menu (W.point L p s).after - P.crit) P.floor) k s ≤
      W.laterMean p (fun s => L.val W.model (W.policy p) W.who s) k s :=
  Follows.total_decline hP hL hW hp hU hN hb (fun s hs r hr _ => by
    have h1 : r = softMax P.beta (W.point L p s).menu (W.point L p s).after := hr
    have h2 : b s ∈ (W.point L p s).menu := hb s hs
    exact ⟨(min_le_right _ _).trans (h1 ▸ le_softMax hP.beta_pos _ h2), h1.le⟩) k s

/-! ### A geometric bound -/

/-- **From one choice to a play, with a factor.** If a function `f ≥ 0` of the state loses in the mean
at most the share `δ` per choice, then after `k` choices its mean is at least `(1 − δ)^k f`.

* `k`: a natural number
* `s`: the state
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole.step`
* `W`, `hW`, `p`, `hp`: the situation and the behaviour
* `f`, `h0`: the function, not negative
* `δ`, `hδ0`, `hδ1`: the share, between 0 and 1
* `h`: the bound for one choice

The result is the bound for every number `k` of choices and every state. -/
theorem Whole.laterMean_geom {W : Whole n St Ar Ah Γ} (hW : W.model.WF) {p : St → Ar → ℝ}
    (hp : W.Behaviour p) {f : St → ℝ} (h0 : ∀ s, 0 ≤ f s) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (h : ∀ s, W.model.terminal s = false → (1 - δ) * f s ≤ (W.step p s).expect f) :
    ∀ k s, (1 - δ) ^ k * f s ≤ W.laterMean p f k s := by
  intro k
  induction k with
  | zero => exact fun s => by simp [Whole.laterMean]
  | succ k ih =>
    intro s
    cases hs : W.model.terminal s with
    | true =>
      simp only [Whole.laterMean, hs, ite_true]
      exact mul_le_of_le_one_left (h0 s) (pow_le_one₀ (sub_nonneg.2 hδ1) (sub_le_self _ hδ0))
    | false =>
      simp only [Whole.laterMean, hs, Bool.false_eq_true, ite_false]
      calc (1 - δ) ^ (k + 1) * f s = (1 - δ) ^ k * ((1 - δ) * f s) := by ring
        _ ≤ (1 - δ) ^ k * (W.step p s).expect f :=
            mul_le_mul_of_nonneg_left (h s hs) (pow_nonneg (sub_nonneg.2 hδ1) k)
        _ = (W.step p s).expect fun s' => (1 - δ) ^ k * f s' :=
            (FinDist.expect_const_mul _ _ _).symm
        _ ≤ (W.step p s).expect (W.laterMean p f k) :=
            FinDist.domQB_expect_mono _ (Whole.step_isProb hW hp hs).1 _ _ fun s' _ => ih s'

/-- The mean after `k` choices is monotone in the function of the state.

* `k`: a natural number
* `s`: the state
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole.step`
* `W`, `hW`, `p`, `hp`: the situation and the behaviour
* `f`, `g`, `h`: two functions, `f ≤ g` at every state

The result is the inequality for every number `k` of choices and every state. -/
theorem Whole.laterMean_mono {W : Whole n St Ar Ah Γ} (hW : W.model.WF) {p : St → Ar → ℝ}
    (hp : W.Behaviour p) {f g : St → ℝ} (h : ∀ s, f s ≤ g s) :
    ∀ k s, W.laterMean p f k s ≤ W.laterMean p g k s := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    intro s
    cases hs : W.model.terminal s with
    | true =>
      simp only [Whole.laterMean, hs, ite_true]
      exact h s
    | false =>
      simp only [Whole.laterMean, hs, Bool.false_eq_true, ite_false]
      exact FinDist.domQB_expect_mono _ (Whole.step_isProb hW hp hs).1 _ _ fun s' _ => ih s'

/-- The mean after `k` choices of `c f + e`.

* `k`: a natural number
* `s`: the state
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole.step`
* `W`, `hW`, `p`, `hp`: the situation and the behaviour
* `f`: the function of the state
* `c`, `e`: two numbers

The result is `c` times the mean of `f`, plus `e`. -/
theorem Whole.laterMean_affine {W : Whole n St Ar Ah Γ} (hW : W.model.WF) {p : St → Ar → ℝ}
    (hp : W.Behaviour p) (f : St → ℝ) (c e : ℝ) :
    ∀ k s, W.laterMean p (fun s => c * f s + e) k s = c * W.laterMean p f k s + e := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro s
    cases hs : W.model.terminal s with
    | true => simp only [Whole.laterMean, hs, ite_true]
    | false =>
      simp only [Whole.laterMean, hs, Bool.false_eq_true, ite_false]
      have e1 : W.laterMean p (fun s => c * f s + e) k = fun s => c * W.laterMean p f k s + e :=
        funext ih
      rw [e1, expect_add_const (Whole.step_isProb hW hp hs), FinDist.expect_const_mul]

/-- **The mean margin falls at most geometrically**, for the own version. Let some available action
keep the long-term power at every state, and let `δ = (β_A U + log N)/(β_L c)` be at most 1. With the
margin `m = L − L_crit` and a number `e ≥ 0` such that `m + e ≥ m_min` at every state, the mean of `m`
after `k` choices is at least `(1 − δ)^k (m + e) − e`. If the margin is at least `m_min` everywhere,
`e = 0` is allowed.

* `k`: a natural number
* `s`: the state
* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `P`, `hP`, `L`, `hL`, `W`, `hW`, `p`, `hp`, `U`,
  `hU`, `N`, `hN`, `b`, `hb`: as in `Follows.own_total`
* `hU0`: the bound `U` is not negative
* `hk`: at every state that is not terminal the action `b s` keeps the long-term power
* `e`, `he0`, `he`: the number `e`
* `hδ`: the share is at most 1

The result is the bound for every number `k` of choices and every state. -/
theorem Follows.own_margin [DecidableEq St] {P : Par} (hP : P.Ok) {L : RoundLPObject ℝ}
    (hL : LPFits L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) {p : St → Ar → ℝ}
    (hp : Follows (familyRule own P) L W p) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ s, W.model.terminal s = false → ∀ a ∈ W.model.robotMenu s, ∀ b ∈ W.model.robotMenu s,
      W.assist (W.policy p) s a - W.assist (W.policy p) s b ≤ U)
    {N : ℕ} (hN : ∀ s, W.model.terminal s = false → (W.model.robotMenu s).length ≤ N) {b : St → Ar}
    (hb : ∀ s, W.model.terminal s = false → b s ∈ W.model.robotMenu s)
    (hk : ∀ s, W.model.terminal s = false →
      L.val W.model (W.policy p) W.who s ≤ (W.point L p s).after (b s))
    {e : ℝ} (he0 : 0 ≤ e)
    (he : ∀ s, P.floor ≤ L.val W.model (W.policy p) W.who s - P.crit + e)
    (hδ : P.share U N ≤ 1) (k : ℕ) (s : St) :
    (1 - P.share U N) ^ k * (L.val W.model (W.policy p) W.who s - P.crit + e) - e ≤
      W.laterMean p (fun s => L.val W.model (W.policy p) W.who s - P.crit) k s := by
  have hf : ∀ s, 0 ≤ L.val W.model (W.policy p) W.who s - P.crit + e := fun s =>
    hP.floor_pos.le.trans (he s)
  have h1 := Whole.laterMean_geom hW.wf hp.1 hf (share_nonneg hP hU0 N) hδ (fun s hs => by
    have h2 := Follows.one_choice hP hL hW hp hs (hU s hs) (hN s hs) (hb s hs)
      (ρ := L.val W.model (W.policy p) W.who s) fun r hr e => by
        have h1 : (W.point L p s).present (P.law (W.point L p s) r) = r := hr
        rw [← e, W.present_self L p hs] at h1
        exact ⟨(min_le_left _ _).trans h1.le, h1.ge⟩
    have e1 : (fun s' => L.val W.model (W.policy p) W.who s' - P.crit + e) =
        fun s' => L.val W.model (W.policy p) W.who s' + (e - P.crit) := by
      funext s'
      ring
    rw [e1, expect_add_const (Whole.step_isProb hW.wf hp.1 hs)]
    rw [max_eq_left (by linarith [hk s hs]), zero_add] at h2
    have h3 : P.share U N * max (L.val W.model (W.policy p) W.who s - P.crit) P.floor ≤
        P.share U N * (L.val W.model (W.policy p) W.who s - P.crit + e) :=
      mul_le_mul_of_nonneg_left (max_le (by linarith) (he s)) (share_nonneg hP hU0 N)
    linarith) k s
  have h4 := Whole.laterMean_affine hW.wf hp.1
    (fun s => L.val W.model (W.policy p) W.who s - P.crit) 1 e k s
  simp only [one_mul] at h4
  rw [h4] at h1
  linarith

/-- **The probability of staying above `L_crit`**, for the own version. Under the hypotheses of
`Follows.own_margin`, if no margin is above `M`, the probability that the long-term power is above
`L_crit` after `k` choices is at least `((1 − δ)^k (m + e) − e)/M`. If a play has ended before, its
last state counts.

* `k`: a natural number
* `s`: the state
* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `P`, `hP`, `L`, `hL`, `W`, `hW`, `p`, `hp`, `U`,
  `hU0`, `hU`, `N`, `hN`, `b`, `hb`, `hk`, `e`, `he0`, `he`, `hδ`: as in `Follows.own_margin`
* `M`, `hM0`, `hM`: a positive upper bound of the margins

The result is the bound for every number `k` of choices and every state. -/
theorem Follows.own_prob [DecidableEq St] {P : Par} (hP : P.Ok) {L : RoundLPObject ℝ}
    (hL : LPFits L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) {p : St → Ar → ℝ}
    (hp : Follows (familyRule own P) L W p) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ s, W.model.terminal s = false → ∀ a ∈ W.model.robotMenu s, ∀ b ∈ W.model.robotMenu s,
      W.assist (W.policy p) s a - W.assist (W.policy p) s b ≤ U)
    {N : ℕ} (hN : ∀ s, W.model.terminal s = false → (W.model.robotMenu s).length ≤ N) {b : St → Ar}
    (hb : ∀ s, W.model.terminal s = false → b s ∈ W.model.robotMenu s)
    (hk : ∀ s, W.model.terminal s = false →
      L.val W.model (W.policy p) W.who s ≤ (W.point L p s).after (b s))
    {e : ℝ} (he0 : 0 ≤ e)
    (he : ∀ s, P.floor ≤ L.val W.model (W.policy p) W.who s - P.crit + e)
    (hδ : P.share U N ≤ 1) {M : ℝ} (hM0 : 0 < M)
    (hM : ∀ s, L.val W.model (W.policy p) W.who s - P.crit ≤ M) (k : ℕ) (s : St) :
    ((1 - P.share U N) ^ k * (L.val W.model (W.policy p) W.who s - P.crit + e) - e) / M ≤
      W.laterMean p (fun s => if P.crit < L.val W.model (W.policy p) W.who s then 1 else 0) k s := by
  have h1 := Follows.own_margin hP hL hW hp hU0 hU hN hb hk he0 he hδ k s
  have h2 := Whole.laterMean_mono hW.wf hp.1
    (f := fun s => L.val W.model (W.policy p) W.who s - P.crit)
    (g := fun s => M * (if P.crit < L.val W.model (W.policy p) W.who s then 1 else 0) + 0)
    (fun s => by
      by_cases h : P.crit < L.val W.model (W.policy p) W.who s
      · simp only [h, ite_true, mul_one, add_zero]
        exact hM s
      · simp only [h, ite_false, mul_zero, add_zero]
        linarith [not_lt.1 h]) k s
  rw [Whole.laterMean_affine hW.wf hp.1, add_zero] at h2
  rw [div_le_iff₀ hM0]
  linarith

end SafeAgents.Constrained
