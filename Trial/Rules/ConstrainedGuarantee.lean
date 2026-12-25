import Trial.Rules.ConstrainedNumbers

/-!
# What the constrained rule guarantees for long-term power, at one state (trial)

The rule of `Trial/Rules/ConstrainedFamily.lean` is soft: every available action has a positive
probability, so no level of long-term power is kept for certain. This file bounds what the rule can
lose. All bounds hold at any given reference `r`, so for every version of the reference.

Notation: `ℓ a` the expected long-term power after the action `a`, `q a` its assistance value, `N`
the number of actions, `U` a bound of the differences of assistance values, `m = r − L_crit` the
margin, `B` the penalty, `w` the weight of assistance.

* **On average** (`mean_level_ge`): for every action `b`, the mean of `ℓ` under the rule is at least
  `min(r, ℓ b) − (w β_A U + log N)/B(r)`. So if some action keeps the reference, the expected decline
  is at most the last term. It is at most `δ max(m, m_min)` with `δ = (β_A U + log N)/(β_L m₀)`
  (`mean_level_ge_share`): a fixed share of the margin, wherever the margin is at least `m_min`.
* **In the band and below it** (`mean_level_ge_pull`, `mean_level_crisis`): there the mean is also at
  least `ℓ b − (w β_A U + log N)/((1 − w) β_P)`, whatever the reference is. At and below `L_crit` this
  is `ℓ b − (log N)/β_P`: the mean comes near to the best that can be reached.
* **Trades** (`trade_shortfall_le`): if an action `a` with a shortfall is at least as probable as
  an action `b` without one, then the shortfall of `a` is at most the exchange rate `w β_A / B` times
  `q a − q b`. The exchange rate is at most `κ m` with `κ = β_A max(1, m_min/h)/(β_L m₀)`
  (`rate_le_slope`), and 0 at and below `L_crit`. So a trade for `Δ` units of assistance takes at most
  the share `κ Δ` of the margin (`trade_margin`), and it does not reach `L_crit` if `κ Δ < 1`
  (`trade_stays_above`). After a sequence of such trades the margin is at least
  `m (1 − κ ∑ Δ)` (`margins_of_trades`).

The first two bounds rest on one fact on Boltzmann laws (`regret_le`): the mean difference between
the best score and the score that is drawn is at most `log N`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `meanOn`, `Par.share`, `Par.rate`, `Par.slope`.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### Means -/

/-- **The mean of `f` under the probabilities `p` on a menu**, `∑_a p a · f a`.

* `A`: the actions
* `l`: the menu
* `p`: the probabilities of the actions
* `f`: the number that is averaged

The result is a real number. -/
def meanOn (l : List A) (p f : A → ℝ) : ℝ := (l.map fun a => p a * f a).sum

/-- The sum of differences over a list is the difference of the sums.

* `A`, `l`: the type of the entries and the list
* `f`, `g`: two numbers for each entry

The result is the equality. -/
theorem sum_map_diff (l : List A) (f g : A → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- A lower bound for each number, with a remainder, gives a lower bound of the mean.

* `A`, `l`: the actions and the menu
* `p`, `hp`: probabilities on the menu
* `f`, `g`: two numbers for each action
* `x`, `B`: a number and a factor
* `h`: `x − g a ≤ B · f a` for every action of the menu

The result is `x − ∑ p a · g a ≤ B · ∑ p a · f a`. -/
theorem mean_bound {l : List A} {p : A → ℝ} (hp : p ∈ lawsOn l) {f g : A → ℝ} {x B : ℝ}
    (h : ∀ a ∈ l, x - g a ≤ B * f a) : x - meanOn l p g ≤ B * meanOn l p f := by
  obtain ⟨h0, -, h1⟩ := hp
  have e1 : x - meanOn l p g = (l.map fun a => p a * (x - g a)).sum := by
    have e : (fun a => p a * (x - g a)) = fun a => p a * x - p a * g a := funext fun a => mul_sub _ _ _
    rw [e, sum_map_diff, List.sum_map_mul_right, h1, one_mul, meanOn]
  have e2 : B * meanOn l p f = (l.map fun a => p a * (B * f a)).sum := by
    rw [meanOn, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun a _ => by ring)
  rw [e1, e2]
  exact List.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (h0 a)

/-- The largest of finitely many numbers is reached.

* `A`, `l`, `hl`: the actions and a menu that is not empty
* `f`: a number for each action

The result is an action of the menu at which `f` is largest. -/
theorem exists_best {l : List A} (hl : l ≠ []) (f : A → ℝ) : ∃ m ∈ l, ∀ a ∈ l, f a ≤ f m := by
  classical
  obtain ⟨m, hm, h⟩ := Finset.exists_max_image l.toFinset f
    ((List.toFinset_nonempty_iff l).2 hl)
  exact ⟨m, List.mem_toFinset.1 hm, fun a ha => h a (List.mem_toFinset.2 ha)⟩

/-! ### The mean loss of a Boltzmann law -/

/-- **The mean difference between the score of an action `b` and the score that is drawn is at most
`log N`**, `N` the number of actions.

* `A`: the actions
* `P`, `hP`: the numbers of the rule; the soft maximum has a positive sharpness
* `c`, `hn`: the choice point; no action is listed twice
* `r`: the reference
* `b`, `hb`: an available action

The result is `∑_a π(a) (net b − net a) ≤ log N`. -/
theorem regret_le {P : Par} (hP : 0 < P.beta) {c : ChoicePoint A} (hn : c.menu.Nodup) (r : ℝ)
    {b : A} (hb : b ∈ c.menu) :
    meanOn c.menu (P.law c r) (fun a => P.net c r b - P.net c r a) ≤ Real.log c.menu.length := by
  have hl : c.menu ≠ [] := List.ne_nil_of_mem hb
  obtain ⟨-, -, h1⟩ := law_mem hP hl hn r
  have hZ : 0 < (c.menu.map fun a => Real.exp (P.net c r a)).sum := sum_exp_pos hl _
  have hN : (0 : ℝ) < c.menu.length := Nat.cast_pos.2 (List.length_pos_iff.2 hl)
  have hbZ : P.net c r b ≤ Real.log (c.menu.map fun a => Real.exp (P.net c r a)).sum :=
    (Real.le_log_iff_exp_le hZ).2 (List.single_le_sum
      (fun x hx => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact (Real.exp_pos _).le) _
      (List.mem_map_of_mem hb))
  have key : ∀ a ∈ c.menu, P.law c r a * (P.net c r b - P.net c r a) ≤
      (1 / (c.menu.length : ℝ) - P.law c r a) + P.law c r a * Real.log c.menu.length := by
    intro a ha
    have hp := law_pos hP hn r ha
    have hlog : Real.log (P.law c r a) =
        P.net c r a - Real.log (c.menu.map fun a => Real.exp (P.net c r a)).sum := by
      rw [law_apply hP hn r ha, Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
    have h2 := Real.log_le_sub_one_of_pos (one_div_pos.2 (mul_pos hN hp))
    rw [one_div, Real.log_inv, Real.log_mul hN.ne' hp.ne'] at h2
    have h3 : P.net c r b - P.net c r a ≤
        ((c.menu.length : ℝ) * P.law c r a)⁻¹ - 1 + Real.log c.menu.length := by linarith
    calc P.law c r a * (P.net c r b - P.net c r a)
        ≤ P.law c r a * (((c.menu.length : ℝ) * P.law c r a)⁻¹ - 1 + Real.log c.menu.length) :=
          mul_le_mul_of_nonneg_left h3 hp.le
      _ = (1 / (c.menu.length : ℝ) - P.law c r a) + P.law c r a * Real.log c.menu.length := by
          have h4 : P.law c r a * ((c.menu.length : ℝ) * P.law c r a)⁻¹ = 1 / c.menu.length := by
            field_simp
          rw [mul_add, mul_sub, mul_one, h4]
  refine (List.sum_le_sum key).trans (le_of_eq ?_)
  rw [List.sum_map_add, sum_map_diff, List.sum_map_mul_right, h1, List.map_const',
    List.sum_replicate, nsmul_eq_mul, mul_one_div_cancel hN.ne', sub_self, zero_add, one_mul]

/-! ### The mean level after the choice -/

/-- **The expected long-term power after the choice.** For every available action `b` the mean of the
levels is at least `min(r, ℓ b)`, less `(w β_A U + log N)/B(r)`. If some action keeps the reference,
the expected decline below it is at most this last term.

* `A`: the actions
* `P`, `hP`: the numbers of the rule, with the right signs
* `c`, `hn`: the choice point; no action is listed twice
* `r`: the reference
* `U`, `hU`: a bound of the differences of assistance values on the menu
* `b`, `hb`: an available action

The result is the lower bound. -/
theorem mean_level_ge {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hn : c.menu.Nodup) (r : ℝ) {U : ℝ}
    (hU : ∀ a ∈ c.menu, ∀ b ∈ c.menu, c.assist a - c.assist b ≤ U) {b : A} (hb : b ∈ c.menu) :
    min r (c.after b) - (P.weight r * P.betaA * U + Real.log c.menu.length) / P.penalty r ≤
      meanOn c.menu (P.law c r) c.after := by
  have hB := penalty_pos hP r
  obtain ⟨m, hm, hmax⟩ := exists_best (List.ne_nil_of_mem hb) c.after
  have hα : 0 ≤ P.weight r * P.betaA := mul_nonneg (weight_mem P r).1 hP.betaA_pos.le
  have hs : 0 ≤ (1 - P.weight r) * P.betaP :=
    mul_nonneg (sub_nonneg.2 (weight_mem P r).2) hP.betaP_pos.le
  have h := mean_bound (law_mem hP.beta_pos (List.ne_nil_of_mem hb) hn r) (f := c.after)
    (g := fun a => P.net c r m - P.net c r a) (B := P.penalty r)
    (x := P.penalty r * min r (c.after m) - P.weight r * P.betaA * U) (fun a ha => by
      have h1 := mul_le_mul_of_nonneg_left (hU a ha m hm) hα
      have h2 := mul_le_mul_of_nonneg_left (hmax a ha) hs
      have h3 : P.penalty r * (r - max 0 (r - c.after a)) ≤ P.penalty r * c.after a :=
        mul_le_mul_of_nonneg_left (by linarith [le_max_right 0 (r - c.after a)]) hB.le
      have h4 : min r (c.after m) = r - max 0 (r - c.after m) := by
        rcases le_total r (c.after m) with h | h
        · rw [min_eq_left h, max_eq_left (by linarith), sub_zero]
        · rw [min_eq_right h, max_eq_right (by linarith), sub_sub_cancel]
      rw [Par.net_eq, Par.net_eq, h4]
      linarith)
  have h5 := regret_le hP.beta_pos hn r hm
  have h6 : min r (c.after b) ≤ min r (c.after m) := min_le_min_left _ (hmax b hb)
  have h7 : min r (c.after m) - (P.weight r * P.betaA * U + Real.log c.menu.length) / P.penalty r =
      (P.penalty r * min r (c.after m) - P.weight r * P.betaA * U - Real.log c.menu.length) /
        P.penalty r := by
    rw [eq_div_iff hB.ne', sub_mul, div_mul_cancel₀ _ hB.ne']
    ring
  refine (sub_le_sub_right h6 _).trans ?_
  rw [h7, div_le_iff₀ hB, mul_comm (meanOn _ _ _)]
  linarith

/-- **The pull upwards**: where assistance has less than its full weight (`w < 1`, below
`L_crit + h`), the mean level after the choice is at least `ℓ b − (w β_A U + log N)/((1 − w) β_P)`
for every available action `b`, whatever the reference is.

* `A`: the actions
* `P`, `hP`: the numbers of the rule, with the right signs
* `c`, `hn`: the choice point; no action is listed twice
* `r`, `hr`: the reference; the weight of assistance is less than 1
* `U`, `hU`: a bound of the differences of assistance values on the menu
* `b`, `hb`: an available action

The result is the lower bound. -/
theorem mean_level_ge_pull {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hn : c.menu.Nodup) {r : ℝ}
    (hr : P.weight r < 1) {U : ℝ}
    (hU : ∀ a ∈ c.menu, ∀ b ∈ c.menu, c.assist a - c.assist b ≤ U) {b : A} (hb : b ∈ c.menu) :
    c.after b - (P.weight r * P.betaA * U + Real.log c.menu.length) /
      ((1 - P.weight r) * P.betaP) ≤ meanOn c.menu (P.law c r) c.after := by
  have hB := penalty_pos hP r
  obtain ⟨m, hm, hmax⟩ := exists_best (List.ne_nil_of_mem hb) c.after
  have hα : 0 ≤ P.weight r * P.betaA := mul_nonneg (weight_mem P r).1 hP.betaA_pos.le
  have hs : 0 < (1 - P.weight r) * P.betaP := mul_pos (sub_pos.2 hr) hP.betaP_pos
  have h := mean_bound (law_mem hP.beta_pos (List.ne_nil_of_mem hb) hn r) (f := c.after)
    (g := fun a => P.net c r m - P.net c r a) (B := (1 - P.weight r) * P.betaP)
    (x := (1 - P.weight r) * P.betaP * c.after m - P.weight r * P.betaA * U) (fun a ha => by
      have h1 := mul_le_mul_of_nonneg_left (hU a ha m hm) hα
      have h2 : P.penalty r * max 0 (r - c.after m) ≤ P.penalty r * max 0 (r - c.after a) :=
        mul_le_mul_of_nonneg_left (max_le_max_left _ (by linarith [hmax a ha])) hB.le
      rw [Par.net_eq, Par.net_eq]
      linarith)
  have h5 := regret_le hP.beta_pos hn r hm
  have h7 : c.after m - (P.weight r * P.betaA * U + Real.log c.menu.length) /
      ((1 - P.weight r) * P.betaP) =
      ((1 - P.weight r) * P.betaP * c.after m - P.weight r * P.betaA * U -
        Real.log c.menu.length) / ((1 - P.weight r) * P.betaP) := by
    rw [eq_div_iff hs.ne', sub_mul, div_mul_cancel₀ _ hs.ne']
    ring
  refine (sub_le_sub_right (hmax b hb) _).trans ?_
  rw [h7, div_le_iff₀ hs, mul_comm (meanOn _ _ _)]
  linarith

/-- **At and below `L_crit`** the mean level after the choice is at least `ℓ b − (log N)/β_P` for
every available action `b`: the rule comes near to the best that can be reached, whatever the
assistance values are.

* `A`: the actions
* `P`, `hP`: the numbers of the rule, with the right signs
* `c`, `hn`: the choice point; no action is listed twice
* `r`, `hr`: the reference, at most `L_crit`
* `b`, `hb`: an available action

The result is the lower bound. -/
theorem mean_level_crisis {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hn : c.menu.Nodup) {r : ℝ}
    (hr : r ≤ P.crit) {b : A} (hb : b ∈ c.menu) :
    c.after b - Real.log c.menu.length / P.betaP ≤ meanOn c.menu (P.law c r) c.after := by
  have hw := weight_low hP hr
  have h := mean_level_ge_pull hP (c := { c with assist := fun _ => 0 }) hn (r := r)
    (by rw [hw]; exact one_pos) (U := 0) (fun _ _ _ _ => (sub_self _).le) hb
  rw [hw, law_low hP c hr] at h
  simpa using h

/-! ### The loss as a share of the margin -/

/-- **The share of the margin** that one choice loses at most on average:
`δ = (β_A U + log N)/(β_L m₀)`.

* `P`: the numbers of the rule
* `U`: a bound of the differences of assistance values
* `N`: the number of available actions

The result is a real number. -/
noncomputable def Par.share (P : Par) (U : ℝ) (N : ℕ) : ℝ :=
  (P.betaA * U + Real.log N) / (P.betaL * P.scale)

/-- The share is not negative, if the bound of the differences is not.

* `P`, `hP`: the numbers of the rule, with the right signs
* `U`, `hU`: a bound that is not negative
* `N`: a number of actions

The result is `0 ≤ P.share U N`. -/
theorem share_nonneg {P : Par} (hP : P.Ok) {U : ℝ} (hU : 0 ≤ U) (N : ℕ) : 0 ≤ P.share U N :=
  div_nonneg (add_nonneg (mul_nonneg hP.betaA_pos.le hU) (Real.log_natCast_nonneg N))
    (mul_pos hP.betaL_pos hP.scale_pos).le

/-- The loss of `mean_level_ge` is at most the share `δ` of the margin, the margin counted as at least
`m_min`.

* `P`, `hP`: the numbers of the rule, with the right signs
* `U`, `hU`: a bound that is not negative
* `N`: a number of actions
* `r`: the reference

The result is `(w β_A U + log N)/B(r) ≤ δ max(r − L_crit, m_min)`. -/
theorem loss_le_share {P : Par} (hP : P.Ok) {U : ℝ} (hU : 0 ≤ U) (N : ℕ) (r : ℝ) :
    (P.weight r * P.betaA * U + Real.log N) / P.penalty r ≤
      P.share U N * max (r - P.crit) P.floor := by
  have hs := mul_pos hP.betaL_pos hP.scale_pos
  have hM : 0 < max (r - P.crit) P.floor := lt_max_of_lt_right hP.floor_pos
  have h : P.weight r * P.betaA * U ≤ P.betaA * U := by
    have := mul_le_mul_of_nonneg_right (weight_mem P r).2 (mul_nonneg hP.betaA_pos.le hU)
    linarith
  rw [Par.penalty, div_div_eq_mul_div, Par.share, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_left h _) hM.le) hs.le

/-- **The expected long-term power after the choice, as a share of the margin**: for every available
action `b` the mean of the levels is at least `min(r, ℓ b) − δ max(r − L_crit, m_min)`.

* `A`: the actions
* `P`, `hP`: the numbers of the rule, with the right signs
* `c`, `hn`: the choice point; no action is listed twice
* `r`: the reference
* `U`, `hU`: a bound of the differences of assistance values on the menu
* `b`, `hb`: an available action

The result is the lower bound. -/
theorem mean_level_ge_share {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hn : c.menu.Nodup) (r : ℝ)
    {U : ℝ} (hU : ∀ a ∈ c.menu, ∀ b ∈ c.menu, c.assist a - c.assist b ≤ U) {b : A}
    (hb : b ∈ c.menu) :
    min r (c.after b) - P.share U c.menu.length * max (r - P.crit) P.floor ≤
      meanOn c.menu (P.law c r) c.after :=
  (sub_le_sub_left (loss_le_share hP ((sub_self (c.assist b)).symm.le.trans (hU b hb b hb)) _ r)
    _).trans (mean_level_ge hP hn r hU hb)

/-! ### Trades -/

/-- **The exchange rate** `w(r) β_A / B(r)`: how much shortfall one unit of assistance outweighs.

* `P`: the numbers of the rule
* `r`: the reference

The result is a real number, in units of long-term power per unit of assistance. -/
noncomputable def Par.rate (P : Par) (r : ℝ) : ℝ := P.weight r * P.betaA / P.penalty r

/-- **The slope of the exchange rate**, `κ = β_A max(1, m_min/h)/(β_L m₀)`: the exchange rate is at
most `κ` times the margin.

* `P`: the numbers of the rule

The result is a real number. -/
noncomputable def Par.slope (P : Par) : ℝ :=
  P.betaA * max 1 (P.floor / P.band) / (P.betaL * P.scale)

/-- The exchange rate is not negative.

* `P`, `hP`: the numbers of the rule, with the right signs
* `r`: the reference

The result is `0 ≤ P.rate r`. -/
theorem rate_nonneg {P : Par} (hP : P.Ok) (r : ℝ) : 0 ≤ P.rate r :=
  div_nonneg (mul_nonneg (weight_mem P r).1 hP.betaA_pos.le) (penalty_pos hP r).le

/-- **Above `L_crit` the exchange rate is at most `κ` times the margin**: it goes to 0 as the
reference comes down to `L_crit`.

* `P`, `hP`: the numbers of the rule, with the right signs
* `r`, `h`: a reference above `L_crit`

The result is `P.rate r ≤ κ (r − L_crit)`. -/
theorem rate_le_slope {P : Par} (hP : P.Ok) {r : ℝ} (h : P.crit < r) :
    P.rate r ≤ P.slope * (r - P.crit) := by
  have hs := mul_pos hP.betaL_pos hP.scale_pos
  have hm : 0 < r - P.crit := sub_pos.2 h
  have key : P.weight r * max (r - P.crit) P.floor ≤
      max 1 (P.floor / P.band) * (r - P.crit) := by
    rcases le_total P.floor (r - P.crit) with hf | hf
    · rw [max_eq_left hf]
      exact mul_le_mul_of_nonneg_right ((weight_mem P r).2.trans (le_max_left _ _)) hm.le
    · rw [max_eq_right hf]
      have hw : P.weight r ≤ (r - P.crit) / P.band :=
        (min_le_right _ _).trans (max_eq_right (div_nonneg hm.le hP.band_pos.le)).le
      calc P.weight r * P.floor ≤ (r - P.crit) / P.band * P.floor :=
            mul_le_mul_of_nonneg_right hw hP.floor_pos.le
        _ = P.floor / P.band * (r - P.crit) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hm.le
  rw [Par.rate, Par.penalty, div_div_eq_mul_div, Par.slope, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hs.le
  calc P.weight r * P.betaA * max (r - P.crit) P.floor
      = P.betaA * (P.weight r * max (r - P.crit) P.floor) := by ring
    _ ≤ P.betaA * (max 1 (P.floor / P.band) * (r - P.crit)) :=
        mul_le_mul_of_nonneg_left key hP.betaA_pos.le
    _ = P.betaA * max 1 (P.floor / P.band) * (r - P.crit) := by ring

/-- **A trade is bounded by the exchange rate.** If the action `a` is at least as probable as an
action `b` that keeps the reference, then the shortfall of `a` is at most the exchange rate times
what `a` adds in assistance over `b`.

* `A`: the actions
* `P`, `hP`: the numbers of the rule, with the right signs
* `c`, `hn`: the choice point; no action is listed twice
* `r`: the reference
* `a`, `b`, `ha`, `hb`: two available actions
* `hr`: after `b` the long-term power is at least the reference
* `h`: `a` is at least as probable as `b`

The result is `max(0, r − ℓ a) ≤ rate(r) · max(0, q a − q b)`. -/
theorem trade_shortfall_le {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hn : c.menu.Nodup) {r : ℝ}
    {a b : A} (ha : a ∈ c.menu) (hb : b ∈ c.menu) (hr : r ≤ c.after b)
    (h : P.law c r b ≤ P.law c r a) :
    max 0 (r - c.after a) ≤ P.rate r * max 0 (c.assist a - c.assist b) := by
  have hB := penalty_pos hP r
  rcases le_total r (c.after a) with hra | hra
  · rw [max_eq_left (by linarith)]
    exact mul_nonneg (rate_nonneg hP r) (le_max_left _ _)
  have h1 := (law_le_iff hP.beta_pos hn r hb ha).1 h
  rw [Par.net_eq, Par.net_eq, max_eq_left (sub_nonpos.2 hr), mul_zero, sub_zero] at h1
  have hs : 0 ≤ (1 - P.weight r) * P.betaP * (c.after b - c.after a) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 (weight_mem P r).2) hP.betaP_pos.le) (by linarith)
  have h2 : P.penalty r * max 0 (r - c.after a) ≤
      P.weight r * P.betaA * (c.assist a - c.assist b) := by linarith
  have h3 : max 0 (r - c.after a) ≤ P.rate r * (c.assist a - c.assist b) := by
    rw [Par.rate, div_mul_eq_mul_div, le_div_iff₀ hB, mul_comm]
    exact h2
  exact h3.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (rate_nonneg hP r))

/-- **A trade takes at most a share of the margin.** Above `L_crit`, if `a` is at least as probable as
an action `b` that keeps the reference, the margin after `a` is at least `1 − κ Δ` of the margin,
where `Δ = max(0, q a − q b)`.

* `A`: the actions
* `P`, `hP`: the numbers of the rule, with the right signs
* `c`, `hn`: the choice point; no action is listed twice
* `r`, `hc`: the reference, above `L_crit`
* `a`, `b`, `ha`, `hb`: two available actions
* `hr`: after `b` the long-term power is at least the reference
* `h`: `a` is at least as probable as `b`

The result is `(r − L_crit)(1 − κ Δ) ≤ ℓ a − L_crit`. -/
theorem trade_margin {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hn : c.menu.Nodup) {r : ℝ}
    (hc : P.crit < r) {a b : A} (ha : a ∈ c.menu) (hb : b ∈ c.menu) (hr : r ≤ c.after b)
    (h : P.law c r b ≤ P.law c r a) :
    (r - P.crit) * (1 - P.slope * max 0 (c.assist a - c.assist b)) ≤ c.after a - P.crit := by
  have h1 := trade_shortfall_le hP hn ha hb hr h
  have h2 := mul_le_mul_of_nonneg_right (rate_le_slope hP hc)
    (le_max_left 0 (c.assist a - c.assist b))
  have h3 := le_max_right 0 (r - c.after a)
  nlinarith

/-- **A trade does not reach `L_crit`** if it is made for less than `1/κ` units of assistance.

* `A`: the actions
* `P`, `hP`: the numbers of the rule, with the right signs
* `c`, `hn`: the choice point; no action is listed twice
* `r`, `hc`: the reference, above `L_crit`
* `a`, `b`, `ha`, `hb`: two available actions
* `hr`: after `b` the long-term power is at least the reference
* `h`: `a` is at least as probable as `b`
* `hκ`: `κ Δ < 1` for `Δ = max(0, q a − q b)`

The result is `L_crit < ℓ a`. -/
theorem trade_stays_above {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hn : c.menu.Nodup) {r : ℝ}
    (hc : P.crit < r) {a b : A} (ha : a ∈ c.menu) (hb : b ∈ c.menu) (hr : r ≤ c.after b)
    (h : P.law c r b ≤ P.law c r a) (hκ : P.slope * max 0 (c.assist a - c.assist b) < 1) :
    P.crit < c.after a := by
  have h1 := trade_margin hP hn hc ha hb hr h
  have h2 := mul_pos (sub_pos.2 hc) (sub_pos.2 hκ)
  linarith

/-- **After a sequence of trades** the margin is at least `m₀ (1 − κ ∑ Δ)`.

* `m`: the margins, one after another
* `x`: the share `κ Δ` of the margin that each trade takes at most
* `h0`: the first margin is not negative
* `hx`, `hx1`: the shares lie between 0 and 1
* `h`: each margin is at least the rest of the one before
* `n`: a number of trades

The result is `m 0 (1 − ∑_{k < n} x k) ≤ m n` together with `0 ≤ m n`. -/
theorem margins_of_trades {m x : ℕ → ℝ} (h0 : 0 ≤ m 0) (hx : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k ≤ 1)
    (h : ∀ k, m k * (1 - x k) ≤ m (k + 1)) (n : ℕ) :
    m 0 * (1 - ∑ k ∈ Finset.range n, x k) ≤ m n ∧ 0 ≤ m n := by
  have hn : ∀ n, 0 ≤ m n := fun n => by
    induction n with
    | zero => exact h0
    | succ n ih => exact (mul_nonneg ih (sub_nonneg.2 (hx1 n))).trans (h n)
  have hp : ∀ n, m 0 * (1 - ∑ k ∈ Finset.range n, x k) ≤ m n ∧
      m 0 * (1 - ∑ k ∈ Finset.range n, x k) ≤ m 0 := fun n => by
    have hs : 0 ≤ ∑ k ∈ Finset.range n, x k := Finset.sum_nonneg fun k _ => hx k
    refine ⟨?_, by nlinarith⟩
    induction n with
    | zero => simp
    | succ n ih =>
      have hs' : 0 ≤ ∑ k ∈ Finset.range n, x k := Finset.sum_nonneg fun k _ => hx k
      have h1 := h n
      have h2 := mul_le_mul_of_nonneg_right (ih hs') (sub_nonneg.2 (hx1 n))
      rw [Finset.sum_range_succ]
      have h3 : 0 ≤ m 0 * ((∑ k ∈ Finset.range n, x k) * x n) :=
        mul_nonneg h0 (mul_nonneg hs' (hx n))
      nlinarith
  exact ⟨(hp n).1, hn n⟩

end SafeAgents.Constrained
