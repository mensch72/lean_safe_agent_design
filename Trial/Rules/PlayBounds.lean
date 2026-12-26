import Trial.Rules.ReferenceDecline

/-!
# From one choice to a whole play (trial, for review)

A play is a chain of states: at each state it is over, or there is a law of the next state. This
file turns bounds for one step into bounds for the play, for any function `m` of the state. In the
applications `m` is the margin of long-term power above the critical level `L_crit`
(`SeveralPlay.lean`, and `Follows.own_never` here).

* `laterOf`, `sumOf`: the mean of a function after `k` steps, and the expected sum of a number per
  step over the next `k` steps. A play that is over stays where it is and adds nothing.
* **`staysOf`: the probability that `m` is positive now and after each of the next `k` steps.** This
  is stronger than being positive after `k` steps: the margin has never been used up in between.

**Results.** Let `M` be an upper bound of `m`.

* `staysOf_ge`: if at every state with a positive margin the mean of the next margin is at least
  `m − δ (m + e)`, then the margin stays positive for `k` steps with probability at least
  `((1 − δ)^k (m + e) − e)/M`. Nothing is asked of the states where the margin is used up.
* **`staysOf_budget`: a budget for the whole play.** Let `δ(s)` be the share of the margin that the
  step at `s` may take on average, and let `D(s)` bound the sum of these shares along every path
  that starts at `s`. Then the margin stays positive **for ever** with probability at least
  `(1 − D) m/M`: the bound does not read the number of steps. `laterOf_budget` says the same of the
  mean margin.
* `Follows.own_never`: the first result for the rule with one constraint whose reference is its own
  long-term power (`own`). It is stronger than `Follows.own_prob`, which reads the last state only,
  and it asks its hypotheses at the states with a positive margin only.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `laterOf`, `sumOf`, `staysOf`.
-/

namespace SafeAgents.Constrained

variable {S : Type}

/-! ### Means, sums and staying positive -/

/-- **The mean of a function of the state after `k` steps.** A play that is over stays where it is.

* `S`: the states (implicit)
* `ended`: whether the play is over at a state
* `step`: the law of the next state at each state
* `f`: the function of the state
* the number: `k`
* `s`: the present state

The result is the mean, a real number. -/
noncomputable def laterOf (ended : S → Bool) (step : S → FinDist ℝ S) (f : S → ℝ) : ℕ → S → ℝ
  | 0, s => f s
  | k + 1, s => if ended s then f s else (step s).expect (laterOf ended step f k)

/-- **The expected sum of a number per step over the next `k` steps.** Nothing is added after the
play is over.

* `S`, `ended`, `step`: as in `laterOf`
* `g`: the number for the step at a state
* the number: `k`
* `s`: the present state

The result is the expected sum, a real number. -/
noncomputable def sumOf (ended : S → Bool) (step : S → FinDist ℝ S) (g : S → ℝ) : ℕ → S → ℝ
  | 0, _ => 0
  | k + 1, s => if ended s then 0 else g s + (step s).expect (sumOf ended step g k)

/-- **The probability that a function is positive now and after each of the next `k` steps.**

* `S`, `ended`, `step`: as in `laterOf`
* `m`: the function of the state, in the applications a margin
* the number: `k`
* `s`: the present state

The result is a number between 0 and 1. -/
noncomputable def staysOf (ended : S → Bool) (step : S → FinDist ℝ S) (m : S → ℝ) : ℕ → S → ℝ
  | 0, s => if 0 < m s then 1 else 0
  | k + 1, s => if 0 < m s then (if ended s then 1 else (step s).expect (staysOf ended step m k))
      else 0

/-! ### From one step to the play -/

section

variable {ended : S → Bool} {step : S → FinDist ℝ S}

/-- **The mean after `k` steps, if one step takes at most `g` on average.**

* `S`: the states (implicit)
* `k`: a natural number
* `s`: a situation
* `hs`: `∀ (s : S), ended s = false → (step s).IsProb`
* `ended`, `step`: the chain (implicit), with `hs`: the laws of the next state are probabilities
* `f`, `g`: the function of the state and the loss per step (implicit)
* `h`: the bound for one step

The result is the bound for every number `k` of steps and every state. -/
theorem laterOf_ge (hs : ∀ s, ended s = false → (step s).IsProb) {f g : S → ℝ}
    (h : ∀ s, ended s = false → f s - g s ≤ (step s).expect f) :
    ∀ k s, f s - sumOf ended step g k s ≤ laterOf ended step f k s := by
  intro k
  induction k with
  | zero => exact fun s => (sub_zero (f s)).le
  | succ k ih =>
    intro s
    cases ho : ended s with
    | true => simp [laterOf, sumOf, ho]
    | false =>
      have h1 := FinDist.domQB_expect_mono (step s) (hs s ho).1 f
        (fun s' => laterOf ended step f k s' + sumOf ended step g k s') fun s' _ => by
          linarith [ih s']
      rw [FinDist.expect_add_fun] at h1
      simp only [laterOf, sumOf, ho, Bool.false_eq_true, ite_false]
      linarith [h s ho]

/-- the expected sum grows with the number per step.

* `S`: the states (implicit)
* `k`: a natural number
* `s`: a situation
* `hs`, `h`: `∀ (s : S), ended s = false → (step s).IsProb`; `∀ (s : S), ended s = false → g s ≤ g'
  s`
* `ended`, `step`: the chain (implicit), with `hs`: the laws of the next state are probabilities
* `g`, `g'`: two numbers per step (implicit), with `h`: the first is at most the second at every
  state where the play goes on

The result is the inequality for every number `k` of steps and every state. -/
theorem sumOf_mono (hs : ∀ s, ended s = false → (step s).IsProb) {g g' : S → ℝ}
    (h : ∀ s, ended s = false → g s ≤ g' s) :
    ∀ k s, sumOf ended step g k s ≤ sumOf ended step g' k s := by
  intro k
  induction k with
  | zero => exact fun _ => le_rfl
  | succ k ih =>
    intro s
    cases ho : ended s with
    | true => simp [sumOf, ho]
    | false =>
      simp only [sumOf, ho, Bool.false_eq_true, ite_false]
      exact add_le_add (h s ho)
        (FinDist.domQB_expect_mono (step s) (hs s ho).1 _ _ fun s' _ => ih s')

/-- a constant bound per step gives a bound that is proportional to the number of steps.

* `S`: the states (implicit)
* `k`: a natural number
* `s`: a situation
* `hs`, `hc`, `h`: `∀ (s : S), ended s = false → (step s).IsProb`; `0 ≤ c`; `∀ (s : S), ended s =
  false → g s ≤ c`
* `ended`, `step`: the chain (implicit), with `hs`: the laws of the next state are probabilities
* `g`: the number per step (implicit)
* `c`: the bound (implicit), with `hc`: not negative, and `h`: `g ≤ c` where the play goes on

The result is `≤ k c` for every number `k` of steps and every state. -/
theorem sumOf_le (hs : ∀ s, ended s = false → (step s).IsProb) {g : S → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s, ended s = false → g s ≤ c) : ∀ k s, sumOf ended step g k s ≤ k * c := by
  intro k
  induction k with
  | zero => exact fun _ => by simp [sumOf]
  | succ k ih =>
    intro s
    cases ho : ended s with
    | true =>
      simp only [sumOf, ho, ite_true]
      positivity
    | false =>
      simp only [sumOf, ho, Bool.false_eq_true, ite_false]
      have h1 := FinDist.domQB_expect_mono (step s) (hs s ho).1 (sumOf ended step g k)
        (fun _ => 0 + k * c) fun s' _ => (ih s').trans (zero_add _).ge
      rw [expect_add_const (hs s ho) (fun _ => (0 : ℝ))] at h1
      have h2 : ((step s).expect fun _ => (0 : ℝ)) = 0 := by
        have := FinDist.expect_const_mul (step s) (fun _ => (1 : ℝ)) 0
        simpa using this
      rw [h2, zero_add] at h1
      push_cast
      linarith [h s ho]

/-- the expected sum of a constant multiple.

* `S`: the states (implicit)
* `k`: a natural number
* `s`: a situation
* `ended`, `step`: the chain
* `g`: the number per step
* `c`: the constant

The result is the equation for every number `k` of steps and every state. -/
theorem sumOf_const_mul (ended : S → Bool) (step : S → FinDist ℝ S) (g : S → ℝ) (c : ℝ) :
    ∀ k s, sumOf ended step (fun s => c * g s) k s = c * sumOf ended step g k s := by
  intro k
  induction k with
  | zero => exact fun _ => (mul_zero c).symm
  | succ k ih =>
    intro s
    cases ho : ended s with
    | true => simp [sumOf, ho]
    | false =>
      simp only [sumOf, ho, Bool.false_eq_true, ite_false]
      rw [show sumOf ended step (fun s => c * g s) k = fun s => c * sumOf ended step g k s from
        funext ih, FinDist.expect_const_mul]
      ring

/-- **The margin stays positive with a probability that falls at most geometrically.**

* `S`: the states (implicit)
* `k`: a natural number
* `s`: a situation
* `hs`, `he`, `h0`, `h1`: `∀ (s : S), ended s = false → (step s).IsProb`; `0 ≤ e`; `0 ≤ δ`; `δ ≤ 1`
* `hM`: `∀ (s : S), m s ≤ M`
* `ended`, `step`: the chain (implicit), with `hs`: the laws of the next state are probabilities
* `m`: the margin (implicit)
* `e`, `δ`: a number and a share (implicit), with `he`: `0 ≤ e`, and `h0`, `h1`: `0 ≤ δ ≤ 1`
* `M`: an upper bound of the margin (implicit), with `hM`
* `h`: at every state with a positive margin where the play goes on, the mean of the next margin is
  at least `m − δ (m + e)`

The result is `(1 − δ)^k (m + e) − e ≤ M · (the probability)` for every number `k` of steps and
every state. -/
theorem staysOf_ge (hs : ∀ s, ended s = false → (step s).IsProb) {m : S → ℝ} {e δ : ℝ} (he : 0 ≤ e)
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) {M : ℝ} (hM : ∀ s, m s ≤ M)
    (h : ∀ s, ended s = false → 0 < m s → m s - δ * (m s + e) ≤ (step s).expect m) :
    ∀ k s, (1 - δ) ^ k * (m s + e) - e ≤ M * staysOf ended step m k s := by
  have hp0 : ∀ k : ℕ, 0 ≤ (1 - δ) ^ k := fun k => pow_nonneg (sub_nonneg.2 h1) k
  have hp1 : ∀ k : ℕ, (1 - δ) ^ k ≤ 1 := fun k =>
    pow_le_one₀ (sub_nonneg.2 h1) (sub_le_self _ h0)
  -- where the margin is positive and the play stops, or no step is left
  have stop : ∀ k s, 0 < m s → (1 - δ) ^ k * (m s + e) - e ≤ M * 1 := fun k s hm => by
    have := mul_le_of_le_one_left (add_nonneg hm.le he) (hp1 k)
    linarith [hM s]
  -- where the margin is used up
  have used : ∀ k s, ¬ 0 < m s → (1 - δ) ^ k * (m s + e) - e ≤ M * 0 := fun k s hm => by
    have h2 : (1 - δ) ^ k * (m s + e) ≤ (1 - δ) ^ k * e :=
      mul_le_mul_of_nonneg_left (by linarith [not_lt.1 hm]) (hp0 k)
    have h3 := mul_le_of_le_one_left he (hp1 k)
    linarith
  intro k
  induction k with
  | zero =>
    intro s
    by_cases hm : 0 < m s
    · simpa [staysOf, hm] using stop 0 s hm
    · simpa [staysOf, hm] using used 0 s hm
  | succ k ih =>
    intro s
    by_cases hm : 0 < m s
    · cases ho : ended s with
      | true =>
        have := stop (k + 1) s hm
        simpa [staysOf, hm, ho] using this
      | false =>
        simp only [staysOf, hm, ho, ite_true, Bool.false_eq_true, ite_false]
        have h2 := FinDist.domQB_expect_mono (step s) (hs s ho).1
          (fun s' => (1 - δ) ^ k * m s' + ((1 - δ) ^ k * e - e))
          (fun s' => M * staysOf ended step m k s') fun s' _ => by
            have := ih s'
            linarith
        rw [expect_add_const (hs s ho), FinDist.expect_const_mul, FinDist.expect_const_mul] at h2
        refine le_trans ?_ h2
        have h3 := mul_le_mul_of_nonneg_left (h s ho hm) (hp0 k)
        calc (1 - δ) ^ (k + 1) * (m s + e) - e
            = (1 - δ) ^ k * (m s - δ * (m s + e)) + ((1 - δ) ^ k * e - e) := by ring
          _ ≤ _ := by linarith
    · have := used (k + 1) s hm
      simpa [staysOf, hm] using this

/-- a probability charges at least one point.

* `hd`: `d.IsProb`
* `α`: the points (implicit)
* `d`: the weighted list (implicit), with `hd`: a probability

The result is the existence of a point with a weight that is not 0. -/
theorem exists_charged {α : Type} {d : FinDist ℝ α} (hd : d.IsProb) : ∃ a, d.Charges a := by
  by_contra hne
  have h1 := FinDist.domQB_expect_mono d hd.1 (fun _ => (1 : ℝ)) (fun _ => 0) fun a ha =>
    (hne ⟨a, ha⟩).elim
  have h2 : (d.expect fun _ => (0 : ℝ)) = 0 := by
    simpa using FinDist.expect_const_mul d (fun _ => (1 : ℝ)) 0
  rw [← FinDist.mass_eq_expect, hd.2, h2] at h1
  exact absurd h1 (by norm_num)

/-- **A budget for the whole play: the margin stays positive for ever.** The step at `s` may take
the share `δ(s)` of the margin on average, and `D(s)` bounds the sum of these shares along every
path that starts at `s`.

* `S`: the states (implicit)
* `k`: a natural number
* `s`: a situation
* `hs`, `h0`, `hD0`, `hD1`: `∀ (s : S), ended s = false → (step s).IsProb`; `∀ (s : S), 0 ≤ δ s`; `∀
  (s : S), 0 ≤ D s`; `∀ (s : S), D s ≤ 1`
* `hM`: `∀ (s : S), m s ≤ M`
* `hD`: `∀ (s : S), ended s = false → ∀ (s' : S), (step s).Charges s' → δ s + D s' ≤ D s`
* `ended`, `step`: the chain (implicit), with `hs`: the laws of the next state are probabilities
* `m`: the margin (implicit)
* `δ`, `D`: the shares and the budgets (implicit), with `h0`: `0 ≤ δ`, `hD0`: `0 ≤ D`, `hD1`:
  `D ≤ 1`, and `hD`: `δ(s) + D(s') ≤ D(s)` for every possible next state `s'`
* `M`: an upper bound of the margin (implicit), with `hM`
* `h`: at every state with a positive margin where the play goes on, the mean of the next margin is
  at least `(1 − δ(s)) m(s)`

The result is `(1 − D) m ≤ M · (the probability)` for every number `k` of steps and every state with
a positive margin; the left side does not read `k`. -/
theorem staysOf_budget (hs : ∀ s, ended s = false → (step s).IsProb) {m δ D : S → ℝ}
    (h0 : ∀ s, 0 ≤ δ s) (hD0 : ∀ s, 0 ≤ D s) (hD1 : ∀ s, D s ≤ 1)
    (hD : ∀ s, ended s = false → ∀ s', (step s).Charges s' → δ s + D s' ≤ D s) {M : ℝ}
    (hM : ∀ s, m s ≤ M)
    (h : ∀ s, ended s = false → 0 < m s → (1 - δ s) * m s ≤ (step s).expect m) :
    ∀ k s, 0 < m s → (1 - D s) * m s ≤ M * staysOf ended step m k s := by
  have stop : ∀ s, 0 < m s → (1 - D s) * m s ≤ M * 1 := fun s hm => by
    have := mul_le_of_le_one_left hm.le (sub_le_self 1 (hD0 s))
    linarith [hM s]
  intro k
  induction k with
  | zero => exact fun s hm => by simpa [staysOf, hm] using stop s hm
  | succ k ih =>
    intro s hm
    cases ho : ended s with
    | true => simpa [staysOf, hm, ho] using stop s hm
    | false =>
      simp only [staysOf, hm, ho, ite_true, Bool.false_eq_true, ite_false]
      -- the budget that is left after this step
      have hc : 0 ≤ 1 - (D s - δ s) := by linarith [hD1 s, h0 s]
      have h2 := FinDist.domQB_expect_mono (step s) (hs s ho).1
        (fun s' => (1 - (D s - δ s)) * m s') (fun s' => M * staysOf ended step m k s')
        fun s' hs' => by
          by_cases hm' : 0 < m s'
          · refine le_trans (mul_le_mul_of_nonneg_right ?_ hm'.le) (ih s' hm')
            linarith [hD s ho s' hs']
          · have h3 : staysOf ended step m k s' = 0 := by
              cases k <;> simp [staysOf, hm']
            rw [h3, mul_zero]
            exact mul_nonpos_of_nonneg_of_nonpos hc (not_lt.1 hm')
      rw [FinDist.expect_const_mul, FinDist.expect_const_mul] at h2
      refine le_trans ?_ h2
      have h3 := mul_le_mul_of_nonneg_left (h s ho hm) hc
      refine le_trans ?_ h3
      -- `(1 − x)(1 − y) ≥ 1 − x − y`
      have h4 : 0 ≤ (D s - δ s) * δ s * m s := by
        obtain ⟨s', hs'⟩ := exists_charged (hs s ho)
        exact mul_nonneg (mul_nonneg (by linarith [hD s ho s' hs', hD0 s']) (h0 s)) hm.le
      nlinarith

/-- **A budget for the whole play, for the mean margin.** As `staysOf_budget`, for a margin that is
never negative.

* `S`: the states (implicit)
* `k`: a natural number
* `s`: a situation
* `ended`, `step`, `hs`, `m`, `δ`, `D`, `h0`, `hD0`, `hD1`, `hD`: as in `staysOf_budget`
* `hm`: the margin is never negative
* `h`: at every state where the play goes on, the mean of the next margin is at least
  `(1 − δ(s)) m(s)`

The result is that the mean margin after `k` steps is at least `(1 − D) m`, for every number `k` of
steps and every state; the left side does not read `k`. -/
theorem laterOf_budget (hs : ∀ s, ended s = false → (step s).IsProb) {m δ D : S → ℝ}
    (h0 : ∀ s, 0 ≤ δ s) (hD0 : ∀ s, 0 ≤ D s) (hD1 : ∀ s, D s ≤ 1)
    (hD : ∀ s, ended s = false → ∀ s', (step s).Charges s' → δ s + D s' ≤ D s)
    (hm : ∀ s, 0 ≤ m s) (h : ∀ s, ended s = false → (1 - δ s) * m s ≤ (step s).expect m) :
    ∀ k s, (1 - D s) * m s ≤ laterOf ended step m k s := by
  have stop : ∀ s, (1 - D s) * m s ≤ m s := fun s =>
    mul_le_of_le_one_left (hm s) (sub_le_self 1 (hD0 s))
  intro k
  induction k with
  | zero => exact stop
  | succ k ih =>
    intro s
    cases ho : ended s with
    | true => simpa [laterOf, ho] using stop s
    | false =>
      simp only [laterOf, ho, Bool.false_eq_true, ite_false]
      have hc : 0 ≤ 1 - (D s - δ s) := by linarith [hD1 s, h0 s]
      have h2 := FinDist.domQB_expect_mono (step s) (hs s ho).1
        (fun s' => (1 - (D s - δ s)) * m s') (laterOf ended step m k) fun s' hs' =>
          (mul_le_mul_of_nonneg_right (by linarith [hD s ho s' hs']) (hm s')).trans (ih s')
      rw [FinDist.expect_const_mul] at h2
      refine le_trans (le_trans ?_ (mul_le_mul_of_nonneg_left (h s ho) hc)) h2
      have h4 : 0 ≤ (D s - δ s) * δ s * m s := by
        obtain ⟨s', hs'⟩ := exists_charged (hs s ho)
        exact mul_nonneg (mul_nonneg (by linarith [hD s ho s' hs', hD0 s']) (h0 s)) (hm s)
      nlinarith

end

/-! ### The rule with one constraint -/

/-- **The probability that the long-term power never falls to `L_crit`**, for the rule with one
constraint whose reference is its own long-term power.

* `k`: a natural number
* `s`: a state
* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: the number of humans, the states, the actions of
  the robot and of the humans, and the goal labels
* `P`, `hP`: the numbers of the rule, with the right signs
* `L`, `hL`: the object of long-term power, with `LPFits`
* `W`, `hW`: the situation, with its laws
* `p`, `hp`: a behaviour that follows the own version
* `m`, `em`: the margin `L − L_crit` at each state
* `U`, `hU0`, `hU`: a bound of the differences of the assistance values of two available actions, at
  the states with a positive margin, as in all hypotheses that follow
* `N`, `hN`: a bound of the number of available actions
* `b`, `hb`, `hk`: an available action that keeps the long-term power
* `e`, `he0`, `he`: a number `e ≥ 0` such that `m + e` is at least the least margin `m_min` that the
  penalty reads
* `hδ`: the share `δ = (β_A U + log N)/(β_L c)` is at most 1
* `M`, `hM0`, `hM`: a positive upper bound of the margin

The result: the margin stays positive throughout the next `k` choices with probability at least
`((1 − δ)^k (m + e) − e)/M`, for every number `k` and every state. -/
theorem Follows.own_never {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] {P : Par} (hP : P.Ok)
    {L : RoundLPObject ℝ} (hL : LPFits L) {W : Whole n St Ar Ah Γ} (hW : W.Ok) {p : St → Ar → ℝ}
    (hp : Follows (familyRule own P) L W p) {m : St → ℝ}
    (em : ∀ s, m s = L.val W.model (W.policy p) W.who s - P.crit) {U : ℝ} (hU0 : 0 ≤ U)
    (hU : ∀ s, W.model.terminal s = false → 0 < m s → ∀ a ∈ W.model.robotMenu s,
      ∀ b ∈ W.model.robotMenu s, W.assist (W.policy p) s a - W.assist (W.policy p) s b ≤ U)
    {N : ℕ} (hN : ∀ s, W.model.terminal s = false → 0 < m s → (W.model.robotMenu s).length ≤ N)
    {b : St → Ar}
    (hb : ∀ s, W.model.terminal s = false → 0 < m s → b s ∈ W.model.robotMenu s)
    (hk : ∀ s, W.model.terminal s = false → 0 < m s →
      L.val W.model (W.policy p) W.who s ≤ (W.point L p s).after (b s))
    {e : ℝ} (he0 : 0 ≤ e) (he : ∀ s, 0 < m s → P.floor ≤ m s + e) (hδ : P.share U N ≤ 1) {M : ℝ}
    (hM0 : 0 < M) (hM : ∀ s, m s ≤ M) (k : ℕ) (s : St) :
    ((1 - P.share U N) ^ k * (m s + e) - e) / M ≤ staysOf W.model.terminal (W.step p) m k s := by
  rw [div_le_iff₀ hM0, mul_comm _ M]
  refine staysOf_ge (fun s hs => Whole.step_isProb hW.wf hp.1 hs) he0 (share_nonneg hP hU0 N) hδ hM
    (fun s hs hm => ?_) k s
  have h2 := Follows.one_choice hP hL hW hp hs (hU s hs hm) (hN s hs hm) (hb s hs hm)
    (ρ := L.val W.model (W.policy p) W.who s) fun r hr e => by
      have h1 : (W.point L p s).present (P.law (W.point L p s) r) = r := hr
      rw [← e, W.present_self L p hs] at h1
      exact ⟨(min_le_left _ _).trans h1.le, h1.ge⟩
  have e1 : m = fun s' => L.val W.model (W.policy p) W.who s' + (-P.crit) := funext fun s' => by
    rw [em s']
    ring
  have e2 := expect_add_const (Whole.step_isProb hW.wf hp.1 hs)
    (fun s' => L.val W.model (W.policy p) W.who s') (-P.crit)
  rw [← e1] at e2
  rw [e2]
  rw [max_eq_left (by linarith [hk s hs hm]), zero_add, ← em s] at h2
  have h3 : P.share U N * max (m s) P.floor ≤ P.share U N * (m s + e) :=
    mul_le_mul_of_nonneg_left (max_le (by linarith) (he s hm)) (share_nonneg hP hU0 N)
  linarith [em s]

end SafeAgents.Constrained
