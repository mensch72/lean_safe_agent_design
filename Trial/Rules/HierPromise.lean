import SafeAgents.Rules.HierPlay

/-!
# A promised level is kept on a hierarchy of models

`Trial/Rules/Promise.lean` says for a model in rounds when a level for the present goal can be
promised, and how well the proposed rule keeps it. This file says the same on a hierarchy of models
(`SafeAgents/Rules/HierProposal.lean`), where moves have durations and other models take over.

A **promise** for a goal (`HierProposal.Promise`) is a number `y(s)` for every situation:

* where a hand-over is due, at most its mean after the hand-over;
* where the goal is attained, at most 1; at the edge otherwise, at most 0;
* where the robot chooses, at most the level of the rule, and some action hands the level on: the
  discounted chance of the next waypoint times the promise there is at least the level. The action
  may cost at most `e` on the other parts of the rule and forgo at most `U` units of assistance.

**`Promise.kept`**: under the rule the principal's chance is at least `y(s) − k(s)·c`, with
`c = (α·U + log n + e)/b_G` and `k(s)` a bound of the number of choices on the way to the goal.

`bestAttain` is the best chance if the robot takes only listed actions, computed from the edge
backwards, and `best_kept` says that the rule gives the fraction `θ` of it up to the same loss, if
the level is `θ` times the best that a listed action gives.

**Where this is weak.** As in rounds: the promise is for one goal, all chances are those of the
robot's models, and the other parts of the rule must cost little for the actions that hand the
promise on. The chance `C(s)` is that of a principal who pursues the goal by its waypoints.
-/

namespace SafeAgents

open Hierarchy Constrained OpenHier
open Responsibility (lmax le_lmax exists_lmax_eq lmax_congr)

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

namespace HierProposal

variable (D : HierProposal H A Ar B Γ Θ ι St)

/-! ### Promises -/

/-- **What an action costs on the other parts of the rule**: long-term power, the overseer's means,
and harm.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `[Fintype H]`: finitely many humans
* `D`: the data
* `b`, `κ`, `ε`, `harm`, `r`, `m`: as in `HierProposal.cost`
* `p`: the policy
* `s`, `a`: the situation and the action

The result is `b_L (r − Q_r)⁺ + b_S (E M − m)⁺ + b_R ρ`, a real number. -/
noncomputable def otherCost [Fintype H] (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  b.power (r p s) * max 0 (r p s - D.hier.Q p s a) +
    b.steer * max 0 (D.unpreventedAfter κ ε p s a - m p s) + b.harm * harm p s a

/-- **A bound of the number of choices on the way to a goal**: it does not rise at a hand-over, and
it falls with every step to the next waypoint of the goal.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data
* `γ`: the goal
* `k`: the bound, for each situation

The result is a proposition. The rank is such a bound (`steps_rank`). -/
structure Steps (γ : Γ) (k : Sit ι St → ℕ) : Prop where
  /-- a hand-over does not raise the bound

  * `s`, `μ`, `hμ`: a situation where a hand-over is due, and its law
  * `s'`: a situation that may be handed over to -/
  hand : ∀ s μ, D.hier.base.hand s = some μ → ∀ s' ∈ μ.support, k s' ≤ k s
  /-- a step to the next waypoint lowers the bound

  * `ix`, `up`: a situation where the robot chooses -/
  way : ∀ (ix : Σ i, St i) (up : Sit ι St), D.hier.Moves (ix :: up) →
    k ((⟨ix.1, (D.aim γ ix.1 ix.2 up).2⟩ : Σ i, St i) :: up) < k (ix :: up)

/-- **The discounted chance of the next waypoint is at most 1.** This holds if no duration is
negative and the chances of a waypoint add up to at most 1.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data
* `γ`: the goal

The result is a proposition. -/
def Discounts (γ : Γ) : Prop := ∀ (ix : Σ i, St i) (up : Sit ι St), D.hier.Moves (ix :: up) →
  ∀ a ∈ D.hier.base.menuAt (ix :: up),
    Meas.expect (D.hier.aimOf ix.1 D.principal ix.2 (D.aim γ ix.1 ix.2 up) a)
      (expFactor D.hier.par.ωH) ≤ 1

/-- **A promise for a goal** on a hierarchy of models: numbers that can be handed on from each
situation to the next.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `[Fintype H]`: finitely many humans
* `D`: the data; `D.enough` is the level that the rule reads
* `b`, `κ`, `ε`, `harm`, `r`, `m`: as in `HierProposal.cost`
* `p`: the policy, read by the other parts of the rule
* `γ`: the goal
* `U`: a bound of the assistance that the actions which hand the promise on forgo
* `e`: a bound of what these actions cost on the other parts
* `n`: a bound of the number of actions
* `y`: the promise, a chance for every situation

The result is a proposition. -/
structure Promise [Fintype H] (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (γ : Γ) (U e : ℝ) (n : ℕ) (y : Sit ι St → ℝ) : Prop where
  /-- where a hand-over is due, the promise is at most its mean after it

  * `s`, `μ`: the situation and the law of the hand-over -/
  hand : ∀ s μ, D.hier.base.hand s = some μ → y s ≤ Meas.expect μ y
  /-- where the goal is attained, at most 1 is promised

  * `s`: the situation -/
  met : ∀ s, D.hier.base.hand s = none → D.met γ s = true → y s ≤ 1
  /-- at the edge without the goal, nothing is promised

  * `s`: the situation -/
  edge : ∀ s, D.hier.base.hand s = none → D.hier.base.atEdge s = true → D.met γ s = false → y s ≤ 0
  /-- where the robot chooses, if something is promised, the present goal is this goal, the promise
  is at most the level, and some action hands the level on

  * `s`: the situation -/
  step : ∀ s, D.hier.Moves s → D.met γ s = false → 0 < y s →
    D.goal s = γ ∧ y s ≤ D.enough s ∧ (D.hier.base.menuAt s).card ≤ n ∧
      ∃ a ∈ D.hier.base.menuAt s, D.enough s ≤ D.step γ a y s ∧
        D.otherCost b κ ε harm r m p s a ≤ e ∧
        ∀ c ∈ D.hier.base.menuAt s, D.assist p s c - D.assist p s a ≤ U

variable {D}

/-- the rank bounds the number of choices on the way to a goal.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `γ`: the goal

The result is the proposition for the rank. -/
theorem steps_rank (hD : D.Ok) (γ : Γ) : D.Steps γ D.hier.base.rank where
  hand := fun s μ hμ s' hs' => (hD.hier.hand s μ hμ s' hs').le
  way := fun ix up hs => hD.hier.way ix.1 ix.2 up hs.1 hs.2 D.principal _
    (hD.aim γ ix.1 ix.2 up hs)

/-- the cost is the loss on the present goal and the cost of the other parts.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `[Fintype H]`: finitely many humans
* `D`: the data (implicit)
* `b`, `κ`, `ε`, `harm`, `r`, `m`: as in `HierProposal.cost`
* `p`, `s`, `a`: the policy, the situation and the action

The result is the equation. -/
theorem cost_eq_other [Fintype H] (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : D.cost b κ ε harm r m p s a =
      b.aspire * max 0 (D.enough s - D.reach p s a) + D.otherCost b κ ε harm r m p s a := by
  rw [cost, otherCost]
  ring

/-- where the robot chooses and the goal is not attained, the chance is the mean, over the robot's
action, of the chance after the action.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `γ`: the goal
* `p`: the policy
* `s`, `hs`, `hm`: a situation where the robot chooses and the goal is not attained

The result is the equation. -/
theorem attain_move (hD : D.Ok) (γ : Γ) (p : Sit ι St → Ar → ℝ) {s : Sit ι St}
    (hs : D.hier.Moves s) (hm : D.met γ s = false) : D.attain γ p s =
      meanAct (D.hier.base.menuAt s) (p s) fun a => D.step γ a (D.attain γ p) s := by
  conv_lhs => rw [attain, back_move _ _ p hs]
  simp only [hm, Bool.false_eq_true, ite_false]
  refine Finset.sum_congr rfl fun a _ => congrArg (p s a * ·) ?_
  exact step_congr hD γ a hs fun s' h => ite_eq_left h

/-- a step with a value that is at most another one, up to a loss.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`, `hS`: the data, with the signs of the metric
* `γ`, `hd`: a goal whose waypoints have discounted chances of at most 1
* `ix`, `up`, `hs`: a situation where the robot chooses
* `a`, `ha`: an action of its menu
* `y`, `v`: two values
* `c`, `hc`: the loss, not negative
* `h`: at the next waypoint the first value is at most the second one plus the loss

The result is the same for the values of the step. -/
theorem step_le_add (hS : D.hier.Sound) {γ : Γ} (hd : D.Discounts γ) {ix : Σ i, St i}
    {up : Sit ι St} (hs : D.hier.Moves (ix :: up)) {a : Ar}
    (ha : a ∈ D.hier.base.menuAt (ix :: up)) {y v : Sit ι St → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : y ((⟨ix.1, (D.aim γ ix.1 ix.2 up).2⟩ : Σ i, St i) :: up) ≤
      v ((⟨ix.1, (D.aim γ ix.1 ix.2 up).2⟩ : Σ i, St i) :: up) + c) :
    D.step γ a y (ix :: up) ≤ D.step γ a v (ix :: up) + c := by
  have h0 : 0 ≤ Meas.expect (D.hier.aimOf ix.1 D.principal ix.2 (D.aim γ ix.1 ix.2 up) a)
      (expFactor D.hier.par.ωH) :=
    Meas.expect_nonneg (hS.aim _ _ _ _ _) fun _ _ => (Real.exp_pos _).le
  have h1 := hd ix up hs a ha
  have h2 := mul_le_mul_of_nonneg_left h h0
  have h3 := mul_le_mul_of_nonneg_right h1 hc
  show Meas.expect _ _ * y _ ≤ Meas.expect _ _ * v _ + c
  linarith

/-- **A promise is kept on a hierarchy of models, up to a known loss.** Under the rule the
principal's chance is at least the promise less `k(s)·c`, with `c = (α·U + log n + e)/b_G`.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `[Fintype H]`: finitely many humans
* `D`, `hD`, `hS`: the data, with their laws and the signs of the metric
* `b`, `hα`, `hb`, `hL`, `hM`: the strengths: that of assistance is not negative, that of the
  present goal is positive, those of long-term power and of the overseer's means are not negative
* `κ`, `ε`, `harm`, `r`, `m`: as in `HierProposal.cost`
* `p`, `hp`: a policy that obeys the rule
* `hR`: no weighted contribution to harm is negative
* `γ`, `hd`: a goal whose waypoints have discounted chances of at most 1
* `U`, `hU`: a bound of the assistance forgone, not negative
* `e`, `he`: a bound of the cost on the other parts, not negative
* `n`, `hn`: a bound of the number of actions, at least 1
* `k`, `hk`: a bound of the number of choices on the way to the goal
* `y`, `hY`: the promise
* `s`: the situation

The result is `y(s) − k(s)·c ≤ C(s)`. -/
theorem Promise.kept [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {b : Strengths}
    (hα : 0 ≤ b.alpha) (hb : 0 < b.aspire) {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    {p : Sit ι St → Ar → ℝ} (hL : ∀ s, 0 ≤ b.power (r p s)) (hM : 0 ≤ b.steer)
    (hp : D.Obeys b κ ε harm r m p)
    (hR : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, 0 ≤ b.harm * harm p s a) {γ : Γ}
    (hd : D.Discounts γ) {U : ℝ} (hU : 0 ≤ U) {e : ℝ} (he : 0 ≤ e) {n : ℕ} (hn : 1 ≤ n)
    {k : Sit ι St → ℕ} (hk : D.Steps γ k) {y : Sit ι St → ℝ}
    (hY : D.Promise b κ ε harm r m p γ U e n y) (s : Sit ι St) :
    y s - k s * ((b.alpha * U + Real.log n + e) / b.aspire) ≤ D.attain γ p s := by
  have hK : 0 ≤ b.alpha * U + Real.log n + e :=
    add_nonneg (add_nonneg (mul_nonneg hα hU) (Real.log_nonneg (by exact_mod_cast hn))) he
  set K := b.alpha * U + Real.log n + e with hKd
  have hc : 0 ≤ K / b.aspire := div_nonneg hK hb.le
  have hkc : ∀ s, 0 ≤ (k s : ℝ) * (K / b.aspire) := fun s => mul_nonneg (Nat.cast_nonneg _) hc
  -- the chance is not negative
  have h0 : ∀ s, 0 ≤ D.attain γ p s := fun s => by
    refine hier_induction hD.hier (T := fun s => 0 ≤ D.attain γ p s) (fun s μ hμ ih => ?_)
      (fun s hs hed => ?_) (fun s hs ih => ?_) s
    · rw [attain, back_hand hD.hier _ _ p hμ]
      exact Meas.expect_nonneg (hS.handed s μ hμ).1 ih
    · rw [attain, back_edge _ _ p hs hed]
      split_ifs <;> norm_num
    · cases hm : D.met γ s with
      | true =>
        rw [attain, back_move _ _ p hs]
        simp only [hm, ite_true]
        exact zero_le_one
      | false =>
        have hq : p s ∈ lawsOn (D.hier.base.menuAt s).toList := (hp s hs).1
        rw [attain_move hD γ p hs hm, ← meanAct_const hq 0]
        refine meanAct_mono hq fun a ha => ?_
        match s, hs, ih, ha with
        | [], _, _, _ => exact le_rfl
        | ix :: up, hs, ih, _ =>
          exact mul_nonneg
            (Meas.expect_nonneg (hS.aim _ _ _ _ _) fun _ _ => (Real.exp_pos _).le)
            (ih _ ((steps_rank hD γ).way ix up hs))
  refine hier_induction hD.hier (T := fun s => y s - k s * (K / b.aspire) ≤ D.attain γ p s)
    (fun s μ hμ ih => ?_) (fun s hs hed => ?_) (fun s hs ih => ?_) s
  · -- a hand-over
    have hP := hS.handed s μ hμ
    have h1 : Meas.expect μ y ≤ Meas.expect μ fun s' =>
        D.attain γ p s' + k s * (K / b.aspire) := Meas.expect_mono hP.1 fun s' hs' => by
      have h2 := ih s' hs'
      have h3 : (k s' : ℝ) * (K / b.aspire) ≤ k s * (K / b.aspire) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk.hand s μ hμ s' hs') hc
      linarith
    rw [Meas.expect_add_fun, SafeAgents.expect_const, hP.2, one_mul] at h1
    have h4 : D.attain γ p s = Meas.expect μ (D.attain γ p) := back_hand hD.hier _ _ p hμ
    rw [h4]
    linarith [hY.hand s μ hμ]
  · -- the edge
    rw [attain, back_edge _ _ p hs hed]
    cases hm : D.met γ s with
    | true => simp only [ite_true]; linarith [hY.met s hs hm, hkc s]
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      linarith [hY.edge s hs hed hm, hkc s]
  · cases hm : D.met γ s with
    | true =>
      rw [attain, back_move _ _ p hs]
      simp only [hm, ite_true]
      linarith [hY.met s hs.1 hm, hkc s]
    | false =>
      rcases le_or_gt (y s) 0 with h | h
      · linarith [h0 s, hkc s]
      obtain ⟨hgs, hy, hcard, a, ha, hG, ho, hu⟩ := hY.step s hs hm h
      have hq : p s ∈ lawsOn (D.hier.base.menuAt s).toList := (hp s hs).1
      -- the action that hands the level on reaches the level up to the later losses
      have h3 : 1 ≤ k s ∧ D.enough s ≤ D.reach p s a + ((k s : ℝ) - 1) * (K / b.aspire) := by
        match s, hs, ih, ha, hG, hgs, h, hy with
        | [], _, _, _, hG, _, h, hy =>
          exact absurd (hG.trans (le_refl (0 : ℝ))) (not_le.2 (h.trans_le hy))
        | ix :: up, hs, ih, ha, hG, hgs, _, _ =>
          have hw := hk.way ix up hs
          have h5 := ih _ ((steps_rank hD γ).way ix up hs)
          have h6 : ((k ((⟨ix.1, (D.aim γ ix.1 ix.2 up).2⟩ : Σ i, St i) :: up) : ℕ) : ℝ) ≤
              (k (ix :: up) : ℝ) - 1 := by
            have : k ((⟨ix.1, (D.aim γ ix.1 ix.2 up).2⟩ : Σ i, St i) :: up) + 1 ≤ k (ix :: up) := hw
            have h7 : ((k ((⟨ix.1, (D.aim γ ix.1 ix.2 up).2⟩ : Σ i, St i) :: up) + 1 : ℕ) : ℝ) ≤
              (k (ix :: up) : ℝ) := by exact_mod_cast this
            push_cast at h7
            linarith
          have h1k : 1 ≤ k (ix :: up) := (Nat.zero_le _).trans_lt hw
          refine ⟨h1k, hG.trans ?_⟩
          rw [reach, hgs]
          refine step_le_add hS hd hs ha (mul_nonneg (by
            have : (1 : ℝ) ≤ k (ix :: up) := by exact_mod_cast h1k
            linarith) hc) ?_
          have h8 := mul_le_mul_of_nonneg_right h6 hc
          linarith
      obtain ⟨h1k, h3⟩ := h3
      have h1k' : (1 : ℝ) ≤ k s := by exact_mod_cast h1k
      have h8 : max 0 (D.enough s - D.reach p s a) ≤ ((k s : ℝ) - 1) * (K / b.aspire) :=
        max_le (mul_nonneg (by linarith) hc) (by linarith)
      -- one choice: the expected shortfall
      have h9 := cost_le_of hα hp hs ha hu hcard
      rw [cost_eq_other] at h9
      have h10 : meanAct (D.hier.base.menuAt s) (p s) (fun c =>
          b.aspire * D.enough s + -b.aspire * D.reach p s c) ≤
            meanAct (D.hier.base.menuAt s) (p s) (D.cost b κ ε harm r m p s) :=
        meanAct_mono hq fun c hc' => by
          rw [cost_eq_other]
          have h5 : 0 ≤ D.otherCost b κ ε harm r m p s c :=
            add_nonneg (add_nonneg (mul_nonneg (hL s) (le_max_left _ _))
              (mul_nonneg hM (le_max_left _ _))) (hR s hs c hc')
          have h6 := mul_le_mul_of_nonneg_left (le_max_right 0 (D.enough s - D.reach p s c)) hb.le
          linarith
      rw [meanAct_lin, meanAct_const hq] at h10
      have h11 : D.attain γ p s = meanAct (D.hier.base.menuAt s) (p s) (D.reach p s) := by
        rw [attain_move hD γ p hs hm]
        exact Finset.sum_congr rfl fun c _ => by rw [reach, hgs]
      have h12 := mul_le_mul_of_nonneg_left h8 hb.le
      have h13 : b.aspire * (((k s : ℝ) - 1) * (K / b.aspire)) + K =
          b.aspire * ((k s : ℝ) * (K / b.aspire)) := by
        field_simp
        ring
      have h14 : b.aspire * (D.enough s - D.attain γ p s) ≤
          b.aspire * ((k s : ℝ) * (K / b.aspire)) := by
        rw [← h13, h11, hKd]
        rw [hKd] at h12
        linarith
      have h15 := le_of_mul_le_mul_left h14 hb
      linarith

/-! ### The best chance with listed actions -/

/-- **The best chance** that the principal attains the goal if the robot takes only the listed
actions, on a hierarchy of models.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data
* `act`: the listed actions in each situation
* `γ`: the goal

The result is a number for every situation: the mean after a hand-over; 1 where the goal is
attained; 0 at the edge otherwise; and before that the greatest value of a step with a listed
action. -/
noncomputable def bestAttain (D : HierProposal H A Ar B Γ Θ ι St) (act : Sit ι St → List Ar)
    (γ : Γ) : Sit ι St → ℝ :=
  D.hier.back (fun s => if D.met γ s then 1 else 0) (fun _ s v => if D.met γ s then 1 else
    lmax (fun a => D.step γ a v s) (act s)) fun _ _ => 0

/-- **The best level**: the greatest chance after a listed action, if only listed actions are taken
later.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data
* `act`: the listed actions in each situation
* `γ`: the goal
* `s`: the situation

The result is a real number. -/
noncomputable def bestLevel (D : HierProposal H A Ar B Γ Θ ι St) (act : Sit ι St → List Ar) (γ : Γ)
    (s : Sit ι St) : ℝ := lmax (fun a => D.step γ a (D.bestAttain act γ) s) (act s)

/-- where the robot chooses and the goal is not attained, the best chance is the best level.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `act`: the listed actions in each situation
* `γ`: the goal
* `s`, `hs`, `hm`: a situation where the robot chooses and the goal is not attained

The result is the equation. -/
theorem bestAttain_move (hD : D.Ok) (act : Sit ι St → List Ar) (γ : Γ) {s : Sit ι St}
    (hs : D.hier.Moves s) (hm : D.met γ s = false) :
    D.bestAttain act γ s = D.bestLevel act γ s := by
  conv_lhs => rw [bestAttain, back_move _ _ _ hs]
  simp only [hm, Bool.false_eq_true, ite_false]
  exact lmax_congr _ fun a _ => step_congr hD γ a hs fun s' h => ite_eq_left h

/-- the best chance lies between 0 and 1.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`, `hD`, `hS`: the data, with their laws and the signs of the metric
* `act`, `hact`: listed actions, some of each menu
* `γ`, `hd`: a goal whose waypoints have discounted chances of at most 1
* `s`: the situation

The result is both inequalities. -/
theorem bestAttain_range (hD : D.Ok) (hS : D.hier.Sound) {act : Sit ι St → List Ar}
    (hact : ∀ s, D.hier.Moves s → act s ≠ [] ∧ ∀ a ∈ act s, a ∈ D.hier.base.menuAt s) {γ : Γ}
    (hd : D.Discounts γ) (s : Sit ι St) : 0 ≤ D.bestAttain act γ s ∧ D.bestAttain act γ s ≤ 1 := by
  refine hier_induction hD.hier (T := fun s => 0 ≤ D.bestAttain act γ s ∧ D.bestAttain act γ s ≤ 1)
    (fun s μ hμ ih => ?_) (fun s hs hed => ?_) (fun s hs ih => ?_) s
  · have hP := hS.handed s μ hμ
    rw [bestAttain, back_hand hD.hier _ _ _ hμ]
    refine ⟨Meas.expect_nonneg hP.1 fun s' hs' => (ih s' hs').1, ?_⟩
    refine (Meas.expect_mono hP.1 fun s' hs' => (ih s' hs').2).trans (le_of_eq ?_)
    rw [SafeAgents.expect_const, hP.2, one_mul]
  · rw [bestAttain, back_edge _ _ _ hs hed]
    split_ifs <;> norm_num
  · cases hm : D.met γ s with
    | true =>
      rw [bestAttain, back_move _ _ _ hs]
      simp only [hm, ite_true]
      norm_num
    | false =>
      rw [bestAttain_move hD act γ hs hm, bestLevel]
      obtain ⟨a, ha, e⟩ := exists_lmax_eq (fun a => D.step γ a (D.bestAttain act γ) s) (hact s hs).1
      rw [e]
      have ha' := (hact s hs).2 a ha
      match s, hs, ih, ha' with
      | [], _, _, _ => exact ⟨le_rfl, zero_le_one⟩
      | ix :: up, hs, ih, ha' =>
        have h1 := ih _ ((steps_rank hD γ).way ix up hs)
        have h2 : 0 ≤ Meas.expect (D.hier.aimOf ix.1 D.principal ix.2 (D.aim γ ix.1 ix.2 up) a)
            (expFactor D.hier.par.ωH) :=
          Meas.expect_nonneg (hS.aim _ _ _ _ _) fun _ _ => (Real.exp_pos _).le
        exact ⟨mul_nonneg h2 h1.1, (mul_le_of_le_one_right h2 h1.2).trans (hd ix up hs a ha')⟩

/-- **The rule gives a fraction of the best chance on a hierarchy of models, up to a known loss.**
The level of the rule reads only the models: it is the fraction `θ` of the best level with the
listed actions.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `[Fintype H]`: finitely many humans
* `D`, `hD`, `hS`, `b`, `hα`, `hb`, `κ`, `ε`, `harm`, `r`, `m`, `p`, `hL`, `hM`, `hp`, `hR`, `γ`,
  `hd`: as in `Promise.kept`
* `act`, `hact`: listed actions, some of each menu
* `θ`, `hθ`: the fraction, at most 1
* `hgoal`: where something is promised, the present goal is this goal
* `hy`: the level of the rule is the fraction of the best level
* `U`, `hU0`, `hU`: no listed action forgoes more than `U` units of assistance, `0 ≤ U`
* `e`, `he`, `ho`: the listed actions cost at most `e` on the other parts, `0 ≤ e`
* `n`, `hn0`, `hn`: a bound of the number of actions, at least 1
* `k`, `hk`: a bound of the number of choices on the way to the goal
* `s`: the situation

The result is `θ·B(s) − k(s)·(α·U + log n + e)/b_G ≤ C(s)`. -/
theorem best_kept [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {b : Strengths}
    (hα : 0 ≤ b.alpha) (hb : 0 < b.aspire) {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    {p : Sit ι St → Ar → ℝ} (hL : ∀ s, 0 ≤ b.power (r p s)) (hM : 0 ≤ b.steer)
    (hp : D.Obeys b κ ε harm r m p)
    (hR : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, 0 ≤ b.harm * harm p s a) {γ : Γ}
    (hd : D.Discounts γ) {act : Sit ι St → List Ar}
    (hact : ∀ s, D.hier.Moves s → act s ≠ [] ∧ ∀ a ∈ act s, a ∈ D.hier.base.menuAt s) {θ : ℝ}
    (hθ : θ ≤ 1)
    (hgoal : ∀ s, D.hier.Moves s → D.met γ s = false → 0 < θ * D.bestAttain act γ s → D.goal s = γ)
    (hy : ∀ s, D.hier.Moves s → D.met γ s = false → D.enough s = θ * D.bestLevel act γ s) {U : ℝ}
    (hU0 : 0 ≤ U) (hU : ∀ s, D.hier.Moves s → ∀ a ∈ act s, ∀ c ∈ D.hier.base.menuAt s,
      D.assist p s c - D.assist p s a ≤ U) {e : ℝ} (he : 0 ≤ e)
    (ho : ∀ s, D.hier.Moves s → ∀ a ∈ act s, D.otherCost b κ ε harm r m p s a ≤ e) {n : ℕ}
    (hn0 : 1 ≤ n) (hn : ∀ s, D.hier.Moves s → (D.hier.base.menuAt s).card ≤ n)
    {k : Sit ι St → ℕ} (hk : D.Steps γ k) (s : Sit ι St) :
    θ * D.bestAttain act γ s - k s * ((b.alpha * U + Real.log n + e) / b.aspire) ≤
      D.attain γ p s := by
  refine Promise.kept hD hS hα hb hL hM hp hR hd hU0 he hn0 hk
    (y := fun s => θ * D.bestAttain act γ s) ⟨fun s μ hμ => ?_, fun s _ _ => ?_,
      fun s hs hed hm => ?_, fun s hs hm hpos => ?_⟩ s
  · rw [show D.bestAttain act γ s = Meas.expect μ (D.bestAttain act γ) from
      back_hand hD.hier _ _ _ hμ, ← smul_eq_mul, ← Meas.expect_smul_fun]
    exact le_rfl
  · have h1 := bestAttain_range hD hS hact hd s
    exact (mul_le_of_le_one_left h1.1 hθ).trans h1.2
  · rw [bestAttain, back_edge _ _ _ hs hed]
    simp only [hm, Bool.false_eq_true, ite_false, mul_zero, le_refl]
  · obtain ⟨a, ha, e'⟩ := exists_lmax_eq (fun a => D.step γ a (D.bestAttain act γ) s) (hact s hs).1
    refine ⟨hgoal s hs hm hpos, le_of_eq ?_, hn s hs, a, (hact s hs).2 a ha, le_of_eq ?_,
      ho s hs a ha, hU s hs a ha⟩
    · rw [bestAttain_move hD act γ hs hm, hy s hs hm]
    · rw [hy s hs hm, bestLevel, e']
      match s with
      | [] => exact mul_zero θ
      | ix :: up => exact mul_left_comm θ _ _

end HierProposal

end SafeAgents
