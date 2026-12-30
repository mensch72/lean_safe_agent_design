import Trial.Power.Axioms.TwoRatesBanPlan
import SafeAgents.Rules.ConstrainedFacts
import SafeAgents.Rules.Proposal
import SafeAgents.Rules.ProposalRefs

/-!
# Two rates: what the candidate rules do on the stock

`notes/two-rates.md`, Section 11. The least-loss plans of Theorem C (`roundCandV`,
`roundBanCandV`) are comparison objects of the candidate metric: they say what the metric
rewards. They are **not** rules for the robot, which decides step by step. This file computes what
the project's candidate rules do on the same stock.

* **`obey_pos`**: under the proposed rule `Proposal.Obeys` every action of the robot's menu has a
  strictly positive probability (the softmax has a positive numerator and a positive sum). So the
  rule never bans an action: on the two-rates stock it never reproduces the ban of a least-loss
  plan; it only makes use unlikely. **`obey_lt_one`**: where there are two different actions, no
  action is certain either. **`obey_odds`**: the ratio of the probabilities of two actions is
  `exp` of the difference of their scores. **`obey_power_pref`**: when all the other parts of the
  score agree and the strength of the restraint of power is not negative, the rule never gives the
  action with the lower long-term power the higher probability. **`refOf_softMax_le`**: the
  soft-maximum reference `Proposal.refOf L (softMax β · ·)` is at least the long-term power after
  every action, so the shortfall in the score is active.
* **`roundL`**: the long-term power of a plan in bits, `L = −logb 2 (roundLoss g θ K V)`. It is
  antitone in the loss (`roundL_le_iff`), so a least-loss plan maximises `L`: **`exists_roundL_max`** (every `K`-round
  stock), **`roundCandV_roundL`** (no ban) and **`roundBanV2_roundL`** (ban in two rounds).
* **`roundTailL`, `roundTailL_shiftUse_lt`**: the long-term power from date 1 on of a profile over
  `K` rounds; shifting use from date 1 to date 0 (`shiftUse a 0 δ V`, `δ > 0`) lowers it strictly.
  So the restraint of power in the candidate rule always works against using early.
* **`twoRoundChoice`**: the choice at the first date of a two-round stock between two plans, read
  through the two long-term powers `ℓhold` (hold: a plan that uses nothing at date 0, for example
  `roundBanV2`) and `ℓuse` (use). **`twoRoundChoice_net_sub`**: with equal assistance and a
  reference `r` at least both powers, the difference of the net scores of the one-state rule family
  `Par` is `(B(r) + (1 − w(r)) β_P) (ℓhold − ℓuse)`; **`twoRoundChoice_odds`** gives the odds as
  `exp` of that. So the rule prefers the action with the higher long-term power.
  **`twoRoundChoice_le_of_le`** (and **`twoRoundChoice_lt_of_lt`**): with equal assistance and a
  reference at least both powers the rule prefers the action of greater long-term power;
  **`shiftUse_pref`**: at any date of a `K`-round stock it weakly prefers not to shift use to
  date 0; **`twoRoundChoice_ban_le`**: in the ban regime (`1 ≤ a + g a^(θ+1)`, where `roundBanV2` has least
  loss) the rule weakly prefers holding; **`twoRoundChoice_use_le`**: when there is no ban
  (`a + g a^(θ+1) < 1`, where `roundCandV` has least loss) it weakly prefers using as `roundCandV`
  does. In both cases use keeps a strictly positive probability (`law_pos`).
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- **The proposed rule gives every available action a positive probability.** The probability of
`a` in the menu at a state that is not terminal is `exp(score a)` divided by a sum of exponentials,
so it is positive. The rule never excludes an action; on the two-rates stock it never bans use at a
date, it only makes it unlikely.

* `D`: the data of the rule
* `b`, `v`: the strengths and the versions
* `p`: the behaviour
* `hp`: the behaviour follows the rule
* `s`: the state
* `hs`: the state is not terminal
* `a`: the action

The result is `0 < p s a`. No law of the model is needed: the action is in the menu, so the
normalising sum is not empty. -/
theorem obey_pos {D : Proposal n St Ar Ah Γ Θ}
    {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ} (hp : D.Obeys b v p)
    {s : St} (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    0 < p s a := by
  rw [(hp s hs).2 a ha]
  exact div_pos (Real.exp_pos _) (sum_exp_pos (List.ne_nil_of_mem ha) _)

/-- **The odds of two available actions** under the proposed rule are `exp` of the difference of
their scores: `p s a / p s a' = exp (score s a − score s a')`.

* `D`: the data of the rule
* `b`, `v`: the strengths and the versions
* `p`: the behaviour
* `hp`: the behaviour follows the rule
* `s`: the state
* `hs`: the state is not terminal
* `a`, `a'`: two actions of the menu

The result is that ratio. -/
theorem obey_odds {D : Proposal n St Ar Ah Γ Θ}
    {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ} (hp : D.Obeys b v p)
    {s : St} (hs : D.model.terminal s = false) {a a' : Ar}
    (ha : a ∈ D.model.robotMenu s) (ha' : a' ∈ D.model.robotMenu s) :
    p s a / p s a' =
      Real.exp (D.score b v (D.policy p) s a - D.score b v (D.policy p) s a') := by
  rw [(hp s hs).2 a ha, (hp s hs).2 a' ha']
  have hS : ((D.model.robotMenu s).map fun c => Real.exp (D.score b v (D.policy p) s c)).sum ≠ 0 :=
    (sum_exp_pos (List.ne_nil_of_mem ha) _).ne'
  rw [div_div_div_cancel_right₀ hS, ← Real.exp_sub]

/-- Two terms of a list with nonnegative images have sum at most the sum of the images. -/
theorem two_le_sum_map {A : Type*} {f : A → ℝ} :
    ∀ {l : List A}, (∀ x ∈ l, 0 ≤ f x) → ∀ {a a' : A}, a ∈ l → a' ∈ l → a ≠ a' →
      f a + f a' ≤ (l.map f).sum := by
  intro l
  induction l with
  | nil => intro _ a a' ha; cases ha
  | cons x xs ih =>
    intro hf a a' ha ha' hne
    have hx : 0 ≤ f x := hf x (by simp)
    have hxs : ∀ y ∈ xs, 0 ≤ f y := fun y hy => hf y (by simp [hy])
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 ha with rfl | haxs
    · have ha'xs : a' ∈ xs := (List.mem_cons.1 ha').resolve_left (Ne.symm hne)
      have h1 : f a' ≤ (xs.map f).sum :=
        List.single_le_sum (l := xs.map f) (fun y hy => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
          exact hxs z hz) (f a') (List.mem_map.2 ⟨a', ha'xs, rfl⟩)
      linarith
    · rcases List.mem_cons.1 ha' with rfl | ha'xs
      · have h1 : f a ≤ (xs.map f).sum :=
          List.single_le_sum (l := xs.map f) (fun y hy => by
            obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
            exact hxs z hz) (f a) (List.mem_map.2 ⟨a, haxs, rfl⟩)
        linarith
      · have h1 := ih hxs haxs ha'xs hne
        linarith

/-- **No available action is ever certain** where there are two different actions: its probability
is strictly below 1, because another action has positive probability.

* `D`, `b`, `v`, `p`, `hp`, `s`, `hs`: as in `obey_pos`
* `a`, `a'`: two different actions of the menu

The result is `p s a < 1`. -/
theorem obey_lt_one {D : Proposal n St Ar Ah Γ Θ}
    {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ} (hp : D.Obeys b v p)
    {s : St} (hs : D.model.terminal s = false) {a a' : Ar}
    (ha : a ∈ D.model.robotMenu s) (ha' : a' ∈ D.model.robotMenu s) (hne : a ≠ a') :
    p s a < 1 := by
  rw [(hp s hs).2 a ha]
  have hS : 0 < ((D.model.robotMenu s).map fun c => Real.exp (D.score b v (D.policy p) s c)).sum :=
    sum_exp_pos (List.ne_nil_of_mem ha) _
  rw [div_lt_one hS]
  have hle := two_le_sum_map (f := fun c => Real.exp (D.score b v (D.policy p) s c))
    (fun c _ => (Real.exp_pos _).le) ha ha' hne
  have hpos := Real.exp_pos (D.score b v (D.policy p) s a')
  linarith

/-- **The soft rule never prefers the action of lower long-term power** when all the other parts
of the score agree. If two actions have the same assistance value, the same capability for the
present goal, the same mass of what the overseer cannot prevent and the same contribution to harm,
if the strength of the restraint of power is not negative, and if the long-term power after the
second action is at most that after the first, then the probability of the second action is at
most that of the first. In the two-rates stock this is the pull of the rule towards holding.

* `D`, `b`, `v`, `p`, `hp`, `s`, `hs`: as in `obey_pos`
* `a`, `a'`: two actions of the menu
* `h1` to `h4`: the other parts of the score agree on the two actions
* `h5`: the long-term power after `a'` is at most that after `a`
* `hβ`: the strength of the restraint of power is not negative

The result is `p s a' ≤ p s a`. -/
theorem obey_power_pref {D : Proposal n St Ar Ah Γ Θ}
    {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ} (hp : D.Obeys b v p)
    {s : St} (hs : D.model.terminal s = false) {a a' : Ar}
    (ha : a ∈ D.model.robotMenu s) (ha' : a' ∈ D.model.robotMenu s)
    (h1 : D.assist (D.policy p) s a = D.assist (D.policy p) s a')
    (h2 : D.reach (D.policy p) s a = D.reach (D.policy p) s a')
    (h3 : D.after (v.steer (D.policy p)) s a = D.after (v.steer (D.policy p)) s a')
    (h4 : v.harm (D.policy p) s a = v.harm (D.policy p) s a')
    (h5 : D.after (v.lp.val D.model (D.policy p) D.who) s a' ≤
      D.after (v.lp.val D.model (D.policy p) D.who) s a)
    (hβ : 0 ≤ b.power (v.ref (D.policy p) s)) :
    p s a' ≤ p s a := by
  have hb : 0 < p s a' := obey_pos hp hs ha'
  have hscore : D.score b v (D.policy p) s a' ≤ D.score b v (D.policy p) s a := by
    unfold Proposal.score
    rw [h1, h2, h3, h4]
    have hm : max 0 (v.ref (D.policy p) s -
          D.after (v.lp.val D.model (D.policy p) D.who) s a) ≤
        max 0 (v.ref (D.policy p) s - D.after (v.lp.val D.model (D.policy p) D.who) s a') :=
      max_le_max_left 0 (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hm hβ
    linarith
  have hge : 1 ≤ p s a / p s a' := by
    rw [obey_odds hp hs ha ha']
    exact Real.one_le_exp (sub_nonneg.2 hscore)
  exact (one_le_div hb).mp hge

/-- **The soft-maximum reference is at least the long-term power after every action**: for the
reference `Proposal.refOf L (softMax β · ·)` with `β > 0`, each `D.after (L.val …) s a` of a menu
action is at most `ref π s` (`le_softMax`), so the shortfall in the score of an action is active
and the score reads `D.after (L.val …) s a` linearly. -/
theorem refOf_softMax_le {D : Proposal n St Ar Ah Γ Θ} [DecidableEq St] {L : RoundLPObject ℝ}
    {β : ℝ} (hβ : 0 < β) {π : St → FinDist ℝ Ar} {s : St} {a : Ar}
    (ha : a ∈ D.model.robotMenu s) :
    D.after (L.val D.model π D.who) s a ≤
      D.refOf L (fun c => softMax β c.menu c.after) π s := by
  unfold Proposal.refOf
  have h := le_softMax (β := β) hβ
    (fun b => (roundPoint D.model L D.who π (fun _ => 0) 0 s).after b) ha
  exact h

end SafeAgents.Constrained

namespace SafeAgents.TwoRates

open Finset
open SafeAgents.Constrained

/-- **The long-term power of a plan in bits**: `L = −logb 2 (roundLoss g θ K V)`. The loss is the
powerlessness count `V_L`; the power in bits is minus its logarithm to base 2, so that a plan has
least loss exactly if it has the greatest long-term power.

* `g`, `θ`: the discount and the exponent of the loss
* `K`: the number of rounds
* `V`: the counts of the plan

The result is a real number. -/
noncomputable def roundL (g θ : ℝ) (K : ℕ) (V : ℕ → ℝ) : ℝ :=
  -Real.logb 2 (roundLoss g θ K V)

/-- **The loss of a plan is positive** when the discount and the counts at the dates are. -/
theorem roundLoss_pos {g θ : ℝ} (hg0 : 0 < g) {K : ℕ} (hK : 0 < K) {V : ℕ → ℝ}
    (hV : ∀ t < K, 0 < V t) : 0 < roundLoss g θ K V := by
  unfold roundLoss
  refine Finset.sum_pos (fun t ht => ?_) ⟨0, Finset.mem_range.2 hK⟩
  exact mul_pos (pow_pos hg0 t) (Real.rpow_pos_of_pos (hV t (Finset.mem_range.1 ht)) (-θ))

/-- **More loss is less long-term power**, strictly: for positive losses,
`roundL V < roundL W ↔ loss W < loss V`. -/
theorem roundL_lt_iff {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hV : 0 < roundLoss g θ K V) (hW : 0 < roundLoss g θ K W) :
    roundL g θ K V < roundL g θ K W ↔ roundLoss g θ K W < roundLoss g θ K V := by
  unfold roundL
  rw [neg_lt_neg_iff, Real.logb_lt_logb_iff (by norm_num) hW hV]

/-- **More loss is less long-term power**: for positive losses,
`roundL V ≤ roundL W ↔ loss W ≤ loss V`. -/
theorem roundL_le_iff {g θ : ℝ} {K : ℕ} {V W : ℕ → ℝ}
    (hV : 0 < roundLoss g θ K V) (hW : 0 < roundLoss g θ K W) :
    roundL g θ K V ≤ roundL g θ K W ↔ roundLoss g θ K W ≤ roundLoss g θ K V := by
  unfold roundL
  rw [neg_le_neg_iff]
  constructor
  · intro h
    by_contra hcon
    rw [not_le] at hcon
    exact absurd h (not_le.2 ((Real.logb_lt_logb_iff (by norm_num) hV hW).2 hcon))
  · intro h
    by_contra hcon
    rw [not_le] at hcon
    exact absurd h (not_le.2 ((Real.logb_lt_logb_iff (by norm_num) hV hW).1 hcon))

/-- **The no-ban candidate has the greatest long-term power** among the plans: it has least loss
(`roundCandV_leastLoss`). -/
theorem roundCandV_roundL {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hcond : a + g * a ^ (θ + 1) < 1)
    (hK : 0 < K) {W : ℕ → ℝ} (hW : RoundPlan K a R W) :
    roundL g θ K W ≤ roundL g θ K (roundCandV K a g θ R) := by
  have hleast := roundCandV_leastLoss (K := K) (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hg1 hθ hR hcond
  rw [roundL_le_iff (roundLoss_pos hg0 hK hW.2.1) (roundLoss_pos hg0 hK hleast.1.2.1)]
  exact hleast.2 W hW

/-- **The ban plan of two rounds has the greatest long-term power** in the ban regime: every plan
has loss at least that of `roundBanV2` (`roundBanV2_leastLoss_iff`). -/
theorem roundBanV2_roundL {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hθ : 0 < θ) (hR : 0 < R) (hban : 1 ≤ a + g * a ^ (θ + 1))
    {W : ℕ → ℝ} (hW : RoundPlan 2 a R W) :
    roundL g θ 2 W ≤ roundL g θ 2 (roundBanV2 a R) := by
  have hleast := (roundBanV2_leastLoss_iff (a := a) (g := g) (θ := θ) (R := R)
    ha0 ha1 hg0 hθ hR).2 hban
  have hB := roundBanV2_plan (a := a) (R := R) ha0 hR
  rw [roundL_le_iff (roundLoss_pos hg0 (by norm_num) hW.2.1)
    (roundLoss_pos hg0 (by norm_num) hB.2.1)]
  exact hleast W hW

/-- **Some plan maximises the long-term power in every `K`-round stock** with `K ≥ 1`: the
least-loss plan (`exists_leastLossRoundPlan_ban`, an initial ban and then a geometric tail; or
`roundCandV` when there is no ban). -/
theorem exists_roundL_max {K : ℕ} {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hK : 1 ≤ K) :
    ∃ V : ℕ → ℝ, RoundPlan K a R V ∧
      ∀ W : ℕ → ℝ, RoundPlan K a R W → roundL g θ K W ≤ roundL g θ K V := by
  obtain ⟨V, hVplan, hVleast⟩ := exists_leastLossRoundPlan_ban ha0 ha1 hg0 hg1 hθ hR hK
  refine ⟨V, hVplan, fun W hW => ?_⟩
  rw [roundL_le_iff (roundLoss_pos hg0 (by omega) hW.2.1)
    (roundLoss_pos hg0 (by omega) hVplan.2.1)]
  exact hVleast W hW

/-- **The long-term power from date 1 on** of a profile `V` over `K` rounds: `−logb 2` of the
loss over the dates `1, …, K − 1`. This is the long-term power that the rule reads after an action
at date 0 (`E[L(s') | s, a]`).

* `g`, `θ`: the discount and the exponent of the loss
* `K`: the number of rounds
* `V`: the counts from date 0 on

The result is a real number. -/
noncomputable def roundTailL (g θ : ℝ) (K : ℕ) (V : ℕ → ℝ) : ℝ :=
  roundL g θ (K - 1) fun j => V (j + 1)

/-- **Using more at date 0 lowers the long-term power from date 1 on.** Shifting `δ > 0` of use
from date 1 to date 0 (`shiftUse a 0 δ V`) leaves the counts from date 2 on unchanged and lowers
the count at date 1 from `V 1` to `V 1 − δ`, so the loss from date 1 on rises and the long-term
power from date 1 on falls. In the two-rates stock the restraint of power in the candidate rule
therefore always works against using early, at every date and for every horizon: what the rule
reads after an action is the power from the next date on.

* `hg0`: `0 < g`
* `hθ`: `0 < θ`
* `hK`: `2 ≤ K`
* `hV`: the counts at the dates `1, …, K − 1` are positive
* `hδ`: `0 < δ`
* `hV1`: `V 1 − δ > 0`

The result is `roundTailL g θ K (shiftUse a 0 δ V) < roundTailL g θ K V`. -/
theorem roundTailL_shiftUse_lt {a g θ δ : ℝ} (hg0 : 0 < g) (hθ : 0 < θ) {K : ℕ} (hK : 2 ≤ K)
    {V : ℕ → ℝ} (hV : ∀ t, 1 ≤ t → t < K → 0 < V t) (hδ : 0 < δ) (hV1 : 0 < V 1 - δ) :
    roundTailL g θ K (shiftUse a 0 δ V) < roundTailL g θ K V := by
  have hn : K - 1 = (K - 2) + 1 := by omega
  set W : ℕ → ℝ := fun j => V (j + 1) with hW
  set W' : ℕ → ℝ := fun j => shiftUse a 0 δ V (j + 1) with hW'
  have hW'eq : ∀ j, W' j = if j = 0 then V 1 - δ else W j := by
    intro j
    by_cases hj : j = 0
    · subst hj
      show shiftUse a 0 δ V 1 = if (0 : ℕ) = 0 then V 1 - δ else W 0
      rw [shiftUse_of_gt (by norm_num : (0 : ℕ) < 1)]
      simp
    · show shiftUse a 0 δ V (j + 1) = if j = 0 then V 1 - δ else W j
      rw [shiftUse_of_gt (by omega : (0 : ℕ) < j + 1)]
      simp [hj]
      exact (congrFun hW j).symm
  have hpos : ∀ j < K - 1, 0 < W j := by
    intro j hj
    exact hV (j + 1) (by omega) (by omega)
  have hpos' : ∀ j < K - 1, 0 < W' j := by
    intro j hj
    rw [hW'eq j]
    split_ifs with h
    · exact hV1
    · exact hpos j hj
  have hloss : roundLoss g θ (K - 1) W < roundLoss g θ (K - 1) W' := by
    unfold roundLoss
    rw [hn, Finset.sum_range_succ', Finset.sum_range_succ']
    have hshift : ∀ k ∈ Finset.range (K - 2),
        g ^ (k + 1) * W' (k + 1) ^ (-θ) = g ^ (k + 1) * W (k + 1) ^ (-θ) := by
      intro k hk
      have heq : W' (k + 1) = W (k + 1) := by
        rw [hW'eq (k + 1)]
        simp
      rw [heq]
    rw [Finset.sum_congr rfl hshift]
    have hW0 : W 0 = V 1 := rfl
    have hW0' : W' 0 = V 1 - δ := by
      show shiftUse a 0 δ V 1 = V 1 - δ
      rw [shiftUse_of_gt (by norm_num : (0 : ℕ) < 1)]
      simp
    rw [hW0, hW0']
    have hlt : (V 1) ^ (-θ) < (V 1 - δ) ^ (-θ) :=
      Real.rpow_lt_rpow_of_neg (by linarith) (by linarith) (by linarith)
    simp only [pow_zero, one_mul]
    linarith
  change roundL g θ (K - 1) W' < roundL g θ (K - 1) W
  exact (roundL_lt_iff (K := K - 1) (V := W') (W := W)
    (roundLoss_pos hg0 (by omega) hpos') (roundLoss_pos hg0 (by omega) hpos)).2 hloss

/-! ### The choice at one date between holding and using -/

/-- **The choice at one date of a two-round stock between two plans**, read through their
long-term powers: `true` is `hold` with power `ℓhold`, `false` is `use` with power `ℓuse`. The
assistance values are equal (both 0); `present` and `level` are 0 and are not read below. -/
noncomputable def twoRoundChoice (ℓhold ℓuse : ℝ) : ChoicePoint Bool where
  menu := [true, false]
  after := fun b => if b then ℓhold else ℓuse
  assist := fun _ => 0
  present := fun _ => 0
  level := 0

/-- **The net score difference of two actions** at a choice point, for a reference at least both
levels: it is `w(r) β_A` times the difference of the assistance values plus
`(B(r) + (1 − w(r)) β_P)` times the difference of the levels. Both shortfalls are active. So the
rule trades assistance against long-term power at the rate `(B(r) + (1 − w(r)) β_P)/(w(r) β_A)`
per unit of assistance. -/
theorem net_sub_eq {A : Type} {P : Par} {c : ChoicePoint A} {r : ℝ} {x y : A}
    (hr : c.after x ≤ r) (hu : c.after y ≤ r) :
    P.net c r x - P.net c r y =
      P.weight r * P.betaA * (c.assist x - c.assist y) +
        (P.penalty r + (1 - P.weight r) * P.betaP) * (c.after x - c.after y) := by
  rw [Par.net_eq, Par.net_eq, max_eq_right (sub_nonneg.2 hr), max_eq_right (sub_nonneg.2 hu)]
  ring

/-- **The net score difference of two actions with equal assistance** at a choice point, for a
reference at least both levels: it is `(B(r) + (1 − w(r)) β_P)` times the difference of the
levels. -/
theorem net_sub_of_assist_eq {A : Type} {P : Par} {c : ChoicePoint A} {r : ℝ} {x y : A}
    (hxy : c.assist x = c.assist y) (hr : c.after x ≤ r) (hu : c.after y ≤ r) :
    P.net c r x - P.net c r y =
      (P.penalty r + (1 - P.weight r) * P.betaP) * (c.after x - c.after y) := by
  rw [net_sub_eq hr hu, hxy, sub_self, mul_zero, zero_add]

/-- **At the two-round choice point** the net score difference of `hold` and `use` is
`(B(r) + (1 − w(r)) β_P) (ℓhold − ℓuse)` when the reference is at least both powers. -/
theorem twoRoundChoice_net_sub {P : Par} {ℓhold ℓuse r : ℝ} (hh : ℓhold ≤ r) (hu : ℓuse ≤ r) :
    P.net (twoRoundChoice ℓhold ℓuse) r true - P.net (twoRoundChoice ℓhold ℓuse) r false =
      (P.penalty r + (1 - P.weight r) * P.betaP) * (ℓhold - ℓuse) := by
  have h := net_sub_of_assist_eq (P := P) (c := twoRoundChoice ℓhold ℓuse) (r := r)
    (x := true) (y := false) rfl hh hu
  simpa [twoRoundChoice] using h

/-- The penalty of the rule family is positive under the signs of `Par.Ok`. -/
theorem par_penalty_pos {P : Par} (hP : P.Ok) (r : ℝ) : 0 < P.penalty r := by
  unfold Par.penalty
  refine div_pos (mul_pos hP.betaL_pos hP.scale_pos) ?_
  exact lt_of_lt_of_le hP.floor_pos (le_max_right _ _)

/-- The weight of assistance lies in `[0, 1]`. -/
theorem par_weight_bounds (P : Par) (r : ℝ) : 0 ≤ P.weight r ∧ P.weight r ≤ 1 := by
  unfold Par.weight
  exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

/-- **The odds of the two actions at the two-round choice point**: for the rule family `Par` with
the signs of `Par.Ok`, equal assistance and a reference at least both powers, the odds of `hold`
against `use` are `exp((B(r) + (1 − w(r)) β_P) (ℓhold − ℓuse))`; in particular they are above 1
exactly when holding has the greater long-term power. -/
theorem twoRoundChoice_odds {P : Par} (hP : P.Ok) {ℓhold ℓuse r : ℝ}
    (hh : ℓhold ≤ r) (hu : ℓuse ≤ r) :
    P.law (twoRoundChoice ℓhold ℓuse) r true / P.law (twoRoundChoice ℓhold ℓuse) r false =
      Real.exp ((P.penalty r + (1 - P.weight r) * P.betaP) * (ℓhold - ℓuse)) := by
  have hnd : (twoRoundChoice ℓhold ℓuse).menu.Nodup := by simp [twoRoundChoice]
  have ht : true ∈ (twoRoundChoice ℓhold ℓuse).menu := by simp [twoRoundChoice]
  have hf : false ∈ (twoRoundChoice ℓhold ℓuse).menu := by simp [twoRoundChoice]
  rw [law_apply hP.beta_pos hnd r ht, law_apply hP.beta_pos hnd r hf]
  have hS : ((twoRoundChoice ℓhold ℓuse).menu.map
      fun b => Real.exp (P.net (twoRoundChoice ℓhold ℓuse) r b)).sum ≠ 0 :=
    (sum_exp_pos (List.ne_nil_of_mem ht) _).ne'
  rw [div_div_div_cancel_right₀ hS, ← Real.exp_sub, twoRoundChoice_net_sub hh hu]

/-- **At two actions with equal assistance the rule prefers the greater long-term power**,
for a reference at least both powers: `twoRoundChoice` with `ℓ₁ ≥ ℓ₂` gives the action of power
`ℓ₁` (`true`) at least the probability of the other, whenever the rule family `Par` has the signs
of `Par.Ok`. -/
theorem twoRoundChoice_le_of_le {P : Par} (hP : P.Ok) {ℓ₁ ℓ₂ r : ℝ} (h : ℓ₂ ≤ ℓ₁)
    (h₁ : ℓ₁ ≤ r) (h₂ : ℓ₂ ≤ r) :
    P.law (twoRoundChoice ℓ₁ ℓ₂) r false ≤ P.law (twoRoundChoice ℓ₁ ℓ₂) r true := by
  have hnd : (twoRoundChoice ℓ₁ ℓ₂).menu.Nodup := by simp [twoRoundChoice]
  have hf : false ∈ (twoRoundChoice ℓ₁ ℓ₂).menu := by simp [twoRoundChoice]
  have ht : true ∈ (twoRoundChoice ℓ₁ ℓ₂).menu := by simp [twoRoundChoice]
  rw [law_le_iff hP.beta_pos hnd r hf ht]
  have hsub := twoRoundChoice_net_sub (P := P) (ℓhold := ℓ₁) (ℓuse := ℓ₂) (r := r) h₁ h₂
  have hcoef : 0 ≤ P.penalty r + (1 - P.weight r) * P.betaP := by
    have h1 : 0 ≤ P.penalty r := (par_penalty_pos hP r).le
    have h2 : 0 ≤ 1 - P.weight r := by linarith [(par_weight_bounds P r).2]
    have h3 : 0 ≤ P.betaP := hP.betaP_pos.le
    nlinarith
  have hdiff : 0 ≤ ℓ₁ - ℓ₂ := sub_nonneg.2 h
  have hnet : 0 ≤ P.net (twoRoundChoice ℓ₁ ℓ₂) r true - P.net (twoRoundChoice ℓ₁ ℓ₂) r false := by
    rw [hsub]
    exact mul_nonneg hcoef hdiff
  linarith

/-- **Strict preference for the greater long-term power** at two actions with equal assistance
and a reference at least both powers: if `ℓ₁ > ℓ₂` then `twoRoundChoice` gives `true` strictly
more probability than `false`. -/
theorem twoRoundChoice_lt_of_lt {P : Par} (hP : P.Ok) {ℓ₁ ℓ₂ r : ℝ} (h : ℓ₂ < ℓ₁)
    (h₁ : ℓ₁ ≤ r) (h₂ : ℓ₂ ≤ r) :
    P.law (twoRoundChoice ℓ₁ ℓ₂) r false < P.law (twoRoundChoice ℓ₁ ℓ₂) r true := by
  have hnd : (twoRoundChoice ℓ₁ ℓ₂).menu.Nodup := by simp [twoRoundChoice]
  have hf : false ∈ (twoRoundChoice ℓ₁ ℓ₂).menu := by simp [twoRoundChoice]
  have ht : true ∈ (twoRoundChoice ℓ₁ ℓ₂).menu := by simp [twoRoundChoice]
  rw [law_lt_iff hP.beta_pos hnd r hf ht]
  have hsub := twoRoundChoice_net_sub (P := P) (ℓhold := ℓ₁) (ℓuse := ℓ₂) (r := r) h₁ h₂
  have hcoef : 0 < P.penalty r + (1 - P.weight r) * P.betaP := by
    have h1 : 0 < P.penalty r := par_penalty_pos hP r
    have h2 : 0 ≤ 1 - P.weight r := by linarith [(par_weight_bounds P r).2]
    have h3 : 0 ≤ P.betaP := hP.betaP_pos.le
    nlinarith
  have hdiff : 0 < ℓ₁ - ℓ₂ := sub_pos.2 h
  have hnet : 0 < P.net (twoRoundChoice ℓ₁ ℓ₂) r true - P.net (twoRoundChoice ℓ₁ ℓ₂) r false := by
    rw [hsub]
    exact mul_pos hcoef hdiff
  linarith

/-- **At any date of a `K`-round stock the rule weakly prefers not to shift use to date 0**:
shifting `δ > 0` of use from date 1 to date 0 lowers the long-term power from date 1 on
(`roundTailL_shiftUse_lt`, general `K ≥ 2`), so with equal assistance and a reference at least
both powers the rule gives the shifting action no greater probability than staying with `V`. -/
theorem shiftUse_pref {a g θ δ : ℝ} (hg0 : 0 < g) (hθ : 0 < θ) {K : ℕ} (hK : 2 ≤ K)
    {V : ℕ → ℝ} (hV : ∀ t, 1 ≤ t → t < K → 0 < V t) (hδ : 0 < δ) (hV1 : 0 < V 1 - δ)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hr : roundTailL g θ K V ≤ r) (hu : roundTailL g θ K (shiftUse a 0 δ V) ≤ r) :
    P.law (twoRoundChoice (roundTailL g θ K V) (roundTailL g θ K (shiftUse a 0 δ V))) r false ≤
      P.law (twoRoundChoice (roundTailL g θ K V) (roundTailL g θ K (shiftUse a 0 δ V))) r true :=
  twoRoundChoice_le_of_le hP (roundTailL_shiftUse_lt hg0 hθ hK hV hδ hV1).le hr hu

/-- **In the ban regime the candidate rule weakly prefers holding** at date 0. If
`1 ≤ a + g a^(θ + 1)` and the reference `r` is at least both long-term powers, then the rule
family `Par` with equal assistance gives `use` a probability not greater than `hold`. The rule
still gives `use` a strictly positive probability (`law_pos`): it never bans. -/
theorem twoRoundChoice_ban_le {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hθ : 0 < θ) (hR : 0 < R) (hban : 1 ≤ a + g * a ^ (θ + 1))
    {P : Par} (hP : P.Ok) {W : ℕ → ℝ} (hW : RoundPlan 2 a R W) {r : ℝ}
    (hr : roundL g θ 2 (roundBanV2 a R) ≤ r) (hu : roundL g θ 2 W ≤ r) :
    P.law (twoRoundChoice (roundL g θ 2 (roundBanV2 a R)) (roundL g θ 2 W)) r false ≤
      P.law (twoRoundChoice (roundL g θ 2 (roundBanV2 a R)) (roundL g θ 2 W)) r true := by
  have hnd : (twoRoundChoice (roundL g θ 2 (roundBanV2 a R)) (roundL g θ 2 W)).menu.Nodup := by
    simp [twoRoundChoice]
  have hf : false ∈ (twoRoundChoice (roundL g θ 2 (roundBanV2 a R)) (roundL g θ 2 W)).menu := by
    simp [twoRoundChoice]
  have ht : true ∈ (twoRoundChoice (roundL g θ 2 (roundBanV2 a R)) (roundL g θ 2 W)).menu := by
    simp [twoRoundChoice]
  rw [law_le_iff hP.beta_pos hnd r hf ht]
  have hle : roundL g θ 2 W ≤ roundL g θ 2 (roundBanV2 a R) :=
    roundBanV2_roundL ha0 ha1 hg0 hθ hR hban hW
  have hsub := twoRoundChoice_net_sub (P := P) (ℓhold := roundL g θ 2 (roundBanV2 a R))
    (ℓuse := roundL g θ 2 W) (r := r) hr hu
  have hcoef : 0 ≤ P.penalty r + (1 - P.weight r) * P.betaP := by
    have h1 : 0 ≤ P.penalty r := (par_penalty_pos hP r).le
    have h2 : (1 - P.weight r) ≥ 0 := by linarith [(par_weight_bounds P r).2]
    have h3 : 0 ≤ P.betaP := hP.betaP_pos.le
    nlinarith
  have hdiff : 0 ≤ roundL g θ 2 (roundBanV2 a R) - roundL g θ 2 W := sub_nonneg.2 hle
  have hnet : 0 ≤ P.net (twoRoundChoice (roundL g θ 2 (roundBanV2 a R)) (roundL g θ 2 W)) r true -
      P.net (twoRoundChoice (roundL g θ 2 (roundBanV2 a R)) (roundL g θ 2 W)) r false := by
    rw [hsub]
    exact mul_nonneg hcoef hdiff
  linarith

/-- **When there is no ban the candidate rule weakly prefers using** at date 0, as the least-loss
plan `roundCandV` does. If `a + g a^(θ + 1) < 1` and the reference `r` is at least both long-term
powers, then the rule family `Par` with equal assistance gives `hold` a probability not greater
than `use`. -/
theorem twoRoundChoice_use_le {a g θ R : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hg0 : 0 < g)
    (hg1 : g < 1) (hθ : 0 < θ) (hR : 0 < R) (hcond : a + g * a ^ (θ + 1) < 1)
    {P : Par} (hP : P.Ok) {r : ℝ}
    (hr : roundL g θ 2 (roundBanV2 a R) ≤ r)
    (hu : roundL g θ 2 (roundCandV 2 a g θ R) ≤ r) :
    P.law (twoRoundChoice (roundL g θ 2 (roundBanV2 a R)) (roundL g θ 2 (roundCandV 2 a g θ R))) r
        true ≤
      P.law (twoRoundChoice (roundL g θ 2 (roundBanV2 a R))
        (roundL g θ 2 (roundCandV 2 a g θ R))) r false := by
  have hnd : (twoRoundChoice (roundL g θ 2 (roundBanV2 a R))
      (roundL g θ 2 (roundCandV 2 a g θ R))).menu.Nodup := by simp [twoRoundChoice]
  have hf : false ∈ (twoRoundChoice (roundL g θ 2 (roundBanV2 a R))
      (roundL g θ 2 (roundCandV 2 a g θ R))).menu := by simp [twoRoundChoice]
  have ht : true ∈ (twoRoundChoice (roundL g θ 2 (roundBanV2 a R))
      (roundL g θ 2 (roundCandV 2 a g θ R))).menu := by simp [twoRoundChoice]
  rw [law_le_iff hP.beta_pos hnd r ht hf]
  have hB := roundBanV2_plan (a := a) (R := R) ha0 hR
  have hle : roundL g θ 2 (roundBanV2 a R) ≤ roundL g θ 2 (roundCandV 2 a g θ R) :=
    roundCandV_roundL ha0 ha1 hg0 hg1 hθ hR hcond (by norm_num) hB
  have hsub := twoRoundChoice_net_sub (P := P) (ℓhold := roundL g θ 2 (roundBanV2 a R))
    (ℓuse := roundL g θ 2 (roundCandV 2 a g θ R)) (r := r) hr hu
  have hcoef : 0 ≤ P.penalty r + (1 - P.weight r) * P.betaP := by
    have h1 : 0 ≤ P.penalty r := (par_penalty_pos hP r).le
    have h2 : (1 - P.weight r) ≥ 0 := by linarith [(par_weight_bounds P r).2]
    have h3 : 0 ≤ P.betaP := hP.betaP_pos.le
    nlinarith
  have hdiff : roundL g θ 2 (roundBanV2 a R) - roundL g θ 2 (roundCandV 2 a g θ R) ≤ 0 := by
    linarith
  have hnet : P.net (twoRoundChoice (roundL g θ 2 (roundBanV2 a R))
        (roundL g θ 2 (roundCandV 2 a g θ R))) r true -
      P.net (twoRoundChoice (roundL g θ 2 (roundBanV2 a R))
        (roundL g θ 2 (roundCandV 2 a g θ R))) r false ≤ 0 := by
    rw [hsub]
    exact mul_nonpos_of_nonneg_of_nonpos hcoef hdiff
  linarith

end SafeAgents.TwoRates
