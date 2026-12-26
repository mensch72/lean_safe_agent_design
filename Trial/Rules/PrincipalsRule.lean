import Trial.Rules.ProposalPlus
import Trial.Rules.PrincipalsWorst

/-!
# The proposed rule with several principals

The rule of `Trial/Rules/Proposal.lean` assists one principal. Here the robot is to assist several
people at once, under the same restraints for long-term power, for the overseer and for harm. For
person `i` alone an action is worth

    x_i(s,a) = α_i Q_i(s,a) − β_i (y_i(s) − G_i(s,a))⁺,

the assistance value less the price of a shortfall of the person's present goal
(`Proposal.worth`). Two ways to serve all of them stand side by side:

* **one number for all** (`Proposal.ServesAll`): `π(a|s) ∝ exp(W(x_1, …, x_k) − cost(s,a))` with any
  function `W`: the sum of the values, a mean that puts the worst off first, and so on;
* **a lottery** (`Proposal.ServesByLot`): `π(a|s) = ∑_i w_i π_i(a|s)`, where `π_i` is what the rule
  for person `i` alone gives at this state, if the robot later goes on as it really does.

**Theorems.**

* `serves_exactly_one`, `lot_exactly_one`: for each of them exactly one behaviour follows the rule,
  if the references read later choices only.
* `servesAll_sum_iff`: with the sum, one discount factor and no goals to be met, several principals
  are one principal whose gain is the weighted sum of theirs.
* **Bounds.** Let some action of every state cost nothing, and let no other action be worth more
  than `C_i` more to person `i`. Then the cost of a choice is on average at most `C + log N`, with
  `C = ∑_i C_i` for the sum, `C = max_i C_i` for the worst off first (`serves_cost_le`,
  `sum_le_add`, `worst_le_add`) and `C = ∑_i w_i C_i` for the lottery (`lot_cost_le`). Over a play
  every number whose rise costs at least `K` a unit rises on average by at most `k/K` times that
  bound in `k` choices (`play_charged`).

What a single person gets out of each version at one choice, and what they gain by exaggerating, is
in `Trial/Rules/PrincipalsSay.lean`.

The versions stand side by side; nothing is adopted (rulings 91, 109 and 119).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Proposal

variable {I St Ar Ah Γ Θ : Type} {n : ℕ}

/-- **What the robot is to know about one of several principals.** The belief about the types is
that of the data, one for all: a type says of every person what they want.

* `n`, `St`, `Γ`, `Θ`: the number of humans, the states, the goals and the types -/
structure Served (n : ℕ) (St Γ Θ : Type) where
  /-- what a type gains for this person by reaching a state -/
  gain : Θ → St → ℝ
  /-- the discount factor of this person -/
  discount : ℝ
  /-- which human this person is -/
  human : Fin n
  /-- the present goal of this person -/
  goal : St → Γ
  /-- how well the present goal is to be met -/
  enough : St → ℝ
  /-- the discount factor for the present goal -/
  patience : ℝ
  /-- how firmly the robot assists this person -/
  alpha : ℝ
  /-- what a shortfall of the goal costs -/
  aspire : ℝ

namespace Proposal

variable (D : Proposal n St Ar Ah Γ Θ)

/-- **The data for one of the principals.**

* `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the states, the robot's actions, the humans' actions, the goals
  of the humans, the types that the principal may have, the number of humans (implicit)
* `D`: the common data; those about its principal are not used
* `P`: the person

The result is the data with this person as the principal. -/
def serving (P : Served n St Γ Θ) : Proposal n St Ar Ah Γ Θ :=
  { D with
    gain := P.gain
    discount := P.discount
    principal := P.human
    goal := P.goal
    enough := P.enough
    patience := P.patience }

/-- **What an action is worth for one person**, `x_i(s,a) = α_i Q_i(s,a) − β_i (y_i(s) −
G_i(s,a))⁺`.

* `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the states, the robot's actions, the humans' actions, the goals
  of the humans, the types that the principal may have, the number of humans (implicit)
* `D`, `P`: the common data and the person
* `π`: the robot's policy; only its later choices are read
* `s`, `a`: the state and the action

The result is a real number. -/
noncomputable def worth (P : Served n St Γ Θ) (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : ℝ :=
  P.alpha * (D.serving P).assist π s a -
    P.aspire * max 0 (P.enough s - (D.serving P).reach π s a)

end Proposal

/-- **The strengths of the restraints alone**, without assistance and without a goal.

* `b`: the strengths

The result is the strengths with these two numbers replaced by 0. -/
def Strengths.common (b : Strengths) : Strengths := { b with alpha := 0, aspire := 0 }

/-- **The strengths of the rule that serves one person alone.**

* `St`, `Γ`, `Θ`, `n`: the states, the names of the goals that the principal may have at present,
  the types that the principal may have, the number of moves (implicit)
* `b`: the strengths of the restraints
* `P`: the person

The result is the strengths with the two numbers of this person. -/
def Strengths.serving (b : Strengths) (P : Served n St Γ Θ) : Strengths :=
  { b with alpha := P.alpha, aspire := P.aspire }

namespace Proposal

variable (D : Proposal n St Ar Ah Γ Θ)

/-- **One number for all principals**: `π(a|s) ∝ exp(W(x_1, …, x_k) − cost(s,a))`.

* `I`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the principals, the states, the robot's actions, the humans'
  actions, the goals of the humans, the types that the principal may have, the number of humans
  (implicit)
* `D`: the common data
* `W`: how the numbers of the persons are put together
* `P`: the persons
* `b`, `v`: the strengths of the restraints, and the versions
* `p`: the behaviour

The result is a proposition. -/
def ServesAll (W : (I → ℝ) → ℝ) (P : I → Served n St Γ Θ) (b : Strengths) (v : Versions St Ar)
    (p : St → Ar → ℝ) : Prop :=
  D.ObeysWith b.common v (fun π s a => -W fun i => D.worth (P i) π s a) p

/-- **What the rule for one person alone gives at a state**, if the robot later goes on with `π`.

* `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the states, the robot's actions, the humans' actions, the goals
  of the humans, the types that the principal may have, the number of humans (implicit)
* `D`, `P`: the common data and the person
* `b`, `v`: the strengths of the restraints, and the versions
* `π`: the robot's later behaviour
* `s`, `a`: the state and the action

The result is a probability, if `a` is on the menu. -/
noncomputable def ownLaw (P : Served n St Γ Θ) (b : Strengths) (v : Versions St Ar)
    (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : ℝ :=
  Real.exp ((D.serving P).score (b.serving P) v π s a) / ((D.model.robotMenu s).map fun c =>
    Real.exp ((D.serving P).score (b.serving P) v π s c)).sum

/-- **A lottery between the principals**: `π(a|s) = ∑_i w_i π_i(a|s)`.

* `I`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the principals, the states, the robot's actions, the humans'
  actions, the goals of the humans, the types that the principal may have, the number of humans
  (implicit)
* `[Fintype I]`: `I` is finite
* `D`: the common data
* `w`: the chance of each person
* `P`: the persons
* `b`, `v`: the strengths of the restraints, and the versions
* `p`: the behaviour

The result is a proposition. -/
def ServesByLot [Fintype I] (w : I → ℝ) (P : I → Served n St Γ Θ) (b : Strengths)
    (v : Versions St Ar) (p : St → Ar → ℝ) : Prop :=
  ∀ s, D.model.terminal s = false → p s ∈ lawsOn (D.model.robotMenu s) ∧
    ∀ a ∈ D.model.robotMenu s, p s a = ∑ i, w i * D.ownLaw (P i) b v (D.policy p) s a

variable {D}

/-! ### One person -/

/-- the score for one person is the worth of the action less the cost of the restraints.

* `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the states, the robot's actions, the humans' actions, the goals
  of the humans, the types that the principal may have, the number of humans (implicit)
* `D`, `P`, `b`, `v`, `π`, `s`, `a`: as in `Proposal.ownLaw`

The result is the equation. -/
theorem score_serving (P : Served n St Γ Θ) (b : Strengths) (v : Versions St Ar)
    (π : St → FinDist ℝ Ar) (s : St) (a : Ar) : (D.serving P).score (b.serving P) v π s a =
      D.worth P π s a - D.cost b.common v π s a := by
  show P.alpha * (D.serving P).assist π s a -
      P.aspire * max 0 (P.enough s - (D.serving P).reach π s a) -
      b.power (v.ref π s) * max 0 (v.ref π s - D.after (v.lp.val D.model π D.who) s a) -
      b.steer * max 0 (D.after (v.steer π) s a - v.cap π s) - b.harm * v.harm π s a =
    P.alpha * (D.serving P).assist π s a -
      P.aspire * max 0 (P.enough s - (D.serving P).reach π s a) -
      (0 * max 0 (D.enough s - D.reach π s a) +
        b.power (v.ref π s) * max 0 (v.ref π s - D.after (v.lp.val D.model π D.who) s a) +
        b.steer * max 0 (D.after (v.steer π) s a - v.cap π s) + b.harm * v.harm π s a)
  ring

/-- the score without assistance and without a goal is minus the cost of the restraints.

* `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the states, the robot's actions, the humans' actions, the goals
  of the humans, the types that the principal may have, the number of humans (implicit)
* `D`, `b`, `v`, `π`, `s`, `a`: as in `Proposal.ownLaw`

The result is the equation. -/
theorem score_common (b : Strengths) (v : Versions St Ar) (π : St → FinDist ℝ Ar) (s : St)
    (a : Ar) : D.score b.common v π s a = -D.cost b.common v π s a := by
  show 0 * D.assist π s a - 0 * max 0 (D.enough s - D.reach π s a) -
      b.power (v.ref π s) * max 0 (v.ref π s - D.after (v.lp.val D.model π D.who) s a) -
      b.steer * max 0 (D.after (v.steer π) s a - v.cap π s) - b.harm * v.harm π s a =
    -(0 * max 0 (D.enough s - D.reach π s a) +
        b.power (v.ref π s) * max 0 (v.ref π s - D.after (v.lp.val D.model π D.who) s a) +
        b.steer * max 0 (D.after (v.steer π) s a - v.cap π s) + b.harm * v.harm π s a)
  ring

/-- the data for one of the principals obey their laws.

* `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the states, the robot's actions, the humans' actions, the goals
  of the humans, the types that the principal may have, the number of humans (implicit)
* `D`, `hD`: the common data and their laws
* `P`, `hP`: the person; their present goal is one of their goals

The result is `Ok`. -/
theorem serving_ok (hD : D.Ok) {P : Served n St Γ Θ}
    (hP : ∀ s, D.model.terminal s = false → P.goal s ∈ D.model.goals P.human) :
    (D.serving P).Ok where
  wf := hD.wf
  nodup := hD.nodup
  ne_nil := hD.ne_nil
  belief_prob := hD.belief_prob
  given_joint := hD.given_joint
  mixture := hD.mixture
  goal_mem := hP

/-- **What an action is worth for one person** reads later choices only.

* `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the states, the robot's actions, the humans' actions, the goals
  of the humans, the types that the principal may have, the number of humans (implicit)
* `D`, `hD`, `P`, `hP`: as in `Proposal.serving_ok`

The result is `CostLater`. -/
theorem worth_later (hD : D.Ok) {P : Served n St Γ Θ}
    (hP : ∀ s, D.model.terminal s = false → P.goal s ∈ D.model.goals P.human) :
    D.CostLater fun π s a => D.worth P π s a := by
  intro π π' hπ hπ' s hs h a ha
  have h1 := assist_reads (serving_ok hD hP) hs ha h
  have h2 := reach_reads (serving_ok hD hP) hs ha hπ hπ' h
  show P.alpha * _ - P.aspire * max 0 (P.enough s - _) =
    P.alpha * _ - P.aspire * max 0 (P.enough s - _)
  rw [h1, h2]

/-! ### Exactly one behaviour -/

/-- **With one number for all principals exactly one behaviour follows the rule.**

* `I`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the principals, the states, the robot's actions, the humans'
  actions, the goals of the humans, the types that the principal may have, the number of humans
  (implicit)
* `[DecidableEq St]`: equality in `St` can be decided
* `D`, `hD`: the common data and their laws
* `W`: how the numbers of the persons are put together, any function
* `P`, `hP`: the persons; the present goal of each is one of their goals
* `b`: the strengths of the restraints
* `v`, `hv`: the versions, and what they read
* `hr`, `hm`: the reference and the level read later choices only

The result: a behaviour that follows the rule, and every other one agrees with it at every state
that is not terminal. -/
theorem serves_exactly_one [DecidableEq St] (hD : D.Ok) (W : (I → ℝ) → ℝ)
    {P : I → Served n St Γ Θ}
    (hP : ∀ i s, D.model.terminal s = false → (P i).goal s ∈ D.model.goals (P i).human)
    (b : Strengths) {v : Versions St Ar} (hv : v.Fits D) (hr : D.Later v.ref)
    (hm : D.Later v.cap) : ∃ p, D.ServesAll W P b v p ∧ ∀ p', D.ServesAll W P b v p' →
      ∀ s, D.model.terminal s = false → p' s = p s :=
  with_exactly_one hD b.common hv hr hm
    (CostLater.comp (fun i => worth_later hD (hP i)) fun x => -W x)

/-- the rule for one person alone gives every action a positive probability, and the probabilities
of a menu add up to 1.

* `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the states, the robot's actions, the humans' actions, the goals
  of the humans, the types that the principal may have, the number of humans (implicit)
* `D`, `P`, `b`, `v`, `π`, `s`: as in `Proposal.ownLaw`
* `hl`: the menu is not empty

The result is both facts. -/
theorem ownLaw_prob (P : Served n St Γ Θ) (b : Strengths) (v : Versions St Ar)
    (π : St → FinDist ℝ Ar) {s : St} (hl : D.model.robotMenu s ≠ []) :
    (∀ a, 0 < D.ownLaw P b v π s a) ∧ ((D.model.robotMenu s).map (D.ownLaw P b v π s)).sum = 1 := by
  have hZ : 0 < ((D.model.robotMenu s).map fun c =>
      Real.exp ((D.serving P).score (b.serving P) v π s c)).sum :=
    sum_map_pos_of_pos hl fun _ _ => Real.exp_pos _
  refine ⟨fun a => div_pos (Real.exp_pos _) hZ, ?_⟩
  show ((D.model.robotMenu s).map fun a => _ / _).sum = 1
  simp only [div_eq_mul_inv]
  rw [List.sum_map_mul_right, mul_inv_cancel₀ hZ.ne']

/-- **No strengths at all.** -/
def noStrengths : Strengths := ⟨0, 0, fun _ => 0, 0, 0⟩

/-- the lottery as a rule with one further cost: minus the logarithm of the probability it gives.

* `I`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the principals, the states, the robot's actions, the humans'
  actions, the goals of the humans, the types that the principal may have, the number of humans
  (implicit)
* `[Fintype I]`: `I` is finite
* `D`, `hD`: the common data and their laws
* `w`, `hw`, `h1`: the chances, not negative and with sum 1
* `P`, `b`, `v`: the persons, the strengths of the restraints, and the versions
* `p`: a behaviour

The result is the equivalence. -/
theorem lot_iff [Fintype I] (hD : D.Ok) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (P : I → Served n St Γ Θ) (b : Strengths) (v : Versions St Ar) (p : St → Ar → ℝ) :
    D.ServesByLot w P b v p ↔ D.ObeysWith noStrengths v
      (fun π s a => -Real.log (∑ i, w i * D.ownLaw (P i) b v π s a)) p := by
  have key : ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      Real.exp (D.score noStrengths.plus (v.plus noStrengths.harm fun π s a =>
        -Real.log (∑ i, w i * D.ownLaw (P i) b v π s a)) (D.policy p) s a) /
        ((D.model.robotMenu s).map fun c => Real.exp (D.score noStrengths.plus
          (v.plus noStrengths.harm fun π s a =>
            -Real.log (∑ i, w i * D.ownLaw (P i) b v π s a)) (D.policy p) s c)).sum =
        ∑ i, w i * D.ownLaw (P i) b v (D.policy p) s a := by
    intro s hs a _
    have hl := (hD.wf.form.robotMenu_ok s hs).1
    have hpos : ∀ c, 0 < ∑ i, w i * D.ownLaw (P i) b v (D.policy p) s c := fun c => by
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra hn
        push Not at hn
        simp [hn] at h1
      exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j) ((ownLaw_prob _ b v _ hl).1 c).le)
        ⟨i, Finset.mem_univ i, mul_pos (lt_of_le_of_ne (hw i) (Ne.symm hi))
          ((ownLaw_prob _ b v _ hl).1 c)⟩
    have e : ∀ c, Real.exp (D.score noStrengths.plus (v.plus noStrengths.harm fun π s a =>
        -Real.log (∑ i, w i * D.ownLaw (P i) b v π s a)) (D.policy p) s c) =
          ∑ i, w i * D.ownLaw (P i) b v (D.policy p) s c := fun c => by
      rw [score_plus]
      have h0 : D.score noStrengths v (D.policy p) s c = 0 := by simp [score, noStrengths]
      rw [h0, zero_sub, neg_neg, Real.exp_log (hpos c)]
    simp only [e]
    rw [listSum_persons, Finset.sum_congr rfl fun i _ => (List.sum_map_mul_left ..).trans
      (congrArg _ (ownLaw_prob (P i) b v _ hl).2)]
    simp only [mul_one, h1, div_one]
  exact ⟨fun h s hs => ⟨(h s hs).1, fun a ha => ((h s hs).2 a ha).trans (key s hs a ha).symm⟩,
    fun h s hs => ⟨(h s hs).1, fun a ha => ((h s hs).2 a ha).trans (key s hs a ha)⟩⟩

/-- **With a lottery between the principals exactly one behaviour follows the rule.**

* `I`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the principals, the states, the robot's actions, the humans'
  actions, the goals of the humans, the types that the principal may have, the number of humans
  (implicit)
* `[Fintype I]`, `[DecidableEq St]`: `I` is finite; equality in `St` can be decided
* `D`, `hD`: the common data and their laws
* `w`, `hw`, `h1`: the chances, not negative and with sum 1
* `P`, `hP`, `b`, `v`, `hv`, `hr`, `hm`: as in `Proposal.serves_exactly_one`

The result: a behaviour that follows the rule, and every other one agrees with it at every state
that is not terminal. -/
theorem lot_exactly_one [Fintype I] [DecidableEq St] (hD : D.Ok) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) {P : I → Served n St Γ Θ}
    (hP : ∀ i s, D.model.terminal s = false → (P i).goal s ∈ D.model.goals (P i).human)
    (b : Strengths) {v : Versions St Ar} (hv : v.Fits D) (hr : D.Later v.ref)
    (hm : D.Later v.cap) : ∃ p, D.ServesByLot w P b v p ∧ ∀ p', D.ServesByLot w P b v p' →
      ∀ s, D.model.terminal s = false → p' s = p s := by
  have own : ∀ i, D.CostLater fun π s a => D.ownLaw (P i) b v π s a := by
    intro i π π' hπ hπ' s hs h a ha
    have e : ∀ c ∈ D.model.robotMenu s, (D.serving (P i)).score (b.serving (P i)) v π s c =
        (D.serving (P i)).score (b.serving (P i)) v π' s c := fun c hc =>
      score_reads (serving_ok hD (hP i)) _ ⟨hv.lp, hv.steer, hv.harm⟩ hr hm hs hc hπ hπ' h
    show Real.exp _ / _ = Real.exp _ / _
    rw [e a ha, List.map_congr_left fun c hc => congrArg Real.exp (e c hc)]
  obtain ⟨p, hp, hu⟩ := with_exactly_one hD noStrengths hv hr hm
    (CostLater.comp own fun q => -Real.log (∑ i, w i * q i))
  exact ⟨p, (lot_iff hD hw h1 P b v p).2 hp,
    fun p' hp' => hu p' ((lot_iff hD hw h1 P b v p').1 hp')⟩

/-! ### Bounds -/

/-- **One soft choice**: if some action costs nothing, and no other action is worth more than `C`
more, the cost is on average at most `C + log N`.

* `Ar`: the robot's actions (implicit)
* `l`, `hn`: a menu in which no action is listed twice
* `g`, `x`: what each action is worth, and what it costs
* `a`, `ha`, `hx`: an action of the menu that costs nothing
* `C`, `hC`: the bound

The result is the inequality for the law `∝ exp(g − x)`. -/
theorem soft_cost_le {l : List Ar} (hn : l.Nodup) (g x : Ar → ℝ) {a : Ar} (ha : a ∈ l)
    (hx : x a ≤ 0) {C : ℝ} (hC : ∀ c ∈ l, g c ≤ g a + C) :
    meanOn l (fun c => Real.exp (g c - x c) / (l.map fun d => Real.exp (g d - x d)).sum) x ≤
      C + Real.log l.length := by
  have hl : l ≠ [] := List.ne_nil_of_mem ha
  have hm : IsMenu Set.univ l fun c => g c - x c := ⟨hl, hn, fun _ _ => Set.mem_univ _⟩
  have hR : (luceRule Real.exp : DataRule ℝ Ar).IsRuleOn Set.univ :=
    luceRule_isRuleOn fun y _ => Real.exp_pos y
  have h1 := luce_regret (fun y : ℝ => y) hn (fun c => g c - x c) ha
  have h2 : meanOn l (actProb (luceRule Real.exp) l fun c => g c - x c) x ≤
      meanOn l (actProb (luceRule Real.exp) l fun c => g c - x c)
        (fun c => (g a - x a - (g c - x c)) + C) :=
    List.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (by linarith [hC c hc])
      (hR.actProb_nonneg hm c)
  have h3 : meanOn l (actProb (luceRule Real.exp) l fun c => g c - x c)
      (fun c => (g a - x a - (g c - x c)) + C) =
        meanOn l (actProb (luceRule Real.exp) l fun c => g c - x c)
          (fun c => g a - x a - (g c - x c)) + C := by
    simp only [meanOn, mul_add, List.sum_map_add]
    rw [List.sum_map_mul_right, hR.sum_actProb hm, one_mul]
  have h4 : meanOn l (fun c => Real.exp (g c - x c) / (l.map fun d => Real.exp (g d - x d)).sum) x =
      meanOn l (actProb (luceRule Real.exp) l fun c => g c - x c) x := by
    refine congrArg List.sum (List.map_congr_left fun c hc => ?_)
    rw [actProb_luceRule _ hn _ hc]
  rw [h4]
  linarith

/-- the mean under the policy of a behaviour is the mean over the menu.

* `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the states, the robot's actions, the humans' actions, the goals
  of the humans, the types that the principal may have, the number of humans (implicit)
* `D`, `p`: the data and the behaviour
* `s`, `hs`: a state that is not terminal
* `f`: a number for each action

The result is the equation. -/
theorem policy_expect (p : St → Ar → ℝ) {s : St} (hs : D.model.terminal s = false) (f : Ar → ℝ) :
    (D.policy p s).expect f = meanOn (D.model.robotMenu s) (p s) f := by
  have e : D.policy p s = FinDist.ofFn (D.model.robotMenu s) (p s) := by
    rw [policy, hs]
    exact ite_eq_right Bool.false_ne_true
  rw [e]
  simp only [FinDist.ofFn, FinDist.expect, List.map_map, Function.comp_def, smul_eq_mul, meanOn]

/-- **One choice with one number for all**: the restraints cost on average at most `C + log N`.

* `I`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the principals, the states, the robot's actions, the humans'
  actions, the goals of the humans, the types that the principal may have, the number of humans
  (implicit)
* `D`, `hD`: the common data and their laws
* `W`, `P`, `b`, `v`, `p`, `hp`: a behaviour that serves all with one number
* `s`, `hs`: a state that is not terminal
* `a`, `ha`, `h0`: an action of the menu that costs nothing
* `C`, `hC`: no other action is worth more than `C` more

The result is the inequality; `N` is the number of actions. -/
theorem serves_cost_le (hD : D.Ok) {W : (I → ℝ) → ℝ} {P : I → Served n St Γ Θ} {b : Strengths}
    {v : Versions St Ar} {p : St → Ar → ℝ} (hp : D.ServesAll W P b v p) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s)
    (h0 : D.cost b.common v (D.policy p) s a ≤ 0) {C : ℝ} (hC : ∀ c ∈ D.model.robotMenu s,
      W (fun i => D.worth (P i) (D.policy p) s c) ≤
        W (fun i => D.worth (P i) (D.policy p) s a) + C) :
    (D.policy p s).expect (D.cost b.common v (D.policy p) s) ≤
      C + Real.log (D.model.robotMenu s).length := by
  rw [policy_expect p hs]
  refine le_trans (le_of_eq (congrArg List.sum (List.map_congr_left fun c hc => ?_)))
    (soft_cost_le (hD.wf.form.robotMenu_ok s hs).2
      (fun c => W fun i => D.worth (P i) (D.policy p) s c) _ ha h0 hC)
  have e : ∀ c, D.score b.common v (D.policy p) s c -
      -W (fun i => D.worth (P i) (D.policy p) s c) =
        W (fun i => D.worth (P i) (D.policy p) s c) - D.cost b.common v (D.policy p) s c :=
    fun c => by
      rw [score_common]
      ring
  rw [D.with_prob hp hs hc]
  simp only [e]

/-- **The bound for the sum**: if no value is more than `C_i` greater for person `i`, the sum is not
more than `∑_i C_i` greater.

* `I`: the principals (implicit)
* `[Fintype I]`: `I` is finite
* `x`, `y`: the values of two actions
* `C`, `h`: the bounds

The result is the inequality that `Proposal.serves_cost_le` asks for. -/
theorem sum_le_add [Fintype I] {x y C : I → ℝ} (h : ∀ i, y i ≤ x i + C i) :
    ∑ i, y i ≤ ∑ i, x i + ∑ i, C i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => h i

/-- **The bound for the worst off first**: if no value is more than `C` greater for anybody, the
mean is not more than `C` greater.

* `I`: the principals (implicit)
* `[Fintype I]`, `[Nonempty I]`: `I` is finite; `I` is not empty
* `ω`, `hω`: the numbers of humans, all positive
* `ξ`, `hξ`: the exponent, positive
* `x`, `y`: the values of two actions
* `C`, `h`: the bound, one for all

The result is the inequality that `Proposal.serves_cost_le` asks for. -/
theorem worst_le_add [Fintype I] [Nonempty I] {ω : I → ℝ} (hω : ∀ i, 0 < ω i) {ξ : ℝ}
    (hξ : 0 < ξ) {x y : I → ℝ} {C : ℝ} (h : ∀ i, y i ≤ x i + C) :
    WholeAgg.aggOf ξ (players ω y) ≤ WholeAgg.aggOf ξ (players ω x) + C := by
  have pos : ∀ y : I → ℝ, 0 < WholeAgg.aggLow ξ (players ω y) := fun y =>
    WholeAgg.aggLow_pos ξ (players_mem hω y).1 (players_mem hω y).2
  have e : WholeAgg.raise C (players ω x) = players ω fun i => x i + C := by
    rw [WholeAgg.raise, players, Multiset.map_map]
    rfl
  rw [← aggOf_raise hξ.ne' C (players_mem hω x), e]
  refine (WholeAgg.levelL_le_iff hξ (pos _) (pos _)).2 ?_
  rw [aggLow_players, aggLow_players]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (not_lt.1 fun h' => absurd ((WholeLow.lowOf_lt_iff hξ).1 h') (not_lt.2 (h i))) (hω i).le

/-- **One choice of a lottery**: the restraints cost on average at most `∑_i w_i C_i + log N`.

* `I`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the principals, the states, the robot's actions, the humans'
  actions, the goals of the humans, the types that the principal may have, the number of humans
  (implicit)
* `[Fintype I]`: `I` is finite
* `D`, `hD`: the common data and their laws
* `w`, `hw`, `h1`: the chances, not negative and with sum 1
* `P`, `b`, `v`, `p`, `hp`: a behaviour that serves by lot
* `s`, `hs`, `a`, `ha`, `h0`: as in `Proposal.serves_cost_le`
* `C`, `hC`: no other action is worth more than `C_i` more to person `i`

The result is the inequality; `N` is the number of actions. -/
theorem lot_cost_le [Fintype I] (hD : D.Ok) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    {P : I → Served n St Γ Θ} {b : Strengths} {v : Versions St Ar} {p : St → Ar → ℝ}
    (hp : D.ServesByLot w P b v p) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) (h0 : D.cost b.common v (D.policy p) s a ≤ 0) {C : I → ℝ}
    (hC : ∀ i, ∀ c ∈ D.model.robotMenu s,
      D.worth (P i) (D.policy p) s c ≤ D.worth (P i) (D.policy p) s a + C i) :
    (D.policy p s).expect (D.cost b.common v (D.policy p) s) ≤
      ∑ i, w i * C i + Real.log (D.model.robotMenu s).length := by
  rw [policy_expect p hs]
  have e : ∀ c ∈ D.model.robotMenu s, p s c * D.cost b.common v (D.policy p) s c =
      ∑ i, w i * (D.ownLaw (P i) b v (D.policy p) s c * D.cost b.common v (D.policy p) s c) :=
    fun c hc => by
      rw [(hp s hs).2 c hc, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  have one : ∀ i, ((D.model.robotMenu s).map fun c => D.ownLaw (P i) b v (D.policy p) s c *
      D.cost b.common v (D.policy p) s c).sum ≤ C i + Real.log (D.model.robotMenu s).length :=
    fun i => by
      refine le_trans (le_of_eq (congrArg List.sum (List.map_congr_left fun c _ => ?_)))
        (soft_cost_le (hD.wf.form.robotMenu_ok s hs).2 (D.worth (P i) (D.policy p) s) _ ha h0
          (hC i))
      rw [ownLaw]
      simp only [score_serving]
  rw [meanOn, List.map_congr_left e, listSum_persons]
  calc ∑ i, ((D.model.robotMenu s).map fun c => w i * (D.ownLaw (P i) b v (D.policy p) s c *
        D.cost b.common v (D.policy p) s c)).sum
      ≤ ∑ i, (w i * C i + w i * Real.log (D.model.robotMenu s).length) :=
        Finset.sum_le_sum fun i _ => by
          rw [List.sum_map_mul_left, ← mul_add]
          exact mul_le_mul_of_nonneg_left (one i) (hw i)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]

/-- **A play**: if the cost of a choice is on average at most `C`, every number whose rise costs at
least `K` a unit rises on average by at most `C/K` a choice.

* `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the states, the robot's actions, the humans' actions, the goals
  of the humans, the types that the principal may have, the number of humans (implicit)
* `D`, `hD`: the data and their laws
* `p`, `hp`: a behaviour with a law on the menu at every state that is not terminal
* `x`, `C`, `hC`, `hx`: what an action costs, and the bound of its mean
* `K`, `hK`: the cost of a unit
* `f`, `m`, `hm`, `hf`: a function of the state, a level that is at most its value, and what its
  expected rise above the level costs at least
* `k`, `s`: the number of choices and the start state

The result: the mean of `f` after `k` choices is at most `f(s) + k·C/K`. -/
theorem play_charged (hD : D.Ok) {p : St → Ar → ℝ}
    (hp : ∀ s, D.model.terminal s = false → p s ∈ lawsOn (D.model.robotMenu s))
    {x : St → Ar → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ s, D.model.terminal s = false → (D.policy p s).expect (x s) ≤ C) {K : ℝ} (hK : 0 < K)
    {f m : St → ℝ} (hm : ∀ s, m s ≤ f s) (hf : ∀ s, D.model.terminal s = false →
      ∀ a ∈ D.model.robotMenu s, K * (D.after f s a - m s) ≤ x s a) (k : ℕ) (s : St) :
    laterOf D.model.terminal (D.model.stepLaw (D.policy p) D.model.joint) f k s ≤
      f s + k * (C / K) := by
  have hπ := policy_isPolicy hD hp
  have hs : ∀ s, D.model.terminal s = false →
      (D.model.stepLaw (D.policy p) D.model.joint s).IsProb := fun _ hs =>
    RoundModel.stepLaw_isProb hD.wf hπ hD.wf.joint_joint hs
  have h1 := laterOf_ge hs (f := fun s => -f s) (g := fun _ => C / K) (fun s hs => by
    have hq := (hπ s).2 (hD.wf.form.robotMenu_ok s hs).1
    have h2 : (D.policy p s).expect (fun a => K * (D.after f s a + -m s)) ≤
        (D.policy p s).expect (x s) := FinDist.domQB_expect_mono _ hq.1 _ _ fun a ha => by
      rw [← sub_eq_add_neg]
      exact hf s hs a ((hπ s).1 a ha)
    rw [FinDist.expect_const_mul, expect_add_const hq] at h2
    have h3 := h2.trans (hx s hs)
    have h4 : (D.policy p s).expect (D.after f s) + -m s ≤ C / K := by
      rw [le_div_iff₀ hK]
      linarith
    have e : (D.model.stepLaw (D.policy p) D.model.joint s).expect (fun s => -f s) =
        -(D.policy p s).expect (D.after f s) := by
      rw [← step_expect, ← neg_one_mul, ← FinDist.expect_const_mul]
      exact congrArg _ (funext fun _ => (neg_one_mul _).symm)
    rw [e]
    linarith [hm s]) k s
  rw [laterOf_neg] at h1
  linarith [sumOf_le hs (div_nonneg hC hK.le) (fun _ _ => le_rfl) k s]

/-! ### One sum is one principal -/

/-- **Several principals as one**, whose gain is the weighted sum of theirs.

* `I`, `St`, `Γ`, `Θ`, `n`: the principals, the states, the names of the goals that the principal
  may have at present, the types that the principal may have, the number of moves (implicit)
* `[Fintype I]`: `I` is finite
* `P`: the persons
* `r`: the discount factor of all of them
* `P₀`: a person from whom the data on a present goal are taken; they do not matter, because no goal
  counts

The result is the data on one principal. -/
def asOne [Fintype I] (P : I → Served n St Γ Θ) (r : ℝ) (P₀ : Served n St Γ Θ) :
    Served n St Γ Θ :=
  { P₀ with
    gain := fun θ s => ∑ i, (P i).alpha * (P i).gain θ s
    discount := r
    alpha := 1
    aspire := 0 }

/-- the mean of a weighted sum is the weighted sum of the means.

* `I`, `α`: the principals, the points (implicit)
* `[Fintype I]`: `I` is finite
* `d`: the law
* `c`, `f`: the weights and the functions

The result is the equation. -/
theorem expect_weighted [Fintype I] {α : Type} (d : FinDist ℝ α) (c : I → ℝ) (f : I → α → ℝ) :
    (d.expect fun a => ∑ i, c i * f i a) = ∑ i, c i * d.expect (f i) := by
  rw [expect_finsetSum]
  exact Finset.sum_congr rfl fun i _ => FinDist.expect_const_mul _ _ _

/-- the utility still to come of several principals as one is the weighted sum of theirs.

* `I`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the principals, the states, the robot's actions, the humans'
  actions, the goals of the humans, the types that the principal may have, the number of humans
  (implicit)
* `[Fintype I]`: `I` is finite
* `D`: the common data
* `P`, `r`, `hr`, `P₀`: the persons, who have one discount factor, and as in `Proposal.asOne`
* `π`, `θ`, `s`: the robot's policy, the type and the state

The result is the equation. -/
theorem utility_asOne [Fintype I] (P : I → Served n St Γ Θ) {r : ℝ} (hr : ∀ i, (P i).discount = r)
    (P₀ : Served n St Γ Θ) (π : St → FinDist ℝ Ar) (θ : Θ) : ∀ s : St,
      (D.serving (asOne P r P₀)).utility π θ s =
        ∑ i, (P i).alpha * (D.serving (P i)).utility π θ s := by
  intro s
  have u : ∀ (P : Served n St Γ Θ) (s : St), (D.serving P).utility π θ s =
      if D.model.terminal s then 0 else (π s).expect fun a =>
        (nextLaw D.model (D.given θ) s a).expect fun s' => P.gain θ s' + P.discount *
          (if D.model.rank s' < D.model.rank s then (D.serving P).utility π θ s' else 0) :=
    fun P s => below_eq _ _ s
  induction hk : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    rw [u, Finset.sum_congr rfl fun i _ => by rw [u (P i) s]]
    by_cases ht : D.model.terminal s = true
    · simp only [ht, ite_true, mul_zero, Finset.sum_const_zero]
    · simp only [ht, ite_false, Bool.false_eq_true]
      rw [← expect_weighted]
      refine congrArg _ (funext fun a => ?_)
      rw [← expect_weighted]
      refine congrArg _ (funext fun s' => ?_)
      show ∑ i, (P i).alpha * (P i).gain θ s' + r * _ = _
      by_cases hr' : D.model.rank s' < D.model.rank s
      · simp only [hr', ite_true]
        rw [ih _ (hk ▸ hr') s' rfl, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hr i]; ring
      · simp only [hr', ite_false, mul_zero, add_zero]

/-- **One sum is one principal**: if all persons have one discount factor and no goal counts, the
sum of what an action is worth for each of them is what it is worth for the one principal whose gain
is the weighted sum of theirs.

* `I`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the principals, the states, the robot's actions, the humans'
  actions, the goals of the humans, the types that the principal may have, the number of humans
  (implicit)
* `[Fintype I]`: `I` is finite
* `D`: the common data
* `P`, `r`, `hr`, `P₀`: as in `Proposal.utility_asOne`
* `h0`: no shortfall of a goal costs anything
* `π`, `s`, `a`: the robot's policy, the state and the action

The result is the equation. -/
theorem sum_one_principal [Fintype I] (P : I → Served n St Γ Θ) {r : ℝ}
    (hr : ∀ i, (P i).discount = r) (P₀ : Served n St Γ Θ) (h0 : ∀ i, (P i).aspire = 0)
    (π : St → FinDist ℝ Ar) (s : St) (a : Ar) :
    ∑ i, D.worth (P i) π s a = D.worth (asOne P r P₀) π s a := by
  have e : ∀ i, D.worth (P i) π s a = (P i).alpha * (D.serving (P i)).assist π s a := fun i => by
    rw [worth, h0 i, zero_mul, sub_zero]
  have e' : D.worth (asOne P r P₀) π s a = (D.serving (asOne P r P₀)).assist π s a := by
    show 1 * _ - 0 * _ = _
    rw [one_mul, zero_mul, sub_zero]
  rw [Finset.sum_congr rfl fun i _ => e i, e']
  show ∑ i, (P i).alpha * ((D.belief s).expect fun θ => _) = (D.belief s).expect fun θ => _
  rw [← expect_weighted]
  refine congrArg _ (funext fun θ => ?_)
  show ∑ i, (P i).alpha * ((nextLaw D.model (D.given θ) s a).expect fun s' =>
      (P i).gain θ s' + (P i).discount * (D.serving (P i)).utility π θ s') =
    (nextLaw D.model (D.given θ) s a).expect fun s' =>
      ∑ i, (P i).alpha * (P i).gain θ s' + r * (D.serving (asOne P r P₀)).utility π θ s'
  rw [← expect_weighted]
  refine congrArg _ (funext fun s' => ?_)
  rw [utility_asOne P hr, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (P i).alpha * ((P i).gain θ s' + (P i).discount * (D.serving (P i)).utility π θ s') = _
  rw [hr i]
  ring

/-- **With the sum the rule for several principals is the rule for one**, if they have one discount
factor and no goal counts.

* `I`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `n`: the principals, the states, the robot's actions, the humans'
  actions, the goals of the humans, the types that the principal may have, the number of humans
  (implicit)
* `[Fintype I]`: `I` is finite
* `D`: the common data
* `P`, `r`, `hr`, `P₀`, `h0`: as in `Proposal.sum_one_principal`
* `b`, `v`, `p`: the strengths of the restraints, the versions and a behaviour

The result is the equivalence. -/
theorem servesAll_sum_iff [Fintype I] (P : I → Served n St Γ Θ) {r : ℝ}
    (hr : ∀ i, (P i).discount = r) (P₀ : Served n St Γ Θ) (h0 : ∀ i, (P i).aspire = 0)
    (b : Strengths) (v : Versions St Ar) (p : St → Ar → ℝ) :
    D.ServesAll (fun x : I → ℝ => ∑ i, x i) P b v p ↔
      (D.serving (asOne P r P₀)).Obeys (b.serving (asOne P r P₀)) v p := by
  have e : ∀ s c, D.score b.common.plus (v.plus b.common.harm fun π s a =>
      -∑ i, D.worth (P i) π s a) (D.policy p) s c =
        (D.serving (asOne P r P₀)).score (b.serving (asOne P r P₀)) v (D.policy p) s c :=
    fun s c => by
      rw [score_plus, score_common, score_serving, sum_one_principal P hr P₀ h0]
      ring
  show (∀ s, D.model.terminal s = false → p s ∈ lawsOn (D.model.robotMenu s) ∧
      ∀ a ∈ D.model.robotMenu s, p s a = Real.exp (D.score b.common.plus (v.plus b.common.harm
        fun π s a => -∑ i, D.worth (P i) π s a) (D.policy p) s a) / ((D.model.robotMenu s).map
          fun c => Real.exp (D.score b.common.plus (v.plus b.common.harm fun π s a =>
            -∑ i, D.worth (P i) π s a) (D.policy p) s c)).sum) ↔ _
  simp only [e]
  exact Iff.rfl

end Proposal

end SafeAgents.Constrained
