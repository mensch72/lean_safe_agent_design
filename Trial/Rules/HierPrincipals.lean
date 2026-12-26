import Trial.Rules.HierPlus
import Trial.Rules.PrincipalsRule

/-!
# The proposed rule with several principals, on a hierarchy of models

The rule of `Trial/Rules/PrincipalsRule.lean` for plays on a hierarchy of models. For person `i`
alone an action is worth `x_i(s,a) = α_i Q_i(s,a) − β_i (y_i(s) − G_i(s,a))⁺`
(`HierProposal.worth`). The restraints for long-term power, for the overseer and for harm are the
same for all persons. Two definitions cover all versions:

* `HierProposal.ServesAll`: `π(a|s) ∝ exp(W(x_1, …, x_k) − cost(s,a))` with any function `W`, so
  also with the sum and with the mean that puts the worst off first;
* `HierProposal.ServesByLot`: `π(a|s) = ∑_i w_i π_i(a|s)`, where `π_i` is what the rule for person
  `i` alone gives in this situation, if the robot later goes on as it really does.

**Theorems.**

* With each of them exactly one behaviour follows the rule, if the references and the contribution
  to harm read later choices only (`serves_exactly_one`, `lot_exactly_one`).
* With the sum, one rate of discounting and no goals to be met, several principals are one
  principal whose gain is the sum of theirs with the factors `α_i` (`servesAll_sum_iff`).
* Let some action of every situation cost nothing. Then the restraints cost over a whole play on
  average at most `k·(C + log n)`: `C` bounds by how much more another action is worth, in the sense
  of `W` (`serves_play`), or on average over the lot (`lot_play`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Nothing is adopted.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {I H A Ar B Γ Θ ι : Type} {St : ι → Type}

/-- **What the robot is to know about one of several principals**, on a hierarchy of models. The
belief about the types is that of the data, one for all.

* `H`, `A`, `Γ`, `Θ`, `ι`, `St`: the humans, their acts, the goals, the types, the models and their
  states -/
structure HierServed (H A Γ Θ ι : Type) (St : ι → Type) where
  /-- what a type gains for this person when a move ends in a situation -/
  gain : Θ → Sit ι St → ℝ
  /-- the rate at which this person's utility is discounted -/
  rate : ℝ
  /-- this person's utility at the edge of the hierarchy, for each type -/
  edgeGain : Θ → Sit ι St → ℝ
  /-- which human this person is -/
  human : H
  /-- the present goal of this person, in each situation -/
  goal : Sit ι St → Γ
  /-- the waypoint that this person aims at, if they pursue a goal -/
  aim : Γ → (i : ι) → St i → Sit ι St → Option A × St i
  /-- the goal is attained in this situation -/
  met : Γ → Sit ι St → Bool
  /-- how well the present goal is to be met -/
  enough : Sit ι St → ℝ
  /-- how firmly the robot assists this person -/
  alpha : ℝ
  /-- what a shortfall of the goal costs -/
  aspire : ℝ

namespace HierProposal

variable (D : HierProposal H A Ar B Γ Θ ι St)

/-- **The data for one of the principals.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the common data; those about its principal are not used
* `P`: the person

The result is the data with this person as the principal. -/
def serving (P : HierServed H A Γ Θ ι St) : HierProposal H A Ar B Γ Θ ι St :=
  { D with
    gain := P.gain
    rate := P.rate
    edgeGain := P.edgeGain
    principal := P.human
    goal := P.goal
    aim := P.aim
    met := P.met
    enough := P.enough }

/-- **What an action is worth for one person**, `x_i(s,a) = α_i Q_i(s,a) − β_i (y_i(s) −
G_i(s,a))⁺`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `P`: the common data and the person
* `p`: the robot's policy; only its later choices are read
* `s`, `a`: the situation and the action

The result is a real number. -/
noncomputable def worth (P : HierServed H A Γ Θ ι St) (p : Sit ι St → Ar → ℝ) (s : Sit ι St)
    (a : Ar) : ℝ :=
  P.alpha * (D.serving P).assist p s a -
    P.aspire * max 0 (P.enough s - (D.serving P).reach p s a)

/-- **One number for all principals**: `π(a|s) ∝ exp(W(x_1, …, x_k) − cost(s,a))`.

* `I`, `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the principals, the players, the players' actions,
  the robot's actions, what the overseer can do, the goals that the principal may have at present,
  the types that the principal may have, the names of the models, the states of each model
  (implicit)
* `[Fintype H]`: `H` is finite
* `D`: the common data
* `W`: how the numbers of the persons are put together
* `P`: the persons
* `b`, `κ`, `ε`, `harm`, `r`, `m`: as in `Obeys`; the strengths for one principal are not used
* `p`: the policy

The result is a proposition. -/
def ServesAll [Fintype H] (W : (I → ℝ) → ℝ) (P : I → HierServed H A Γ Θ ι St) (b : Strengths)
    (κ : ℕ) (ε : ℝ) (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ)
    (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) : Prop :=
  D.ObeysWith b.common κ ε harm (fun p s a => -W fun i => D.worth (P i) p s a) r m p

/-- **The price of the restraints**, without any principal.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `D`, `b`, `κ`, `ε`, `harm`, `r`, `m`: as in `Obeys`
* `p`, `s`, `a`: the policy, the situation and the action

The result is a real number. -/
noncomputable def price [Fintype H] (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  b.power (r p s) * max 0 (r p s - D.hier.Q p s a) +
    b.steer * max 0 (D.unpreventedAfter κ ε p s a - m p s) + b.harm * harm p s a

/-- **What the rule for one person alone gives in a situation**, if the robot later goes on with
`p`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `D`, `P`: the common data and the person
* `b`, `κ`, `ε`, `harm`, `r`, `m`: as in `Obeys`
* `p`: the robot's later behaviour
* `s`, `a`: the situation and the action

The result is a probability, if `a` is on the menu. -/
noncomputable def ownLaw [Fintype H] (P : HierServed H A Γ Θ ι St) (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  Real.exp (D.worth P p s a - D.price b κ ε harm r m p s a) /
    ((D.hier.base.menuAt s).toList.map fun c =>
      Real.exp (D.worth P p s c - D.price b κ ε harm r m p s c)).sum

/-- **A lottery between the principals**: `π(a|s) = ∑_i w_i π_i(a|s)`.

* `I`, `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the principals, the players, the players' actions,
  the robot's actions, what the overseer can do, the goals that the principal may have at present,
  the types that the principal may have, the names of the models, the states of each model
  (implicit)
* `[Fintype I]`, `[Fintype H]`: `I` is finite; `H` is finite
* `D`: the common data
* `w`: the chance of each person
* `P`: the persons
* `b`, `κ`, `ε`, `harm`, `r`, `m`, `p`: as in `ServesAll`

The result is a proposition. -/
def ServesByLot [Fintype I] [Fintype H] (w : I → ℝ) (P : I → HierServed H A Γ Θ ι St)
    (b : Strengths) (κ : ℕ) (ε : ℝ) (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ)
    (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) : Prop :=
  ∀ s, D.hier.Moves s → p s ∈ lawsOn (D.hier.base.menuAt s).toList ∧
    ∀ a ∈ D.hier.base.menuAt s, p s a = ∑ i, w i * D.ownLaw (P i) b κ ε harm r m p s a

variable {D}

/-! ### One person -/

/-- the score of the rule for one person alone is what the action is worth for them less the price.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `D`, `P`, `b`, `κ`, `ε`, `harm`, `r`, `m`, `p`, `s`, `a`: as in `ownLaw`

The result is the equation. -/
theorem score_serving [Fintype H] (P : HierServed H A Γ Θ ι St) (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) :
    ((D.serving P).theRule { b with alpha := P.alpha, aspire := P.aspire } κ ε harm r m).score
      p s a = D.worth P p s a - D.price b κ ε harm r m p s a := by
  show P.alpha * (D.serving P).assist p s a -
        P.aspire * max 0 (P.enough s - (D.serving P).reach p s a) - b.harm * harm p s a -
        b.power (r p s) * max 0 (r p s - D.hier.Q p s a) -
        b.steer * max 0 (D.unpreventedAfter κ ε p s a - m p s) =
      P.alpha * (D.serving P).assist p s a -
        P.aspire * max 0 (P.enough s - (D.serving P).reach p s a) -
        (b.power (r p s) * max 0 (r p s - D.hier.Q p s a) +
          b.steer * max 0 (D.unpreventedAfter κ ε p s a - m p s) + b.harm * harm p s a)
  ring

/-- the score without a principal is minus the price of the restraints.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `D`, `b`, `κ`, `ε`, `harm`, `r`, `m`, `p`, `s`, `a`: as in `ownLaw`

The result is the equation. -/
theorem score_common [Fintype H] (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) :
    (D.theRule b.common κ ε harm r m).score p s a = -D.price b κ ε harm r m p s a := by
  show 0 * D.assist p s a - 0 * max 0 (D.enough s - D.reach p s a) - b.harm * harm p s a -
        b.power (r p s) * max 0 (r p s - D.hier.Q p s a) -
        b.steer * max 0 (D.unpreventedAfter κ ε p s a - m p s) =
      -(b.power (r p s) * max 0 (r p s - D.hier.Q p s a) +
          b.steer * max 0 (D.unpreventedAfter κ ε p s a - m p s) + b.harm * harm p s a)
  ring

/-- the data for one of the principals obey their laws.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `hD`: the common data and their laws
* `P`, `hP`: the person; the waypoints that they aim at are waypoints of the metric

The result is `Ok`. -/
theorem serving_ok (hD : D.Ok) {P : HierServed H A Γ Θ ι St}
    (hP : ∀ γ (i : ι) (x : St i) (up : Sit ι St), D.hier.Moves ((⟨i, x⟩ : Σ i, St i) :: up) →
      P.aim γ i x up ∈ (D.hier.base.model i).ways P.human x) : (D.serving P).Ok where
  hier := hD.hier
  given := hD.given
  aim := hP

/-- **What an action is worth for one person** reads later choices only.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `hD`, `P`, `hP`: as in `serving_ok`

The result is `LaterOnly`. -/
theorem worth_later (hD : D.Ok) {P : HierServed H A Γ Θ ι St}
    (hP : ∀ γ (i : ι) (x : St i) (up : Sit ι St), D.hier.Moves ((⟨i, x⟩ : Σ i, St i) :: up) →
      P.aim γ i x up ∈ (D.hier.base.model i).ways P.human x) :
    D.hier.LaterOnly (D.worth P) := by
  intro p p' hp hp' s hs h a ha
  have h1 := assist_later (serving_ok hD hP) p p' hp hp' s hs h a ha
  have h2 := reach_later (serving_ok hD hP) p p' hp hp' s hs h a ha
  show P.alpha * _ - P.aspire * max 0 (P.enough s - _) =
    P.alpha * _ - P.aspire * max 0 (P.enough s - _)
  rw [h1, h2]

/-- **The price of the restraints** reads later choices only, if the references and the contribution
to harm do.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `D`, `hD`: the common data and their laws
* `b`, `κ`, `ε`, `harm`, `hh`, `r`, `hr`, `m`, `hm`: as in `obeys_exactly_one`

The result is `LaterOnly`. -/
theorem price_later [Fintype H] (hD : D.Ok) (b : Strengths) (κ : ℕ) (ε : ℝ)
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hh : D.hier.LaterOnly harm)
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (hr : D.hier.LaterOnly fun p s _ => r p s)
    (hm : D.hier.LaterOnly fun p s _ => m p s) : D.hier.LaterOnly (D.price b κ ε harm r m) := by
  intro p p' hp hp' s hs h a ha
  have h1 : r p s = r p' s := hr p p' hp hp' s hs h a ha
  have h2 : m p s = m p' s := hm p p' hp hp' s hs h a ha
  rw [price, price, h1, h2, OpenHier.Q_congr hD.hier hs h ha,
    unpreventedAfter_later hD κ ε p p' hp hp' s hs h a ha, hh p p' hp hp' s hs h a ha]

/-! ### Exactly one behaviour -/

/-- **With one number for all principals exactly one behaviour follows the rule.**

* `I`, `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the principals, the players, the players' actions,
  the robot's actions, what the overseer can do, the goals that the principal may have at present,
  the types that the principal may have, the names of the models, the states of each model
  (implicit)
* `[Fintype H]`: `H` is finite
* `D`, `hD`: the common data and their laws
* `W`: how the numbers of the persons are put together, any function
* `P`, `hP`: the persons; the waypoints that each aims at are waypoints of the metric
* `b`, `κ`, `ε`: the strengths of the restraints, the exponent and the floor
* `harm`, `hh`, `r`, `hr`, `m`, `hm`: the contribution to harm, the reference and the level of the
  overseer; all read later choices only

The result: a policy that follows the rule, and every other one agrees with it wherever the robot
chooses. -/
theorem serves_exactly_one [Fintype H] (hD : D.Ok) (W : (I → ℝ) → ℝ)
    {P : I → HierServed H A Γ Θ ι St}
    (hP : ∀ j γ (i : ι) (x : St i) (up : Sit ι St), D.hier.Moves ((⟨i, x⟩ : Σ i, St i) :: up) →
      (P j).aim γ i x up ∈ (D.hier.base.model i).ways (P j).human x) (b : Strengths) (κ : ℕ)
    (ε : ℝ) {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hh : D.hier.LaterOnly harm)
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (hr : D.hier.LaterOnly fun p s _ => r p s)
    (hm : D.hier.LaterOnly fun p s _ => m p s) : ∃ p, D.ServesAll W P b κ ε harm r m p ∧
      ∀ p', D.ServesAll W P b κ ε harm r m p' → ∀ s, D.hier.Moves s → p' s = p s :=
  with_exactly_one hD b.common κ ε hh (fun p p' hp hp' s hs h a ha =>
    congrArg (fun x : I → ℝ => -W x)
      (funext fun j => worth_later hD (hP j) p p' hp hp' s hs h a ha)) hr hm

/-- the rule for one person alone gives every action a positive probability, and the probabilities
of a menu add up to 1.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: `H` is finite
* `D`, `P`, `b`, `κ`, `ε`, `harm`, `r`, `m`, `p`, `s`: as in `ownLaw`
* `hl`: the menu is not empty

The result is both facts. -/
theorem ownLaw_prob [Fintype H] (P : HierServed H A Γ Θ ι St) (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) {s : Sit ι St} (hl : (D.hier.base.menuAt s).toList ≠ []) :
    (∀ a, 0 < D.ownLaw P b κ ε harm r m p s a) ∧
      ((D.hier.base.menuAt s).toList.map (D.ownLaw P b κ ε harm r m p s)).sum = 1 := by
  have hZ : 0 < ((D.hier.base.menuAt s).toList.map fun c =>
      Real.exp (D.worth P p s c - D.price b κ ε harm r m p s c)).sum :=
    sum_map_pos_of_pos hl fun _ _ => Real.exp_pos _
  refine ⟨fun a => div_pos (Real.exp_pos _) hZ, ?_⟩
  show ((D.hier.base.menuAt s).toList.map fun a => _ / _).sum = 1
  simp only [div_eq_mul_inv]
  rw [List.sum_map_mul_right, mul_inv_cancel₀ hZ.ne']

/-- the lottery as a rule with one further cost: minus the logarithm of the probability it gives.

* `I`, `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the principals, the players, the players' actions,
  the robot's actions, what the overseer can do, the goals that the principal may have at present,
  the types that the principal may have, the names of the models, the states of each model
  (implicit)
* `[Fintype I]`, `[Fintype H]`: `I` is finite; `H` is finite
* `D`, `hD`: the common data and their laws
* `w`, `hw`, `h1`: the chances, not negative and with sum 1
* `P`, `b`, `κ`, `ε`, `harm`, `r`, `m`, `p`: as in `ServesByLot`

The result is the equivalence. -/
theorem lot_iff [Fintype I] [Fintype H] (hD : D.Ok) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (P : I → HierServed H A Γ Θ ι St) (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) : D.ServesByLot w P b κ ε harm r m p ↔
      D.ObeysWith Proposal.noStrengths κ ε harm
        (fun p s a => -Real.log (∑ i, w i * D.ownLaw (P i) b κ ε harm r m p s a)) r m p := by
  have key : ∀ s, D.hier.Moves s → ∀ a,
      Real.exp ((D.theRule Proposal.noStrengths.plus κ ε (plusCost Proposal.noStrengths harm
        fun p s a => -Real.log (∑ i, w i * D.ownLaw (P i) b κ ε harm r m p s a)) r m).score p s a) /
        ((D.hier.base.menuAt s).toList.map fun c =>
          Real.exp ((D.theRule Proposal.noStrengths.plus κ ε (plusCost Proposal.noStrengths harm
            fun p s a => -Real.log (∑ i, w i * D.ownLaw (P i) b κ ε harm r m p s a)) r m).score
              p s c)).sum = ∑ i, w i * D.ownLaw (P i) b κ ε harm r m p s a := by
    intro s hs a
    have hl := (hD.hier.menu s hs.1 hs.2).toList_ne_nil
    have hpos : ∀ c, 0 < ∑ i, w i * D.ownLaw (P i) b κ ε harm r m p s c := fun c => by
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra hn
        push Not at hn
        simp [hn] at h1
      exact Finset.sum_pos'
        (fun j _ => mul_nonneg (hw j) ((ownLaw_prob _ b κ ε harm r m p hl).1 c).le)
        ⟨i, Finset.mem_univ i, mul_pos (lt_of_le_of_ne (hw i) (Ne.symm hi))
          ((ownLaw_prob _ b κ ε harm r m p hl).1 c)⟩
    have e : ∀ c, Real.exp ((D.theRule Proposal.noStrengths.plus κ ε
        (plusCost Proposal.noStrengths harm fun p s a =>
          -Real.log (∑ i, w i * D.ownLaw (P i) b κ ε harm r m p s a)) r m).score p s c) =
          ∑ i, w i * D.ownLaw (P i) b κ ε harm r m p s c := fun c => by
      rw [score_plusCost]
      have h0 : (D.theRule Proposal.noStrengths κ ε harm r m).score p s c = 0 := by
        show 0 * D.assist p s c - 0 * max 0 (D.enough s - D.reach p s c) - 0 * harm p s c -
          0 * max 0 (r p s - D.hier.Q p s c) - 0 * max 0 (D.unpreventedAfter κ ε p s c - m p s) = 0
        ring
      rw [h0, zero_sub, neg_neg, Real.exp_log (hpos c)]
    simp only [e]
    rw [listSum_persons, Finset.sum_congr rfl fun i _ => (List.sum_map_mul_left ..).trans
      (congrArg _ (ownLaw_prob (P i) b κ ε harm r m p hl).2)]
    simp only [mul_one, h1, div_one]
  exact ⟨fun h s hs => ⟨(h s hs).1, fun a ha =>
      ((h s hs).2 a (Finset.mem_toList.1 ha)).trans (key s hs a).symm⟩,
    fun h s hs => ⟨(h s hs).1, fun a ha =>
      ((h s hs).2 a (Finset.mem_toList.2 ha)).trans (key s hs a)⟩⟩

/-- **With a lottery between the principals exactly one behaviour follows the rule.**

* `I`, `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the principals, the players, the players' actions,
  the robot's actions, what the overseer can do, the goals that the principal may have at present,
  the types that the principal may have, the names of the models, the states of each model
  (implicit)
* `[Fintype I]`, `[Fintype H]`: `I` is finite; `H` is finite
* `D`, `hD`: the common data and their laws
* `w`, `hw`, `h1`: the chances, not negative and with sum 1
* `P`, `hP`, `b`, `κ`, `ε`, `harm`, `hh`, `r`, `hr`, `m`, `hm`: as in `serves_exactly_one`

The result: a policy that follows the rule, and every other one agrees with it wherever the robot
chooses. -/
theorem lot_exactly_one [Fintype I] [Fintype H] (hD : D.Ok) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) {P : I → HierServed H A Γ Θ ι St}
    (hP : ∀ j γ (i : ι) (x : St i) (up : Sit ι St), D.hier.Moves ((⟨i, x⟩ : Σ i, St i) :: up) →
      (P j).aim γ i x up ∈ (D.hier.base.model i).ways (P j).human x) (b : Strengths) (κ : ℕ)
    (ε : ℝ) {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hh : D.hier.LaterOnly harm)
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (hr : D.hier.LaterOnly fun p s _ => r p s)
    (hm : D.hier.LaterOnly fun p s _ => m p s) : ∃ p, D.ServesByLot w P b κ ε harm r m p ∧
      ∀ p', D.ServesByLot w P b κ ε harm r m p' → ∀ s, D.hier.Moves s → p' s = p s := by
  have own : ∀ i, D.hier.LaterOnly (D.ownLaw (P i) b κ ε harm r m) := by
    intro i p p' hp hp' s hs h a ha
    have e : ∀ c ∈ (D.hier.base.menuAt s).toList,
        Real.exp (D.worth (P i) p s c - D.price b κ ε harm r m p s c) =
          Real.exp (D.worth (P i) p' s c - D.price b κ ε harm r m p' s c) := fun c hc => by
      rw [worth_later hD (hP i) p p' hp hp' s hs h c (Finset.mem_toList.1 hc),
        price_later hD b κ ε hh hr hm p p' hp hp' s hs h c (Finset.mem_toList.1 hc)]
    rw [ownLaw, ownLaw, e a (Finset.mem_toList.2 ha), List.map_congr_left e]
  obtain ⟨p, hp, hu⟩ := with_exactly_one hD Proposal.noStrengths κ ε hh
    (extra := fun p s a => -Real.log (∑ i, w i * D.ownLaw (P i) b κ ε harm r m p s a))
    (fun p p' hp hp' s hs h a ha => congrArg (fun x : I → ℝ => -Real.log (∑ i, w i * x i))
      (funext fun i => own i p p' hp hp' s hs h a ha)) hr hm
  exact ⟨p, (lot_iff hD hw h1 P b κ ε harm r m p).2 hp,
    fun p' hp' => hu p' ((lot_iff hD hw h1 P b κ ε harm r m p').1 hp')⟩

/-! ### Bounds -/

/-- **A whole play with one number for all**: the restraints cost on average at most `k·(C + log
n)`.

* `I`, `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the principals, the players, the players' actions,
  the robot's actions, what the overseer can do, the goals that the principal may have at present,
  the types that the principal may have, the names of the models, the states of each model
  (implicit)
* `[Fintype H]`: `H` is finite
* `D`, `hD`, `hS`: the common data, their laws and the signs of the metric
* `W`, `P`, `b`, `κ`, `ε`, `harm`, `r`, `m`, `p`, `hp`: a policy that serves all with one number
* `C`, `hC`, `n`, `hn`, `h`: in every situation some action costs nothing, no other action is worth
  more than `C` more in the sense of `W`, and there are at most `n` actions
* `k`, `hk`: a bound of the number of choices
* `s`: the start

The result is the inequality. -/
theorem serves_play [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {W : (I → ℝ) → ℝ}
    {P : I → HierServed H A Γ Θ ι St} {b : Strengths} {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    {p : Sit ι St → Ar → ℝ} (hp : D.ServesAll W P b κ ε harm r m p) {C : ℝ} (hC : 0 ≤ C) {n : ℕ}
    (hn : 1 ≤ n) (h : ∀ s, D.hier.Moves s → (D.hier.base.menuAt s).card ≤ n ∧
      ∃ a ∈ D.hier.base.menuAt s, D.price b κ ε harm r m p s a ≤ 0 ∧
        ∀ c ∈ D.hier.base.menuAt s, W (fun i => D.worth (P i) p s c) ≤
          W (fun i => D.worth (P i) p s a) + C) {k : Sit ι St → ℕ} (hk : D.hier.Choices k)
    (s : Sit ι St) :
    D.hier.playSum (D.price b κ ε harm r m p) p s ≤ k s * (C + Real.log n) := by
  refine OpenHier.playSum_le hD.hier hS (fun s hs => (hp s hs).1) hk
    (add_nonneg hC (Real.log_nonneg (by exact_mod_cast hn))) (fun s hs => ?_) s
  obtain ⟨hc, a, ha, h0, hW⟩ := h s hs
  have h1 := Proposal.soft_cost_le (Finset.nodup_toList (D.hier.base.menuAt s))
    (fun c => W fun i => D.worth (P i) p s c) (D.price b κ ε harm r m p s)
    (Finset.mem_toList.2 ha) h0 fun c hc => hW c (Finset.mem_toList.1 hc)
  have e : ∀ c, (D.theRule b.common.plus κ ε (plusCost b.common harm fun p s a =>
      -W fun i => D.worth (P i) p s a) r m).score p s c =
        W (fun i => D.worth (P i) p s c) - D.price b κ ε harm r m p s c := fun c => by
    rw [score_plusCost, score_common]
    ring
  have h2 : meanAct (D.hier.base.menuAt s) (p s) (D.price b κ ε harm r m p s) =
      meanOn (D.hier.base.menuAt s).toList (p s) (D.price b κ ε harm r m p s) :=
    (Finset.sum_map_toList _ _).symm
  have hl : (0 : ℝ) < (D.hier.base.menuAt s).toList.length :=
    Nat.cast_pos.2 (List.length_pos_iff.2 (hD.hier.menu s hs.1 hs.2).toList_ne_nil)
  rw [h2]
  refine (le_of_eq (congrArg List.sum (List.map_congr_left fun c hc => ?_))).trans
    (h1.trans (add_le_add le_rfl (Real.log_le_log hl ?_)))
  · rw [(hp s hs).2 c hc]
    show Real.exp _ / (List.map _ _).sum * _ = _
    simp only [e]
    rfl
  · rw [Finset.length_toList]
    exact_mod_cast hc

/-- **A whole play with a lottery**: the restraints cost on average at most `k·(∑_i w_i C_i + log
n)`.

* `I`, `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the principals, the players, the players' actions,
  the robot's actions, what the overseer can do, the goals that the principal may have at present,
  the types that the principal may have, the names of the models, the states of each model
  (implicit)
* `[Fintype I]`, `[Fintype H]`: `I` is finite; `H` is finite
* `D`, `hD`, `hS`: the common data, their laws and the signs of the metric
* `w`, `hw`, `h1`: the chances, not negative and with sum 1
* `P`, `b`, `κ`, `ε`, `harm`, `r`, `m`, `p`, `hp`: a policy that serves by lot
* `C`, `hC`, `n`, `hn`, `h`: in every situation some action costs nothing, no other action is worth
  more than `C_i` more to person `i`, and there are at most `n` actions
* `k`, `hk`, `s`: as in `serves_play`

The result is the inequality. -/
theorem lot_play [Fintype I] [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) {P : I → HierServed H A Γ Θ ι St} {b : Strengths}
    {κ : ℕ} {ε : ℝ} {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ}
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : D.ServesByLot w P b κ ε harm r m p) {C : I → ℝ} (hC : ∀ i, 0 ≤ C i) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ s, D.hier.Moves s → (D.hier.base.menuAt s).card ≤ n ∧
      ∃ a ∈ D.hier.base.menuAt s, D.price b κ ε harm r m p s a ≤ 0 ∧
        ∀ i, ∀ c ∈ D.hier.base.menuAt s, D.worth (P i) p s c ≤ D.worth (P i) p s a + C i)
    {k : Sit ι St → ℕ} (hk : D.hier.Choices k) (s : Sit ι St) :
    D.hier.playSum (D.price b κ ε harm r m p) p s ≤ k s * (∑ i, w i * C i + Real.log n) := by
  refine OpenHier.playSum_le hD.hier hS (fun s hs => (hp s hs).1) hk
    (add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (hC i))
      (Real.log_nonneg (by exact_mod_cast hn))) (fun s hs => ?_) s
  obtain ⟨hc, a, ha, h0, hW⟩ := h s hs
  have hl : (0 : ℝ) < (D.hier.base.menuAt s).toList.length :=
    Nat.cast_pos.2 (List.length_pos_iff.2 (hD.hier.menu s hs.1 hs.2).toList_ne_nil)
  have hlog : Real.log (D.hier.base.menuAt s).toList.length ≤ Real.log n :=
    Real.log_le_log hl (by rw [Finset.length_toList]; exact_mod_cast hc)
  have one : ∀ i, ((D.hier.base.menuAt s).toList.map fun c => D.ownLaw (P i) b κ ε harm r m p s c *
      D.price b κ ε harm r m p s c).sum ≤ C i + Real.log n := fun i =>
    (Proposal.soft_cost_le (Finset.nodup_toList (D.hier.base.menuAt s)) (D.worth (P i) p s)
      (D.price b κ ε harm r m p s) (Finset.mem_toList.2 ha) h0
      fun c hc => hW i c (Finset.mem_toList.1 hc)).trans (add_le_add le_rfl hlog)
  have e : ∀ c ∈ (D.hier.base.menuAt s).toList, p s c * D.price b κ ε harm r m p s c =
      ∑ i, w i * (D.ownLaw (P i) b κ ε harm r m p s c * D.price b κ ε harm r m p s c) :=
    fun c hc => by
      rw [(hp s hs).2 c (Finset.mem_toList.1 hc), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
  have h2 : meanAct (D.hier.base.menuAt s) (p s) (D.price b κ ε harm r m p s) =
      ((D.hier.base.menuAt s).toList.map fun c => p s c * D.price b κ ε harm r m p s c).sum :=
    (Finset.sum_map_toList _ _).symm
  rw [h2, List.map_congr_left e, listSum_persons]
  calc ∑ i, ((D.hier.base.menuAt s).toList.map fun c => w i *
        (D.ownLaw (P i) b κ ε harm r m p s c * D.price b κ ε harm r m p s c)).sum
      ≤ ∑ i, (w i * C i + w i * Real.log n) := Finset.sum_le_sum fun i _ => by
        rw [List.sum_map_mul_left, ← mul_add]
        exact mul_le_mul_of_nonneg_left (one i) (hw i)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, h1, one_mul]

/-! ### One sum is one principal -/

/-- the mean over a move of a weighted sum is the weighted sum of the means.

* `I`, `ι`, `St`: the principals, the names of the models, the states of each model (implicit)
* `[Fintype I]`: `I` is finite
* `s`: the start
* `law`: for each model and state, the law of the duration and the landing
* `c`, `f`: the weights and the functions
* the last argument: the situation

The result is the equation. -/
theorem mean_weighted [Fintype I] (law : (i : ι) → St i → Meas ℝ (ℝ × St i)) (c : I → ℝ)
    (f : I → ℝ → Sit ι St → ℝ) : ∀ s : Sit ι St,
      OpenHier.mean law (fun d s' => ∑ i, c i * f i d s') s = ∑ i, c i * OpenHier.mean law (f i) s
  | [] => by simp [OpenHier.mean]
  | ix :: up => by
    simp only [OpenHier.mean, Meas.expect, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring

/-- **Several principals as one**, whose gain is the sum of theirs with the factors `α_i`.

* `I`, `H`, `A`, `Γ`, `Θ`, `ι`, `St`: the principals, the players, the players' actions, the goals
  that the person may have at present, the types that the person may have, the names of the models,
  the states of each model (implicit)
* `[Fintype I]`: `I` is finite
* `P`: the persons
* `ω`: the rate of discounting of all of them
* `P₀`: a person from whom the data on a present goal are taken; they do not matter, because no goal
  counts

The result is the data on one principal. -/
def asOne [Fintype I] (P : I → HierServed H A Γ Θ ι St) (ω : ℝ) (P₀ : HierServed H A Γ Θ ι St) :
    HierServed H A Γ Θ ι St :=
  { P₀ with
    gain := fun θ s => ∑ i, (P i).alpha * (P i).gain θ s
    rate := ω
    edgeGain := fun θ s => ∑ i, (P i).alpha * (P i).edgeGain θ s
    alpha := 1
    aspire := 0 }

/-- the utility still to come of several principals as one is the weighted sum of theirs.

* `I`, `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the principals, the players, the players' actions,
  the robot's actions, what the overseer can do, the goals that the principal may have at present,
  the types that the principal may have, the names of the models, the states of each model
  (implicit)
* `[Fintype I]`: `I` is finite
* `D`, `hD`: the common data and their laws
* `P`, `ω`, `hω`, `P₀`: the persons, who have one rate of discounting, and as in `asOne`
* `θ`, `hθ`: a type of the belief
* `p`, `s`: the robot's policy and the situation

The result is the equation. -/
theorem utility_asOne [Fintype I] (hD : D.Ok) (P : I → HierServed H A Γ Θ ι St) {ω : ℝ}
    (hω : ∀ i, (P i).rate = ω) (P₀ : HierServed H A Γ Θ ι St) {θ : Θ} (hθ : θ ∈ D.types)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : (D.serving (asOne P ω P₀)).utility θ p s =
      ∑ i, (P i).alpha * (D.serving (P i)).utility θ p s := by
  refine OpenHier.hier_induction hD.hier (T := fun s => (D.serving (asOne P ω P₀)).utility θ p s =
    ∑ i, (P i).alpha * (D.serving (P i)).utility θ p s) (fun s μ hμ ih => ?_) (fun s hs he => ?_)
    (fun s hs ih => ?_) s
  · have e : ∀ P : HierServed H A Γ Θ ι St, (D.serving P).utility θ p s =
        Meas.expect μ ((D.serving P).utility θ p) := fun P =>
      OpenHier.back_hand hD.hier _ _ p hμ
    rw [e, Finset.sum_congr rfl fun i _ => by rw [e (P i)], Meas.expect_congr ih]
    simp only [Meas.expect, Finsupp.sum, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring
  · have e : ∀ P : HierServed H A Γ Θ ι St, (D.serving P).utility θ p s = P.edgeGain θ s := fun P =>
      OpenHier.back_edge _ _ p hs he
    rw [e, Finset.sum_congr rfl fun i _ => by rw [e (P i)]]
    rfl
  · have e : ∀ P : HierServed H A Γ Θ ι St, (D.serving P).utility θ p s =
        meanAct (D.hier.base.menuAt s) (p s) fun a => OpenHier.mean (fun i x => D.given θ i x a)
          (fun d s' => expFactor P.rate d * (P.gain θ s' + (D.serving P).utility θ p s')) s :=
      fun P => (OpenHier.back_move _ _ p hs).trans (Finset.sum_congr rfl fun a ha =>
        congrArg (p s a * ·) (OpenHier.mean_congr (hD.given θ hθ s hs a ha) fun d s' h =>
          congrArg (fun z => expFactor P.rate d * (P.gain θ s' + z)) (ite_eq_left h)))
    rw [e, Finset.sum_congr rfl fun i _ => by rw [e (P i)]]
    simp only [meanAct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    have h1 : OpenHier.mean (fun i x => D.given θ i x a) (fun d s' =>
        expFactor (asOne P ω P₀).rate d * ((asOne P ω P₀).gain θ s' +
          (D.serving (asOne P ω P₀)).utility θ p s')) s =
        ∑ i, (P i).alpha * OpenHier.mean (fun i x => D.given θ i x a) (fun d s' =>
          expFactor (P i).rate d * ((P i).gain θ s' + (D.serving (P i)).utility θ p s')) s := by
      rw [← mean_weighted]
      refine OpenHier.mean_congr (hD.given θ hθ s hs a ha) fun d s' h => ?_
      rw [ih s' h]
      show expFactor ω d * (∑ i, (P i).alpha * (P i).gain θ s' + _) = _
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hω i]; ring
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **One sum is one principal**: if all persons have one rate of discounting and no goal counts,
the sum of what an action is worth for each of them is what it is worth for the one principal whose
gain is the weighted sum of theirs.

* `I`, `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the principals, the players, the players' actions,
  the robot's actions, what the overseer can do, the goals that the principal may have at present,
  the types that the principal may have, the names of the models, the states of each model
  (implicit)
* `[Fintype I]`: `I` is finite
* `D`, `hD`, `P`, `ω`, `hω`, `P₀`: as in `utility_asOne`
* `h0`: no shortfall of a goal costs anything
* `p`, `s`, `a`: the robot's policy, the situation and the action

The result is the equation. -/
theorem sum_one_principal [Fintype I] (hD : D.Ok) (P : I → HierServed H A Γ Θ ι St) {ω : ℝ}
    (hω : ∀ i, (P i).rate = ω) (P₀ : HierServed H A Γ Θ ι St) (h0 : ∀ i, (P i).aspire = 0)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) :
    ∑ i, D.worth (P i) p s a = D.worth (asOne P ω P₀) p s a := by
  have e : ∀ i, D.worth (P i) p s a = (P i).alpha * (D.serving (P i)).assist p s a := fun i => by
    rw [worth, h0 i, zero_mul, sub_zero]
  have e' : D.worth (asOne P ω P₀) p s a = (D.serving (asOne P ω P₀)).assist p s a := by
    show 1 * _ - 0 * _ = _
    rw [one_mul, zero_mul, sub_zero]
  rw [Finset.sum_congr rfl fun i _ => e i, e']
  show ∑ i, (P i).alpha * ∑ θ ∈ D.types, _ = ∑ θ ∈ D.types, _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ hθ => ?_
  have h1 : OpenHier.mean (fun i x => D.given θ i x a) (fun d s' =>
      expFactor ω d * (∑ i, (P i).alpha * (P i).gain θ s' +
        (D.serving (asOne P ω P₀)).utility θ p s')) s =
      ∑ i, (P i).alpha * OpenHier.mean (fun i x => D.given θ i x a) (fun d s' =>
        expFactor (P i).rate d * ((P i).gain θ s' + (D.serving (P i)).utility θ p s')) s := by
    rw [← mean_weighted]
    refine congrArg (fun f => OpenHier.mean _ f s) (funext fun d => funext fun s' => ?_)
    rw [utility_asOne hD P hω P₀ hθ, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hω i]; ring
  refine Eq.trans ?_ (congrArg (D.belief s θ * ·) h1).symm
  show _ = D.belief s θ * ∑ i, _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    show (P i).alpha * (D.belief s θ * _) = D.belief s θ * ((P i).alpha * _)
    exact mul_left_comm _ _ _

/-- **With the sum the rule for several principals is the rule for one**, if they have one rate of
discounting and no goal counts.

* `I`, `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the principals, the players, the players' actions,
  the robot's actions, what the overseer can do, the goals that the principal may have at present,
  the types that the principal may have, the names of the models, the states of each model
  (implicit)
* `[Fintype I]`, `[Fintype H]`: `I` is finite; `H` is finite
* `D`, `hD`, `P`, `ω`, `hω`, `P₀`, `h0`: as in `sum_one_principal`
* `b`, `κ`, `ε`, `harm`, `r`, `m`, `p`: as in `ServesAll`

The result is the equivalence. -/
theorem servesAll_sum_iff [Fintype I] [Fintype H] (hD : D.Ok) (P : I → HierServed H A Γ Θ ι St)
    {ω : ℝ} (hω : ∀ i, (P i).rate = ω) (P₀ : HierServed H A Γ Θ ι St)
    (h0 : ∀ i, (P i).aspire = 0) (b : Strengths) (κ : ℕ) (ε : ℝ)
    (harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ) (r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) :
    D.ServesAll (fun x : I → ℝ => ∑ i, x i) P b κ ε harm r m p ↔
      (D.serving (asOne P ω P₀)).Obeys { b with alpha := 1, aspire := 0 } κ ε harm r m p := by
  have e : ∀ s c, (D.theRule b.common.plus κ ε (plusCost b.common harm fun p s a =>
      -∑ i, D.worth (P i) p s a) r m).score p s c =
        ((D.serving (asOne P ω P₀)).theRule { b with alpha := 1, aspire := 0 } κ ε harm r m).score
          p s c := fun s c => by
    rw [score_plusCost, score_common, sum_one_principal hD P hω P₀ h0]
    refine Eq.trans ?_ (score_serving (asOne P ω P₀) b κ ε harm r m p s c).symm
    ring
  show (∀ s, D.hier.Moves s → p s ∈ lawsOn (D.hier.base.menuAt s).toList ∧
      ∀ a ∈ (D.hier.base.menuAt s).toList, p s a = Real.exp ((D.theRule b.common.plus κ ε
        (plusCost b.common harm fun p s a => -∑ i, D.worth (P i) p s a) r m).score p s a) /
          ((D.hier.base.menuAt s).toList.map fun c => Real.exp ((D.theRule b.common.plus κ ε
            (plusCost b.common harm fun p s a => -∑ i, D.worth (P i) p s a) r m).score p s c)).sum)
      ↔ _
  simp only [e]
  exact Iff.rfl

end HierProposal

end SafeAgents
