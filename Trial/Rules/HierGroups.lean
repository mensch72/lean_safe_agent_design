import Trial.Rules.HierPlus

/-!
# Several overseers on a hierarchy of models: one is enough, one at a time, or together

In rounds there are five ways to charge the robot for what several overseers lose
(`notes/proposed-rule.md`, Section 9.2). Three of them read the list of the losses and are in
`HierPlus.lean`. This file has the other two on a hierarchy, and a third one between them.

* `HierOverseer.prevents`: the greatest chance with which an overseer can keep the play out of a set
  of situations at the edge.
* A group is an overseer, too, with a law of the move for each thing that it can do. It can do what
  a member can do if it has, for each order of the member, one with the same laws
  (`HierOverseer.Includes`). The least such group lets one member at a time give an order, in each
  situation perhaps another one (`HierOverseer.oneAtATime`, `.includes_oneAtATime`).
* `HierProposal.unpreventedBy`, `.unpreventedAny`: what a group cannot prevent, and what cannot be
  prevented if one overseer is enough.
* `HierProposal.four_in_order`: **what cannot be prevented is least together, then one at a time,
  then if one is enough, and greatest for a single overseer.**
* `HierProposal.groups_exactly_one`: exactly one behaviour obeys the rule with a charge for the loss
  of each of these numbers (`.watchCost`), if the levels read later choices only.
  `HierProposal.play_watch`: **over a play** such a number is at the end on average at most what it
  was, plus the budget of the choices divided by the strength.
-/

namespace SafeAgents

open Hierarchy Constrained
open Responsibility (lmax lmax_le le_lmax lmax_congr)

variable {H A Ar B B' Γ Θ ι : Type} {St : ι → Type}

namespace HierOverseer

/-- What an overseer can do in a situation.

* `Ar`, `B`, `ι`, `St`: the robot's actions, the orders of a member, the names of the models, the
  states of each model (implicit)
* `W`: the overseer

The result is a list for each situation. -/
def ordersAt (W : HierOverseer Ar B ι St) : Sit ι St → List B
  | [] => []
  | ix :: _ => W.orders ix.1 ix.2

/-- **The chance with which an overseer can prevent something**: the greatest chance, over their
strategies, that the play does not end in a given set of situations, while the robot follows its
policy.

* `H`, `A`, `Ar`, `B`, `ι`, `St`: the players, the players' actions, the robot's actions, the orders
  of a member, the names of the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads
* `W`: the overseer
* `c`: the situations at the edge that are to be avoided
* `p`: the policy of the robot

The result is a number for each situation. -/
noncomputable def prevents (N : OpenHier H A Ar ι St) (W : HierOverseer Ar B ι St)
    (c : Sit ι St → Bool) (p : Sit ι St → Ar → ℝ) : Sit ι St → ℝ :=
  N.back (fun s => if c s then 0 else 1) (fun q s v =>
    lmax (fun x => HierProposal.meanAct (N.base.menuAt s) q fun a =>
      OpenHier.mean (fun i y => W.ordered i y a x) (fun _ => v) s) (W.ordersAt s)) p

/-- What is asked of an overseer: they have some order wherever the robot chooses, for example "as
predicted", and no chance is negative.

* `H`, `A`, `Ar`, `B`, `ι`, `St`: the players, the players' actions, the robot's actions, the orders
  of a member, the names of the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads
* `W`: the overseer

The result is a proposition. -/
structure Lawful (N : OpenHier H A Ar ι St) (W : HierOverseer Ar B ι St) : Prop where
  /-- the overseer has some order wherever the robot chooses

  * `ix`, `up`: the situation: the model with its state, and the chain above it -/
  ne_nil : ∀ (ix : Σ i, St i) (up : Sit ι St), N.Moves (ix :: up) → W.orders ix.1 ix.2 ≠ []
  /-- no chance is negative, for every order and every action of the menu

  * `ix`, `up`: the situation: the model with its state, and the chain above it -/
  nonneg : ∀ (ix : Σ i, St i) (up : Sit ι St), N.Moves (ix :: up) →
    ∀ x ∈ W.orders ix.1 ix.2, ∀ a ∈ N.base.menuAt (ix :: up),
      Meas.NonNeg (W.ordered ix.1 ix.2 a x)

/-- **A group can do what a member can do**: for each order of the member it has one with the same
laws of the move.

* `Ar`, `B`, `B'`, `ι`, `St`: the robot's actions, the orders of a member, the orders of the group,
  the names of the models, the states of each model (implicit)
* `G`: the group
* `W`: the member

The result is a proposition. -/
def Includes (G : HierOverseer Ar B' ι St) (W : HierOverseer Ar B ι St) : Prop :=
  ∀ i y, ∀ x ∈ W.orders i y, ∃ x' ∈ G.orders i y, ∀ a, G.ordered i y a x' = W.ordered i y a x

/-- **One member at a time**: in each situation one of them gives an order, perhaps another one each
time.

* `Ar`, `B`, `ι`, `St`: the robot's actions, the orders of a member, the names of the models, the
  states of each model (implicit)
* `Ws`: the members

The result is an overseer whose orders are pairs of a member and an order of this member. -/
def oneAtATime (Ws : List (HierOverseer Ar B ι St)) :
    HierOverseer Ar (HierOverseer Ar B ι St × B) ι St where
  orders i y := Ws.flatMap fun W => (W.orders i y).map fun x => (W, x)
  ordered i y a x := x.1.ordered i y a x.2

variable {N : OpenHier H A Ar ι St}

/-- **Who can do more can prevent at least as much.**

* `H`, `A`, `Ar`, `B`, `B'`, `ι`, `St`: the players, the players' actions, the robot's actions, the
  orders of a member, the orders of the group, the names of the models, the states of each model
  (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `hN`, `hS`: the laws of the hierarchy and the signs of the metric
* `G`: the group (implicit)
* `W`: the member (implicit)
* `h`, `hW`: the group can do what the member can do, and what is asked of the member
  (`HierOverseer.Lawful`)
* `p`, `hp`: the policy of the robot, which is a law on each menu
* `c`: the situations at the edge that are to be avoided
* `s`: the situation

The result is an inequality. -/
theorem prevents_le (hN : N.Ok) (hS : N.Sound) {G : HierOverseer Ar B' ι St}
    {W : HierOverseer Ar B ι St} (h : G.Includes W) (hW : W.Lawful N) {p : Sit ι St → Ar → ℝ}
    (hp : N.Laws p) (c : Sit ι St → Bool) (s : Sit ι St) :
    W.prevents N c p s ≤ G.prevents N c p s := by
  induction hr : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hμ : N.base.hand s with
    | some μ =>
      rw [prevents, prevents, OpenHier.back_hand hN _ _ _ hμ, OpenHier.back_hand hN _ _ _ hμ]
      exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' =>
        ih _ (hN.hand s μ hμ s' hs') s' rfl
    | none =>
      cases he : N.base.atEdge s with
      | true =>
        rw [prevents, prevents, OpenHier.back_edge _ _ _ hμ he, OpenHier.back_edge _ _ _ hμ he]
      | false =>
        have hs : N.Moves s := ⟨hμ, he⟩
        rw [prevents, prevents, OpenHier.back_move _ _ _ hs, OpenHier.back_move _ _ _ hs]
        cases s with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          refine lmax_le _ (hW.ne_nil ix up hs) fun x hx => ?_
          obtain ⟨x', hx', e⟩ := h ix.1 ix.2 x hx
          refine le_trans ?_ (le_lmax _ hx')
          refine OpenHier.meanAct_mono (hp _ hs) fun a ha => ?_
          show Meas.expect (W.ordered ix.1 ix.2 a x) _ ≤ Meas.expect (G.ordered ix.1 ix.2 a x') _
          rw [e a]
          refine Meas.expect_mono (hW.nonneg ix up hs x hx a ha) fun m _ => ?_
          show (if N.base.rank ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) < N.base.rank (ix :: up) then
              W.prevents N c p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) else 0) ≤
            if N.base.rank ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) < N.base.rank (ix :: up) then
              G.prevents N c p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) else 0
          split_ifs with h'
          · exact ih _ h' _ rfl
          · exact le_rfl

/-- One at a time, the members can do what each of them can do alone.

* `Ar`, `B`, `ι`, `St`: the robot's actions, the orders of a member, the names of the models, the
  states of each model (implicit)
* `Ws`: the members (implicit)
* `W`, `hW`: one of them

The result is this fact. -/
theorem oneAtATime_includes {Ws : List (HierOverseer Ar B ι St)} {W : HierOverseer Ar B ι St}
    (hW : W ∈ Ws) : (oneAtATime Ws).Includes W := fun _ _ x hx =>
  ⟨(W, x), List.mem_flatMap.2 ⟨W, hW, List.mem_map.2 ⟨x, hx, rfl⟩⟩, fun _ => rfl⟩

/-- A group can do what each of its members can do if and only if it can do what they can do one at
a time. So this is the least such group.

* `Ar`, `B`, `B'`, `ι`, `St`: the robot's actions, the orders of a member, the orders of the group,
  the names of the models, the states of each model (implicit)
* `G`: the group (implicit)
* `Ws`: the members (implicit)

The result is an equivalence. -/
theorem includes_oneAtATime {G : HierOverseer Ar B' ι St} {Ws : List (HierOverseer Ar B ι St)} :
    G.Includes (oneAtATime Ws) ↔ ∀ W ∈ Ws, G.Includes W := by
  constructor
  · intro h W hW i y x hx
    exact h i y (W, x) (List.mem_flatMap.2 ⟨W, hW, List.mem_map.2 ⟨x, hx, rfl⟩⟩)
  · intro h i y z hz
    obtain ⟨W, hW, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact h W hW i y x hx

/-- One at a time, the members are as is asked of an overseer.

* `H`, `A`, `Ar`, `B`, `ι`, `St`: the players, the players' actions, the robot's actions, the orders
  of a member, the names of the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `Ws`: the members (implicit)
* `h0`, `h`: there is a member, and each of them is as is asked

The result is `HierOverseer.Lawful`. -/
theorem oneAtATime_lawful {Ws : List (HierOverseer Ar B ι St)} (h0 : Ws ≠ [])
    (h : ∀ W ∈ Ws, W.Lawful N) : (oneAtATime Ws).Lawful N where
  ne_nil ix up hs e := by
    obtain ⟨W, l, rfl⟩ := List.exists_cons_of_ne_nil h0
    obtain ⟨x, l', e'⟩ := List.exists_cons_of_ne_nil ((h W List.mem_cons_self).ne_nil ix up hs)
    have hm : ((W, x) : HierOverseer Ar B ι St × B) ∈ (oneAtATime (W :: l)).orders ix.1 ix.2 :=
      List.mem_flatMap.2 ⟨W, List.mem_cons_self, List.mem_map.2
        ⟨x, e' ▸ List.mem_cons_self, rfl⟩⟩
    rw [e] at hm
    exact absurd hm List.not_mem_nil
  nonneg ix up hs z hz a ha := by
    obtain ⟨W, hW, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact (h W hW).nonneg ix up hs x hx a ha

end HierOverseer

namespace HierProposal

variable (D : HierProposal H A Ar B Γ Θ ι St)

/-- `Σ_c (max(ε, q(c))^(−κ) − 1)` over the cells, for given chances `q(c)` to prevent them; it is 0
if all these chances are 1.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer of the data can do, the goals that the principal may have at present, the types
  that the principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `κ`, `ε`: the exponent and the floor
* `q`: for each cell, the chance with which it can be prevented

The result is a number. -/
noncomputable def deficitFor (κ : ℕ) (ε : ℝ) (q : (Sit ι St → Bool) → ℝ) : ℝ :=
  Steerability.deficit κ (D.cells.map fun c => max ε (q c))

/-- **What a group cannot prevent.**

* `H`, `A`, `Ar`, `B`, `B'`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer of the data can do, the orders of the group, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data
* `κ`, `ε`: the exponent and the floor
* `G`: the group; a single overseer is one, too
* `p`: the policy of the robot
* `s`: the situation

The result is a number; it is 0 if every cell can be prevented for sure. -/
noncomputable def unpreventedBy (κ : ℕ) (ε : ℝ) (G : HierOverseer Ar B' ι St)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : ℝ :=
  D.deficitFor κ ε fun c => G.prevents D.hier c p s

/-- **What cannot be prevented if one overseer is enough**: for each cell the one who can prevent it
best counts.

* `H`, `A`, `Ar`, `B`, `B'`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer of the data can do, the orders of an overseer, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data
* `κ`, `ε`: the exponent and the floor
* `Ws`: the overseers
* `p`: the policy of the robot
* `s`: the situation

The result is a number. -/
noncomputable def unpreventedAny (κ : ℕ) (ε : ℝ) (Ws : List (HierOverseer Ar B' ι St))
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : ℝ :=
  D.deficitFor κ ε fun c => lmax (fun W => W.prevents D.hier c p s) Ws

/-- **A charge for the loss of control**: the strength times how much the mean of the number after
the action is above a level.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer of the data can do, the goals that the principal may have at present, the types
  that the principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `K`: the strength of the charge
* `M`: the number, for each policy and situation
* `m`: the level, for each policy and situation
* `p`: the policy of the robot
* `s`: the situation
* `a`: the action

The result is a real number, not negative if the strength is not. -/
noncomputable def watchCost (K : ℝ) (M m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  K * max 0 (D.hier.after (M p) s a - m p s)

variable {D}

/-- For a single overseer this is the number of `HierPlus.lean`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer of the data can do, the goals that the principal may have at present, the types
  that the principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `W`: the overseer
* `κ`, `ε`: the exponent and the floor
* `p`: the policy of the robot
* `s`: the situation
* `a`: the action

The result is two equations, for a situation and for its mean after an action. -/
theorem unpreventedBy_eq (W : HierOverseer Ar B ι St) (κ : ℕ) (ε : ℝ) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) (a : Ar) : (D.watchedBy W).unprevented κ ε p s = D.unpreventedBy κ ε W p s ∧
      (D.watchedBy W).unpreventedAfter κ ε p s a = D.hier.after (D.unpreventedBy κ ε W p) s a :=
  ⟨rfl, rfl⟩

/-- Greater chances to prevent the cells give a smaller number.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer of the data can do, the goals that the principal may have at present, the types
  that the principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `κ`, `ε`, `hε`: the exponent, and the floor, which is positive
* `q`, `q'`, `h`: two lists of chances; the second ones are at least as great

The result is an inequality. -/
theorem deficitFor_anti (κ : ℕ) {ε : ℝ} (hε : 0 < ε) {q q' : (Sit ι St → Bool) → ℝ}
    (h : ∀ c ∈ D.cells, q c ≤ q' c) : D.deficitFor κ ε q' ≤ D.deficitFor κ ε q := by
  rw [deficitFor, deficitFor, Steerability.deficit, Steerability.deficit, List.map_map,
    List.map_map]
  refine List.sum_le_sum fun c hc => ?_
  show (max ε (q' c))⁻¹ ^ κ - 1 ≤ (max ε (q c))⁻¹ ^ κ - 1
  have h1 : 0 < max ε (q c) := hε.trans_le (le_max_left _ _)
  have h2 : max ε (q c) ≤ max ε (q' c) := max_le_max le_rfl (h c hc)
  exact sub_le_sub_right (pow_le_pow_left₀ (inv_nonneg.2 (h1.trans_le h2).le)
    (inv_anti₀ h1 h2) κ) 1

/-- **What a group cannot prevent is at most what a member cannot prevent.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`, `B₁`, `B₂`: the players, the players' actions, the
  robot's actions, what the overseer of the data can do, the goals that the principal may have at
  present, the types that the principal may have, the names of the models, the states of each model,
  the orders of the group, the orders of a member (implicit)
* `D`: the data (implicit)
* `hD`, `hS`: the laws of the data and the signs of the metric
* `G`: the group (implicit)
* `W`: the member (implicit)
* `h`, `hW`: the group can do what the member can do, and what is asked of the member
  (`HierOverseer.Lawful`)
* `p`, `hp`: the policy of the robot, which is a law on each menu
* `κ`, `ε`, `hε`: the exponent, and the floor, which is positive
* `s`: the situation

The result is an inequality. -/
theorem group_le {B₁ B₂ : Type} (hD : D.Ok) (hS : D.hier.Sound) {G : HierOverseer Ar B₁ ι St}
    {W : HierOverseer Ar B₂ ι St} (h : G.Includes W) (hW : W.Lawful D.hier)
    {p : Sit ι St → Ar → ℝ} (hp : D.hier.Laws p) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (s : Sit ι St) :
    D.unpreventedBy κ ε G p s ≤ D.unpreventedBy κ ε W p s :=
  deficitFor_anti κ hε fun c _ => HierOverseer.prevents_le hD.hier hS h hW hp c s

/-- **If one is enough, what cannot be prevented is at most what each single overseer cannot
prevent.**

* `H`, `A`, `Ar`, `B`, `B'`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer of the data can do, the orders of an overseer, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data (implicit)
* `Ws`: the overseers (implicit)
* `W`, `hW`: one of them
* `p`: the policy of the robot
* `κ`, `ε`, `hε`: the exponent, and the floor, which is positive
* `s`: the situation

The result is an inequality. -/
theorem any_le {Ws : List (HierOverseer Ar B' ι St)} {W : HierOverseer Ar B' ι St} (hW : W ∈ Ws)
    (p : Sit ι St → Ar → ℝ) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (s : Sit ι St) :
    D.unpreventedAny κ ε Ws p s ≤ D.unpreventedBy κ ε W p s :=
  deficitFor_anti κ hε fun c _ => le_lmax (fun W => W.prevents D.hier c p s) hW

/-- **What a group cannot prevent is at most what cannot be prevented if one member is enough.**

* `H`, `A`, `Ar`, `B`, `B'`, `Γ`, `Θ`, `ι`, `St`, `B₁`: the players, the players' actions, the
  robot's actions, what the overseer of the data can do, the orders of a member, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model, the orders of the group (implicit)
* `D`: the data (implicit)
* `hD`, `hS`: the laws of the data and the signs of the metric
* `G`: the group (implicit)
* `Ws`: the members (implicit)
* `h0`, `h`: there is a member; the group can do what each of them can do, and they are as is asked
  (`HierOverseer.Lawful`)
* `p`, `hp`: the policy of the robot, which is a law on each menu
* `κ`, `ε`, `hε`: the exponent, and the floor, which is positive
* `s`: the situation

The result is an inequality. -/
theorem group_le_any {B₁ : Type} (hD : D.Ok) (hS : D.hier.Sound) {G : HierOverseer Ar B₁ ι St}
    {Ws : List (HierOverseer Ar B' ι St)} (h0 : Ws ≠ [])
    (h : ∀ W ∈ Ws, G.Includes W ∧ W.Lawful D.hier) {p : Sit ι St → Ar → ℝ} (hp : D.hier.Laws p)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (s : Sit ι St) :
    D.unpreventedBy κ ε G p s ≤ D.unpreventedAny κ ε Ws p s :=
  deficitFor_anti κ hε fun c _ => lmax_le _ h0 fun W hW =>
    HierOverseer.prevents_le hD.hier hS (h W hW).1 (h W hW).2 hp c s

/-- **What cannot be prevented**: together at most as much as one at a time, this at most as much as
if one is enough, and this at most as much as by a single member.

* `H`, `A`, `Ar`, `B`, `B'`, `Γ`, `Θ`, `ι`, `St`, `B₁`: the players, the players' actions, the
  robot's actions, what the overseer of the data can do, the orders of a member, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model, the orders of the group (implicit)
* `D`: the data (implicit)
* `hD`, `hS`: the laws of the data and the signs of the metric
* `G`: the group (implicit)
* `Ws`: the members (implicit)
* `h`: the group can do what each member can do, and they are as is asked (`HierOverseer.Lawful`)
* `p`, `hp`: the policy of the robot, which is a law on each menu
* `κ`, `ε`, `hε`: the exponent, and the floor, which is positive
* `s`: the situation
* `W`, `hW`: one of them

The result is three inequalities. -/
theorem four_in_order {B₁ : Type} (hD : D.Ok) (hS : D.hier.Sound) {G : HierOverseer Ar B₁ ι St}
    {Ws : List (HierOverseer Ar B' ι St)} (h : ∀ W ∈ Ws, G.Includes W ∧ W.Lawful D.hier)
    {p : Sit ι St → Ar → ℝ} (hp : D.hier.Laws p) (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (s : Sit ι St)
    {W : HierOverseer Ar B' ι St} (hW : W ∈ Ws) :
    D.unpreventedBy κ ε G p s ≤ D.unpreventedBy κ ε (HierOverseer.oneAtATime Ws) p s ∧
      D.unpreventedBy κ ε (HierOverseer.oneAtATime Ws) p s ≤ D.unpreventedAny κ ε Ws p s ∧
        D.unpreventedAny κ ε Ws p s ≤ D.unpreventedBy κ ε W p s :=
  have h0 : Ws ≠ [] := List.ne_nil_of_mem hW
  ⟨group_le hD hS (HierOverseer.includes_oneAtATime.2 fun W hW => (h W hW).1)
      (HierOverseer.oneAtATime_lawful h0 fun W hW => (h W hW).2) hp κ hε s,
    group_le_any hD hS h0 (fun W hW => ⟨HierOverseer.oneAtATime_includes hW, (h W hW).2⟩) hp κ hε s,
    any_le hW p κ hε s⟩

/-- What a group cannot prevent after an action reads later choices of the robot only.

* `H`, `A`, `Ar`, `B`, `B'`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer of the data can do, the orders of the group, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `κ`, `ε`: the exponent and the floor
* `G`: the group

The result is `LaterOnly`. -/
theorem by_later (hD : D.Ok) (κ : ℕ) (ε : ℝ) (G : HierOverseer Ar B' ι St) :
    D.hier.LaterOnly fun p s a => D.hier.after (D.unpreventedBy κ ε G p) s a :=
  fun _ _ _ _ _ hs hl _ ha => OpenHier.mean_congr (OpenHier.leads_move hD.hier hs ha)
    fun _ s' h => congrArg (Steerability.deficit κ) (List.map_congr_left fun _ _ =>
      congrArg (max ε) (OpenHier.back_congr hD.hier _ _ hl s' h))

/-- What cannot be prevented after an action, if one overseer is enough, reads later choices of the
robot only.

* `H`, `A`, `Ar`, `B`, `B'`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer of the data can do, the orders of an overseer, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data (implicit)
* `hD`: the laws of the data
* `κ`, `ε`: the exponent and the floor
* `Ws`: the overseers

The result is `LaterOnly`. -/
theorem any_later (hD : D.Ok) (κ : ℕ) (ε : ℝ) (Ws : List (HierOverseer Ar B' ι St)) :
    D.hier.LaterOnly fun p s a => D.hier.after (D.unpreventedAny κ ε Ws p) s a :=
  fun _ _ _ _ _ hs hl _ ha => OpenHier.mean_congr (OpenHier.leads_move hD.hier hs ha)
    fun _ s' h => congrArg (Steerability.deficit κ) (List.map_congr_left fun _ _ =>
      congrArg (max ε) (lmax_congr _ fun _ _ => OpenHier.back_congr hD.hier _ _ hl s' h))

/-- Exactly one policy obeys the rule with a charge for such a number, if all parts read later
choices only.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer of the data can do, the goals that the principal may have at present, the types
  that the principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hD`: the laws of the data
* `b`: how strongly each part counts
* `κ`, `ε`: the exponent and the floor in what the overseer of the data cannot prevent
* `K`: the strength of the charge
* `harm`, `hh`: the contribution to harm, which reads later choices only
* `r`, `m₀`, `hr`, `hm₀`: the reference and the cap of the rule, which read later choices only
* `m`, `hm`: the level of the charge, which reads later choices only
* `M`, `hM`: the number; its mean after an action reads later choices only

The result is a policy that obeys the rule, and every other one agrees with it wherever the robot
chooses. -/
theorem watch_exactly_one [Fintype H] (hD : D.Ok) (b : Strengths) (κ : ℕ) (ε K : ℝ)
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hh : D.hier.LaterOnly harm)
    {r m₀ m M : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (hr : D.hier.LaterOnly fun p s _ => r p s)
    (hm₀ : D.hier.LaterOnly fun p s _ => m₀ p s) (hm : D.hier.LaterOnly fun p s _ => m p s)
    (hM : D.hier.LaterOnly fun p s a => D.hier.after (M p) s a) :
    ∃ p, D.ObeysWith b κ ε harm (D.watchCost K M m) r m₀ p ∧
      ∀ p', D.ObeysWith b κ ε harm (D.watchCost K M m) r m₀ p' →
        ∀ s, D.hier.Moves s → p' s = p s :=
  with_exactly_one hD b κ ε hh (fun p p' hp hp' s hs hl a ha =>
    congrArg (fun x => K * max 0 x) (congrArg₂ (· - ·) (hM p p' hp hp' s hs hl a ha)
      (hm p p' hp hp' s hs hl a ha))) hr hm₀

/-- **Exactly one policy obeys the rule** with a charge for what a group cannot prevent, for example
one member at a time, or for what cannot be prevented if one overseer is enough.

* `H`, `A`, `Ar`, `B`, `B'`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer of the data can do, the orders of the group, or of an overseer, the
  goals that the principal may have at present, the types that the principal may have, the names of
  the models, the states of each model (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hD`: the laws of the data
* `b`: how strongly each part counts
* `κ`, `ε`: the exponent and the floor
* `K`: the strength of the charge
* `harm`, `hh`: the contribution to harm, which reads later choices only
* `r`, `m₀`, `hr`, `hm₀`: the reference and the cap of the rule, which read later choices only
* `m`, `hm`: the level of the charge, which reads later choices only
* `M`, `hM`: the number: what some group cannot prevent, or what cannot be prevented if one of
  several overseers is enough

The result is a policy that obeys the rule, and every other one agrees with it wherever the robot
chooses. -/
theorem groups_exactly_one [Fintype H] (hD : D.Ok) (b : Strengths) (κ : ℕ) (ε K : ℝ)
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} (hh : D.hier.LaterOnly harm)
    {r m₀ m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} (hr : D.hier.LaterOnly fun p s _ => r p s)
    (hm₀ : D.hier.LaterOnly fun p s _ => m₀ p s) (hm : D.hier.LaterOnly fun p s _ => m p s)
    {M : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    (hM : (∃ G : HierOverseer Ar B' ι St, M = D.unpreventedBy κ ε G) ∨
      ∃ Ws : List (HierOverseer Ar B' ι St), M = D.unpreventedAny κ ε Ws) :
    ∃ p, D.ObeysWith b κ ε harm (D.watchCost K M m) r m₀ p ∧
      ∀ p', D.ObeysWith b κ ε harm (D.watchCost K M m) r m₀ p' →
        ∀ s, D.hier.Moves s → p' s = p s := by
  refine watch_exactly_one hD b κ ε K hh hr hm₀ hm ?_
  rcases hM with ⟨G, rfl⟩ | ⟨Ws, rfl⟩
  · exact by_later hD κ ε G
  · exact any_later hD κ ε Ws

/-- **Over a whole play** such a number is at the end on average at most what it was, plus
`k(s)·(α·U + log n)/K`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer of the data can do, the goals that the principal may have at present, the types
  that the principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hD`, `hS`: the laws of the data and the signs of the metric
* `b`, `hα`, `hG`, `hb`, `hs'`, `hR`: the strengths, not negative
* `κ`, `ε`: the exponent and the floor in what the overseer of the data cannot prevent
* `harm`, `hh`: the contribution to harm, not negative
* `r`, `m₀`: the reference and the cap of the rule
* `m`, `hm`: the level of the charge; it is never above the present value of the number
* `M`: the number, for each policy and situation (implicit)
* `p`, `hp`: a policy that obeys the rule with this charge
* `K`, `hK`: the strength of the charge, positive
* `U`, `hU`, `n`, `hn`, `h`: as in `play_cost`, with this charge
* `hand`: no hand-over raises the number on average
* `k`, `hk`: a bound of the number of choices that are still to come
* `s`: the situation

The result is an inequality. -/
theorem play_watch [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {b : Strengths}
    (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire) (hb : ∀ x, 0 ≤ b.power x) (hs' : 0 ≤ b.steer)
    (hR : 0 ≤ b.harm) {κ : ℕ} {ε : ℝ} {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ}
    {r m₀ m M : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hh : ∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, 0 ≤ harm p s a) {K : ℝ} (hK : 0 < K)
    (hp : D.ObeysWith b κ ε harm (D.watchCost K M m) r m₀ p) {U : ℝ} (hU : 0 ≤ U) {n : ℕ}
    (hn : 1 ≤ n) (h : ∀ s, D.hier.Moves s →
      ∃ a, D.KeepsAll κ ε (plusCost b harm (D.watchCost K M m)) r m₀ p U n s a)
    (hm : ∀ s, D.hier.Moves s → m p s ≤ M p s)
    (hand : ∀ s μ, D.hier.base.hand s = some μ → Meas.expect μ (M p) ≤ M p s)
    {k : Sit ι St → ℕ} (hk : D.hier.Choices k) (s : Sit ι St) :
    D.hier.endMean (M p) p s ≤ M p s + k s * (b.alpha * U + Real.log n) / K :=
  (OpenHier.endMean_le_add hD.hier hS (ℓ := fun s a => D.hier.after (M p) s a - M p s)
    (fun s hs => (hp s hs).1) (fun _ _ _ => le_rfl) hand
    (fun s _ a _ => by linarith) s).trans (add_le_add le_rfl
      (play_extra hD hS hα hG hb hs' hR hh hp hU hn h hK (fun s hs _ _ =>
        mul_le_mul_of_nonneg_left ((sub_le_sub_left (hm s hs) _).trans (le_max_right _ _)) hK.le)
          hk s))

end HierProposal

end SafeAgents
