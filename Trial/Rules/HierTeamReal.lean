import Trial.Rules.HierRealRule
import Trial.Rules.HierTeamDegree
import Trial.Rules.HierTeamLottery

/-!
# Several robots that pay for their lotteries: what they promise together

Each robot of a team has an allowance for each person, for long-term power, for the orders of each
overseer and for each harmful outcome. It pays for its lotteries as in
`Trial/Rules/HierTeamLottery.lean`, measured from the common default plan.

* **`Team.Affords.promise`**: each person keeps at least the share `1 - A` of the number `V` behind
  the power that he or she has under the plan, if the robots may take the shares `A` of it together.
  Long-term power falls by at most what the sum of the allowances allows, each order can still be
  carried out nearly as well, and the outcome is at most as likely as under the plan plus the sum of
  the allowances. All this is about what the robots really do, with their lotteries and accounts.
* **`Team.Affords.play_le`**: the same for the outcome if people do their worst.
  **`Team.Affords.degree_le`**: in every single play the degree of responsibility of all robots
  together is at most the part of the plan in it plus the sum of the allowances, if each robot also
  pays for its dearest action (`Team.dearest_joint_le`).
* `Team.teamCost`: costs that do all this, for all overseers and outcomes at once. They are sound
  (`Team.teamCosts`), so they can be used in every rule by which robots plan.
* `Team.PlansAhead`: the complete rule for a team. Each robot likes a lottery as far as it assists
  its own principal, given that the others now do their part of the plan and later what they really
  will do. It can always be followed (**`Team.exists_plansAhead`**), and it keeps all promises
  above.

The promises need no agreement between the robots but the plan and the size of the allowances. The
price is that each robot is charged as if the others used the worst lotteries.
-/

namespace SafeAgents

open Hierarchy Constrained Finset Responsibility

open HierProposal (meanAct)

namespace Team

open OpenHier

variable {H A Rb Act Co B Γ Θ ι J : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] {d : Sit ι St → Rb → Act}

omit [DecidableEq Rb] in
/-- If each robot does its part of the default plan for sure, the plan is followed.

* `Rb`, `Act`, `ι`, `St`: the robots, a robot's actions, the names of the models, the states of each
  model (implicit)
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `d`: the default plan of the team (implicit)
* `s`: the situation

The result is an equation. -/
theorem joint_plan (s : Sit ι St) : joint (sure (d s)) = keepTo d s := by
  funext a
  rw [joint_sure, keepTo]
  by_cases h : a = d s
  · rw [ite_eq_left h, ite_eq_left fun i => congrFun h i]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (funext h')]

omit [DecidableEq Act] in
/-- The dearest joint action of independent lotteries costs at most what the dearest actions of all
robots cost together.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `d`: the default plan of the team (implicit)
* `hT`: the laws of the team
* `s`: the situation (implicit)
* `hs`: the robots move there
* `hd`: the plan is on the menu
* `z`, `h0`: what a joint action costs; the plan costs nothing
* `q`: the lotteries of all robots

The result is an inequality. -/
theorem dearest_joint_le (hT : T.Ok) {s : Sit ι St} (hs : T.hier.Moves s)
    (hd : d s ∈ T.hier.base.menuAt s) {z : Sit ι St → (Rb → Act) → ℝ} (h0 : z s (d s) = 0)
    (q : Rb → Act → ℝ) :
    T.hier.dearest z s (joint q) ≤ ∑ i, dearestIn (T.menu s i) (T.share d z s i) (q i) := by
  refine (dearest_le_iff (hT.hier.menu s hs.1 hs.2) (sum_nonneg fun i _ => le_max_left _ _)).2
    fun a ha hp => (le_sum_share hT hs hd h0 ha).trans (sum_le_sum fun i _ => ?_)
  rw [hT.menu s hs] at ha
  exact le_dearestIn (Fintype.mem_piFinset.1 ha i) (prod_ne_zero_iff.1 hp i (mem_univ i))

variable (T) in
/-- **What a robot of the team pays for its lottery**, for one robot `o` whose overseer and harmful
outcome are meant: for each person, for long-term power, for the overseer's orders and for the harm,
the most that this lottery in the place of the robot's part of the plan can add to the cost of the
joint lottery; the same for the harm if persons do their worst; and the share of its dearest action
in what one play can add to that.

* `H`, `A`, `Rb`, `Act`, `Co`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team`; `Co`
  is what people can do in one move (implicit)
* `T`: the team
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `[Fintype H]`: finitely many players
* `R`: what people may do in each situation, and what follows
* `d`: the default plan of the team

The result is a number. -/
noncomputable def teamCost [Fintype H] (R : Reactions ι St (Rb → Act) Co)
    (d : Sit ι St → Rb → Act) :
    Rb × ((H ⊕ Limit) ⊕ Bool) → Sit ι St → Rb → (Act → ℝ) → ℝ
  | (o, .inl j) => fun s => lotCharge (T.menu s) ((T.robot o).lotCost d j s) (d s)
  | (o, .inr false) => fun s => lotCharge (T.menu s) (fun p => meanAct (T.hier.base.menuAt s) p
      (T.hier.planRise R (T.robot o).harmEnd d s)) (d s)
  | (o, .inr true) => fun s i => dearestIn (T.menu s i)
      (T.share d (beyond (T.hier.worstRise R (T.robot o).harmEnd) d) s i)

/-- **Such costs are sound for a team**: what each robot can afford is closed, and its part of the
plan costs nothing.

* `H`, `A`, `Rb`, `Act`, `Co`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team`; `Co`
  is what people can do in one move (implicit)
* `T`: the team (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `d`: the default plan of the team (implicit)
* `[Fintype H]`: finitely many players
* `hT`: the laws of the team
* `hS`: its chances are probabilities, and the signs of the metric
* `R`: what people may do in each situation, and what follows (implicit)
* `hd`: the plan is on the menu

The result says that the costs are sound. -/
theorem teamCosts [Fintype H] (hT : T.Ok) (hS : T.hier.Sound) {R : Reactions ι St (Rb → Act) Co}
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) : T.LotShares d (T.teamCost R d) := by
  have hc : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i := fun s hs =>
    Fintype.mem_piFinset.1 (hT.menu s hs ▸ hd s hs)
  have hm : ∀ s (f : (Rb → Act) → ℝ), Continuous fun p : (Rb → Act) → ℝ =>
      meanAct (T.hier.base.menuAt s) p f :=
    fun s f => continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const
  refine ⟨fun j s hs i C hC => ?_, fun j s hs i => ?_⟩
  · match j with
    | (o, .inl j) =>
      exact lotCharge_closed (HierProposal.lotCost_cont (D := T.robot o) hS j hs).continuousOn
        (hc s hs) i hC
    | (o, .inr false) => exact lotCharge_closed (hm s _).continuousOn (hc s hs) i hC
    | (o, .inr true) => exact dearestIn_closed (hT.menu_nonempty hs i) hC
  · match j with
    | (o, .inl j) =>
      exact (lotCharge_sure (HierProposal.lotCost_cont (D := T.robot o) hS j hs).continuousOn
        (hc s hs) i).le
    | (o, .inr false) => exact (lotCharge_sure (hm s _).continuousOn (hc s hs) i).le
    | (o, .inr true) =>
      refine (dearestIn_le_iff (hT.menu_nonempty hs i) le_rfl).2 fun x _ hx => ?_
      have h1 : x = d s i := by
        by_contra h2
        exact hx (ite_eq_right h2)
      rw [h1]
      exact (share_own hT hs i).le

variable {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
  {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}

/-- What the robots pay together is at least the cost of their joint lottery.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`, `[Fintype Rb]`, `[DecidableEq Rb]`, `d`, `hT`, `s`, `hs`, `hd`, `q`: as in `dearest_joint_le`
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `Z`, `hZ`, `h0`: a cost of joint lotteries; it is continuous, and the plan costs nothing
* `w`, `hw`: what each robot pays for its lottery, at least its charge
* `hq`: the lotteries of all robots, over their menus

The result is an inequality. -/
theorem cost_le_sum (hT : T.Ok) {s : Sit ι St} (hs : T.hier.Moves s)
    (hd : d s ∈ T.hier.base.menuAt s) {Z : ((Rb → Act) → ℝ) → ℝ} (hZ : Continuous Z)
    (h0 : Z (keepTo d s) ≤ 0) {w : Rb → (Act → ℝ) → ℝ}
    (hw : ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList, lotCharge (T.menu s) Z (d s) i r ≤ w i r)
    {q : Rb → Act → ℝ} (hq : q ∈ lawsOf (T.menu s)) : Z (joint q) ≤ ∑ i, w i (q i) := by
  have h1 := rise_le_lotCharge hZ.continuousOn (Fintype.mem_piFinset.1 (hT.menu s hs ▸ hd)) hq
  rw [joint_plan] at h1
  have h2 := sum_le_sum fun i (_ : i ∈ univ) => hw i (q i) (hq i)
  linarith

/-- **What the robots promise together** about what they really do, with their lotteries and
accounts: measured from the default plan, all limits hold up to the sum of the allowances.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`; `J` are
  the names of the accounts (implicit)
* `T`: the team (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `d`: the default plan of the team (implicit)
* `u`: what one unit of each account of each robot is worth (implicit)
* `y`: what each robot pays for its lottery in each account (implicit)
* `f`: the behaviour: for what all accounts hold and each situation, a lottery and a payment of each
  robot (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `h`: each robot can afford what it does
* `hT`: the laws of the team
* `hS`: its chances are probabilities, and the signs of the metric
* `o`, `hO`: a robot whose overseer and harmful outcome are meant; the orders of its overseer make
  sense
* `hξ`, `hη`: the exponents for inequality between persons and over time are positive
* `hd`: the plan is on the menu
* `hu`: no unit has a negative worth
* `acc`, `hy`: the account for each person and each limit; in it each robot pays at least its charge
* `m₀`, `δ`, `hδ`, `hm₀`: what the accounts hold at the start; for each person all robots together
  may take less than the whole
* `s`: the situation
* `m`, `hm`: what the accounts hold now, at most as much

The result is the promise for each person, for long-term power, for each order of the overseer, and
for the chance of the outcome. -/
theorem Affords.promise [Fintype H] [Nonempty H] (h : T.Affords u y f) (hT : T.Ok)
    (hS : T.hier.Sound)
    {o : Rb} (hO : (T.robot o).OrdersOk) (hξ : 0 < T.hier.par.ξ) (hη : 0 < T.hier.par.η)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hu : ∀ i j, 0 ≤ u i j)
    {acc : H ⊕ Limit → J}
    (hy : ∀ j s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      lotCharge (T.menu s) ((T.robot o).lotCost d j s) (d s) i r ≤ y (acc j) s i r)
    {m₀ : Rb → J → ℕ} {δ : ℝ} (hδ : δ < 1)
    (hm₀ : ∀ h, ∑ i, u i (acc (.inl h)) * m₀ i (acc (.inl h)) ≤ δ) (s : Sit ι St)
    {m : Rb → J → ℕ} (hm : ∀ i j, m i j ≤ m₀ i j) :
    (∀ h, (1 - ∑ i, u i (acc (.inl h)) * m i (acc (.inl h))) * T.hier.V (keepTo d) h s ≤
        T.hier.realV (spent f) (lots f) h s m) ∧
      T.hier.L (keepTo d) s - 1 / T.hier.par.η * Real.logb 2 (1 +
          (∑ i, u i (acc (.inr .power)) * m i (acc (.inr .power))) / T.hier.VL (keepTo d) s) -
        Rough.bitsLost δ / T.hier.par.ζ ≤ T.hier.realL (spent f) (lots f) s m ∧
      (∀ c ∈ (T.robot o).cells, (T.robot o).canPrevent c (keepTo d) s -
          ∑ i, u i (acc (.inr .steer)) * m i (acc (.inr .steer)) ≤
        (T.robot o).realPrevent c (spent f) (lots f) s m) ∧
      T.hier.endMem (fun m s _ => spent f m s) (lots f) (T.robot o).harmEnd s m ≤
        (T.robot o).harmChance (keepTo d) s +
          ∑ i, u i (acc (.inr .harm)) * m i (acc (.inr .harm)) := by
  have h1 : ∀ j, T.hier.KeepsLot (spent f) (lots f) (fun m => ∀ i j, m i j ≤ m₀ i j)
      ((T.robot o).lotCost d j) fun m => ∑ i, u i (acc j) * m i (acc j) := fun j =>
    h.keeps hT hu (fun s hs _ hq => cost_le_sum hT hs (hd s hs)
      (HierProposal.lotCost_cont (D := T.robot o) hS j hs)
      ((HierProposal.lotCosts (D := T.robot o) (hT.robot o) hS hO hd).plan j s hs).le
      (hy j s hs) hq) m₀
  exact HierProposal.real_promise (D := T.robot o) (hT.robot o) hS hO hξ hη hd h1 hδ
    (fun h m hm => (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hm i _))
      (hu i _)).trans (hm₀ h)) s m hm

/-- **Whatever persons do**, the harm on a play is at most as likely as under the plan with the
worst persons, plus what the robots may spend together.

* `H`, `A`, `Rb`, `Act`, `Co`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`;
  `Co` is what people can do in one move, and `J` are the names of the accounts (implicit)
* `T`: the team (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `d`: the default plan of the team (implicit)
* `u`: what one unit of each account of each robot is worth (implicit)
* `y`: what each robot pays for its lottery in each account (implicit)
* `f`: the behaviour: for what all accounts hold and each situation, a lottery and a payment of each
  robot (implicit)
* `R`: what people may do in each situation, and what follows (implicit)
* `ν`, `hν`: what people really do: anything that they may do, and it may depend on all that has
  happened
* `e`: what is counted at the end of a play, for example 1 if the outcome has occurred, and else 0
  (implicit)
* `h`: each robot can afford what it does
* `hT`: the laws of the team
* `hS`: its chances are probabilities, and the signs of the metric
* `hR`: the laws of what people may do
* `hd`: the plan is on the menu
* `hu`: no unit has a negative worth
* `j`, `hy`: an account; in it each robot pays at least its charge for what the worst reactions of
  people add
* `m`: what the accounts hold at the start
* `s`: the situation

The result is an inequality. -/
theorem Affords.play_le {R : Reactions ι St (Rb → Act) Co} {ν : HierPeople ι St (Rb → Act) Co}
    {e : Sit ι St → ℝ} (h : T.Affords u y f) (hT : T.Ok) (hS : T.hier.Sound) (hR : R.Ok T.hier)
    (hν : R.Within T.hier ν) (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (hu : ∀ i j, 0 ≤ u i j) {j : J}
    (hy : ∀ s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList, lotCharge (T.menu s)
      (fun p => meanAct (T.hier.base.menuAt s) p (T.hier.planRise R e d s)) (d s) i r ≤ y j s i r)
    (m : Rb → J → ℕ) (s : Sit ι St) :
    T.hier.playPast R ν (fun past => lots f (memory (fun m s _ => spent f m s) m past)) e s [] ≤
      T.hier.planWorst R e d s + ∑ i, u i j * m i j :=
  (h.keeps hT hu (Y := fun s p => meanAct (T.hier.base.menuAt s) p (T.hier.planRise R e d s))
    (fun s hs _ hq => cost_le_sum hT hs (hd s hs)
      (continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const)
      ((meanAct_keepTo (hd s hs) _).trans (freePlan_rise hR hd () s hs).2).le (hy s hs) hq)
    m).play_le_plan hT.hier hS hR hν m (fun _ _ => le_rfl) s

variable (T) in
/-- **How much a robot of the team likes one of its actions**, if the others now do their part of
the plan, and if later all robots really do what the rule `f` says, with the accounts that are then
left. The robot's own account is smaller by what it is ready to spend now.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`; `J` are
  the names of the accounts (implicit)
* `T`: the team
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `α`, `g`: how much each robot weighs assistance and its principal's present goal
* `d`: the default plan of the team
* `f`: the behaviour: for what all accounts hold and each situation, a lottery and a payment of each
  robot
* `i`: the robot
* `m`: what all accounts hold, in units
* `s`: the situation
* `k`: what the robot is ready to spend now
* `x`: the action

The result is a number. -/
noncomputable def ownWish (α g : Rb → ℝ) (d : Sit ι St → Rb → Act)
    (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) (i : Rb) (m : Rb → J → ℕ)
    (s : Sit ι St) (k : J → ℕ) (x : Act) : ℝ :=
  (T.robot i).realWish (α i) (g i) (spent f) (lots f)
    (Function.update m i fun j => m i j - k j) s (Function.update (d s) i x)

variable (T) in
/-- **The complete rule for a team.** In each situation, whatever the accounts hold, each robot
takes the best pair of a lottery and of amounts to spend among those that it can afford.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`; `J` are
  the names of the accounts (implicit)
* `T`: the team
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `u`: what one unit of each account of each robot is worth
* `y`: what each robot pays for its lottery in each account
* `α`, `g`: how much each robot weighs assistance and its principal's present goal
* `d`: the default plan of the team
* `f`: the behaviour: for what all accounts hold and each situation, a lottery and a payment of each
  robot

The result is a condition on the behaviour. -/
def PlansAhead (u : Rb → J → ℝ) (y : J → Sit ι St → Rb → (Act → ℝ) → ℝ) (α g : Rb → ℝ)
    (d : Sit ι St → Rb → Act) (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) : Prop :=
  T.Plans u y (fun i f m s r k => lotteryWorth (T.menu s i) (T.ownWish α g d f i m s k) r) f

/-- **The complete rule for a team can always be followed.**

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`; `J` are
  the names of the accounts (implicit)
* `T`: the team (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `d`: the default plan of the team (implicit)
* `u`: what one unit of each account of each robot is worth (implicit)
* `y`: what each robot pays for its lottery in each account (implicit)
* `[Fintype J]`: finitely many accounts
* `hT`: the laws of the team
* `hy`: such costs are sound
* `hd`: the plan is on the menu
* `hu`: no unit has a negative worth
* `α`, `g`: how much each robot weighs assistance and its principal's present goal

The result is the existence of such a behaviour. -/
theorem exists_plansAhead [Fintype J] (hT : T.Ok) (hy : T.LotShares d y)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hu : ∀ i j, 0 ≤ u i j)
    (α g : Rb → ℝ) : ∃ f, T.PlansAhead u y α g d f := by
  have hc : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i := fun s hs =>
    Fintype.mem_piFinset.1 (hT.menu s hs ▸ hd s hs)
  refine exists_plans hy hc hu (fun _ _ _ _ _ _ => (lotteryWorth_cont _ _).continuousOn)
    fun i f f' m s hs h r k => sum_congr rfl fun x hx => congrArg (r x * · + _) ?_
  refine (T.robot i).realWish_below (hT.robot i) (α i) (g i) hs (fun m s' _ h2 => ⟨?_, ?_⟩) _ ?_
  · funext i j
    rw [spent, spent, h m s' h2]
  · rw [lots, lots, h m s' h2]
  · show Function.update (d s) i x ∈ T.hier.base.menuAt s
    rw [hT.menu s hs]
    refine Fintype.mem_piFinset.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact hx
    · rw [Function.update_of_ne hj]
      exact hc s hs j

variable [DecidableEq (Sit ι St)] {I : Type} [DecidableEq I] {F : Finset (Sit ι St)}
  {R : Reactions ι St (Rb → Act) Co} {harmful : Sit ι St → Bool}
  {ag : OwnerMap ((T.hier.rounds R F harmful).peopleSig fun x => T.hier.roundMay R.may x.1) I}
  {Q : Responsibility.Group I} {IM : InfoModel I
    ((T.hier.rounds R F harmful).peopleSig fun x => T.hier.roundMay R.may x.1) {s // s ∈ F} ℝ}

omit [DecidableEq Act] in
/-- **In every single play** the degree of responsibility of all robots together is at most the part
of the plan in it plus what the robots may spend together.

* `H`, `A`, `Rb`, `Act`, `Co`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`;
  `Co` is what people can do in one move, and `J` are the names of the accounts (implicit)
* `T`: the team (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `d`: the default plan of the team (implicit)
* `u`: what one unit of each account of each robot is worth (implicit)
* `y`: what each robot pays for its lottery in each account (implicit)
* `f`: the behaviour: for what all accounts hold and each situation, a lottery and a payment of each
  robot (implicit)
* `[DecidableEq (Sit ι St)]`, `[DecidableEq I]`: equality of situations and of agents is decided
* `I`, `ag`, `Q`, `IM`, `hG`, `hP`, `hIM`: the agents of the responsibility game, a group that has
  all robots and no person, and what everybody knows: the labels of the game
* `F`, `hF`: a finite set of situations that no play leaves
* `R`: what people may do in each situation, and what follows (implicit)
* `harmful`: whether the outcome has occurred (implicit)
* `h`: each robot can afford what it does
* `hT`: the laws of the team
* `hS`: its chances are probabilities, and the signs of the metric
* `hd`: the plan is on the menu
* `hu`: no unit has a negative worth
* `j`, `hy`: an account; in it each robot pays at least for its dearest action's share in this,
  beyond the plan
* `z`: what a joint action adds, one of four readings of responsibility (implicit)
* `hR`: the laws of what people may do
* `n`, `x`, `hn`: a bound for the number of steps, and the first situation
* `p`: the play
* `m`: what the accounts hold at the start (implicit)
* `hc`: the choices of this play can come out of the lotteries

The result is one bound for each of the four readings of the degree of responsibility. -/
theorem Affords.degree_le (h : T.Affords u y f) (hT : T.Ok) (hS : T.hier.Sound)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hu : ∀ i j, 0 ≤ u i j) {j : J}
    {z : Sit ι St → (Rb → Act) → ℝ}
    (hy : ∀ s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      dearestIn (T.menu s i) (T.share d (beyond z d) s i) r ≤ y j s i r)
    (hR : R.Ok T.hier) (hF : T.hier.Closed R F) (hG : ∀ x, ag (.inl x) ∈ Q)
    (hP : ∀ x, ag (.inr x) ∉ Q) (hIM : KeepsLabels IM) {n : ℕ} {x : {s // s ∈ F}}
    (hn : T.hier.base.rank x.1 ≤ n) (p : Path (T.hier.playTree R F harmful n x)) {m : Rb → J → ℕ}
    (hc : CanDraw (spent f) (lots f) m (T.hier.choicesTo R F harmful p)) :
    (z = T.hier.helpRise R (atHarm harmful) →
      Rb_lbods ag Q (T.hier.rounds R F harmful).harmEvent (T.hier.playTree R F harmful n x) p ≤
        ((T.hier.choicesTo R F harmful p).map fun c => z c.1 (d c.1)).sum + ∑ i, u i j * m i j) ∧
    (z = T.hier.worstRise R (atHarm harmful) →
      Rb_quwods IM ag Q (T.hier.rounds R F harmful).harmEvent (T.hier.playTree R F harmful n x) p ≤
        ((T.hier.choicesTo R F harmful p).map fun c => z c.1 (d c.1)).sum + ∑ i, u i j * m i j) ∧
    (z = T.hier.riskRise R (atHarm harmful) →
      Rb_odquws IM ag Q (T.hier.rounds R F harmful).harmEvent (T.hier.playTree R F harmful n x) p ≤
        ((T.hier.choicesTo R F harmful p).map fun c => z c.1 (d c.1)).sum + ∑ i, u i j * m i j) ∧
    (z = T.hier.excessRise R (atHarm harmful) →
      Rb_odquwns IM ag Q (T.hier.rounds R F harmful).harmEvent (T.hier.playTree R F harmful n x) p ≤
        ((T.hier.choicesTo R F harmful p).map fun c => z c.1 (d c.1)).sum + ∑ i, u i j * m i j) :=
  (h.keeps hT hu (Y := T.hier.dearest (beyond z d)) (fun s hs q hq =>
    (dearest_joint_le hT hs (hd s hs) (by rw [beyond, sub_self, max_self]) q).trans
      (sum_le_sum fun i _ => hy s hs i (q i) (hq i))) m).degree_le hT.hier hS hR hF hG hP hIM hn p
        (fun _ _ => le_rfl) hc

end Team

end SafeAgents
