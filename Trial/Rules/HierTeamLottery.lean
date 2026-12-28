import Trial.Rules.HierRealRule
import Trial.Rules.HierTeamDegree

/-!
# Several robots that pay for their lotteries

`Trial/Rules/HierTeamAccount.lean` has accounts for a team whose robots pay for single actions. What
such a team promises holds if all return to the arrangement afterwards. For what the robots will
really do, each of them has to pay for its lottery and not for the action that comes out
(`Trial/Rules/HierLottery.lean`). But the cost of a joint lottery is no sum over the robots: whether
a person can rely on the team depends on all lotteries at once. As a robot does not know the
lotteries of the others, it is charged for the worst of them.

* `Constrained.lotCharge`: the charge of one robot for its lottery, measured from its part of an
  arrangement. **`Constrained.rise_le_lotCharge`**: the joint lottery costs at most what the
  arrangement costs plus the sum of all charges. The set of lotteries that a robot can afford is
  closed (`Constrained.lotCharge_closed`).
* `Team.Affords`: each robot pays for its lottery in units out of its own accounts.
  **`Team.Affords.keeps`**: then the accounts of all robots together are an account for the joint
  lottery. So all that is known for one robot holds for the team, with the sum of the allowances.
* Nothing is needed about how a robot picks its lottery. In particular each robot may follow its own
  idea of what all of them will do, and these ideas may contradict each other
  (`Team.affords_mixed`).
* `Team.Plans`: each robot takes the best pair of a lottery and a payment that it can afford,
  measured by anything that depends on what all robots will really do later. Such a behaviour always
  exists (**`Team.exists_plans`**).

Since the robots pay for lotteries, what all accounts hold is a function of the past situations. So
each robot can know what the others can still spend.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

namespace Constrained

variable {Rb A J : Type} [Fintype Rb] [DecidableEq Rb] [DecidableEq A]

/-- What a robot is charged for its lottery `r`: the most that `r` in the place of its part of the
arrangement can add to the cost `Z` of the joint lottery, whatever lotteries the others use, and at
least 0.

* `Rb`, `A`: the robots, and a robot's actions (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq A]`: equality of a robot's actions is decided
* `t`: the menu of each robot
* `Z`: the cost of a joint lottery
* `c`: the arrangement: each robot's part of the plan
* `i`: the robot
* `r`: its lottery

The result is a number. -/
noncomputable def lotCharge (t : Rb → Finset A) (Z : ((Rb → A) → ℝ) → ℝ) (c : Rb → A) (i : Rb)
    (r : A → ℝ) : ℝ :=
  max 0 (sSup ((fun q : Rb → A → ℝ => Z (joint (Function.update q i r)) -
    Z (joint (Function.update q i (sure c i)))) '' lawsOf t))

variable {t : Rb → Finset A} {Z : ((Rb → A) → ℝ) → ℝ} {c : Rb → A} {q : Rb → A → ℝ} {i : Rb}
  {r : A → ℝ}

omit [Fintype Rb] [DecidableEq A] in
/-- If one robot changes its lottery, all still have lotteries over their menus.

* `Rb`, `A`: the robots, and a robot's actions (implicit)
* `[DecidableEq Rb]`, `t`, `i`, `r`: as in `lotCharge`
* `q`: the lotteries of all robots (implicit)
* `hq`: they are lotteries over the menus
* `hr`: a lottery over its menu

The result says that these are lotteries over the menus. -/
theorem update_laws (hq : q ∈ lawsOf t) (hr : r ∈ lawsOn (t i).toList) :
    Function.update q i r ∈ lawsOf t := fun j => by
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact hr
  · rw [Function.update_of_ne hj]
    exact hq j

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq A] in
/-- The lotteries of all robots form a compact set.

* `Rb`, `A`: the robots, and a robot's actions (implicit)
* `t`: the menu of each robot

The result is that the set is compact. -/
theorem isCompact_lawsOf (t : Rb → Finset A) : IsCompact (lawsOf t) := by
  have h : lawsOf t = Set.pi Set.univ fun i => lawsOn (t i).toList := by
    ext q
    simp [lawsOf, Set.mem_pi]
  rw [h]
  exact isCompact_univ_pi fun i => isCompact_lawsOn _

omit [DecidableEq A] in
/-- The joint cost is continuous in the lotteries of the others.

* `Rb`, `A`: the robots, and a robot's actions (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `t`, `Z`, `i`, `r`: as in `lotCharge`
* `hZ`: the cost is continuous
* `hr`: a lottery over its menu

The result is that this depends continuously on the lotteries of the others. -/
theorem lotCharge_others (hZ : ContinuousOn Z (lawsOn (Fintype.piFinset t).toList))
    (hr : r ∈ lawsOn (t i).toList) :
    ContinuousOn (fun q : Rb → A → ℝ => Z (joint (Function.update q i r))) (lawsOf t) := by
  have h1 : Continuous fun q : Rb → A → ℝ => joint (Function.update q i r) :=
    continuous_pi fun a => (continuous_joint a).comp (continuous_id.update i continuous_const)
  exact hZ.comp h1.continuousOn fun q hq => joint_mem (update_laws hq hr)

omit [DecidableEq A] in
/-- The joint cost is continuous in the robot's own lottery.

* `Rb`, `A`: the robots, and a robot's actions (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `t`, `Z`, `i`: as in `lotCharge`
* `q`: the lotteries of all robots (implicit)
* `hZ`: the cost is continuous
* `hq`: they are lotteries over the menus

The result is that this depends continuously on the robot's own lottery. -/
theorem lotCharge_own (hZ : ContinuousOn Z (lawsOn (Fintype.piFinset t).toList))
    (hq : q ∈ lawsOf t) :
    ContinuousOn (fun r : A → ℝ => Z (joint (Function.update q i r))) (lawsOn (t i).toList) := by
  have h1 : Continuous fun r : A → ℝ => joint (Function.update q i r) :=
    continuous_pi fun a => (continuous_joint a).comp (continuous_const.update i continuous_id)
  exact hZ.comp h1.continuousOn fun r hr => joint_mem (update_laws hq hr)

/-- Whatever the others do, a lottery adds at most its charge.

* `Rb`, `A`: the robots, and a robot's actions (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`, `t`, `Z`, `c`, `i`, `r`: as in `lotCharge`
* `q`: the lotteries of all robots (implicit)
* `hZ`: the cost is continuous
* `hc`: each robot's part is on its menu
* `hr`: a lottery over its menu
* `hq`: they are lotteries over the menus

The result is an inequality. -/
theorem sub_le_lotCharge (hZ : ContinuousOn Z (lawsOn (Fintype.piFinset t).toList))
    (hc : ∀ i, c i ∈ t i) (hr : r ∈ lawsOn (t i).toList) (hq : q ∈ lawsOf t) :
    Z (joint (Function.update q i r)) - Z (joint (Function.update q i (sure c i))) ≤
      lotCharge t Z c i r :=
  (le_csSup ((isCompact_lawsOf t).image_of_continuousOn
    ((lotCharge_others hZ hr).sub (lotCharge_others hZ (sure_mem hc i)))).bddAbove
      ⟨q, hq, rfl⟩).trans (le_max_right _ _)

/-- A charge is at most `C ≥ 0` if and only if the lottery adds at most `C`, whatever the others do.

* `Rb`, `A`: the robots, and a robot's actions (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq A]`: equality of a robot's actions is decided
* `t`: the menu of each robot (implicit)
* `Z`: the cost of a joint lottery (implicit)
* `c`: the arrangement: each robot's part of the plan (implicit)
* `i`: the robot (implicit)
* `r`: its lottery (implicit)
* `hZ`: the cost is continuous
* `hc`: each robot's part is on its menu
* `hr`: a lottery over its menu
* `C`, `hC`: a bound that is not negative

The result is an equivalence. -/
theorem lotCharge_le_iff (hZ : ContinuousOn Z (lawsOn (Fintype.piFinset t).toList))
    (hc : ∀ i, c i ∈ t i) (hr : r ∈ lawsOn (t i).toList) {C : ℝ} (hC : 0 ≤ C) :
    lotCharge t Z c i r ≤ C ↔ ∀ q ∈ lawsOf t,
      Z (joint (Function.update q i r)) - Z (joint (Function.update q i (sure c i))) ≤ C := by
  refine ⟨fun h q hq => (sub_le_lotCharge hZ hc hr hq).trans h, fun h => max_le hC ?_⟩
  refine csSup_le ⟨_, sure c, sure_mem hc, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact h q hq

/-- No charge is negative.

* `Rb`, `A`: the robots, and a robot's actions (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`, `t`, `Z`, `c`, `i`, `r`: as in `lotCharge`

The result is an inequality. -/
theorem lotCharge_nonneg (t : Rb → Finset A) (Z : ((Rb → A) → ℝ) → ℝ) (c : Rb → A) (i : Rb)
    (r : A → ℝ) : 0 ≤ lotCharge t Z c i r := le_max_left _ _

/-- A robot that does its part of the arrangement is charged nothing.

* `Rb`, `A`: the robots, and a robot's actions (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`, `t`, `Z`, `c`, `hZ`, `hc`, `i`: as in
  `lotCharge_le_iff`

The result is an equation. -/
theorem lotCharge_sure (hZ : ContinuousOn Z (lawsOn (Fintype.piFinset t).toList))
    (hc : ∀ i, c i ∈ t i) (i : Rb) : lotCharge t Z c i (sure c i) = 0 :=
  le_antisymm ((lotCharge_le_iff hZ hc (sure_mem hc i) le_rfl).2 fun _ _ => (sub_self _).le)
    (lotCharge_nonneg _ _ _ _ _)

/-- The lotteries of a robot whose charge is at most `C` form a closed set.

* `Rb`, `A`: the robots, and a robot's actions (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[DecidableEq A]`, `t`, `Z`, `c`, `hZ`, `hc`, `i`, `C`, `hC`:
  as in `lotCharge_le_iff`

The result is that the set is closed. -/
theorem lotCharge_closed (hZ : ContinuousOn Z (lawsOn (Fintype.piFinset t).toList))
    (hc : ∀ i, c i ∈ t i) (i : Rb) {C : ℝ} (hC : 0 ≤ C) :
    IsClosed {r | r ∈ lawsOn (t i).toList ∧ lotCharge t Z c i r ≤ C} := by
  have e : {r | r ∈ lawsOn (t i).toList ∧ lotCharge t Z c i r ≤ C} =
      ⋂ q ∈ lawsOf t, {r | r ∈ lawsOn (t i).toList ∧ Z (joint (Function.update q i r)) -
        Z (joint (Function.update q i (sure c i))) ≤ C} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h q hq => ⟨h.1, (lotCharge_le_iff hZ hc h.1 hC).1 h.2 q hq⟩, fun h =>
      ⟨(h _ (sure_mem hc)).1, (lotCharge_le_iff hZ hc (h _ (sure_mem hc)).1 hC).2 fun q hq =>
        (h q hq).2⟩⟩
  rw [e]
  exact isClosed_biInter fun q hq =>
    OpenHier.closed_of_cont ((lotCharge_own hZ hq).sub continuousOn_const) C

/-- What the joint lottery costs more than the arrangement is at most the sum of the charges.

* `Rb`, `A`: the robots, and a robot's actions (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq A]`: equality of a robot's actions is decided
* `t`: the menu of each robot (implicit)
* `Z`: the cost of a joint lottery (implicit)
* `c`: the arrangement: each robot's part of the plan (implicit)
* `q`: the lotteries of all robots (implicit)
* `hZ`: the cost is continuous
* `hc`: each robot's part is on its menu
* `hq`: they are lotteries over the menus

The result is an inequality. -/
theorem rise_le_lotCharge (hZ : ContinuousOn Z (lawsOn (Fintype.piFinset t).toList))
    (hc : ∀ i, c i ∈ t i) (hq : q ∈ lawsOf t) :
    Z (joint q) - Z (joint (sure c)) ≤ ∑ i, lotCharge t Z c i (q i) := by
  have key : ∀ S : Finset Rb, Z (joint (S.piecewise q (sure c))) - Z (joint (sure c)) ≤
      ∑ i ∈ S, lotCharge t Z c i (q i) := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih =>
      have hm : S.piecewise q (sure c) ∈ lawsOf t := fun j => by
        by_cases hj : j ∈ S
        · rw [piecewise_eq_of_mem _ _ _ hj]
          exact hq j
        · rw [piecewise_eq_of_notMem _ _ _ hj]
          exact sure_mem hc j
      have h1 := sub_le_lotCharge hZ hc (hq i) hm
      have h2 : Function.update (S.piecewise q (sure c)) i (sure c i) = S.piecewise q (sure c) :=
        Function.update_eq_self_iff.2 (piecewise_eq_of_notMem _ _ _ hi).symm
      rw [h2, ← piecewise_insert] at h1
      rw [sum_insert hi]
      linarith
  have h := key univ
  rwa [piecewise_univ] at h

omit [DecidableEq A] in
/-- Among all pairs of a lottery and a payment that covers its costs there is a best one.

* `A`, `J`: the actions, and the names of the accounts (implicit)
* `[Fintype J]`: finitely many accounts
* `l`: the menu (implicit)
* `y`: what a lottery costs in each account (implicit)
* `p₀`, `h0`, `hy0`: a lottery that costs nothing in any account
* `hcl`: the lotteries that cost at most a given amount form a closed set
* `u`, `hu`: what one unit of each account is worth, not negative
* `m`: what each account holds, in units
* `G`, `hG`: the measure of a pair of a lottery and a payment; it is continuous in the lottery

The result is the existence of such a pair. -/
theorem exists_best_pair [Fintype J] {l : List A} {y : J → (A → ℝ) → ℝ} {p₀ : A → ℝ}
    (h0 : p₀ ∈ lawsOn l) (hy0 : ∀ j, y j p₀ ≤ 0)
    (hcl : ∀ j c, 0 ≤ c → IsClosed {p | p ∈ lawsOn l ∧ y j p ≤ c}) {u : J → ℝ} (hu : ∀ j, 0 ≤ u j)
    (m : J → ℕ) {G : (A → ℝ) → (J → ℕ) → ℝ} (hG : ∀ k, ContinuousOn (fun p => G p k) (lawsOn l)) :
    ∃ z : (A → ℝ) × (J → ℕ), (z.1 ∈ lawsOn l ∧ (∀ j, y j z.1 ≤ u j * z.2 j) ∧ ∀ j, z.2 j ≤ m j) ∧
      ∀ p ∈ lawsOn l, ∀ k : J → ℕ, (∀ j, y j p ≤ u j * k j) → (∀ j, k j ≤ m j) →
        G p k ≤ G z.1 z.2 := by
  classical
  have h1 : ∀ k : J → ℕ, ∃ p, (p ∈ lawsOn l ∧ ∀ j, y j p ≤ u j * k j) ∧
      ∀ p' ∈ lawsOn l, (∀ j, y j p' ≤ u j * k j) → G p' k ≤ G p k := fun k => by
    have h2 : ∀ j, 0 ≤ u j * k j := fun j => mul_nonneg (hu j) (Nat.cast_nonneg _)
    have hK : IsCompact {p | p ∈ lawsOn l ∧ ∀ j, y j p ≤ u j * k j} := by
      have e : {p | p ∈ lawsOn l ∧ ∀ j, y j p ≤ u j * k j} =
          lawsOn l ∩ ⋂ j, {p | p ∈ lawsOn l ∧ y j p ≤ u j * k j} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        exact ⟨fun h => ⟨h.1, fun j => ⟨h.1, h.2 j⟩⟩, fun h => ⟨h.1, fun j => (h.2 j).2⟩⟩
      rw [e]
      exact (isCompact_lawsOn _).inter_right (isClosed_iInter fun j => hcl j _ (h2 j))
    obtain ⟨p, hp, h⟩ := hK.exists_isMaxOn ⟨p₀, h0, fun j => (hy0 j).trans (h2 j)⟩
      ((hG k).mono fun p hp => hp.1)
    exact ⟨p, hp, fun p' h3 h4 => h ⟨h3, h4⟩⟩
  choose best hb using h1
  obtain ⟨k, hk, h2⟩ := Finset.exists_max_image (Fintype.piFinset fun j => Finset.range (m j + 1))
    (fun k => G (best k) k)
    ⟨fun _ => 0, Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (Nat.succ_pos _)⟩
  exact ⟨(best k, k), ⟨(hb k).1.1, (hb k).1.2, fun j =>
    Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk j))⟩,
      fun p hp k' h3 h4 => ((hb k').2 p hp h3).trans (h2 k' (Fintype.mem_piFinset.2 fun j =>
        Finset.mem_range.2 (Nat.lt_succ_iff.2 (h4 j))))⟩

end Constrained

namespace Team

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type} (T : Team H A Rb Act B Γ Θ ι St)

/-- Costs of the lotteries of the single robots: what one can afford is a closed set, and to do
one's part of the arrangement costs nothing.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`; `J` are
  the names of the accounts (implicit)
* `T`: the team
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `d`: the default plan of the team
* `y`: what each robot pays for its lottery in each account

Its fields are the two conditions. -/
structure LotShares [DecidableEq Act] (d : Sit ι St → Rb → Act)
    (y : J → Sit ι St → Rb → (Act → ℝ) → ℝ) : Prop where
  /-- the lotteries of a robot that cost at most `C` form a closed set -/
  closed : ∀ j s, T.hier.Moves s → ∀ i C, 0 ≤ C →
    IsClosed {r | r ∈ lawsOn (T.menu s i).toList ∧ y j s i r ≤ C}
  /-- a robot that does its part of the arrangement pays nothing -/
  plan : ∀ j s, T.hier.Moves s → ∀ i, y j s i (sure (d s) i) ≤ 0

/-- Each robot of the team takes the best pair of a lottery and a payment: the payment covers what
its lottery costs, in units `u i j`, and it is taken out of its own accounts. What is best is told
by `G`, which may depend on the behaviour of all robots.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`; `J` are
  the names of the accounts (implicit)
* `T`: the team
* `u`: what one unit of each account of each robot is worth
* `y`: what each robot pays for its lottery in each account
* `G`: how each robot measures a pair of its lottery and its payment; this may read the whole
  behaviour
* `f`: the behaviour: for what all accounts hold and each situation, a lottery and a payment of each
  robot

The result is a condition on the behaviour. -/
def Plans (u : Rb → J → ℝ) (y : J → Sit ι St → Rb → (Act → ℝ) → ℝ)
    (G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) → Sit ι St →
      (Act → ℝ) → (J → ℕ) → ℝ)
    (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) : Prop :=
  ∀ m s, T.hier.Moves s → ∀ i, ((f m s i).1 ∈ lawsOn (T.menu s i).toList ∧
      (∀ j, y j s i (f m s i).1 ≤ u i j * (f m s i).2 j) ∧ ∀ j, (f m s i).2 j ≤ m i j) ∧
    ∀ r ∈ lawsOn (T.menu s i).toList, ∀ k : J → ℕ, (∀ j, y j s i r ≤ u i j * k j) →
      (∀ j, k j ≤ m i j) → G i f m s r k ≤ G i f m s (f m s i).1 (f m s i).2

/-- The joint lottery of a behaviour of the team.

* `Rb`, `Act`, `ι`, `J`, `St`: the robots, a robot's actions, the names of the models, the names of
  the accounts, the states of each model (implicit)
* `[Fintype Rb]`: finitely many robots
* `f`: the behaviour: for what all accounts hold and each situation, a lottery and a payment of each
  robot
* `m`: what all accounts hold, in units
* `s`: the situation

The result is the lottery over joint actions. -/
def lots [Fintype Rb] (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) (m : Rb → J → ℕ)
    (s : Sit ι St) : (Rb → Act) → ℝ := joint fun i => (f m s i).1

/-- What the accounts of all robots hold after they have paid.

* `Rb`, `Act`, `ι`, `J`, `St`: the robots, a robot's actions, the names of the models, the names of
  the accounts, the states of each model (implicit)
* `f`: the behaviour: for what all accounts hold and each situation, a lottery and a payment of each
  robot
* `m`: what all accounts hold, in units
* `s`: the situation

The result is what all accounts hold after the choice. -/
def spent (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) (m : Rb → J → ℕ)
    (s : Sit ι St) : Rb → J → ℕ := fun i j => m i j - (f m s i).2 j

variable {T} {d : Sit ι St → Rb → Act} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ} {u : Rb → J → ℝ}
  {G : Rb → ((Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) → Sit ι St →
    (Act → ℝ) → (J → ℕ) → ℝ} {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}

/-- Such a behaviour exists if what a robot likes depends on later choices only.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`; `J` are
  the names of the accounts (implicit)
* `T`: the team (implicit)
* `d`: the default plan of the team (implicit)
* `y`: what each robot pays for its lottery in each account (implicit)
* `u`: what one unit of each account of each robot is worth (implicit)
* `G`: how each robot measures a pair of its lottery and its payment; this may read the whole
  behaviour (implicit)
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `[Fintype J]`: finitely many accounts
* `hy`: such costs are sound
* `hd`: the plan is on the menu
* `hu`: no unit has a negative worth
* `hG`: the measure is continuous in the lottery
* `hl`: the measure depends on what the robots do in later situations only

The result is the existence of such a behaviour. -/
theorem exists_plans [DecidableEq Act] [Fintype J] (hy : T.LotShares d y)
    (hd : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i) (hu : ∀ i j, 0 ≤ u i j)
    (hG : ∀ i f m s, T.hier.Moves s → ∀ k, ContinuousOn (fun r => G i f m s r k)
      (lawsOn (T.menu s i).toList))
    (hl : ∀ i f f' m s, T.hier.Moves s →
      (∀ m' s', T.hier.base.rank s' < T.hier.base.rank s → f m' s' = f' m' s') → ∀ r k,
        G i f m s r k = G i f' m s r k) : ∃ f, T.Plans u y G f := by
  classical
  let good : ((Rb → J → ℕ) × Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) → (Rb → J → ℕ) × Sit ι St →
      (Rb → (Act → ℝ) × (J → ℕ)) → Prop := fun f x z => T.hier.Moves x.2 → ∀ i,
    ((z i).1 ∈ lawsOn (T.menu x.2 i).toList ∧ (∀ j, y j x.2 i (z i).1 ≤ u i j * (z i).2 j) ∧
      ∀ j, (z i).2 j ≤ x.1 i j) ∧ ∀ r ∈ lawsOn (T.menu x.2 i).toList, ∀ k : J → ℕ,
        (∀ j, y j x.2 i r ≤ u i j * k j) → (∀ j, k j ≤ x.1 i j) →
          G i (fun m s => f (m, s)) x.1 x.2 r k ≤ G i (fun m s => f (m, s)) x.1 x.2 (z i).1 (z i).2
  have ex : ∀ f x, ∃ z, good f x z := fun f x => by
    by_cases hs : T.hier.Moves x.2
    · have h1 := fun i => exists_best_pair (sure_mem (hd x.2 hs) i)
        (fun j => hy.plan j x.2 hs i) (fun j C hC => hy.closed j x.2 hs i C hC) (hu i) (x.1 i)
          (hG i (fun m s => f (m, s)) x.1 x.2 hs)
      choose z hz using h1
      exact ⟨z, fun _ => hz⟩
    · exact ⟨fun _ => (0, 0), fun h => absurd h hs⟩
  have same : ∀ f f' x, (∀ x', T.hier.base.rank x'.2 < T.hier.base.rank x.2 → f x' = f' x') →
      ∀ z, good f x z → good f' x z := fun f f' x h z hz hs i => by
    have e : ∀ r k, G i (fun m s => f (m, s)) x.1 x.2 r k =
      G i (fun m s => f' (m, s)) x.1 x.2 r k :=
      hl i _ _ x.1 x.2 hs fun m' s' h' => h (m', s') h'
    refine ⟨(hz hs i).1, fun p hp k h1 h2 => ?_⟩
    rw [← e, ← e]
    exact (hz hs i).2 p hp k h1 h2
  obtain ⟨f, hf⟩ := OpenHier.exists_backward
    (fun x : (Rb → J → ℕ) × Sit ι St => T.hier.base.rank x.2) ex same
  exact ⟨fun m s => f (m, s), fun m s hs => hf (m, s) hs⟩

variable (T) in
/-- **Each robot can afford what it does**: it chooses by a lottery over its menu, it pays for this
lottery in units out of its own accounts, and it spends no more than what they hold. Nothing is said
about how it picks the lottery.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`; `J` are
  the names of the accounts (implicit)
* `T`: the team
* `u`: what one unit of each account of each robot is worth
* `y`: what each robot pays for its lottery in each account
* `f`: the behaviour: for what all accounts hold and each situation, a lottery and a payment of each
  robot

The result is a condition on the behaviour. -/
def Affords (u : Rb → J → ℝ) (y : J → Sit ι St → Rb → (Act → ℝ) → ℝ)
    (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) : Prop :=
  ∀ m s, T.hier.Moves s → ∀ i, (f m s i).1 ∈ lawsOn (T.menu s i).toList ∧
    (∀ j, y j s i (f m s i).1 ≤ u i j * (f m s i).2 j) ∧ ∀ j, (f m s i).2 j ≤ m i j

/-- Robots that take the best lotteries they can afford can afford what they do.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`; `J` are
  the names of the accounts (implicit)
* `T`, `y`, `u`, `G`, `f`: as in `Plans`
* `h`: each robot takes the best pair that it can afford

The result says that each robot can afford what it does. -/
theorem Plans.affords (h : T.Plans u y G f) : T.Affords u y f := fun m s hs i => (h m s hs i).1

/-- **Robots with plans of their own.** Let each robot have its own idea of what all of them will
do, for example because their models differ, and let it do its own part of this idea. Then each
robot can still afford what it does.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`; `J` are
  the names of the accounts (implicit)
* `T`: the team (implicit)
* `y`: what each robot pays for its lottery in each account (implicit)
* `u`: what one unit of each account of each robot is worth (implicit)
* `F`, `h`: each robot's idea of what all of them will do; in each of these ideas everybody can
  afford it

The result says that each robot can afford what it does. -/
theorem affords_mixed {F : Rb → (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (h : ∀ i, T.Affords u y (F i)) : T.Affords u y fun m s i => F i m s i :=
  fun m s hs i => h i m s hs i

/-- **What all accounts hold together is an account for the joint lottery.**

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`; `J` are
  the names of the accounts (implicit)
* `T`: the team (implicit)
* `y`: what each robot pays for its lottery in each account (implicit)
* `u`: what one unit of each account of each robot is worth (implicit)
* `f`: the behaviour: for what all accounts hold and each situation, a lottery and a payment of each
  robot (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `hT`: the laws of the team
* `h`: each robot can afford what it does
* `hu`: no unit has a negative worth
* `Y`, `hY`: a cost of joint lotteries that is at most what the robots pay together
* `j`: the account (implicit)
* `m₀`: a bound for what the accounts hold

The result says that the accounts of all robots together are an account. -/
theorem Affords.keeps [Fintype Rb] [DecidableEq Rb] (hT : T.Ok) (h : T.Affords u y f)
    (hu : ∀ i j, 0 ≤ u i j) {Y : Sit ι St → ((Rb → Act) → ℝ) → ℝ} {j : J}
    (hY : ∀ s, T.hier.Moves s → ∀ q ∈ lawsOf (T.menu s), Y s (joint q) ≤ ∑ i, y j s i (q i))
    (m₀ : Rb → J → ℕ) : T.hier.KeepsLot (spent f) (lots f) (fun m => ∀ i j, m i j ≤ m₀ i j) Y
      fun m => ∑ i, u i j * m i j where
  laws m s _ hs := hT.laws hs fun i => (h m s hs i).1
  stays _ _ hm _ i j := (Nat.sub_le _ _).trans (hm i j)
  nonneg _ _ := sum_nonneg fun i _ => mul_nonneg (hu i j) (Nat.cast_nonneg _)
  pays m s _ hs := by
    have h1 := hY s hs (fun i => (f m s i).1) fun i => (h m s hs i).1
    have h2 : ∀ i, u i j * ((spent f m s i j : ℕ) : ℝ) = u i j * m i j - u i j * (f m s i).2 j :=
      fun i => by rw [spent, Nat.cast_sub ((h m s hs i).2.2 j), mul_sub]
    have h3 := sum_le_sum fun i (_ : i ∈ univ) => (h m s hs i).2.1 j
    simp only [h2, sum_sub_distrib]
    show Y s (joint fun i => (f m s i).1) + _ ≤ _
    linarith

end Team

end SafeAgents
