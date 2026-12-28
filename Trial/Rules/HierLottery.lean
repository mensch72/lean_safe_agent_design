import Trial.Rules.HierReal

/-!
# A robot that pays for its lotteries

A robot chooses by chance. Here it pays for the lottery, not for the action that comes out: a
lottery can cost more than the mean of its actions, since people cannot rely on what is decided by a
coin (`OpenHier.personLoss`). What is left in the accounts is then a function of the past
situations, so that all numbers of the metric can be read for what the robot will really do
(`Trial/Rules/HierReal.lean`).

* `OpenHier.Frugal`: in each situation the robot takes the best lottery among those that cost no
  more than what is left. `exists_frugal`: there is such a behaviour. `Frugal.keeps`: it keeps its
  accounts.
* `OpenHier.Plans`: **the robot plans what it spends.** The accounts are kept in whole units, and in
  each situation the robot takes the best pair of a lottery and a payment; how good a pair is can
  depend on what the robot will really do later with what is left then.
* **`exists_plans`**: there is always such a behaviour. **`Plans.keeps`**: it keeps its accounts,
  for any number of choices.
* `lotteryWorth`: the usual measure: the mean of what the robot wishes, plus the entropy. Without
  limits the best lottery for it is the soft choice (`lotteryWorth_best`).
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

variable {H A Ar ι J : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-! ### The best lottery that the robot can afford -/

/-- **The mean of what the robot wishes, plus the entropy of the lottery**: the best lottery for
this measure takes each action with a probability proportional to `exp (w a)`.

* `Ar`: the actions (implicit)
* `t`: the menu
* `w`: what the robot wishes for each action
* `p`: the lottery

The result is a number. -/
noncomputable def lotteryWorth (t : Finset Ar) (w p : Ar → ℝ) : ℝ :=
  ∑ a ∈ t, (p a * w a + Real.negMulLog (p a))

/-- The measure is continuous.

* `Ar`: the actions (implicit)
* `t`: the menu
* `w`: what the robot wishes for each action

The result says that the number depends continuously on the lottery. -/
theorem lotteryWorth_cont (t : Finset Ar) (w : Ar → ℝ) : Continuous (lotteryWorth t w) :=
  continuous_finsetSum _ fun a _ => ((continuous_apply a).mul continuous_const).add
    (Real.continuous_negMulLog.comp (continuous_apply a))

/-- One term of the measure, beside the soft choice: at most the difference of the two
probabilities, and equal only if they are equal.

* `x`, `hx`: the probability of an action, not negative
* `w`: what the robot wishes for it
* `Z`, `hZ`: the sum of the weights, a positive number

The result is an inequality, and when it is strict. -/
theorem worth_term {x w Z : ℝ} (hx : 0 ≤ x) (hZ : 0 < Z) :
    x * w + Real.negMulLog x - x * Real.log Z ≤ Real.exp w / Z - x ∧
      (x ≠ Real.exp w / Z → x * w + Real.negMulLog x - x * Real.log Z < Real.exp w / Z - x) := by
  have h0 : 0 < Real.exp w / Z := div_pos (Real.exp_pos _) hZ
  rcases hx.eq_or_lt with rfl | hx
  · simp only [zero_mul, Real.negMulLog_zero, add_zero, sub_zero]
    exact ⟨h0.le, fun _ => h0⟩
  have e : x * w + Real.negMulLog x - x * Real.log Z = x * Real.log (Real.exp w / Z / x) := by
    rw [Real.log_div h0.ne' hx.ne', Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp,
      Real.negMulLog]
    ring
  have e' : Real.exp w / Z - x = x * (Real.exp w / Z / x - 1) := by
    field_simp
  rw [e, e']
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h0 hx)) hx.le, fun h => ?_⟩
  refine mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos h0 hx) fun h' => h ?_) hx
  exact ((div_eq_one_iff_eq hx.ne').1 h').symm

/-- **Without limits the best lottery is the soft choice**: each action has a probability
proportional to `exp (w a)`.

* `Ar`: the actions (implicit)
* `t`, `hne`: the menu, not empty
* `w`: what the robot wishes for each action
* `p`, `hp`: a lottery on the menu

The result is an equivalence. -/
theorem lotteryWorth_best {t : Finset Ar} (hne : t.Nonempty) (w : Ar → ℝ) {p : Ar → ℝ}
    (hp : p ∈ lawsOn t.toList) :
      (∀ p' ∈ lawsOn t.toList, lotteryWorth t w p' ≤ lotteryWorth t w p) ↔
      ∀ a ∈ t, p a = Real.exp (w a) / ∑ b ∈ t, Real.exp (w b) := by
  classical
  have hZ : 0 < ∑ b ∈ t, Real.exp (w b) := Finset.sum_pos (fun _ _ => Real.exp_pos _) hne
  have h1 : ∀ p' ∈ lawsOn t.toList, lotteryWorth t w p' - Real.log (∑ b ∈ t, Real.exp (w b)) =
      ∑ a ∈ t, (p' a * w a + Real.negMulLog (p' a) - p' a * Real.log (∑ b ∈ t, Real.exp (w b))) :=
    fun p' hp' => by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_laws hp', one_mul]
      rfl
  have h2 : ∀ p' ∈ lawsOn t.toList,
      ∑ a ∈ t, (Real.exp (w a) / ∑ b ∈ t, Real.exp (w b) - p' a) = 0 := fun p' hp' => by
    rw [Finset.sum_sub_distrib, sum_laws hp', ← Finset.sum_div, div_self hZ.ne', sub_self]
  have h3 : ∀ p' ∈ lawsOn t.toList, (∀ a ∈ t, p' a = Real.exp (w a) / ∑ b ∈ t, Real.exp (w b)) →
      lotteryWorth t w p' = Real.log (∑ b ∈ t, Real.exp (w b)) := fun p' hp' h => by
    refine sub_eq_zero.1 ((h1 p' hp').trans (Finset.sum_eq_zero fun a ha => ?_))
    rw [h a ha, Real.negMulLog, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  refine ⟨fun h => by_contra fun h' => ?_, fun h p' hp' => ?_⟩
  · push Not at h'
    obtain ⟨a, ha, h'⟩ := h'
    have h4 : lotteryWorth t w p < Real.log (∑ b ∈ t, Real.exp (w b)) := by
      refine sub_neg.1 ((h1 p hp).trans_lt ((Finset.sum_lt_sum
        (fun a _ => (worth_term (hp.1 a) hZ).1) ⟨a, ha, (worth_term (hp.1 a) hZ).2 h'⟩).trans_eq
            (h2 p hp)))
    have h5 : (fun a => if a ∈ t then Real.exp (w a) / ∑ b ∈ t, Real.exp (w b) else 0) ∈
        lawsOn t.toList := by
      refine ⟨fun a => ?_, fun a ha => ite_eq_right fun h => ha (Finset.mem_toList.2 h), ?_⟩
      · show 0 ≤ if a ∈ t then _ else _
        split_ifs
        · exact (div_pos (Real.exp_pos _) hZ).le
        · exact le_rfl
      · rw [Finset.sum_map_toList, Finset.sum_congr rfl fun a ha => ite_eq_left ha,
          ← Finset.sum_div,
          div_self hZ.ne']
    exact absurd (h _ h5) (not_le.2 (h4.trans_eq (h3 _ h5 fun a ha => ite_eq_left ha).symm))
  · rw [h3 p hp h]
    refine sub_nonpos.1 ((h1 p' hp').trans_le ((Finset.sum_le_sum fun a _ =>
      (worth_term (hp'.1 a) hZ).1).trans_eq (h2 p' hp')))

/-- **The costs of lotteries are sound**: what the robot can afford forms a closed set, no cost is
negative, and the plan costs nothing.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the data
* `d`: the default plan
* `y`: what a lottery costs in each account

The result is a structure of propositions. -/
structure LotCosts (d : Sit ι St → Ar) (y : J → Sit ι St → (Ar → ℝ) → ℝ) : Prop where
  /-- the lotteries that cost at most `c` form a closed set; for example if the cost is continuous
  (`closed_of_cont`) -/
  closed : ∀ j s, N.Moves s → ∀ c, 0 ≤ c →
    IsClosed {p | p ∈ lawsOn (N.base.menuAt s).toList ∧ y j s p ≤ c}
  /-- no cost is negative -/
  nonneg : ∀ j s, N.Moves s → ∀ p ∈ lawsOn (N.base.menuAt s).toList, 0 ≤ y j s p
  /-- the plan costs nothing -/
  plan : ∀ j s, N.Moves s → y j s (keepTo d s) = 0

/-- The robot takes the best lottery for the measure `g` among those that cost no more than what is
left.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the data
* `y`: what a lottery costs in each account
* `g`: the measure of the lotteries, for what is left and a situation
* `q`: the behaviour

The result is a proposition. -/
def Frugal (y : J → Sit ι St → (Ar → ℝ) → ℝ) (g : (J → ℝ) → Sit ι St → (Ar → ℝ) → ℝ)
    (q : (J → ℝ) → Sit ι St → Ar → ℝ) : Prop :=
  ∀ m s, (∀ j, 0 ≤ m j) → N.Moves s →
    (q m s ∈ lawsOn (N.base.menuAt s).toList ∧ ∀ j, y j s (q m s) ≤ m j) ∧
      ∀ p ∈ lawsOn (N.base.menuAt s).toList, (∀ j, y j s p ≤ m j) → g m s p ≤ g m s (q m s)

variable {N} {d : Sit ι St → Ar} {y : J → Sit ι St → (Ar → ℝ) → ℝ}

/-- If a cost is continuous, the lotteries that cost at most `c` form a closed set.

* `Ar`, `l`: the actions and the menu (implicit)
* `z`, `h`: a cost of lotteries that is continuous on the menu
* `c`: what can be paid

The result is that the set is closed. -/
theorem closed_of_cont {l : List Ar} {z : (Ar → ℝ) → ℝ} (h : ContinuousOn z (lawsOn l)) (c : ℝ) :
    IsClosed {p | p ∈ lawsOn l ∧ z p ≤ c} :=
  h.preimage_isClosed_of_isClosed (isCompact_lawsOn _).isClosed isClosed_Iic

/-- Two tables of sound costs give one.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the data (implicit)
* `d`: the default plan (implicit)
* `y`: what an action costs (implicit)
* `J'`, `y'`, `hy'`: the names of the accounts of the second table, and its costs, which are sound
* `hy`: the costs of the first table are sound

The result says that the costs are sound. -/
theorem LotCosts.both {J' : Type} {y' : J' → Sit ι St → (Ar → ℝ) → ℝ} (hy : N.LotCosts d y)
    (hy' : N.LotCosts d y') : N.LotCosts d (Sum.elim y y') where
  closed j := by cases j with | inl j => exact hy.closed j | inr j => exact hy'.closed j
  nonneg j := by cases j with | inl j => exact hy.nonneg j | inr j => exact hy'.nonneg j
  plan j := by cases j with | inl j => exact hy.plan j | inr j => exact hy'.plan j

/-- Among the lotteries that cost at most `c` there is a best one.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the data (implicit)
* `d`: the default plan (implicit)
* `y`: what an action costs (implicit)
* `hy`: the costs are sound
* `hd`: its action is on the menu
* `s`, `hs`: a situation where the robot chooses
* `c`, `hc`: what can be paid in each account, not negative
* `g`, `hg`: the measure of the lotteries, a continuous function

The result is the existence of a best lottery. -/
theorem LotCosts.exists_best (hy : N.LotCosts d y) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    {s : Sit ι St} (hs : N.Moves s) {c : J → ℝ} (hc : ∀ j, 0 ≤ c j) {g : (Ar → ℝ) → ℝ}
    (hg : ContinuousOn g (lawsOn (N.base.menuAt s).toList)) :
    ∃ p, (p ∈ lawsOn (N.base.menuAt s).toList ∧ ∀ j, y j s p ≤ c j) ∧
      ∀ p' ∈ lawsOn (N.base.menuAt s).toList, (∀ j, y j s p' ≤ c j) → g p' ≤ g p := by
  have hK : IsCompact {p | p ∈ lawsOn (N.base.menuAt s).toList ∧ ∀ j, y j s p ≤ c j} := by
    have e : {p | p ∈ lawsOn (N.base.menuAt s).toList ∧ ∀ j, y j s p ≤ c j} =
        lawsOn (N.base.menuAt s).toList ∩
          ⋂ j, {p | p ∈ lawsOn (N.base.menuAt s).toList ∧ y j s p ≤ c j} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h => ⟨h.1, fun j => ⟨h.1, h.2 j⟩⟩, fun h => ⟨h.1, fun j => (h.2 j).2⟩⟩
    rw [e]
    exact (isCompact_lawsOn _).inter_right (isClosed_iInter fun j => hy.closed j s hs _ (hc j))
  obtain ⟨p, hp, h⟩ := hK.exists_isMaxOn ⟨keepTo d s, keepTo_laws hd s hs, fun j =>
    (hy.plan j s hs).le.trans (hc j)⟩ (hg.mono fun p hp => hp.1)
  exact ⟨p, hp, fun p' h1 h2 => h ⟨h1, h2⟩⟩

/-- **There is a frugal behaviour**, for every measure that is continuous in the lottery.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the data (implicit)
* `d`: the default plan (implicit)
* `y`: what an action costs (implicit)
* `hy`: the costs are sound
* `hd`: its action is on the menu
* `g`, `hg`: the measure; it is continuous in the lottery

The result is the existence of such a behaviour. -/
theorem exists_frugal (hy : N.LotCosts d y) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    {g : (J → ℝ) → Sit ι St → (Ar → ℝ) → ℝ}
    (hg : ∀ m s, N.Moves s → ContinuousOn (g m s) (lawsOn (N.base.menuAt s).toList)) :
    ∃ q, N.Frugal y g q := by
  classical
  have h : ∀ (m : J → ℝ) (s : Sit ι St), ∃ p, (∀ j, 0 ≤ m j) → N.Moves s →
      (p ∈ lawsOn (N.base.menuAt s).toList ∧ ∀ j, y j s p ≤ m j) ∧
        ∀ p' ∈ lawsOn (N.base.menuAt s).toList, (∀ j, y j s p' ≤ m j) → g m s p' ≤ g m s p := by
    intro m s
    by_cases h1 : (∀ j, 0 ≤ m j) ∧ N.Moves s
    · obtain ⟨p, hp⟩ := hy.exists_best hd h1.2 h1.1 (hg m s h1.2)
      exact ⟨p, fun _ _ => hp⟩
    · exact ⟨0, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose q hq using h
  exact ⟨q, fun m s hm hs => hq m s hm hs⟩

/-- **A frugal robot keeps its accounts**, and never has more in them than at the start: it pays
what its lottery costs.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the data (implicit)
* `d`: the default plan (implicit)
* `y`: what an action costs (implicit)
* `hy`: the costs are sound
* `g`, `q`: the measure and the behaviour (implicit)
* `h`: the robot is frugal
* `m₀`: what is in each account at the start
* `j`: the account

The result says that the robot keeps this account. -/
theorem Frugal.keeps (hy : N.LotCosts d y) {g : (J → ℝ) → Sit ι St → (Ar → ℝ) → ℝ}
    {q : (J → ℝ) → Sit ι St → Ar → ℝ} (h : N.Frugal y g q) (m₀ : J → ℝ) (j : J) :
    N.KeepsLot (fun m s j => m j - y j s (q m s)) q (fun m => ∀ j, 0 ≤ m j ∧ m j ≤ m₀ j) (y j)
      fun m => m j where
  laws _ _ hm hs := (h _ _ (fun j => (hm j).1) hs).1.1
  stays _ _ hm hs j := ⟨sub_nonneg.2 ((h _ _ (fun j => (hm j).1) hs).1.2 j),
    (sub_le_self _ (hy.nonneg j _ hs _ (h _ _ (fun j => (hm j).1) hs).1.1)).trans (hm j).2⟩
  nonneg _ hm := (hm j).1
  pays _ _ _ _ := (add_sub_cancel _ _).le

/-! ### Choices that read later choices -/

/-- **A choice for every point that reads later choices only**: if in each point a good choice
exists, whatever is chosen later, and what is good depends on later choices only, then there is a
behaviour whose choice is good in every point.

* `X`, `Z`: the points, and what can be chosen in them (implicit)
* `[Nonempty Z]`: there is something to choose
* `rank`: the rank of a point; later points have a lower one
* `good`: which choices are good in a point, for a given behaviour (implicit)
* `ex`: in each point a good choice exists, for any behaviour
* `same`: what is good depends on the behaviour in points of lower rank only

The result is the existence of such a behaviour. -/
theorem exists_backward {X Z : Type} [Nonempty Z] (rank : X → ℕ) {good : (X → Z) → X → Z → Prop}
    (ex : ∀ f x, ∃ z, good f x z)
    (same : ∀ f f' x, (∀ x', rank x' < rank x → f x' = f' x') → ∀ z, good f x z → good f' x z) :
    ∃ f, ∀ x, good f x (f x) := by
  classical
  let F : X → (X → Z) → Z := fun x v =>
    (ex (fun x' => if rank x' < rank x then v x' else Classical.arbitrary Z) x).choose
  have hF : RankLocal rank F := fun x v v' h => by
    have e : (fun x' => if rank x' < rank x then v x' else Classical.arbitrary Z) =
        fun x' => if rank x' < rank x then v' x' else Classical.arbitrary Z := funext fun x' => by
      split_ifs with h'
      · exact h x' h'
      · rfl
    simp only [F, e]
  refine ⟨rankFix rank F fun _ => Classical.arbitrary Z, fun x => ?_⟩
  rw [rankFix_eq hF]
  exact same _ _ x (fun x' h => ite_eq_left h) _ (ex _ x).choose_spec

/-! ### A robot that plans what it spends -/

variable (N) in
/-- **The robot plans what it spends.** The accounts are kept in units: `m j` units are left, and
one is worth `u j`. In each situation the robot takes a lottery and a payment of whole units that
covers what the lottery costs, and no such pair is better for the measure `G`. The measure can read
the later behaviour `f`, with what is left after the payment.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the data
* `u`: what one unit of each account is worth
* `y`: what a lottery costs in each account
* `G`: the measure of a pair of a lottery and a payment; it may read the behaviour, what is left and
  the situation
* `f`: the behaviour: a lottery and a payment for what is left and a situation

The result is a proposition. -/
def Plans (u : J → ℝ) (y : J → Sit ι St → (Ar → ℝ) → ℝ)
    (G : ((J → ℕ) → Sit ι St → (Ar → ℝ) × (J → ℕ)) → (J → ℕ) → Sit ι St → (Ar → ℝ) → (J → ℕ) → ℝ)
    (f : (J → ℕ) → Sit ι St → (Ar → ℝ) × (J → ℕ)) : Prop :=
  ∀ m s, N.Moves s → ((f m s).1 ∈ lawsOn (N.base.menuAt s).toList ∧
      (∀ j, y j s (f m s).1 ≤ u j * (f m s).2 j) ∧ ∀ j, (f m s).2 j ≤ m j) ∧
    ∀ p ∈ lawsOn (N.base.menuAt s).toList, ∀ k : J → ℕ, (∀ j, y j s p ≤ u j * k j) →
      (∀ j, k j ≤ m j) → G f m s p k ≤ G f m s (f m s).1 (f m s).2

/-- **There is always a behaviour that plans what it spends**, if the measure is continuous in the
lottery and reads later choices only.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the data (implicit)
* `d`: the default plan (implicit)
* `y`: what a lottery costs in each account (implicit)
* `[Fintype J]`: finitely many limits
* `hy`: the costs are sound
* `hd`: its action is on the menu
* `u`: what one unit of each account is worth (implicit)
* `hu`: no unit has a negative worth
* `G`, `hG`: the measure of a pair of a lottery and a payment; it is continuous in the lottery
* `hl`: the measure reads later choices only

The result is the existence of such a behaviour. -/
theorem exists_plans [Fintype J] (hy : N.LotCosts d y)
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {u : J → ℝ} (hu : ∀ j, 0 ≤ u j)
    {G : ((J → ℕ) → Sit ι St → (Ar → ℝ) × (J → ℕ)) → (J → ℕ) → Sit ι St → (Ar → ℝ) →
      (J → ℕ) → ℝ}
    (hG : ∀ f m s, N.Moves s → ∀ k, ContinuousOn (fun p => G f m s p k)
      (lawsOn (N.base.menuAt s).toList))
    (hl : ∀ f f' m s, N.Moves s →
      (∀ m' s', N.base.rank s' < N.base.rank s → f m' s' = f' m' s') → ∀ p k,
        G f m s p k = G f' m s p k) : ∃ f, N.Plans u y G f := by
  classical
  let good : ((J → ℕ) × Sit ι St → (Ar → ℝ) × (J → ℕ)) → (J → ℕ) × Sit ι St →
      (Ar → ℝ) × (J → ℕ) → Prop := fun f x z => N.Moves x.2 →
    (z.1 ∈ lawsOn (N.base.menuAt x.2).toList ∧ (∀ j, y j x.2 z.1 ≤ u j * z.2 j) ∧
      ∀ j, z.2 j ≤ x.1 j) ∧ ∀ p ∈ lawsOn (N.base.menuAt x.2).toList, ∀ k : J → ℕ,
        (∀ j, y j x.2 p ≤ u j * k j) → (∀ j, k j ≤ x.1 j) →
          G (fun m s => f (m, s)) x.1 x.2 p k ≤ G (fun m s => f (m, s)) x.1 x.2 z.1 z.2
  have ex : ∀ f x, ∃ z, good f x z := fun f x => by
    by_cases hs : N.Moves x.2
    · have h1 : ∀ k : J → ℕ, ∃ p, (p ∈ lawsOn (N.base.menuAt x.2).toList ∧
          ∀ j, y j x.2 p ≤ u j * k j) ∧ ∀ p' ∈ lawsOn (N.base.menuAt x.2).toList,
            (∀ j, y j x.2 p' ≤ u j * k j) → G (fun m s => f (m, s)) x.1 x.2 p' k ≤
              G (fun m s => f (m, s)) x.1 x.2 p k := fun k =>
        hy.exists_best hd hs (fun j => mul_nonneg (hu j) (Nat.cast_nonneg _)) (hG _ x.1 x.2 hs k)
      choose best hb using h1
      obtain ⟨k, hk, h2⟩ := Finset.exists_max_image
        (Fintype.piFinset fun j => Finset.range (x.1 j + 1))
        (fun k => G (fun m s => f (m, s)) x.1 x.2 (best k) k)
        ⟨fun _ => 0, Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 (Nat.succ_pos _)⟩
      exact ⟨(best k, k), fun _ => ⟨⟨(hb k).1.1, (hb k).1.2, fun j =>
        Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 hk j))⟩,
          fun p hp k' h3 h4 => ((hb k').2 p hp h3).trans (h2 k' (Fintype.mem_piFinset.2 fun j =>
            Finset.mem_range.2 (Nat.lt_succ_iff.2 (h4 j))))⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hs⟩
  have same : ∀ f f' x, (∀ x', N.base.rank x'.2 < N.base.rank x.2 → f x' = f' x') →
      ∀ z, good f x z → good f' x z := fun f f' x h z hz hs => by
    have e : ∀ p k, G (fun m s => f (m, s)) x.1 x.2 p k = G (fun m s => f' (m, s)) x.1 x.2 p k :=
      hl _ _ x.1 x.2 hs fun m' s' h' => h (m', s') h'
    refine ⟨(hz hs).1, fun p hp k h1 h2 => ?_⟩
    rw [← e, ← e]
    exact (hz hs).2 p hp k h1 h2
  obtain ⟨f, hf⟩ := exists_backward (fun x : (J → ℕ) × Sit ι St => N.base.rank x.2) ex same
  exact ⟨fun m s => f (m, s), fun m s hs => hf (m, s) hs⟩

/-- **A robot that plans what it spends keeps its accounts**, for any number of choices, and never
has more in them than at the start.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the data (implicit)
* `y`: what a lottery costs in each account (implicit)
* `u`: what one unit of each account is worth (implicit)
* `hu`: no unit has a negative worth
* `G`: the measure of a pair of a lottery and a payment (implicit)
* `f`: the behaviour: a lottery and a payment for what is left and a situation (implicit)
* `h`: the robot plans what it spends
* `m₀`: what is in each account at the start
* `j`: the account

The result says that the robot keeps this account. -/
theorem Plans.keeps {u : J → ℝ} (hu : ∀ j, 0 ≤ u j)
    {G : ((J → ℕ) → Sit ι St → (Ar → ℝ) × (J → ℕ)) → (J → ℕ) → Sit ι St → (Ar → ℝ) →
      (J → ℕ) → ℝ} {f : (J → ℕ) → Sit ι St → (Ar → ℝ) × (J → ℕ)} (h : N.Plans u y G f)
    (m₀ : J → ℕ) (j : J) : N.KeepsLot (fun m s j => m j - (f m s).2 j) (fun m s => (f m s).1)
      (fun m => ∀ j, m j ≤ m₀ j) (y j) fun m => u j * m j where
  laws _ _ _ hs := (h _ _ hs).1.1
  stays _ _ hm _ j := (Nat.sub_le _ _).trans (hm j)
  nonneg _ _ := mul_nonneg (hu j) (Nat.cast_nonneg _)
  pays m s _ hs := by
    have h1 := (h m s hs).1.2.1 j
    have h2 : ((m j - (f m s).2 j : ℕ) : ℝ) = m j - (f m s).2 j := Nat.cast_sub ((h m s hs).1.2.2 j)
    rw [h2, mul_sub]
    linarith

end OpenHier

end SafeAgents
