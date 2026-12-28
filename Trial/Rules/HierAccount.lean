import Trial.Rules.Budget
import Trial.Rules.HierMemory
import Trial.Rules.RoughLimits

/-!
# Allowances instead of strengths: promises that do not grow with the number of choices

A robot that helps within limits with constant strengths can promise only bounds that grow with the
number of its choices (`SafeAgents/Rules/HierPlay.lean`): each choice may cost a little, and the
costs add up. Here the designer states an *allowance* for each limit instead of a strength, in the
units of this limit: how much long-term power may be lost, how much harder the robot may become to
stop, and how much it may add to the chance of harm, all this **in the whole play**. The robot keeps
an account for each limit. The strength of a limit is a constant `K` divided by what is left. After
each choice the robot subtracts what this choice takes on average over its own lottery.

Let `C` be a budget of one choice (`IsBudget U n C`, `Trial/Rules/Budget.lean`): `n` bounds the
number of actions, and no other action is worth more than `U` above some action that breaks no
limit.  A convenient one is `U + ln n`, and the least one is `leastBudget U n`.

* **`Thrifty`**: a behaviour of this kind, for any charges. `exists_thrifty`: there is one;
  `Thrifty.same`: exactly one, as long as no account is empty.
* **`Thrifty.charge_le`**: one choice takes at most the part `C/K` of what is left. So with `K > C`
  no account is ever empty (`Thrifty.keeps`), and the strengths grow only as the allowances are used
  up (`Thrifty.pay_ge`).
* **`HelpsWithin.promise`**: the rule of `SafeAgents/Rules/HierProposal.lean` with allowances. For
  **any number of choices**, until the end of the play long-term power falls on average by at most
  its allowance, what the overseer cannot prevent rises by at most its allowance, and the chance of
  harm is at most the least possible one plus its allowance.
* `HelpsWithin.held_le_near`: the same with a model that is only roughly right.

*Without an account* a robot can count its choices, and use the strength `b i` at the `i`-th one.
Then there is a promise for any number of choices if the sum of `1/b i` is finite
(`counted_promise`), and only then: `Trial/Rules/HierAccountNeeded.lean`.

*What the robot expects of itself.* The levels `L(s)`, `Q(s,a)` and `M(s)` depend on what the robot
will do later. Here they are computed for a given behaviour `p`, for example for what it would do
without accounts. They are not those of the behaviour with accounts: this would be an equation,
since what is left later depends on the present lottery. The promises speak about the end of the
play, and there the levels do not depend on `p` any more. `Trial/Rules/HierPlan.lean` takes a
default plan for `p`, and then no condition on the situations is needed.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

variable {H A Ar ι J : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-! ### Soft limits with an account for each limit -/

section Soft

variable [Fintype J]

/-- **The robot chooses softly, and the strength of each limit is `K j` divided by what is left of
its allowance.**

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`: the hierarchy of models
* `[Fintype J]`: finitely many limits
* `w`: what speaks for an action apart from the limits; it may depend on the accounts
* `y`: what an action costs, for each limit, the accounts and the situation
* `K`: the constant from which the strength of each limit is made
* `q`: the behaviour, for each content of the accounts

The result is a condition on the behaviour, for accounts none of which is empty. -/
def Thrifty (w : (J → ℝ) → Sit ι St → Ar → ℝ) (y : J → (J → ℝ) → Sit ι St → Ar → ℝ) (K : J → ℝ)
    (q : (J → ℝ) → Sit ι St → Ar → ℝ) : Prop :=
  ∀ m s, (∀ j, 0 < m j) → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList ∧
    ∀ a ∈ N.base.menuAt s, q m s a = Real.exp (w m s a - ∑ j, K j / m j * y j m s a) /
      ∑ c ∈ N.base.menuAt s, Real.exp (w m s c - ∑ j, K j / m j * y j m s c)

/-- **Each choice is paid from the accounts**: what it takes on average over the robot's action.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`: the hierarchy of models
* `y`: what an action costs, for each limit, the accounts and the situation
* `q`: the behaviour, for each content of the accounts

The result is the accounts after the choice; they do not depend on the action that the robot draws.
-/
def pay (y : J → (J → ℝ) → Sit ι St → Ar → ℝ) (q : (J → ℝ) → Sit ι St → Ar → ℝ) :
    (J → ℝ) → Sit ι St → Ar → J → ℝ :=
  fun m s _ j => m j - meanAct (N.base.menuAt s) (q m s) (y j m s)

variable {N} {w : (J → ℝ) → Sit ι St → Ar → ℝ} {y : J → (J → ℝ) → Sit ι St → Ar → ℝ} {K : J → ℝ}
  {q q' : (J → ℝ) → Sit ι St → Ar → ℝ}

/-- Two such behaviours agree wherever the robot chooses and no account is empty.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`, `[Fintype J]`, `w`, `y`, `K`, `q`: as in `Thrifty`
* `q'`, `h'`: another behaviour of this kind
* `h`: the robot chooses softly, with the strengths `K j` divided by what is left
* `m`, `hm`: what is in each account, a positive number
* `s`: the situation (implicit)
* `hs`: the robot chooses there

The result is an equation. -/
theorem Thrifty.same (h : N.Thrifty w y K q) (h' : N.Thrifty w y K q') {m : J → ℝ}
    (hm : ∀ j, 0 < m j) {s : Sit ι St} (hs : N.Moves s) : q' m s = q m s :=
  lawsOn_ext (h' m s hm hs).1 (h m s hm hs).1 fun a ha =>
    ((h' m s hm hs).2 a (Finset.mem_toList.1 ha)).trans
      ((h m s hm hs).2 a (Finset.mem_toList.1 ha)).symm

/-- There is such a behaviour.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`, `[Fintype J]`, `w`, `y`, `K`: as in `Thrifty`
* `hN`: the hierarchy is well formed: every step leads to a lower rank

The result is the existence of such a behaviour. -/
theorem exists_thrifty (hN : N.Ok) (w : (J → ℝ) → Sit ι St → Ar → ℝ)
    (y : J → (J → ℝ) → Sit ι St → Ar → ℝ) (K : J → ℝ) : ∃ q, N.Thrifty w y K q := by
  refine ⟨fun m s a => (boltz (N.base.menuAt s).toList
    fun a => w m s a - ∑ j, K j / m j * y j m s a).toFinsupp a, fun m s _ hs => ⟨boltz_mem
      (fun h => absurd (Finset.toList_eq_nil.1 h)
        (Finset.nonempty_iff_ne_empty.1 (hN.menu s hs.1 hs.2))) (Finset.nodup_toList _) _,
      fun a ha => ?_⟩⟩
  exact (boltz_apply (Finset.nodup_toList _) _ (Finset.mem_toList.2 ha)).trans
    (congrArg _ (Finset.sum_map_toList _ _))

/-- **One choice takes at most the part `C/K j` of what is left**, where `C` is a budget.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`, `[Fintype J]`, `w`, `y`, `K`, `q`: as in `Thrifty`
* `h`: the robot chooses softly, with the strengths `K j` divided by what is left
* `hK`, `hj`: no constant `K j` is negative, and the one of the limit in question is positive
* `m`, `hm`: what is in each account, a positive number
* `s`: the situation (implicit)
* `hs`: the robot chooses there
* `hy`: no action has a negative cost
* `a`, `ha`, `h0`: an action of the menu that costs nothing
* `U`, `hU`: no other action is worth more than `U` above it
* `n`, `hn`: a bound on the number of actions
* `C`, `hC`: a budget of one choice for `U` and `n`
* `j`: one of the limits (implicit)

The result is a bound on the mean cost of one choice. -/
theorem Thrifty.charge_le (h : N.Thrifty w y K q) (hK : ∀ j, 0 ≤ K j) {m : J → ℝ}
    (hm : ∀ j, 0 < m j) {s : Sit ι St} (hs : N.Moves s)
    (hy : ∀ j, ∀ a ∈ N.base.menuAt s, 0 ≤ y j m s a) {a : Ar} (ha : a ∈ N.base.menuAt s)
    (h0 : ∀ j, y j m s a = 0) {U : ℝ} (hU : ∀ c ∈ N.base.menuAt s, w m s c - w m s a ≤ U) {n : ℕ}
    (hn : (N.base.menuAt s).card ≤ n) {C : ℝ} (hC : IsBudget U n C) {j : J} (hj : 0 < K j) :
    meanAct (N.base.menuAt s) (q m s) (y j m s) ≤ m j * (C / K j) := by
  classical
  have e : ∀ x, w m s x - ∑ j', K j' / m j' * y j' m s x =
      w m s x - ∑ j' ∈ univ.erase j, K j' / m j' * y j' m s x - K j / m j * y j m s x := fun x => by
    rw [← Finset.add_sum_erase univ (fun j' => K j' / m j' * y j' m s x) (mem_univ j)]
    ring
  refine (hC.charge_le (w := fun x => w m s x -
    ∑ j' ∈ univ.erase j, K j' / m j' * y j' m s x) (div_pos hj (hm j)) (fun x hx => ?_) ha (h0 j).le
      (fun x hx => ?_) hn).trans (le_of_eq ?_)
  · rw [(h m s hm hs).2 x hx, e x]
    exact congrArg _ (sum_congr rfl fun c _ => by rw [e c])
  · have h1 : 0 ≤ ∑ j' ∈ univ.erase j, K j' / m j' * y j' m s x :=
      sum_nonneg fun j' _ => mul_nonneg (div_nonneg (hK j') (hm j').le) (hy j' x hx)
    have h2 : ∑ j' ∈ univ.erase j, K j' / m j' * y j' m s a = 0 :=
      sum_eq_zero fun j' _ => by rw [h0, mul_zero]
    simp only [h2]
    linarith [hU x hx]
  · rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]

/-- **An account cannot shrink faster**: after one choice at least the part `1 − C/K j` is left. So
the strength of a limit grows in one choice at most by the factor `1/(1 − C/K j)`.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`, `[Fintype J]`, `w`, `y`, `K`, `q`: as in `Thrifty`
* `h`: the robot chooses softly, with the strengths `K j` divided by what is left
* `hK`, `hj`: no constant `K j` is negative, and the one of the limit in question is positive
* `m`, `hm`: what is in each account, a positive number
* `s`: the situation (implicit)
* `hs`: the robot chooses there
* `hy`: no action has a negative cost
* `a`, `ha`, `h0`: an action of the menu that costs nothing
* `U`, `hU`: no other action is worth more than `U` above it
* `n`, `hn`: a bound on the number of actions
* `C`, `hC`: a budget of one choice for `U` and `n`
* `j`: one of the limits (implicit)
* `x`: the action taken; what is paid does not depend on it

The result is a bound from below on what is left. -/
theorem Thrifty.pay_ge (h : N.Thrifty w y K q) (hK : ∀ j, 0 ≤ K j) {m : J → ℝ}
    (hm : ∀ j, 0 < m j) {s : Sit ι St} (hs : N.Moves s)
    (hy : ∀ j, ∀ a ∈ N.base.menuAt s, 0 ≤ y j m s a) {a : Ar} (ha : a ∈ N.base.menuAt s)
    (h0 : ∀ j, y j m s a = 0) {U : ℝ} (hU : ∀ c ∈ N.base.menuAt s, w m s c - w m s a ≤ U) {n : ℕ}
    (hn : (N.base.menuAt s).card ≤ n) {C : ℝ} (hC : IsBudget U n C) {j : J} (hj : 0 < K j)
    (x : Ar) : m j * (1 - C / K j) ≤ N.pay y q m s x j := by
  have h1 := h.charge_le hK hm hs hy ha h0 hU hn hC hj
  show _ ≤ m j - meanAct (N.base.menuAt s) (q m s) (y j m s)
  linarith

/-- What is asked of the situations in which the robot chooses: some action takes nothing from any
account, no other action is better by more than `U`, and there are at most `n` actions.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`: the hierarchy of models
* `w`: what speaks for an action apart from the limits; it may depend on the accounts
* `y`: what an action costs, for each limit, the accounts and the situation
* `U`, `n`: what another action can be worth more; the bound on the number of actions

The result is a condition on the situations. -/
def HasWay (N : OpenHier H A Ar ι St) (w : (J → ℝ) → Sit ι St → Ar → ℝ)
    (y : J → (J → ℝ) → Sit ι St → Ar → ℝ) (U : ℝ) (n : ℕ) : Prop :=
  ∀ m s, (∀ j, 0 < m j) → N.Moves s → (∀ j, ∀ a ∈ N.base.menuAt s, 0 ≤ y j m s a) ∧
    (N.base.menuAt s).card ≤ n ∧
      ∃ a ∈ N.base.menuAt s, (∀ j, y j m s a = 0) ∧ ∀ c ∈ N.base.menuAt s, w m s c - w m s a ≤ U

/-- **The accounts are kept**, if each `K j` is greater than a budget `C` of one choice.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `[Fintype J]`: finitely many limits
* `w`: what speaks for an action apart from the limits; it may depend on the accounts (implicit)
* `y`: what an action costs, for each limit, the accounts and the situation (implicit)
* `K`: the constant from which the strength of each limit is made (implicit)
* `q`: the behaviour, for each content of the accounts (implicit)
* `h`: the robot chooses softly, with the strengths `K j` divided by what is left
* `U`: what another action can be worth more (implicit)
* `n`: a bound on the number of actions (implicit)
* `C`, `hC`: a budget of one choice for `U` and `n`
* `hK`: each constant is greater than `C`
* `hw`: in every situation some action takes nothing from any account
* `j`: one of the limits

The result is that the account of each limit is kept. -/
theorem Thrifty.keeps (h : N.Thrifty w y K q) {U : ℝ} {n : ℕ} {C : ℝ} (hC : IsBudget U n C)
    (hK : ∀ j, C < K j) (hw : N.HasWay w y U n) (j : J) :
    N.KeepsAccount (N.pay y q) q (fun m => ∀ j, 0 < m j) (y j) fun m => m j where
  laws m s hm hs := (h m s hm hs).1
  stays m s hm hs a ha _ i := by
    obtain ⟨hy, hn, c, hc, h0, h1⟩ := hw m s hm hs
    have hK0 : ∀ j, 0 < K j := fun j => hC.1.trans_lt (hK j)
    have h2 := h.charge_le (fun j => (hK0 j).le) hm hs hy hc h0 h1 hn hC (hK0 i)
    have h3 : m i * (C / K i) < m i * 1 :=
      mul_lt_mul_of_pos_left ((div_lt_one (hK0 i)).2 (hK i)) (hm i)
    show 0 < m i - meanAct (N.base.menuAt s) (q m s) (y i m s)
    linarith
  nonneg m hm := (hm j).le
  pays m s hm hs := by
    have h1 := meanAct_lin (N.base.menuAt s) (q m s) (y j m s) (fun _ => 1) 1
      (m j - meanAct (N.base.menuAt s) (q m s) (y j m s))
    rw [meanAct_const (h m s hm hs).1] at h1
    refine le_of_eq ((congrArg _ (funext fun a => ?_)).trans (h1.trans (by ring)))
    show y j m s a + (m j - meanAct (N.base.menuAt s) (q m s) (y j m s)) = _
    ring

end Soft

variable {N}

/-! ### Strengths that grow with the number of choices -/

/-- **The robot counts its choices**, and the strength of a limit at the `i`-th choice is `b i`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `w`: what speaks for an action at the `i`-th choice apart from the limit (implicit)
* `y`: what an action costs at the `i`-th choice (implicit)
* `b`, `hb`: the strength of the limit at the `i`-th choice, a positive number
* `q`, `hq`: the behaviour: at the `i`-th choice a soft choice with the strength `b i`
* `U`: what another action can be worth more (implicit)
* `n`: a bound on the number of actions (implicit)
* `hw`: there are at most `n` actions, and some action costs nothing and is at most `U` behind any
  other one
* `C`, `hC`: a budget of one choice for `U` and `n`
* `left`, `h0`, `h1`: the allowance that is left before the `i`-th choice: never negative, and
  enough for this choice and all later ones

The result is that the account of each limit is kept. -/
theorem counted_keeps {w : ℕ → Sit ι St → Ar → ℝ} {y : ℕ → Sit ι St → Ar → ℝ} {b : ℕ → ℝ}
    (hb : ∀ i, 0 < b i) {q : ℕ → Sit ι St → Ar → ℝ}
    (hq : ∀ i s, N.Moves s → q i s ∈ lawsOn (N.base.menuAt s).toList ∧
      ∀ a ∈ N.base.menuAt s, q i s a = Real.exp (w i s a - b i * y i s a) /
        ∑ c ∈ N.base.menuAt s, Real.exp (w i s c - b i * y i s c)) {U : ℝ} {n : ℕ}
    (hw : ∀ i s, N.Moves s → (N.base.menuAt s).card ≤ n ∧ ∃ a ∈ N.base.menuAt s, y i s a = 0 ∧
      ∀ c ∈ N.base.menuAt s, w i s c - w i s a ≤ U) {C : ℝ} (hC : IsBudget U n C) {left : ℕ → ℝ}
    (h0 : ∀ i, 0 ≤ left i) (h1 : ∀ i, C / b i + left (i + 1) ≤ left i) :
    N.KeepsAccount (fun i _ _ => i + 1) q (fun _ => True) y left where
  laws i s _ hs := (hq i s hs).1
  stays _ _ _ _ _ _ _ := trivial
  nonneg i _ := h0 i
  pays i s _ hs := by
    obtain ⟨hn, a, ha, ha0, hU⟩ := hw i s hs
    have h2 := hC.charge_le (hb i) (hq i s hs).2 ha ha0.le hU hn
    have h3 := meanAct_lin (N.base.menuAt s) (q i s) (y i s) (fun _ => 1) 1 (left (i + 1))
    rw [meanAct_const (hq i s hs).1] at h3
    refine (le_of_eq ((congrArg _ (funext fun a => ?_)).trans h3)).trans ?_
    · ring
    · have h4 : meanAct (N.base.menuAt s) (q i s) (y i s) ≤ C / b i := h2
      linarith [h1 i]

/-- **If the sum of `1/b i` is finite, there is a promise for any number of choices.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `w`: what speaks for an action at the `i`-th choice apart from the limit (implicit)
* `y`: what an action costs at the `i`-th choice (implicit)
* `b`, `hb`: the strength of the limit at the `i`-th choice, a positive number
* `hs`: the sum of `1/b i` is finite
* `q`, `hq`: the behaviour: at the `i`-th choice a soft choice with the strength `b i`
* `U`: what another action can be worth more (implicit)
* `n`: a bound on the number of actions (implicit)
* `hw`: there are at most `n` actions, and some action costs nothing and is at most `U` behind any
  other one
* `C`, `hC`: a budget of one choice for `U` and `n`
* `f`: the number of the situations that is watched (implicit)
* `e`, `h0`: the number that is read at the end of the play; there it is at most `f`
* `h1`: at a hand-over `f` does not rise on average
* `h2`: in one move `f` rises on average by at most what the action costs
* `s`: the situation

The result is a bound on the mean of `e` at the end of the play that does not contain the number of
choices. -/
theorem counted_promise (hN : N.Ok) (hS : N.Sound) {w : ℕ → Sit ι St → Ar → ℝ}
    {y : ℕ → Sit ι St → Ar → ℝ} {b : ℕ → ℝ} (hb : ∀ i, 0 < b i)
    (hs : Summable fun i => (b i)⁻¹) {q : ℕ → Sit ι St → Ar → ℝ}
    (hq : ∀ i s, N.Moves s → q i s ∈ lawsOn (N.base.menuAt s).toList ∧
      ∀ a ∈ N.base.menuAt s, q i s a = Real.exp (w i s a - b i * y i s a) /
        ∑ c ∈ N.base.menuAt s, Real.exp (w i s c - b i * y i s c)) {U : ℝ} {n : ℕ}
    (hw : ∀ i s, N.Moves s → (N.base.menuAt s).card ≤ n ∧
      ∃ a ∈ N.base.menuAt s, y i s a = 0 ∧ ∀ c ∈ N.base.menuAt s, w i s c - w i s a ≤ U) {C : ℝ}
    (hC : IsBudget U n C)
    {f : Sit ι St → ℝ} {e : Sit ι St → ℝ}
    (h0 : ∀ s, N.base.hand s = none → N.base.atEdge s = true → e s ≤ f s)
    (h1 : ∀ s μ, N.base.hand s = some μ → Meas.expect μ f ≤ f s)
    (h2 : ∀ i s, N.Moves s → ∀ a ∈ N.base.menuAt s, N.after f s a ≤ f s + y i s a)
    (s : Sit ι St) :
    N.endMem (fun i _ _ => i + 1) q e s 0 ≤ f s + C * ∑' i, (b i)⁻¹ := by
  have h3 := (counted_keeps hb hq hw hC (left := fun i => C * ∑' k, (b (k + i))⁻¹)
    (fun i => mul_nonneg hC.1 (tsum_nonneg fun k => (inv_pos.2 (hb _)).le)) fun i => by
      have h4 := ((summable_nat_add_iff i).2 hs).tsum_eq_zero_add
      simp only [zero_add] at h4
      rw [h4, mul_add, div_eq_mul_inv]
      refine le_of_eq (congrArg (fun z => C * (b i)⁻¹ + C * z)
        (tsum_congr fun k => ?_))
      rw [show k + (i + 1) = k + 1 + i by ring]).endMem_le hN hS (f := fun s _ => f s)
        (fun s _ _ => h0 s) (fun s _ μ _ => h1 s μ) (fun s i _ hs a ha => h2 i s hs a ha) s 0
          trivial
  simpa using h3

end OpenHier

/-! ### The rule that helps within limits, with allowances -/

/-- The three limits of the rule. -/
inductive Limit
  /-- the limit on the long-term power of the humans -/
  | power
  /-- the limit on what the overseer cannot prevent -/
  | steer
  /-- the limit on the chance of harm -/
  | harm
  deriving DecidableEq

/-- There are three limits. -/
instance : Fintype Limit where
  elems := {.power, .steer, .harm}
  complete j := by cases j <;> decide

namespace HierProposal

variable {B Γ Θ : Type} (D : HierProposal H A Ar B Γ Θ ι St) [Fintype H]

/-- **The number that a limit protects from rising.**

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`: the data of the rule
* `[Fintype H]`: finitely many players
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `p`: the behaviour for which the levels are computed

The result is a number for each limit and each situation. -/
noncomputable def held (κ : ℕ) (ε : ℝ) (p : Sit ι St → Ar → ℝ) : Limit → Sit ι St → ℝ
  | .power => fun s => -D.hier.L p s
  | .steer => D.unprevented κ ε p
  | .harm => D.leastHarm

/-- **What an action takes from the allowance of a limit.**

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`: the data of the rule
* `[Fintype H]`: finitely many players
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `p`: the behaviour for which the levels are computed

The result is a number for each limit, each situation and each action. -/
noncomputable def toll (κ : ℕ) (ε : ℝ) (p : Sit ι St → Ar → ℝ) : Limit → Sit ι St → Ar → ℝ
  | .power => fun s a => max 0 (D.hier.L p s - D.hier.Q p s a)
  | .steer => fun s a => max 0 (D.unpreventedAfter κ ε p s a - D.unprevented κ ε p s)
  | .harm => D.harmLeast p

omit [Fintype H] in
/-- **What speaks for an action apart from the limits**: assistance, and the present goal.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`: the data of the rule
* `α`: the weight of the assistance, at least 0
* `g`: the strength of the wish that the present goal is met, at least 0
* `p`: the behaviour for which the levels are computed
* `s`: the situation
* `a`: an action of the menu

The result is a number for each action. -/
noncomputable def wish (α g : ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  α * D.assist p s a - g * max 0 (D.enough s - D.reach p s a)

/-- **The rule with allowances instead of strengths.**

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`: the data of the rule
* `[Fintype H]`: finitely many players
* `α`: the weight of the assistance, at least 0
* `g`: the strength of the wish that the present goal is met, at least 0
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `p`: the behaviour for which the levels are computed
* `K`: the constant from which the strength of each limit is made
* `q`: the behaviour, for each content of the accounts

The result is a condition on the behaviour. -/
def HelpsWithin (α g : ℝ) (κ : ℕ) (ε : ℝ) (p : Sit ι St → Ar → ℝ) (K : Limit → ℝ)
    (q : (Limit → ℝ) → Sit ι St → Ar → ℝ) : Prop :=
  D.hier.Thrifty (fun _ => D.wish α g p) (fun j _ => D.toll κ ε p j) K q

variable {D} {κ : ℕ} {ε : ℝ} {p : Sit ι St → Ar → ℝ}

/-- In one choice a protected number rises by at most the toll of the action.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`, `[Fintype H]`, `κ`, `ε`, `p`: as in `held`
* `[Nonempty H]`: there is a player
* `hD`: the laws of the data
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the exponent for the time is positive
* `hp`: the behaviour for which the levels are computed
* `j`: the limit
* `s`: the situation (implicit)
* `hs`: the robot chooses there
* `a`, `ha`: an action of the menu

The result is a bound on the mean over one move. -/
theorem after_held_le [Nonempty H] (hD : D.Ok) (hS : D.hier.Sound) (hη : 0 < D.hier.par.η)
    (hp : D.hier.Laws p) (j : Limit) {s : Sit ι St} (hs : D.hier.Moves s) {a : Ar}
    (ha : a ∈ D.hier.base.menuAt s) :
    D.hier.after (D.held κ ε p j) s a ≤ D.held κ ε p j s + D.toll κ ε p j s a := by
  cases j with
  | power =>
    show D.hier.after (fun s => -D.hier.L p s) s a ≤ -D.hier.L p s +
      max 0 (D.hier.L p s - D.hier.Q p s a)
    rw [OpenHier.after_neg]
    linarith [OpenHier.Q_le_after hD.hier hS hη hp hs ha,
      le_max_right 0 (D.hier.L p s - D.hier.Q p s a)]
  | steer =>
    show D.unpreventedAfter κ ε p s a ≤ D.unprevented κ ε p s +
      max 0 (D.unpreventedAfter κ ε p s a - D.unprevented κ ε p s)
    linarith [le_max_right 0 (D.unpreventedAfter κ ε p s a - D.unprevented κ ε p s)]
  | harm =>
    show D.hier.after D.leastHarm s a ≤ D.leastHarm s + (D.hier.after D.leastHarm s a -
      D.leastHarm s)
    linarith

/-- At a hand-over between models a protected number does not rise on average.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`, `[Fintype H]`, `κ`, `ε`, `p`: as in `held`
* `[Nonempty H]`: there is a player
* `hD`: the laws of the data
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the exponent for the time is positive
* `hp`: the behaviour for which the levels are computed
* `hand`: no hand-over raises on average what the overseer cannot prevent
* `j`: the limit
* `s`: the situation (implicit)
* `μ`, `hμ`: a hand-over between models, and its law

The result is a bound on the mean over the hand-over. -/
theorem held_hand_le [Nonempty H] (hD : D.Ok) (hS : D.hier.Sound) (hη : 0 < D.hier.par.η)
    (hp : D.hier.Laws p) (hand : ∀ s μ, D.hier.base.hand s = some μ →
      Meas.expect μ (D.unprevented κ ε p) ≤ D.unprevented κ ε p s) (j : Limit) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : D.hier.base.hand s = some μ) :
    Meas.expect μ (D.held κ ε p j) ≤ D.held κ ε p j s := by
  cases j with
  | power =>
    have h1 := Meas.expect_smul_fun μ (-1 : ℝ) (D.hier.L p)
    simp only [smul_eq_mul, neg_one_mul] at h1
    show Meas.expect μ (fun s => -D.hier.L p s) ≤ -D.hier.L p s
    rw [h1]
    exact neg_le_neg (OpenHier.L_hand_le hD.hier hS hη hp s μ hμ)
  | steer => exact hand s μ hμ
  | harm => exact (leastHarm_hand hD hμ).ge

/-- An action that breaks no limit takes nothing from any allowance.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`: the data of the rule (implicit)
* `[Fintype H]`: finitely many players
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `p`: the behaviour for which the levels are computed (implicit)
* `[Nonempty H]`: there is a player
* `hD`: the laws of the data
* `α`, `hα`: the weight of the assistance, at least 0
* `g`, `hg`: the strength of the wish that the present goal is met, at least 0
* `U`: what another action can be worth more, at least 0 (implicit)
* `n`: a bound on the number of actions (implicit)
* `hw`: in every situation some action keeps everything

The result is the condition `HasWay` for the rule. -/
theorem hasWay [Nonempty H] (hD : D.Ok) {α g : ℝ} (hα : 0 ≤ α) (hg : 0 ≤ g) {U : ℝ} {n : ℕ}
    (hw : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε D.harmLeast D.hier.L (D.unprevented κ ε) p U n
      s a) :
    D.hier.HasWay (fun _ => D.wish α g p) (fun j _ => D.toll κ ε p j) (α * U) n := by
  intro _ s _ hs
  obtain ⟨a, h⟩ := hw s hs
  refine ⟨fun j c hc => ?_, h.card, a, h.mem, fun j => ?_, fun c hc => ?_⟩
  · cases j with
    | power => exact le_max_left _ _
    | steer => exact le_max_left _ _
    | harm => exact harmLeast_nonneg hD p hs hc
  · cases j with
    | power => exact max_eq_left (sub_nonpos.2 h.power)
    | steer => exact max_eq_left (sub_nonpos.2 h.steer)
    | harm => exact le_antisymm h.harm (harmLeast_nonneg hD p hs h.mem)
  · have h1 := mul_le_mul_of_nonneg_left (h.assist c hc) hα
    have h2 := mul_nonneg hg (le_max_left 0 (D.enough s - D.reach p s c))
    have h3 : max 0 (D.enough s - D.reach p s a) = 0 := max_eq_left (sub_nonpos.2 h.goal)
    show α * D.assist p s c - g * max 0 (D.enough s - D.reach p s c) -
      (α * D.assist p s a - g * max 0 (D.enough s - D.reach p s a)) ≤ α * U
    rw [h3]
    linarith

variable {α g : ℝ} {K : Limit → ℝ} {q : (Limit → ℝ) → Sit ι St → Ar → ℝ} {U : ℝ} {n : ℕ}

/-- **For any number of choices**: at the end of the play each protected number has risen on average
by at most its allowance.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`: the data of the rule (implicit)
* `[Fintype H]`: finitely many players
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `p`, `hp`: the behaviour for which the levels are computed
* `α`, `hα`: the weight of the assistance, at least 0
* `g`, `hg`: the strength of the wish that the present goal is met, at least 0
* `K`: the constant from which the strength of each limit is made (implicit)
* `q`: the behaviour, for each content of the accounts (implicit)
* `U`: what another action can be worth more (implicit)
* `n`: a bound on the number of actions (implicit)
* `[Nonempty H]`: there is a player
* `h`: the robot follows the rule with allowances
* `hD`: the laws of the data
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the exponent for the time is positive
* `C`, `hC`: a budget of one choice for `α * U` and `n`
* `hK`: each constant is greater than `C`
* `hw`: in every situation some action keeps everything
* `hand`: no hand-over raises on average what the overseer cannot prevent
* `j`: the limit
* `s`: the situation
* `m`, `hm`: what is in each account, a positive number

The result is a bound that does not contain the number of choices. -/
theorem HelpsWithin.held_le [Nonempty H] (h : D.HelpsWithin α g κ ε p K q) (hD : D.Ok)
    (hS : D.hier.Sound) (hη : 0 < D.hier.par.η) (hp : D.hier.Laws p) (hα : 0 ≤ α) (hg : 0 ≤ g)
    {C : ℝ} (hC : IsBudget (α * U) n C) (hK : ∀ j, C < K j)
    (hw : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε D.harmLeast D.hier.L (D.unprevented κ ε) p U n
      s a) (hand : ∀ s μ, D.hier.base.hand s = some μ →
        Meas.expect μ (D.unprevented κ ε p) ≤ D.unprevented κ ε p s) (j : Limit) (s : Sit ι St)
    {m : Limit → ℝ} (hm : ∀ j, 0 < m j) :
    D.hier.endMem (D.hier.pay (fun j _ => D.toll κ ε p j) q) q (D.held κ ε p j) s m ≤
      D.held κ ε p j s + m j :=
  (OpenHier.Thrifty.keeps h hC hK (hasWay hD hα hg hw) j).endMem_le hD.hier hS
    (f := fun s _ => D.held κ ε p j s) (fun _ _ _ _ _ => le_rfl)
    (fun _ _ _ _ hμ => held_hand_le hD hS hη hp hand j hμ)
    (fun _ _ _ hs _ ha => after_held_le hD hS hη hp j hs ha) s m hm

/-- **The promises of the rule with allowances.**

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`: the data of the rule (implicit)
* `[Fintype H]`: finitely many players
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `p`, `hp`: the behaviour for which the levels are computed
* `α`, `hα`: the weight of the assistance, at least 0
* `g`, `hg`: the strength of the wish that the present goal is met, at least 0
* `K`: the constant from which the strength of each limit is made (implicit)
* `q`: the behaviour, for each content of the accounts (implicit)
* `U`: what another action can be worth more (implicit)
* `n`: a bound on the number of actions (implicit)
* `[Nonempty H]`: there is a player
* `h`: the robot follows the rule with allowances
* `hD`: the laws of the data
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the exponent for the time is positive
* `C`, `hC`: a budget of one choice for `α * U` and `n`
* `hK`: each constant is greater than `C`
* `hw`: in every situation some action keeps everything
* `hand`: no hand-over raises on average what the overseer cannot prevent
* `s`: the situation
* `m`, `hm`: what is in each account, a positive number

The result has three parts: long-term power, what the overseer cannot prevent, and the chance of
harm. -/
theorem HelpsWithin.promise [Nonempty H] (h : D.HelpsWithin α g κ ε p K q) (hD : D.Ok)
    (hS : D.hier.Sound) (hη : 0 < D.hier.par.η) (hp : D.hier.Laws p) (hα : 0 ≤ α) (hg : 0 ≤ g)
    {C : ℝ} (hC : IsBudget (α * U) n C) (hK : ∀ j, C < K j)
    (hw : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε D.harmLeast D.hier.L (D.unprevented κ ε) p U n
      s a) (hand : ∀ s μ, D.hier.base.hand s = some μ →
        Meas.expect μ (D.unprevented κ ε p) ≤ D.unprevented κ ε p s) (s : Sit ι St)
    {m : Limit → ℝ} (hm : ∀ j, 0 < m j) :
    D.hier.L p s - m .power ≤
        D.hier.endMem (D.hier.pay (fun j _ => D.toll κ ε p j) q) q (D.hier.L p) s m ∧
      D.hier.endMem (D.hier.pay (fun j _ => D.toll κ ε p j) q) q (D.unprevented κ ε p) s m ≤
          D.unprevented κ ε p s + m .steer ∧
        D.hier.endMem (D.hier.pay (fun j _ => D.toll κ ε p j) q) q D.harmEnd s m ≤
          D.leastHarm s + m .harm := by
  have key := fun j => h.held_le hD hS hη hp hα hg hC hK hw hand j s hm
  refine ⟨?_, key .steer, ?_⟩
  · have h1 := key .power
    have h2 := OpenHier.endMem_neg (up := D.hier.pay (fun j _ => D.toll κ ε p j) q) (q := q)
      hD.hier (D.hier.L p) s m
    have h3 : D.hier.endMem (D.hier.pay (fun j _ => D.toll κ ε p j) q) q
      (fun s => -D.hier.L p s) s m ≤ -D.hier.L p s + m .power := h1
    linarith
  · exact (OpenHier.Thrifty.keeps h hC hK (hasWay hD hα hg hw) .harm).endMem_le
      hD.hier hS (f := fun s _ => D.leastHarm s)
      (fun s _ _ hs he => (leastHarm_ended (OpenHier.ended_iff.2 ⟨hs, he⟩)).ge)
      (fun _ _ _ _ hμ => (leastHarm_hand hD hμ).ge)
      (fun _ _ _ hs _ ha => after_held_le (κ := κ) (ε := ε) hD hS hη hp .harm hs ha) s m hm

/-- **The same with a model that is only roughly right**: a chance `δ` that is misplaced in each
step adds at most `δ` times the range of the protected number for each step.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, their actions, the robot's actions, the
  names of the models, the states of each model, and the parts of a proposal: tasks of an overseer,
  present goals, types of the principal (implicit)
* `D`: the data of the rule (implicit)
* `[Fintype H]`: finitely many players
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent (implicit)
* `p`, `hp`: the behaviour for which the levels are computed
* `α`, `hα`: the weight of the assistance, at least 0
* `g`, `hg`: the strength of the wish that the present goal is met, at least 0
* `K`: the constant from which the strength of each limit is made (implicit)
* `q`: the behaviour, for each content of the accounts (implicit)
* `U`: what another action can be worth more (implicit)
* `n`: a bound on the number of actions (implicit)
* `[Nonempty H]`: there is a player
* `h`: the robot follows the rule with allowances
* `hD`: the laws of the data
* `hS`: the signs of the metric, and all chances are probabilities
* `hη`: the exponent for the time is positive
* `C`, `hC`: a budget of one choice for `α * U` and `n`
* `hK`: each constant is greater than `C`
* `hw`: in every situation some action keeps everything
* `hand`: no hand-over raises on average what the overseer cannot prevent
* `N'`: the world, a hierarchy with the same situations and menus as the model (implicit)
* `hN'`, `hS'`: the world is well formed, and its chances are probabilities
* `hf`: the world has the same situations, menus and ends as the model
* `δ`, `hδ`: the chance that the model misplaces in one step
* `hn`: in each step the model misplaces at most the chance `δ`
* `j`: the limit
* `lo`, `R`: the least value of the number, and its range (implicit)
* `hR`: the number stays in this range
* `s`: the situation
* `m`, `hm`: what is in each account, a positive number

The result is a bound that contains the rank of the start, which is at least the number of steps to
come. -/
theorem HelpsWithin.held_le_near [Nonempty H] (h : D.HelpsWithin α g κ ε p K q) (hD : D.Ok)
    (hS : D.hier.Sound) (hη : 0 < D.hier.par.η) (hp : D.hier.Laws p) (hα : 0 ≤ α) (hg : 0 ≤ g)
    {C : ℝ} (hC : IsBudget (α * U) n C) (hK : ∀ j, C < K j)
    (hw : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε D.harmLeast D.hier.L (D.unprevented κ ε) p U n
      s a) (hand : ∀ s μ, D.hier.base.hand s = some μ →
        Meas.expect μ (D.unprevented κ ε p) ≤ D.unprevented κ ε p s) {N' : OpenHier H A Ar ι St}
    (hN' : N'.Ok) (hS' : N'.Sound) (hf : SameFrame D.hier N') {δ : ℝ} (hδ : 0 ≤ δ)
    (hn : N'.asWorld.Near D.hier δ) (j : Limit) {lo R : ℝ}
    (hR : ∀ s, lo ≤ D.held κ ε p j s ∧ D.held κ ε p j s ≤ lo + R) (s : Sit ι St) {m : Limit → ℝ}
    (hm : ∀ j, 0 < m j) :
    N'.endMem (D.hier.pay (fun j _ => D.toll κ ε p j) q) q (D.held κ ε p j) s m ≤
      D.held κ ε p j s + N'.base.rank s * (δ * R) + m j :=
  (OpenHier.Thrifty.keeps h hC hK (hasWay hD hα hg hw) j).endMem_le_near hS hN' hS'
    hf hδ hn hR (fun _ _ _ => le_rfl) (fun _ _ hμ => held_hand_le hD hS hη hp hand j hμ)
    (fun _ _ _ hs _ ha => after_held_le hD hS hη hp j hs ha) s m hm

end HierProposal

end SafeAgents
