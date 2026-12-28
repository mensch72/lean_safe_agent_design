import Trial.Rules.RoughWorld
import Trial.Rules.VersionsHiddenHier

/-!
# A robot with a memory, and an account that it keeps there

On a hierarchy of models a behaviour of the robot reads the present situation. Here it also reads a
memory: anything, for example a number, that the robot updates after each of its choices, from the
situation and the action. The memory is no part of the model, and nobody else reads it.

* `endMem`: the mean of a number at the end of a play in which the robot has a memory.
  `endMem_plain`: without use of the memory this is `endMean`.
* **`KeepsAccount`**: some number `left` of the memory is an *account* for a charge on the robot's
  actions. It is never negative, and at each choice the charge and what is left afterwards are on
  average over the robot's action at most what was left before.
* **`KeepsAccount.endMem_le`**: let `f` be a number of the situations that rises in one choice by at
  most the charge, and not at a hand-over between models. Then at the end of the play `f` has risen
  on average by at most what was in the account at the start, **however many choices the play has**.
* **`KeepsAccount.endMem_le_near`**: the same if the model is only roughly right: a chance `δ` that
  is misplaced in each step adds at most `δ` times the range of `f` for each step.
* **`KeepsAccount.play_le`**: the same whatever people do, if the charge is a bound on the rise of
  `f` for everything that they may do. What they do may depend on all that has happened (`memory`:
  what the robot remembers after a past).

`Trial/Rules/HierAccount.lean`, `HierAccountDegree.lean` and `HierPlan.lean` use this for a robot
that helps within limits.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

variable {H A Ar ι M : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-- **The mean of a number at the end, for a robot with a memory.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models
* `up`: how the memory changes after a choice, given the situation and the action
* `q`: the behaviour of the robot, for each content of the memory
* `e`: the number that is read at the end of the play

The result is the mean, for each situation and each content of the memory at the start. -/
noncomputable def endMem (up : M → Sit ι St → Ar → M) (q : M → Sit ι St → Ar → ℝ)
    (e : Sit ι St → ℝ) : Sit ι St → M → ℝ :=
  rankFix N.base.rank (fun s v m => match N.base.hand s with
    | some μ => Meas.expect μ fun s' => if N.base.rank s' < N.base.rank s then v s' m else 0
    | none => if N.base.atEdge s then e s else meanAct (N.base.menuAt s) (q m s) fun a =>
        N.after (fun s' => if N.base.rank s' < N.base.rank s then v s' (up m s a) else 0) s a)
    fun _ _ => 0

variable {N} {up : M → Sit ι St → Ar → M} {q : M → Sit ι St → Ar → ℝ}

/-- The recursion for the mean at the end.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `e`: as in `endMem`
* `s`: the situation
* `m`: the content of the memory

The result is an equation. -/
theorem endMem_eq (e : Sit ι St → ℝ) (s : Sit ι St) (m : M) :
    N.endMem up q e s m = match N.base.hand s with
      | some μ => Meas.expect μ fun s' =>
          if N.base.rank s' < N.base.rank s then N.endMem up q e s' m else 0
      | none => if N.base.atEdge s then e s else meanAct (N.base.menuAt s) (q m s) fun a =>
          N.after (fun s' => if N.base.rank s' < N.base.rank s then
            N.endMem up q e s' (up m s a) else 0) s a := by
  refine congrFun (rankFix_eq (fun s v v' h => funext fun m => ?_) _ s) m
  have h1 : ∀ m', (fun s' => if N.base.rank s' < N.base.rank s then v s' m' else 0) =
      fun s' => if N.base.rank s' < N.base.rank s then v' s' m' else 0 :=
    fun m' => funext fun s' => by
    split_ifs with hs'
    · rw [h s' hs']
    · rfl
  simp only [h1]

/-- At the edge of the hierarchy the play has ended.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `e`: as in `endMem`
* `s`: the situation (implicit)
* `hs`: no model hands over there
* `he`: the play ends there
* `m`: the content of the memory

The result is an equation. -/
theorem endMem_edge (e : Sit ι St → ℝ) {s : Sit ι St} (hs : N.base.hand s = none)
    (he : N.base.atEdge s = true) (m : M) : N.endMem up q e s m = e s := by
  rw [endMem_eq, hs]
  simp only [he, ite_true]

/-- At a hand-over between models the memory stays.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `e`: as in `endMem`
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `s`: the situation (implicit)
* `μ`, `hμ`: a hand-over between models, and its law
* `m`: the content of the memory

The result is an equation. -/
theorem endMem_hand (hN : N.Ok) (e : Sit ι St → ℝ) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) (m : M) :
    N.endMem up q e s m = Meas.expect μ fun s' => N.endMem up q e s' m := by
  rw [endMem_eq, hμ]
  exact Meas.expect_congr fun s' hs' => ite_eq_left (hN.hand s μ hμ s' hs')

/-- Where the robot chooses, it updates its memory with the action that it takes.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `e`: as in `endMem`
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `s`: the situation (implicit)
* `hs`: the robot chooses there
* `m`: the content of the memory

The result is an equation. -/
theorem endMem_move (hN : N.Ok) (e : Sit ι St → ℝ) {s : Sit ι St} (hs : N.Moves s) (m : M) :
    N.endMem up q e s m = meanAct (N.base.menuAt s) (q m s) fun a =>
      N.after (fun s' => N.endMem up q e s' (up m s a)) s a := by
  rw [endMem_eq, hs.1]
  simp only [hs.2, Bool.false_eq_true, ite_false]
  exact Finset.sum_congr rfl fun a ha => congrArg (q m s a * ·)
    (mean_congr (leads_move hN hs ha) fun _ s' h => ite_eq_left h)

/-- A robot that does not use its memory.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a choice, given the situation and the action (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `e`: the number that is read at the end of the play
* `p`: a behaviour that does not read the memory
* `s`: the situation
* `m`: the content of the memory

The result is an equation. -/
theorem endMem_plain (hN : N.Ok) (e : Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    ∀ m : M, N.endMem up (fun _ => p) e s m = N.endMean e p s := by
  refine hier_induction hN (T := fun s => ∀ m : M, N.endMem up (fun _ => p) e s m = N.endMean e p s)
    (fun s μ hμ ih m => ?_) (fun s hs he m => ?_) (fun s hs ih m => ?_) s
  · rw [endMem_hand hN e hμ m]
    unfold endMean
    rw [back_hand hN _ _ p hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs' m
  · rw [endMem_edge e hs he m]
    unfold endMean
    exact (back_edge _ _ p hs he).symm
  · rw [endMem_move hN e hs m, endMean_move hN e p hs]
    exact Finset.sum_congr rfl fun a ha => congrArg (p s a * ·)
      (mean_congr (leads_move hN hs ha) fun _ s' h => ih s' h _)

/-- The mean of the negative of a number.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `hN`, `e`, `s`, `m`: as in `endMem_plain`
* `q`: the behaviour of the robot, for each content of the memory (implicit)

The result is an equation. -/
theorem endMem_neg (hN : N.Ok) (e : Sit ι St → ℝ) (s : Sit ι St) :
    ∀ m : M, N.endMem up q (fun s => -e s) s m = -N.endMem up q e s m := by
  refine hier_induction hN
    (T := fun s => ∀ m : M, N.endMem up q (fun s => -e s) s m = -N.endMem up q e s m)
    (fun s μ hμ ih m => ?_) (fun s hs he m => ?_) (fun s hs ih m => ?_) s
  · rw [endMem_hand hN _ hμ m, endMem_hand hN e hμ m]
    have h1 := Meas.expect_smul_fun μ (-1 : ℝ) fun s' => N.endMem up q e s' m
    simp only [smul_eq_mul, neg_one_mul] at h1
    exact (Meas.expect_congr fun s' hs' => ih s' hs' m).trans h1
  · rw [endMem_edge _ hs he m, endMem_edge e hs he m]
  · rw [endMem_move hN _ hs m, endMem_move hN e hs m]
    refine (Finset.sum_congr rfl fun a ha => ?_).trans (Finset.sum_neg_distrib _)
    rw [← mul_neg, ← after_neg]
    exact congrArg (q m s a * ·)
      (mean_congr (leads_move hN hs ha) fun _ s' h => ih s' h _)

/-! ### Accounts -/

/-- **The robot keeps an account** for a charge on its actions.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models
* `up`: how the memory changes after a choice, given the situation and the action
* `q`: the behaviour of the robot, for each content of the memory
* `I`: which contents of the memory are admissible, for example accounts that are not empty
* `y`: what an action costs, for a content of the memory and a situation
* `left`: what is left in the account, for each content of the memory

The result is a statement with four parts: probabilities on the menu; the memory stays admissible;
what is left is not negative; and the cost and what is left afterwards are on average at most what
was left before. -/
structure KeepsAccount (N : OpenHier H A Ar ι St) (up : M → Sit ι St → Ar → M)
    (q : M → Sit ι St → Ar → ℝ) (I : M → Prop) (y : M → Sit ι St → Ar → ℝ) (left : M → ℝ) :
    Prop where
  /-- the behaviour gives probabilities on the menu -/
  laws : ∀ m s, I m → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList
  /-- the memory stays among the good ones, whatever action the robot takes -/
  stays : ∀ m s, I m → N.Moves s → ∀ a ∈ N.base.menuAt s, q m s a ≠ 0 → I (up m s a)
  /-- the account is never overdrawn -/
  nonneg : ∀ m, I m → 0 ≤ left m
  /-- on average the charge is paid from the account -/
  pays : ∀ m s, I m → N.Moves s →
    meanAct (N.base.menuAt s) (q m s) (fun a => y m s a + left (up m s a)) ≤ left m

/-- An account that is kept for some costs is kept for smaller ones.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, the contents of the memory, the states of each model (implicit)
* `N`, `up`, `q`: the hierarchy of models, how the memory changes, the behaviour (implicit)
* `I`: which contents of the memory are allowed (implicit)
* `y`, `y'`: the two costs (implicit)
* `left`: what is left in the account (implicit)
* `h`: the account is kept for the costs `y`
* `hy`: no action of a menu costs more by `y'` than by `y`

The result is that the account is kept for the costs `y'`. -/
theorem KeepsAccount.mono {I : M → Prop} {y y' : M → Sit ι St → Ar → ℝ} {left : M → ℝ}
    (h : N.KeepsAccount up q I y left)
    (hy : ∀ m s, I m → N.Moves s → ∀ a ∈ N.base.menuAt s, y' m s a ≤ y m s a) :
    N.KeepsAccount up q I y' left where
  laws := h.laws
  stays := h.stays
  nonneg := h.nonneg
  pays m s hm hs := (Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
    (add_le_add_left (hy m s hm hs a ha) _) ((h.laws m s hm hs).1 a)).trans (h.pays m s hm hs)

/-- **Accounts add up**: if each of several accounts is kept for its own costs, the sum of what is
left is an account for the sum of the costs.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, the contents of the memory, the states of each model (implicit)
* `N`, `up`, `q`: the hierarchy of models, how the memory changes, the behaviour (implicit)
* `I`: which contents of the memory are allowed (implicit)
* `X`: the names of the accounts (implicit)
* `S`, `hS`: the accounts that are added, at least one
* `y`, `left`: the costs and what is left, for each account (implicit)
* `h`: each account is kept

The result is that the sum is kept. -/
theorem KeepsAccount.sum {I : M → Prop} {X : Type} {S : Finset X} (hS : S.Nonempty)
    {y : X → M → Sit ι St → Ar → ℝ} {left : X → M → ℝ}
    (h : ∀ x ∈ S, N.KeepsAccount up q I (y x) (left x)) :
    N.KeepsAccount up q I (fun m s a => ∑ x ∈ S, y x m s a) fun m => ∑ x ∈ S, left x m := by
  obtain ⟨x0, h0⟩ := hS
  refine ⟨(h x0 h0).laws, (h x0 h0).stays, fun m hm => Finset.sum_nonneg fun x hx =>
    (h x hx).nonneg m hm, fun m s hm hs => ?_⟩
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun x hx => (h x hx).pays m s hm hs)
  unfold meanAct
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]

/-- **What an account promises.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a choice, given the situation and the action (implicit)
* `q`: the behaviour of the robot, for each content of the memory (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `I`: which contents of the memory are admissible, for example accounts that are not empty
  (implicit)
* `y`: what an action costs, for a content of the memory and a situation (implicit)
* `left`: what is left in the account, for each content of the memory (implicit)
* `h`: the account is kept
* `f`: the number of the situations that is watched; it may depend on the memory (implicit)
* `e`: the number that is read at the end of the play (implicit)
* `h0`: at the end of the play the number `e` is at most `f`
* `h1`: at a hand-over `f` does not rise on average
* `h2`: in one move `f` rises on average by at most what the action costs
* `s`: the situation
* `m`: the content of the memory

The result is a bound for each admissible memory at the start. -/
theorem KeepsAccount.endMem_le (hN : N.Ok) (hS : N.Sound) {I : M → Prop}
    {y : M → Sit ι St → Ar → ℝ} {left : M → ℝ} (h : N.KeepsAccount up q I y left)
    {f : Sit ι St → M → ℝ} {e : Sit ι St → ℝ}
    (h0 : ∀ s m, I m → N.base.hand s = none → N.base.atEdge s = true → e s ≤ f s m)
    (h1 : ∀ s m μ, I m → N.base.hand s = some μ → Meas.expect μ (fun s' => f s' m) ≤ f s m)
    (h2 : ∀ s m, I m → N.Moves s → ∀ a ∈ N.base.menuAt s,
      N.after (fun s' => f s' (up m s a)) s a ≤ f s m + y m s a) (s : Sit ι St) :
    ∀ m, I m → N.endMem up q e s m ≤ f s m + left m := by
  refine hier_induction hN (T := fun s => ∀ m, I m → N.endMem up q e s m ≤ f s m + left m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m hm => ?_) (fun s hs ih m hm => ?_) s
  · rw [endMem_hand hN e hμ m]
    refine (Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' m hm).trans ?_
    rw [Meas.expect_add_fun, compound_expect_const, (hS.handed s μ hμ).2, mul_one]
    linarith [h1 s m μ hm hμ]
  · rw [endMem_edge e hs he m]
    linarith [h0 s m hm hs he, h.nonneg m hm]
  · have hq := h.laws m s hm hs
    have h3 : N.endMem up q e s m ≤ meanAct (N.base.menuAt s) (q m s)
        fun a => 1 * (y m s a + left (up m s a)) + 1 * f s m := by
      rw [endMem_move hN e hs m]
      refine Finset.sum_le_sum fun a ha => ?_
      by_cases h4 : q m s a = 0
      · rw [h4, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (hq.1 a)
        have h5 := after_mono hS hs ha (f := fun s' => N.endMem up q e s' (up m s a))
          (g := fun s' => 1 * f s' (up m s a) + left (up m s a) * 1) fun ix up' e' m' hm' => by
            subst e'
            rw [one_mul, mul_one]
            exact ih _ (hN.act ix.1 ix.2 up' hs.1 hs.2 a ha m' hm') _ (h.stays m _ hm hs a ha h4)
        rw [after_lin (fun s' => f s' (up m s a)) (fun _ => 1), after_const hS hs ha] at h5
        linarith [h2 s m hm hs a ha]
    rw [meanAct_lin, meanAct_const hq, one_mul, one_mul] at h3
    linarith [h.pays m s hm hs]

/-- Two ways to take a mean that differ by at most `δ` for numbers between 0 and 1.

* `X`: the possible results (implicit)
* `Φ`, `Φ'`: two ways to take a mean (implicit)
* `δ`, `h`: they differ by at most `δ` for numbers between 0 and 1
* `h1`, `h2`: both respect scale and shift, as means do
* `f`, `lo`, `R`, `hR`, `hf`: a number that lies between `lo` and `lo + R`

The result is a bound on the second mean. -/
theorem mean_le_of_near {X : Type} {Φ Φ' : (X → ℝ) → ℝ} {δ : ℝ}
    (h1 : ∀ (f : X → ℝ) (c d : ℝ), Φ (fun x => c * f x + d) = c * Φ f + d)
    (h2 : ∀ (f : X → ℝ) (c d : ℝ), Φ' (fun x => c * f x + d) = c * Φ' f + d)
    (h : ∀ f : X → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) → |Φ' f - Φ f| ≤ δ) {f : X → ℝ} {lo R : ℝ}
    (hR : 0 ≤ R) (hf : ∀ x, lo ≤ f x ∧ f x ≤ lo + R) : Φ' f ≤ Φ f + δ * R := by
  obtain h0 | h0 := hR.eq_or_lt
  · have h3 : f = fun x => 0 * f x + lo := funext fun x => by linarith [(hf x).1, (hf x).2]
    have h4 : Φ f = lo := by
      refine (congrArg Φ h3).trans ((h1 f 0 lo).trans ?_)
      rw [zero_mul, zero_add]
    have h5 : Φ' f = lo := by
      refine (congrArg Φ' h3).trans ((h2 f 0 lo).trans ?_)
      rw [zero_mul, zero_add]
    rw [h4, h5, ← h0, mul_zero, add_zero]
  · have h3 := h (fun x => R⁻¹ * f x + -(R⁻¹ * lo)) fun x => by
      have h4 := mul_le_mul_of_nonneg_left (hf x).1 (inv_nonneg.2 hR)
      have h5 := mul_le_mul_of_nonneg_left (hf x).2 (inv_nonneg.2 hR)
      rw [mul_add, inv_mul_cancel₀ h0.ne'] at h5
      exact ⟨by linarith, by linarith⟩
    rw [h1, h2] at h3
    have h4 : R⁻¹ * (Φ' f - Φ f) ≤ δ := by linarith [le_abs_self (R⁻¹ * Φ' f + -(R⁻¹ * lo) -
      (R⁻¹ * Φ f + -(R⁻¹ * lo)))]
    have h5 := mul_le_mul_of_nonneg_left h4 hR
    rw [← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul] at h5
    linarith

/-- **The same with a model that is only roughly right.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a choice, given the situation and the action (implicit)
* `q`: the behaviour of the robot, for each content of the memory (implicit)
* `N'`: the world, a hierarchy with the same situations and menus as the model (implicit)
* `hS`: the signs of the metric, and all chances are probabilities
* `hN'`, `hS'`: the world is well formed, and its chances are probabilities
* `hf`: the world has the same situations, menus and ends as the model
* `δ`, `hδ`: the chance that the model misplaces in one step
* `hn`: in each step the model misplaces at most the chance `δ`
* `I`: which contents of the memory are admissible, for example accounts that are not empty
  (implicit)
* `y`: what an action costs, for a content of the memory and a situation (implicit)
* `left`: what is left in the account, for each content of the memory (implicit)
* `h`: the account is kept
* `f`: the number of the situations that is watched (implicit)
* `e`: the number that is read at the end of the play (implicit)
* `lo`, `R`: the least value of the number, and its range (implicit)
* `hR`: the number stays in this range
* `h0`: at the end of the play the number `e` is at most `f`
* `h1`: at a hand-over `f` does not rise on average
* `h2`: in one move `f` rises on average by at most what the action costs
* `s`: the situation
* `m`: the content of the memory
* `hm`: the memory is admissible at the start

The result is a bound that contains the rank of the start, which is at least the number of steps to
come. -/
theorem KeepsAccount.endMem_le_near {N' : OpenHier H A Ar ι St} (hS : N.Sound) (hN' : N'.Ok)
    (hS' : N'.Sound) (hf : SameFrame N N') {δ : ℝ} (hδ : 0 ≤ δ) (hn : N'.asWorld.Near N δ)
    {I : M → Prop} {y : M → Sit ι St → Ar → ℝ} {left : M → ℝ} (h : N.KeepsAccount up q I y left)
    {f : Sit ι St → ℝ} {e : Sit ι St → ℝ} {lo R : ℝ} (hR : ∀ s, lo ≤ f s ∧ f s ≤ lo + R)
    (h0 : ∀ s, N.base.hand s = none → N.base.atEdge s = true → e s ≤ f s)
    (h1 : ∀ s μ, N.base.hand s = some μ → Meas.expect μ f ≤ f s)
    (h2 : ∀ s m, I m → N.Moves s → ∀ a ∈ N.base.menuAt s, N.after f s a ≤ f s + y m s a)
    (s : Sit ι St) (m : M) (hm : I m) :
    N'.endMem up q e s m ≤ f s + N'.base.rank s * (δ * R) + left m := by
  have hR0 : 0 ≤ R := by linarith [(hR s).1, (hR s).2]
  have hc : 0 ≤ δ * R := mul_nonneg hδ hR0
  have mv : ∀ s, N'.Moves s → N.Moves s := fun s hs =>
    ⟨(hf.hand_none s).2 hs.1, (hf.atEdge s).symm.trans hs.2⟩
  have hk : N'.KeepsAccount up q I y left :=
    { laws := fun m s hm hs => hf.menuAt s ▸ h.laws m s hm (mv s hs)
      stays := fun m s hm hs a ha => h.stays m s hm (mv s hs) a (hf.menuAt s ▸ ha)
      nonneg := h.nonneg
      pays := fun m s hm hs => hf.menuAt s ▸ h.pays m s hm (mv s hs) }
  -- one step costs at most `δ R`, and the rank falls
  have key : ∀ (μ : Meas ℝ (Sit ι St)) (s : Sit ι St), Meas.IsProb μ →
      (∀ s' ∈ μ.support, N'.base.rank s' < N'.base.rank s) → ∀ x, Meas.expect μ f ≤ x + δ * R →
        Meas.expect μ (fun s' => f s' + N'.base.rank s' * (δ * R)) ≤
          x + N'.base.rank s * (δ * R) := fun μ s hμ hr x hx => by
    have h3 : Meas.expect μ (fun s' => f s' + N'.base.rank s' * (δ * R)) ≤
        Meas.expect μ fun s' => f s' + (N'.base.rank s - 1) * (δ * R) :=
      Meas.expect_mono hμ.1 fun s' hs' => by
        have h4 : (N'.base.rank s' : ℝ) + 1 ≤ N'.base.rank s := by exact_mod_cast hr s' hs'
        have h5 := mul_le_mul_of_nonneg_right h4 hc
        linarith
    refine h3.trans ?_
    rw [Meas.expect_add_fun, compound_expect_const, hμ.2, mul_one]
    linarith
  refine hk.endMem_le hN' hS' (f := fun s _ => f s + N'.base.rank s * (δ * R))
    (fun s m _ hs he => ?_) (fun s m μ' _ hμ' => ?_) (fun s m hm hs a ha => ?_) s m hm
  · have h3 : (0 : ℝ) ≤ N'.base.rank s * (δ * R) := mul_nonneg (Nat.cast_nonneg _) hc
    linarith [h0 s ((hf.hand_none s).2 hs) ((hf.atEdge s).symm.trans he)]
  · obtain ⟨μ, hμ⟩ : ∃ μ, N.base.hand s = some μ := by
      cases h3 : N.base.hand s with
      | some μ => exact ⟨μ, rfl⟩
      | none => exact absurd ((hf.hand_none s).1 h3) (by rw [hμ']; exact Option.some_ne_none _)
    refine key μ' s (hS'.handed s μ' hμ') (hN'.hand s μ' hμ') _ ?_
    have h3 := mean_le_of_near (Φ := Meas.expect μ) (Φ' := Meas.expect μ') (δ := δ)
      (fun f c d => by
        have h4 := Meas.expect_smul_fun μ c f
        simp only [smul_eq_mul] at h4
        rw [Meas.expect_add_fun, compound_expect_const, (hS.handed s μ hμ).2, mul_one, h4])
      (fun f c d => by
        have h4 := Meas.expect_smul_fun μ' c f
        simp only [smul_eq_mul] at h4
        rw [Meas.expect_add_fun, compound_expect_const, (hS'.handed s μ' hμ').2, mul_one, h4])
      (fun g hg => by
        have h4 := hn.hand [] s μ hμ g hg
        rwa [asWorld_hand [] hμ'] at h4) hR0 hR
    linarith [h1 s μ hμ]
  · have hs0 := mv s hs
    have ha0 : a ∈ N.base.menuAt s := hf.menuAt s ▸ ha
    have h3 := mean_le_of_near (Φ := fun g => N.after g s a) (Φ' := fun g => N'.after g s a)
      (δ := δ)
      (fun f c d => by
        have h4 := after_lin (N := N) f (fun _ => 1) c d s a
        simp only [mul_one] at h4
        rw [h4, after_const hS hs0 ha0, mul_one])
      (fun f c d => by
        have h4 := after_lin (N := N') f (fun _ => 1) c d s a
        simp only [mul_one] at h4
        rw [h4, after_const hS' hs ha, mul_one])
      (fun g hg => by
        have h4 := hn.move [] s hs0 a ha0 g hg
        rwa [expect_asWorld] at h4) hR0 hR
    obtain ⟨h5, h6⟩ := (asWorld_runs hN' hS' hf).move [] s hs0 a ha0
    have h7 := key _ s h5 h6 (f s + y m s a) (by
      rw [expect_asWorld]
      linarith [h2 s m hm hs0 a ha0])
    rw [expect_asWorld] at h7
    linarith

/-! ### Whatever people do -/

variable {C : Type} {R : Reactions ι St Ar C} {ν : HierPeople ι St Ar C}

/-- **The memory after a past**: it is updated at each choice of the robot, and stays at a hand-over
between models.

* `Ar`, `ι`, `M`, `St`: the robot's actions, the names of the models, what the memory can hold, the
  states of each model (implicit)
* `C`: what people can do in one move (implicit)
* `up`: how the memory changes after a choice, given the situation and the action
* `m`: the content of the memory

The result is the content of the memory after the past; the newest event stands first in the list.
-/
def memory (up : M → Sit ι St → Ar → M) (m : M) :
    List (Sit ι St × Option (Ar × C × ℝ)) → M
  | [] => m
  | (_, none) :: past => memory up m past
  | (s, some x) :: past => up (memory up m past) s x.1

/-- **What an account promises, whatever people do.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a choice, given the situation and the action (implicit)
* `q`: the behaviour of the robot, for each content of the memory (implicit)
* `C`: what people can do in one move (implicit)
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `ν`, `hν`: what people really do: anything that they may do, and it may depend on all that has
  happened
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `hR`: the laws of what people may do are probabilities, and lead on
* `I`: which contents of the memory are admissible, for example accounts that are not empty
  (implicit)
* `y`: what an action costs, for a content of the memory and a situation (implicit)
* `left`: what is left in the account, for each content of the memory (implicit)
* `h`: the account is kept
* `f`: the number of the situations that is watched; it may depend on the memory (implicit)
* `e`: the number that is read at the end of the play, for example 1 for a harm and 0 else
  (implicit)
* `h0`: at the end of the play the number `e` is at most `f`
* `h1`: at a hand-over `f` does not rise on average
* `h2`: whatever people do in one move, `f` rises on average by at most what the action costs
* `m₀`: the memory at the start
* `s`: the situation
* `past`: what has happened before; the memory after it has to be admissible

The result is a bound for each past after which the memory is admissible. -/
theorem KeepsAccount.play_le (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hν : R.Within N ν)
    {I : M → Prop} {y : M → Sit ι St → Ar → ℝ} {left : M → ℝ} (h : N.KeepsAccount up q I y left)
    {f : Sit ι St → M → ℝ} {e : Sit ι St → ℝ}
    (h0 : ∀ s m, I m → N.base.hand s = none → N.base.atEdge s = true → e s ≤ f s m)
    (h1 : ∀ s m μ, I m → N.base.hand s = some μ → Meas.expect μ (fun s' => f s' m) ≤ f s m)
    (h2 : ∀ s m, I m → N.Moves s → ∀ a ∈ N.base.menuAt s, ∀ c ∈ R.may s,
      R.after (fun s' => f s' (up m s a)) s a c ≤ f s m + y m s a) (m₀ : M) (s : Sit ι St) :
    ∀ past, I (memory up m₀ past) →
      N.playPast R ν (fun past => q (memory up m₀ past)) e s past ≤
        f s (memory up m₀ past) + left (memory up m₀ past) := by
  refine hier_induction hN (T := fun s => ∀ past, I (memory up m₀ past) →
    N.playPast R ν (fun past => q (memory up m₀ past)) e s past ≤
      f s (memory up m₀ past) + left (memory up m₀ past))
    (fun s μ hμ ih past hm => ?_) (fun s hs he past hm => ?_) (fun s hs ih past hm => ?_) s
  · rw [playPast_eq]
    simp only [hμ]
    refine (Meas.expect_mono (hS.handed s μ hμ).1 (g := fun s' =>
      f s' (memory up m₀ past) + left (memory up m₀ past)) fun s' hs' => ?_).trans ?_
    · rw [ite_eq_left (hN.hand s μ hμ s' hs')]
      exact ih s' hs' ((s, none) :: past) hm
    · rw [Meas.expect_add_fun, compound_expect_const, (hS.handed s μ hμ).2, mul_one]
      linarith [h1 s _ μ hm hμ]
  · rw [playPast_eq]
    simp only [hs, he, ite_true]
    linarith [h0 s _ hm hs he, h.nonneg _ hm]
  · rw [playPast_eq]
    simp only [hs.1, hs.2, Bool.false_eq_true, ite_false]
    generalize hm' : memory up m₀ past = m at hm ⊢
    have hq := h.laws m s hm hs
    refine (Finset.sum_le_sum (g := fun a =>
      q m s a * (1 * (y m s a + left (up m s a)) + 1 * f s m)) fun a ha => ?_).trans ?_
    · by_cases h4 : q m s a = 0
      · rw [h4, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (hq.1 a)
        have hp := hν past s hs a ha
        refine (Meas.expect_mono hp.1.1 (g := fun _ => f s m + y m s a + left (up m s a))
          fun c hc => ?_).trans (le_of_eq ?_)
        · have h5 := Reactions.mean_mono hR hs ha (hp.2 c hc)
            (f := fun d s' => if N.base.rank s' < N.base.rank s then
              N.playPast R ν (fun past => q (memory up m₀ past)) e s' ((s, some (a, c, d)) :: past)
                else 0)
            (g := fun _ s' => f s' (up m s a) + left (up m s a)) fun d s' h' => by
              rw [ite_eq_left h']
              have h6 := ih s' h' ((s, some (a, c, d)) :: past)
              rw [show memory up m₀ ((s, some (a, c, d)) :: past) = up m s a from
                congrArg (fun z => up z s a) hm'] at h6
              exact h6 (h.stays m s hm hs a ha h4)
          refine h5.trans ?_
          have h7 := h2 s m hm hs a ha c (hp.2 c hc)
          match s, hs, ha, hp, h7 with
          | [], hs, _, _, _ => exact absurd hs.2 (by simp [atEdge])
          | ix :: up', hs, ha, hp, h7 =>
            show Meas.expect (R.law ix.1 ix.2 a c) (fun z =>
              f ((⟨ix.1, z.2⟩ : Σ i, St i) :: up') (up m (ix :: up') a) +
                left (up m (ix :: up') a)) ≤ _
            rw [Meas.expect_add_fun, compound_expect_const,
              (hR.prob ix up' hs a ha c (hp.2 c hc)).2, mul_one]
            have h8 : Meas.expect (R.law ix.1 ix.2 a c) (fun z =>
              f ((⟨ix.1, z.2⟩ : Σ i, St i) :: up') (up m (ix :: up') a)) ≤ _ := h7
            linarith
        · rw [compound_expect_const, hp.1.2, mul_one]
          ring
    · have h3 := meanAct_lin (N.base.menuAt s) (q m s) (fun a => y m s a + left (up m s a))
        (fun _ => f s m) 1 1
      rw [meanAct_const hq] at h3
      refine (le_of_eq h3).trans ?_
      linarith [h.pays m s hm hs]

end OpenHier

end SafeAgents
