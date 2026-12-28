import Trial.Rules.HierDoing

/-!
# Many plays one after the other, with accounts that are carried over

A robot that keeps an account of what its choices cost promises something for one play, however many
choices the play has (`Trial/Rules/HierMemory.lean`). Here one play follows another, for example one
day after the other, and the robot takes what is left in the account over to the next play. The
promise then holds for all plays together: it does not grow with their number.

* `OpenHier.lastMean`: the mean, at the end of a play, of a number that reads the last situation and
  what the memory holds then. **`OpenHier.KeepsAccount.last_le`**: what is left in an account at the
  end of a play can still be used afterwards, and what was used can not.
* `Series`: a series of plays. `Series.count` is the mean number of harms in the next `n` plays, and
  `Series.never` the chance that none happens.
* **`Series.Fine.count_le`**, **`Series.Fine.planned_le`**: the mean number of harms is at most the
  sum of what default plans would bring, plus what is put into the account between the plays, plus
  what is in the account at the start.
* **`Series.Fine.happens_le`**: the chance that a harm happens at all is at most the mean number of
  harms. So with accounts it stays below the allowance as well.
* **`Series.plain`**: without a memory, that is for a rule with constant strengths, every play
  stands alone. The numbers of harms add up, and the chances that nothing happens multiply. So if
  every play has at least the same positive chance of a harm, a harm is certain in the long run.

The plays may differ from each other in every way; only the memory is the same.
`Trial/Power/RampYear.lean` is an example: two robots and the mornings of a year.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

variable {H A Ar ι M : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-- The mean, at the end of a play, of a number `e` that reads the last situation and what the
memory holds then. The robot follows `q`, which reads the memory, and the memory changes by `up`
with every choice.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models
* `up`: how the memory changes after a situation and an action
* `q`: the behaviour, which may read the memory
* `e`: a number for each situation and each content of the memory

The result is a number. -/
noncomputable def lastMean (up : M → Sit ι St → Ar → M) (q : M → Sit ι St → Ar → ℝ)
    (e : Sit ι St → M → ℝ) : Sit ι St → M → ℝ :=
  rankFix N.base.rank (fun s v m => match N.base.hand s with
    | some μ => Meas.expect μ fun s' => if N.base.rank s' < N.base.rank s then v s' m else 0
    | none => if N.base.atEdge s then e s m else meanAct (N.base.menuAt s) (q m s) fun a =>
        N.after (fun s' => if N.base.rank s' < N.base.rank s then v s' (up m s a) else 0) s a)
    fun _ _ => 0

variable {N} {up : M → Sit ι St → Ar → M} {q : M → Sit ι St → Ar → ℝ}

/-- The recursion that defines `OpenHier.lastMean`.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `e`: as in `lastMean`
* `s`: the situation
* `m`: the content of the memory now

The result is an equation. -/
theorem lastMean_eq (e : Sit ι St → M → ℝ) (s : Sit ι St) (m : M) :
    N.lastMean up q e s m = match N.base.hand s with
      | some μ => Meas.expect μ fun s' =>
          if N.base.rank s' < N.base.rank s then N.lastMean up q e s' m else 0
      | none => if N.base.atEdge s then e s m else meanAct (N.base.menuAt s) (q m s) fun a =>
          N.after (fun s' => if N.base.rank s' < N.base.rank s then
            N.lastMean up q e s' (up m s a) else 0) s a := by
  refine congrFun (rankFix_eq (fun s v v' h => funext fun m => ?_) _ s) m
  have h1 : ∀ m', (fun s' => if N.base.rank s' < N.base.rank s then v s' m' else 0) =
      fun s' => if N.base.rank s' < N.base.rank s then v' s' m' else 0 :=
    fun m' => funext fun s' => by
    split_ifs with hs'
    · rw [h s' hs']
    · rfl
  simp only [h1]

/-- At the end of a play the mean is the number itself.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `e`: as in `lastMean`
* `s`: the situation (implicit)
* `hs`, `he`: no other model takes over there, and the play has ended
* `m`: the content of the memory now

The result is an equation. -/
theorem lastMean_edge (e : Sit ι St → M → ℝ) {s : Sit ι St} (hs : N.base.hand s = none)
    (he : N.base.atEdge s = true) (m : M) : N.lastMean up q e s m = e s m := by
  rw [lastMean_eq, hs]
  simp only [he, ite_true]

/-- Where one model hands over to another, `OpenHier.lastMean` is the mean over the situations that
can come next.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `e`: as in `lastMean`
* `hN`: the hierarchy is lawful
* `s`: the situation (implicit)
* `μ`, `hμ`: the law of what comes next, where a model hands over
* `m`: the content of the memory now

The result is an equation. -/
theorem lastMean_hand (hN : N.Ok) (e : Sit ι St → M → ℝ) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) (m : M) :
    N.lastMean up q e s m = Meas.expect μ fun s' => N.lastMean up q e s' m := by
  rw [lastMean_eq, hμ]
  exact Meas.expect_congr fun s' hs' => ite_eq_left (hN.hand s μ hμ s' hs')

/-- Where the robot moves, `OpenHier.lastMean` is the mean over its actions, and the memory takes
the action in.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a situation and an action (implicit)
* `q`: the behaviour, which may read the memory (implicit)
* `hN`: the hierarchy is lawful
* `e`: a number for each situation and each content of the memory
* `s`, `hs`: a situation in which the robot moves
* `m`: the content of the memory now

The result is an equation. -/
theorem lastMean_move (hN : N.Ok) (e : Sit ι St → M → ℝ) {s : Sit ι St} (hs : N.Moves s) (m : M) :
    N.lastMean up q e s m = meanAct (N.base.menuAt s) (q m s) fun a =>
      N.after (fun s' => N.lastMean up q e s' (up m s a)) s a := by
  rw [lastMean_eq, hs.1]
  simp only [hs.2, Bool.false_eq_true, ite_false]
  exact Finset.sum_congr rfl fun a ha => congrArg (q m s a * ·)
    (mean_congr (leads_move hN hs ha) fun _ s' h => ite_eq_left h)

/-- If neither the behaviour nor the number reads the memory, `OpenHier.lastMean` is
`OpenHier.endMean`.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `hN`, `s`, `m`: as in `lastMean_move`
* `e`: a number for each situation
* `p`: a behaviour that does not read the memory

The result is an equation. -/
theorem lastMean_plain (hN : N.Ok) (e : Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St)
    (m : M) : N.lastMean up (fun _ => p) (fun s _ => e s) s m = N.endMean e p s :=
  endMem_plain hN e p s m

/-- A factor and a constant can be taken out of the mean over what follows an action, since the
chances add up to 1.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hS`: its laws are laws of chances
* `s`, `hs`: a situation in which the robot moves
* `a`, `ha`: an action on its menu
* `c`, `b`: the factor and the constant
* `f`: a number for each situation

The result is an equation. -/
theorem after_add_const (hS : N.Sound) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) (c : ℝ) (f : Sit ι St → ℝ) (b : ℝ) :
    N.after (fun s' => c * f s' + b) s a = c * N.after f s a + b := by
  have h1 := after_lin (N := N) f (fun _ => 1) c b s a
  rw [after_const hS hs ha, mul_one] at h1
  simpa only [mul_one] using h1

/-- A factor and a constant can be taken out of the mean at the end of a play.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a situation and an action (implicit)
* `q`: the behaviour, which may read the memory (implicit)
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `I`: which contents of the memory are admissible (implicit)
* `y`: what the robot pays for an action, for each content of the memory (implicit)
* `left`: what each content of the memory leaves in the account (implicit)
* `h`: the robot keeps the account
* `e`: a number for each situation and each content of the memory
* `c`, `b`: the factor and the constant
* `s`: the situation
* `m`: the content of the memory now

The result is an equation. -/
theorem KeepsAccount.lastMean_lin (hN : N.Ok) (hS : N.Sound) {I : M → Prop}
    {y : M → Sit ι St → Ar → ℝ} {left : M → ℝ} (h : N.KeepsAccount up q I y left)
    (e : Sit ι St → M → ℝ) (c b : ℝ) (s : Sit ι St) : ∀ m, I m →
      N.lastMean up q (fun s m => c * e s m + b) s m = c * N.lastMean up q e s m + b := by
  refine hier_induction hN (T := fun s => ∀ m, I m →
      N.lastMean up q (fun s m => c * e s m + b) s m = c * N.lastMean up q e s m + b)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m hm => ?_) (fun s hs ih m hm => ?_) s
  · rw [lastMean_hand hN _ hμ m, lastMean_hand hN e hμ m,
      Meas.expect_congr fun s' hs' => ih s' hs' m hm, Meas.expect_add_fun, compound_expect_const,
      (hS.handed s μ hμ).2, mul_one]
    exact congrArg (· + b) (Meas.expect_smul_fun μ c _)
  · rw [lastMean_edge _ hs he m, lastMean_edge e hs he m]
  · have hq := h.laws m s hm hs
    have h1 : c * meanAct (N.base.menuAt s) (q m s) (fun a =>
        N.after (fun s' => N.lastMean up q e s' (up m s a)) s a) + b =
        meanAct (N.base.menuAt s) (q m s) fun a =>
          c * N.after (fun s' => N.lastMean up q e s' (up m s a)) s a + b * 1 := by
      rw [meanAct_lin, meanAct_const hq, mul_one]
    rw [lastMean_move hN _ hs m, lastMean_move hN e hs m, h1]
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases h4 : q m s a = 0
    · rw [h4, zero_mul, zero_mul]
    · refine congrArg (q m s a * ·) ?_
      show N.after _ s a = c * N.after _ s a + b * 1
      rw [mul_one, ← after_add_const hS hs ha]
      exact mean_congr (leads_move hN hs ha) fun _ s' h5 =>
        ih s' h5 _ (h.stays m s hm hs a ha h4)

/-- A greater number at the end has a greater mean.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `hN`, `hS`, `I`, `y`, `left`, `h`, `e`, `s`, `m`: as in `lastMean_lin`
* `e'`: a second number of this kind (implicit)
* `h0`: at the end of a play the first one is not above the second one

The result is an inequality. -/
theorem KeepsAccount.lastMean_mono (hN : N.Ok) (hS : N.Sound) {I : M → Prop}
    {y : M → Sit ι St → Ar → ℝ} {left : M → ℝ} (h : N.KeepsAccount up q I y left)
    {e e' : Sit ι St → M → ℝ} (h0 : ∀ s m, I m → N.base.hand s = none → N.base.atEdge s = true →
      e s m ≤ e' s m) (s : Sit ι St) :
    ∀ m, I m → N.lastMean up q e s m ≤ N.lastMean up q e' s m := by
  refine hier_induction hN (T := fun s => ∀ m, I m → N.lastMean up q e s m ≤ N.lastMean up q e' s m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m hm => ?_) (fun s hs ih m hm => ?_) s
  · rw [lastMean_hand hN e hμ m, lastMean_hand hN e' hμ m]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' m hm
  · rw [lastMean_edge e hs he m, lastMean_edge e' hs he m]
    exact h0 s m hm hs he
  · rw [lastMean_move hN e hs m, lastMean_move hN e' hs m]
    refine Finset.sum_le_sum fun a ha => ?_
    by_cases h4 : q m s a = 0
    · rw [h4, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left (after_mono hS hs ha fun ix up' e₀ m' hm' => ?_)
        ((h.laws m s hm hs).1 a)
      subst e₀
      exact ih _ (hN.act ix.1 ix.2 up' hs.1 hs.2 a ha m' hm') _ (h.stays m _ hm hs a ha h4)

/-- **What is left in an account at the end of a play can still be used afterwards.** Let `f` say
how bad each situation is, so that an action makes it worse by at most what the robot pays for it.
If the number at the end is at most `f` plus what is left in the account then, its mean is at most
`f` plus what is in the account now.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a situation and an action (implicit)
* `q`: the behaviour, which may read the memory (implicit)
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `I`: which contents of the memory are admissible (implicit)
* `y`: what the robot pays for an action, for each content of the memory (implicit)
* `left`: what each content of the memory leaves in the account (implicit)
* `h`: the robot keeps the account
* `f`: how bad each situation is (implicit)
* `e`: a number for each situation and each content of the memory (implicit)
* `h0`: at the end of a play `e` is at most `f` plus what is left in the account
* `h1`: handing over makes nothing worse on average
* `h2`: an action makes the situation worse by at most what the robot pays for it
* `s`: the situation
* `m`: the content of the memory now

The result is an inequality. -/
theorem KeepsAccount.last_le (hN : N.Ok) (hS : N.Sound) {I : M → Prop}
    {y : M → Sit ι St → Ar → ℝ} {left : M → ℝ} (h : N.KeepsAccount up q I y left)
    {f : Sit ι St → ℝ} {e : Sit ι St → M → ℝ}
    (h0 : ∀ s m, I m → N.base.hand s = none → N.base.atEdge s = true → e s m ≤ f s + left m)
    (h1 : ∀ s μ, N.base.hand s = some μ → Meas.expect μ f ≤ f s)
    (h2 : ∀ s m, I m → N.Moves s → ∀ a ∈ N.base.menuAt s, N.after f s a ≤ f s + y m s a)
    (s : Sit ι St) : ∀ m, I m → N.lastMean up q e s m ≤ f s + left m := by
  refine hier_induction hN (T := fun s => ∀ m, I m → N.lastMean up q e s m ≤ f s + left m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m hm => ?_) (fun s hs ih m hm => ?_) s
  · rw [lastMean_hand hN e hμ m]
    refine (Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' m hm).trans ?_
    rw [Meas.expect_add_fun, compound_expect_const, (hS.handed s μ hμ).2, mul_one]
    linarith [h1 s μ hμ]
  · rw [lastMean_edge e hs he m]
    exact h0 s m hm hs he
  · have hq := h.laws m s hm hs
    have h3 : N.lastMean up q e s m ≤ meanAct (N.base.menuAt s) (q m s)
        fun a => 1 * (y m s a + left (up m s a)) + 1 * f s := by
      rw [lastMean_move hN e hs m]
      refine Finset.sum_le_sum fun a ha => ?_
      by_cases h4 : q m s a = 0
      · rw [h4, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (hq.1 a)
        have h5 := after_mono hS hs ha (f := fun s' => N.lastMean up q e s' (up m s a))
          (g := fun s' => 1 * f s' + left (up m s a) * 1) fun ix up' e' m' hm' => by
            subst e'
            rw [one_mul, mul_one]
            exact ih _ (hN.act ix.1 ix.2 up' hs.1 hs.2 a ha m' hm') _ (h.stays m _ hm hs a ha h4)
        rw [after_lin f (fun _ => 1), after_const hS hs ha] at h5
        linarith [h2 s m hm hs a ha]
    rw [meanAct_lin, meanAct_const hq, one_mul, one_mul] at h3
    linarith [h.pays m s hm hs]

end OpenHier

/-! ## The series -/

/-- **A series of plays** one after the other. Each has its own hierarchy of models, its own start
and its own harm. What the robot remembers at the end of one play it takes over to the next.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model

The result is a structure of data. -/
structure Series (H A Ar ι M : Type) (St : ι → Type) where
  /-- The hierarchy of models of the play with this number. -/
  play : ℕ → OpenHier H A Ar ι St
  /-- The situation in which the play starts. -/
  start : ℕ → Sit ι St
  /-- The harm: a number for each last situation of the play. -/
  harm : ℕ → Sit ι St → ℝ
  /-- How the memory changes when the robot has chosen. -/
  up : ℕ → M → Sit ι St → Ar → M
  /-- The behaviour of the robot in the play; it may read the memory. -/
  law : ℕ → M → Sit ι St → Ar → ℝ
  /-- What becomes of the memory between this play and the next one. -/
  fill : ℕ → M → M

namespace Series

variable (R : Series H A Ar ι M St)

/-- How many of the next `n` plays, from the play number `k` on, end with a harm, on average. If a
harm is a number between 0 and 1, it is the mean of the sum.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `R`: the series of plays
* the other arguments: the number `n` of plays, the number `k` of the first one, and the content of
  the memory at the start

The result is a number. -/
noncomputable def count : ℕ → ℕ → M → ℝ
  | 0, _, _ => 0
  | n + 1, k, m => (R.play k).lastMean (R.up k) (R.law k)
      (fun s m' => R.harm k s + count n (k + 1) (R.fill k m')) (R.start k) m

/-- How likely none of the next `n` plays, from the play number `k` on, ends with a harm.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `R`: the series of plays
* the other arguments: as in `count`

The result is a number. -/
noncomputable def never : ℕ → ℕ → M → ℝ
  | 0, _, _ => 1
  | n + 1, k, m => (R.play k).lastMean (R.up k) (R.law k)
      (fun s m' => (1 - R.harm k s) * never n (k + 1) (R.fill k m')) (R.start k) m

variable {R}

/-- **One account for all plays.** In every play the robot keeps the same account, and between two
plays at most the amount `φ k` is put in.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `R`: the series of plays
* `I`: which contents of the memory are admissible
* `y`: what the robot pays for an action, in each play and with each content of the memory
* `left`: what each content of the memory leaves in the account
* `φ`: what is put into the account at most after each play

The result is a structure of laws. -/
structure Fine (R : Series H A Ar ι M St) (I : M → Prop) (y : ℕ → M → Sit ι St → Ar → ℝ)
    (left : M → ℝ) (φ : ℕ → ℝ) : Prop where
  /-- Every play is a lawful hierarchy. -/
  ok : ∀ k, (R.play k).Ok
  /-- Its laws are laws of chances. -/
  sound : ∀ k, (R.play k).Sound
  /-- In every play the robot keeps the account. -/
  keeps : ∀ k, (R.play k).KeepsAccount (R.up k) (R.law k) I (y k) left
  /-- Between two plays the memory stays admissible. -/
  stays : ∀ k m, I m → I (R.fill k m)
  /-- Between two plays at most this much is put into the account. -/
  pays_in : ∀ k m, I m → left (R.fill k m) ≤ left m + φ k

variable {I : M → Prop} {y : ℕ → M → Sit ι St → Ar → ℝ} {left : M → ℝ} {φ : ℕ → ℝ}

/-- **What is in the account at the start is enough for all plays.** Let `f k` say how bad each
situation of the play `k` is, so that an action makes it worse by at most what the robot pays for
it. Then the mean number of harms is at most the sum of `f` at the starts, plus what is put in, plus
what is in the account at the start.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `R`: the series of plays (implicit)
* `I`: which contents of the memory are admissible (implicit)
* `y`: what the robot pays for an action, in each play and with each content of the memory
  (implicit)
* `left`: what each content of the memory leaves in the account (implicit)
* `φ`: what is put into the account at most after each play (implicit)
* `h`: the robot keeps one account for all plays
* `f`: how bad each situation of each play is (implicit)
* `h0`: at the end of a play the harm is at most this number
* `h1`: handing over makes nothing worse on average
* `h2`: an action makes the situation worse by at most what the robot pays for it
* `n`: the number of plays
* `k`: the number of the first play
* `m`: the content of the memory at the start

The result is an inequality. -/
theorem Fine.count_le (h : R.Fine I y left φ) {f : ℕ → Sit ι St → ℝ}
    (h0 : ∀ k s, (R.play k).base.hand s = none → (R.play k).base.atEdge s = true →
      R.harm k s ≤ f k s)
    (h1 : ∀ k s μ, (R.play k).base.hand s = some μ → Meas.expect μ (f k) ≤ f k s)
    (h2 : ∀ k s m, I m → (R.play k).Moves s → ∀ a ∈ (R.play k).base.menuAt s,
      (R.play k).after (f k) s a ≤ f k s + y k m s a) (n : ℕ) :
    ∀ k m, I m → R.count n k m ≤
      ∑ i ∈ range n, (f (k + i) (R.start (k + i)) + φ (k + i)) + left m := by
  induction n with
  | zero =>
    intro k m hm
    rw [count, Finset.sum_range_zero, zero_add]
    exact (h.keeps k).nonneg m hm
  | succ n ih =>
    intro k m hm
    set r := ∑ i ∈ range n, (f (k + 1 + i) (R.start (k + 1 + i)) + φ (k + 1 + i)) with hr
    have h3 := (h.keeps k).last_le (h.ok k) (h.sound k) (f := fun s => f k s + (φ k + r))
      (e := fun s m' => R.harm k s + R.count n (k + 1) (R.fill k m'))
      (fun s m' hm' hs he => by
        have h4 := ih (k + 1) (R.fill k m') (h.stays k m' hm')
        linarith [h0 k s hs he, h.pays_in k m' hm'])
      (fun s μ hμ => by
        rw [Meas.expect_add_fun, compound_expect_const, ((h.sound k).handed s μ hμ).2, mul_one]
        linarith [h1 k s μ hμ])
      (fun s m' hm' hs a ha => by
        have h5 := OpenHier.after_add_const (h.sound k) hs ha 1 (f k) (φ k + r)
        simp only [one_mul] at h5
        rw [h5]
        linarith [h2 k s m' hm' hs a ha]) (R.start k) m hm
    have h7 : ∑ i ∈ range n, (f (k + (i + 1)) (R.start (k + (i + 1))) + φ (k + (i + 1))) = r :=
      Finset.sum_congr rfl fun i _ => by rw [show k + (i + 1) = k + 1 + i by omega]
    rw [count, Finset.sum_range_succ', h7]
    exact h3.trans (le_of_eq (by rw [Nat.add_zero]; ring))

/-- **The promise for a series with default plans**: the mean number of harms is at most the one
that the plans would bring, plus what is put into the account, plus what is in it at the start.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `R`: the series of plays (implicit)
* `I`: which contents of the memory are admissible (implicit)
* `y`: what the robot pays for an action, in each play and with each content of the memory
  (implicit)
* `left`: what each content of the memory leaves in the account (implicit)
* `φ`: what is put into the account at most after each play (implicit)
* `h`: the robot keeps one account for all plays
* `d`, `hd`: a default plan for each play; its actions are on the menus
* `hy`: the robot pays at least for what an action adds to the harm, measured from the plan
* `n`: the number of plays
* `k`: the number of the first play
* `m`, `hm`: the content of the memory at the start

The result is an inequality. -/
theorem Fine.planned_le (h : R.Fine I y left φ) {d : ℕ → Sit ι St → Ar}
    (hd : ∀ k s, (R.play k).Moves s → d k s ∈ (R.play k).base.menuAt s)
    (hy : ∀ k m s, I m → (R.play k).Moves s → ∀ a ∈ (R.play k).base.menuAt s,
      (R.play k).excess (.last (R.harm k)) (d k) s a ≤ y k m s a) (n k : ℕ) {m : M} (hm : I m) :
    R.count n k m ≤ ∑ i ∈ range n, ((R.play (k + i)).endMean (R.harm (k + i))
      (OpenHier.keepTo (d (k + i))) (R.start (k + i)) + φ (k + i)) + left m := by
  have h1 := h.count_le (f := fun k => (R.play k).planned (.last (R.harm k)) (d k))
    (fun k s hs he => (OpenHier.planned_edge hs he).ge)
    (fun k s μ hμ => (OpenHier.planned_hand (h.ok k) hμ).ge)
    (fun k s m hm hs a ha => by
      have h2 := OpenHier.step_le_excess (N := R.play k) (c := .last (R.harm k)) (d := d k) s a
      rw [OpenHier.planned_after] at h2
      exact h2.trans (by linarith [hy k m s hm hs a ha])) n k m hm
  refine h1.trans (le_of_eq (congrArg (· + left m) (Finset.sum_congr rfl fun i _ => ?_)))
  rw [OpenHier.planned_last (h.ok _) (hd _)]

/-- **Whether it happens at all**: the chance that some play ends with a harm is at most the mean
number of harms.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `R`: the series of plays (implicit)
* `I`: which contents of the memory are admissible (implicit)
* `y`: what the robot pays for an action, in each play and with each content of the memory
  (implicit)
* `left`: what each content of the memory leaves in the account (implicit)
* `φ`: what is put into the account at most after each play (implicit)
* `h`: the robot keeps one account for all plays
* `h0`: a harm is a number between 0 and 1
* `n`: the number of plays
* `k`: the number of the first play
* `m`: the content of the memory at the start

The result says that the chance of none lies between 0 and 1, and that the chance of some is at most
the mean number. -/
theorem Fine.happens_le (h : R.Fine I y left φ) (h0 : ∀ k s, 0 ≤ R.harm k s ∧ R.harm k s ≤ 1)
    (n : ℕ) : ∀ k m, I m → 0 ≤ R.never n k m ∧ R.never n k m ≤ 1 ∧
      1 - R.never n k m ≤ R.count n k m := by
  induction n with
  | zero =>
    intro k m _
    simp [never, count]
  | succ n ih =>
    intro k m hm
    have hk := h.keeps k
    have h1 : ∀ c b : ℝ, ∀ e e' : Sit ι St → M → ℝ, (∀ s m, I m → c * e s m + b ≤ e' s m) →
        c * (R.play k).lastMean (R.up k) (R.law k) e (R.start k) m + b ≤
          (R.play k).lastMean (R.up k) (R.law k) e' (R.start k) m := fun c b e e' he => by
      rw [← hk.lastMean_lin (h.ok k) (h.sound k) e c b (R.start k) m hm]
      exact hk.lastMean_mono (h.ok k) (h.sound k) (fun s m' hm' _ _ => he s m' hm') _ m hm
    have h2 : ∀ c : ℝ, (R.play k).lastMean (R.up k) (R.law k) (fun _ _ => c) (R.start k) m = c :=
      fun c => by
        have h3 := hk.lastMean_lin (h.ok k) (h.sound k) (fun _ _ => 0) 0 c (R.start k) m hm
        simpa only [zero_mul, mul_zero, zero_add] using h3
    have ih' := fun m' (hm' : I m') => ih (k + 1) (R.fill k m') (h.stays k m' hm')
    refine ⟨?_, ?_, ?_⟩
    · have h4 := h1 1 0 (fun _ _ => 0)
        (fun s m' => (1 - R.harm k s) * R.never n (k + 1) (R.fill k m')) fun s m' hm' => by
          have := mul_nonneg (sub_nonneg.2 (h0 k s).2) (ih' m' hm').1
          linarith
      rw [h2] at h4
      rw [never]
      linarith
    · have h4 := h1 1 0 (fun s m' => (1 - R.harm k s) * R.never n (k + 1) (R.fill k m'))
        (fun _ _ => 1) fun s m' hm' => by
          have h5 := mul_le_mul_of_nonneg_right (sub_le_self 1 (h0 k s).1) (ih' m' hm').1
          rw [one_mul] at h5
          linarith [(ih' m' hm').2.1]
      rw [h2] at h4
      rw [never]
      linarith
    · have h4 := h1 (-1) 1 (fun s m' => (1 - R.harm k s) * R.never n (k + 1) (R.fill k m'))
        (fun s m' => R.harm k s + R.count n (k + 1) (R.fill k m')) fun s m' hm' => by
          have := mul_le_of_le_one_right (h0 k s).1 (ih' m' hm').2.1
          linarith [(ih' m' hm').2.2]
      rw [never, count]
      linarith

/-! ### Laws without a memory -/

/-- **Without a memory every play stands alone**: the numbers of harms add up, and the chances that
nothing happens multiply.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `R`: the series of plays (implicit)
* `hN`: every play is a lawful hierarchy
* `hS`: its laws are laws of chances
* `p`, `hp`: a behaviour for each play that chooses by lotteries over the menus
* `hR`: this is what the robot does, whatever it remembers
* `n`: the number of plays
* `k`: the number of the first play
* `m`: the content of the memory at the start

The result is an equation for the mean number of harms and one for the chance of none. -/
theorem plain (hN : ∀ k, (R.play k).Ok) (hS : ∀ k, (R.play k).Sound)
    {p : ℕ → Sit ι St → Ar → ℝ} (hp : ∀ k, (R.play k).Laws (p k)) (hR : ∀ k m, R.law k m = p k)
    (n : ℕ) : ∀ k m,
      R.count n k m = ∑ i ∈ range n,
        (R.play (k + i)).endMean (R.harm (k + i)) (p (k + i)) (R.start (k + i)) ∧
      R.never n k m = ∏ i ∈ range n,
        (1 - (R.play (k + i)).endMean (R.harm (k + i)) (p (k + i)) (R.start (k + i))) := by
  induction n with
  | zero =>
    intro k m
    simp [never, count]
  | succ n ih =>
    intro k m
    have hk : (R.play k).KeepsAccount (R.up k) (fun _ => p k) (fun _ => True) (fun _ _ _ => 0)
        fun _ => 0 := ⟨fun _ s _ hs => hp k s hs, fun _ _ _ _ _ _ _ => trivial, fun _ _ => le_rfl,
      fun _ _ _ _ => by simp [meanAct]⟩
    have hq : R.law k = fun _ => p k := funext (hR k)
    have h1 := fun c b : ℝ => (hk.lastMean_lin (hN k) (hS k) (fun s _ => R.harm k s) c b
      (R.start k) m trivial).trans (by rw [OpenHier.lastMean_plain (hN k)])
    obtain ⟨h, hh⟩ : ∃ h, h = (R.play k).endMean (R.harm k) (p k) (R.start k) := ⟨_, rfl⟩
    have hh' : (R.play (k + 0)).endMean (R.harm (k + 0)) (p (k + 0)) (R.start (k + 0)) = h := by
      rw [hh, Nat.add_zero]
    have h2 : ∀ i, k + (i + 1) = k + 1 + i := fun i => by omega
    have h3 : ∀ m', R.count n (k + 1) m' = R.count n (k + 1) m := fun m' =>
      (ih (k + 1) m').1.trans (ih (k + 1) m).1.symm
    have h4 : ∀ m', R.never n (k + 1) m' = R.never n (k + 1) m := fun m' =>
      (ih (k + 1) m').2.trans (ih (k + 1) m).2.symm
    constructor
    · rw [count, hq, Finset.sum_range_succ', hh']
      simp only [h3]
      have h5 := h1 1 (R.count n (k + 1) m)
      simp only [one_mul] at h5
      rw [h5, ← hh, (ih (k + 1) m).1, add_comm]
      exact congrArg (· + h) (Finset.sum_congr rfl fun i _ => by rw [h2 i])
    · rw [never, hq, Finset.prod_range_succ', hh']
      simp only [h4]
      have h5 := h1 (-R.never n (k + 1) m) (R.never n (k + 1) m)
      have h6 : (fun s (_ : M) => -R.never n (k + 1) m * R.harm k s + R.never n (k + 1) m) =
          fun s (_ : M) => (1 - R.harm k s) * R.never n (k + 1) m := by
        funext s _
        ring
      rw [h6] at h5
      rw [h5, ← hh, show ∏ i ∈ range n, (1 - (R.play (k + (i + 1))).endMean (R.harm (k + (i + 1)))
        (p (k + (i + 1))) (R.start (k + (i + 1)))) = R.never n (k + 1) m from
        ((ih (k + 1) m).2.trans (Finset.prod_congr rfl fun i _ => by rw [h2 i])).symm]
      ring

end Series

end SafeAgents
