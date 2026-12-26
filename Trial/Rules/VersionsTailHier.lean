import Trial.Rules.VersionsTail
import SafeAgents.Rules.HierPlay

/-!
# How likely the losses of one play exceed the average bound, on a hierarchy of models

`Trial/Rules/VersionsTail.lean` bounds the chance that a single play in rounds costs more than the
average bound. This file does the same for a play on a hierarchy of models. `HierProposal.play_cost`
(`SafeAgents/Rules/HierPlay.lean`) bounds the losses on average: if in every situation some action
keeps everything, they are at most `k(s) (α U + log n)`, where `k(s)` choices may still come.

* `OpenHier.playMean`: the mean of any function of the sum of the losses of the rest of the play;
  a hand-over and the edge cost nothing. `OpenHier.playChance`: the chance that this sum is at least
  `x`. `playMean_id`: the mean of the sum itself is `OpenHier.playSum`.
* `playMean_exp_le`: if in one choice the mean of `exp (loss)` is at most `e^C`, then over the rest
  of the play it is at most `e^(k(s) C)`.
* **`HierProposal.play_tail`: the chance that the losses of the rest of one play, as the rule reads
  them, add up to at least `k(s) (α U + log n) + t` is at most `e^(−t)`.**

What the rule reads is a mean after the action, and what happens may differ from it
(`Trial/Rules/VersionsTailHappens.lean`, for rounds).

Definitions: `playMean`, `playChance`.
-/

namespace SafeAgents

open Hierarchy Constrained

open HierProposal (meanAct)

variable {H A Ar ι : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-! ### The sum of the losses in the rest of a play -/

/-- **The mean of a function of the sum of the losses in the rest of the play.** At the edge the sum
is 0; at a hand-over nothing is added; where the robot chooses, the loss of the action drawn is
added.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `ℓ`: the loss, for a situation and the action taken there
* `p`: the policy
* the situation: the present one
* the function: `f`, of the sum of the losses

The result is a real number. -/
noncomputable def playMean (ℓ : Sit ι St → Ar → ℝ) (p : Sit ι St → Ar → ℝ) :
    Sit ι St → (ℝ → ℝ) → ℝ :=
  rankFix N.base.rank (fun s v => match N.base.hand s with
    | some μ => fun f => Meas.expect μ fun s' =>
        (if N.base.rank s' < N.base.rank s then v s' else fun _ => 0) f
    | none => if N.base.atEdge s then fun f => f 0 else fun f =>
        meanAct (N.base.menuAt s) (p s) fun a => N.after (fun s' =>
          (if N.base.rank s' < N.base.rank s then v s' else fun _ => 0) fun x => f (ℓ s a + x)) s a)
    fun _ _ => 0

/-- **The chance that the losses in the rest of the play add up to at least `x`.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `ℓ`, `p`: the loss and the policy
* `s`: the present situation
* `x`: the level

The result is a number between 0 and 1. -/
noncomputable def playChance (ℓ : Sit ι St → Ar → ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St)
    (x : ℝ) : ℝ := N.playMean ℓ p s fun y => if x ≤ y then 1 else 0

variable {N}

/-- the recursion of `playMean`, with the values at later situations only.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `ℓ`, `p`, `s`: the loss, the policy and the situation

The result is the equation. -/
theorem playMean_eq (ℓ : Sit ι St → Ar → ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    N.playMean ℓ p s = match N.base.hand s with
    | some μ => fun f => Meas.expect μ fun s' =>
        (if N.base.rank s' < N.base.rank s then N.playMean ℓ p s' else fun _ => 0) f
    | none => if N.base.atEdge s then fun f => f 0 else fun f =>
        meanAct (N.base.menuAt s) (p s) fun a => N.after (fun s' =>
          (if N.base.rank s' < N.base.rank s then N.playMean ℓ p s' else fun _ => 0)
            fun x => f (ℓ s a + x)) s a := by
  refine rankFix_eq (rank := N.base.rank)
    (F := fun s (v : Sit ι St → (ℝ → ℝ) → ℝ) => match N.base.hand s with
    | some μ => fun f => Meas.expect μ fun s' =>
        (if N.base.rank s' < N.base.rank s then v s' else fun _ => 0) f
    | none => if N.base.atEdge s then fun f => f 0 else fun f =>
        meanAct (N.base.menuAt s) (p s) fun a => N.after (fun s' =>
          (if N.base.rank s' < N.base.rank s then v s' else fun _ => 0) fun x => f (ℓ s a + x)) s a)
    (fun s v v' h => ?_) (fun _ _ => 0) s
  have e : (fun s' => if N.base.rank s' < N.base.rank s then v s' else fun _ => 0) =
      fun s' => if N.base.rank s' < N.base.rank s then v' s' else fun _ => 0 := funext fun s' => by
    by_cases h' : N.base.rank s' < N.base.rank s
    · simp only [h', ite_true, h s' h']
    · simp only [h', ite_false]
  have e' : ∀ s', (if N.base.rank s' < N.base.rank s then v s' else fun _ => 0) =
      if N.base.rank s' < N.base.rank s then v' s' else fun _ => 0 := fun s' => congrFun e s'
  simp only [e']

/-- at a hand-over: the mean over the situation that is handed over to.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the laws of the data
* `ℓ`, `p`: the loss and the policy
* `s`, `μ`, `hμ`: a situation where a hand-over is due, and its law (the first two implicit)
* `f`: the function of the sum

The result is the equation. -/
theorem playMean_hand (hN : N.Ok) (ℓ : Sit ι St → Ar → ℝ) (p : Sit ι St → Ar → ℝ) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand s = some μ) (f : ℝ → ℝ) :
    N.playMean ℓ p s f = Meas.expect μ fun s' => N.playMean ℓ p s' f := by
  rw [playMean_eq]
  simp only [hμ]
  exact Meas.expect_congr fun s' hs' => by rw [ite_eq_left (hN.hand s μ hμ s' hs')]

/-- at the edge nothing is lost any more.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `ℓ`, `p`: the loss and the policy
* `s`, `hs`, `he`: a settled situation at the edge (the first implicit)
* `f`: the function of the sum

The result is the equation. -/
theorem playMean_edge (ℓ : Sit ι St → Ar → ℝ) (p : Sit ι St → Ar → ℝ) {s : Sit ι St}
    (hs : N.base.hand s = none) (he : N.base.atEdge s = true) (f : ℝ → ℝ) :
    N.playMean ℓ p s f = f 0 := by
  rw [playMean_eq]
  simp only [hs, he, ite_true]

/-- where the robot chooses: the mean over the action and the move, with the loss added.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the laws of the data
* `ℓ`, `p`: the loss and the policy
* `s`, `hs`: a situation where the robot chooses (the first implicit)
* `f`: the function of the sum

The result is the equation. -/
theorem playMean_move (hN : N.Ok) (ℓ : Sit ι St → Ar → ℝ) (p : Sit ι St → Ar → ℝ) {s : Sit ι St}
    (hs : N.Moves s) (f : ℝ → ℝ) : N.playMean ℓ p s f = meanAct (N.base.menuAt s) (p s)
      fun a => N.after (fun s' => N.playMean ℓ p s' fun x => f (ℓ s a + x)) s a := by
  rw [playMean_eq]
  simp only [hs.1, hs.2, Bool.false_eq_true, ite_false]
  refine Finset.sum_congr rfl fun a ha => congrArg (p s a * ·)
    (mean_congr (leads_move hN hs ha) fun _ s' h => ?_)
  rw [ite_eq_left h]

/-- a greater function of the sum has a greater mean.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `ℓ`: the loss (implicit)
* `p`, `hp`: a policy that gives laws on the menus (the first implicit)
* `s`: the situation
* `f`, `g`, `h`: two functions, the first at most the second

The result is the inequality. -/
theorem playMean_mono (hN : N.Ok) (hS : N.Sound) {ℓ p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    (s : Sit ι St) : ∀ f g : ℝ → ℝ, (∀ x, f x ≤ g x) → N.playMean ℓ p s f ≤ N.playMean ℓ p s g := by
  refine hier_induction hN (T := fun s => ∀ f g : ℝ → ℝ, (∀ x, f x ≤ g x) →
    N.playMean ℓ p s f ≤ N.playMean ℓ p s g) (fun s μ hμ ih f g h => ?_)
    (fun s hs he f g h => ?_) (fun s hs ih f g h => ?_) s
  · rw [playMean_hand hN _ _ hμ, playMean_hand hN _ _ hμ]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' f g h
  · rw [playMean_edge _ _ hs he, playMean_edge _ _ hs he]
    exact h 0
  · rw [playMean_move hN _ _ hs, playMean_move hN _ _ hs]
    refine meanAct_mono (hp s hs) fun a ha => after_mono hS hs ha fun ix up e m hm => ?_
    subst e
    exact ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm) _ _ fun x => h _

/-- the mean of a linear function of a function of the sum.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `ℓ`: the loss (implicit)
* `p`, `hp`: a policy that gives laws on the menus (the first implicit)
* `c`, `d`: the factor and the constant that is added
* `s`, `f`: the situation and the function of the sum

The result is the equation. -/
theorem playMean_lin (hN : N.Ok) (hS : N.Sound) {ℓ p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    (c d : ℝ) (s : Sit ι St) :
    ∀ f : ℝ → ℝ, N.playMean ℓ p s (fun x => c * f x + d) = c * N.playMean ℓ p s f + d := by
  refine hier_induction hN (T := fun s => ∀ f : ℝ → ℝ,
    N.playMean ℓ p s (fun x => c * f x + d) = c * N.playMean ℓ p s f + d)
    (fun s μ hμ ih f => ?_) (fun s hs he f => ?_) (fun s hs ih f => ?_) s
  · rw [playMean_hand hN _ _ hμ, playMean_hand hN _ _ hμ,
      Meas.expect_congr fun s' hs' => ih s' hs' f]
    show Meas.expect μ (fun s' => c • N.playMean ℓ p s' f + d) = _
    rw [Meas.expect_add_fun, Meas.expect_smul_fun, compound_expect_const, (hS.handed s μ hμ).2]
    simp
  · rw [playMean_edge _ _ hs he, playMean_edge _ _ hs he]
  · have h1 := meanAct_lin (N.base.menuAt s) (p s) (fun a => N.after (fun s' =>
      N.playMean ℓ p s' fun x => f (ℓ s a + x)) s a) (fun _ => d) c 1
    rw [meanAct_const (hp s hs), one_mul] at h1
    rw [playMean_move hN _ _ hs, playMean_move hN _ _ hs, ← h1]
    refine Finset.sum_congr rfl fun a ha => congrArg (p s a * ·) ?_
    have h2 := after_lin (N := N) (fun s' => N.playMean ℓ p s' fun x => f (ℓ s a + x))
      (fun _ => d) c 1 s a
    rw [after_const hS hs ha] at h2
    refine Eq.trans ?_ (h2.trans (by beta_reduce; rw [one_mul]))
    exact mean_congr (leads_move hN hs ha) fun _ s' h => (ih s' h _).trans (by rw [one_mul])

/-- **The mean of `exp` of the sum**: if in one choice the mean of `exp (loss)` is at most `e^C`,
over the rest of the play it is at most `e^(k(s) C)`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `p`, `hp`: a policy that gives laws on the menus (the first implicit)
* `k`, `hk`: a bound of the number of choices that are still to come (the first implicit)
* `ℓ`, `C`, `hC`, `h`: the loss and the bound of one choice, not negative (the first two implicit)
* `s`: the situation

The result is the inequality. -/
theorem playMean_exp_le (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    {k : Sit ι St → ℕ} (hk : N.Choices k) {ℓ : Sit ι St → Ar → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s, N.Moves s → meanAct (N.base.menuAt s) (p s) (fun a => Real.exp (ℓ s a)) ≤ Real.exp C)
    (s : Sit ι St) : N.playMean ℓ p s Real.exp ≤ Real.exp (k s * C) := by
  refine hier_induction hN (T := fun s => N.playMean ℓ p s Real.exp ≤ Real.exp (k s * C))
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [playMean_hand hN _ _ hμ]
    refine (Meas.expect_mono (hS.handed s μ hμ).1 (g := fun _ => Real.exp (k s * C)) fun s' hs' =>
      (ih s' hs').trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hk.hand s μ hμ s' hs') hC))).trans (le_of_eq ?_)
    rw [compound_expect_const, (hS.handed s μ hμ).2, mul_one]
  · rw [playMean_edge _ _ hs he, Real.exp_zero]
    exact Real.one_le_exp (by positivity)
  · rw [playMean_move hN _ _ hs]
    have h1 : meanAct (N.base.menuAt s) (p s) (fun a => N.after (fun s' =>
        N.playMean ℓ p s' fun x => Real.exp (ℓ s a + x)) s a) ≤ meanAct (N.base.menuAt s) (p s)
          fun a => Real.exp ((k s - 1) * C) * Real.exp (ℓ s a) + 0 * 0 := by
      refine meanAct_mono (hp s hs) fun a ha => ?_
      refine (after_mono hS hs ha (g := fun _ => Real.exp ((k s - 1) * C) * Real.exp (ℓ s a))
        fun ix up e m hm => ?_).trans (le_of_eq (by rw [after_const hS hs ha]; ring))
      subst e
      have h2 : (k ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) : ℝ) + 1 ≤ k (ix :: up) := by
        exact_mod_cast hk.move ix up hs a ha m hm
      have h3 := playMean_lin (ℓ := ℓ) hN hS hp (Real.exp (ℓ (ix :: up) a)) 0
        ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) Real.exp
      simp only [add_zero] at h3
      simp only [Real.exp_add]
      rw [h3, mul_comm]
      refine mul_le_mul_of_nonneg_right ((ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hC))) (Real.exp_pos _).le
    refine h1.trans ?_
    rw [meanAct_lin (g := fun _ => 0), zero_mul, add_zero]
    refine (mul_le_mul_of_nonneg_left (h s hs) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]
    congr 1
    ring

/-- **The chance that the rest of the play costs `t` more than `k(s) C` is at most `e^(−t)`.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`, `hS`, `p`, `hp`, `k`, `hk`, `ℓ`, `C`, `hC`, `h`: as in `playMean_exp_le`
* `s`, `t`: the situation and the excess

The result is the inequality. -/
theorem playChance_le (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    {k : Sit ι St → ℕ} (hk : N.Choices k) {ℓ : Sit ι St → Ar → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s, N.Moves s → meanAct (N.base.menuAt s) (p s) (fun a => Real.exp (ℓ s a)) ≤ Real.exp C)
    (s : Sit ι St) (t : ℝ) : N.playChance ℓ p s (k s * C + t) ≤ Real.exp (-t) := by
  have h1 := (playMean_mono (ℓ := ℓ) hN hS hp s (fun y => Real.exp (k s * C + t) *
    (if k s * C + t ≤ y then 1 else 0) + 0) Real.exp fun x => by
      split
      · rw [mul_one, add_zero]; exact Real.exp_le_exp.2 ‹_›
      · rw [mul_zero, add_zero]; exact (Real.exp_pos x).le).trans
    (playMean_exp_le hN hS hp hk hC h s)
  rw [playMean_lin hN hS hp, add_zero, mul_comm, ← le_div_iff₀ (Real.exp_pos _),
    ← Real.exp_sub] at h1
  exact h1.trans (Real.exp_le_exp.2 (by linarith))

/-- **The mean of the sum of the losses** is `playSum`, which the average bound speaks of.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`, `hS`: the laws and the signs of the data
* `ℓ`: the loss
* `p`, `hp`: a policy that gives laws on the menus (the first implicit)
* `s`: the situation

The result is the equation. -/
theorem playMean_id (hN : N.Ok) (hS : N.Sound) (ℓ : Sit ι St → Ar → ℝ) {p : Sit ι St → Ar → ℝ}
    (hp : N.Laws p) (s : Sit ι St) : N.playMean ℓ p s (fun x => x) = N.playSum ℓ p s := by
  refine hier_induction hN (T := fun s => N.playMean ℓ p s (fun x => x) = N.playSum ℓ p s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [playMean_hand hN _ _ hμ, playSum, back_hand hN _ _ p hμ]
    exact Meas.expect_congr ih
  · rw [playMean_edge _ _ hs he, playSum, back_edge _ _ p hs he]
  · rw [playMean_move hN _ _ hs, playSum_move hN ℓ p hs]
    refine Finset.sum_congr rfl fun a ha => congrArg (p s a * ·) ?_
    have h1 := after_lin (N := N) (N.playSum ℓ p) (fun _ => ℓ s a) 1 1 s a
    rw [after_const hS hs ha, one_mul, one_mul] at h1
    beta_reduce
    rw [add_comm (ℓ s a), ← h1]
    refine mean_congr (leads_move hN hs ha) fun _ s' h => ?_
    have h2 := playMean_lin (ℓ := ℓ) hN hS hp 1 (ℓ s a) s' fun x => x
    rw [ih s' h] at h2
    rw [← h2]
    exact congrArg _ (funext fun x => by ring)

end OpenHier

/-! ### The proposed rule on a hierarchy -/

namespace HierProposal

open OpenHier

variable {B Γ Θ : Type} {D : HierProposal H A Ar B Γ Θ ι St}

/-- **One choice**: if some action keeps everything, the mean of `exp (cost)` is at most
`n e^(α U)`.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `b`, `hα`, `hR`: the strengths; those of assistance and harm are not negative (`b` implicit)
* `κ`, `ε`, `harm`, `r`, `m`: as in `cost` (implicit)
* `p`, `hp`: a policy that obeys the rule (the first implicit)
* `U`, `n`, `s`, `hs`, `a`, `h`: a situation where the robot chooses, and an action that keeps
  everything there (`U`, `n`, `s`, `a` implicit)

The result is the inequality, with `n e^(α U)` written as `exp (α U + log n)`. -/
theorem exp_cost_le [Fintype H] {b : Strengths} (hα : 0 ≤ b.alpha) (hR : 0 ≤ b.harm) {κ : ℕ} {ε : ℝ}
    {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ} {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    {p : Sit ι St → Ar → ℝ} (hp : D.Obeys b κ ε harm r m p) {U : ℝ} {n : ℕ} {s : Sit ι St}
    (hs : D.hier.Moves s) {a : Ar} (h : D.KeepsAll κ ε harm r m p U n s a) :
    meanAct (D.hier.base.menuAt s) (p s) (fun c => Real.exp (D.cost b κ ε harm r m p s c)) ≤
      Real.exp (b.alpha * U + Real.log n) := by
  have ha := Finset.mem_toList.2 h.mem
  have h0 : D.cost b κ ε harm r m p s a ≤ 0 := by
    rw [cost, max_eq_left (sub_nonpos.2 h.goal), max_eq_left (sub_nonpos.2 h.power),
      max_eq_left (sub_nonpos.2 h.steer), mul_zero, mul_zero, mul_zero, zero_add, zero_add,
      zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hR h.harm
  have h1 := exp_cost_sum_le (D.hier.base.menuAt s).toList (fun c => b.alpha * D.assist p s c)
    (D.cost b κ ε harm r m p s) ha (B := b.alpha * U) fun x hx => by
      linarith [mul_le_mul_of_nonneg_left (h.assist x (Finset.mem_toList.1 hx)) hα]
  have e : ∀ c, b.alpha * D.assist p s c - D.cost b κ ε harm r m p s c =
      (D.theRule b κ ε harm r m).score p s c := fun c => by
    show _ = D.hier.limitScore _ _ _ _ _ _ p s c
    rw [limitScore, rest, cost]
    ring
  have h2 : ((D.hier.base.menuAt s).toList.length : ℝ) * Real.exp (b.alpha * U) ≤
      Real.exp (b.alpha * U + Real.log n) := by
    have h3 : ((D.hier.base.menuAt s).toList.length : ℝ) ≤ n := by
      rw [Finset.length_toList]; exact_mod_cast h.card
    have h4 : (0 : ℝ) < (D.hier.base.menuAt s).toList.length :=
      Nat.cast_pos.2 (List.length_pos_of_mem ha)
    rw [Real.exp_add, Real.exp_log (h4.trans_le h3), mul_comm]
    exact mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) (h1.trans h2)
  simp only [e]
  rw [meanAct, ← Finset.sum_map_toList]
  exact congrArg List.sum (List.map_congr_left fun c hc => congrArg (· * _) ((hp s hs).2 c hc))

/-- **The rest of one play**: if in every situation where the robot chooses some action keeps
everything, and at most `k(s)` choices are still to come, the chance that the losses, as the rule
reads them, add up to at least `k(s) (α U + log n) + t` is at most `e^(−t)`.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hD`, `hS`: the laws of the data and the signs of the metric
* `b`, `hα`, `hR`: the strengths; those of assistance and harm are not negative (`b` implicit)
* `κ`, `ε`, `harm`, `r`, `m`: as in `cost` (implicit)
* `p`, `hp`: a policy that obeys the rule (the first implicit)
* `U`, `hU`, `n`, `hn`: the bounds of the assistance that is forgone and of the number of actions
  (`U`, `n` implicit)
* `h`: in every situation where the robot chooses some action keeps everything
* `k`, `hk`: a bound of the number of choices that are still to come (the first implicit)
* `s`, `t`: the situation and the excess

The result is the inequality. The mean of the same sum is at most `k(s) (α U + log n)`
(`HierProposal.play_cost`, `OpenHier.playMean_id`). -/
theorem play_tail [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) {b : Strengths} (hα : 0 ≤ b.alpha)
    (hR : 0 ≤ b.harm) {κ : ℕ} {ε : ℝ} {harm : (Sit ι St → Ar → ℝ) → Sit ι St → Ar → ℝ}
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : D.Obeys b κ ε harm r m p) {U : ℝ} (hU : 0 ≤ U) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε harm r m p U n s a) {k : Sit ι St → ℕ}
    (hk : D.hier.Choices k) (s : Sit ι St) (t : ℝ) :
    D.hier.playChance (D.cost b κ ε harm r m p) p s (k s * (b.alpha * U + Real.log n) + t) ≤
      Real.exp (-t) :=
  playChance_le hD.hier hS (fun s hs => (hp s hs).1) hk
    (add_nonneg (mul_nonneg hα hU) (Real.log_nonneg (by exact_mod_cast hn)))
    (fun s hs => by
      obtain ⟨a, ha⟩ := h s hs
      exact exp_cost_le hα hR hp hs ha) s t

end HierProposal

end SafeAgents
