import Trial.Rules.HierTeamReal
import Trial.Rules.RoughTeam

/-!
# Accounts in a world that the models describe only roughly

Accounts give promises about the plays of a model (`Trial/Rules/HierReal.lean`). Here the plays take
place in a world in which each step may differ a little from what the model says, and in which what
follows may depend on all that has happened (`Trial/Rules/RoughWorld.lean`).

* `OpenHier.memNow`: what a robot remembers after some past in the world. **`OpenHier.world_le`**:
  let `F` say how bad each situation is. If each step adds at most `ρ` to this on average, beside
  what the robot pays for, then the average at the end is at most the present value plus what is
  left in the account plus `ρ` for each step.
* **`OpenHier.KeepsLot.harm_world`**: one robot with a model that is wrong by at most `δ` in each
  step. The outcome is at most as likely as the model says for the default plan, plus what is left
  of the allowance, plus `δ` for each step.
* **`Team.Affords.harm_world`**: several robots, each with a model of its own. They share a table
  that says how likely the outcome is in each situation under the plan, and each robot uses its own
  model to see what follows its actions (`Team.lotBy`). Then the outcome is at most as likely as in
  the table, plus the sum of the allowances, plus twice the sum of all errors and the error of the
  table for each step.

So the allowances are not used up faster by wrong models. What grows with the number of steps is
only the error itself. If each robot used a table of its own, the errors would grow with the square
of the number of steps (`Team.harm_own_tables` in `Trial/Rules/RoughTeam.lean` for robots without
accounts).
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

namespace Constrained

variable {Rb A : Type} [Fintype Rb] [DecidableEq Rb] [DecidableEq A] {t : Rb → Finset A}
  {Z Z' : ((Rb → A) → ℝ) → ℝ} {c : Rb → A} {i : Rb} {r : A → ℝ}

/-- If two costs of joint lotteries differ by at most `η`, the charges for a lottery of one robot
differ by at most `2 η`.

* `Rb`, `A`: the robots, and a robot's actions (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq A]`: equality of a robot's actions is decided
* `t`: the menu of each robot (implicit)
* `Z`, `Z'`: two costs of joint lotteries (implicit)
* `c`: the arrangement: each robot's part of the plan (implicit)
* `i`: the robot (implicit)
* `r`: its lottery (implicit)
* `hZ`, `hZ'`: both are continuous
* `hc`: each robot's part is on its menu
* `hr`: a lottery over its menu
* `η`, `hη`, `h`: a bound for their difference

The result is an inequality. -/
theorem lotCharge_le_add (hZ : ContinuousOn Z (lawsOn (Fintype.piFinset t).toList))
    (hZ' : ContinuousOn Z' (lawsOn (Fintype.piFinset t).toList)) (hc : ∀ i, c i ∈ t i)
    (hr : r ∈ lawsOn (t i).toList) {η : ℝ} (hη : 0 ≤ η)
    (h : ∀ p ∈ lawsOn (Fintype.piFinset t).toList, |Z p - Z' p| ≤ η) :
    lotCharge t Z c i r ≤ lotCharge t Z' c i r + 2 * η := by
  refine (lotCharge_le_iff hZ hc hr (add_nonneg (lotCharge_nonneg _ _ _ _ _) (by linarith))).2
    fun q hq => ?_
  have h1 := abs_le.1 (h _ (joint_mem (update_laws hq hr)))
  have h2 := abs_le.1 (h _ (joint_mem (update_laws hq (sure_mem hc i))))
  linarith [sub_le_lotCharge hZ' hc hr hq]

end Constrained

namespace OpenHier

variable {H A Ar ι M : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

variable (N) in
open Classical in
/-- **The memory of a robot after the situations of the past**: it changes only where the robot has
moved.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models
* `up`: how the memory changes after a situation
* `m`: the content of the memory at the start

The result is the content of the memory. -/
noncomputable def memNow (up : M → Sit ι St → M) (m : M) : List (Sit ι St) → M
  | [] => m
  | s :: past => if N.Moves s then up (memNow up m past) s else memNow up m past

variable {up : M → Sit ι St → M} {q : M → Sit ι St → Ar → ℝ} {left : M → ℝ}
  {W : World ι St Ar} {len : Sit ι St → ℕ}

/-- **What an account promises in any world.** Let `F` say how bad each situation is. In the world,
let each step that is no choice of the robot make this worse by at most `ρ` on average, and each
choice by at most `ρ` more than what is paid. Then the average at the end is at most the present
value plus what is left plus `ρ` for each step.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the lottery for each content of the memory and each situation (implicit)
* `left`: what is left, for each content of the memory (implicit)
* `W`: the world: what really follows, given all that has happened (implicit)
* `len`, `hW`: how many steps are left at most; each step in the world leaves fewer
* `hq`: the robot chooses by lotteries over its menu
* `hl`: no account is overdrawn
* `F`, `h0`: how bad each situation is; at the end this is at least what is counted
* `e`: what is counted at the end (implicit)
* `ρ`, `hρ`: what each step can add, not negative
* `h1`: a hand-over between models adds at most this
* `h2`: a choice adds at most this and what is paid for it
* `m₀`: the content of the memory at the start
* `s`: the situation
* `past`: what has happened before

The result is an inequality. -/
theorem world_le (hW : W.Runs N len)
    (hq : ∀ m s, N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList) (hl : ∀ m, 0 ≤ left m)
    {F e : Sit ι St → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (h0 : ∀ s, N.ended s = true → e s ≤ F s)
    (h1 : ∀ past s μ, N.base.hand s = some μ → Meas.expect (W.hand past s) F ≤ F s + ρ)
    (h2 : ∀ past m s, N.Moves s → meanAct (N.base.menuAt s) (q m s)
      (fun a => Meas.expect (W.move past s a) F) + left (up m s) ≤ F s + left m + ρ)
    (m₀ : M) (s : Sit ι St) : ∀ past,
      N.endIn (W.events N fun past => q (N.memNow up m₀ past)) len e s past ≤
        F s + left (N.memNow up m₀ past) + len s * ρ := by
  have hE := hW.events (q := fun past => q (N.memNow up m₀ past)) fun past s hs => hq _ s hs
  refine runs_induction hE (T := fun s past =>
    N.endIn (W.events N fun past => q (N.memNow up m₀ past)) len e s past ≤
      F s + left (N.memNow up m₀ past) + len s * ρ) (fun s past he => ?_) (fun s past he ih => ?_) s
  · rw [endIn_ended e he]
    linarith [h0 s he, hl (N.memNow up m₀ past), mul_nonneg (Nat.cast_nonneg (α := ℝ) (len s)) hρ]
  · rw [endIn_step hE e he past]
    have hP := hE.prob past s he
    obtain ⟨s₁, hs₁⟩ := hE.exists_next past he
    obtain ⟨l, hl'⟩ : ∃ l, len s = l + 1 :=
      ⟨len s - 1, by have := hE.shorter past s he s₁ hs₁; omega⟩
    refine (Meas.expect_mono hP.1 (g := fun s' =>
      F s' + (left (N.memNow up m₀ (s :: past)) + l * ρ)) fun s' hs' => ?_).trans ?_
    · have h5 : ((len s' : ℕ) : ℝ) ≤ l := by
        exact_mod_cast (by have := hE.shorter past s he s' hs'; omega : len s' ≤ l)
      linarith [ih s' hs', mul_le_mul_of_nonneg_right h5 hρ]
    · rw [Meas.expect_add_fun, compound_expect_const, hP.2, mul_one]
      have h6 : Meas.expect (W.events N (fun past => q (N.memNow up m₀ past)) past s) F +
          left (N.memNow up m₀ (s :: past)) ≤ F s + left (N.memNow up m₀ past) + ρ := by
        rcases hand_or_moves he with ⟨μ, hμ⟩ | hs
        · rw [World.events_hand W _ past hμ, show N.memNow up m₀ (s :: past) =
            N.memNow up m₀ past from
            ite_eq_right fun h => absurd (hμ.symm.trans h.1) (by simp)]
          linarith [h1 past s μ hμ]
        · rw [World.expect_move W _ past hs, show N.memNow up m₀ (s :: past) =
            up (N.memNow up m₀ past) s from ite_eq_left hs]
          exact h2 past _ s hs
      rw [hl']
      push_cast
      linarith

/-- The mean at the end of a number between 0 and 1 lies between 0 and 1.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `p`, `hp`: the robot's behaviour, lotteries over its menus
* `e`, `he`: what is counted at the end, a number from 0 to 1; for example 1 if the outcome has
  occurred, and else 0
* `s`: the situation

The result is that the mean lies between 0 and 1. -/
theorem endMean_range (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    {e : Sit ι St → ℝ} (he : ∀ s, 0 ≤ e s ∧ e s ≤ 1) (s : Sit ι St) :
    0 ≤ N.endMean e p s ∧ N.endMean e p s ≤ 1 := by
  refine hier_induction hN (T := fun s => 0 ≤ N.endMean e p s ∧ N.endMean e p s ≤ 1)
    (fun s μ hμ ih => ?_) (fun s h1 h2 => ?_) (fun s hs ih => ?_) s
  · have hq := hS.handed s μ hμ
    have h1 := Meas.expect_mono hq.1 (f := fun _ => 0) (g := N.endMean e p) fun s' hs' =>
      (ih s' hs').1
    have h2 := Meas.expect_mono hq.1 (f := N.endMean e p) (g := fun _ => 1) fun s' hs' =>
      (ih s' hs').2
    rw [compound_expect_const, hq.2, mul_one] at h1 h2
    have h3 : N.endMean e p s = Meas.expect μ (N.endMean e p) := back_hand hN e _ p hμ
    exact h3 ▸ ⟨h1, h2⟩
  · have h3 : N.endMean e p s = e s := back_edge (N := N) e _ p h1 h2
    exact h3 ▸ he s
  · have hq := hp s hs
    have h3 : ∀ a ∈ N.base.menuAt s, 0 ≤ N.after (N.endMean e p) s a ∧
        N.after (N.endMean e p) s a ≤ 1 := fun a ha => by
      have h4 : ∀ ix up, s = ix :: up → ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
          0 ≤ N.endMean e p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) ∧
            N.endMean e p ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) ≤ 1 := fun ix up hsu m hm => by
        subst hsu
        exact ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 _ ha m hm)
      have h5 := after_mono hS hs ha (f := fun _ => 0) (g := N.endMean e p)
        fun ix up hsu m hm => (h4 ix up hsu m hm).1
      have h6 := after_mono hS hs ha (f := N.endMean e p) (g := fun _ => 1)
        fun ix up hsu m hm => (h4 ix up hsu m hm).2
      rw [after_const hS hs ha] at h5 h6
      exact ⟨h5, h6⟩
    rw [endMean_move hN e p hs]
    refine ⟨Finset.sum_nonneg fun a ha => mul_nonneg (hq.1 a) (h3 a ha).1, ?_⟩
    have h7 : meanAct (N.base.menuAt s) (p s) (N.after (N.endMean e p) s) ≤
        meanAct (N.base.menuAt s) (p s) fun _ => 1 :=
      Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h3 a ha).2 (hq.1 a)
    rwa [meanAct_const hq] at h7

variable {d : Sit ι St → Ar} {Y : Sit ι St → (Ar → ℝ) → ℝ} {δ : ℝ}

/-- **One robot with a model that is wrong by at most `δ` in each step.** The chance of the outcome
in the world is at most the one that the model gives for the default plan, plus what is left of the
allowance, plus `δ` for each step.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the lottery for each content of the memory and each situation (implicit)
* `left`: what is left, for each content of the memory (implicit)
* `W`: the world: what really follows, given all that has happened (implicit)
* `len`, `hW`: how many steps are left at most; each step in the world leaves fewer
* `d`: the default plan (implicit)
* `Y`, `hY`: what a lottery costs; at least what it adds to the chance of the outcome by the model,
  if the robot later keeps to the plan
* `δ`, `hn`, `hδ`: the error of the robot's model in one step
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `hd`: the plan is on the menu
* `e`, `he`: what is counted at the end, a number from 0 to 1; for example 1 if the outcome has
  occurred, and else 0
* `h`: the robot keeps an account of its lotteries
* `m`: the content of the memory at the start
* `s`: the situation
* `past`: what has happened before

The result is an inequality. -/
theorem KeepsLot.harm_world (hN : N.Ok) (hS : N.Sound)
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (hW : W.Runs N len) (hn : W.Near N δ)
    (hδ : 0 ≤ δ) {e : Sit ι St → ℝ} (he : ∀ s, 0 ≤ e s ∧ e s ≤ 1)
    (h : N.KeepsLot up q (fun _ => True) Y left)
    (hY : ∀ s, N.Moves s → ∀ p ∈ lawsOn (N.base.menuAt s).toList,
      meanAct (N.base.menuAt s) p (N.after (N.endMean e (keepTo d)) s) -
        N.endMean e (keepTo d) s ≤ Y s p) (m : M) (s : Sit ι St) (past : List (Sit ι St)) :
    N.endIn (W.events N fun past => q (N.memNow up m past)) len e s past ≤
      N.endMean e (keepTo d) s + left (N.memNow up m past) + len s * δ := by
  have hF := endMean_range hN hS (keepTo_laws hd) he
  refine world_le hW (fun m s hs => h.laws m s trivial hs) (fun m => h.nonneg m trivial) hδ
    (fun s h1 => ?_) (fun past s μ hμ => ?_) (fun past m s hs => ?_) m s past
  · have h2 := ended_iff.1 h1
    exact (back_edge (N := N) e _ (keepTo d) h2.1 h2.2).ge
  · have h1 := abs_le.1 (hn.hand past s μ hμ _ hF)
    have h2 : N.endMean e (keepTo d) s = Meas.expect μ (N.endMean e (keepTo d)) :=
      back_hand hN e _ (keepTo d) hμ
    linarith [h1.2]
  · have hp := h.laws m s trivial hs
    have h1 : meanAct (N.base.menuAt s) (q m s) (fun a => Meas.expect (W.move past s a)
        (N.endMean e (keepTo d))) ≤ meanAct (N.base.menuAt s) (q m s)
          (N.after (N.endMean e (keepTo d)) s) + δ := by
      have h2 : meanAct (N.base.menuAt s) (q m s) (fun a => Meas.expect (W.move past s a)
          (N.endMean e (keepTo d))) ≤ meanAct (N.base.menuAt s) (q m s) fun a =>
            1 * N.after (N.endMean e (keepTo d)) s a + 1 * δ :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
          (by linarith [(abs_le.1 (hn.move past s hs a ha _ hF)).2]) (hp.1 a)
      rw [meanAct_lin, meanAct_const hp, one_mul, one_mul] at h2
      exact h2
    linarith [hY s hs _ hp, h.pays m s trivial hs]

end OpenHier

namespace Team

open OpenHier

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] {M : Rb → OpenHier H A (Rb → Act) ι St}
  {K : OpenHier H A (Rb → Act) ι St} {c : Sit ι St → Rb → Act} {u : Rb → J → ℝ}
  {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
  {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
  {W : World ι St (Rb → Act)} {len : Sit ι St → ℕ} {e : Sit ι St → ℝ} {δ : Rb → ℝ} {δ' : ℝ}

variable (T) in
/-- **What a robot pays for its lottery by its own model** `M i` of what follows an action, if a
common table `F` says how bad each situation is.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `T`: the team
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `M`: the model of each robot
* `F`: the common table: how bad each situation is
* `c`: the arrangement: each robot's part of the plan
* `s`: the situation
* `i`: the robot
* `r`: its lottery

The result is a number. -/
noncomputable def lotBy (M : Rb → OpenHier H A (Rb → Act) ι St) (F : Sit ι St → ℝ)
    (c : Sit ι St → Rb → Act) (s : Sit ι St) (i : Rb) (r : Act → ℝ) : ℝ :=
  lotCharge (T.menu s) (fun p => meanAct (T.hier.base.menuAt s) p ((M i).after F s)) (c s) i r

/-- **Robots with different models that share a table of risks.** Each robot pays for its lottery by
its own model, which is wrong by at most `δ i` in each step, and the table is made with one more
model, which is wrong by at most `δ'`. Then the chance of the outcome in the world is at most the
one in the table plus what all accounts hold plus `2 ∑ δ i + δ'` for each step.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the types of the team, as in `Team`; `J` are
  the names of the accounts (implicit)
* `T`: the team (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `M`: the model of each robot (implicit)
* `K`, `hK`, `hKS`: the model with which the table is made; it is lawful
* `c`: the arrangement: each robot's part of the plan (implicit)
* `u`: what one unit of each account of each robot is worth (implicit)
* `y`: what each robot pays for its lottery in each account (implicit)
* `f`: the behaviour: for what all accounts hold and each situation, a lottery and a payment of each
  robot (implicit)
* `W`: the world: what really follows, given all that has happened (implicit)
* `len`, `hW`: how many steps are left at most; each step in the world leaves fewer
* `e`, `he`: what is counted at the end, a number from 0 to 1; for example 1 if the outcome has
  occurred, and else 0
* `δ`, `hd0`, `hd`: the error of each robot's model in one step
* `δ'`, `hd0'`, `hd'`: the error of the model of the table in one step
* `hT`: the laws of the team
* `hf`, `hKf`: all models speak about the same situations and menus
* `hc`: each robot's part is on its menu
* `h`: each robot can afford what it does
* `hu`: no unit has a negative worth
* `j`: the account (implicit)
* `hy`: in the account `j` each robot pays at least what its own model and the common table say
* `m`: what the accounts hold at the start
* `s`: the situation
* `past`: what has happened before

The result is an inequality. -/
theorem Affords.harm_world (hT : T.Ok) (hf : ∀ i, SameFrame T.hier (M i)) (hW : W.Runs T.hier len)
    (hd0 : ∀ i, 0 ≤ δ i) (hd : ∀ i, W.Near (M i) (δ i)) (hK : K.Ok) (hKS : K.Sound)
    (hKf : SameFrame T.hier K) (hd0' : 0 ≤ δ') (hd' : W.Near K δ')
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i) (he : ∀ s, 0 ≤ e s ∧ e s ≤ 1)
    (h : T.Affords u y f) (hu : ∀ i j, 0 ≤ u i j) {j : J}
    (hy : ∀ s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      T.lotBy M (riskBy K c e) c s i r ≤ y j s i r)
    (m : Rb → J → ℕ) (s : Sit ι St) (past : List (Sit ι St)) :
    T.hier.endIn (W.events T.hier fun past => lots f (T.hier.memNow (spent f) m past)) len e s
        past ≤ riskBy K c e s + ∑ i, u i j * T.hier.memNow (spent f) m past i j +
          len s * (2 * ∑ i, δ i + δ') := by
  have hr := riskBy_range hT hK hKS hKf hc he
  have hst := fun past s => riskBy_step hT hK hKS hKf hc he hd' past s
  have hD := sum_nonneg fun i (_ : i ∈ univ) => hd0 i
  refine world_le hW (fun m s hs => hT.laws hs fun i => (h m s hs i).1) (F := riskBy K c e)
    (left := fun m => ∑ i, u i j * m i j) (ρ := 2 * ∑ i, δ i + δ')
    (fun m => sum_nonneg fun i _ => mul_nonneg (hu i j) (Nat.cast_nonneg _))
    (by linarith) (fun s hs => (riskBy_ended hKf hs).ge)
    (fun past s μ hμ => by linarith [(abs_le.1 ((hst past s).1 μ hμ)).2])
    (fun past m s hs => ?_) m s past
  have hm := hT.menu s hs
  have hcont : ∀ g : (Rb → Act) → ℝ, ContinuousOn (fun p : (Rb → Act) → ℝ =>
      meanAct (T.hier.base.menuAt s) p g) (lawsOn (Fintype.piFinset (T.menu s)).toList) := fun g =>
    (continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const).continuousOn
  have hlaw : (fun i => (f m s i).1) ∈ lawsOf (T.menu s) := fun i => (h m s hs i).1
  have h1 := rise_le_lotCharge (hcont fun a => Meas.expect (W.move past s a) (riskBy K c e))
    (hc s hs) hlaw
  have h2 : ∀ i, lotCharge (T.menu s) (fun p => meanAct (T.hier.base.menuAt s) p fun a =>
      Meas.expect (W.move past s a) (riskBy K c e)) (c s) i (f m s i).1 ≤
        u i j * (f m s i).2 j + 2 * δ i := fun i => by
    refine (lotCharge_le_add (hcont _) (hcont ((M i).after (riskBy K c e) s)) (hc s hs) (hlaw i)
      (hd0 i) fun p hp => ?_).trans (add_le_add_left ((hy s hs i _ (hlaw i)).trans
        ((h m s hs i).2.1 j)) _)
    rw [← hm] at hp
    have h3 : |meanAct (T.hier.base.menuAt s) p (fun a => Meas.expect (W.move past s a)
        (riskBy K c e)) - meanAct (T.hier.base.menuAt s) p ((M i).after (riskBy K c e) s)| ≤
          meanAct (T.hier.base.menuAt s) p fun _ => δ i := by
      unfold HierProposal.meanAct
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a ha => ?_)
      rw [← mul_sub, abs_mul, abs_of_nonneg (hp.1 a)]
      exact mul_le_mul_of_nonneg_left (after_error (hf i) (hd i) past hs ha hr) (hp.1 a)
    rwa [meanAct_const hp] at h3
  have h4 : meanAct (T.hier.base.menuAt s) (joint (sure (c s))) (fun a =>
      Meas.expect (W.move past s a) (riskBy K c e)) =
        Meas.expect (W.move past s (c s)) (riskBy K c e) := by
    rw [hm]
    exact meanAct_arranged (hc s hs) _
  have h5 := (abs_le.1 ((hst past s).2 hs)).2
  have h6 := sum_le_sum fun i (_ : i ∈ univ) => h2 i
  have h7 : ∀ i, u i j * ((spent f m s i j : ℕ) : ℝ) = u i j * m i j - u i j * (f m s i).2 j :=
    fun i => by rw [spent, Nat.cast_sub ((h m s hs i).2.2 j), mul_sub]
  rw [h4] at h1
  rw [sum_add_distrib, ← mul_sum] at h6
  simp only [h7, sum_sub_distrib]
  show meanAct _ (joint fun i => (f m s i).1) _ + _ ≤ _
  linarith

end Team

end SafeAgents
