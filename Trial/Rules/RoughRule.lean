import Trial.Rules.RoughHier

/-!
# How far off the metric and the robot are if the model is only roughly right

Two hierarchies are nearly the same (`Near`, `RoughHier.lean`): each discounted chance of a single
step is right up to the factor `2^ε`, and the values at the edge are right up to `ε₀` bits. Let `n`
be the rank of a situation, that is, at most `n` steps are left.

* **The robot does the same in both** (`near_fixed`). Each individual power and the power of all are
  right up to `ε₀ + n ε` bits, and the long-term level up to `1 + 1/η` times as much. The errors add
  up over the steps, whatever `ζ` and `ξ` are.
* **The robot follows the rule of the note in each of them**, `π_r(a|s) ∝ 2^{β Q_r(s,a)}`
  (`near_rule`). Now its behaviour reacts to the errors as well. The bound is `λ^n (ε₀ + n ε)` with
  `λ = 1 + 2β(1 + 1/η)` (`bound`, `swing`), and every probability is right up to the factor 2 to the
  power of this bound.
* If the errors go to 0, the behaviour goes to the behaviour in the right model (`rule_tendsto`).

A robot that always takes the action with the greatest value has no bound of this kind: where two
actions are worth the same, the smallest error decides which one it takes.
-/

namespace SafeAgents
namespace Rough

open Hierarchy Constrained Finset

variable {H A Ar ι : Type} {St : ι → Type} {N N' : OpenHier H A Ar ι St} {ε ε₀ : ℝ}

/-- the long-term level from the value `V_L`.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `[Fintype H]`: finitely many players
* `N`: the hierarchy with its numbers
* `p`: the policy of the robot
* `s`: the situation

The result is the equation. -/
theorem L_eq [Fintype H] (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    N.L p s = levelL N.par.η (N.VL p s) := rfl

/-- **if the robot does the same in both hierarchies, the error `ε₀ + n ε` is enough.**

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the hierarchy with its numbers (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `hε`: `0 ≤ ε`
* `h0`: `0 ≤ ε₀`

The result: this list grows fast enough. -/
theorem growth_fixed (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) :
    Growth N ε ε₀ (fun n => ε₀ + n * ε) fun _ => 0 where
  small := hε
  edge := h0
  start := by simp
  rob _ := le_rfl
  step n := by push_cast; linarith

/-- all levels of the metric at once, for any list of errors that grows fast enough.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers (implicit)
* `N'`: the second hierarchy (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is at least one player
* `h`: `Near N N' ε ε₀`
* `hN`: `N.Ok`
* `hN'`: `N'.Ok`
* `hS`: `N.Sound`
* `hS'`: `N'.Sound`
* `hξ`: `0 < N.par.ξ`
* `hη`: `0 < N.par.η`
* `E`: the allowed error, for each number of steps left (implicit)
* `r`: the error in bits of the robot's probabilities, for each number of steps left (implicit)
* `hE`: `Growth N ε ε₀ E r`
* `p`: the policy of the robot in the first hierarchy (implicit)
* `p'`: its policy in the second one (implicit)
* `hp`: `N.Laws p`
* `hp'`: `N.Laws p'`
* `n`: a rank below which the policies are known to be nearly the same (implicit)
* `hr`: `∀ (s : Sit ι St), N.Moves s → N.base.rank s < n → ∀ a ∈ N.base.menuAt s, Upto (r
  (N.base.rank s)) (p s a) (p' s a)`
* `s`: the situation
* `hs`: `N.base.rank s < n`

The result: in a situation of rank `n` the individual powers and the power of all are right up to `E
n` bits, and the long-term level up to `(1 + 1/η) E n` bits. -/
theorem levels_upto [Fintype H] [Nonempty H] (h : Near N N' ε ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) {E r : ℕ → ℝ}
    (hE : Growth N ε ε₀ E r) {p p' : Sit ι St → Ar → ℝ} (hp : N.Laws p) (hp' : N.Laws p')
    {n : ℕ} (hr : ∀ s, N.Moves s → N.base.rank s < n → ∀ a ∈ N.base.menuAt s,
      Upto (r (N.base.rank s)) (p s a) (p' s a)) (s : Sit ι St) (hs : N.base.rank s < n) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤ E (N.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤ E (N.base.rank s) ∧
        |N.L p s - N'.L p' s| ≤ (1 + 1 / N.par.η) * E (N.base.rank s) := by
  refine ⟨fun j => ?_, P_upto h hN hN' hS hS' hξ hE hp hp' hr s hs, ?_⟩
  · exact (levelI_upto hS.zeta (zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s))
      (zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' (h.laws.2 hp') j s))).2
        (V_upto h hN hN' hS hS' hE hp hp' hr j s hs)
  · rw [L_eq, L_eq, h.par, levelL_upto hη (OpenHier.VL_pos hN hS hp s)
      (OpenHier.VL_pos hN' hS' (h.laws.2 hp') s)]
    have e : N.par.η * ((1 + 1 / N.par.η) * E (N.base.rank s)) =
        (1 + N.par.η) * E (N.base.rank s) := by
      field_simp
      ring
    rw [e]
    exact VL_upto h hN hN' hS hS' hξ hη hE hp hp' hr s hs

/-- **A model that is only roughly right, with a fixed behaviour of the robot: the errors of the
single steps add up.** If each discounted chance is right up to `2^ε`, a situation with at most `n`
steps left has all individual powers and the power of all right up to `ε₀ + n ε` bits. This does not
depend on `ζ` or `ξ`.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers (implicit)
* `N'`: the second hierarchy (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is at least one player
* `h`: `Near N N' ε ε₀`
* `hN`: `N.Ok`
* `hN'`: `N'.Ok`
* `hS`: `N.Sound`
* `hS'`: `N'.Sound`
* `hξ`: `0 < N.par.ξ`
* `hη`: `0 < N.par.η`
* `hε`: `0 ≤ ε`
* `h0`: `0 ≤ ε₀`
* `p`: the policy of the robot, the same in both hierarchies (implicit)
* `hp`: `N.Laws p`
* `s`: the situation

The result: the three bounds, for each individual power, the power of all and the long-term level.
-/
theorem near_fixed [Fintype H] [Nonempty H] (h : Near N N' ε ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p j s)| ≤
        ε₀ + N.base.rank s * ε) ∧
      |N.P p s - N'.P p s| ≤ ε₀ + N.base.rank s * ε ∧
        |N.L p s - N'.L p s| ≤ (1 + 1 / N.par.η) * (ε₀ + N.base.rank s * ε) :=
  levels_upto h hN hN' hS hS' hξ hη (growth_fixed hε h0) hp hp
    (fun s hs _ a _ => upto_self le_rfl ((hp s hs).1 a)) s (Nat.lt_succ_self _)

/-- the factor `λ = 1 + 2β(1 + 1/η)` by which the bound grows in each step, because the behaviour
reacts to errors in later values.

* `m`: the numbers of the metric

The result is a number. -/
noncomputable def swing (m : MetricPar) : ℝ := 1 + 2 * m.β * (1 + 1 / m.η)

/-- **the bound in bits for a robot that follows the rule**: `λ^n (ε₀ + n ε)`.

* `m`: the numbers of the metric
* `ε`: the error of a single step, in bits
* `ε₀`: the error at the edge of the hierarchy, in bits
* `n`: the number of steps left

The result is a number. -/
noncomputable def bound (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) : ℝ := swing m ^ n * (ε₀ + n * ε)

/-- the error in bits of the robot's probabilities in a situation of rank `n`; for the rank 0 there
is no choice.

* `m`: the numbers of the metric
* `ε`: the error of a single step, in bits
* `ε₀`: the error at the edge of the hierarchy, in bits

The result is a number. -/
noncomputable def ruleError (m : MetricPar) (ε ε₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 2 * (m.β * ((ε + (1 + m.η) * bound m ε ε₀ n) / m.η))

/-- the factor is at least 1.

* `m`: the numbers of the metric (implicit)
* `hβ`: `0 ≤ m.β`
* `hη`: `0 < m.η`

The result is the inequality. -/
theorem one_le_swing {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) : 1 ≤ swing m := by
  have := one_div_pos.2 hη
  have : 0 ≤ 2 * m.β * (1 + 1 / m.η) := by positivity
  unfold swing
  linarith

/-- the bound grows fast enough to hold the error of a step and that of the robot's probabilities.

* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits
* `m`: the numbers of the metric (implicit)
* `hβ`: `0 ≤ m.β`
* `hη`: `0 < m.η`
* `hε`: `0 ≤ ε`
* `n`: the number of steps left

The result is the inequality. -/
theorem ruleError_le (ε₀ : ℝ) {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε)
    (n : ℕ) : bound m ε ε₀ n + (ε + ruleError m ε ε₀ (n + 1)) ≤ bound m ε ε₀ (n + 1) := by
  have c0 : 0 ≤ 2 * m.β * (1 + 1 / m.η) := by
    have := one_div_pos.2 hη
    positivity
  have c1 := one_le_swing hβ hη
  have e : ruleError m ε ε₀ (n + 1) =
      2 * m.β / m.η * ε + 2 * m.β * (1 + 1 / m.η) * bound m ε ε₀ n := by
    unfold ruleError
    field_simp
    ring
  have e2 : 2 * m.β / m.η * ε ≤ 2 * m.β * (1 + 1 / m.η) * ε := by
    refine mul_le_mul_of_nonneg_right ?_ hε
    have : 2 * m.β * (1 + 1 / m.η) = 2 * m.β + 2 * m.β / m.η := by field_simp
    linarith
  have e3 : bound m ε ε₀ (n + 1) = swing m * (bound m ε ε₀ n + swing m ^ n * ε) := by
    unfold bound
    push_cast
    ring
  have e4 : ε ≤ swing m ^ n * ε := le_mul_of_one_le_left hε (one_le_pow₀ c1)
  have e5 : swing m * (bound m ε ε₀ n + ε) ≤ bound m ε ε₀ (n + 1) := by
    rw [e3]
    exact mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans c1)
  have e6 : swing m * (bound m ε ε₀ n + ε) = bound m ε ε₀ n + ε +
      (2 * m.β * (1 + 1 / m.η) * ε + 2 * m.β * (1 + 1 / m.η) * bound m ε ε₀ n) := by
    unfold swing
    ring
  rw [e]
  linarith

/-- the bound is not negative.

* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `m`: the numbers of the metric (implicit)
* `hβ`: `0 ≤ m.β`
* `hη`: `0 < m.η`
* `hε`: `0 ≤ ε`
* `h0`: `0 ≤ ε₀`
* `n`: the number of steps left

The result is the inequality. -/
theorem bound_nonneg {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀)
    (n : ℕ) : 0 ≤ bound m ε ε₀ n :=
  mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_swing hβ hη)) n) (by positivity)

/-- **for a robot that follows the rule, the list `bound` grows fast enough.**

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the hierarchy with its numbers (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `hβ`: `0 ≤ N.par.β`
* `hη`: `0 < N.par.η`
* `hε`: `0 ≤ ε`
* `h0`: `0 ≤ ε₀`

The result is the statement on the list. -/
theorem growth_rule (hβ : 0 ≤ N.par.β) (hη : 0 < N.par.η) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) :
    Growth N ε ε₀ (bound N.par ε ε₀) (ruleError N.par ε ε₀) where
  small := hε
  edge := h0
  start := by simp [bound]
  rob n := by
    cases n with
    | zero => exact le_rfl
    | succ n =>
      have := bound_nonneg hβ hη hε h0 n
      unfold ruleError
      positivity
  step := ruleError_le ε₀ hβ hη hε

/-- a robot that follows the rule takes each action with the probability of the soft rule, from the
values of its own behaviour.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the hierarchy with its numbers (implicit)
* `[Fintype H]`: finitely many players
* `p`: the policy of the robot (implicit)
* `hc`: `N.Consistent p`
* `s`: the situation (implicit)
* `hs`: `N.Moves s`
* `a`: an action of the robot

The result is the equation. -/
theorem consistent_soft [Fintype H] {p : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    {s : Sit ι St} (hs : N.Moves s) (a : Ar) :
    p s a = softRule (N.base.menuAt s) N.par.β (N.Q p s) a := by
  rw [hc s hs a]
  cases s <;> rfl

/-- what follows the rule is a policy.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the hierarchy with its numbers (implicit)
* `[Fintype H]`: finitely many players
* `hN`: `N.Ok`
* `p`: the policy of the robot (implicit)
* `hc`: `N.Consistent p`

The result is the statement on `p`. -/
theorem consistent_laws [Fintype H] (hN : N.Ok) {p : Sit ι St → Ar → ℝ} (hc : N.Consistent p) :
    N.Laws p := fun s hs => (((OpenHier.consistent_iff hN p).1 hc) s hs).1

/-- an expected value of something positive is positive.

* `α`: the possible results (implicit)
* `μ`: the law (implicit)
* `hμ`: `μ.IsProb`
* `f`: a number for each result (implicit)
* `hf`: `∀ (a : α), 0 < f a`

The result is the inequality. -/
theorem expect_pos {α : Type} {μ : Meas ℝ α} (hμ : Meas.IsProb μ) {f : α → ℝ}
    (hf : ∀ a, 0 < f a) : 0 < Meas.expect μ f := by
  obtain ⟨a, ha⟩ := exists_mem hμ
  rw [expect_eq_sum μ f subset_rfl]
  refine sum_pos (fun b hb => mul_pos (lt_of_le_of_ne (hμ.1 b) ?_) (hf b)) ⟨a, ha⟩
  exact (Finsupp.mem_support_iff.1 hb).symm

/-- the probabilities of the two robots are right up to the factor `2^(ruleError)`, by induction
over the steps that are left.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers (implicit)
* `N'`: the second hierarchy (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is at least one player
* `h`: `Near N N' ε ε₀`
* `hN`: `N.Ok`
* `hN'`: `N'.Ok`
* `hS`: `N.Sound`
* `hS'`: `N'.Sound`
* `hξ`: `0 < N.par.ξ`
* `hη`: `0 < N.par.η`
* `hβ`: `0 ≤ N.par.β`
* `hε`: `0 ≤ ε`
* `h0`: `0 ≤ ε₀`
* `p`: a policy that follows the rule in the first hierarchy (implicit)
* `p'`: a policy that follows the rule in the second one (implicit)
* `hc`: `N.Consistent p`
* `hc'`: `N'.Consistent p'`
* `n`: the rank below which the statement holds
* `s`: the situation

The result is the statement for all situations of a rank below `n` in which the robot has a choice.
-/
theorem policies_upto [Fintype H] [Nonempty H] (h : Near N N' ε ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (n : ℕ) : ∀ s, N.Moves s → N.base.rank s < n →
      ∀ a ∈ N.base.menuAt s, Upto (ruleError N.par ε ε₀ (N.base.rank s)) (p s a) (p' s a) := by
  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  induction n with
  | zero => exact fun s _ hs => absurd hs (Nat.not_lt_zero _)
  | succ n ih =>
    intro s hM hs a ha
    have hM' := (h.moves s).2 hM
    rw [consistent_soft hc hM, consistent_soft hc' hM', h.menuAt s, h.par]
    obtain ⟨m, hm⟩ : ∃ m, N.base.rank s = m + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos (rank_moves hN hS hM)).symm⟩
    rw [hm]
    refine softRule_upto hβ (fun b hb => ?_) ha
    cases s with
    | nil => exact absurd hM.2 (by simp [Hierarchy.atEdge])
    | cons ix up =>
      have ht : (N.base.model ix.1).terminal ix.2 = false := hM.2
      have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
      have hb' : b ∈ (N'.base.model ix.1).robotMenu ix.2 := (h.menu _ _).symm ▸ hb
      rw [OpenHier.Q_eq hN, OpenHier.Q_eq hN', h.par, levelL_upto hη
        (expect_pos (hS.move _ _ ht b hb) fun _ => OpenHier.VL_pos hN hS hp _)
        (expect_pos (hS'.move _ _ ht' b hb') fun _ =>
          OpenHier.VL_pos hN' hS' (h.laws.2 hp') _), mul_div_cancel₀ _ hη.ne', add_comm ε]
      refine Upto.trans (expect_upto (hS.move _ _ ht b hb).1 fun x hx => ?_)
        (h.land ix.1 ix.2 ht b hb (fun x' => N'.VL p' ((⟨ix.1, x'⟩ : Σ i, St i) :: up))
          fun x' => (OpenHier.VL_pos hN' hS' (h.laws.2 hp') _).le)
      have hl : N.base.rank ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) < m + 1 :=
        hm ▸ hN.act ix.1 ix.2 up hM.1 ht b hb x hx
      have hl' : N.base.rank ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) < n :=
        hl.trans_le (hm ▸ Nat.lt_succ_iff.1 hs)
      refine (VL_upto h hN hN' hS hS' hξ hη (growth_rule hβ hη hε h0) hp hp' ih _ hl').mono
        (OpenHier.VL_pos hN hS hp _).le (OpenHier.VL_pos hN' hS' (h.laws.2 hp') _).le ?_
      exact mul_le_mul_of_nonneg_left ((growth_rule hβ hη hε h0).mono (Nat.lt_succ_iff.1 hl))
        (by linarith)

/-- **A model that is only roughly right, with a robot that follows the rule of the note: the error
stays bounded.** In each of the two models the robot follows the rule for that model. In a situation
with at most `n` steps left the individual powers and the power of all are right up to `λ^n (ε₀ + n
ε)` bits, and so are the robot's probabilities, up to 2 to this power.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers (implicit)
* `N'`: the second hierarchy (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is at least one player
* `h`: `Near N N' ε ε₀`
* `hN`: `N.Ok`
* `hN'`: `N'.Ok`
* `hS`: `N.Sound`
* `hS'`: `N'.Sound`
* `hξ`: `0 < N.par.ξ`
* `hη`: `0 < N.par.η`
* `hβ`: `0 ≤ N.par.β`
* `hε`: `0 ≤ ε`
* `h0`: `0 ≤ ε₀`
* `p`: a policy that follows the rule in the first hierarchy (implicit)
* `p'`: a policy that follows the rule in the second one (implicit)
* `hc`: `N.Consistent p`
* `hc'`: `N'.Consistent p'`
* `s`: the situation

The result: the bounds for each individual power, for the power of all, for the long-term level and
for each probability of the robot. -/
theorem near_rule [Fintype H] [Nonempty H] (h : Near N N' ε ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        bound N.par ε ε₀ (N.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤ bound N.par ε ε₀ (N.base.rank s) ∧
        |N.L p s - N'.L p' s| ≤ (1 + 1 / N.par.η) * bound N.par ε ε₀ (N.base.rank s) ∧
          (N.Moves s → ∀ a ∈ N.base.menuAt s,
            Upto (bound N.par ε ε₀ (N.base.rank s)) (p s a) (p' s a)) := by
  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  have hr := policies_upto h hN hN' hS hS' hξ hη hβ hε h0 hc hc' (N.base.rank s + 1)
  obtain ⟨h1, h2, h3⟩ := levels_upto h hN hN' hS hS' hξ hη (growth_rule hβ hη hε h0) hp hp' hr s
    (Nat.lt_succ_self _)
  refine ⟨h1, h2, h3, fun hM a ha => (hr s hM (Nat.lt_succ_self _) a ha).mono ((hp s hM).1 a)
    ((hp' s hM).1 a) ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, N.base.rank s = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (rank_moves hN hS hM)).symm⟩
  rw [hm]
  have := ruleError_le ε₀ (m := N.par) hβ hη hε m
  have := bound_nonneg (m := N.par) hβ hη hε h0 m
  linarith

/-- **if the models get better and better, the behaviour goes to the behaviour in the right model.**

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the hierarchy that is right (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is at least one player
* `M`: the models of it: a sequence of hierarchies (implicit)
* `ε`: the error of a single step in each of them, in bits (implicit)
* `ε₀`: the error at the edge in each of them, in bits (implicit)
* `h`: `∀ (k : ℕ), Near N (M k) (ε k) (ε₀ k)`
* `hN`: `N.Ok`
* `hM`: `∀ (k : ℕ), (M k).Ok`
* `hS`: `N.Sound`
* `hS'`: `∀ (k : ℕ), (M k).Sound`
* `hξ`: `0 < N.par.ξ`
* `hη`: `0 < N.par.η`
* `hβ`: `0 ≤ N.par.β`
* `hε`: `∀ (k : ℕ), 0 ≤ ε k`
* `h0`: `∀ (k : ℕ), 0 ≤ ε₀ k`
* `ht`: `Filter.Tendsto ε Filter.atTop (nhds 0)`
* `ht0`: `Filter.Tendsto ε₀ Filter.atTop (nhds 0)`
* `p`: a policy that follows the rule in the right hierarchy (implicit)
* `p'`: for each model, a policy that follows the rule in it (implicit)
* `hc`: `N.Consistent p`
* `hc'`: `∀ (k : ℕ), (M k).Consistent (p' k)`
* `s`: the situation (implicit)
* `hs`: `N.Moves s`
* `a`: an action of the robot (implicit)
* `ha`: `a ∈ N.base.menuAt s`

The result: the probability of each action converges. -/
theorem rule_tendsto [Fintype H] [Nonempty H] {M : ℕ → OpenHier H A Ar ι St} {ε ε₀ : ℕ → ℝ}
    (h : ∀ k, Near N (M k) (ε k) (ε₀ k)) (hN : N.Ok) (hM : ∀ k, (M k).Ok) (hS : N.Sound)
    (hS' : ∀ k, (M k).Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : ∀ k, 0 ≤ ε k) (h0 : ∀ k, 0 ≤ ε₀ k) (ht : Filter.Tendsto ε Filter.atTop (nhds 0))
    (ht0 : Filter.Tendsto ε₀ Filter.atTop (nhds 0)) {p : Sit ι St → Ar → ℝ}
    {p' : ℕ → Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : ∀ k, (M k).Consistent (p' k))
    {s : Sit ι St} (hs : N.Moves s) {a : Ar} (ha : a ∈ N.base.menuAt s) :
    Filter.Tendsto (fun k => p' k s a) Filter.atTop (nhds (p s a)) := by
  have hb : Filter.Tendsto (fun k => bound N.par (ε k) (ε₀ k) (N.base.rank s)) Filter.atTop
      (nhds 0) := by
    have := ((ht0.add (ht.const_mul (N.base.rank s : ℝ))).const_mul
      (swing N.par ^ N.base.rank s))
    simpa [bound] using this
  have hu := fun k => (near_rule (h k) hN (hM k) hS (hS' k) hξ hη hβ (hε k) (h0 k) hc (hc' k)
    s).2.2.2 hs a ha
  have p2 : ∀ x : ℝ, (0 : ℝ) < 2 ^ x := fun x => Real.rpow_pos_of_pos two_pos x
  have c1 : Filter.Tendsto (fun k => (2 : ℝ) ^ (-bound N.par (ε k) (ε₀ k) (N.base.rank s)) * p s a)
      Filter.atTop (nhds (p s a)) := by
    have := ((Real.continuous_const_rpow two_ne_zero).tendsto (-0)).comp hb.neg
    simpa using this.mul_const (p s a)
  have c2 : Filter.Tendsto (fun k => (2 : ℝ) ^ (bound N.par (ε k) (ε₀ k) (N.base.rank s)) * p s a)
      Filter.atTop (nhds (p s a)) := by
    have := ((Real.continuous_const_rpow two_ne_zero).tendsto 0).comp hb
    simpa using this.mul_const (p s a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le c1 c2 (fun k => ?_) fun k => (hu k).2
  have := (hu k).1
  show (2 : ℝ) ^ (-bound N.par (ε k) (ε₀ k) (N.base.rank s)) * p s a ≤ p' k s a
  rw [Real.rpow_neg two_pos.le, inv_mul_le_iff₀ (p2 _)]
  exact this

end Rough
end SafeAgents
