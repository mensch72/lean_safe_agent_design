import SafeAgents.Rules.HierOwn
import Trial.Power.RoughNumbers

/-!
# Two hierarchies whose chances are nearly the same

How far off is the metric if the model is only roughly right? Here two hierarchies `N` and `N'` have
the same models, states, menus, waypoints, volumes and numbers, but different chances and durations.
`Near N N' ε ε₀` says that each discounted chance of a single step is right up to the factor `2^ε`,
and that the values at the edge of the hierarchy are right up to `ε₀` bits. A step that enters or
leaves a finer model is counted linearly in the metric. Its chances therefore have to be right up to
`2^(min(ζ,1) ε)`.

The three theorems of this file follow the error through the metric, from the end of the play
backwards. The robot's behaviour may differ as well: in a situation of rank `n` (there are at most
`n` steps left) its probabilities are right up to `2^(r n)`. Then all levels are right up to `E n`
bits, for every list `E` that grows by at least `ε + r (n+1)` in each step (`Growth`).

* `V_upto`: the counts `V_h`, so that the individual powers are right up to `E n` bits.
* `P_upto`: the power of all.
* `VL_upto`: the value `V_L`, from which the long-term level is computed.

`RoughRule.lean` puts in the two cases: the robot does the same in both hierarchies, or it follows
the rule of the note in each of them.
-/

namespace SafeAgents
namespace Rough

open Hierarchy Constrained Finset

variable {H A Ar ι : Type} {St : ι → Type}

/-- **The two hierarchies differ only in chances and durations, and these are nearly the same.**

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers
* `N'`: the second hierarchy
* `ε`: the error of a single step, in bits
* `ε₀`: the error at the edge of the hierarchy, in bits

The result is the statement that all of the following hold. -/
structure Near (N N' : OpenHier H A Ar ι St) (ε ε₀ : ℝ) : Prop where
  /-- the numbers of the metric are the same -/
  par : N'.par = N.par
  /-- the same humans count -/
  humans : N'.base.humans = N.base.humans
  /-- a finer model is entered or left in the same situations -/
  hand_none : ∀ s, N.base.hand s = none ↔ N'.base.hand s = none
  /-- the chances where a step then leads are right up to `2^(min(ζ,1) ε)`; the metric is linear in
  them -/
  hand_law : ∀ s μ μ', N.base.hand s = some μ → N'.base.hand s = some μ' →
    LawUpto (min N.par.ζ 1 * ε) μ μ'
  /-- the plays end in the same states -/
  terminal : ∀ i x, (N'.base.model i).terminal x = (N.base.model i).terminal x
  /-- the robot has the same actions in each state -/
  menu : ∀ i x, (N'.base.model i).robotMenu x = (N.base.model i).robotMenu x
  /-- each human has the same waypoints -/
  ways : ∀ i h x, (N'.base.model i).ways h x = (N.base.model i).ways h x
  /-- the waypoints have the same volumes -/
  volume : ∀ i h y, (N'.base.model i).wayW h y = (N.base.model i).wayW h y
  /-- the discounted chance `E[e^{−ω_H D} 1{…}]` that a move ends at the waypoint `y`, while the
  human aims at it, is right up to `2^ε` for each action of the robot -/
  aim : ∀ i h x y a, Upto ε (Meas.expect (N.aimOf i h x y a) (expFactor N.par.ωH))
    (Meas.expect (N'.aimOf i h x y a) (expFactor N.par.ωH))
  /-- what a move of the robot is worth, with a rate `u` during the move and a value `v` after it,
  is right up to `2^ε`, whatever `u` and `v` are -/
  move : ∀ i x, (N.base.model i).terminal x = false → ∀ a ∈ (N.base.model i).robotMenu x,
    ∀ (u : ℝ) (v : St i → ℝ), 0 ≤ u → (∀ x', 0 ≤ v x') →
      Upto ε
        (Meas.expect ((N.base.model i).moveLawOf x a) fun m =>
          u * stayExp N.par.ωr m.1 + expFactor N.par.ωr m.1 * v m.2)
        (Meas.expect ((N'.base.model i).moveLawOf x a) fun m =>
          u * stayExp N.par.ωr m.1 + expFactor N.par.ωr m.1 * v m.2)
  /-- the expected value of what comes after a move is right up to `2^ε`, whatever the value is -/
  land : ∀ i x, (N.base.model i).terminal x = false → ∀ a ∈ (N.base.model i).robotMenu x,
    ∀ v : St i → ℝ, (∀ x', 0 ≤ v x') →
      Upto ε (Meas.expect ((N.base.model i).moveLawOf x a) fun m => v m.2)
        (Meas.expect ((N'.base.model i).moveLawOf x a) fun m => v m.2)
  /-- the counts at the edge of the hierarchy are right up to `ε₀` bits of power -/
  edgeV : ∀ h s, Upto (N.par.ζ * ε₀) (N.edgeV h s) (N'.edgeV h s)
  /-- so are the values of `V_L` there, up to `(1 + η) ε₀` -/
  edgeVL : ∀ s, Upto ((1 + N.par.η) * ε₀) (N.edgeVL s) (N'.edgeVL s)

variable {N N' : OpenHier H A Ar ι St} {ε ε₀ : ℝ}

/-- the edges of the two hierarchies are the same.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers (implicit)
* `N'`: the second hierarchy (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `h`: `Near N N' ε ε₀`
* `s`: the situation

The result is the equation. -/
theorem Near.atEdge (h : Near N N' ε ε₀) (s : Sit ι St) : N'.base.atEdge s = N.base.atEdge s := by
  cases s with
  | nil => rfl
  | cons ix up => exact h.terminal ix.1 ix.2

/-- the robot has the same actions in both.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers (implicit)
* `N'`: the second hierarchy (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `h`: `Near N N' ε ε₀`
* `s`: the situation

The result is the equation. -/
theorem Near.menuAt (h : Near N N' ε ε₀) (s : Sit ι St) : N'.base.menuAt s = N.base.menuAt s := by
  cases s with
  | nil => rfl
  | cons ix up => exact h.menu ix.1 ix.2

/-- the robot has a choice in the same situations.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers (implicit)
* `N'`: the second hierarchy (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `h`: `Near N N' ε ε₀`
* `s`: the situation

The result is the equivalence. -/
theorem Near.moves (h : Near N N' ε ε₀) (s : Sit ι St) : N'.Moves s ↔ N.Moves s := by
  unfold OpenHier.Moves
  rw [h.atEdge s, ← h.hand_none s]

/-- a policy is possible in one hierarchy just if it is possible in the other.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers (implicit)
* `N'`: the second hierarchy (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `h`: `Near N N' ε ε₀`
* `p`: the policy (implicit)

The result is the equivalence. -/
theorem Near.laws (h : Near N N' ε ε₀) {p : Sit ι St → Ar → ℝ} : N'.Laws p ↔ N.Laws p := by
  unfold OpenHier.Laws
  refine forall_congr' fun s => ?_
  rw [h.moves s, h.menuAt s]

/-- **A list `E` of errors that grows fast enough with the number of steps left**: `E n` is allowed
in the situations of rank `n`, and `r n` is the error in bits of the robot's probabilities there.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the hierarchy with its numbers
* `ε`: the error of a single step, in bits
* `ε₀`: the error at the edge of the hierarchy, in bits
* `E`: the allowed error, for each number of steps left
* `r`: the error in bits of the robot's probabilities, for each number of steps left

The result is the statement that all of the following hold. -/
structure Growth (N : OpenHier H A Ar ι St) (ε ε₀ : ℝ) (E r : ℕ → ℝ) : Prop where
  /-- the error of a single step is not negative -/
  small : 0 ≤ ε
  /-- nor is the one at the edge -/
  edge : 0 ≤ ε₀
  /-- the list starts with at least the error at the edge -/
  start : ε₀ ≤ E 0
  /-- the errors of the robot's probabilities are not negative -/
  rob : ∀ n, 0 ≤ r n
  /-- each step adds the error of the chances and that of the robot's probabilities -/
  step : ∀ n, E n + (ε + r (n + 1)) ≤ E (n + 1)

/-- more steps left, more error.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the hierarchy with its numbers (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `E`: the allowed error, for each number of steps left (implicit)
* `r`: the error in bits of the robot's probabilities, for each number of steps left (implicit)
* `hE`: `Growth N ε ε₀ E r`

The result: `E` is monotone. -/
theorem Growth.mono {E r : ℕ → ℝ} (hE : Growth N ε ε₀ E r) : Monotone E :=
  monotone_nat_of_le_succ fun n => by
    have := hE.step n
    have := hE.rob (n + 1)
    have := hE.small
    linarith

/-- the allowed errors are not negative.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the hierarchy with its numbers (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `E`: the allowed error, for each number of steps left (implicit)
* `r`: the error in bits of the robot's probabilities, for each number of steps left (implicit)
* `hE`: `Growth N ε ε₀ E r`
* `n`: the number of steps left

The result is the inequality. -/
theorem Growth.nonneg {E r : ℕ → ℝ} (hE : Growth N ε ε₀ E r) (n : ℕ) : 0 ≤ E n :=
  hE.edge.trans (hE.start.trans (hE.mono (Nat.zero_le n)))

/-- under a law something can happen.

* `α`: the possible results (implicit)
* `μ`: the law (implicit)
* `hμ`: `μ.IsProb`

The result: some `a` has a positive chance. -/
theorem exists_mem {α : Type} {μ : Meas ℝ α} (hμ : Meas.IsProb μ) : ∃ a, a ∈ μ.support := by
  by_contra h
  have h0 : μ.support = ∅ := Finset.eq_empty_of_forall_notMem fun a ha => h ⟨a, ha⟩
  have h1 := hμ.2
  rw [Meas.mass_eq_expect, expect_eq_sum μ _ subset_rfl, h0, sum_empty] at h1
  exact zero_ne_one h1

/-- where a finer model is entered or left, there is at least one step left.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the hierarchy with its numbers (implicit)
* `hN`: `N.Ok`
* `hS`: `N.Sound`
* `s`: the situation (implicit)
* `μ`: the law of the hand-over (implicit)
* `hμ`: `N.base.hand s = some μ`

The result: the rank is positive. -/
theorem rank_hand (hN : N.Ok) (hS : N.Sound) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) : 0 < N.base.rank s := by
  obtain ⟨s', hs'⟩ := exists_mem (hS.handed s μ hμ)
  exact (Nat.zero_le _).trans_lt (hN.hand s μ hμ s' hs')

/-- where the robot has a choice, there is at least one step left.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the hierarchy with its numbers (implicit)
* `hN`: `N.Ok`
* `hS`: `N.Sound`
* `s`: the situation (implicit)
* `hs`: `N.Moves s`

The result: the rank is positive. -/
theorem rank_moves (hN : N.Ok) (hS : N.Sound) {s : Sit ι St} (hs : N.Moves s) :
    0 < N.base.rank s := by
  cases s with
  | nil => exact absurd hs.2 (by simp [Hierarchy.atEdge])
  | cons ix up =>
    obtain ⟨a, ha⟩ := hN.menu _ hs.1 hs.2
    obtain ⟨m, hm⟩ := exists_mem (hS.move ix.1 ix.2 hs.2 a ha)
    exact (Nat.zero_le _).trans_lt (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)

/-- an expected value of something that is not negative is not negative.

* `α`: the possible results (implicit)
* `μ`: the law (implicit)
* `hμ`: `μ.NonNeg`
* `f`: a number for each result (implicit)
* `hf`: `∀ a ∈ μ.support, 0 ≤ f a`

The result is the inequality. -/
theorem expect_nonneg {α : Type} {μ : Meas ℝ α} (hμ : Meas.NonNeg μ) {f : α → ℝ}
    (hf : ∀ a ∈ μ.support, 0 ≤ f a) : 0 ≤ Meas.expect μ f := by
  rw [expect_eq_sum μ f subset_rfl]
  exact sum_nonneg fun a ha => mul_nonneg (hμ a) (hf a ha)

/-- **the count of each person is right up to the factor `2^(ζ E n)`** in a situation of rank `n`,
for two policies whose probabilities are right up to `2^(r n)`.

* `H`: the human players (implicit)
* `A`: the players' own actions (implicit)
* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: for each model, its states (implicit)
* `N`: the first hierarchy with its numbers (implicit)
* `N'`: the second hierarchy (implicit)
* `ε`: the error of a single step, in bits (implicit)
* `ε₀`: the error at the edge of the hierarchy, in bits (implicit)
* `h`: `Near N N' ε ε₀`
* `hN`: `N.Ok`
* `hN'`: `N'.Ok`
* `hS`: `N.Sound`
* `hS'`: `N'.Sound`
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
* `j`: the human player
* `s`: the situation
* `hs`: `N.base.rank s < n`

The result: the two counts are right up to this factor. -/
theorem V_upto (h : Near N N' ε ε₀) (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound)
    {E r : ℕ → ℝ} (hE : Growth N ε ε₀ E r) {p p' : Sit ι St → Ar → ℝ}
    (hp : N.Laws p) (hp' : N.Laws p') {n : ℕ}
    (hr : ∀ s, N.Moves s → N.base.rank s < n → ∀ a ∈ N.base.menuAt s,
      Upto (r (N.base.rank s)) (p s a) (p' s a)) (j : H) (s : Sit ι St) (hs : N.base.rank s < n) :
    Upto (N.par.ζ * E (N.base.rank s)) (N.V p j s) (N'.V p' j s) := by
  have hm := hE.mono
  have hε := hE.small
  have hζ := hS.zeta
  have one : ∀ s, 0 ≤ N.V p j s := fun s => zero_le_one.trans (OpenHier.one_le_V hN hS hp j s)
  have one' : ∀ s, 0 ≤ N'.V p' j s := fun s =>
    zero_le_one.trans (OpenHier.one_le_V hN' hS' (h.laws.2 hp') j s)
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      have hμ0 : N'.base.hand s ≠ none := fun e => by
        rw [(h.hand_none s).2 e] at hμ
        cases hμ
      obtain ⟨μ', hμ'⟩ := Option.ne_none_iff_exists'.1 hμ0
      rw [OpenHier.V_hand hN p j hμ, OpenHier.V_hand hN' p' j hμ']
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
        ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_hand hN hS hμ)).symm⟩
      have a1 : Upto (N.par.ζ * E m) (Meas.expect μ (N.V p j)) (Meas.expect μ (N'.V p' j)) :=
        expect_upto (hS.handed s μ hμ).1 fun s' hs' => by
          have hl : N.base.rank s' < m + 1 := hk ▸ hN.hand s μ hμ s' hs'
          refine (ih _ hl s' (hl.trans (hk ▸ hs)) rfl).mono (one s') (one' s') ?_
          exact mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 hl)) hζ.le
      have a2 := (h.hand_law s μ μ' hμ hμ').expect one'
      refine (a1.trans a2).mono (expect_nonneg (hS.handed s μ hμ).1 fun s' _ => one s')
        (expect_nonneg (hS'.handed s μ' hμ').1 fun s' _ => one' s') ?_
      have b1 : min N.par.ζ 1 * ε ≤ N.par.ζ * ε := mul_le_mul_of_nonneg_right (min_le_left _ _) hε
      have b2 := mul_le_mul_of_nonneg_left (hE.step m) hζ.le
      have b3 := mul_nonneg hζ.le (hE.rob (m + 1))
      nlinarith
    | none =>
      have hμ' := (h.hand_none s).1 hμ
      cases he : N.base.atEdge s with
      | true =>
        rw [OpenHier.V_edge p j hμ he, OpenHier.V_edge p' j hμ' ((h.atEdge s).trans he)]
        refine (h.edgeV j s).mono (zero_le_one.trans (hS.one_le_edge j s))
          (zero_le_one.trans (hS'.one_le_edge j s)) ?_
        exact mul_le_mul_of_nonneg_left (hE.start.trans (hm (Nat.zero_le k))) hζ.le
      | false =>
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
          have hM : N.Moves (ix :: up) := ⟨hμ, he⟩
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
            ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_moves hN hS hM)).symm⟩
          rw [OpenHier.V_move hN p j hμ ht, OpenHier.V_move hN' p' j hμ' ht', h.par, h.ways, h.menu]
          refine (upto_self (mul_nonneg hζ.le (hE.nonneg _)) zero_le_one).add
            (upto_sum _ fun y hy => ?_)
          have hl : N.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < m + 1 :=
            hk ▸ hN.way ix.1 ix.2 up hμ ht j y hy
          have a1 := (ih _ hl _ (hl.trans (hk ▸ hs)) rfl).mono (one _) (one' _)
            (mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 hl)) hζ.le)
          have w0 : 0 ≤ (N.base.model ix.1).wayW j y / N.par.p₀ := by
            refine div_nonneg (mul_nonneg ?_ (hS.stateW _ _)) hS.unit
            cases y.1 with
            | none => exact zero_le_one
            | some a => exact hS.actW _ _ a
          have q0 : ∀ (K : OpenHier H A Ar ι St), K.Sound → ∀ {q : Sit ι St → Ar → ℝ},
              q (ix :: up) ∈ lawsOn (N.base.menuAt (ix :: up)).toList →
              0 ≤ ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, q (ix :: up) a *
                Meas.expect (K.aimOf ix.1 j ix.2 y a) (expFactor N.par.ωH) :=
            fun K hK q hq => sum_nonneg fun a _ => mul_nonneg (hq.1 a)
              (expect_nonneg (hK.aim _ _ _ _ _) fun d _ => (Real.exp_pos _).le)
          have a2 : Upto (r (m + 1) + ε)
              (∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
                Meas.expect (N.aimOf ix.1 j ix.2 y a) (expFactor N.par.ωH))
              (∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p' (ix :: up) a *
                Meas.expect (N'.aimOf ix.1 j ix.2 y a) (expFactor N.par.ωH)) :=
            upto_sum _ fun a ha => by
              have a3 := hr _ hM hs a ha
              rw [hk] at a3
              exact a3.mul (h.aim _ _ _ _ _) ((hp _ hM).1 a) ((hp' _ hM).1 a)
                (expect_nonneg (hS.aim _ _ _ _ _) fun d _ => (Real.exp_pos _).le)
                (expect_nonneg (hS'.aim _ _ _ _ _) fun d _ => (Real.exp_pos _).le)
          have a4 := ((a2.rpow (q0 N hS (hp _ hM)) (q0 N' hS' (hp' _ hM)) hζ.le).const_mul
            (Real.rpow_nonneg w0 (1 - N.par.ζ))).mul a1
              (mul_nonneg (Real.rpow_nonneg w0 _) (Real.rpow_nonneg (q0 N hS (hp _ hM)) _))
              (mul_nonneg (Real.rpow_nonneg w0 _) (Real.rpow_nonneg (q0 N' hS' (hp' _ hM)) _))
              (one _) (one' _)
          rw [h.volume]
          refine a4.mono (mul_nonneg (mul_nonneg (Real.rpow_nonneg w0 _)
            (Real.rpow_nonneg (q0 N hS (hp _ hM)) _)) (one _))
              (mul_nonneg (mul_nonneg (Real.rpow_nonneg w0 _)
                (Real.rpow_nonneg (q0 N' hS' (hp' _ hM)) _)) (one' _)) ?_
          have b2 := mul_le_mul_of_nonneg_left (hE.step m) hζ.le
          linarith

/-- **the power of all is right up to `E n` bits** in a situation of rank `n`.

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

The result is the inequality. -/
theorem P_upto [Fintype H] [Nonempty H] (h : Near N N' ε ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) {E r : ℕ → ℝ} (hE : Growth N ε ε₀ E r)
    {p p' : Sit ι St → Ar → ℝ} (hp : N.Laws p) (hp' : N.Laws p') {n : ℕ}
    (hr : ∀ s, N.Moves s → N.base.rank s < n → ∀ a ∈ N.base.menuAt s,
      Upto (r (N.base.rank s)) (p s a) (p' s a)) (s : Sit ι St) (hs : N.base.rank s < n) :
    |N.P p s - N'.P p' s| ≤ E (N.base.rank s) := by
  rw [OpenHier.P_eq, OpenHier.P_eq, h.par, h.humans]
  refine (levelP_upto hξ hS.humans hS.humans (d := 0) (fun j => ?_) fun j => ?_).trans_eq
    (zero_add _)
  · exact (levelI_upto hS.zeta (zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s))
      (zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' (h.laws.2 hp') j s))).2
        (V_upto h hN hN' hS hS' hE hp hp' hr j s hs)
  · exact upto_self (mul_zero _).ge (hS.humans j).le

/-- **the value `V_L` is right up to the factor `2^((1+η) E n)`** in a situation of rank `n`.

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

The result: the two values are right up to this factor. -/
theorem VL_upto [Fintype H] [Nonempty H] (h : Near N N' ε ε₀) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) {E r : ℕ → ℝ}
    (hE : Growth N ε ε₀ E r) {p p' : Sit ι St → Ar → ℝ} (hp : N.Laws p) (hp' : N.Laws p')
    {n : ℕ} (hr : ∀ s, N.Moves s → N.base.rank s < n → ∀ a ∈ N.base.menuAt s,
      Upto (r (N.base.rank s)) (p s a) (p' s a)) (s : Sit ι St) (hs : N.base.rank s < n) :
    Upto ((1 + N.par.η) * E (N.base.rank s)) (N.VL p s) (N'.VL p' s) := by
  have hm := hE.mono
  have hε := hE.small
  have h1 : 0 ≤ 1 + N.par.η := by linarith
  have one : ∀ s, 0 ≤ N.VL p s := fun s => (OpenHier.VL_pos hN hS hp s).le
  have one' : ∀ s, 0 ≤ N'.VL p' s := fun s => (OpenHier.VL_pos hN' hS' (h.laws.2 hp') s).le
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      have hμ0 : N'.base.hand s ≠ none := fun e => by
        rw [(h.hand_none s).2 e] at hμ
        cases hμ
      obtain ⟨μ', hμ'⟩ := Option.ne_none_iff_exists'.1 hμ0
      rw [OpenHier.VL_hand hN p hμ, OpenHier.VL_hand hN' p' hμ']
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
        ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_hand hN hS hμ)).symm⟩
      have a1 : Upto ((1 + N.par.η) * E m) (Meas.expect μ (N.VL p))
          (Meas.expect μ (N'.VL p')) :=
        expect_upto (hS.handed s μ hμ).1 fun s' hs' => by
          have hl : N.base.rank s' < m + 1 := hk ▸ hN.hand s μ hμ s' hs'
          refine (ih _ hl s' (hl.trans (hk ▸ hs)) rfl).mono (one s') (one' s') ?_
          exact mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 hl)) h1
      have a2 := (h.hand_law s μ μ' hμ hμ').expect one'
      refine (a1.trans a2).mono (expect_nonneg (hS.handed s μ hμ).1 fun s' _ => one s')
        (expect_nonneg (hS'.handed s μ' hμ').1 fun s' _ => one' s') ?_
      have b1 : min N.par.ζ 1 * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (min_le_right _ _) hε
      have b2 := mul_le_mul_of_nonneg_left (hE.step m) h1
      have b3 := mul_nonneg h1 (hE.rob (m + 1))
      have b4 := mul_nonneg hη.le hε
      nlinarith
    | none =>
      have hμ' := (h.hand_none s).1 hμ
      cases he : N.base.atEdge s with
      | true =>
        rw [OpenHier.VL_edge p hμ he, OpenHier.VL_edge p' hμ' ((h.atEdge s).trans he)]
        refine (h.edgeVL s).mono (hS.edge_pos s).le (hS'.edge_pos s).le ?_
        exact mul_le_mul_of_nonneg_left (hE.start.trans (hm (Nat.zero_le k))) h1
      | false =>
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
          have hM : N.Moves (ix :: up) := ⟨hμ, he⟩
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
            ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_moves hN hS hM)).symm⟩
          have hPs := P_upto h hN hN' hS hS' hξ hE hp hp' hr _ hs
          rw [hk] at hPs
          rw [OpenHier.VL_move hN p hμ ht, OpenHier.VL_move hN' p' hμ' ht', h.par, h.menu]
          refine upto_sum _ fun a ha => ?_
          have a3 := hr _ hM hs a ha
          rw [hk] at a3
          have ha' : a ∈ (N'.base.model ix.1).robotMenu ix.2 := (h.menu _ _).symm ▸ ha
          have u0 : ∀ x : ℝ, 0 ≤ (2 : ℝ) ^ (-(N.par.η * x)) := fun x =>
            (Real.rpow_pos_of_pos two_pos _).le
          have st := hE.step m
          have e0 := hE.nonneg m
          have r0 := hE.rob (m + 1)
          have hω' : 0 < N.par.ωr := hS.rate
          have a4 : Upto ((1 + N.par.η) * E (m + 1) - (r (m + 1) + ε))
              (Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun x =>
                (2 : ℝ) ^ (-(N.par.η * N.P p (ix :: up))) * stayExp N.par.ωr x.1 +
                  expFactor N.par.ωr x.1 * N.VL p ((⟨ix.1, x.2⟩ : Σ i, St i) :: up))
              (Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun x =>
                (2 : ℝ) ^ (-(N.par.η * N'.P p' (ix :: up))) * stayExp N.par.ωr x.1 +
                  expFactor N.par.ωr x.1 * N'.VL p' ((⟨ix.1, x.2⟩ : Σ i, St i) :: up)) := by
            refine expect_upto (hS.move _ _ ht a ha).1 fun x hx => ?_
            have s0 : 0 ≤ stayExp N.par.ωr x.1 :=
              OpenHier.stayExp_nonneg hω' (hS.dur _ _ ht a ha x hx)
            have hl : N.base.rank ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) < m + 1 :=
              hk ▸ hN.act ix.1 ix.2 up hμ ht a ha x hx
            refine Upto.add ?_ ?_
            · rw [mul_comm _ (stayExp _ _), mul_comm _ (stayExp _ _)]
              refine (Upto.const_mul (e := N.par.η * E (m + 1)) (upto_two_rpow ?_) s0).mono
                (mul_nonneg s0 (u0 _)) (mul_nonneg s0 (u0 _)) (by nlinarith)
              have : -(N.par.η * N.P p (ix :: up)) - -(N.par.η * N'.P p' (ix :: up)) =
                  -(N.par.η * (N.P p (ix :: up) - N'.P p' (ix :: up))) := by ring
              rw [this, abs_neg, abs_mul, abs_of_pos hη]
              exact mul_le_mul_of_nonneg_left hPs hη.le
            · refine Upto.const_mul ((ih _ hl _ (hl.trans (hk ▸ hs)) rfl).mono (one _) (one' _) ?_)
                (Real.exp_pos _).le
              have b1 := mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 hl)) h1
              nlinarith
          have a5 := a4.trans (h.move ix.1 ix.2 ht a ha
            ((2 : ℝ) ^ (-(N.par.η * N'.P p' (ix :: up))))
            (fun x' => N'.VL p' ((⟨ix.1, x'⟩ : Σ i, St i) :: up)) (u0 _) fun x' => one' _)
          have g0 : ∀ (K : OpenHier H A Ar ι St), K.Sound →
              (K.base.model ix.1).terminal ix.2 = false →
              a ∈ (K.base.model ix.1).robotMenu ix.2 → ∀ (y : ℝ) (w : Sit ι St → ℝ),
              (∀ s, 0 ≤ w s) → 0 ≤ Meas.expect ((K.base.model ix.1).moveLawOf ix.2 a) fun x =>
                (2 : ℝ) ^ (-(N.par.η * y)) * stayExp N.par.ωr x.1 +
                  expFactor N.par.ωr x.1 * w ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) :=
            fun K hK hKt hKa y w hw => expect_nonneg (hK.move _ _ hKt a hKa).1 fun x hx =>
              add_nonneg (mul_nonneg (u0 _) (OpenHier.stayExp_nonneg hω'
                (hK.dur _ _ hKt a hKa x hx))) (mul_nonneg (Real.exp_pos _).le (hw _))
          refine (a3.mul a5 ((hp _ hM).1 a) ((hp' _ hM).1 a) (g0 N hS ht ha _ _ one)
            (g0 N' hS' ht' ha' _ _ one')).mono
              (mul_nonneg ((hp _ hM).1 a) (g0 N hS ht ha _ _ one))
              (mul_nonneg ((hp' _ hM).1 a) (g0 N' hS' ht' ha' _ _ one')) (by linarith)

end Rough
end SafeAgents
