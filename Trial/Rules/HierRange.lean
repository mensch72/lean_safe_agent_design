import Trial.Rules.HierPlanRule

/-!
# A range of levels on a hierarchy: an account for each end

A robot with a range of critical levels instead of one can keep one account for each end of the
range (`Trial/Rules/HierPlan.lean`: an account pays for how much worse an action is than the default
plan). For the level that belongs to the number `k` the sum along the play is that of `X − k·n`
(`Tally.against`), for example with the summed powerlessness `X` and the number `n` of those who
live.

* **`range_promise`**: if the robot keeps both accounts, then for *every* level of the range the
  mean of this sum is at most the one of the default plan plus the larger of the two rests.
* **`exists_range_rule`**: some behaviour keeps both accounts and takes every action that both can
  pay for with a positive chance.

*Reason.* The sum is a straight line in `k` (`total_mix`, `planned_mix`, `against_mix`), so a bound
at both ends holds between them.
-/

namespace SafeAgents

open Finset Constrained

variable {H A Ar ι M : Type} {St : ι → Type}

namespace OpenHier

variable {N : OpenHier H A Ar ι St} {up : M → Sit ι St → Ar → M} {q : M → Sit ι St → Ar → ℝ}
  {d : Sit ι St → Ar}

/-- **Two running sums at once**, with the weights `a` and `b`. The discount is that of the first.

* `Ar`, `ι`, `St`: the robot's actions, the names of the models, the states of each model (implicit)
* `a`, `b`: the two weights
* `c`, `c'`: the two running sums

The result is a running sum. -/
def Tally.mix (a b : ℝ) (c c' : Tally ι St Ar) : Tally ι St Ar where
  during s x D := a * c.during s x D + b * c'.during s x D
  fade := c.fade
  atEnd s := a * c.atEnd s + b * c'.atEnd s

/-- The mean over a move of two quantities with weights.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data (implicit)
* `g`, `g'`: the two quantities, given the duration of the move and the next situation
* `a`, `b`: the two weights
* `s`: the situation
* `x`: the robot's action

The result is an equation. -/
theorem moveMean_lin (g g' : ℝ → Sit ι St → ℝ) (a b : ℝ) (s : Sit ι St) (x : Ar) :
    N.moveMean (fun D s' => a * g D s' + b * g' D s') s x =
      a * N.moveMean g s x + b * N.moveMean g' s x := by
  match s with
  | [] => show (0 : ℝ) = a * 0 + b * 0; ring
  | ix :: up' =>
    show Meas.expect _ _ = a * Meas.expect _ _ + b * Meas.expect _ _
    rw [Meas.expect_add_fun]
    congr 1
    · exact (Meas.expect_smul_fun _ a _)
    · exact (Meas.expect_smul_fun _ b _)

/-- Along the robot's behaviour, two running sums at once are the two sums with their weights.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data (implicit)
* `up`: how the memory changes after a situation and an action (implicit)
* `q`: the robot's behaviour, which reads the memory (implicit)
* `hN`: the hierarchy is lawful
* `a`, `b`: the two weights
* `c`, `c'`, `hc`: the two running sums; they have the same discount
* `s`: the situation
* `m`: the memory

The result is an equation. -/
theorem total_mix (hN : N.Ok) (a b : ℝ) {c c' : Tally ι St Ar} (hc : c.fade = c'.fade)
    (s : Sit ι St) : ∀ m, N.total (c.mix a b c') up q s m =
      a * N.total c up q s m + b * N.total c' up q s m := by
  refine hier_induction hN (T := fun s => ∀ m, N.total (c.mix a b c') up q s m =
    a * N.total c up q s m + b * N.total c' up q s m) (fun s μ hμ ih m => ?_)
      (fun s hs he m => ?_) (fun s hs ih m => ?_) s
  · rw [total_hand hN hμ, total_hand hN hμ, total_hand hN hμ]
    refine (Meas.expect_congr fun s' hs' => ih s' hs' m).trans ?_
    rw [Meas.expect_add_fun]
    congr 1
    · exact (Meas.expect_smul_fun _ a _)
    · exact (Meas.expect_smul_fun _ b _)
  · rw [total_edge hs he, total_edge hs he, total_edge hs he]
    rfl
  · rw [total_move hN hs, total_move hN hs, total_move hN hs, ← meanAct_lin]
    refine Finset.sum_congr rfl fun x hx => congrArg _ ?_
    beta_reduce
    rw [← moveMean_lin]
    refine mean_congr (leads_move hN hs hx) fun D s' h => ?_
    show a * c.during s x D + b * c'.during s x D + c.fade D * N.total _ up q s' (up m s x) = _
    rw [ih s' h, ← hc]
    ring

/-- The same along the default plan.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `hN`: the hierarchy is lawful
* `a`, `b`: the two weights
* `c`, `c'`, `hc`: the two running sums; they have the same discount
* `s`: the situation

The result is an equation. -/
theorem planned_mix (hN : N.Ok) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (a b : ℝ)
    {c c' : Tally ι St Ar} (hc : c.fade = c'.fade) (s : Sit ι St) :
    N.planned (c.mix a b c') d s = a * N.planned c d s + b * N.planned c' d s := by
  refine hier_induction hN (T := fun s => N.planned (c.mix a b c') d s =
    a * N.planned c d s + b * N.planned c' d s) (fun s μ hμ ih => ?_)
      (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [planned_hand hN hμ, planned_hand hN hμ, planned_hand hN hμ]
    refine (Meas.expect_congr fun s' hs' => ih s' hs').trans ?_
    rw [Meas.expect_add_fun]
    congr 1
    · exact (Meas.expect_smul_fun _ a _)
    · exact (Meas.expect_smul_fun _ b _)
  · rw [planned_edge hs he, planned_edge hs he, planned_edge hs he]
    rfl
  · rw [planned_move hN hs (hd s hs), planned_move hN hs (hd s hs), planned_move hN hs (hd s hs),
      ← moveMean_lin]
    refine mean_congr (leads_move hN hs (hd s hs)) fun D s' h => ?_
    show a * c.during s (d s) D + b * c'.during s (d s) D + c.fade D * N.planned _ d s' = _
    rw [ih s' h, ← hc]
    ring

/-- **Two numbers of a situation against each other**, `X − k·n`, added up along the play with the
discount of the metric: for example the summed powerlessness `X` and the number `n` of those who
live, where `k` belongs to a critical level.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data
* `X`, `n`: the two numbers of a situation, per unit of time
* `E`, `G`: the same two numbers for what comes after the end
* `k`: how much one unit of the second number is worth

The result is a running sum. -/
noncomputable def Tally.against (N : OpenHier H A Ar ι St) (X n E G : Sit ι St → ℝ) (k : ℝ) :
    Tally ι St Ar where
  during s _ D := (X s - k * n s) * stayExp N.par.ωr D
  fade D := expFactor N.par.ωr D
  atEnd s := E s - k * G s

variable {X n E G : Sit ι St → ℝ} {k k₁ k₂ : ℝ}

/-- A level between two others is a mixture of the two.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data (implicit)
* `X`, `n`: the two numbers of a situation, per unit of time
* `E`, `G`: the same two numbers for what comes after the end
* `k₁`, `k₂`: the numbers that belong to the two ends of the range
* `t`: the share of the second one

The result is an equation. -/
theorem against_mix (X n E G : Sit ι St → ℝ) (k₁ k₂ t : ℝ) :
    Tally.against N X n E G ((1 - t) * k₁ + t * k₂) =
      (Tally.against N X n E G k₁).mix (1 - t) t (Tally.against N X n E G k₂) := by
  unfold Tally.against Tally.mix
  congr 1
  · funext s x D
    ring
  · funext s
    ring

/-- **An account for each end of the range gives a promise for every level between them**: on
average the sum along the play is at most the one of the default plan plus the larger of the two
rests.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data (implicit)
* `up`: how the memory changes after a situation and an action (implicit)
* `q`: the robot's behaviour, which reads the memory (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `X`, `n`: the two numbers of a situation, per unit of time (implicit)
* `E`, `G`: the same two numbers for what comes after the end (implicit)
* `k`: a number between the two that belong to the ends of the range (implicit)
* `k₁`, `k₂`: the numbers that belong to the two ends of the range (implicit)
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `I`: which contents of the memory are admissible (implicit)
* `left₁`, `left₂`, `h₁`, `h₂`: what is left in the two accounts; each pays for how much worse an
  action is than the default for its end
* `hk₂`, `hk₁`: it lies between them
* `s`: the situation
* `m`, `hm`: the memory, which is admissible

The result is an inequality. -/
theorem range_promise (hN : N.Ok) (hS : N.Sound) (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    {I : M → Prop} {left₁ left₂ : M → ℝ}
    (h₁ : N.KeepsAccount up q I (fun _ => N.excess (.against N X n E G k₁) d) left₁)
    (h₂ : N.KeepsAccount up q I (fun _ => N.excess (.against N X n E G k₂) d) left₂)
    (hk₂ : k₂ ≤ k) (hk₁ : k ≤ k₁) (s : Sit ι St) (m : M) (hm : I m) :
    N.total (.against N X n E G k) up q s m ≤
      N.planned (.against N X n E G k) d s + max (left₁ m) (left₂ m) := by
  have hc : ∀ k D, 0 ≤ D → 0 ≤ (Tally.against N X n E G k).fade D ∧
      (Tally.against N X n E G k).fade D ≤ 1 := fun k D hD =>
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hS.rate.le hD))⟩
  have e₁ := h₁.planned_le hN hS (hc k₁) s m hm
  have e₂ := h₂.planned_le hN hS (hc k₂) s m hm
  obtain ⟨t, h0, h1, rfl⟩ : ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ k = (1 - t) * k₁ + t * k₂ := by
    rcases (hk₂.trans hk₁).eq_or_lt with h | h
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      rw [sub_zero, one_mul, zero_mul, add_zero]
      exact le_antisymm hk₁ (h ▸ hk₂)
    · have h' := sub_pos.2 h
      refine ⟨(k₁ - k) / (k₁ - k₂), div_nonneg (sub_nonneg.2 hk₁) h'.le,
        (div_le_one h').2 (by linarith), ?_⟩
      field_simp
      ring
  have b₁ := total_mix (up := up) (q := q) (c := Tally.against N X n E G k₁)
    (c' := Tally.against N X n E G k₂) hN (1 - t) t rfl s m
  have b₂ := planned_mix (c := Tally.against N X n E G k₁) (c' := Tally.against N X n E G k₂)
    hN hd (1 - t) t rfl s
  rw [against_mix, b₁, b₂]
  have a₁ := mul_le_mul_of_nonneg_left (e₁.trans (add_le_add_right (le_max_left _ (left₂ m)) _))
    (sub_nonneg.2 h1)
  have a₂ := mul_le_mul_of_nonneg_left (e₂.trans (add_le_add_right (le_max_right (left₁ m) _) _)) h0
  linarith

/-- **A rule for a robot with a range of levels**: some behaviour takes every action that both
accounts can pay for with a positive chance, and it keeps the promise for every level of the range.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data (implicit)
* `d`, `hd`: the default plan; its action is on the menu
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `X`, `n`: the two numbers of a situation, per unit of time
* `E`, `G`: the same two numbers for what comes after the end
* `k₁`, `k₂`: the numbers that belong to the two ends of the range
* `σ`: the score by which the robot chooses among the actions that it can pay for

The result is the existence of such a behaviour. -/
theorem exists_range_rule (hN : N.Ok) (hS : N.Sound)
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (X n E G : Sit ι St → ℝ) (k₁ k₂ : ℝ)
    (σ : (Bool → ℝ) → Sit ι St → Ar → ℝ) :
    ∃ q : (Bool → ℝ) → Sit ι St → Ar → ℝ,
      (∀ m s, (∀ j, 0 ≤ m j) → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList ∧
        ∀ a ∈ N.base.menuAt s,
          (∀ j, N.excess (.against N X n E G (if j then k₁ else k₂)) d s a ≤ m j) → 0 < q m s a) ∧
      ∀ m s, (∀ j, 0 ≤ m j) → ∀ k, k₂ ≤ k → k ≤ k₁ →
        N.total (.against N X n E G k)
          (fun m s a j => m j - N.excess (.against N X n E G (if j then k₁ else k₂)) d s a) q s m ≤
            N.planned (.against N X n E G k) d s + max (m true) (m false) := by
  obtain ⟨q, hq, hq'⟩ := (freePlan_excess hN hd fun j : Bool =>
    Tally.against N X n E G (if j then k₁ else k₂)).exists_covered hd σ
  refine ⟨q, fun m s hm hs => ⟨(hq m s hm hs).1, fun a ha h => ?_⟩, fun m s hm k h2 h1 => ?_⟩
  · rw [hq' m s hm hs a ha h]
    refine div_pos (Real.exp_pos _) (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨a, ?_⟩)
    exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).2 ⟨ha, h⟩
  · exact range_promise hN hS hd (hq.keeps true) (hq.keeps false) h2 h1 s m hm

end OpenHier

end SafeAgents
