import Trial.Rules.EndlessRule

/-!
# Where plays end, the rule for recurring situations is the rule that is known already (trial)

`Trial/Rules/EndlessRule.lean` reads the note's rule for plays in which situations recur: the
numbers of the metric are solutions of the recursions, and the rule computed from them gives the
policy back (`OpenHier.Steady`). Where every play ends the numbers can be computed from the end, and
a policy is consistent if the rule computed from them is the policy (`OpenHier.Consistent`).

* **`Consistent.steady`**: a policy that is consistent where plays end is one in the new sense, with
  the numbers of the metric, on every finite set that a play does not leave.
* **`Steady.eq_metric`**: conversely the numbers of the new reading are those of the metric, and the
  policy is the rule computed from them.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}

namespace OpenHier

variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-- **Where every move lowers the rank, time goes on** in the sense that is asked here.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `hN`: the laws of the data
* `F`: the set

The result is a proposition. -/
theorem Ok.timeRuns (hN : N.Ok) (F : Finset (Sit ι St)) : N.TimeRuns F :=
  fun ix up _ hm a ha => Or.inr fun m hm' => hN.act ix.1 ix.2 up hm.1 hm.2 a ha m hm'

/-- **Where plays end, the weighted numbers of goals of the metric solve the recursion** on every
set that a play does not leave.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `F`: the set (implicit)
* `hN`, `hS`, `hF`: the laws and the signs of the data; the set is not left
* `p`, `hp`: a policy that gives laws on the menus of the set

The result is a proposition on the set. -/
theorem countsOn_V (hN : N.Ok) (hS : N.Sound) (hF : N.StaysIn F) {p : Sit ι St → Ar → ℝ}
    (hp : N.LawsIn F p) : N.CountsOn F p (N.V p) where
  one_le h s hs := by
    induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
    | _ k ih =>
      cases hμ : N.base.hand s with
      | some μ =>
        have hpr := hS.handed s μ hμ
        rw [V_hand hN p h hμ, ← hpr.2, Meas.mass_eq_expect]
        exact Meas.expect_mono hpr.1 fun s' hs' =>
          ih _ (hk ▸ hN.hand s μ hμ s' hs') s' (hF.hand s hs μ hμ s' hs') rfl
      | none =>
        cases he : N.base.atEdge s with
        | true => rw [V_edge p h hμ he]; exact hS.one_le_edge h s
        | false =>
          match s, hs, hk, hμ, he with
          | [], _, _, _, he => exact absurd he (by simp [atEdge])
          | ix :: up, hs, hk, hμ, he =>
            rw [V_move hN p h hμ he]
            refine le_add_of_nonneg_right (Finset.sum_nonneg fun y hy => mul_nonneg ?_ ?_)
            · exact wayTerm_nonneg hS h y fun a _ => (hp _ hs ⟨hμ, he⟩).1 a
            · exact zero_le_one.trans (ih _ (hk ▸ hN.way ix.1 ix.2 up hμ he h y hy) _
                (hF.way ix up hs ⟨hμ, he⟩ h y hy) rfl)
  hand h _ _ _ hμ := V_hand hN p h hμ
  edge h _ _ hn he := V_edge p h hn he
  move h _ _ _ hm := V_move hN p h hm.1 hm.2

/-- **Where plays end, the values of `V_L` of the metric solve the recursion** on every set that a
play does not leave.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `F`: the set (implicit)
* `[Fintype H]`: finitely many humans
* `hN`, `hS`, `hF`: the laws and the signs of the data; the set is not left
* `p`, `hp`: a policy that gives laws on the menus of the set

The result is a proposition on the set. -/
theorem lowsOn_VL [Fintype H] (hN : N.Ok) (hS : N.Sound) (hF : N.StaysIn F)
    {p : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) : N.LowsOn F p (N.V p) (N.VL p) :=
  lowsOn_of_eq hN.hand hS hF (hN.timeRuns F) hp (low_iff.2 ⟨fun _ _ _ hμ => VL_hand hN p hμ,
    fun _ _ hn he => VL_edge p hn he, fun _ _ _ hm => VL_move hN p hm.1 hm.2⟩)

/-- **The rule computed from the metric's values of `V_L` is the note's rule.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `[Fintype H]`: finitely many humans
* `hN`: the laws of the data
* `p`: the policy
* `s`, `hs`, `a`: a situation where the robot chooses, and an action

The result is an equation. -/
theorem ruleOf_VL [Fintype H] (hN : N.Ok) (p : Sit ι St → Ar → ℝ) {s : Sit ι St} (hs : N.Moves s)
    (a : Ar) : N.ruleOf (N.VL p) s a = softRule (N.base.menuAt s) N.par.β (N.Q p s) a :=
  congrArg (fun q => softRule (N.base.menuAt s) N.par.β q a)
    (funext fun c => (Q_eq_mean hN p hs c).symm)

/-- **A policy that is consistent where plays end is consistent in the sense for recurring
situations**, with the numbers of the metric.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `F`: the set (implicit)
* `[Fintype H]`: finitely many humans
* `hN`, `hS`, `hF`: the laws and the signs of the data; the set is not left
* `p`, `h`: a consistent policy

The result is the three requirements on the set. -/
theorem Consistent.steady [Fintype H] (hN : N.Ok) (hS : N.Sound) (hF : N.StaysIn F)
    {p : Sit ι St → Ar → ℝ} (h : N.Consistent p) : N.Steady F p (N.V p) (N.VL p) := by
  have hrule : ∀ s, N.Moves s → ∀ a, p s a = N.ruleOf (N.VL p) s a := fun s hs a => by
    have e : (N.under p).menuAt (lift s) = N.base.menuAt s := by cases s <;> rfl
    rw [ruleOf_VL hN p hs, h s hs a, ← e]
    rfl
  have hp : N.LawsIn F p := fun s _ hs => by
    rw [show p s = N.ruleOf (N.VL p) s from funext (hrule s hs)]
    exact ruleOf_mem N _ (hN.menu s hs.1 hs.2)
  exact ⟨countsOn_V hN hS hF hp, lowsOn_VL hN hS hF hp, fun s _ hs a => hrule s hs a⟩

/-- **Where plays end, the numbers of the reading for recurring situations are those of the
metric**, and the policy is the note's rule.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `F`: the set (implicit)
* `[Fintype H]`: finitely many humans
* `hN`, `hS`, `hF`: the laws and the signs of the data; the set is not left
* `p`, `V`, `W`, `hp`, `h`: a policy with its numbers, consistent in the sense for recurring
  situations

The result is that `V` and `W` are the numbers of the metric on the set, and that the policy is the
soft rule for the values `Q` of the metric. -/
theorem Steady.eq_metric [Fintype H] (hN : N.Ok) (hS : N.Sound) (hF : N.StaysIn F)
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ} (hp : N.LawsIn F p)
    (h : N.Steady F p V W) : (∀ k, ∀ s ∈ F, V k s = N.V p k s) ∧ (∀ s ∈ F, W s = N.VL p s) ∧
      ∀ s ∈ F, N.Moves s → ∀ a, p s a = softRule (N.base.menuAt s) N.par.β (N.Q p s) a := by
  have hV := fun k => h.counts.unique hN.hand hS hF hp (countsOn_V hN hS hF hp) k
  have hW := (h.lows.of_counts hV).unique hN.hand hS hF (hN.timeRuns F) hp (lowsOn_VL hN hS hF hp)
  refine ⟨hV, hW, fun s hs hm a => ?_⟩
  rw [h.rule s hs hm a, ← ruleOf_VL hN p hm]
  exact ruleOf_congr hF hW hs hm a

end OpenHier

end SafeAgents
