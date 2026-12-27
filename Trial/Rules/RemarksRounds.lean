import SafeAgents.Rules.EndlessRule
import SafeAgents.Rules.HierPlay
import Trial.Rules.EndlessRuleExample

/-!
# Two remarks on the rule on a hierarchy: help in rounds, and a robot that stays for ever

**Help in rounds and help on a hierarchy differ by one round's discount.** In rounds
(`Proposal.assist`) the gain on landing after the present round is not discounted, and what comes
later has the factor `δ` for one round. On a hierarchy (`HierProposal.assist`) a gain is discounted
from the beginning of the move, so the gain of the present move has a factor, too. If every move
lasts one unit of time and nothing is gained at the edge, the second number is `δ` times the first
one, for every policy, situation and action (`HierProposal.assist_unit`). So the two rules agree if
the strength of the help is `1/δ` times as great on the hierarchy.

**A robot that stays for ever.** In the example of `EndlessRuleExample.lean` the robot can stay in a
room, where the same situation comes back, or leave it. If it surely stays, `V_L = 1` is the only
solution in the room (`EndlessRuleExample.stay_value`), while `V_L = 15` outside.
-/

namespace SafeAgents.HierProposal

open Hierarchy Constrained

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

/-- **The utility that is still to come, counted as in rounds**: the gain of the present move is not
discounted, and what comes after it has the factor of one unit of time.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: as in `HierProposal` (implicit)
* `D`: the data
* `θ`: the type of the principal
* `p`: the behaviour of the robot

The result is a number for each situation. -/
noncomputable def utilityRounds (D : HierProposal H A Ar B Γ Θ ι St) (θ : Θ)
    (p : Sit ι St → Ar → ℝ) : Sit ι St → ℝ :=
  D.hier.back (fun _ => 0) (fun q s v => meanAct (D.hier.base.menuAt s) q fun a =>
    OpenHier.mean (fun i x => D.given θ i x a)
      (fun _ s' => D.gain θ s' + expFactor D.rate 1 * v s') s) p

/-- **The help that an action gives, counted as in rounds.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: as in `HierProposal` (implicit)
* `D`: the data
* `p`: the behaviour of the robot
* `s`: the situation
* `a`: the action

The result is a number. -/
noncomputable def assistRounds (D : HierProposal H A Ar B Γ Θ ι St) (p : Sit ι St → Ar → ℝ)
    (s : Sit ι St) (a : Ar) : ℝ :=
  ∑ θ ∈ D.types, D.belief s θ * OpenHier.mean (fun i x => D.given θ i x a)
    (fun _ s' => D.gain θ s' + expFactor D.rate 1 * D.utilityRounds θ p s') s

variable {D : HierProposal H A Ar B Γ Θ ι St}

/-- A factor in every landing of a move that lasts one unit of time is a factor of the mean.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `law`, `h1`: the law of the durations and landings; every duration is 1 (`law` implicit)
* `f`, `g`, `c`: two functions and the factor (implicit)
* `s`, `hs`: a situation from which the move leads to situations of a lower rank (`s` implicit)
* `h`: at these situations, and for the duration 1, the first function is `c` times the second one

The result is an equation. -/
theorem mean_unit {N : OpenHier H A Ar ι St} {law : (i : ι) → St i → Meas ℝ (ℝ × St i)}
    (h1 : ∀ i x, ∀ m ∈ (law i x).support, m.1 = 1) {f g : ℝ → Sit ι St → ℝ} {c : ℝ}
    {s : Sit ι St} (hs : N.Leads law s)
    (h : ∀ s', N.base.rank s' < N.base.rank s → f 1 s' = c * g 1 s') :
    OpenHier.mean law f s = c * OpenHier.mean law g s :=
  match s, hs, h with
  | [], _, _ => (mul_zero c).symm
  | ix :: up, hs, h => by
    refine (Meas.expect_congr fun m hm => ?_).trans (OpenHier.expect_mul' _ c _)
    rw [h1 ix.1 ix.2 m hm]
    exact h _ (hs m hm)

/-- **One round's discount between the two ways to count, for the utility still to come.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: as in `HierProposal` (implicit)
* `D`, `hD`: the data and their laws (`D` implicit)
* `θ`, `hθ`: a type of the principal (`θ` implicit)
* `h1`: every move lasts one unit of time, under the law for this type
* `h0`: nothing is gained at the edge
* `p`: the behaviour of the robot
* `s`: the situation

The result is an equation. -/
theorem utility_unit (hD : D.Ok) {θ : Θ} (hθ : θ ∈ D.types)
    (h1 : ∀ i x a, ∀ m ∈ (D.given θ i x a).support, m.1 = 1) (h0 : ∀ s, D.edgeGain θ s = 0)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    D.utility θ p s = expFactor D.rate 1 * D.utilityRounds θ p s := by
  refine OpenHier.hier_induction hD.hier (T := fun s => D.utility θ p s =
    expFactor D.rate 1 * D.utilityRounds θ p s) (fun s μ hμ ih => ?_) (fun s hs he => ?_)
    (fun s hs ih => ?_) s
  · rw [utility, utilityRounds, OpenHier.back_hand hD.hier _ _ _ hμ,
      OpenHier.back_hand hD.hier _ _ _ hμ, ← OpenHier.expect_mul']
    exact Meas.expect_congr fun s' hs' => ih s' hs'
  · rw [utility, utilityRounds, OpenHier.back_edge _ _ _ hs he, OpenHier.back_edge _ _ _ hs he, h0,
      mul_zero]
  · rw [utility, utilityRounds, OpenHier.back_move _ _ _ hs, OpenHier.back_move _ _ _ hs, meanAct,
      meanAct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [mul_left_comm]
    refine congrArg _ (mean_unit (N := D.hier) (fun i x => h1 i x a) (hD.given θ hθ s hs a ha)
      fun s' h' => ?_)
    have := ih s' h'
    simp only [h', ite_true]
    exact congrArg (fun z => expFactor D.rate 1 * (D.gain θ s' + z)) this

/-- **The help that an action gives on a hierarchy is the one in rounds times one round's
discount**, if every move lasts one unit of time and nothing is gained at the edge.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: as in `HierProposal` (implicit)
* `D`, `hD`: the data and their laws (`D` implicit)
* `h1`: every move lasts one unit of time, under the law for each type of the principal
* `h0`: nothing is gained at the edge
* `p`: the behaviour of the robot
* `s`, `hs`: a situation where the robot chooses (`s` implicit)
* `a`, `ha`: an action of the menu (`a` implicit)

The result is an equation. -/
theorem assist_unit (hD : D.Ok)
    (h1 : ∀ θ ∈ D.types, ∀ i x a, ∀ m ∈ (D.given θ i x a).support, m.1 = 1)
    (h0 : ∀ θ ∈ D.types, ∀ s, D.edgeGain θ s = 0) (p : Sit ι St → Ar → ℝ) {s : Sit ι St}
    (hs : D.hier.Moves s) {a : Ar} (ha : a ∈ D.hier.base.menuAt s) :
    D.assist p s a = expFactor D.rate 1 * D.assistRounds p s a := by
  rw [assist, assistRounds, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ hθ => ?_
  rw [mul_left_comm]
  refine congrArg _ (mean_unit (N := D.hier) (fun i x => h1 θ hθ i x a) (hD.given θ hθ s hs a ha)
    fun s' _ => ?_)
  exact congrArg (fun z => expFactor D.rate 1 * (D.gain θ s' + z))
    (utility_unit hD hθ (h1 θ hθ) (h0 θ hθ) p s')

end SafeAgents.HierProposal

namespace SafeAgents.OpenHier.EndlessExample

open Hierarchy Constrained EndlessRoom

/-- **If the robot surely stays in the room, `V_L = 1` there is the only solution**, although
`V_L = 15` outside: the power of the human is then judged as if the room were the whole world.

* `p`: the robot's policy (implicit)
* `h1`, `h0`: in the room it surely stays
* `V`, `hV`: the weighted numbers of goals, a solution of their recursion (`V` implicit)
* `W`, `hW`: the values of `V_L`, a solution of theirs (`W` implicit)

The result is the value in the room. -/
theorem stay_value {p : Sit Unit Room → Bool → ℝ} (h1 : p home true = 1) (h0 : p home false = 0)
    {V : Unit → Sit Unit Room → ℝ} (hV : data.CountsOn places p V)
    {W : Sit Unit Room → ℝ} (hW : data.LowsOn places p V W) : W home = 1 := by
  have hc : V () home = 1 :=
    (hV.move () (⟨(), true⟩ : Σ i, Room i) [] home_mem moves_home).trans
      (add_eq_left.2 Finset.sum_empty)
  have h2 : W away = 15 := hW.edge away away_mem (no_hand away_mem) edge_away
  have e : W home = lowStepRoom ⟨2, 1, 1, 2, 1, 1, 1⟩ (Real.log (16 / 13)) ∅ (fun _ => 0) 1 15 p V
      (W home) := by
    refine (hW.move (⟨(), true⟩ : Σ i, Room i) [] home_mem moves_home).trans
      ((Fintype.sum_bool _).trans ?_)
    rw [lowAfter_home, lowAfter_home]
    unfold lowStepRoom
    rw [← h2]
    rfl
  rw [lowStep_eq p hc, h1, h0] at e
  linarith

/-- **There is such a solution**, so the statement above is not empty.

* `p`: a policy (implicit)
* `h1`, `h0`: in the room it surely stays

The result: the numbers of goals 1 and the values of `V_L`, 1 in the room and 15 outside. -/
theorem stay_exists {p : Sit Unit Room → Bool → ℝ} (h1 : p home true = 1)
    (h0 : p home false = 0) :
    data.CountsOn places p (fun _ => vals 1 1) ∧
      data.LowsOn places p (fun _ => vals 1 1) (vals 15 1) := by
  refine ⟨⟨fun _ s _ => le_vals le_rfl le_rfl s,
    fun _ s hs μ hμ => absurd ((no_hand hs).symm.trans hμ) (by simp), fun _ s hs _ he' => ?_,
    fun _ ix up hs hm => ?_⟩, ⟨fun s _ => vals_pos (by norm_num) one_pos s,
    fun s hs μ hμ => absurd ((no_hand hs).symm.trans hμ) (by simp), fun s hs _ he' => ?_,
    fun ix up hs hm => ?_⟩⟩
  · obtain rfl := eq_away hs he'
    rfl
  · cases eq_home hs hm
    exact (add_eq_left.2 Finset.sum_empty).symm
  · obtain rfl := eq_away hs he'
    rfl
  · cases eq_home hs hm
    refine Eq.trans ?_ (Fintype.sum_bool _).symm
    rw [lowAfter_home, lowAfter_home]
    refine Eq.trans ?_ (lowStep_eq p (V := fun _ => vals 1 1) rfl 1).symm
    rw [h1, h0]
    show (1 : ℝ) = _
    norm_num

end SafeAgents.OpenHier.EndlessExample
