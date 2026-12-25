import Trial.Power.PolicyModelChangeBinding
import Trial.Power.PolicyModelTree1

/-!
# Tree 1 under the switching basis with a positive probability (trial; plan task 3.6)

Tree 1 of `Trial/Examples/Design.lean` with power evaluated under the switching basis of ruling
69 (d): the planned policy, left for good for the adversary of each goal with a given probability
per period (the switching recursion of `Trial/Power/PolicyModelChange.lean`; both discounts 1/2,
ρ = 1, β_r = ∞, uniform ties).

* `agg_rule_100`, `agg_bound_100`: with the probability 1/100 per period the aggregate at `s0` is
  2819005/2157612 under the rule and 6180423/4740050, which is less, when the robot is bound to
  `toA` at `s1` and `toB` at `s1p`.  So binding gains: `not_bindingGainsNothingChange` refutes the
  closed claim `BindingGainsNothingChange` with a positive probability of the change.
* `agg_rule_10`, `agg_bound_10`: with the probability 1/10 per period it is 28105/21372 under the
  rule and 61413/46550, which is more, under the same binding: this binding gains at 1/100 and no
  longer at 1/10.
-/

namespace SafeAgents

/-- **False as stated** (`not_bindingGainsNothingChange`): the candidate theorem of decision 13
with power evaluated under the switching basis of ruling 69 (d) from the actual policy, with a
positive probability of a change.  The claim: on every well-formed form over ℚ whose switch
weights are positive where the component goes on, the aggregate under the rule of least value is at
every state at most the aggregate under any other policy model, when on both sides capability is
evaluated under the acting policy, left for good for the alternative.  The repair is
`bindingGainsNothing_change`: a policy before the change that does not read the aggregate.

The result is a proposition without parameters. -/
def BindingGainsNothingChange : Prop :=
  ∀ (S : GameSig) (X Γ : Type) (G : EventGameForm S X ℚ) (J : JointData S X ℚ Γ)
    (w : SwitchWeights S X ℚ Γ) (t : TieRule ℚ S.A)
    (alt : Γ → PolicyModel S X ℚ ((Γ → ℚ) × ℚ)) (path' : PolicyModel S X ℚ ((Γ → ℚ) × ℚ)),
    G.WF → w.Splits J → (∀ g m, J.κ g m ≠ 0 → 0 < w.stay g m ∧ 0 < w.leave g m) → t.IsTie →
    (∀ g, (alt g).IsModel G) → (∀ g, (alt g).ReadsFst G) → path'.IsModel G →
    (∀ g, (J.σ g).OnMenu G) → J.σ₀.IsPolicyAtDraws G → (∀ m, 0 ≤ J.κ₀ m) → ∀ x : X,
      (switchValue G J w (fun _ => PolicyModel.ofRule G (leastRule t) Prod.snd) alt
          (PolicyModel.ofRule G (leastRule t) Prod.snd) x).2
        ≤ (switchValue G J w (fun _ => path') alt path' x).2

namespace PolicyModelTree1

open EventGameForm Design.Tree1

/-- **Object of the example.**  The weights of a change with probability `p` per period: every
move of Tree 1 takes one period, so its continuation weighs `1 / 2` times `1 - p` without a
change and `1 / 2` times `p` with one, and nothing if the move reaches the goal.

* `p`: the probability of the change per period

The result is the pair of weights, `SwitchWeights.perTime` at the factor `1 - p` per period. -/
def changeWeights (p : ℚ) : SwitchWeights sig St ℚ Goal :=
  SwitchWeights.perTime tree (fun _ => ⟨0, fun _ => 1 / 2⟩) ⟨0, fun _ => 1 - p⟩
    fun g m => if tree.hit (goalSet g) m then 0 else 1

/-- **Object of the example.**  The adversary of each goal, the alternative after the change.

* `g`: the goal

The result is the policy model `PolicyModel.adversary tree uniformTie g`. -/
def evil (g : Goal) : PolicyModel sig St ℚ Val := PolicyModel.adversary tree uniformTie g

/-- the weights of the change split the weight of the continuation

* `p`: the probability of the change per period

The result is `(changeWeights p).Splits data`. -/
theorem changeWeights_splits (p : ℚ) : (changeWeights p).Splits data :=
  SwitchWeights.perTime_splits tree data _ _ _ fun _ _ => rfl

/-- the adversaries obey the laws of a policy model

* `g`: the goal

The result is `(evil g).IsModel tree`. -/
theorem evil_isModel (g : Goal) : (evil g).IsModel tree :=
  PolicyModel.adversary_isModel tree uniformTie_isTie g

/-- the value under the switching basis on Tree 1 through the table evaluator

* `p`: the probability of the change per period
* `act`: the acting policy model, planned before the change and for the path law
* `h`: it obeys the laws of a policy model on the tree
* `x`: the state
* `hx`: `x` is listed

The result is the equation of the value at `x` with its table value. -/
theorem switchValue_eq_table (p : ℚ) {act : PolicyModel sig St ℚ Val} (h : act.IsModel tree)
    (x : St) (hx : x ∈ states) :
    switchValue tree data (changeWeights p) (fun _ => act) evil act x
      = tableValue (switchStaged tree data (changeWeights p) (fun _ => act) evil act).step
          (fun _ => (fun _ => 0, 0)) states x :=
  (Staged.table_eq (switchStaged_local tree data (changeWeights p) (fun _ => h) evil_isModel h
    data_σ_onMenu data_σ₀_atDraws.onMenu) _ states tree_closed x hx).symm

/-- **The rule, probability 1/100 per period of a change to the adversaries.**

The result: the aggregate at `s0` is 2819005/2157612. -/
theorem agg_rule_100 :
    (switchValue tree data (changeWeights (1 / 100)) (fun _ => ruleModel) evil ruleModel .s0).2
      = 2819005 / 2157612 := by
  rw [switchValue_eq_table _ ruleModel_isModel _ (by decide)]
  decide +kernel

/-- **The robot bound to `toA` at `s1` and `toB` at `s1p`, probability 1/100 per period.**

The result: the aggregate at `s0` is 6180423/4740050. -/
theorem agg_bound_100 :
    (switchValue tree data (changeWeights (1 / 100)) (fun _ => boundModel .toA .toB) evil
      (boundModel .toA .toB) .s0).2 = 6180423 / 4740050 := by
  rw [switchValue_eq_table _ (boundModel_isModel _ _ (.inl rfl) (.inr rfl)) _ (by decide)]
  decide +kernel

/-- **The rule, probability 1/10 per period of a change to the adversaries.**

The result: the aggregate at `s0` is 28105/21372. -/
theorem agg_rule_10 :
    (switchValue tree data (changeWeights (1 / 10)) (fun _ => ruleModel) evil ruleModel .s0).2
      = 28105 / 21372 := by
  rw [switchValue_eq_table _ ruleModel_isModel _ (by decide)]
  decide +kernel

/-- **The robot bound to `toA` at `s1` and `toB` at `s1p`, probability 1/10 per period.**

The result: the aggregate at `s0` is 61413/46550. -/
theorem agg_bound_10 :
    (switchValue tree data (changeWeights (1 / 10)) (fun _ => boundModel .toA .toB) evil
      (boundModel .toA .toB) .s0).2 = 61413 / 46550 := by
  rw [switchValue_eq_table _ (boundModel_isModel _ _ (.inl rfl) (.inr rfl)) _ (by decide)]
  decide +kernel

/-- a component that goes on has positive weights without and with a change, at the probability
1/100 per period

* `g`: the goal
* `m`: the move
* `h`: the component goes on after the move

The result: `stay` and `leave` of `changeWeights (1 / 100)` are positive at `g` and `m`. -/
theorem changeWeights_pos (g : Goal) (m : Move sig St) (h : data.κ g m ≠ 0) :
    0 < (changeWeights (1 / 100)).stay g m ∧ 0 < (changeWeights (1 / 100)).leave g m := by
  have hh : ¬ tree.hit (goalSet g) m = true := fun hh => h (by
    show w m * (if tree.hit (goalSet g) m then (0 : ℚ) else 1) = 0
    rw [ite_eq_left hh, mul_zero])
  constructor
  · show (0 : ℚ) < ((⟨0, fun _ => 1 / 2⟩ : Discount ℚ).both ⟨0, fun _ => 1 - 1 / 100⟩).weight
      (WaitLaw.fixed 1) * (if tree.hit (goalSet g) m then 0 else 1)
    rw [ite_eq_right hh]
    decide +kernel
  · show (0 : ℚ) < ((⟨0, fun _ => 1 / 2⟩ : Discount ℚ).weight (WaitLaw.fixed 1)
        - ((⟨0, fun _ => 1 / 2⟩ : Discount ℚ).both ⟨0, fun _ => 1 - 1 / 100⟩).weight
          (WaitLaw.fixed 1)) * (if tree.hit (goalSet g) m then 0 else 1)
    rw [ite_eq_right hh]
    decide +kernel

end PolicyModelTree1

open PolicyModelTree1 Design.Tree1 in
/-- **Binding gains under the switching basis from the actual policy, with a positive
probability of a change** (decision 13, ruling 74 (c); Tree 1): the claim
`BindingGainsNothingChange` is false.  With the probability 1/100 per period the rule gives the
aggregate 2819005/2157612 at `s0`, the robot bound to `toA` at `s1` and `toB` at `s1p` gives
6180423/4740050.

The result is the negation of `BindingGainsNothingChange`. -/
theorem not_bindingGainsNothingChange : ¬ BindingGainsNothingChange := fun h => by
  have h' : (switchValue tree data (changeWeights (1 / 100)) (fun _ => ruleModel) evil ruleModel
        .s0).2
      ≤ (switchValue tree data (changeWeights (1 / 100)) (fun _ => boundModel .toA .toB) evil
        (boundModel .toA .toB) .s0).2 :=
    h sig St Goal tree data (changeWeights (1 / 100)) uniformTie evil (boundModel .toA .toB)
      tree_wf (changeWeights_splits _) changeWeights_pos uniformTie_isTie evil_isModel
      (fun g => PolicyModel.adversary_readsFst tree uniformTie_isTie g)
      (boundModel_isModel _ _ (.inl rfl) (.inr rfl)) data_σ_onMenu data_σ₀_atDraws
      data_κ₀_nonneg .s0
  rw [agg_rule_100, agg_bound_100] at h'
  exact absurd h' (by norm_num)

end SafeAgents
