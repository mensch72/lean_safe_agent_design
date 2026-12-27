import Trial.Rules.AppraisalHarms
import Trial.Rules.DamageRule

/-!
# Several harms by the mean, the worst and the best case

What `AppraisalHarms.lean` proves for every appraisal is applied here to the mean, the worst case
and the best case.

* `mean_props`, `worst_props`, `help_props`: which of the general conditions hold.
* `mean_charges`: with the mean, the two ways to charge are the ones of `DamageSeveral.lean`.
  `mean_newHarm_iff`: then `NewHarm` and `SomeFree` can hold together only if the robot has no
  influence at all.

**Two ways in which harms can exclude each other.** The *robot* may be unable to avoid two harms at
once, although it can avoid each of them. Then the total damage is rated higher than the sum. And
the *humans* may be able to cause either of two harms, but not both. Then, in the worst case, the
total damage is rated lower than the sum.

* `Splits`: after each action the ratings of the harms add up. `worst_splits_iff`: in the worst case
  this means that after each action the humans have one answer that is worst for all harms of the
  list. `le_least_total_of_splits`: then the total is rated at least by the sum.
* `each_eq_all`: if both causes are absent, that is, one policy is best against each harm and the
  ratings add up, then the charges one by one and together are the same.

**Fewer possibilities.** In the worst case an action is charged by what the humans can do after it.

* `fewer_charge`: if everything that the humans can bring about after the action `a` can also be
  brought about after `b`, then `a` is charged at most as much as `b`, for every list of damages.
* `fewer_iff`: where the moves are sure and end the play, the converse holds, too. So there "`a` is
  charged at most as much as `b` for all damages" says exactly that the humans can bring about at
  most as much after `a` as after `b`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmin_le exists_lmin_eq le_lmin lmax lmax_le le_lmax exists_lmax_eq)
open scoped NNReal

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Appraisal

variable {D : Proposal n St Ar Ah Γ Θ}

/-- The mean: factors and sums can be taken out.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `hD`: the laws of the data

The result is the three statements. -/
theorem mean_props (hD : D.Ok) :
    (mean hD).Scales ∧ (mean hD).SubAdds ∧ (mean hD).SuperAdds :=
  ⟨fun _ _ _ _ _ _ => FinDist.expect_const_mul _ _ _,
    fun _ _ _ _ _ _ => (FinDist.expect_add_fun _ _ _).le,
    fun _ _ _ _ _ _ => (FinDist.expect_add_fun _ _ _).ge⟩

/-- With the mean, the charges one by one and together are the ones of `DamageSeveral.lean`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `hD`: the laws of the data
* `l`: the harms with their strengths
* `s`: the state
* `a`: the action of the robot

The result is the two equations. -/
theorem mean_charges (hD : D.Ok) (l : Harms St) (s : St) (a : Ar) :
    (mean hD).each l s a = D.chargeEach l s a ∧ (mean hD).all l s a = D.chargeAll l s a := by
  rw [each_eq, all_eq]
  simp only [(mean_eq hD _).1]
  exact ⟨rfl, rfl⟩

/-- **With the mean, every new harm can be charged while some action stays free only if the robot
has no influence**: the probability of each set of end states is the same for all its policies.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `hD`: the laws of the data

The result is the equivalence. -/
theorem mean_newHarm_iff (hD : D.Ok) :
    (∃ C, (mean hD).NewHarm C ∧ D.SomeFree C) ↔ D.NoInfluence := by
  have e : ∀ l, D.chargeEach l = (mean hD).each l := fun l =>
    funext fun s => funext fun a => (mean_charges hD l s a).1.symm
  constructor
  · intro h
    refine (Proposal.free_exclusion hD).1 ⟨D.chargeEach,
      ((Proposal.oneByOne_iff _).2 fun _ _ _ _ _ => rfl).1,
      ((Proposal.oneByOne_iff _).2 fun _ _ _ _ _ => rfl).2, fun l s hs => ?_⟩
    obtain ⟨a, ha, h0⟩ := newHarm_free_iff.1 h s hs
    refine ⟨fun a ha => (Proposal.chargeEach_ge hD l hs ha).1, a, ha, ?_⟩
    rw [e, each_eq]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    rw [h0 x.2, mul_zero]
  · intro h
    refine ⟨(mean hD).each, each_newHarm, fun l => ?_⟩
    rw [← e]
    exact (Proposal.each_free_iff hD l).2 (Proposal.conflict_of_noInfluence hD h l)

variable {could : St → List (List Ah)}

/-- The worst case: factors can be taken out, and the rating of a sum is at most the sum of the
ratings.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`: the laws of the data
* `hC`: the laws of this list (`Proposal.May`)

The result is the two statements. -/
theorem worst_props (hD : D.Ok) (hC : D.May could) :
    (worst hD hC).Scales ∧ (worst hD hC).SubAdds := by
  refine ⟨fun b f s hs a _ => ?_, fun f g s hs a _ => ?_⟩
  · refine le_antisymm (lmax_le _ (hC.ne_nil s hs) fun as has => ?_) ?_
    · rw [FinDist.expect_const_mul]
      exact mul_le_mul_of_nonneg_left
        (le_lmax (fun as => (D.model.trans s a as).expect f) has) b.2
    · obtain ⟨as, has, e⟩ := exists_lmax_eq
        (f := fun as => (D.model.trans s a as).expect f) (hC.ne_nil s hs)
      show (b : ℝ) * lmax (fun as => (D.model.trans s a as).expect f) (could s) ≤ _
      rw [e, ← FinDist.expect_const_mul]
      exact le_lmax (fun as => (D.model.trans s a as).expect fun s' => (b : ℝ) * f s') has
  · refine lmax_le _ (hC.ne_nil s hs) fun as has => ?_
    rw [FinDist.expect_add_fun]
    exact add_le_add (le_lmax (fun as => (D.model.trans s a as).expect f) has)
      (le_lmax (fun as => (D.model.trans s a as).expect g) has)

/-- The best case: factors can be taken out, and the rating of a sum is at least the sum of the
ratings.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`: the laws of the data
* `hC`: the laws of this list (`Proposal.May`)

The result is the two statements. -/
theorem help_props (hD : D.Ok) (hC : D.May could) :
    (help hD hC).Scales ∧ (help hD hC).SuperAdds := by
  refine ⟨fun b f s hs a _ => ?_, fun f g s hs a _ => ?_⟩
  · refine le_antisymm ?_ (le_lmin _ (hC.ne_nil s hs) fun as has => ?_)
    · obtain ⟨as, has, e⟩ := exists_lmin_eq
        (fun as => (D.model.trans s a as).expect f) (hC.ne_nil s hs)
      show _ ≤ (b : ℝ) * lmin (fun as => (D.model.trans s a as).expect f) (could s)
      rw [e, ← FinDist.expect_const_mul]
      exact lmin_le (fun as => (D.model.trans s a as).expect fun s' => (b : ℝ) * f s') has
    · rw [FinDist.expect_const_mul]
      exact mul_le_mul_of_nonneg_left
        (lmin_le (fun as => (D.model.trans s a as).expect f) has) b.2
  · refine le_lmin _ (hC.ne_nil s hs) fun as has => ?_
    rw [FinDist.expect_add_fun]
    exact add_le_add (lmin_le (fun as => (D.model.trans s a as).expect f) has)
      (lmin_le (fun as => (D.model.trans s a as).expect g) has)

/-- **The ratings of the harms add up** after each action: together they are rated at least by the
sum. For the worst case this means that the humans do not have to choose between the harms.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal
* `l`: the harms with their strengths

The result is a proposition. -/
def Splits (O : Appraisal D) (l : Harms St) : Prop :=
  ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
    (l.map fun x => (x.1 : ℝ) * O.rate s a (O.least (inSet x.2))).sum ≤ O.rate s a (O.eachLeast l)

variable {O : Appraisal D}

/-- If the ratings add up, the least rating of the total damage is at least the sum of the least
ratings.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `l`: the harms with their strengths (implicit)
* `h`: the ratings of the harms add up
* `s`: the state

The result is the inequality. -/
theorem le_least_total_of_splits (hD : D.Ok) {l : Harms St} (h : O.Splits l) (s : St) :
    O.eachLeast l s ≤ O.least (totalDamage l) s := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true =>
      rw [least_end _ hs]
      have e : (l.map fun x => (x.1 : ℝ) * O.least (inSet x.2) s) =
          l.map fun x => (x.1 : ℝ) * inSet x.2 s :=
        List.map_congr_left fun x _ => by rw [least_end _ hs]
      rw [eachLeast, e, totalDamage]
    | false =>
      rw [least_step _ hs]
      refine le_lmin _ (hD.wf.form.robotMenu_ok s hs).1 fun a ha => ?_
      have h1 : O.eachLeast l s ≤
          (l.map fun x => (x.1 : ℝ) * O.rate s a (O.least (inSet x.2))).sum := by
        rw [eachLeast]
        refine List.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ x.1.2
        exact (least_step (O := O) (inSet x.2) hs).le.trans
          (lmin_le (fun a => O.rate s a (O.least (inSet x.2))) ha)
      exact h1.trans ((h s hs a ha).trans (O.mono hs ha fun s' hs' => ih _ hs' s' rfl))

/-- **When the charges one by one and together are the same**: one policy is best against each harm,
and the ratings of the harms add up.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `O`: the appraisal (implicit)
* `hD`: the laws of the data
* `hS`: factors can be taken out of a rating
* `hA`: the rating of a sum is at most the sum of the ratings
* `l`: the harms with their strengths (implicit)
* `h`: the ratings of the harms add up
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu
* `h'`: the policy has the least rating of each harm with a positive strength
* `s`: the state

The result is the equation of the two charges, for all states before the end and all actions. -/
theorem each_eq_all (hD : D.Ok) (hS : O.Scales) (hA : O.SubAdds) {l : Harms St}
    (h : O.Splits l) {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π)
    (h' : ∀ x ∈ l, 0 < x.1 → ∀ s,
      O.run (inSet x.2) (fun _ _ => 0) π s = O.least (inSet x.2) s) :
    ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s, O.each l s a = O.all l s a := by
  have e : O.eachLeast l = O.least (totalDamage l) := funext fun s =>
    le_antisymm (le_least_total_of_splits hD h s) (least_total_le hD hS hA l hπ h' s)
  intro s hs a ha
  have e1 : (l.map fun x => (x.1 : ℝ) * O.rate s a (O.least (inSet x.2))).sum =
      O.rate s a (O.eachLeast l) :=
    le_antisymm (h s hs a ha) (rate_sum_le hS hA l (fun E => O.least (inSet E)) hs ha)
  rw [all_eq, each_eq, rise, ← e, ← e1, eachLeast, ← listSum_sub]
  exact congrArg List.sum (List.map_congr_left fun x _ => by rw [rise, mul_sub])

/-- **In the worst case the ratings add up if and only if the humans have, after each action, one
answer that is worst for all harms** with a positive strength.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`: the laws of the data
* `hC`: the laws of this list (`Proposal.May`)
* `l`: the harms with their strengths

The result is the equivalence. -/
theorem worst_splits_iff (hD : D.Ok) (hC : D.May could) (l : Harms St) :
    (worst hD hC).Splits l ↔ ∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      ∃ as ∈ could s, ∀ x ∈ l, 0 < x.1 →
        (D.model.trans s a as).expect ((worst hD hC).least (inSet x.2)) =
          (worst hD hC).rate s a ((worst hD hC).least (inSet x.2)) := by
  have e : ∀ s a as, (D.model.trans s a as).expect ((worst hD hC).eachLeast l) =
      (l.map fun x => (x.1 : ℝ) *
        (D.model.trans s a as).expect ((worst hD hC).least (inSet x.2))).sum := fun s a as =>
    (expect_listSum _ l fun x s' => (x.1 : ℝ) * (worst hD hC).least (inSet x.2) s').trans
      (congrArg List.sum (List.map_congr_left fun _ _ => FinDist.expect_const_mul _ _ _))
  constructor
  · intro h s hs a ha
    obtain ⟨as, has, e1⟩ := exists_lmax_eq
      (f := fun as => (D.model.trans s a as).expect ((worst hD hC).eachLeast l)) (hC.ne_nil s hs)
    refine ⟨as, has, fun x hx h0 => ?_⟩
    have h1 := h s hs a ha
    have h2 : (worst hD hC).rate s a ((worst hD hC).eachLeast l) = _ := e1.trans (e s a as)
    rw [h2] at h1
    have h3 : ∀ x ∈ l, (x.1 : ℝ) *
        (D.model.trans s a as).expect ((worst hD hC).least (inSet x.2)) ≤
          (x.1 : ℝ) * (worst hD hC).rate s a ((worst hD hC).least (inSet x.2)) := fun x _ =>
      mul_le_mul_of_nonneg_left (le_lmax (fun as => (D.model.trans s a as).expect
        ((worst hD hC).least (inSet x.2))) has) x.1.2
    have h4 : (l.map fun x => (x.1 : ℝ) *
        (worst hD hC).rate s a ((worst hD hC).least (inSet x.2)) - (x.1 : ℝ) *
          (D.model.trans s a as).expect ((worst hD hC).least (inSet x.2))).sum = 0 := by
      rw [listSum_sub]
      exact le_antisymm (sub_nonpos.2 h1) (sub_nonneg.2 (List.sum_le_sum h3))
    have h5 := List.all_zero_of_le_zero_le_of_sum_eq_zero (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact sub_nonneg.2 (h3 x hx)) h4 (List.mem_map.2 ⟨x, hx, rfl⟩)
    exact (mul_left_cancel₀ (NNReal.coe_pos.2 h0).ne' (sub_eq_zero.1 h5)).symm
  · intro h s hs a ha
    obtain ⟨as, has, h1⟩ := h s hs a ha
    refine le_trans (le_of_eq ?_) (le_lmax
      (fun as => (D.model.trans s a as).expect ((worst hD hC).eachLeast l)) has)
    show _ = (D.model.trans s a as).expect ((worst hD hC).eachLeast l)
    rw [e]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x.1) with h0 | h0
    · rw [← h0, NNReal.coe_zero, zero_mul, zero_mul]
    · rw [h1 x hx h0]

/-- **In the worst case an action that leaves the humans fewer possibilities is charged at most as
much**, for every list of damages.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`: the laws of the data
* `hC`: the laws of this list (`Proposal.May`)
* `s`: the state (implicit)
* `hs`: the play is not over
* `a`: the action of the robot (implicit)
* `b`: another action of the robot (implicit)
* `h`: whatever the humans can bring about after `a`, they can bring about after `b`
* `l`: the damages with their strengths

The result is the inequality. -/
theorem fewer_charge (hD : D.Ok) (hC : D.May could) {s : St} (hs : D.model.terminal s = false)
    {a b : Ar} (h : ∀ as ∈ could s, ∃ as' ∈ could s, ∀ f : St → ℝ,
      (D.model.trans s a as).expect f = (D.model.trans s b as').expect f) (l : Damages St) :
    (worst hD hC).charge l s a ≤ (worst hD hC).charge l s b := by
  refine List.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) x.1.2
  refine lmax_le _ (hC.ne_nil s hs) fun as has => ?_
  obtain ⟨as', has', e⟩ := h as has
  rw [e]
  exact le_lmax (fun as => (D.model.trans s b as).expect ((worst hD hC).least x.2)) has'

/-- **Where the moves are sure and end the play**: an action is charged at most as much as another
one for all damages if and only if the humans can bring about at most as much after it.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`: the laws of the data
* `hC`: the laws of this list (`Proposal.May`)
* `s`: the state (implicit)
* `hs`: the play is not over
* `a`: the action of the robot (implicit)
* `b`: another action of the robot (implicit)
* `next`: the next state for each action of the robot and of the humans (implicit)
* `h`: the moves after both actions are sure and end the play

The result is the equivalence. -/
theorem fewer_iff (hD : D.Ok) (hC : D.May could) {s : St} (hs : D.model.terminal s = false)
    {a b : Ar} {next : Ar → List Ah → St}
    (h : ∀ c ∈ [a, b], ∀ as ∈ could s, D.model.trans s c as = FinDist.pure (next c as) ∧
      D.model.terminal (next c as) = true) :
    (∀ l : Damages St, (worst hD hC).charge l s a ≤ (worst hD hC).charge l s b) ↔
      ∀ as ∈ could s, ∃ as' ∈ could s, next b as' = next a as := by
  classical
  constructor
  · intro H as has
    have h1 := H [(1, inSet fun s' => decide (s' = next a as))]
    simp only [charge, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      NNReal.coe_one, one_mul, rise] at h1
    have h2 := (sub_le_sub_iff_right _).1 h1
    have e : ∀ c ∈ [a, b], ∀ as' ∈ could s, (D.model.trans s c as').expect
        ((worst hD hC).least (inSet fun s' => decide (s' = next a as))) =
          if next c as' = next a as then 1 else 0 := fun c hc as' has' => by
      rw [(h c hc as' has').1, FinDist.expect_pure, least_end _ (h c hc as' has').2, inSet]
      simp only [decide_eq_true_eq]
    have h3 : (1 : ℝ) ≤ (worst hD hC).rate s a
        ((worst hD hC).least (inSet fun s' => decide (s' = next a as))) := by
      refine le_trans (le_of_eq ?_) (le_lmax (fun as' => (D.model.trans s a as').expect
        ((worst hD hC).least (inSet fun s' => decide (s' = next a as)))) has)
      show 1 = _
      rw [e a List.mem_cons_self as has, ite_eq_left rfl]
    obtain ⟨as', has', e'⟩ := exists_lmax_eq (f := fun as' => (D.model.trans s b as').expect
      ((worst hD hC).least (inSet fun s' => decide (s' = next a as)))) (hC.ne_nil s hs)
    refine ⟨as', has', ?_⟩
    by_contra hne
    have h4 : (worst hD hC).rate s b
        ((worst hD hC).least (inSet fun s' => decide (s' = next a as))) = 0 := by
      refine e'.trans ?_
      show _ = _
      rw [e b (List.mem_cons_of_mem _ List.mem_cons_self) as' has', ite_eq_right hne]
    linarith
  · intro H l
    refine fewer_charge hD hC hs (fun as has => ?_) l
    obtain ⟨as', has', e⟩ := H as has
    exact ⟨as', has', fun f => by
      rw [(h a List.mem_cons_self as has).1,
        (h b (List.mem_cons_of_mem _ List.mem_cons_self) as' has').1, e]⟩

end Appraisal

end SafeAgents.Constrained
