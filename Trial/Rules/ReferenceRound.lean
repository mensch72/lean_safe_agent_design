import Trial.Rules.ConstrainedDoor
import Trial.Rules.ReferenceRoundLocal

/-!
# The choice at a state of a Round model (trial)

The setting of the constrained rules, a menu with the levels `ℓ`, the assistance values and the
present function `Λ` (`ChoicePoint`), read off a model of the Round domain:

* `choiceAt M πr s p`: the robot's policy `πr`, but with the probabilities `p` at the state `s`;
* `roundPoint M L who πr q v s`: the choice point at `s`, for **any** object `L` of long-term power
  on the Round domain. After the action `a` the level is `E[L(s′) ∣ s, a]`; the present function
  gives the long-term power at `s` under the policy `choiceAt M πr s p`. So the capabilities at `s`,
  the present power there and the law of the next state all follow the choice.

**The paper's metric at `ρ = 1`** (`paperLP γh ζ ξ γr η 1`):

* `roundPoint_present`: its present function has the form `metricPresent` of
  `Trial/Rules/ConstrainedDoor.lean`: the present term `2^(−η P(s))`, which depends on the choice,
  and for each action the number `E[2^(−L(s′)) ∣ s, a]`, which does not;
* `roundPoint_ok`: at every state that is not terminal, in every model of the Round domain, the
  choice point meets `ChoicePoint.Ok`: `Λ` is continuous on the laws on the menu;
* `round_own_exists`: so the rule that uses its own long-term power as the reference has a solution
  at every such state (statement 1 of the work on constrained rules, in the models). The model is
  acyclic; the equation arises all the same, because `Λ` at `s` reads the choice at `s`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions
`choiceAt` and `roundPoint` are for review.
-/

namespace SafeAgents.Constrained

open Set

variable {n : ℕ} {St Ar Ah Γ : Type}

/-! ### The choice point of a Round model -/

/-- **The robot's policy with another choice at one state.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans' actions
  and the goal labels (implicit)
* `[DecidableEq St]`: equality of states, to change the policy at one of them
* `M`: the model, read for the robot's menu
* `πr`: the robot's policy
* `s`: the state
* `p`: the probabilities of the robot's actions at `s`

The result is the policy that chooses at `s` with the probabilities `p` and follows `πr` at all
other states. -/
def choiceAt [DecidableEq St] (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (s : St)
    (p : Ar → ℝ) : St → FinDist ℝ Ar :=
  Function.update πr s (FinDist.ofFn (M.robotMenu s) p)

/-- **The law of the next state after an action of the robot.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `choiceAt`
* `M`: the model, read for its transition kernel
* `ν`: the joint law of the humans
* `s`: the state
* `a`: the robot's action

The result is a weighted list of states. -/
def nextLaw (M : RoundModel n St Ar Ah Γ ℝ) (ν : St → FinDist ℝ (List Ah)) (s : St) (a : Ar) :
    FinDist ℝ St := (ν s).bind fun as => M.trans s a as

/-- **The choice at a state of a Round model as a choice point**, for an object of long-term power.
Why this form: `after a` is the summand `E[L(s′) ∣ s, a]` of ruling 90, with the humans behaving as
they do when no goal is given; `present p` is the metric at `s` itself, for the policy whose choice
at `s` is `p`, so that everything that the metric reads of that choice is in it.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `choiceAt`
* `M`: the model
* `L`: the object of long-term power
* `who`: the humans whose power counts
* `πr`: the robot's policy at the later states
* `q`: the assistance values of the actions
* `v`: the level that was set earlier
* `s`: the state

The result is the choice point. -/
noncomputable def roundPoint [DecidableEq St] (M : RoundModel n St Ar Ah Γ ℝ)
    (L : RoundLPObject ℝ) (who : List (Fin n)) (πr : St → FinDist ℝ Ar) (q : Ar → ℝ) (v : ℝ)
    (s : St) : ChoicePoint Ar where
  menu := M.robotMenu s
  after := fun a => (nextLaw M M.joint s a).expect fun s' => L.val M πr who s'
  assist := q
  present := fun p => L.val M (choiceAt M πr s p) who s
  level := v

/-! ### The changed policy -/

/-- The policy with another choice at one state is a policy on the menus.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `choiceAt`
* `M`, `πr`: the model and the policy, admissible
* `hM`: `M` lies in the Round domain, and `πr` is a policy on its menus
* `s`: the state
* `p`: a law on the menu at `s`
* `hp`: `p` is a law on the menu at `s`

The result is that the model and the changed policy are admissible. -/
theorem choiceAt_adm [DecidableEq St] {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M πr) (s : St) {p : Ar → ℝ} (hp : p ∈ lawsOn (M.robotMenu s)) :
    Adm (roundDomain ℝ) M (choiceAt M πr s p) := by
  refine ⟨hM.1, fun s' => ?_⟩
  by_cases h : s' = s
  · subst h
    have e : choiceAt M πr s' p s' = FinDist.ofFn (M.robotMenu s') p := Function.update_self _ _ _
    rw [e]
    refine ⟨fun a ⟨w, hw, _⟩ => ?_, fun _ => ⟨fun x hx => ?_, ?_⟩⟩
    · obtain ⟨b, hb, e'⟩ := List.mem_map.1 hw
      have e1 : b = a := congrArg Prod.fst e'
      exact e1 ▸ hb
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact hp.1 b
    · show (((M.robotMenu s').map fun a => (a, p a)).map Prod.snd).sum = 1
      rw [List.map_map]
      exact hp.2.2
  · have e : choiceAt M πr s p s' = πr s' := Function.update_of_ne h _ _
    rw [e]
    exact hM.2 s'

/-- At states of lower rank the changed policy is the old one.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `choiceAt`
* `M`, `πr`, `s`, `p`: the data of the changed policy
* `s'`: a state of a lower rank than `s`
* `h`: `s'` has a lower rank than `s`

The result is the equality of the two choices at `s'`. -/
theorem choiceAt_of_rank_lt [DecidableEq St] (M : RoundModel n St Ar Ah Γ ℝ)
    (πr : St → FinDist ℝ Ar) (s : St) (p : Ar → ℝ) (s' : St) (h : M.rank s' < M.rank s) :
    choiceAt M πr s p s' = πr s' :=
  Function.update_of_ne (fun e => by rw [e] at h; exact lt_irrefl _ h) _ _

/-- **The expectation over the next state, action by action.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `choiceAt`
* `M`, `πr`, `s`, `p`: the data of the changed policy
* `ν`: the joint law of the humans
* `f`: a function of the next state

The result is `E f(s′) = Σ_a p(a) E[f(s′) ∣ s, a]`. -/
theorem expect_choiceAt [DecidableEq St] (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (s : St) (p : Ar → ℝ) (ν : St → FinDist ℝ (List Ah)) (f : St → ℝ) :
    (M.stepLaw (choiceAt M πr s p) ν s).expect f =
      ((M.robotMenu s).map fun a => p a * (nextLaw M ν s a).expect f).sum := by
  have e : choiceAt M πr s p s = FinDist.ofFn (M.robotMenu s) p := Function.update_self _ _ _
  show ((choiceAt M πr s p s).bind fun a => nextLaw M ν s a).expect f = _
  rw [e, FinDist.expect_bind]
  show (((M.robotMenu s).map fun a => (a, p a)).map fun x =>
    x.2 • (nextLaw M ν s x.1).expect f).sum = _
  rw [List.map_map]
  rfl

/-! ### The paper's metric at `ρ = 1` -/

/-- **The recursion at the state of the choice**: `2^(−Λ(p))` is the present term, which depends on
the choice, plus the discounted mean of numbers that do not.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `choiceAt`
* `M`, `πr`: the model and the policy, admissible
* `hM`: `M` lies in the Round domain, and `πr` is a policy on its menus
* `γh`, `ζ`, `ξ`, `γr`, `η`: the parameters of the metric, `0 ≤ γr`
* `hγ`: `0 ≤ γr`
* `who`: the counted humans, without repetitions and not empty
* `hwho`: no human is counted twice
* `hne`: at least one human is counted
* `s`: a state that is not terminal
* `hs`: the state is not terminal
* `p`: a law on the menu at `s`
* `hp`: `p` is a law on the menu at `s`

The result is `2^(−Λ(p)) = 2^(−η P_p(s)) + γ_r Σ_a p(a) E[2^(−L(s′)) ∣ s, a]`. -/
theorem paper_low [DecidableEq St] {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M πr) (γh ζ ξ : ℝ) {γr : ℝ} (hγ : 0 ≤ γr) (η : ℝ)
    {who : List (Fin n)} (hwho : who.Nodup) (hne : who ≠ []) {s : St} (hs : M.terminal s = false)
    {p : Ar → ℝ} (hp : p ∈ lawsOn (M.robotMenu s)) :
    (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M (choiceAt M πr s p) who s)) =
      (2 : ℝ) ^ (-(η * (paperPP γh ζ ξ).val M (choiceAt M πr s p) who s)) +
        γr * ((M.robotMenu s).map fun a => p a * (nextLaw M M.joint s a).expect fun s' =>
          (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M πr who s'))).sum := by
  have hM' := choiceAt_adm hM s hp
  have h := paperLP_low hM' γh ζ ξ hγ η hwho hne s
  rw [ite_eq_right (by rw [hs]; exact Bool.false_ne_true)] at h
  rw [h, ← expect_choiceAt M πr s p M.joint]
  refine congrArg _ (congrArg (fun z => γr * z) (FinDist.expect_congr _ _ _ fun y hy hy0 => ?_))
  have hlt : M.rank y.1 < M.rank s :=
    RoundModel.stepLaw_rank_lt hM'.1 hM'.2 hM'.1.joint_joint hs ⟨y.2, hy, hy0⟩
  exact congrArg (fun z => (2 : ℝ) ^ (-z)) (paperLP_local hM' hM γh ζ ξ hγ η
    (fun s' h' => choiceAt_of_rank_lt M πr s p s' h') hwho hne y.1 hlt)

/-- **The present function of the paper's metric has the form `metricPresent`** with `κ = 1` and the
robot's discount factor.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `M`, `πr`, `hM`, `γh`, `ζ`, `ξ`, `γr`, `hγ`, `η`,
  `who`, `hwho`, `hne`, `s`, `hs`, `p`, `hp`: as in `paper_low`
* `q`, `v`: the assistance values and the level that was set earlier

The result is that equation at every law on the menu. -/
theorem roundPoint_present [DecidableEq St] {M : RoundModel n St Ar Ah Γ ℝ}
    {πr : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M πr) (γh ζ ξ : ℝ) {γr : ℝ} (hγ : 0 ≤ γr)
    (η : ℝ) {who : List (Fin n)} (hwho : who.Nodup) (hne : who ≠ []) (q : Ar → ℝ) (v : ℝ) {s : St}
    (hs : M.terminal s = false) {p : Ar → ℝ} (hp : p ∈ lawsOn (M.robotMenu s)) :
    (roundPoint M (paperLP γh ζ ξ γr η 1) who πr q v s).present p =
      metricPresent 1 γr (M.robotMenu s)
        (fun p => (2 : ℝ) ^ (-(η * (paperPP γh ζ ξ).val M (choiceAt M πr s p) who s)))
        (fun a => (nextLaw M M.joint s a).expect fun s' =>
          (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M πr who s'))) p := by
  rw [metricPresent, ← paper_low hM γh ζ ξ hγ η hwho hne hs hp,
    Real.logb_rpow two_pos (by norm_num)]
  show (paperLP γh ζ ξ γr η 1).val M (choiceAt M πr s p) who s = _
  ring

/-- **The capability at the state of the choice is affine in the choice.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `M`, `πr`, `hM`, `s`, `hs`, `p`, `hp`: as in
  `paper_low`
* `γh`: the human's discount factor
* `i`, `g`: the human and a listed goal
* `hg`: the goal is listed

The result is 1 in the goal, and `γ_h Σ_a p(a) E[C(s′) ∣ s, a]` outside it. -/
theorem paperC_choiceAt [DecidableEq St] {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M πr) (γh : ℝ) {s : St} (hs : M.terminal s = false) {p : Ar → ℝ}
    (hp : p ∈ lawsOn (M.robotMenu s)) {i : Fin n} {g : Γ} (hg : g ∈ M.goals i) :
    (paperC γh).val M (choiceAt M πr s p) i g s = if M.target g s = true then 1 else
      γh * ((M.robotMenu s).map fun a =>
        p a * (nextLaw M (M.cond i g) s a).expect ((paperC γh).val M πr i g)).sum := by
  have hM' := choiceAt_adm hM s hp
  by_cases ht : M.target g s = true
  · rw [ite_eq_left ht, paperC_target hM' hg ht]
  · rw [ite_eq_right ht, paperC_step hM' hg hs (Bool.eq_false_iff.2 ht),
      ← expect_choiceAt M πr s p (M.cond i g)]
    refine congrArg (fun z => γh * z) (FinDist.expect_congr _ _ _ fun y hy hy0 => ?_)
    have hlt : M.rank y.1 < M.rank s :=
      RoundModel.stepLaw_rank_lt hM'.1 hM'.2 (hM'.1.cond_joint i g hg) hs ⟨y.2, hy, hy0⟩
    exact paperC_local hM' hM γh (fun s' h' => choiceAt_of_rank_lt M πr s p s' h') hg y.1 hlt

/-- **In every model of the Round domain the paper's metric gives a choice point that meets
`ChoicePoint.Ok`**, at every state that is not terminal: long-term power at the state is continuous
in the choice there. By coverage every human has a goal that contains the state, so that no
individual power is a logarithm of 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `choiceAt`
* `M`, `πr`: the model and the policy, admissible
* `hM`: `M` lies in the Round domain, and `πr` is a policy on its menus
* `γh`, `ζ`, `ξ`, `γr`, `η`: the parameters of the metric, with `0 ≤ γh`, `0 < ζ` and `0 ≤ γr`
* `hγh`: `0 ≤ γh`
* `hζ`: `0 < ζ`
* `hγ`: `0 ≤ γr`
* `who`: the counted humans, without repetitions and not empty
* `hwho`: no human is counted twice
* `hne`: at least one human is counted
* `q`, `v`: the assistance values and the level that was set earlier
* `s`: a state that is not terminal
* `hs`: the state is not terminal

The result is `ChoicePoint.Ok`. -/
theorem roundPoint_ok [DecidableEq St] {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M πr) {γh ζ : ℝ} (hγh : 0 ≤ γh) (hζ : 0 < ζ) (ξ : ℝ) {γr : ℝ}
    (hγ : 0 ≤ γr) (η : ℝ) {who : List (Fin n)} (hwho : who.Nodup) (hne : who ≠ []) (q : Ar → ℝ)
    (v : ℝ) {s : St} (hs : M.terminal s = false) :
    (roundPoint M (paperLP γh ζ ξ γr η 1) who πr q v s).Ok := by
  refine ⟨(hM.1.form.robotMenu_ok s hs).1, (hM.1.form.robotMenu_ok s hs).2, ?_⟩
  show ContinuousOn (fun p => (paperLP γh ζ ξ γr η 1).val M (choiceAt M πr s p) who s)
    (lawsOn (M.robotMenu s))
  rw [continuousOn_iff_continuous_domRestrict]
  have hval : ∀ a : Ar, Continuous fun p : lawsOn (M.robotMenu s) => (p : Ar → ℝ) a := fun a =>
    (continuous_apply a).comp continuous_subtype_val
  -- capabilities
  have hC : ∀ i, ∀ g ∈ M.goals i, Continuous fun p : lawsOn (M.robotMenu s) =>
      (paperC γh).val M (choiceAt M πr s p) i g s := by
    intro i g hg
    refine Continuous.congr ?_ fun p => (paperC_choiceAt hM γh hs p.2 hg).symm
    by_cases ht : M.target g s = true
    · simp only [ht, ite_true]
      exact continuous_const
    · simp only [ht]
      exact continuous_const.mul (continuous_list_sum _ fun a _ => (hval a).mul continuous_const)
  -- individual power
  have hX : ∀ i, Continuous fun p : lawsOn (M.robotMenu s) => ((M.goals i).map fun g =>
      (paperC γh).val M (choiceAt M πr s p) i g s ^ ζ).sum := fun i =>
    continuous_list_sum _ fun g hg => (hC i g hg).rpow_const fun _ => Or.inr hζ.le
  have hX1 : ∀ i (p : lawsOn (M.robotMenu s)), 1 ≤ ((M.goals i).map fun g =>
      (paperC γh).val M (choiceAt M πr s p) i g s ^ ζ).sum := by
    intro i p
    obtain ⟨g, hg, ht⟩ := hM.1.coverage i s
    have hM' := choiceAt_adm hM s p.2
    have h1 : (paperC γh).val M (choiceAt M πr s p) i g s ^ ζ = 1 := by
      rw [paperC_target hM' hg ht, Real.one_rpow]
    rw [← h1]
    refine List.single_le_sum (fun x hx => ?_) _ (List.mem_map.2 ⟨g, hg, rfl⟩)
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hx
    exact Real.rpow_nonneg (paperC_nonneg hM' hg' hγh s) ζ
  have hI : ∀ i, Continuous fun p : lawsOn (M.robotMenu s) =>
      (paperIP γh ζ).val M (choiceAt M πr s p) i s := fun i =>
    (hX i).logb fun p => (one_pos.trans_le (hX1 i p)).ne'
  -- present aggregate power
  have hY : Continuous fun p : lawsOn (M.robotMenu s) => (who.map fun i =>
      (2 : ℝ) ^ (-(ξ * (paperIP γh ζ).val M (choiceAt M πr s p) i s))).sum :=
    continuous_list_sum _ fun i _ =>
      (Real.continuous_const_rpow two_ne_zero).comp (continuous_const.mul (hI i)).neg
  have hY0 : ∀ p : lawsOn (M.robotMenu s), 0 < (who.map fun i =>
      (2 : ℝ) ^ (-(ξ * (paperIP γh ζ).val M (choiceAt M πr s p) i s))).sum := fun p => by
    refine List.sum_pos _ (fun x hx => ?_) fun h => hne (List.map_eq_nil_iff.1 h)
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact Real.rpow_pos_of_pos two_pos _
  have hP : Continuous fun p : lawsOn (M.robotMenu s) =>
      (paperPP γh ζ ξ).val M (choiceAt M πr s p) who s :=
    (hY.logb fun p => (hY0 p).ne').neg
  -- long-term power
  have hG : Continuous fun p : lawsOn (M.robotMenu s) =>
      (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M (choiceAt M πr s p) who s)) := by
    refine Continuous.congr ?_ fun p => (paper_low hM γh ζ ξ hγ η hwho hne hs p.2).symm
    exact ((Real.continuous_const_rpow two_ne_zero).comp (continuous_const.mul hP).neg).add
      (continuous_const.mul (continuous_list_sum _ fun a _ => (hval a).mul continuous_const))
  have hL : Continuous fun p : lawsOn (M.robotMenu s) => -Real.logb 2
      ((2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M (choiceAt M πr s p) who s))) :=
    (hG.logb fun p => (Real.rpow_pos_of_pos two_pos _).ne').neg
  refine hL.congr fun p => ?_
  rw [Real.logb_rpow two_pos (by norm_num), neg_neg]
  rfl

/-- **The rule that uses its own long-term power has a solution in every Round model**, at every
state that is not terminal, for the paper's metric at `ρ = 1`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`, `M`, `πr`, `hM`, `γh`, `ζ`, `hγh`, `hζ`, `ξ`,
  `γr`, `hγ`, `η`, `who`, `hwho`, `hne`, `q`, `v`, `s`, `hs`: as in `roundPoint_ok`
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is a reference `r` that is the long-term power at `s` when the robot chooses there by the
law of the rule with the reference `r`. -/
theorem round_own_exists [DecidableEq St] {M : RoundModel n St Ar Ah Γ ℝ}
    {πr : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M πr) {γh ζ : ℝ} (hγh : 0 ≤ γh)
    (hζ : 0 < ζ) (ξ : ℝ) {γr : ℝ} (hγ : 0 ≤ γr) (η : ℝ) {who : List (Fin n)} (hwho : who.Nodup)
    (hne : who ≠ []) (q : Ar → ℝ) (v : ℝ) {s : St} (hs : M.terminal s = false) {P : Par}
    (hP : P.Ok) : ∃ r, own P (roundPoint M (paperLP γh ζ ξ γr η 1) who πr q v s) r :=
  own_exists hP (roundPoint_ok hM hγh hζ ξ hγ η hwho hne q v hs)

end SafeAgents.Constrained
