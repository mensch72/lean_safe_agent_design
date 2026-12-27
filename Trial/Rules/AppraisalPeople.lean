import Trial.Rules.Appraisal

/-!
# What the worst and the best case promise, whatever the humans do

`Appraisal.lean` rates what comes after an action, among others by the worst that the humans may do.
Here the humans really act. What they do may be drawn by chance, and it may depend on the whole past
and on the robot's present action (`People`). They only have to keep to the list of what they may do
(`Proposal.Within`). `Proposal.endIf` is the expected damage at the end less all charges.

* `worst_isGreatest`: for each policy of the robot, the rating by the worst case is the greatest
  expected value that the humans can bring about, and they can reach it.
* `help_isLeast`: the rating by the best case is the least one.
* `worst_addsUp_iff`: so in the worst case, charges add up if and only if the greatest expected
  value of "damage less all charges", over all that the humans may do, is the same for every policy
  of the robot.
* `worst_promise`: some policy of the robot keeps the expected damage at most at `least h s`,
  whatever the humans do. And against every policy the humans can bring about at least this much.

For one harm this is known from `SafeAgents/Rules/ProposalWorst.lean`. Here `h` is any number that
is read at the end of the play, for example the total damage of several harms.
-/

namespace SafeAgents.Constrained

open Responsibility (lmin lmin_le exists_lmin_eq le_lmin lmax lmax_le le_lmax exists_lmax_eq)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

/-- **The expected number at the end, less all charges**, if the robot acts by `π` and the humans
act by `ν`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule
* `h`: the number that is read at the end
* `c`: the charge of each action at each state
* `ν`: what the humans really do
* `π`: the policy of the robot

The result is a function of the number of rounds that are played at most, of the past (the newest
step first) and of the present state. -/
noncomputable def endIf (D : Proposal n St Ar Ah Γ Θ) (h : St → ℝ) (c : St → Ar → ℝ)
    (ν : People St Ar Ah) (π : St → FinDist ℝ Ar) : ℕ → List (St × Ar) → St → ℝ
  | 0, _, s => h s
  | k + 1, past, s => if D.model.terminal s then h s else
      (π s).expect fun a => ((ν past s a).expect fun as =>
        (D.model.trans s a as).expect (endIf D h c ν π k ((s, a) :: past))) - c s a

variable {D : Proposal n St Ar Ah Γ Θ}

/-- For one harm and without charges this is the probability of the harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `ν`: what the humans really do
* `π`: the policy of the robot
* `k`: the number of rounds that are played at most
* `past`: the states and actions so far, the newest first
* `s`: the state

The result is an equation. -/
theorem endIf_harm (ν : People St Ar Ah) (π : St → FinDist ℝ Ar) (k : ℕ) :
    ∀ (past : List (St × Ar)) (s : St),
      D.endIf (inSet D.harmful) (fun _ _ => 0) ν π k past s = D.harmIf ν π k past s := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro past s
    cases hs : D.model.terminal s with
    | true =>
      simp only [endIf, harmIf, hs, ite_true]
      rfl
    | false =>
      simp only [endIf, harmIf, hs, Bool.false_eq_true, ite_false, sub_zero]
      exact congrArg _ (funext fun a => congrArg _ (funext fun as =>
        congrArg _ (funext fun s' => ih _ s')))

/-- If the number at the end and all charges change their sign, the expected value changes its sign,
too.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `h`: the number that is read at the end
* `c`: the charge of each action at each state
* `ν`: what the humans really do
* `π`: the policy of the robot
* `k`: the number of rounds that are played at most
* `past`: the states and actions so far, the newest first
* `s`: the state

The result is an equation. -/
theorem endIf_neg (h : St → ℝ) (c : St → Ar → ℝ) (ν : People St Ar Ah) (π : St → FinDist ℝ Ar)
    (k : ℕ) : ∀ (past : List (St × Ar)) (s : St),
      D.endIf (fun s => -h s) (fun s a => -c s a) ν π k past s = -D.endIf h c ν π k past s := by
  have neg : ∀ {α : Type} (d : FinDist ℝ α) (f : α → ℝ), d.expect (fun a => -f a) = -d.expect f :=
    fun d f => by
      have := FinDist.expect_const_mul d f (-1)
      simpa using this
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro past s
    cases hs : D.model.terminal s with
    | true => simp only [endIf, hs, ite_true]
    | false =>
      simp only [endIf, hs, Bool.false_eq_true, ite_false]
      rw [← neg]
      refine congrArg _ (funext fun a => ?_)
      have e : ((ν past s a).expect fun as => (D.model.trans s a as).expect
          (D.endIf (fun s => -h s) (fun s a => -c s a) ν π k ((s, a) :: past))) =
          -(ν past s a).expect fun as => (D.model.trans s a as).expect
            (D.endIf h c ν π k ((s, a) :: past)) := by
        rw [← neg]
        exact congrArg _ (funext fun as => by
          rw [← neg]
          exact congrArg _ (funext fun s' => ih _ s'))
      rw [e]
      ring

/-- The best case for a number is the worst case for its negative.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `f`: the number at the next state
* `s`: the state (implicit)
* `hs`: the humans may do something
* `a`: the action of the robot

The result is an equation. -/
theorem afterHelp_neg {could : St → List (List Ah)} (f : St → ℝ) {s : St} (hs : could s ≠ [])
    (a : Ar) : D.afterHelp could f s a = -D.afterWorst could (fun s' => -f s') s a := by
  have neg : ∀ as, (D.model.trans s a as).expect (fun s' => -f s') =
      -(D.model.trans s a as).expect f := fun as => by
    have := FinDist.expect_const_mul (D.model.trans s a as) f (-1)
    simpa using this
  refine le_antisymm (le_neg.2 (lmax_le _ hs fun as has => ?_))
    (le_lmin _ hs fun as has => neg_le.2 ?_)
  · rw [neg]
    exact neg_le_neg (lmin_le (fun as => (D.model.trans s a as).expect f) has)
  · rw [← neg]
    exact le_lmax (fun as => (D.model.trans s a as).expect fun s' => -f s') has

end Proposal

namespace Appraisal

variable {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}

/-- Whatever the humans do, the expected value is at most the rating by the worst case.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`: the laws of the data
* `hC`: the laws of this list (`Proposal.May`)
* `h`: the number that is read at the end
* `c`: the charge of each action at each state
* `ν`: what the humans really do (implicit)
* `hν`: the humans keep to the list
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu
* `k`: the number of rounds that are played at most
* `past`: the states and actions so far, the newest first
* `s`: the state

The result is the inequality. -/
theorem endIf_le (hD : D.Ok) (hC : D.May could) (h : St → ℝ) (c : St → Ar → ℝ)
    {ν : People St Ar Ah} (hν : D.Within could ν) {π : St → FinDist ℝ Ar}
    (hπ : IsPolicy D.model.robotMenu π) : ∀ (k : ℕ) (past : List (St × Ar)) (s : St),
      D.model.rank s ≤ k → D.endIf h c ν π k past s ≤ (worst hD hC).run h c π s := by
  intro k
  induction k with
  | zero =>
    intro past s hk
    exact (run_end h c π (Proposal.terminal_of_rank hD hk)).ge
  | succ k ih =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true =>
      simp only [Proposal.endIf, hs, ite_true]
      exact (run_end h c π hs).ge
    | false =>
      simp only [Proposal.endIf, hs, Bool.false_eq_true, ite_false]
      rw [run_step h c hπ hs]
      refine FinDist.domQB_expect_mono _ ((hπ s).2 (hD.wf.form.robotMenu_ok s hs).1).1 _ _
        fun a ha' => sub_le_sub_right ?_ _
      have ha := (hπ s).1 a ha'
      obtain ⟨h1, h2⟩ := hν past s a hs ha
      refine expect_le_of_charged h1 fun as has => ?_
      have hj := hC.joint s hs as (h2 as has)
      exact (FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a ha as hj).1 _ _
        fun s' hs' => ih _ s' (by
          have := hD.wf.form.rank_lt s hs a ha as hj s' hs'
          omega)).trans
        (le_lmax (fun as => (D.model.trans s a as).expect ((worst hD hC).run h c π)) (h2 as has))

/-- The humans can reach the rating by the worst case, even with a fixed answer to each state and
action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`: the laws of the data
* `hC`: the laws of this list (`Proposal.May`)
* `h`: the number that is read at the end
* `c`: the charge of each action at each state
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu

The result is such a behaviour of the humans. -/
theorem endIf_reached (hD : D.Ok) (hC : D.May could) (h : St → ℝ) (c : St → Ar → ℝ)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) :
    ∃ ν : People St Ar Ah, D.Within could ν ∧ (∀ past past' s a, ν past s a = ν past' s a) ∧
      ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
        D.endIf h c ν π k past s = (worst hD hC).run h c π s := by
  have key : ∀ s a, ∃ as : List Ah, D.model.terminal s = false → as ∈ could s ∧
      (worst hD hC).rate s a ((worst hD hC).run h c π) =
        (D.model.trans s a as).expect ((worst hD hC).run h c π) := fun s a => by
    cases hs : D.model.terminal s with
    | true => exact ⟨[], fun h => Bool.noConfusion h⟩
    | false =>
      obtain ⟨as, has, e⟩ := exists_lmax_eq
        (f := fun as => (D.model.trans s a as).expect ((worst hD hC).run h c π)) (hC.ne_nil s hs)
      exact ⟨as, fun _ => ⟨has, e⟩⟩
  choose w hw using key
  refine ⟨fun _ s a => FinDist.pure (w s a), fun _ s a hs _ => ⟨FinDist.isProb_pure _,
    fun as has => by
      obtain rfl : as = w s a := FinDist.Charges.of_pure has
      exact (hw s a hs).1⟩, fun _ _ _ _ => rfl, fun k => ?_⟩
  induction k with
  | zero =>
    intro past s hk
    exact (run_end h c π (Proposal.terminal_of_rank hD hk)).symm
  | succ k ih =>
    intro past s hk
    cases hs : D.model.terminal s with
    | true =>
      simp only [Proposal.endIf, hs, ite_true]
      exact (run_end h c π hs).symm
    | false =>
      simp only [Proposal.endIf, hs, Bool.false_eq_true, ite_false]
      rw [run_step h c hπ hs]
      refine FinDist.expect_congr _ _ _ fun a ha h0 => congrArg (· - c s a.1) ?_
      have ha' := (hπ s).1 a.1 ⟨a.2, ha, h0⟩
      have hj := hC.joint s hs _ (hw s a.1 hs).1
      rw [FinDist.expect_pure, (hw s a.1 hs).2]
      refine FinDist.expect_congr _ _ _ fun y hy h1 => ih _ y.1 ?_
      have := hD.wf.form.rank_lt s hs a.1 ha' _ hj y.1 ⟨y.2, hy, h1⟩
      omega

/-- The rating by the best case, from the one by the worst case.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`: the laws of the data
* `hC`: the laws of this list (`Proposal.May`)
* `h`: the number that is read at the end
* `c`: the charge of each action at each state
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu
* `s`: the state

The result is an equation. -/
theorem help_run (hD : D.Ok) (hC : D.May could) (h : St → ℝ) (c : St → Ar → ℝ)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) (s : St) :
    (help hD hC).run h c π s =
      -(worst hD hC).run (fun s => -h s) (fun s a => -c s a) π s := by
  refine (eq_run (O := help hD hC)
    (Φ := fun s => -(worst hD hC).run (fun s => -h s) (fun s a => -c s a) π s) hπ
    (fun s hs => by rw [run_end _ _ π hs, neg_neg]) (fun s hs => ?_) s).symm
  rw [run_step _ _ hπ hs]
  have neg := FinDist.expect_const_mul (π s) (fun a => (worst hD hC).rate s a
    ((worst hD hC).run (fun s => -h s) (fun s a => -c s a) π) - -c s a) (-1)
  rw [neg_one_mul] at neg
  rw [← neg]
  refine congrArg _ (funext fun a => ?_)
  have e : (help hD hC).rate s a
      (fun s => -(worst hD hC).run (fun s => -h s) (fun s a => -c s a) π s) =
      -(worst hD hC).rate s a ((worst hD hC).run (fun s => -h s) (fun s a => -c s a) π) := by
    refine (Proposal.afterHelp_neg _ (hC.ne_nil s hs) a).trans ?_
    simp only [neg_neg]
    rfl
  rw [e]
  ring

/-- **The rating by the worst case is the greatest expected value that the humans can bring about**
against this policy of the robot.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`: the laws of the data
* `hC`: the laws of this list (`Proposal.May`)
* `h`: the number that is read at the end
* `c`: the charge of each action at each state
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu
* `k`: the number of rounds that are played at most (implicit)
* `past`: the states and actions so far, the newest first
* `s`: the state (implicit)
* `hk`: so many rounds are enough to end the play

The result is that this number is the greatest one of the set. -/
theorem worst_isGreatest (hD : D.Ok) (hC : D.May could) (h : St → ℝ) (c : St → Ar → ℝ)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) {k : ℕ} (past : List (St × Ar))
    {s : St} (hk : D.model.rank s ≤ k) :
    IsGreatest {x | ∃ ν : People St Ar Ah, D.Within could ν ∧ x = D.endIf h c ν π k past s}
      ((worst hD hC).run h c π s) := by
  obtain ⟨ν, hν, -, e⟩ := endIf_reached hD hC h c hπ
  exact ⟨⟨ν, hν, (e k past s hk).symm⟩, fun x ⟨ν, hν, hx⟩ =>
    hx.trans_le (endIf_le hD hC h c hν hπ k past s hk)⟩

/-- **The rating by the best case is the least expected value that the humans can bring about** with
this policy of the robot.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`: the laws of the data
* `hC`: the laws of this list (`Proposal.May`)
* `h`: the number that is read at the end
* `c`: the charge of each action at each state
* `π`: the policy of the robot (implicit)
* `hπ`: the policy chooses from the menu
* `k`: the number of rounds that are played at most (implicit)
* `past`: the states and actions so far, the newest first
* `s`: the state (implicit)
* `hk`: so many rounds are enough to end the play

The result is that this number is the least one of the set. -/
theorem help_isLeast (hD : D.Ok) (hC : D.May could) (h : St → ℝ) (c : St → Ar → ℝ)
    {π : St → FinDist ℝ Ar} (hπ : IsPolicy D.model.robotMenu π) {k : ℕ} (past : List (St × Ar))
    {s : St} (hk : D.model.rank s ≤ k) :
    IsLeast {x | ∃ ν : People St Ar Ah, D.Within could ν ∧ x = D.endIf h c ν π k past s}
      ((help hD hC).run h c π s) := by
  obtain ⟨⟨ν, hν, e⟩, h2⟩ := worst_isGreatest hD hC (fun s => -h s) (fun s a => -c s a) hπ past hk
  rw [help_run hD hC h c hπ]
  refine ⟨⟨ν, hν, by rw [e, Proposal.endIf_neg, neg_neg]⟩, fun x ⟨ν, hν, hx⟩ => ?_⟩
  rw [hx, neg_le, ← Proposal.endIf_neg]
  exact h2 ⟨ν, hν, rfl⟩

/-- **What it means in the worst case that charges add up**: the greatest expected value of the
damage less all charges, over all that the humans may do, is the same for every policy of the robot.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`: the laws of the data
* `hC`: the laws of this list (`Proposal.May`)
* `h`: the number that is read at the end
* `c`: the charge of each action at each state

The result is the equivalence. -/
theorem worst_addsUp_iff (hD : D.Ok) (hC : D.May could) (h : St → ℝ) (c : St → Ar → ℝ) :
    (worst hD hC).AddsUp h c ↔ ∃ Z : St → ℝ, ∀ π, IsPolicy D.model.robotMenu π → ∀ s,
      IsGreatest {x | ∃ ν : People St Ar Ah, D.Within could ν ∧
        x = D.endIf h c ν π (D.model.rank s) [] s} (Z s) := by
  constructor
  · rintro ⟨Z, hZ⟩
    exact ⟨Z, fun π hπ s => hZ π hπ s ▸ worst_isGreatest hD hC h c hπ [] le_rfl⟩
  · rintro ⟨Z, hZ⟩
    exact ⟨Z, fun π hπ s => (worst_isGreatest hD hC h c hπ [] le_rfl).unique (hZ π hπ s)⟩

/-- **What the robot can promise, whatever the humans do**: the least rating by the worst case, and
nothing less.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state (implicit)
* `hD`: the laws of the data
* `hC`: the laws of this list (`Proposal.May`)
* `h`: the number that is read at the end

The result is a policy that keeps the promise, and for each policy a behaviour of the humans that
brings about at least this much. -/
theorem worst_promise (hD : D.Ok) (hC : D.May could) (h : St → ℝ) :
    (∃ π, IsPolicy D.model.robotMenu π ∧ ∀ ν : People St Ar Ah, D.Within could ν →
      ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
        D.endIf h (fun _ _ => 0) ν π k past s ≤ (worst hD hC).least h s) ∧
    ∀ π, IsPolicy D.model.robotMenu π → ∃ ν : People St Ar Ah, D.Within could ν ∧
      ∀ (k : ℕ) (past : List (St × Ar)) (s : St), D.model.rank s ≤ k →
        (worst hD hC).least h s ≤ D.endIf h (fun _ _ => 0) ν π k past s := by
  constructor
  · obtain ⟨π, hπ, e⟩ := least_reached (O := worst hD hC) hD h
    exact ⟨π, hπ, fun ν hν k past s hk => (endIf_le hD hC h _ hν hπ k past s hk).trans (e s).le⟩
  · intro π hπ
    obtain ⟨ν, hν, -, e⟩ := endIf_reached hD hC h (fun _ _ => 0) hπ
    exact ⟨ν, hν, fun k past s hk => (least_le_run hD h hπ s).trans (e k past s hk).ge⟩

end Appraisal

end SafeAgents.Constrained
