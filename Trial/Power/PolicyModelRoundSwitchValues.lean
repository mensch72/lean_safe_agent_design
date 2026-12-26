import SafeAgents.Power.EmbeddingRank
import SafeAgents.Power.Axioms.PaperC
import SafeAgents.Power.LPBellmanPaper
import Trial.Power.PolicyModelRoundSwitchRounds

/-!
# The values of the switching basis on the Round domain (plan task 3.6, ruling 74 (c))

For a model `M` of the Round domain and `ρ = 1`, the values of the switching basis
(`RoundModel.switchingValue`: `switchValue` on the form of `M`, the change drawn once per round with
probability `p`) are those that the Round domain computes on `RoundModel.withSwitch M p` under
`RoundModel.switchPolicy`.  The planned policy `πr` and the alternative `α` are policies of the
states; the alternative may depend on the aim.

* **Capability (C)**, with both flags: `RoundModel.switchingValue_eq_cap`, over every ordered field,
  against the library's capability `HumanModel.cap` of the model `M.withSwitch p`;
  `RoundModel.switchingValue_eq_paperC`, over ℝ, against the paper's formula `paperC`.
* **The aggregate (L with `ρ = 1`)**: `RoundModel.switchingValue_eq_longCost`.  It is the expected
  discounted sum of the per-state terms on `M` itself, along the path law of the planned policy
  (the planned basis of L, ruling 63 (b)); each term reads the components before the change.

`Trial/Power/PolicyModelRoundSwitchLevels.lean` draws the consequences for the paper's levels I, P,
T and L.  `Trial/Power/PolicyModelRoundSwitchPath.lean` shows that the aggregate is *not* the sum
computed on `M.withSwitch p` under `RoundModel.switchPolicy`: there the change is on the path too.

The proofs: the values obey the one-round equations of the Round domain
(`RoundModel.switchingValue_cap_step`, `RoundModel.switchingValue_agg_step`), and these have one
solution, by induction on the rank.  The alternative that is an adversary of the aim is in
`Trial/Power/PolicyModelRoundSwitchEvil.lean`.
-/

namespace SafeAgents

open EventGameForm

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

section Exact

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {M : RoundModel n St Ar Ah Γ K}
  {p γh γr : K} {F : St → (Fin n × Γ → K) → K}
  {planned alt : Fin n × Γ → PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K)}
  {path : PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K)}
  {V : RoundState St Ar Ah → (Bool × (Fin n × Γ) → K) × K} {πr : St → FinDist K Ar}
  {α : Fin n × Γ → St → FinDist K Ar}

/-! ### Capability -/

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] [LinearOrder K] [IsStrictOrderedRing K] in
/-- auxiliary: a mean at the next state of the model with the flag

* `[Field K]`: `K` is a field
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel.switchingValue`
* `M`, `p`: the model and the probability of the change per round
* `π`, `ν`: the robot's policy and the humans' joint law, at the states with the flag
* `f`: the quantity
* `s`, `b`: the state and its flag

The result: the flag stays when it is set, and is set with probability `p` when it is not. -/
theorem RoundModel.withSwitch_stepLaw_expect (M : RoundModel n St Ar Ah Γ K) (p : K)
    (π : St × Bool → FinDist K Ar) (ν : St × Bool → FinDist K (List Ah)) (f : St × Bool → K)
    (s : St) (b : Bool) :
    ((M.withSwitch p).stepLaw π ν (s, b)).expect f
      = (π (s, b)).expect fun ar => (ν (s, b)).expect fun as => (M.trans s ar as).expect fun s' =>
        if b then f (s', true) else p * f (s', true) + (1 - p) * f (s', false) := by
  show ((π (s, b)).bind fun ar => (ν (s, b)).bind fun as => (M.trans s ar as).bind fun s' =>
    (if b then FinDist.pure (s', true) else ⟨[((s', true), p), ((s', false), 1 - p)]⟩ :
      FinDist K (St × Bool))).expect f = _
  rw [FinDist.expect_bind]
  refine congrArg _ (funext fun ar => ?_)
  rw [FinDist.expect_bind]
  refine congrArg _ (funext fun as => ?_)
  rw [FinDist.expect_bind]
  refine congrArg _ (funext fun s' => ?_)
  cases b <;> simp [FinDist.expect, FinDist.pure]

/-- **The value of the robot's action is the discounted mean at the next state of the model with
the flag**, for a component and the mean over any policy of the robot.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`: equality in `St` can be decided; equality in `Ar` can be decided;
  equality in `Ah` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly
* `planned`, `alt`: a policy model for each human with a goal (implicit)
* `path`: an element of `PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K)`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`
* `hM`, `hpl`, `ha`, `hp`, `V`, `hV`: as in `RoundModel.switchingValue_eq`
* `π`, `hπ`: a policy of the robot on the model with the flag
* `h`, `g`, `hg`: the human and a listed goal of it
* `s`, `hs`, `b`: the state, which is not terminal, and its flag

The result is the equation of the two means. -/
theorem RoundModel.switchingValue_stepLaw (hM : M.WF) (hpl : ∀ i, (planned i).IsModel M.toGame)
    (ha : ∀ i, (alt i).IsModel M.toGame) (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γr F planned alt path) {π : St × Bool → FinDist K Ar}
    (hπ : IsPolicy (M.withSwitch p).robotMenu π) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) {s : St}
    (hs : M.terminal s = false) (b : Bool) :
    γh * ((M.withSwitch p).stepLaw π ((M.withSwitch p).cond h g) (s, b)).expect
        (fun z => (V (.round z.1)).1 (z.2, (h, g)))
      = (π (s, b)).expect fun ar => (V (.mid s ar [])).1 (b, (h, g)) := by
  rw [RoundModel.withSwitch_stepLaw_expect, ← FinDist.expect_const_mul]
  refine expect_congr_charges _ _ _ fun ar har => ?_
  rw [(RoundModel.switchingValue_action hM hpl ha hp hV hs ((hπ (s, b)).1 ar har)).1 b h g hg,
    ← FinDist.expect_const_mul]
  exact congrArg _ (funext fun as => (FinDist.expect_const_mul _ _ _).symm)

/-- **The components obey equation (1) of the paper on the model with the flag**, for each listed
goal and from both flags: 1 in the goal, 0 at the other terminal states, else the discounted mean
at the next state of `M.withSwitch p` under the switching behaviour.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`: equality in `St` can be decided; equality in `Ar` can be decided;
  equality in `Ah` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`
* `hM`: the laws of the model
* `πr`, `α`, `hr`, `hα`: the planned policy and, for each aim, the alternative, policies on the menu
* `path`, `hp`: the policy model for the path law, with its laws
* `V`, `hV`: the value of the switching basis
* `h`, `g`, `hg`: the human and a listed goal of it
* `z`: the state and whether the change has happened

The result is that equation. -/
theorem RoundModel.switchingValue_cap_step (hM : M.WF) (hr : IsPolicy M.robotMenu πr)
    (hα : ∀ i, IsPolicy M.robotMenu (α i)) (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γr F (fun _ => M.robotPlays πr)
      (fun i => M.robotPlays (α i)) path) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h)
    (z : St × Bool) :
    (V (.round z.1)).1 (z.2, (h, g)) = if M.target g z.1 then 1 else if M.terminal z.1 then 0
      else γh * ((M.withSwitch p).stepLaw (RoundModel.switchPolicy πr (α (h, g)))
        ((M.withSwitch p).cond h g) z).expect fun z' => (V (.round z'.1)).1 (z'.2, (h, g)) := by
  obtain ⟨s, b⟩ := z
  have hpl := fun _ : Fin n × Γ => M.robotPlays_isModel hr (V := (Fin n × Γ → K) × K)
  have ha := fun i => M.robotPlays_isModel (hα i) (V := (Fin n × Γ → K) × K)
  show (V (.round s)).1 (b, (h, g)) = if M.target g s then 1 else if M.terminal s then 0 else _
  cases hs : M.terminal s with
  | true =>
    rw [(RoundModel.switchingValue_terminal hM hpl ha hp hV hs).1]
    by_cases ht : M.target g s = true <;> simp [ht]
  | false =>
    obtain ⟨q, hq, -, hcap, -⟩ := RoundModel.switchingValue_start hM hpl ha hp hV hs
    have hπ := RoundModel.switchPolicy_isPolicy hr (hα (h, g)) p
    have hact : switchEval (fun _ : Fin n × Γ => M.robotPlays πr) (fun i => M.robotPlays (α i))
        (b, (h, g)) .robot (.round s) q
          = (RoundModel.switchPolicy πr (α (h, g)) (s, b)).map RoundAct.r := by
      cases b <;> rfl
    rw [hcap, hact, FinDist.expect_map, ite_eq_right Bool.false_ne_true]
    simp only [hq]
    by_cases ht : M.target g s = true
    · simp only [ht, ↓reduceIte]
      rw [FinDist.domQB_expect_const, ((hπ (s, b)).2 (hM.form.robotMenu_ok s hs).1).2, one_smul]
    · simp only [ht, ↓reduceIte, Bool.false_eq_true]
      exact (RoundModel.switchingValue_stepLaw hM hpl ha hp hV hπ hg hs b).symm

/-- **Level C, over every ordered field**: the component `(b, (h, g))` of the switching basis at the
start of a round is the capability of `h` for `g` in the model with the flag, at the state with the
flag `b`, under the switching behaviour with the alternative of this aim.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`: equality in `St` can be decided; equality in `Ar` can be decided;
  equality in `Ah` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`
* `hM`, `πr`, `α`, `hr`, `hα`, `path`, `hp`, `V`, `hV`: as in `RoundModel.switchingValue_cap_step`
* `hp0`, `hp1`: the probability of the change lies between 0 and 1
* `δ`, `hδ`, `hγ`: the weight of a law of waiting time: 1 for no wait, `γh` for a round
* `πh`: the humans' part of the profile, which is not read
* `h`, `g`, `hg`: the human and a listed goal of it
* `z`: the state and whether the change has happened

The result is the equation with `HumanModel.cap` of the model `M.withSwitch p`. -/
theorem RoundModel.switchingValue_eq_cap (hM : M.WF) (hr : IsPolicy M.robotMenu πr)
    (hα : ∀ i, IsPolicy M.robotMenu (α i)) (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γr F (fun _ => M.robotPlays πr)
      (fun i => M.robotPlays (α i)) path) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (δ : WaitLaw K → K)
    (hδ : δ WaitLaw.none = 1) (hγ : δ (WaitLaw.fixed 1) = γh)
    (πh : Fin n → St × Bool → FinDist K Ah) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h)
    (z : St × Bool) :
    (V (.round z.1)).1 (z.2, (h, g))
      = (M.withSwitch p).toHumanModel.cap (M.withSwitch p).toWorld.toEventGameForm
        ((M.withSwitch p).toWorld.weight δ)
        ((M.withSwitch p).toRoundForm.toProfile (RoundModel.switchPolicy πr (α (h, g))) πh)
        (RoundMover.human h) (fun _ _ => 0) g (RoundState.round z) := by
  subst hγ
  have hwf := RoundModel.withSwitch_wf hM hp0 hp1
  have hpol := RoundModel.switchPolicy_isPolicy hr (hα (h, g)) p
  exact RoundModel.eq_of_gacStep hwf hpol (hwf.cond_joint h g hg) ((M.withSwitch p).target g)
    (δ (WaitLaw.fixed 1)) (c := fun z => (V (.round z.1)).1 (z.2, (h, g)))
    (c' := fun z => (M.withSwitch p).toHumanModel.cap (M.withSwitch p).toWorld.toEventGameForm
      ((M.withSwitch p).toWorld.weight δ)
      ((M.withSwitch p).toRoundForm.toProfile (RoundModel.switchPolicy πr (α (h, g))) πh)
      (RoundMover.human h) (fun _ _ => 0) g (RoundState.round z))
    (RoundModel.switchingValue_cap_step hM hr hα hp hV hg)
    (RoundModel.embedded_cap_step _ hwf δ hδ hpol πh hg) z

/-! ### The aggregate -/

/-- **The aggregate obeys the Bellman equation of the planned policy on the model without the
flag**, whatever the policy models of the components are.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`: equality in `St` can be decided; equality in `Ar` can be decided;
  equality in `Ah` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`
* `hM`: the laws of the model
* `planned`, `alt`, `hpl`, `ha`: the policy models before and after the change, with their laws
* `πr`, `hr`: the policy that generates the path law, a policy on the robot's menu
* `V`, `hV`: the value of the switching basis
* `s`: the state

The result: the aggregate at `s` is the per-state term, which reads the components before the
change, plus the discounted mean of the aggregate at the next state (0 at a terminal state). -/
theorem RoundModel.switchingValue_agg_step (hM : M.WF) (hpl : ∀ i, (planned i).IsModel M.toGame)
    (ha : ∀ i, (alt i).IsModel M.toGame) (hr : IsPolicy M.robotMenu πr)
    (hV : V = M.switchingValue p γh γr F planned alt (M.robotPlays πr)) (s : St) :
    (V (.round s)).2 = F s (fun i => (V (.round s)).1 (false, i)) + if M.terminal s then 0 else
      γr * (M.stepLaw πr M.joint s).expect fun s' => (V (.round s')).2 := by
  have hp := M.robotPlays_isModel hr (V := (Fin n × Γ → K) × K)
  cases hs : M.terminal s with
  | true =>
    rw [ite_eq_left rfl, add_zero]
    exact (RoundModel.switchingValue_terminal hM hpl ha hp hV hs).2
  | false =>
    obtain ⟨q, -, hq, -, hagg⟩ := RoundModel.switchingValue_start hM hpl ha hp hV hs
    have hact : (M.robotPlays πr) .robot (.round s) (fun a => atFlag false (q a))
      = (πr s).map RoundAct.r := rfl
    have h2 : ∀ ar, (πr s).Charges ar → (q (.r ar)).2
        = (M.joint s).expect fun as => (M.trans s ar as).expect fun s' =>
          γr * (V (.round s')).2 := fun ar har =>
      (hq ar).trans
        (RoundModel.switchingValue_action hM hpl ha hp hV hs ((hr s).1 ar har)).2
    refine hagg.trans (congrArg _ ?_)
    rw [hact, FinDist.expect_map, ite_eq_right Bool.false_ne_true, expect_congr_charges _ _ _ h2]
    show _ = γr * ((πr s).bind fun ar => (M.joint s).bind fun as => M.trans s ar as).expect _
    rw [FinDist.expect_bind, ← FinDist.expect_const_mul]
    refine congrArg _ (funext fun ar => ?_)
    rw [FinDist.expect_bind, ← FinDist.expect_const_mul]
    exact congrArg _ (funext fun as => FinDist.expect_const_mul _ _ _)

/-- **Level L for `ρ = 1`**: the aggregate of the switching basis is the long-term cost
`E ∑_u γr^u c(s_u)` on the model without the flag, along the path law of the planned policy and the
believed behaviour without a goal.  The cost of a state is the per-state term at the components
before the change, which level C identifies.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`: equality in `St` can be decided; equality in `Ar` can be decided;
  equality in `Ah` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`
* `hM`, `planned`, `alt`, `hpl`, `ha`, `πr`, `hr`, `V`, `hV`: as in
  `RoundModel.switchingValue_agg_step`
* `s`: the state

The result is the equation with `RoundModel.longCost`. -/
theorem RoundModel.switchingValue_eq_longCost (hM : M.WF)
    (hpl : ∀ i, (planned i).IsModel M.toGame) (ha : ∀ i, (alt i).IsModel M.toGame)
    (hr : IsPolicy M.robotMenu πr)
    (hV : V = M.switchingValue p γh γr F planned alt (M.robotPlays πr)) (s : St) :
    (V (.round s)).2
      = M.longCost πr M.joint γr (fun s => F s fun i => (V (.round s)).1 (false, i)) s := by
  have key : ∀ k s, M.rank s < k → (V (.round s)).2
      = M.longCost πr M.joint γr (fun s => F s fun i => (V (.round s)).1 (false, i)) s := by
    intro k
    induction k with
    | zero => exact fun s hs => absurd hs (Nat.not_lt_zero _)
    | succ k ih =>
      intro s hsk
      rw [RoundModel.longCost_eq hM hr hM.joint_joint]
      refine (RoundModel.switchingValue_agg_step hM hpl ha hr hV s).trans (congrArg _ ?_)
      cases hs : M.terminal s with
      | true => rfl
      | false =>
        have hE := expect_congr_charges (M.stepLaw πr M.joint s) (fun s' => (V (.round s')).2)
          (M.longCost πr M.joint γr fun s => F s fun i => (V (.round s)).1 (false, i))
          fun s' hs' => ih s' (by
            have := RoundModel.stepLaw_rank_lt hM hr hM.joint_joint hs hs'
            omega)
        rw [hE]
  exact key _ s (Nat.lt_succ_self _)

end Exact

/-! ### The paper's capability -/

/-- **Equation (1) of the paper for the paper's formula** `C_h^g = E γh^τ`, in one line.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel.switchingValue`; the scalars are the real numbers
* `M`, `hM`: the model of the Round domain and its laws
* `π`, `hπ`: the robot's policy, on its menu
* `γh`: the discount factor of the humans
* `h`, `g`, `hg`: the human and a listed goal of it
* `s`: the state

The result is the equation at `s`. -/
theorem RoundModel.paperC_eq {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    (hM : M.WF) {π : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu π) (γh : ℝ) {h : Fin n} {g : Γ}
    (hg : g ∈ M.goals h) (s : St) :
    (paperC γh).val M π h g s = if M.target g s then 1 else if M.terminal s then 0 else
      γh * (M.stepLaw π (M.cond h g) s).expect ((paperC γh).val M π h g) := by
  by_cases ht : M.target g s = true
  · rw [ite_eq_left ht]
    exact paperC_target ⟨hM, hπ⟩ hg ht
  · rw [ite_eq_right ht]
    by_cases hs : M.terminal s = true
    · rw [ite_eq_left hs]
      exact paperC_terminal hs (by simpa using ht)
    · rw [ite_eq_right hs]
      exact paperC_step ⟨hM, hπ⟩ hg (by simpa using hs) (by simpa using ht)

/-- **Level C for the paper's formula**: the component `(b, (h, g))` of the switching basis at the
start of a round is the paper's capability `C_h^g = E γh^τ`, computed on the model with the flag at
the state with the flag `b`, under the switching behaviour with the alternative of this aim.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundModel.switchingValue`; the scalars are the real numbers
* `M`, `hM`: the model of the Round domain and its laws
* `p`, `hp0`, `hp1`: the probability of the change per round, between 0 and 1
* `γh`, `γr`, `F`: the discount factors and the per-state term
* `πr`, `α`, `hr`, `hα`: the planned policy and, for each aim, the alternative, policies on the menu
* `path`, `hp`: the policy model for the path law, with its laws
* `V`, `hV`: the value of the switching basis
* `h`, `g`, `hg`: the human and a listed goal of it
* `z`: the state and whether the change has happened

The result is the equation with `paperC γh` on `M.withSwitch p`. -/
theorem RoundModel.switchingValue_eq_paperC {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {γh γr : ℝ} {F : St → (Fin n × Γ → ℝ) → ℝ}
    {πr : St → FinDist ℝ Ar} {α : Fin n × Γ → St → FinDist ℝ Ar} (hr : IsPolicy M.robotMenu πr)
    (hα : ∀ i, IsPolicy M.robotMenu (α i))
    {path : PolicyModel M.sig (RoundState St Ar Ah) ℝ ((Fin n × Γ → ℝ) × ℝ)}
    (hp : path.IsModel M.toGame) {V : RoundState St Ar Ah → (Bool × (Fin n × Γ) → ℝ) × ℝ}
    (hV : V = M.switchingValue p γh γr F (fun _ => M.robotPlays πr)
      (fun i => M.robotPlays (α i)) path) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h)
    (z : St × Bool) :
    (V (.round z.1)).1 (z.2, (h, g))
      = (paperC γh).val (M.withSwitch p) (RoundModel.switchPolicy πr (α (h, g))) h g z := by
  have hwf := RoundModel.withSwitch_wf hM hp0 hp1
  have hpol := RoundModel.switchPolicy_isPolicy hr (hα (h, g)) p
  exact RoundModel.eq_of_gacStep hwf hpol (hwf.cond_joint h g hg) ((M.withSwitch p).target g) γh
    (c := fun z => (V (.round z.1)).1 (z.2, (h, g)))
    (c' := (paperC γh).val (M.withSwitch p) (RoundModel.switchPolicy πr (α (h, g))) h g)
    (RoundModel.switchingValue_cap_step hM hr hα hp hV hg)
    (RoundModel.paperC_eq hwf hpol γh hg) z

end SafeAgents
