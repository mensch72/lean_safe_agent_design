import SafeAgents.Models.Discount
import SafeAgents.Power.Axioms.CountTreeGAC
import SafeAgents.Power.Axioms.OnRound
import SafeAgents.Power.Axioms.PaperGAC
import SafeAgents.Power.Axioms.RoundSim

/-!
# The embedding theorem, level C: the capability of the embedded model

Plan task 3.1 (Phase B), level C.  A model of the Round domain (`RoundModel`, the EMPO paper's
stochastic game form with the believed behaviour of the humans) is embedded into the framework by
`RoundModel.toWorld` and `RoundModel.toHumanModel`: every round is one event of duration 1, the
sub-moves take no time.  This file compares the goal-attainment capability of the framework
(`HumanModel.cap`, the reach capability `EventGameForm.gac`), evaluated on the embedded model, with
the paper's equation (1),
`C_h^g(s) = 1[s ∈ g] + 1[s ∉ g ∪ 𝒮^⊤] γ_h E_{s′ ∼ s, π_H(g), π_r} C_h^g(s′)`.

* `RoundModel.embedded_cap_eq_gac`: the capability of the record of the embedded model is the
  reach capability of the image under the closed policy.
* `RoundModel.embedded_cap_step`: over every ordered field, under every weight `δ` of the laws of
  waiting times that gives no wait the weight 1, the capability of the embedded model at the starts
  of rounds obeys equation (1) with `γ_h = δ (fixed 1)`, the weight of the duration 1.  The value at
  a terminal state outside the goal is 0 and inside it 1: the continuation value is `1[s ∈ g]`
  (point (d) of the task).
* `paperGAC_onRound_step`: the paper's capability on the general layer (`paperGAC`) with one pair
  of rate and factor function for all humans (point (e)), restricted to the Round domain
  (`GACObject.onRound`), obeys equation (1) with `γ_h = χ_h(1)`.
* `paperGAC_onRound_gacFormWith`, `paperGAC_onRound_gacForm`: so it has the form of Proposition 1
  (`GACFormWith`, `GACForm`) on the Round domain with the paper's pair `f = id`, `F = γ_h · id`,
  when `0 < χ_h(1) < 1`.

No form is selected by these statements: they say what the framework's capability of the paper's
rule is on the paper's models.  The proofs read one round by the chain rule of the sub-moves
(`RoundForm.domQB_gacBelow_round`).

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The capability of a human's goal in the embedded model**: the reach capability of the goal's
states at the starts of rounds, under the policy that closes the event game form with the robot as
the own mover and the humans' believed law under the goal.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the paper's states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[DecidableEq K]`: the arithmetic of the conditional laws of the record
* `M`: the model of the Round domain
* `G`: the event game form evaluated
* `w`: the weight of every move
* `π`: the profile
* `h`: the human
* `g`: the goal label
* `x`: the state

The result is the equation of `HumanModel.cap` of the record `M.toHumanModel` with that
`EventGameForm.gac`. -/
theorem embedded_cap_eq_gac [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K)
    (G : EventGameForm M.toRoundForm.sig (RoundState St Ar Ah) K)
    (w : Move M.toRoundForm.sig (RoundState St Ar Ah) → K) (π : Profile M.toRoundForm.sig K)
    (h : Fin n) (g : Γ) (x : RoundState St Ar Ah) :
    M.toHumanModel.cap G w π (RoundMover.human h) (fun _ _ => 0) g x
      = G.gac w (G.closeWith (fun i => decide (i = RoundMover.robot)) π
          (M.toRoundForm.toInfoPolicy (M.cond h g)))
          (fun x => decide (x.stage = 0) && M.target g x.base) (fun _ => 0) x := rfl

/-- **The embedding theorem at level C: equation (1) of the EMPO paper holds in the embedded
model.**  At the start of a round the capability of the framework is 1 in the goal, 0 at a terminal
state outside it, and elsewhere the weight of the duration 1 times the expected capability at the
next state, under the robot's policy, the believed law of the humans under the goal and the
transition kernel.  In a formula, with `c s` the capability at `round s` and `γ_h = δ (fixed 1)`:
`c s = 1` if `s ∈ g`, `0` if `s ∈ 𝒮^⊤ ∖ g`, else `γ_h · E_{s′ ∼ T(s, πr, π_H(g))} c s′`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the paper's states, the robot's and the
  humans' actions, the goal labels and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: the test of the mass 0 in the conditional laws of the record
* `M`: the model of the Round domain
* `hM`: the laws of `M`
* `δ`: the weight of a law of waiting time; a move weighs `δ` of the law of its wait
* `hδ`: no wait weighs 1
* `πr`: the robot's policy
* `hr`: `πr` is a policy on the robot's menu
* `πh`: the humans' part of the profile (not read: the humans are believed players)
* `h`: the human
* `g`: the goal label
* `hg`: `g` is a listed goal of `h`
* `s`: the paper's state at which the round starts

The result is that equation for the capability `HumanModel.cap` of `M.toHumanModel` on
`M.toWorld`, with the continuation 0. -/
theorem embedded_cap_step [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : RoundModel n St Ar Ah Γ K) (hM : M.WF) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) (s : St) :
    M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
        (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g (RoundState.round s)
      = if M.target g s then 1 else if M.terminal s then 0
        else δ (WaitLaw.fixed 1) * (M.stepLaw πr (M.cond h g) s).expect fun s' =>
          M.toHumanModel.cap M.toWorld.toEventGameForm (M.toWorld.weight δ)
            (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
            (RoundState.round s') := by
  have hF := hM.form
  have hν := hM.cond_joint h g hg
  have hr' : ∀ s a, (πr s).Charges a → a ∈ M.robotMenu s := fun s a ha => (hr s).1 a ha
  have hw : ∀ m : Move M.toRoundForm.sig (RoundState St Ar Ah), m.e ≠ RoundMover.chance →
      M.toRoundForm.toGame.weight δ m = 1 := by
    intro m hm
    show δ (if m.e = RoundMover.chance then _ else _) = 1
    simp only [hm, ↓reduceIte, hδ]
  have hland : ∀ y y' d, M.toRoundForm.toGame.weight δ
      ⟨y, RoundMover.chance, y', RoundAct.go, d⟩ = δ (WaitLaw.fixed 1) := fun _ _ _ => rfl
  have hR := M.toRoundForm.domQB_rankLaw hF M.toRoundForm.toGame rfl
  have hW : M.toWorld.toEventGameForm = M.toRoundForm.toGame := rfl
  have hmul : ∀ {α : Type} (d : FinDist K α) (c : K) (f : α → K),
      (d.expect fun a => c * f a) = c * d.expect f := fun d c f => by
    simpa only [smul_eq_mul] using FinDist.domQB_expect_smul d c f
  have hgac : ∀ s' : St, M.toRoundForm.toGame.gac (M.toRoundForm.toGame.weight δ)
        (M.toRoundForm.toGame.closeWith (fun i => decide (i = RoundMover.robot))
          (M.toRoundForm.toProfile πr πh) (M.toRoundForm.toInfoPolicy (M.cond h g)))
        (fun x => decide (x.stage = 0) && M.target g x.base) (fun _ => 0) (RoundState.round s')
      = if M.target g s' then 1
        else M.toRoundForm.toGame.gacBelow (M.toRoundForm.toGame.weight δ)
          (M.toRoundForm.toGame.closeWith (fun i => decide (i = RoundMover.robot))
            (M.toRoundForm.toProfile πr πh) (M.toRoundForm.toInfoPolicy (M.cond h g)))
          (fun x => decide (x.stage = 0) && M.target g x.base) (fun _ => 0)
          (RoundState.round s') := by
    intro s'
    simp [EventGameForm.gac, RoundState.stage, RoundState.base]
  have hsum : ∀ φ : St → K,
      ((πr s).expect fun ar => (M.cond h g s).expect fun l => (M.trans s ar l).expect fun s₁ =>
        M.toRoundForm.toGame.weight δ
          ⟨.mid s ar l, RoundMover.chance, .mid s ar l, RoundAct.go, .round s₁⟩ * φ s₁)
        = δ (WaitLaw.fixed 1) * (M.stepLaw πr (M.cond h g) s).expect φ := by
    intro φ
    simp only [hland, RoundForm.stepLaw, FinDist.expect_bind, hmul]
  simp only [embedded_cap_eq_gac, hW]
  refine (hgac s).trans ?_
  by_cases ht : M.target g s = true
  · simp only [ht, ↓reduceIte]
  · simp only [Bool.not_eq_true] at ht
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : M.terminal s = true
    · simp only [hs, ↓reduceIte]
      exact M.toRoundForm.domQB_gacBelow_terminal M.toRoundForm.toGame rfl hR _ hr' πh
        (M.cond h g) _ hs
    · simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      exact (M.toRoundForm.domQB_gacBelow_round hF M.toRoundForm.toGame rfl _ hw hr' πh
        (M.cond h g) hs (hν s hs)).trans (hsum _)

end RoundModel

/-- **The EMPO paper's capability, restricted to the Round domain, obeys the paper's equation
(1)**, with `γ_h = χ_h(1)`, the factor of the duration 1 of the humans' pair.  In a formula, with
`C = (paperGAC (RuleFamily.paper dr dh)).onRound`:
`C_h^g(s) = 1` if `s ∈ g`, `0` if `s ∈ 𝒮^⊤ ∖ g`, else
`χ_h(1) · E_{s′ ∼ T(s, πr, π_H(g))} C_h^g(s′)`.

* `dr`: the robot's pair of rate and factor function (not read at level C)
* `dh`: the pair of all humans
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the paper's states, the robot's and the
  humans' actions and the goal labels (implicit)
* `M`: the model of the Round domain over ℝ
* `hM`: the laws of `M`
* `πr`: the robot's policy
* `hr`: `πr` is a policy on the robot's menu
* `h`: the human
* `g`: the goal label
* `hg`: `g` is a listed goal of `h`
* `s`: the paper's state

The result is that equation. -/
theorem paperGAC_onRound_step (dr dh : Discount ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ ℝ) (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hr : IsPolicy M.robotMenu πr) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) (s : St) :
    (paperGAC (RuleFamily.paper dr dh)).onRound.val M πr h g s
      = if M.target g s then 1 else if M.terminal s then 0
        else dh.factor 1 * (M.stepLaw πr (M.cond h g) s).expect fun s' =>
          (paperGAC (RuleFamily.paper dr dh)).onRound.val M πr h g s' := by
  have hδ : dh.weight WaitLaw.none = 1 := by
    simp [Discount.weight, WaitLaw.discount, WaitLaw.weightOf, WaitLaw.none]
  have hfix : dh.weight (WaitLaw.fixed 1) = dh.factor 1 := WaitLaw.discount_fixed _ _ _
  have key := @RoundModel.embedded_cap_step n St Ar Ah Γ ℝ (Classical.decEq St)
    (Classical.decEq Ar) (Classical.decEq Ah) _ _ _ _ M hM dh.weight hδ πr hr
    (@RoundForm.firstHumanPolicy n St Ar Ah ℝ _ _ M.toRoundForm) h g hg s
  rw [hfix] at key
  exact key

/-- **The EMPO paper's capability has the form of Proposition 1 on the Round domain, with the
paper's pair** `f = id`, `F = γ_h · id`, `γ_h = χ_h(1)`.

* `dr`: the robot's pair of rate and factor function (not read at level C)
* `dh`: the pair of all humans
* `h0`: the factor of the duration 1 is positive
* `h1`: it is below 1

The result is `GACFormWith` of the restricted object on `roundDomain ℝ` with these functions. -/
theorem paperGAC_onRound_gacFormWith (dr dh : Discount ℝ) (h0 : 0 < dh.factor 1)
    (h1 : dh.factor 1 < 1) :
    GACFormWith (paperGAC (RuleFamily.paper dr dh)).onRound (roundDomain ℝ) id
      (fun y => dh.factor 1 * y) := by
  refine ⟨continuousOn_id, strictMonoOn_id, (continuous_const.mul continuous_id).continuousOn,
    (strictMono_mul_left_of_pos h0).strictMonoOn _, by simp, by simpa using h1, ?_⟩
  intro n St Ar Ah Γ M πr h g s hadm hg
  exact paperGAC_onRound_step dr dh M hadm.1 hadm.2 hg s

/-- **The EMPO paper's capability has the form of Proposition 1 on the Round domain**
(`GACForm`), when the factor of the duration 1 lies strictly between 0 and 1.

* `dr`: the robot's pair of rate and factor function (not read at level C)
* `dh`: the pair of all humans
* `h0`: the factor of the duration 1 is positive
* `h1`: it is below 1

The result is `GACForm` of the restricted object on `roundDomain ℝ`. -/
theorem paperGAC_onRound_gacForm (dr dh : Discount ℝ) (h0 : 0 < dh.factor 1)
    (h1 : dh.factor 1 < 1) :
    GACForm (paperGAC (RuleFamily.paper dr dh)).onRound (roundDomain ℝ) :=
  (gacForm_iff _ _).2 ⟨_, _, paperGAC_onRound_gacFormWith dr dh h0 h1⟩

end SafeAgents
