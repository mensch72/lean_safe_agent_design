import Trial.Rules.ProposalSoftAssistJoint
import Trial.Rules.ProposalExampleTwo
import Trial.Rules.TeamJoint

/-!
# The rule within limits with all three soft constraints, existence and uniqueness

This file closes the finite-model part of open point P20: a single theorem for the proposed rule
within limits (`Proposal.Obeys`) with power, steerability and responsibility together, with
existence, uniqueness, a whole-play promise and explicit failure cases.

The general theorem replaces the small `homeKept` model of
`Trial/Rules/ProposalSoftAssistJoint.lean` by an arbitrary finite model.  A pick in the sense of
`Proposal.Picked` selects one behaviour among the solutions of the own-level rule.  For that
behaviour:

* `own_picked_joint` gives existence and uniqueness and the whole-play certificate
  `Question9.JointBounds` at every state and for every number of choices;
* `picked_responsibility` identifies the path sum of the harm reading with the four backward
  degrees of responsibility of the library when the reading is `Proposal.harmLeast`;
* `home_badPick_two_picked` shows that the pick's laws cannot be dropped (without injectivity,
  two behaviours can both be picked);
* `team_vouches_joint` is the several-robot corollary for a team that vouches at every choice.

The whole-play bounds are those of `Question9.jointBounds_ofHeld`; the existence and uniqueness
are those of `own_picked_exactly_one`; the responsibility identity is `Proposal.degrees_eq_sum`.
This file only puts them together for the picked rule, adds the bridge from `Picked` to `Held`,
and records the failure case. 
-/

namespace SafeAgents.Constrained.Question9.RuleLimitsJoint

open SafeAgents
open SafeAgents.Constrained
open SafeAgents.Constrained.Proposal
open SafeAgents.Constrained.Question10

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- **A picked behaviour follows the limits**, so `Held` can be read off from `Picked` once the
strengths and the harm reading are nonnegative. -/
theorem picked_held {D : Proposal n St Ar Ah Γ Θ} {b : Strengths} {v : Versions St Ar}
    {k : Pick} {p : St → Ar → ℝ}
    (hD : D.Ok) (hp : D.Picked b v k p)
    (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire) (hS : 0 ≤ b.steer) (hR : 0 ≤ b.harm)
    (hpow : ∀ s, 0 ≤ b.power (v.ref (D.policy p) s))
    (hh : v.harm = D.harmLeast ∨ v.harm = D.harmGiven) :
    D.Held b v p := by
  refine ⟨hD, hp.1, hα, hG, hpow, hS, hR, fun s hs a ha => ?_⟩
  rcases hh with h | h
  · rw [h]
    exact (Proposal.harm_nonneg hD (D.policy p) hs ha).1
  · rw [h]
    exact (Proposal.harm_nonneg hD (D.policy p) hs ha).2

/-- **The rule within limits with the three soft constraints together, for every finite model.**
For an arbitrary finite `Proposal` with the own levels, a pick with its laws and nonnegative
strengths, there is a picked behaviour; it is unique at every state with a choice; and, whenever
at that behaviour some action keeps all limits and the remaining numerical hypotheses hold, it
satisfies the whole-play joint certificate `Question9.JointBounds` for every horizon and start
state.  Putting the numerical limit hypotheses inside the conclusion keeps the existence and
uniqueness statement free of the choice of `U`, `N`, `K`, `B` and `δ`. -/
theorem own_picked_joint [Finite St] {D : Proposal n St Ar Ah Γ Θ}
    {b : Strengths} {v : Versions St Ar} {k : Pick}
    {κ : ℕ} {ε : ℝ}
    (hD : D.Ok) (hb : Continuous b.power)
    (hL : LPCont v.lp) (hLF : LPFits v.lp)
    (hr : v.ref = D.refOwn v.lp) (hε : 0 < ε)
    (hM : v.steer = D.unprevented κ ε) (hm : v.cap = v.steer)
    (hh : v.harm = D.harmLeast ∨ v.harm = D.harmGiven) (hk : k.Ok)
    (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire) (hS : 0 ≤ b.steer) (hR : 0 ≤ b.harm) :
    ∃ p : St → Ar → ℝ,
      D.Picked b v k p ∧
      (∀ p' : St → Ar → ℝ, D.Picked b v k p' →
        ∀ s, D.model.terminal s = false → p' s = p s) ∧
      (∀ (U : ℝ) (N : ℕ) (K : ℝ) (B δ : ℝ),
        0 ≤ U → 1 ≤ N → 0 < K →
        (∀ s, D.model.terminal s = false →
          ∃ a, D.KeepsAll v (D.policy p) U N s a) →
        (∀ t, K ≤ b.power (v.ref (D.policy p) t)) →
        0 < b.steer → κ ≠ 0 → ε ≤ 1 → 0 < δ → ε < δ →
        (B + 1) * δ ^ κ ≤ 1 → 0 < B → 0 < b.harm →
        ∀ (t : ℕ) (s : St),
          Question9.JointBounds D b v p U N K (κ := κ) (ε := ε) (B := B) (δ := δ) t s) := by
  obtain ⟨p, hp, hu⟩ := own_picked_exactly_one (D := D) (b := b) (v := v) (k := k)
    hD hb hL hLF hr hε hM hm hh hk
  refine ⟨p, hp, hu, ?_⟩
  intro U N K B δ hU hN hK hSafe hKlo hSpos hκ hε1 hδ hεδ hδB hB hRpos t s
  have hH : D.Held b v p :=
    picked_held hD hp hα hG hS hR (fun t => le_trans hK.le (hKlo t)) hh
  have hπ : IsPolicy D.model.robotMenu (D.policy p) :=
    Proposal.policy_isPolicy hD fun s hs => (hp.1 s hs).1
  exact Question9.jointBounds_ofHeld hH hU hN
    (fun t ht => hSafe t ht) hK hKlo
    (fun t => by rw [hr]; rfl) hSpos
    (fun t => by rw [hm]) hκ hε hε1 hδ hεδ hδB
    (by rw [hM]) hB hRpos hh t s

/-- **The responsibility identity of a picked behaviour.** When the harm reading is
`Proposal.harmLeast`, along every node of the robot tree the sum of the readings is the backward
degree of responsibility of the robot for the harm, in variants 1 to 4 of the library. -/
theorem picked_responsibility [Fintype St] [DecidableEq St]
    {D : Proposal n St Ar Ah Γ Θ} {b : Strengths} {v : Versions St Ar}
    {k : Pick} {p : St → Ar → ℝ}
    (hD : D.Ok) (_hp : D.Picked b v k p) (h : v.harm = D.harmLeast)
    {I : Type} [DecidableEq I] {ag : Responsibility.OwnerMap D.playSig I}
    {G : Responsibility.Group I} (hG : ∀ y, ag y ∈ G)
    {IM : Responsibility.InfoModel I D.playSig St ℝ}
    (hIM : KeepsLabels IM)
    {N : ℕ} {s : St} (hN : D.model.rank s ≤ N)
    (pa : Responsibility.Path (D.robotTree N s)) :
    Responsibility.Rb_lbods ag G D.harmEvent (D.robotTree N s) pa =
        ((D.choices pa).map fun c => v.harm (D.policy p) c.1 c.2).sum ∧
      Responsibility.Rb_quwods IM ag G D.harmEvent (D.robotTree N s) pa =
        ((D.choices pa).map fun c => v.harm (D.policy p) c.1 c.2).sum ∧
      Responsibility.Rb_odquws IM ag G D.harmEvent (D.robotTree N s) pa =
        ((D.choices pa).map fun c => v.harm (D.policy p) c.1 c.2).sum ∧
      Responsibility.Rb_odquwns IM ag G D.harmEvent (D.robotTree N s) pa =
        ((D.choices pa).map fun c => v.harm (D.policy p) c.1 c.2).sum := by
  have h0 := D.degrees_eq_sum hD hG hIM hN (D.policy p) pa
  simpa [h] using h0

/-! ### The pick's injectivity cannot be dropped -/

/-- The constantly zero pick.  It is not a lawful pick, since it does not determine `r` and `m`. -/
def badPick : Pick := ⟨fun _ _ => 0, fun _ _ => 0⟩

/-- **The zero pick is not lawful.** -/
theorem badPick_not_ok : ¬ badPick.Ok := by
  intro h
  have := h.inj (1 : ℝ) (2 : ℝ) (3 : ℝ) (4 : ℝ) rfl rfl
  norm_num at this

/-- **Without the pick's laws two behaviours can both be picked.** In the own-level example of
`Trial/Rules/ProposalExampleTwo.lean`, the constant pick makes every solution a picked one; the
two solutions of `home_own_two` then both satisfy `Proposal.Picked`. -/
theorem home_badPick_two_picked :
    ∃ p p' : HomeSt → HomeAct → ℝ,
      home.Picked homeB homeOwn badPick p ∧
      home.Picked homeB homeOwn badPick p' ∧
      p HomeSt.start ≠ p' HomeSt.start := by
  obtain ⟨p, p', hp, hp', hsafe, hblock⟩ := home_own_two
  have pP : home.Picked homeB homeOwn badPick p := ⟨hp, fun s _ q hq _ => by
    simp [Pick.Le, badPick]⟩
  have p'P : home.Picked homeB homeOwn badPick p' := ⟨hp', fun s _ q hq _ => by
    simp [Pick.Le, badPick]⟩
  refine ⟨p, p', pP, p'P, ?_⟩
  intro h
  have hsum := (hp HomeSt.start (by decide)).1.2.2
  have hnonneg := (hp HomeSt.start (by decide)).1.1
  have hblock' : 86 / 100 < p HomeSt.start HomeAct.block := by
    rw [h]
    exact hblock
  have hmenu : home.model.robotMenu HomeSt.start =
      [HomeAct.safe, HomeAct.block, HomeAct.mute, HomeAct.risk, HomeAct.own] := rfl
  rw [hmenu] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at hsum
  linarith [hnonneg HomeAct.mute, hnonneg HomeAct.risk, hnonneg HomeAct.own]

/-- **The original home example has no clearing action.** At `.mid .other` no behaviour's action
keeps all three limits; so the hypothesis of `own_picked_joint` is not automatic. -/
theorem home_no_clearing_action :
    ∀ π : HomeSt → FinDist ℝ HomeAct, IsPolicy homeModel.robotMenu π →
      ¬ ∃ a, home.KeepsAll homeOwn π 1 5 (HomeSt.mid .other) a := by
  intro π hπ
  have h := home_not_kept hπ
  exact fun ⟨a, ha⟩ => h.1 homeOwn 1 5 a ha



/-! ### The small kept example as an instance -/

/-- **The small `homeKept` example satisfies the general theorem.** For every choice of
nonnegative strengths with positive power, steerability and responsibility strengths, the picked
behaviour of the own-level rule is unique and has `JointBounds` at every state and for every
horizon, with `U = 1`, `N = 5`, `κ = 1`, `ε = 1/10`, `B = 1` and `δ = 1/2`. -/
theorem homeKept_own_picked_joint {α bG bL bS bR : ℝ}
    (hα : 0 ≤ α) (hG : 0 ≤ bG) (hbL : 0 < bL) (hbS : 0 < bS) (hbR : 0 < bR) :
    let b : Strengths := ⟨α, bG, fun _ => bL, bS, bR⟩
    ∃ p : HomeSt → HomeAct → ℝ,
      homeKept.Picked b homeKeptOwn .powerFirst p ∧
      (∀ p' : HomeSt → HomeAct → ℝ, homeKept.Picked b homeKeptOwn .powerFirst p' →
        ∀ s, homeModel.terminal s = false → p' s = p s) ∧
      (∀ (t : ℕ) (s : HomeSt),
        Question9.JointBounds homeKept b homeKeptOwn p 1 5 bL
          (κ := 1) (ε := 1 / 10) (B := 1) (δ := 1 / 2) t s) := by
  intro b
  obtain ⟨p, hp, hu, hjoint⟩ := own_picked_joint (D := homeKept) (b := b)
    (v := homeKeptOwn) (k := .powerFirst) (κ := 1) (ε := 1 / 10)
    homeKept_ok (by simpa [b] using continuous_const)
    (paperLP_cont (by norm_num) (by norm_num) 1 (by norm_num) 1)
    (paperLP_fits (by norm_num) (by norm_num) 1 (by norm_num) 1)
    rfl (by norm_num) rfl rfl (Or.inl rfl) picks_ok.1
    hα hG hbS.le hbR.le
  refine ⟨p, hp, hu, fun t s => ?_⟩
  refine hjoint 1 5 bL 1 (1 / 2) (by norm_num) (by norm_num) hbL ?_ (fun _ => le_rfl)
    hbS (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hbR t s
  intro s hs
  have hπ : IsPolicy homeModel.robotMenu (homeKept.policy p) :=
    Proposal.policy_isPolicy homeKept_ok fun s hs => (hp.1 s hs).1
  exact homeKept_keeps hπ s hs

/-! ### The several-robot corollary -/

section TeamCorollary

open SafeAgents.Hierarchy Finset
open SafeAgents.Constrained.TeamRule (together)

variable {H A Rb Act B Γ Θ ι : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [DecidableEq (Sit ι St)]

omit [DecidableEq (Sit ι St)] in
/-- **Several robots that vouch keep the three soft-assist limits together over a whole play.**
This is the team corollary of `own_picked_joint`: for a lawful team and a behaviour in which every
robot vouches at every choice, the arranged responsibility readings, the aggregate long-term power
and the overseer's capability satisfy `Team.JointBounds` over the whole play. -/
theorem team_vouches_joint [Fintype H] [Nonempty H]
    {κ : ℕ} {ε : ℝ} {c : Sit ι St → Rb → Act}
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ}
    {U : Rb → ℝ} {n : Rb → ℕ} {p : Sit ι St → Rb → Act → ℝ}
    {g : Sit ι St → Rb} {o : Rb} {β : Rb → ℝ} {k : Sit ι St → ℕ}
    (hT : T.Ok) (hS : T.hier.Sound) (hη : 0 < T.hier.par.η)
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (hv : ∀ s, T.hier.Moves s → ∀ i,
      T.Vouches κ ε (T.harmArranged c) r m U n p s i)
    (hb : ∀ i, SafeAgents.Team.NonnegStrengths (T.strengths i))
    (hβ0 : ∀ i, 0 < β i)
    (hβ : ∀ s, T.hier.Moves s → ∀ x, β (g s) ≤ (T.strengths (g s)).power x)
    (hr : ∀ s, T.hier.Moves s →
      T.hier.L (together p) s ≤ r (g s) (together p) s)
    (hs0 : ∀ s, T.hier.Moves s → 0 < (T.strengths (g s)).steer)
    (hoS : ∀ s, T.hier.Moves s → (T.robot (g s)).unprevented κ ε (together p) =
      (T.robot o).unprevented κ ε (together p))
    (hm : ∀ s, T.hier.Moves s →
      m (g s) (together p) s ≤ (T.robot o).unprevented κ ε (together p) s)
    (hh : ∀ s μ, T.hier.base.hand s = some μ →
      Meas.expect μ ((T.robot o).unprevented κ ε (together p)) ≤
        (T.robot o).unprevented κ ε (together p) s)
    (hb0 : ∀ i, 0 < (T.strengths i).harm) (hU : ∀ i, 0 ≤ U i)
    (hoH : ∀ i, (T.robot i).harmful = (T.robot o).harmful)
    (hk : T.hier.Choices k) (s : Sit ι St) :
    T.JointBounds κ ε c U n p g o β k s :=
  T.jointBounds_of_vouches hT hS hη hp hc hv hb hβ0 hβ hr hs0 hoS hm hh hb0 hU hoH hk s

/-- **On the turn-taking class the vouching behaviour is unique.** Two behaviours for which every
robot vouches at every choice agree at every situation with a choice. -/
theorem team_vouches_unique [Fintype H] [Nonempty H] {κ : ℕ} {ε : ℝ}
    {c : Sit ι St → Rb → Act}
    {r m : Rb → (Sit ι St → (Rb → Act) → ℝ) → Sit ι St → ℝ}
    {U : Rb → ℝ} {n : Rb → ℕ} {p : Sit ι St → Rb → Act → ℝ}
    (hT : T.Ok) (hS : T.hier.Sound)
    (hbcont : ∀ i, Continuous (T.strengths i).power)
    (hrlater : ∀ i, T.hier.LaterOnly fun p s _ => r i p s)
    (hmlater : ∀ i, T.hier.LaterOnly fun p s _ => m i p s)
    {who : Sit ι St → Rb}
    (ht : ∀ s, T.hier.Moves s → ∀ j, j ≠ who s → ∃ a, T.menu s j = {a})
    (hp : ∀ s, T.hier.Moves s → p s ∈ lawsOf (T.menu s))
    (hv : ∀ s, T.hier.Moves s → ∀ i,
      T.Vouches κ ε (T.harmArranged c) r m U n p s i) :
    ∀ p' : Sit ι St → Rb → Act → ℝ,
      (∀ s, T.hier.Moves s → p' s ∈ lawsOf (T.menu s)) →
      (∀ s, T.hier.Moves s → ∀ i,
        T.Vouches κ ε (T.harmArranged c) r m U n p' s i) →
      ∀ s, T.hier.Moves s → p' s = p s := by
  intro p' hp' hv'
  exact T.vouches_unique_of_turns hT hS hbcont hrlater hmlater ht hp hp' hv hv'

end TeamCorollary

end SafeAgents.Constrained.Question9.RuleLimitsJoint
