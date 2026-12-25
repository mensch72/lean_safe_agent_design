import Trial.Power.CompoundSingle
import Trial.Power.WholeLowCut
import SafeAgents.Models.Domains.SemiMarkovModel

/-!
# Trial: models of the SemiMarkov domain as hierarchies of one model

A model of the SemiMarkov domain is a model in rounds in which every round takes a random time. The
weighted metric of the published note is defined on hierarchies of models (`Compound*.lean`). This
file reads such a model as a hierarchy of one model, as `CompoundSingle.lean` does for models of the
Round domain, where every round takes the time 1.

* `timedStep`, `timedStepOf`: the joint law of the wait and the landing of a round.
* `landWait`: the law of the wait on the event that the round ends at a given state.
* `SemiMarkovModel.wayModel`: the reading. The waypoints of a human are the next states, the weight
  of a waypoint is the mass of that state.
* `wayModel_rankLaw`, `wayModel_flow`, `wayModel_sound`: it has lawful ranks and sound data.
* `aimCap`, `expect_aimLaw`: the discounted probability of reaching the next state `c` while aiming
  at it, `E[1(landing = c) β(law of the wait)]`, for a weight `β` of waits.
* **`wayModel_count_move`**: the count is `1 + ∑_c (Ψ(c)/p₀)^(1−ζ) C_h(c)^ζ V_h(c)` with these
  numbers.

A law of a wait of this domain is a finite mixture of finite sequences of pieces (fixed times,
exponential clocks, cut clocks). The reading is generic in the type `D` of durations: a function `tm`
says which duration a sequence of pieces is.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **The law of the wait on the event that a move ends at `c`.** Its mass is the probability of that
event.

* `D`: the durations (implicit)
* `X`: the states (implicit)
* `μ`: the joint law of the wait and the landing
* `c`: the state

The result is a law on the durations with the mass `μ(landing = c)`. -/
noncomputable def landWait {D X : Type} (μ : Meas ℝ (D × X)) (c : X) : Meas ℝ D :=
  open Classical in Meas.bind μ fun m => if m.2 = c then Meas.pure m.1 else 0

/-- the integral of a function of the wait over that law is the integral over the move of the function
on the event.

* `D`, `X`: the durations and the states (implicit)
* `μ`: the joint law of the wait and the landing
* `c`: the state
* `f`: the function of the wait

The result is `∫ f d(landWait μ c) = E_μ[1(landing = c) f(wait)]`. -/
theorem expect_landWait {D X : Type} (μ : Meas ℝ (D × X)) (c : X) (f : D → ℝ) :
    Meas.expect (landWait μ c) f =
      Meas.expect μ fun m => open Classical in if m.2 = c then f m.1 else 0 := by
  classical
  rw [landWait, Meas.expect_bind]
  refine Meas.expect_congr fun m _ => ?_
  split_ifs
  · exact Meas.expect_pure _ _
  · exact Finsupp.sum_zero_index

/-- for a move whose law is a probability it has weights that are not negative and at most the mass 1.

* `D`, `X`: the durations and the states (implicit)
* `μ`: the joint law of the wait and the landing (implicit)
* `hμ`: it is a probability
* `c`: the state

The result is `Meas.IsSubProb (landWait μ c)`. -/
theorem isSubProb_landWait {D X : Type} {μ : Meas ℝ (D × X)} (hμ : Meas.IsProb μ) (c : X) :
    Meas.IsSubProb (landWait μ c) := by
  classical
  refine Meas.IsSubProb.bind ⟨hμ.1, hμ.2.le⟩ fun m _ => ?_
  split_ifs
  · exact ⟨(Meas.isProb_pure m.1).1, (Meas.isProb_pure m.1).2.le⟩
  · exact ⟨fun _ => le_rfl, by simp [Meas.mass]⟩

/-- its waits are waits of the move.

* `D`, `X`: the durations and the states (implicit)
* `μ`: the joint law of the wait and the landing (implicit)
* `c`: the state (implicit)
* `d`: a wait (implicit)
* `h`: it has a positive weight in `landWait μ c`

The result: `(d, c)` is in the support of `μ`. -/
theorem mem_support_landWait {D X : Type} {μ : Meas ℝ (D × X)} {c : X} {d : D}
    (h : d ∈ (landWait μ c).support) : (d, c) ∈ μ.support := by
  classical
  obtain ⟨m, hm, hd⟩ := WholeLow.exists_of_mem_support_bind h
  split_ifs at hd with hc
  · have e : d = m.1 := WholeLow.eq_of_mem_support_pure hd
    rw [e, ← hc]
    exact hm
  · exact absurd hd (by simp)

namespace SemiMarkovModel

variable {n : ℕ} {St Ar Ah Γ D : Type}

/-- **The joint law of the wait and the landing of a round, for a given action of the robot.** The
humans' actions are drawn from `ν`, the landing from the law of the round, then the wait from its
law, which may depend on the state, the actions and the landing.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `D`: the durations (implicit)
* `M`: the model
* `tm`: the duration of a sequence of pieces
* `ν`: the joint law of the humans' actions at each state
* `s`: the state
* `ar`: the robot's action

The result is a weighted list of pairs (duration, landing). -/
def timedStepOf (M : SemiMarkovModel n St Ar Ah Γ ℝ) (tm : List (WaitPiece ℝ) → D)
    (ν : St → FinDist ℝ (List Ah)) (s : St) (ar : Ar) : FinDist ℝ (D × St) :=
  (ν s).bind fun as => (M.trans s ar as).bind fun c =>
    FinDist.map (fun ps => (tm ps, c)) (M.wait (.mid s ar as) c)

/-- **The joint law of the wait and the landing of a round** under the robot's policy.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `D`: the durations (implicit)
* `M`: the model
* `tm`: the duration of a sequence of pieces
* `πr`: the robot's policy
* `ν`: the joint law of the humans' actions at each state
* `s`: the state

The result is a weighted list of pairs (duration, landing). -/
def timedStep (M : SemiMarkovModel n St Ar Ah Γ ℝ) (tm : List (WaitPiece ℝ) → D)
    (πr : St → FinDist ℝ Ar) (ν : St → FinDist ℝ (List Ah)) (s : St) : FinDist ℝ (D × St) :=
  (πr s).bind fun ar => M.timedStepOf tm ν s ar

/-- the integral over a round, written out.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `D`: the durations (implicit)
* `M`: the model
* `tm`: the duration of a sequence of pieces
* `πr`: the robot's policy
* `ν`: the joint law of the humans' actions at each state
* `s`: the state
* `f`: the function of the wait and the landing

The result is that integral as an iterated mean over the robot's action, the humans' actions, the
landing and the pieces of the wait. -/
theorem expect_timedStep (M : SemiMarkovModel n St Ar Ah Γ ℝ) (tm : List (WaitPiece ℝ) → D)
    (πr : St → FinDist ℝ Ar) (ν : St → FinDist ℝ (List Ah)) (s : St) (f : D × St → ℝ) :
    Meas.expect (M.timedStep tm πr ν s).toFinsupp f =
      (πr s).expect fun ar => (ν s).expect fun as => (M.trans s ar as).expect fun c =>
        (M.wait (.mid s ar as) c).expect fun ps => f (tm ps, c) := by
  rw [FinDist.expect_toFinsupp, timedStep, FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  rw [timedStepOf, FinDist.expect_bind]
  refine FinDist.expect_congr _ _ _ fun q _ _ => ?_
  rw [FinDist.expect_bind]
  exact FinDist.expect_congr _ _ _ fun r _ _ => FinDist.expect_map _ _ _

/-- the law of a round is a probability for every action of the robot's menu.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `D`: the durations (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `tm`: the duration of a sequence of pieces
* `ν`: the joint law of the humans' actions (implicit)
* `hν`: it is a joint law on their menus
* `s`: the state (implicit)
* `hs`: it is not terminal
* `ar`: the robot's action (implicit)
* `ha`: it is on the menu

The result is `(M.timedStepOf tm ν s ar).IsProb`. -/
theorem timedStepOf_isProb {M : SemiMarkovModel n St Ar Ah Γ ℝ} (hM : M.WF)
    (tm : List (WaitPiece ℝ) → D) {ν : St → FinDist ℝ (List Ah)} (hν : M.toRoundForm.IsJoint ν)
    {s : St} (hs : M.terminal s = false) {ar : Ar} (ha : ar ∈ M.robotMenu s) :
    (M.timedStepOf tm ν s ar).IsProb :=
  FinDist.IsProb.bind (hν s hs).1 fun q hq hq0 =>
    FinDist.IsProb.bind (hM.form.trans_prob s hs ar ha q.1 ((hν s hs).2 q.1 ⟨q.2, hq, hq0⟩))
      fun _ _ _ => (hM.wait_wf _ _).1.map _

/-- the law of a round is a probability under a policy on the robot's menus.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `D`: the durations (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `tm`: the duration of a sequence of pieces
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `ν`: the joint law of the humans' actions (implicit)
* `hν`: it is a joint law on their menus
* `s`: the state (implicit)
* `hs`: it is not terminal

The result is `(M.timedStep tm πr ν s).IsProb`. -/
theorem timedStep_isProb {M : SemiMarkovModel n St Ar Ah Γ ℝ} (hM : M.WF)
    (tm : List (WaitPiece ℝ) → D) {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr)
    {ν : St → FinDist ℝ (List Ah)} (hν : M.toRoundForm.IsJoint ν) {s : St}
    (hs : M.terminal s = false) : (M.timedStep tm πr ν s).IsProb :=
  FinDist.IsProb.bind ((hπ s).2 (hM.form.robotMenu_ok s hs).1) fun p hp hp0 =>
    timedStepOf_isProb hM tm hν hs ((hπ s).1 p.1 ⟨p.2, hp, hp0⟩)

/-- **What a round can be**: a wait and a landing of positive probability come from actions, a landing
and a sequence of pieces of positive probability.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `D`: the durations (implicit)
* `M`: the model (implicit)
* `tm`: the duration of a sequence of pieces (implicit)
* `πr`: the robot's policy (implicit)
* `ν`: the joint law of the humans' actions (implicit)
* `s`: the state (implicit)
* `m`: the wait and the landing (implicit)
* `h`: they have a positive probability

The result gives those actions, that landing and that sequence. -/
theorem of_mem_timedStep {M : SemiMarkovModel n St Ar Ah Γ ℝ} {tm : List (WaitPiece ℝ) → D}
    {πr : St → FinDist ℝ Ar} {ν : St → FinDist ℝ (List Ah)} {s : St} {m : D × St}
    (h : m ∈ (M.timedStep tm πr ν s).toFinsupp.support) :
    ∃ ar as ps, (πr s).Charges ar ∧ (ν s).Charges as ∧ (M.trans s ar as).Charges m.2 ∧
      (M.wait (.mid s ar as) m.2).Charges ps ∧ m.1 = tm ps := by
  rw [timedStep, FinDist.toFinsupp_bind] at h
  obtain ⟨ar, har, h⟩ := WholeLow.exists_of_mem_support_bind h
  rw [timedStepOf, FinDist.toFinsupp_bind] at h
  obtain ⟨as, has, h⟩ := WholeLow.exists_of_mem_support_bind h
  rw [FinDist.toFinsupp_bind] at h
  obtain ⟨c, hc, h⟩ := WholeLow.exists_of_mem_support_bind h
  rw [FinDist.toFinsupp_map] at h
  obtain ⟨ps, hps, rfl⟩ := WholeLow.exists_of_mem_support_map h
  exact ⟨ar, as, ps, FinDist.charges_of_mem_support har, FinDist.charges_of_mem_support has,
    FinDist.charges_of_mem_support hc, FinDist.charges_of_mem_support hps, rfl⟩

/-- **The law of the wait until the next state `c` while the human `h` aims at it**, on the event that
the round ends there: under the believed behaviour for the singleton goal `{c}` (a listed goal label
of `{c}`, chosen), and 0 if `{c}` is no listed goal.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `D`: the durations (implicit)
* `M`: the model
* `tm`: the duration of a sequence of pieces
* `πr`: the robot's policy
* `h`: the human
* `s`: the state
* `c`: the next state

The result is a law on the durations; its mass is the probability of the landing. -/
noncomputable def aimWait (M : SemiMarkovModel n St Ar Ah Γ ℝ) (tm : List (WaitPiece ℝ) → D)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s c : St) : Meas ℝ D :=
  open Classical in
  if hg : ∃ g, g ∈ M.goals h ∧ M.toRoundModel.IsSingletonOf g c then
    landWait (M.timedStep tm πr (M.cond h hg.choose) s).toFinsupp c
  else 0

/-- **The reading of a model of the SemiMarkov domain** (for review), as `RoundModel.wayModel` for
rounds of the length 1. The waypoints of every human from a state are its successors, with no action
recorded, so the weight of a waypoint is the mass of the landing; while `h` aims at the successor `c`,
the wait has the law `aimWait`; the behaviour that aims at nothing is the joint law `M.joint`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `D`: the durations (implicit)
* `M`: the model
* `tm`: the duration of a sequence of pieces
* `πr`: the robot's policy

The result is a `WayModel` over ℝ with durations in `D`. -/
noncomputable def wayModel (M : SemiMarkovModel n St Ar Ah Γ ℝ) (tm : List (WaitPiece ℝ) → D)
    (πr : St → FinDist ℝ Ar) : WayModel ℝ D (Fin n) Ah Ar St where
  terminal := M.terminal
  stateW := M.mass
  actW _ _ := 1
  ways _ s := open Classical in (M.toRoundModel.children s).image fun c => (none, c)
  aimLaw h s y := if M.terminal s then 0 else M.aimWait tm πr h s y.2
  moveLaw s := (M.timedStep tm πr M.joint s).toFinsupp
  robotMenu s := open Classical in (M.robotMenu s).toFinset
  moveLawOf s ar := (M.timedStepOf tm M.joint s ar).toFinsupp
  rank := M.rank

/-- the reading meets the rank law.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `D`: the durations (implicit)
* `M`: the model (implicit)
* `hM`: the laws of its form
* `tm`: the duration of a sequence of pieces
* `πr`: the robot's policy

The result is `(M.wayModel tm πr).RankLaw`. -/
theorem wayModel_rankLaw {M : SemiMarkovModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (tm : List (WaitPiece ℝ) → D) (πr : St → FinDist ℝ Ar) : (M.wayModel tm πr).RankLaw := by
  classical
  intro s _ h y hy
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
  exact RoundModel.rank_lt_of_isChild hM (RoundModel.mem_children.1 hc)

/-- every move of the reading lowers the rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `D`: the durations (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `tm`: the duration of a sequence of pieces
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `s`: the state
* `hs`: it is not terminal
* `m`: a wait and a landing of the move
* `hm`: they have a positive probability

The result is `M.rank m.2 < M.rank s`. -/
theorem wayModel_flow {M : SemiMarkovModel n St Ar Ah Γ ℝ} (hM : M.WF)
    (tm : List (WaitPiece ℝ) → D) {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) (s : St)
    (hs : M.terminal s = false) (m : D × St) (hm : m ∈ ((M.wayModel tm πr).moveLaw s).support) :
    M.rank m.2 < M.rank s := by
  obtain ⟨ar, as, _, har, has, hc, _, _⟩ := of_mem_timedStep hm
  exact hM.form.rank_lt s hs ar ((hπ s).1 ar har) as ((hM.joint_joint s hs).2 as has) _ hc

/-- **The reading has sound data**, for positive masses and a policy on the robot's menus.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `D`: the durations (implicit)
* `M`: the model (implicit)
* `hM`: its laws
* `tm`: the duration of a sequence of pieces
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `hmass`: the masses of the states are positive

The result is `(M.wayModel tm πr).Sound`. -/
theorem wayModel_sound {M : SemiMarkovModel n St Ar Ah Γ ℝ} (hM : M.WF)
    (tm : List (WaitPiece ℝ) → D) {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr)
    (hmass : ∀ s, 0 < M.mass s) : (M.wayModel tm πr).Sound where
  stateW_pos := hmass
  actW_pos _ _ := one_pos
  aim_sub h s y := by
    have h0 : Meas.IsSubProb (0 : Meas ℝ D) := ⟨fun _ => le_rfl, by simp [Meas.mass]⟩
    show Meas.IsSubProb (if M.terminal s then (0 : Meas ℝ D) else M.aimWait tm πr h s y.2)
    split_ifs with hs
    · exact h0
    · unfold aimWait
      split_ifs with hg
      · exact isSubProb_landWait (timedStep_isProb hM tm hπ
          (hM.cond_joint h _ hg.choose_spec.1) (Bool.eq_false_iff.2 hs)).toFinsupp _
      · exact h0
  move_prob s hs := (timedStep_isProb hM tm hπ hM.joint_joint hs).toFinsupp
  menu_nonempty s hs := by
    classical
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hM.form.robotMenu_ok s hs).1
    exact ⟨a, List.mem_toFinset.2 ha⟩
  moveOf_prob s hs a ha := by
    classical
    exact (timedStepOf_isProb hM tm hM.joint_joint hs (List.mem_toFinset.1 ha)).toFinsupp

/-! ### The discounted probability of the next state -/

/-- **The discounted probability `C_h(c)` of the next state `c` while `h` aims at it**: the mean of
`β` of the law of the wait, on the event that the round ends at `c`. With
`β = WaitLaw.discount ω χ` it is `E[1(landing = c) e^(−ω D)]`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `M`: the model
* `β`: the weight of a law of a wait
* `πr`: the robot's policy
* `h`: the human
* `s`: the state
* `c`: the next state

The result is a real; it is 0 if `{c}` is no listed goal of `h`. -/
noncomputable def aimCap (M : SemiMarkovModel n St Ar Ah Γ ℝ) (β : WaitLaw ℝ → ℝ)
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s c : St) : ℝ :=
  open Classical in
  if hg : ∃ g, g ∈ M.goals h ∧ M.toRoundModel.IsSingletonOf g c then
    (πr s).expect fun ar => (M.cond h hg.choose s).expect fun as =>
      (M.trans s ar as).expect fun c' => if c' = c then β (M.wait (.mid s ar as) c') else 0
  else 0

/-- **The integral of a discount over the law of the wait until `c` is `C_h(c)`**, for the weight of
laws that is the mean of the discount.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `D`: the durations (implicit)
* `M`: the model
* `tm`: the duration of a sequence of pieces
* `disc`: the discount of a duration
* `β`: the weight of a law of a wait
* `hβ`: it is the mean of the discount
* `πr`: the robot's policy
* `h`: the human
* `s`: the state (implicit)
* `hs`: it is not terminal
* `y`: the waypoint

The result is `∫ disc d(aimLaw) = C_h(c)`, `c` the state of `y`. -/
theorem expect_aimLaw (M : SemiMarkovModel n St Ar Ah Γ ℝ) (tm : List (WaitPiece ℝ) → D)
    (disc : D → ℝ) (β : WaitLaw ℝ → ℝ) (hβ : ∀ l, β l = l.expect fun ps => disc (tm ps))
    (πr : St → FinDist ℝ Ar) (h : Fin n) {s : St} (hs : M.terminal s = false)
    (y : Option Ah × St) :
    Meas.expect ((M.wayModel tm πr).aimLaw h s y) disc = M.aimCap β πr h s y.2 := by
  classical
  show Meas.expect (if M.terminal s then (0 : Meas ℝ D) else M.aimWait tm πr h s y.2) disc = _
  rw [hs, ite_eq_right Bool.false_ne_true]
  unfold aimWait aimCap
  split_ifs with hg
  · rw [expect_landWait, expect_timedStep]
    refine FinDist.expect_congr _ _ _ fun p _ _ => FinDist.expect_congr _ _ _ fun q _ _ =>
      FinDist.expect_congr _ _ _ fun r _ _ => ?_
    split_ifs with hc
    · rw [hβ]
    · simp [FinDist.expect]
  · exact Finsupp.sum_zero_index

/-- **The count of the note on a model of the SemiMarkov domain**: 1 at a terminal state, and elsewhere
`V_h(s) = 1 + ∑_c (Ψ(c)/p₀)^(1−ζ) C_h(c)^ζ V_h(c)`, summed over the possible next states `c`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `SemiMarkovModel` (implicit)
* `D`: the durations (implicit)
* `M`: the model (implicit)
* `hM`: the laws of its form
* `tm`: the duration of a sequence of pieces
* `disc`: the discount of a duration
* `β`: the weight of a law of a wait
* `hβ`: it is the mean of the discount
* `πr`: the robot's policy
* `ζ`, `p₀`: the exponent and the yardstick
* `Vbar`: the counts at the terminal states
* `h`: the human
* `s`: the state (implicit)
* `hs`: it is not terminal

The result is that equation. -/
theorem wayModel_count_move {M : SemiMarkovModel n St Ar Ah Γ ℝ} (hM : M.toRoundForm.WF)
    (tm : List (WaitPiece ℝ) → D) (disc : D → ℝ) (β : WaitLaw ℝ → ℝ)
    (hβ : ∀ l, β l = l.expect fun ps => disc (tm ps)) (πr : St → FinDist ℝ Ar) (ζ p₀ : ℝ)
    (Vbar : Fin n → St → ℝ) (h : Fin n) {s : St} (hs : M.terminal s = false) :
    (M.wayModel tm πr).count (termReal ζ) p₀ disc Vbar h s =
      1 + ∑ c ∈ M.toRoundModel.children s, termReal ζ (M.mass c / p₀) (M.aimCap β πr h s c) *
        (M.wayModel tm πr).count (termReal ζ) p₀ disc Vbar h c := by
  classical
  rw [WayModel.count_move (wayModel_rankLaw hM tm πr) _ _ _ _ _ hs]
  refine congrArg (1 + ·) ?_
  show ∑ y ∈ (M.toRoundModel.children s).image (fun c => ((none : Option Ah), c)), _ = _
  rw [Finset.sum_image fun a _ b _ e => congrArg Prod.snd e]
  refine Finset.sum_congr rfl fun c _ => ?_
  refine congrArg (· * _) ?_
  rw [WayModel.wayTerm, WayModel.aimQ, expect_aimLaw M tm disc β hβ πr h hs]
  refine congrArg (fun w => termReal ζ (w / p₀) _) ?_
  exact one_mul _

end SemiMarkovModel

end SafeAgents
