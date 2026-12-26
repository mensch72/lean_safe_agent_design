import SafeAgents.Power.Axioms.ParRelationsCap

/-!
# Trial: Two plays side by side: a claim on the capability for a pair of goals that fails

The strengthened proof in `ParRelationsCap` suggests two possible relaxations.  Persistence is
enough in the `joint₂` sub-move branch: if component 1 is already in its goal, its capability is
`1`, so the old sub-move estimate also closes the case in which component 2 enters its goal.
Likewise, replacing a sub-move weight in `[0,1]` by the product's discarded weight `1` can only
increase the component value.  The original assumptions, however, do not put sub-move discounts
in `[0,1]`.  This file gives a concrete counterexample using a well-formed `cut` wait whose
discount is greater than `1`.

The first component has one sub-move followed by a zero-duration waypoint.  The second component
is terminal and already in its goal.  Thus the product capability is at most `1`, whereas the
first component's capability is the discount of the sub-move, which is greater than `1`.

**Scope of the verdict.** The counterexample depends essentially on `WF` permitting a wait whose
discount exceeds `1`. A domain that explicitly requires all wait discounts to lie in `[0,1]`
excludes `badWait`; the disproof does not refute the claim restricted to that stronger domain.
Whether that bound belongs in `WF` is a model-design question, not a consequence of this file.
-/

namespace SafeAgents

/-- **The universal form of the original waypoint-ending pair-capability claim.**

The result is the proposition that the product of two component capabilities is at most the race
product's capability, under exactly the assumptions of `Trial/Parallel/Relations.lean`'s
`parA_gac_pair_ge_of_waypointEnd`. -/
def ParAGacPairGeOfWaypointEnd : Prop :=
  ∀ {S₁ S₂ : GameSig} {X₁ X₂ : Type} [DecidableEq X₁] [DecidableEq X₂]
    {G₁ : EventGameForm S₁ X₁ ℝ} {G₂ : EventGameForm S₂ X₂ ℝ} {μ : S₁.M → S₂.M}
    {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ},
    GameSig.IsMatching S₁ S₂ μ κ → EventGameForm.ParMatched G₂ μ κ → G₁.WF → G₂.WF →
    G₁.WaypointBeforeEnd → G₂.WaypointBeforeEnd →
    G₁.TimeInState WaitLaw.fixed t₁ → G₂.TimeInState WaitLaw.fixed t₂ →
    G₁.EventTimes t₁ τ₁ → G₂.EventTimes t₂ τ₂ → ∀ {π₁ : Profile S₁ ℝ} {π₂ : Profile S₂ ℝ},
    π₁.IsPolicy → π₂.IsPolicy → ∀ {g₁ : X₁ → Bool} {g₂ : X₂ → Bool},
    G₁.Persistent g₁ → G₂.Persistent g₂ → ∀ {ω : ℝ}, 0 ≤ ω → ∀ {x₁ : X₁} {x₂ : X₂},
    t₁ x₁ = t₂ x₂ →
    G₁.gac (G₁.weight (WaitLaw.discount ω (expFactor ω))) (G₁.lift π₁) g₁ (fun _ => 0) x₁ *
        G₂.gac (G₂.weight (WaitLaw.discount ω (expFactor ω))) (G₂.lift π₂) g₂ (fun _ => 0) x₂
      ≤ (G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).gac
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).weight (WaitLaw.discount ω (expFactor ω)))
        ((G₁.parA G₂ μ κ WaitLaw.fixed t₁ τ₁ t₂ τ₂).lift (Profile.par S₁ S₂ κ π₁ π₂))
        (fun x => g₁ x.1 && g₂ x.2.1) (fun _ => 0) (x₁, x₂, .fresh)

namespace parOriginalCapCounter

/-- **A one-mover, one-action signature whose events all belong to chance.**

The result is the game signature used by both components of the counterexample. -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind := fun _ => Kind.chance
  owner := fun _ => ()
  menu := fun _ _ => [()]

/-- States before the sub-move, before the waypoint, and at the terminal goal. -/
inductive Q : Type
  | a
  | b
  | c
  deriving DecidableEq

/-- **A cut wait with non-exponential survival probability.**

The result is the pure waiting law supported on `WaitPiece.cut 2 1 (1 / 2)`, whose survival
probability is deliberately not the exponential survival probability of its cutoff. -/
noncomputable def badWait : WaitLaw ℝ :=
  FinDist.pure [WaitPiece.cut 2 1 (1 / 2)]

/-- **The standard discount of `badWait` at rate `1`.**

The result is `WaitLaw.discount 1 (expFactor 1) badWait`. -/
noncomputable abbrev badDiscount : ℝ := WaitLaw.discount 1 (expFactor 1) badWait

/-- **The cut wait is well formed.**

The result is a proof of `badWait.WF`. -/
theorem badWait_wf : badWait.WF := by
  refine ⟨FinDist.isProb_pure _, ?_⟩
  intro ps hps p hp
  rw [FinDist.Charges.of_pure hps] at hp
  simp only [List.mem_singleton] at hp
  subst p
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **An explicit value for the non-exponential discount.**

The result is `badDiscount = 4 / 3 - (2 / 3) * Real.exp (-1)`. -/
theorem badDiscount_eq : badDiscount = 4 / 3 - (2 / 3) * Real.exp (-1) := by
  simp [badDiscount, badWait, WaitLaw.discount, WaitLaw.weightOf, WaitPiece.discount,
    FinDist.expect, FinDist.pure, expFactor]
  ring

/-- **The discarded sub-move weight exceeds one.**

The result is a proof of `1 < badDiscount`. -/
theorem one_lt_badDiscount : 1 < badDiscount := by
  rw [badDiscount_eq]
  have he : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
  have hinv : Real.exp (-1) < (2 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).2 he
  norm_num at hinv ⊢
  linarith

/-- **The deterministic first component of the counterexample.**

The result is an event game form in which the move from `Q.a` to `Q.b` is a sub-move with
`badWait`, and the move from `Q.b` to the terminal goal `Q.c` is a zero-duration waypoint. -/
noncomputable def form : EventGameForm sig Q ℝ (WaitLaw ℝ) where
  info := fun _ _ => ()
  pre := fun
    | .a => FinDist.pure ((), Q.a)
    | .b => FinDist.pure ((), Q.b)
    | .c => FinDist.zero
  land := fun _ y _ => match y with
    | .a => FinDist.pure Q.b
    | .b => FinDist.pure Q.c
    | .c => FinDist.zero
  hold := fun m => match m.y with
    | .a => badWait
    | _ => WaitLaw.fixed 0
  wp := fun _ y => match y with
    | .b => true
    | _ => false
  rank := fun
    | .a => 2
    | .b => 1
    | .c => 0

/-- **The zero state and event time.**

* `_q`: the state (not read)

The result is the real number `0` at every state. -/
noncomputable def tq (_q : Q) : ℝ := 0

/-- **The sub-move from the start to the waypoint.**

The result is the move from `Q.a` to `Q.b` in the first component. -/
def moveA : Move sig Q := ⟨Q.a, (), Q.a, (), Q.b⟩

/-- **The zero-duration waypoint move to the terminal goal.**

The result is the move from `Q.b` to `Q.c` in the first component. -/
def moveB : Move sig Q := ⟨Q.b, (), Q.b, (), Q.c⟩

/-- **The first component has exactly its two named moves.**

* `m`: the candidate move

The result is that `m` is valid for `form` if and only if `m = moveA ∨ m = moveB`. -/
theorem isMove_iff (m : Move sig Q) : form.IsMove m ↔ m = moveA ∨ m = moveB := by
  obtain ⟨src, e, y, act, dst⟩ := m
  cases e
  cases act
  cases src <;> cases y <;> cases dst <;>
    simp [EventGameForm.IsMove, form, FinDist.Charges, FinDist.pure, FinDist.zero,
      EventGameForm.menuAt, sig, moveA, moveB]

/-- **Characterization of the first component's charged draws.**

* `s`: the source state
* `p`: the event-state draw

The result is that `p` is charged by `form.pre s` if and only if `s` is `Q.a` or `Q.b` and
`p = ((), s)`. -/
theorem pre_charges_iff (s : Q) (p : Unit × Q) :
    (form.pre s).Charges p ↔ (s = Q.a ∨ s = Q.b) ∧ p = ((), s) := by
  obtain ⟨e, y⟩ := p
  cases e
  cases s <;> cases y <;> simp [form, FinDist.Charges, FinDist.pure, FinDist.zero]

/-- **The first component is well formed.**

The result is a proof of `form.WF`. -/
theorem formWF : form.WF where
  pre_nonneg := by
    intro s p hp
    cases s <;> simp [form, FinDist.zero, FinDist.pure] at hp <;> subst hp <;> norm_num
  pre_mass := by
    intro s
    cases s <;> simp [EventGameForm.isTerminal, form, FinDist.mass, FinDist.zero, FinDist.pure]
  menu_ok := by intro s p _; simp [EventGameForm.menuAt]
  chance_forced := by intro s p _ _; simp [EventGameForm.menuAt]
  land_prob := by
    intro s p hp act _
    obtain ⟨hs | hs, rfl⟩ := (pre_charges_iff s p).1 hp <;> subst hs <;>
      exact FinDist.isProb_pure _
  rank_lt := by
    intro m hm
    rcases (isMove_iff m).1 hm with rfl | rfl <;> simp [form, moveA, moveB]
  hold_wf := by
    intro m hm
    rcases (isMove_iff m).1 hm with rfl | rfl
    · exact badWait_wf
    · exact WaitLaw.fixed_wf le_rfl

/-- **Every terminal landing in the first component is a waypoint.**

The result is a proof of `form.WaypointBeforeEnd`. -/
theorem waypointEnd : form.WaypointBeforeEnd := by
  intro m hm ht
  rcases (isMove_iff m).1 hm with rfl | rfl
  · exact absurd ht (by decide)
  · rfl

/-- **Zero state times satisfy the time-in-state law.**

The result is a proof of `form.TimeInState WaitLaw.fixed tq`; the arbitrary wait occurs only on
the sub-move. -/
theorem timeInState : form.TimeInState WaitLaw.fixed tq := by
  intro m hm
  rcases (isMove_iff m).1 hm with rfl | rfl
  · exact ⟨fun h => absurd h (by decide), fun _ => rfl⟩
  · refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    simp [form, moveB, tq]

/-- **Zero state and event times satisfy the event-time laws.**

The result is a proof of `form.EventTimes tq tq`. -/
theorem eventTimes : form.EventTimes tq tq where
  land_time := by
    intro m hm hw
    rcases (isMove_iff m).1 hm with rfl | rfl
    · exact absurd hw (by decide)
    · rfl
  keep := by
    intro m hm _ p _
    rcases (isMove_iff m).1 hm with rfl | rfl <;> rfl
  not_past := fun _ _ _ => le_rfl

/-- **Reaching the terminal goal is persistent.**

The result is a proof of `form.Persistent (fun q => decide (q = Q.c))`. -/
theorem goal_persistent : form.Persistent (fun q => decide (q = Q.c)) := by
  intro m hm hs
  rcases (isMove_iff m).1 hm with rfl | rfl <;> simp [moveA, moveB] at hs

/-- **The one-action profile.**

The result is the profile that chooses the unique action with probability one at every mover and
information state. -/
def π₀ : Profile sig ℝ := fun _ _ => FinDist.pure ()

/-- **The one-action profile is a policy.**

The result is a proof of `π₀.IsPolicy`. -/
theorem π₀_isPolicy : π₀.IsPolicy :=
  ⟨fun _ _ _ _ => List.mem_singleton.2 rfl, fun _ _ _ => FinDist.isProb_pure ()⟩

/-- **The one-move law at `Q.a`.**

* `f`: the real-valued function of moves whose expectation is evaluated

The result is `(form.moveLaw (form.lift π₀) Q.a).expect f = f moveA`. -/
theorem moveLaw_a (f : Move sig Q → ℝ) :
    (form.moveLaw (form.lift π₀) Q.a).expect f = f moveA := by
  simp [EventGameForm.moveLaw, form, EventGameForm.lift, π₀, FinDist.expect_bind,
    FinDist.expect_map, moveA]

/-- **The one-move law at `Q.b`.**

* `f`: the real-valued function of moves whose expectation is evaluated

The result is `(form.moveLaw (form.lift π₀) Q.b).expect f = f moveB`. -/
theorem moveLaw_b (f : Move sig Q → ℝ) :
    (form.moveLaw (form.lift π₀) Q.b).expect f = f moveB := by
  simp [EventGameForm.moveLaw, form, EventGameForm.lift, π₀, FinDist.expect_bind,
    FinDist.expect_map, moveB]

/-- **There is no move from the terminal goal.**

* `σ`: the state policy
* `f`: the real-valued function of moves whose expectation is evaluated

The result is `(form.moveLaw σ Q.c).expect f = 0`. -/
theorem moveLaw_c (σ : StatePolicy sig Q ℝ) (f : Move sig Q → ℝ) :
    (form.moveLaw σ Q.c).expect f = 0 := by
  simp [EventGameForm.moveLaw, form, FinDist.expect_bind]

/-- **The first component's initial capability is the too-large sub-move discount.**

The result is that the goal-achieving capability of `form` at `Q.a`, under `π₀` and the standard
rate-`1` discount, equals `badDiscount`. -/
theorem cap_start : form.gac (form.weight (WaitLaw.discount 1 (expFactor 1))) (form.lift π₀)
    (fun q => decide (q = Q.c)) (fun _ => 0) Q.a = badDiscount := by
  unfold EventGameForm.gac
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide))]
  unfold EventGameForm.gacBelow EventGameForm.linValue linSolve rankFix
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  rw [moveLaw_a, moveLaw_a]
  have hd : moveA.dst = Q.b := rfl
  have hr : form.rank Q.a = 1 + 1 := rfl
  rw [hd, hr]
  simp only [rankRec, linStep, EventGameForm.linConst, EventGameForm.linKernel, FinKernel.toKern,
    FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
  rw [moveLaw_b, moveLaw_b]
  have hd' : moveB.dst = Q.c := rfl
  rw [hd', moveLaw_c, moveLaw_c]
  have hwa : form.weight (WaitLaw.discount 1 (expFactor 1)) moveA = badDiscount := rfl
  have hwb : form.weight (WaitLaw.discount 1 (expFactor 1)) moveB = 1 := by
    change WaitLaw.discount 1 (expFactor 1) (WaitLaw.fixed 0) = 1
    rw [WaitLaw.discount_fixed, expFactor_zero]
  have hha : form.hit (fun q => decide (q = Q.c)) moveA = false := rfl
  have hhb : form.hit (fun q => decide (q = Q.c)) moveB = true := rfl
  have hta : form.isTerminal Q.a = false := rfl
  have htb : form.isTerminal Q.b = false := rfl
  simp [hwa, hwb, hha, hhb, hta, htb]

/-- **The terminal second component, already in its goal.**

The result is the event game form on `Unit` with no draws or moves and with every state marked as
a waypoint. -/
noncomputable def terminalForm : EventGameForm sig Unit ℝ (WaitLaw ℝ) where
  info := fun _ _ => ()
  pre := fun _ => FinDist.zero
  land := fun _ _ _ => FinDist.zero
  hold := fun _ => WaitLaw.fixed 0
  wp := fun _ _ => true
  rank := fun _ => 0

/-- **The terminal component has no moves.**

* `m`: the candidate terminal-component move

The result is a proof of `¬ terminalForm.IsMove m`. -/
theorem terminal_not_isMove (m : Move sig Unit) : ¬ terminalForm.IsMove m := by
  simp [EventGameForm.IsMove, terminalForm, FinDist.Charges, FinDist.zero]

/-- **The terminal component is well formed.**

The result is a proof of `terminalForm.WF`. -/
theorem terminalWF : terminalForm.WF where
  pre_nonneg := by intro x p hp; simp [terminalForm, FinDist.zero] at hp
  pre_mass := by intro x; simp [EventGameForm.isTerminal, terminalForm, FinDist.zero]
  menu_ok := by intro x p _; simp [EventGameForm.menuAt]
  chance_forced := by intro x p _ _; simp [EventGameForm.menuAt]
  land_prob := by intro x p hp; simp [terminalForm, FinDist.Charges, FinDist.zero] at hp
  rank_lt := by intro m hm; exact (terminal_not_isMove m hm).elim
  hold_wf := by intro m hm; exact (terminal_not_isMove m hm).elim

/-- **The terminal component satisfies the waypoint-ending law vacuously.**

The result is a proof of `terminalForm.WaypointBeforeEnd`. -/
theorem terminalWaypointEnd : terminalForm.WaypointBeforeEnd := by
  intro m hm; exact (terminal_not_isMove m hm).elim

/-- **The terminal component's zero times satisfy the time-in-state law vacuously.**

The result is a proof of `terminalForm.TimeInState WaitLaw.fixed (fun _ => 0)`. -/
theorem terminalTimeInState : terminalForm.TimeInState WaitLaw.fixed (fun _ => 0) := by
  intro m hm; exact (terminal_not_isMove m hm).elim

/-- **The terminal component's zero state and event times satisfy the event-time laws.**

The result is a proof of `terminalForm.EventTimes (fun _ => 0) (fun _ => 0)`. -/
theorem terminalEventTimes : terminalForm.EventTimes (fun _ => 0) (fun _ => 0) where
  land_time := by intro m hm; exact (terminal_not_isMove m hm).elim
  keep := by intro m hm; exact (terminal_not_isMove m hm).elim
  not_past := by intro x p hp; simp [terminalForm, FinDist.Charges, FinDist.zero] at hp

/-- **The all-states goal of the terminal component is persistent.**

The result is a proof of `terminalForm.Persistent (fun _ => true)`. -/
theorem terminalPersistent : terminalForm.Persistent (fun _ => true) := fun _ _ _ => rfl

/-- **The terminal component's capability is one at its attained goal.**

The result is that the goal-achieving capability of `terminalForm` at `()`, under `π₀` and the
standard rate-`1` discount, equals `1`. -/
theorem terminal_cap : terminalForm.gac
    (terminalForm.weight (WaitLaw.discount 1 (expFactor 1))) (terminalForm.lift π₀)
    (fun _ => true) (fun _ => 0) () = 1 := by
  simp [EventGameForm.gac]

/-- **The matched-owner premise for the terminal component holds vacuously.**

The result is a proof of `EventGameForm.ParMatched terminalForm id id`. -/
theorem terminalMatched : EventGameForm.ParMatched terminalForm id id := by
  intro x p hp
  simp [terminalForm, FinDist.Charges, FinDist.zero] at hp

/-- **The counterexample's race product.**

The result is `form.parA terminalForm id id WaitLaw.fixed tq tq (fun _ => 0) (fun _ => 0)`. -/
noncomputable abbrev prod : EventGameForm (GameSig.par sig sig id) (ParState sig sig Q Unit) ℝ
    (WaitLaw ℝ) :=
  form.parA terminalForm id id WaitLaw.fixed tq tq (fun _ => 0) (fun _ => 0)

/-- **The race product is well formed.**

The result is a proof of `prod.WF`. -/
theorem prodWF : prod.WF :=
  EventGameForm.parA_wf (hμ := GameSig.IsMatching.id sig) (hm := terminalMatched)
    (hfix := fun _ hd => WaitLaw.fixed_wf hd) (hnone := WaitLaw.none_wf)
    (hG₁ := formWF) (hG₂ := terminalWF) (he₁ := eventTimes) (he₂ := terminalEventTimes)

/-- **The lifted first-component profile is a policy at draws.**

The result is a proof of `(form.lift π₀).IsPolicyAtDraws form`. -/
theorem lift_policy₁ : (form.lift π₀).IsPolicyAtDraws form :=
  ⟨fun e _ a ha => π₀_isPolicy.onMenu e _ a ha, fun _ p _ hne => π₀_isPolicy.prob p.1 _ hne⟩

/-- **The lifted terminal profile is a policy at draws.**

The result is a proof of `(terminalForm.lift π₀).IsPolicyAtDraws terminalForm`. -/
theorem lift_policy₂ : (terminalForm.lift π₀).IsPolicyAtDraws terminalForm :=
  ⟨fun e _ a ha => π₀_isPolicy.onMenu e _ a ha, fun _ p _ hne => π₀_isPolicy.prob p.1 _ hne⟩

/-- **The lifted product profile is a policy at the product draws.**

The result is a proof of `(prod.lift (Profile.par sig sig id π₀ π₀)).IsPolicyAtDraws prod`. -/
theorem prod_policy : (prod.lift (Profile.par sig sig id π₀ π₀)).IsPolicyAtDraws prod := by
  have hpol₁ : ∀ e y, prod.lift (Profile.par sig sig id π₀ π₀) (Sum.inl e) y =
      ((form.lift π₀) e y.1).map Sum.inl := by
    intro e y
    rfl
  have hpol₂ : ∀ e y, id (id (sig.owner e)) = sig.owner e →
      prod.lift (Profile.par sig sig id π₀ π₀) (Sum.inr e) y =
        ((terminalForm.lift π₀) e y.2.1).map Sum.inr := by
    intro e y _he
    simp only [EventGameForm.lift, EventGameForm.infoAt, EventGameForm.parA, Profile.par,
      GameSig.par]
  refine ⟨parSG_lift_par_onMenu form terminalForm id id WaitLaw.fixed tq tq (fun _ => 0)
    (fun _ => 0) π₀_isPolicy.onMenu π₀_isPolicy.onMenu, ?_⟩
  rintro x ⟨e | e, y⟩ hp hne
  · rw [hpol₁]
    obtain ⟨z, hz⟩ : ∃ z, (form.pre z).Charges (e, y.1) := by
      rcases parSG_pre_charges form terminalForm tq tq (fun _ => 0) hp with
        ⟨e₁, z₁, he, hz⟩ | ⟨e₂, z₂, he, -⟩
      · cases he
        exact ⟨z₁, hz⟩
      · cases he
    exact (lift_policy₁.prob z (e, y.1) hz (formWF.menu_ok z _ hz).1).map _
  · obtain ⟨z, hz⟩ := parSG_pre_charges_inr form terminalForm id id WaitLaw.fixed tq tq
      (fun _ => 0) (fun _ => 0) hp
    rw [hpol₂ e y (terminalMatched z (e, y.2.1) hz)]
    exact (lift_policy₂.prob z (e, y.2.1) hz (terminalWF.menu_ok z _ hz).1).map _

/-- **Every race-product move has weight in `[0,1]`.**

The result is a proof of `prod.UnitWeight (prod.weight (WaitLaw.discount 1 (expFactor 1)))`: the
product replaces every sub-move wait by `WaitLaw.none`, independently of the component's discarded
wait. -/
theorem prod_unitWeight : prod.UnitWeight (prod.weight (WaitLaw.discount 1 (expFactor 1))) := by
  have hev := EventGameForm.parA_eventTimes (fixed := WaitLaw.fixed) terminalMatched eventTimes
    terminalEventTimes
  intro m hmv
  show 0 ≤ WaitLaw.discount 1 (expFactor 1) (prod.hold m) ∧
    WaitLaw.discount 1 (expFactor 1) (prod.hold m) ≤ 1
  change 0 ≤ WaitLaw.discount 1 (expFactor 1)
      (if prod.wp m.e m.y then WaitLaw.fixed (parTime tq (fun _ => 0) m.dst -
        parTime tq (fun _ => 0) m.src) else WaitLaw.none) ∧
    WaitLaw.discount 1 (expFactor 1)
      (if prod.wp m.e m.y then WaitLaw.fixed (parTime tq (fun _ => 0) m.dst -
        parTime tq (fun _ => 0) m.src) else WaitLaw.none) ≤ 1
  split_ifs with hwp
  · rw [WaitLaw.discount_fixed]
    exact ⟨(expFactor_pos _ _).le, expFactor_le_one (by norm_num)
      (sub_nonneg.2 (by rw [hev.land_time m hmv hwp]; exact hev.not_past m.src (m.e, m.y) hmv.1))⟩
  · rw [WaitLaw.discount_none]
    exact ⟨zero_le_one, le_rfl⟩

/-- **The pair capability is at most one.**

The result is that the race product's goal-achieving capability at `(Q.a, (), .fresh)`, under the
product of the one-action profiles and the standard rate-`1` discount, is at most `1`, without
computing the product path. -/
theorem pair_cap_le_one : prod.gac (prod.weight (WaitLaw.discount 1 (expFactor 1)))
    (prod.lift (Profile.par sig sig id π₀ π₀))
    (fun (x : ParState sig sig Q Unit) => decide (x.1 = Q.c) && true) (fun _ => 0)
    (Q.a, (), .fresh) ≤ 1 :=
  (parSG_gac_mem prod prodWF prod_policy prod_unitWeight
    (g := fun (x : ParState sig sig Q Unit) => decide (x.1 = Q.c) && true) (Q.a, (), .fresh)).2

end parOriginalCapCounter

open parOriginalCapCounter in
/-- **The original waypoint-ending claim is false under exactly its existing assumptions.**

The result is a proof of `¬ ParAGacPairGeOfWaypointEnd`, using the concrete counterexample in
`parOriginalCapCounter`. -/
theorem not_ParAGacPairGeOfWaypointEnd : ¬ ParAGacPairGeOfWaypointEnd := by
  intro h
  have hc := h (G₁ := form) (G₂ := terminalForm) (μ := id) (κ := id)
    (t₁ := tq) (τ₁ := tq) (t₂ := fun _ => 0) (τ₂ := fun _ => 0)
    (GameSig.IsMatching.id sig) terminalMatched formWF terminalWF waypointEnd terminalWaypointEnd
    timeInState terminalTimeInState eventTimes terminalEventTimes π₀_isPolicy π₀_isPolicy
    goal_persistent terminalPersistent (ω := 1) (by norm_num) (x₁ := Q.a) (x₂ := ()) rfl
  rw [cap_start, terminal_cap, mul_one] at hc
  exact (not_le_of_gt one_lt_badDiscount) (hc.trans pair_cap_le_one)

end SafeAgents
