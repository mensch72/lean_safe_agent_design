import Trial.Power.Axioms.FirstIPVerdictZProof

/-!
# Why `ParFaithful` asks matched own movers and no waits inside events

**Own movers.**  The instance of `FirstIPVerdictZEmpty.lean` lies in `coverageExactDomain` too, so
the separable form excludes (I7-Zr) and (I7-Sr) there as well (`FindingIPZRelExactEmpty`): exact
waits do not make the condition `ParFaithful.own` superfluous.

**Waits inside events.**  The parallel evolution `parA` writes its own laws of waiting times: the
difference of the times on a move that ends an event, no wait on a move inside an event.  It does
not read `hold` of its components (`IPZSub.par_eq`).  The condition that the time is in the state
(`TimeInState`) fixes `hold` on the moves that end an event only.  So a wait inside an event is lost
in the product, and additivity on static components fails for every individual power of the
separable form, although all movers are believed and all waits are exact (`FindingIPZWaitInside`).
Hence the field `sub₁` of `ParFaithful` (`Trial/Power/Axioms/FirstIPVerdictZFaithful.lean`).
-/

namespace SafeAgents

open Set

namespace IPZSub

open IPZGadget (sig prof record still)

/-- **The states of the instance**.

The result is the type of the states; its constructors are below. -/
inductive St : Type
  /-- the state where the event starts -/
  | root
  /-- the state inside the event -/
  | mid
  /-- the terminal state -/
  | stop
  deriving DecidableEq

/-- **The world model of the instance**, over the signature of the gadget: one event of chance with
two moves, the first inside the event with the wait `d`, the second at its end with the wait 1.

* `d`: the wait inside the event

The result is the world model over ℝ. -/
noncomputable def world (d : ℝ) : WorldModel sig St ℝ where
  info := fun _ _ => ()
  pre := fun
    | .root => FinDist.pure (true, .root)
    | .mid => FinDist.pure (true, .mid)
    | .stop => FinDist.zero
  land := fun _ y _ => match y with
    | .root => FinDist.pure .mid
    | _ => FinDist.pure .stop
  hold := fun m => WaitLaw.fixed (match m.src with
    | .root => d
    | _ => 1)
  wp := fun _ y => match y with
    | .root => false
    | _ => true
  rank := fun
    | .root => 2
    | .mid => 1
    | .stop => 0
  importance := FinDist.zero

/-- the time at the states: 0 until the event ends, then 1.

* The argument is the state, by cases.

The result is the time. -/
def time : St → ℝ
  | .stop => 1
  | _ => 0

/-- the event time at the pre-event states: 1.

It has a state as its argument, which it does not read; the result is 1. -/
def eventTime : St → ℝ := fun _ => 1

/-- the target states of the two goals: `true` is every state, `false` is `stop`.

* `g`: the goal
* `x`: the state

The result is whether `x` lies in `g`. -/
def target (g : Bool) (x : St) : Bool := g || decide (x = .stop)

/-- the record: the human is relevant and has the two goals; its policy is never read.

It has no parameters; the result is the record over ℝ. -/
def rec₁ : HumanModel sig (GoalSet Bool Bool St ℝ) Bool St ℝ :=
  record true [true, false] target fun _ => 0

/-- **The parallel evolution does not read the wait inside the event.**

* `S₂`, `X₂`: the signature and the states of the second component (implicit)
* `[DecidableEq X₂]`: its states are compared
* `d`, `d'`: two waits inside the event
* `W₂`: the second component
* `μ`, `κ`, `t₂`, `τ₂`: the matching, and the times and event times of the second component

The result is the equality of the two parallel evolutions. -/
theorem par_eq {S₂ : GameSig} {X₂ : Type} [DecidableEq X₂] (d d' : ℝ) (W₂ : WorldModel S₂ X₂ ℝ)
    (μ : sig.M → S₂.M) (κ : S₂.M → sig.M) (t₂ τ₂ : X₂ → ℝ) :
    (world d).par W₂ μ κ time eventTime t₂ τ₂ = (world d').par W₂ μ κ time eventTime t₂ τ₂ := rfl

variable {d : ℝ}

/-- The two moves of the instance.

* `d`: the wait inside the event (implicit)
* `m`: the move (implicit)
* `hm`: `m` is a move of `world d`

The result is that alternative. -/
theorem isMove_cases {m : Move sig St} (hm : (world d).IsMove m) :
    m = ⟨.root, true, .root, true, .mid⟩ ∨ m = ⟨.mid, true, .mid, true, .stop⟩ := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, hmenu, hland⟩ := hm
  cases src with
  | root =>
    have h := FinDist.Charges.of_pure hpre
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ha : a = true := by simpa [EventGameForm.menuAt] using hmenu
    have hd : dst = .mid := FinDist.Charges.of_pure hland
    subst ha hd
    exact Or.inl rfl
  | mid =>
    have h := FinDist.Charges.of_pure hpre
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ha : a = true := by simpa [EventGameForm.menuAt] using hmenu
    have hd : dst = .stop := FinDist.Charges.of_pure hland
    subst ha hd
    exact Or.inr rfl
  | stop =>
    obtain ⟨w, hw, -⟩ := hpre
    simp [world, FinDist.zero] at hw

/-- The instance is well formed for `d ≥ 0`.

* `d`: the wait inside the event (implicit)
* `hd`: `0 ≤ d`

The result is `(world d).WF`. -/
theorem world_wf (hd : 0 ≤ d) : (world d).WF where
  form :=
    { pre_nonneg := by
        intro x q hq
        cases x <;> simp [world, FinDist.pure, FinDist.zero] at hq
        all_goals (rw [hq]; norm_num)
      pre_mass := by
        intro x
        cases x <;>
          simp [EventGameForm.isTerminal, world, FinDist.mass, FinDist.pure, FinDist.zero]
      menu_ok := by intro x q _; rcases q with ⟨_ | _, y⟩ <;> simp [EventGameForm.menuAt]
      chance_forced := by
        intro x q _ hk
        rcases q with ⟨_ | _, y⟩
        · simp at hk
        · simp [EventGameForm.menuAt]
      land_prob := by
        intro x q _ a _
        rcases q with ⟨e, y⟩
        cases y <;> exact FinDist.isProb_pure _
      rank_lt := by
        intro m hm
        rcases isMove_cases hm with rfl | rfl <;> simp [world]
      hold_wf := by
        intro m hm
        rcases isMove_cases hm with rfl | rfl
        · exact WaitLaw.fixed_wf hd
        · exact WaitLaw.fixed_wf zero_le_one }
  importance_nonneg := by intro q hq; simp [world, FinDist.zero] at hq

/-- **All conditions of (I7-Sf) on the first component hold, but `sub₁`**: the membership, the time
in the state, the event times, and a waypoint move at the end of every play.

* `d`: the wait inside the event (implicit)
* `hd`: `0 ≤ d`

The result is the conjunction of the four conditions. -/
theorem conditions (hd : 0 ≤ d) :
    coverageExactDomain (world d) rec₁ prof ∧
      (world d).toEventGameForm.TimeInState WaitLaw.fixed time ∧
      (world d).toEventGameForm.EventTimes time eventTime ∧
      (world d).toEventGameForm.WaypointBeforeEnd := by
  refine ⟨IPZGadget.mem (world_wf hd) ?_ true _ _ _ (by simp) (fun _ _ => ⟨le_rfl, zero_le_one⟩)
    fun _ _ => ⟨true, by simp, rfl⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro m _ ps hps q hq
    have h : ps = [WaitPiece.fixed _] := FinDist.Charges.of_pure hps
    subst h
    rw [List.mem_singleton.1 hq]
    trivial
  · intro m hm
    rcases isMove_cases hm with rfl | rfl
    · exact ⟨fun h => absurd h (by simp [world]), fun _ => rfl⟩
    · exact ⟨fun _ => by simp [world, time], fun h => absurd h (by simp [world])⟩
  · intro m hm hw
    rcases isMove_cases hm with rfl | rfl
    · exact absurd hw (by simp [world])
    · rfl
  · exact fun _ _ _ _ _ => rfl
  · intro x _ _
    cases x <;> simp [time, eventTime]
  · intro m hm ht
    rcases isMove_cases hm with rfl | rfl
    · exact absurd ht (by simp [EventGameForm.isTerminal, world, FinDist.pure])
    · rfl

/-- **The capability of the goal `stop` at `root`** is `e^(−ω (d + 1))`, as `e^(−ω d) e^(−ω)`.

* `dr`, `ω`: the discount of the robot and the rate of the humans
* `d`: the wait inside the event (implicit)
* `hd`: `0 ≤ d`

The result is that value. -/
theorem cap_stop (dr : Discount ℝ) (ω : ℝ) (hd : 0 ≤ d) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (world d) rec₁ prof false false .root
      = expFactor ω d * expFactor ω 1 := by
  have hR := (world_wf hd).form.rank_lt
  have hσ : StatePolicy.OnMenu
      (fun e _ => if e then FinDist.pure true else ⟨[(true, 0), (false, 1 - 0)]⟩ :
        StatePolicy sig St ℝ) (world d).toEventGameForm := by
    intro e _ b hb
    cases e
    · cases b <;> simp [EventGameForm.menuAt]
    · have : b = true := FinDist.Charges.of_pure hb
      subst this
      simp [EventGameForm.menuAt]
  refine (congrFun (paperGAC_eq_gac dr (Discount.ofRate ω) (world d) rec₁ prof false false
    (tg := target false) rfl rfl) .root).trans ?_
  rw [rec₁, IPZGadget.aimed_eq]
  show (world d).toEventGameForm.gacBelow _ _ _ _ .root = _
  have hL1 : (world d).toEventGameForm.moveLaw
      (fun e _ => if e then FinDist.pure true else ⟨[(true, 0), (false, 1 - 0)]⟩) .root
      = FinDist.pure ⟨.root, true, .root, true, .mid⟩ := by
    simp [EventGameForm.moveLaw, world, FinDist.pure, FinDist.bind, FinDist.map]
  have hL2 : (world d).toEventGameForm.moveLaw
      (fun e _ => if e then FinDist.pure true else ⟨[(true, 0), (false, 1 - 0)]⟩) .mid
      = FinDist.pure ⟨.mid, true, .mid, true, .stop⟩ := by
    simp [EventGameForm.moveLaw, world, FinDist.pure, FinDist.bind, FinDist.map]
  have hw1 : (world d).toEventGameForm.weight (Discount.ofRate ω).weight
      ⟨.root, true, .root, true, .mid⟩ = expFactor ω d := WaitLaw.discount_fixed _ _ _
  have hw2 : (world d).toEventGameForm.weight (Discount.ofRate ω).weight
      ⟨.mid, true, .mid, true, .stop⟩ = expFactor ω 1 := WaitLaw.discount_fixed _ _ _
  have hT1 : (world d).toEventGameForm.isTerminal .root = false := rfl
  have hT2 : (world d).toEventGameForm.isTerminal .mid = false := rfl
  have hh1 : (world d).toEventGameForm.hit (target false) ⟨.root, true, .root, true, .mid⟩
      = false := rfl
  have hh2 : (world d).toEventGameForm.hit (target false) ⟨.mid, true, .mid, true, .stop⟩
      = true := rfl
  rw [EventGameForm.gacBelow_eq _ hR _ _ hσ, EventGameForm.moveLawAt, hL1, hT1,
    FinDist.expect_reweight, FinDist.expect_pure, hw1, hh1, EventGameForm.gacBelow_eq _ hR _ _ hσ,
    EventGameForm.moveLawAt, hL2, hT2, FinDist.expect_reweight, FinDist.expect_pure, hw2, hh2]
  simp

end IPZSub

open IPZSub in
/-- **With waits inside events the additivity of the separable form fails on static components**
[proved], for every rate `ω > 0`: for an individual power of the separable form on
`coverageExactDomain`, the equation of (I7-Sf) cannot hold for both waits `d = 0` and `d = 1` inside
the event of `IPZSub.world d`, in parallel with the static component of the gadget.  The two
parallel evolutions are the same (`IPZSub.par_eq`), the capabilities of the goal `stop` differ.
All conditions of (I7-Sf) but `ParFaithful.sub₁` hold (`IPZSub.conditions`; all movers are
believed).

* `dr`: the robot's discount
* `ω`: the rate of the humans (implicit)
* `hω`: `0 < ω`
* `I`: the individual power on the general layer
* `hs`: the separable form of `I` for the paper's capability on `coverageExactDomain`

The result is that the equation fails for some `d ≥ 0`. -/
theorem FindingIPZWaitInside (dr : Discount ℝ) {ω : ℝ} (hω : 0 < ω) (I : IPObject ℝ)
    (hs : IPSeparableGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
      coverageExactDomain) :
    ¬ ∀ d : ℝ, 0 ≤ d →
      I.val ((world d).par IPZGadget.still id id time eventTime (fun _ => 0) fun _ => 0)
          (HumanModel.par id id rec₁ (IPZGadget.stillRecord 1))
          (Profile.par IPZGadget.sig IPZGadget.sig id IPZGadget.prof IPZGadget.prof) false
          (.root, (), .fresh)
        = I.val (world d) rec₁ IPZGadget.prof false .root
          + I.val IPZGadget.still (IPZGadget.stillRecord 1) IPZGadget.prof false () := by
  obtain ⟨f, F, -, hf, hf0, -, hF, hsum⟩ := hs
  intro h
  have h01 := add_right_cancel ((h 0 le_rfl).symm.trans
    ((congrArg (fun W => I.val W (HumanModel.par id id rec₁ (IPZGadget.stillRecord 1))
      (Profile.par IPZGadget.sig IPZGadget.sig id IPZGadget.prof IPZGadget.prof) false
      (.root, (), .fresh)) (par_eq 0 1 IPZGadget.still id id (fun _ => 0) fun _ => 0)).trans
      (h 1 zero_le_one)))
  have hv : ∀ {d : ℝ}, 0 ≤ d → I.val (world d) rec₁ IPZGadget.prof false .root
      = F (f 1 + f (expFactor ω d * expFactor ω 1)) := by
    intro d hd
    refine (hsum (world d) rec₁ IPZGadget.prof false .root [true, false] (conditions hd).1
      (by simp) fun _ => Iff.rfl).trans (congrArg F ?_)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact congrArg₂ (· + ·) (congrArg f (IPZGadget.cap_one _ _ _ _ _ _ _ _ _ rfl))
      (congrArg f (cap_stop dr ω hd))
  rw [hv le_rfl, hv zero_le_one, expFactor_zero, one_mul] at h01
  have he0 : 0 < expFactor ω 1 := expFactor_pos _ _
  have he1 : expFactor ω 1 < 1 := exp_neg_lt_one (by linarith)
  have hm : ∀ {x y : ℝ}, 0 ≤ x → x < y → y ≤ 1 → f x < f y := fun h0 h1 h2 =>
    hf ⟨h0, h1.le.trans h2⟩ ⟨h0.trans h1.le, h2⟩ h1
  have hlt : f (expFactor ω 1 * expFactor ω 1) < f (expFactor ω 1) :=
    hm (mul_pos he0 he0).le (by nlinarith) he1.le
  have hp : 0 < f (expFactor ω 1 * expFactor ω 1) :=
    hf0 ▸ hm le_rfl (mul_pos he0 he0) (by nlinarith)
  have hp1 : 0 < f 1 := hf0 ▸ hm le_rfl zero_lt_one le_rfl
  exact absurd h01 (hF (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith)) (by linarith)).ne'

open IPZRel in
/-- **The separable form for the paper's capability excludes (I7-Zr) and (I7-Sr)** on
`coverageExactDomain` [proved], by `ipzRel_empty_of_mem`: exact waits do not remove the
contradiction that an own mover matched with a believed one gives.

* `dr`: the robot's discount
* `ω`: the rate of the humans (any real number)
* `I`: the individual power on the general layer
* `hs`: the separable form of `I` for the paper's capability on `coverageExactDomain`

The result is that (I7-Zr) and (I7-Sr) both fail for `I` on `coverageExactDomain`. -/
theorem FindingIPZRelExactEmpty (dr : Discount ℝ) (ω : ℝ) (I : IPObject ℝ)
    (hs : IPSeparableGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
      coverageExactDomain) :
    ¬ AxiomI7ZGenRel I coverageExactDomain ∧ ¬ AxiomI7SGenRel I coverageExactDomain := by
  have hE : choice.toEventGameForm.ExactWaits := by
    intro m _ ps hps q hq
    have h : ps = [WaitPiece.fixed _] := FinDist.Charges.of_pure hps
    subst h
    rw [List.mem_singleton.1 hq]
    trivial
  have hC : ∀ o, coverageExactDomain choice (record o [true, false] good) prof := fun o =>
    ⟨mem choice_wf o _ _ (by simp) (by simp), hE⟩
  have hT : coverageExactDomain still (record false [true] fun _ => true) prof :=
    ⟨mem still_wf false _ _ (by simp) (by simp), fun _ h => (still_not_charges h.1).elim⟩
  have hμ : GameSig.IsMatching sig sig id id := GameSig.IsMatching.id _
  exact ipzRel_empty_of_mem dr ω I hs hC hT
    (coverageExactDomain_par hμ (fun _ => rfl) (by intro _; rfl) (eventTimes _) (eventTimes _) hT
      (hC false))
    (coverageExactDomain_par hμ (fun _ => rfl) (by intro _; rfl) (eventTimes _) (eventTimes _)
      (hC false) hT)

end SafeAgents
