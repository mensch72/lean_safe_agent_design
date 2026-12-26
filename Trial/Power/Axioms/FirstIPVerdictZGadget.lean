import Trial.Power.Axioms.FirstIPVerdictZFaithful
import Trial.Power.Axioms.FirstIPVerdictZEmpty

/-!
# Trial: The model used in the proof of formula (2) for individual power on general models

One model, with two durations and any profile of probabilities, realises everything that the proof
of `FirstTheoremIPZFaithful` needs (`Trial/Power/Axioms/FirstIPVerdictZProof.lean`).  At `wait`
chance lets the time `d₀` pass and the state becomes `root`; at `root` the human chooses, in the
time `d`, `hit` or `miss`; while it aims at the goal `a` it chooses `hit` with the probability
`p a`.  So the capability of a goal that holds at `hit` only is `p a · e^(−ω d)` at `root` and
`p a · e^(−ω (d₀ + d))` at `wait`.  A static model over the same signature stands beside it.
-/

namespace SafeAgents

namespace IPZGadget

/-- **The states of the gadget**.

The result is the type of the states; its constructors are below. -/
inductive St : Type
  /-- the state where the time `d₀` passes -/
  | wait
  /-- the state where the human chooses -/
  | root
  /-- the terminal state after the choice `true` -/
  | hit
  /-- the terminal state after the choice `false` -/
  | miss
  deriving DecidableEq

/-- the signature of the gadget: the human `false` and chance `true`; an event type of each, with
the menus `true`, `false` of the human and `true` of chance; one information state.

It has no parameters; the result is the signature. -/
abbrev sig : GameSig where
  M := Bool
  E := Bool
  B := Unit
  A := Bool
  kind := fun i => if i then Kind.chance else Kind.player
  owner := fun e => e
  menu := fun e _ => if e then [true] else [true, false]

/-- **The world model of the gadget**: from `wait` to `root` in the time `d₀` by chance, from
`root` to `hit` or `miss` in the time `d` by the choice of the human.

* `d₀`: the duration of the wait
* `d`: the duration of the choice

The result is the world model over ℝ. -/
noncomputable def world (d₀ d : ℝ) : WorldModel sig St ℝ where
  info := fun _ _ => ()
  pre := fun
    | .wait => FinDist.pure (true, .wait)
    | .root => FinDist.pure (false, .root)
    | _ => FinDist.zero
  land := fun _ y a => match y with
    | .wait => FinDist.pure .root
    | _ => FinDist.pure (if a then .hit else .miss)
  hold := fun m => WaitLaw.fixed (match m.src with
    | .wait => d₀
    | _ => d)
  wp := fun _ _ => true
  rank := fun
    | .wait => 2
    | .root => 1
    | _ => 0
  importance := FinDist.zero

/-- the static world model over the signature of the gadget: one state, no draws.

It has no parameters; the result is the world model over ℝ. -/
noncomputable def still : WorldModel sig Unit ℝ where
  info := fun _ _ => ()
  pre := fun _ => FinDist.zero
  land := fun _ _ _ => FinDist.zero
  hold := fun _ => WaitLaw.fixed 0
  wp := fun _ _ => true
  rank := fun _ => 0
  importance := FinDist.zero

/-- **The record of the gadget**: the human is relevant at every state or nowhere; while it aims
at the goal `a` it chooses `true` with the probability `p a`; all other movers are chance, and
nobody is the modeller's own.

* `Γ`, `X`: the goal labels and the states (implicit)
* `rel`: whether the human is relevant
* `gl`: the list of the goals
* `tg`: the target states of each goal
* `p`: the probability of the choice `true` for each aim

The result is the record over ℝ. -/
def record {Γ X : Type} (rel : Bool) (gl : List Γ) (tg : Γ → X → Bool) (p : Γ → ℝ) :
    HumanModel sig (GoalSet Γ Γ X ℝ) Γ X ℝ where
  own := fun _ => false
  relevant := fun _ => if rel then [false] else []
  goals := fun _ => GoalSet.listed gl tg fun _ => 1
  cond := fun _ a e _ => if e then FinDist.pure true else ⟨[(true, p a), (false, 1 - p a)]⟩
  joint := fun _ _ => FinDist.pure true
  weight := fun _ => 1

/-- the own policy of the gadget (read at the events of chance only): the action `true`.

It has no parameters; the result is the profile over ℝ. -/
def prof : Profile sig ℝ := fun _ _ => FinDist.pure true

variable {d₀ d : ℝ} {Γ : Type}

/-- The move of chance from `wait` to `root`.

It has no parameters; the result is the move. -/
def mWait : Move sig St := ⟨.wait, true, .wait, true, .root⟩

/-- The move of the human from `root` with the choice `a`.

* `a`: the choice

The result is the move. -/
def mChoice (a : Bool) : Move sig St := ⟨.root, false, .root, a, if a then .hit else .miss⟩

/-- Every move of the gadget is `mWait` or `mChoice a` for some `a`.

* `d₀`, `d`: the durations (implicit)
* `m`: the move (implicit)
* `hm`: `m` is a move of `world d₀ d`

The result is that alternative. -/
theorem isMove_cases {m : Move sig St} (hm : (world d₀ d).IsMove m) :
    m = mWait ∨ ∃ a, m = mChoice a := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, hmenu, hland⟩ := hm
  cases src with
  | wait =>
    have h := FinDist.Charges.of_pure hpre
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have ha : a = true := by simpa [EventGameForm.menuAt] using hmenu
    have hd : dst = .root := FinDist.Charges.of_pure hland
    subst ha hd
    exact Or.inl rfl
  | root =>
    have h := FinDist.Charges.of_pure hpre
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hd : dst = if a then .hit else .miss := FinDist.Charges.of_pure hland
    subst hd
    exact Or.inr ⟨a, rfl⟩
  | hit =>
    obtain ⟨w, hw, -⟩ := hpre
    simp [world, FinDist.zero] at hw
  | miss =>
    obtain ⟨w, hw, -⟩ := hpre
    simp [world, FinDist.zero] at hw

/-- The gadget is well formed for durations that are not negative.

* `d₀`, `d`: the durations (implicit)
* `h₀`: `0 ≤ d₀`
* `h`: `0 ≤ d`

The result is `(world d₀ d).WF`. -/
theorem world_wf (h₀ : 0 ≤ d₀) (h : 0 ≤ d) : (world d₀ d).WF where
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
        intro x q hq a ha
        rcases q with ⟨e, y⟩
        cases y <;> exact FinDist.isProb_pure _
      rank_lt := by
        intro m hm
        rcases isMove_cases hm with rfl | ⟨a, rfl⟩
        · simp [world, mWait]
        · cases a <;> simp [world, mChoice]
      hold_wf := by
        intro m _
        rcases hs : m.src with _ | _ | _ | _ <;>
          simp only [world, hs] <;> exact WaitLaw.fixed_wf (by assumption) }
  importance_nonneg := by intro q hq; simp [world, FinDist.zero] at hq

/-- The waits of the gadget are fixed durations, hence exact.

* `d₀`, `d`: the durations

The result is `(world d₀ d).ExactWaits`. -/
theorem world_exact (d₀ d : ℝ) : (world d₀ d).toEventGameForm.ExactWaits := by
  intro m _ ps hps q hq
  have h : ps = [WaitPiece.fixed _] := FinDist.Charges.of_pure hps
  subst h
  rw [List.mem_singleton.1 hq]
  trivial

/-- Nothing is charged at the static model.

* `x`: the state (implicit)
* `q`: the draw (implicit)

The result is `¬ (still.pre x).Charges q`. -/
theorem still_not_charges {x : Unit} {q : Bool × Unit} : ¬ (still.pre x).Charges q := by
  rintro ⟨w, hw, -⟩
  simp [still, FinDist.zero] at hw

/-- The static model is well formed.

It has no parameters; the result is `still.WF`. -/
theorem still_wf : still.WF where
  form :=
    { pre_nonneg := by intro x q hq; simp [still, FinDist.zero] at hq
      pre_mass := fun _ => Or.inl rfl
      menu_ok := fun _ _ h => (still_not_charges h).elim
      chance_forced := fun _ _ h => (still_not_charges h).elim
      land_prob := fun _ _ h => (still_not_charges h).elim
      rank_lt := fun _ h => (still_not_charges h.1).elim
      hold_wf := fun _ h => (still_not_charges h.1).elim }
  importance_nonneg := by intro q hq; simp [still, FinDist.zero] at hq

/-- The own policy of the gadget is a policy.

It has no parameters; the result is `prof.IsPolicy`. -/
theorem prof_isPolicy : prof.IsPolicy where
  onMenu := by
    intro e _ a ha
    have : a = true := FinDist.Charges.of_pure ha
    subst this
    cases e <;> simp [sig]
  prob := fun _ _ _ => FinDist.isProb_pure _

/-- The record of the gadget satisfies its laws on every form over the signature, for
probabilities `p a` of the listed goals.

* `Γ`, `X`: the goal labels and the states (implicit)
* `G`: the event game form
* `rel`, `gl`, `tg`, `p`: the data of the record
* `hp`: `p a ∈ [0, 1]` for the listed goals

The result is `(record rel gl tg p).WF G GoalSet.toGoalFamily`. -/
theorem record_wf {X : Type} (G : EventGameForm sig X ℝ) (rel : Bool) (gl : List Γ)
    (tg : Γ → X → Bool) (p : Γ → ℝ) (hp : ∀ a ∈ gl, p a ∈ Set.Icc (0 : ℝ) 1) :
    (record rel gl tg p).WF G GoalSet.toGoalFamily where
  own_player := fun _ h => absurd h Bool.false_ne_true
  relevant_nodup := fun _ => by cases rel <;> simp [record]
  relevant_believed := by
    intro _ h hh
    cases rel
    · simp [record] at hh
    · have : h = false := by simpa [record] using hh
      subst this
      rfl
  joint_isPolicy := by
    refine ⟨fun e _ _ a ha => ?_, fun _ _ _ _ _ => FinDist.isProb_pure _⟩
    have : a = true := FinDist.Charges.of_pure ha
    subst this
    cases e <;> simp [EventGameForm.menuAt]
  cond_isPolicy := by
    intro _ _ _ g hg a ha
    have hag : a = g := List.mem_singleton.1 ha
    have hpa : p a ∈ Set.Icc (0 : ℝ) 1 := hp a (hag ▸ hg)
    refine ⟨fun e he _ b _ => ?_, fun _ q _ hq _ => ?_⟩
    · cases e
      · cases b <;> simp [EventGameForm.menuAt]
      · exact absurd he (by simp [believed, record])
    · rcases q with ⟨_ | _, y⟩
      · refine ⟨fun w hw => ?_, ?_⟩
        · have hw' : w ∈ [(true, p a), (false, 1 - p a)] := hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
          rcases hw' with rfl | rfl
          · exact hpa.1
          · exact sub_nonneg.2 hpa.2
        · show ([(true, p a), (false, 1 - p a)].map Prod.snd).sum = 1
          simp
      · exact absurd hq (by simp [believed, record])

/-- **Membership in `coverageExactDomain`** for a well-formed world model with exact waits over the
signature of the gadget, with the record of the gadget.

* `Γ`, `X`: the goal labels and the states (implicit)
* `W`: the world model (implicit)
* `hW`: it is well formed
* `hE`: its waits are exact
* `rel`, `gl`, `tg`, `p`: the data of the record
* `hn`: the list of the goals has no repetitions
* `hp`: `p a ∈ [0, 1]` for the listed goals
* `hc`: if the human is relevant, every state lies in a listed goal

The result is the membership of `(W, record rel gl tg p, prof)`. -/
theorem mem {X : Type} {W : WorldModel sig X ℝ} (hW : W.WF)
    (hE : W.toEventGameForm.ExactWaits) (rel : Bool) (gl : List Γ) (tg : Γ → X → Bool)
    (p : Γ → ℝ) (hn : gl.Nodup) (hp : ∀ a ∈ gl, p a ∈ Set.Icc (0 : ℝ) 1)
    (hc : rel = true → ∀ x, ∃ g ∈ gl, tg g x = true) :
    coverageExactDomain W (record rel gl tg p) prof := by
  refine ⟨⟨⟨hW, prof_isPolicy, fun _ => ⟨gl, hn, fun _ => Iff.rfl⟩, fun _ _ _ => ⟨⟨_, rfl⟩, rfl⟩,
    fun x h hh => ?_⟩, record_wf _ rel gl tg p hp⟩, hE⟩
  cases rel
  · simp [record] at hh
  · obtain ⟨g, hg, hx⟩ := hc rfl x
    exact ⟨g, tg g, hg, rfl, hx⟩

/-! ### The capabilities -/

/-- The aimed policy of the record of the gadget: chance plays `true`, the human `true` with the
probability `p a`.

* `Γ`, `X`: the goal labels and the states (implicit)
* `G`: the event game form
* `rel`, `gl`, `tg`, `p`: the data of the record
* `h`: the mover
* `a`: the aim

The result is the equality of `HumanModel.aimed` with that state policy. -/
theorem aimed_eq {X : Type} (G : EventGameForm sig X ℝ) (rel : Bool) (gl : List Γ)
    (tg : Γ → X → Bool) (p : Γ → ℝ) (h : Bool) (a : Γ) :
    (record rel gl tg p).aimed G prof h a
      = fun e _ => if e then FinDist.pure true else ⟨[(true, p a), (false, 1 - p a)]⟩ := by
  funext e y
  cases e <;> rfl

/-- The aimed policy of the gadget plays on the menu.

* `d₀`, `d`: the durations
* `q`: the probability of `true`

The result is `OnMenu` of that state policy on `world d₀ d`. -/
theorem pol_onMenu (d₀ d q : ℝ) :
    StatePolicy.OnMenu
      (fun e _ => if e then FinDist.pure true else ⟨[(true, q), (false, 1 - q)]⟩ :
        StatePolicy sig St ℝ) (world d₀ d).toEventGameForm := by
  intro e _ b hb
  cases e
  · cases b <;> simp [EventGameForm.menuAt]
  · have : b = true := FinDist.Charges.of_pure hb
    subst this
    simp [EventGameForm.menuAt]

/-- **The capability at `root`** of a goal that does not contain `root`: the discounted
probability that the choice lands in the goal.

* `Γ`: the goal labels (implicit)
* `d₀`, `d`: the durations (implicit)
* `h₀`, `hd`: they are not negative
* `dr`, `ω`: the discount of the robot and the rate of the humans
* `rel`, `gl`, `tg`, `p`: the data of the record
* `h`: the mover
* `a`: the goal
* `ha`: `a` does not contain `root`

The result is `C = e^(−ω d) (p a · 1[hit ∈ a] + (1 − p a) · 1[miss ∈ a])`. -/
theorem cap_root (h₀ : 0 ≤ d₀) (hd : 0 ≤ d) (dr : Discount ℝ) (ω : ℝ) (rel : Bool) (gl : List Γ)
    (tg : Γ → St → Bool) (p : Γ → ℝ) (h : Bool) (a : Γ) (ha : tg a .root = false) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (world d₀ d) (record rel gl tg p)
        prof h a .root
      = expFactor ω d * (p a * (if tg a .hit then 1 else 0)
          + (1 - p a) * (if tg a .miss then 1 else 0)) := by
  have hR := (world_wf h₀ hd).form.rank_lt
  have hσ := pol_onMenu d₀ d (p a)
  have e := congrFun (paperGAC_eq_gac dr (Discount.ofRate ω) (world d₀ d) (record rel gl tg p)
    prof h a (tg := tg a) rfl rfl)
  refine (e .root).trans ?_
  rw [aimed_eq, EventGameForm.gac_eq_paper _ hR _ _ hσ _ _ fun _ _ => rfl]
  have hT : (world d₀ d).toEventGameForm.isTerminal .root = false := rfl
  have hw : ∀ b, (world d₀ d).toEventGameForm.weight (Discount.ofRate ω).weight (mChoice b)
      = expFactor ω d := fun b => by
    show (WaitLaw.fixed d : WaitLaw ℝ).discount ω (expFactor ω) = _
    rw [WaitLaw.discount_fixed]
  have hL : (world d₀ d).toEventGameForm.moveLaw
      (fun e _ => if e then FinDist.pure true else ⟨[(true, p a), (false, 1 - p a)]⟩) .root
      = ⟨[(mChoice true, p a), (mChoice false, 1 - p a)]⟩ := by
    simp [EventGameForm.moveLaw, world, FinDist.pure, FinDist.bind, FinDist.map, mChoice]
  have hend : ∀ b : Bool, (world d₀ d).toEventGameForm.gac
      ((world d₀ d).toEventGameForm.weight (Discount.ofRate ω).weight)
      (fun e _ => if e then FinDist.pure true else ⟨[(true, p a), (false, 1 - p a)]⟩) (tg a)
      (fun _ => 0) (if b then .hit else .miss)
        = if tg a (if b then .hit else .miss) then 1 else 0 := by
    intro b
    unfold EventGameForm.gac
    rw [parSG_gacBelow_terminal _ hR _ _ hσ _ _ (by cases b <;> rfl)]
  rw [EventGameForm.stepAt, EventGameForm.moveLawAt, hL, hT, FinDist.expect_map,
    FinDist.expect_reweight]
  have h1 := hend true
  have h2 := hend false
  simp only [↓reduceIte, Bool.false_eq_true] at h1 h2
  simp only [FinDist.expect, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hw, ha,
    Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, smul_eq_mul]
  show p a * (expFactor ω d * _) + (1 - p a) * (expFactor ω d * _) = _
  simp only [mChoice, ↓reduceIte, Bool.false_eq_true, h1, h2]
  ring

/-- **The capability at `wait`** of a goal that does not contain `wait`: the discounted capability
at `root`.

* `Γ`: the goal labels (implicit)
* `d₀`, `d`: the durations (implicit)
* `h₀`, `hd`: they are not negative
* `dr`, `ω`: the discount of the robot and the rate of the humans
* `rel`, `gl`, `tg`, `p`: the data of the record
* `h`: the mover
* `a`: the goal
* `ha`: `a` does not contain `wait`

The result is `C(wait) = e^(−ω d₀) C(root)`. -/
theorem cap_wait (h₀ : 0 ≤ d₀) (hd : 0 ≤ d) (dr : Discount ℝ) (ω : ℝ) (rel : Bool) (gl : List Γ)
    (tg : Γ → St → Bool) (p : Γ → ℝ) (h : Bool) (a : Γ) (ha : tg a .wait = false) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (world d₀ d) (record rel gl tg p)
        prof h a .wait
      = expFactor ω d₀ * (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val (world d₀ d)
          (record rel gl tg p) prof h a .root := by
  have hR := (world_wf h₀ hd).form.rank_lt
  have hσ := pol_onMenu d₀ d (p a)
  have e := congrFun (paperGAC_eq_gac dr (Discount.ofRate ω) (world d₀ d) (record rel gl tg p)
    prof h a (tg := tg a) rfl rfl)
  refine (e .wait).trans (Eq.trans ?_ (congrArg (expFactor ω d₀ * ·) (e .root)).symm)
  rw [aimed_eq, EventGameForm.gac_eq_paper (x := St.wait) _ hR _ _ hσ _ _ fun _ _ => rfl]
  have hT : (world d₀ d).toEventGameForm.isTerminal .wait = false := rfl
  have hw : (world d₀ d).toEventGameForm.weight (Discount.ofRate ω).weight mWait
      = expFactor ω d₀ := by
    show (WaitLaw.fixed d₀ : WaitLaw ℝ).discount ω (expFactor ω) = _
    rw [WaitLaw.discount_fixed]
  have hL : (world d₀ d).toEventGameForm.moveLaw
      (fun e _ => if e then FinDist.pure true else ⟨[(true, p a), (false, 1 - p a)]⟩) .wait
      = FinDist.pure mWait := by
    simp [EventGameForm.moveLaw, world, FinDist.pure, FinDist.bind, FinDist.map, mWait]
  rw [EventGameForm.stepAt, EventGameForm.moveLawAt, hL, hT, FinDist.expect_map,
    FinDist.expect_reweight, FinDist.expect_pure, hw]
  simp only [ha, Bool.false_eq_true, ↓reduceIte, zero_add, smul_eq_mul]
  rfl

/-- The capability of a goal at a state that lies in it is 1.

* `Γ`, `X`: the goal labels and the states (implicit)
* `ρ`: the family of rules of the capability
* `W`: the world model
* `rel`, `gl`, `tg`, `p`: the data of the record
* `h`: the mover
* `a`: the goal
* `x`: the state
* `hx`: `x` lies in `a`

The result is that the capability is 1. -/
theorem cap_one {X : Type} (ρ : RuleFamily ℝ) (W : WorldModel sig X ℝ) (rel : Bool)
    (gl : List Γ) (tg : Γ → X → Bool) (p : Γ → ℝ) (h : Bool) (a : Γ) (x : X)
    (hx : tg a x = true) : (paperGAC ρ).val W (record rel gl tg p) prof h a x = 1 := by
  simp [paperGAC, HumanModel.cap, HumanModel.capability, record, GoalSet.listed,
    EventGameForm.gac, hx]

/-! ### Times, waits and the decided root -/

/-- the time at the states of the gadget without a first wait: 0 at `wait` and `root`, `d` at the
end.

* `d`: the duration of the choice
* The second argument is the state, by cases.

The result is the time. -/
def time (d : ℝ) : St → ℝ
  | .wait => 0
  | .root => 0
  | _ => d

/-- the event time at the pre-event states of the gadget without a first wait: `d` for the choice,
0 for chance.

* `d`: the duration of the choice
* The second argument is the pre-event state, by cases.

The result is the event time. -/
def eventTime (d : ℝ) : St → ℝ
  | .root => d
  | _ => 0

/-- The time is in the states of the gadget without a first wait.

* `d`: the duration of the choice

The result is `TimeInState` for `time d`. -/
theorem timeInState (d : ℝ) :
    (world 0 d).toEventGameForm.TimeInState WaitLaw.fixed (time d) := by
  intro m hm
  rcases isMove_cases hm with rfl | ⟨a, rfl⟩
  · exact ⟨fun _ => by simp [world, mWait, time], fun h => absurd h (by simp [world])⟩
  · refine ⟨fun _ => ?_, fun h => absurd h (by simp [world])⟩
    cases a <;> simp [world, mChoice, time]

/-- The event times of the gadget without a first wait.

* `d`: the duration of the choice (implicit)
* `hd`: `0 ≤ d`

The result is `EventTimes` for `time d` and `eventTime d`. -/
theorem eventTimes (hd : 0 ≤ d) :
    (world 0 d).toEventGameForm.EventTimes (time d) (eventTime d) where
  land_time := by
    intro m hm _
    rcases isMove_cases hm with rfl | ⟨a, rfl⟩
    · rfl
    · cases a <;> rfl
  keep := fun m _ h => absurd h (by simp [world])
  not_past := by
    intro x q hq
    cases x with
    | wait =>
      have h : q = (true, .wait) := FinDist.Charges.of_pure hq
      subst h
      exact le_rfl
    | root =>
      have h : q = (false, .root) := FinDist.Charges.of_pure hq
      subst h
      exact hd
    | hit =>
      obtain ⟨w, hw, -⟩ := hq
      simp [world, FinDist.zero] at hw
    | miss =>
      obtain ⟨w, hw, -⟩ := hq
      simp [world, FinDist.zero] at hw

/-- **With a choice of duration 0 the gadget is decided at once at `root`**, for goals that keep:
a goal that contains `root` contains `hit` and `miss`.

* `Γ`: the goal labels (implicit)
* `rel`, `gl`, `tg`, `p`: the data of the record
* `h`: the mover
* `hk`: every listed goal that contains `root` contains `hit` and `miss`

The result is `DecidedAtOnceFor` at `root`. -/
theorem decided (rel : Bool) (gl : List Γ) (tg : Γ → St → Bool) (p : Γ → ℝ) (h : Bool)
    (hk : ∀ g ∈ gl, tg g .root = true → tg g .hit = true ∧ tg g .miss = true) :
    DecidedAtOnceFor (world 0 0) (record rel gl tg p) h (time 0) (eventTime 0) .root where
  goals := fun g hg => ⟨tg g, rfl,
    { instant := decide_eq_true rfl
      not_terminal := rfl
      lands_terminal := by
        intro m hm hs
        rcases isMove_cases hm with rfl | ⟨a, rfl⟩
        · exact absurd hs (by simp [mWait])
        · cases a <;> rfl
      goal_kept := by
        intro hr m hm hs
        rcases isMove_cases hm with rfl | ⟨a, rfl⟩
        · exact absurd hs (by simp [mWait])
        · cases a
          · exact (hk g hg hr).2
          · exact (hk g hg hr).1 }⟩
  instant := by
    intro q hq
    have h : q = (false, .root) := FinDist.Charges.of_pure hq
    subst h
    rfl

/-- **`wait` waits the time `d₀` and then moves to `root`**, under nobody's influence.

* `d₀`, `d`: the durations

The result is `WaitsThen` for `wait`, `root` and `d₀`. -/
theorem waitsThen (d₀ d : ℝ) : (world d₀ d).toEventGameForm.WaitsThen .wait .root d₀ where
  not_terminal := rfl
  chance := by
    intro q hq
    have h : q = (true, .wait) := FinDist.Charges.of_pure hq
    subst h
    rfl
  lands := by
    intro m hm hs
    rcases isMove_cases hm with rfl | ⟨a, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · exact absurd hs (by simp [mChoice])

end IPZGadget

end SafeAgents
