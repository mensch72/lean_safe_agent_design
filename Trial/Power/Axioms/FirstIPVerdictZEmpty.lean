import SafeAgents.Power.Axioms.FirstIPRelPar
import Trial.Power.Axioms.FirstIPVerdictZRec

/-!
# Trial: Two claims on individual power on general models are empty: nothing meets their axioms

The axioms (I7-Zr) and (I7-Sr) take any matching of the movers; they do not ask that an own mover
of the modeller is matched with an own mover.  The product record makes a mover own only where it
is own in both components (`HumanModel.par`), so an own mover of one component that is matched with
a believed mover of the other is believed in the product: its events follow the conditioned policy
of its component's record there, and the own policy `π` in the component.  Two components that
differ only in who is own therefore have **the same** parallel evolution with a static component
whose movers are all believed, and either axiom gives them the same individual power.  Their
capabilities differ, so the separable form with `f` and `F` strictly increasing gives them
different powers: the hypotheses of both parts of the claim contradict each other
(`FindingIPZRelEmpty`), on `coverageDomain` and on `coverageRecDomain`.

The instance (namespace `IPZRel`): two players, the human `false` and the robot `true`; one event,
the robot's choice between `true` and `false`, of duration 0; the human has the goal "every state"
and the goal "the choice was `true`".  The own policy chooses `true`, the conditioned policy of
the record `false`.  With the robot own the capabilities at the root are 1 and 1, with the robot
believed 1 and 0.
-/

namespace SafeAgents

/-- **`coverageRecDomain` is closed under the parallel product**, for a matching of the movers
whose map back is also a right inverse, own movers matched with own movers both ways, and event
times of both components.

* `S₁`, `S₂`, `Γ₁`, `Γ₂`, `X₁`, `X₂`: the signatures, the goal labels and the states of the two
  components (implicit)
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: component states are compared
* `W₁`, `H₁`, `π₁`, `W₂`, `H₂`, `π₂`: the two triples (implicit)
* `μ`, `κ`: the matching (implicit)
* `t₁`, `τ₁`, `t₂`, `τ₂`: the times and event times of the two components (implicit)
* `hμ`, `hκ`: `μ` and `κ` are a matching of the movers, and `μ (κ j) = j` for every mover `j`
* `ho`: a mover is own in `H₁` exactly if its match is own in `H₂`
* `he₁`, `he₂`: the event times of the two components (`EventTimes`)
* `h₁`, `h₂`: the two triples are members of `coverageRecDomain`

The result is that the product lies in `coverageRecDomain`. -/
theorem coverageRecDomain_par {S₁ S₂ : GameSig} {Γ₁ Γ₂ X₁ X₂ : Type} [DecidableEq X₁]
    [DecidableEq X₂] {W₁ : WorldModel S₁ X₁ ℝ}
    {H₁ : HumanModel S₁ (GoalSet Γ₁ Γ₁ X₁ ℝ) Γ₁ X₁ ℝ} {π₁ : Profile S₁ ℝ}
    {W₂ : WorldModel S₂ X₂ ℝ} {H₂ : HumanModel S₂ (GoalSet Γ₂ Γ₂ X₂ ℝ) Γ₂ X₂ ℝ}
    {π₂ : Profile S₂ ℝ} {μ : S₁.M → S₂.M} {κ : S₂.M → S₁.M} {t₁ τ₁ : X₁ → ℝ} {t₂ τ₂ : X₂ → ℝ}
    (hμ : GameSig.IsMatching S₁ S₂ μ κ) (hκ : ∀ j, μ (κ j) = j)
    (ho : ∀ i, H₂.own (μ i) = H₁.own i)
    (he₁ : W₁.toEventGameForm.EventTimes t₁ τ₁) (he₂ : W₂.toEventGameForm.EventTimes t₂ τ₂)
    (h₁ : coverageRecDomain W₁ H₁ π₁) (h₂ : coverageRecDomain W₂ H₂ π₂) :
    coverageRecDomain (W₁.par W₂ μ κ t₁ τ₁ t₂ τ₂) (HumanModel.par μ κ H₁ H₂)
      (Profile.par S₁ S₂ κ π₁ π₂) :=
  ⟨coverageDomain_par hμ (fun _ _ _ => hκ _) he₁ he₂ h₁.1 h₂.1,
    HumanModel.par_wf hμ hκ (fun i hi => (ho i).trans hi)
      (fun j hj => by rw [← ho (κ j), hκ j, hj]) h₁.2 h₂.2⟩

namespace IPZRel

/-- the signature of the instance: two players, the human `false` and the robot `true`; one event
type, owned by the robot, with the menu `true`, `false`; one information state.

It has no parameters; the result is the signature. -/
abbrev sig : GameSig where
  M := Bool
  E := Unit
  B := Unit
  A := Bool
  kind := fun _ => Kind.player
  owner := fun _ => true
  menu := fun _ _ => [true, false]

/-- the world model of the robot's choice: at `none` the robot chooses `a` and the state becomes
`some a`, a terminal state; the choice takes no time.

It has no parameters; the result is the world model over ℝ. -/
noncomputable def choice : WorldModel sig (Option Bool) ℝ where
  info := fun _ _ => ()
  pre := fun
    | none => FinDist.pure ((), none)
    | some _ => FinDist.zero
  land := fun _ _ a => FinDist.pure (some a)
  hold := fun _ => WaitLaw.fixed 0
  wp := fun _ _ => true
  rank := fun
    | none => 1
    | some _ => 0
  importance := FinDist.zero

/-- the static world model over the same signature: one state, no draws.

It has no parameters; the result is the world model over ℝ. -/
noncomputable def still : WorldModel sig Unit ℝ where
  info := fun _ _ => ()
  pre := fun _ => FinDist.zero
  land := fun _ _ _ => FinDist.zero
  hold := fun _ => WaitLaw.fixed 0
  wp := fun _ _ => true
  rank := fun _ => 0
  importance := FinDist.zero

/-- the record of the humans: the human `false` is relevant at every state; the goal labels are
Booleans, `true` for "every state" and `false` for the states `good`; the believed players choose
`false`, whatever is conditioned on.

* `X`: the states (implicit)
* `o`: whether the robot is the modeller's own mover (else it is believed)
* `gl`: the list of the goals
* `good`: the set of states of the goal `false`

The result is the record over ℝ; its only field that depends on `o` is `own`. -/
def record {X : Type} (o : Bool) (gl : List Bool) (good : X → Bool) :
    HumanModel sig (GoalSet Bool Bool X ℝ) Bool X ℝ where
  own := fun i => o && i
  relevant := fun _ => [false]
  goals := fun _ => GoalSet.listed gl (fun g x => g || good x) fun _ => 1
  cond := fun _ _ _ _ => FinDist.pure false
  joint := fun _ _ => FinDist.pure false
  weight := fun _ => 1

/-- the own policy of the instance: the action `true`.

It has no parameters; the result is the profile over ℝ. -/
def prof : Profile sig ℝ := fun _ _ => FinDist.pure true

/-- the goal states of the goal `false` of the choice: the choice was `true`.

* `x`: the state

The result is whether `x = some true`. -/
def good (x : Option Bool) : Bool := decide (x = some true)

/-- Every move of the choice goes from `none` to `some a`, for the action `a`.

* `m`: the move (implicit)
* `hm`: `m` is a move of `choice`

The result is `m.src = none ∧ m.dst = some m.a`. -/
theorem choice_isMove {m : Move sig (Option Bool)} (hm : choice.IsMove m) :
    m.src = none ∧ m.dst = some m.a := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hpre, -, hland⟩ := hm
  refine ⟨?_, FinDist.Charges.of_pure hland⟩
  cases src with
  | none => rfl
  | some b =>
    obtain ⟨w, hw, -⟩ := hpre
    simp [choice, FinDist.zero] at hw

/-- The own policy of the instance is a policy.

It has no parameters; the result is `prof.IsPolicy`. -/
theorem prof_isPolicy : prof.IsPolicy where
  onMenu := by
    intro _ _ a _
    cases a <;> simp [sig]
  prob := fun _ _ _ => FinDist.isProb_pure _

/-- The world model of the choice is well formed.

It has no parameters; the result is `choice.WF`. -/
theorem choice_wf : choice.WF where
  form :=
    { pre_nonneg := by
        intro x q hq
        cases x <;> simp [choice, FinDist.pure, FinDist.zero] at hq
        rw [hq]
        norm_num
      pre_mass := by
        intro x
        cases x <;>
          simp [EventGameForm.isTerminal, choice, FinDist.mass, FinDist.pure, FinDist.zero]
      menu_ok := by intro x q _; simp [EventGameForm.menuAt]
      chance_forced := by intro x q _ h; simp at h
      land_prob := fun _ _ _ _ _ => FinDist.isProb_pure _
      rank_lt := by
        intro m hm
        obtain ⟨h1, h2⟩ := choice_isMove hm
        simp [choice, h1, h2]
      hold_wf := fun _ _ => WaitLaw.fixed_wf le_rfl }
  importance_nonneg := by intro p hp; simp [choice, FinDist.zero] at hp

/-- Nothing is charged at the static world model.

* `x`: the state (implicit)
* `p`: the draw (implicit)

The result is `¬ (still.pre x).Charges p`. -/
theorem still_not_charges {x : Unit} {p : Unit × Unit} : ¬ (still.pre x).Charges p := by
  rintro ⟨w, hw, -⟩
  simp [still, FinDist.zero] at hw

/-- The static world model is well formed.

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
  importance_nonneg := by intro p hp; simp [still, FinDist.zero] at hp

/-- The records of the instance satisfy the laws of a record, on every form over the signature.

* `X`: the states (implicit)
* `G`: the event game form
* `o`, `gl`, `good'`: the data of the record

The result is `(record o gl good').WF G GoalSet.toGoalFamily`. -/
theorem record_wf {X : Type} (G : EventGameForm sig X ℝ) (o : Bool) (gl : List Bool)
    (good' : X → Bool) : (record o gl good').WF G GoalSet.toGoalFamily where
  own_player := fun _ _ => rfl
  relevant_nodup := fun _ => List.nodup_singleton _
  relevant_believed := by
    intro _ h hh
    rw [List.mem_singleton.1 hh]
    cases o <;> rfl
  joint_isPolicy :=
    ⟨fun _ _ _ a _ => by cases a <;> simp [EventGameForm.menuAt],
      fun _ _ _ _ _ => FinDist.isProb_pure _⟩
  cond_isPolicy := fun _ _ _ _ _ _ _ =>
    ⟨fun _ _ _ a _ => by cases a <;> simp [EventGameForm.menuAt],
      fun _ _ _ _ _ => FinDist.isProb_pure _⟩

/-- A well-formed world model over the signature, with a record whose list of goals has no
repetitions and contains the goal `true`, is a member of `coverageRecDomain`.

* `X`: the states (implicit)
* `W`: the world model (implicit)
* `hW`: `W` is well formed
* `o`, `gl`, `good'`: the data of the record
* `hn`: the list of the goals has no repetitions
* `ht`: it contains the goal `true`

The result is the membership of `(W, record o gl good', prof)`. -/
theorem mem {X : Type} {W : WorldModel sig X ℝ} (hW : W.WF) (o : Bool) (gl : List Bool)
    (good' : X → Bool) (hn : gl.Nodup) (ht : true ∈ gl) :
    coverageRecDomain W (record o gl good') prof :=
  ⟨⟨hW, prof_isPolicy, fun _ => ⟨gl, hn, fun _ => Iff.rfl⟩, fun _ _ _ => ⟨⟨_, rfl⟩, rfl⟩,
    fun _ _ _ => ⟨true, _, ht, rfl, rfl⟩⟩, record_wf _ o gl good'⟩

/-- The capability of a goal at a state that lies in the goal is 1.

* `X`: the states (implicit)
* `ρ`: the family of rules of the capability
* `W`: the world model
* `o`, `gl`, `good'`: the data of the record
* `h`: the human
* `g`: the goal
* `x`: the state
* `hx`: `x` lies in `g`

The result is that the capability is 1. -/
theorem cap_one {X : Type} (ρ : RuleFamily ℝ) (W : WorldModel sig X ℝ) (o : Bool) (gl : List Bool)
    (good' : X → Bool) (h : Bool) (g : Bool) (x : X) (hx : (g || good' x) = true) :
    (paperGAC ρ).val W (record o gl good') prof h g x = 1 := by
  simp [paperGAC, HumanModel.cap, HumanModel.capability, record, GoalSet.listed,
    EventGameForm.gac, hx]

/-- The state policy under which the choice is evaluated: the action `true` if the robot is own,
the action `false` if it is believed.

* `o`: whether the robot is own
* `gl`: the list of the goals
* `h`: the human
* `g`: the aim

The result is the equality of `HumanModel.aimed` with the constant policy `o`. -/
theorem aimed_eq (o : Bool) (gl : List Bool) (h g : Bool) :
    (record o gl good).aimed choice.toEventGameForm prof h g = fun _ _ => FinDist.pure o := by
  cases o <;> rfl

/-- **The capability of the goal `false` at the root of the choice** is 1 if the robot is own and
0 if it is believed, for the paper's family of rules.

* `dr`: the discount of the robot
* `ω`: the rate of the humans
* `o`: whether the robot is own
* `gl`: the list of the goals
* `h`: the human

The result is that the capability is `if o then 1 else 0`. -/
theorem cap_choice (dr : Discount ℝ) (ω : ℝ) (o : Bool) (gl : List Bool) (h : Bool) :
    (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))).val choice (record o gl good) prof h
      false none = if o then 1 else 0 := by
  have hR : choice.toEventGameForm.RankLaw := choice_wf.form.rank_lt
  have hσ : StatePolicy.OnMenu (fun _ _ => FinDist.pure o : StatePolicy sig (Option Bool) ℝ)
      choice.toEventGameForm := by
    intro _ _ a _
    cases a <;> simp [EventGameForm.menuAt]
  show choice.toEventGameForm.gac _ ((record o gl good).aimed choice.toEventGameForm prof h false)
    (fun x => false || good x) (fun _ => 0) none = _
  rw [aimed_eq, EventGameForm.gac_eq_paper _ hR _ _ hσ _ _ fun _ _ => rfl]
  have hs : ∀ b, choice.toEventGameForm.gac
      (((RuleFamily.paper dr (Discount.ofRate ω)) choice).weight choice.toEventGameForm (some h))
      (fun _ _ => FinDist.pure o) (fun x => false || good x) (fun _ => 0) (some b)
        = if b then 1 else 0 := by
    intro b
    rw [EventGameForm.gac_eq_paper _ hR _ _ hσ _ _ fun _ _ => rfl]
    cases b <;> simp [good, EventGameForm.stepAt, EventGameForm.moveLawAt, EventGameForm.moveLaw,
      choice, FinDist.zero, FinDist.bind, FinDist.map, FinDist.reweight, FinDist.expect,
      EventGameForm.isTerminal]
  have hT : choice.toEventGameForm.isTerminal none = false := rfl
  have hw : ((RuleFamily.paper dr (Discount.ofRate ω)) choice).weight choice.toEventGameForm
      (some h) ⟨none, (), none, o, some o⟩ = 1 := by
    show (WaitLaw.fixed 0 : WaitLaw ℝ).discount ω (expFactor ω) = 1
    rw [WaitLaw.discount_fixed, expFactor_zero]
  have hL : choice.toEventGameForm.moveLaw (fun _ _ => FinDist.pure o) none
      = FinDist.pure ⟨none, (), none, o, some o⟩ := by
    simp [EventGameForm.moveLaw, choice, FinDist.pure, FinDist.bind, FinDist.map]
  rw [EventGameForm.stepAt, EventGameForm.moveLawAt, hL, hT, FinDist.expect_map,
    FinDist.expect_reweight, FinDist.expect_pure, hw]
  simp only [hs]
  simp [good]

/-- **The power of the human at the root of the choice under the separable form**: the inner
function at the capabilities 1 and 1 if the robot is own, 1 and 0 if it is believed.

* `dr`, `ω`: the data of the paper's family of rules (implicit)
* `I`: the individual power (implicit)
* `𝒟`: the domain (implicit)
* `f`, `F`: the inner and the outer function (implicit)
* `hsum`: the sum form of `I` on `𝒟`
* `o`: whether the robot is own
* `hD`: the choice with this record is a member of `𝒟`

The result is `I = F (f 1 + f 1)` for `o = true` and `I = F (f 1 + f 0)` for `o = false`. -/
theorem power_choice {dr : Discount ℝ} {ω : ℝ} {I : IPObject ℝ} {𝒟 : GenDomain ℝ} {f F : ℝ → ℝ}
    (hsum : IPSumFormGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I 𝒟 f F) (o : Bool)
    (hD : 𝒟 choice (record o [true, false] good) prof) :
    I.val choice (record o [true, false] good) prof false none
      = F (f 1 + f (if o then 1 else 0)) := by
  rw [hsum choice (record o [true, false] good) prof false none [true, false] hD (by simp)
    fun _ => Iff.rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [cap_one _ _ _ _ _ _ true none rfl, cap_choice]

/-- Times 0 are times in the states of the choice: its one move takes no time.

It has no parameters; the result is `TimeInState` for the time 0. -/
theorem choice_timeInState :
    choice.toEventGameForm.TimeInState WaitLaw.fixed (fun _ => (0 : ℝ)) :=
  fun _ _ => ⟨fun _ => by rw [sub_self]; rfl, fun _ => rfl⟩

/-- Event times 0 for every world model over the signature.

* `X`: the states (implicit)
* `W`: the world model

The result is `EventTimes` for the times and event times 0. -/
theorem eventTimes {X : Type} (W : WorldModel sig X ℝ) :
    W.toEventGameForm.EventTimes (fun _ => (0 : ℝ)) (fun _ => 0) :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => le_rfl⟩

/-- The choice is decided at once at its root for the goals of every mover, whoever is own.

* `o`: whether the robot is own
* `j`: the mover whose goals are read

The result is `DecidedAtOnceFor` at `none`, with the times and event times 0. -/
theorem choice_decided (o j : Bool) :
    DecidedAtOnceFor choice (record o [true, false] good) j (fun _ => (0 : ℝ)) (fun _ => 0)
      none where
  goals := fun g _ => ⟨fun x => g || good x, rfl,
    { instant := decide_eq_true rfl
      not_terminal := rfl
      lands_terminal := fun m hm _ => by rw [(choice_isMove hm).2]; rfl
      goal_kept := fun h m _ _ => by
        cases g
        · exact absurd h (by simp [good])
        · rfl }⟩
  instant := fun _ _ => rfl

/-- **The product record with the static component first does not see who is own in the choice**:
the static component's robot is believed, so the product's robot is believed.

* `gl₁`, `good₁`: the data of the record of the static component

The result is the equality of the two product records. -/
theorem par_still_choice (gl₁ : List Bool) (good₁ : Unit → Bool) :
    HumanModel.par (S₁ := sig) (S₂ := sig) id id (record false gl₁ good₁)
        (record true [true, false] good)
      = HumanModel.par id id (record false gl₁ good₁) (record false [true, false] good) := rfl

/-- **The product record with the choice first does not see who is own in the choice**.

* `gl₂`, `good₂`: the data of the record of the static component

The result is the equality of the two product records. -/
theorem par_choice_still (gl₂ : List Bool) (good₂ : Unit → Bool) :
    HumanModel.par (S₁ := sig) (S₂ := sig) id id (record true [true, false] good)
        (record false gl₂ good₂)
      = HumanModel.par id id (record false [true, false] good) (record false gl₂ good₂) := by
  unfold HumanModel.par
  congr 1
  funext i
  cases i <;> rfl

end IPZRel

open IPZRel in
/-- **The separable form for the paper's capability excludes (I7-Zr) and (I7-Sr) on every domain
that contains the instance** [proved].

Both axioms take a matching of an own mover with a believed one.  The instance: the static model
`IPZRel.still` with every mover believed, and the robot's choice `IPZRel.choice` in two versions,
the robot own and the robot believed.  The two versions have the same parallel evolution with the
static model (`par_still_choice`, `par_choice_still`), so either axiom gives the human the same
power at their roots; the separable form gives `F (2 f 1)` and `F (f 1)`, and `F` is strictly
increasing on the positive reals.

* `𝒟`: the domain (implicit)
* `dr`: the robot's discount
* `ω`: the rate of the humans (any real number)
* `I`: the individual power on the general layer
* `hs`: the separable form of `I` for the paper's capability on `𝒟`
* `hC`: both versions of the choice are members of `𝒟`
* `hT`: the static model is a member of `𝒟`
* `hP₁`, `hP₂`: the parallel evolutions of the static model and the choice with the robot believed,
  in both orders, are members of `𝒟`

The result is that (I7-Zr) and (I7-Sr) both fail for `I` on `𝒟`. -/
theorem ipzRel_empty_of_mem {𝒟 : GenDomain ℝ} (dr : Discount ℝ) (ω : ℝ) (I : IPObject ℝ)
    (hs : IPSeparableGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I 𝒟)
    (hC : ∀ o, 𝒟 choice (record o [true, false] good) prof)
    (hT : 𝒟 still (record false [true] fun _ => true) prof)
    (hP₁ : 𝒟 (still.par choice id id (fun _ => 0) (fun _ => 0) (fun _ => 0) fun _ => 0)
      (HumanModel.par id id (record false [true] fun _ => true) (record false [true, false] good))
      (Profile.par sig sig id prof prof))
    (hP₂ : 𝒟 (choice.par still id id (fun _ => 0) (fun _ => 0) (fun _ => 0) fun _ => 0)
      (HumanModel.par id id (record false [true, false] good) (record false [true] fun _ => true))
      (Profile.par sig sig id prof prof)) :
    ¬ AxiomI7ZGenRel I 𝒟 ∧ ¬ AxiomI7SGenRel I 𝒟 := by
  obtain ⟨f, F, -, hf, hf0, -, hF, hsum⟩ := hs
  have hf1 : 0 < f 1 := by
    have := hf ⟨le_refl (0 : ℝ), zero_le_one⟩ ⟨zero_le_one, le_refl (1 : ℝ)⟩ zero_lt_one
    rwa [hf0] at this
  -- the two versions of the choice have different powers at the root
  have hne : I.val choice (record true [true, false] good) prof false none
      ≠ I.val choice (record false [true, false] good) prof false none := by
    rw [power_choice hsum true (hC true), power_choice hsum false (hC false)]
    simp only [↓reduceIte, Bool.false_eq_true, hf0, add_zero]
    exact (hF (Set.mem_Ioi.2 hf1) (Set.mem_Ioi.2 (by linarith)) (by linarith)).ne'
  have hμ : GameSig.IsMatching sig sig id id := GameSig.IsMatching.id _
  constructor
  · intro hZ
    have h := fun o (hD : 𝒟 _ _ _) =>
      hZ still (record false [true] fun _ => true) prof choice (record o [true, false] good) prof
        id id (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) false () none hT (hC o) hμ
        (fun _ _ _ => rfl) (fun _ hm => (still_not_charges hm.1).elim) choice_timeInState
        (eventTimes _) (eventTimes _) (choice_decided o _) rfl
        (fun _ hp => (still_not_charges hp).elim) (List.mem_singleton.2 rfl)
        (List.mem_singleton.2 rfl) hD
    have h1 := h true hP₁
    have h2 := h false hP₁
    exact hne (add_left_cancel (h1.symm.trans h2))
  · intro hS'
    have h := fun o (hD : 𝒟 _ _ _) =>
      hS' choice (record o [true, false] good) prof still (record false [true] fun _ => true) prof
        id id (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) false none () (hC o) hT hμ
        (fun _ _ _ => rfl) choice_timeInState (fun _ hm => (still_not_charges hm.1).elim)
        (eventTimes _) (eventTimes _) (fun _ => rfl) rfl (List.mem_singleton.2 rfl)
        (List.mem_singleton.2 rfl) hD
    have h1 := h true (by rw [par_choice_still]; exact hP₂)
    have h2 := h false hP₂
    rw [par_choice_still] at h1
    exact hne (add_right_cancel (h1.symm.trans h2))

open IPZRel in
/-- **The separable form for the paper's capability excludes (I7-Zr) and (I7-Sr)** on the coverage
domain with the laws of the record, hence on every larger domain, the coverage domain included
(`FindingIPZRelEmpty`) [proved], by `ipzRel_empty_of_mem`.

* `dr`: the robot's discount
* `ω`: the rate of the humans (any real number)
* `I`: the individual power on the general layer
* `hs`: the separable form of `I` for the paper's capability on `coverageRecDomain`

The result is that (I7-Zr) and (I7-Sr) both fail for `I` on `coverageRecDomain`. -/
theorem FindingIPZRelRecEmpty (dr : Discount ℝ) (ω : ℝ) (I : IPObject ℝ)
    (hs : IPSeparableGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I
      coverageRecDomain) :
    ¬ AxiomI7ZGenRel I coverageRecDomain ∧ ¬ AxiomI7SGenRel I coverageRecDomain := by
  have hC : ∀ o, coverageRecDomain choice (record o [true, false] good) prof := fun o =>
    mem choice_wf o _ _ (by simp) (by simp)
  have hT : coverageRecDomain still (record false [true] fun _ => true) prof :=
    mem still_wf false _ _ (by simp) (by simp)
  have hμ : GameSig.IsMatching sig sig id id := GameSig.IsMatching.id _
  exact ipzRel_empty_of_mem dr ω I hs hC hT
    (coverageRecDomain_par hμ (fun _ => rfl) (by intro _; rfl) (eventTimes _) (eventTimes _) hT
      (hC false))
    (coverageRecDomain_par hμ (fun _ => rfl) (by intro _; rfl) (eventTimes _) (eventTimes _)
      (hC false) hT)

/-- **The separable form passes to a smaller domain**.

* `C`, `I`: the capability and the individual power (implicit)
* `𝒟`, `𝒟'`: the two domains (implicit)
* `h𝒟`: `𝒟'` is part of `𝒟`
* `h`: the separable form on `𝒟`

The result is the separable form on `𝒟'`. -/
theorem IPSeparableGen.anti {C : GACObject ℝ} {I : IPObject ℝ} {𝒟 𝒟' : GenDomain ℝ}
    (h𝒟 : ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ)
      (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ), 𝒟' W H π → 𝒟 W H π)
    (h : IPSeparableGen C I 𝒟) : IPSeparableGen C I 𝒟' := by
  obtain ⟨f, F, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨f, F, h1, h2, h3, h4, h5, fun W H π i x gl hD => h6 W H π i x gl (h𝒟 W H π hD)⟩

/-- **(I7-Zr) passes to a smaller domain**.

* `I`: the individual power (implicit)
* `𝒟`, `𝒟'`: the two domains (implicit)
* `h𝒟`: `𝒟'` is part of `𝒟`
* `h`: (I7-Zr) on `𝒟`

The result is (I7-Zr) on `𝒟'`. -/
theorem AxiomI7ZGenRel.anti {I : IPObject ℝ} {𝒟 𝒟' : GenDomain ℝ}
    (h𝒟 : ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ)
      (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ), 𝒟' W H π → 𝒟 W H π)
    (h : AxiomI7ZGenRel I 𝒟) : AxiomI7ZGenRel I 𝒟' :=
  fun W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ i x₁ r h₁ h₂ a b c d e e' k l m n o hP =>
    h W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ i x₁ r (h𝒟 _ _ _ h₁) (h𝒟 _ _ _ h₂) a b c d e e' k l m n
      o (h𝒟 _ _ _ hP)

/-- **(I7-Sr) passes to a smaller domain**.

* `I`: the individual power (implicit)
* `𝒟`, `𝒟'`: the two domains (implicit)
* `h𝒟`: `𝒟'` is part of `𝒟`
* `h`: (I7-Sr) on `𝒟`

The result is (I7-Sr) on `𝒟'`. -/
theorem AxiomI7SGenRel.anti {I : IPObject ℝ} {𝒟 𝒟' : GenDomain ℝ}
    (h𝒟 : ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X ℝ)
      (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ) (π : Profile S ℝ), 𝒟' W H π → 𝒟 W H π)
    (h : AxiomI7SGenRel I 𝒟) : AxiomI7SGenRel I 𝒟' :=
  fun W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ i x₁ x₂ h₁ h₂ a b c d e e' k l m n hP =>
    h W₁ H₁ π₁ W₂ H₂ π₂ μ κ t₁ τ₁ t₂ τ₂ i x₁ x₂ (h𝒟 _ _ _ h₁) (h𝒟 _ _ _ h₂) a b c d e e' k l m n
      (h𝒟 _ _ _ hP)

/-- **The separable form for the paper's capability excludes (I7-Zr) and (I7-Sr)** on the coverage
domain [proved], from `FindingIPZRelRecEmpty` on its part `coverageRecDomain`.

* `dr`: the robot's discount
* `ω`: the rate of the humans (any real number)
* `I`: the individual power on the general layer
* `hs`: the separable form of `I` for the paper's capability on `coverageDomain`

The result is that (I7-Zr) and (I7-Sr) both fail for `I` on `coverageDomain`. -/
theorem FindingIPZRelEmpty (dr : Discount ℝ) (ω : ℝ) (I : IPObject ℝ)
    (hs : IPSeparableGen (paperGAC (RuleFamily.paper dr (Discount.ofRate ω))) I coverageDomain) :
    ¬ AxiomI7ZGenRel I coverageDomain ∧ ¬ AxiomI7SGenRel I coverageDomain := by
  have h := FindingIPZRelRecEmpty dr ω I (hs.anti fun _ _ _ hD => hD.1)
  exact ⟨fun hZ => h.1 (hZ.anti fun _ _ _ hD => hD.1), fun hS => h.2 (hS.anti fun _ _ _ hD => hD.1)⟩

/-- **`FirstTheoremIPZRel` holds, emptily** [proved]: its hypotheses contradict each other
(`FindingIPZRelEmpty`), so both parts hold for want of their hypotheses; `AdditiveOuter`, `0 < ω`
and (I6-D) are not used.

It has no parameters; the result is the claim `FirstTheoremIPZRel`. -/
theorem firstTheoremIPZRel : FirstTheoremIPZRel := by
  intro _ I ω dr _
  exact ⟨fun hs hz => ((FindingIPZRelEmpty dr ω I hs).1 hz).elim,
    fun hs hs' _ => ((FindingIPZRelEmpty dr ω I hs).2 hs').elim⟩

/-- **`FirstTheoremIPZRelRec` holds, emptily** [proved], by `FindingIPZRelRecEmpty`: the laws of
the record do not remove the contradiction.

It has no parameters; the result is the claim `FirstTheoremIPZRelRec`. -/
theorem firstTheoremIPZRelRec : FirstTheoremIPZRelRec := by
  intro _ I ω dr _
  exact ⟨fun hs hz => ((FindingIPZRelRecEmpty dr ω I hs).1 hz).elim,
    fun hs hs' _ => ((FindingIPZRelRecEmpty dr ω I hs).2 hs').elim⟩

end SafeAgents
