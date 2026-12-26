import Trial.Power.PolicyModelRoundSwitch

/-!
# The data of the switching basis on the Round domain (trial; plan task 3.6, ruling 74 (c))

The switching basis of a model `M` of the Round domain, on its form `M.toGame`.
`Trial/Power/PolicyModelRoundSwitchRounds.lean` reads its recursion round by round;
`Trial/Power/PolicyModelRoundSwitchValues.lean` compares its values with those of
`RoundModel.withSwitch M p`.

* `RoundModel.withSwitch_wf`: `RoundModel.withSwitch M p` obeys the laws of the Round domain.
* `RoundModel.powerData`: the data for `ρ = 1`.  The component of a human and a goal is the paper's
  capability at the start of a round (1 in the goal); the per-state term of the aggregate enters
  at the starts of rounds; a round is discounted once, at the landing by chance.
* `RoundModel.robotPlays`: the robot follows a policy of the states of the model.
* `RoundModel.switchingValue`: the value of `switchStaged` on this data, with the change drawn once
  per round with probability `p` (`SwitchWeights.ofStay`, `roundStay`).
* `RoundModel.switchValue_perTime`: this is the change with a rate per unit of time
  (`SwitchWeights.perTime`, rulings 69 (d) and 75) for `p = 1 - sw.factor 1`: a round takes one
  unit of time, its sub-moves take none.
-/

namespace SafeAgents

open EventGameForm

variable {n : ℕ} {St Ar Ah Γ K : Type}

/-! ### The model with the flag -/

/-- **The model with the flag obeys the laws of the Round domain** when the model does and the
probability of the change lies between 0 and 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels, the scalars
* `[Ring K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is a linearly ordered ring
* `M`, `hM`: the model of the Round domain and its laws
* `p`, `h0`, `h1`: the probability of the change per round, with its bounds

The result is `(M.withSwitch p).WF`. -/
theorem RoundModel.withSwitch_wf [Ring K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : RoundModel n St Ar Ah Γ K} (hM : M.WF) {p : K} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (M.withSwitch p).WF where
  form :=
    { robotMenu_ok := fun s => hM.form.robotMenu_ok s.1
      humanMenu_ok := fun s => hM.form.humanMenu_ok s.1
      trans_prob := fun s hs ar har as has => by
        refine (hM.form.trans_prob s.1 hs ar har as has).bind fun s' _ _ => ?_
        cases s.2 with
        | true => exact FinDist.isProb_pure _
        | false =>
          refine ⟨fun q hq => ?_, ?_⟩
          · rcases List.mem_pair.1 hq with rfl | rfl
            exacts [h0, sub_nonneg.2 h1]
          · show p + (1 - p + 0) = 1
            rw [add_zero, add_sub_cancel]
      rank_lt := fun s hs ar har as has s' h => by
        obtain ⟨s'', h', h''⟩ := FinDist.Charges.of_bind h
        have : s'.1 = s'' := by
          revert h''
          cases s.2 with
          | true => exact fun h'' => congrArg Prod.fst (FinDist.Charges.of_pure h'')
          | false =>
            rintro ⟨w, hw, -⟩
            rcases List.mem_pair.1 hw with hw | hw <;> exact congrArg (fun q => q.1.1) hw
        show M.rank s'.1 < M.rank s.1
        rw [this]
        exact hM.form.rank_lt s.1 hs ar har as has s'' h' }
  goals_nodup := hM.goals_nodup
  cond_joint h g hg s := hM.cond_joint h g hg s.1
  joint_joint s := hM.joint_joint s.1
  coverage h s := hM.coverage h s.1

/-- The switching behaviour is a policy of the model with the flag.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel.withSwitch_wf`
* `[Ring K]`, `[PartialOrder K]`: the scalars form a ring with an order
* `M`: the model of the Round domain
* `πr`, `α`, `hr`, `hα`: the planned policy and the alternative, policies on the robot's menu
* `p`: the probability of the change per round

The result is that `RoundModel.switchPolicy πr α` is a policy on the menu of `M.withSwitch p`. -/
theorem RoundModel.switchPolicy_isPolicy [Ring K] [PartialOrder K]
    {M : RoundModel n St Ar Ah Γ K} {πr α : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr)
    (hα : IsPolicy M.robotMenu α) (p : K) :
    IsPolicy (M.withSwitch p).robotMenu (RoundModel.switchPolicy πr α) := by
  rintro ⟨s, b⟩
  cases b
  exacts [hr s, hα s]

/-! ### The data -/

/-- The weights of a change that, **given the move, is independent of the discounting**: the
component goes on unchanged with `stayP * J.κ` and changed with `(1 - stayP) * J.κ`.

* `S`, `X`, `K`, `Γ`: the signature, states, scalars and aims
* `[Ring K]`: the scalars form a ring
* `J`: the data of the joint recursion
* `stayP`: the probability of no change during a move

The result is the pair of weights. -/
def SwitchWeights.ofStay {S : GameSig} {X Γ : Type} [Ring K] (J : JointData S X K Γ)
    (stayP : S.E → X → S.A → X → K) : SwitchWeights S X K Γ where
  stay g m := stayP m.e m.y m.a m.dst * J.κ g m
  leave g m := (1 - stayP m.e m.y m.a m.dst) * J.κ g m

variable [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- Whether the component of an aim **goes on after a move**: not after the first move of a round
that starts in the goal, which counts 1.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels, the scalars
* `[Zero K]`, `[One K]`: the two values
* `M`: the model of the Round domain
* `i`: the aim, a human and a goal
* `m`: the move

The result is 0 if `m` starts a round in the goal, and 1 otherwise. -/
def RoundModel.missed [Zero K] [One K] (M : RoundModel n St Ar Ah Γ K) (i : Fin n × Γ)
    (m : Move M.sig (RoundState St Ar Ah)) : K :=
  match m.src with
  | .round s => if M.target i.2 s then 0 else 1
  | _ => 1

/-- The **believed behaviour of the humans** under a joint law, as a policy of the states of the
form: each human moves by the law of its action given the actions before it in the round.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel.missed`
* `[Field K]`, `[DecidableEq K]`: for the conditional laws
* `M`: the model of the Round domain
* `ν`: the joint law of the humans' actions at each state

The result is a policy of the states; it is empty at the robot's move. -/
def RoundModel.believed [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K)
    (ν : St → FinDist K (List Ah)) : StatePolicy M.sig (RoundState St Ar Ah) K := fun e y =>
  match e, y with
  | .human k, .mid s _ as => (FinDist.condNext (ν s) as (M.humanMenu k s)).map RoundAct.h
  | .chance, _ => FinDist.pure .go
  | _, _ => FinDist.zero

/-- The **data of the joint recursion of a model of the Round domain**, for `ρ = 1`.  The aims are
the pairs of a human and a goal.  The component of `(h, g)` at the start of a round is the paper's
capability `C_h^g`: 1 if the state is in the goal, else the discounted value of the round.  The
aggregate has the term `F s c` at the start of a round at `s`, with `c` the components there, and
no term within a round.  Both are discounted once per round, at the landing by chance.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel.missed`
* `[Field K]`, `[DecidableEq K]`: for the conditional laws
* `M`: the model of the Round domain
* `γh`, `γr`: the discount factors per round of the humans and of the robot
* `F`: the per-state term of the aggregate, from the state and the components

The result is the data on the form `M.toGame`; the robot is the AI player. -/
def RoundModel.powerData [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K) (γh γr : K)
    (F : St → (Fin n × Γ → K) → K) : JointData M.sig (RoundState St Ar Ah) K (Fin n × Γ) where
  ai i := decide (i = RoundMover.robot)
  cm i m := match m.src with
    | .round s => if M.target i.2 s then 1 else 0
    | _ => 0
  κ i m := (if m.e = .chance then γh else 1) * M.missed i m
  cont i x := if M.target i.2 x.base then 1 else 0
  σ i := M.believed (M.cond i.1 i.2)
  F x c := match x with
    | .round s => F s c
    | _ => 0
  κ₀ m := if m.e = .chance then γr else 1
  σ₀ := M.believed M.joint

/-- The policy model of a **robot that follows a policy of the states** of the model.  It reads no
value.  At the moves of the others, where no policy model acts, it is uniform on the menu.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel.missed`
* `[Field K]`: weights can be divided
* `M`: the model of the Round domain
* `π`: the robot's policy
* `V`: the values of the actions

The result is a policy model on the form `M.toGame`. -/
def RoundModel.robotPlays [Field K] (M : RoundModel n St Ar Ah Γ K) (π : St → FinDist K Ar)
    {V : Type} : PolicyModel M.sig (RoundState St Ar Ah) K V := fun e y _ =>
  match e, y with
  | .robot, .round s => (π s).map RoundAct.r
  | e, y => uniformTie (M.toGame.menuAt e y)

/-- The **value of the switching basis on a model of the Round domain**, with the change drawn
once per round, at the landing by chance, with probability `p`.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel.missed`
* `[Field K]`, `[DecidableEq K]`: for the conditional laws
* `M`: the model of the Round domain
* `p`: the probability of the change per round
* `γh`, `γr`, `F`: the discount factors and the per-state term, as in `RoundModel.powerData`
* `planned`, `alt`: for each aim, the policy models before and after the change
* `path`: the policy model that generates the path law

The result gives, for each state of the form, the components (flag, human, goal) and the
aggregate. -/
def RoundModel.switchingValue [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K)
    (p γh γr : K) (F : St → (Fin n × Γ → K) → K)
    (planned alt : Fin n × Γ → PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K))
    (path : PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K)) :
    RoundState St Ar Ah → (Bool × (Fin n × Γ) → K) × K :=
  switchValue M.toGame (M.powerData γh γr F) (.ofStay (M.powerData γh γr F) (roundStay p))
    planned alt path

/-- **A change with a rate per unit of time is a change drawn once per round** (rulings 69 (d) and
75): a round takes one unit of time and its sub-moves none, so the probability per round is
`p = 1 - sw.factor 1`.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `γr`, `F`: as in `RoundModel.switchingValue`
* `[Field K]`, `[DecidableEq K]`: for the conditional laws
* `dh`: the humans' discount rate with its factor function
* `sw`: the rate of the change per unit of time with its factor function
* `planned`, `alt`, `path`: the policy models

The result is the equality of the two values, with the humans' factor `dh.factor 1` per round. -/
theorem RoundModel.switchValue_perTime [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K)
    (dh sw : Discount K) (γr : K) (F : St → (Fin n × Γ → K) → K)
    (planned alt : Fin n × Γ → PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K))
    (path : PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K)) :
    switchValue M.toGame (M.powerData (dh.factor 1) γr F)
        (.perTime M.toGame (fun _ => dh) sw M.missed) planned alt path
      = M.switchingValue (1 - sw.factor 1) (dh.factor 1) γr F planned alt path := by
  have h0 : ∀ d : Discount K, d.weight WaitLaw.none = 1 := switchStay_none
  have h1 : ∀ d : Discount K, d.weight (WaitLaw.fixed 1) = d.factor 1 := fun d => by
    simp [Discount.weight, WaitLaw.discount, WaitLaw.weightOf, WaitLaw.fixed, FinDist.expect,
      FinDist.pure, WaitPiece.discount]
  have hb : (dh.both sw).factor 1 = dh.factor 1 * sw.factor 1 := rfl
  have hs : ∀ (i : Fin n × Γ) (m : Move M.sig (RoundState St Ar Ah)),
      (dh.both sw).weight (M.toGame.hold m) * M.missed i m
          = roundStay (1 - sw.factor 1) m.e m.y m.a m.dst
            * ((if m.e = .chance then dh.factor 1 else 1) * M.missed i m) ∧
        (dh.weight (M.toGame.hold m) - (dh.both sw).weight (M.toGame.hold m)) * M.missed i m
          = (1 - roundStay (1 - sw.factor 1) m.e m.y m.a m.dst)
            * ((if m.e = .chance then dh.factor 1 else 1) * M.missed i m) := by
    intro i m
    have hh : M.toGame.hold m
      = if m.e = RoundMover.chance then WaitLaw.fixed 1 else WaitLaw.none := rfl
    by_cases hc : m.e = RoundMover.chance
    · simp only [hh, roundStay, hc, ↓reduceIte, h1, hb]
      constructor <;> ring
    · simp only [hh, roundStay, hc, ↓reduceIte, h0]
      constructor <;> ring
  have hw : SwitchWeights.perTime M.toGame (fun _ : Fin n × Γ => dh) sw M.missed
      = .ofStay (M.powerData (dh.factor 1) γr F) (roundStay (1 - sw.factor 1)) := by
    show (⟨_, _⟩ : SwitchWeights M.sig (RoundState St Ar Ah) K (Fin n × Γ)) = ⟨_, _⟩
    rw [SwitchWeights.mk.injEq]
    exact ⟨funext fun i => funext fun m => (hs i m).1, funext fun i => funext fun m => (hs i m).2⟩
  unfold RoundModel.switchingValue
  rw [hw]

/-! ### The laws of the policy models -/

/-- The believed behaviour is on the menu.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel.missed`
* `[Field K]`, `[DecidableEq K]`: for the conditional laws
* `M`: the model of the Round domain
* `ν`: the joint law of the humans' actions at each state

The result is `(M.believed ν).OnMenu M.toGame`. -/
theorem RoundModel.believed_onMenu [Field K] [DecidableEq K] (M : RoundModel n St Ar Ah Γ K)
    (ν : St → FinDist K (List Ah)) : (M.believed ν).OnMenu M.toGame := by
  intro e y a ha
  rcases e with _ | k | _
  · obtain ⟨w, hw, -⟩ := ha
    exact absurd hw List.not_mem_nil
  · rcases y with s' | ⟨s', ar, as⟩
    · obtain ⟨w, hw, -⟩ := ha
      exact absurd hw List.not_mem_nil
    · obtain ⟨ah, hah, rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map_of_mem (FinDist.condNext_charges_mem hah)
  · rw [FinDist.Charges.of_pure ha]
    exact List.mem_singleton.2 rfl

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A robot that follows a policy on its menu obeys the laws of a policy model.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: equality in `St` can be decided;
  equality in `Ar` can be decided; equality in `Ah` can be decided
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: as in `RoundModel.missed`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `M`: the model of the Round domain
* `π`: the robot's policy
* `hπ`: it is a policy on the robot's menu
* `V`: the values of the actions

The result is `(M.robotPlays π).IsModel M.toGame`. -/
theorem RoundModel.robotPlays_isModel (M : RoundModel n St Ar Ah Γ K) {π : St → FinDist K Ar}
    (hπ : IsPolicy M.robotMenu π) {V : Type} : (M.robotPlays π (V := V)).IsModel M.toGame where
  onMenu e y q a h := by
    unfold RoundModel.robotPlays at h
    split at h
    · obtain ⟨ar, har, rfl⟩ := FinDist.charges_map_iff.1 h
      exact List.mem_map_of_mem ((hπ _).1 ar har)
    · exact uniformTie_isTie.onList _ _ h
  reads _ _ _ _ _ := rfl
  prob x d _ hne q := by
    rcases d with ⟨_ | k | _, s | ⟨s, ar, as⟩⟩
    · refine ((hπ s).2 fun h => hne ?_).map _
      show (M.robotMenu s).map RoundAct.r = []
      rw [h]; rfl
    all_goals exact uniformTie_isTie.prob _ hne

end SafeAgents
