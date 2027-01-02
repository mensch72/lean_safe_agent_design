import SafeAgents.Levels.BracketLike

/-!
# Likelihood optima on information states

`EventGameForm.coarseGamma` and `EventGameForm.coarseMu` optimise state by state.  This file
states what happens when the open movers instead use `InfoPolicy`: the state-wise guaranteed
likelihood is a lower bound, hiding the minimising group raises the minimax cap, and hiding the
maximising group lowers it.  If the open movers' joint information separates states, the usual
state-policy optima are attained by information policies and the two notions agree.

The finite example at the end has one prior chance node and two hidden decision states.  Every
legal information policy has value `1/2` there, while the state-wise minimum is `0` and the
state-wise maximum is `1`.  Thus both one-sided bounds can be strict and both are attained.
-/

namespace SafeAgents

open EventGameForm (Staged)

variable {S : GameSig} {X K D : Type}

/-- **The open movers jointly separate states**: their information determines the state.  This is
a sufficient condition for every state policy to be an information policy on the open group. -/
def EventGameForm.InfoSeparates (G : EventGameForm S X K D) (grp : S.M → Bool) : Prop :=
  ∀ y y', (∀ i, grp i = true → G.info i y = G.info i y') → y = y'

/-- A state policy reads only the open group's information when that information separates states. -/
theorem EventGameForm.readsInfo_of_infoSeparates {G : EventGameForm S X K D} {grp : S.M → Bool}
    (h : G.InfoSeparates grp) (σ : StatePolicy S X K) : σ.ReadsInfo G grp := by
  intro e _ y y' hy
  rw [h y y' hy]

/-- **Write a state-policy update as an information-policy update**.  If the updated policy reads
the group's information, `StatePolicy.readsInfo_iff` supplies the required `InfoPolicy`; away from
the group both updates retain the base policy. -/
theorem EventGameForm.updateGroup_eq_liftInfo_of_readsInfo {G : EventGameForm S X K D}
    {σ ρ : StatePolicy S X K} {grp : S.M → Bool} (hρ : ρ.ReadsInfo G grp) :
    ∃ τ : InfoPolicy S K, σ.updateGroup grp ρ = σ.updateGroup grp (G.liftInfo grp τ) := by
  obtain ⟨τ, hτ⟩ := (StatePolicy.readsInfo_iff G grp ρ).1 hρ
  refine ⟨τ, ?_⟩
  funext e y
  simp only [StatePolicy.updateGroup]
  split_ifs with he
  · exact congrFun (hτ e he) y
  · rfl

/-- Updating an empty group leaves the policy unchanged. -/
theorem StatePolicy.updateGroup_none {S : GameSig} {X K : Type} (σ τ : StatePolicy S X K) :
    σ.updateGroup (fun _ => false) τ = σ := by
  funext e
  simp [StatePolicy.updateGroup]

/-- **The value under an information policy**.  The base policy `σ` is changed only on `grp`; no
state-wise minimum or maximum remains in this closed value. -/
def EventGameForm.infoValue [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (bd : X → K) (grp : S.M → Bool) (τ : InfoPolicy S K)
    (R : StepReading S X K) : X → K :=
  G.optValue (σ.updateGroup grp (G.liftInfo grp τ)) bd (fun _ => false) (fun _ => false) R

/-- **Values attainable by information policies for the guaranteed likelihood**.  Legality is
required of the whole updated state policy, not just of the new information policy. -/
def EventGameForm.infoGammaValues [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (bad : X → Bool) (who : S.M → Bool) (R : StepReading S X K)
    (x : X) : Set K :=
  {c | ∃ τ : InfoPolicy S K, (σ.updateGroup who (G.liftInfo who τ)).IsPolicyAtDraws G ∧
    c = G.infoValue σ (fun x => if bad x then 1 else 0) who τ R x}

/-- **The state-wise guaranteed likelihood is a lower bound for every information policy**.
No `OneSource` hypothesis is needed: this direction compares a fixed policy with the state-wise
minimum and follows from `optValue_le_policy`. -/
theorem EventGameForm.coarseGamma_le_infoValue [Semiring K] [LinearOrder K] [IsOrderedRing K]
    [WaitWF D] {G : EventGameForm S X K D} {σ : StatePolicy S X K}
    (hG : G.WF) (hσ : σ.OnMenu G) {R : StepReading S X K} (hm : G.ReadsLE R R)
    (hR : G.StepsReadBelow R) (bad : X → Bool) (who : S.M → Bool) (τ : InfoPolicy S K)
    (hτ : (σ.updateGroup who (G.liftInfo who τ)).IsPolicyAtDraws G) (x : X) :
    G.coarseGamma σ bad who R x ≤ G.infoValue σ (fun x => if bad x then 1 else 0) who τ R x := by
  unfold EventGameForm.coarseGamma EventGameForm.infoValue
  exact optValue_le_policy (fun x => if bad x then 1 else 0) who hG hσ hm hR _ hτ x

/-- The state-wise guaranteed likelihood is a lower bound of all information-policy values. -/
theorem EventGameForm.coarseGamma_isLowerBound_infoValues [Semiring K] [LinearOrder K]
    [IsOrderedRing K] [WaitWF D] {G : EventGameForm S X K D} {σ : StatePolicy S X K}
    (hG : G.WF) (hσ : σ.OnMenu G) {R : StepReading S X K} (hm : G.ReadsLE R R)
    (hR : G.StepsReadBelow R) (bad : X → Bool) (who : S.M → Bool) (x : X) :
    G.coarseGamma σ bad who R x ∈ lowerBounds (G.infoGammaValues σ bad who R x) := by
  rintro c ⟨τ, hτ, rfl⟩
  exact G.coarseGamma_le_infoValue hG hσ hm hR bad who τ hτ x

/-- **A state policy attaining the guaranteed likelihood at every state**.  This is the global
form of the attainment hidden in `isLeast_coarseGamma`; having one policy for all states is what
lets the next theorem restrict it to an information policy. -/
theorem EventGameForm.exists_infoValue_eq_coarseGamma_state [Semiring K] [LinearOrder K]
    [IsOrderedRing K] [WaitWF D] {G : EventGameForm S X K D} {σ : StatePolicy S X K}
    (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G) {R : StepReading S X K}
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool) (who : S.M → Bool) :
    ∃ ρ : StatePolicy S X K, (σ.updateGroup who ρ).IsPolicyAtDraws G ∧
      ∀ x, G.optValue (σ.updateGroup who ρ) (fun x => if bad x then 1 else 0)
        (fun _ => false) (fun _ => false) R x = G.coarseGamma σ bad who R x := by
  obtain ⟨ρ, -, hρ, hle, -⟩ := optValue_saddle (fun x => if bad x then (1 : K) else 0)
    who (fun _ => false) hG hone hσ hm hR
  have hnone : ∀ α β : StatePolicy S X K, α.updateGroup (fun _ => false) β = α := by
    intro α β
    funext e
    simp [StatePolicy.updateGroup]
  have hρ' : (σ.updateGroup who ρ).IsPolicyAtDraws G := by
    rw [hnone] at hρ
    exact hρ
  refine ⟨ρ, hρ', fun x => le_antisymm ?_ ?_⟩
  · have h := hle ρ (by rw [hnone]; exact hρ') x
    rw [hnone] at h
    exact h
  · exact optValue_le_policy (fun x => if bad x then (1 : K) else 0) who
      hG hσ.onMenu hm hR ρ hρ' x

/-- **Full information gives the same guaranteed likelihood on information states**.  The global
state-policy optimum reads the separating information, hence is the lift of an `InfoPolicy`. -/
theorem EventGameForm.isLeast_coarseGamma_infoValues [Semiring K] [LinearOrder K]
    [IsOrderedRing K] [WaitWF D] {G : EventGameForm S X K D} {σ : StatePolicy S X K}
    (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G) {R : StepReading S X K}
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool) {who : S.M → Bool}
    (hsep : G.InfoSeparates who) (x : X) :
    IsLeast (G.infoGammaValues σ bad who R x) (G.coarseGamma σ bad who R x) := by
  obtain ⟨ρ, hρ, hEq⟩ := G.exists_infoValue_eq_coarseGamma_state hG hone hσ hm hR bad who
  obtain ⟨τ, hτ⟩ := G.updateGroup_eq_liftInfo_of_readsInfo
    (G.readsInfo_of_infoSeparates hsep ρ)
  refine ⟨?_, G.coarseGamma_isLowerBound_infoValues hG hσ.onMenu hm hR bad who x⟩
  refine ⟨τ, ?_, ?_⟩
  · rw [← hτ]
    exact hρ
  · unfold EventGameForm.infoValue
    rw [← hτ]
    exact (hEq x).symm

/-- **The closed value after two policy updates**, with no state-wise optimum left. -/
def EventGameForm.muValue [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ α τ : StatePolicy S X K) (bd : X → K) (group others : S.M → Bool)
    (R : StepReading S X K) : X → K :=
  G.optValue ((σ.updateGroup group α).updateGroup others τ) bd (fun _ => false) (fun _ => false) R

/-- **A cap against every state policy of the others**. -/
def EventGameForm.IsMuCap [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (bd : X → K) (group others : S.M → Bool)
    (R : StepReading S X K) (x : X) (α : StatePolicy S X K) (c : K) : Prop :=
  (σ.updateGroup group α).IsPolicyAtDraws G ∧
    ∀ τ : StatePolicy S X K, ((σ.updateGroup group α).updateGroup others τ).IsPolicyAtDraws G →
      G.muValue σ α τ bd group others R x ≤ c

/-- **A cap against every information policy of the others**. -/
def EventGameForm.IsInfoMuCap [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (bd : X → K) (group others : S.M → Bool)
    (R : StepReading S X K) (x : X) (α : StatePolicy S X K) (c : K) : Prop :=
  (σ.updateGroup group α).IsPolicyAtDraws G ∧
    ∀ τ : InfoPolicy S K,
      ((σ.updateGroup group α).updateGroup others (G.liftInfo others τ)).IsPolicyAtDraws G →
        G.muValue σ α (G.liftInfo others τ) bd group others R x ≤ c

/-- Caps when the minimising group uses information policies and the maximisers use all state
policies. -/
def EventGameForm.infoGroupMuCaps [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (bad : X → Bool) (group others : S.M → Bool)
    (R : StepReading S X K) (x : X) : Set K :=
  {c | ∃ α : InfoPolicy S K, G.IsMuCap σ (fun x => if bad x then 1 else 0) group others R x
    (G.liftInfo group α) c}

/-- Caps when the minimising group uses a state policy and the maximisers use information
policies. -/
def EventGameForm.infoOthersMuCaps [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (bad : X → Bool) (group others : S.M → Bool)
    (R : StepReading S X K) (x : X) : Set K :=
  {c | ∃ α : StatePolicy S X K, G.IsInfoMuCap σ (fun x => if bad x then 1 else 0) group others R x
    α c}

/-- Caps when both sides use information policies. -/
def EventGameForm.infoMuCaps [Semiring K] [LinearOrder K] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (bad : X → Bool) (group others : S.M → Bool)
    (R : StepReading S X K) (x : X) : Set K :=
  {c | ∃ α : InfoPolicy S K, G.IsInfoMuCap σ (fun x => if bad x then 1 else 0) group others R x
    (G.liftInfo group α) c}

/-- **Hiding the minimisers raises every cap**: a cap against all state policies of the others is
also a cap in the original state-policy game. -/
theorem EventGameForm.coarseMu_le_of_mem_infoGroupMuCaps [Semiring K] [LinearOrder K]
    [IsOrderedRing K] [WaitWF D] {G : EventGameForm S X K D} {σ : StatePolicy S X K}
    (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G) {R : StepReading S X K}
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool) (group others : S.M → Bool)
    (x : X) {c : K} (hc : c ∈ G.infoGroupMuCaps σ bad group others R x) :
    G.coarseMu σ bad group others R x ≤ c := by
  rcases hc with ⟨α, hcap⟩
  apply (isLeast_coarseMu hG hone hσ hm hR bad group others x).2
  exact ⟨G.liftInfo group α, hcap.1, fun τ hτ => hcap.2 τ hτ⟩

/-- **Hiding the maximisers lowers the cap**: the original state-policy minimax value remains a
cap when only information policies of the maximisers are considered. -/
theorem EventGameForm.coarseMu_mem_infoOthersMuCaps [Semiring K] [LinearOrder K]
    [IsOrderedRing K] [WaitWF D] {G : EventGameForm S X K D} {σ : StatePolicy S X K}
    (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G) {R : StepReading S X K}
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool) (group others : S.M → Bool)
    (x : X) :
    G.coarseMu σ bad group others R x ∈ G.infoOthersMuCaps σ bad group others R x := by
  rcases (isLeast_coarseMu hG hone hσ hm hR bad group others x).1 with ⟨α, hα, hcap⟩
  refine ⟨α, hα, ?_⟩
  intro τ hτ
  exact hcap (G.liftInfo others τ) hτ

/-- Any least cap with hidden maximisers is at most the state-policy minimax value. -/
theorem EventGameForm.isLeast_infoOthersMuCaps_le [Semiring K] [LinearOrder K]
    [IsOrderedRing K] [WaitWF D] {G : EventGameForm S X K D} {σ : StatePolicy S X K}
    (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G) {R : StepReading S X K}
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool) (group others : S.M → Bool)
    (x : X) {c : K} (hc : IsLeast (G.infoOthersMuCaps σ bad group others R x) c) :
    c ≤ G.coarseMu σ bad group others R x :=
  hc.2 (G.coarseMu_mem_infoOthersMuCaps hG hone hσ hm hR bad group others x)

/-- **With separating information on both sides, the information-policy minimax cap is exactly
the state-policy value**.  The two conversions use `InfoSeparates` only on the side whose policy
is being rewritten. -/
theorem EventGameForm.isLeast_coarseMu_infoCaps [Semiring K] [LinearOrder K]
    [IsOrderedRing K] [WaitWF D] {G : EventGameForm S X K D} {σ : StatePolicy S X K}
    (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G) {R : StepReading S X K}
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (bad : X → Bool)
    {group others : S.M → Bool} (hgroup : G.InfoSeparates group)
    (hothers : G.InfoSeparates others) (x : X) :
    IsLeast (G.infoMuCaps σ bad group others R x) (G.coarseMu σ bad group others R x) := by
  have hstate := isLeast_coarseMu hG hone hσ hm hR bad group others x
  constructor
  · rcases hstate.1 with ⟨α, hα, hcap⟩
    obtain ⟨αi, hαi⟩ := G.updateGroup_eq_liftInfo_of_readsInfo
      (G.readsInfo_of_infoSeparates hgroup α)
    refine ⟨αi, ?_⟩
    constructor
    · rw [← hαi]
      exact hα
    · intro τ hτ
      unfold EventGameForm.muValue
      rw [← hαi] at hτ ⊢
      exact hcap (G.liftInfo others τ) hτ
  · rintro c ⟨αi, hcap⟩
    apply hstate.2
    refine ⟨G.liftInfo group αi, hcap.1, ?_⟩
    intro τ hτ
    obtain ⟨τi, hτi⟩ := G.updateGroup_eq_liftInfo_of_readsInfo
      (σ := σ.updateGroup group (G.liftInfo group αi))
      (G.readsInfo_of_infoSeparates hothers τ)
    rw [hτi]
    apply hcap.2 τi
    rwa [← hτi]

/-! ## A finite strict-gap example -/

namespace HiddenInfo

/-- The prior chance node, two hidden decision states, and the two terminal outcomes. -/
inductive St
  | root
  | left
  | right
  | bad
  | good
  deriving DecidableEq, Repr

/-- The five states, enumerated for the well-formedness checker. -/
instance : Enum St :=
  ⟨[.root, .left, .right, .bad, .good], fun x => by cases x <;> decide, by decide⟩

/-- A finite enumeration for kernel decision of the finite predicates. -/
instance : Fintype St :=
  Fintype.ofList [.root, .left, .right, .bad, .good] (fun x => by cases x <;> decide)

/-- `false` is the chance mover and event, `true` the deciding mover and event.  The chance menu
has one action; the decision menu has two. -/
abbrev sig : GameSig where
  M := Bool
  E := Bool
  B := Unit
  A := Bool
  kind e := if e then .player else .chance
  owner e := e
  menu e _ := if e then [false, true] else [true]

/-- At the root chance chooses `left` or `right` with probability `1/2`.  At `left`, action
`false` is good and `true` bad; at `right` the roles reverse.  All information maps are constant. -/
def form : EventGameForm sig St ℚ where
  info _ _ := ()
  pre x := match x with
    | .root => ⟨[((false, .left), 1 / 2), ((false, .right), 1 / 2)]⟩
    | .left => FinDist.pure (true, .left)
    | .right => FinDist.pure (true, .right)
    | _ => FinDist.zero
  land e y a := match e, y, a with
    | false, _, _ => FinDist.pure y
    | true, .left, false => FinDist.pure .good
    | true, .left, true => FinDist.pure .bad
    | true, .right, false => FinDist.pure .bad
    | true, .right, true => FinDist.pure .good
    | true, _, _ => FinDist.zero
  hold _ := WaitLaw.fixed 1
  wp e _ := e
  rank x := match x with
    | .root => 2
    | .left | .right => 1
    | _ => 0

/-- The terminal outcome indicator. -/
def bad (x : St) : Bool := decide (x = .bad)

/-- Only the deciding mover is open; the prior chance mover is not. -/
def player : Bool → Bool := id

/-- No open mover. -/
def nobody : Bool → Bool := fun _ => false

/-- The base policy takes the sole chance action and action `true` at a decision. -/
def base : StatePolicy sig St ℚ := fun _ _ => FinDist.pure true

/-- The model's own steps, with unit weight and factor and zero contribution. -/
def R : StepReading sig St ℚ := form.ownRead (fun _ => 1) (fun _ => 0) (fun _ => 1)

/-- The finite form is well formed. -/
theorem form_wf : form.WF := form.wfB_iff.1 (by decide +kernel)

/-- The base policy is legal at every draw. -/
theorem base_policy : base.IsPolicyAtDraws form := by
  constructor
  · intro e y a ha
    rw [FinDist.Charges.of_pure ha]
    cases e
    · change (true : Bool) ∈ ([true] : List Bool)
      simp
    · change (true : Bool) ∈ ([false, true] : List Bool)
      simp
  · intro x p hp hne
    exact FinDist.isProb_pure _

/-- The two draws charged at the root. -/
theorem root_draws {p : sig.E × St} (hp : (form.pre .root).Charges p) :
    p = (false, .left) ∨ p = (false, .right) := by
  rw [← FinDist.mem_support_iff] at hp
  norm_num [form, FinDist.support] at hp
  exact hp

/-- The only draw charged at `left`. -/
theorem left_draw {p : sig.E × St} (hp : (form.pre .left).Charges p) :
    p = (true, .left) :=
  FinDist.Charges.of_pure hp

/-- The only draw charged at `right`. -/
theorem right_draw {p : sig.E × St} (hp : (form.pre .right).Charges p) :
    p = (true, .right) :=
  FinDist.Charges.of_pure hp

/-- No draw is charged at `bad`. -/
theorem bad_noDraw {p : sig.E × St} : ¬ (form.pre .bad).Charges p := by
  simp [form, FinDist.Charges, FinDist.zero]

/-- No draw is charged at `good`. -/
theorem good_noDraw {p : sig.E × St} : ¬ (form.pre .good).Charges p := by
  simp [form, FinDist.Charges, FinDist.zero]

/-- Every draw has at most one source state. -/
theorem form_oneSource : form.OneSource := by
  intro x x' p hx hx'
  cases x <;> cases x'
  · rfl
  · have h := left_draw hx'
    rcases root_draws hx with hp | hp <;> rw [hp] at h <;> cases h
  · have h := right_draw hx'
    rcases root_draws hx with hp | hp <;> rw [hp] at h <;> cases h
  · exact (bad_noDraw hx').elim
  · exact (good_noDraw hx').elim
  · have h := left_draw hx
    rcases root_draws hx' with hp | hp <;> rw [hp] at h <;> cases h
  · rfl
  · have h := left_draw hx
    rw [h] at hx'
    have h' := right_draw hx'
    cases h'
  · exact (bad_noDraw hx').elim
  · exact (good_noDraw hx').elim
  · have h := right_draw hx
    rcases root_draws hx' with hp | hp <;> rw [hp] at h <;> cases h
  · have h := right_draw hx
    rw [h] at hx'
    have h' := left_draw hx'
    cases h'
  · rfl
  · exact (bad_noDraw hx').elim
  · exact (good_noDraw hx').elim
  · exact (bad_noDraw hx).elim
  · exact (bad_noDraw hx).elim
  · exact (bad_noDraw hx).elim
  · rfl
  · exact (good_noDraw hx').elim
  · exact (good_noDraw hx).elim
  · exact (good_noDraw hx).elim
  · exact (good_noDraw hx).elim
  · exact (good_noDraw hx).elim
  · rfl

/-- The own-step reading is monotone. -/
theorem R_readsLE : form.ReadsLE R R :=
  form.readsLE_own form_wf (fun _ => by norm_num) (fun _ => 0) (fun _ => by norm_num)

/-- The own-step reading reads only lower-rank states. -/
theorem R_stepsReadBelow : form.StepsReadBelow R :=
  form.stepsReadBelow_own form_wf.rank_lt _ _ _

/-- The state-wise guaranteed likelihood. -/
def γ (x : St) : ℚ := form.coarseGamma base bad player R x

/-- The state-wise minimax likelihood. -/
def μ (group others : Bool → Bool) (x : St) : ℚ := form.coarseMu base bad group others R x

/-- **The state-wise values**: hidden minimisation gives `0` at the root, hidden maximisation
gives `1`, and the minimising minimax value is the same `0`. -/
theorem state_values : γ .root = 0 ∧ γ .left = 0 ∧ γ .right = 0 ∧
    μ nobody player .root = 1 ∧ μ player nobody .root = 0 := by
  decide +kernel

/-- A pure information policy. -/
def pureInfo (a : Bool) : InfoPolicy sig ℚ := fun _ _ => FinDist.pure a

/-- The base policy with the deciding mover replaced by an information policy. -/
def closedPolicy (τ : InfoPolicy sig ℚ) : StatePolicy sig St ℚ :=
  base.updateGroup player (form.liftInfo player τ)

/-- The terminal likelihood values. -/
def boundary (x : St) : ℚ := if bad x then 1 else 0

/-- The closed value under an information policy, with no state-wise optimum. -/
def V (τ : InfoPolicy sig ℚ) : St → ℚ :=
  form.optValue (closedPolicy τ) boundary nobody nobody R

/-- The decision distribution at `left`; hidden information makes it the same at `right`. -/
def d (τ : InfoPolicy sig ℚ) : FinDist ℚ Bool := closedPolicy τ true .left

/-- The chance move is unchanged by the information policy. -/
theorem closedPolicy_chance (τ : InfoPolicy sig ℚ) (y : St) :
    closedPolicy τ false y = FinDist.pure true :=
  rfl

/-- The decision move is the information policy evaluated at the information tuple. -/
theorem closedPolicy_decision (τ : InfoPolicy sig ℚ) (y : St) :
    closedPolicy τ true y = τ true (form.infoTuple player y) :=
  rfl

/-- All states have the same information tuple for the deciding mover. -/
theorem infoTuple_eq (y y' : St) : form.infoTuple player y = form.infoTuple player y' := by
  funext i
  cases i <;> rfl

/-- The decision distribution is independent of the hidden state. -/
theorem closedPolicy_decision_eq (τ : InfoPolicy sig ℚ) (y y' : St) :
    closedPolicy τ true y = closedPolicy τ true y' := by
  rw [closedPolicy_decision, closedPolicy_decision, infoTuple_eq]

/-- A pure information policy gives a legal closed policy. -/
theorem closedPolicy_pure (a : Bool) : (closedPolicy (pureInfo a)).IsPolicyAtDraws form := by
  constructor
  · intro e y b hb
    cases e
    · change (FinDist.pure true).Charges b at hb
      rw [FinDist.Charges.of_pure hb]
      change (true : Bool) ∈ ([true] : List Bool)
      simp
    · change (FinDist.pure a).Charges b at hb
      rw [FinDist.Charges.of_pure hb]
      change a ∈ ([false, true] : List Bool)
      cases a <;> simp
  · rintro x ⟨e, y⟩ hp hne
    cases e <;> exact FinDist.isProb_pure _

/-- The decision distribution is a probability for every legal closed policy. -/
theorem d_isProb (τ : InfoPolicy sig ℚ) (hτ : (closedPolicy τ).IsPolicyAtDraws form) :
    (d τ).IsProb := by
  apply hτ.prob .left (true, .left)
  · exact FinDist.charges_pure _
  · change ([false, true] : List Bool) ≠ []
    simp

/-- Expectation on `Bool` is the sum of the two weighted terms, including when the weighted list
has repeated points. -/
theorem expect_bool (dist : FinDist ℚ Bool) (f : Bool → ℚ) :
    dist.expect f = dist.weight false * f false + dist.weight true * f true := by
  obtain ⟨l⟩ := dist
  induction l with
  | nil => simp [FinDist.expect, FinDist.weight]
  | cons p l ih =>
    rcases p with ⟨a, w⟩
    cases a <;> simp [FinDist.expect, FinDist.weight] at ih ⊢ <;> rw [ih] <;> ring

/-- The mass on `Bool` is the sum of the two weights. -/
theorem mass_bool (dist : FinDist ℚ Bool) :
    dist.mass = dist.weight false + dist.weight true := by
  rw [FinDist.mass_eq_expect]
  simpa using expect_bool dist (fun _ => (1 : ℚ))

/-- The closed value obeys the staged one-step equation. -/
theorem V_eq_step (τ : InfoPolicy sig ℚ) (hτ : (closedPolicy τ).IsPolicyAtDraws form) (x : St) :
    V τ x = (form.optStaged (closedPolicy τ) boundary nobody nobody R).step x (V τ) :=
  form.optValue_eq nobody nobody hτ.onMenu R_stepsReadBelow x

/-- The closed value at the bad terminal state. -/
theorem V_bad (τ : InfoPolicy sig ℚ) (hτ : (closedPolicy τ).IsPolicyAtDraws form) :
    V τ .bad = 1 := by
  rw [V_eq_step τ hτ]
  simp [EventGameForm.optStaged, Staged.step, Staged.linear, Staged.withChoice, form,
    EventGameForm.isTerminal, boundary, bad, nobody, FinDist.zero, FinDist.expect]

/-- The closed value at the good terminal state. -/
theorem V_good (τ : InfoPolicy sig ℚ) (hτ : (closedPolicy τ).IsPolicyAtDraws form) :
    V τ .good = 0 := by
  rw [V_eq_step τ hτ]
  simp [EventGameForm.optStaged, Staged.step, Staged.linear, Staged.withChoice, form,
    EventGameForm.isTerminal, boundary, bad, nobody, FinDist.zero, FinDist.expect]

/-- At `left`, only action `true` reaches the bad outcome. -/
theorem V_left (τ : InfoPolicy sig ℚ) (hτ : (closedPolicy τ).IsPolicyAtDraws form) :
    V τ .left = (d τ).weight true := by
  rw [V_eq_step τ hτ]
  simp [EventGameForm.optStaged, Staged.step, Staged.linear, Staged.withChoice, form,
    EventGameForm.isTerminal, R, EventGameForm.ownRead, nobody, boundary, bad, FinDist.zero,
    FinDist.expect_pure]
  change (d τ).expect _ = (d τ).weight true
  rw [expect_bool (d τ)]
  simp [d, form, R, EventGameForm.ownRead, V_bad τ hτ, V_good τ hτ,
    FinDist.expect_pure, FinDist.expect, FinDist.pure]

/-- At `right`, only action `false` reaches the bad outcome; its distribution is `d τ` by hidden
information. -/
theorem V_right (τ : InfoPolicy sig ℚ) (hτ : (closedPolicy τ).IsPolicyAtDraws form) :
    V τ .right = (d τ).weight false := by
  rw [V_eq_step τ hτ]
  simp [EventGameForm.optStaged, Staged.step, Staged.linear, Staged.withChoice, form,
    EventGameForm.isTerminal, R, EventGameForm.ownRead, nobody, boundary, bad, FinDist.zero,
    FinDist.expect_pure]
  rw [closedPolicy_decision_eq τ .right .left]
  change (d τ).expect _ = (d τ).weight false
  rw [expect_bool (d τ)]
  simp [d, form, R, EventGameForm.ownRead, V_bad τ hτ, V_good τ hτ,
    FinDist.expect_pure, FinDist.expect, FinDist.pure]

/-- The root averages the two hidden decision values with weight `1/2`. -/
theorem V_root (τ : InfoPolicy sig ℚ) (hτ : (closedPolicy τ).IsPolicyAtDraws form) :
    V τ .root = 1 / 2 * V τ .left + 1 / 2 * V τ .right := by
  rw [V_eq_step τ hτ]
  simp [EventGameForm.optStaged, Staged.step, Staged.linear, Staged.withChoice, form,
    EventGameForm.isTerminal, R, EventGameForm.ownRead, nobody, boundary, bad, FinDist.zero,
    closedPolicy_chance τ, FinDist.expect, FinDist.pure]

/-- **Every legal information policy has value exactly `1/2` at the root.**  The two weights sum
to the mass `1` of the decision distribution. -/
theorem V_root_eq_half (τ : InfoPolicy sig ℚ) (hτ : (closedPolicy τ).IsPolicyAtDraws form) :
    V τ .root = 1 / 2 := by
  rw [V_root τ hτ, V_left τ hτ, V_right τ hτ]
  have hsum := (d_isProb τ hτ).2
  rw [mass_bool] at hsum
  calc
    1 / 2 * (d τ).weight true + 1 / 2 * (d τ).weight false =
        1 / 2 * ((d τ).weight false + (d τ).weight true) := by ring
    _ = 1 / 2 := by rw [hsum]; norm_num

end HiddenInfo

end SafeAgents
