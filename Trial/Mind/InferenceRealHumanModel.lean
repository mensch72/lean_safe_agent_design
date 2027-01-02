import Trial.Mind.InferenceRealHuman
import Trial.Power.Data

/-!
# A goal-conditioned expected-free-energy behaviour as a human model

`efeHumanModel` puts the sophisticated soft rule of `InferenceRealHuman` into the record read by
the power metrics.  The counted player follows `efeGoalPolicy` for the current goal, the other
believed players keep the supplied joint profile, and the modeller's own movers remain open.
`efeHumanModel_wf` proves the record's laws, `efeHumanModel_uncorrelated` and
`efeHumanModel_uncorrelatedAtDraws` prove its independence properties, `efeHumanModel_aimed_eq`
identifies the aimed policy at the counted player's moves with the original expected-free-energy
profile, and `efeHumanModel_aimed_isPolicy` proves its legality for every listed goal.
-/

namespace SafeAgents

open EventGameForm

variable {S : GameSig} {X K D Ω Γ : Type}

namespace InfoPolicy

/-- **lifting a profile as a joint policy, for every waiting-law type**.

The arguments are those of `InfoPolicy.liftInfo_ofProfile`, with `D` explicit.  At an event type
whose owner belongs to `grp`, the lifted joint policy is the profile at the owner's information
state.
-/
theorem liftInfo_ofProfile_anyD (G : EventGameForm S X K D) {grp : S.M → Bool}
    (π : Profile S K) {e : S.E} (he : grp (S.owner e) = true) (y : X) :
    G.liftInfo grp (ofProfile π) e y = π e (G.infoAt e y) := by
  simp [EventGameForm.liftInfo, EventGameForm.infoTuple, ofProfile, he, EventGameForm.infoAt]

/-- **a policy profile is a policy on every group, for every waiting-law type**.

The arguments are those of `InfoPolicy.ofProfile_isPolicyOn`, with `D` explicit.  The result is
`IsPolicyOn` of the joint policy obtained from `π`.
-/
theorem ofProfile_isPolicyOn_anyD [Semiring K] [PartialOrder K] (G : EventGameForm S X K D)
    (grp : S.M → Bool) {π : Profile S K} (hπ : π.IsPolicy) : (ofProfile π).IsPolicyOn G grp := by
  refine ⟨fun e he y a ha => ?_, fun x p _ hg hne => ?_⟩
  · rw [liftInfo_ofProfile_anyD G π he] at ha
    exact hπ.onMenu e _ a ha
  · rw [liftInfo_ofProfile_anyD G π hg]
    exact hπ.prob p.1 _ hne

end InfoPolicy

namespace Mind

/-- **The human record of a goal-conditioned expected-free-energy behaviour**.

* `G`, `σ`, `see`, `U`, `r`: the form, full state policy, sensor, updating rule and counted player
* `pref`, `β`, `n`, `b`: the goal preferences, precision, horizon and memory of the soft rule
* `own`: the modeller's own movers, whose policy stays open
* `base`: the joint profile kept by the other believed players and used when no goal is conditioned
* `goals`, `target`: the listed reach goals and their target sets

The result is a `HumanModel` whose conditioned profile replaces only `r`'s part of `base` by
`efeGoalPolicy`; all goal volumes and the counted player's weight are one.
-/
noncomputable def efeHumanModel (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ)
    (see : Sensor S X Ω) (U : UpdateRule S X ℝ D Ω) (r : S.M) (pref : Γ → Ω → ℝ)
    (β : ℝ) (n : ℕ) (b : FinDist ℝ X) (own : S.M → Bool) (base : Profile S ℝ)
    (goals : List Γ) (target : Γ → X → Bool) : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ where
  own := own
  relevant := fun _ => [r]
  goals := fun _ => GoalSet.listed goals target fun _ => 1
  cond := fun _ g => InfoPolicy.ofProfile (base.update r (efeGoalPolicy G σ see U r pref β n b g))
  joint := InfoPolicy.ofProfile base
  weight := fun _ => 1

/-- **the expected-free-energy human record satisfies its laws**.

* `hown`: every modeller-owned mover is a player
* `hr`, `hro`: the counted player `r` is a player and is not modeller-owned
* `hbase`: the supplied joint profile is a policy

The other arguments are those of `efeHumanModel`.  The result is `HumanModel.WF` at `G`, with goal
sets read as goal families.
-/
theorem efeHumanModel_wf (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ)
    (see : Sensor S X Ω) (U : UpdateRule S X ℝ D Ω) (r : S.M) (pref : Γ → Ω → ℝ)
    (β : ℝ) (n : ℕ) (b : FinDist ℝ X) (own : S.M → Bool) (base : Profile S ℝ)
    (goals : List Γ) (target : Γ → X → Bool)
    (hown : ∀ i, own i = true → S.kind i = Kind.player) (hr : S.kind r = Kind.player)
    (hro : own r = false) (hbase : base.IsPolicy) :
    (efeHumanModel G σ see U r pref β n b own base goals target).WF G GoalSet.toGoalFamily where
  own_player := by
    intro i hi
    exact hown i (by simpa [efeHumanModel] using hi)
  relevant_nodup := by
    intro x
    simp [efeHumanModel]
  relevant_believed := by
    intro x h hx
    have hh : h = r := by simpa [efeHumanModel] using hx
    subst h
    simp [HumanModel.believed, believed, hr, hro, efeHumanModel]
  joint_isPolicy := InfoPolicy.ofProfile_isPolicyOn_anyD G _ hbase
  cond_isPolicy := by
    intro x h hx g _ a ha
    have hh : h = r := by simpa [efeHumanModel] using hx
    subst h
    have ha' : a = g := by simpa [efeHumanModel, GoalSet.listed] using ha
    subst a
    apply InfoPolicy.ofProfile_isPolicyOn_anyD G _
    exact hbase.update ((efeGoalPolicy_isPolicy G σ see U r pref β n b g).isPolicyFor r)

/-- **the expected-free-energy human record is uncorrelated**: every joint policy reads each
mover's own information state.  The arguments are those of `efeHumanModel`; no policy hypothesis is
needed for this representation fact.
-/
theorem efeHumanModel_uncorrelated (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ)
    (see : Sensor S X Ω) (U : UpdateRule S X ℝ D Ω) (r : S.M) (pref : Γ → Ω → ℝ)
    (β : ℝ) (n : ℕ) (b : FinDist ℝ X) (own : S.M → Bool) (base : Profile S ℝ)
    (goals : List Γ) (target : Γ → X → Bool) :
    (efeHumanModel G σ see U r pref β n b own base goals target).Uncorrelated := by
  refine ⟨InfoPolicy.ofProfile_uncorrelated base _, fun h a => ?_⟩
  exact InfoPolicy.ofProfile_uncorrelated _ _

/-- **the aimed policy at the counted player's moves is the expected-free-energy profile**.

* `hr`, `hro`: the counted player is a believed player
* `π`: the profile of the modeller's own movers
* `g`: the current goal
* `he`: the event type `e` is owned by `r`

The other arguments are those of `efeHumanModel`.  At the pre-event state `y`, the aimed state
policy is `efeGoalPolicy` at `e` and the owner's information state.
-/
theorem efeHumanModel_aimed_eq (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ)
    (see : Sensor S X Ω) (U : UpdateRule S X ℝ D Ω) (r : S.M) (pref : Γ → Ω → ℝ)
    (β : ℝ) (n : ℕ) (b : FinDist ℝ X) (own : S.M → Bool) (base : Profile S ℝ)
    (goals : List Γ) (target : Γ → X → Bool) (π : Profile S ℝ) (g : Γ)
    (hr : S.kind r = Kind.player) (hro : own r = false) {e : S.E} (he : S.owner e = r) (y : X) :
    (efeHumanModel G σ see U r pref β n b own base goals target).aimed G π r g e y =
      efeGoalPolicy G σ see U r pref β n b g e (G.infoAt e y) := by
  have hb : believed S own (S.owner e) = true := by simp [believed, he, hr, hro]
  simp only [HumanModel.aimed, efeHumanModel, EventGameForm.closeWith, hb, ↓reduceIte]
  rw [InfoPolicy.liftInfo_ofProfile_anyD G _ hb y]
  simp [Profile.update, he]

/-- **uncorrelatedness at the draws of the form**, from `efeHumanModel_uncorrelated`.
The arguments are those of `efeHumanModel`.
-/
theorem efeHumanModel_uncorrelatedAtDraws (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ)
    (see : Sensor S X Ω) (U : UpdateRule S X ℝ D Ω) (r : S.M) (pref : Γ → Ω → ℝ)
    (β : ℝ) (n : ℕ) (b : FinDist ℝ X) (own : S.M → Bool) (base : Profile S ℝ)
    (goals : List Γ) (target : Γ → X → Bool) :
    (efeHumanModel G σ see U r pref β n b own base goals target).UncorrelatedAtDraws G
      GoalSet.toGoalFamily :=
  HumanModel.uncorrelatedAtDraws_of_uncorrelated
    (efeHumanModel_uncorrelated G σ see U r pref β n b own base goals target) G GoalSet.toGoalFamily

/-- **the aimed behaviour of every listed goal is a policy at the draws**.

The hypotheses are those of `efeHumanModel_wf`, together with `hπ` for the modeller's own profile
and `hg` for membership of `g` in the listed goals.  The result is `IsPolicyAtDraws` of the aimed
state policy at every state `x`.
-/
theorem efeHumanModel_aimed_isPolicy (G : EventGameForm S X ℝ D) (σ : StatePolicy S X ℝ)
    (see : Sensor S X Ω) (U : UpdateRule S X ℝ D Ω) (r : S.M) (pref : Γ → Ω → ℝ)
    (β : ℝ) (n : ℕ) (b : FinDist ℝ X) (own : S.M → Bool) (base : Profile S ℝ)
    (goals : List Γ) (target : Γ → X → Bool)
    (hown : ∀ i, own i = true → S.kind i = Kind.player) (hr : S.kind r = Kind.player)
    (hro : own r = false) (hbase : base.IsPolicy) (π : Profile S ℝ) (hπ : π.IsPolicy)
    (g : Γ) (hg : g ∈ goals) (x : X) :
    ((efeHumanModel G σ see U r pref β n b own base goals target).aimed G π r g).IsPolicyAtDraws G :=
  HumanModel.aimed_isPolicy
    (efeHumanModel_wf G σ see U r pref β n b own base goals target hown hr hro hbase) hπ
    (x := x) (h := r) (by simp [efeHumanModel]) (g := g)
    (by simp [efeHumanModel, GoalSet.listed, hg]) (a := g) (by simp [efeHumanModel, GoalSet.listed])

end Mind
end SafeAgents
