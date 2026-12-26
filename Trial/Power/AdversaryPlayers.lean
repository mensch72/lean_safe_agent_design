import SafeAgents.Power.Axioms.Bases
import SafeAgents.Power.Axioms.PaperGAC

/-!
# The worst case over whom?  Two versions of the adversarial basis (trial; plan task 4.6)

A capability "against the worst behaviour of the AI players" is the least capability over their
policies.  If the model has an ambiguity agent, there are two versions:

* `GACObject.IsAdversarialOf` (the library): the least value over **all profiles**.  The profile
  holds the policies of the modeller's own movers and of the ambiguity agent, so the ambiguity is
  resolved in the worst way as well.
* `GACObject.IsAdversarialOfPlayers` (here): the least value over the profiles **that keep the
  ambiguity agent's part** of the given profile.  The ambiguity stays resolved as that profile says.

Both stand side by side; which of the two a metric uses is part of its definition.

* `valuesKeeping_eq`: without an ambiguity agent they are the same.
* `adversarial_le_players`: the first value is at most the second.
* `adversarial_is_players_at_worst`: the first is the second at the ambiguity agent's worst policy.
* `AdversaryEx.versions_differ`: an example with the values 0 and 1.

**Status**: definitions and theorems for review (plan rule 37); note: `notes/ambiguity.md`.  No
`sorry`.
-/

namespace SafeAgents

variable {K : Type}

/-- two profiles have the same policy of the ambiguity agent.

* `S`, `K`: the signature and the scalars
* `σ`, `π`: the two profiles

The result is the proposition that `σ` and `π` agree at all event types of the ambiguity agent. -/
def Profile.KeepsAmbiguity {S : GameSig} (σ π : Profile S K) : Prop :=
  ∀ e, S.kind (S.owner e) = Kind.ambiguity → σ e = π e

/-- **the values of a capability over the policies that keep the ambiguity agent's part.**

* `S`, `X`, `K`: the signature, the states and the scalars
* `Γ`, `A`: the goal labels and the aims
* `[Semiring K]`, `[PartialOrder K]`: an ordered semiring
* `C`: the object of the goal-attainment capability on the general layer
* `W`: the world model
* `H`: the record of the other players
* `π`: the profile whose ambiguity part is kept
* `h`: the human
* `g`: the goal label
* `x`: the state

The result is the set of the values `C.val W H σ h g x` over the profiles `σ` that are policies and
agree with `π` at the event types of the ambiguity agent. -/
def GACObject.valuesKeeping [Semiring K] [PartialOrder K] (C : GACObject K) {S : GameSig}
    {Γ A X : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ A X K) A X K)
    (π : Profile S K) (h : S.M) (g : Γ) (x : X) : Set K :=
  (fun σ => C.val W H σ h g x) '' {σ : Profile S K | σ.IsPolicy ∧ σ.KeepsAmbiguity π}

/-- **`B` is the adversarial basis of `C` over the players only**: `B` has the rule of `C`, and its
value at a profile is the least value of `C` over the policies that keep the ambiguity agent's part
of this profile.  Compare `GACObject.IsAdversarialOf`, where the ambiguity agent's part is chosen in
the worst way as well.

* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`: an ordered semiring
* `C`: the object of the goal-attainment capability on the general layer
* `B`: the candidate basis object

The result is that proposition. -/
def GACObject.IsAdversarialOfPlayers [Semiring K] [PartialOrder K] (C B : GACObject K) : Prop :=
  (∀ {S : GameSig} {X : Type} (W : WorldModel S X K), B.rule W = C.rule W) ∧
  ∀ {S : GameSig} {Γ A X : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ A X K) A X K)
    (π : Profile S K) (h : S.M) (g : Γ) (x : X) (v : K),
    IsLeast (C.valuesKeeping W H π h g x) v → B.val W H π h g x = v

/-- **such a basis exists**: the greatest lower bound of the values.

* `C`: the object of the goal-attainment capability on the general layer, over ℝ

The result is an object with the rule of `C`. -/
noncomputable def GACObject.adversarialPlayersInf (C : GACObject ℝ) : GACObject ℝ where
  rule := C.rule
  val := fun {_ _ _ _} W H π h g x => sInf (C.valuesKeeping W H π h g x)

/-- the greatest lower bound is an adversarial basis over the players only.

* `C`: the object of the goal-attainment capability on the general layer, over ℝ

The result: `C.IsAdversarialOfPlayers C.adversarialPlayersInf`. -/
theorem GACObject.adversarialPlayersInf_spec (C : GACObject ℝ) :
    C.IsAdversarialOfPlayers C.adversarialPlayersInf :=
  ⟨fun _ => rfl, fun _ _ _ _ _ _ _ hv => hv.csInf_eq⟩

section Relations

variable [Semiring K] [PartialOrder K] {S : GameSig} {Γ A X : Type} (C : GACObject K)
  (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ A X K) A X K) (h : S.M) (g : Γ) (x : X)

/-- **Without an ambiguity agent the two versions are the same**: they take the least element of the
same set.

* `S`, `X`, `K`: the signature, the states and the scalars
* `Γ`, `A`: the goal labels and the aims
* `[Semiring K]`, `[PartialOrder K]`: an ordered semiring
* `C`: the object of the goal-attainment capability on the general layer
* `W`: the world model
* `H`: the record of the other players
* `h`: the human
* `g`: the goal label
* `x`: the state
* `hS`: the hypothesis that no event type belongs to an ambiguity agent
* `π`: the profile

The result is the equation of the two sets of values. -/
theorem valuesKeeping_eq (hS : ∀ e, S.kind (S.owner e) ≠ Kind.ambiguity) (π : Profile S K) :
    C.valuesKeeping W H π h g x =
      (fun σ => C.val W H σ h g x) '' {σ : Profile S K | σ.IsPolicy} := by
  unfold GACObject.valuesKeeping
  congr 1
  ext σ
  exact ⟨fun hσ => hσ.1, fun hσ => ⟨hσ, fun e he => absurd he (hS e)⟩⟩

/-- **The worst case that includes the ambiguity is at most the worst case over the players.**

* `hv`, `hv'`: `IsLeast ((fun σ ↦ C.val W H σ h g x) '' {σ | σ.IsPolicy}) v`; `IsLeast
  (C.valuesKeeping W H π h g x) v'`
* `S`, `X`, `K`: the signature, the states and the scalars
* `Γ`, `A`: the goal labels and the aims
* `[Semiring K]`, `[PartialOrder K]`: an ordered semiring
* `C`: the object of the goal-attainment capability on the general layer
* `W`: the world model
* `H`: the record of the other players
* `h`: the human
* `g`: the goal label
* `x`: the state
* `π`: the profile
* `v`: the least value over all policies, by the hypothesis `hv`
* `v'`: the least value over the policies that keep the ambiguity agent's part of `π`, by the
  hypothesis `hv'`

The result is `v ≤ v'`. -/
theorem adversarial_le_players {π : Profile S K} {v v' : K}
    (hv : IsLeast ((fun σ => C.val W H σ h g x) '' {σ : Profile S K | σ.IsPolicy}) v)
    (hv' : IsLeast (C.valuesKeeping W H π h g x) v') : v ≤ v' := by
  obtain ⟨σ, hσ, h1⟩ := hv'.1
  exact h1 ▸ hv.2 ⟨σ, hσ.1, rfl⟩

/-- **The worst case that includes the ambiguity is the worst case over the players at the ambiguity
agent's worst policy.**

* `hv`: `IsLeast ((fun σ ↦ C.val W H σ h g x) '' {σ | σ.IsPolicy}) v`
* `S`, `X`, `K`: the signature, the states and the scalars
* `Γ`, `A`: the goal labels and the aims
* `[Semiring K]`, `[PartialOrder K]`: an ordered semiring
* `C`: the object of the goal-attainment capability on the general layer
* `W`: the world model
* `H`: the record of the other players
* `h`: the human
* `g`: the goal label
* `x`: the state
* `v`: the least value over all policies, by the hypothesis `hv`

The result: a profile `π` that is a policy and for which `v` is also the least value over the
policies that keep its ambiguity part. -/
theorem adversarial_is_players_at_worst {v : K}
    (hv : IsLeast ((fun σ => C.val W H σ h g x) '' {σ : Profile S K | σ.IsPolicy}) v) :
    ∃ π : Profile S K, π.IsPolicy ∧ IsLeast (C.valuesKeeping W H π h g x) v := by
  obtain ⟨σ, hσ, h1⟩ := hv.1
  refine ⟨σ, hσ, ⟨σ, ⟨hσ, fun _ _ => rfl⟩, h1⟩, ?_⟩
  rintro w ⟨τ, hτ, rfl⟩
  exact hv.2 ⟨τ, hτ.1, rfl⟩

end Relations

/-! ### An example in which the two versions differ -/

namespace AdversaryEx

/-- The movers: a human and the ambiguity agent.  No parameters. -/
inductive Mv : Type
  /-- the human, who has a goal and no move -/
  | human
  /-- the ambiguity agent -/
  | amb
  deriving DecidableEq

/-- The states.  No parameters. -/
inductive St : Type
  /-- before the ambiguity is resolved -/
  | start
  /-- the human's goal is reached -/
  | good
  /-- it is not reached -/
  | bad
  deriving DecidableEq

/-- The signature: one event type, at which the ambiguity agent chooses `true` or `false`.  No
parameters. -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Unit
  B := St
  A := Bool
  kind := fun i => match i with
    | .human => .player
    | .amb => .ambiguity
  owner := fun _ => .amb
  menu := fun _ _ => [true, false]

/-- The world: the ambiguity agent decides whether the goal is reached.  No parameters. -/
def world : WorldModel sig St ℝ where
  info := fun _ x => x
  pre := fun x => match x with
    | .start => FinDist.pure ((), .start)
    | .good => FinDist.zero
    | .bad => FinDist.zero
  land := fun _ _ a => FinDist.pure (if a then .good else .bad)
  hold := fun _ => WaitLaw.none
  wp := fun _ _ => true
  rank := fun x => match x with
    | .start => 1
    | .good => 0
    | .bad => 0
  importance := FinDist.zero

/-- The record: the human wants to reach `good`; nobody else is believed to do anything.  No
parameters. -/
def record : HumanModel sig (GoalSet Unit Unit St ℝ) Unit St ℝ where
  own := fun _ => false
  relevant := fun _ => [.human]
  goals := fun _ => GoalSet.listed [()] (fun _ x => x == .good) fun _ => 1
  cond := fun _ _ _ _ => FinDist.zero
  joint := fun _ _ => FinDist.zero
  weight := fun _ => 1

/-- the profile in which the ambiguity agent makes one choice for sure.

* `b`: the choice; `true` leads to the goal

The result is a profile. -/
def sure (b : Bool) : Profile sig ℝ := fun _ _ => FinDist.pure b

/-- the profile is a policy.

* `b`: the choice

The result is that `sure b` is a policy. -/
theorem sure_isPolicy (b : Bool) : (sure b).IsPolicy where
  onMenu := fun e i a ha => by
    rw [FinDist.Charges.of_pure ha]
    cases b
    · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
    · exact List.mem_cons_self
  prob := fun _ _ _ => FinDist.isProb_pure _

/-- every move lowers the rank.  No parameters. -/
theorem world_rank : world.toEventGameForm.RankLaw := by
  rintro ⟨x, e, y, a, x'⟩ ⟨h1, -, h3⟩
  cases x with
  | start =>
    have h4 : x' = if a then .good else .bad := FinDist.Charges.of_pure h3
    rw [h4]
    cases a <;> exact Nat.zero_lt_one
  | good => obtain ⟨w, hw, -⟩ := h1; exact absurd hw List.not_mem_nil
  | bad => obtain ⟨w, hw, -⟩ := h1; exact absurd hw List.not_mem_nil

/-- **the capability is the probability with which the ambiguity agent chooses the goal.**

* `ρ`: the discount rule family; it does not matter, since no move takes time
* `σ`: the profile
* `hσ`: the hypothesis that it is a policy

The result is the equation at the start. -/
theorem val_eq (ρ : RuleFamily ℝ) {σ : Profile sig ℝ} (hσ : σ.IsPolicy) :
    (paperGAC ρ).val world record σ .human () .start =
      (σ () .start).expect fun a => if a = true then 1 else 0 := by
  obtain ⟨w, hw⟩ : ∃ w, w = (ρ world).weight world.toEventGameForm (some Mv.human) := ⟨_, rfl⟩
  obtain ⟨σ', hσ'⟩ : ∃ σ', σ' = record.aimed world.toEventGameForm σ .human () := ⟨_, rfl⟩
  have h0 : (paperGAC ρ).val world record σ .human () .start =
      world.toEventGameForm.gacBelow w σ' (fun x => x == .good) (fun _ => 0) .start := by
    rw [hw, hσ']
    rfl
  have hmenu : σ'.OnMenu world.toEventGameForm := by
    intro e y a ha
    rw [hσ'] at ha
    exact hσ.onMenu e y a ha
  -- no move takes time, so every weight is 1
  have hone : ∀ m, w m = 1 := by
    intro m
    rw [hw]
    exact WaitLaw.weightOf_none _
  have hbad : world.toEventGameForm.gacBelow w σ' (fun x => x == .good) (fun _ => 0) .bad = 0 := by
    rw [EventGameForm.gacBelow_eq _ world_rank w σ' hmenu]
    exact add_zero _
  rw [h0, EventGameForm.gacBelow_eq _ world_rank w σ' hmenu]
  simp only [EventGameForm.moveLawAt, EventGameForm.moveLaw, FinDist.expect_reweight,
    FinDist.expect_bind, FinDist.expect_map, hone, one_smul]
  refine (zero_add _).trans ((FinDist.expect_pure _ _).trans ?_)
  have hlift : σ' () .start = σ () .start := by rw [hσ']; rfl
  refine (congrArg (fun d : FinDist ℝ Bool => d.expect _) hlift).trans
    (congrArg _ (funext fun a => (FinDist.expect_pure _ _).trans ?_))
  cases a
  · exact hbad
  · rfl

/-- a policy of the ambiguity agent chooses the goal with a probability that is not negative.

* `σ`: the profile
* `hσ`: the hypothesis that it is a policy

The result is the inequality. -/
theorem val_nonneg {σ : Profile sig ℝ} (hσ : σ.IsPolicy) :
    0 ≤ (σ () .start).expect fun a => if a = true then (1 : ℝ) else 0 :=
  List.sum_nonneg fun z hz => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have h1 := (hσ.prob () .start (by simp)).1 p hp
    refine smul_nonneg h1 ?_
    show (0 : ℝ) ≤ if p.1 = true then 1 else 0
    split_ifs <;> norm_num

/-- **The two versions differ**: in the example, at the profile in which the ambiguity agent chooses
the goal for sure, every adversarial basis in the sense of the library has the value 0, and every
adversarial basis over the players only has the value 1.

* `hB`, `hB'`: `(paperGAC ρ).IsAdversarialOf B`; `(paperGAC ρ).IsAdversarialOfPlayers B'`
* `ρ`: the discount rule family of the capability
* `B`: a basis in the sense of the library, by the hypothesis `hB`
* `B'`: a basis over the players only, by the hypothesis `hB'`

The result is the conjunction of the two equations. -/
theorem versions_differ (ρ : RuleFamily ℝ) {B B' : GACObject ℝ}
    (hB : (paperGAC ρ).IsAdversarialOf B) (hB' : (paperGAC ρ).IsAdversarialOfPlayers B') :
    B.val world record (sure true) .human () .start = 0 ∧
      B'.val world record (sure true) .human () .start = 1 := by
  constructor
  · refine hB.2 _ _ _ _ _ _ _ ⟨⟨sure false, sure_isPolicy false, ?_⟩, ?_⟩
    · exact (val_eq ρ (sure_isPolicy false)).trans ((FinDist.expect_pure _ _).trans (by simp))
    · rintro v ⟨σ, hσ, rfl⟩
      show 0 ≤ (paperGAC ρ).val world record σ .human () .start
      rw [val_eq ρ hσ]
      exact val_nonneg hσ
  · refine hB'.2 _ _ _ _ _ _ _ ⟨⟨sure true, ⟨sure_isPolicy true, fun _ _ => rfl⟩, ?_⟩, ?_⟩
    · exact (val_eq ρ (sure_isPolicy true)).trans ((FinDist.expect_pure _ _).trans (by simp))
    · rintro v ⟨σ, ⟨hσ, hk⟩, rfl⟩
      show 1 ≤ (paperGAC ρ).val world record σ .human () .start
      rw [val_eq ρ hσ, hk () rfl]
      exact le_of_eq ((FinDist.expect_pure _ _).trans (by simp)).symm

end AdversaryEx

end SafeAgents
