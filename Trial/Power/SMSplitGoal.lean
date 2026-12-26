import SafeAgents.Power.Axioms.SMSplitExposureCore
import SafeAgents.Power.Axioms.SMFirstPWScale
import SafeAgents.Power.Axioms.SMEvChainPlay

/-!
# Trial: Splitting a wait with the humans' goals kept: definitions, and two claims that are false

`TimedSit.SplitOf` relates the times and the law of the start states of a split to those of
the original situation, and nothing of the humans' record: the split proved to exist in
`SafeAgents/Power/Axioms/SMSplitExposure*.lean` has one universal goal, unit weights and no
counted human.  This file states beside it the stronger relation in which the split carries the
original humans and their goals (`TimedSit.GoalSplitOf`, a meaning for review), the exposure and
the instant path read with it, and the two claims.

* `SMGoalSplitExposure` and `SMGoalInstPathStepEndClaim`, the claims read verbatim (the split
  admissible, with unit weights, and goal-coupled), are **false**: a goal-coupled split keeps
  the weights, so a situation whose relevant humans do not all have the weight 1 has no
  goal-coupled split with unit weights (`TimedSit.GoalSplitOf.unit`,
  `not_SMGoalSplitExposure`, `not_SMGoalInstPathStepEndClaim`).  The counter-model is the chain
  of one link of duration 1 with the weight 2.
* The repairs restrict the claims to situations with unit weights
  (`SMGoalSplitExposureUnit`, `SMGoalInstPathStepEndClaimUnit`).  They are stated here and
  proved in `Trial/Power/SMSplitGoalVerdict.lean`.
-/

namespace SafeAgents

open Set

namespace TimedSit

variable {K : Type} [Field K]

/-- **`σ'` splits waits of `σ` and carries its humans and their goals**: `σ'` splits waits of
`σ` along `ι` (`SplitOf`), its counted humans are those of `σ` along `μ`, the humans relevant
at an old state are those of `σ`, every human keeps its weight, the goals of a human of `σ` in
`σ'` are exactly its goals in `σ` along `γ`, each with its volume, and the target of a goal at
an old state is its target in `σ` (the goal of `σ'` pulled back along `ι` is the goal of `σ`).

Why this form: `SplitOf` leaves the record of `σ'` free, so the aggregate read at the states of
a split need not be about the humans of `σ`.  Here the record of `σ'` is that of `σ` on the old
states; on the new states only `SplitOf` speaks (the targets and the relevant humans there are
free).  A relation and not a construction (ruling 107); the signature of `σ'` may differ from
that of `σ`, hence the maps `μ` and `γ`.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the timed situation whose waits are split
* `σ'`: the timed situation with the split waits
* `ι`: the map of the states of `σ` to those of `σ'`
* `new`: the states of `σ'` that are not images (inside the waits)
* `μ`: the map of the movers of `σ` to those of `σ'`
* `γ`: the map of the goal labels of `σ` to those of `σ'`

The result is the proposition that `σ'` splits waits of `σ` along `ι` and carries the humans
and goals of `σ` along `μ` and `γ`. -/
def GoalSplitOf (σ σ' : TimedSit K) (ι : σ.X → σ'.X) (new : σ'.X → Bool)
    (μ : σ.S.M → σ'.S.M) (γ : σ.Γ → σ'.Γ) : Prop :=
  σ.SplitOf σ' ι new ∧
  σ'.humans = σ.humans.map μ ∧
  (∀ x, σ'.H.relevant (ι x) = (σ.H.relevant x).map μ) ∧
  (∀ h, σ'.H.weight (μ h) = σ.H.weight h) ∧
  (∀ h g, (σ'.H.goals (μ h)).carrier (γ g) ↔ (σ.H.goals h).carrier g) ∧
  (∀ h g', (σ'.H.goals (μ h)).carrier g' → ∃ g, γ g = g') ∧
  (∀ h g, (σ'.H.goals (μ h)).volume (γ g) = (σ.H.goals h).volume g) ∧
  ∀ h g x, σ'.target (μ h) (γ g) (ι x) = σ.target h g x

/-- **A goal-coupled split is a split.**

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`, `σ'`: the situation and its split (implicit)
* `ι`, `new`, `μ`, `γ`: the maps of the relation (implicit)
* `h`: `σ'` is a goal-coupled split of `σ`

The result is `σ.SplitOf σ' ι new`. -/
theorem GoalSplitOf.splitOf {σ σ' : TimedSit K} {ι : σ.X → σ'.X} {new : σ'.X → Bool}
    {μ : σ.S.M → σ'.S.M} {γ : σ.Γ → σ'.Γ} (h : σ.GoalSplitOf σ' ι new μ γ) :
    σ.SplitOf σ' ι new := h.1

/-- **A goal-coupled split with unit weights has an original with unit weights**: the humans
relevant at `x` are relevant at `ι x` along `μ`, with the same weight.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`, `σ'`: the situation and its split (implicit)
* `ι`, `new`, `μ`, `γ`: the maps of the relation (implicit)
* `h`: `σ'` is a goal-coupled split of `σ`
* `hU`: `σ'` has unit weights

The result is `σ.Unit`. -/
theorem GoalSplitOf.unit {σ σ' : TimedSit K} {ι : σ.X → σ'.X} {new : σ'.X → Bool}
    {μ : σ.S.M → σ'.S.M} {γ : σ.Γ → σ'.Γ} (h : σ.GoalSplitOf σ' ι new μ γ) (hU : σ'.Unit) :
    σ.Unit := by
  intro x i hi
  rw [← h.2.2.2.1 i]
  exact hU (ι x) (μ i) (by rw [h.2.2.1 x]; exact List.mem_map_of_mem hi)

/-- **the age `u` of a play is exposed by a goal-coupled split**: as `SplitExposes`, with
`GoalSplitOf` for `SplitOf`.

* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play
* `u`: the age

The result is that proposition. -/
def GoalSplitExposes (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)) (u : ℝ) : Prop :=
  ∃ (σ' : TimedSit ℝ) (ι : σ.X → σ'.X) (new : σ'.X → Bool) (μ : σ.S.M → σ'.S.M)
    (γ : σ.Γ → σ'.Γ) (hist' : List (Move σ'.S σ'.X)) (a b : List σ'.X) (y : σ'.X),
    σ'.Adm ∧ σ'.Unit ∧ σ.GoalSplitOf σ' ι new μ γ ∧ σ'.IsPlay (ι x) hist' ∧
    (σ'.W.startSeq (ι x) hist').filter (fun z => !new z) = (σ.W.startSeq x hist).map ι ∧
    σ'.W.startSeq (ι x) hist' = a ++ y :: b ∧ σ'.t y - σ.t x = u ∧
    ∀ z ∈ b, u < σ'.t z - σ.t x

/-- **An age exposed by a goal-coupled split is exposed by a split.**

* `σ`: the timed situation over ℝ (implicit)
* `x`, `hist`, `u`: the start state, the play and the age (implicit)
* `h`: the age is exposed by a goal-coupled split

The result is `σ.SplitExposes x hist u`. -/
theorem GoalSplitExposes.splitExposes {σ : TimedSit ℝ} {x : σ.X}
    {hist : List (Move σ.S σ.X)} {u : ℝ} (h : σ.GoalSplitExposes x hist u) :
    σ.SplitExposes x hist u := by
  obtain ⟨σ', ι, new, μ, γ, hist', a, b, y, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨σ', ι, new, hist', a, b, y, h1, h2, h3.splitOf, h4, h5, h6, h7, h8⟩

/-- **every age before the end of a play is exposed by a goal-coupled split.**

* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play

The result is that proposition. -/
def GoalStepExposed (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)) : Prop :=
  ∀ u, 0 ≤ u → u < σ.t (EventGameForm.endState x hist) - σ.t x → σ.GoalSplitExposes x hist u

end TimedSit

/-- **the value of P at the age `u` of a play, as the goal-coupled splits show it**: as
`InstValue`, with `GoalSplitOf` for `SplitOf`.

* `P`: the aggregate object over ℝ
* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play
* `u`: the age
* `p₀`: the value

The result is that proposition. -/
def GoalInstValue (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X))
    (u p₀ : ℝ) : Prop :=
  ∃ (σ' : TimedSit ℝ) (ι : σ.X → σ'.X) (new : σ'.X → Bool) (μ : σ.S.M → σ'.S.M)
    (γ : σ.Γ → σ'.Γ) (hist' : List (Move σ'.S σ'.X)) (a b : List σ'.X) (y : σ'.X),
    σ'.Adm ∧ σ'.Unit ∧ σ.GoalSplitOf σ' ι new μ γ ∧ σ'.IsPlay (ι x) hist' ∧
    (σ'.W.startSeq (ι x) hist').filter (fun z => !new z) = (σ.W.startSeq x hist).map ι ∧
    σ'.W.startSeq (ι x) hist' = a ++ y :: b ∧ σ'.t y - σ.t x = u ∧
    (∀ z ∈ b, u < σ'.t z - σ.t x) ∧ σ'.ppv P y = p₀

/-- **the path of P along a play, read with goal-coupled splits**: as `InstPath`, with
`GoalInstValue` for `InstValue`.

* `P`: the aggregate object over ℝ
* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play
* `p`: the path, a function of the age

The result is the proposition that `p` is the path of P along `hist`, so read. -/
def GoalInstPath (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X))
    (p : ℝ → ℝ) : Prop :=
  (∀ u, u < 0 → p u = 0) ∧
  (∀ u, 0 ≤ u → u < σ.t (EventGameForm.endState x hist) - σ.t x →
    (∃ p₀, GoalInstValue P σ x hist u p₀) ∧ ∀ p₀, GoalInstValue P σ x hist u p₀ → p u = p₀) ∧
  ∀ u, σ.t (EventGameForm.endState x hist) - σ.t x ≤ u →
    p u = σ.ppv P (EventGameForm.endState x hist)

/-- **the state is constant between events, as the goal-coupled splits show it**: as
`TimedSit.StepConstant`, with `GoalInstValue` for `InstValue`.

* `P`: the aggregate object over ℝ
* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play

The result is that proposition. -/
def GoalStepConstant (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X)
    (hist : List (Move σ.S σ.X)) : Prop :=
  ∀ u p₀, 0 ≤ u → u < σ.t (EventGameForm.endState x hist) - σ.t x →
    GoalInstValue P σ x hist u p₀ →
    ∃ (a b : List σ.X) (w : σ.X), σ.W.startSeq x hist = a ++ w :: b ∧ σ.t w - σ.t x ≤ u ∧
      (∀ z ∈ b, u < σ.t z - σ.t x) ∧ p₀ = σ.ppv P w

/-! ### The claims read verbatim, and their repairs -/

/-- **Every age of every play of an admissible situation is exposed by some goal-coupled
split** (`SMSplitExposure` with `GoalSplitOf`).  False: `not_SMGoalSplitExposure`.

The claim has no parameters; the result is that proposition. -/
def SMGoalSplitExposure : Prop :=
  ∀ (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)), σ.Adm → σ.IsPlay x hist →
    σ.GoalStepExposed x hist

/-- **The claim with P at the end state, read with goal-coupled splits**
(`SMInstPathStepEndClaim` with `GoalSplitOf`).  False: `not_SMGoalInstPathStepEndClaim`.

The claim has no parameters; the result is that proposition. -/
def SMGoalInstPathStepEndClaim : Prop :=
  ∀ (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X))
    (qs : List (ℝ × ℝ)) (y : ℝ), σ.Adm → σ.IsPlay x hist →
    eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = qs ++ [(y, 1)] →
    GoalStepConstant P σ x hist → σ.ppv P (EventGameForm.endState x hist) = y →
    GoalInstPath P σ x hist (stepPath qs y)

/-- **The repair of `SMGoalSplitExposure`**: the claim for the situations with unit weights
(the only ones that a goal-coupled split with unit weights can have, `GoalSplitOf.unit`).
Proved: `smGoalSplitExposureUnit` (`Trial/Power/SMSplitGoalVerdict.lean`).

The claim has no parameters; the result is that proposition. -/
def SMGoalSplitExposureUnit : Prop :=
  ∀ (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)), σ.Adm → σ.Unit →
    σ.IsPlay x hist → σ.GoalStepExposed x hist

/-- **The repair of `SMGoalInstPathStepEndClaim`**: the claim for the situations with unit
weights.  Proved: `smGoalInstPathStepEndClaimUnit` (`Trial/Power/SMSplitGoalVerdict.lean`).

The claim has no parameters; the result is that proposition. -/
def SMGoalInstPathStepEndClaimUnit : Prop :=
  ∀ (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X))
    (qs : List (ℝ × ℝ)) (y : ℝ), σ.Adm → σ.Unit → σ.IsPlay x hist →
    eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = qs ++ [(y, 1)] →
    GoalStepConstant P σ x hist → σ.ppv P (EventGameForm.endState x hist) = y →
    GoalInstPath P σ x hist (stepPath qs y)

/-- **The goal-coupled exposure gives the exposure** (`SMSplitExposure`).

* `h`: the goal-coupled exposure

The result is `SMSplitExposure`. -/
theorem SMGoalSplitExposure.smSplitExposure (h : SMGoalSplitExposure) : SMSplitExposure :=
  fun σ x hist hA hp u h0 hu => (h σ x hist hA hp u h0 hu).splitExposes

/-- **The goal-coupled claim with P at the end state gives the goal-coupled exposure**: with
the aggregate 0 the constancy and the end state hold on every play, and the instant path
contains the exposure of every age.

* `h`: the goal-coupled claim

The result is `SMGoalSplitExposure`. -/
theorem SMGoalInstPathStepEndClaim.exposure (h : SMGoalInstPathStepEndClaim) :
    SMGoalSplitExposure := by
  intro σ x hist hA hp
  have hl : σ.W.startSeq x hist = x :: (hist.filter fun m => σ.W.wp m.e m.y).map Move.dst :=
    rfl
  obtain ⟨a₀, w₀, ha₀, -⟩ := σ.time_endState hA.2 x hist hp.2.1
  obtain ⟨qs, hq⟩ := eventPairs_append_singleton (σ.ppv zeroPP) σ.t a₀ w₀
  rw [← ha₀] at hq
  have hC : GoalStepConstant zeroPP σ x hist := by
    intro u p₀ hu _ hv
    obtain ⟨σ', ι, new, μ, γ, hist', a, b, y, -, -, -, -, -, -, -, -, rfl⟩ := hv
    obtain ⟨a', b', w, hd, hw, hb⟩ := exists_last_decomp (fun z => σ.t z - σ.t x ≤ u)
      (σ.W.startSeq x hist) ⟨x, by rw [hl]; exact List.mem_cons_self, by simpa using hu⟩
    exact ⟨a', b', w, hd, hw, fun z hz => not_le.1 (hb z hz), rfl⟩
  intro u h0 hu
  obtain ⟨p₀, σ', ι, new, μ, γ, hist', a, b, y, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
    ((h zeroPP σ x hist qs 0 hA hp hq hC rfl).2.1 u h0 hu).1
  exact ⟨σ', ι, new, μ, γ, hist', a, b, y, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-! ### The counter-model: the chain of one link with the weight 2 -/

namespace SMSplitGoal

open SMEvChain

/-- The specification of the counter-model: one link of the duration 1, no delay.

It has no parameters; the result is the specification of the chain. -/
def spec : Spec where
  n := 1
  d := fun _ => 1
  D := fun _ => 0

/-- **The counter-model**: the chain of `spec` with one goal per link, every weight 2.

It has no parameters; the result is the timed situation over ℝ. -/
noncomputable def sit2 : TimedSit ℝ := SMWLat.wsit (SMEvChain.sit spec 1) fun _ => 2

/-- The counter-model is admissible.

It has no parameters; the result is `sit2.Adm`. -/
theorem sit2_adm : sit2.Adm :=
  SMWLat.wsit_adm (SMEvChain.sit_adm ⟨fun _ => zero_le_one, fun _ => le_rfl⟩ one_pos)
    fun _ => two_pos

/-- The counter-model does not have unit weights: the human is relevant with the weight 2.

It has no parameters; the result is `¬ sit2.Unit`. -/
theorem sit2_not_unit : ¬ sit2.Unit := by
  intro h
  have h2 : (2 : ℝ) = 1 := h (St.x 0) SMGadget.Mv.human (List.mem_singleton.2 rfl)
  norm_num at h2

/-- **No age of a play of the counter-model is exposed by a goal-coupled split.**

* `x`, `hist`, `u`: the start state, the history and the age

The result is `¬ sit2.GoalSplitExposes x hist u`. -/
theorem sit2_not_exposes (x : sit2.X) (hist : List (Move sit2.S sit2.X)) (u : ℝ) :
    ¬ sit2.GoalSplitExposes x hist u := by
  rintro ⟨σ', ι, new, μ, γ, hist', a, b, y, -, hU, hG, -⟩
  exact sit2_not_unit (hG.unit hU)

end SMSplitGoal

/-- **`SMGoalSplitExposure` is false**: the chain of one link with the weight 2 is admissible
and its play lasts 1, but it has no goal-coupled split with unit weights.

It has no parameters; the result is `¬ SMGoalSplitExposure`. -/
theorem not_SMGoalSplitExposure : ¬ SMGoalSplitExposure := by
  intro h
  have hp : SMSplitGoal.sit2.IsPlay (SMEvChain.St.x 0) (SMEvChain.chainHist 0 1) :=
    SMEvChain.isPlay_chainHist SMSplitGoal.spec 1
  refine SMSplitGoal.sit2_not_exposes _ _ 0
    (h SMSplitGoal.sit2 _ _ SMSplitGoal.sit2_adm hp 0 le_rfl ?_)
  show (0 : ℝ) < SMSplitGoal.spec.time (EventGameForm.endState (SMEvChain.St.x 0)
    (SMEvChain.chainHist 0 1)) - SMSplitGoal.spec.time (SMEvChain.St.x 0)
  rw [SMEvChain.endState_chainHist 1 0]
  simp [ SMSplitGoal.spec, SMEvChain.Spec.time, SMEvChain.Spec.T]

/-- **`SMGoalInstPathStepEndClaim` is false**, since it gives `SMGoalSplitExposure`.

It has no parameters; the result is `¬ SMGoalInstPathStepEndClaim`. -/
theorem not_SMGoalInstPathStepEndClaim : ¬ SMGoalInstPathStepEndClaim :=
  fun h => not_SMGoalSplitExposure h.exposure

end SafeAgents
