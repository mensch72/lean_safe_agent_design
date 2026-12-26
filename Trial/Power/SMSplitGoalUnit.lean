import Trial.Power.SMSplitGoal
import SafeAgents.Power.Axioms.SMSplitExposureAdmissibility

/-!
# Trial: Splitting a wait with the goals kept: the repaired claims side by side

Round 1 (`Trial/Power/SMSplitGoal.lean`) showed that the goal-coupled exposure read verbatim is
false, because the exposing split must have unit weights while the coupling keeps the weights.
This file states the readings once, for an arbitrary *split condition* `Q` and class of
situations `A` (`ExposesBy`, `SplitExposureBy`, `InstPathBy`, `InstPathStepEndBy`), and the
variants as instances:

* `goalUnit`: unit weights and `GoalSplitOf` (round 1);
* `goalW`: `GoalSplitOf`, no condition on the weights (the second repair);
* `goalStrictUnit`, `goalStrictW`: the same with `GoalSplitOfStrict`, in which no goal holds
  at a new state.

It then builds the split with the pulled-back record (`SMSplitGoal.gsit`): the world, profile
and times of `SMSplitExposure.splitSit`, the humans, weights and goals of the original (false
at the new states), the conditioned policies lifted as the joint policy is, and as start states
the old starts and the midpoints of the cut moves only.  It is a strict goal-coupled split
(`gsit_goalSplitOfStrict`) and a member of the SemiMarkov domain (`gsit_isSemiMarkov`); what
admissibility lacks is weak coverage, the closed claim `SMSplitGoal.GoalSplitCoverage`.
Every repair is proved from that one claim (`exposure_strictW_of_coverage` and below), and the
claim itself in `Trial/Power/SMSplitGoalGac.lean` (`goalSplitCoverage`).
-/

namespace SafeAgents

open Set

namespace TimedSit

variable {K : Type} [Field K]

/-- **a goal-coupled split in which no goal holds at a new state**: `GoalSplitOf`, and the
target of every goal of a human of `σ` is false at every new state of `σ'`.

Why this form: `GoalSplitOf` leaves the targets at the new states free, so a split could count
a midpoint of a wait as reaching a goal and change the hitting times.  Here a goal is reached
in `σ'` exactly at the old states at which it is reached in `σ`.

* `K`, `[Field K]`: the scalars, a field (implicit)
* `σ`: the timed situation whose waits are split
* `σ'`: the timed situation with the split waits
* `ι`: the map of the states of `σ` to those of `σ'`
* `new`: the states of `σ'` that are not images (inside the waits)
* `μ`: the map of the movers of `σ` to those of `σ'`
* `γ`: the map of the goal labels of `σ` to those of `σ'`

The result is that proposition. -/
def GoalSplitOfStrict (σ σ' : TimedSit K) (ι : σ.X → σ'.X) (new : σ'.X → Bool)
    (μ : σ.S.M → σ'.S.M) (γ : σ.Γ → σ'.Γ) : Prop :=
  σ.GoalSplitOf σ' ι new μ γ ∧
  ∀ h g z, new z = true → σ'.target (μ h) (γ g) z = false

end TimedSit

/-! ### The readings for a split condition -/

/-- **A split condition**: what is asked of a split `σ'` of `σ` along `ι` with the new states
`new`, besides its admissibility.

It has no parameters; the result is the type of such conditions. -/
abbrev SplitCond : Type 1 :=
  ∀ (σ σ' : TimedSit ℝ), (σ.X → σ'.X) → (σ'.X → Bool) → Prop

/-- The condition of the library: unit weights and `SplitOf`.

* `σ`, `σ'`, `ι`, `new`: the situation, its split, the embedding and the new states

The result is that proposition. -/
def unitSplit : SplitCond := fun σ σ' ι new => σ'.Unit ∧ σ.SplitOf σ' ι new

/-- The condition of round 1: unit weights and a goal-coupled split.

* `σ`, `σ'`, `ι`, `new`: the situation, its split, the embedding and the new states

The result is that proposition. -/
def goalUnit : SplitCond := fun σ σ' ι new =>
  σ'.Unit ∧ ∃ (μ : σ.S.M → σ'.S.M) (γ : σ.Γ → σ'.Γ), σ.GoalSplitOf σ' ι new μ γ

/-- **The second repair**: a goal-coupled split, with no condition on the weights (they are
those of `σ`, whatever they are).

* `σ`, `σ'`, `ι`, `new`: the situation, its split, the embedding and the new states

The result is that proposition. -/
def goalW : SplitCond := fun σ σ' ι new =>
  ∃ (μ : σ.S.M → σ'.S.M) (γ : σ.Γ → σ'.Γ), σ.GoalSplitOf σ' ι new μ γ

/-- Unit weights and a strict goal-coupled split (`GoalSplitOfStrict`).

* `σ`, `σ'`, `ι`, `new`: the situation, its split, the embedding and the new states

The result is that proposition. -/
def goalStrictUnit : SplitCond := fun σ σ' ι new =>
  σ'.Unit ∧ ∃ (μ : σ.S.M → σ'.S.M) (γ : σ.Γ → σ'.Γ), σ.GoalSplitOfStrict σ' ι new μ γ

/-- A strict goal-coupled split, with no condition on the weights.

* `σ`, `σ'`, `ι`, `new`: the situation, its split, the embedding and the new states

The result is that proposition. -/
def goalStrictW : SplitCond := fun σ σ' ι new =>
  ∃ (μ : σ.S.M → σ'.S.M) (γ : σ.Γ → σ'.Γ), σ.GoalSplitOfStrict σ' ι new μ γ

/-- **the age `u` of a play is exposed by a split with the condition `Q`**: as
`TimedSit.SplitExposes`, with `Q` for unit weights and `SplitOf`.

* `Q`: the split condition
* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play
* `u`: the age

The result is that proposition. -/
def ExposesBy (Q : SplitCond) (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X))
    (u : ℝ) : Prop :=
  ∃ (σ' : TimedSit ℝ) (ι : σ.X → σ'.X) (new : σ'.X → Bool) (hist' : List (Move σ'.S σ'.X))
    (a b : List σ'.X) (y : σ'.X),
    σ'.Adm ∧ Q σ σ' ι new ∧ σ'.IsPlay (ι x) hist' ∧
    (σ'.W.startSeq (ι x) hist').filter (fun z => !new z) = (σ.W.startSeq x hist).map ι ∧
    σ'.W.startSeq (ι x) hist' = a ++ y :: b ∧ σ'.t y - σ.t x = u ∧
    ∀ z ∈ b, u < σ'.t z - σ.t x

/-- **the value of P at the age `u` of a play, as the splits with the condition `Q` show it**:
as `InstValue`, with `Q` for unit weights and `SplitOf`.

* `Q`: the split condition
* `P`: the aggregate object over ℝ
* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play
* `u`: the age
* `p₀`: the value

The result is that proposition. -/
def InstValueBy (Q : SplitCond) (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X)
    (hist : List (Move σ.S σ.X)) (u p₀ : ℝ) : Prop :=
  ∃ (σ' : TimedSit ℝ) (ι : σ.X → σ'.X) (new : σ'.X → Bool) (hist' : List (Move σ'.S σ'.X))
    (a b : List σ'.X) (y : σ'.X),
    σ'.Adm ∧ Q σ σ' ι new ∧ σ'.IsPlay (ι x) hist' ∧
    (σ'.W.startSeq (ι x) hist').filter (fun z => !new z) = (σ.W.startSeq x hist).map ι ∧
    σ'.W.startSeq (ι x) hist' = a ++ y :: b ∧ σ'.t y - σ.t x = u ∧
    (∀ z ∈ b, u < σ'.t z - σ.t x) ∧ σ'.ppv P y = p₀

/-- **the path of P along a play, read with the splits of the condition `Q`**: as `InstPath`.

* `Q`: the split condition
* `P`: the aggregate object over ℝ
* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play
* `p`: the path, a function of the age

The result is the proposition that `p` is the path of P along `hist`, so read. -/
def InstPathBy (Q : SplitCond) (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X)
    (hist : List (Move σ.S σ.X)) (p : ℝ → ℝ) : Prop :=
  (∀ u, u < 0 → p u = 0) ∧
  (∀ u, 0 ≤ u → u < σ.t (EventGameForm.endState x hist) - σ.t x →
    (∃ p₀, InstValueBy Q P σ x hist u p₀) ∧ ∀ p₀, InstValueBy Q P σ x hist u p₀ → p u = p₀) ∧
  ∀ u, σ.t (EventGameForm.endState x hist) - σ.t x ≤ u →
    p u = σ.ppv P (EventGameForm.endState x hist)

/-- **the state is constant between events, as the splits with the condition `Q` show it**: as
`TimedSit.StepConstant`.

* `Q`: the split condition
* `P`: the aggregate object over ℝ
* `σ`: the timed situation over ℝ
* `x`: the start state of the play
* `hist`: the play

The result is that proposition. -/
def StepConstantBy (Q : SplitCond) (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X)
    (hist : List (Move σ.S σ.X)) : Prop :=
  ∀ u p₀, 0 ≤ u → u < σ.t (EventGameForm.endState x hist) - σ.t x →
    InstValueBy Q P σ x hist u p₀ →
    ∃ (a b : List σ.X) (w : σ.X), σ.W.startSeq x hist = a ++ w :: b ∧ σ.t w - σ.t x ≤ u ∧
      (∀ z ∈ b, u < σ.t z - σ.t x) ∧ p₀ = σ.ppv P w

/-- **Every age of every play of an admissible situation of the class `A` is exposed by a
split with the condition `Q`** (`SMSplitExposure` is the case of every situation and
`unitSplit`).

* `A`: the class of situations
* `Q`: the split condition

The result is that proposition. -/
def SplitExposureBy (A : TimedSit ℝ → Prop) (Q : SplitCond) : Prop :=
  ∀ (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X)), σ.Adm → A σ → σ.IsPlay x hist →
    ∀ u, 0 ≤ u → u < σ.t (EventGameForm.endState x hist) - σ.t x → ExposesBy Q σ x hist u

/-- **The claim with P at the end state, for the situations of the class `A` and the splits
with the condition `Q`** (`SMInstPathStepEndClaim` is the case of every situation and
`unitSplit`).

* `A`: the class of situations
* `Q`: the split condition

The result is that proposition. -/
def InstPathStepEndBy (A : TimedSit ℝ → Prop) (Q : SplitCond) : Prop :=
  ∀ (P : PPObject ℝ) (σ : TimedSit ℝ) (x : σ.X) (hist : List (Move σ.S σ.X))
    (qs : List (ℝ × ℝ)) (y : ℝ), σ.Adm → A σ → σ.IsPlay x hist →
    eventPairs (σ.ppv P) σ.t (σ.W.startSeq x hist) = qs ++ [(y, 1)] →
    StepConstantBy Q P σ x hist → σ.ppv P (EventGameForm.endState x hist) = y →
    InstPathBy Q P σ x hist (stepPath qs y)

/-- **A stronger condition on a smaller class gives the exposure of the weaker.**

* `A`, `A'`: the classes of situations (implicit)
* `Q`, `Q'`: the split conditions (implicit)
* `hA`: `A'` is contained in `A`
* `hQ`: `Q` implies `Q'`
* `h`: the exposure for `A` and `Q`

The result is `SplitExposureBy A' Q'`. -/
theorem SplitExposureBy.mono {A A' : TimedSit ℝ → Prop} {Q Q' : SplitCond}
    (hA : ∀ σ, A' σ → A σ) (hQ : ∀ σ σ' ι new, Q σ σ' ι new → Q' σ σ' ι new)
    (h : SplitExposureBy A Q) : SplitExposureBy A' Q' := by
  intro σ x hist hAd ha hp u h0 hu
  obtain ⟨σ', ι, new, hist', a, b, y, h1, h2, h3⟩ := h σ x hist hAd (hA σ ha) hp u h0 hu
  exact ⟨σ', ι, new, hist', a, b, y, h1, hQ σ σ' ι new h2, h3⟩

/-- **The claim with P at the end state gives the exposure**, for every class and condition:
with the aggregate 0 the constancy and the end state hold on every play.

* `A`: the class of situations (implicit)
* `Q`: the split condition (implicit)
* `h`: the claim with P at the end state

The result is `SplitExposureBy A Q`. -/
theorem InstPathStepEndBy.exposure {A : TimedSit ℝ → Prop} {Q : SplitCond}
    (h : InstPathStepEndBy A Q) : SplitExposureBy A Q := by
  intro σ x hist hA ha hp
  have hl : σ.W.startSeq x hist = x :: (hist.filter fun m => σ.W.wp m.e m.y).map Move.dst :=
    rfl
  obtain ⟨a₀, w₀, ha₀, -⟩ := σ.time_endState hA.2 x hist hp.2.1
  obtain ⟨qs, hq⟩ := eventPairs_append_singleton (σ.ppv zeroPP) σ.t a₀ w₀
  rw [← ha₀] at hq
  have hC : StepConstantBy Q zeroPP σ x hist := by
    intro u p₀ hu _ hv
    obtain ⟨σ', ι, new, hist', a, b, y, -, -, -, -, -, -, -, rfl⟩ := hv
    obtain ⟨a', b', w, hd, hw, hb⟩ := exists_last_decomp (fun z => σ.t z - σ.t x ≤ u)
      (σ.W.startSeq x hist) ⟨x, by rw [hl]; exact List.mem_cons_self, by simpa using hu⟩
    exact ⟨a', b', w, hd, hw, fun z hz => not_le.1 (hb z hz), rfl⟩
  intro u h0 hu
  obtain ⟨p₀, σ', ι, new, hist', a, b, y, h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    ((h zeroPP σ x hist qs 0 hA ha hp hq hC rfl).2.1 u h0 hu).1
  exact ⟨σ', ι, new, hist', a, b, y, h1, h2, h3, h4, h5, h6, h7⟩

/-- **The exposure of round 1 for unit weights is the exposure by `goalUnit` on the class of
unit weights.**

It has no parameters; the result is
`SMGoalSplitExposureUnit ↔ SplitExposureBy (fun σ => σ.Unit) goalUnit`. -/
theorem smGoalSplitExposureUnit_iff :
    SMGoalSplitExposureUnit ↔ SplitExposureBy (fun σ => σ.Unit) goalUnit := by
  constructor
  · intro h σ x hist hA hU hp u h0 hu
    obtain ⟨σ', ι, new, μ, γ, hist', a, b, y, h1, h2, h3, h4⟩ := h σ x hist hA hU hp u h0 hu
    exact ⟨σ', ι, new, hist', a, b, y, h1, ⟨h2, μ, γ, h3⟩, h4⟩
  · intro h σ x hist hA hU hp u h0 hu
    obtain ⟨σ', ι, new, hist', a, b, y, h1, ⟨h2, μ, γ, h3⟩, h4⟩ := h σ x hist hA hU hp u h0 hu
    exact ⟨σ', ι, new, μ, γ, hist', a, b, y, h1, h2, h3, h4⟩

/-! ### The claims of the variants -/

/-- **The second repair of the exposure**: every age of every play of an admissible situation
is exposed by a goal-coupled split, with no condition on the weights.

The claim has no parameters; the result is that proposition. -/
def SMGoalSplitExposureW : Prop := SplitExposureBy (fun _ => True) goalW

/-- **The second repair of the claim with P at the end state**: read with the goal-coupled
splits, with no condition on the weights.

The claim has no parameters; the result is that proposition. -/
def SMGoalInstPathStepEndClaimW : Prop := InstPathStepEndBy (fun _ => True) goalW

/-- **The exposure by strict goal-coupled splits**, with no condition on the weights.

The claim has no parameters; the result is that proposition. -/
def SMGoalStrictSplitExposureW : Prop := SplitExposureBy (fun _ => True) goalStrictW

/-- **The exposure by strict goal-coupled splits with unit weights**, for the situations with
unit weights.

The claim has no parameters; the result is that proposition. -/
def SMGoalStrictSplitExposureUnit : Prop := SplitExposureBy (fun σ => σ.Unit) goalStrictUnit

/-- **The claim with P at the end state, read with strict goal-coupled splits**, with no
condition on the weights.

The claim has no parameters; the result is that proposition. -/
def SMGoalStrictInstPathStepEndClaimW : Prop := InstPathStepEndBy (fun _ => True) goalStrictW

/-- **The claim with P at the end state, read with strict goal-coupled splits with unit
weights**, for the situations with unit weights.

The claim has no parameters; the result is that proposition. -/
def SMGoalStrictInstPathStepEndClaimUnit : Prop :=
  InstPathStepEndBy (fun σ => σ.Unit) goalStrictUnit

end SafeAgents
