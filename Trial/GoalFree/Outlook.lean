import Trial.GoalFree.SituationsOk

/-!
# Trial: what one person has before them, in general

The axioms on several persons (`People.lean`) and on the long run (`Complete.lean`) read little of
the situation of a person: which situations meet their laws, and that an unrelated one can follow
another. So they are stated for every type of objects that has these two, an *outlook*:

* situations (`Situations.lean`): fixed delays, exactly one outcome comes, finitely many plans;
* prospects (`Prospects.lean`): random times, plans that may come to nothing, any number of plans.

**Status**: definitions, for review; no `sorry`.
-/

namespace SafeAgents

namespace GoalFree

/-- **What one person may have before them**: the objects that a metric for one human values, with
the two notions that the axioms on several persons use.

* `σ`: the type of the objects, `Situation` or `Prospect`

An instance gives the fields. -/
class Outlook (σ : Type*) where
  /-- the object meets its laws -/
  Ok : σ → Prop
  /-- first the one object, and then an unrelated other one -/
  andThen : σ → σ → σ
  /-- two objects that meet their laws give one that does -/
  ok_andThen : ∀ {S T : σ}, Ok S → Ok T → Ok (andThen S T)

/-- situations are outlooks -/
noncomputable instance : Outlook Situation where
  Ok := Situation.Ok
  andThen := Situation.andThen
  ok_andThen := fun hS hT => hS.andThen hT

/-- **Of two unrelated outlooks, one after the other, the powers add up** (`AxiomOneAfterOther`, for
every kind of outlook).

* `[GoalFree.Outlook σ]`: what a sound situation is, and one situation after another
* `σ`: the kind of outlook (implicit)
* `X`: the metric for one human

The axiom quantifies over the two outlooks. The result is a proposition. -/
def Outlook.AxiomOneAfterOther {σ : Type*} [Outlook σ] (X : σ → ℝ) : Prop :=
  ∀ S T : σ, Outlook.Ok S → Outlook.Ok T → X (Outlook.andThen S T) = X S + X T

end GoalFree

end SafeAgents
