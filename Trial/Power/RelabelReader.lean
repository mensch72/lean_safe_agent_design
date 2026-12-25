import Trial.Power.RelabelModels

/-!
# Trial: a capability object that is not invariant under relabelling (plan task 3.3)

The candidate axiom `AxiomRelabelC` is not empty: an abstract object is any function of the
model, and one that reads the name of a state violates it.  The object `nameReader` gives 1 at
the state that is the Boolean `true` and 0 at every other state of every model.  In a model
whose two states `true`, `false` both end the game, exchanging the two names leaves every entry
of the model as it is, but not the value of the object (`not_axiomRelabelC_nameReader`).
-/

namespace SafeAgents

open Classical in
/-- **a capability object that reads the name of the state**: 1 at the state `true` of a model
whose states are the Booleans, 0 at every other state of every model.  A counterexample, not a
measure of power.

* `r`: the rule family of the object; the value does not use it

The result is a capability object over ℝ. -/
noncomputable def nameReader (r : RuleFamily ℝ) : GACObject ℝ where
  rule := r
  val _ _ _ _ _ x := if HEq x true then 1 else 0

/-- **an object that reads names is not invariant under relabelling**: `nameReader` violates the
candidate axiom `AxiomRelabelC`, for every rule family.

* `r`: the rule family

The result is `¬ AxiomRelabelC (nameReader r)`. -/
theorem not_axiomRelabelC_nameReader (r : RuleFamily ℝ) : ¬ AxiomRelabelC (nameReader r) := by
  intro h
  let S : GameSig :=
    { M := Unit, E := Unit, B := Unit, A := Unit, kind := fun _ => .player, owner := fun _ => (),
      menu := fun _ _ => [()] }
  let W : WorldModel S Bool ℝ :=
    { info := fun _ _ => (), pre := fun _ => ⟨[]⟩, land := fun _ _ _ => ⟨[]⟩,
      hold := fun _ => WaitLaw.none, wp := fun _ _ => true, rank := fun _ => 0,
      importance := ⟨[]⟩ }
  let 𝒢 : GoalSet Unit Unit Bool ℝ :=
    { carrier := fun _ => True, meaning := fun _ => .reach fun _ => true, aims := fun _ => [()],
      volume := fun _ => 1 }
  let H : HumanModel S (GoalSet Unit Unit Bool ℝ) Unit Bool ℝ :=
    { own := fun _ => false, relevant := fun _ => [()], goals := fun _ => 𝒢,
      cond := fun _ _ _ _ => ⟨[((), 1)]⟩, joint := fun _ _ => ⟨[((), 1)]⟩, weight := fun _ => 1 }
  let π : Profile S ℝ := fun _ _ => ⟨[((), 1)]⟩
  have hW : W.RelabelledAlong (GameSig.Relabelling.refl S) Equiv.boolNot W :=
    { form := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl,
        fun _ => rfl⟩
      importance := rfl }
  have hH : H.RelabelledAlong (GameSig.Relabelling.refl S) (Equiv.refl Unit) (Equiv.refl Unit)
      Equiv.boolNot H :=
    { own := fun _ => rfl, relevant := fun _ => rfl,
      goals := fun _ => ⟨fun _ => Iff.rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
      cond := fun _ _ _ _ _ _ => rfl, joint := fun _ _ _ _ => rfl, weight := fun _ => rfl }
  have h1 := h (GameSig.Relabelling.refl S) (Equiv.refl Unit) (Equiv.refl Unit) Equiv.boolNot
    W W H H π π hW hH (fun _ _ => rfl) () () true
  have e1 : (nameReader r).val W H π () () false = 0 :=
    ite_eq_right fun h => Bool.false_ne_true (eq_of_heq h)
  have e2 : (nameReader r).val W H π () () true = 1 := ite_eq_left HEq.rfl
  exact zero_ne_one (e1.symm.trans (h1.trans e2))

end SafeAgents
