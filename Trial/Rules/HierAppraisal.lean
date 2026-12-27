import SafeAgents.Rules.HierRounds
import SafeAgents.Rules.HierWorstRule
import Trial.Rules.AppraisalVersions
import Trial.Rules.HierDamage

/-!
# Several harms on a hierarchy of models, if it is left open what the humans do

A play on a hierarchy in which every play ends is a play in rounds on finitely many situations
(`OpenHier.rounds`, `SafeAgents/Rules/HierRounds.lean`); a hand-over from one model to another is a
round without a choice. This file carries over what is known in rounds on the charges for several
harms (`notes/proposed-rule.md`, Section 9.1).

* `OpenHier.worstCharge`, `.helpCharge`: the charge of an action for a list of damages, by the worst
  and by the best that the humans may do. With one entry for each harm this is the charge one by
  one, with the total damage as the only entry it is the charge together.
* `OpenHier.least_rounds`, `.charge_rounds`: **the numbers and the charges are those of the play in
  rounds** (`Appraisal.worst`, `Appraisal.help`), and a hand-over costs nothing. Every list of harms
  in rounds comes from one on the hierarchy (`.inside_onto`, `.onto_harms`). So what is proved in
  rounds holds for the hierarchy's own numbers: which charge the axioms single out, when the charges
  agree, and when some action can be free although every new harm is charged.
* `OpenHier.damage_rounds`, `.chargeEnd_rounds`: the same for the charges of `HierDamage.lean`,
  which take the model at its word; there the humans have one possibility only (`.asModel`).
* `HierProposal.play_worstCharge`: **whatever the humans do**, for each entry of the list the mean
  damage is at most what the robot could promise at the start, plus the budget of the choices.
  `HierProposal.worst_several_exactly_one`: exactly one behaviour obeys the rule with such a charge,
  if the reference and the cap read later choices only.
-/

namespace SafeAgents

open Hierarchy Constrained
open Responsibility (lmin lmax lmin_congr lmax_congr)
open scoped NNReal

variable {H A Ar B C Γ Θ ι : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St) (R : Reactions ι St Ar C)

/-- **The charge for several damages by the worst that the humans may do**: for each damage, how
much the action raises the least mean of it that the robot can promise, times the strength.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads
* `R`: what the humans may do
* `l`: the damages at the end, with their strengths
* `s`: the situation
* `a`: the action

The result is a real number. -/
noncomputable def worstCharge (l : Damages (Sit ι St)) (s : Sit ι St) (a : Ar) : ℝ :=
  (l.map fun x => (x.1 : ℝ) * N.worstRise R x.2 s a).sum

/-- **The charge for several damages by the best that the humans may do**: for each damage, how much
the action raises the least mean of it that can be reached if the humans help, times the strength.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads
* `R`: what the humans may do
* `l`: the damages at the end, with their strengths
* `s`: the situation
* `a`: the action

The result is a real number. -/
noncomputable def helpCharge (l : Damages (Sit ι St)) (s : Sit ι St) (a : Ar) : ℝ :=
  (l.map fun x => (x.1 : ℝ) * N.helpRise R x.2 s a).sum

/-- The humans have one possibility only: they do what the model says.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads

The result is a list with one entry for each situation, and the law of the move for it. -/
noncomputable def asModel : Reactions ι St Ar Unit where
  may _ := [()]
  law i x a _ := (N.base.model i).moveLawOf x a

variable {N R}

/-- This obeys the laws of what the humans may do.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `hN`: the laws of the hierarchy
* `hS`: the signs of the metric, and laws that are probabilities

The result is `Reactions.Ok`. -/
theorem asModel_ok (hN : N.Ok) (hS : N.Sound) : N.asModel.Ok N where
  ne_nil _ _ := List.cons_ne_nil _ _
  prob ix _ hs a ha _ _ := hS.move ix.1 ix.2 hs.2 a ha
  leads
    | [], _, _, _, _, _ => trivial
    | ix :: up, hs, a, ha, _, _ => fun m hm => hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm

/-- The mean after an action is then the one of the model.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `f`: a number for each situation
* `s`: the situation
* `a`: the action

The result is an equation. -/
theorem after_asModel (f : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) :
    N.asModel.after f s a () = N.after f s a := rfl

/-- If the humans do what the model says, the least mean damage is the worst case and the best case
at once.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `h`: the damage of each situation at the end

The result is two equations. -/
theorem leastEnd_eq (h : Sit ι St → ℝ) :
    N.leastEnd h = N.worst N.asModel h ∧ N.leastEnd h = N.helped N.asModel h := ⟨rfl, rfl⟩

/-- The same for what an action adds to it.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `h`: the damage of each situation at the end

The result is two equations. -/
theorem riseEnd_eq (h : Sit ι St → ℝ) :
    N.riseEnd h = N.worstRise N.asModel h ∧ N.riseEnd h = N.helpRise N.asModel h := ⟨rfl, rfl⟩

/-- No charge is negative, and the charge is at least the part of each damage.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `R`: what the humans may do (implicit)
* `hN`: the laws of the hierarchy
* `hR`: the laws of what the humans may do
* `l`: the damages at the end, with their strengths
* `s`, `hs`: a situation where the robot chooses
* `a`, `ha`: an action of the menu

The result is these two facts. -/
theorem worstCharge_nonneg (hN : N.Ok) (hR : R.Ok N) (l : Damages (Sit ι St)) {s : Sit ι St}
    (hs : N.Moves s) {a : Ar} (ha : a ∈ N.base.menuAt s) :
    0 ≤ N.worstCharge R l s a ∧
      ∀ x ∈ l, (x.1 : ℝ) * N.worstRise R x.2 s a ≤ N.worstCharge R l s a := by
  have h : ∀ y ∈ l.map fun x => (x.1 : ℝ) * N.worstRise R x.2 s a, 0 ≤ y := fun y hy => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact mul_nonneg x.1.2 ((worstRise_nonneg hN hR hs).1 a ha)
  exact ⟨List.sum_nonneg h, fun x hx => List.single_le_sum h _ (List.mem_map.2 ⟨x, hx, rfl⟩)⟩

section rounds

variable {F : Finset (Sit ι St)} {harmful : Sit ι St → Bool}

/-- The damages of the situations in a set.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `F`: finitely many situations
* `l`: the damages at the end, with their strengths

The result is a list of the same length. -/
def onto (F : Finset (Sit ι St)) (l : Damages (Sit ι St)) : Damages {s // s ∈ F} :=
  l.map fun x => (x.1, fun y => x.2 y.1)

/-- In the play in rounds the humans may do what they may do on the hierarchy.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `R`: what the humans may do (implicit)
* `F`: finitely many situations (implicit)
* `harmful`: which situations count as harmful; nothing here depends on it (implicit)
* `hR`: the laws of what the humans may do

The result is that this list obeys the laws. -/
theorem may_all (hR : R.Ok N) : (N.rounds R F harmful).May fun x => N.roundMay R.may x.1 :=
  may_rounds fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩

/-- Before a move, the worst and the best mean are the same in both plays.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `R`: what the humans may do (implicit)
* `F`: finitely many situations (implicit)
* `harmful`: which situations count as harmful; nothing here depends on it (implicit)
* `hR`: the laws of what the humans may do
* `hF`: no play leaves them (`OpenHier.Closed`)
* `x`, `hs`: a situation of the set where the robot chooses
* `a`, `ha`: an action of the menu
* `f`: a number for each situation

The result is two equations. -/
theorem rate_move (hR : R.Ok N) (hF : N.Closed R F) {x : {s // s ∈ F}} (hs : N.Moves x.1) {a : Ar}
    (ha : a ∈ N.base.menuAt x.1) (f : Sit ι St → ℝ) :
    (N.rounds R F harmful).afterWorst (fun x => N.roundMay R.may x.1) (fun y => f y.1) x (some a) =
        R.afterWorst f x.1 a ∧
      (N.rounds R F harmful).afterHelp (fun x => N.roundMay R.may x.1) (fun y => f y.1) x (some a) =
        R.afterHelp f x.1 a := by
  constructor
  · show lmax _ (N.roundMay R.may x.1) = _
    rw [(round_move (R := R) hs.1 R.may).2.2, lmax_image]
    exact lmax_congr _ fun c hc => expect_move hF hR hs ha hc fun _ _ => rfl
  · show lmin _ (N.roundMay R.may x.1) = _
    rw [(round_move (R := R) hs.1 R.may).2.2, lmin_image]
    exact lmin_congr _ fun c hc => expect_move hF hR hs ha hc fun _ _ => rfl

/-- Before a hand-over, the worst and the best mean in the play in rounds are the mean over the
hand-over.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `R`: what the humans may do (implicit)
* `F`: finitely many situations (implicit)
* `harmful`: which situations count as harmful; nothing here depends on it (implicit)
* `hN`: the laws of the hierarchy
* `hF`: no play leaves them (`OpenHier.Closed`)
* `x`, `μ`, `hμ`: a situation of the set from which another model takes over, and the law of the
  situation there
* `f`: a number for each situation

The result is two equations. -/
theorem rate_hand (hN : N.Ok) (hF : N.Closed R F) {x : {s // s ∈ F}} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand x.1 = some μ) (f : Sit ι St → ℝ) :
    (N.rounds R F harmful).afterWorst (fun x => N.roundMay R.may x.1) (fun y => f y.1) x none =
        Meas.expect μ f ∧
      (N.rounds R F harmful).afterHelp (fun x => N.roundMay R.may x.1) (fun y => f y.1) x none =
        Meas.expect μ f := by
  constructor
  · show lmax _ (N.roundMay R.may x.1) = _
    rw [(round_hand (R := R) hμ R.may).2.2]
    exact expect_hand hF hN hμ none [none] fun _ _ => rfl
  · show lmin _ (N.roundMay R.may x.1) = _
    rw [(round_hand (R := R) hμ R.may).2.2]
    exact expect_hand hF hN hμ none [none] fun _ _ => rfl

/-- **The least mean damage that the robot can promise is the same in both plays**, and so is the
least one that can be reached if the humans help.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `R`: what the humans may do (implicit)
* `F`: finitely many situations (implicit)
* `harmful`: which situations count as harmful; nothing here depends on it (implicit)
* `hN`: the laws of the hierarchy
* `hS`: the signs of the metric, and laws that are probabilities
* `hR`: the laws of what the humans may do
* `hF`: no play leaves them (`OpenHier.Closed`)
* `h`: the damage of each situation at the end
* `x`: a situation of the set

The result is two equations. -/
theorem least_rounds (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F)
    (h : Sit ι St → ℝ) (x : {s // s ∈ F}) :
    (Appraisal.worst (rounds_ok (harmful := harmful) hN hS hR hF) (may_all hR)).least
        (fun y => h y.1) x = N.worst R h x.1 ∧
      (Appraisal.help (rounds_ok (harmful := harmful) hN hS hR hF) (may_all hR)).least
        (fun y => h y.1) x = N.helped R h x.1 := by
  constructor
  · refine (Appraisal.eq_least (Φ := fun y => N.worst R h y.1) (fun y hy => ?_)
      (fun y hy => ?_) x).symm
    · exact worst_edge ((terminal_rounds y).1 hy).1 ((terminal_rounds y).1 hy).2
    · rcases (terminal_rounds y).2 hy with ⟨μ, hμ⟩ | hs
      · refine (worst_hand hN hμ).trans ?_
        show _ = lmin _ (N.roundMenu y.1)
        rw [(round_hand (R := R) hμ R.may).1]
        exact (rate_hand hN hF hμ (N.worst R h)).1.symm
      · refine (worst_move hR hs).trans ?_
        show _ = lmin _ (N.roundMenu y.1)
        rw [(round_move (R := R) hs.1 R.may).1, lmin_image]
        exact lmin_congr _ fun a ha => (rate_move hR hF hs (Finset.mem_toList.1 ha) _).1.symm
  · refine (Appraisal.eq_least (Φ := fun y => N.helped R h y.1) (fun y hy => ?_)
      (fun y hy => ?_) x).symm
    · exact helped_edge ((terminal_rounds y).1 hy).1 ((terminal_rounds y).1 hy).2
    · rcases (terminal_rounds y).2 hy with ⟨μ, hμ⟩ | hs
      · refine (helped_hand hN hμ).trans ?_
        show _ = lmin _ (N.roundMenu y.1)
        rw [(round_hand (R := R) hμ R.may).1]
        exact (rate_hand hN hF hμ (N.helped R h)).2.symm
      · refine (helped_move hR hs).trans ?_
        show _ = lmin _ (N.roundMenu y.1)
        rw [(round_move (R := R) hs.1 R.may).1, lmin_image]
        exact lmin_congr _ fun a ha => (rate_move hR hF hs (Finset.mem_toList.1 ha) _).2.symm

/-- **The charges are the same in both plays**, for every list of damages, by the worst and by the
best that the humans may do; and a hand-over costs nothing.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `R`: what the humans may do (implicit)
* `F`: finitely many situations (implicit)
* `harmful`: which situations count as harmful; nothing here depends on it (implicit)
* `hN`: the laws of the hierarchy
* `hS`: the signs of the metric, and laws that are probabilities
* `hR`: the laws of what the humans may do
* `hF`: no play leaves them (`OpenHier.Closed`)
* `l`: the damages at the end, with their strengths
* `x`: a situation of the set

The result is these facts, first for a hand-over, then for a move. -/
theorem charge_rounds (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F)
    (l : Damages (Sit ι St)) (x : {s // s ∈ F}) :
    (∀ μ, N.base.hand x.1 = some μ →
      (Appraisal.worst (rounds_ok (harmful := harmful) hN hS hR hF) (may_all hR)).charge
          (onto F l) x none = 0 ∧
        (Appraisal.help (rounds_ok (harmful := harmful) hN hS hR hF) (may_all hR)).charge
          (onto F l) x none = 0) ∧
    (N.Moves x.1 → ∀ a ∈ N.base.menuAt x.1,
      (Appraisal.worst (rounds_ok (harmful := harmful) hN hS hR hF) (may_all hR)).charge
          (onto F l) x (some a) = N.worstCharge R l x.1 a ∧
        (Appraisal.help (rounds_ok (harmful := harmful) hN hS hR hF) (may_all hR)).charge
          (onto F l) x (some a) = N.helpCharge R l x.1 a) := by
  have e1 : ∀ h : Sit ι St → ℝ,
      (Appraisal.worst (rounds_ok (harmful := harmful) hN hS hR hF) (may_all hR)).least
        (fun y => h y.1) = fun y => N.worst R h y.1 := fun h => funext fun y =>
    (least_rounds hN hS hR hF h y).1
  have e2 : ∀ h : Sit ι St → ℝ,
      (Appraisal.help (rounds_ok (harmful := harmful) hN hS hR hF) (may_all hR)).least
        (fun y => h y.1) = fun y => N.helped R h y.1 := fun h => funext fun y =>
    (least_rounds hN hS hR hF h y).2
  refine ⟨fun μ hμ => ⟨?_, ?_⟩, fun hs a ha => ⟨?_, ?_⟩⟩
  · refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
    refine mul_eq_zero_of_right _ ?_
    show Appraisal.rise _ _ x none = 0
    rw [e1 w.2, Appraisal.rise, sub_eq_zero]
    exact (rate_hand hN hF hμ (N.worst R w.2)).1.trans (worst_hand hN hμ).symm
  · refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
    refine mul_eq_zero_of_right _ ?_
    show Appraisal.rise _ _ x none = 0
    rw [e2 w.2, Appraisal.rise, sub_eq_zero]
    exact (rate_hand hN hF hμ (N.helped R w.2)).2.trans (helped_hand hN hμ).symm
  · rw [Appraisal.charge, onto, List.map_map, worstCharge]
    refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
    show _ * Appraisal.rise _ _ x (some a) = _
    rw [e1 w.2, Appraisal.rise]
    exact congrArg (fun r => (w.1 : ℝ) * (r - N.worst R w.2 x.1))
      (rate_move hR hF hs ha (N.worst R w.2)).1
  · rw [Appraisal.charge, onto, List.map_map, helpCharge]
    refine congrArg List.sum (List.map_congr_left fun w _ => ?_)
    show _ * Appraisal.rise _ _ x (some a) = _
    rw [e2 w.2, Appraisal.rise]
    exact congrArg (fun r => (w.1 : ℝ) * (r - N.helped R w.2 x.1))
      (rate_move hR hF hs ha (N.helped R w.2)).2

/-- If the humans do what the model says, the mean over the prediction is the worst case, in the
play in rounds.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `F`: finitely many situations (implicit)
* `harmful`: which situations count as harmful; nothing here depends on it (implicit)
* `x`: a situation of the set
* `a`: an action, or none at a hand-over
* `f`: a number for each situation of the set

The result is an equation. -/
theorem rate_model (x : {s // s ∈ F}) (a : Option Ar) (f : {s // s ∈ F} → ℝ) :
    (nextLaw (N.rounds N.asModel F harmful).model (N.rounds N.asModel F harmful).model.joint x
        a).expect f =
      (N.rounds N.asModel F harmful).afterWorst (fun x => N.roundMay N.asModel.may x.1) f x a := by
  have e : (nextLaw (N.rounds N.asModel F harmful).model
      (N.rounds N.asModel F harmful).model.joint x a).expect f =
      ((N.rounds N.asModel F harmful).model.trans x a
        ((N.roundMay N.asModel.may x.1).headD [])).expect f := by
    rw [nextLaw]
    exact (FinDist.expect_bind _ _ _).trans (FinDist.expect_pure _ _)
  rw [e, Proposal.afterWorst]
  cases h : N.base.hand x.1 with
  | some μ =>
    rw [(round_hand (R := N.asModel) h N.asModel.may).2.2]
    rfl
  | none =>
    rw [(round_move (R := N.asModel) h N.asModel.may).2.2]
    rfl

/-- **The least mean damage of the model is the same in both plays**, if the humans do what the
model says.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `F`: finitely many situations (implicit)
* `harmful`: which situations count as harmful; nothing here depends on it (implicit)
* `hN`: the laws of the hierarchy
* `hS`: the signs of the metric, and laws that are probabilities
* `hF`: no play leaves them (`OpenHier.Closed`)
* `h`: the damage of each situation at the end
* `x`: a situation of the set

The result is an equation. -/
theorem damage_rounds (hN : N.Ok) (hS : N.Sound) (hF : N.Closed N.asModel F) (h : Sit ι St → ℝ)
    (x : {s // s ∈ F}) :
    (N.rounds N.asModel F harmful).leastDamage (fun y => h y.1) x = N.leastEnd h x.1 := by
  have hR := asModel_ok hN hS
  have hD := rounds_ok (harmful := harmful) hN hS hR hF
  rw [← congrFun (Appraisal.mean_eq hD fun y => h y.1).1 x, (leastEnd_eq h).1,
    ← (least_rounds (harmful := harmful) hN hS hR hF h x).1]
  refine Appraisal.eq_least (fun y hy => Appraisal.least_end _ hy) (fun y hy => ?_) x
  rw [Appraisal.least_step _ hy]
  exact lmin_congr _ fun a _ => rate_model y a _

/-- The harms among the situations of a set.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `F`: finitely many situations
* `l`: harms, with their strengths

The result is a list of the same length. -/
def inside (F : Finset (Sit ι St)) (l : Harms (Sit ι St)) : Harms {s // s ∈ F} :=
  l.map fun x => (x.1, fun y => x.2 y.1)

/-- As damages, the harms of the set are those of the hierarchy, one by one and together.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `F`: finitely many situations
* `l`: harms, with their strengths

The result is two equations. -/
theorem onto_harms (F : Finset (Sit ι St)) (l : Harms (Sit ι St)) :
    onto F (asDamages l) = asDamages (inside F l) ∧
      onto F [(1, totalDamage l)] = [(1, totalDamage (inside F l))] := by
  constructor
  · rw [onto, asDamages, asDamages, inside, List.map_map, List.map_map]
    rfl
  · refine congrArg (fun f => [((1 : ℝ≥0), f)]) (funext fun y => ?_)
    show totalDamage l y.1 = totalDamage (inside F l) y
    rw [totalDamage, totalDamage, inside, List.map_map]
    rfl

/-- Every list of harms of the play in rounds comes from a list on the hierarchy.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `F`: finitely many situations
* `l`: harms among the situations of the set, with their strengths

The result is the list on the hierarchy. -/
theorem inside_onto (F : Finset (Sit ι St)) (l : Harms {s // s ∈ F}) :
    ∃ l' : Harms (Sit ι St), inside F l' = l := by
  classical
  refine ⟨l.map fun x => (x.1, fun s => if h : s ∈ F then x.2 ⟨s, h⟩ else false), ?_⟩
  rw [inside, List.map_map]
  have e : ∀ x ∈ l, ((x.1, fun y : {s // s ∈ F} =>
      if h : y.1 ∈ F then x.2 ⟨y.1, h⟩ else false) : ℝ≥0 × ({s // s ∈ F} → Bool)) = id x :=
    fun x _ => Prod.ext rfl (funext fun y => dite_eq_left y.2)
  exact (List.map_congr_left e).trans (List.map_id l)

/-- **The charges with the model's prediction are the same in both plays**, one by one and together.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy, with everything the robot reads (implicit)
* `F`: finitely many situations (implicit)
* `harmful`: which situations count as harmful; nothing here depends on it (implicit)
* `hN`: the laws of the hierarchy
* `hS`: the signs of the metric, and laws that are probabilities
* `hF`: no play leaves them (`OpenHier.Closed`)
* `l`: harms, with their strengths
* `x`, `hs`: a situation of the set where the robot chooses
* `a`, `ha`: an action of the menu

The result is two equations. -/
theorem chargeEnd_rounds (hN : N.Ok) (hS : N.Sound) (hF : N.Closed N.asModel F)
    (l : Harms (Sit ι St)) {x : {s // s ∈ F}} (hs : N.Moves x.1) {a : Ar}
    (ha : a ∈ N.base.menuAt x.1) :
    (N.rounds N.asModel F harmful).chargeEach (inside F l) x (some a) = N.chargeEachEnd l x.1 a ∧
      (N.rounds N.asModel F harmful).chargeAll (inside F l) x (some a) =
        N.chargeAllEnd l x.1 a := by
  have key : ∀ h : Sit ι St → ℝ, (N.rounds N.asModel F harmful).riseOf
      ((N.rounds N.asModel F harmful).leastDamage fun y => h y.1) x (some a) =
        N.riseEnd h x.1 a := fun h => by
    have e : (N.rounds N.asModel F harmful).leastDamage (fun y => h y.1) =
        fun y => N.leastEnd h y.1 := funext (damage_rounds hN hS hF h)
    rw [e, Proposal.riseOf, riseEnd]
    exact congrArg (· - N.leastEnd h x.1) ((rate_model x (some a) _).trans
      (rate_move (asModel_ok hN hS) hF hs ha (N.leastEnd h)).1)
  constructor
  · rw [Proposal.chargeEach, inside, List.map_map, chargeEachEnd]
    exact congrArg List.sum (List.map_congr_left fun w _ =>
      congrArg ((w.1 : ℝ) * ·) (key (inSet w.2)))
  · have e : totalDamage (inside F l) = fun y => totalDamage l y.1 := funext fun y => by
      rw [totalDamage, totalDamage, inside, List.map_map]
      rfl
    rw [Proposal.chargeAll, e]
    exact key (totalDamage l)

end rounds

end OpenHier

namespace HierProposal

open OpenHier

variable {D : HierProposal H A Ar B Γ Θ ι St} {R : Reactions ι St Ar C}

/-- **How great each damage is under the rule, whatever the humans do**: times its strength, its
mean is at most what the robot could promise, plus `k(s)·(α·U + log n)/b_R`. If the list has one
entry for each harm, each harm keeps to its own bound; if its entry is the total damage, the total
damage does; and with both, both hold.

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer can do, what the humans can do in one move, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data (implicit)
* `R`: what the humans may do (implicit)
* `[Fintype H]`: finitely many humans
* `hD`, `hS`: the laws of the data and the signs of the metric
* `hR`: the laws of what the humans may do
* `b`, `hα`, `hG`, `hb`, `hs'`, `hR'`: the strengths, not negative; that of harm is positive
* `κ`, `ε`, `r`, `m`: as in `cost`
* `l`: the damages at the end, with their strengths (implicit)
* `p`, `hp`: a policy that obeys the rule with this charge
* `U`, `hU`, `n`, `hn`, `h`: as in `play_cost`
* `k`, `hk`: a bound of the number of choices that are still to come, whatever the humans do
* `ν`, `hν`: how the humans behave; they do what they may do
* `x`, `hx`: one entry of the list: a strength and a damage
* `s`, `past`: the situation, and what has happened before

The result is an inequality. -/
theorem play_worstCharge [Fintype H] (hD : D.Ok) (hS : D.hier.Sound) (hR : R.Ok D.hier)
    {b : Strengths} (hα : 0 ≤ b.alpha) (hG : 0 ≤ b.aspire) (hb : ∀ x, 0 ≤ b.power x)
    (hs' : 0 ≤ b.steer) (hR' : 0 < b.harm) {κ : ℕ} {ε : ℝ} {l : Damages (Sit ι St)}
    {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ}
    (hp : D.Obeys b κ ε (fun _ => D.hier.worstCharge R l) r m p) {U : ℝ} (hU : 0 ≤ U) {n : ℕ}
    (hn : 1 ≤ n)
    (h : ∀ s, D.hier.Moves s → ∃ a, D.KeepsAll κ ε (fun _ => D.hier.worstCharge R l) r m p U n s a)
    {k : Sit ι St → ℕ} (hk : R.Choices D.hier k) {ν : HierPeople ι St Ar C}
    (hν : R.Within D.hier ν) {x : ℝ≥0 × (Sit ι St → ℝ)} (hx : x ∈ l) (s : Sit ι St)
    (past : List (Sit ι St × Option (Ar × C × ℝ))) :
    (x.1 : ℝ) * D.hier.play R ν p x.2 (fun _ _ => 0) s past ≤
      x.1 * D.hier.worst R x.2 s + k s * ((b.alpha * U + Real.log n) / b.harm) := by
  have hq : D.hier.Laws p := fun s hs => (hp s hs).1
  have hB : 0 ≤ (b.alpha * U + Real.log n) / b.harm :=
    div_nonneg (add_nonneg (mul_nonneg hα hU) (Real.log_nonneg (by exact_mod_cast hn))) hR'.le
  rcases eq_or_lt_of_le x.1.2 with h0 | h0
  · have h0' : (x.1 : ℝ) = 0 := h0.symm
    rw [h0', zero_mul, zero_mul, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) hB
  · have h0' : 0 < (x.1 : ℝ) := h0
    have h1 := play_le_worst (e := x.2) hD.hier hS hR hν hq s past
    have h2 := play_sum_le hD.hier hS hR hν hq hk (ℓ := D.hier.worstRise R x.2)
      (div_nonneg hB h0'.le) (fun s hs => by
        rw [le_div_iff₀ h0']
        have h3 := mean_harm_le hα hG hb hs' hR' hp hs (h s hs)
        have h4 := meanAct_mono (hq s hs)
          (f := fun a => (x.1 : ℝ) * D.hier.worstRise R x.2 s a + 0 * 0)
          (g := D.hier.worstCharge R l s) fun a ha => by
            rw [mul_zero, add_zero]
            exact (worstCharge_nonneg hD.hier hR l hs ha).2 x hx
        rw [meanAct_lin] at h4
        linarith) s past
    have h5 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add le_rfl h2)) h0'.le
    have h6 : (x.1 : ℝ) * (k s * ((b.alpha * U + Real.log n) / b.harm / x.1)) =
        k s * ((b.alpha * U + Real.log n) / b.harm) := by
      field_simp
    linarith

/-- **Exactly one policy obeys the rule with a charge for several damages** by the worst that the
humans may do, if the reference and the cap read later choices only.

* `H`, `A`, `Ar`, `B`, `C`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's
  actions, what the overseer can do, what the humans can do in one move, the goals that the
  principal may have at present, the types that the principal may have, the names of the models, the
  states of each model (implicit)
* `D`: the data (implicit)
* `R`: what the humans may do (implicit)
* `[Fintype H]`: finitely many humans
* `hD`: the laws of the data
* `b`: how strongly each part counts
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `l`: the damages at the end, with their strengths
* `r`, `m`, `hr`, `hm`: the reference and the cap, which read later choices only

The result is a policy that obeys the rule, and every other one agrees with it wherever the robot
chooses. -/
theorem worst_several_exactly_one [Fintype H] (hD : D.Ok) (b : Strengths) (κ : ℕ) (ε : ℝ)
    (l : Damages (Sit ι St)) {r m : (Sit ι St → Ar → ℝ) → Sit ι St → ℝ}
    (hr : D.hier.LaterOnly fun p s _ => r p s) (hm : D.hier.LaterOnly fun p s _ => m p s) :
    ∃ p, D.Obeys b κ ε (fun _ => D.hier.worstCharge R l) r m p ∧
      ∀ p', D.Obeys b κ ε (fun _ => D.hier.worstCharge R l) r m p' →
        ∀ s, D.hier.Moves s → p' s = p s :=
  const_exactly_one hD b κ ε _ hr hm

end HierProposal

end SafeAgents
