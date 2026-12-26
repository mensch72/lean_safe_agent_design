import Trial.Rules.HierRounds
import Trial.Rules.HierWorstRule
import Trial.Rules.ProposalKnownDegree

/-!
# Contributions to harm on a hierarchy of models are degrees of responsibility (trial)

What an action contributes to a harm can be read in several ways if the humans decide for themselves
(`Trial/Rules/HierWorstRule.lean`). Here a play on a hierarchy of models is unrolled into a tree
(`OpenHier.playTree`): a decision of the robot, one of the humans, a draw of the landing; a
hand-over is a draw of its own. At every node of this tree, for example at each end of the play, the
sum of the contributions along the way is a backward degree of responsibility of the robot for the
harm in the library `Responsibility`:

* variant 1, guaranteed likelihood: the contributions by what nobody can undo (`helped_degree`);
* variant 2, minimax likelihood: those by what the robot can still promise (`worst_degree`);
* variant 3, risk taken: the risks (`risk_degree`);
* variant 4, negligence: the negligences (`negligence_degree`).

If the humans behave as the robot predicts, all four are the sum of the contributions in the first
reading of `Trial/Rules/HierProposal.lean` (`HierProposal.predicted_degree`).

The proofs use the model in rounds of `Trial/Rules/HierRounds.lean`, and the theorems on plays in
rounds in `Trial/Rules/ProposalWorstDegree.lean` and `Trial/Rules/ProposalKnownDegree.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definitions are
for review; nothing is adopted.
-/

namespace SafeAgents

open Hierarchy Constrained
open Responsibility (GTree Path OwnerMap InfoModel Rb_lbods Rb_quwods Rb_odquws Rb_odquwns lmin lmax
  lmin_congr lmax_congr)

variable {H A Ar C ι : Type} {St : ι → Type}

namespace Constrained.Proposal

variable {n : ℕ} {St Ar Ah Γ Θ : Type} {D : Proposal n St Ar Ah Γ Θ}
  {could could' : St → List (List Ah)}

/-- **What the humans may do at an end does not matter**: the value that the robot can guarantee
reads the lists before the end only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `could'`, `h`: another list that agrees with it before the end
* `s`: the state

The result is an equation. -/
theorem worstHarm_congr (hD : D.Ok) (hC : D.May could)
    (h : ∀ s, D.model.terminal s = false → could s = could' s) (s : St) :
    D.worstHarm could s = D.worstHarm could' s := by
  have hC' : D.May could' :=
    ⟨fun s hs => h s hs ▸ hC.ne_nil s hs, fun s hs => h s hs ▸ hC.joint s hs⟩
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [worstHarm_end _ hs, worstHarm_end _ hs]
    | false =>
      rw [worstHarm_step hD hC hs, worstHarm_step hD hC' hs]
      refine lmin_congr _ fun a ha => ?_
      show lmax _ (could s) = lmax _ (could' s)
      rw [h s hs]
      exact lmax_congr _ fun as has => FinDist.expect_congr _ _ _ fun q hq hw => ih _
        (hD.wf.form.rank_lt s hs a ha as (hC'.joint s hs as has) q.1 ⟨q.2, hq, hw⟩) q.1 rfl

/-- **The robot's choices on the way to a node** are choices before the end, from the robot's menu.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `T`, `hT`: a tree at a node of the tree of a play
* `p`: the way
* `c`, `hc`: a choice on it

The result is a pair of facts. -/
theorem moves_ok [DecidableEq St] [Fintype St] (hD : D.Ok) (hC : D.May could)
    {T : GTree (D.peopleSig could) St ℝ} (hT : OfPeople D could T) (p : Path T) {c : St × Ar}
    (hc : c ∈ D.moves could p) :
    D.model.terminal c.1 = false ∧ c.2 ∈ D.model.robotMenu c.1 := by
  obtain ⟨x, -, e⟩ := List.mem_filterMap.1 hc
  rcases (people_cases hD hC (hT.subtree hD hC x.1) x.2).2 with ⟨h1, -⟩ | ⟨s, i, a, hm⟩
  · exact absurd (h1.symm.trans e) (Option.some_ne_none _).symm
  · have h1 : D.moved could x.2 = some (s, a) := by
      rw [moved, hm.act]
      show (D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]?.map _ = _
      rw [hm.get]
      rfl
    obtain rfl := Option.some.inj (h1.symm.trans e)
    exact ⟨hm.go, List.mem_of_getElem? hm.get⟩

end Constrained.Proposal

namespace OpenHier

variable {N : OpenHier H A Ar ι St} {R : Reactions ι St Ar C} {F : Finset (Sit ι St)}
  {harmful : Sit ι St → Bool}

/-! ### The contributions of single actions -/

/-- a sum over the entries that are actions; the other entries are the hand-overs.

* `Ar`, `ι`, `St`: the robot's actions, the names of the models, the states of each model (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `g`: a number for each situation and action
* `l`: a list of states with their entries

The result is an equation. -/
theorem sum_actions (g : Sit ι St → Ar → ℝ) (l : List ({s // s ∈ F} × Option Ar)) :
    (l.map fun c => (c.2.map (g c.1.1)).getD 0).sum =
      ((l.filterMap fun c => c.2.map fun a => (c.1.1, a)).map fun c => g c.1 c.2).sum :=
  sum_filterMap l fun c _ => by cases c.2 <;> rfl

/-- the ways in which the humans may answer in rounds are the ways on the hierarchy.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hg`: `∀ {c c' : ↥F → List (List (Option C))}, (N.rounds R F harmful).May c → (∀ (x : ↥F),
  (N.rounds R F harmful).model.terminal x = false → c x = c' x) → g c = g c'`
* `hR`: the laws of what the humans may do
* `s₀`, `h₀`: some situation where the robot chooses
* `g`: a number for each list of what the humans may do in rounds, which reads it before the end
  only (`hg`)

The result is an equation of two sets of numbers: for each way `x` on the hierarchy the lists in
rounds are the ones with the single entry `x(s)`. -/
theorem image_ways (hR : R.Ok N) {s₀ : Sit ι St} (h₀ : N.Moves s₀)
    {g : ({s // s ∈ F} → List (List (Option C))) → ℝ}
    (hg : ∀ {c c' : {s // s ∈ F} → List (List (Option C))}, (N.rounds R F harmful).May c →
      (∀ x, (N.rounds R F harmful).model.terminal x = false → c x = c' x) → g c = g c') :
    (fun z : {s // s ∈ F} → List (Option C) => g fun x => [z x]) ''
        (N.rounds R F harmful).Answers (fun x => N.roundMay R.may x.1) =
      (fun y : Sit ι St → C => g fun x => N.roundMay (fun s => [y s]) x.1) '' R.Ways N := by
  classical
  obtain ⟨c₀, -, -⟩ := List.exists_cons_of_ne_nil (hR.ne_nil s₀ h₀)
  have hm : ∀ y ∈ R.Ways N, (N.rounds R F harmful).May fun x => N.roundMay (fun s => [y s]) x.1 :=
    fun y hy => may_rounds fun s hs =>
      ⟨List.cons_ne_nil _ _, fun c hc => List.mem_singleton.1 hc ▸ hy s hs⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    -- the way on the hierarchy that belongs to the answers in rounds
    let y : Sit ι St → C := fun s =>
      ((if h : s ∈ F then (z ⟨s, h⟩).headD none else none).getD ((R.may s).headD c₀))
    have hy : ∀ (x : {s // s ∈ F}) (c : C), z x = [some c] → y x.1 = c := fun x c e => by
      show ((if h : x.1 ∈ F then (z ⟨x.1, h⟩).headD none else none).getD _) = c
      rw [dite_eq_left x.2]
      show ((z x).headD none).getD _ = c
      rw [e]
      rfl
    have hy' : y ∈ R.Ways N := fun s hs => by
      by_cases h : s ∈ F
      · have h1 := hz ⟨s, h⟩ (rounds_go (.inr hs))
        change z ⟨s, h⟩ ∈ N.roundMay R.may s at h1
        rw [(round_move (R := R) hs.1 R.may).2.2] at h1
        obtain ⟨c, hc, e⟩ := List.mem_map.1 h1
        exact (hy ⟨s, h⟩ c e.symm).symm ▸ hc
      · show ((if h : s ∈ F then (z ⟨s, h⟩).headD none else none).getD ((R.may s).headD c₀)) ∈ _
        rw [dite_eq_right h]
        obtain ⟨c, l, e⟩ := List.exists_cons_of_ne_nil (hR.ne_nil s hs)
        show (R.may s).headD c₀ ∈ R.may s
        rw [e]
        exact List.mem_cons_self
    refine ⟨y, hy', hg (hm y hy') fun x hx => ?_⟩
    · have h1 : z x ∈ N.roundMay R.may x.1 := hz x hx
      rcases (terminal_rounds x).2 hx with ⟨μ, h⟩ | h
      · rw [(round_hand (R := R) h R.may).2.2] at h1
        rw [(round_hand (R := R) h _).2.2, List.mem_singleton.1 h1]
      · rw [(round_move (R := R) h.1 R.may).2.2] at h1
        obtain ⟨c, hc, e⟩ := List.mem_map.1 h1
        rw [(round_move (R := R) h.1 _).2.2, ← e]
        show [[some (y x.1)]] = _
        rw [hy x c e.symm]
  · rintro _ ⟨y, hy, rfl⟩
    refine ⟨fun x => (N.roundMay (fun s => [y s]) x.1).headD [], fun x hx => ?_,
      (hg (hm y hy) fun x hx => ?_).symm⟩
    · show (N.roundMay (fun s => [y s]) x.1).headD [] ∈ N.roundMay R.may x.1
      rcases (terminal_rounds x).2 hx with ⟨μ, h⟩ | h
      · rw [(round_hand (R := R) h R.may).2.2, (round_hand (R := R) h _).2.2]
        exact List.mem_singleton.2 rfl
      · rw [(round_move (R := R) h.1 R.may).2.2, (round_move (R := R) h.1 _).2.2]
        exact List.mem_map_of_mem (f := fun c => [some c]) (hy _ h)
    · show _ = [(N.roundMay (fun s => [y s]) x.1).headD []]
      rcases (terminal_rounds x).2 hx with ⟨μ, h⟩ | h
      · rw [(round_hand (R := R) h _).2.2]
        rfl
      · rw [(round_move (R := R) h.1 _).2.2]
        rfl

section Rise

variable (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F)
  (π : {s // s ∈ F} → FinDist ℝ (Option Ar))

include hN hS hR hF

/-- the value that the robot can guarantee, for any list that names what the humans may do before
the end.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`, `hR`, `hF`: the laws of the data and of what the humans may do; the set is not left
* `may`, `hm`: what the humans may do; a part of the list of `R`
* `could`, `hc`: the same in rounds, before the end
* `x`: the state

The result is an equation. -/
theorem worst_rounds_of {may : Sit ι St → List C}
    (hm : ∀ s, N.Moves s → may s ≠ [] ∧ ∀ c ∈ may s, c ∈ R.may s)
    {could : {s // s ∈ F} → List (List (Option C))}
    (hc : ∀ x, (N.rounds R F harmful).model.terminal x = false → N.roundMay may x.1 = could x)
    (x : {s // s ∈ F}) : (N.rounds R F harmful).worstHarm could x =
      N.worst { R with may := may } (atHarm harmful) x.1 :=
  (Proposal.worstHarm_congr (rounds_ok hN hS hR hF) (may_rounds hm) hc x).symm.trans
    (worst_rounds hN hS hR hF hm x)

/-- **The rise of the guaranteed value is the same in rounds**, and a hand-over has the rise 0.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`, `hR`, `hF`: the laws of the data and of what the humans may do; the set is not left
* `π`: a policy; it is not read
* `may`, `hm`: what the humans may do; a part of the list of `R`
* `could`, `hc`: the same in rounds, before the end
* `x`, `hx`: a state that is not terminal
* `o`, `ho`: an entry of the robot's menu in rounds

The result is an equation. -/
theorem worstRise_rounds {may : Sit ι St → List C}
    (hm : ∀ s, N.Moves s → may s ≠ [] ∧ ∀ c ∈ may s, c ∈ R.may s)
    {could : {s // s ∈ F} → List (List (Option C))}
    (hc : ∀ x, (N.rounds R F harmful).model.terminal x = false → N.roundMay may x.1 = could x)
    {x : {s // s ∈ F}} (hx : (N.rounds R F harmful).model.terminal x = false) {o : Option Ar}
    (ho : o ∈ N.roundMenu x.1) : (N.rounds R F harmful).harmWorst could π x o =
      (o.map (N.worstRise { R with may := may } (atHarm harmful) x.1)).getD 0 := by
  have hW := worst_rounds_of (harmful := harmful) hN hS hR hF hm hc
  show lmax _ (could x) - _ = _
  rw [← hc x hx, hW x]
  rcases (terminal_rounds x).2 hx with ⟨μ, h⟩ | h
  · rw [(round_hand (R := R) h may).1] at ho
    obtain rfl := List.mem_singleton.1 ho
    rw [(round_hand (R := R) h may).2.2, worst_hand hN h]
    exact sub_eq_zero.2 (expect_hand hF hN h none [none] fun y _ => hW y)
  · rw [(round_move (R := R) h.1 may).1] at ho
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ho
    rw [(round_move (R := R) h.1 may).2.2, lmax_image]
    exact congrArg (· - _) (lmax_congr _ fun c h' => expect_move hF hR h (Finset.mem_toList.1 ha)
      ((hm _ h).2 c h') fun y _ => hW y)

/-- **The rise of the value with help is the same in rounds**, and a hand-over has the rise 0.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`, `hR`, `hF`: the laws of the data and of what the humans may do; the set is not left
* `π`: a policy; it is not read
* `x`, `hx`: a state that is not terminal
* `o`, `ho`: an entry of the robot's menu in rounds

The result is an equation. -/
theorem helpRise_rounds {x : {s // s ∈ F}}
    (hx : (N.rounds R F harmful).model.terminal x = false) {o : Option Ar}
    (ho : o ∈ N.roundMenu x.1) :
    (N.rounds R F harmful).harmHelped (fun x => N.roundMay R.may x.1) π x o =
      (o.map (N.helpRise R (atHarm harmful) x.1)).getD 0 := by
  have hW := helped_rounds (harmful := harmful) hN hS hR hF
  show lmin _ (N.roundMay R.may x.1) - _ = _
  rw [hW x]
  rcases (terminal_rounds x).2 hx with ⟨μ, h⟩ | h
  · rw [(round_hand (R := R) h R.may).1] at ho
    obtain rfl := List.mem_singleton.1 ho
    rw [(round_hand (R := R) h R.may).2.2, helped_hand hN h]
    exact sub_eq_zero.2 (expect_hand hF hN h none [none] fun y _ => hW y)
  · rw [(round_move (R := R) h.1 R.may).1] at ho
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ho
    rw [(round_move (R := R) h.1 R.may).2.2, lmin_image]
    exact congrArg (· - _) (lmin_congr _ fun c h' => expect_move hF hR h (Finset.mem_toList.1 ha) h'
      fun y _ => hW y)

/-- **The risk of an action is the same in rounds**, and a hand-over has the risk 0.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`, `hR`, `hF`: the laws of the data and of what the humans may do; the set is not left
* `π`: a policy; it is not read
* `x`, `hx`: a state that is not terminal
* `o`, `ho`: an entry of the robot's menu in rounds

The result is an equation. -/
theorem riskRise_rounds {x : {s // s ∈ F}}
    (hx : (N.rounds R F harmful).model.terminal x = false) {o : Option Ar}
    (ho : o ∈ N.roundMenu x.1) :
    (N.rounds R F harmful).harmRisk (fun x => N.roundMay R.may x.1) π x o =
      (o.map (N.riskRise R (atHarm harmful) x.1)).getD 0 := by
  have hD := rounds_ok (harmful := harmful) hN hS hR hF
  have hC : (N.rounds R F harmful).May fun x => N.roundMay R.may x.1 :=
    may_rounds fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩
  rcases (terminal_rounds x).2 hx with ⟨μ, h⟩ | h
  · -- a hand-over: every way has the rise 0
    rw [(round_hand (R := R) h R.may).1] at ho
    obtain rfl := List.mem_singleton.1 ho
    have h1 : ∀ z ∈ (N.rounds R F harmful).Answers (fun x => N.roundMay R.may x.1),
        (N.rounds R F harmful).harmWorst (fun x => [z x]) π x none = 0 := fun z hz => by
      have hC' := hC.single hz
      show lmax _ [z x] - _ = _
      rw [Proposal.worstHarm_step hD hC' hx]
      show _ - lmin _ (N.roundMenu x.1) = _
      rw [(round_hand (R := R) h R.may).1]
      exact sub_self _
    refine (congrArg sSup ?_).trans (csSup_singleton (0 : ℝ))
    refine Set.Subset.antisymm (fun r hr => ?_) fun r hr => ?_
    · obtain ⟨z, hz, rfl⟩ := hr
      exact h1 z hz
    · obtain ⟨z, hz⟩ := Proposal.answers_nonempty hC
      exact ⟨z, hz, (h1 z hz).trans (Set.mem_singleton_iff.1 hr).symm⟩
  · obtain ⟨a, ha, rfl⟩ : ∃ a ∈ (N.base.menuAt x.1).toList, some a = o := by
      rw [(round_move (R := R) h.1 R.may).1] at ho
      exact List.mem_map.1 ho
    refine (congrArg sSup (image_ways (harmful := harmful) hR h (g := fun c =>
      (N.rounds R F harmful).harmWorst c π x (some a)) fun {c c'} hC hc => ?_)).trans ?_
    · have e : (N.rounds R F harmful).worstHarm c = (N.rounds R F harmful).worstHarm c' :=
        funext (Proposal.worstHarm_congr hD hC hc)
      show lmax _ (c x) - _ = lmax _ (c' x) - _
      rw [hc x hx, e]
    · refine congrArg sSup (Set.image_congr fun y hy => ?_)
      exact worstRise_rounds hN hS hR hF π (may := fun s => [y s])
        (fun s hs => ⟨List.cons_ne_nil _ _, fun c hc => List.mem_singleton.1 hc ▸ hy s hs⟩)
        (fun _ _ => rfl) hx ho

/-- **The negligence of an action is the same in rounds**, and a hand-over has the negligence 0.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`, `hR`, `hF`: the laws of the data and of what the humans may do; the set is not left
* `π`: a policy; it is not read
* `x`, `hx`: a state that is not terminal
* `o`, `ho`: an entry of the robot's menu in rounds

The result is an equation. -/
theorem excessRise_rounds {x : {s // s ∈ F}}
    (hx : (N.rounds R F harmful).model.terminal x = false) {o : Option Ar}
    (ho : o ∈ N.roundMenu x.1) :
    (N.rounds R F harmful).harmNegligence (fun x => N.roundMay R.may x.1) π x o =
      (o.map (N.excessRise R (atHarm harmful) x.1)).getD 0 := by
  have h1 : ∀ o ∈ N.roundMenu x.1, _ := fun o ho =>
    riskRise_rounds (harmful := harmful) hN hS hR hF π hx (o := o) ho
  show (N.rounds R F harmful).harmRisk _ π x o - lmin _ (N.roundMenu x.1) = _
  rw [h1 o ho, lmin_congr _ h1]
  rcases (terminal_rounds x).2 hx with ⟨μ, h⟩ | h
  · rw [(round_hand (R := R) h R.may).1] at ho ⊢
    obtain rfl := List.mem_singleton.1 ho
    exact sub_self _
  · rw [(round_move (R := R) h.1 R.may).1] at ho ⊢
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ho
    rw [lmin_image]
    rfl

end Rise

/-! ### The tree of a play, and the degrees -/

variable (N R F harmful) in
/-- **The tree of a play on a hierarchy of models.** Where the robot chooses there is a decision of
the robot, then one of the humans, then a draw of the landing. A hand-over is a draw of its own; in
front of it stand two decisions with one action each. A play ends at the edge. Two nodes of the
robot belong to one information set if the situation is the same, and so do two of the humans.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the hierarchy of models
* `R`: what the humans may do
* `F`: a finite set of situations that a play does not leave
* `harmful`: the harmful situations at the edge
* `n`: a bound of the number of rounds
* `x`: the situation at the start

The result is a tree whose ends carry the situation reached. -/
noncomputable def playTree [DecidableEq (Sit ι St)] (n : ℕ) (x : {s // s ∈ F}) :=
  (N.rounds R F harmful).peopleTree (fun x => N.roundMay R.may x.1) n x

variable (N R F harmful) in
/-- **The robot's choices on the way to a node of the tree.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the hierarchy of models
* `R`: what the humans may do
* `F`: a finite set of situations that a play does not leave
* `harmful`: the harmful situations at the edge
* `n`, `x`: a bound of the number of rounds, and the start
* `p`: the node

The result is a list: the situation and the action, one entry for each choice; a hand-over gives no
entry. -/
noncomputable def choicesTo [DecidableEq (Sit ι St)] {n : ℕ} {x : {s // s ∈ F}}
    (p : Path (N.playTree R F harmful n x)) : List (Sit ι St × Ar) :=
  ((N.rounds R F harmful).moves (fun x => N.roundMay R.may x.1) p).filterMap fun c =>
    c.2.map fun a => (c.1.1, a)

section Degree

variable [DecidableEq (Sit ι St)] {I : Type} [DecidableEq I]
  {ag : OwnerMap ((N.rounds R F harmful).peopleSig fun x => N.roundMay R.may x.1) I}
  {G : Responsibility.Group I} {IM : InfoModel I
    ((N.rounds R F harmful).peopleSig fun x => N.roundMay R.may x.1) {s // s ∈ F} ℝ}

/-- **The choices on the way to a node** are actions of the robot's menu in situations where it
chooses.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`, `hR`, `hF`: the laws of the data and of what the humans may do; the set is not left
* `n`, `x`, `hn`: the start, and a bound of its rank
* `p`: a node of the tree
* `c`, `hc`: a choice on the way to it

The result is a pair of facts. -/
theorem choices_ok (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F) {n : ℕ}
    {x : {s // s ∈ F}} (hn : N.base.rank x.1 ≤ n) (p : Path (N.playTree R F harmful n x))
    {c : Sit ι St × Ar} (hc : c ∈ N.choicesTo R F harmful p) :
    N.Moves c.1 ∧ c.2 ∈ N.base.menuAt c.1 := by
  have hD := rounds_ok (harmful := harmful) hN hS hR hF
  have hC : (N.rounds R F harmful).May fun x => N.roundMay R.may x.1 :=
    may_rounds fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩
  obtain ⟨⟨y, o⟩, h1, e⟩ := List.mem_filterMap.1 hc
  have h2 := Proposal.moves_ok hD hC (Proposal.ofPeople_tree hD hn) p h1
  obtain ⟨a, rfl, rfl⟩ := Option.map_eq_some_iff.1 e
  have h3 : some a ∈ N.roundMenu y.1 := h2.2
  rcases (terminal_rounds y).2 h2.1 with ⟨μ, h⟩ | h
  · rw [(round_hand (R := R) h R.may).1] at h3
    exact absurd (List.mem_singleton.1 h3) (Option.some_ne_none _)
  · rw [(round_move (R := R) h.1 R.may).1] at h3
    obtain ⟨b, hb, e'⟩ := List.mem_map.1 h3
    obtain rfl := Option.some.inj e'
    exact ⟨h, Finset.mem_toList.1 hb⟩

/-- the sum over the choices in rounds, by the contributions on the hierarchy.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `[DecidableEq (Sit ι St)]`: equality in `Sit ι St` can be decided
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`, `hR`, `hF`: the laws of the data and of what the humans may do; the set is not left
* `n`, `x`, `hn`: the start, and a bound of its rank
* `f`, `g`, `h`: a number for each choice in rounds and on the hierarchy; they agree
* `p`: a node of the tree

The result is an equation. -/
theorem sum_choices (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F) {n : ℕ}
    {x : {s // s ∈ F}} (hn : N.base.rank x.1 ≤ n) {f : {s // s ∈ F} → Option Ar → ℝ}
    {g : Sit ι St → Ar → ℝ} (h : ∀ y, (N.rounds R F harmful).model.terminal y = false →
      ∀ o ∈ N.roundMenu y.1, f y o = (o.map (g y.1)).getD 0)
    (p : Path (N.playTree R F harmful n x)) :
    (((N.rounds R F harmful).moves (fun x => N.roundMay R.may x.1) p).map fun c => f c.1 c.2).sum =
      ((N.choicesTo R F harmful p).map fun c => g c.1 c.2).sum := by
  have hD := rounds_ok (harmful := harmful) hN hS hR hF
  have hC : (N.rounds R F harmful).May fun x => N.roundMay R.may x.1 :=
    may_rounds fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩
  refine (congrArg List.sum (List.map_congr_left fun c hc => ?_)).trans (sum_actions g _)
  have h1 := Proposal.moves_ok hD hC (Proposal.ofPeople_tree hD hn) p hc
  exact h c.1 h1.1 c.2 h1.2

/-- **Variant 1, guaranteed likelihood**: at every node of the tree the sum of the contributions by
what nobody can undo, over the robot's choices on the way, is the backward degree of responsibility
of the robot for the harm in variant 1 of the library.

* `H`, `A`, `Ar`, `C`, `ι`, `St`, `I`: the players, the players' actions, the robot's actions, what
  the humans can do in one move, the names of the models, the states of each model, the players of
  the tree (implicit)
* `[DecidableEq (Sit ι St)]`, `[DecidableEq I]`: equality in `Sit ι St` can be decided; equality in
  `I` can be decided
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`: the laws of the data and the signs of the metric
* `hR`: the laws of what the humans may do
* `hF`: a play does not leave the set `F`
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans; for example the robot alone
* `n`, `x`, `hn`: the start, and a bound of its rank
* `p`: a node of the tree, for example an end of the play

The result is an equation. -/
theorem helped_degree (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F)
    (hG : ∀ x, ag (.inl x) ∈ G) (hP : ∀ x, ag (.inr x) ∉ G) {n : ℕ} {x : {s // s ∈ F}}
    (hn : N.base.rank x.1 ≤ n) (p : Path (N.playTree R F harmful n x)) :
    Rb_lbods ag G (N.rounds R F harmful).harmEvent (N.playTree R F harmful n x) p =
      ((N.choicesTo R F harmful p).map fun c => N.helpRise R (atHarm harmful) c.1 c.2).sum :=
  (Proposal.helped_degree_eq_sum (rounds_ok hN hS hR hF)
    (may_rounds fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩) hG hP hn
      (fun _ => FinDist.pure none) p).trans
    (sum_choices hN hS hR hF hn (fun _ hy _ ho => helpRise_rounds hN hS hR hF _ hy ho) p)

/-- **Variant 2, minimax likelihood**: at every node of the tree the sum of the contributions by
what the robot can still promise, over its choices on the way, is the backward degree of
responsibility of the robot for the harm in variant 2 of the library.

* `H`, `A`, `Ar`, `C`, `ι`, `St`, `I`: the players, the players' actions, the robot's actions, what
  the humans can do in one move, the names of the models, the states of each model, the players of
  the tree (implicit)
* `[DecidableEq (Sit ι St)]`, `[DecidableEq I]`: equality in `Sit ι St` can be decided; equality in
  `I` can be decided
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`: the laws of the data and the signs of the metric
* `hR`: the laws of what the humans may do
* `hF`: a play does not leave the set `F`
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans; for example the robot alone
* `IM`, `hIM`: an information model that keeps the labels apart
* `n`, `x`, `hn`: the start, and a bound of its rank
* `p`: a node of the tree, for example an end of the play

The result is an equation. -/
theorem worst_degree (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F)
    (hG : ∀ x, ag (.inl x) ∈ G) (hP : ∀ x, ag (.inr x) ∉ G) (hIM : KeepsLabels IM) {n : ℕ}
    {x : {s // s ∈ F}} (hn : N.base.rank x.1 ≤ n) (p : Path (N.playTree R F harmful n x)) :
    Rb_quwods IM ag G (N.rounds R F harmful).harmEvent (N.playTree R F harmful n x) p =
      ((N.choicesTo R F harmful p).map fun c => N.worstRise R (atHarm harmful) c.1 c.2).sum :=
  (Proposal.worst_degree_eq_sum (rounds_ok hN hS hR hF)
    (may_rounds fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩) hG hP hIM hn
      (fun _ => FinDist.pure none) p).trans
    (sum_choices hN hS hR hF hn (fun _ hy _ ho => worstRise_rounds hN hS hR hF _
      (fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩) (fun _ _ => rfl) hy ho) p)

/-- **Variant 3, risk taken**: at every node of the tree the sum of the risks of the robot's choices
on the way is the backward degree of responsibility of the robot for the harm in variant 3 of the
library.

* `H`, `A`, `Ar`, `C`, `ι`, `St`, `I`: the players, the players' actions, the robot's actions, what
  the humans can do in one move, the names of the models, the states of each model, the players of
  the tree (implicit)
* `[DecidableEq (Sit ι St)]`, `[DecidableEq I]`: equality in `Sit ι St` can be decided; equality in
  `I` can be decided
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`: the laws of the data and the signs of the metric
* `hR`: the laws of what the humans may do
* `hF`: a play does not leave the set `F`
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans; for example the robot alone
* `IM`, `hIM`: an information model that keeps the labels apart
* `n`, `x`, `hn`: the start, and a bound of its rank
* `p`: a node of the tree, for example an end of the play

The result is an equation. -/
theorem risk_degree (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F)
    (hG : ∀ x, ag (.inl x) ∈ G) (hP : ∀ x, ag (.inr x) ∉ G) (hIM : KeepsLabels IM) {n : ℕ}
    {x : {s // s ∈ F}} (hn : N.base.rank x.1 ≤ n) (p : Path (N.playTree R F harmful n x)) :
    Rb_odquws IM ag G (N.rounds R F harmful).harmEvent (N.playTree R F harmful n x) p =
      ((N.choicesTo R F harmful p).map fun c => N.riskRise R (atHarm harmful) c.1 c.2).sum :=
  (Proposal.risk_degree_eq_sum (rounds_ok hN hS hR hF)
    (may_rounds fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩) hG hP hIM hn
      (fun _ => FinDist.pure none) p).trans
    (sum_choices hN hS hR hF hn (fun _ hy _ ho => riskRise_rounds hN hS hR hF _ hy ho) p)

/-- **Variant 4, negligence**: at every node of the tree the sum of the negligences of the robot's
choices on the way is the backward degree of responsibility of the robot for the harm in variant 4
of the library.

* `H`, `A`, `Ar`, `C`, `ι`, `St`, `I`: the players, the players' actions, the robot's actions, what
  the humans can do in one move, the names of the models, the states of each model, the players of
  the tree (implicit)
* `[DecidableEq (Sit ι St)]`, `[DecidableEq I]`: equality in `Sit ι St` can be decided; equality in
  `I` can be decided
* `N`: the hierarchy of models (implicit)
* `R`: what the humans may do (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `harmful`: the harmful situations at the edge (implicit)
* `hN`, `hS`: the laws of the data and the signs of the metric
* `hR`: the laws of what the humans may do
* `hF`: a play does not leave the set `F`
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans; for example the robot alone
* `IM`, `hIM`: an information model that keeps the labels apart
* `n`, `x`, `hn`: the start, and a bound of its rank
* `p`: a node of the tree, for example an end of the play

The result is an equation. -/
theorem negligence_degree (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F)
    (hG : ∀ x, ag (.inl x) ∈ G) (hP : ∀ x, ag (.inr x) ∉ G) (hIM : KeepsLabels IM) {n : ℕ}
    {x : {s // s ∈ F}} (hn : N.base.rank x.1 ≤ n) (p : Path (N.playTree R F harmful n x)) :
    Rb_odquwns IM ag G (N.rounds R F harmful).harmEvent (N.playTree R F harmful n x) p =
      ((N.choicesTo R F harmful p).map fun c => N.excessRise R (atHarm harmful) c.1 c.2).sum :=
  (Proposal.negligence_degree_eq_sum (rounds_ok hN hS hR hF)
    (may_rounds fun s hs => ⟨hR.ne_nil s hs, fun _ h => h⟩) hG hP hIM hn
      (fun _ => FinDist.pure none) p).trans
    (sum_choices hN hS hR hF hn (fun _ hy _ ho => excessRise_rounds hN hS hR hF _ hy ho) p)

end Degree

/-! ### Humans who behave as the robot predicts -/

variable (N) in
/-- **The humans as the model predicts them**: in each situation there is one entry, and it has the
law of the move in the model.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models

The result is a list of what the humans may do, with the laws of the moves. -/
def predicted : Reactions ι St Ar Unit where
  may _ := [()]
  law i x a _ := (N.base.model i).moveLawOf x a

/-- They obey the laws.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `hN`, `hS`: the laws of the data and the signs of the metric

The result is a proposition. -/
theorem predicted_ok (hN : N.Ok) (hS : N.Sound) : N.predicted.Ok N where
  ne_nil _ _ := List.cons_ne_nil _ _
  prob ix _ hs a ha _ _ := hS.move ix.1 ix.2 hs.2 a ha
  leads _ hs _ ha _ _ := leads_move hN hs ha

end OpenHier

namespace HierProposal

variable {B Γ Θ : Type} {D : HierProposal H A Ar B Γ Θ ι St}

/-- **With the predicted humans the guaranteed value is the least chance of harm**, and the three
rises are the contribution in the first reading; so is the negligence, since some action contributes
nothing.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data of the rule on the hierarchy (implicit)
* `hD`, `hS`: the laws of the data and the signs of the metric
* `p`: a policy; it is not read
* `s`, `hs`, `a`: a situation where the robot chooses, and an action

The result is four equations. -/
theorem rises_predicted (hD : D.Ok) (hS : D.hier.Sound) (p : Sit ι St → Ar → ℝ) (s : Sit ι St)
    (hs : D.hier.Moves s) (a : Ar) :
    D.hier.helpRise D.hier.predicted D.harmEnd s a = D.harmLeast p s a ∧
      D.hier.worstRise D.hier.predicted D.harmEnd s a = D.harmLeast p s a ∧
        D.hier.riskRise D.hier.predicted D.harmEnd s a = D.harmLeast p s a ∧
          D.hier.excessRise D.hier.predicted D.harmEnd s a = D.harmLeast p s a := by
  have h1 : ∀ a, D.hier.riskRise D.hier.predicted D.harmEnd s a = D.harmLeast p s a := fun a => by
    refine (congrArg sSup ?_).trans (csSup_singleton _)
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, -, rfl⟩
      rfl
    · rintro _ rfl
      exact ⟨fun _ => (), fun _ _ => List.mem_singleton.2 rfl, rfl⟩
  refine ⟨rfl, rfl, h1 a, ?_⟩
  have h2 : (∀ a ∈ D.hier.base.menuAt s, 0 ≤ D.harmLeast p s a) ∧
      ∃ a ∈ D.hier.base.menuAt s, D.harmLeast p s a = 0 :=
    OpenHier.worstRise_nonneg (e := D.harmEnd) hD.hier (OpenHier.predicted_ok hD.hier hS) hs
  have h3 : lmin (D.harmLeast p s) (D.hier.base.menuAt s).toList = 0 := by
    obtain ⟨b, hb, h⟩ := h2.2
    exact le_antisymm ((Responsibility.lmin_le _ (Finset.mem_toList.2 hb)).trans (le_of_eq h))
      (Responsibility.le_lmin _ (OpenHier.menu_ne_nil hD.hier hs) fun c hc =>
        h2.1 c (Finset.mem_toList.1 hc))
  show D.hier.riskRise _ _ s a - lmin (D.hier.riskRise _ _ s) _ = _
  rw [h1 a, lmin_congr _ fun c _ => h1 c, h3, sub_zero]

section Degree

variable [DecidableEq (Sit ι St)] {I : Type} [DecidableEq I] {F : Finset (Sit ι St)}
  {ag : OwnerMap ((D.hier.rounds D.hier.predicted F D.harmful).peopleSig
    fun x => D.hier.roundMay D.hier.predicted.may x.1) I}
  {G : Responsibility.Group I} {IM : InfoModel I ((D.hier.rounds D.hier.predicted F
    D.harmful).peopleSig fun x => D.hier.roundMay D.hier.predicted.may x.1) {s // s ∈ F} ℝ}

/-- **If the humans behave as the robot predicts, the four variants agree**: at every node of the
tree of a play, each of the four backward degrees of responsibility of the robot for the harm is the
sum of the contributions in the first reading, `HierProposal.harmLeast`, over the robot's choices on
the way.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`, `I`: the players, the players' actions, the robot's
  actions, the names of the models, the states of each model, what the overseer can do, the goals
  that the principal may have at present, the types that the principal may have, the players of the
  tree (implicit)
* `[DecidableEq (Sit ι St)]`, `[DecidableEq I]`: equality in `Sit ι St` can be decided; equality in
  `I` can be decided
* `D`: the data of the rule on the hierarchy (implicit)
* `F`: a finite set of situations that a play does not leave (implicit)
* `hD`, `hS`: the laws of the data and the signs of the metric
* `hF`: a play does not leave the set `F`
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans; for example the robot alone
* `IM`, `hIM`: an information model that keeps the labels apart
* `p₀`: a policy; it is not read
* `n`, `x`, `hn`: the start, and a bound of its rank
* `p`: a node of the tree, for example an end of the play

The result is four equations with the same right side. -/
theorem predicted_degree (hD : D.Ok) (hS : D.hier.Sound)
    (hF : D.hier.Closed D.hier.predicted F) (hG : ∀ x, ag (.inl x) ∈ G) (hP : ∀ x, ag (.inr x) ∉ G)
    (hIM : KeepsLabels IM) (p₀ : Sit ι St → Ar → ℝ) {n : ℕ} {x : {s // s ∈ F}}
    (hn : D.hier.base.rank x.1 ≤ n)
    (p : Path (D.hier.playTree D.hier.predicted F D.harmful n x)) :
    let total := ((D.hier.choicesTo D.hier.predicted F D.harmful p).map fun c =>
      D.harmLeast p₀ c.1 c.2).sum
    let harm := (D.hier.rounds D.hier.predicted F D.harmful).harmEvent
    Rb_lbods ag G harm (D.hier.playTree D.hier.predicted F D.harmful n x) p = total ∧
      Rb_quwods IM ag G harm (D.hier.playTree D.hier.predicted F D.harmful n x) p = total ∧
        Rb_odquws IM ag G harm (D.hier.playTree D.hier.predicted F D.harmful n x) p = total ∧
          Rb_odquwns IM ag G harm (D.hier.playTree D.hier.predicted F D.harmful n x) p = total := by
  have hN := hD.hier
  have hR := OpenHier.predicted_ok hN hS
  have key : ∀ {g : Sit ι St → Ar → ℝ}, (∀ s, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s,
      g s a = D.harmLeast p₀ s a) →
      ((D.hier.choicesTo D.hier.predicted F D.harmful p).map fun c => g c.1 c.2).sum =
        ((D.hier.choicesTo D.hier.predicted F D.harmful p).map fun c =>
          D.harmLeast p₀ c.1 c.2).sum := fun h =>
    congrArg List.sum (List.map_congr_left fun c hc =>
      have h' := OpenHier.choices_ok hN hS hR hF hn p hc
      h c.1 h'.1 c.2 h'.2)
  have h := rises_predicted hD hS p₀
  exact ⟨(OpenHier.helped_degree hN hS hR hF hG hP hn p).trans
      (key fun s hs a _ => (h s hs a).1),
    (OpenHier.worst_degree hN hS hR hF hG hP hIM hn p).trans
      (key fun s hs a _ => (h s hs a).2.1),
    (OpenHier.risk_degree hN hS hR hF hG hP hIM hn p).trans
      (key fun s hs a _ => (h s hs a).2.2.1),
    (OpenHier.negligence_degree hN hS hR hF hG hP hIM hn p).trans
      (key fun s hs a _ => (h s hs a).2.2.2)⟩

end Degree

end HierProposal

end SafeAgents
