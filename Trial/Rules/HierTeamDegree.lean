import Trial.Rules.HierAccountDegree
import Trial.Rules.HierTeamAccount

/-!
# The degree of responsibility of several robots with their own allowances

The robots of a team act at the same time, and each has a hard limit: it never takes an action whose
share is greater than what is left in its own account (`Trial/Rules/HierTeamAccount.lean`). Here the
shares are taken in the contribution of the joint action to the harm, and the arranged joint action
contributes nothing.

**`Team.Covered.degree_le`**: in every single play that can happen, the degree of responsibility of
the robots as a group for the harm is at most the sum of their allowances, whatever the people do.
This holds for each of the variants 1 to 4 of the degree (`SafeAgents/Rules/HierDegree.lean`), if
the shares are taken in the contribution that belongs to it. Each robot needs to know its own
account only.

`Team.exists_sparing`: the arranged joint action can be chosen so that it contributes nothing.
-/

namespace SafeAgents

open Hierarchy Constrained Finset Responsibility OpenHier

namespace Team

variable {H A Rb Act Co B Γ Θ ι J : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] {d : Sit ι St → Rb → Act} {X : J → Sit ι St → (Rb → Act) → ℝ}
  {q : Rb → (J → ℝ) → Sit ι St → Act → ℝ} {R : Reactions ι St (Rb → Act) Co}

/-- **What the joint actions of a play cost adds up to at most the sum of the allowances.**

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`, `hT`: the team; it is well formed
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Rb]`: equality of robots is decided
* `d`: the arrangement: the part of each robot in every situation (implicit)
* `X`: what a joint action costs, for each limit; for example its contribution to a harm (implicit)
* `q`: the behaviour of each robot, for each content of its own accounts (implicit)
* `h`: no robot takes an action whose share is greater than what it has left
* `hd`: the arranged joint action is on the menu
* `j`: one of the limits (implicit)
* `h0`: the arranged joint action costs nothing in this limit
* `l`, `hl`: the situations and the joint actions, in the order of the play
* `m`, `hm`: what each robot has in each account at the start, at least 0
* `hc`: each robot can have done its part

The result is a bound on the sum of what the joint actions cost. -/
theorem Covered.joint_sum_le (hT : T.Ok) (h : T.Covered (fun j => T.share d (X j)) q)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) {j : J}
    (h0 : ∀ s, T.hier.Moves s → X j s (d s) = 0) (l : List (Sit ι St × (Rb → Act)))
    {m : Rb → J → ℝ} (hm : ∀ i j, 0 ≤ m i j)
    (hl : ∀ c ∈ l, T.hier.Moves c.1 ∧ c.2 ∈ T.hier.base.menuAt c.1)
    (hc : ∀ i, CanChoose (fun j => T.share d (X j)) q i (m i) (l.map fun c => (c.1, c.2 i))) :
    (l.map fun c => X j c.1 c.2).sum ≤ ∑ i, m i j := by
  have h1 : ∀ l : List (Sit ι St × (Rb → Act)),
      (∀ c ∈ l, T.hier.Moves c.1 ∧ c.2 ∈ T.hier.base.menuAt c.1) →
        (l.map fun c => X j c.1 c.2).sum ≤
          ∑ i, ((l.map fun c => (c.1, c.2 i)).map fun c => T.share d (X j) c.1 i c.2).sum := by
    intro l hl
    induction l with
    | nil => simp
    | cons c l ih =>
      have h2 := ih fun c' h' => hl c' (List.mem_cons_of_mem _ h')
      obtain ⟨h3, h4⟩ := hl c List.mem_cons_self
      have h5 := le_sum_share hT h3 (hd _ h3) (h0 _ h3) h4
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      exact add_le_add h5 h2
  refine (h1 l hl).trans (Finset.sum_le_sum fun i _ => ?_)
  refine h.sum_le i j _ (m i) (hm i) (fun c hc' => ?_) (hc i)
  obtain ⟨c', h', rfl⟩ := List.mem_map.1 hc'
  obtain ⟨h3, h4⟩ := hl c' h'
  rw [hT.menu _ h3] at h4
  exact ⟨h3, Fintype.mem_piFinset.1 h4 i⟩

omit [Fintype Rb] [DecidableEq Rb] in
/-- **An arrangement that contributes nothing to the harm exists** for the contributions by what the
robots could still reach with the help of the people, by what they can still promise, and by
negligence.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the states of each model (implicit)
* `Co`: what people can do in one move (implicit)
* `T`: the team (implicit)
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `[Nonempty Act]`: a robot has an action
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `hR`: the laws of what people may do are probabilities, and lead on
* `e`: the number that is read at the end of the play, for example 1 for a harm and 0 else
* `X`: what a joint action costs in each situation

The result is such an arrangement for each of the three readings. -/
theorem exists_sparing [Nonempty Act] (hN : T.hier.Ok) (hS : T.hier.Sound) (hR : R.Ok T.hier)
    (e : Sit ι St → ℝ) : ∀ X ∈ ({T.hier.helpRise R e, T.hier.worstRise R e, T.hier.excessRise R e} :
      Set (Sit ι St → (Rb → Act) → ℝ)), ∃ d : Sit ι St → Rb → Act, ∀ s, T.hier.Moves s →
        d s ∈ T.hier.base.menuAt s ∧ X s (d s) = 0 := by
  classical
  have key : ∀ X : Sit ι St → (Rb → Act) → ℝ,
      (∀ s, T.hier.Moves s → ∃ a ∈ T.hier.base.menuAt s, X s a = 0) → ∃ d : Sit ι St → Rb → Act,
        ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s ∧ X s (d s) = 0 := fun X h => by
    refine ⟨fun s => if hs : T.hier.Moves s then (h s hs).choose
      else fun _ => Classical.arbitrary _, fun s hs => ?_⟩
    simp only [dite_eq_left hs]
    exact (h s hs).choose_spec
  rintro X (rfl | rfl | rfl)
  · exact key _ fun s hs => (OpenHier.helpRise_nonneg hN hR hs).2
  · exact key _ fun s hs => (OpenHier.worstRise_nonneg hN hR hs).2
  · exact key _ fun s hs => (OpenHier.riskRise_nonneg hN hS hR hs).2.2

variable [DecidableEq (Sit ι St)] {I : Type} [DecidableEq I] {F : Finset (Sit ι St)}
  {harmful : Sit ι St → Bool}
  {ag : OwnerMap ((T.hier.rounds R F harmful).peopleSig fun x => T.hier.roundMay R.may x.1) I}
  {G : Responsibility.Group I} {IM : InfoModel I
    ((T.hier.rounds R F harmful).peopleSig fun x => T.hier.roundMay R.may x.1) {s // s ∈ F} ℝ}

/-- **In every single play that can happen, the degree of responsibility of the robots as a group
for the harm is at most the sum of their allowances**, whatever the people do: for each of the
variants 1 to 4 of the degree, if the shares are taken in the contribution that belongs to it.

* `H`, `A`, `Rb`, `Act`, `Co`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the
  robots, the actions of one robot, what people can do in one move, the parts of a proposal (tasks
  of an overseer, present goals, types of the principal), the names of the models, the names of the
  limits, the states of each model (implicit)
* `T`, `hT`: the team; it is well formed
* `[Fintype Rb]`: finitely many robots
* `[DecidableEq Rb]`: equality of robots is decided
* `d`: the arrangement: the part of each robot in every situation (implicit)
* `X`: what a joint action costs, for each limit; for example its contribution to a harm (implicit)
* `q`: the behaviour of each robot, for each content of its own accounts (implicit)
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `I`: the players of the tree of a play (implicit)
* `[DecidableEq I]`: equality of the players of the tree is decided
* `F`, `hF`: a finite set of situations that a play does not leave
* `harmful`: the harmful situations at the end of a play (implicit)
* `ag`, `G`, `hG`, `hP`: the group owns the joint decisions of the robots and none of the people;
  for example the robots together
* `IM`, `hIM`: an information model that keeps the labels apart
* `h`: no robot takes an action whose share is greater than what it has left
* `hd`: the arranged joint action is on the menu
* `j`: the limit whose accounts pay for the contributions to the harm (implicit)
* `h0`: the arranged joint action costs nothing in this limit
* `hS`: the signs of the metric, and all chances are probabilities
* `hR`: the laws of what people may do are probabilities, and lead on
* `n`, `x`, `hn`: the start, and a bound of its rank
* `p`: a node of the tree, for example an end of the play
* `m`, `hm`: what each robot has in each account at the start, at least 0
* `hc`: each robot can have made its choices on the way to this node

The result has four parts, one for each variant. -/
theorem Covered.degree_le (hT : T.Ok) (h : T.Covered (fun j => T.share d (X j)) q)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) {j : J}
    (h0 : ∀ s, T.hier.Moves s → X j s (d s) = 0) (hS : T.hier.Sound) (hR : R.Ok T.hier)
    (hF : T.hier.Closed R F) (hG : ∀ x, ag (.inl x) ∈ G) (hP : ∀ x, ag (.inr x) ∉ G)
    (hIM : KeepsLabels IM) {n : ℕ} {x : {s // s ∈ F}} (hn : T.hier.base.rank x.1 ≤ n)
    (p : Path (T.hier.playTree R F harmful n x)) {m : Rb → J → ℝ} (hm : ∀ i j, 0 ≤ m i j)
    (hc : ∀ i, CanChoose (fun j => T.share d (X j)) q i (m i)
      ((T.hier.choicesTo R F harmful p).map fun c => (c.1, c.2 i))) :
    (X j = T.hier.helpRise R (atHarm harmful) →
      Rb_lbods ag G (T.hier.rounds R F harmful).harmEvent (T.hier.playTree R F harmful n x) p ≤
        ∑ i, m i j) ∧
    (X j = T.hier.worstRise R (atHarm harmful) →
      Rb_quwods IM ag G (T.hier.rounds R F harmful).harmEvent (T.hier.playTree R F harmful n x) p ≤
        ∑ i, m i j) ∧
    (X j = T.hier.riskRise R (atHarm harmful) →
      Rb_odquws IM ag G (T.hier.rounds R F harmful).harmEvent (T.hier.playTree R F harmful n x) p ≤
        ∑ i, m i j) ∧
    (X j = T.hier.excessRise R (atHarm harmful) →
      Rb_odquwns IM ag G (T.hier.rounds R F harmful).harmEvent (T.hier.playTree R F harmful n x) p ≤
        ∑ i, m i j) := by
  have h1 := h.joint_sum_le hT hd h0 _ hm
    (fun c hc => OpenHier.choices_ok (c := c) hT.hier hS hR hF hn p hc) hc
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h1
  · rwa [OpenHier.helped_degree hT.hier hS hR hF hG hP hn p]
  · rwa [OpenHier.worst_degree hT.hier hS hR hF hG hP hIM hn p]
  · rwa [OpenHier.risk_degree hT.hier hS hR hF hG hP hIM hn p]
  · rwa [OpenHier.negligence_degree hT.hier hS hR hF hG hP hIM hn p]

end Team

end SafeAgents
