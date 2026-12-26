import Trial.Rules.VersionsSeen
import SafeAgents.Rules.HierDegree

/-!
# Degrees of responsibility if people see the action

`Trial/Rules/VersionsSeen.lean` splits each round of a play into two, so that people decide after
they have seen what the robot does (`Proposal.shown`). This file compares the contributions of an
action to a harm in the two versions, and their sums over a play, which are backward degrees of
responsibility of the robot in the library `Responsibility`.

* **Variants 1 and 2 stay the same.** `shown_harmHelped`, `shown_harmWorst`: each action contributes
  the same, seen or not. `seen_helped_degree`, `seen_worst_degree`: so in the tree in which people
  see the action the degree is the sum of the same contributions, over the robot's choices on the
  way.
* **Variant 3, the risk, can only grow.** `risk_le_shown`: the risk of an action is at least as
  great if people see it. A fixed way to answer may then give different answers to different
  actions, so there are more of them. `seen_risk_degree`: the degree is at least the sum of the
  risks without seeing.
* **`shown_wait`**: in the second half of a round the robot has nothing to decide and contributes
  nothing in any of the three.
* **`seen_compare`**: for two ways in the two trees with the same choices of the robot, the degrees
  are equal in variants 1 and 2, and the one with seeing is at least as great in variant 3.
-/

namespace SafeAgents.Constrained

open Responsibility (GTree Path OwnerMap InfoModel Rb_lbods Rb_quwods Rb_odquws)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}

/-! ### The contributions -/

section Values

variable (hD : D.Ok) (hC : D.May could) {u : St ⊕ St × Ar → List (List Ah)} (hu : D.shown.May u)
  (he : ∀ s a, D.model.terminal s = false → u (.inr (s, a)) = could s)

include hD hC hu he

/-- **In variant 2 the contribution of an action is the same if people see it.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws (the first implicit)
* `could`, `hC`: what the humans may do (the first implicit)
* `u`, `hu`, `he`: what they may do in the split model; after the action it is the same (the first
  implicit)
* `π`, `π'`: policies; they are not read
* `s`, `hs`, `a`, `ha`: a state before the end and an action of its menu (`s` and `a` implicit)

The result is an equation. -/
theorem shown_harmWorst (π : St → FinDist ℝ Ar) (π' : St ⊕ St × Ar → FinDist ℝ Ar) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    D.shown.harmWorst u π' (.inl s) a = D.harmWorst could π s a := by
  obtain ⟨h1, h2⟩ := shown_worst hD hC hu he s
  show D.shown.afterWorst u _ _ _ - _ = _
  rw [shown_after _ a (hu.ne_nil _ hs), h1, h2 hs a ha]
  rfl

/-- **In variant 1 the contribution of an action is the same if people see it.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws (the first implicit)
* `could`, `hC`: what the humans may do (the first implicit)
* `u`, `hu`, `he`: what they may do in the split model; after the action it is the same (the first
  implicit)
* `π`, `π'`: policies; they are not read
* `s`, `hs`, `a`, `ha`: a state before the end and an action of its menu (`s` and `a` implicit)

The result is an equation. -/
theorem shown_harmHelped (π : St → FinDist ℝ Ar) (π' : St ⊕ St × Ar → FinDist ℝ Ar) {s : St}
    (hs : D.model.terminal s = false) {a : Ar} (ha : a ∈ D.model.robotMenu s) :
    D.shown.harmHelped u π' (.inl s) a = D.harmHelped could π s a := by
  obtain ⟨h1, h2⟩ := shown_helped hD hC hu he s
  show D.shown.afterHelp u _ _ _ - _ = _
  rw [shown_afterHelp _ a (hu.ne_nil _ hs), h1, h2 hs a ha]
  rfl

omit hC he in
/-- **While the robot waits it contributes nothing**, in the variants 1, 2 and 3.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws (the first implicit)
* `u`, `hu`: what the humans may do in the split model (the first implicit)
* `π`: a policy; it is not read
* `s`, `a`, `h`: a pair that can occur (the first two implicit)

The result is three equations, for the only entry of the menu. -/
theorem shown_wait (π : St ⊕ St × Ar → FinDist ℝ Ar) {s : St} {a : Ar}
    (h : D.shown.model.terminal (.inr (s, a)) = false) :
    D.shown.harmHelped u π (.inr (s, a)) a = 0 ∧ D.shown.harmWorst u π (.inr (s, a)) a = 0 ∧
      D.shown.harmRisk u π (.inr (s, a)) a = 0 := by
  -- one entry in the menu: the value is the mean after it
  have w : ∀ {c : St ⊕ St × Ar → List (List Ah)}, D.shown.May c →
      D.shown.harmWorst c π (.inr (s, a)) a = 0 := fun hc =>
    sub_eq_zero.2 (worstHarm_step (shown_ok hD) hc h).symm
  refine ⟨sub_eq_zero.2 (helpedHarm_step (shown_ok hD) hu h).symm, w hu, ?_⟩
  refine (congrArg sSup (Set.Subset.antisymm (fun r hr => ?_) fun r hr => ?_)).trans
    (csSup_singleton (0 : ℝ))
  · obtain ⟨x, hx, rfl⟩ := hr
    exact w (hu.single hx)
  · obtain ⟨x, hx⟩ := answers_nonempty hu
    exact ⟨x, hx, (w (hu.single hx)).trans (Set.mem_singleton_iff.1 hr).symm⟩

end Values

/-- **The risk of an action is at least as great if people see it**: the variant 3 of the degree of
responsibility can only grow.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws (the first implicit)
* `could`, `hC`: what the humans may do (the first implicit)
* `π`, `π'`: policies; they are not read
* `s`, `hs`, `a`, `ha`: a state before the end and an action of its menu (`s` and `a` implicit)

The result is an inequality. -/
theorem risk_le_shown (hD : D.Ok) (hC : D.May could) (π : St → FinDist ℝ Ar)
    (π' : St ⊕ St × Ar → FinDist ℝ Ar) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) :
    D.harmRisk could π s a ≤ D.shown.harmRisk (seen could) π' (.inl s) a := by
  refine csSup_le ((answers_nonempty hC).image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  -- the answers that do not depend on the action
  let x' : St ⊕ St × Ar → List Ah := Sum.elim (fun s => (could s).headD []) fun p => x p.1
  have hx' : x' ∈ D.shown.Answers (seen could) := by
    rintro (s | ⟨s, a⟩) h
    · show (could s).headD [] ∈ (could s).take 1
      cases e : could s with
      | nil => exact absurd e (hC.ne_nil s h)
      | cons c l => exact List.mem_cons_self
    · exact hx s (shown_go.1 h).1
  have h1 := shown_harmWorst (could := fun s => [x s]) (u := fun s => [x' s]) hD (hC.single hx)
    ((seen_may hC).single hx') (fun _ _ _ => rfl) π π' hs ha
  show D.harmWorst (fun s => [x s]) π s a ≤ _
  rw [← h1]
  exact le_harmRisk (s := .inl s) (shown_ok hD) (seen_may hC) π' hx' hs ha

/-! ### The tree -/

section Tree

variable [DecidableEq St] [Fintype St] [DecidableEq Ar] [Fintype Ar]

/-- **The choice that a step of the split play stands for**: the state and the action, if the robot
chooses; nothing, if it waits.

* `St`, `Ar`: the states and the robot's actions (implicit)
* the argument: a state or a pair, with the entry of the robot's menu that is taken there

The result is a state and an action, or nothing. -/
def seenChoice : (St ⊕ St × Ar) × Ar → Option (St × Ar)
  | (.inl s, a) => some (s, a)
  | (.inr _, _) => none

/-- **The robot's choices on the way to a node of the tree in which people see the action**; the
steps in which it waits are left out.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq Ar]`, `[Fintype Ar]`: finitely many states and
  actions, which can be told apart
* `D`, `could`: the data and what the humans may do
* `T`, `p`: the tree (implicit) and the way

The result is the list of the states and actions, in the order of the play. -/
noncomputable def seenMoves (D : Proposal n St Ar Ah Γ Θ) (could : St → List (List Ah))
    {T : GTree (D.shown.peopleSig (seen could)) (St ⊕ St × Ar) ℝ} (p : Path T) : List (St × Ar) :=
  (D.shown.moves (seen could) p).filterMap seenChoice

variable {T : GTree (D.shown.peopleSig (seen could)) (St ⊕ St × Ar) ℝ}

/-- The choices on the way are actions of the menu at states before the end.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq Ar]`, `[Fintype Ar]`: as in `seenMoves`
* `D`, `could`, `hD`, `hC`: the data and what the humans may do, with their laws (the first two
  implicit)
* `T`, `hT`, `p`: one of the trees of the split play (implicit), and a way in it
* `c`, `hc`: a choice on it (implicit)

The result is a pair of facts. -/
theorem seenMoves_ok (hD : D.Ok) (hC : D.May could) (hT : OfPeople D.shown (seen could) T)
    (p : Path T) {c : St × Ar} (hc : c ∈ D.seenMoves could p) :
    D.model.terminal c.1 = false ∧ c.2 ∈ D.model.robotMenu c.1 := by
  obtain ⟨⟨y, b⟩, h1, e⟩ := List.mem_filterMap.1 hc
  have h2 := moves_ok (shown_ok hD) (seen_may hC) hT p h1
  cases y with
  | inl s =>
    obtain rfl := Option.some.inj e
    exact h2
  | inr q => exact absurd e (Option.some_ne_none _).symm

/-- A sum over the steps of the robot in the split play is the sum over its choices.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq Ar]`, `[Fintype Ar]`: as in `seenMoves`
* `D`, `could`, `hD`, `hC`: the data and what the humans may do, with their laws (the first two
  implicit)
* `T`, `hT`: one of the trees of the split play (the first implicit)
* `f`, `g`, `h1`, `h2`: a number for each step and one for each choice; they agree where the robot
  chooses, and the first is 0 where it waits (the first two implicit)
* `p`: a way

The result is an equation. -/
theorem sum_seen (hD : D.Ok) (hC : D.May could) (hT : OfPeople D.shown (seen could) T)
    {f : St ⊕ St × Ar → Ar → ℝ} {g : St → Ar → ℝ}
    (h1 : ∀ s a, D.model.terminal s = false → a ∈ D.model.robotMenu s → f (.inl s) a = g s a)
    (h2 : ∀ s a, D.shown.model.terminal (.inr (s, a)) = false → f (.inr (s, a)) a = 0)
    (p : Path T) : ((D.shown.moves (seen could) p).map fun c => f c.1 c.2).sum =
      ((D.seenMoves could p).map fun c => g c.1 c.2).sum := by
  refine sum_filterMap _ fun c hc => ?_
  have h := moves_ok (shown_ok hD) (seen_may hC) hT p hc
  obtain ⟨s | ⟨s, a⟩, b⟩ := c
  · exact h1 s b h.1 h.2
  · obtain rfl : b = a := List.mem_singleton.1 h.2
    exact h2 s b h.1

variable {I : Type} [DecidableEq I] {ag : OwnerMap (D.shown.peopleSig (seen could)) I}
  {G : Responsibility.Group I} {IM : InfoModel I (D.shown.peopleSig (seen could)) (St ⊕ St × Ar) ℝ}
  (hD : D.Ok) (hC : D.May could) (hG : ∀ y, ag (.inl y) ∈ G) (hP : ∀ y, ag (.inr y) ∉ G) {N : ℕ}
  {s : St} (hN : 2 * D.model.rank s + 1 ≤ N) (π : St → FinDist ℝ Ar)
  (p : Path (D.shown.peopleTree (seen could) N (.inl s)))

include hD hC hG hP hN

/-- **Variant 1, guaranteed likelihood, if people see the action**: at every node of the tree the
degree of responsibility of the robot for the harm is the sum of the contributions with help, the
same ones as if people did not see the action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the players of
  the tree (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq Ar]`, `[Fintype Ar]`, `[DecidableEq I]`:
  finitely many states and actions, which can be told apart, and so can the players
* `D`, `could`, `hD`, `hC`: the data and what the humans may do, with their laws (the first two
  implicit)
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans (the first two implicit)
* `N`, `s`, `hN`: the start, and a bound of its rank in the split play (the first two implicit)
* `π`: a policy; it is not read
* `p`: a node of the tree, for example an end of the play

The result is an equation. -/
theorem seen_helped_degree : Rb_lbods ag G D.shown.harmEvent
    (D.shown.peopleTree (seen could) N (.inl s)) p =
      ((D.seenMoves could p).map fun c => D.harmHelped could π c.1 c.2).sum :=
  (helped_degree_eq_sum (shown_ok hD) (seen_may hC) hG hP hN (Sum.elim π fun q => π q.1) p).trans
    (sum_seen hD hC (ofPeople_tree (shown_ok hD) hN)
      (fun _ _ hs ha => shown_harmHelped hD hC (seen_may hC) (fun _ _ _ => rfl) _ _ hs ha)
      (fun _ _ h => (shown_wait hD (seen_may hC) _ h).1) p)

/-- **Variant 2, minimax likelihood, if people see the action**: at every node of the tree the
degree of responsibility of the robot for the harm is the sum of the contributions by what the robot
can still promise, the same ones as if people did not see the action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the players of
  the tree (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq Ar]`, `[Fintype Ar]`, `[DecidableEq I]`: as in
  `seen_helped_degree`
* `D`, `could`, `hD`, `hC`: the data and what the humans may do, with their laws (the first two
  implicit)
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans (the first two implicit)
* `IM`, `hIM`: an information model that keeps the labels apart (the first implicit)
* `N`, `s`, `hN`: the start, and a bound of its rank in the split play (the first two implicit)
* `π`: a policy; it is not read
* `p`: a node of the tree, for example an end of the play

The result is an equation. -/
theorem seen_worst_degree (hIM : KeepsLabels IM) : Rb_quwods IM ag G D.shown.harmEvent
    (D.shown.peopleTree (seen could) N (.inl s)) p =
      ((D.seenMoves could p).map fun c => D.harmWorst could π c.1 c.2).sum :=
  (worst_degree_eq_sum (shown_ok hD) (seen_may hC) hG hP hIM hN (Sum.elim π fun q => π q.1)
    p).trans (sum_seen hD hC (ofPeople_tree (shown_ok hD) hN)
      (fun _ _ hs ha => shown_harmWorst hD hC (seen_may hC) (fun _ _ _ => rfl) _ _ hs ha)
      (fun _ _ h => (shown_wait hD (seen_may hC) _ h).2.1) p)

/-- **Variant 3, risk taken, if people see the action**: at every node of the tree the degree of
responsibility of the robot for the harm is at least the sum of the risks that its actions have if
people do not see them.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the players of
  the tree (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq Ar]`, `[Fintype Ar]`, `[DecidableEq I]`: as in
  `seen_helped_degree`
* `D`, `could`, `hD`, `hC`: the data and what the humans may do, with their laws (the first two
  implicit)
* `ag`, `G`, `hG`, `hP`: the owners of the information sets; the group owns the decisions of the
  robot and none of the humans (the first two implicit)
* `IM`, `hIM`: an information model that keeps the labels apart (the first implicit)
* `N`, `s`, `hN`: the start, and a bound of its rank in the split play (the first two implicit)
* `π`: a policy; it is not read
* `p`: a node of the tree, for example an end of the play

The result is an inequality. -/
theorem seen_risk_degree (hIM : KeepsLabels IM) :
    ((D.seenMoves could p).map fun c => D.harmRisk could π c.1 c.2).sum ≤
      Rb_odquws IM ag G D.shown.harmEvent (D.shown.peopleTree (seen could) N (.inl s)) p := by
  have hT := ofPeople_tree (could := seen could) (s := .inl s) (shown_ok hD) hN
  rw [risk_degree_eq_sum (shown_ok hD) (seen_may hC) hG hP hIM hN (Sum.elim π fun q => π q.1) p,
    sum_seen hD hC hT (g := fun s a => D.shown.harmRisk (seen could) (Sum.elim π fun q => π q.1)
      (.inl s) a) (fun _ _ _ _ => rfl) (fun _ _ h => (shown_wait hD (seen_may hC) _ h).2.2) p]
  refine List.sum_le_sum fun c hc => ?_
  have h := seenMoves_ok hD hC hT p hc
  exact risk_le_shown hD hC π _ h.1 h.2

/-- **The two trees compared**: for two ways with the same choices of the robot, one in the tree in
which people do not see the action and one in the tree in which they do.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the players of
  the trees (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq Ar]`, `[Fintype Ar]`, `[DecidableEq I]`: as in
  `seen_helped_degree`
* `D`, `could`, `hD`, `hC`: the data and what the humans may do, with their laws (the first two
  implicit)
* `ag`, `G`, `hG`, `hP`, `IM`, `hIM`: owners, a group and an information model for the tree in which
  people see the action, as in `seen_worst_degree` (`ag`, `G`, `IM` implicit)
* `ag₀`, `hG₀`, `hP₀`, `IM₀`, `hIM₀`: the same for the other tree (`ag₀`, `IM₀` implicit)
* `N`, `s`, `hN`, `N₀`, `hN₀`: the start, and bounds of its rank (`N`, `s`, `N₀` implicit)
* `p`, `q`, `h`: a node of the tree in which people see the action and one of the other tree; the
  robot's choices on the way are the same (the second implicit)

The result: the degrees are equal in variants 1 and 2, and in variant 3 the one in the tree in which
people see the action is at least as great. -/
theorem seen_compare (hIM : KeepsLabels IM) {ag₀ : OwnerMap (D.peopleSig could) I}
    (hG₀ : ∀ y, ag₀ (.inl y) ∈ G) (hP₀ : ∀ y, ag₀ (.inr y) ∉ G)
    {IM₀ : InfoModel I (D.peopleSig could) St ℝ} (hIM₀ : KeepsLabels IM₀) {N₀ : ℕ}
    (hN₀ : D.model.rank s ≤ N₀) {q : Path (D.peopleTree could N₀ s)}
    (h : D.moves could q = D.seenMoves could p) :
    Rb_lbods ag G D.shown.harmEvent _ p = Rb_lbods ag₀ G D.harmEvent _ q ∧
      Rb_quwods IM ag G D.shown.harmEvent _ p = Rb_quwods IM₀ ag₀ G D.harmEvent _ q ∧
        Rb_odquws IM₀ ag₀ G D.harmEvent _ q ≤ Rb_odquws IM ag G D.shown.harmEvent _ p := by
  -- the contributions read no policy
  let π : St → FinDist ℝ Ar := fun _ => ⟨[]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [seen_helped_degree hD hC hG hP hN π p, helped_degree_eq_sum hD hC hG₀ hP₀ hN₀ π q, h]
  · rw [seen_worst_degree hD hC hG hP hN π p hIM, worst_degree_eq_sum hD hC hG₀ hP₀ hIM₀ hN₀ π q, h]
  · rw [risk_degree_eq_sum hD hC hG₀ hP₀ hIM₀ hN₀ π q, h]
    exact seen_risk_degree hD hC hG hP hN π p hIM

end Tree

end Proposal

end SafeAgents.Constrained
