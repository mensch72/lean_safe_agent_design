import Trial.Rules.ProposalWorstTree

/-!
# The third reading of the contribution to harm is a degree of responsibility (trial)

In the tree of a play in which the humans are predicted, the variants 1 to 4 of the library
`Responsibility/` agree with the first reading of the contribution to harm
(`Trial/Rules/ProposalDegree.lean`). Here the tree is the one in which the humans **decide**
(`Proposal.peopleTree`), so their behaviour is not known.

**Main result** (`Proposal.worst_degree_eq_sum`): at every node of this tree the sum of the
contributions `Proposal.harmWorst` along the way **equals** the backward degree of responsibility of
the robot for the harm in **variant 2** of the library, `Rb_quwods`: the caused increase in the
minimax likelihood. It holds for every information model that never confuses two different
information sets (`KeepsLabels`), for example for the two models of the library.

The variants 1, 3 and 4 are the sums of other readings here
(`Trial/Rules/ProposalKnownDegree.lean`). Two small examples **[by hand]**.

* The robot leaves a door open or shuts it, and harm occurs if it is open and a person walks
  through. Then leaving it open has the contribution 1 in the variants 2, 3 and 4, but 0 in variant
  1, since the person can still avoid the harm.
* The robot takes the left or the right way, a person who does not see this takes one of them, too,
  and harm occurs if both are the same. Then `W` is 1 whatever the robot does. So variant 2 gives 0,
  and so do the variants 1 and 4; variant 3, the risk taken, gives 1 for either way.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Proposal.moved`, `Proposal.moves`.
-/

namespace SafeAgents.Constrained

open Responsibility (Sig GTree Path Step Res OwnerMap InfoModel like likeAt lam mu muActDec muAct
  dmu pathSum Rb_quwods pmin pmax rmax cmax pmin_le le_pmin pmax_le le_pmax rmax_le le_rmax cmax_le
  self_le_cmax lmin lmax lmin_le le_lmax)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- The greatest value over resolutions and an information class of a number that they do not
change.

* `I`, `S`, `O`: the agents, a signature and the outcomes (implicit)
* `IM`, `ag`, `G`: an information model, the owners of the information sets, and a group
* `T`, `p`: a tree and a position in it
* `f`, `c`, `h`: a function that is `c` at every position of the class of `p`

The result is `c`. -/
theorem inner_const {I : Type} {S : Sig} {O : Type} {IM : InfoModel I S O ℝ} {ag : OwnerMap S I}
    {G : Responsibility.Group I} {T : GTree S O ℝ} {p : Path T} {f : Res T → Path T → ℝ} {c : ℝ}
    (h : ∀ r, ∀ q ∈ IM.cls T ag G p, f r q = c) :
    (rmax T fun r => cmax IM ag G T p fun q => f r q) = c := by
  refine le_antisymm (rmax_le fun r => cmax_le IM ag G fun q hq => (h r q hq).le) ?_
  calc c = f (Res.default T) p := (h (Res.default T) p (IM.self_mem T ag G p)).symm
    _ ≤ cmax IM ag G T p fun q => f (Res.default T) q := self_le_cmax IM ag G p _
    _ ≤ rmax T fun r => cmax IM ag G T p fun q => f r q :=
        le_rmax (fun r => cmax IM ag G T p fun q => f r q) _

namespace Proposal

variable [DecidableEq St] [Fintype St]

/-! ### The nodes of the tree -/

/-- **The trees that hang at the nodes of this tree.** A device of the proof.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `could`: the data and what the humans may do
* the tree

The result is a proposition. -/
inductive OfPeople (D : Proposal n St Ar Ah Γ Θ) (could : St → List (List Ah)) :
    GTree (D.peopleSig could) St ℝ → Prop
  /-- the play has ended

  * `s`: the end state -/
  | ended (s : St) : OfPeople D could (.outcome s)
  /-- the robot decides

  * `N`, `s`, `hs`, `h`: a state before the end, and a bound of its rank -/
  | robot (N : ℕ) (s : St) (hs : D.model.terminal s = false) (h : D.model.rank s ≤ N + 1) :
      OfPeople D could (D.peopleTree could (N + 1) s)
  /-- the humans decide

  * `N`, `s`, `hs`, `h`: a state before the end, and a bound of its rank
  * `a`, `ha`: the action that the robot took there -/
  | answer (N : ℕ) (s : St) (a : Ar) (hs : D.model.terminal s = false)
      (ha : a ∈ D.model.robotMenu s) (h : D.model.rank s ≤ N + 1) :
      OfPeople D could (D.answerTree could (D.peopleTree could N) s a)
  /-- the next state is drawn

  * `N`, `s`, `hs`, `h`: a state before the end, and a bound of its rank
  * `a`, `ha`, `as`, `has`: the action that the robot took there, and what the humans did -/
  | draw (N : ℕ) (s : St) (a : Ar) (as : List Ah) (hs : D.model.terminal s = false)
      (ha : a ∈ D.model.robotMenu s) (has : as ∈ could s) (h : D.model.rank s ≤ N + 1) :
      OfPeople D could (chanceOf (D.model.trans s a as) (D.peopleTree could N) s)

/-- **A step is the robot's decision for an action at a state.** A device of the proof.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `could`: the data and what the humans may do
* `t`, `st`: the tree (implicit) and the step
* `s`, `i`, `a`: the state, the place in the menu, and the action there

The result is a proposition. -/
structure IsMove (D : Proposal n St Ar Ah Γ Θ) (could : St → List (List Ah))
    {t : GTree (D.peopleSig could) St ℝ} (st : Step t) (s : St)
    (i : (D.peopleSig could).Act (.inl s)) (a : Ar) : Prop where
  /-- the state is not an end state -/
  go : D.model.terminal s = false
  /-- the action stands at this place -/
  get : (D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]? = some a
  /-- the root of the tree is the robot's decision at this state -/
  label : t.label? = some (.inl s)
  /-- the step takes this place -/
  act : st.actAt = some ⟨.inl s, i⟩

/-- **The action that a step of the tree stands for**: the state and the robot's action, if the step
is a decision of the robot.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `could`: the data and what the humans may do
* `t`: the tree in which the step is taken (implicit)
* `st`: the step

The result is a pair, or nothing for a step of the humans or of chance. -/
noncomputable def moved (D : Proposal n St Ar Ah Γ Θ) (could : St → List (List Ah))
    {t : GTree (D.peopleSig could) St ℝ} (st : Step t) : Option (St × Ar) :=
  match st.actAt with
  | some ⟨.inl s, i⟩ => (D.model.robotMenu s)[@Fin.val
      ((D.model.robotMenu s).length - 1 + 1) i]?.map fun a => (s, a)
  | some ⟨.inr _, _⟩ => none
  | none => none

/-- **The robot's choices on the way to a node.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `could`: the data and what the humans may do
* `T`: the tree (implicit)
* `p`: the way

The result is the list of the states and actions, in the order of the play. -/
noncomputable def moves (D : Proposal n St Ar Ah Γ Θ) (could : St → List (List Ah))
    {T : GTree (D.peopleSig could) St ℝ} (p : Path T) : List (St × Ar) :=
  p.prefixes.filterMap fun x => D.moved could x.2

variable {D : Proposal n St Ar Ah Γ Θ} {could : St → List (List Ah)}

/-- the tree of a play is one of these trees.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`: the laws of the data
* `N`, `s`, `h`: a bound of the number of rounds that is at least the rank of the state

The result is `OfPeople`. -/
theorem ofPeople_tree (hD : D.Ok) {N : ℕ} {s : St} (h : D.model.rank s ≤ N) :
    OfPeople D could (D.peopleTree could N s) := by
  cases hs : D.model.terminal s with
  | true =>
    rw [peopleTree_end N hs]
    exact .ended s
  | false =>
    cases N with
    | zero => exact absurd (terminal_of_rank hD h) (by rw [hs]; exact Bool.false_ne_true)
    | succ N => exact .robot N s hs h

/-- **Every step** leads to one of these trees again, and it is the robot's decision for an action,
or a step at a node that the robot does not own.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list
* `t`, `ht`, `st`: a tree at a node of the tree of a play, and a step in it

The result is both facts. -/
theorem people_cases (hD : D.Ok) (hC : D.May could) {t : GTree (D.peopleSig could) St ℝ}
    (ht : OfPeople D could t) (st : Step t) : OfPeople D could st.target ∧
      ((D.moved could st = none ∧ ∀ s, t.label? ≠ some (.inl s)) ∨
        ∃ s i a, IsMove D could st s i a) := by
  cases ht with
  | ended s => cases st
  | robot N s hs h =>
    have key : ∀ st : Step (D.peopleTree could (N + 1) s), ∃ i a, IsMove D could st s i a ∧
        st.target = D.answerTree could (D.peopleTree could N) s a := by
      rw [peopleTree_go N hs]
      intro st
      cases st with
      | dec i =>
        obtain ⟨a, ha⟩ := menu_get hD hs i
        refine ⟨i, a, ⟨hs, ha, rfl, rfl⟩, ?_⟩
        show ((D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]?.map
          _).getD _ = _
        rw [ha]
        rfl
    obtain ⟨i, a, hc, e⟩ := key st
    exact ⟨e ▸ .answer N s a hs (List.mem_of_getElem? hc.get) h, .inr ⟨s, i, a, hc⟩⟩
  | answer N s a hs ha h =>
    have key : ∀ st : Step (D.answerTree could (D.peopleTree could N) s a),
        (∃ as ∈ could s, st.target = chanceOf (D.model.trans s a as) (D.peopleTree could N) s) ∧
          D.moved could st = none := by
      intro st
      cases st with
      | dec j =>
        obtain ⟨as, has⟩ := could_get hC hs j
        refine ⟨⟨as, List.mem_of_getElem? has, ?_⟩, rfl⟩
        show ((could s)[@Fin.val ((could s).length - 1 + 1) j]?.map _).getD _ = _
        rw [has]
        rfl
    obtain ⟨⟨as, has, e⟩, h1⟩ := key st
    exact ⟨e ▸ .draw N s a as hs ha has h, .inl ⟨h1, fun s' e' =>
      Sum.inr_ne_inl (Option.some.inj (show some (Sum.inr s) = some (Sum.inl s') from e'))⟩⟩
  | draw N s a as hs ha has h =>
    have key : ∀ (ι : Responsibility.Ix) (w : ι.T → ℝ)
        (child : ι.T → GTree (D.peopleSig could) St ℝ) (st : Step (.chance ι w child)),
        (∃ j, st.target = child j) ∧ D.moved could st = none := by
      intro ι w child st
      cases st with
      | chn j => exact ⟨⟨j, rfl⟩, rfl⟩
    have get : ∀ o : Option (St × ℝ), (∀ x, o = some x →
        x ∈ (D.model.trans s a as).entries.filter fun x => decide (x.2 ≠ 0)) →
          OfPeople D could ((o.map fun x => D.peopleTree could N x.1).getD (.outcome s)) :=
      fun o ho => by
        cases o with
        | none => exact .ended s
        | some x =>
          have := hD.wf.form.rank_lt s hs a ha as (hC.joint s hs as has) x.1
            (charges_of_mem (ho x rfl))
          exact ofPeople_tree hD (by omega)
    obtain ⟨⟨j, e⟩, e'⟩ := key _ _ _ st
    exact ⟨e ▸ get _ fun x hx => List.mem_of_getElem? hx, .inl ⟨e', fun s' h' =>
      Option.some_ne_none _ (show none = some (Sum.inl s') from h').symm⟩⟩

/-- the trees at the nodes below are of the same kind.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list
* `t`, `h`, `p`: a tree at a node of the tree of a play, and a way in it

The result is `OfPeople`. -/
theorem OfPeople.subtree (hD : D.Ok) (hC : D.May could) {t : GTree (D.peopleSig could) St ℝ}
    (h : OfPeople D could t) (p : Path t) : OfPeople D could p.subtree := by
  induction p with
  | here => exact h
  | cons st p ih => exact ih (people_cases hD hC h st).1

/-! ### The minimax likelihood at the nodes -/

variable {I : Type} [DecidableEq I] {ag : OwnerMap (D.peopleSig could) I}
  {G : Responsibility.Group I} {IM : InfoModel I (D.peopleSig could) St ℝ}
  {T : GTree (D.peopleSig could) St ℝ}

/-- the likelihood of harm at a node where the robot decides reads its state only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list
* `ag`, `G`, `hG`, `hP`: the owners of the information sets, and a group that owns those of the
  robot and none of the humans
* `t`, `ht`, `s`, `hl`: a tree at a node of the tree of a play that starts with the robot's decision
  at `s`
* `σ`, `τ`, `r`: the strategies of the group and of the others, and a resolution of the ambiguity

The result is an equation. -/
theorem like_at (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) {t : GTree (D.peopleSig could) St ℝ} (ht : OfPeople D could t)
    {s : St} (hl : t.label? = some (.inl s)) (σ τ : Responsibility.Profile (D.peopleSig could))
    (r : Res t) : like ag G D.harmEvent σ τ t r = D.risk could σ τ s := by
  cases ht with
  | ended s' => exact absurd (show none = some (Sum.inl s) from hl).symm (Option.some_ne_none _)
  | robot N s' hs h =>
    have e : (D.peopleTree could (N + 1) s').label? = some (.inl s') := by
      rw [peopleTree_go N hs]
      rfl
    obtain rfl : s' = s := Sum.inl_injective (Option.some.inj (e.symm.trans hl))
    exact like_people hD hC hG hP σ τ _ _ h r
  | answer N s' a hs ha h =>
    exact absurd (Option.some.inj (show some (Sum.inr s') = some (Sum.inl s) from hl))
      Sum.inr_ne_inl
  | draw N s' a as hs ha has h =>
    exact absurd (show none = some (Sum.inl s) from hl).symm (Option.some_ne_none _)

/-- the worst likelihood of a strategy at such a node.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`, `ag`, `G`, `hG`, `hP`: as in `like_at`
* `T`, `hT`: a tree at a node of the tree of a play
* `IM`, `hIM`: an information model that keeps the information sets apart
* `p`, `s`, `hl`: a position where the robot decides at `s`
* `σ`: the strategy

The result is an equation. -/
theorem lam_at (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) (hT : OfPeople D could T) (hIM : KeepsLabels IM) {p : Path T}
    {s : St} (hl : p.subtree.label? = some (.inl s))
    (σ : Responsibility.Profile (D.peopleSig could)) :
    lam IM ag G D.harmEvent T p σ = pmax fun τ => D.risk could σ τ s :=
  congrArg pmax (funext fun τ => inner_const fun _ q hq =>
    like_at hD hC hG hP (hT.subtree hD hC q) ((hIM T ag G p q hq).trans hl) σ τ _)

/-- **The minimax likelihood of harm at a state is `W(s)`.**

* the arguments: as in `lam_at`

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `ag`: who decides at each node (implicit)
* `G`: a group of players (implicit)
* `IM`: what each player knows (implicit)
* `T`: the tree (implicit)
* `hD`: the laws of the data
* `hT`: the tree is one of the play
* `p`: a path in the tree (implicit)
* `s`: the end state (implicit)
* `hC`, `hG`, `hP`, `hIM`: `D.May could`; `∀ (s : St), ag (Sum.inl s) ∈ G`; `∀ (s : St), ag (Sum.inr
  s) ∉ G`; `Constrained.KeepsLabels IM`
* `hl`: `p.subtree.label? = some (Sum.inl s)`

The result is an equation. -/
theorem mu_at (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) (hT : OfPeople D could T) (hIM : KeepsLabels IM) {p : Path T}
    {s : St} (hl : p.subtree.label? = some (.inl s)) :
    mu IM ag G D.harmEvent T p = D.worstHarm could s := by
  obtain ⟨σ, hσ⟩ := exists_safe hD hC
  refine le_antisymm ((pmin_le _ σ).trans ?_) (le_pmin fun σ' => ?_)
  · rw [lam_at hD hC hG hP hT hIM hl]
    exact pmax_le fun τ => hσ τ s
  · rw [lam_at hD hC hG hP hT hIM hl]
    obtain ⟨τ, h, -⟩ := exists_answer hD hC σ'
    exact (h s).trans (le_pmax (fun τ => D.risk could σ' τ s) τ)

/-- **The minimax likelihood of harm after an action** is the greatest mean of `W` at the next
state.

* the arguments: as in `lam_at`; and
* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `ag`: who decides at each node (implicit)
* `G`: a group of players (implicit)
* `IM`: what each player knows (implicit)
* `T`: the tree (implicit)
* `hD`: the laws of the data
* `hT`: the tree is one of the play
* `p`: a path in the tree (implicit)
* `s`: the end state (implicit)
* `hC`, `hG`, `hP`, `hIM`: `D.May could`; `∀ (s : St), ag (Sum.inl s) ∈ G`; `∀ (s : St), ag (Sum.inr
  s) ∉ G`; `Constrained.KeepsLabels IM`
* `hl`: `p.subtree.label? = some (Sum.inl s)`
* `i`, `a`, `hs`, `ha`: the place in the menu and the action there, at a state before the end

The result is an equation. -/
theorem muAct_at (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) (hT : OfPeople D could T) (hIM : KeepsLabels IM) {p : Path T}
    {s : St} (hl : p.subtree.label? = some (.inl s)) (hs : D.model.terminal s = false)
    {i : (D.peopleSig could).Act (.inl s)} {a : Ar}
    (ha : (D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]? = some a) :
    muActDec IM ag G D.harmEvent T p (.inl s) i =
      D.afterWorst could (D.worstHarm could) s a := by
  have get : ∀ σ : Responsibility.Profile (D.peopleSig could),
      (D.model.robotMenu s)[D.robotPlace could (Function.update σ (.inl s) i) s]? = some a :=
    fun σ => (congrArg (fun k : (D.peopleSig could).Act (.inl s) => (D.model.robotMenu s)[@Fin.val
      ((D.model.robotMenu s).length - 1 + 1) k]?) (Function.update_self (β := fun y =>
        (D.peopleSig could).Act y) (Sum.inl s) i σ)).trans ha
  obtain ⟨σ, hσ⟩ := exists_safe hD hC
  refine le_antisymm ((pmin_le _ σ).trans ?_) (le_pmin fun σ' => ?_)
  · rw [lam_at hD hC hG hP hT hIM hl]
    refine pmax_le fun τ => ?_
    obtain ⟨as, has⟩ : ∃ as, (could s)[D.peoplePlace could τ s]? = some as :=
      could_get hC hs (τ (.inr s))
    have hm := List.mem_of_getElem? ha
    have hj := List.mem_of_getElem? has
    have hq := hC.joint s hs as hj
    rw [risk_go hD hC hs (get σ) has]
    refine le_trans ?_ (le_lmax (f := fun as => (D.model.trans s a as).expect (D.worstHarm could))
      hj)
    refine FinDist.domQB_expect_mono _ (hD.wf.form.trans_prob s hs a hm as hq).1 _ _
      fun s' hs' => ?_
    have hr := hD.wf.form.rank_lt s hs a hm as hq s' hs'
    refine (le_of_eq (risk_congr hD hC (fun s'' h'' => ?_) s' hr)).trans (hσ τ s')
    exact Function.update_of_ne (fun e => absurd (Sum.inl_injective e) fun e => by
      rw [e] at h''
      exact lt_irrefl _ h'') _ _
  · rw [lam_at hD hC hG hP hT hIM hl]
    obtain ⟨τ, -, h⟩ := exists_answer hD hC (Function.update σ' (.inl s) i)
    exact (h s hs a (get σ')).trans
      (le_pmax (fun τ => D.risk could (Function.update σ' (.inl s) i) τ s) τ)

/-- **The caused increase in the minimax likelihood is the contribution to harm**, at every decision
of the robot.

* the arguments: as in `lam_at`; and
* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `ag`: who decides at each node (implicit)
* `G`: a group of players (implicit)
* `IM`: what each player knows (implicit)
* `T`: the tree (implicit)
* `hD`: the laws of the data
* `hT`: the tree is one of the play
* `p`: a path in the tree (implicit)
* `hC`, `hG`, `hP`, `hIM`: `D.May could`; `∀ (s : St), ag (Sum.inl s) ∈ G`; `∀ (s : St), ag (Sum.inr
  s) ∉ G`; `Constrained.KeepsLabels IM`
* `π`: a policy; it is not read
* `st`, `s`, `i`, `a`, `hc`: a step at `p` that is the robot's decision for the action `a` at `s`

The result is an equation. -/
theorem dmu_at (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) (hT : OfPeople D could T) (hIM : KeepsLabels IM)
    (π : St → FinDist ℝ Ar) {p : Path T} {st : Step p.subtree} {s : St}
    {i : (D.peopleSig could).Act (.inl s)} {a : Ar} (hc : IsMove D could st s i a) :
    dmu IM ag G D.harmEvent T p st = D.harmWorst could π s a := by
  have h1 : muAct IM ag G D.harmEvent T p st = muActDec IM ag G D.harmEvent T p (.inl s) i := by
    rw [muAct, hc.act]
  rw [dmu, h1, muAct_at hD hC hG hP hT hIM hc.label hc.go hc.get,
    mu_at hD hC hG hP hT hIM hc.label]
  rfl

/-! ### The sum over a play -/

/-- **A sum over the robot's choices.** Let a number `Δ` for the steps of the tree be `g(s,a)` where
the robot chooses `a` at `s`. Then its sum along the way to a node, over the decisions of the robot,
is the sum of `g` over the robot's choices.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `ag`: who decides at each node (implicit)
* `G`: a group of players (implicit)
* `T`: the tree (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `hG`, `hP`: the group owns the decisions of the robot and none of the humans
* `hT`: the tree is one of the play
* `Δ`, `g`, `h`: the two numbers, and that they agree at every choice of the robot
* `p`: the node

The result is an equation. -/
theorem pathSum_moves (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) (hT : OfPeople D could T) {Δ : (q : Path T) → Step q.subtree → ℝ}
    {g : St → Ar → ℝ} (h : ∀ (q : Path T) (st : Step q.subtree) (s : St)
      (i : (D.peopleSig could).Act (.inl s)) (a : Ar), IsMove D could st s i a → Δ q st = g s a)
    (p : Path T) :
    pathSum ag G T Δ p = ((D.moves could p).map fun c => g c.1 c.2).sum := by
  refine sum_filterMap p.prefixes fun x _ => ?_
  rcases (people_cases hD hC (hT.subtree hD hC x.1) x.2).2 with ⟨h1, hl⟩ | ⟨s', i, a, hc⟩
  · have h2 : x.1.subtree.isGdec ag G = false := by
      cases h : x.1.subtree.label? with
      | none => exact isGdec_of_none h
      | some y =>
        cases y with
        | inl s' => exact absurd h (hl s')
        | inr s' =>
          cases e : x.1.subtree with
          | decision z child =>
            rw [e] at h
            obtain rfl : z = .inr s' := Option.some.inj h
            exact decide_eq_false (hP s')
          | outcome o => rfl
          | ambiguity ι child => rfl
          | chance ι w child => rfl
    rw [h2, h1]
    rfl
  · have h1 : D.moved could x.2 = some (s', a) := by
      rw [moved, hc.act]
      show (D.model.robotMenu s')[@Fin.val ((D.model.robotMenu s').length - 1 + 1) i]?.map _ = _
      rw [hc.get]
      rfl
    rw [isGdec_of_label hc.label (hG s'), h1]
    exact h x.1 x.2 s' i a hc

/-- **The sum of the contributions to harm over a play is a degree of responsibility**, also if the
humans' behaviour is not known. At every node of the tree in which the humans decide, the sum of the
contributions of the third reading along the way is the backward degree of responsibility of the
robot for the harm in variant 2 of the library, the caused increase in the minimax likelihood.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`: the data of the rule (implicit)
* `could`: what the humans may do at each state, as lists of joint actions (implicit)
* `hD`, `hC`: the laws of the data and of the list of what the humans may do
* `ag`, `G`, `hG`, `hP`: the owners of the information sets, and a group that owns those of the
  robot and none of the humans; for example the robot alone
* `IM`, `hIM`: an information model that keeps the information sets apart
* `N`, `s`, `hN`: a bound of the number of rounds that is at least the rank of the start state
* `π`: a policy; it is not read
* `p`: the way from the start to the node

The result is an equation. -/
theorem worst_degree_eq_sum (hD : D.Ok) (hC : D.May could) (hG : ∀ s, ag (.inl s) ∈ G)
    (hP : ∀ s, ag (.inr s) ∉ G) (hIM : KeepsLabels IM) {N : ℕ} {s : St}
    (hN : D.model.rank s ≤ N) (π : St → FinDist ℝ Ar) (p : Path (D.peopleTree could N s)) :
    Rb_quwods IM ag G D.harmEvent (D.peopleTree could N s) p =
      ((D.moves could p).map fun c => D.harmWorst could π c.1 c.2).sum := by
  have hT := ofPeople_tree (could := could) hD hN
  exact pathSum_moves hD hC hG hP hT (fun _ _ _ _ _ hc => dmu_at hD hC hG hP hT hIM π hc) p

end Proposal

end SafeAgents.Constrained
