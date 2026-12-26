import Trial.Rules.ProposalDegreeNodes

/-!
# The sum of the contributions to harm is a degree of responsibility (trial)

The first reading of the contribution to harm in `Trial/Rules/Proposal.lean` (`Proposal.harmLeast`)
says by how much an action raises the least probability of harm that the robot can still reach. This
file relates its sum over a play to the backward degrees of responsibility of the library
`Responsibility/`, in the decision tree of the play (`Proposal.robotTree` of
`Trial/Rules/ProposalTree.lean`; in it the humans are predicted, so they count as chance).

**Main result** (`Proposal.degrees_eq_sum`): at every node of that tree, the sum of the
contributions along the way to the node **equals** the backward degree of responsibility of the
robot for the harm, in **four** variants of the library:

* variant 1, `Rb_lbods`: the caused increase in the guaranteed likelihood;
* variant 2, `Rb_quwods`: the caused increase in the minimax likelihood;
* variant 3, `Rb_odquws`: the risk taken;
* variant 4, `Rb_odquwns`: negligence.

So these four variants agree here. They can differ in trees in which other agents with unknown
behaviour decide. Variants 2 to 4 read what the robot can tell apart. The result holds for every
information model that never confuses two different states (`KeepsLabels`), for example for the two
models of the library (`keepsLabels_ownerInfo`, `keepsLabels_groupRecall`).

Variant 0, strict causation, is in `Trial/Rules/ProposalStrict.lean`. The tree is well formed in the
sense of the library (`Trial/Rules/ProposalTreeWF.lean`).

Together with `Proposal.harmChance_eq_sum`: the mean of this degree over the plays is the
probability of harm less the least probability of harm that the robot could have reached.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Proposal.chosen`, `Proposal.choices`.
-/

namespace SafeAgents.Constrained

open Responsibility (GTree Path Step OwnerMap InfoModel pmin_congr lmin_le exists_lmin_eq gammaT
  dgamma lam mu muActDec muAct dmu rhoDec rho rhoMin rhoMin_nonneg drho pathSum Rb_lbods Rb_quwods
  Rb_odquws Rb_odquwns)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

namespace Proposal

variable [DecidableEq St] [Fintype St]

/-! ### The choices on the way to a node -/

/-- **The choice that a step of the tree stands for**: the state and the robot's action, if the step
is a decision.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data
* `t`: the tree in which the step is taken (implicit)
* `st`: the step

The result is a pair, or nothing for a step of chance. -/
noncomputable def chosen (D : Proposal n St Ar Ah Γ Θ) {t : GTree D.playSig St ℝ} (st : Step t) :
    Option (St × Ar) :=
  st.actAt.bind fun c => (D.model.robotMenu c.1)[@Fin.val
    ((D.model.robotMenu c.1).length - 1 + 1) c.2]?.map fun a => (c.1, a)

/-- **The choices on the way to a node**, in their order.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data
* `T`: the tree (implicit)
* `p`: the way from the root to the node

The result is a list of pairs: the state and the action that the robot takes there. -/
noncomputable def choices (D : Proposal n St Ar Ah Γ Θ) {T : GTree D.playSig St ℝ} (p : Path T) :
    List (St × Ar) :=
  p.prefixes.filterMap fun x => D.chosen x.2

variable {D : Proposal n St Ar Ah Γ Θ} {I : Type} [DecidableEq I] {ag : OwnerMap D.playSig I}
  {G : Responsibility.Group I} {IM : InfoModel I D.playSig St ℝ} {T : GTree D.playSig St ℝ}

/-! ### One decision, in the four variants -/

/-- **Variant 1**: the caused increase in the guaranteed likelihood is the contribution to harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the players of
  the tree (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`: the data and their laws
* `ag`, `G`, `hG`: the owners of the information sets, and a group that owns all of them
* `T`, `hT`: a tree at a node of the tree of a play
* `π`: a policy; it is not read
* `p`, `st`, `s`, `i`, `a`, `hc`: a node of `T`, and a step there that is the decision for `a` at
  `s`

The result is `Δγ = ρ(s,a)`. -/
theorem dgamma_eq (hD : D.Ok) (hG : ∀ y, ag y ∈ G) (hT : OfPlay D T) (π : St → FinDist ℝ Ar)
    {p : Path T} {st : Step p.subtree} {s : D.playSig.Y} {i : D.playSig.Act s} {a : Ar}
    (hc : IsChoice D st s i a) : dgamma ag G D.harmEvent T p st = D.harmLeast π s a := by
  obtain ⟨N, hN, e⟩ := hc.target
  have h := gammaT_nodes hD hG (hT.subtree hD p) hc.label hc.go hN (List.mem_of_getElem? hc.get)
  show gammaT ag G D.harmEvent st.target - gammaT ag G D.harmEvent p.subtree = _
  rw [e, h.1, h.2]
  rfl

/-- the worst-case likelihood of a strategy at a decision node is its probability of harm there.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the players of
  the tree (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`, `ag`, `G`, `hG`, `T`, `hT`: as in `dgamma_eq`
* `IM`, `hIM`: an information model that keeps the states apart
* `p`, `s`, `hl`: a node of `T` with the decision at `s`
* `σ`: the strategy

The result is `λ(p, σ) = H(s)`. -/
theorem lam_eq (hD : D.Ok) (hG : ∀ y, ag y ∈ G) (hT : OfPlay D T) (hIM : KeepsLabels IM)
    {p : Path T} {s : D.playSig.Y} (hl : p.subtree.label? = some s)
    (σ : Responsibility.Profile D.playSig) :
    lam IM ag G D.harmEvent T p σ = D.harmChance (D.strategyPolicy σ) s :=
  max_const fun τ _ q hq =>
    like_label hD hG (hT.subtree hD q) ((hIM T ag G p q hq).trans hl) σ τ _

/-- **Variant 2**: the caused increase in the minimax likelihood is the contribution to harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the players of
  the tree (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`, `ag`, `G`, `hG`, `T`, `hT`, `π`, `p`, `st`, `s`, `i`, `a`, `hc`: as in `dgamma_eq`
* `IM`, `hIM`: an information model that keeps the states apart

The result is `Δμ = ρ(s,a)`. -/
theorem dmu_eq (hD : D.Ok) (hG : ∀ y, ag y ∈ G) (hT : OfPlay D T) (hIM : KeepsLabels IM)
    (π : St → FinDist ℝ Ar) {p : Path T} {st : Step p.subtree} {s : D.playSig.Y}
    {i : D.playSig.Act s} {a : Ar} (hc : IsChoice D st s i a) :
    dmu IM ag G D.harmEvent T p st = D.harmLeast π s a := by
  have h1 : muAct IM ag G D.harmEvent T p st = muActDec IM ag G D.harmEvent T p s i := by
    rw [muAct, hc.act]
  have h2 : muActDec IM ag G D.harmEvent T p s i = D.after D.leastHarm s a :=
    (pmin_congr fun σ => (lam_eq hD hG hT hIM hc.label _).trans
      (harmChance_update hD σ hc.go hc.get)).trans
        (pmin_after hD hc.go (List.mem_of_getElem? hc.get))
  have h3 : mu IM ag G D.harmEvent T p = D.leastHarm s :=
    (pmin_congr fun σ => lam_eq hD hG hT hIM hc.label σ).trans (pmin_strategy hD s)
  rw [dmu, h1, h2, h3]
  rfl

/-- **Variant 3**: the risk taken is the contribution to harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the players of
  the tree (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`, `ag`, `G`, `hG`, `T`, `hT`, `π`, `p`, `st`, `s`, `i`, `a`, `hc`: as in `dgamma_eq`
* `IM`, `hIM`: an information model that keeps the states apart

The result is `ρ(p, st) = ρ(s,a)`. -/
theorem rho_eq (hD : D.Ok) (hG : ∀ y, ag y ∈ G) (hT : OfPlay D T) (hIM : KeepsLabels IM)
    (π : St → FinDist ℝ Ar) {p : Path T} {st : Step p.subtree} {s : D.playSig.Y}
    {i : D.playSig.Act s} {a : Ar} (hc : IsChoice D st s i a) :
    rho IM ag G D.harmEvent T p st = D.harmLeast π s a := by
  have h1 : rho IM ag G D.harmEvent T p st = rhoDec IM ag G D.harmEvent T p s i := by
    rw [rho, hc.act]
  rw [h1]
  refine max_const fun τ r q hq => ?_
  have hl := (hIM T ag G p q hq).trans hc.label
  exact congrArg₂ (· - ·)
    ((pmin_congr fun σ => (like_label hD hG (hT.subtree hD q) hl _ τ _).trans
      (harmChance_update hD σ hc.go hc.get)).trans
        (pmin_after hD hc.go (List.mem_of_getElem? hc.get)))
    ((pmin_congr fun σ => like_label hD hG (hT.subtree hD q) hl σ τ _).trans (pmin_strategy hD s))

/-- the least risk at a decision is 0: some action contributes nothing to harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the players of
  the tree (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`, `ag`, `G`, `hG`, `T`, `hT`, `p`, `st`, `s`, `i`, `a`, `hc`: as in `dgamma_eq`
* `IM`, `hIM`: an information model that keeps the states apart

The result is that the least risk is 0. -/
theorem rhoMin_eq (hD : D.Ok) (hG : ∀ y, ag y ∈ G) (hT : OfPlay D T) (hIM : KeepsLabels IM)
    {p : Path T} {st : Step p.subtree} {s : D.playSig.Y} {i : D.playSig.Act s} {a : Ar}
    (hc : IsChoice D st s i a) : rhoMin IM ag G D.harmEvent T p = 0 := by
  refine le_antisymm ?_ (rhoMin_nonneg IM ag G D.harmEvent p)
  obtain ⟨b, hb, e⟩ := exists_lmin_eq (D.after D.leastHarm s) (hD.wf.form.robotMenu_ok s hc.go).1
  obtain ⟨st', i', hc'⟩ := exists_choice (hT.subtree hD p) hc.label hb
  refine (lmin_le _ (Step.mem_all st')).trans (le_of_eq ?_)
  rw [rho_eq hD hG hT hIM (fun _ => uniformTie []) hc']
  show D.after D.leastHarm s b - D.leastHarm s = 0
  rw [leastHarm_step hD hc.go, e, sub_self]

/-- **Variant 4**: negligence is the contribution to harm.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the players of
  the tree (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`, `ag`, `G`, `hG`, `T`, `hT`, `π`, `p`, `st`, `s`, `i`, `a`, `hc`: as in `dgamma_eq`
* `IM`, `hIM`: an information model that keeps the states apart

The result is `Δρ(p, st) = ρ(s,a)`. -/
theorem drho_eq (hD : D.Ok) (hG : ∀ y, ag y ∈ G) (hT : OfPlay D T) (hIM : KeepsLabels IM)
    (π : St → FinDist ℝ Ar) {p : Path T} {st : Step p.subtree} {s : D.playSig.Y}
    {i : D.playSig.Act s} {a : Ar} (hc : IsChoice D st s i a) :
    drho IM ag G D.harmEvent T p st = D.harmLeast π s a := by
  rw [drho, rho_eq hD hG hT hIM π hc, rhoMin_eq hD hG hT hIM hc, sub_zero]

/-! ### The sum over a play -/

/-- a degree that sums up the contributions along the way.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the players of
  the tree (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`, `ag`, `G`, `hG`, `T`, `hT`, `π`: as in `dgamma_eq`
* `Δ`, `h`: a number for each step at a node, which is the contribution to harm at every decision
* `p`: a node

The result: the sum of `Δ` over the decisions on the way is the sum of the contributions. -/
theorem pathSum_eq (hD : D.Ok) (hG : ∀ y, ag y ∈ G) (hT : OfPlay D T) (π : St → FinDist ℝ Ar)
    {Δ : (q : Path T) → Step q.subtree → ℝ}
    (h : ∀ q (st : Step q.subtree) s i a, IsChoice D st s i a → Δ q st = D.harmLeast π s a)
    (p : Path T) :
    pathSum ag G T Δ p = ((D.choices p).map fun c => D.harmLeast π c.1 c.2).sum := by
  refine sum_filterMap p.prefixes fun x _ => ?_
  rcases (step_cases hD (hT.subtree hD x.1) x.2).2 with ⟨hl, ha⟩ | ⟨s, i, a, hc⟩
  · have h1 : D.chosen x.2 = none := by
      rw [chosen, ha]
      rfl
    rw [isGdec_of_none hl, h1]
    rfl
  · have h1 : D.chosen x.2 = some (s, a) := by
      rw [chosen, hc.act]
      show (D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]?.map _ = _
      rw [hc.get]
      rfl
    rw [isGdec_of_label hc.label (hG s), h1]
    exact h _ _ _ _ _ hc

/-- **The sum of the contributions to harm over a play is a degree of responsibility.** At every
node of the tree of the play, in particular at every end, the sum of the contributions `ρ` of the
first reading along the way is the backward degree of responsibility of the robot for the harm, in
the variants 1, 2, 3 and 4 of the library.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the players of
  the tree (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`: the data and their laws
* `ag`, `G`, `hG`: the owners of the information sets, and a group that owns all of them; for
  example the robot alone
* `IM`, `hIM`: an information model that keeps the states apart, for the variants 2 to 4
* `N`, `s`, `hN`: a bound of the number of choices that is at least the rank of the start state
* `π`: a policy; it is not read
* `p`: the way from the start to the node

The result is the list of the four equations. -/
theorem degrees_eq_sum (hD : D.Ok) (hG : ∀ y, ag y ∈ G) (hIM : KeepsLabels IM) {N : ℕ} {s : St}
    (hN : D.model.rank s ≤ N) (π : St → FinDist ℝ Ar) (p : Path (D.robotTree N s)) :
    Rb_lbods ag G D.harmEvent (D.robotTree N s) p =
        ((D.choices p).map fun c => D.harmLeast π c.1 c.2).sum ∧
      Rb_quwods IM ag G D.harmEvent (D.robotTree N s) p =
        ((D.choices p).map fun c => D.harmLeast π c.1 c.2).sum ∧
      Rb_odquws IM ag G D.harmEvent (D.robotTree N s) p =
        ((D.choices p).map fun c => D.harmLeast π c.1 c.2).sum ∧
      Rb_odquwns IM ag G D.harmEvent (D.robotTree N s) p =
        ((D.choices p).map fun c => D.harmLeast π c.1 c.2).sum := by
  have hT := ofPlay_tree hD hN
  exact ⟨pathSum_eq hD hG hT π (fun _ _ _ _ _ hc => dgamma_eq hD hG hT π hc) p,
    pathSum_eq hD hG hT π (fun _ _ _ _ _ hc => dmu_eq hD hG hT hIM π hc) p,
    pathSum_eq hD hG hT π (fun _ _ _ _ _ hc => rho_eq hD hG hT hIM π hc) p,
    pathSum_eq hD hG hT π (fun _ _ _ _ _ hc => drho_eq hD hG hT hIM π hc) p⟩

end Proposal

end SafeAgents.Constrained
