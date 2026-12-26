import Responsibility.Results.Lemmas
import Trial.Rules.ProposalTree

/-!
# Least likelihoods in the tree of a play (trial)

Preparations for `Trial/Rules/ProposalDegree.lean`, which shows that the sum of the contributions to
harm over a play is a backward degree of responsibility.

* `Proposal.exists_strategy`, `Proposal.pmin_strategy`, `Proposal.pmin_after`: the least probability
  of harm over the strategies of the tree is `leastHarm`, at a state and after an action.
* `Proposal.harmChance_update`: what a strategy yields if it is changed at the present state.
* `KeepsLabels`: a property of information models: positions that cannot be told apart have the same
  label. Both information models of the library have it (`keepsLabels_ownerInfo`,
  `keepsLabels_groupRecall`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `KeepsLabels`.
-/

namespace SafeAgents.Constrained

open Responsibility (GTree Path Res Sig OwnerMap InfoModel pmin pmin_le le_pmin pmax pmax_le le_pmax
  rmin rmin_le le_rmin rmax rmax_le le_rmax cmax cmax_le self_le_cmax exists_lmin_eq ownerInfo
  groupRecall mem_positionsWithLabel)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-! ### Small facts on minima, maxima and lists -/

/-- the least value of a constant over strategies and resolutions.

* `S`, `O`: a signature and the outcomes (implicit)
* `t`: a tree
* `f`, `c`, `h`: a function of the strategy and the resolution that is constantly `c`

The result is `c`. -/
theorem min_const {S : Sig} {O : Type} {t : GTree S O ℝ}
    {f : Responsibility.Profile S → Res t → ℝ} {c : ℝ} (h : ∀ τ r, f τ r = c) :
    (pmin fun τ => rmin t fun r => f τ r) = c :=
  le_antisymm ((pmin_le _ S.defaultProfile).trans ((rmin_le _ (Res.default t)).trans (h _ _).le))
    (le_pmin fun τ => le_rmin fun r => (h τ r).ge)

/-- the greatest value of a constant over strategies, resolutions and an information class.

* `I`, `S`, `O`: the agents, a signature and the outcomes (implicit)
* `IM`, `ag`, `G`: an information model, the owners of the information sets, and a group
* `T`, `p`: a tree and a position in it
* `f`, `c`, `h`: a function that is `c` at every position of the class of `p`

The result is `c`. -/
theorem max_const {I : Type} {S : Sig} {O : Type} {IM : InfoModel I S O ℝ} {ag : OwnerMap S I}
    {G : Responsibility.Group I} {T : GTree S O ℝ} {p : Path T}
    {f : Responsibility.Profile S → Res T → Path T → ℝ} {c : ℝ}
    (h : ∀ τ r, ∀ q ∈ IM.cls T ag G p, f τ r q = c) :
    (pmax fun τ => rmax T fun r => cmax IM ag G T p fun q => f τ r q) = c := by
  refine le_antisymm (pmax_le fun τ => rmax_le fun r => cmax_le IM ag G fun q hq =>
    (h τ r q hq).le) ?_
  calc c = f S.defaultProfile (Res.default T) p :=
        (h S.defaultProfile (Res.default T) p (IM.self_mem T ag G p)).symm
    _ ≤ cmax IM ag G T p fun q => f S.defaultProfile (Res.default T) q :=
        self_le_cmax IM ag G p _
    _ ≤ rmax T fun r => cmax IM ag G T p fun q => f S.defaultProfile r q :=
        le_rmax (fun r => cmax IM ag G T p fun q => f S.defaultProfile r q) _
    _ ≤ _ := le_pmax (fun τ => rmax T fun r => cmax IM ag G T p fun q => f τ r q) _

/-- a sum over the entries that a list keeps.

* `α`, `β`: the entries of the two lists
* `l`: the list
* `f`: a number for each entry
* `g`: what an entry is turned into, if it is kept
* `k`: a number for each entry that is kept
* `h`: the number of an entry is the one of what it is turned into, or 0 if it is not kept

The result is the equation of the two sums. -/
theorem sum_filterMap {α β : Type} (l : List α) {f : α → ℝ} {g : α → Option β} {k : β → ℝ}
    (h : ∀ x ∈ l, f x = ((g x).map k).getD 0) :
    (l.map f).sum = ((l.filterMap g).map k).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases hx : g x with
    | none =>
      rw [hx] at h1
      rw [List.filterMap_cons_none hx, List.map_cons, List.sum_cons, h1, h2]
      exact zero_add _
    | some y =>
      rw [hx] at h1
      rw [List.filterMap_cons_some hx, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
        h1, h2]
      rfl

/-- **An information model that keeps the labels apart**: positions that the group cannot tell apart
have the same label. In the tree of a play the labels are the states.

* `I`, `S`, `O`: the agents, a signature and the outcomes (implicit)
* `IM`: the information model

The result is a proposition. -/
def KeepsLabels {I : Type} {S : Sig} {O : Type} (IM : InfoModel I S O ℝ) : Prop :=
  ∀ T ag G p, ∀ q ∈ IM.cls T ag G p, q.subtree.label? = p.subtree.label?

/-- the information model in which the owner of a decision knows its label keeps the labels apart.

* `I`, `S`, `O`: the agents, a signature and the outcomes (implicit)

The result is `KeepsLabels`. -/
theorem keepsLabels_ownerInfo {I : Type} {S : Sig} {O : Type} :
    KeepsLabels (ownerInfo : InfoModel I S O ℝ) := fun T ag G p q hq => by
  rcases List.mem_cons.1 hq with rfl | hq
  · rfl
  · cases hl : p.subtree.label? with
    | none =>
      rw [hl] at hq
      exact absurd hq List.not_mem_nil
    | some y =>
      rw [hl] at hq
      exact (mem_positionsWithLabel y q).1 hq

/-- the information model in which the group also recalls its own past actions keeps the labels
apart.

* `[DecidableEq I]`: equality in `I` can be decided
* `I`, `S`, `O`: the agents, a signature and the outcomes (implicit)

The result is `KeepsLabels`. -/
theorem keepsLabels_groupRecall {I : Type} [DecidableEq I] {S : Sig} {O : Type} :
    KeepsLabels (groupRecall : InfoModel I S O ℝ) := fun T ag G p q hq => by
  rcases List.mem_cons.1 hq with rfl | hq
  · rfl
  · have hq := (List.mem_filter.1 hq).1
    cases hl : p.subtree.label? with
    | none =>
      rw [hl] at hq
      exact absurd hq List.not_mem_nil
    | some y =>
      rw [hl] at hq
      exact (mem_positionsWithLabel y q).1 hq

namespace Proposal

variable [DecidableEq St] [Fintype St] {D : Proposal n St Ar Ah Γ Θ}

/-! ### The least likelihood over the strategies -/

/-- **Some strategy reaches the least probability of harm at every state.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws

The result is a strategy with `H = V`. -/
theorem exists_strategy (hD : D.Ok) :
    ∃ σ : Responsibility.Profile D.playSig, ∀ s,
      D.harmChance (D.strategyPolicy σ) s = D.leastHarm s := by
  have h : ∀ s, ∃ i : Fin ((D.model.robotMenu s).length - 1 + 1), D.model.terminal s = false →
      ∃ a, (D.model.robotMenu s)[(i : ℕ)]? = some a ∧ D.after D.leastHarm s a = D.leastHarm s :=
    fun s => by
      cases hs : D.model.terminal s with
      | true => exact ⟨0, fun h => Bool.noConfusion h⟩
      | false =>
        obtain ⟨a, ha, e⟩ := exists_lmin_eq (D.after D.leastHarm s)
          (hD.wf.form.robotMenu_ok s hs).1
        obtain ⟨i, hi, e'⟩ := List.getElem_of_mem ha
        exact ⟨⟨i, by omega⟩, fun _ => ⟨a, by rw [List.getElem?_eq_getElem hi, e'],
          (leastHarm_step hD hs).trans e ▸ rfl⟩⟩
  choose σ hσ using h
  refine ⟨σ, fun s => ?_⟩
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true => rw [(harm_end (D.strategyPolicy σ) hs).1, (harm_end (D.strategyPolicy σ) hs).2]
    | false =>
      obtain ⟨a, ha, e⟩ := hσ s hs
      rw [harmChance_step hD (strategyPolicy_isPolicy σ) hs, strategyPolicy_eq ha,
        FinDist.expect_pure, ← e]
      exact after_reads hD hs (List.mem_of_getElem? ha) fun s' hs' => ih _ hs' s' rfl

/-- **The least probability of harm over the strategies** of the tree is `leastHarm`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws
* `s`: the state

The result is the equation. -/
theorem pmin_strategy (hD : D.Ok) (s : St) :
    (pmin fun σ : Responsibility.Profile D.playSig =>
      D.harmChance (D.strategyPolicy σ) s) = D.leastHarm s := by
  obtain ⟨σ, h⟩ := exists_strategy hD
  exact le_antisymm ((pmin_le _ σ).trans (h s).le)
    (le_pmin fun σ => leastHarm_le hD (strategyPolicy_isPolicy σ) s)

/-- **The least probability of harm after an action** over the strategies of the tree.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws
* `s`, `hs`, `a`, `ha`: a state that is not terminal and an action of its menu

The result is `E[V(s')|s,a]`, with `V = D.leastHarm`. -/
theorem pmin_after (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) :
    (pmin fun σ : Responsibility.Profile D.playSig =>
      D.after (D.harmChance (D.strategyPolicy σ)) s a) = D.after D.leastHarm s a := by
  obtain ⟨σ, h⟩ := exists_strategy hD
  refine le_antisymm ((pmin_le _ σ).trans (le_of_eq ?_)) (le_pmin fun σ => ?_)
  · exact congrArg (fun f => D.after f s a) (funext h)
  · exact FinDist.domQB_expect_mono _ (nextLaw_isProb hD hs ha).1 _ _
      fun s' _ => leastHarm_le hD (strategyPolicy_isPolicy σ) s'

/-- the policy of a strategy at a state reads the strategy at this state only.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`: the data of the rule (implicit)
* `σ`, `σ'`, `s`, `h`: two strategies that agree at the state

The result is the equation. -/
theorem strategyPolicy_congr {σ σ' : Responsibility.Profile D.playSig} {s : St} (h : σ s = σ' s) :
    D.strategyPolicy σ s = D.strategyPolicy σ' s := by
  unfold strategyPolicy place
  rw [h]

/-- **A strategy that is changed at the present state**: the probability of harm is the expected one
after the new action, under the old strategy.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws
* `σ`: the strategy
* `s`, `hs`: a state that is not terminal
* `i`, `a`, `ha`: a place of the menu and the action there

The result is `H(s) = E[H_σ(s')|s,a]` for the changed strategy. -/
theorem harmChance_update (hD : D.Ok) (σ : Responsibility.Profile D.playSig) {s : D.playSig.Y}
    (hs : D.model.terminal s = false) {i : D.playSig.Act s} {a : Ar}
    (ha : (D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]? = some a) :
    D.harmChance (D.strategyPolicy (Function.update σ s i)) s =
      D.after (D.harmChance (D.strategyPolicy σ)) s a := by
  have e : (D.model.robotMenu s)[D.place (Function.update σ s i) s]? = some a := by
    show (D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1)
      (Function.update σ s i s)]? = some a
    rw [Function.update_self]
    exact ha
  rw [harmChance_step hD (strategyPolicy_isPolicy _) hs, strategyPolicy_eq e, FinDist.expect_pure]
  refine after_reads hD hs (List.mem_of_getElem? ha) fun s' hs' => harmChance_reads fun t ht => ?_
  refine strategyPolicy_congr (Function.update_of_ne ?_ _ _)
  rintro rfl
  rcases ht with ht | rfl <;> omega

end Proposal

end SafeAgents.Constrained
