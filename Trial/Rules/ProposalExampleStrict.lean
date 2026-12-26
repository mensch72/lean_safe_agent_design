import Trial.Rules.ProposalExampleColumns
import Trial.Rules.ProposalStrict

/-!
# Tea or salad: a risk is not strict causation (trial)

In the example of `Trial/Rules/ProposalExample.lean` the robot can bring the tea over slippery
stairs; then somebody is hurt with probability 1/4.

**`home_risk_degrees`**: right after this choice the degree of responsibility of the robot for the
harm is 1/4 in variant 1 of the responsibility library, as in the variants 2 to 4
(`Proposal.degrees_eq_sum`), and 0 in variant 0, strict causation. So a positive sum of
contributions to harm does not mean that variant 0 is 1: the converse of
`Proposal.sum_pos_of_strict` is false.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (Path OwnerMap Rb_clbodm Rb_lbods)

/-- **A risk counts in variant 1 and not in variant 0.** In the tree of the example there is a node,
right after the choice of the slippery stairs, at which variant 1 is 1/4 and variant 0 is 0.

* `[DecidableEq I]`: equality in `I` can be decided
* `I`, `ag`, `G`, `hG`: the agents, the owners of the information sets, and a group that owns all of
  them; for example the robot alone

The result is such a node. -/
theorem home_risk_degrees {I : Type} [DecidableEq I] {ag : OwnerMap home.playSig I}
    {G : Responsibility.Group I} (hG : ∀ y, ag y ∈ G) :
    ∃ p : Path (home.robotTree 2 .start), home.choices p = [(.start, .risk)] ∧
      Rb_lbods ag G home.harmEvent (home.robotTree 2 .start) p = 1 / 4 ∧
      Rb_clbodm ag G home.harmEvent (home.robotTree 2 .start) p = 0 := by
  have hN : home.model.rank .start ≤ 2 := le_rfl
  have hl : (home.robotTree 2 .start).label? = some HomeSt.start := by
    rw [Proposal.robotTree_go 1 (show home.model.terminal .start = false from rfl)]
    rfl
  obtain ⟨st, i, hc⟩ := Proposal.exists_choice (Proposal.ofPlay_tree home_ok hN) hl
    (show HomeAct.risk ∈ [HomeAct.safe, .block, .mute, .risk, .own] by decide)
  have h1 : home.chosen st = some (HomeSt.start, HomeAct.risk) := by
    rw [Proposal.chosen, hc.act]
    show (home.model.robotMenu .start)[@Fin.val ((home.model.robotMenu .start).length - 1 + 1)
      i]?.map _ = _
    rw [hc.get]
    rfl
  have h2 : home.choices (.cons st .here) = [(HomeSt.start, HomeAct.risk)] := by
    have h : home.choices (Path.cons st .here) = (home.chosen st).toList := by
      cases h : home.chosen st <;> simp [Proposal.choices, Path.prefixes, h]
    rw [h, h1]
    rfl
  -- the contribution of the choice is 1/4, and the least probability of harm was 0
  let π : HomeSt → FinDist ℝ HomeAct := fun s => uniformTie (homeModel.robotMenu s)
  have hπ : IsPolicy homeModel.robotMenu π :=
    fun s => ⟨uniformTie_isTie.onList _, uniformTie_isTie.prob _⟩
  obtain ⟨e1, -, -, e4, -⟩ := home_harm hπ (Or.inl rfl)
  have h3 : home.after home.leastHarm .start .safe = 0 := by
    refine (home_first (ν := homeModel.joint) rfl _ _).trans ((home_five _).1.trans ?_)
    exact (home_harm_mid hπ .free).1.trans (ite_eq_right (by decide))
  refine ⟨.cons st .here, h2, ?_, ?_⟩
  · refine (Proposal.degrees_eq_sum home_ok hG keepsLabels_ownerInfo hN π _).1.trans ?_
    rw [h2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact e4
  · obtain ⟨h4, h5⟩ := Proposal.strict_iff home_ok hG hN (.cons st .here)
    refine h5.resolve_left fun h => ?_
    obtain ⟨c, hc', -, h6⟩ := h4.1 h
    rw [h2] at hc'
    obtain rfl := List.mem_singleton.1 hc'
    have h7 : home.after home.leastHarm .start .risk - home.leastHarm .start = 1 / 4 := e4
    have h8 : home.after home.leastHarm .start .safe - home.leastHarm .start = 0 := e1
    have h9 : home.after home.leastHarm .start .risk = 1 := h6
    linarith

end SafeAgents.Constrained
