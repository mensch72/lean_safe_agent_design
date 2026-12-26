import Trial.Rules.ProposalDegree

/-!
# Strict causation and the contributions to harm (trial)

Variant 0 of the responsibility library, `Rb_clbodm`, is 1 if the event became certain directly
after a decision of the group, and else 0. This file relates it to the first reading of the
contribution to harm (`Proposal.harmLeast`), in the decision tree of a play (`Proposal.robotTree`).
The variants 1 to 4 are in `Trial/Rules/ProposalDegree.lean`.

* `Proposal.certain_robotTree`: harm is certain at a state exactly if the least probability of harm
  that the robot can still reach is 1.
* **`Proposal.strict_iff`**: variant 0 is 1 exactly if at some choice on the way this least
  probability rose from a value below 1 to 1.
* **`Proposal.sum_pos_of_strict`**: then the sum of the contributions along the way is positive. The
  converse is false (`Trial/Rules/ProposalExampleStrict.lean`): an action that raises the least
  probability of harm from 0 to 1/4 contributes 1/4, and variant 0 is 0.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Responsibility (GTree Path Step OwnerMap lmin_le exists_lmin_eq Rb_clbodm)

variable {n : ℕ} {St Ar Ah Γ Θ : Type}

/-- An expected value of a function that is at most 1 is 1 only if every charged value is 1.

* `α`: the points
* `d`, `hd`: a probability
* `f`, `h`: a function that is at most 1 at every charged point

The result is the equivalence. -/
theorem expect_eq_one {α : Type} {d : FinDist ℝ α} (hd : d.IsProb) {f : α → ℝ}
    (h : ∀ a, d.Charges a → f a ≤ 1) : d.expect f = 1 ↔ ∀ a, d.Charges a → f a = 1 := by
  constructor
  · rintro he a ⟨w, hw, h0⟩
    have h1 : (d.entries.map fun q => q.2 * (1 - f q.1)).sum = 0 := by
      have h2 : d.expect (fun a => (-1) * f a + 1) = 0 := by
        rw [expect_add_const hd, FinDist.expect_const_mul, he]
        norm_num
      refine Eq.trans (congrArg List.sum (List.map_congr_left fun q _ => ?_)) h2
      show q.2 * (1 - f q.1) = q.2 • ((-1) * f q.1 + 1)
      rw [smul_eq_mul]
      ring
    have h2 : w * (1 - f a) ≤ 0 := h1 ▸ List.single_le_sum (fun x hx => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      by_cases hq0 : q.2 = 0
      · rw [hq0, zero_mul]
      · exact mul_nonneg (hd.1 q hq) (sub_nonneg.2 (h _ ⟨q.2, hq, hq0⟩))) _
        (List.mem_map.2 ⟨(a, w), hw, rfl⟩)
    have h3 : 0 < w := lt_of_le_of_ne (hd.1 _ hw) (Ne.symm h0)
    nlinarith [h a ⟨w, hw, h0⟩]
  · intro h1
    refine (FinDist.expect_congr d f (fun _ => 1) fun q hq h0 => h1 q.1 ⟨q.2, hq, h0⟩).trans ?_
    rw [FinDist.domQB_expect_const, hd.2, one_smul]

/-- A property of the entry at each place of a list is a property of its entries.

* `α`: the entries
* `l`, `hl`: a list that is not empty
* `P`: a property of the entry at a place

The result is the equivalence. -/
theorem forall_place {α : Type} {l : List α} (hl : l ≠ []) {P : Option α → Prop} :
    (∀ i : Fin (l.length - 1 + 1), P l[(i : ℕ)]?) ↔ ∀ a ∈ l, P (some a) := by
  have hlen := List.length_pos_iff.2 hl
  constructor
  · intro h a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact List.getElem?_eq_getElem hi ▸ h ⟨i, by omega⟩
  · intro h i
    have hi : (i : ℕ) < l.length := by omega
    exact List.getElem?_eq_getElem hi ▸ h _ (List.getElem_mem hi)

namespace Proposal

variable {D : Proposal n St Ar Ah Γ Θ}

/-- The least probability of harm is at most 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `s`: the state

The result is `V(s) ≤ 1`. -/
theorem leastHarm_le_one (hD : D.Ok) (s : St) : D.leastHarm s ≤ 1 := by
  induction hr : D.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    cases hs : D.model.terminal s with
    | true =>
      rw [(harm_end (fun _ => uniformTie []) hs).1]
      split_ifs <;> norm_num
    | false =>
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hD.wf.form.robotMenu_ok s hs).1
      rw [leastHarm_step hD hs]
      exact (lmin_le _ ha).trans (expect_le_of_charged (nextLaw_isProb hD hs ha) fun s' hs' =>
        ih _ (nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha hs') s' rfl)

/-- After an action, the expected least probability of harm is 1 exactly if it is 1 at every
possible next state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `s`, `hs`, `a`, `ha`: a state that is not terminal and an action of its menu

The result is the equivalence. -/
theorem after_eq_one (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) :
    D.after D.leastHarm s a = 1 ↔ ∀ q ∈ D.nextList s a, D.leastHarm q.1 = 1 := by
  classical
  refine (expect_eq_one (nextLaw_isProb hD hs ha) fun s' _ => leastHarm_le_one hD s').trans
    ⟨fun h q hq => h q.1 (mem_nextList hq).1, ?_⟩
  rintro h s' ⟨w, hw, h0⟩
  exact h (s', w) (List.mem_filter.2 ⟨hw, decide_eq_true h0⟩)

/-- The least probability of harm at a state is 1 exactly if it is 1 after every action.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `D`, `hD`: the data and their laws
* `s`, `hs`: a state that is not terminal

The result is the equivalence. -/
theorem leastHarm_eq_one (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) :
    D.leastHarm s = 1 ↔ ∀ a ∈ D.model.robotMenu s, D.after D.leastHarm s a = 1 := by
  rw [leastHarm_step hD hs]
  constructor
  · exact fun h a ha => le_antisymm (expect_le_of_charged (nextLaw_isProb hD hs ha) fun s' _ =>
      leastHarm_le_one hD s') (h.ge.trans (lmin_le _ ha))
  · intro h
    obtain ⟨a, ha, e⟩ := exists_lmin_eq (D.after D.leastHarm s) (hD.wf.form.robotMenu_ok s hs).1
    rw [e, h a ha]

variable [DecidableEq St] [Fintype St]

/-- **Harm is certain after an action** exactly if the expected least probability of harm is 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws
* `s`, `hs`, `a`, `ha`: a state that is not terminal and an action of its menu
* `T`, `h`: the tree from each state on, with this property at the possible next states

The result is the equivalence. -/
theorem certain_drawTree (hD : D.Ok) {s : St} (hs : D.model.terminal s = false) {a : Ar}
    (ha : a ∈ D.model.robotMenu s) {T : St → GTree D.playSig St ℝ}
    (h : ∀ q ∈ D.nextList s a, ((T q.1).certain D.harmEvent = true ↔ D.leastHarm q.1 = 1)) :
    (D.drawTree T s a).certain D.harmEvent = true ↔ D.after D.leastHarm s a = 1 := by
  have e : (D.drawTree T s a).certain D.harmEvent = true ↔
      ∀ j : Fin ((D.nextList s a).length - 1 + 1), (((D.nextList s a)[(j : ℕ)]?.map fun q =>
        T q.1).getD (.outcome s)).certain D.harmEvent = true := by
    exact (List.all_eq_true (l := List.finRange ((D.nextList s a).length - 1 + 1))).trans
      ⟨fun h j => h j (List.mem_finRange j), fun h j _ => h j⟩
  rw [e, forall_place (nextList_ne_nil hD hs ha)
    (P := fun o => ((o.map fun q => T q.1).getD (.outcome s)).certain D.harmEvent = true),
    after_eq_one hD hs ha]
  exact forall₂_congr h

/-- **Harm is certain in the tree of a play** exactly if the least probability of harm that the
robot can still reach is 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws
* `N`, `s`, `h`: a bound of the number of choices that is at least the rank of the start state

The result is the equivalence. -/
theorem certain_robotTree (hD : D.Ok) : ∀ (N : ℕ) (s : St), D.model.rank s ≤ N →
    ((D.robotTree N s).certain D.harmEvent = true ↔ D.leastHarm s = 1) := by
  have fin : ∀ (N : ℕ) (s : St), D.model.terminal s = true →
      ((D.robotTree N s).certain D.harmEvent = true ↔ D.leastHarm s = 1) := fun N s hs => by
    rw [robotTree_end N hs, (harm_end (fun _ => uniformTie []) hs).1]
    show decide (D.harmful s = true) = true ↔ _
    rw [decide_eq_true_iff]
    split_ifs with h <;> simp [h]
  intro N
  induction N with
  | zero => exact fun s h => fin 0 s (terminal_of_rank hD h)
  | succ N ih =>
    intro s h
    cases hs : D.model.terminal s with
    | true => exact fin _ s hs
    | false =>
      have e : (D.robotTree (N + 1) s).certain D.harmEvent = true ↔
          ∀ i : Fin ((D.model.robotMenu s).length - 1 + 1), (((D.model.robotMenu s)[(i : ℕ)]?.map
            fun a => D.drawTree (D.robotTree N) s a).getD (.outcome s)).certain D.harmEvent =
              true := by
        rw [robotTree_go N hs]
        exact (List.all_eq_true (l := List.finRange ((D.model.robotMenu s).length - 1 + 1))).trans
          ⟨fun h j => h j (List.mem_finRange j), fun h j _ => h j⟩
      rw [e, forall_place (hD.wf.form.robotMenu_ok s hs).1 (P := fun o => ((o.map fun a =>
        D.drawTree (D.robotTree N) s a).getD (.outcome s)).certain D.harmEvent = true),
        leastHarm_eq_one hD hs]
      refine forall₂_congr fun a ha => certain_drawTree hD hs ha fun q hq => ih q.1 ?_
      have := nextLaw_rank_lt hD.wf hD.wf.joint_joint hs ha (mem_nextList hq).1
      omega

variable {I : Type} [DecidableEq I] {ag : OwnerMap D.playSig I} {G : Responsibility.Group I}

/-- harm is certain at a decision node exactly if the least probability of harm is 1 at its state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`: the data and their laws
* `t`, `ht`, `s`, `hl`: a tree at a node of the tree of a play that starts with the decision at `s`

The result is the equivalence. -/
theorem certain_label (hD : D.Ok) {t : GTree D.playSig St ℝ} (ht : OfPlay D t) {s : D.playSig.Y}
    (hl : t.label? = some s) : t.certain D.harmEvent = true ↔ D.leastHarm s = 1 := by
  cases ht with
  | ended s' => exact absurd (show none = some s from hl).symm (Option.some_ne_none s)
  | choice N s' hs h =>
    have e : (D.robotTree (N + 1) s').label? = some s' := by
      rw [robotTree_go N hs]
      rfl
    obtain rfl : s' = s := Option.some.inj (e.symm.trans hl)
    exact certain_robotTree hD (N + 1) s' h
  | draw N s' a hs ha h => exact absurd (show none = some s from hl).symm (Option.some_ne_none s)

/-- **Variant 0, strict causation**: it is 1 exactly if some choice on the way raised the least
probability of harm from a value below 1 to 1. Else it is 0.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`: the data and their laws
* `ag`, `G`, `hG`: the owners of the information sets, and a group that owns all of them; for
  example the robot alone
* `N`, `s`, `hN`: a bound of the number of choices that is at least the rank of the start state
* `p`: the way from the start to the node

The result is both facts. -/
theorem strict_iff (hD : D.Ok) (hG : ∀ y, ag y ∈ G) {N : ℕ} {s : St} (hN : D.model.rank s ≤ N)
    (p : Path (D.robotTree N s)) :
    (Rb_clbodm ag G D.harmEvent (D.robotTree N s) p = 1 ↔ ∃ c ∈ D.choices p,
      D.leastHarm c.1 < 1 ∧ D.after D.leastHarm c.1 c.2 = 1) ∧
    (Rb_clbodm ag G D.harmEvent (D.robotTree N s) p = 1 ∨
      Rb_clbodm ag G D.harmEvent (D.robotTree N s) p = 0) := by
  have hT := ofPlay_tree hD hN
  have key : ∀ x ∈ p.prefixes, ((x.1.subtree.isGdec ag G && x.2.target.certain D.harmEvent &&
      !x.1.subtree.certain D.harmEvent) = true ↔ ∃ c, D.chosen x.2 = some c ∧
        D.leastHarm c.1 < 1 ∧ D.after D.leastHarm c.1 c.2 = 1) := fun x _ => by
    rcases (step_cases hD (hT.subtree hD x.1) x.2).2 with ⟨hl, ha⟩ | ⟨s, i, a, hc⟩
    · have h1 : D.chosen x.2 = none := by
        rw [chosen, ha]
        rfl
      rw [isGdec_of_none hl, h1]
      simp
    · have h1 : D.chosen x.2 = some (s, a) := by
        rw [chosen, hc.act]
        show (D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]?.map _ = _
        rw [hc.get]
        rfl
      obtain ⟨M, hM, e⟩ := hc.target
      have ha := List.mem_of_getElem? hc.get
      have h2 : x.2.target.certain D.harmEvent = true ↔ D.after D.leastHarm s a = 1 := by
        rw [e]
        refine certain_drawTree hD hc.go ha fun q hq => certain_robotTree hD M q.1 ?_
        have := nextLaw_rank_lt hD.wf hD.wf.joint_joint hc.go ha (mem_nextList hq).1
        omega
      have h3 := certain_label hD (hT.subtree hD x.1) hc.label
      have h4 : D.leastHarm s < 1 ↔ ¬ D.leastHarm s = 1 :=
        ⟨fun h => h.ne, fun h => lt_of_le_of_ne (leastHarm_le_one hD s) h⟩
      rw [isGdec_of_label hc.label (hG s), h1, Bool.true_and, Bool.and_eq_true, h2,
        Bool.not_eq_true', ← Bool.not_eq_true, h3]
      constructor
      · exact fun h => ⟨_, rfl, h4.2 h.2, h.1⟩
      · rintro ⟨c, hc', h⟩
        obtain rfl := Option.some.inj hc'
        exact ⟨h.2, h4.1 h.1⟩
  have h : (p.prefixes.any fun x => x.1.subtree.isGdec ag G && x.2.target.certain D.harmEvent &&
      !x.1.subtree.certain D.harmEvent) = true ↔ ∃ c ∈ D.choices p,
        D.leastHarm c.1 < 1 ∧ D.after D.leastHarm c.1 c.2 = 1 := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨c, hc, h'⟩ := (key x hx).1 h
      exact ⟨c, List.mem_filterMap.2 ⟨x, hx, hc⟩, h'⟩
    · rintro ⟨c, hc, h'⟩
      obtain ⟨x, hx, e⟩ := List.mem_filterMap.1 hc
      exact ⟨x, hx, (key x hx).2 ⟨c, e, h'⟩⟩
  rw [← h, Rb_clbodm]
  split_ifs with h0
  · exact ⟨⟨fun _ => h0, fun _ => rfl⟩, Or.inl rfl⟩
  · exact ⟨⟨fun h' => absurd h' zero_ne_one, fun h' => absurd h' h0⟩, Or.inr rfl⟩

/-- a choice on the way is an action of the menu at a state that is not terminal.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have (implicit)
* `[DecidableEq St]`, `[Fintype St]`: equality in `St` can be decided; `St` is finite
* `D`, `hD`, `N`, `s`, `hN`, `p`: as in `strict_iff`
* `c`, `hc`: a choice on the way

The result is both facts. -/
theorem choices_ok (hD : D.Ok) {N : ℕ} {s : St} (hN : D.model.rank s ≤ N)
    (p : Path (D.robotTree N s)) {c : St × Ar} (hc : c ∈ D.choices p) :
    D.model.terminal c.1 = false ∧ c.2 ∈ D.model.robotMenu c.1 := by
  obtain ⟨x, -, e⟩ := List.mem_filterMap.1 hc
  rcases (step_cases hD ((ofPlay_tree hD hN).subtree hD x.1) x.2).2 with ⟨-, ha⟩ | ⟨s, i, a, h⟩
  · rw [chosen, ha] at e
    exact absurd e.symm (Option.some_ne_none c)
  · have h1 : D.chosen x.2 = some (s, a) := by
      rw [chosen, h.act]
      show (D.model.robotMenu s)[@Fin.val ((D.model.robotMenu s).length - 1 + 1) i]?.map _ = _
      rw [h.get]
      rfl
    obtain rfl := Option.some.inj (h1.symm.trans e)
    exact ⟨h.go, List.mem_of_getElem? h.get⟩

/-- **If variant 0 is 1, the sum of the contributions along the way is positive.** The converse is
false (`home_risk_degrees`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `I`: the number of humans, the states, the robot's actions, the
  humans' actions, the goals of the humans, the types that the principal may have, the constraints
  (implicit)
* `[DecidableEq St]`, `[Fintype St]`, `[DecidableEq I]`: equality in `St` can be decided; `St` is
  finite; equality in `I` can be decided
* `D`, `hD`, `ag`, `G`, `hG`, `N`, `s`, `hN`, `p`: as in `strict_iff`
* `π`: a policy; it is not read
* `h`: variant 0 is 1 at the node

The result is `0 < Σ ρ`, for the first reading of `ρ`. -/
theorem sum_pos_of_strict (hD : D.Ok) (hG : ∀ y, ag y ∈ G) {N : ℕ} {s : St}
    (hN : D.model.rank s ≤ N) (π : St → FinDist ℝ Ar) (p : Path (D.robotTree N s))
    (h : Rb_clbodm ag G D.harmEvent (D.robotTree N s) p = 1) :
    0 < ((D.choices p).map fun c => D.harmLeast π c.1 c.2).sum := by
  obtain ⟨c, hc, h1, h2⟩ := (strict_iff hD hG hN p).1.1 h
  refine lt_of_lt_of_le ?_ (List.single_le_sum (fun x hx => ?_) _ (List.mem_map.2 ⟨c, hc, rfl⟩))
  · rw [harmLeast, h2]
    exact sub_pos.2 h1
  · obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hx
    have h3 := choices_ok hD hN p hc'
    exact (harm_nonneg hD π h3.1 h3.2).1

end Proposal

end SafeAgents.Constrained
