import Trial.AxiomPool.Menus

/-!
# The pool of axioms: freedom of choice when others move too (trial, for review)

A round in which a second player moves at the same time: `Duel Ω` gives the law of the outcome for
every pair of acts. If the second player is believed to act with the probabilities `b`, the first
has the menu `D.against b`; if one of them decides for both, the menu is `D.together`. The note's
metric reads `D.against b`, with the behaviour that the robot expects of the others.

| Axiom | the note's capability or metric | another version |
|---|---|---|
| `AxiomRightsOnly` | fails | the guaranteed chance meets it |
| `AxiomSameScope` | holds | fails for "within reach from the chance 1/2 on" |
| `AxiomOthersLose` | fails | the guaranteed chance meets it |
| `AxiomUncertain` | holds | fails for the worst own act |
| `AxiomUncertainPower` | holds for `ζ ≥ 1`, and only then (`uncertain_iff`) | |
| `AxiomAnnex`, `AxiomCoalition` | hold | fail for the worst own act |
| `AxiomGroupAtMost` | fails for `ζ ≥ 1` (`OthersGames.lean`) | |
| `AxiomGroupAtLeast` | exactly for two parts of a human (`OthersGames.lean`) | |

* `AxiomRightsOnly`: **what a human has power over follows from the rules of the game**, not from
  what the others are believed to do. This is the strict reading: the chance of each goal is the
  same for all beliefs. `AxiomSameScope` is the reading on **which** goals are within reach at all:
  it is the same for all beliefs that exclude no act.
* `AxiomOthersLose`: **if others lose options, no goal becomes less attainable.** `best_lose` says
  when the note's capability meets it: if the lost options are, for this goal, no better for the
  human than those that remain.
* `AxiomUncertain`: **not to know which of two behaviours the others have does not help**: the
  chance is at most the average of the chances under each; `AxiomUncertainPower`: the power is at
  most the greater of the two.
* `AxiomAnnex`: **to take over the decision of another does not lower power**; `AxiomCoalition`: **a
  group that decides jointly has at least the power of each member**, for the same goals.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Duel`, `against`, `together`, `guaranteed`, the axioms.
-/

namespace SafeAgents

namespace Pool

variable {Ω : Type}

/-! ### Two players who move at the same time -/

/-- **a round in which a second player moves at the same time.** What the second player observes of
the first can be folded into its acts (an act is then a rule for answering).

* `Ω`: the outcomes

The structure has five fields. -/
structure Duel (Ω : Type) where
  /-- the acts of the human whose power is measured -/
  Own : Type
  /-- the acts of the other player -/
  Other : Type
  /-- the human has finitely many acts -/
  [finOwn : Fintype Own]
  /-- the human has at least one act -/
  [neOwn : Nonempty Own]
  /-- the other has finitely many acts -/
  [finOther : Fintype Other]
  /-- the other has at least one act -/
  [neOther : Nonempty Other]
  /-- the probability of each outcome for each pair of acts -/
  law : Own → Other → Ω → ℝ

attribute [instance] Duel.finOwn Duel.neOwn Duel.finOther Duel.neOther

namespace Duel

/-- every pair of acts has a probability law on the outcomes.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `D`: the round

The result is a proposition. -/
def Ok [Fintype Ω] (D : Duel Ω) : Prop :=
  ∀ i j, (∀ ω, 0 ≤ D.law i j ω) ∧ ∑ ω, D.law i j ω = 1

/-- the believed behaviour of the other player is a probability law.

* `Ω`: the outcomes (implicit)
* `D`: the round
* `b`: the believed probability of each act of the other

The result is a proposition. -/
def Belief (D : Duel Ω) (b : D.Other → ℝ) : Prop := (∀ j, 0 ≤ b j) ∧ ∑ j, b j = 1

/-- **the human's menu against the believed behaviour of the other.**

* `Ω`: the outcomes (implicit)
* `D`: the round
* `b`: the believed probability of each act of the other

The result is the menu on the outcomes whose options are the human's acts. -/
noncomputable def against (D : Duel Ω) (b : D.Other → ℝ) : Menu Ω where
  Opt := D.Own
  law := fun i ω => ∑ j, b j * D.law i j ω

/-- **the menu of one who decides for both.**

* `Ω`: the outcomes (implicit)
* `D`: the round

The result is the menu on the outcomes whose options are the pairs of acts. -/
def together (D : Duel Ω) : Menu Ω where
  Opt := D.Own × D.Other
  law := fun i => D.law i.1 i.2

/-- the same round with the roles exchanged.

* `Ω`: the outcomes (implicit)
* `D`: the round

The result is the round in which the other player is the one whose power is measured. -/
def swap (D : Duel Ω) : Duel Ω where
  Own := D.Other
  Other := D.Own
  law := fun j i => D.law i j

/-- the round in which the other player has kept the acts of `T` only.

* `Ω`: the outcomes (implicit)
* `hT`: `T.Nonempty`
* `D`: the round
* `T`: the acts that are kept, with `hT`: at least one

The result is the round. -/
def keep (D : Duel Ω) (T : Finset D.Other) (hT : T.Nonempty) : Duel Ω :=
  haveI : Nonempty T := hT.to_subtype
  { Own := D.Own, Other := T, law := fun i j => D.law i j.1 }

variable [Fintype Ω]

/-- the chance of a goal for a pair of acts.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `D`: the round
* `u`: how far each outcome attains the goal
* `i`, `j`: the acts of the human and of the other

The result is a real. -/
noncomputable def chance (D : Duel Ω) (u : Ω → ℝ) (i : D.Own) (j : D.Other) : ℝ :=
  ∑ ω, D.law i j ω * u ω

/-- **the guaranteed chance of a goal**: the greatest chance that the human can be sure of, whatever
the other does.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `D`: the round
* `u`: how far each outcome attains the goal

The result is `max_i min_j` of the chance, a real. -/
noncomputable def guaranteed (D : Duel Ω) (u : Ω → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    Finset.univ.inf' Finset.univ_nonempty fun j => D.chance u i j

/-- the guaranteed chance is what the best act has against the worst answer.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `D`: the round
* `u`: how far each outcome attains the goal

The result is the conjunction: every act has an answer that leaves at most the guaranteed chance,
and some act has at least the guaranteed chance against all answers. -/
theorem guaranteed_spec (D : Duel Ω) (u : Ω → ℝ) :
    (∀ i, ∃ j, D.chance u i j ≤ D.guaranteed u) ∧ ∃ i, ∀ j, D.guaranteed u ≤ D.chance u i j := by
  constructor
  · intro i
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := D.Other))
      fun j => D.chance u i j
    exact ⟨j, hj.symm.le.trans (Finset.le_sup' (fun i => Finset.univ.inf' Finset.univ_nonempty
      fun j => D.chance u i j) (Finset.mem_univ i))⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := D.Own))
      fun i => Finset.univ.inf' Finset.univ_nonempty fun j => D.chance u i j
    exact ⟨i, fun j => hi.le.trans (Finset.inf'_le (fun j => D.chance u i j) (Finset.mem_univ j))⟩

/-- the menu against a belief is a menu.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hD`, `hb`: `D.Ok`; `D.Belief b`
* `D`: the round, with `hD`: its laws are probability laws
* `b`: the belief, with `hb`: a probability law

The result is the property. -/
theorem Ok.against {D : Duel Ω} (hD : D.Ok) {b : D.Other → ℝ} (hb : D.Belief b) :
    (D.against b).Ok := fun i =>
  ⟨fun ω => Finset.sum_nonneg fun j _ => mul_nonneg (hb.1 j) ((hD i j).1 ω), by
    show ∑ ω, ∑ j, b j * D.law i j ω = 1
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun j _ => by rw [(hD i j).2, mul_one]]
    exact hb.2⟩

/-- the menu of one who decides for both is a menu.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hD`: `D.Ok`
* `D`: the round, with `hD`: its laws are probability laws

The result is the property. -/
theorem Ok.together {D : Duel Ω} (hD : D.Ok) : D.together.Ok := fun i => hD i.1 i.2

/-- the chance of a goal under an option of `against` is the believed average of the chances.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `D`: the round
* `b`: the belief
* `u`: how far each outcome attains the goal
* `i`: the human's act

The result is the equation. -/
theorem sum_against (D : Duel Ω) (b : D.Other → ℝ) (u : Ω → ℝ) (i : D.Own) :
    ∑ ω, (D.against b).law i ω * u ω = ∑ j, b j * D.chance u i j := by
  show ∑ ω, (∑ j, b j * D.law i j ω) * u ω = _
  simp only [chance, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ω _ => mul_assoc _ _ _

omit [Fintype Ω] in
/-- a sum over pairs whose first member is fixed.

* `[Fintype A]`, `[Fintype B]`, `[DecidableEq A]`: `A` is finite; `B` is finite; equality in `A` can
  be decided
* `A`, `B`: the two types (implicit)
* `i`: the fixed first member
* `f`: the weights of the second members
* `g`: the summand

The result is the equation. -/
theorem sum_pair {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] (i : A) (f : B → ℝ)
    (g : A → B → ℝ) :
    ∑ k : A × B, (if k.1 = i then f k.2 else 0) * g k.1 k.2 = ∑ j, f j * g i j := by
  rw [Fintype.sum_prod_type]
  show ∑ x, ∑ y, (if x = i then f y else 0) * g x y = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro x _ hx
    simp [hx]
  · simp

omit [Fintype Ω] in
/-- **one who decides for both can do whatever the human can do alone.**

* `Ω`: the outcomes (implicit)
* `hb`: `D.Belief b`
* `D`: the round
* `b`: the belief about the other, with `hb`: a probability law

The result is that the human's menu lies within the joint one: each own act is a lottery between
pairs of acts. -/
theorem against_within (D : Duel Ω) {b : D.Other → ℝ} (hb : D.Belief b) :
    (D.against b).Within D.together := by
  classical
  intro (i : D.Own)
  refine ⟨fun k => if k.1 = i then b k.2 else 0, fun k => ?_, ?_, fun ω => ?_⟩
  · beta_reduce
    split_ifs
    exacts [hb.1 _, le_rfl]
  · have h := sum_pair i b fun _ _ => 1
    simp only [mul_one] at h
    exact h.trans hb.2
  · exact (sum_pair i b fun x y => D.law x y ω).symm

omit [Fintype Ω] in
/-- the same for the other player.

* `Ω`: the outcomes (implicit)
* `hc`: `D.swap.Belief c`
* `D`: the round
* `c`: the belief about the human's act, with `hc`: a probability law

The result is that the other's menu lies within the joint one. -/
theorem swap_within (D : Duel Ω) {c : D.Own → ℝ} (hc : D.swap.Belief c) :
    (D.swap.against c).Within D.together := by
  intro j
  obtain ⟨r, h0, h1, h2⟩ := D.swap.against_within hc j
  refine ⟨fun k => r (k.2, k.1), fun k => h0 _, ?_, fun ω => ?_⟩
  · rw [← h1]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  · rw [h2 ω]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

end Duel

variable [Fintype Ω]

/-! ### The axioms -/

/-- **a rating of goals in a round with another player**: what one version of capability says for
each round, belief about the other, and goal.

* `Ω`: the outcomes

The result is a type of functions. -/
abbrev GameChance (Ω : Type) : Type 1 := ∀ D : Duel Ω, (D.Other → ℝ) → (Ω → ℝ) → ℝ

/-- the note's version: the greatest chance against the believed behaviour.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite -/
noncomputable def believed : GameChance Ω := fun D b u => (D.against b).best u

/-- the version that does not read the belief: the guaranteed chance.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite -/
noncomputable def sure : GameChance Ω := fun D _ u => D.guaranteed u

/-- the chance of the goal under the worst own act, against the believed behaviour: what the human
gets in any case.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite -/
noncomputable def least : GameChance Ω := fun D b u =>
  Finset.univ.inf' Finset.univ_nonempty fun i => ∑ j, b j * D.chance u i j

/-- the version in which a goal is within reach only from the chance 1/2 on.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite -/
noncomputable def half : GameChance Ω := fun D b u =>
  if 1 / 2 ≤ (D.against b).best u then (D.against b).best u else 0

/-- **power follows from the rules of the game** (strict reading): the chance of each goal is the
same for all beliefs about the other player.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `C`: the version

The axiom quantifies over the round `D`, two beliefs `b` and `b'`, and the goal `u`. The result is a
proposition. -/
def AxiomRightsOnly (C : GameChance Ω) : Prop := ∀ (D : Duel Ω) (b b' : D.Other → ℝ) (u : Ω → ℝ),
  D.Ok → D.Belief b → D.Belief b' → (∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) → C D b u = C D b' u

/-- **which goals are within reach follows from the rules of the game** (the reading on scope):
under two beliefs that exclude no act of the other, the same goals have a positive chance.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `C`: the version

The axiom quantifies over the round `D`, two beliefs `b` and `b'` with positive probabilities, and
the goal `u`. The result is a proposition. -/
def AxiomSameScope (C : GameChance Ω) : Prop := ∀ (D : Duel Ω) (b b' : D.Other → ℝ) (u : Ω → ℝ),
  D.Ok → D.Belief b → D.Belief b' → (∀ j, 0 < b j) → (∀ j, 0 < b' j) →
    (∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) → (0 < C D b u ↔ 0 < C D b' u)

/-- **if the other player loses options, no goal becomes less attainable.** The belief about the
acts that are left is the old one, divided by its sum.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `C`: the version

The axiom quantifies over the round `D`, the set `T` of the acts that are left, with a positive
believed probability, the belief `b` and the goal `u`. The result is a proposition. -/
def AxiomOthersLose (C : GameChance Ω) : Prop := ∀ (D : Duel Ω) (T : Finset D.Other)
  (hT : T.Nonempty) (b : D.Other → ℝ) (u : Ω → ℝ), D.Ok → D.Belief b → 0 < ∑ j ∈ T, b j →
    (∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) →
      C D b u ≤ C (D.keep T hT) (fun j => b j.1 / ∑ k ∈ T, b k) u

/-- **not to know which of two behaviours the other has does not help.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `C`: the version

The axiom quantifies over the round `D`, two beliefs `b` and `b'`, the probability `c` of the first,
and the goal `u`. The result is a proposition. -/
def AxiomUncertain (C : GameChance Ω) : Prop := ∀ (D : Duel Ω) (b b' : D.Other → ℝ) (c : ℝ)
  (u : Ω → ℝ), D.Ok → D.Belief b → D.Belief b' → 0 ≤ c → c ≤ 1 → (∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) →
    C D (fun j => c * b j + (1 - c) * b' j) u ≤ c * C D b u + (1 - c) * C D b' u

/-- the same for a metric of power: with the uncertain behaviour the power is at most the greater of
the two.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `X`: the metric of menus

The axiom quantifies over the round `D`, two beliefs `b` and `b'`, and the probability `c` of the
first. The result is a proposition. -/
def AxiomUncertainPower (X : Menu Ω → ℝ) : Prop := ∀ (D : Duel Ω) (b b' : D.Other → ℝ) (c : ℝ),
  D.Ok → D.Belief b → D.Belief b' → 0 ≤ c → c ≤ 1 →
    X (D.against fun j => c * b j + (1 - c) * b' j) ≤ max (X (D.against b)) (X (D.against b'))

/-- **to take over the decision of another player does not lower power.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `X`: the metric of menus

The axiom quantifies over the round `D` and the belief `b` about the other's act. The result is a
proposition. -/
def AxiomAnnex (X : Menu Ω → ℝ) : Prop := ∀ (D : Duel Ω) (b : D.Other → ℝ), D.Ok → D.Belief b →
  X (D.against b) ≤ X D.together

/-- **a group that decides jointly has at least the power of each member**, for the same goals.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `X`: the metric of menus

The axiom quantifies over the round `D`, the belief `b` about the second member's act and the belief
`c` about the first member's. The result is a proposition. -/
def AxiomCoalition (X : Menu Ω → ℝ) : Prop := ∀ (D : Duel Ω) (b : D.Other → ℝ) (c : D.Own → ℝ),
  D.Ok → D.Belief b → D.swap.Belief c →
    X (D.against b) ≤ X D.together ∧ X (D.swap.against c) ≤ X D.together

/-! ### The note's version -/

/-- the note's capability as a maximum over the own acts.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `D`: the round
* `b`: the belief about the other
* `u`: the goal
* `i`: an own act

The result is the conjunction: every act gives at most the capability, and some act attains it. -/
theorem believed_spec (D : Duel Ω) (b : D.Other → ℝ) (u : Ω → ℝ) :
    (∀ i, ∑ j, b j * D.chance u i j ≤ believed D b u) ∧
      ∃ i, believed D b u = ∑ j, b j * D.chance u i j := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [← D.sum_against b u i]
    exact (D.against b).le_best u i
  · obtain ⟨i, hi⟩ := (D.against b).exists_best u
    exact ⟨i, hi.trans (D.sum_against b u i)⟩

/-- a chance is not negative.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hD`, `hu`: `D.Ok`; `∀ (ω : Ω), 0 ≤ u ω ∧ u ω ≤ 1`
* `D`: the round, with `hD`: its laws are probability laws
* `u`: the goal, with `hu`: between 0 and 1
* `i`, `j`: the two acts

The result is the inequality. -/
theorem chance_nonneg {D : Duel Ω} (hD : D.Ok) {u : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω ∧ u ω ≤ 1)
    (i : D.Own) (j : D.Other) : 0 ≤ D.chance u i j :=
  Finset.sum_nonneg fun ω _ => mul_nonneg ((hD i j).1 ω) (hu ω).1

/-- **which goals the note finds within reach follows from the rules of the game**: with a belief
that excludes no act, exactly those that some pair of acts can attain.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hD`, `hb`, `hu`: `D.Ok`; `∀ (j : D.Other), 0 < b j`; `∀ (ω : Ω), 0 ≤ u ω ∧ u ω ≤ 1`
* `D`: the round, with `hD`: its laws are probability laws
* `b`: the belief, with `hb`: positive for every act
* `u`: the goal, with `hu`: between 0 and 1

The result is the equivalence. -/
theorem believed_pos_iff {D : Duel Ω} (hD : D.Ok) {b : D.Other → ℝ} (hb : ∀ j, 0 < b j) {u : Ω → ℝ}
    (hu : ∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) : 0 < believed D b u ↔ ∃ i j, 0 < D.chance u i j := by
  obtain ⟨h1, i, hi⟩ := believed_spec D b u
  constructor
  · intro h
    rw [hi] at h
    obtain ⟨j, -, hj⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := fun j => b j * D.chance u i j) (by simpa using h)
    exact ⟨i, j, (mul_pos_iff_of_pos_left (hb j)).1 hj⟩
  · rintro ⟨i, j, h⟩
    refine lt_of_lt_of_le ?_ (h1 i)
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hb j).le (chance_nonneg hD hu i j))
      ⟨j, Finset.mem_univ _, mul_pos (hb j) h⟩

/-- **the note's version has the same scope under all beliefs that exclude no act.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite

The result is the axiom. -/
theorem believed_sameScope : AxiomSameScope (believed (Ω := Ω)) :=
  fun _ _ _ _ hD _ _ hb hb' hu =>
    (believed_pos_iff hD hb hu).trans (believed_pos_iff hD hb' hu).symm

/-- **the note's version: not to know which behaviour the other has does not help.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite

The result is the axiom. -/
theorem believed_uncertain : AxiomUncertain (believed (Ω := Ω)) := by
  intro D b b' c u _ _ _ h0 h1 _
  obtain ⟨i, hi⟩ := (believed_spec D (fun j => c * b j + (1 - c) * b' j) u).2
  have e : ∑ j, (c * b j + (1 - c) * b' j) * D.chance u i j
      = c * ∑ j, b j * D.chance u i j + (1 - c) * ∑ j, b' j * D.chance u i j := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hi, e]
  exact add_le_add (mul_le_mul_of_nonneg_left ((believed_spec D b u).1 i) h0)
    (mul_le_mul_of_nonneg_left ((believed_spec D b' u).1 i) (sub_nonneg.2 h1))

/-- **when the other's loss of options does not lower the note's capability**: if the lost acts are,
for this goal and every own act, no better for the human than those that are left.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hT`, `hb`, `hT'`: `T.Nonempty`; `D.Belief b`; `0 < ∑ j ∈ T, b j`
* `D`: the round
* `T`: the acts that are left, with `hT`: at least one
* `b`: the belief, with `hb`: a probability law, and `hT'`: positive on `T` as a whole
* `u`: the goal
* `h`: for every own act, a lost act gives at most the chance that each remaining one gives

The result is the inequality of `AxiomOthersLose`. -/
theorem best_lose (D : Duel Ω) (T : Finset D.Other) (hT : T.Nonempty) {b : D.Other → ℝ}
    (hb : D.Belief b) (hT' : 0 < ∑ j ∈ T, b j) (u : Ω → ℝ)
    (h : ∀ i, ∀ j ∉ T, ∀ k ∈ T, D.chance u i j ≤ D.chance u i k) :
    believed D b u ≤ believed (D.keep T hT) (fun j => b j.1 / ∑ k ∈ T, b k) u := by
  classical
  obtain ⟨i, hi⟩ := (believed_spec D b u).2
  rw [hi]
  refine le_trans ?_ ((believed_spec (D.keep T hT) (fun j => b j.1 / ∑ k ∈ T, b k) u).1 i)
  show _ ≤ ∑ j : T, b j.1 / (∑ k ∈ T, b k) * D.chance u i j.1
  rw [Finset.sum_coe_sort T fun j => b j / (∑ k ∈ T, b k) * D.chance u i j]
  set A := ∑ j ∈ T, b j / (∑ k ∈ T, b k) * D.chance u i j with hA
  have hA' : (∑ k ∈ T, b k) * A = ∑ j ∈ T, b j * D.chance u i j := by
    rw [hA, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      have := hT'.ne'
      field_simp
  have h2 : ∀ j ∉ T, D.chance u i j ≤ A := fun j hj => by
    have h3 : ∑ k ∈ T, b k / (∑ k ∈ T, b k) * D.chance u i j ≤ A :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (h i j hj k hk)
        (div_nonneg (hb.1 k) hT'.le)
    rwa [← Finset.sum_mul, ← Finset.sum_div, div_self hT'.ne', one_mul] at h3
  have h4 : ∑ j ∈ Finset.univ \ T, b j * D.chance u i j ≤ (∑ j ∈ Finset.univ \ T, b j) * A := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
      (h2 j (Finset.mem_sdiff.1 hj).2) (hb.1 j)
  rw [← Finset.sum_sdiff (Finset.subset_univ T), ← hA']
  have h5 : ∑ j ∈ Finset.univ \ T, b j + ∑ k ∈ T, b k = 1 := by
    rw [Finset.sum_sdiff (Finset.subset_univ T)]; exact hb.2
  calc _ ≤ (∑ j ∈ Finset.univ \ T, b j) * A + (∑ k ∈ T, b k) * A := add_le_add h4 le_rfl
    _ = A := by rw [← add_mul, h5, one_mul]

/-- **the guaranteed chance follows from the rules of the game**, and does not fall if the other
loses options.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite

The result is the conjunction of the strict reading, the reading on scope, and the axiom on lost
options. -/
theorem sure_verdicts : AxiomRightsOnly (sure (Ω := Ω)) ∧ AxiomSameScope (sure (Ω := Ω)) ∧
    AxiomOthersLose (sure (Ω := Ω)) := by
  refine ⟨fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ => Iff.rfl,
    fun D T hT b u _ _ _ _ => ?_⟩
  obtain ⟨i, hi⟩ := (D.guaranteed_spec u).2
  obtain ⟨j, hj⟩ := ((D.keep T hT).guaranteed_spec u).1 i
  exact (hi j.1).trans hj

/-! ### The note's metric -/

/-- the note's metric does not fall when the menu grows.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`, `hM`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y`; `M.Ok`
* `hL`, `h`: `L.Ok`; `M.Within L`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: not negative
* `M`, `L`: the two menus, with `hM`, `hL`: their laws are probability laws, and `h`: the first lies
  within the second

The result is the inequality. -/
theorem noteMenu_within {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 ≤ t y)
    {M L : Menu Ω} (hM : M.Ok) (hL : L.Ok) (h : M.Within L) :
    noteMenu ζ w t M ≤ noteMenu ζ w t L := by
  refine (goalPower_le_iff hζ (zero_lt_one.trans_le (one_le_goalCount_step ζ hw ht hM))
    (zero_lt_one.trans_le (one_le_goalCount_step ζ hw ht hL))).2 ?_
  refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (Menu.best_nonneg hM fun ω => ?_) (h.best_le _) hζ.le) (Real.rpow_nonneg ?_ _)
  · cases g with
    | none => exact zero_le_one
    | some y =>
      simp only [stepGoals, Option.elim]
      split_ifs
      exacts [ht y, le_rfl]
  · cases g with
    | none => exact zero_le_one
    | some y => exact (hw y).le

/-- **to annex a decision, or to decide as a group, does not lower the note's metric.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: not negative

The result is the conjunction of the two axioms. -/
theorem note_annex_coalition {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y) : AxiomAnnex (noteMenu ζ w t) ∧ AxiomCoalition (noteMenu ζ w t) :=
  ⟨fun D _ hD hb => noteMenu_within hζ hw ht (hD.against hb) hD.together (D.against_within hb),
    fun D _ _ hD hb hc => ⟨noteMenu_within hζ hw ht (hD.against hb) hD.together
        (D.against_within hb),
      noteMenu_within hζ hw ht (Duel.Ok.against (D := D.swap) (fun j i => hD i j) hc) hD.together
        (D.swap_within hc)⟩⟩

omit [Fintype Ω] in
/-- the mixture of two beliefs is a belief.

* `Ω`: the outcomes (implicit)
* `hb`, `hb'`, `h0`, `h1`: `D.Belief b`; `D.Belief b'`; `0 ≤ c`; `c ≤ 1`
* `D`: the round
* `b`, `b'`: the two, with `hb`, `hb'`: probability laws
* `c`: the probability of the first, with `h0`, `h1`: between 0 and 1

The result is the property. -/
theorem Duel.Belief.mix {D : Duel Ω} {b b' : D.Other → ℝ} (hb : D.Belief b) (hb' : D.Belief b')
    {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : D.Belief fun j => c * b j + (1 - c) * b' j :=
  ⟨fun j => add_nonneg (mul_nonneg h0 (hb.1 j)) (mul_nonneg (sub_nonneg.2 h1) (hb'.1 j)), by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb.2, hb'.2]; ring⟩

/-- **not to know which behaviour the other has does not raise the note's metric above the greater
of the two** for `ζ ≥ 1`: the count is at most the average of the two counts.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `1 ≤ ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y ∧ t y ≤ 1`
* `ζ`: the exponent, with `hζ`: at least 1
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: between 0 and 1

The result is the axiom. -/
theorem note_uncertain {ζ : ℝ} (hζ : 1 ≤ ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y ∧ t y ≤ 1) : AxiomUncertainPower (noteMenu ζ w t) := by
  intro D b b' c hD hb hb' h0 h1
  have hz : 0 < ζ := zero_lt_one.trans_le hζ
  have h2 : 0 ≤ 1 - c := sub_nonneg.2 h1
  have hG := stepGoals_ok hw ht
  have hB := hb.mix hb' h0 h1
  have hp : ∀ {b : D.Other → ℝ}, D.Belief b → 0 < goalCount ζ (stepGoals w t) (D.against b) :=
    fun hb => zero_lt_one.trans_le (one_le_goalCount_step ζ hw (fun y => (ht y).1) (hD.against hb))
  have key : goalCount ζ (stepGoals w t) (D.against fun j => c * b j + (1 - c) * b' j)
      ≤ c * goalCount ζ (stepGoals w t) (D.against b)
        + (1 - c) * goalCount ζ (stepGoals w t) (D.against b') := by
    simp only [goalCount]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    set u := (stepGoals w t).util g
    have hv : 0 ≤ (stepGoals w t).vol g ^ (1 - ζ) := Real.rpow_nonneg (hG.1 g).le _
    have h3 := believed_uncertain D b b' c u hD hb hb' h0 h1 (hG.2 g)
    have h4 : ∀ {b : D.Other → ℝ}, D.Belief b → 0 ≤ believed D b u := fun hb =>
      Menu.best_nonneg (hD.against hb) fun ω => (hG.2 g ω).1
    have h5 := (convexOn_rpow hζ).2 (h4 hb) (h4 hb') h0 h2 (by ring)
    simp only [smul_eq_mul] at h5
    have h6 := (Real.rpow_le_rpow (h4 hB) h3 hz.le).trans h5
    calc _ ≤ (stepGoals w t).vol g ^ (1 - ζ) * (c * believed D b u ^ ζ
          + (1 - c) * believed D b' u ^ ζ) := mul_le_mul_of_nonneg_left h6 hv
      _ = _ := by simp only [believed]; ring
  rcases le_total (goalCount ζ (stepGoals w t) (D.against b))
    (goalCount ζ (stepGoals w t) (D.against b')) with h | h
  · refine le_max_of_le_right ((goalPower_le_iff hz (hp hB) (hp hb')).2 (key.trans ?_))
    nlinarith
  · refine le_max_of_le_left ((goalPower_le_iff hz (hp hB) (hp hb)).2 (key.trans ?_))
    nlinarith

end Pool

end SafeAgents
