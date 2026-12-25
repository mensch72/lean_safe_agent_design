import Trial.Rules.ConstrainedFacts
import Trial.Rules.ReferenceVersions
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# The rule whose reference is its own long-term power: a solution exists (trial)

Statement 1 of the work on constrained rules (ruling 118 (d) 1). With the reference `L(s)` the rule
of ruling 90 is an equation at `s`, `Λ(π_r) = r`.

* `own_exists`: if `Λ` is continuous on the laws on the menu, the equation has a solution. The
  proof is the intermediate value theorem in the one number `r`: `r ↦ Λ(π_r)` is continuous
  (`continuous_present_law`), and its values lie between two bounds, since the laws on a menu form
  a compact set.
* `isCompact_own`, `ownGreatest_exists`, `ownLeast_exists`: the solutions form a compact set, so
  there is a greatest and a least one.
* **A hard constraint can have no solution.** `HardOwn c p` says that the law `p` charges exactly
  the actions that bring no decline from `Λ p` or are best. At the choice point `hardPoint`, whose
  `Λ` is linear, no law does (`hard_none`). The stricter constraint "charge no action that brings a
  decline" fails already if every action brings one (`strict_none`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Set

variable {A : Type}

/-! ### The soft rule -/

/-- The long-term power at `s` under the law with the reference `r` is continuous in `r`.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`

The result is the continuity of `r ↦ Λ(π_r)`. -/
theorem continuous_present_law {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) :
    Continuous fun r => c.present (P.law c r) :=
  hc.cont.comp_continuous (continuous_law_ref hP c hc.ne_nil hc.nodup) fun r =>
    law_mem hP.beta_pos hc.ne_nil hc.nodup r

/-- The long-term power at `s` lies between two bounds, whatever law the robot follows there.

* `A`: the actions
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`

The result is the existence of the bounds `m` and `M`. -/
theorem present_bounded {c : ChoicePoint A} (hc : c.Ok) :
    ∃ m M : ℝ, ∀ p ∈ lawsOn c.menu, m ≤ c.present p ∧ c.present p ≤ M := by
  have h := (isCompact_lawsOn c.menu).image_of_continuousOn hc.cont
  obtain ⟨m, hm⟩ := h.bddBelow
  obtain ⟨M, hM⟩ := h.bddAbove
  exact ⟨m, M, fun p hp => ⟨hm (mem_image_of_mem _ hp), hM (mem_image_of_mem _ hp)⟩⟩

/-- **The rule with its own reference has a solution** at every choice point whose `Λ` is
continuous on the laws on the menu: ruling 118 (d) 1. It need not be unique
(`Trial/Rules/ConstrainedDoor.lean`).

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`

The result is a reference `r` with `Λ(π_r) = r`. -/
theorem own_exists {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) : ∃ r, own P c r := by
  obtain ⟨m, M, h⟩ := present_bounded hc
  have hb : ∀ r, m ≤ c.present (P.law c r) ∧ c.present (P.law c r) ≤ M := fun r =>
    h _ (law_mem hP.beta_pos hc.ne_nil hc.nodup r)
  obtain ⟨r, -, hr⟩ := exists_mem_Icc_isFixedPt (a := m) (b := M)
    (continuous_present_law hP hc).continuousOn ((hb 0).1.trans (hb 0).2) (hb m).1 (hb M).2
  exact ⟨r, hr⟩

/-- The references that `own` allows form a compact set.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`

The result is the compactness of the set of solutions. -/
theorem isCompact_own {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) :
    IsCompact {r | own P c r} := by
  obtain ⟨m, M, h⟩ := present_bounded hc
  refine isCompact_Icc.of_isClosed_subset (s := Icc m M)
    (isClosed_eq (continuous_present_law hP hc) continuous_id) fun r hr => ?_
  have hb := h _ (law_mem hP.beta_pos hc.ne_nil hc.nodup r)
  rw [show c.present (P.law c r) = r from hr] at hb
  exact hb

/-- There is a greatest solution.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`

The result is a reference that `ownGreatest` allows. -/
theorem ownGreatest_exists {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) :
    ∃ r, ownGreatest P c r :=
  (isCompact_own hP hc).exists_isGreatest (own_exists hP hc)

/-- There is a least solution.

* `A`: the actions
* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`
* `c`: the choice point
* `hc`: the choice point meets `ChoicePoint.Ok`

The result is a reference that `ownLeast` allows. -/
theorem ownLeast_exists {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.Ok) :
    ∃ r, ownLeast P c r :=
  (isCompact_own hP hc).exists_isLeast (own_exists hP hc)

/-! ### Hard constraints -/

/-- **The hard constraint with its own reference**: the law `p` on the menu charges exactly the
actions that bring no decline from the long-term power `Λ p` at `s`, or are best. "Or are best"
is the target of ruling 90 without softness: where every action brings a decline, a best one is
allowed. The condition `∀ b, min (Λ p) (ℓ b) ≤ ℓ a` says `Λ p ≤ ℓ a`, or `ℓ b ≤ ℓ a` for all `b`.
How the allowed actions are weighted against each other is left open.

* `A`: the actions
* `c`: the choice point
* `p`: the law

The result is a proposition. -/
def HardOwn (c : ChoicePoint A) (p : A → ℝ) : Prop :=
  p ∈ lawsOn c.menu ∧
    ∀ a ∈ c.menu, 0 < p a ↔ ∀ b ∈ c.menu, min (c.present p) (c.after b) ≤ c.after a

/-- **A choice point at which the hard constraint has no solution**: after `true` the long-term
power is 0, after `false` it is 1, and at `s` it is the probability of `true`. So `true` raises
the long-term power now and leaves less later. The result is the choice point. -/
def hardPoint : ChoicePoint Bool where
  menu := [true, false]
  after := fun a => if a then 0 else 1
  assist := fun _ => 0
  present := fun p => p true
  level := 0

/-- The laws of a choice point hold for `hardPoint`; its `Λ` is even linear. -/
theorem hardPoint_ok : hardPoint.Ok where
  ne_nil := List.cons_ne_nil _ _
  nodup := by decide
  cont := (continuous_apply true).continuousOn

/-- **The hard constraint has no solution at `hardPoint`**, whatever the weights of the allowed
actions: if `true` has a positive probability, it brings a decline and is not allowed; if it has
the probability 0, it brings no decline and is allowed. The soft rule has a solution there
(`own_exists`). The result is that no law meets `HardOwn`. -/
theorem hard_none : ¬ ∃ p, HardOwn hardPoint p := by
  rintro ⟨p, hp, h⟩
  have h1 := h true List.mem_cons_self
  have h0 : 0 ≤ p true := hp.1 true
  have h2 : (∀ b ∈ hardPoint.menu, min (hardPoint.present p) (hardPoint.after b) ≤
      hardPoint.after true) ↔ p true ≤ 0 := by
    simp only [hardPoint, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      ite_true, Bool.false_eq_true, ite_false, min_le_iff, le_refl, or_true, true_and]
    exact ⟨fun h => h.resolve_right (by norm_num), Or.inl⟩
  rw [h2] at h1
  rcases h0.lt_or_eq with h3 | h3
  · exact absurd (h1.1 h3) (not_le.2 h3)
  · exact absurd (h1.2 h3.ge) (by rw [← h3]; exact lt_irrefl _)

/-- **"Charge no action that brings a decline" can be impossible to meet**: if after every action
of the menu the long-term power is below every value of `Λ`, then every law on the menu charges
an action that brings a decline.

* `A`: the actions
* `c`: the choice point
* `h`: under every law on the menu, every action brings a decline
* `p`: a law on the menu
* `hp`: `p` is a law on the menu

The result is an action of the menu with a positive probability and a decline. -/
theorem strict_none {c : ChoicePoint A}
    (h : ∀ p ∈ lawsOn c.menu, ∀ a ∈ c.menu, c.after a < c.present p) {p : A → ℝ}
    (hp : p ∈ lawsOn c.menu) : ∃ a ∈ c.menu, 0 < p a ∧ c.after a < c.present p := by
  by_contra hne
  have h0 : ∀ a ∈ c.menu, p a = 0 := fun a ha =>
    le_antisymm (not_lt.1 fun h1 => hne ⟨a, ha, h1, h p hp a ha⟩) (hp.1 a)
  have h1 : (c.menu.map p).sum = 0 := by
    rw [List.map_congr_left h0]
    simp
  exact zero_ne_one (h1.symm.trans hp.2.2)

end SafeAgents.Constrained
