import Trial.Power.BirthsDemands
import Trial.Power.BirthsTimeViews

/-!
# Lists of axioms that leave exactly one view on who counts over time

`Trial/Power/BirthsTimeViews.lean` describes three views on who counts over time: the asymmetry, the
necessitarian and the actualist view. Here each gets a list of axioms that leaves exactly this view.
Players come in kinds: whether they live now and whether they live there, where the sum is taken
(`SeenKind`), and, if a view needs it, a mark or a chance.

1. *What is common* (`KindBase`): among those who live now and there the metric of the published
   note is right, and one more player changes no comparison. **`kindBase_iff`**: these two axioms
   leave open exactly one term for each kind of player, which is not negative.
2. *The asymmetry* (`AsymAxioms`): who lives now counts whether or not they live there; who lives
   neither now nor there changes nothing; a birth with at least the power `b` changes nothing; and
   below `b` it does not matter which of two powers somebody has who is to be born, and which one
   somebody who lives now. **`asymAxioms_iff`**: exactly the terms `asymTerm` are left.
   `asym_each_needed`: each of the four axioms on persons is needed.
3. *Weights* (`ChanceAxioms`): who has the weight 0 changes nothing, and who has a positive weight
   `w` counts like `w` times as many players who live now and there. **`chanceAxioms_iff`**: this
   leaves one value. A mark is the case of the weights 0 and 1.
4. *Which mark?* Who lives has the mark. Who does not live has it exactly if they have it after
   everything that can happen next. If "everything" ranges over all actions of the robot, only the
   necessitarian mark `Must` has this property (`must_iff_next`, `must_unique`); if it ranges over
   what the robot's given behaviour allows, only the actualist mark `Sure` has it (`sure_iff_next`,
   `sure_unique`).
5. **`markedAt_must`, `markedAt_sure`**: with these marks the list of point 3 leaves the
   necessitarian rule `necAt` and the actualist view.

The same with chances, on a hierarchy of models, is in `Trial/Rules/HierViewLists.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

variable {K : Type*} {k₀ : K} {ξ b : ℝ} {Φ : Multiset (K × ℝ × ℝ) → ℝ}

/-- **What the lists have in common**: among players of the reference kind `k₀` alone the metric is
that of the published note, and one more player, of whatever kind, changes no comparison of two
groups that have a player of the reference kind.

* `K`: the kinds of players (implicit)
* `k₀`: the reference kind
* `ξ`: the exponent of the metric over persons
* `Φ`: the value of a group of players of these kinds

The result is a structure of propositions. -/
structure KindBase (k₀ : K) (ξ : ℝ) (Φ : Multiset (K × ℝ × ℝ) → ℝ) : Prop where
  /-- among beings of the reference kind alone the power of all is the note's -/
  lone : ∀ m, IsProfile m → Φ (ofKind k₀ m) = aggOf ξ m
  /-- what two groups share does not matter for their comparison -/
  separable : ∀ (q : K × ℝ × ℝ) (m m' : Multiset (K × ℝ × ℝ)), 0 < q.2.1 → 0 ≤ q.2.2 →
    IsKindGroup k₀ m → IsKindGroup k₀ m' → (Φ (q ::ₘ m) ≤ Φ (q ::ₘ m') ↔ Φ m ≤ Φ m')

/-- The sum of the terms of all players of a group.

* `K`: the kinds of players (implicit)
* `δ`: the terms: for each kind of player, how many they are, and their power
* `m`: the group

The result is a number. -/
def kindSum (δ : K → ℝ → ℝ → ℝ) (m : Multiset (K × ℝ × ℝ)) : ℝ :=
  (m.map fun q => δ q.1 q.2.1 q.2.2).sum

/-- One more player adds one term.

* `K`: the kinds of players (implicit)
* `δ`: the terms: for each kind of player, how many they are, and their power
* `q`, `m`: one more player, and the others

The result is an equation. -/
theorem kindSum_cons (δ : K → ℝ → ℝ → ℝ) (q : K × ℝ × ℝ) (m : Multiset (K × ℝ × ℝ)) :
    kindSum δ (q ::ₘ m) = δ q.1 q.2.1 q.2.2 + kindSum δ m := by
  rw [kindSum, Multiset.map_cons, Multiset.sum_cons, kindSum]

/-- **One term for each kind of player**: `Φ` is the level of the sum of the terms `δ k ω x` of all
players. No term is negative, and the reference kind has the terms `ω · 2^(−ξ x)`.

* `K`, `k₀`, `ξ`, `Φ`: as in `KindBase`
* `δ`: the terms: for each kind of player, how many they are, and their power

The result is a structure of propositions. -/
structure HasTerms (k₀ : K) (ξ : ℝ) (δ : K → ℝ → ℝ → ℝ) (Φ : Multiset (K × ℝ × ℝ) → ℝ) :
    Prop where
  /-- no term is negative -/
  nonneg : ∀ k ω x, 0 < ω → 0 ≤ x → 0 ≤ δ k ω x
  /-- the term of the reference kind -/
  base : ∀ ω x, 0 < ω → 0 ≤ x → δ k₀ ω x = ω * lowOf ξ x
  /-- the formula -/
  form : ∀ m, IsKindGroup k₀ m → Φ m = levelL ξ (kindSum δ m)

variable {δ : K → ℝ → ℝ → ℝ}

/-- The sum of the terms is positive in a group with a player of the reference kind.

* `K`, `k₀`, `ξ`, `Φ`: as in `KindBase`
* `δ`: the terms: for each kind of player, how many they are, and their power (implicit)
* `h`: the value has these terms
* `m`, `hm`: a group with a player of the reference kind

The result is an inequality. -/
theorem HasTerms.sum_pos (h : HasTerms k₀ ξ δ Φ) {m : Multiset (K × ℝ × ℝ)}
    (hm : IsKindGroup k₀ m) : 0 < kindSum δ m := by
  obtain ⟨⟨k, ω, x⟩, hq, rfl⟩ := hm.some
  obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hq
  rw [kindSum_cons, h.base ω x (hm.pos _ hq) (hm.nonneg _ hq)]
  refine add_pos_of_pos_of_nonneg (mul_pos (hm.pos _ hq) (lowOf_pos ξ x))
    (Multiset.sum_nonneg fun y hy => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
  exact h.nonneg _ _ _ (hm.pos r (Multiset.mem_cons_of_mem hr))
    (hm.nonneg r (Multiset.mem_cons_of_mem hr))

/-- Two positive numbers with the same level are equal.

* `ξ`, `hξ`: the exponent of the metric over persons
* `x`, `y`, `hx`, `hy`: the two positive numbers

The result is an equivalence. -/
theorem levelL_inj_pos (hξ : 0 < ξ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    levelL ξ x = levelL ξ y ↔ x = y :=
  ⟨fun h => by rw [← lowOf_levelL hξ.ne' hx, h, lowOf_levelL hξ.ne' hy], fun h => h ▸ rfl⟩

/-- **What the common axioms leave open is one term for each kind of player**, a number that is not
negative.

* `K`: the kinds of players (implicit)
* `ξ`, `hξ`: the exponent of the metric over persons
* `k₀`: the reference kind
* `Φ`: the value of a group of players of these kinds

The result is an equivalence: the two axioms hold exactly if there are such terms. -/
theorem kindBase_iff (hξ : 0 < ξ) (k₀ : K) (Φ : Multiset (K × ℝ × ℝ) → ℝ) :
    KindBase k₀ ξ Φ ↔ ∃ δ, HasTerms k₀ ξ δ Φ := by
  constructor
  · intro h
    have hex : ∀ (k : K) (ω x : ℝ), ∃ a : ℝ, 0 < ω → 0 ≤ x → 0 ≤ a ∧
        ∀ m, IsKindGroup k₀ m → lowOf ξ (Φ ((k, ω, x) ::ₘ m)) = lowOf ξ (Φ m) + a :=
        fun k ω x => by
      by_cases hω : 0 < ω
      · by_cases hx : 0 ≤ x
        · obtain ⟨a, h0, ha⟩ := exists_add_of_separable h.separable hξ h.lone (k, ω, x) hω hx
          exact ⟨a, fun _ _ => ⟨h0, ha⟩⟩
        · exact ⟨0, fun _ hx' => absurd hx' hx⟩
      · exact ⟨0, fun hω' => absurd hω' hω⟩
    choose δ hδ using hex
    have hbase : ∀ ω x, 0 < ω → 0 ≤ x → δ k₀ ω x = ω * lowOf ξ x := fun ω x hω hx => by
      have e1 := (hδ k₀ ω x hω hx).2 _ (isKindGroup_ofKind k₀ (isProfile_one one_pos le_rfl))
      have e2 : (k₀, ω, x) ::ₘ ofKind k₀ {((1 : ℝ), (0 : ℝ))}
          = ofKind k₀ ((ω, x) ::ₘ {((1 : ℝ), (0 : ℝ))}) := by
        rw [ofKind, ofKind, Multiset.map_cons]
      rw [e2, h.lone _ (isProfile_cons (q := (ω, x)) hω hx (isProfile_one one_pos le_rfl)),
        h.lone _ (isProfile_one one_pos le_rfl), aggOf, aggOf,
        lowOf_levelL hξ.ne' (aggLow_pos' (isProfile_cons (q := (ω, x)) hω hx
          (isProfile_one one_pos le_rfl))),
        lowOf_levelL hξ.ne' (aggLow_pos' (isProfile_one one_pos le_rfl)), aggLow_cons'] at e1
      linarith
    refine ⟨δ, fun k ω x hω hx => (hδ k ω x hω hx).1, hbase, ?_⟩
    have hadd : ∀ (n : Multiset (K × ℝ × ℝ)) (ω x : ℝ), 0 < ω → 0 ≤ x →
        (∀ q ∈ n, 0 < q.2.1) → (∀ q ∈ n, 0 ≤ q.2.2) →
          lowOf ξ (Φ ((k₀, ω, x) ::ₘ n)) = kindSum δ ((k₀, ω, x) ::ₘ n) := by
      intro n ω x hω hx
      induction n using Multiset.induction_on with
      | empty =>
        intro _ _
        have e2 : ((k₀, ω, x) ::ₘ 0 : Multiset (K × ℝ × ℝ)) = ofKind k₀ {(ω, x)} := by
          rw [ofKind, Multiset.map_singleton]
          rfl
        rw [kindSum_cons, e2, h.lone _ (isProfile_one hω hx), aggOf,
          lowOf_levelL hξ.ne' (aggLow_pos' (isProfile_one hω hx)), aggLow_one', hbase ω x hω hx,
          kindSum, Multiset.map_zero, Multiset.sum_zero, add_zero]
      | cons q n ih =>
        intro h1 h2
        have hq := Multiset.mem_cons_self q n
        have hg : IsKindGroup k₀ ((k₀, ω, x) ::ₘ n) := by
          refine ⟨⟨_, Multiset.mem_cons_self _ _, rfl⟩, fun r hr => ?_, fun r hr => ?_⟩
          · rcases Multiset.mem_cons.1 hr with rfl | hr
            · exact hω
            · exact h1 r (Multiset.mem_cons_of_mem hr)
          · rcases Multiset.mem_cons.1 hr with rfl | hr
            · exact hx
            · exact h2 r (Multiset.mem_cons_of_mem hr)
        rw [Multiset.cons_swap, (hδ q.1 q.2.1 q.2.2 (h1 q hq) (h2 q hq)).2 _ hg,
          ih (fun r hr => h1 r (Multiset.mem_cons_of_mem hr))
            fun r hr => h2 r (Multiset.mem_cons_of_mem hr), kindSum_cons δ q]
        ring
    intro m hm
    obtain ⟨⟨k, ω, x⟩, hq, rfl⟩ := hm.some
    obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hq
    rw [← hadd n ω x (hm.pos _ hq) (hm.nonneg _ hq)
      (fun r hr => hm.pos r (Multiset.mem_cons_of_mem hr))
      fun r hr => hm.nonneg r (Multiset.mem_cons_of_mem hr), levelL_lowOf hξ.ne']
  · rintro ⟨δ, h⟩
    refine ⟨fun m hm => ?_, fun q m m' hω hx hm hm' => ?_⟩
    · rw [h.form _ (isKindGroup_ofKind k₀ hm), aggOf]
      congr 1
      rw [kindSum, ofKind, Multiset.map_map, aggLow]
      exact congrArg _ (Multiset.map_congr rfl fun q hq =>
        h.base q.1 q.2 (hm.weight_pos q hq) (hm.power_nonneg q hq))
    · rw [h.form _ (hm.cons hω hx), h.form _ (hm'.cons hω hx), h.form _ hm, h.form _ hm',
        levelL_le_iff hξ (h.sum_pos (hm.cons hω hx)) (h.sum_pos (hm'.cons hω hx)),
        levelL_le_iff hξ (h.sum_pos hm) (h.sum_pos hm'), kindSum_cons, kindSum_cons,
        add_le_add_iff_left]

/-! ### What the axioms say about the terms -/

/-- One powerless player of the reference kind is a group.

* `K`: the kinds of players (implicit)
* `k₀`: the reference kind

The result says that it is a group with a player of the reference kind. -/
theorem isKindGroup_one (k₀ : K) : IsKindGroup k₀ (ofKind k₀ {((1 : ℝ), (0 : ℝ))}) :=
  isKindGroup_ofKind k₀ (isProfile_one one_pos le_rfl)

/-- Only the terms of positive numbers of players with powers that are not negative matter.

* `K`, `k₀`, `ξ`, `Φ`: as in `KindBase`
* `δ`: the terms: for each kind of player, how many they are, and their power (implicit)
* `δ'`, `e`: other terms that agree for positive numbers and powers that are not negative
* `h`: the value has these terms

The result says that the value has the other terms, too. -/
theorem HasTerms.congr {δ' : K → ℝ → ℝ → ℝ} (h : HasTerms k₀ ξ δ Φ)
    (e : ∀ k ω x, 0 < ω → 0 ≤ x → δ' k ω x = δ k ω x) : HasTerms k₀ ξ δ' Φ where
  nonneg k ω x hω hx := e k ω x hω hx ▸ h.nonneg k ω x hω hx
  base ω x hω hx := (e k₀ ω x hω hx).trans (h.base ω x hω hx)
  form m hm := by
    rw [h.form m hm]
    congr 1
    exact congrArg _ (Multiset.map_congr rfl fun q hq =>
      (e q.1 q.2.1 q.2.2 (hm.pos q hq) (hm.nonneg q hq)).symm)

/-- Players change nothing in any group exactly if their term is 0.

* `K`, `k₀`, `ξ`, `Φ`, `hξ`: as in `kindBase_iff`
* `δ`: the terms: for each kind of player, how many they are, and their power (implicit)
* `h`: the value has these terms
* `k`, `ω`, `x`, `hω`, `hx`: the kind of the players, how many they are, a positive number, and
  their power, not negative

The result is an equivalence. -/
theorem HasTerms.neutral_iff (hξ : 0 < ξ) (h : HasTerms k₀ ξ δ Φ) {k : K} {ω x : ℝ} (hω : 0 < ω)
    (hx : 0 ≤ x) : (∀ m, IsKindGroup k₀ m → Φ ((k, ω, x) ::ₘ m) = Φ m) ↔ δ k ω x = 0 := by
  have e : ∀ m, IsKindGroup k₀ m → (Φ ((k, ω, x) ::ₘ m) = Φ m ↔ δ k ω x = 0) := fun m hm => by
    have hm' : IsKindGroup k₀ ((k, ω, x) ::ₘ m) := hm.cons hω hx
    rw [h.form _ hm', h.form _ hm, levelL_inj_pos hξ (h.sum_pos hm') (h.sum_pos hm), kindSum_cons,
      add_eq_right]
  exact ⟨fun h1 => (e _ (isKindGroup_one k₀)).1 (h1 _ (isKindGroup_one k₀)),
    fun h1 m hm => (e m hm).2 h1⟩

/-- Two kinds of players can stand for each other in any group exactly if their terms are equal.

* `K`: the kinds of players (implicit)
* `k₀`: the reference kind (implicit)
* `ξ`, `hξ`: the exponent of the metric over persons
* `Φ`: the value of a group of players of these kinds (implicit)
* `δ`: the terms: for each kind of player, how many they are, and their power (implicit)
* `h`: the value has these terms
* `k`, `k'`: the two kinds (implicit)
* `ω`, `ω'`, `hω`, `hω'`: how many players they are, two positive numbers
* `x`, `x'`, `hx`, `hx'`: their powers, not negative

The result is an equivalence. -/
theorem HasTerms.alike_iff (hξ : 0 < ξ) (h : HasTerms k₀ ξ δ Φ) {k k' : K} {ω ω' x x' : ℝ}
    (hω : 0 < ω) (hω' : 0 < ω') (hx : 0 ≤ x) (hx' : 0 ≤ x') :
    (∀ m, IsKindGroup k₀ m → Φ ((k, ω, x) ::ₘ m) = Φ ((k', ω', x') ::ₘ m)) ↔
      δ k ω x = δ k' ω' x' := by
  have e : ∀ m, IsKindGroup k₀ m →
      (Φ ((k, ω, x) ::ₘ m) = Φ ((k', ω', x') ::ₘ m) ↔ δ k ω x = δ k' ω' x') := fun m hm => by
    have h1 : IsKindGroup k₀ ((k, ω, x) ::ₘ m) := hm.cons hω hx
    have h2 : IsKindGroup k₀ ((k', ω', x') ::ₘ m) := hm.cons hω' hx'
    rw [h.form _ h1, h.form _ h2, levelL_inj_pos hξ (h.sum_pos h1) (h.sum_pos h2), kindSum_cons,
      kindSum_cons, add_left_inj]
  exact ⟨fun h1 => (e _ (isKindGroup_one k₀)).1 (h1 _ (isKindGroup_one k₀)),
    fun h1 m hm => (e m hm).2 h1⟩

/-- It makes no difference which of two powers players of the kind `k` have, and which one equally
many of the reference kind, exactly if the terms of the two kinds differ by the same amount for both
powers.

* `K`: the kinds of players (implicit)
* `k₀`: the reference kind (implicit)
* `ξ`, `hξ`: the exponent of the metric over persons
* `Φ`: the value of a group of players of these kinds (implicit)
* `δ`: the terms: for each kind of player, how many they are, and their power (implicit)
* `h`: the value has these terms
* `k`: the kind (implicit)
* `ω`, `hω`: how many players of each of the two kinds there are, a positive number
* `x`, `y`, `hx`, `hy`: the two powers, not negative

The result is an equivalence. -/
theorem HasTerms.swap_iff (hξ : 0 < ξ) (h : HasTerms k₀ ξ δ Φ) {k : K} {ω x y : ℝ} (hω : 0 < ω)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (∀ m, IsKindGroup k₀ m →
      Φ ((k, ω, x) ::ₘ (k₀, ω, y) ::ₘ m) = Φ ((k, ω, y) ::ₘ (k₀, ω, x) ::ₘ m)) ↔
        δ k ω x - ω * lowOf ξ x = δ k ω y - ω * lowOf ξ y := by
  have e : ∀ m, IsKindGroup k₀ m →
      (Φ ((k, ω, x) ::ₘ (k₀, ω, y) ::ₘ m) = Φ ((k, ω, y) ::ₘ (k₀, ω, x) ::ₘ m) ↔
        δ k ω x - ω * lowOf ξ x = δ k ω y - ω * lowOf ξ y) := fun m hm => by
    have a1 : IsKindGroup k₀ ((k₀, ω, y) ::ₘ m) := hm.cons hω hy
    have a2 : IsKindGroup k₀ ((k₀, ω, x) ::ₘ m) := hm.cons hω hx
    have h1 : IsKindGroup k₀ ((k, ω, x) ::ₘ (k₀, ω, y) ::ₘ m) := a1.cons hω hx
    have h2 : IsKindGroup k₀ ((k, ω, y) ::ₘ (k₀, ω, x) ::ₘ m) := a2.cons hω hy
    rw [h.form _ h1, h.form _ h2, levelL_inj_pos hξ (h.sum_pos h1) (h.sum_pos h2), kindSum_cons,
      kindSum_cons, kindSum_cons, kindSum_cons, h.base ω x hω hx, h.base ω y hω hy]
    constructor <;> intro h3 <;> linarith
  exact ⟨fun h1 => (e _ (isKindGroup_one k₀)).1 (h1 _ (isKindGroup_one k₀)),
    fun h1 m hm => (e m hm).2 h1⟩

/-! ### Persons who count with a weight -/

/-- **The list for players who count with a weight**, for example with the chance that they will
live: who has the weight 0 changes nothing, and who has a positive weight `w` counts like `w` times
as many players of the reference kind.

* `K`, `k₀`, `ξ`, `Φ`: as in `KindBase`
* `w`: the weight of each kind

The result is a structure of propositions. -/
structure ChanceAxioms (w : K → ℝ) (k₀ : K) (ξ : ℝ) (Φ : Multiset (K × ℝ × ℝ) → ℝ) : Prop where
  /-- the list for those of the reference kind, and separability -/
  base : KindBase k₀ ξ Φ
  /-- who counts with the weight `w` counts like `w` times as many of the reference kind -/
  counts : ∀ k ω x m, 0 < w k → 0 < ω → 0 ≤ x → IsKindGroup k₀ m →
    Φ ((k, ω, x) ::ₘ m) = Φ ((k₀, w k * ω, x) ::ₘ m)
  /-- who has the weight 0 changes nothing -/
  absent : ∀ k ω x m, w k = 0 → 0 < ω → 0 ≤ x → IsKindGroup k₀ m → Φ ((k, ω, x) ::ₘ m) = Φ m

/-- The terms that belong to weights: `w k · ω · 2^(−ξ x)`.

* `K`, `ξ`, `k`, `ω`, `x`: as in `alike_iff`
* `w`: the weight of each kind

The result is a number. -/
noncomputable def chanceTerm (ξ : ℝ) (w : K → ℝ) (k : K) (ω x : ℝ) : ℝ := w k * ω * lowOf ξ x

/-- **The list with weights leaves exactly one value**: every player adds the weight times what a
player of the reference kind adds.

* `K`: the kinds of players (implicit)
* `k₀`: the reference kind (implicit)
* `ξ`, `hξ`: the exponent of the metric over persons
* `Φ`: the value of a group of players of these kinds (implicit)
* `w`: the weight of each kind (implicit)
* `h0`: no weight is negative
* `hw`: the reference kind has the weight 1

The result is an equivalence. -/
theorem chanceAxioms_iff (hξ : 0 < ξ) {w : K → ℝ} (h0 : ∀ k, 0 ≤ w k) (hw : w k₀ = 1) :
    ChanceAxioms w k₀ ξ Φ ↔ HasTerms k₀ ξ (chanceTerm ξ w) Φ := by
  constructor
  · rintro ⟨h, h1, h2⟩
    obtain ⟨δ, h⟩ := (kindBase_iff hξ k₀ Φ).1 h
    refine h.congr fun k ω x hω hx => ?_
    rcases (h0 k).eq_or_lt with hk | hk
    · rw [chanceTerm, ← hk, zero_mul, zero_mul,
        (h.neutral_iff hξ hω hx).1 fun m hm => h2 k ω x m hk.symm hω hx hm]
    · have hk' := mul_pos hk hω
      rw [(h.alike_iff hξ hω hk' hx hx).1 fun m hm => h1 k ω x m hk hω hx hm,
        h.base _ x hk' hx, chanceTerm]
  · intro h
    refine ⟨(kindBase_iff hξ k₀ Φ).2 ⟨_, h⟩, fun k ω x m hk hω hx hm => ?_,
      fun k ω x m hk hω hx hm => ?_⟩
    · refine (h.alike_iff hξ hω (mul_pos hk hω) hx hx).2 ?_ m hm
      rw [chanceTerm, chanceTerm, hw, one_mul]
    · refine (h.neutral_iff hξ hω hx).2 ?_ m hm
      rw [chanceTerm, hk, zero_mul, zero_mul]

/-! ### The asymmetry -/

/-- **Who lives now counts, whether or not they live there.**

* `Φ`: the value of a group of players who live now or not and live there or not

The result is a proposition. -/
def AxiomLivingCount (Φ : SeenPower) : Prop :=
  ∀ ω x m, 0 < ω → 0 ≤ x → IsKindGroup (true, true) m →
    Φ (((true, false), ω, x) ::ₘ m) = Φ (((true, true), ω, x) ::ₘ m)

/-- **Who lives neither now nor there changes nothing.**

* `Φ`: the value of a group of players who live now or not and live there or not

The result is a proposition. -/
def AxiomNeverThere (Φ : SeenPower) : Prop :=
  ∀ ω x m, 0 < ω → 0 ≤ x → IsKindGroup (true, true) m → Φ (((false, false), ω, x) ::ₘ m) = Φ m

/-- **The birth of somebody with at least the power `b` changes nothing.**

* `b`: the power from which on a birth changes nothing
* `Φ`: the value of a group of players who live now or not and live there or not

The result is a proposition. -/
def AxiomBirthEnough (b : ℝ) (Φ : SeenPower) : Prop :=
  ∀ ω x m, 0 < ω → b ≤ x → IsKindGroup (true, true) m → Φ (((false, true), ω, x) ::ₘ m) = Φ m

/-- **Below `b` it does not matter whose power it is**: if somebody who is to be born and somebody
who lives now have two powers of at most `b`, it makes no difference who has which.

* `b`: the power below which it does not matter whose power it is
* `Φ`: the value of a group of players who live now or not and live there or not

The result is a proposition. -/
def AxiomBirthSwap (b : ℝ) (Φ : SeenPower) : Prop :=
  ∀ ω x y m, 0 < ω → 0 ≤ x → x ≤ b → 0 ≤ y → y ≤ b → IsKindGroup (true, true) m →
    Φ (((false, true), ω, x) ::ₘ ((true, true), ω, y) ::ₘ m) =
      Φ (((false, true), ω, y) ::ₘ ((true, true), ω, x) ::ₘ m)

/-- **The list for the asymmetry** (after Narveson 1973 and Frick 2020), with the power `b` from
which on a birth changes nothing.

* `ξ`: the exponent of the metric over persons
* `b`: the power from which on a birth changes nothing
* `Φ`: the value of a group of players who live now or not and live there or not

The result is a structure of propositions. -/
structure AsymAxioms (ξ b : ℝ) (Φ : SeenPower) : Prop where
  /-- the list for those who live now and there, and separability -/
  base : KindBase (true, true) ξ Φ
  /-- who lives now counts, whether or not they live there -/
  living : AxiomLivingCount Φ
  /-- who lives neither now nor there changes nothing -/
  absent : AxiomNeverThere Φ
  /-- a birth with at least the power `b` changes nothing -/
  enough : AxiomBirthEnough b Φ
  /-- below `b` it does not matter which one of two powers a person to be born has and which one
  somebody living -/
  below : AxiomBirthSwap b Φ

/-- The four axioms on persons, each as an equation for the terms.

* `ξ`, `hξ`: the exponent of the metric over persons
* `b`: the power from which on a birth changes nothing (implicit)
* `hb`: this power is not negative
* `δ`: the terms: for each kind of player, how many they are, and their power (implicit)
* `Φ`: the value of a group of players who live now or not and live there or not (implicit)
* `h`: the value has these terms

The result is an equivalence for each of the four axioms. -/
theorem asym_terms (hξ : 0 < ξ) (hb : 0 ≤ b) {δ : SeenKind → ℝ → ℝ → ℝ} {Φ : SeenPower}
    (h : HasTerms (true, true) ξ δ Φ) :
    (AxiomLivingCount Φ ↔ ∀ ω x, 0 < ω → 0 ≤ x → δ (true, false) ω x = ω * lowOf ξ x) ∧
    (AxiomNeverThere Φ ↔ ∀ ω x, 0 < ω → 0 ≤ x → δ (false, false) ω x = 0) ∧
    (AxiomBirthEnough b Φ ↔ ∀ ω x, 0 < ω → b ≤ x → δ (false, true) ω x = 0) ∧
    (AxiomBirthSwap b Φ ↔ ∀ ω x, 0 < ω → 0 ≤ x → x ≤ b →
      δ (false, true) ω x - ω * lowOf ξ x = δ (false, true) ω b - ω * lowOf ξ b) := by
  refine ⟨⟨fun h1 ω x hω hx => ?_, fun h1 ω x m hω hx hm => ?_⟩,
    ⟨fun h1 ω x hω hx => ?_, fun h1 ω x m hω hx hm => ?_⟩,
    ⟨fun h1 ω x hω hx => ?_, fun h1 ω x m hω hx hm => ?_⟩,
    ⟨fun h1 ω x hω hx hx' => ?_, fun h1 ω x y m hω hx hx' hy hy' hm => ?_⟩⟩
  · rw [(h.alike_iff hξ hω hω hx hx).1 fun m hm => h1 ω x m hω hx hm, h.base ω x hω hx]
  · exact (h.alike_iff hξ hω hω hx hx).2 (by rw [h1 ω x hω hx, h.base ω x hω hx]) m hm
  · exact (h.neutral_iff hξ hω hx).1 fun m hm => h1 ω x m hω hx hm
  · exact (h.neutral_iff hξ hω hx).2 (h1 ω x hω hx) m hm
  · exact (h.neutral_iff hξ hω (hb.trans hx)).1 fun m hm => h1 ω x m hω hx hm
  · exact (h.neutral_iff hξ hω (hb.trans hx)).2 (h1 ω x hω hx) m hm
  · exact (h.swap_iff hξ hω hx hb).1 fun m hm => h1 ω x b m hω hx hx' hb le_rfl hm
  · exact (h.swap_iff hξ hω hx hy).2 ((h1 ω x hω hx hx').trans (h1 ω y hω hy hy').symm) m hm

/-- **The list for the asymmetry leaves exactly the asymmetry**: the terms `ω · asymTerm ξ b`.

* `ξ`, `hξ`: the exponent of the metric over persons
* `b`: the power from which on a birth changes nothing (implicit)
* `hb`: this power is not negative
* `Φ`: the value of a group of players who live now or not and live there or not

The result is an equivalence. -/
theorem asymAxioms_iff (hξ : 0 < ξ) (hb : 0 ≤ b) (Φ : SeenPower) : AsymAxioms ξ b Φ ↔
    HasTerms (true, true) ξ (fun k ω x => ω * asymTerm ξ b k x) Φ := by
  constructor
  · rintro ⟨h, h1, h2, h3, h4⟩
    obtain ⟨δ, h⟩ := (kindBase_iff hξ _ Φ).1 h
    obtain ⟨e1, e2, e3, e4⟩ := asym_terms hξ hb h
    have h1 := e1.1 h1
    have h2 := e2.1 h2
    have h3 := e3.1 h3
    have h4 := e4.1 h4
    refine h.congr fun k ω x hω hx => ?_
    obtain ⟨a1, a2, a3⟩ := asym_apply ξ b x
    match k with
    | (true, true) => rw [a1, h.base ω x hω hx]
    | (true, false) => rw [a1, h1 ω x hω hx]
    | (false, false) => rw [a3, mul_zero, h2 ω x hω hx]
    | (false, true) =>
      rw [a2]
      rcases le_total b x with hx' | hx'
      · rw [max_eq_right (sub_nonpos.2 ((lowOf_le_iff hξ).2 hx')), mul_zero, h3 ω x hω hx']
      · rw [max_eq_left (sub_nonneg.2 ((lowOf_le_iff hξ).2 hx'))]
        have := h4 ω x hω hx hx'
        rw [h3 ω b hω le_rfl] at this
        linarith
  · intro h
    obtain ⟨e1, e2, e3, e4⟩ := asym_terms hξ hb h
    refine ⟨(kindBase_iff hξ _ Φ).2 ⟨_, h⟩, e1.2 fun ω x _ _ => ?_, e2.2 fun ω x _ _ => ?_,
      e3.2 fun ω x _ hx => ?_, e4.2 fun ω x _ _ hx => ?_⟩
    · rw [(asym_apply ξ b x).1]
    · rw [(asym_apply ξ b x).2.2, mul_zero]
    · rw [(asym_apply ξ b x).2.1, max_eq_right (sub_nonpos.2 ((lowOf_le_iff hξ).2 hx)), mul_zero]
    · rw [(asym_apply ξ b x).2.1, (asym_apply ξ b b).2.1,
        max_eq_left (sub_nonneg.2 ((lowOf_le_iff hξ).2 hx)), sub_self, max_self]
      ring

/-- The value that belongs to given terms.

* `K`: the kinds of players (implicit)
* `ξ`: the exponent of the metric over persons
* `δ`: the terms: for each kind of player, how many they are, and their power
* `m`: the group

The result is a number. -/
noncomputable def termPower (ξ : ℝ) (δ : K → ℝ → ℝ → ℝ) (m : Multiset (K × ℝ × ℝ)) : ℝ :=
  levelL ξ (kindSum δ m)

/-- The terms of the asymmetry, changed for one kind of player.

* `ξ`: the exponent of the metric over persons
* `b`: the power from which on a birth changes nothing
* `k`, `f`: the kind whose terms are changed, and its new term for one player
* `k'`, `ω`, `x`: the kind of the players, how many they are, and their power

The result is a number. -/
noncomputable def asymBut (ξ b : ℝ) (k : SeenKind) (f : ℝ → ℝ) (k' : SeenKind) (ω x : ℝ) : ℝ :=
  if k' = k then ω * f x else ω * asymTerm ξ b k' x

/-- The changed terms are the terms of a value.

* `ξ`, `b`, `k`, `f`: as in `asymBut`
* `hk`: the kind whose terms are changed, not the reference kind
* `hf`: its new term for one player, not negative

The result says that the value has these terms. -/
theorem hasTerms_asymBut (ξ b : ℝ) {k : SeenKind} (hk : k ≠ (true, true)) {f : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ x → 0 ≤ f x) :
    HasTerms (true, true) ξ (asymBut ξ b k f) (termPower ξ (asymBut ξ b k f)) where
  nonneg k' ω x hω hx := by
    rw [asymBut]
    split_ifs
    · exact mul_nonneg hω.le (hf x hx)
    · refine mul_nonneg hω.le ?_
      obtain ⟨a1, a2, a3⟩ := asym_apply ξ b x
      match k' with
      | (true, true) => rw [a1]; exact (lowOf_pos ξ x).le
      | (true, false) => rw [a1]; exact (lowOf_pos ξ x).le
      | (false, true) => rw [a2]; exact le_max_right _ _
      | (false, false) => rw [a3]
  base ω x _ _ := by rw [asymBut, ite_eq_right hk.symm, (asym_apply ξ b x).1]
  form _ _ := rfl

/-- **Each of the four axioms on persons is needed**: for each there is a value that has all the
other properties of the list and not this one.

* `ξ`, `hξ`: the exponent of the metric over persons
* `b`: the power from which on a birth changes nothing (implicit)
* `hb`: this power is positive

The result is one value for each of the four axioms, in the order of the list. -/
theorem asym_each_needed (hξ : 0 < ξ) (hb : 0 < b) :
    (∃ Φ : SeenPower, KindBase (true, true) ξ Φ ∧ ¬ AxiomLivingCount Φ ∧ AxiomNeverThere Φ ∧
      AxiomBirthEnough b Φ ∧ AxiomBirthSwap b Φ) ∧
    (∃ Φ : SeenPower, KindBase (true, true) ξ Φ ∧ AxiomLivingCount Φ ∧ ¬ AxiomNeverThere Φ ∧
      AxiomBirthEnough b Φ ∧ AxiomBirthSwap b Φ) ∧
    (∃ Φ : SeenPower, KindBase (true, true) ξ Φ ∧ AxiomLivingCount Φ ∧ AxiomNeverThere Φ ∧
      ¬ AxiomBirthEnough b Φ ∧ AxiomBirthSwap b Φ) ∧
    ∃ Φ : SeenPower, KindBase (true, true) ξ Φ ∧ AxiomLivingCount Φ ∧ AxiomNeverThere Φ ∧
      AxiomBirthEnough b Φ ∧ ¬ AxiomBirthSwap b Φ := by
  -- the asymmetry's own terms meet the four equations
  have a1 : ∀ ω x, ω * asymTerm ξ b (true, false) x = ω * lowOf ξ x := fun ω x => by
    rw [(asym_apply ξ b x).1]
  have a2 : ∀ ω x : ℝ, ω * asymTerm ξ b (false, false) x = 0 := fun ω x => by
    rw [(asym_apply ξ b x).2.2, mul_zero]
  have a3 : ∀ ω x : ℝ, b ≤ x → ω * asymTerm ξ b (false, true) x = 0 := fun ω x hx => by
    rw [(asym_apply ξ b x).2.1, max_eq_right (sub_nonpos.2 ((lowOf_le_iff hξ).2 hx)), mul_zero]
  have a4 : ∀ ω x : ℝ, x ≤ b → ω * asymTerm ξ b (false, true) x - ω * lowOf ξ x
      = ω * asymTerm ξ b (false, true) b - ω * lowOf ξ b := fun ω x hx => by
    rw [a3 ω b le_rfl, (asym_apply ξ b x).2.1,
      max_eq_left (sub_nonneg.2 ((lowOf_le_iff hξ).2 hx))]
    ring
  have n : ∀ {k k' : SeenKind} (f : ℝ → ℝ) (ω x : ℝ), k' ≠ k →
      asymBut ξ b k f k' ω x = ω * asymTerm ξ b k' x := fun f ω x h => ite_eq_right h
  have y : ∀ (k : SeenKind) (f : ℝ → ℝ) (ω x : ℝ), asymBut ξ b k f k ω x = ω * f x :=
    fun k f ω x => ite_eq_left rfl
  have t : ∀ {k : SeenKind} (hk : k ≠ (true, true)) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → 0 ≤ f x),
      KindBase (true, true) ξ (termPower ξ (asymBut ξ b k f)) := fun hk f hf =>
    (kindBase_iff hξ _ _).2 ⟨_, hasTerms_asymBut ξ b hk hf⟩
  have p1 := lowOf_pos ξ
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hk : ((true, false) : SeenKind) ≠ (true, true) := by decide
    have hf : ∀ x : ℝ, 0 ≤ x → (0 : ℝ) ≤ (fun _ => 0) x := fun _ _ => le_rfl
    obtain ⟨e1, e2, e3, e4⟩ := asym_terms hξ hb.le (hasTerms_asymBut ξ b hk hf)
    refine ⟨_, t hk hf, fun h => ?_, e2.2 fun ω x _ _ => (n _ ω x (by decide)).trans (a2 ω x),
      e3.2 fun ω x _ hx => (n _ ω x (by decide)).trans (a3 ω x hx), e4.2 fun ω x _ _ hx => ?_⟩
    · have := e1.1 h 1 0 one_pos le_rfl
      rw [y, mul_zero, one_mul] at this
      exact (p1 0).ne this
    · rw [n _ ω x (by decide), n _ ω b (by decide)]
      exact a4 ω x hx
  · have hk : ((false, false) : SeenKind) ≠ (true, true) := by decide
    have hf : ∀ x : ℝ, 0 ≤ x → (0 : ℝ) ≤ (fun _ => 1) x := fun _ _ => zero_le_one
    obtain ⟨e1, e2, e3, e4⟩ := asym_terms hξ hb.le (hasTerms_asymBut ξ b hk hf)
    refine ⟨_, t hk hf, e1.2 fun ω x _ _ => (n _ ω x (by decide)).trans (a1 ω x), fun h => ?_,
      e3.2 fun ω x _ hx => (n _ ω x (by decide)).trans (a3 ω x hx), e4.2 fun ω x _ _ hx => ?_⟩
    · have := e2.1 h 1 0 one_pos le_rfl
      rw [y, mul_one] at this
      exact one_ne_zero this
    · rw [n _ ω x (by decide), n _ ω b (by decide)]
      exact a4 ω x hx
  · have hk : ((false, true) : SeenKind) ≠ (true, true) := by decide
    have hf : ∀ x : ℝ, 0 ≤ x → 0 ≤ lowOf ξ x := fun x _ => (p1 x).le
    obtain ⟨e1, e2, e3, e4⟩ := asym_terms hξ hb.le (hasTerms_asymBut ξ b hk hf)
    refine ⟨_, t hk hf, e1.2 fun ω x _ _ => (n _ ω x (by decide)).trans (a1 ω x),
      e2.2 fun ω x _ _ => (n _ ω x (by decide)).trans (a2 ω x), fun h => ?_,
      e4.2 fun ω x _ _ _ => ?_⟩
    · have := e3.1 h 1 b one_pos le_rfl
      rw [y, one_mul] at this
      exact (p1 b).ne' this
    · rw [y, y, sub_self, sub_self]
  · have hk : ((false, true) : SeenKind) ≠ (true, true) := by decide
    have hf : ∀ x : ℝ, 0 ≤ x → (0 : ℝ) ≤ (fun _ => 0) x := fun _ _ => le_rfl
    obtain ⟨e1, e2, e3, e4⟩ := asym_terms hξ hb.le (hasTerms_asymBut ξ b hk hf)
    refine ⟨_, t hk hf, e1.2 fun ω x _ _ => (n _ ω x (by decide)).trans (a1 ω x),
      e2.2 fun ω x _ _ => (n _ ω x (by decide)).trans (a2 ω x),
      e3.2 fun ω x _ _ => (y _ _ ω x).trans (mul_zero ω), fun h => ?_⟩
    have := e4.1 h 1 0 one_pos le_rfl hb.le
    rw [y, y, mul_zero, one_mul, one_mul, zero_sub, zero_sub, neg_inj] at this
    exact ((lowOf_lt_iff hξ).2 hb).ne' this

/-! ### Marks over time -/

variable {S A : Type}

/-- The weights of a mark: who has it counts, nobody else does.

* `k`: whether the player lives now, lives there, and has the mark

The result is a number. -/
def markWeight (k : SeenKind × Bool) : ℝ := if k.2 = true then 1 else 0

/-- These weights are not negative.

* `k`: whether the player lives now, lives there, and has the mark

The result is an inequality. -/
theorem markWeight_nonneg (k : SeenKind × Bool) : 0 ≤ markWeight k := by
  rw [markWeight]
  split_ifs
  · exact zero_le_one
  · exact le_rfl

open Classical in
/-- **The players as they are seen from `s`, at `u`**: whether they live in `s` and in `u`, whether
they have the mark in `s`, how many they are, and their power in `u`.

* `S`: the situations (implicit)
* `W`: who has the mark in which situation
* `m`: the population; somebody in it lives always, and no power is negative
* `s`, `u`: the situation from which one looks, and the one where the sum is taken

The result is a group of players of these kinds. -/
noncomputable def markedGroup (W : Life S → S → Prop) (m : Population (Life S)) (s u : S) :
    Multiset ((SeenKind × Bool) × ℝ × ℝ) :=
  m.map fun q => ((seen q.2 s u, decide (W q.2 s)), q.1, q.2.power u)

/-- **Long-term powerlessness with a mark**: the value `Φ` of the group as it is seen from `s`,
added up along the play.

* `S`: the situations (implicit)
* `F`: how the play goes on
* `p`: the exponents and rates of long-term power
* `W`: who has the mark in which situation
* `Φ`: the value of a group of players who live now or not, live there or not, and have the mark or
  not
* `m`: the population; somebody in it lives always, and no power is negative
* `s`: the situation

The result is a number. -/
noncomputable def markedAt (F : Flow S) (p : LongPar) (W : Life S → S → Prop)
    (Φ : Multiset ((SeenKind × Bool) × ℝ × ℝ) → ℝ) (m : Population (Life S)) (s : S) : ℝ :=
  longLow F p (fun u => lowOf p.η (Φ (markedGroup W m s u))) s

/-- **The list with a mark leaves one rule**: the one that counts in the future exactly those who
have the mark now.

* `S`: the situations (implicit)
* `F`: how the play goes on
* `p`: the exponents and rates of long-term power
* `W`, `hW`: who has the mark in which situation; who lives has it
* `s`: the situation (implicit)
* `Φ`: the value of a group of players who live now or not, live there or not, and have the mark or
  not (implicit)
* `h`: the value meets the list with the weights of a mark
* `m`, `hm`: the population; somebody in it lives always, and no power is negative

The result is an equation. -/
theorem markedAt_eq (F : Flow S) (p : LongPar) {W : Life S → S → Prop} {s : S}
    (hW : ∀ l : Life S, l.alive s → W l s) {Φ : Multiset ((SeenKind × Bool) × ℝ × ℝ) → ℝ}
    (h : ChanceAxioms markWeight ((true, true), true) p.ξ Φ) {m : Population (Life S)}
    (hm : Populated m) : markedAt F p W Φ m s =
      lowAt F p countNow (m.map fun q => (q.1, ⟨q.2.power, W q.2⟩)) s := by
  classical
  rw [markedAt, lowAt, lowFrom]
  congr 1
  funext u
  have hg : IsKindGroup ((true, true), true) (markedGroup W m s u) := by
    obtain ⟨q, hq, hq'⟩ := hm.peopled.2
    refine ⟨⟨_, Multiset.mem_map_of_mem _ hq, ?_⟩, fun r hr => ?_, fun r hr => ?_⟩
    · simp only [seen, hq' s, hq' u, hW q.2 (hq' s), decide_true]
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
      exact hm.peopled.1 q hq
    · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
      exact hm.nonneg q hq u
  have h1 := (chanceAxioms_iff p.ξ_pos markWeight_nonneg rfl).1 h
  have e : kindSum (chanceTerm p.ξ markWeight) (markedGroup W m s u)
      = counted p countNow (m.map fun q => (q.1, ⟨q.2.power, W q.2⟩)) s u := by
    rw [kindSum, markedGroup, Multiset.map_map, counted, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun q _ => ?_)
    simp only [Function.comp, chanceTerm, markWeight, countNow, decide_eq_true_eq]
    by_cases hq : W q.2 s <;> simp [hq]
  have hpos := h1.sum_pos hg
  rw [h1.form _ hg, e, present_eq p countNow _ s u (e ▸ hpos)]

/-- **The necessitarian mark, step by step**: somebody has it if they live, or if the play goes on
and they have it after every action of the robot and every move that can follow.

* `S`, `A`: the situations and the robot's actions (implicit)
* `M`: how the play goes on, given the robot's actions
* `l`: the player: when they live, and their power
* `s`: the situation

The result is an equivalence. -/
theorem must_iff_next (M : Steered S A) (l : Life S) (s : S) : Must M l s ↔ l.alive s ∨
    ¬ M.edge s ∧ ∀ a d u, (d, u) ∈ (M.next s a).support → Must M l u :=
  ⟨fun h => by
    cases h with
    | now h => exact Or.inl h
    | later h h' => exact Or.inr ⟨h, h'⟩, fun h => h.elim Must.now fun h => Must.later h.1 h.2⟩

/-- No other mark has this property.

* `S`, `A`: the situations and the robot's actions (implicit)
* `M`: how the play goes on, given the robot's actions
* `l`: the player: when they live, and their power
* `W`, `h`: another mark with this property
* `s`: the situation

The result is an equivalence. -/
theorem must_unique (M : Steered S A) (l : Life S) {W : S → Prop} (h : ∀ s, W s ↔ l.alive s ∨
    ¬ M.edge s ∧ ∀ a d u, (d, u) ∈ (M.next s a).support → W u) (s : S) : W s ↔ Must M l s := by
  induction hn : M.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rw [h s, must_iff_next]
    refine or_congr_right (and_congr_right fun hs => forall_congr' fun a => forall_congr' fun d =>
      forall_congr' fun u => forall_congr' fun hu => ?_)
    exact ih _ (hn ▸ M.lower s a hs _ hu) u rfl

/-- **The actualist mark, step by step**: somebody has it if they live, or if the play goes on and
they have it after every move that can follow under the robot's given behaviour.

* `S`: the situations (implicit)
* `F`: how the play goes on
* `l`: the player: when they live, and their power
* `s`: the situation

The result is an equivalence. -/
theorem sure_iff_next (F : Flow S) (l : Life S) (s : S) : Sure F l s ↔ l.alive s ∨
    ¬ F.edge s ∧ ∀ u, F.Moves s u → Sure F l u :=
  ⟨fun h => by
    cases h with
    | now h => exact Or.inl h
    | later h h' => exact Or.inr ⟨h, h'⟩, fun h => h.elim Sure.now fun h => Sure.later h.1 h.2⟩

/-- No other mark has this property.

* `S`: the situations (implicit)
* `F`: how the play goes on
* `l`: the player: when they live, and their power
* `W`, `h`: another mark with this property
* `s`: the situation

The result is an equivalence. -/
theorem sure_unique (F : Flow S) (l : Life S) {W : S → Prop} (h : ∀ s, W s ↔ l.alive s ∨
    ¬ F.edge s ∧ ∀ u, F.Moves s u → W u) (s : S) : W s ↔ Sure F l s := by
  induction hn : F.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rw [h s, sure_iff_next]
    refine or_congr_right (and_congr_right fun hs => forall_congr' fun u =>
      forall_congr' fun hu => ?_)
    obtain ⟨d, hd⟩ := hu.2
    exact ih _ (hn ▸ F.lower s hs _ hd) u rfl

/-- **The list with the necessitarian mark leaves the necessitarian rule.**

* `S`, `A`: the situations and the robot's actions (implicit)
* `M`: how the play goes on, given the robot's actions
* `φ`: the robot's behaviour
* `p`: the exponents and rates of long-term power
* `Φ`: the value of a group of players who live now or not, live there or not, and have the mark or
  not (implicit)
* `h`: the value meets the list with the weights of a mark
* `m`, `hm`: the population; somebody in it lives always, and no power is negative
* `s`: the situation

The result is an equation. -/
theorem markedAt_must (M : Steered S A) (φ : S → A) (p : LongPar)
    {Φ : Multiset ((SeenKind × Bool) × ℝ × ℝ) → ℝ}
    (h : ChanceAxioms markWeight ((true, true), true) p.ξ Φ) {m : Population (Life S)}
    (hm : Populated m) (s : S) :
    markedAt (M.under φ) p (Must M) Φ m s = necAt M φ p m s :=
  markedAt_eq (M.under φ) p (fun _ h => Must.now h) h hm

/-- **The list with the actualist mark leaves the actualist view**, for a given behaviour of the
robot.

* `S`, `A`: the situations and the robot's actions (implicit)
* `M`, `φ`, `p`, `Φ`, `h`, `m`, `hm`, `s`: as in `markedAt_must`

The result is an equation. -/
theorem markedAt_sure (M : Steered S A) (φ : S → A) (p : LongPar)
    {Φ : Multiset ((SeenKind × Bool) × ℝ × ℝ) → ℝ}
    (h : ChanceAxioms markWeight ((true, true), true) p.ξ Φ) {m : Population (Life S)}
    (hm : Populated m) (s : S) :
    markedAt (M.under φ) p (Sure (M.under φ)) Φ m s = lowAt (M.under φ) p countNow
      (m.map fun q => (q.1, ⟨q.2.power, Sure (M.under φ) q.2⟩)) s :=
  markedAt_eq (M.under φ) p (fun _ h => Sure.now h) h hm

end Births

end SafeAgents
