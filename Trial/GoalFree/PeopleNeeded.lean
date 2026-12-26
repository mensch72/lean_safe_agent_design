import Trial.GoalFree.Floor
import Trial.GoalFree.PeopleMetrics
import Trial.Power.WholeAggRivals

/-!
# Trial: no axiom on several persons can be left out

For each of the four axioms on several persons (`People.lean`) a value of groups that meets the
other three and not this one, and for one human alone the whole list `GoalFreeAxioms`:

| Axiom | A value that meets only the others |
|---|---|
| `AxiomPeopleSplit` | count players instead of humans (`exists_not_peopleSplit`) |
| `AxiomPeopleSeparable` | `ξ` depends on the number of humans (`exists_not_peopleSeparable`) |
| `AxiomPeopleAlike` | a mean on another scale (`exists_not_peopleAlike`) |
| `AxiomPeopleNoComp` | a negative exponent (`exists_not_peopleNoComp`) |

* `onPowers Ψ X`: a function `Ψ` on pairs (number of humans, power), read as a value of groups with
  the metric `X` for one human. With `X ≥ 0` it meets an axiom on situations iff `Ψ` meets the
  axiom of the same content on numbers (`onPowers_split_iff` and its companions), so the examples of
  `Trial/Power/WholeAggRivals.lean` serve here too.
* Of the five axioms for one human alone, `AxiomOneAfterOther` follows from `AxiomPeopleAlike`
  (`oneAfterOther_of_alike`); the list is kept whole so that it reads the same with and without
  other persons.

**Status**: proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

namespace GoalFree

open WholeAgg WholeLow

variable {X : Situation → ℝ} {Ψ : Multiset (ℝ × ℝ) → ℝ}

/-! ### Values that read only numbers of humans and powers -/

/-- **A function on pairs (number of humans, power), read as a value of groups.**

* `Ψ`: the function
* `X`: the metric for one human
* `m`: the group

The result is a real number. -/
def onPowers (Ψ : Multiset (ℝ × ℝ) → ℝ) (X : Situation → ℝ) (m : Multiset (ℝ × Situation)) : ℝ :=
  Ψ (m.map fun q => (q.1, X q.2))

/-- the pairs of a group form a profile, if no power is negative.

* `h0`: no power is negative
* `hm`: `GoalFree.IsPeople m`
* `X`: the metric (implicit), with `h0`: not negative on sound situations
* `m`: the group (implicit), with `hm`

The result is the profile. -/
theorem IsPeople.isProfile (h0 : ∀ S : Situation, S.Ok → 0 ≤ X S) {m : Multiset (ℝ × Situation)}
    (hm : IsPeople m) : IsProfile (m.map fun q => (q.1, X q.2)) :=
  ⟨fun e => hm.ne_zero (Multiset.map_eq_zero.1 e), fun q hq => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    exact (hm.member p hp).1, fun q hq => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    exact h0 _ (hm.member p hp).2⟩

/-- every profile is the one of a group, if every number from 0 on is a power.

* `X`: a metric (implicit)
* `hT`, `hp`: `∀ (x : ℝ), 0 ≤ x → (T x).Ok ∧ X (T x) = x`; `WholeAgg.IsProfile p`
* `T`: a situation for each number (implicit), with `hT`: sound and of this power
* `p`: the profile (implicit), with `hp`

The result: the group with these situations is one, and `p` is its profile. -/
theorem isPeople_of_profile {T : ℝ → Situation} (hT : ∀ x, 0 ≤ x → (T x).Ok ∧ X (T x) = x)
    {p : Multiset (ℝ × ℝ)} (hp : IsProfile p) :
    IsPeople (p.map fun q => (q.1, T q.2)) ∧
      ((p.map fun q => (q.1, T q.2)).map fun q => (q.1, X q.2)) = p := by
  refine ⟨⟨fun e => hp.ne_zero (Multiset.map_eq_zero.1 e), fun q hq => ?_⟩, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
    exact ⟨hp.weight_pos r hr, (hT _ (hp.power_nonneg r hr)).1⟩
  · rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun q hq => ?_).trans (Multiset.map_id _)
    show (q.1, X (T q.2)) = q
    rw [(hT _ (hp.power_nonneg q hq)).2]

section Transfer

variable {T : ℝ → Situation} (h0 : ∀ S : Situation, S.Ok → 0 ≤ X S)
  (hT : ∀ x, 0 ≤ x → (T x).Ok ∧ X (T x) = x)

include h0 hT

/-- the axiom on splitting a player, on situations and on numbers.

* `X`: a metric (implicit)
* `Ψ`: an element of `Multiset (ℝ × ℝ) → ℝ`
* `hT`: `∀ (x : ℝ), 0 ≤ x → (T x).Ok ∧ X (T x) = x`
* `h0`: no power is negative
* `T`: a situation for each number from 0 on (implicit), with `hT`

The result is the equivalence. -/
theorem onPowers_split_iff : AxiomPeopleSplit (onPowers Ψ X) ↔ AxiomSplit Ψ := by
  constructor
  · intro h w w' x p hp
    have hx : 0 ≤ x := hp.power_nonneg (w, x) (Multiset.mem_cons_self _ _)
    have hw : 0 < w := hp.weight_pos (w, x) (Multiset.mem_cons_self _ _)
    have hw' : 0 < w' :=
      hp.weight_pos (w', x) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    obtain ⟨g, e⟩ := isPeople_of_profile hT hp
    have k := h w w' (T x) (p.map fun q => (q.1, T q.2)) (by simpa only [Multiset.map_cons] using g)
    simp only [onPowers, Multiset.map_cons] at k e
    have e' : (p.map fun q => (q.1, T q.2)).map (fun q => (q.1, X q.2)) = p :=
      (Multiset.cons_inj_right _).1 ((Multiset.cons_inj_right _).1 (by
        rw [(hT x hx).2] at e
        exact e))
    rw [e', (hT x hx).2] at k
    exact k
  · intro h w w' S m hm
    have k := h w w' (X S) (m.map fun q => (q.1, X q.2)) (by
      simpa only [Multiset.map_cons] using hm.isProfile h0)
    simpa only [onPowers, Multiset.map_cons] using k

/-- the axiom on a further player, on situations and on numbers.

* `X`: a metric (implicit)
* `Ψ`: an element of `Multiset (ℝ × ℝ) → ℝ`
* `hT`: `∀ (x : ℝ), 0 ≤ x → (T x).Ok ∧ X (T x) = x`
* `h0`: no power is negative
* `T`: a situation for each number from 0 on (implicit), with `hT`

The result is the equivalence. -/
theorem onPowers_separable_iff : AxiomPeopleSeparable (onPowers Ψ X) ↔ AxiomSeparable Ψ := by
  constructor
  · rintro h ⟨w, x⟩ p p' hw hx hp hp'
    obtain ⟨g, e⟩ := isPeople_of_profile hT hp
    obtain ⟨g', e'⟩ := isPeople_of_profile hT hp'
    have k := h w (T x) _ _ hw (hT x hx).1 g g'
    simp only [onPowers, Multiset.map_cons] at k
    rwa [e, e', (hT x hx).2] at k
  · intro h w S m m' hw hS hm hm'
    have k := h (w, X S) _ _ hw (h0 S hS) (hm.isProfile h0) (hm'.isProfile h0)
    simpa only [onPowers, Multiset.map_cons] using k

/-- the axiom on a common further situation, on situations and on numbers, if one human alone has
their own power.

* `X`: a metric (implicit)
* `Ψ`: an element of `Multiset (ℝ × ℝ) → ℝ`
* `hT`: `∀ (x : ℝ), 0 ≤ x → (T x).Ok ∧ X (T x) = x`
* `h0`: no power is negative
* `T`: a situation for each number from 0 on (implicit), with `hT`
* `hX`: the powers of two unrelated situations add up
* `hu`: one human alone has their own power

The result is the equivalence. -/
theorem onPowers_alike_iff (hX : AxiomOneAfterOther X) (hu : AxiomUnit Ψ) :
    AxiomPeopleAlike (onPowers Ψ X) ↔ AxiomRatio Ψ := by
  have one : ∀ S : Situation, S.Ok → alone (onPowers Ψ X) S = X S := fun S hS => by
    rw [alone, onPowers, Multiset.map_singleton]
    exact hu _ (h0 S hS)
  have r : ∀ {U : Situation} {m : Multiset (ℝ × Situation)}, U.Ok → IsPeople m →
      (alike U m).map (fun q => (q.1, X q.2)) = raise (X U) (m.map fun q => (q.1, X q.2)) :=
    fun {U m} hU hm => by
      rw [alike, raise, Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun q hq =>
        congrArg (Prod.mk q.1) (hX _ _ (hm.member q hq).2 hU)
  constructor
  · intro h c p hc hp
    obtain ⟨g, e⟩ := isPeople_of_profile hT hp
    have k := h (T c) _ (hT c hc).1 g
    rw [one _ (hT c hc).1, onPowers, onPowers, r (hT c hc).1 g, e, (hT c hc).2] at k
    exact k
  · intro h U m hU hm
    rw [one U hU, onPowers, r hU hm]
    exact h _ _ (h0 U hU) (hm.isProfile h0)

/-- the axiom "no compensation", on situations and on numbers.

* `X`: a metric (implicit)
* `Ψ`: an element of `Multiset (ℝ × ℝ) → ℝ`
* `hT`: `∀ (x : ℝ), 0 ≤ x → (T x).Ok ∧ X (T x) = x`
* `h0`: no power is negative
* `T`: a situation for each number from 0 on (implicit), with `hT`

The result is the equivalence. -/
theorem onPowers_noComp_iff : AxiomPeopleNoComp (onPowers Ψ X) ↔ AxiomNoComp Ψ := by
  constructor
  · rintro ⟨w, B, m, hw, hm, h⟩
    refine ⟨w, B, _, hw, hm.isProfile h0, fun x hx => ?_⟩
    have k := h (T x) (hT x hx).1
    rwa [onPowers, Multiset.map_cons, (hT x hx).2] at k
  · rintro ⟨w, B, p, hw, hp, h⟩
    obtain ⟨g, e⟩ := isPeople_of_profile hT hp
    refine ⟨w, B, _, hw, g, fun S hS => ?_⟩
    rw [onPowers, Multiset.map_cons, e]
    exact h _ (h0 S hS)

end Transfer

/-! ### The metric with the exponent 1 -/

/-- the number of options `∑ m_y` is at least 1, so the power with the exponent 1 and without a
discount is not negative.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: sound

The result is `0 ≤ power 1 0 S`. -/
theorem power_one_nonneg {S : Situation} (hS : S.Ok) : 0 ≤ power 1 0 S := by
  have h : 1 ≤ value 1 0 S := (one_le_sum_reach hS.menu).trans (le_of_eq
    (Finset.sum_congr rfl fun y _ => by
      rw [sub_self, Real.rpow_zero, one_mul, zero_mul, neg_zero, Real.exp_zero, one_mul,
        Real.rpow_one]))
  rw [power]
  exact mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two h)

/-! ### The four examples -/

/-- a function on numbers gives a value of groups with the list `GoalFreeAxioms` for one human
alone.

* `hu`: one human alone has their own power
* `Ψ`: the function (implicit), with `hu`: one human alone has their own power

The result is the list for `alone (onPowers Ψ (power 1 0))`. -/
theorem goalFree_onPowers (hu : AxiomUnit Ψ) : GoalFreeAxioms (alone (onPowers Ψ (power 1 0))) :=
  (goalFree_iff _).2 ⟨1, 0, le_rfl, le_rfl, fun S hS => by
    rw [alone, onPowers, Multiset.map_singleton]
    exact hu _ (power_one_nonneg hS)⟩

/-- with the metric of exponent 1 every number from 0 on is the power of some situation.

The result is a situation for each number. -/
theorem exists_powers : ∃ T : ℝ → Situation, ∀ x, 0 ≤ x → (T x).Ok ∧ power 1 0 (T x) = x := by
  classical
  have h : ∀ x : ℝ, ∃ T : Situation, 0 ≤ x → T.Ok ∧ power 1 0 T = x := fun x => by
    by_cases hx : 0 ≤ x
    · obtain ⟨T, hT⟩ := (power_axioms le_rfl le_rfl).exists_value hx
      exact ⟨T, fun _ => hT⟩
    · exact ⟨sure 1 0, fun h => (hx h).elim⟩
  choose T hT using h
  exact ⟨T, hT⟩

/-- **The axiom on splitting a player cannot be left out**: count players instead of humans.

The result is a value of groups that meets the other axioms on several persons, has for one human
alone the metric of the published note, and does not meet this axiom. -/
theorem exists_not_peopleSplit : ∃ Φ : Multiset (ℝ × Situation) → ℝ, ¬ AxiomPeopleSplit Φ ∧
    AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ ∧
      GoalFreeAxioms (alone Φ) := by
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_not_split
  obtain ⟨T, hT⟩ := exists_powers
  have h0 : ∀ S : Situation, S.Ok → 0 ≤ power 1 0 S := fun S hS => power_one_nonneg hS
  have ho := (power_axioms (le_refl (1 : ℝ)) (le_refl (0 : ℝ))).oneAfterOther
  exact ⟨onPowers Ψ (power 1 0), fun h => h1 ((onPowers_split_iff h0 hT).1 h),
    (onPowers_separable_iff h0 hT).2 h2, (onPowers_alike_iff h0 hT ho h5).2 h3,
    (onPowers_noComp_iff h0 hT).2 h4, goalFree_onPowers h5⟩

/-- **The axiom on a further player cannot be left out**: let the exponent depend on the number of
humans.

The result is a value of groups that meets the other axioms on several persons, has for one human
alone the metric of the published note, and does not meet this axiom. -/
theorem exists_not_peopleSeparable : ∃ Φ : Multiset (ℝ × Situation) → ℝ,
    ¬ AxiomPeopleSeparable Φ ∧ AxiomPeopleSplit Φ ∧ AxiomPeopleAlike Φ ∧ AxiomPeopleNoComp Φ ∧
      GoalFreeAxioms (alone Φ) := by
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_not_separable
  obtain ⟨T, hT⟩ := exists_powers
  have h0 : ∀ S : Situation, S.Ok → 0 ≤ power 1 0 S := fun S hS => power_one_nonneg hS
  have ho := (power_axioms (le_refl (1 : ℝ)) (le_refl (0 : ℝ))).oneAfterOther
  exact ⟨onPowers Ψ (power 1 0), fun h => h1 ((onPowers_separable_iff h0 hT).1 h),
    (onPowers_split_iff h0 hT).2 h2, (onPowers_alike_iff h0 hT ho h5).2 h3,
    (onPowers_noComp_iff h0 hT).2 h4, goalFree_onPowers h5⟩

/-- **The axiom on a common further situation cannot be left out**: take the mean over the humans on
another scale.

The result is a value of groups that meets the other axioms on several persons, has for one human
alone the metric of the published note, and does not meet this axiom. -/
theorem exists_not_peopleAlike : ∃ Φ : Multiset (ℝ × Situation) → ℝ, ¬ AxiomPeopleAlike Φ ∧
    AxiomPeopleSplit Φ ∧ AxiomPeopleSeparable Φ ∧ AxiomPeopleNoComp Φ ∧
      GoalFreeAxioms (alone Φ) := by
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_not_ratio
  obtain ⟨T, hT⟩ := exists_powers
  have h0 : ∀ S : Situation, S.Ok → 0 ≤ power 1 0 S := fun S hS => power_one_nonneg hS
  have ho := (power_axioms (le_refl (1 : ℝ)) (le_refl (0 : ℝ))).oneAfterOther
  exact ⟨onPowers Ψ (power 1 0), fun h => h1 ((onPowers_alike_iff h0 hT ho h5).1 h),
    (onPowers_split_iff h0 hT).2 h2, (onPowers_separable_iff h0 hT).2 h3,
    (onPowers_noComp_iff h0 hT).2 h4, goalFree_onPowers h5⟩

/-- **"No compensation" cannot be left out**: take a negative exponent.

The result is a value of groups that meets the other axioms on several persons, has for one human
alone the metric of the published note, and does not meet this axiom. -/
theorem exists_not_peopleNoComp : ∃ Φ : Multiset (ℝ × Situation) → ℝ, ¬ AxiomPeopleNoComp Φ ∧
    AxiomPeopleSplit Φ ∧ AxiomPeopleSeparable Φ ∧ AxiomPeopleAlike Φ ∧
      GoalFreeAxioms (alone Φ) := by
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_not_noComp
  obtain ⟨T, hT⟩ := exists_powers
  have h0 : ∀ S : Situation, S.Ok → 0 ≤ power 1 0 S := fun S hS => power_one_nonneg hS
  have ho := (power_axioms (le_refl (1 : ℝ)) (le_refl (0 : ℝ))).oneAfterOther
  exact ⟨onPowers Ψ (power 1 0), fun h => h1 ((onPowers_noComp_iff h0 hT).1 h),
    (onPowers_split_iff h0 hT).2 h2, (onPowers_separable_iff h0 hT).2 h3,
    (onPowers_alike_iff h0 hT ho h5).2 h4, goalFree_onPowers h5⟩

end GoalFree

end SafeAgents
