import SafeAgents.Power.RandCountIff
import Mathlib.Logic.Relation

/-!
# Numbers of the count that depend on the situation

The count of what a person can bring about is built up from situation to situation: the count here
is a rule applied to the data of the next waypoints, and one of these data is the count there. The
rule has two numbers, `ζ` (how strongly unreliable outcomes are discounted) and `ω` (the discount
rate). So far they are the same in all situations. Here every situation may have its own rule, for
example because the person gets older.

The axiom "a goal is a path" says that what can be reached after a waypoint may as well be listed
as waypoints here. Across two situations (`FlatAcross`) the left side of this uses the rule of the
situation there, the right side only the rule here.

**Results.**
* For own numbers the axiom holds from one situation to the next if and only if the numbers of the
  two are the same (`flatAcross_timeCount_iff`).
* So the numbers are the same along every play (`OwnCounts.same_along`), and wherever two
  situations are connected by plays, forwards or backwards (`ownNumbers_iff`). The rules need not be
  given as counts with numbers: that follows from the axioms (`ownCounts_iff`).
* Situations that no play connects may differ: this is the other direction of `ownCounts_iff`, and
  `ownNumbers_free` is the case without any step. The same holds for two people, since no step
  leads from the count of one to that of the other.
-/

namespace SafeAgents

open MeasureTheory Set WholeCount

/-- **A goal is a path, across two situations**: the waypoints `m` of the situation after `k` may be
listed as waypoints of the situation here.

* `Φ`: the rule of the situation here
* `Φ'`: the rule of the situation after the waypoint `k`

The result is a proposition; for `Φ' = Φ` it is the axiom `flat` of `TimeCountAxioms`. -/
def FlatAcross (Φ Φ' : Multiset TimeDatum → ℝ) : Prop :=
  ∀ (k : TimeDatum) m n, k.Good → (∀ a ∈ m, a.Good) → (∀ a ∈ n, a.Good) → 1 ≤ Φ' m →
    Φ ({ k with later := Φ' m } ::ₘ n) = Φ ({ k with later := Φ' 0 } ::ₘ (m.map k.after + n))

/-- a count with at least the count 1 after each waypoint is at least 1.

* `ζ`, `ω`: the exponent and the discount rate
* `m`: the waypoints (implicit), with `hm`: good data

The result is that inequality. -/
theorem one_le_timeCount (ζ ω : ℝ) {m : Multiset TimeDatum} (hm : ∀ e ∈ m, e.Good) :
    1 ≤ timeCount ζ ω m := by
  refine le_add_of_nonneg_right (Multiset.sum_nonneg fun x hx => ?_)
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hx
  have h := hm e he
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_pos h.act_pos h.vol_pos).le _)
    (Real.rpow_nonneg (integral_nonneg fun t => (Real.exp_pos _).le) _))
    (zero_le_one.trans h.one_le)

/-- **Two situations in a row have the same rule**: if the rule of each meets the axioms on the
count, "a goal is a path" holds across them if and only if the rules agree on all good data.

* `Φ`: the rule of the situation here (implicit), with `h`: the axioms
* `Φ'`: the rule of the situation after a waypoint (implicit), with `h'`: the axioms

The result is the equivalence. -/
theorem flatAcross_iff_eq {Φ Φ' : Multiset TimeDatum → ℝ} (h : TimeCountAxioms Φ)
    (h' : TimeCountAxioms Φ') :
    FlatAcross Φ Φ' ↔ ∀ m : Multiset TimeDatum, (∀ e ∈ m, e.Good) → Φ m = Φ' m := by
  have g0 : ∀ e ∈ (0 : Multiset TimeDatum), e.Good := fun e he => absurd he (Multiset.notMem_zero e)
  constructor
  · intro hf m hm
    obtain ⟨ζ, ω, hζ, hω, e⟩ := (timeCount_iff Φ).1 h
    obtain ⟨ζ', ω', hζ', hω', e'⟩ := (timeCount_iff Φ').1 h'
    have h1 : 1 ≤ Φ' m := (one_le_timeCount ζ' ω' hm).trans_eq (e' m hm).symm
    -- the waypoint that comes at once and changes nothing
    obtain ⟨k, hk⟩ : ∃ k : ℝ → TimeDatum, ∀ x, k x = ⟨1, 1, Measure.dirac 0, x⟩ := ⟨_, fun _ => rfl⟩
    have good : ∀ x, 1 ≤ x → ∀ l : Multiset TimeDatum, (∀ a ∈ l, a.Good) →
        ∀ a ∈ k x ::ₘ l, a.Good := fun x hx l hl a ha => by
      rcases Multiset.mem_cons.1 ha with rfl | ha
      · rw [hk]
        exact ⟨one_pos, one_pos, isTimeLaw_dirac le_rfl, hx⟩
      · exact hl a ha
    have val : ∀ x, 1 ≤ x → ∀ l : Multiset TimeDatum, (∀ a ∈ l, a.Good) →
        Φ (k x ::ₘ l) = x + Φ l := fun x hx l hl => by
      rw [e _ (good x hx l hl), e l hl, timeCount_cons, hk, laplace_dirac, expFactor_zero,
        termReal, mul_one, Real.one_rpow, Real.one_rpow, one_mul, one_mul]
    have e1 : m.map (TimeDatum.after (k 1)) = m := by
      refine (Multiset.map_congr rfl fun a ha => ?_).trans (Multiset.map_id m)
      have := (hm a ha).wait.finite
      rw [hk]
      exact TimeDatum.ext (one_mul _) (one_mul _) (Measure.dirac_zero_conv _) rfl
    have e2 := hf (k 1) m 0 (good 1 le_rfl 0 g0 _ (Multiset.mem_cons_self _ _)) hm g0 h1
    have e3 : ∀ x, ({ k 1 with later := x } : TimeDatum) = k x := fun x => by rw [hk, hk]
    rw [e1, add_zero, e3, e3, h'.theEnd, val _ h1 0 g0, val 1 le_rfl m hm, h.theEnd] at e2
    linarith
  · intro he k m n hk hm hn h1
    rw [← he m hm] at h1 ⊢
    rw [← he 0 g0]
    exact h.flat k m n hk hm hn h1

/-- **Own numbers in two situations in a row**: the axiom "a goal is a path" holds across them if
and only if the numbers are the same.

* `ζ`, `ω`: the numbers of the situation here (implicit), with `hζ`, `hω`: `ζ > 0`, `ω ≥ 0`
* `ζ'`, `ω'`: those of the situation after a waypoint (implicit), with `hζ'`, `hω'`

The result is the equivalence. -/
theorem flatAcross_timeCount_iff {ζ ω ζ' ω' : ℝ} (hζ : 0 < ζ) (hω : 0 ≤ ω) (hζ' : 0 < ζ')
    (hω' : 0 ≤ ω') : FlatAcross (timeCount ζ ω) (timeCount ζ' ω') ↔ ζ = ζ' ∧ ω = ω' := by
  rw [flatAcross_iff_eq (timeCountAxioms_timeCount hζ hω) (timeCountAxioms_timeCount hζ' hω')]
  exact ⟨timeCount_unique hζ', fun ⟨h1, h2⟩ m _ => by rw [h1, h2]⟩

/-! ### Many situations -/

variable {S : Type}

/-- **An own rule in each situation.**

* `S`: the situations (implicit)
* `next`: `next s s'` says that a waypoint of `s` may lead to `s'`
* `Φ`: the rule of each situation

The result is a proposition, the conjunction of the fields. -/
structure OwnCounts (next : S → S → Prop) (Φ : S → Multiset TimeDatum → ℝ) : Prop where
  /-- the rule of each situation meets the axioms on the count -/
  each : ∀ s, TimeCountAxioms (Φ s)
  /-- a goal is a path, from each situation to the next -/
  path : ∀ s s', next s s' → FlatAcross (Φ s) (Φ s')

/-- **The same rule along every play.**

* `S`: the situations (implicit)
* `next`: which situation may come after which (implicit)
* `Φ`: the rule of each situation (implicit), with `h`: `OwnCounts`
* `s`, `s'`: two situations (implicit), with `hs`: some play leads from the first to the second
* `m`: the data of waypoints, with `hm`: they are good

The result is that the two rules give the same count. -/
theorem OwnCounts.same_along {next : S → S → Prop} {Φ : S → Multiset TimeDatum → ℝ}
    (h : OwnCounts next Φ) {s s' : S} (hs : Relation.ReflTransGen next s s')
    (m : Multiset TimeDatum) (hm : ∀ e ∈ m, e.Good) : Φ s m = Φ s' m := by
  induction hs with
  | refl => rfl
  | tail _ hn ih =>
    exact ih.trans ((flatAcross_iff_eq (h.each _) (h.each _)).1 (h.path _ _ hn) m hm)

/-- **What own rules leave**: an own rule in each situation meets the axioms if and only if each is
the count with some numbers, and the numbers are the same from each situation to the next.

* `S`: the situations (implicit)
* `next`: which situation may come after which
* `Φ`: the rule of each situation

The result is the equivalence. -/
theorem ownCounts_iff (next : S → S → Prop) (Φ : S → Multiset TimeDatum → ℝ) :
    OwnCounts next Φ ↔ ∃ ζ ω : S → ℝ, (∀ s, 0 < ζ s ∧ 0 ≤ ω s) ∧
      (∀ s m, (∀ e ∈ m, e.Good) → Φ s m = timeCount (ζ s) (ω s) m) ∧
      ∀ s s', next s s' → ζ s = ζ s' ∧ ω s = ω s' := by
  constructor
  · intro h
    choose ζ ω hζ hω e using fun s => (timeCount_iff (Φ s)).1 (h.each s)
    refine ⟨ζ, ω, fun s => ⟨hζ s, hω s⟩, e, fun s s' hs => timeCount_unique (hζ s') fun m hm => ?_⟩
    rw [← e s m hm, ← e s' m hm]
    exact h.same_along (Relation.ReflTransGen.single hs) m hm
  · rintro ⟨ζ, ω, h, e, hs⟩
    have each : ∀ s, TimeCountAxioms (Φ s) := fun s =>
      (timeCount_iff (Φ s)).2 ⟨ζ s, ω s, (h s).1, (h s).2, e s⟩
    refine ⟨each, fun s s' hn => (flatAcross_iff_eq (each s) (each s')).2 fun m hm => ?_⟩
    rw [e s m hm, e s' m hm, (hs s s' hn).1, (hs s s' hn).2]

/-- **Own numbers in each situation**: "a goal is a path" holds along all steps if and only if the
numbers are the same in all situations that are connected by plays, forwards or backwards.

* `S`: the situations (implicit)
* `next`: which situation may come after which
* `ζ`, `ω`: the numbers of each situation (implicit), with `hζ`, `hω`: `ζ > 0`, `ω ≥ 0`

The result is the equivalence. -/
theorem ownNumbers_iff (next : S → S → Prop) {ζ ω : S → ℝ} (hζ : ∀ s, 0 < ζ s)
    (hω : ∀ s, 0 ≤ ω s) :
    (∀ s s', next s s' → FlatAcross (timeCount (ζ s) (ω s)) (timeCount (ζ s') (ω s'))) ↔
      ∀ s s', Relation.EqvGen next s s' → ζ s = ζ s' ∧ ω s = ω s' := by
  constructor
  · intro h s s' hs
    induction hs with
    | rel s s' hn => exact (flatAcross_timeCount_iff (hζ s) (hω s) (hζ s') (hω s')).1 (h s s' hn)
    | refl s => exact ⟨rfl, rfl⟩
    | symm s s' _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans a b c _ _ h1 h2 => exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · exact fun h s s' hn => (flatAcross_timeCount_iff (hζ s) (hω s) (hζ s') (hω s')).2
      (h s s' (Relation.EqvGen.rel s s' hn))

/-- **Without a step nothing links the numbers**: if no situation comes after another, any positive
exponents and any discount rates that are not negative meet the axioms. Read `S` as the people:
the axioms on the count allow own numbers for each person.

* `S`: the situations, or the people (implicit)
* `ζ`, `ω`: their numbers (implicit), with `hζ`, `hω`: `ζ > 0`, `ω ≥ 0`

The result is `OwnCounts` for the relation that never holds. -/
theorem ownNumbers_free {ζ ω : S → ℝ} (hζ : ∀ s, 0 < ζ s) (hω : ∀ s, 0 ≤ ω s) :
    OwnCounts (fun _ _ => False) fun s => timeCount (ζ s) (ω s) :=
  ⟨fun s => timeCountAxioms_timeCount (hζ s) (hω s), fun _ _ h => h.elim⟩

end SafeAgents
